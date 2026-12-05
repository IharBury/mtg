#!/usr/bin/env python3
"""Static soundness guard for Lean sources and `lakefile.toml`.

Rejects:
1. Bare `axiom` declarations under `Mtg/`.
2. Bare `admit` tactic uses under `Mtg/`.
3. Soundness-weakening `set_option` overrides under `Mtg/` and matching
   `leanOptions` / `moreLeanArgs` / `weakLeanArgs` entries in `lakefile.toml`
   (stripping one leading `weak.` component in `lakefile.toml` / `-D` args to
   mirror `Lean.Language.Lean.reparseOptions`):
   - `warningAsError false` (would allow `sorry` warnings under `--wfail`)
   - `warn.sorry false` (silences `declaration uses sorry` even under `--wfail`)
   - `debug.skipKernelTC true` (bypasses Lean kernel type checking)
   - `debug.proofAsSorry true` / `debug.byAsSorry true` /
     `debug.terminalTacticsAsSorry true`

Lexes Lean 4 comments (`--` and nested `/- ... -/`), normal strings (`"..."`),
raw strings (`r"..."`, `r#"..."#`, ...), interpolated strings (`s!"..."`,
`f!"..."`, `m!"..."`, including code inside `{...}` interpolations), character
literals, and guillemet-escaped identifiers (`«...»`).
"""

from __future__ import annotations

import argparse
from pathlib import Path
import sys
import tomllib
from typing import Any


FORBIDDEN_SET_OPTIONS: dict[str, str] = {
    "warningAsError": "false",
    "warn.sorry": "false",
    "debug.skipKernelTC": "true",
    "debug.proofAsSorry": "true",
    "debug.byAsSorry": "true",
    "debug.terminalTacticsAsSorry": "true",
}

_FAST_NEEDLES: tuple[str, ...] = ("axiom", "admit", "set_option")
_INTERP_PREFIXES: frozenset[str] = frozenset({"s!", "f!", "m!"})
_NON_IDENT_LETTERS: frozenset[str] = frozenset({"λ", "Π", "Σ"})
_HEX_CHARS: frozenset[str] = frozenset("0123456789abcdefABCDEF")


def _is_ident_first(ch: str) -> bool:
    return ch == "_" or (ch.isalpha() and ch not in _NON_IDENT_LETTERS)


def _is_ident_rest(ch: str) -> bool:
    return ch in "_'?!" or (ch.isalnum() and ch not in _NON_IDENT_LETTERS)


def _format_hit(path_label: str, line: int, reason: str, lines: list[str]) -> str:
    snippet = lines[line - 1].strip() if 1 <= line <= len(lines) else ""
    if snippet:
        return f"{path_label}:{line}: {reason}: {snippet}"
    return f"{path_label}:{line}: {reason}"


def scan_lean_text(text: str, path_label: str) -> list[str]:
    """Scan a Lean 4 source string and return formatted soundness violations."""
    if text.startswith("\ufeff"):
        text = text[1:]

    if not any(needle in text for needle in _FAST_NEEDLES):
        return []

    lines = text.splitlines()
    hits: list[str] = []

    n = len(text)
    i = 0
    line = 1

    # Mode stack for interpolated strings (`s!"..."`, `f!"..."`, `m!"..."`).
    # Each entry in `interp_stack` is the nested `{` brace depth inside an
    # active `{...}` interpolation code block.
    interp_stack: list[int] = []
    in_interp_text = False

    # Token-context flags in code mode.
    prev_expr_end = False
    leading_dot = False
    dot_after_expr = False
    leading_backtick = False
    leading_qmark = False
    expect_interp_quote = False

    # `set_option <name> <value>` state machine:
    # 0 = idle, 1 = expecting option name, 2 = expecting option value.
    opt_state = 0
    opt_name = ""
    opt_start_line = 0

    def reset_adjacency() -> None:
        nonlocal prev_expr_end, leading_dot, dot_after_expr, leading_backtick, leading_qmark
        prev_expr_end = False
        leading_dot = False
        dot_after_expr = False
        leading_backtick = False
        leading_qmark = False

    while i < n:
        ch = text[i]

        # Literal text inside an interpolated string (`s!"..."`, `f!"..."`, `m!"..."`).
        if in_interp_text:
            if ch == "\\":
                if i + 1 < n:
                    if text[i + 1] == "\n":
                        line += 1
                    i += 2
                else:
                    i += 1
                continue
            if ch == '"':
                in_interp_text = False
                reset_adjacency()
                prev_expr_end = True
                expect_interp_quote = False
                opt_state = 0
                i += 1
                continue
            if ch == "{":
                interp_stack.append(0)
                in_interp_text = False
                reset_adjacency()
                expect_interp_quote = False
                opt_state = 0
                i += 1
                continue
            if ch == "\n":
                line += 1
            i += 1
            continue

        # Whitespace preserves `opt_state` and `expect_interp_quote`, but breaks adjacency.
        if ch in " \t\r\n":
            if ch == "\n":
                line += 1
            reset_adjacency()
            i += 1
            continue

        # Line comment `-- ...`
        if ch == "-" and i + 1 < n and text[i + 1] == "-":
            nl = text.find("\n", i + 2)
            reset_adjacency()
            if nl == -1:
                break
            line += 1
            i = nl + 1
            continue

        # Nested block/doc comment `/- ... -/`
        if ch == "/" and i + 1 < n and text[i + 1] == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text[i : i + 2] == "/-":
                    depth += 1
                    i += 2
                elif text[i : i + 2] == "-/":
                    depth -= 1
                    i += 2
                else:
                    if text[i] == "\n":
                        line += 1
                    i += 1
            reset_adjacency()
            continue

        # Raw string literal `r"..."`, `r#"..."#`, `r##"..."##`, ...
        if ch == "r":
            j = i + 1
            while j < n and text[j] == "#":
                j += 1
            if j < n and text[j] == '"':
                hashes = j - (i + 1)
                close_delim = '"' + ("#" * hashes)
                i = j + 1
                end = text.find(close_delim, i)
                if end == -1:
                    line += text.count("\n", i)
                    i = n
                else:
                    line += text.count("\n", i, end)
                    i = end + len(close_delim)
                reset_adjacency()
                prev_expr_end = True
                expect_interp_quote = False
                opt_state = 0
                continue

        # String literal (interpolated if preceded by `s!`/`f!`/`m!`, otherwise normal).
        if ch == '"':
            if expect_interp_quote:
                in_interp_text = True
                expect_interp_quote = False
                reset_adjacency()
                opt_state = 0
                i += 1
                continue
            i += 1
            while i < n:
                sc = text[i]
                if sc == "\\":
                    if i + 1 < n:
                        if text[i + 1] == "\n":
                            line += 1
                        i += 2
                    else:
                        i += 1
                    continue
                if sc == '"':
                    i += 1
                    break
                if sc == "\n":
                    line += 1
                i += 1
            reset_adjacency()
            prev_expr_end = True
            expect_interp_quote = False
            opt_state = 0
            continue

        # Character literal `'a'`, `'\''`, `'\x22'`, `'\u0022'`, `'«'`, ...
        # Non-char `'` (such as proof indexing `arr[i]'h`) advances by 1.
        if ch == "'":
            expect_interp_quote = False
            opt_state = 0
            if i + 1 < n and text[i + 1] == "\\":
                if (
                    i + 5 < n
                    and text[i + 2] == "x"
                    and text[i + 3] in _HEX_CHARS
                    and text[i + 4] in _HEX_CHARS
                    and text[i + 5] == "'"
                ):
                    i += 6
                    reset_adjacency()
                    prev_expr_end = True
                    continue
                if (
                    i + 7 < n
                    and text[i + 2] == "u"
                    and all(text[i + 3 + k] in _HEX_CHARS for k in range(4))
                    and text[i + 7] == "'"
                ):
                    i += 8
                    reset_adjacency()
                    prev_expr_end = True
                    continue
                if i + 3 < n and text[i + 2] != "\n" and text[i + 3] == "'":
                    i += 4
                    reset_adjacency()
                    prev_expr_end = True
                    continue
            elif i + 2 < n and text[i + 1] not in ("\n", "'") and text[i + 2] == "'":
                i += 3
                reset_adjacency()
                prev_expr_end = True
                continue
            reset_adjacency()
            i += 1
            continue

        # Dotted identifier / keyword / guillemet-escaped name.
        if ch == "«" or _is_ident_first(ch):
            tok_line = line
            parts: list[tuple[str, bool]] = []
            while True:
                if i < n and text[i] == "«":
                    end = text.find("»", i + 1)
                    if end == -1:
                        parts.append((text[i + 1 :], True))
                        line += text.count("\n", i + 1)
                        i = n
                        break
                    part = text[i + 1 : end]
                    line += part.count("\n")
                    parts.append((part, True))
                    i = end + 1
                elif i < n and (_is_ident_first(text[i]) or (parts and text[i].isdigit())):
                    start = i
                    i += 1
                    while i < n and _is_ident_rest(text[i]):
                        i += 1
                    parts.append((text[start:i], False))
                else:
                    break
                if i < n and text[i] == ".":
                    nxt = i + 1
                    if nxt < n and (
                        text[nxt] == "«" or _is_ident_first(text[nxt]) or text[nxt].isdigit()
                    ):
                        i = nxt
                        continue
                break

            is_single_bare = len(parts) == 1 and not parts[0][1]
            single_text = parts[0][0] if is_single_bare else ""
            canonical = ".".join(part for part, _ in parts)

            if (
                is_single_bare
                and single_text == "axiom"
                and not leading_dot
                and not leading_backtick
                and not leading_qmark
            ):
                hits.append(_format_hit(path_label, tok_line, "forbidden `axiom` declaration", lines))

            if (
                is_single_bare
                and single_text == "admit"
                and not leading_backtick
                and not leading_qmark
                and not (leading_dot and dot_after_expr)
            ):
                hits.append(_format_hit(path_label, tok_line, "forbidden `admit` tactic", lines))

            # Advance `set_option` tracker.
            is_bare_set_option = (
                is_single_bare
                and single_text == "set_option"
                and not leading_dot
                and not leading_backtick
                and not leading_qmark
            )
            if opt_state == 1:
                if is_bare_set_option:
                    opt_start_line = tok_line
                elif not leading_dot and not leading_backtick and not leading_qmark:
                    opt_name = canonical
                    opt_state = 2
                else:
                    opt_state = 0
            elif opt_state == 2:
                forbidden_val = FORBIDDEN_SET_OPTIONS.get(opt_name)
                if (
                    forbidden_val is not None
                    and is_single_bare
                    and single_text == forbidden_val
                    and not leading_dot
                    and not leading_backtick
                    and not leading_qmark
                ):
                    hits.append(
                        _format_hit(
                            path_label,
                            opt_start_line,
                            f"forbidden `set_option {opt_name} {forbidden_val}`",
                            lines,
                        )
                    )
                if is_bare_set_option:
                    opt_state = 1
                    opt_start_line = tok_line
                else:
                    opt_state = 0
            else:
                if is_bare_set_option:
                    opt_state = 1
                    opt_start_line = tok_line

            expect_interp_quote = (
                is_single_bare
                and single_text in _INTERP_PREFIXES
                and not leading_dot
                and not leading_backtick
                and not leading_qmark
            )
            reset_adjacency()
            prev_expr_end = True
            continue

        # Numeric literal.
        if ch.isdigit():
            i += 1
            while i < n and (text[i].isalnum() or text[i] == "_"):
                i += 1
            reset_adjacency()
            prev_expr_end = True
            expect_interp_quote = False
            opt_state = 0
            continue

        # Punctuation and operators.
        expect_interp_quote = False
        opt_state = 0

        if ch == ".":
            was_expr_end = prev_expr_end
            reset_adjacency()
            leading_dot = True
            dot_after_expr = was_expr_end
            i += 1
            continue

        if ch == "`":
            reset_adjacency()
            leading_backtick = True
            i += 1
            continue

        if ch == "?":
            reset_adjacency()
            leading_qmark = True
            i += 1
            continue

        if ch == "{":
            if interp_stack:
                interp_stack[-1] += 1
            reset_adjacency()
            i += 1
            continue

        if ch == "}":
            if interp_stack:
                if interp_stack[-1] > 0:
                    interp_stack[-1] -= 1
                    reset_adjacency()
                    prev_expr_end = True
                else:
                    interp_stack.pop()
                    in_interp_text = True
                    reset_adjacency()
            else:
                reset_adjacency()
                prev_expr_end = True
            i += 1
            continue

        if ch in ")]":
            reset_adjacency()
            prev_expr_end = True
            i += 1
            continue

        reset_adjacency()
        i += 1

    return hits


def _normalize_option_value(val: Any) -> str | None:
    if isinstance(val, bool):
        return "true" if val else "false"
    if isinstance(val, str):
        return val.strip()
    return None


def _flatten_lean_options(table: dict[str, Any], prefix: str = "") -> list[tuple[str, Any]]:
    items: list[tuple[str, Any]] = []
    for raw_key, value in table.items():
        key = f"{prefix}.{raw_key}" if prefix else raw_key
        if isinstance(value, dict):
            items.extend(_flatten_lean_options(value, key))
        else:
            items.append((key, value))
    return items


def _decode_lean_options(lean_opts: Any) -> list[tuple[str, Any]]:
    """Mirror `Lake.decodeLeanOptions` (`Lake/Load/Toml.lean`).

    Supports both:
    - TOML tables (`[leanOptions]`, `[leanOptions.weak]`, inline `{ ... }`),
      recursively flattening nested tables with `.`-joined keys; and
    - TOML arrays (`leanOptions = [[name, value], ...]`, `[[leanOptions]]`
      tables with `name` and `value` keys).
    """
    if isinstance(lean_opts, dict):
        return _flatten_lean_options(lean_opts)
    if isinstance(lean_opts, list):
        items: list[tuple[str, Any]] = []
        for entry in lean_opts:
            if isinstance(entry, list) and len(entry) == 2 and isinstance(entry[0], str):
                items.append((entry[0], entry[1]))
            elif (
                isinstance(entry, dict)
                and isinstance(entry.get("name"), str)
                and "value" in entry
            ):
                items.append((entry["name"], entry["value"]))
        return items
    return []


def _strip_weak_prefix(name: str) -> str:
    """Mirror `Lean.Language.Lean.reparseOptions` (`name.replacePrefix `weak Name.anonymous`)."""
    if name.startswith("weak."):
        return name[len("weak.") :]
    return name


# Short flags from Lean 4.36.0's `getopt_long` optstring
# (`PdD:o:i:b:c:C:qgvVht:012j:012rR:M:012T:012ap:eE:Y:Z:H:s:012`).
_LEAN_NOARG_SHORT_FLAGS = frozenset("adeghqvPV")
_LEAN_ARG_SHORT_FLAGS = frozenset("bcCijopstEHMRTYZ")


def _check_lean_args(args: Any, source_label: str, hits: list[str]) -> None:
    if isinstance(args, str):
        arg_list = [args]
    elif isinstance(args, list):
        arg_list = [a for a in args if isinstance(a, str)]
    else:
        return

    idx = 0
    while idx < len(arg_list):
        arg = arg_list[idx]
        spec: str | None = None
        if arg.startswith("-") and not arg.startswith("--") and len(arg) >= 2:
            pos = 1
            while pos < len(arg) and arg[pos] in _LEAN_NOARG_SHORT_FLAGS:
                pos += 1
            if pos < len(arg) and arg[pos] == "D":
                if pos + 1 < len(arg):
                    spec = arg[pos + 1 :]
                    idx += 1
                elif idx + 1 < len(arg_list):
                    spec = arg_list[idx + 1]
                    idx += 2
                else:
                    idx += 1
                    continue
            elif pos < len(arg) and arg[pos] in _LEAN_ARG_SHORT_FLAGS:
                idx += 2 if pos + 1 == len(arg) and idx + 1 < len(arg_list) else 1
                continue
            else:
                idx += 1
                continue
        else:
            idx += 1
            continue

        if "=" not in spec:
            continue
        raw_name, raw_val = spec.split("=", 1)
        clean_name = raw_name.strip().replace("«", "").replace("»", "")
        lookup_name = _strip_weak_prefix(clean_name)
        val = raw_val.strip()
        forbidden_val = FORBIDDEN_SET_OPTIONS.get(lookup_name)
        if forbidden_val is not None and val == forbidden_val:
            hits.append(
                f"{source_label}: forbidden Lean CLI override `-D{clean_name}={forbidden_val}`"
            )


def scan_lakefile(lakefile_path: Path, path_label: str) -> list[str]:
    """Check `lakefile.toml` `leanOptions` and `moreLeanArgs`/`weakLeanArgs`."""
    with lakefile_path.open("rb") as fh:
        data = tomllib.load(fh)

    hits: list[str] = []

    def inspect_table(tbl: dict[str, Any], scope: str) -> None:
        lean_opts = tbl.get("leanOptions")
        for opt_name, raw_val in _decode_lean_options(lean_opts):
            clean_name = opt_name.strip().replace("«", "").replace("»", "")
            lookup_name = _strip_weak_prefix(clean_name)
            val = _normalize_option_value(raw_val)
            forbidden_val = FORBIDDEN_SET_OPTIONS.get(lookup_name)
            if forbidden_val is not None and val == forbidden_val:
                hits.append(
                    f"{path_label} ({scope}): forbidden leanOptions entry "
                    f"`{clean_name} = {forbidden_val}`"
                )
        for field in ("moreLeanArgs", "weakLeanArgs"):
            if field in tbl:
                _check_lean_args(tbl[field], f"{path_label} ({scope} {field})", hits)

    inspect_table(data, "package")
    for section in ("lean_lib", "lean_exe"):
        entries = data.get(section, [])
        if isinstance(entries, list):
            for entry in entries:
                if isinstance(entry, dict):
                    name = entry.get("name", "<unnamed>")
                    inspect_table(entry, f"{section} '{name}'")

    return hits


def check_soundness(
    target_dir: Path,
    lakefile_path: Path | None = None,
    root_dir: Path | None = None,
) -> list[str]:
    hits: list[str] = []
    if not target_dir.is_dir():
        raise FileNotFoundError(f"target directory does not exist: {target_dir}")

    for path in sorted(target_dir.rglob("*.lean")):
        if root_dir is not None:
            try:
                label = path.relative_to(root_dir).as_posix()
            except ValueError:
                label = path.as_posix()
        else:
            label = path.as_posix()
        text = path.read_text(encoding="utf-8")
        hits.extend(scan_lean_text(text, label))

    if lakefile_path is not None:
        if not lakefile_path.is_file():
            raise FileNotFoundError(f"lakefile does not exist: {lakefile_path}")
        if root_dir is not None:
            try:
                lf_label = lakefile_path.relative_to(root_dir).as_posix()
            except ValueError:
                lf_label = lakefile_path.as_posix()
        else:
            lf_label = lakefile_path.as_posix()
        hits.extend(scan_lakefile(lakefile_path, lf_label))

    return hits


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify zero bare axiom/admit declarations and no soundness-weakening Lean options."
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=Path("."),
        help="Repository root directory (default: current directory)",
    )
    parser.add_argument(
        "--dir",
        type=Path,
        default=Path("Mtg"),
        help="Directory of .lean sources to scan, relative to --root unless absolute (default: Mtg)",
    )
    parser.add_argument(
        "--lakefile",
        type=Path,
        default=Path("lakefile.toml"),
        help="Path to lakefile.toml relative to --root unless absolute (default: lakefile.toml)",
    )
    parser.add_argument(
        "--no-lakefile",
        action="store_true",
        help="Skip scanning lakefile.toml.",
    )
    args = parser.parse_args(argv)

    root_dir = args.root
    target_dir = args.dir if args.dir.is_absolute() else root_dir / args.dir
    lakefile_path: Path | None
    if args.no_lakefile:
        lakefile_path = None
    else:
        lakefile_path = (
            args.lakefile if args.lakefile.is_absolute() else root_dir / args.lakefile
        )

    try:
        hits = check_soundness(target_dir, lakefile_path=lakefile_path, root_dir=root_dir)
    except Exception as exc:
        print(f"::error::scripts/check-lean-soundness.py failed: {exc}", file=sys.stderr)
        return 1

    if hits:
        print(
            "::error::Soundness guard failed: forbidden axiom/admit or warning-suppression "
            "option(s) found. See AGENTS.md.",
            file=sys.stderr,
        )
        for hit in hits:
            print(hit, file=sys.stderr)
        return 1

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
