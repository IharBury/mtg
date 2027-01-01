#!/usr/bin/env python3
"""
Extract minimal compiler-specialized `l_*` helper definitions from Lean's
`stage0/stdlib/{Std,Lean}` C files for standalone WebAssembly linking.

Why this exists:
When any Lean module transitively imports `Lean.*` (for example via a
compile-time `deriving` handler like `Mtg.Engine.Card.TextChangeDerive`), Lean's
specializer may reuse polymorphic `Init`/`Std` specializations (such as
`Array.contains` or `Option.beq`) whose C bodies happen to live inside
`stage0/stdlib/Lean/*.c` or `stage0/stdlib/Std/*.c`. Rather than linking the
entire multi-hundred-megabyte `libLean` compiler into the browser WASM binary,
this script inspects the exact unresolved `l_*` symbols from the compiled `.o`
files and extracts only those exact upstream Lean C definitions (plus their
transitive dependencies) into a tiny standalone C compilation unit.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import sys
from collections import defaultdict


IDENT_RE = re.compile(r"\b([A-Za-z_][A-Za-z0-9_]*)\b")
FUNC_DEF_RE = re.compile(
    r"^(?:LEAN_EXPORT\s+|static\s+)?[A-Za-z_][A-Za-z0-9_\s\*]*?\b([A-Za-z_][A-Za-z0-9_]*)\s*\([^;]*\)\s*\{\s*$"
)
FUNC_DECL_RE = re.compile(
    r"^(?:extern\s+|LEAN_EXPORT\s+|static\s+)?[A-Za-z_][A-Za-z0-9_\s\*]*?\b([A-Za-z_][A-Za-z0-9_]*)\s*\([^;]*\)\s*;\s*$"
)
VAR_DEF_RE = re.compile(
    r"^(?:static\s+|LEAN_EXPORT\s+)(?:const\s+)?[A-Za-z_][A-Za-z0-9_\s\*]*?\b([A-Za-z_][A-Za-z0-9_]*)\s*(?:=|;)"
)
VAR_DECL_RE = re.compile(
    r"^extern\s+(?:const\s+)?[A-Za-z_][A-Za-z0-9_\s\*]*?\b([A-Za-z_][A-Za-z0-9_]*)\s*;\s*$"
)


def strip_c_strings_and_comments(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    while i < n:
        c = text[i]
        if c == '"':
            i += 1
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            out.append(" ")
        elif c == "'":
            i += 1
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    i += 2
                elif text[i] == "'":
                    i += 1
                    break
                else:
                    i += 1
            out.append(" ")
        elif c == "/" and i + 1 < n and text[i + 1] == "/":
            nl = text.find("\n", i)
            i = n if nl == -1 else nl
        elif c == "/" and i + 1 < n and text[i + 1] == "*":
            end = text.find("*/", i + 2)
            i = n if end == -1 else end + 2
        else:
            out.append(c)
            i += 1
    return "".join(out)


def brace_delta(line: str) -> int:
    clean = strip_c_strings_and_comments(line)
    return clean.count("{") - clean.count("}")


def collect_nm_symbols(nm_bin: str, files: list[str]) -> tuple[set[str], set[str]]:
    defined: set[str] = set()
    undef: set[str] = set()
    # Batch calls to avoid command-line length limits.
    batch_size = 128
    for i in range(0, len(files), batch_size):
        batch = files[i : i + batch_size]
        proc = subprocess.run(
            [nm_bin, "--no-sort", "-P", *batch],
            capture_output=True,
            text=True,
            check=True,
        )
        for line in proc.stdout.splitlines():
            parts = line.split()
            if len(parts) < 2:
                continue
            # -P format: <sym> <type> [addr] [size] (header lines end with ':')
            if parts[0].endswith(":"):
                continue
            sym, stype = parts[0], parts[1]
            if stype == "U":
                undef.add(sym)
            elif stype in {"T", "t", "D", "d", "R", "r", "B", "b", "W", "w", "V", "v", "C"}:
                defined.add(sym)
    return defined, undef


class ParsedCFile:
    def __init__(self, path: pathlib.Path):
        self.path = path
        self.defs: dict[str, tuple[str, str, int]] = {}  # sym -> (kind: 'var'|'func', code, order)
        self.decls: dict[str, str] = {}  # sym -> forward/extern declaration line
        self._parse()

    def _parse(self) -> None:
        lines = self.path.read_text(errors="ignore").splitlines(keepends=True)
        i = 0
        n = len(lines)
        order = 0
        while i < n:
            line = lines[i]
            stripped = line.strip()
            if (
                not stripped
                or stripped.startswith("#")
                or stripped.startswith("//")
                or stripped.startswith("/*")
                or stripped.startswith('extern "C"')
                or stripped in {"{", "}"}
            ):
                i += 1
                continue

            m_fdef = FUNC_DEF_RE.match(stripped)
            if m_fdef:
                sym = m_fdef.group(1)
                buf = [line]
                depth = brace_delta(line)
                i += 1
                while i < n and depth > 0:
                    buf.append(lines[i])
                    depth += brace_delta(lines[i])
                    i += 1
                self.defs[sym] = ("func", "".join(buf), order)
                order += 1
                continue

            m_fdecl = FUNC_DECL_RE.match(stripped)
            if m_fdecl:
                sym = m_fdecl.group(1)
                if sym not in self.decls:
                    self.decls[sym] = line
                i += 1
                continue

            m_vdecl = VAR_DECL_RE.match(stripped)
            if m_vdecl:
                sym = m_vdecl.group(1)
                if sym not in self.decls:
                    self.decls[sym] = line
                i += 1
                continue

            m_vdef = VAR_DEF_RE.match(stripped)
            if m_vdef:
                sym = m_vdef.group(1)
                buf = [line]
                depth = brace_delta(line)
                i += 1
                while i < n and (depth > 0 or not buf[-1].rstrip().endswith(";")):
                    buf.append(lines[i])
                    depth += brace_delta(lines[i])
                    i += 1
                self.defs[sym] = ("var", "".join(buf), order)
                order += 1
                continue

            i += 1


def find_defining_files(stdlib_dir: pathlib.Path, syms: set[str]) -> dict[str, pathlib.Path]:
    """Use ripgrep (or Python fallback) to locate which stage0/stdlib C file defines each symbol."""
    found: dict[str, pathlib.Path] = {}
    if not syms:
        return found
    roots = [str(p) for p in (stdlib_dir / "Std", stdlib_dir / "Lean") if p.exists()]
    if not roots:
        return found

    # Search for lines defining each symbol via rg with fixed-string patterns.
    patterns = []
    for s in sorted(syms):
        patterns.append(f"{s}(")
        patterns.append(f"{s} =")
        patterns.append(f"{s};")

    cmd = ["rg", "-n", "--no-heading", "-F"]
    for pat in patterns:
        cmd.extend(["-e", pat])
    cmd.extend(roots)

    proc = subprocess.run(cmd, capture_output=True, text=True)
    # rg returns 1 if no match, 0 if match
    if proc.returncode not in (0, 1):
        raise RuntimeError(f"rg failed: {proc.stderr}")

    for line in proc.stdout.splitlines():
        # path:lineno:content
        try:
            fpath, _lineno, content = line.split(":", 2)
        except ValueError:
            continue
        cs = content.strip()
        m = FUNC_DEF_RE.match(cs) or VAR_DEF_RE.match(cs)
        if m:
            sym = m.group(1)
            if sym in syms and sym not in found:
                found[sym] = pathlib.Path(fpath)
    return found


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--obj-list", required=True)
    ap.add_argument("--archive", action="append", default=[])
    ap.add_argument("--stdlib-dir", required=True)
    ap.add_argument("--nm", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    obj_files = [
        line.strip()
        for line in pathlib.Path(args.obj_list).read_text().splitlines()
        if line.strip()
    ]
    stdlib_dir = pathlib.Path(args.stdlib_dir)
    out_path = pathlib.Path(args.out)

    obj_def, obj_undef = collect_nm_symbols(args.nm, obj_files)
    arch_def, _arch_undef = collect_nm_symbols(args.nm, args.archive)
    already_defined = obj_def | arch_def

    missing = {
        s
        for s in (obj_undef - already_defined)
        if s.startswith(("l_", "lp_"))
    }

    if not missing:
        out_path.write_text("/* No extra Lean stdlib specialization helpers required. */\n")
        print("    No extra specialization helpers needed.")
        return 0

    print(f"    Resolving {len(missing)} Lean/Std specialized symbol(s)...")

    parsed_cache: dict[pathlib.Path, ParsedCFile] = {}

    def get_parsed(p: pathlib.Path) -> ParsedCFile:
        if p not in parsed_cache:
            parsed_cache[p] = ParsedCFile(p)
        return parsed_cache[p]

    extracted: dict[str, tuple[pathlib.Path, str, str, int]] = {}  # sym -> (file, kind, code, order)
    ext_decls: dict[str, str] = {}
    queue: list[tuple[str, pathlib.Path | None]] = [(s, None) for s in sorted(missing)]
    seen_queued: set[str] = set(missing)

    while queue:
        # Resolve any symbols not found in their preferred local file in one rg batch
        need_global: set[str] = set()
        next_batch: list[tuple[str, pathlib.Path | None]] = []
        while queue:
            sym, pref_file = queue.pop(0)
            if sym in extracted or sym in already_defined:
                continue
            if pref_file is not None:
                pf = get_parsed(pref_file)
                if sym in pf.defs:
                    next_batch.append((sym, pref_file))
                    continue
            need_global.add(sym)
            next_batch.append((sym, None))

        global_map = find_defining_files(stdlib_dir, need_global) if need_global else {}

        for sym, pref_file in next_batch:
            if sym in extracted or sym in already_defined:
                continue
            target_file = pref_file if pref_file is not None else global_map.get(sym)
            if target_file is None:
                print(f"Warning: could not locate definition for symbol: {sym}", file=sys.stderr)
                continue
            pf = get_parsed(target_file)
            if sym not in pf.defs:
                print(f"Warning: {sym} not parsed in {target_file}", file=sys.stderr)
                continue
            kind, code, order = pf.defs[sym]
            extracted[sym] = (target_file, kind, code, order)

            # Inspect all identifiers referenced inside this definition
            clean_code = strip_c_strings_and_comments(code)
            refs = set(IDENT_RE.findall(clean_code))
            for ref in refs:
                if ref == sym:
                    continue
                if ref in pf.decls and ref not in ext_decls:
                    ext_decls[ref] = pf.decls[ref]
                if ref in pf.defs:
                    if ref not in extracted and ref not in already_defined and ref not in seen_queued:
                        seen_queued.add(ref)
                        queue.append((ref, target_file))
                elif ref.startswith(("l_", "lp_")):
                    if ref not in extracted and ref not in already_defined and ref not in seen_queued:
                        seen_queued.add(ref)
                        queue.append((ref, None))

    # Build output C unit
    out_lines = [
        "/* Auto-generated by scripts/extract-lean-spec-helpers.py */",
        "#include <lean/lean.h>",
        "#include <stdint.h>",
        "#include <string.h>",
        "#include <math.h>",
        "#if defined(__clang__)",
        "#pragma clang diagnostic ignored \"-Wunused-parameter\"",
        "#pragma clang diagnostic ignored \"-Wunused-label\"",
        "#pragma clang diagnostic ignored \"-Wunused-variable\"",
        "#pragma clang diagnostic ignored \"-Wunused-function\"",
        "#endif",
        "",
    ]

    # 1. External declarations for symbols NOT defined in this file
    out_lines.append("/* External declarations */")
    for sym in sorted(ext_decls):
        if sym in extracted:
            continue
        decl = ext_decls[sym].strip()
        # Strip LEAN_EXPORT from forward declarations of external symbols
        if decl.startswith("LEAN_EXPORT "):
            decl = "extern " + decl[len("LEAN_EXPORT ") :]
        elif not decl.startswith(("extern ", "static ")):
            decl = "extern " + decl
        out_lines.append(decl)
    out_lines.append("")

    # 2. Forward declarations for extracted functions
    out_lines.append("/* Forward declarations for extracted helpers */")
    for sym, (fpath, kind, code, _order) in sorted(extracted.items()):
        if kind == "func":
            first_line = code.splitlines()[0].rstrip()
            if first_line.endswith("{"):
                out_lines.append(first_line[:-1].rstrip() + ";")
    out_lines.append("")

    # 3. Extracted static/data definitions (preserve per-file declaration order)
    var_items = [
        (str(fpath), order, sym, code)
        for sym, (fpath, kind, code, order) in extracted.items()
        if kind == "var"
    ]
    var_items.sort(key=lambda x: (x[0], x[1]))
    if var_items:
        out_lines.append("/* Static data & closures */")
        for _fp, _ord, _sym, code in var_items:
            out_lines.append(code.rstrip())
        out_lines.append("")

    # 4. Extracted function definitions
    func_items = [
        (str(fpath), order, sym, code)
        for sym, (fpath, kind, code, order) in extracted.items()
        if kind == "func"
    ]
    func_items.sort(key=lambda x: (x[0], x[1]))
    out_lines.append("/* Specialized function definitions */")
    for _fp, _ord, _sym, code in func_items:
        out_lines.append(code.rstrip())
        out_lines.append("")

    out_path.write_text("\n".join(out_lines) + "\n")
    print(f"    Extracted {len(var_items)} static data item(s) and {len(func_items)} helper function(s) -> {out_path.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
