#!/usr/bin/env python3
"""Static pre-build guard for Windows-safe Lake shared-library load order.

On Windows (`linkDeps := Platform.isWindows`), Lake links every cross-library
`:shared` dependency into each shared library's PE Import Directory. During
`lake build`, Lake's `computeModuleDeps` partitions `mkLoadOrder` into separate
`setup.dynlibs` (`isPlugin = false`) and `setup.plugins` (`isPlugin = true`)
arrays, and Lean loads all `setup.dynlibs` before any `setup.plugins` without
putting `.lake/build/lib` on `PATH`. Consequently, any reachable `:shared`
`dynlib` that depends directly or transitively on a `:shared` `plugin` fails
`LoadLibrary` with Win32 error 126 (`ERROR_MOD_NOT_FOUND`).

This script mirrors Lake's `lakefile.toml` defaults, `LeanLib.isPlugin`,
`Package.findModule?`, `LeanLib.recCollectLocalModules`, `LeanLib.recBuildShared`,
and Lean 4's `parseImports'` header grammar to catch violations before
invoking `lake build`.
"""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
from pathlib import Path
import sys
import tomllib
from typing import Iterable, Iterator


LeanName = tuple[str, ...]


@dataclass(frozen=True)
class Glob:
    kind: str  # "one" | "submodules" | "andSubmodules"
    name: LeanName

    def matches(self, mod: LeanName) -> bool:
        if self.kind == "one":
            return mod == self.name
        if self.kind == "submodules":
            return is_prefix(self.name, mod) and mod != self.name
        if self.kind == "andSubmodules":
            return is_prefix(self.name, mod)
        raise ValueError(f"unknown glob kind: {self.kind}")

    def format(self) -> str:
        base = format_name(self.name)
        if self.kind == "one":
            return base
        if self.kind == "submodules":
            return f"{base}.+"
        if self.kind == "andSubmodules":
            return f"{base}.*"
        return base


@dataclass(frozen=True)
class LeanLib:
    name: LeanName
    src_dir: Path
    roots: tuple[LeanName, ...]
    globs: tuple[Glob, ...]
    explicit_globs: bool
    precompile_modules: bool
    precompile_library: bool
    should_precompile: bool
    precompile_imports: bool
    lib_prefix_on_windows: bool
    windows_lib_name: str
    is_plugin: bool


def is_prefix(prefix: LeanName, name: LeanName) -> bool:
    return len(prefix) <= len(name) and name[: len(prefix)] == prefix


def format_name(name: LeanName) -> str:
    return ".".join(name)


def _is_ascii_alnum(ch: str) -> bool:
    return ("a" <= ch <= "z") or ("A" <= ch <= "Z") or ("0" <= ch <= "9")


def _is_lower_hex(ch: str) -> bool:
    return ("0" <= ch <= "9") or ("a" <= ch <= "f")


def mangle_str(s: str) -> str:
    """Mirror `String.Internal.mangle` in `Lean/Compiler/NameMangling.lean`."""
    out: list[str] = []
    for ch in s:
        if _is_ascii_alnum(ch):
            out.append(ch)
        elif ch == "_":
            out.append("__")
        else:
            code = ord(ch)
            if code < 0x100:
                out.append(f"_x{code:02x}")
            elif code < 0x10000:
                out.append(f"_u{code:04x}")
            else:
                out.append(f"_U{code:08x}")
    return "".join(out)


def _check_lower_hex(count: int, s: str, pos: int) -> bool:
    if pos + count > len(s):
        return False
    return all(_is_lower_hex(s[pos + i]) for i in range(count))


def _check_disambiguation(s: str) -> bool:
    """Mirror `Lean.checkDisambiguation` in `Lean/Compiler/NameMangling.lean`."""
    pos = 0
    n = len(s)
    while pos < n and s[pos] == "_":
        pos += 1
    if pos == n:
        return True
    ch = s[pos]
    if ch == "x":
        return _check_lower_hex(2, s, pos + 1)
    if ch == "u":
        return _check_lower_hex(4, s, pos + 1)
    if ch == "U":
        return _check_lower_hex(8, s, pos + 1)
    return "0" <= ch <= "9"


def _need_disambiguation(prev_last: str, next_mangled: str) -> bool:
    return prev_last.endswith("_") or _check_disambiguation(next_mangled)


def mangle_name_aux(name: LeanName) -> str:
    """Mirror `Lean.Name.mangleAux` in `Lean/Compiler/NameMangling.lean`."""
    if not name:
        return ""
    acc = ""
    prev_last: str | None = None
    for part in name:
        m = mangle_str(part)
        if prev_last is None:
            acc = f"00{m}" if _check_disambiguation(m) else m
        else:
            sep = "_00" if _need_disambiguation(prev_last, m) else "_"
            acc = f"{acc}{sep}{m}"
        prev_last = part
    return acc


def mk_module_initialization_stem(name: LeanName, pkg_id: str | None) -> str:
    """Mirror `Lean.mkModuleInitializationStem` in `Lean/Compiler/NameMangling.lean`."""
    pre = "" if pkg_id is None else f"{mangle_str(pkg_id)}_"
    return f"{pre}{mangle_name_aux(name)}"


def parse_lean_name(raw: str) -> LeanName:
    """Parse a dotted Lean name, supporting guillemet-escaped components."""
    if not raw:
        raise ValueError("empty Lean name")
    parts: list[str] = []
    i = 0
    n = len(raw)
    while i < n:
        if raw[i] == "«":
            end = raw.find("»", i + 1)
            if end == -1:
                raise ValueError(f"unclosed guillemet in Lean name: {raw!r}")
            part = raw[i + 1 : end]
            if not part:
                raise ValueError(f"empty guillemet component in Lean name: {raw!r}")
            parts.append(part)
            i = end + 1
        else:
            start = i
            while i < n and raw[i] != ".":
                if raw[i] in ("«", "»"):
                    raise ValueError(f"unexpected guillemet in Lean name: {raw!r}")
                i += 1
            part = raw[start:i]
            if not part:
                raise ValueError(f"empty component in Lean name: {raw!r}")
            parts.append(part)
        if i < n:
            if raw[i] != ".":
                raise ValueError(f"expected '.' in Lean name: {raw!r}")
            i += 1
            if i == n:
                raise ValueError(f"trailing '.' in Lean name: {raw!r}")
    return tuple(parts)


def parse_glob(raw: str) -> Glob:
    """Mirror `Lake.Glob.ofString?` in `Lake/Load/Toml.lean`."""
    if not raw:
        raise ValueError("empty glob")
    if raw.endswith(".+") and not raw.endswith("»"):
        return Glob("submodules", parse_lean_name(raw[:-2]))
    if raw.endswith(".*") and not raw.endswith("»"):
        return Glob("andSubmodules", parse_lean_name(raw[:-2]))
    return Glob("one", parse_lean_name(raw))


def _decode_str_list(value: object, field_name: str, lib_label: str) -> list[str]:
    if isinstance(value, str):
        return [value]
    if isinstance(value, list) and all(isinstance(item, str) for item in value):
        return list(value)
    raise ValueError(f"{lib_label}: expected string or list of strings for '{field_name}'")


def _is_ident_first(ch: str) -> bool:
    return ch == "_" or ch.isalpha()


def _is_ident_rest(ch: str) -> bool:
    return ch in "_'?!" or ch.isalnum()


def _iter_header_tokens(text: str) -> Iterator[tuple[str, LeanName | str]]:
    """Tokenize only the leading Lean 4 module header, skipping comments."""
    if text.startswith("\ufeff"):
        text = text[1:]
    n = len(text)
    i = 0
    while i < n:
        # Skip whitespace
        while i < n and text[i] in " \t\r\n":
            i += 1
        if i >= n:
            return
        # Line comment `-- ...`
        if text[i : i + 2] == "--":
            nl = text.find("\n", i + 2)
            if nl == -1:
                return
            i = nl + 1
            continue
        # Nested block/doc comment `/- ... -/`
        if text[i : i + 2] == "/-":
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
                    i += 1
            continue
        # Lean dotted identifier / keyword
        if text[i] == "«" or _is_ident_first(text[i]):
            parts: list[str] = []
            while True:
                if i < n and text[i] == "«":
                    end = text.find("»", i + 1)
                    if end == -1:
                        yield ("OTHER", text[i:])
                        return
                    parts.append(text[i + 1 : end])
                    i = end + 1
                elif i < n and (_is_ident_first(text[i]) or (parts and text[i].isdigit())):
                    start = i
                    i += 1
                    while i < n and _is_ident_rest(text[i]):
                        i += 1
                    parts.append(text[start:i])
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
            yield ("NAME", tuple(parts))
            continue
        # Any other token marks the end of the module header.
        yield ("OTHER", text[i])
        return


def parse_lean_imports(text: str) -> list[LeanName]:
    """Parse Lean 4 header imports, matching `Lean.parseImports'`."""
    tok_iter = _iter_header_tokens(text)
    buf: deque[tuple[str, LeanName | str]] = deque()

    def peek(offset: int) -> tuple[str, LeanName | str] | None:
        while len(buf) <= offset:
            try:
                buf.append(next(tok_iter))
            except StopIteration:
                return None
        return buf[offset]

    def consume() -> tuple[str, LeanName | str]:
        if not buf:
            return next(tok_iter)
        return buf.popleft()

    def is_kw(tok: tuple[str, LeanName | str] | None, kw: str) -> bool:
        return tok is not None and tok[0] == "NAME" and tok[1] == (kw,)

    # Optional `module` and `prelude` header directives
    if is_kw(peek(0), "module"):
        consume()
    if is_kw(peek(0), "prelude"):
        consume()

    imports: list[LeanName] = []
    while True:
        k = 0
        if is_kw(peek(k), "public") or is_kw(peek(k), "private"):
            k += 1
        if is_kw(peek(k), "meta"):
            k += 1
        if not is_kw(peek(k), "import"):
            break
        for _ in range(k + 1):
            consume()
        if is_kw(peek(0), "all"):
            nxt = peek(1)
            if nxt is not None and nxt[0] == "NAME":
                consume()
        mod_tok = peek(0)
        if mod_tok is None or mod_tok[0] != "NAME":
            break
        consume()
        assert isinstance(mod_tok[1], tuple)
        imports.append(mod_tok[1])

    return imports


def mod_to_file_path(src_dir: Path, mod: LeanName) -> Path:
    return src_dir.joinpath(*mod[:-1], f"{mod[-1]}.lean")


def is_buildable_module(lib: LeanLib, mod: LeanName) -> bool:
    """Mirror `LeanLibConfig.isBuildableModule` in `Lake/Config/LeanLibConfig.lean`."""
    if any(g.matches(mod) for g in lib.globs):
        return True
    return any(
        is_prefix(r, mod) and any(g.matches(r) for g in lib.globs)
        for r in lib.roots
    )


def load_lakefile(lakefile_path: Path, root_dir: Path) -> tuple[str | None, list[LeanLib]]:
    with lakefile_path.open("rb") as fh:
        data = tomllib.load(fh)

    pkg_name = data.get("name")
    if not isinstance(pkg_name, str) or not pkg_name:
        raise ValueError(f"{lakefile_path}: missing or invalid package 'name'")

    bootstrap = bool(data.get("bootstrap", False))
    pkg_id = None if bootstrap else pkg_name
    pkg_src_dir = Path(data.get("srcDir", "."))
    pkg_precompile_modules = bool(data.get("precompileModules", False))
    pkg_precompile_imports = bool(data.get("precompileImports", False))
    pkg_lib_prefix_on_windows = bool(data.get("libPrefixOnWindows", False))

    raw_libs = data.get("lean_lib", [])
    if not isinstance(raw_libs, list):
        raise ValueError(f"{lakefile_path}: 'lean_lib' must be an array of tables")

    libs: list[LeanLib] = []
    for idx, tbl in enumerate(raw_libs):
        if not isinstance(tbl, dict):
            raise ValueError(f"{lakefile_path}: lean_lib[{idx}] must be a table")
        raw_name = tbl.get("name")
        if not isinstance(raw_name, str) or not raw_name:
            raise ValueError(f"{lakefile_path}: lean_lib[{idx}] missing or invalid 'name'")
        name = parse_lean_name(raw_name)
        label = f"lean_lib '{raw_name}'"

        lib_src_rel = tbl.get("srcDir", ".")
        if not isinstance(lib_src_rel, str):
            raise ValueError(f"{label}: 'srcDir' must be a string")
        src_dir = root_dir / pkg_src_dir / Path(lib_src_rel)

        if "roots" in tbl:
            roots = tuple(
                parse_lean_name(r) for r in _decode_str_list(tbl["roots"], "roots", label)
            )
        else:
            roots = (name,)

        explicit_globs = "globs" in tbl
        if explicit_globs:
            globs = tuple(
                parse_glob(g) for g in _decode_str_list(tbl["globs"], "globs", label)
            )
        else:
            globs = tuple(Glob("one", r) for r in roots)

        precompile_modules = pkg_precompile_modules or bool(tbl.get("precompileModules", False))
        precompile_library = bool(tbl.get("precompileLibrary", False))
        should_precompile = precompile_modules or precompile_library
        precompile_imports = (
            precompile_modules
            or pkg_precompile_imports
            or bool(tbl.get("precompileImports", False))
        )
        lib_prefix_on_windows = pkg_lib_prefix_on_windows or bool(
            tbl.get("libPrefixOnWindows", False)
        )

        raw_lib_name = tbl.get("libName", "")
        if not isinstance(raw_lib_name, str):
            raise ValueError(f"{label}: 'libName' must be a string")
        base_lib_name = (
            mk_module_initialization_stem(name, pkg_id) if not raw_lib_name else raw_lib_name
        )
        windows_lib_name = f"lib{base_lib_name}" if lib_prefix_on_windows else base_lib_name

        is_plugin = (
            len(roots) == 1
            and windows_lib_name == mk_module_initialization_stem(roots[0], pkg_id)
        )

        libs.append(
            LeanLib(
                name=name,
                src_dir=src_dir,
                roots=roots,
                globs=globs,
                explicit_globs=explicit_globs,
                precompile_modules=precompile_modules,
                precompile_library=precompile_library,
                should_precompile=should_precompile,
                precompile_imports=precompile_imports,
                lib_prefix_on_windows=lib_prefix_on_windows,
                windows_lib_name=windows_lib_name,
                is_plugin=is_plugin,
            )
        )

    return pkg_id, libs


def _collect_dir_modules(base_dir: Path, prefix: LeanName) -> list[LeanName]:
    found: list[LeanName] = []

    def walk(cur_dir: Path, cur_prefix: LeanName) -> None:
        for entry in sorted(cur_dir.iterdir(), key=lambda p: p.name):
            if entry.is_dir():
                walk(entry, cur_prefix + (entry.name,))
            elif entry.is_file() and entry.suffix == ".lean":
                found.append(cur_prefix + (entry.stem,))

    walk(base_dir, prefix)
    return found


def expand_lib_globs(lib: LeanLib, errors: list[str]) -> list[LeanName]:
    """Mirror `LeanLib.getModuleArray` while checking glob hygiene."""
    modules: list[LeanName] = []
    seen: set[LeanName] = set()

    def push(mod: LeanName) -> None:
        if mod not in seen:
            seen.add(mod)
            modules.append(mod)

    for g in lib.globs:
        if g.kind == "one":
            mod_path = mod_to_file_path(lib.src_dir, g.name)
            if not mod_path.is_file():
                errors.append(
                    f"Hygiene error in [[lean_lib]] '{format_name(lib.name)}': "
                    f"glob '{g.format()}' does not resolve to an existing file ({mod_path})."
                )
            else:
                push(g.name)
        elif g.kind == "submodules":
            sub_dir = lib.src_dir.joinpath(*g.name)
            if not sub_dir.is_dir():
                errors.append(
                    f"Hygiene error in [[lean_lib]] '{format_name(lib.name)}': "
                    f"submodule glob '{g.format()}' directory does not exist ({sub_dir})."
                )
            else:
                for mod in _collect_dir_modules(sub_dir, g.name):
                    push(mod)
        elif g.kind == "andSubmodules":
            mod_path = mod_to_file_path(lib.src_dir, g.name)
            if not mod_path.is_file():
                errors.append(
                    f"Hygiene error in [[lean_lib]] '{format_name(lib.name)}': "
                    f"glob '{g.format()}' root file does not exist ({mod_path})."
                )
            else:
                push(g.name)
            sub_dir = lib.src_dir.joinpath(*g.name)
            if sub_dir.is_dir():
                for mod in _collect_dir_modules(sub_dir, g.name):
                    push(mod)
    return modules


def find_cycles(
    nodes: Iterable[LeanName], edges: dict[LeanName, dict[LeanName, list[LeanName]]]
) -> list[list[LeanName]]:
    """Find directed cycles among reachable `:shared` libraries."""
    node_set = set(nodes)
    state: dict[LeanName, int] = {}  # 0/absent=unvisited, 1=visiting, 2=done
    stack: list[LeanName] = []
    stack_pos: dict[LeanName, int] = {}
    cycles: list[list[LeanName]] = []
    seen_cycles: set[tuple[LeanName, ...]] = set()

    def dfs(u: LeanName) -> None:
        state[u] = 1
        stack_pos[u] = len(stack)
        stack.append(u)
        for v in edges.get(u, ()):
            if v not in node_set:
                continue
            v_state = state.get(v, 0)
            if v_state == 0:
                dfs(v)
            elif v_state == 1:
                cyc = stack[stack_pos[v] :] + [v]
                # Canonicalize rotation to deduplicate equivalent cycles.
                ring = cyc[:-1]
                min_idx = min(range(len(ring)), key=lambda idx: ring[idx])
                canon = tuple(ring[min_idx:] + ring[:min_idx])
                if canon not in seen_cycles:
                    seen_cycles.add(canon)
                    cycles.append(cyc)
        stack.pop()
        del stack_pos[u]
        state[u] = 2

    for node in nodes:
        if state.get(node, 0) == 0:
            dfs(node)

    return cycles


def check_topology(
    lakefile_path: Path, root_dir: Path, verbose: bool = False
) -> list[str]:
    _, libs = load_lakefile(lakefile_path, root_dir)
    libs_by_name: dict[LeanName, LeanLib] = {}
    errors: list[str] = []

    for lib in libs:
        if lib.name in libs_by_name:
            errors.append(
                f"Hygiene error: duplicate [[lean_lib]] name '{format_name(lib.name)}'."
            )
        libs_by_name[lib.name] = lib

        if len(lib.roots) == 0 and len(lib.globs) == 0:
            errors.append(
                f"Hygiene error in [[lean_lib]] '{format_name(lib.name)}': "
                "both 'roots' and 'globs' are empty (matches zero modules)."
            )

    owner_cache: dict[LeanName, LeanLib | None] = {}

    def find_module_lib(mod: LeanName) -> LeanLib | None:
        if mod in owner_cache:
            return owner_cache[mod]
        # Mirror `Package.findModule?`: `leanLibs.findSomeRev? (·.findModule? mod)`
        owner: LeanLib | None = None
        for lib in reversed(libs):
            if is_buildable_module(lib, mod):
                owner = lib
                break
        owner_cache[mod] = owner
        return owner

    imports_cache: dict[Path, list[LeanName]] = {}

    def get_file_imports(path: Path) -> list[LeanName]:
        if path in imports_cache:
            return imports_cache[path]
        if not path.is_file():
            imports_cache[path] = []
            return []
        text = path.read_text(encoding="utf-8")
        imps = parse_lean_imports(text)
        imports_cache[path] = imps
        return imps

    # Step 1: Collect each library's local modules (`LeanLib.recCollectLocalModules`).
    local_modules: dict[LeanName, list[LeanName]] = {}
    for lib in libs:
        seed_mods = expand_lib_globs(lib, errors)
        collected: list[LeanName] = []
        visited_local: set[LeanName] = set()
        queue: deque[LeanName] = deque()
        for m in seed_mods:
            visited_local.add(m)
            queue.append(m)
        while queue:
            m = queue.popleft()
            collected.append(m)
            for imp in get_file_imports(mod_to_file_path(lib.src_dir, m)):
                owner = find_module_lib(imp)
                if owner is not None and owner.name == lib.name and imp not in visited_local:
                    visited_local.add(imp)
                    queue.append(imp)
        local_modules[lib.name] = collected

    # Step 2: Compute transitive cross-library dependencies with shortest import paths.
    cross_deps: dict[LeanName, dict[LeanName, list[LeanName]]] = {}
    for lib in libs:
        deps_for_lib: dict[LeanName, list[LeanName]] = {}
        seeds = local_modules[lib.name]
        seed_set = set(seeds)
        visited: set[LeanName] = set(seeds)
        parent: dict[LeanName, LeanName | None] = {m: None for m in seeds}
        bfs: deque[LeanName] = deque(seeds)

        def reconstruct(mod: LeanName) -> list[LeanName]:
            chain: list[LeanName] = []
            cur: LeanName | None = mod
            while cur is not None:
                chain.append(cur)
                cur = parent[cur]
            chain.reverse()
            return chain

        while bfs:
            u = bfs.popleft()
            if u in seed_set:
                u_src_dir = lib.src_dir
            else:
                u_owner = find_module_lib(u)
                if u_owner is None:
                    continue
                u_src_dir = u_owner.src_dir

            for v in get_file_imports(mod_to_file_path(u_src_dir, u)):
                v_owner = find_module_lib(v)
                if v_owner is None:
                    continue
                if v_owner.name != lib.name and v_owner.name not in deps_for_lib:
                    deps_for_lib[v_owner.name] = reconstruct(u) + [v]
                if v not in visited:
                    visited.add(v)
                    parent[v] = u
                    bfs.append(v)

        # Preserve `lakefile.toml` declaration order for deterministic output.
        ordered_deps = {
            other.name: deps_for_lib[other.name]
            for other in libs
            if other.name in deps_for_lib
        }
        cross_deps[lib.name] = ordered_deps

    # Step 3: Compute the fixed point of reachable `:shared` libraries.
    reachable_shared: set[LeanName] = {
        lib.name for lib in libs if lib.should_precompile
    }
    for lib in libs:
        if lib.precompile_imports:
            reachable_shared.update(cross_deps[lib.name].keys())

    changed = True
    while changed:
        changed = False
        for lib_name in list(reachable_shared):
            for dep_name in cross_deps[lib_name]:
                if dep_name not in reachable_shared:
                    reachable_shared.add(dep_name)
                    changed = True

    reachable_ordered = [lib for lib in libs if lib.name in reachable_shared]

    if verbose:
        for lib in libs:
            kind = "plugin" if lib.is_plugin else "dynlib"
            shared_tag = "shared" if lib.name in reachable_shared else "not-shared"
            deps_str = ", ".join(format_name(d) for d in cross_deps[lib.name]) or "(none)"
            print(
                f"{format_name(lib.name)}: {kind} [{shared_tag}] "
                f"libName={lib.windows_lib_name} cross_deps=[{deps_str}]"
            )

    # Step 4: Check for cross-library `:shared` cycles.
    cycles = find_cycles([lib.name for lib in reachable_ordered], cross_deps)
    for cyc in cycles:
        cyc_str = " -> ".join(format_name(name) for name in cyc)
        hops = []
        for a, b in zip(cyc, cyc[1:]):
            chain = " -> ".join(format_name(m) for m in cross_deps[a][b])
            hops.append(f"  {format_name(a)} -> {format_name(b)} via {chain}")
        errors.append(
            f"Cross-library :shared cycle detected: {cyc_str}\n" + "\n".join(hops)
        )

    # Step 5: Primary Windows DLL load-order invariant:
    # no reachable `:shared` `dynlib` (`isPlugin = false`) may depend on a `plugin` (`isPlugin = true`).
    for lib in reachable_ordered:
        if lib.is_plugin:
            continue
        for dep_name, chain in cross_deps[lib.name].items():
            dep = libs_by_name[dep_name]
            if dep.is_plugin:
                chain_str = " -> ".join(format_name(m) for m in chain)
                lib_roots = [format_name(r) for r in lib.roots]
                lib_globs = [g.format() for g in lib.globs]
                dep_roots = [format_name(r) for r in dep.roots]
                dep_globs = [g.format() for g in dep.globs]
                errors.append(
                    "Windows DLL load-order violation (dynlib -> plugin):\n"
                    f"  dynlib: {format_name(lib.name)} "
                    f"(isPlugin=False, libName={lib.windows_lib_name}, "
                    f"roots={lib_roots}, globs={lib_globs})\n"
                    f"  plugin: {format_name(dep.name)} "
                    f"(isPlugin=True, libName={dep.windows_lib_name}, "
                    f"roots={dep_roots}, globs={dep_globs})\n"
                    f"  import chain: {chain_str}\n"
                    "  Fix: keep shared libraries imported by dynlibs classified as dynlib "
                    "(e.g. set `roots = []` with explicit `globs` on zero-submodule libraries), "
                    "or avoid depending on leaf plugins such as Mtg.Engine.Catalog / Mtg.Engine.Fixture. "
                    "See AGENTS.md."
                )

    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify Windows-safe Lake shared-library (dynlib/plugin) load order."
    )
    parser.add_argument(
        "--lakefile",
        type=Path,
        default=Path("lakefile.toml"),
        help="Path to lakefile.toml (default: lakefile.toml)",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=None,
        help="Repository root directory for resolving srcDir (default: lakefile parent directory)",
    )
    parser.add_argument(
        "-v",
        "--verbose",
        action="store_true",
        help="Print library classifications and cross-library dependencies.",
    )
    args = parser.parse_args(argv)

    lakefile_path = args.lakefile
    root_dir = args.root if args.root is not None else lakefile_path.parent

    try:
        errors = check_topology(lakefile_path, root_dir, verbose=args.verbose)
    except Exception as exc:
        print(f"::error::scripts/check-lake-dynlib-order.py failed: {exc}", file=sys.stderr)
        return 1

    if errors:
        print(
            "::error::Lake shared-library topology check failed (Windows DLL load-order / hygiene).",
            file=sys.stderr,
        )
        for err in errors:
            print(err, file=sys.stderr)
        return 1

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
