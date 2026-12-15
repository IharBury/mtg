#!/usr/bin/env python3
"""Prune stale Lake build artifacts before saving the CI `.lake` cache.

Removes three categories of dead build outputs under `.lake/build/lib/lean/` and
`.lake/build/ir/` without invalidating any active Lake cache entry:

1. Orphaned module artifacts whose corresponding `.lean` source file no longer
   exists (for example after test/module consolidation or removal).
2. Obsolete per-module `:dynlib` artifacts under `.lake/build/lib/lean/` for
   modules whose owning `[[lean_lib]]` does not enable `precompileModules = true`
   (for example libraries switched to `precompileLibrary = true`, whose shared
   library lives directly under `.lake/build/lib/` instead).
3. Obsolete Windows `.c.o.noexport*` object artifacts under `.lake/build/ir/`
   when every `[[lean_exe]]` in `lakefile.toml` enables `supportInterpreter = true`
   (so executables link `.c.o.export` objects directly and never consume
   `.c.o.noexport`).
"""

from __future__ import annotations

import argparse
import importlib.util
from pathlib import Path
import sys
import tomllib


PER_MODULE_DYNLIB_SUFFIXES = frozenset(
    {
        ".dll",
        ".dll.hash",
        ".dll.rsp",
        ".dll.trace",
        ".so",
        ".so.hash",
        ".so.rsp",
        ".so.trace",
        ".dylib",
        ".dylib.hash",
        ".dylib.rsp",
        ".dylib.trace",
        ".lib",
        ".dll.a",
        ".exp",
        ".pdb",
    }
)

NOEXPORT_OBJECT_SUFFIXES = frozenset(
    {
        ".c.o.noexport",
        ".c.o.noexport.hash",
        ".c.o.noexport.trace",
    }
)


def _load_dynlib_order_module(script_dir: Path):
    prev_dont_write_bytecode = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        mod_path = script_dir / "check-lake-dynlib-order.py"
        spec = importlib.util.spec_from_file_location("check_lake_dynlib_order", mod_path)
        if spec is None or spec.loader is None:
            raise RuntimeError(f"Unable to load {mod_path}")
        mod = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = mod
        spec.loader.exec_module(mod)
        return mod
    finally:
        sys.dont_write_bytecode = prev_dont_write_bytecode


def _collect_top_roots(
    lakefile_path: Path, libs, parse_lean_name
) -> tuple[Path, set[str], bool]:
    with lakefile_path.open("rb") as fh:
        data = tomllib.load(fh)
    pkg_src_dir = Path(data.get("srcDir", "."))
    top_roots: set[str] = set()
    for lib in libs:
        for r in lib.roots:
            if r:
                top_roots.add(r[0])
        for g in lib.globs:
            if g.name:
                top_roots.add(g.name[0])
    exes = [exe for exe in data.get("lean_exe", []) if isinstance(exe, dict)]
    for exe in exes:
        raw_root = exe.get("root")
        if isinstance(raw_root, str) and raw_root:
            parsed = parse_lean_name(raw_root)
            if parsed:
                top_roots.add(parsed[0])
    default_targets = [t for t in data.get("defaultTargets", []) if isinstance(t, str)]
    has_static_default = any(
        ":static" in t or ":noexport" in t for t in default_targets
    )
    prune_noexport = (
        bool(exes)
        and all(exe.get("supportInterpreter") is True for exe in exes)
        and not has_static_default
    )
    return pkg_src_dir, top_roots, prune_noexport


def prune_lake_cache(
    root_dir: Path,
    lakefile_path: Path,
    dry_run: bool = False,
    verbose: bool = False,
) -> tuple[int, int, int]:
    build_dir = root_dir / ".lake" / "build"
    if not build_dir.is_dir():
        return 0, 0, 0

    helper = _load_dynlib_order_module(Path(__file__).resolve().parent)
    pkg_id, libs = helper.load_lakefile(lakefile_path, root_dir)
    pkg_src_dir, top_roots, prune_noexport = _collect_top_roots(
        lakefile_path, libs, helper.parse_lean_name
    )
    default_src_dir = root_dir / pkg_src_dir

    # Collect stems of per-module `:dynlib` files that are still expected under
    # `.lake/build/lib/lean/` (only libraries with `precompileModules = true`
    # and `not is_plugin` emit per-module dynlibs there; `precompileLibrary`
    # and single-root plugins emit library `:shared` files in `.lake/build/lib/`).
    expected_per_mod_dynlib_stems: set[str] = set()
    for lib in libs:
        if lib.precompile_modules and not lib.is_plugin:
            dummy_errors: list[str] = []
            for mod in helper.expand_lib_globs(lib, dummy_errors):
                stem = helper.mk_module_initialization_stem(mod, pkg_id)
                expected_per_mod_dynlib_stems.add(stem)
                expected_per_mod_dynlib_stems.add(f"lib{stem}")

    dynlib_prefixes: tuple[str, ...] = (
        (f"{helper.mangle_str(pkg_id)}_", f"lib{helper.mangle_str(pkg_id)}_")
        if pkg_id
        else ()
    )

    owner_cache: dict[tuple[str, ...], object] = {}

    def find_owner(mod: tuple[str, ...]):
        if mod in owner_cache:
            return owner_cache[mod]
        owner = None
        for lib in reversed(libs):
            if helper.is_buildable_module(lib, mod):
                owner = lib
                break
        owner_cache[mod] = owner
        return owner

    removed_files = 0
    removed_bytes = 0
    removed_dirs = 0

    lean_lib_dir = build_dir / "lib" / "lean"
    ir_dir = build_dir / "ir"

    # Prune obsolete flat per-module `:dynlib` files directly under `.lake/build/lib/lean/`.
    if lean_lib_dir.is_dir():
        for path in sorted(lean_lib_dir.iterdir()):
            if not path.is_file():
                continue
            stem, sep, rest = path.name.partition(".")
            if not stem or not sep:
                continue
            suffix = f".{rest}"
            if suffix not in PER_MODULE_DYNLIB_SUFFIXES:
                continue
            if dynlib_prefixes and not stem.startswith(dynlib_prefixes):
                continue
            if stem not in expected_per_mod_dynlib_stems:
                size = path.stat().st_size
                if verbose:
                    action = "would remove" if dry_run else "removing"
                    print(
                        f"[obsolete-per-module-dynlib] {action} "
                        f"{path.relative_to(root_dir)} ({size} B)"
                    )
                if not dry_run:
                    path.unlink()
                removed_files += 1
                removed_bytes += size

    for base_dir in (lean_lib_dir, ir_dir):
        if not base_dir.is_dir():
            continue

        for path in sorted(base_dir.rglob("*")):
            if not path.is_file():
                continue
            rel = path.relative_to(base_dir)
            stem, sep, rest = rel.name.partition(".")
            if not stem or not sep:
                continue
            mod = rel.parent.parts + (stem,)
            if not mod or mod[0] not in top_roots:
                continue

            owner = find_owner(mod)
            src_dir = owner.src_dir if owner is not None else default_src_dir
            src_file = helper.mod_to_file_path(src_dir, mod)
            suffix = f".{rest}"

            reason: str | None = None
            if not src_file.is_file():
                reason = "orphan"
            elif base_dir == ir_dir and prune_noexport and suffix in NOEXPORT_OBJECT_SUFFIXES:
                reason = "obsolete-noexport-object"

            if reason is not None:
                size = path.stat().st_size
                if verbose:
                    action = "would remove" if dry_run else "removing"
                    print(f"[{reason}] {action} {path.relative_to(root_dir)} ({size} B)")
                if not dry_run:
                    path.unlink()
                removed_files += 1
                removed_bytes += size

        # Remove empty directories left behind under base_dir.
        if not dry_run:
            dirs = sorted(
                (p for p in base_dir.rglob("*") if p.is_dir()),
                key=lambda p: len(p.parts),
                reverse=True,
            )
            for d in dirs:
                try:
                    d.rmdir()
                    removed_dirs += 1
                except OSError:
                    pass

    return removed_files, removed_bytes, removed_dirs


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Prune stale Lake build artifacts before saving the CI cache."
    )
    parser.add_argument(
        "--lakefile",
        default="lakefile.toml",
        help="Path to lakefile.toml (default: lakefile.toml)",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Report files that would be removed without deleting them.",
    )
    parser.add_argument(
        "-v",
        "--verbose",
        action="store_true",
        help="Print every removed artifact.",
    )
    args = parser.parse_args(argv)

    lakefile_path = Path(args.lakefile).resolve()
    root_dir = lakefile_path.parent
    files, nbytes, dirs = prune_lake_cache(
        root_dir=root_dir,
        lakefile_path=lakefile_path,
        dry_run=args.dry_run,
        verbose=args.verbose,
    )
    mb = nbytes / (1024 * 1024)
    verb = "Would prune" if args.dry_run else "Pruned"
    print(f"{verb} {files} stale artifact(s) ({mb:.1f} MB) and {dirs} empty dir(s) from .lake/build.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
