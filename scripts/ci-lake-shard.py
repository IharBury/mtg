#!/usr/bin/env python3
"""Manage disjoint `.lake/build` cache shards for parallel CI jobs (Ubuntu and Windows).

Subcommands:
  core-targets  Print the `lake build` target list for the shared core job,
                derived directly from `lakefile.toml` and `Mtg/Engine.lean`.
  snapshot      Record `(size, mtime_ns)` for all files under `.lake/build`.
  diff          Compare two snapshots and emit `changed=true|false` to stdout
                (and optionally `--github-output`).
  overlay       Move cached shard artifacts from one or more shard directories
                into `.lake/build`, optionally recording their pre-build
                manifest and enforcing either `--skip-existing` (stale shard
                restore on top of fresh core) or `--forbid-collisions`
                (same-run final assembly).
  export        Stage only non-core `.lake/build` artifacts into a shard
                directory for `actions/cache/save`, verify no core artifact was
                mutated (when `--strict-core` is set), and emit
                `changed=true|false` relative to `--prev-manifest`.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tomllib


EXCLUDED_CORE_LIBS = frozenset({"Mtg.Engine", "MtgDemo"})


def _read_manifest(path: Path) -> dict[str, list[int]]:
    if not path.is_file():
        return {}
    return json.loads(path.read_text(encoding="utf-8"))


def _write_manifest(path: Path, data: dict[str, list[int]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, sort_keys=True), encoding="utf-8")


def _scan_build_dir(build_dir: Path) -> dict[str, list[int]]:
    result: dict[str, list[int]] = {}
    if not build_dir.is_dir():
        return result
    for dirpath, _dirnames, filenames in os.walk(build_dir):
        dp = Path(dirpath)
        for name in filenames:
            p = dp / name
            if p.is_symlink() or not p.is_file():
                continue
            st = p.stat()
            rel = p.relative_to(build_dir).as_posix()
            result[rel] = [st.st_size, st.st_mtime_ns]
    return result


def _emit_github_output(gh_output: str | None, pairs: dict[str, str]) -> None:
    if not gh_output:
        return
    with open(gh_output, "a", encoding="utf-8", newline="\n") as fh:
        for k, v in pairs.items():
            fh.write(f"{k}={v}\n")


def _link_or_copy(src: Path, dst: Path) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    if dst.exists():
        dst.unlink()
    try:
        os.link(src, dst)
    except OSError:
        shutil.copy2(src, dst)


def cmd_core_targets(args: argparse.Namespace) -> int:
    lakefile = Path(args.lakefile).resolve()
    root = lakefile.parent
    data = tomllib.loads(lakefile.read_text(encoding="utf-8"))

    targets: list[str] = []
    seen: set[str] = set()

    def add(t: str) -> None:
        if t not in seen:
            seen.add(t)
            targets.append(t)

    for lib in data.get("lean_lib", []):
        name = lib.get("name")
        if not isinstance(name, str) or name in EXCLUDED_CORE_LIBS:
            continue
        add(name)
        if lib.get("precompileLibrary") is True or lib.get("precompileModules") is True:
            add(f"{name}:shared")

    add("Mtg.Engine.Catalog.Supported")

    engine_lean = root / "Mtg" / "Engine.lean"
    if engine_lean.is_file():
        for line in engine_lean.read_text(encoding="utf-8").splitlines():
            m = re.match(r"^\s*(?:public\s+)?import\s+(Mtg\.Engine\.Catalog(?:\.[A-Za-z0-9_]+)+)\s*$", line)
            if m:
                add(m.group(1))

    for exe in data.get("lean_exe", []):
        name = exe.get("name")
        if isinstance(name, str):
            add(name)

    sep = "\n" if args.newline else " "
    print(sep.join(targets))
    return 0


def cmd_snapshot(args: argparse.Namespace) -> int:
    build_dir = Path(args.lake_dir) / "build"
    snap = _scan_build_dir(build_dir)
    _write_manifest(Path(args.manifest), snap)
    print(f"Snapshotted {len(snap)} file(s) under {build_dir} -> {args.manifest}")
    return 0


def cmd_diff(args: argparse.Namespace) -> int:
    before = _read_manifest(Path(args.before))
    after = _read_manifest(Path(args.after))
    changed = before != after
    val = "true" if changed else "false"
    _emit_github_output(args.github_output, {"changed": val})
    print(
        f"Snapshot diff: before={len(before)}, after={len(after)}, changed={val}"
    )
    return 0


def cmd_overlay(args: argparse.Namespace) -> int:
    dest_build = Path(args.lake_dir) / "build"
    dest_build.mkdir(parents=True, exist_ok=True)
    recorded: dict[str, list[int]] = {}
    moved = 0
    skipped = 0
    collisions: list[str] = []

    for shard_str in args.shard_dirs:
        shard_root = Path(shard_str)
        src_build = shard_root / "build"
        if not src_build.is_dir():
            continue
        for dirpath, _dirnames, filenames in os.walk(src_build):
            dp = Path(dirpath)
            for name in filenames:
                src = dp / name
                if src.is_symlink() or not src.is_file():
                    continue
                rel = src.relative_to(src_build).as_posix()
                st = src.stat()
                recorded[rel] = [st.st_size, st.st_mtime_ns]
                dst = dest_build / rel
                if dst.exists():
                    if args.forbid_collisions:
                        collisions.append(rel)
                        continue
                    if args.skip_existing:
                        skipped += 1
                        src.unlink()
                        continue
                dst.parent.mkdir(parents=True, exist_ok=True)
                try:
                    os.replace(src, dst)
                except OSError:
                    if dst.exists():
                        dst.unlink()
                    shutil.move(str(src), str(dst))
                moved += 1
        shutil.rmtree(shard_root, ignore_errors=True)

    if args.manifest:
        _write_manifest(Path(args.manifest), recorded)

    if collisions:
        print(
            f"::error::Shard overlay detected {len(collisions)} collision(s) with existing .lake/build artifacts:",
            file=sys.stderr,
        )
        for rel in sorted(collisions)[:25]:
            print(f"  {rel}", file=sys.stderr)
        return 1

    print(f"Overlayed {moved} shard file(s) into {dest_build} (skipped {skipped} existing).")
    return 0


def cmd_export(args: argparse.Namespace) -> int:
    build_dir = Path(args.lake_dir) / "build"
    base = _read_manifest(Path(args.base_manifest))
    prev = _read_manifest(Path(args.prev_manifest)) if args.prev_manifest else {}
    current = _scan_build_dir(build_dir)

    mutated_core: list[str] = []
    missing_core: list[str] = []
    for rel, meta in base.items():
        cur_meta = current.get(rel)
        if cur_meta is None:
            missing_core.append(rel)
        elif cur_meta != meta:
            mutated_core.append(rel)

    if args.strict_core and (mutated_core or missing_core):
        print(
            f"::error::Shard build mutated {len(mutated_core)} and removed {len(missing_core)} core artifact(s)!",
            file=sys.stderr,
        )
        for rel in sorted(mutated_core)[:20]:
            print(f"  [mutated] {rel}", file=sys.stderr)
        for rel in sorted(missing_core)[:20]:
            print(f"  [removed] {rel}", file=sys.stderr)
        return 1

    shard_files = {
        rel: meta for rel, meta in current.items() if rel not in base
    }
    # If the shard has files and matches the previously restored shard manifest
    # verbatim, no cache upload is needed.
    changed = not (bool(shard_files) and shard_files == prev)

    shard_root = Path(args.shard_dir)
    if shard_root.exists():
        shutil.rmtree(shard_root)

    if changed or args.always_stage:
        out_build = shard_root / "build"
        out_build.mkdir(parents=True, exist_ok=True)
        for rel in sorted(shard_files):
            _link_or_copy(build_dir / rel, out_build / rel)

    val = "true" if changed else "false"
    _emit_github_output(args.github_output, {"changed": val, "count": str(len(shard_files))})
    print(
        f"Exported shard {args.shard_dir}: {len(shard_files)} file(s) "
        f"(prev={len(prev)}, changed={val}, mutated_core={len(mutated_core)}, missing_core={len(missing_core)})."
    )
    return 0


def main(argv: list[str] | None = None) -> int:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(newline="\n")

    parser = argparse.ArgumentParser(
        description="Manage disjoint .lake/build cache shards for parallel CI."
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_core = sub.add_parser("core-targets", help="Print shared core lake build targets.")
    p_core.add_argument("--lakefile", default="lakefile.toml")
    p_core.add_argument("--newline", action="store_true")
    p_core.set_defaults(func=cmd_core_targets)

    p_snap = sub.add_parser("snapshot", help="Snapshot .lake/build files.")
    p_snap.add_argument("manifest")
    p_snap.add_argument("--lake-dir", default=".lake")
    p_snap.set_defaults(func=cmd_snapshot)

    p_diff = sub.add_parser("diff", help="Compare two snapshots.")
    p_diff.add_argument("before")
    p_diff.add_argument("after")
    p_diff.add_argument("--github-output", default=None)
    p_diff.set_defaults(func=cmd_diff)

    p_over = sub.add_parser("overlay", help="Overlay shard directories into .lake/build.")
    p_over.add_argument("shard_dirs", nargs="+")
    p_over.add_argument("--lake-dir", default=".lake")
    p_over.add_argument("--manifest", default=None)
    group = p_over.add_mutually_exclusive_group()
    group.add_argument("--skip-existing", action="store_true")
    group.add_argument("--forbid-collisions", action="store_true")
    p_over.set_defaults(func=cmd_overlay)

    p_exp = sub.add_parser("export", help="Stage non-core files into a shard directory.")
    p_exp.add_argument("--base-manifest", required=True)
    p_exp.add_argument("--prev-manifest", default=None)
    p_exp.add_argument("--shard-dir", required=True)
    p_exp.add_argument("--lake-dir", default=".lake")
    p_exp.add_argument("--strict-core", action="store_true")
    p_exp.add_argument("--always-stage", action="store_true")
    p_exp.add_argument("--github-output", default=None)
    p_exp.set_defaults(func=cmd_export)

    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
