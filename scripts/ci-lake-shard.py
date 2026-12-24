#!/usr/bin/env python3
"""Manage disjoint `.lake/build` cache shards for parallel CI jobs (Ubuntu and Windows).

Subcommands:
  core-targets  Print the `lake build` target list for the shared core job,
                derived directly from `lakefile.toml` and `Mtg/Engine.lean`.
  proof-targets Partition `Mtg.Engine.Proofs.*` into a shared `base` shard and
                disjoint LPT-balanced parallel shards (`a`, `b`) with zero
                cross-shard imports, ordered heaviest-first for Lake scheduling.
  snapshot      Record `(size, mtime_ns)` for all files under `.lake/build`.
  diff          Compare two snapshots and emit `changed=true|false` to stdout
                (and optionally `--github-output`).
  overlay       Move cached shard artifacts from one or more shard directories
                into `.lake/build`, optionally recording their pre-build
                manifest, filtering stale artifacts with `--allow-modules-file`,
                and enforcing either `--skip-existing` (stale shard restore on
                top of fresh core/base) or `--forbid-collisions` (same-run
                final assembly).
  export        Stage only non-core `.lake/build` artifacts into a shard
                directory for `actions/cache/save`, verify no core artifact was
                mutated (when `--strict-core` is set) and no unowned module was
                produced (when `--allow-modules-file` is set), and emit
                `changed=true|false` relative to `--prev-manifest`.
"""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tomllib


EXCLUDED_CORE_LIBS = frozenset({"Mtg.Engine", "MtgDemo"})
PROOF_IMPORT_RE = re.compile(
    r"^\s*(?:public\s+)?import\s+(Mtg\.Engine\.Proofs(?:\.[A-Za-z0-9_]+)+)\s*$",
    re.MULTILINE,
)


def _artifact_module(rel_posix: str) -> str | None:
    for prefix in ("lib/lean/", "ir/"):
        if rel_posix.startswith(prefix):
            sub = rel_posix[len(prefix) :]
            parts = sub.split("/")
            stem = parts[-1].partition(".")[0]
            if not stem:
                return None
            return ".".join((*parts[:-1], stem))
    return None


def _read_modules_file(path: Path) -> set[str]:
    mods: set[str] = set()
    for line in path.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if s and not s.startswith("#"):
            mods.add(s)
    return mods


def _topo_sort_subset(
    subset: set[str],
    deps: dict[str, list[str]],
    line_counts: dict[str, int],
) -> list[str]:
    indeg: dict[str, int] = {m: 0 for m in subset}
    rev: dict[str, list[str]] = defaultdict(list)
    for m in subset:
        for d in deps[m]:
            if d in subset and d != m:
                indeg[m] += 1
                rev[d].append(m)
    ready = sorted(
        (m for m, deg in indeg.items() if deg == 0),
        key=lambda m: (-line_counts[m], m),
    )
    order: list[str] = []
    while ready:
        cur = ready.pop(0)
        order.append(cur)
        for nxt in rev[cur]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                ready.append(nxt)
                ready.sort(key=lambda m: (-line_counts[m], m))
    if len(order) != len(subset):
        missing = sorted(subset - set(order))
        raise RuntimeError(f"Cycle detected among proof modules: {missing}")
    return order


def _partition_proof_modules(root: Path) -> dict[str, list[str]]:
    proofs_dir = root / "Mtg" / "Engine" / "Proofs"
    if not proofs_dir.is_dir():
        raise RuntimeError(f"Proofs directory not found: {proofs_dir}")

    line_counts: dict[str, int] = {}
    deps: dict[str, list[str]] = {}
    for p in sorted(proofs_dir.rglob("*.lean")):
        rel = p.relative_to(root).with_suffix("")
        mod = ".".join(rel.parts)
        text = p.read_text(encoding="utf-8")
        line_counts[mod] = len(text.splitlines())
        deps[mod] = sorted(set(PROOF_IMPORT_RE.findall(text)))

    umbrella = root / "Mtg" / "Engine" / "Proofs.lean"
    if umbrella.is_file():
        umbrella_imps = set(PROOF_IMPORT_RE.findall(umbrella.read_text(encoding="utf-8")))
        missing = sorted(umbrella_imps - set(deps))
        if missing:
            raise RuntimeError(
                f"Mtg/Engine/Proofs.lean imports missing proof module(s): {missing}"
            )

    indeg: dict[str, int] = defaultdict(int)
    for m, imps in deps.items():
        for imp in imps:
            if imp in deps:
                indeg[imp] += 1

    # Shared base: every proof module imported by >= 2 proof modules, closed
    # downward under proof imports.
    base: set[str] = {m for m in deps if indeg[m] >= 2}
    dq: deque[str] = deque(sorted(base))
    while dq:
        cur = dq.popleft()
        for imp in deps[cur]:
            if imp in deps and imp not in base:
                base.add(imp)
                dq.append(imp)

    # Group remaining proof modules into weakly-connected components so parallel
    # shards have zero cross-shard imports.
    rem = sorted(set(deps) - base)
    adj: dict[str, set[str]] = defaultdict(set)
    for m in rem:
        for imp in deps[m]:
            if imp in rem:
                adj[m].add(imp)
                adj[imp].add(m)

    seen: set[str] = set()
    comps: list[tuple[int, list[str]]] = []
    for m in rem:
        if m in seen:
            continue
        comp: list[str] = []
        cdq: deque[str] = deque([m])
        seen.add(m)
        while cdq:
            u = cdq.popleft()
            comp.append(u)
            for v in sorted(adj[u]):
                if v not in seen:
                    seen.add(v)
                    cdq.append(v)
        comp_ordered = _topo_sort_subset(set(comp), deps, line_counts)
        total_lines = sum(line_counts[x] for x in comp_ordered)
        comps.append((total_lines, comp_ordered))

    comps.sort(key=lambda item: (-item[0], item[1][0]))

    bucket_lines = {"a": 0, "b": 0}
    bucket_mods: dict[str, list[str]] = {"a": [], "b": []}
    for comp_lines, comp_mods in comps:
        target = "a" if bucket_lines["a"] <= bucket_lines["b"] else "b"
        bucket_lines[target] += comp_lines
        bucket_mods[target].extend(comp_mods)

    shards = {
        "base": _topo_sort_subset(base, deps, line_counts),
        "a": bucket_mods["a"],
        "b": bucket_mods["b"],
    }

    # Invariant checks: exact disjoint cover with zero cross-shard imports.
    sets = {k: set(v) for k, v in shards.items()}
    if sets["base"] & sets["a"] or sets["base"] & sets["b"] or sets["a"] & sets["b"]:
        raise RuntimeError("Proof shard partition is not pairwise disjoint!")
    if (sets["base"] | sets["a"] | sets["b"]) != set(deps):
        raise RuntimeError("Proof shard partition does not cover all proof modules!")
    for m in sets["base"]:
        bad = [imp for imp in deps[m] if imp in deps and imp not in sets["base"]]
        if bad:
            raise RuntimeError(f"Base proof module {m} imports non-base module(s): {bad}")
    for name in ("a", "b"):
        allowed = sets["base"] | sets[name]
        for m in sets[name]:
            bad = [imp for imp in deps[m] if imp in deps and imp not in allowed]
            if bad:
                raise RuntimeError(
                    f"Proof shard {name} module {m} imports cross-shard module(s): {bad}"
                )

    return shards


def cmd_proof_targets(args: argparse.Namespace) -> int:
    root = Path(args.lakefile).resolve().parent
    shards = _partition_proof_modules(root)
    targets = shards[args.shard]
    if not targets:
        print(f"::error::Proof shard '{args.shard}' is empty.", file=sys.stderr)
        return 1
    sep = "\n" if args.newline else " "
    print(sep.join(targets))
    return 0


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
    allowed_mods = (
        _read_modules_file(Path(args.allow_modules_file))
        if args.allow_modules_file
        else None
    )
    recorded: dict[str, list[int]] = {}
    moved = 0
    skipped = 0
    filtered = 0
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
                if allowed_mods is not None:
                    mod = _artifact_module(rel)
                    if mod not in allowed_mods:
                        filtered += 1
                        src.unlink()
                        continue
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
        if skipped > 0 or filtered > 0:
            # Force `export` to see `changed=true` and re-upload a clean shard
            # whenever stale cache entries were skipped or filtered out, so the
            # final Stage 3 `--forbid-collisions` overlay never restores a stale
            # tarball containing files that moved to core/base or another shard.
            recorded["__stale_skipped_or_filtered__"] = [skipped, filtered]
        _write_manifest(Path(args.manifest), recorded)

    if collisions:
        print(
            f"::error::Shard overlay detected {len(collisions)} collision(s) with existing .lake/build artifacts:",
            file=sys.stderr,
        )
        for rel in sorted(collisions)[:25]:
            print(f"  {rel}", file=sys.stderr)
        return 1

    print(
        f"Overlayed {moved} shard file(s) into {dest_build} "
        f"(skipped {skipped} existing, filtered {filtered} unowned)."
    )
    return 0


def cmd_export(args: argparse.Namespace) -> int:
    build_dir = Path(args.lake_dir) / "build"
    base = _read_manifest(Path(args.base_manifest))
    prev = _read_manifest(Path(args.prev_manifest)) if args.prev_manifest else {}
    allowed_mods = (
        _read_modules_file(Path(args.allow_modules_file))
        if args.allow_modules_file
        else None
    )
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
    if allowed_mods is not None:
        unowned = [
            rel for rel in sorted(shard_files) if _artifact_module(rel) not in allowed_mods
        ]
        if unowned:
            print(
                f"::error::Shard build produced {len(unowned)} artifact(s) outside its assigned module set!",
                file=sys.stderr,
            )
            for rel in unowned[:25]:
                print(f"  [unowned] {rel}", file=sys.stderr)
            return 1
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

    p_proofs = sub.add_parser("proof-targets", help="Print disjoint proof shard lake build targets.")
    p_proofs.add_argument("--lakefile", default="lakefile.toml")
    p_proofs.add_argument("--shard", choices=("base", "a", "b"), required=True)
    p_proofs.add_argument("--newline", action="store_true")
    p_proofs.set_defaults(func=cmd_proof_targets)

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
    p_over.add_argument("--allow-modules-file", default=None)
    group = p_over.add_mutually_exclusive_group()
    group.add_argument("--skip-existing", action="store_true")
    group.add_argument("--forbid-collisions", action="store_true")
    p_over.set_defaults(func=cmd_overlay)

    p_exp = sub.add_parser("export", help="Stage non-core files into a shard directory.")
    p_exp.add_argument("--base-manifest", required=True)
    p_exp.add_argument("--prev-manifest", default=None)
    p_exp.add_argument("--allow-modules-file", default=None)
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
