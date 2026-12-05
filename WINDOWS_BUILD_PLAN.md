# Windows Build Fix & Prevention Plan

> **Scope**: Fix the remaining Windows `lake build` failure (`error loading library ...\mtg_MtgDemoCore.dll: 126`) on `main` (post PR #785 acyclic linking and PR #786 Lean `v4.36.0` migration) and establish multi-layer CI, static-analysis, and documentation safeguards so Windows-specific Lake/DLL regressions cannot land on `main` again.

## Status Snapshot

- **Resolved in PR #785**: Eliminating all `@[extern]` / `@[export]` forward hooks under `Mtg/` fixed the Windows PE/COFF unresolved-symbol linker errors for per-module `:dynlib` DLLs. Every upstream library (`Mtg.Engine.OracleData`, `Mtg.Engine.CardModel`, `Mtg.Engine.CardPrint`, `Mtg.Engine.OracleParser`, `Mtg.Engine.Catalog`, `Mtg.Engine.GameCore`, `Mtg.Engine.Game`, `Mtg.Engine.Agent`, `Mtg.Engine.Fixture`), the full `Mtg.Engine` test suite, and `oracle-roundtrip.exe` now build cleanly on Windows.
- **Current failure on Windows**: `lake build` fails when elaborating `MtgDemo` modules that import `MtgDemoCore`—first hitting [`Mtg/Demo/Cli.lean`](Mtg/Demo/Cli.lean) and [`Mtg/Demo/RenderTests.lean`](Mtg/Demo/RenderTests.lean) (blocking [`Mtg/Demo/Loop.lean`](Mtg/Demo/Loop.lean), [`Mtg/Demo.lean`](Mtg/Demo.lean), `Mtg/Demo/Check*.lean`, and `mtg-demo.exe`):

```text
error: Mtg/Demo/Cli.lean:1:0: error loading library E:\Repositories\mtg\.lake\build\lib\mtg_MtgDemoCore.dll: 126
error: Mtg/Demo/RenderTests.lean:1:0: error loading library E:\Repositories\mtg\.lake\build\lib\mtg_MtgDemoCore.dll: 126
```

- **Scope of the failure (`lake build` vs. `lake serve`)**: Win32 error `126` is specifically a `lake build` (and bare `lean --setup` without `.lake/build/lib` on `PATH`) failure. Although the Lean Language Server's file worker (`Lean/Server/FileWorker/SetupFile.lean`) also loads `setup.dynlibs` before `setup.plugins`, `Lake.serve` (`Lake/CLI/Serve.lean`) spawns `lean --server` with `Workspace.augmentedEnvVars`, which on Windows sets `PATH` to `Workspace.augmentedPath` (including `.lake/build/lib` via `sharedLibPath`), and `Watchdog.startFileWorker` (`Lean/Server/Watchdog.lean`) inherits that environment—so `LoadLibrary` finds `mtg_Mtg_Engine_Agent.dll` on `PATH` under `lake serve` and masks the broken topology.

---

## 1. Root Cause Analysis

Win32 error `126` is `ERROR_MOD_NOT_FOUND` returned by `LoadLibrary`. The target binary `mtg_MtgDemoCore.dll` exists in `.lake/build/lib/`, so Windows failed to locate one of its **PE Import Directory dependencies**—specifically **`mtg_Mtg_Engine_Agent.dll`**.

### 1.1 Causal Chain in Lean 4 (`v4.36.0`) and Lake

```mermaid
flowchart TD
    Cmd["Mtg.Demo.Commands imports Mtg.Engine.Agent"] --> PE["Windows linking (linkDeps = Platform.isWindows) embeds mtg_Mtg_Engine_Agent.dll in mtg_MtgDemoCore.dll PE imports"]
    AgentCfg["Mtg.Engine.Agent: default single root matching libName"] --> AgentPlugin["LeanLib.isPlugin = true (plugin)"]
    DemoCfg["MtgDemoCore: multiple roots (Render, Commands, Shortcuts)"] --> DemoDynlib["LeanLib.isPlugin = false (dynlib)"]
    AgentPlugin --> Split["Lake computeModuleDeps partitions mkLoadOrder into separate dynlibs and plugins arrays"]
    DemoDynlib --> Split
    Split --> DynFirst["Lean runFrontend loads setup.dynlibs first (including mtg_MtgDemoCore.dll)"]
    Split --> PlugLater["Lean importModules loads setup.plugins later (including mtg_Mtg_Engine_Agent.dll)"]
    PE --> Err126["LoadLibrary(mtg_MtgDemoCore.dll) cannot find unloaded mtg_Mtg_Engine_Agent.dll (not on PATH) -> Win32 error 126"]
    DynFirst --> Err126
```

Four verified Lean/Lake behaviors combine to produce the failure:

1. **Asymmetric `LeanLib.isPlugin` classification**:
   In Lake (`LeanLib.isPlugin` in `Lake/Config/LeanLib.lean`), a library's shared binary is marked `plugin := true` **only** when `self.roots.size = 1` and `self.libName == mkModuleInitializationStem self.roots[0] self.pkg.id?` (using `LeanLib.libName`, which also prepends `"lib"` on Windows if `libPrefixOnWindows` is set).
   - `Mtg.Engine.Agent` in [`lakefile.toml`](lakefile.toml) omits `roots`, so Lake defaults `roots` to `["Mtg.Engine.Agent"]`—a single root matching its `libName` → **`isPlugin = true` (`plugin`)**.
   - `MtgDemoCore` in [`lakefile.toml`](lakefile.toml) specifies multiple roots (`Mtg.Demo.Render`, `Mtg.Demo.Commands`, `Mtg.Demo.Shortcuts`) → **`isPlugin = false` (`dynlib`)**.

2. **PE import table dependency on Windows**:
   In Lake (`mkLinkArgs` / `buildLeanSharedLib` in `Lake/Build/Common.lean`), `linkDeps` defaults to `Platform.isWindows`. When linking `MtgDemoCore:shared` (`LeanLib.recBuildShared` in `Lake/Build/Library.lean`), Lake links against every cross-library transitive dependency's `:shared` DLL. Because [`Mtg/Demo/Commands.lean`](Mtg/Demo/Commands.lean) imports [`Mtg/Engine/Agent.lean`](Mtg/Engine/Agent.lean), `mtg_MtgDemoCore.dll` records `mtg_Mtg_Engine_Agent.dll` in its PE Import Directory.

3. **Topological order is split across `dynlibs` and `plugins`**:
   In Lake (`computeModuleDeps` in `Lake/Build/Module.lean`), `mkLoadOrder impLibs` topologically sorts all imported shared libraries so `mtg_Mtg_Engine_Agent.dll` precedes `mtg_MtgDemoCore.dll`. However, the loop immediately afterward partitions `impLibs` by `impLib.plugin`:
   - `setup.dynlibs`: `[..., mtg_Mtg_Engine_Game.dll, mtg_MtgDemoCore.dll]`
   - `setup.plugins`: `[..., mtg_Mtg_Engine_Agent.dll]`

   That partition breaks topological order whenever any `dynlib` (`isPlugin = false`) depends directly or transitively on a `plugin` (`isPlugin = true`).

4. **Lean loads all `setup.dynlibs` before any `setup.plugins`, and `lake build` does not put `.lake/build/lib` on `PATH`**:
   - In `Lean/Elab/Frontend.lean` (`runFrontend`), Lean executes `setup.dynlibs.forM Lean.loadDynlib` before `Lean/Environment.lean` (`importModules`) executes `plugins.forM ... Lean.loadPlugin`.
   - In `Lake/Build/Actions.lean` (`compileLeanModule`), Lake invokes `lean` with `env := #[("LEAN_PATH", ...)]` and does **not** set `PATH` to `Workspace.augmentedPath` (the Windows `PATH` value `Workspace.augmentedEnvVars` installs for `lake env` and `lake serve`, prepending `binPath` and `sharedLibPath` = `.lake/build/lib`; `Workspace.augmentedSharedLibPath` is only exported as `LD_LIBRARY_PATH` / `DYLD_LIBRARY_PATH` off Windows because `sharedLibPathEnvVar` is `"PATH"` on Windows). A normal developer shell does not have `.lake/build/lib` on `PATH` either.
   - On Windows, `LoadLibrary` resolves a DLL's imported sibling DLLs in `.lake/build/lib` only if they are already loaded in the process or on `PATH`. Because `mtg_Mtg_Engine_Agent.dll` has not yet been loaded when `Lean.loadDynlib` calls `LoadLibrary` on `mtg_MtgDemoCore.dll`, Windows returns error `126`. (Under `lake serve`, `Lake.serve` passes `Workspace.augmentedEnvVars` to `lean --server` and `Watchdog.startFileWorker` inherits it, so `SetupFile`'s `setup.dynlibs.forM loadDynlib` incidentally finds `mtg_Mtg_Engine_Agent.dll` via `PATH`.)

### 1.2 Why Linux Succeeds and Why Every Other Library Works on Windows

- **Linux CI (`ubuntu-latest`)**: `linkDeps := Platform.isWindows` is `false`, so `libmtg_MtgDemoCore.so` does not even link `-lmtg_Mtg_Engine_Agent` into `DT_NEEDED`, and ELF dynamic loading resolves symbols lazily once both `.so`s are loaded.
- **Intra-library modules inside `MtgDemoCore` (such as [`Mtg/Demo/Shortcuts.lean`](Mtg/Demo/Shortcuts.lean))**: Per-module `:dynlib`s built by `Module.recBuildDynlib` (`Lake/Build/Module.lean`) pass `plugin := true`, so `mtg_Mtg_Demo_Commands.dll` is placed in `setup.plugins` *after* `mtg_Mtg_Engine_Agent.dll`. The failure occurs only when modules *outside* `MtgDemoCore` load the whole-library `mtg_MtgDemoCore.dll` (`plugin := false`).
- **Complete audit of [`lakefile.toml`](lakefile.toml) libraries**:

| `[[lean_lib]]` | `precompileModules` | Built as `:shared`? | Lake `isPlugin` | Cross-library `:shared` dependencies | Status on Windows |
| :--- | :---: | :---: | :---: | :--- | :--- |
| `Mtg.Engine.OracleData` | `true` | Yes | `plugin` *(default single root)* | *(none)* | OK today *(leaf; latent hazard if a future `dynlib` imports it)* |
| `Mtg.Engine.CardModel` | `true` | Yes | `dynlib` *(multi-root)* | *(none)* | OK (`dynlib` → `dynlib` only) |
| `Mtg.Engine.CardPrint` | `true` | Yes | `dynlib` *(multi-root)* | `CardModel` (`dynlib`) | OK |
| `Mtg.Engine.OracleParser` | `true` | Yes | `dynlib` *(multi-root)* | `CardModel`, `CardPrint` (`dynlib`) | OK |
| `Mtg.Engine.Catalog` | `false` | Yes *(via `Fixture`)* | `plugin` *(default single root)* | `CardModel`, `CardPrint`, `OracleParser` (`dynlib`) | OK today *(only `Fixture` (`plugin`) imports it)* |
| `Mtg.Engine.GameCore` | `true` | Yes | `dynlib` *(multi-root)* | `CardModel` (`dynlib`) | OK |
| `Mtg.Engine.Game` | `true` | Yes | `dynlib` *(`roots = []`)* | `CardModel`, `CardPrint`, `GameCore` (`dynlib`) | OK |
| `Mtg.Engine.Agent` | `true` | Yes | **`plugin`** *(default single root)* | `CardModel`, `CardPrint`, `GameCore`, `Game` (`dynlib`) | **Causes failure when imported by `MtgDemoCore`** |
| `Mtg.Engine.Fixture` | `true` | Yes | `plugin` *(default single root)* | `CardModel`, `CardPrint`, `OracleParser`, `GameCore`, `Game` (`dynlib`), `Catalog` (`plugin`) | OK *(must remain `plugin` while `Catalog` is `plugin`)* |
| `MtgDemoCore` | `true` | Yes | **`dynlib`** *(multi-root)* | `CardModel`, `CardPrint`, `GameCore`, `Game` (`dynlib`), **`Agent` (`plugin`)** | **FAILS: `dynlib` → `plugin` inversion (error `126`)** |
| `MtgDemo` | `false` | No | `dynlib` *(multi-root)* | *(never built as `:shared`)* | Blocked on `MtgDemoCore` |
| `Mtg.Engine` | `false` | No | `plugin` *(default single root)* | *(never built as `:shared`)* | OK |

`MtgDemoCore` → `Mtg.Engine.Agent` is the **only** `dynlib` → `plugin` edge in the repository today.

---

## 2. Design Options & Recommendation

### Option 1 (Recommended): Classify `Mtg.Engine.Agent` (and proactively `Mtg.Engine.OracleData`) as `dynlib` via `roots = []`

Add `roots = []` alongside the existing explicit `globs` on `Mtg.Engine.Agent` and `Mtg.Engine.OracleData` in [`lakefile.toml`](lakefile.toml), matching the pattern already used by `Mtg.Engine.Game`:

- **Why it is safe and idiomatic in Lake**:
  - Neither `Mtg.Engine.Agent` nor `Mtg.Engine.OracleData` has any submodules (`Mtg/Engine/Agent/` and `Mtg/Engine/OracleData/` do not exist), and neither is listed in `defaultTargets` (so `Package.defaultTargetRoots` is unaffected).
  - With `roots = []` and `globs = ["Mtg.Engine.Agent"]` (resp. `["Mtg.Engine.OracleData"]`), `LeanLibConfig.isLocalModule`, `LeanLibConfig.isBuildableModule`, and `LeanLib.getModuleArray` still match the exact single module, while `LeanLib.isPlugin` evaluates to `false` (`roots.size ≠ 1`).
  - `Lean.runInitAttrs` → `runInitAttrForMod` → `runModInit` (`Lean/Compiler/InitAttr.lean`) automatically invokes `initialize_<pkg>_<mod>` for every imported module whose shared library is loaded in `setup.dynlibs`—the exact mechanism already used by `Mtg.Engine.CardModel` (which hosts the repository's sole `initialize` block, in [`Mtg/Engine/Card/TextChangeDerive.lean`](Mtg/Engine/Card/TextChangeDerive.lean)), `CardPrint`, `OracleParser`, `GameCore`, `Game`, and `MtgDemoCore`. Neither [`Mtg/Engine/Agent.lean`](Mtg/Engine/Agent.lean) nor [`Mtg/Engine/OracleData.lean`](Mtg/Engine/OracleData.lean) has any `initialize` or `builtin_initialize` command.
- **Why `Mtg.Engine.Catalog` and `Mtg.Engine.Fixture` stay untouched as leaf `plugin`s**:
  - `Mtg.Engine.Catalog` relies on its default `roots = ["Mtg.Engine.Catalog"]` alongside `globs = ["Mtg.Engine.Catalog"]` so `isBuildableModule` claims all `Mtg.Engine.Catalog.*` set modules while `getModuleArray` avoids compiling every set catalog into `Catalog:shared`. Setting `roots = []` on `Mtg.Engine.Catalog` without enumerating `Mtg.Engine.Catalog.*` would silently drop ownership of those submodules back to `Mtg.Engine`.
  - `Mtg.Engine.Fixture` imports [`Mtg/Engine/Catalog.lean`](Mtg/Engine/Catalog.lean), so `mtg_Mtg_Engine_Fixture.dll` imports `mtg_Mtg_Engine_Catalog.dll`. **Setting `roots = []` on `Mtg.Engine.Fixture` while `Mtg.Engine.Catalog` remains a `plugin` would introduce a new `dynlib` → `plugin` error `126` on `mtg_Mtg_Engine_Fixture.dll`!**
  - Because no `dynlib` imports `Catalog` or `Fixture` (and Catalog-importing code is intentionally kept off precompiled `dynlib`s), keeping the leaf pair `Catalog` → `Fixture` as `plugin`s is clean, zero-churn, and fully Windows-safe—and the CI check in §3.2 prevents any future `dynlib` from depending on either one.
- **Minimal diff & zero build-speed regression**: Keeps all Phase 26–27 build parallelism and `-O0` precompilation wins intact; does not add wrapper modules or rename libraries.

### Rejected Alternatives

- **Option 2 — Turn `MtgDemoCore` into a single-root `plugin`**: Would require introducing an artificial umbrella module (for example `Mtg/Demo/Core.lean`), renaming `MtgDemoCore` or adjusting `libName`, and updating existing docs/plans referencing `MtgDemoCore`, while still leaving `Agent` (and the new `Mtg.Demo.Core`) as `plugin`s that break the next time any multi-root `dynlib` imports them.
- **Option 3 — Set `precompileModules = false` on `MtgDemoCore`**: Regresses Phase 27 native test execution speed across `RenderTests` and `Check0`–`Check9` without enforcing the underlying Lake load-order invariant.
- **Option 4 — Prepend `.lake/build/lib` to `PATH` inside [`scripts/ci-lake-build.sh`](scripts/ci-lake-build.sh)**: Masks the misconfigured library graph only inside the CI wrapper while leaving plain `lake build` (and direct `lean --setup` invocations outside `lake env` / `lake serve`) broken on Windows developer machines.

---

## 3. Detailed Implementation Plan

### Step 1: Fix `Mtg.Engine.Agent` (and harden `Mtg.Engine.OracleData`) in [`lakefile.toml`](lakefile.toml)

1. In [`lakefile.toml`](lakefile.toml), add `roots = []` to `Mtg.Engine.Agent` (keeping `globs = ["Mtg.Engine.Agent"]`) and update its header comment to note why `roots = []` is required (keeps `Mtg.Engine.Agent` as a `dynlib` rather than a `plugin` so downstream multi-root `dynlib` libraries such as `MtgDemoCore` load after `mtg_Mtg_Engine_Agent.dll` on Windows).
2. Proactively add `roots = []` to `Mtg.Engine.OracleData` (keeping `globs = ["Mtg.Engine.OracleData"]`) and update its header comment for the same reason, since it is also a zero-submodule single-module precompiled library.
3. Add a brief comment on `Mtg.Engine.Fixture` (and/or `Mtg.Engine.Catalog`) noting that both remain leaf `plugin`s—`Fixture` imports `Catalog`, so `Fixture` must not be switched to `roots = []` unless `Catalog` is also classified as a `dynlib` without losing `Mtg.Engine.Catalog.*` ownership.

**Resulting Windows load order after adding `roots = []` on `Mtg.Engine.Agent`**:
- **`setup.dynlibs`** (for both [`Mtg/Demo/Cli.lean`](Mtg/Demo/Cli.lean) and [`Mtg/Demo/RenderTests.lean`](Mtg/Demo/RenderTests.lean)): `mtg_Mtg_Engine_CardModel.dll` → `mtg_Mtg_Engine_CardPrint.dll` → `mtg_Mtg_Engine_OracleParser.dll` → `mtg_Mtg_Engine_GameCore.dll` → `mtg_Mtg_Engine_Game.dll` → **`mtg_Mtg_Engine_Agent.dll`** → **`mtg_MtgDemoCore.dll`** (every PE dependency is already loaded before its dependent; `OracleParser` is included because `Mtg.Engine.Catalog` imports precompiled `Mtg.Engine.Card`).
- **`setup.plugins` for [`Mtg/Demo/Cli.lean`](Mtg/Demo/Cli.lean)**: empty (`[]`). `Catalog`, `DeckList`, and `WelcomeDecks` are not `precompileModules`, and no library in `MtgDemoCore`'s cross-library closure imports `Catalog` or `Fixture`, so `Module.fetchImportLibs` loads neither `Catalog:shared` nor `Fixture:shared`.
- **`setup.plugins` for [`Mtg/Demo/RenderTests.lean`](Mtg/Demo/RenderTests.lean)**: `mtg_Mtg_Engine_Catalog.dll` → `mtg_Mtg_Engine_Fixture.dll` (loaded after all `setup.dynlibs`, with `Catalog` before `Fixture`, because `Mtg.Engine.Tests.DemoFixtures` → `Mtg.Engine.Tests.Common` imports precompiled `Mtg.Engine.Fixture`, whose `Fixture:shared` dependencies include `Catalog:shared`).

### Step 2: Add Static Pre-Build Lake Shared-Library Topology Guard

Add a zero-dependency Python 3 verification script **`scripts/check-lake-dynlib-order.py`** (using Python's standard library `tomllib`) and invoke it from [`scripts/ci-lake-build.sh`](scripts/ci-lake-build.sh) right after the existing `extern`/`export` attribute check (before `lake build`), so any violating [`lakefile.toml`](lakefile.toml) or import change fails immediately in sub-second time on both Linux and Windows CI.

#### 2.1 Exact checks implemented in `scripts/check-lake-dynlib-order.py`

1. **Parse [`lakefile.toml`](lakefile.toml) with Lake's exact defaults**:
   - Read package `name` (used for `mkModuleInitializationStem` via Lean name mangling, plus package-level `precompileModules` and `libPrefixOnWindows` if present) and every `[[lean_lib]]` table in declaration order.
   - Apply Lake's exact field defaults (`Lake/Config/LeanLibConfig.lean` and `decodeRoots` in `Lake/Load/Toml.lean`):
     - `srcDir`: defaults to `"."` (joined with package `srcDir` if set).
     - `roots`: defaults to `[lib.name]`.
     - `globs`: defaults to `roots` (each as `Glob.one`); if `globs` is explicitly set, honor it directly.
     - `precompileModules`: `pkg.precompileModules or lib.precompileModules` (default `false`).
     - `libPrefixOnWindows`: `pkg.libPrefixOnWindows or lib.libPrefixOnWindows` (default `false`).
     - `libName`: if empty/omitted, `mkModuleInitializationStem(lib.name, pkg_id)`; on Windows, prefixed with `"lib"` when `libPrefixOnWindows` is `true` (evaluate Windows `isPlugin` semantics explicitly).
   - Compute `isPlugin(lib)` using Lake's exact predicate (`LeanLib.isPlugin`):
     `len(lib.roots) == 1 and windows_lib_name(lib) == mkModuleInitializationStem(lib.roots[0], pkg_id)`.

2. **Resolve module ownership identically to Lake (`Package.findModule?`)**:
   - Discover all `.lean` modules under each library's `srcDir`.
   - Implement `Glob.matches` for all three Lake glob forms (`Glob.one`, `Glob.submodules` `.+`, `Glob.andSubmodules` `.*`) and `isBuildableModule(lib, mod) := any(glob_matches(g, mod) for g in lib.globs) or any(is_prefix(r, mod) and any(glob_matches(g, r) for g in lib.globs) for r in lib.roots)`.
   - Resolve each module's owning library by **reverse scan** over `[[lean_lib]]` entries (`leanLibs.findSomeRev? (·.findModule? mod)`), matching `Package.findModule?`.

3. **Parse Lean import headers accurately (comment- and modifier-aware)**:
   - Implement a small state-machine tokenizer over the header of each `.lean` file that skips `--` line comments and nested `/- ... -/` block/doc comments, handles optional `module` / `prelude` preamble lines, accepts all Lean 4 import modifiers (`public`, `private`, `meta`, `all`), extracts imported module names, and stops at the first non-header token (matching Lean's `parseImports'`).
   - Do not use naive line-based regex `grep` that could match `import` inside comments or docstrings.

4. **Compute reachable `:shared` libraries and their transitive cross-library dependencies**:
   - For each library `L`, collect its local module set matching `LeanLib.recCollectLocalModules` (`getModuleArray` expanded from `L.globs`, plus transitive imports owned by `L`).
   - Compute the fixed point of libraries whose `:shared` DLL is built and loaded during `lake build`:
     - Seed with every library having `precompileModules = true`.
     - Repeatedly add any library `D` owning a module transitively imported by a local module of a `:shared` library `L` (mirroring `Module.fetchImportLibs` and `LeanLib.recBuildShared`, which includes `Mtg.Engine.Catalog` because `Mtg.Engine.Fixture` imports it).
   - For each reachable `:shared` library `L`, compute `cross_deps(L)` = all libraries `D ≠ L` owning any transitive import of any local module in `L`, recording a shortest concrete module import path `m₀ → … → mₖ` for diagnostics.

5. **Enforce invariants**:
   - **Primary invariant (Windows DLL load order)**: For every reachable `:shared` library `L` with `isPlugin(L) == False`, fail if any `D ∈ cross_deps(L)` has `isPlugin(D) == True`. Print `L`, `D`, their `roots`/`globs`/`isPlugin` classification, and the concrete witnessing import chain so the author knows exactly how to fix it.
   - **Secondary hygiene checks**:
     - Fail if any `[[lean_lib]]` has both `roots = []` and empty `globs` (matches zero modules).
     - Fail if any explicit `Glob.one` entry in `globs` does not resolve to an existing `.lean` source file on disk.
     - Fail if any `[[lean_lib]]` introduces a cross-library `:shared` cycle (`L → … → L`, which Lake's `mkLoadOrder` also rejects at build time).

#### 2.2 Portable invocation in [`scripts/ci-lake-build.sh`](scripts/ci-lake-build.sh)

Invoke `scripts/check-lake-dynlib-order.py` right after the `extern`/`export` attribute check using a portable Python 3.11+ lookup that avoids the Windows Store `python3` alias stub on `windows-latest` Git Bash:

```bash
python_bin=""
for cand in python3 python; do
  if command -v "$cand" >/dev/null 2>&1 && "$cand" -c 'import tomllib' >/dev/null 2>&1; then
    python_bin="$cand"
    break
  fi
done
if [ -z "$python_bin" ]; then
  echo "::error::Python 3.11+ (with stdlib tomllib) is required to run scripts/check-lake-dynlib-order.py."
  exit 1
fi
"$python_bin" scripts/check-lake-dynlib-order.py
```

### Step 3: Add Native Windows CI Coverage to [`.github/workflows/lean_action_ci.yml`](.github/workflows/lean_action_ci.yml)

Static checks catch known failure classes immediately, but **only a real Windows build job** catches future Windows-specific regressions in Lean, Lake, Clang/LLD, PE/COFF linking, DLL loading, path handling, CRLF handling, and `.exe` runtime execution.

Update [`.github/workflows/lean_action_ci.yml`](.github/workflows/lean_action_ci.yml):

1. **OS Matrix with per-OS timeout**:
   - Replace the single `runs-on: ubuntu-latest` job with a matrix covering both `ubuntu-latest` and `windows-latest` (`fail-fast: false`), setting `timeout-minutes: ${{ matrix.timeout }}` (keeping `15` minutes for Ubuntu and giving Windows `35`–`40` minutes to absorb cold-cache C/DLL builds while warm-cache PR builds remain fast).
2. **Explicit `bash` shell for cross-platform `run:` steps**:
   - Set `defaults: run: shell: bash` on the job so every shell step (`scripts/ci-lake-build.sh`, `oracle-roundtrip`, and the `examples/*.txt` loop) runs under Git Bash on `windows-latest` rather than PowerShell (`pwsh`).
3. **Reuse existing OS-partitioned caches**:
   - Both `actions/cache` keys already include `${{ runner.os }}` (and `${{ runner.arch }}` for `.lake`), so Ubuntu and Windows maintain isolated `~/.elan` and `.lake` caches with no key collisions.
4. **Windows `.exe` binary paths in Gates 2 and 3**:
   - Resolve `exe_ext=".exe"` when `${{ runner.os }} == 'Windows'` (else `""`) so `Check Oracle parsing` invokes `.lake/build/bin/oracle-roundtrip${exe_ext}` and `Check example games` checks and invokes `.lake/build/bin/mtg-demo${exe_ext}`.
5. **Bounded concurrency for `examples/*.txt` replay**:
   - Cap concurrent `mtg-demo` background jobs (for example using a portable job-slot limit tied to `nproc` / a small cap on Windows) instead of spawning every example file simultaneously, preventing memory/process-creation thrashing on Windows runners while preserving parallel execution.

### Step 4: Update Policy & Architecture Documentation

Following [`AGENTS.md`](AGENTS.md)'s documentation policy (no source line numbers/ranges; no volatile exact counts):

1. **[`AGENTS.md`](AGENTS.md)**:
   - Add a new section **`Windows-safe Lake shared library topology (no dynlib → plugin dependencies)`** immediately following `Acyclic Lean modules (no @[extern] / @[export] forward hooks)`:
     - Explain **why**: Lake classifies a `[[lean_lib]]` as a `plugin` (`LeanLib.isPlugin`) iff it has a single root whose initialization stem matches `libName`, and as a `dynlib` otherwise. `computeModuleDeps` separates `mkLoadOrder` outputs into `setup.dynlibs` and `setup.plugins`; Lean loads all `setup.dynlibs` before any `setup.plugins`, and `lake build` (`compileLeanModule`) does not put `.lake/build/lib` on `PATH`. On Windows (`linkDeps := Platform.isWindows`), any `dynlib` depending on a `plugin` fails `LoadLibrary` with Win32 error `126` (`ERROR_MOD_NOT_FOUND`) during `lake build` (even if `lake serve` masks it via `Workspace.augmentedPath`).
     - State **what to do**: Never let a `dynlib` library depend (directly or transitively) on a `plugin` library. For single-module precompiled libraries with no submodules (such as `Mtg.Engine.Agent` and `Mtg.Engine.OracleData`), set `roots = []` alongside explicit `globs` (matching `Mtg.Engine.Game`) so they remain `dynlib`s. Never set `roots = []` on a prefix-owning library (such as `Mtg.Engine.Catalog`) without enumerating its submodules, and never convert `Mtg.Engine.Fixture` to a `dynlib` while `Mtg.Engine.Catalog` remains a `plugin`.
     - Document **enforcement**: `scripts/check-lake-dynlib-order.py` (invoked by [`scripts/ci-lake-build.sh`](scripts/ci-lake-build.sh)) and the `windows-latest` job in [`.github/workflows/lean_action_ci.yml`](.github/workflows/lean_action_ci.yml).
2. **[`docs/architecture.md`](docs/architecture.md)**:
   - Update the `Lake Plugin Hierarchy & Build Architecture` table rows for `Mtg.Engine.Agent` and `Mtg.Engine.OracleData` to reflect `roots = []` with explicit single-module `globs` (`dynlib` classification) and keep `dynlib` vs. `plugin` terminology accurate.
   - Add **Engineering Invariant 5: Windows-Safe Shared Library Load Order (No `dynlib` → `plugin` Dependencies)** directly after Invariant 4 (`Acyclic Native Linking`).
   - Update **Verification Gate 1** to note `scripts/check-lake-dynlib-order.py` alongside the `extern`/`export` check and note dual-OS (`ubuntu-latest` + `windows-latest`) CI execution.
3. **[`docs/game-evaluation.md`](docs/game-evaluation.md)**:
   - Align any prose describing `Mtg.Engine.Agent` / `MtgDemoCore` shared-library setup if needed so terminology stays consistent with [`docs/architecture.md`](docs/architecture.md).

### Step 5: Optional Upstream Lean 4 / Lake Follow-Up (Non-Blocking)

Independently of this repository's fix, the underlying issue can optionally be reported upstream to `leanprover/lean4`:
- `Lake.computeModuleDeps` (`Lake/Build/Module.lean`) breaks topological dependency order when partitioning `mkLoadOrder impLibs` into separate `dynlibs` and `plugins` lists, while `Lean.Elab.runFrontend` (`Lean/Elab/Frontend.lean`) loads all `setup.dynlibs` before `Lean.importModules` loads `setup.plugins`, and `Lake.compileLeanModule` (`Lake/Build/Actions.lean`) does not set `PATH` to `Workspace.augmentedPath` (`.lake/build/lib`) on Windows—so `lake build` hits Win32 error `126` whenever a `dynlib` depends on a `plugin` (`Lean.Server.FileWorker.SetupFile` performs the same `dynlibs`-before-`plugins` load, but `Lake.serve` incidentally masks it on Windows via `Workspace.augmentedEnvVars` / `Workspace.augmentedPath`).
- This plan does **not** depend on any upstream toolchain change; Steps 1–4 fully resolve and prevent the issue on Lean `v4.36.0` and future toolchains.

---

## 4. Verification Plan (for the Implementation PR)

1. **Local Windows full build & Gates 1–3**:
   - Run `LEAN_ABORT_ON_PANIC=1 bash scripts/ci-lake-build.sh --wfail` on Windows and verify:
     - `extern`/`export` attribute check passes (`0` hits).
     - `scripts/check-lake-dynlib-order.py` passes (`0` `dynlib` → `plugin` violations).
     - `lake build --wfail` completes with exit code `0`, `0` warnings, and `0` panics—specifically building `Mtg.Demo.Cli`, `Mtg.Demo.RenderTests`, `Mtg.Demo.Loop`, `Mtg.Demo`, `Mtg.Demo.Check*`, and `.lake/build/bin/mtg-demo.exe`.
   - Inspect `.lake/build/ir/Mtg/Demo/Cli.setup.json` and `.lake/build/ir/Mtg/Demo/RenderTests.setup.json` to confirm `mtg_Mtg_Engine_Agent.dll` appears in `"dynlibs"` **before** `mtg_MtgDemoCore.dll`, with `"plugins"` empty (`[]`) in `Cli.setup.json` and `[mtg_Mtg_Engine_Catalog.dll, mtg_Mtg_Engine_Fixture.dll]` in `RenderTests.setup.json`.
   - Run Gate 2: `.lake/build/bin/oracle-roundtrip.exe` (`model_fails 0 roundtrip_fails 0 fails 0`).
   - Run Gate 3: replay all `examples/*.txt` against `.lake/build/bin/mtg-demo.exe --check --input <file>`.
2. **Negative tests of `scripts/check-lake-dynlib-order.py`**:
   - Verify the script rejects a synthetic [`lakefile.toml`](lakefile.toml) with `roots = []` omitted on `Mtg.Engine.Agent` (reporting the exact `MtgDemoCore` → `Mtg.Engine.Agent` violation via `Mtg.Demo.Commands` → `Mtg.Engine.Agent`).
   - Verify the script rejects a synthetic [`lakefile.toml`](lakefile.toml) with `roots = []` on `Mtg.Engine.Fixture` while `Mtg.Engine.Catalog` remains a `plugin` (reporting `Mtg.Engine.Fixture` → `Mtg.Engine.Catalog`).
   - Verify the script ignores `import` tokens appearing inside `--` line comments, nested `/- ... -/` block comments, and docstrings.
3. **CI verification on GitHub Actions**:
   - Confirm both the `ubuntu-latest` and `windows-latest` matrix jobs in [`.github/workflows/lean_action_ci.yml`](.github/workflows/lean_action_ci.yml) pass all three gates, save their respective Lake caches cleanly, and complete within their timeout budgets.

---

## 5. Risks & Edge Cases

- **Incremental `.lake` caches when flipping `isPlugin`**: Lake's `Module.recFetchPreSetup` hashes the linked DLL artifacts rather than `Dynlib.plugin`. On a local Windows checkout where `Mtg.Demo.Cli` / `Mtg.Demo.RenderTests` previously failed, those modules have no cached `.olean` and immediately rebuild with updated `.setup.json` files without needing `lake clean` or relinking `mtg_Mtg_Engine_Agent.dll`. On already-cached Linux builds, existing `.olean`s remain valid and future rebuilds pick up the updated `computeModuleDeps` partition automatically.
- **Cold Windows CI duration**: The first `windows-latest` run has an empty Windows `.lake` cache and must compile all Lean modules and C/DLL targets from scratch; setting the Windows job timeout to `35`–`40` minutes with `fail-fast: false` ensures the initial cache-populating run succeeds and does not cancel Ubuntu checks.
- **Windows Git Bash Python resolution**: On `windows-latest`, `python3` can resolve to the Microsoft Store stub rather than the hosted Python installation; probing `python3` then `python` with `-c 'import tomllib'` in [`scripts/ci-lake-build.sh`](scripts/ci-lake-build.sh) prevents false failures.
- **Prefix-owning libraries**: Adding `roots = []` is safe only for libraries whose modules are fully enumerated in `globs` (like `Mtg.Engine.Game`, `Mtg.Engine.Agent`, and `Mtg.Engine.OracleData`). Libraries relying on `roots` for submodule prefix ownership (like `Mtg.Engine.Catalog`) must not drop `roots` without explicitly enumerating all submodules.
