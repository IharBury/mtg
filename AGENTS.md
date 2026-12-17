# Agent instructions

Always pull the latest commits before making any changes.

- Fetch and update the local checkout from the remote first.
- Do not edit files, create a feature branch, or commit from a stale checkout.
- If work starts from `main` (or another base branch), fetch that branch and start from its latest remote commit.

```sh
git fetch origin main
git pull --ff-only origin main
```

## Oracle card text source

Use official Gatherer Oracle text as the authoritative source for card definitions and Oracle rulings. When Scryfall does not match Gatherer, use Gatherer.

## Documentation

Write documentation so routine code edits do not force mechanical doc updates. This policy applies to living documentation (`docs/`, `README.md`).

- **No line numbers or line ranges**: Do not cite source line numbers or line ranges in Markdown links (`#L123`, `#L10-L20`) or prose (`File.lean:123`, `L530–694`).
  - Reference code by file path and symbol/declaration name (for example, `` [`evalLayer3`](../Mtg/Engine/Game/Layers/Layer13.lean) `` or `` `evalLayer3` in [`Layer13.lean`](../Mtg/Engine/Game/Layers/Layer13.lean) ``).
  - Reference sections of other Markdown documents by file path and heading anchor (for example, `` [`architecture.md`](./architecture.md#non-goals-unmodeled-cr-subsystems) ``).
- **No volatile exact counts**: Do not record exact counts that routinely drift as code or data evolves—such as file or directory line counts, file/module counts, constructor or field counts, `#guard`/test counts, or total catalog/ruling/example counts.
  - State durable design invariants, bounds, or rule-defined quantities instead (for example, "`< 100` constructors vs. Lean 4's `LeanMaxCtorTag = 243`", "the four CR 113.3a–d ability categories", "CR 613 Layers 1–7d", or "all cards in `supportedCatalogCards`").
- **Single source of truth for Comprehensive Rules coverage**: Record rule-by-rule support status, implementation notes, known gaps, formal-proof scope, and code cross-references only in the section subdocuments under `docs/comprehensive-rules/`. Keep [`docs/comprehensive-rules.md`](docs/comprehensive-rules.md) as the support-status legend and section index without duplicating summaries, statuses, module lists, or gap lists from its subdocuments, and do not duplicate Comprehensive Rules coverage in [`README.md`](README.md).

## Acyclic Lean modules (no `@[extern]` / `@[export]` forward hooks)

Do not use `@[extern]`, `@[export]`, `attribute [extern]`, or `attribute [export]` attributes in `Mtg/` to work around circular module dependencies or forward-reference declarations defined in downstream modules.

- **Why**: Lake builds precompiled libraries (`precompileModules = true`) as per-module native shared libraries. On Windows (PE/COFF DLLs), every symbol referenced by a module DLL must be resolved when that DLL is linked; forward `@[extern]` symbols exported only by a downstream module cause unresolved external symbol linker errors, even when ELF/Mach-O builds tolerate lazy symbol lookup.
- **What to do instead**:
  1. **Split or reorder modules statically** so lower modules only import what they need (for example, `Mtg/Engine/Game/ActivationCosts/Reservations.lean` and `Mtg/Engine/Game/ManaAbilities/PlainTap.lean`, or `Mtg/Engine/Game/Leaving/Permanent.lean` below `Entering.lean` with `Leaving/Redirect.lean` and `StateBasedActions.lean` above `ProposalResume.lean`).
  2. **Tie cross-module recursion purely in Lean** by parameterizing lower-module helpers with an explicit callback record or function type (`*With` variants), closing the recursive knot inside a downstream `mutual` block, and defining the hook record/callback and hook-free wrappers after the block's `end` (for example, `MovementHooks` in `Mtg/Engine/Game/Expiry/Core.lean` / `Mtg/Engine/Game/Movement.lean`, and `TrampolineDrain` in `Mtg/Engine/Game/TriggerMatch/Batch.lean` / `Mtg/Engine/Game/Trampoline.lean`).
  3. **Yield via explicit trampoline frames** (`TaskFrame` / `WorkStep` / `PostStep`) instead of making synchronous downward-to-upward calls (for example, chaining `.sbaFixpoint` from `Interpreter/DamageLife.lean` instead of calling `StateBasedActions.checkSBA` directly).
- **Enforcement**: `scripts/ci-lake-build.sh` rejects any `extern` or `export` attribute (both `@[...]` and `attribute [...]`, including same-line and multi-line forms) under `Mtg/` before invoking `lake build`.

## Windows-safe Lake shared library topology (no dynlib → plugin dependencies)

Never allow a Lake `dynlib` library (`LeanLib.isPlugin = false`) to depend directly or transitively on a Lake `plugin` library (`LeanLib.isPlugin = true`) among reachable `:shared` libraries.

- **Why**: Lake classifies a `[[lean_lib]]` as a `plugin` (`LeanLib.isPlugin`) if and only if it has a single root whose initialization stem matches `LeanLib.libName` (including any `"lib"` prefix from `libPrefixOnWindows` on Windows), and as a `dynlib` otherwise. `Lake.computeModuleDeps` partitions `mkLoadOrder` outputs into separate `setup.dynlibs` and `setup.plugins` arrays; Lean (`runFrontend` / `importModules`) loads all `setup.dynlibs` before any `setup.plugins`, and `lake build` (`Lake.compileLeanModule`) does not add `.lake/build/lib` to `PATH`. On Windows (`linkDeps := Platform.isWindows`), every cross-library `:shared` dependency is recorded in the dependent DLL's PE Import Directory, so any reachable `:shared` `dynlib` depending on a `plugin` fails `LoadLibrary` with Win32 error `126` (`ERROR_MOD_NOT_FOUND`) during `lake build` (even when `lake serve` masks it via `Workspace.augmentedPath`).
- **What to do**:
  - Keep all shared libraries imported by reachable `:shared` `dynlib` libraries classified as `dynlib`s. For single-module precompiled libraries with no submodules (such as `Mtg.Engine.Agent`, `Mtg.Engine.OracleData`, and `Mtg.Engine.ManaFlow`), set `roots = []` alongside explicit `globs` (matching `Mtg.Engine.Game`) so Lake classifies them as `dynlib`s.
  - Never set `roots = []` on a prefix-owning library (such as `Mtg.Engine.Catalog`) without enumerating all of its submodules in `globs`, or ownership of those submodules silently falls back to an earlier library.
  - Never convert `Mtg.Engine.Fixture` to a `dynlib` (`roots = []`) while `Mtg.Engine.Catalog` remains a `plugin`—`Fixture` imports `Catalog`, so doing so would introduce a `dynlib` → `plugin` error `126` on `mtg_Mtg_Engine_Fixture.dll`.
- **Enforcement**: `scripts/check-lake-dynlib-order.py` (invoked by `scripts/ci-lake-build.sh` before `lake build`) statically enforces this invariant and shared-library hygiene on every build, and the `windows-latest` matrix job in `.github/workflows/lean_action_ci.yml` verifies full native Windows builds, Oracle round-trips, and example replays in CI.

## Function contracts, naming conventions & proof soundness

Explicit function pre-conditions (proof-carrying `Prop` arguments) and post-conditions (extrinsic kernel-checked `theorem`s) follow a uniform naming, placement, and soundness policy across `Mtg/` (see [`docs/function-contracts.md`](docs/function-contracts.md)):

- **Naming conventions**:
  - **Pre-condition predicates**: name type/state invariant predicates consistently—for example `<Type>.Valid`, `Game.HasPlayer`, `Game.HasObject`, `Game.CoreInv`, `StateIndex.ObjectsValid`, `StateIndex.EventsValid`, `StateIndex.Valid`, `DeckValid`, and `CounterBag.Canonical`.
  - **Proof arguments**: use descriptive `h`-prefixed binders (`hvalid`, `hplayer`, `hobj`, `hi`, `hid`, `hzone`, `hne`, `hle`) with explicit types (respecting `autoImplicit = false` and `relaxedAutoImplicit = false` in `lakefile.toml`). Reserve auto-discharged defaults (`:= by decide`, `:= by omega`) for leaf constant-time obligations only.
  - **Post-condition theorems**: name theorems `<fn>_<property>`—for example `*_lt`, `*_size`, `*_mem`, `*_valid`, `*_ne_zero`, `*_perm`, `*_sound`, `*_complete`, `*_iff`, `*_preserves_<inv>`, `*_id`, and `*_zone`.
  - **Companion proof modules**: place Tier-B behavioral, algebraic, and multi-step proof suites in `Mtg/Engine/Proofs/<Domain>.lean` and re-export them from `Mtg/Engine/Proofs.lean` (imported by `Mtg/Engine.lean`). Keep Tier-A pre-condition predicates and lightweight composable post-condition lemmas needed by downstream callers co-located in the defining module.
- **Retired unchecked accessors & panic hygiene**:
  - Unchecked `Game.player` and panicking `Game.object!` are retired from production `Mtg/Engine/Game/State/Core.lean` and live strictly as test-fixture-only shorthands in `Mtg/Engine/Fixture.lean` (never imported by production engine, agent, or demo modules). Production code must use proof-carrying `Game.playerOf` / `Game.object` or checked `Game.findPlayer?` / `Game.playerName` / `Game.findObject?`.
  - Do not introduce unchecked `[i]!`, `set!`, `eraseIdx!`, `getLast!`, `back!`, `toNat!`, `panic!`, or `unreachable!` calls in production `Mtg/` modules outside the explicit compile-time catalog boundary (`parseOracleCard!` in `Mtg/Engine/Card/ParseOracle.lean`) and test-harness smoke helpers (`mustApply`, `applyIdle`, `skipTo`, `skipToPending` in `Mtg/Engine/Game.lean`).
- **Non-precompiled proof topology**: `Mtg.Engine.Proofs` and `Mtg.Engine.Proofs.*` belong to non-precompiled `Mtg.Engine` (`precompileModules = false`) so deep proof elaboration emits zero C/DLL compilation work and compiles in parallel with `Mtg.Engine.Tests`. Never import `Mtg.Engine.Proofs` (or any submodule) from any reachable `:shared` library (`dynlib` or `plugin`) or from `MtgDemo` / `mtg-demo` / `oracle-roundtrip`.
- **Zero `sorry`, zero `axiom`, zero `admit`**:
  - Do not introduce `sorry`, `admit`, bare `axiom` declarations, or soundness-weakening options (`warningAsError false`, `warn.sorry false`, `debug.skipKernelTC true`, `debug.proofAsSorry true`, `debug.byAsSorry true`, `debug.terminalTacticsAsSorry true`) in `Mtg/` or `lakefile.toml`.
  - **Enforcement**: `scripts/ci-lake-build.sh` runs `scripts/check-lean-soundness.py` before invoking `lake build` to statically reject bare `axiom` declarations, `admit`, and soundness-weakening `set_option` / `lakefile.toml` overrides, and CI invokes `scripts/ci-lake-build.sh --wfail` so any `sorry` warning or runtime panic fails the build.
