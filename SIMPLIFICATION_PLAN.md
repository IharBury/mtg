# Codebase Simplification Plan — `Mtg.Engine`

This document defines a staged, dependency-ordered plan to simplify `Mtg.Engine`, `MtgDemo`, and the build/test pipeline while preserving full gameplay and Oracle round-trip functionality and materially improving **correctness**, **readability**, **compilation and execution speed**, and **extensibility**.

Every phase is designed to be independently mergeable and verified against all repository gates (`LEAN_ABORT_ON_PANIC=1 bash scripts/ci-lake-build.sh --wfail`, `lake exe oracle-roundtrip`, and scripted session replays across `examples/*.txt`). All documentation updates performed under this plan follow [`AGENTS.md`](AGENTS.md) (no source line numbers or volatile exact counts).

> **Progress**: **Phase 1** (Option A of [Decision D1](#d1-bulk-test-execution-model-phase-1)) is completed in PR #731; **Phases 2–10** remain planned.

---

## 1. Root Causes of Incidental Complexity

Recent work in [`EVENT_ALIGNMENT_PLAN.md`](EVENT_ALIGNMENT_PLAN.md) repeatedly surfaced regressions in the same clusters: continuation probing, `.playFromExile` log deferral, simultaneous `.copy`/`.control`/emblem expiry, CR 613 layer fast paths / LKI reconstruction, and `Demo.hasUniqueManaPayment` / spell-cost parity. A full audit of the codebase traces those recurring issues—along with compile and execution overhead—to seven structural root causes:

| # | Root Cause | Where It Lives | Impact Across the Five Goals |
|---:|---|---|---|
| **1** | **Stacked Serial Build & Interpreted Re-evaluation** *(partially resolved in Phase 1 / PR #731)* | [`lakefile.toml`](lakefile.toml), [`Mtg/Engine/Game/`](Mtg/Engine/Game), [`Mtg/Engine/Card/`](Mtg/Engine/Card), [`OracleData.lean`](Mtg/Engine/OracleData.lean), [`Mtg/Engine/Tests/`](Mtg/Engine/Tests) | Phase 1 precompiled [`OracleData.lean`](Mtg/Engine/OracleData.lean) (`-O0`), split `Mtg.Engine.Card` into `Mtg.Engine.CardModel` and `Mtg.Engine.OracleParser`, moved full-catalog and ruling-coverage scans into native [`Mtg/OracleRoundtrip.lean`](Mtg/OracleRoundtrip.lean), and flattened/sharded the ruling, card, and event test suites. Remaining work (Phases 2, 7, 9): `Mtg.Engine.Game` still sits on a long linear import chain and is forced to `-O0`, and `Mtg.Engine.CardModel` / `Mtg.Engine.OracleParser` (`Card/Parser/*`) still compile largely serially with `ToOracle` printers on the parser's import path. |
| **2** | **Conflated Work & Control Flow → Speculative Shadow Interpreter** | [`Decisions.lean`](Mtg/Engine/Game/Decisions.lean), [`Event.lean`](Mtg/Engine/Game/Event.lean), [`Core.lean`](Mtg/Engine/Game/Core.lean) | Over half of [`Decisions.lean`](Mtg/Engine/Game/Decisions.lean) is a speculative dry-run shadow interpreter (`probeRestorePendingCore`, `advanceProbeOnResumeCore`, `classify*` shadow mirrors, parallel continuation AST walkers) that runs live inside [`resumePendingReplacementCore`](Mtg/Engine/Game/Decisions.lean) before executing `.seq` steps and requires circular `@[extern]` hooks in [`Core.lean`](Mtg/Engine/Game/Core.lean). Shadow mirrors drift from runtime handlers whenever control flow changes. |
| **3** | **Dual Execution Architecture** | [`Pending.lean`](Mtg/Engine/Game/Pending.lean), [`Event.lean`](Mtg/Engine/Game/Event.lean), [`Interpreter.lean`](Mtg/Engine/Game/Interpreter.lean), [`ResolutionChoices.lean`](Mtg/Engine/Game/ResolutionChoices.lean), [`Leaving.lean`](Mtg/Engine/Game/Leaving.lean) | Although cards parse into the card-agnostic [`Instruction`](Mtg/Engine/Card/Ability.lean) AST, execution still routes back into a large set of card-specific `ResolutionChoice`, `Pending`, `PendingReplacement`, `PostStep`, and `InterpCont` constructors—requiring fragile AST-shape interception in [`resumeInterpreter`](Mtg/Engine/Game/Interpreter.lean), huge multi-way matches across engine/UI files, and many hand-rolled pause-safe batch loops and CR 616.1 replacement loops. |
| **4** | **Untyped Logs & Missing Direct State → Time-Travel & Bipartite Matching** | [`Core.lean`](Mtg/Engine/Game/Core.lean), [`Leaving.lean`](Mtg/Engine/Game/Leaving.lean), [`Phasing.lean`](Mtg/Engine/Game/Phasing.lean), [`Turns.lean`](Mtg/Engine/Game/Turns.lean), [`Event.lean`](Mtg/Engine/Game/Event.lean) | Untyped `.playFromExile` string logs spawned `deferPlayFromExileLogs` flags, `fromEventIdx?` threading, continuation-tree splicing (`emitExpiredPlayFromExileLogs`), and a Dulmage–Mendelsohn maximum-bipartite-matching log disambiguator (`hasPlayFromExileLoggedInSlice`) that replays `g.events` from the beginning. Missing `isInitial` tags on `materializeObject`, incremental summoning sickness, combat-blocked/attacking-alone snapshot flags on `EventObject`, a phased-out controller field on `Status`, and departed-turn-skip events spawned large historical time-travel scanners (`InitialMaterializeIndex`, `HistGlobalState`/`mkHistoricalGameAt`, `lkiCombatWindow`, `departedNextTurnWouldHaveBegunSince`). |
| **5** | **`Core.lean` Monolith & Duplicated Pipelines** | [`Core.lean`](Mtg/Engine/Game/Core.lean), [`Event.lean`](Mtg/Engine/Game/Event.lean), [`EvalExpr.lean`](Mtg/Engine/Game/EvalExpr.lean), [`Movement.lean`](Mtg/Engine/Game/Movement.lean), [`Damage.lean`](Mtg/Engine/Game/Damage.lean), [`Tokens.lean`](Mtg/Engine/Game/Tokens.lean), [`Casting.lean`](Mtg/Engine/Game/Casting.lean) | Placing `closeBatch`/`matchTriggers` in [`Core.lean`](Mtg/Engine/Game/Core.lean) pulled CR 613 Layers 1–7d, ETB replacements, effect expiry, proposal reversal, and a parallel static expression evaluator (`evalStatic*Core`) into one monolith and locked [`Event.lean`](Mtg/Engine/Game/Event.lean) into a mutual inductive knot for `PendingReplacement`..`GameEvent`. Simultaneous expiry, counter-put, `PlayPermission` ranking, source-cost payment, spell casting, and `ObjectPred` evaluation are duplicated across modules. |
| **6** | **Overlapping Mana Solvers & UI Rules Leakage** | [`Mana.lean`](Mtg/Engine/Mana.lean), [`ManaAbilities.lean`](Mtg/Engine/Game/ManaAbilities.lean), [`LandsAndMana.lean`](Mtg/Engine/Game/LandsAndMana.lean), [`Casting.lean`](Mtg/Engine/Game/Casting.lean), [`Agent.lean`](Mtg/Engine/Agent.lean), [`Demo.lean`](Mtg/Demo.lean) | Mana payment and affordability are re-implemented across engine, AI, and CLI layers; a large portion of [`Demo.lean`](Mtg/Demo.lean) is rules legality (`hasGameStatePriorityAction`) and `hasUniqueManaPayment` (including a mutually recursive runtime Card-AST walker `spellManaSpentInterest` and exponential subset-bitmask enumeration `1 <<< n`). |
| **7** | **Card AST / Printer / Parser Boilerplate & Dead Legacy Code** | [`TypeLine.lean`](Mtg/Engine/TypeLine.lean), [`Mtg/Engine/Card/`](Mtg/Engine/Card), [`Mtg/Engine/Card/Parser/`](Mtg/Engine/Card/Parser) | Handwritten `HasTextChange` and `DiscourseBind` traversals repeat boilerplate and already miss fields; parallel `ToOracle` printers sit on the parser's serial import path; parser string helpers allocate lowercased strings and `Array Char` conversions on every branch; [`CardSubtype`](Mtg/Engine/TypeLine.lean) duplicates subtype tables via positional `ofNat`; and dead legacy parser/normalizer/builder code remains in the tree. |

### Architecture Transformation Overview

```mermaid
flowchart LR
    subgraph Before["Baseline Architecture (Pre-Phase 1)"]
        direction TB
        B1["CardModel + Parser + Printers\n(single plugin, long serial chain)"] --> B2["Mtg.Engine.Game Linear Import Chain\n(-O0, monolithic Core and Decisions)"]
        B2 --> B3["Live Shadow Probe + Legacy Prompts\n+ Circular extern Hooks"]
        B2 --> B4["Serial Test Chain + Unprecompiled OracleData\n+ Repeated Catalog Re-parses"]
    end

    subgraph After["Target Architecture (Parallel and Unified)"]
        direction TB
        A1["CardModel (-O1)"] --> A2["Wide Game DAG (Split Core)\nTaskFrame Trampoline + 8 Choice Primitives\nUnified Layers, EvalExpr, Expiry, ManaSolver"]
        A1 --> A3["Parallel Parser and PrintOracle (-O1)\n(LowerSlice TextScan, HashMap dispatch)"]
        A4["Precompiled OracleData (-O0)"] --> A5["Flattened Parallel Test Suites\n+ Native Catalog and Round-Trip Gate"]
        A2 --> A5
        A3 --> A5
    end

    Before ==> After
```

---

## 2. Live Correctness Defects & Hazards Addressed by This Plan

Beyond reducing code size and complexity, the simplifications below directly resolve concrete defects and fragility already present on `main`:

1. **Multi-application of Layer-3 text changes**: [`evalLayer6Aux`](Mtg/Engine/Game/Core.lean) / [`triggeredAbilities`](Mtg/Engine/Game/Core.lean) applies `TextChange`, [`triggerModesOf`](Mtg/Engine/Game/Triggers.lean) applies `TextChange.applyEffect` again, and `runAbilityBody` inside [`resolveTop`](Mtg/Engine/Game/SpellResolution.lean) applies `TextChange.applyEffect` yet again to mode effects—corrupting chained or non-idempotent text changes.
2. **Beam Me Up & Sneak proposal drift across duplicated handlers**:
   - [`announceAdditionalCost`](Mtg/Engine/Game/PriorityActions.lean) substitutes `prop.sneakAttacker` into `costFace` but omits `prop.beamMeUpCreature`.
   - [`applyKickerToProposed`](Mtg/Engine/Game/CastExtras.lean) (kicker branch) passes `rawFace` directly to `playManaCost` while setting `explicitAltCost := prop.sneakAttacker.isSome || prop.beamMeUpCreature.isSome`, dropping Sneak and Beam Me Up alternative mana costs.
   - [`manaAbilityIndexFor`](Mtg/Engine/Game/ManaAbilities.lean) and [`tapForMana`](Mtg/Engine/Game/ManaAbilities.lean) omit the `prop.beamMeUpCreature` reservation check enforced in [`activateManaAbility`](Mtg/Engine/Game/ManaAbilities.lean).
   - [`hasGameStatePriorityAction`](Mtg/Demo.lean) checks Sneak affordability while omitting Beam Me Up.
3. **Crew negative-power clamping in mana abilities**: [`activateManaAbility`](Mtg/Engine/Game/ManaAbilities.lean) and [`finishActivateManaAbilityPicksCore`](Mtg/Engine/Game/ManaAbilities.lean) accumulate `(g.power curCrew).toNat`, clamping negative creature power to `0` instead of summing signed `Int` power.
4. **Disagreeing `CostPick` classifiers**: Private `isTapCostPick` / `isBfSacCostPick` in [`Agent.lean`](Mtg/Engine/Agent.lean), local `isTapPick` in [`costPickCandidates`](Mtg/Engine/Game/ActivationCosts.lean), local `isTapPick` / `isBfSacPick` in [`assignDisjointPicks`](Mtg/Engine/Game/ActivationCosts.lean), a separate local `isBfSacPick` (with no `isTapPick`) in [`payCostPick`](Mtg/Engine/Game/ActivationCosts.lean), local `isBfSacPick` in [`finishActivateManaAbilityPicksCore`](Mtg/Engine/Game/ManaAbilities.lean), and local `isTapPick` in [`activateManaAbility`](Mtg/Engine/Game/ManaAbilities.lean) and [`hasUsableNonPlainManaAbility`](Mtg/Engine/Game/LandsAndMana.lean) disagree on removal classification: on `.custom (.removeCounters ..)`, both `ActivationCosts` copies return `false` while `Agent.isBfSacCostPick` and `finishActivateManaAbilityPicksCore`'s `isBfSacPick` fall through to `_ => true`; on `.discard*` and `.custom (.discard ..)`, `Agent.isBfSacCostPick` and `assignDisjointPicks` return `false` (and check `zones.zones.contains .battlefield` for `.custom (.exile ..)`), while `payCostPick`'s and `finishActivateManaAbilityPicksCore`'s `_ => true` arms treat `.discard*`, `.custom (.discard ..)`, and `.custom (.exile ..)` as battlefield-sacrifice picks; and `LandsAndMana` has no sacrifice classifier (`!isTapPick` treats every non-tap pick, including discard, as the removal side).
5. **Token replacement regressions**: [`replaceTokenBatchesChoice`](Mtg/Engine/Game/Tokens.lean) drops `s.abilities` when constructing a `CardDef` from `.custom s` in `.replaceTokens`, and ignores the token-spec and count payloads of `.extraTokenWith` (hardcoding `treasureToken`).
6. **Greedy twobrid payment suboptimality**: [`solveTwobridsPay`](Mtg/Engine/Mana.lean) commits to the first feasible `j` from `maxJ` down without comparing tier scores across values of `j` (unlike [`solveHybridsPayAux`](Mtg/Engine/Mana.lean)).
7. **Interpreter edge hazards**: [`resumeInterpreter`](Mtg/Engine/Game/Interpreter.lean) binds `VarId ⟨999⟩` inside a `.seq` special case, colliding with `interpChoiceVar := ⟨999⟩`; [`execPlayer`](Mtg/Engine/Game/Interpreter.lean) `.discover` moves cards to exile without checking `g.sbaPaused`; [`shiftInstrTargetSlots`](Mtg/Engine/Game/Interpreter.lean) skips nested subfields; and unhandled interactive choices silently fall back to non-interactive `cands.extract 0`.
8. **Unguarded combat panics**: [`declareAttackers`](Mtg/Engine/Game/Combat.lean) and [`declareBlockers`](Mtg/Engine/Game/Combat.lean) use unguarded `g.object!` calls (panicking instead of returning `.error` on invalid IDs) and [`declareAttackers`](Mtg/Engine/Game/Combat.lean) omits duplicate-ID checks.
9. **Layer-6 fast-path divergence**: [`evalStaticsFast`](Mtg/Engine/Game/Core.lean) omits CR 613.8 dependency resolution and folds keyword counters into initial Layer-6 state instead of applying them at CR 613.7c timestamps.
10. **Manual AST traversal omissions**: `HasTextChange EnterMods` in [`Ability.lean`](Mtg/Engine/Card/Ability.lean) omits `attackingPlayer?`; [`Condition.mentionsTarget`](Mtg/Engine/Card/Expr.lean) omits `CastContextPred.beamMeUpPaid` and `Condition.allShare`; [`instrMentionsVar`](Mtg/Engine/Card/Parser/DiscourseBind.lean) and [`substInstrX`](Mtg/Engine/Card/Parser/DiscourseBind.lean) omit nested subfields across `CreateOp`, `MoveMods`, `PermanentOp`, `InstallEffectOp`, `PlayerOp`, and `ForEach`.
11. **Card-hardcoded trigger-printer patterns**: Above its compositional `| _ => Instruction.toOracleWith` catch-all, [`instrTriggerPhrase`](Mtg/Engine/Card/TriggeredAbility.lean) intercepts specific card patterns (including patterns using wildcard `_` for ignored fields or continuation tails) to emit hardcoded multi-sentence Oracle text (for example Sturdy Shield, Zabu, Redwing, The Void, recruit, and Cloak and Dagger).
12. **Incomplete test-only predicate evaluator**: [`evalEventObjPred`](Mtg/Engine/Game/Event.lean) silently returns `true` for unmodeled `ObjectPred` constructors inside the test-only [`matchesTriggerPattern`](Mtg/Engine/Game/Event.lean) matcher.

---

## 3. Staged Simplification Plan (Four Waves, Ten Phases)

Wave 1 goes first so every subsequent refactor builds and verifies dramatically faster. Wave 2 removes the core architectural multipliers (`.playFromExile` deferral, time-travel machinery, the speculative probe interpreter, and legacy prompt/loop proliferation). Wave 3 unifies Layers 1–7d, expression evaluation, casting, non-mana costs, mana solving, and `Demo`/`Agent`. Wave 4 simplifies the Card AST, canonical `ToOracle` rendering, and the compositional Oracle parser while preserving full structural `BEq CardDef` round-trip across `supportedCatalogCards`.

---

### Wave 1 — Fast Feedback Loop & Zero-Risk Cleanup (Phases 1–2)

#### Phase 1: Build Parallelism, Catalog/`OracleData` Speedup & Test Graph Flattening *(Completed — PR #731)*

**Problem**: Clean and incremental builds were bottlenecked by a long serial module chain across `Mtg.Engine.Card`, `Mtg.Engine.Game`, and test/oracle modules; unprecompiled [`OracleData.lean`](Mtg/Engine/OracleData.lean) was reconstructed in bytecode across separate `#guard`s; and full-catalog `#guard`s redundantly re-ran `parseOracleCard!` on `supportedCatalogCards` and set card arrays despite [`Mtg/OracleRoundtrip.lean`](Mtg/OracleRoundtrip.lean) already running in CI.

**Completed Changes**:
1. **Precompiled `Mtg.Engine.OracleData`** in [`lakefile.toml`](lakefile.toml) (`precompileModules = true`, `moreLeancArgs = ["-O0"]` to avoid Clang optimization overhead on the flat data initializer, zero dependencies so it compiles in parallel with `Color` and `CardModel`). Relocated its in-module `#guard`s into [`OracleDataGuards.lean`](Mtg/Engine/Tests/OracleDataGuards.lean) and replaced the `O(N^2)` `List.eraseDups` uniqueness check with `Std.HashSet String`.
2. **Split `Mtg.Engine.Card` into two precompiled plugins** in [`lakefile.toml`](lakefile.toml):
   - `Mtg.Engine.CardModel` (`precompileModules = true`, `-O1 -mllvm -regalloc=fast`, explicit `roots` list): `Color`, `Mana`, `Turn`, `TypeLine`, `Zone`, and `Card` AST/model modules up through [`CardDef.lean`](Mtg/Engine/Card/CardDef.lean).
   - `Mtg.Engine.OracleParser` (`precompileModules = true`, `-O1 -mllvm -regalloc=fast`): `roots = ["Mtg.Engine.Card.OracleNorm", "Mtg.Engine.Card.ParseOracle"]` and `globs = ["Mtg.Engine.Card.OracleNorm", "Mtg.Engine.Card.Parser.+", "Mtg.Engine.Card.ParseOracle", "Mtg.Engine.Card"]` (omitting `"Mtg.Engine.Card"` from `roots` so `CardModel` and `OracleParser` remain disjoint).
   - Relocated in-module `#guard`s out of precompiled `CardModel` and `Game` modules into [`CardModelGuards.lean`](Mtg/Engine/Tests/CardModelGuards.lean) and [`GameGuards.lean`](Mtg/Engine/Tests/GameGuards.lean) (alongside [`CardGuards.lean`](Mtg/Engine/Tests/CardGuards.lean)) so `Mtg.Engine.Game` starts compiling as soon as `CardDef` finishes, in parallel with `Mtg.Engine.OracleParser`. Only [`OracleNorm.lean`](Mtg/Engine/Card/OracleNorm.lean) retains in-module `#guard`s pending Phase 2's legacy normalizer cleanup.
3. **Eliminated redundant elaboration-time catalog re-parsing**:
   - Moved full-catalog invariants (`modellingError?`, per-set sizes and `Std.HashSet` name uniqueness, FRA prepare-face completeness checking `prepareFace.spellEffect.isSome` on every prepare-face card in `realityFractureCards`, full `supportedCatalogCards` structural `BEq CardDef` round-trip, and MSH/FRA/FRC/TRK/TRC catalog-to-ruling card-name scans—replacing deleted `CatalogSmoke.lean` and `MshOracleTests7.lean` and stripping scans from [`Tests/ParseOracle.lean`](Mtg/Engine/Tests/ParseOracle.lean), [`FraOracleTests3.lean`](Mtg/Engine/FraOracleTests3.lean), [`FrcOracleTests.lean`](Mtg/Engine/FrcOracleTests.lean), [`TrkOracleTests.lean`](Mtg/Engine/TrkOracleTests.lean), and [`TrcOracleTests.lean`](Mtg/Engine/TrcOracleTests.lean)) into native [`Mtg/OracleRoundtrip.lean`](Mtg/OracleRoundtrip.lean), which parses `supportedCatalogCards` once per CI run. Kept fast synthetic/unit `#guard`s in [`Tests/ParseOracle.lean`](Mtg/Engine/Tests/ParseOracle.lean).
   - Removed `#guard`s from [`Catalog.lean`](Mtg/Engine/Catalog.lean) and set catalog modules ([`MarvelSuperHeroes.lean`](Mtg/Engine/Catalog/MarvelSuperHeroes.lean), [`RealityFracture.lean`](Mtg/Engine/Catalog/RealityFracture.lean), [`StarTrek.lean`](Mtg/Engine/Catalog/StarTrek.lean), and [`StarTrekCommander.lean`](Mtg/Engine/Catalog/StarTrekCommander.lean)); relocated individual-card spot checks into [`CatalogGuards.lean`](Mtg/Engine/Tests/CatalogGuards.lean); deleted exact-duplicate set scans ([`FraCardTests3.lean`](Mtg/Engine/FraCardTests3.lean), [`Tests/RealityFractureCommander.lean`](Mtg/Engine/Tests/RealityFractureCommander.lean), [`Tests/ParseOracle.lean`](Mtg/Engine/Tests/ParseOracle.lean)); and grouped consecutive same-card assertions in [`CatalogHobbitGuards.lean`](Mtg/Engine/Tests/CatalogHobbitGuards.lean).
4. **Flattened test import chains and pruned dead imports**:
   - Extracted `#guard`-free [`Mtg/Engine/Tests/Common.lean`](Mtg/Engine/Tests/Common.lean) (importing only `Catalog`, `Fixture`, `Game`, with 2-arg `Mtg.Engine.Tests.Idle.settle` namespaced separately from `Mtg.Engine.FraCardTests2.settle`) holding shared helpers previously trapped inside `#guard`-heavy modules (`Tests/Turns`, `Tests/Auras`, `Tests/Abilities`, `Tests/Effects`, `Tests/Equipment`, `Tests/Activation`, `FraOracleTests*`, `FraCardTests*`, `MshOracleTests`, and `OracleRulingTests`). Test modules using `Effect.*` / `TriggeredAbility.*` builders now import `#guard`-free [`Tests/Builders.lean`](Mtg/Engine/Tests/Builders.lean) directly (building in parallel with `Game`) instead of transitively via [`Tests/Helpers.lean`](Mtg/Engine/Tests/Helpers.lean). A subset of gameplay and ruling suites still directly import narrow named-fixture test modules (such as `Tests/Turns`, `Tests/Auras`, `Tests/Elves`, `Tests/Equipment`, `Tests/Pathmaker`, `Tests/Removal`) where they assert on shared game-state fixtures.
   - Sharded [`OracleRulingTests.lean`](Mtg/Engine/OracleRulingTests.lean) (`OracleRulingTests2`–`4`) and [`MshOracleTests.lean`](Mtg/Engine/MshOracleTests.lean) (`MshOracleTests1b`–`1d`) into independent parallel modules.
   - Split deleted `Events/Base.lean` into `#guard`-free [`Events/Common.lean`](Mtg/Engine/Tests/Events/Common.lean) (shared helpers, `mustHold`, and `replayOk`, importing only `Fixture` and `Game`) plus [`Events/Part0.lean`](Mtg/Engine/Tests/Events/Part0.lean) for its `#guard`s, unblocking all `Events/Part*` shards and removing per-shard `mustHold*`/`replayOk*` duplicates.
   - Replaced `MtgDemo`'s import of the full [`Tests/Fixtures.lean`](Mtg/Engine/Tests/Fixtures.lean) barrel with narrow [`Tests/DemoFixtures.lean`](Mtg/Engine/Tests/DemoFixtures.lean) (with [`RenderTests.lean`](Mtg/Demo/RenderTests.lean) directly importing [`Tests/RealityFracture.lean`](Mtg/Engine/Tests/RealityFracture.lean) and the specific catalog modules it references), and pruned unused catalog/agent/builder imports across test modules (so [`MshOracleTests6.lean`](Mtg/Engine/MshOracleTests6.lean) depends only on `OracleData`).
5. **Added minimal precompiled fixtures in [`Fixture.lean`](Mtg/Engine/Fixture.lean)**:
   - Added small-deck precompiled 2-player, 3-player, and Two-Headed Giant starting fixtures (`miniStart`, `miniAfterDraw`, `miniAfterDrawFrame`, `miniThreePlayer`, `miniTwoHeadedGiant`) plus shared `afterDrawFrame`, replacing repeated interpreted `Start.start` deck shuffles and shrinking baseline event streams for `Game.replayEvents g.events == g` assertions in `Events/Part*`.
   - Implemented **Option A** of [Decision D1](#d1-bulk-test-execution-model-phase-1) (keeping gameplay tests as compile-time `#guard`s).

**Outcome (PR #731)**: Zero semantic change; substantial clean-build, incremental (`CardDef.lean` → `Game.Status`), and per-suite elaboration speedups (with benchmarks recorded in PR #731), bringing full CI comfortably inside the job timeout while keeping `oracle-roundtrip` runtime unchanged despite absorbing all full-catalog and ruling-coverage scans.

---

#### Phase 2: Dead/Zombie Code Removal & Immediate `Mtg.Engine.Game` DAG Parallelization

**Problem**: Empty tombstone modules and artificial linear-chain imports serialize almost all of `Mtg.Engine.Game`, while dead pre-unification helpers, builders, normalizers, and a test-only duplicate trigger matcher add maintenance and compile overhead.

**Concrete Changes**:
1. **Immediate `Mtg.Engine.Game` DAG parallelization**:
   - Delete the empty comment-only tombstone modules ([`BasePT.lean`](Mtg/Engine/Game/BasePT.lean), [`StatBonuses.lean`](Mtg/Engine/Game/StatBonuses.lean), [`Keywords.lean`](Mtg/Engine/Game/Keywords.lean), [`PowerToughness.lean`](Mtg/Engine/Game/PowerToughness.lean)) and update [`Game.lean`](Mtg/Engine/Game.lean) and [`Allocation.lean`](Mtg/Engine/Game/Allocation.lean) so [`Phasing.lean`](Mtg/Engine/Game/Phasing.lean) and [`Allocation.lean`](Mtg/Engine/Game/Allocation.lean) import [`Core.lean`](Mtg/Engine/Game/Core.lean) directly—unlocking `Phasing ‖ Allocation ‖ (Designations → EvalExpr)` immediately above `Core`.
   - Break artificial single-chain imports on modules that currently import their linear-chain predecessor only for transitive access and do not reference any symbol defined in that predecessor, replacing them with their real earlier dependencies:
     - `Attachments` (uses `Core`, not `Tokens`), `CombatAssignment` (uses `EvalExpr`, not `Movement`), `Timing` (uses `EvalExpr`, not `StateBasedActions`), and `Targeting` (uses `EvalExpr`, not `Timing`) run in parallel with `Tokens`, with `SpellTargets` depending on `Targeting` rather than `LandsAndMana` (`Tokens ‖ Attachments ‖ CombatAssignment ‖ Timing ‖ (Targeting → SpellTargets)`).
     - `Library` (uses `EvalExpr` + `Movement`, not `CombatAssignment`) and `Costs` (uses `EvalExpr` + `Movement`, not `SpellTargets`) fan out directly above `Movement`.
     - `Damage` (uses `EvalExpr` + `Movement` + `Library` + `Leaving`, not `ActivationCosts`) compiles in parallel with `StateBasedActions` and `Triggers → Entering → ActivationCosts` before rejoining at `ManaAbilities`.
     - `Pumps` (uses `Damage` + `Entering`, not `SacrificeDiscard`) compiles in parallel with `ManaAbilities → LandsAndMana → Casting → Choices → SacrificeDiscard`.
     - `CastExtras` (uses `ResolutionHelpers` + `Casting` + `SacrificeDiscard`, not `ModeledTriggers`) compiles in parallel with `ResolutionEffects → ModeledTriggers` before `Interpreter`, and `Combat` (does not reference `SpellResolution`) compiles in parallel with `LibrarySearch → ResolutionHelpers → ResolutionEffects → ModeledTriggers → Interpreter → TriggeredAbilities → SpellResolution`.
     - Above `Decisions`, `PriorityActions` (does not reference `Activation`, so `PriorityActions → ResolutionChoices` runs alongside `CastSpell → Activation`) and `Start` (uses `Allocation` + `Decisions`, not `Actions`) compile in parallel (`(CastSpell → Activation) ‖ (PriorityActions → ResolutionChoices) ‖ Start`).
2. **Delete dead legacy code in `Card`, `Catalog`, and `Tests`**:
   - Delete the dead legacy instruction parser in [`SubGrammars.lean`](Mtg/Engine/Card/Parser/SubGrammars.lean) (`parseInstructionSeq`/`parseInstructionEffect` and its unused helpers; migrate test callers to [`AbilityGrammar.parseEffectComp`](Mtg/Engine/Card/Parser/AbilityGrammar.lean)), along with the unused `parseNovelTriggeredAbilityLine` / `parseNovelTriggeredAbilityLines` pair (retaining live `stripReminderText` and `parseManaSymbol?`).
   - Delete the legacy normalizer cluster in [`OracleNorm.lean`](Mtg/Engine/Card/OracleNorm.lean) (`nameAliases`, `nameKeys`, `foldSelfReferences`, `prepareLine`, `replaceNumberWords`, `normalizePhrases`, `normalizeStructural`, `normalizeUnit`, `NormLine` / `NormLine.of` / `NormLine.unitFor` / `NormLine.structuralFor`, etc.) together with the unused [`ParseOracle.isCantBeBlockedLine`](Mtg/Engine/Card/ParseOracle.lean) wrapper and the legacy normalizer `#guard`s in [`OracleNorm.lean`](Mtg/Engine/Card/OracleNorm.lean) and [`Tests/ParseOracle.lean`](Mtg/Engine/Tests/ParseOracle.lean) that exercise them; relocate the remaining live `OracleNorm` `#guard`s (`dropReminderText`, `abilityWords`, `stripAbilityWord`, `stripAbilityWords`, `stripChaosSymbol`) into [`Tests/ParseOracle.lean`](Mtg/Engine/Tests/ParseOracle.lean) (or a sibling test module) so `Mtg.Engine.OracleParser` becomes `#guard`-free.
   - Delete the redundant manual `instance : BEq ManaCost` in [`Mana.lean`](Mtg/Engine/Mana.lean) (`a.symbols.toList == b.symbols.toList`, which duplicates `deriving BEq` on `structure ManaCost` while allocating two lists).
   - Delete dead smart constructors across `StaticAbility`, `TriggerPattern`, `CardDef`, `ActivatedAbility`, `Keywords`, `Trigger`, `ManaTypes`, `Mana`, and `Token`, and relocate test-only AST smart constructors out of precompiled `CardModel` into a test-only `Mtg/Engine/Tests/AstBuilders.lean` (updating relocated model guards in [`CardModelGuards.lean`](Mtg/Engine/Tests/CardModelGuards.lean) and [`CardGuards.lean`](Mtg/Engine/Tests/CardGuards.lean) as needed).
   - Delete dead helpers in [`Catalog.lean`](Mtg/Engine/Catalog.lean) (`basicLand`, `legendaryLand`, `tokenCreature`, `damageInstant`, `powerUpAbility`, `dualAddClause`, `gainLifeDualLand`, `conditionalDualLand`) together with the unused `hobbitDualLand` helper in [`Catalog/Hobbit.lean`](Mtg/Engine/Catalog/Hobbit.lean) that calls `dualAddClause`, dead pre-parser spell builders in [`Tests/Builders/SpellEffects.lean`](Mtg/Engine/Tests/Builders/SpellEffects.lean), and trivial tautology `#guard`s (such as `#guard (onWatch Effect.x).effect.body == Effect.x.body` and `.body != .noop` leftovers).
3. **Delete dead/zombie engine helpers & test-only trigger matcher**:
   - Delete zero-caller engine declarations (`exileTopMayCastUpTo*`, `legendaryWardSacrificeChoices`, `forEachControlledCreature`/`foldBattlefield`/`foldControlledPermanents`, the `placeSearchedHand` wrapper while keeping live `placeSearchedHandLoop`, `exilesOppDeath?`, and dead `Core.lean` event/effect queries).
   - Delete [`Event.lean`](Mtg/Engine/Game/Event.lean)'s test-only duplicate trigger matcher ([`matchesTriggerPattern`](Mtg/Engine/Game/Event.lean) and incomplete [`evalEventObjPred`](Mtg/Engine/Game/Event.lean)), migrating its unit tests to exercise the real [`Core.matchTriggers`](Mtg/Engine/Game/Core.lean).
   - Migrate unit and event tests that still reference production-unused `ReplacementEffectKind` constructors (`addCountersPut`, `drawThreeExceptFirstDrawStep`, `addLifeGain`, `multiplyLifeGain` in `Mtg/Engine/Tests/Events/Part*`), `ResolutionChoice.maySacrificeThese` (in `Mtg/Engine/Tests/Events/Part6.lean`, alongside its handlers in `Leaving`, `ResolutionChoices`, `Core`, and `Demo/Render`), or pre-unification zombie helpers (`continueDiscardTwo`, `beginVisionQuest`, `addFinalityTo`, `dealDamageLoseIndestructibleExileTo`, `dealDamageToEachCreatureMatching*`, `exilePermanentsLoop`, `exileTopPlayIfYouControlSubtype*`, `grimaExileUntilInstantOrSorcery*`, `createPermanentCopyTokens`, `runConniveObjects`, `incrementPlanSource`, `exileForLeaveTrigger`, `becomeCopyOf`, `applyPalantir`, `applyBardBowman`, `addIndestructibleCounter`/`addLifelinkCounter`/`addBurdenCounter`) onto live replacement kinds, live resolution prompts, and `applyEffect`/`applyTriggeredAbility`, then delete those helpers and dead `ReplacementEffectKind`/`PendingReplacement`/`PostStep`/`ResolutionChoice` constructors.

**Expected Improvement**: Immediate `Game` build parallelism, smaller C codegen units, and removal of dead code paths that drift from the unified interpreter.

---

### Wave 2 — Eliminate Core Architectural Multipliers (Phases 3–6)

#### Phase 3: Direct Authoritative State — Retire `.playFromExile` Deferral & Historical Time-Travel

**Problem**: Missing small authoritative fields/tags forced the engine to reverse-engineer past game states from `g.events` via Dulmage–Mendelsohn bipartite matching ([`hasPlayFromExileLoggedInSlice`](Mtg/Engine/Game/Core.lean)), `*AnyObjId` walkers ([`InitialMaterializeIndex`](Mtg/Engine/Game/Core.lean)), reverse-then-forward replay ([`HistGlobalState`](Mtg/Engine/Game/Core.lean) / [`mkHistoricalGameAt`](Mtg/Engine/Game/Core.lean)), [`lkiCombatWindow`](Mtg/Engine/Game/Core.lean), and multi-pass turn reconstruction ([`departedNextTurnWouldHaveBegunSince`](Mtg/Engine/Game/Phasing.lean)).

**Concrete Changes**:
1. **Exact `ObjectId` `.playFromExile` tracking**:
   - Add `pendingPfeCheck : Array ObjectId := #[]` on `Game` and record expiry logs with an explicit `ObjectId` (`EngineChange.logPlayFromExileExpired (oid : ObjectId) (name : String)`).
   - When [`expireEffectById`](Mtg/Engine/Game/Core.lean) expires a non-adventure/non-`whileExiled` `.playFromExile oid _` permission on an exiled card, append `oid` to `pendingPfeCheck` instead of logging inline or threading `deferPlayFromExileLogs` / `fromEventIdx?`.
   - Flush `pendingPfeCheck` at **one single boundary** (when the outermost batch closes or right before granting priority / opening a non-pause prompt when `!g.sbaPaused && g.currentBatch.isNone`): for each `oid` still in `.exile` with neither an active play permission nor a living `mayCastExiledBySource`, emit the log once and remove `oid`.
   - Delete [`hasPlayFromExileLoggedInSlice`](Mtg/Engine/Game/Core.lean), [`emitExpiredPlayFromExileLogs`](Mtg/Engine/Game/Core.lean), [`walkPfeSlot`](Mtg/Engine/Game/Core.lean), [`contEmitsPfeBeforeBoundary`](Mtg/Engine/Game/Leaving.lean), [`hasQueuedPfeEmitterAfter`](Mtg/Engine/Game/Leaving.lean), [`interpWaitEmitsPfe`](Mtg/Engine/Game/Leaving.lean), [`isPlayFromExileDeferBoundaryLeaf`](Mtg/Engine/Game/Event.lean), all `deferPlayFromExileLogs` flags, and `fromEventIdx?` fields carried solely for log deferral.
2. **Direct state replacing historical time-travel**:
   - Tag `EngineChange.materializeObject` with `isInitial : Bool` (or split `initObject` vs. `updateObject`) and delete `*AnyObjId` walkers and [`InitialMaterializeIndex`](Mtg/Engine/Game/Core.lean) / [`isInitialMaterializeWith`](Mtg/Engine/Game/Core.lean).
   - Maintain CR 302.6 summoning sickness incrementally (set `summoningSick := true` when entering the battlefield or when Layer-2 controller changes; clear when the controller's or shared team's turn begins), eliminating [`mkHistoricalGameForObjAt`](Mtg/Engine/Game/Core.lean) calls inside [`hasSummoningSickness`](Mtg/Engine/Game/Core.lean) and [`controlChanged`](Mtg/Engine/Game/Core.lean).
   - Record `blocked : Bool` and `attackingAlone : Bool` on [`EventObject`](Mtg/Engine/Game/Object.lean) at snapshot time, deleting [`lkiCombatWindow`](Mtg/Engine/Game/Core.lean), [`lkiAttackingAlone`](Mtg/Engine/Game/Core.lean), and [`lkiWasBlocked`](Mtg/Engine/Game/Core.lean).
   - Emit `TurnEvent.departedTurnSkipped (player : PlayerId)` inside [`continueStartNextTurn`](Mtg/Engine/Game/Turns.lean), collapsing [`departedNextTurnWouldHaveBegunSince`](Mtg/Engine/Game/Phasing.lean) from multi-pass event-log reconstruction to a direct scan for that event (CR 702.26m/n).
   - Store `phasedOutController : Option PlayerId` and `phasedOutEventIdx : Option Nat` on [`Status`](Mtg/Engine/Game/Status.lean) on phase-out (cleared on phase-in), deleting the duplicated `prePhaseOutLkiCtrl?` / `phaseOutControllerOf` event-log scanners in [`Leaving.lean`](Mtg/Engine/Game/Leaving.lean) and [`Phasing.lean`](Mtg/Engine/Game/Phasing.lean).
   - Store `Game.extraTurns : Array (PlayerId × EventCause)`, deleting [`pendingExtraTurnCauses`](Mtg/Engine/Game/Turns.lean)'s full `g.events` replay.
   - Capture lightweight pre-transition controller snapshots (`Array (ObjectId × Option PlayerId)`) before control-changing transitions so CR 800.4c reconciliation no longer requires [`HistGlobalState`](Mtg/Engine/Game/Core.lean) / [`reverseStepHistGlobal`](Mtg/Engine/Game/Core.lean) / [`forwardStepHistGlobal`](Mtg/Engine/Game/Core.lean) / [`mkHistoricalGameAt`](Mtg/Engine/Game/Core.lean), retiring the entire shadow-replay engine.

**Expected Improvement**: Turns `O(E^2)` historical replays and bipartite matching into `O(1)` reads, removes a major recurring regression class, and deletes brittle shadow-replay code.

---

#### Phase 4: Unified Effect Expiry (`expireEffectSet`), State Deduplication & Breaking `Event.lean`'s Mutual Knot

**Problem**: Simultaneous `.copy`/`.commandEmblem`/`.control` expiry is hand-rolled repeatedly across [`Core.lean`](Mtg/Engine/Game/Core.lean), [`Leaving.lean`](Mtg/Engine/Game/Leaving.lean), and [`Turns.lean`](Mtg/Engine/Game/Turns.lean) (requiring circular `Core ↔ Leaving` `@[extern]` hooks). [`ProposalCheckpoint`](Mtg/Engine/Game/Core.lean) duplicates almost every field of [`Game`](Mtg/Engine/Game/Core.lean), open-batch snapshot arrays are duplicated across state and events, and [`Event.lean`](Mtg/Engine/Game/Event.lean) locks `PendingReplacement`, `ContinuationFrame`, `ContinuationChange`, `EngineChange`, `GameChange`, and `GameEvent` into one `mutual` inductive block solely because `PendingReplacement.continueCheckpointReplay` carries `Array (Bool × GameEvent)`.

**Concrete Changes**:
1. **Single transactional `expireEffectSet`** (in a new `Mtg/Engine/Game/Expiry.lean`):
   - Execute the CR 611/613/800.4c expiry protocol in one place: capture lightweight pre-transition state → close transitive command emblems and [`coDepartingIds`](Mtg/Engine/Game/Leaving.lean) → expire matching `.copy` effects with one `pre → post` copy-end log pass → expire emblems, `.control`, and remaining matching effects → run the shared [`reconcileControlAfterTransition`](Mtg/Engine/Game/Leaving.lean) CR 800.4c reconciliation step once → flush `queuedLinkedExile` when outermost.
   - Fold all duplicated simultaneous-expiry sequences across [`Core.lean`](Mtg/Engine/Game/Core.lean) (`expireLeavingObjectEffectsWithLogs`, `expireWhileSourceEffects`, `restoreControlUntilSourceLeaves`), [`Leaving.lean`](Mtg/Engine/Game/Leaving.lean) (`endControlEffectsSimultaneously`), and [`Turns.lean`](Mtg/Engine/Game/Turns.lean) (`expireEffectsByDuration`, `clearEOT`, `expireUntilTurnCommandEffects`, `expireUntilNextTurnEffects`, `beginTurnStartExpiryPrefix`) into `expireEffectSet`, and have the expiry sub-steps inside `playerLeavesGameCore` (pre-expiry) and `recordRemoveCountersMulti` (post-counter-log `.whileSourceHasCounter` expiry) delegate to `expireEffectSet` (retaining `endControlEffectById`, `reconcilePostReplayDepartures`, `playerLeavesGameCore`, `recordRemoveCountersMulti`, `reconcileControlAfterTransition`, and `coDepartingIds` for their own distinct roles, with `reconcileControlAfterTransition` and `coDepartingIds` living alongside `expireEffectSet` in `Expiry.lean` so circular `@[extern]` hooks `coDepartingIdsFwd` and `reconcileControlAfterTransitionFwd` disappear).
   - Replace duplicated `.playerRule ... .untilEndOfTurn` whitelists in [`clearTurnActivations`](Mtg/Engine/Game/Turns.lean) and [`expireUntilNextTurnEffects`](Mtg/Engine/Game/Turns.lean) with a single duration predicate on `EffectDuration`.
2. **Deduplicate core game state & break `Event.lean`'s mutual block**:
   - Extract `CoreGameState` shared by [`Game`](Mtg/Engine/Game/Core.lean) and [`ProposalCheckpoint`](Mtg/Engine/Game/Core.lean) (`{ eventsSize : Nat, state : CoreGameState }`), removing field duplication and manual marshaling in [`captureProposalCheckpoint`](Mtg/Engine/Game/Core.lean) / [`restoreProposalCheckpoint`](Mtg/Engine/Game/Core.lean).
   - Extract `OpenBatchSnapshot` shared across `Game`, `EngineChange.pauseBatch`, and `PendingReplacement.restorePausedBatch`, and keep transient batch-pause board snapshots out of `Game.events` (or store minimal replay metadata).
   - Replace `PendingReplacement.continueCheckpointReplay`'s embedded `Array (Bool × GameEvent)` with event-slice indices or checkpoint-replay state stored on `Game` outside `GameEvent`, breaking the `PendingReplacement`..`GameEvent` mutual inductive cycle and shrinking `Event.lean`'s derived `BEq` C output (`PendingReplacement`..`GameEvent` derives `BEq` only; `Repr` is already omitted on game state).
   - Merge `Player.poison` into `Player.counters` ([`Player.lean`](Mtg/Engine/Game/Player.lean)), derive `Status.attacking` from `attackingTarget.isSome` and `Status.goaded` from `!goadedBy.isEmpty` ([`Status.lean`](Mtg/Engine/Game/Status.lean)), and remove the denormalized `Game.suppressInteractiveReplay` cache.

**Expected Improvement**: Single source of truth for CR 611/613/800.4c expiry, smaller `Game`/`ProposalCheckpoint`/`Event` representations, faster `Event.lean` C compilation, and fewer circular FFI hooks.

---

#### Phase 5: Typed Delimited `TaskFrame` Stack & Single Trampoline — Delete the Shadow Probe Layer

**Problem**: Because `PendingReplacement` mixes atomic rules work with control-flow ownership (priority grants, resolution completion, turn advancement) across fragmented stores (`pendingReplacement`, `outerPendingReplacements`, `interpWait?`, `afterRandom`, `resolutionFinish`, `pendingPriority`) and lacks delimited CR 734.1 proposal scopes, [`Decisions.lean`](Mtg/Engine/Game/Decisions.lean) grew a massive speculative shadow interpreter that runs live on every `.seq` step inside [`resumePendingReplacementCore`](Mtg/Engine/Game/Decisions.lean) and drove recurring regressions across consecutive phases.

```mermaid
flowchart TD
    subgraph Stack["Unified LIFO tasks : Array TaskFrame (arbitrary nesting)"]
        direction LR
        T1[".work (WorkStep)\nAtomic work; never grants priority"]
        T2[".interp (InterpState)\nSuspended Instruction interpreter"]
        T3[".proposalScope (ckpt, caster, onComplete)\nDelimited CR 734.1 unwind boundary"]
        T4[".sbaFixpoint (SbaFixpointState)\nIdempotent SBA + Leave fixpoint"]
        T5[".driver (ControlDriver)\nPriority, resolution, or turn owner"]
    end

    Stack <-->|"Push / pop any TaskFrame"| Loop["Single Trampoline: runUntilIdleOrPrompt"]
    Loop -->|"!g.over && g.pending == .none"| Pop["Pop top TaskFrame and step"]
    Pop -->|"Opens Pending prompt"| Pause["Return paused Game\n(lower frames stay intact)"]
    Pop -->|"CR 734.1 reversal"| Unwind["Unwind stack to nearest .proposalScope\nRestore ckpt and resume frame below"]
    Pop -->|"Completed normally"| Loop
```

**Concrete Changes**:
1. **Introduce `tasks : Array TaskFrame` + single trampoline `runUntilIdleOrPrompt`** (in a new `Mtg/Engine/Game/Trampoline.lean`) with five explicit frame categories:
   - `.work (step : WorkStep)` — atomic rules actions, batch closes, loops; structurally prohibited from inventing priority grants or mutating ambient priority.
   - `.interp (state : InterpState)` — suspended unified `Instruction` interpreter.
   - `.proposalScope (ckpt : ProposalCheckpoint) (caster : PlayerId) (onComplete : ProposalCompleteStep)` — delimited CR 734.1 unwind boundary; reversing an illegal proposal drops inner proposal frames down to the nearest `.proposalScope` without touching outer drivers or outer proposals.
   - `.sbaFixpoint (state : SbaFixpointState)` — idempotent SBA and player-departure fixpoint driver, replacing `.seq` AST peeling/merging (`rewriteRepausedPostCloseBatch`, `peelLeadingSbaOrLeave?`, and tuple threading) in [`StateBasedActions.lean`](Mtg/Engine/Game/StateBasedActions.lean).
   - `.driver (owner : ControlDriver)` — explicit control-flow owner (`.receivePriority p`, `.finishResolution`, `.turnStep TurnMachineState`, `.afterWard`, `.concedeTail`).
2. **Convert [`Turns.lean`](Mtg/Engine/Game/Turns.lean)'s mutually recursive CPS turn functions into an explicit `TurnMachineState` enum** stepped by `.driver (.turnStep st)`, guaranteeing uniform `g.sbaPaused` pause checks at every turn stage, replacing turn-step `PendingReplacement`/`PostStep` constructors, and sharing one pure `nextTurnSchedule` helper across [`prepareStartNextTurn`](Mtg/Engine/Game/Turns.lean) and [`continueStartNextTurn`](Mtg/Engine/Game/Turns.lean).
3. **Delete the entire speculative probe/classifier layer**:
   - Delete [`probeRestorePendingCore`](Mtg/Engine/Game/Decisions.lean), [`advanceProbeOnResumeCore`](Mtg/Engine/Game/Decisions.lean), all `classify*`/`probe*` shadow mirrors of runtime handlers, the parallel recursive continuation walkers (`continuationGrantsPriority`, `continuationSettlesControlFlow`, `priorityRecipientOfContinuation?`, `firstPriorityGrantLeaf?`, `continuationUsesImplicitPendingPriority`), the `Turns`/`Entering` shadow mirrors, [`hasNestedManaAbilityPostStep`](Mtg/Engine/Game/Decisions.lean), [`stepCanReverseProposal`](Mtg/Engine/Game/Decisions.lean), the duplicated checkpoint-outer-continuation surgery between [`prepareReverseInRestorePending`](Mtg/Engine/Game/Decisions.lean) and [`rewindAbortedProposalOnLeave`](Mtg/Engine/Game/Leaving.lean), `.seq` classification helpers in [`Event.lean`](Mtg/Engine/Game/Event.lean), and the corresponding `@[extern]` forward declarations in [`Core.lean`](Mtg/Engine/Game/Core.lean).
4. **Split the remaining [`Decisions.lean`](Mtg/Engine/Game/Decisions.lean)** into focused modules: `Trampoline.lean`, `Continuations.lean`, `Concede.lean`, `ProposalResume.lean`, and `Decisions.lean` (public player-decision API).

**Expected Improvement**: Eliminates the speculative dry-run runtime overhead and the recurring probe-drift / CR 117.3c / proposal-reversal bug class by construction; removes a large block of circular `@[extern]` hooks.

---

#### Phase 6: Collapse Legacy `ResolutionChoice` / `Pending` Prompts to Eight Declarative Primitives & Unify Loops

**Problem**: Large card-specific `ResolutionChoice` and legacy `Pending` enums impose a cross-file maintenance tax across [`Pending.lean`](Mtg/Engine/Game/Pending.lean), [`ResolutionChoices.lean`](Mtg/Engine/Game/ResolutionChoices.lean), [`Leaving.lean`](Mtg/Engine/Game/Leaving.lean), [`Core.lean`](Mtg/Engine/Game/Core.lean), [`ManaAbilities.lean`](Mtg/Engine/Game/ManaAbilities.lean), [`Agent.lean`](Mtg/Engine/Agent.lean), and [`Render.lean`](Mtg/Demo/Render.lean); [`Interpreter.lean`](Mtg/Engine/Game/Interpreter.lean) intercepts card-specific AST shapes to route back into those prompts; and pause-safe batch loops and CR 616.1 replacement loops are hand-rolled across many files.

**Concrete Changes**:
1. **Replace card-specific `ResolutionChoice` and legacy single-card `Pending` constructors with eight card-agnostic primitives** whose continuation is the suspended `.interp` frame plus `stepEnv`:
   1. `chooseBool (prompt : String) (cost? : Option CostSpec) (maxTimes : Nat := 1)` — unifies optional/cost-then prompts; simplifies [`ManaAbilities.lean`](Mtg/Engine/Game/ManaAbilities.lean)'s mana-window check to `cost?.any (·.hasMana)`.
   2. `chooseObjects (spec : ObjectChoiceSpec)` — unifies card/hand/library/search/sacrifice/discard/attach object selection (retiring card-specific `CardChoice` and `SearchDest` variants), paired with `InterpCont.collectPlayersChoice` for APNAP simultaneous multi-player choices.
   3. `orderObjects (ids : Array ObjectId) (dest : Zone) (prompt : String)` — unifies library/scry/surveil ordering.
   4. `chooseOption (kind : OptionChoiceKind)` — unifies `.mode` (all modal trigger/effect prompts), `.subtype`, `.parity`, `.keyword`, `.player`, `.color`, and `.counterKind`.
   5. `castDuringResolution (spec : ResolutionCastSpec)` — unifies all resolution-cast prompts behind one shared `validateResolutionCast` and one `canDefaultCast` in [`ResolutionChoices.lean`](Mtg/Engine/Game/ResolutionChoices.lean).
   6. `retargetStackObjects (targets : Array ObjectId) (slotIdx : Nat) (staged : Array Target)` — unifies retargeting prompts and deduplicates slot validation across [`retargetCopyAtSlot`](Mtg/Engine/Game/ResolutionChoices.lean) and [`ModeledTriggers.lean`](Mtg/Engine/Game/ModeledTriggers.lean).
   7. `payProposalCost (sourceId : ObjectId) (kind : ProposalCostKind)` — unifies `costPicks`, `crew`, `zemoBoastExile`, `mayPayPickThen`, `sacrificePermanent`, and `discardForAdditionalCost` (retiring redundant hardcoded `CostPick` constructors in favor of `CostPick.custom CostItem` and unifying proposal-cost completion).
   8. `chooseEnteringAttackTarget` — retained directly for CR 508.4 entering-attacking target choice.
   - Retire card-specific [`Action.haveVillainConnive`](Mtg/Engine/Game/Player.lean) and legacy card-specific variants in [`DelayedTriggerKind`](Mtg/Engine/Game/Object.lean), [`AfterRandom`](Mtg/Engine/Game/Pending.lean), and [`SearchDest`](Mtg/Engine/Game/Pending.lean).
2. **Clean [`Interpreter.lean`](Mtg/Engine/Game/Interpreter.lean)**:
   - Delete card-specific AST-shape interception in [`resumeInterpreter`](Mtg/Engine/Game/Interpreter.lean) (`.seq`, `.bind`, `.forEach`, `.optional`, `.chooseModes`) and replace magic `VarId` global registers (`interpChoiceVar`, `interpExcessDamageVar`, `discoverVar`, fixing the `VarId ⟨999⟩` collision) with explicit `StepOutcome` / `InterpCont` payloads.
   - Replace `O(n)` `queue.extract 1 queue.size` per step with an indexed cursor `(queue : Array Instruction, pc : Nat)` (or reversed stack); merge `pauseIfNeeded` with the top-of-loop pause check; deduplicate [`finishCopyAndCastCopies`](Mtg/Engine/Game/Interpreter.lean), [`execInspectLibrary`](Mtg/Engine/Game/Interpreter.lean) fallbacks, `.player` `bindClose` insertion, and `.exchangeControl`.
   - Complete [`shiftInstrTargetSlots`](Mtg/Engine/Game/Interpreter.lean) across all AST subfields and add `g.sbaPaused` handling to `.discover`.
3. **Generic batch-loop, CR 616.1 replacement, and counter-put combinators**:
   - Consolidate hand-rolled pause-safe batch loops (including duplicate [`Movement.runLinkedExileBatch`](Mtg/Engine/Game/Movement.lean) vs. [`ResolutionEffects.returnLinkedExileLoop`](Mtg/Engine/Game/ResolutionEffects.lean), simultaneous ETB loops, interpreter damage loops [`dealDamagePermanentsStep`](Mtg/Engine/Game/Interpreter.lean)/[`dealDividedDamageStep`](Mtg/Engine/Game/Interpreter.lean)/[`dealMixedDamageStep`](Mtg/Engine/Game/Interpreter.lean), discard loops, and return-to-hand loops) into generic `WorkStep` batch runners, drastically shrinking `PendingReplacement` and `PostStep`.
   - Extract one generic `runReplacementLoop` parameterized by `(collectCandidates, applyChosen)` to replace hand-rolled `while fuel > 0` CR 616.1 loops across `Library`, `SacrificeDiscard`, `Tokens`, `Pumps`, `Movement`, `Damage`, `StateBasedActions`, and `Core`, plus shared `EventCause.unreplaced`.
   - Unify counter-put pipelines across `Core`, `Entering`, `Leaving`, `Triggers`, and `Pumps` into one parameterized routine, and collapse `Phasing.lean`'s duplicated batch-reconciliation wrappers into one `withPhasingBatch` helper.
4. **Policy-driven [`Leaving.redirectPendingAfterLeave`](Mtg/Engine/Game/Leaving.lean)**:
   - Replace repetitive per-constructor branches with a declarative `PendingLeavePolicy` classification (unpaid cost CR 800.4f, multi-player queue CR 800.4g, optional auto-decline, proposal abort, random request) plus a colocated leave helper for the eight `ResolutionChoice` primitives; deduplicate the repeated post-redirect blocks in [`playerLeavesGameCore`](Mtg/Engine/Game/Leaving.lean).

**Expected Improvement**: Dramatically shrinks [`ResolutionChoices.lean`](Mtg/Engine/Game/ResolutionChoices.lean), [`Leaving.lean`](Mtg/Engine/Game/Leaving.lean), [`Interpreter.lean`](Mtg/Engine/Game/Interpreter.lean), [`Event.lean`](Mtg/Engine/Game/Event.lean), and [`Pending.lean`](Mtg/Engine/Game/Pending.lean); eliminates giant pattern matches that stall Clang; and makes new cards genuinely card-agnostic end to end.

---

### Wave 3 — Unify Core Rules Pipelines, Layers, Casting, Mana & Demo (Phases 7–8)

#### Phase 7: Unify Layers 1–7d, `EvalExpr`, Split `Core.lean` & Hot-Path Speedups

**Problem**: [`Core.lean`](Mtg/Engine/Game/Core.lean) duplicates [`EvalExpr.lean`](Mtg/Engine/Game/EvalExpr.lean)'s expression evaluator (`evalStatic*Core`), diverges between [`evalStaticsFast`](Mtg/Engine/Game/Core.lean) and [`evalLayer6Aux`](Mtg/Engine/Game/Core.lean), applies Layer 3 multiple times on abilities, runs Layer 4 and Layer 6 repeatedly inside [`Game.snapshot`](Mtg/Engine/Game/Core.lean), and relies on `O(N)` `findObject?`, `O(E)` timestamp scans, and `O(N^2)` Layer-6 sweeps—forcing `-O0` across all of `Mtg.Engine.Game`.

**Concrete Changes**:
1. **Single unified `EvalExpr`**:
   - Parameterize [`EvalExpr.lean`](Mtg/Engine/Game/EvalExpr.lean) by a small `CharacteristicOps` record (Layer-5 view vs. full Layer-7 view), collapsing [`Core.lean`](Mtg/Engine/Game/Core.lean)'s `evalStatic*Core` family and [`EvalExpr.lean`](Mtg/Engine/Game/EvalExpr.lean) into one shared evaluator.
   - Fix hot-path bottlenecks: delegate `.controlledBy`/`.ownedBy` to [`matchesPlayerFilter`](Mtg/Engine/Game/EvalExpr.lean) instead of calling `evalPlayerFilter` per object; compute `.shares` lazily for only the requested characteristic; iterate zone-indexed collections instead of all `st.objects` in `.inZones`; hoist `.sameAs`/`.otherThan`/`.attachedTo` reference resolution out of candidate filter loops; replace `O(n^2)` [`dedupViews`](Mtg/Engine/Game/EvalExpr.lean) with linear deduplication; scan `st.events` backwards breaking on `e.turn < targetTurn` (or use per-turn event offsets) for turn-scoped queries; delegate `evalPlayerPred .isDefendingPlayer` to `evalPlayer .defendingPlayer`; deduplicate `histPlayers`; and share Layer 4/7a CDA logic in [`spellFaceView`](Mtg/Engine/Game/EvalExpr.lean).
2. **Authoritative CR 613 Layers 1–7d & single-pass `Game.snapshot`**:
   - Retire divergent [`evalStaticsFast`](Mtg/Engine/Game/Core.lean) and ad-hoc per-accessor Layer-6 bypass guards in favor of one [`evalLayer6Aux`](Mtg/Engine/Game/Core.lean) guarded by a cheap `LayerSummary` bitmask (`hasCopy`, `hasText`, `hasType`, `hasColor`, `hasAbilities`, `hasBasicLandSet`), and unify Layer 1's [`activeLayer1CopyChain`](Mtg/Engine/Game/Core.lean) and [`unmaskedCopiableValuesWithTs`](Mtg/Engine/Game/Core.lean).
   - Enforce a single Layer-3 application invariant: apply [`evalLayer3`](Mtg/Engine/Game/Core.lean) once when extracting abilities from printed `CardDef`, removing redundant re-applications in [`Triggers.triggerModesOf`](Mtg/Engine/Game/Triggers.lean), `runAbilityBody` inside [`resolveTop`](Mtg/Engine/Game/SpellResolution.lean), and [`SpellTargets.targetSpecOf`](Mtg/Engine/Game/SpellTargets.lean).
   - Make [`Game.snapshot`](Mtg/Engine/Game/Core.lean) evaluate Layer 4 once, Layer 6 once, and Layer 7 (`snapshotPT`) once per snapshot instead of recomputing each layer multiple times.
3. **Core data-structure & subsystem hot-path fixes**:
   - Index `Game.objects` by `ObjectId` so [`findObject?`](Mtg/Engine/Game/Core.lean) is `O(1)` instead of `O(N)`; store `entryEventIdx`/`attachedEventIdx`/`counterEventIdx` on [`GameObject`](Mtg/Engine/Game/Object.lean) and `(EffectId × Nat × ContinuousEffectSpec)` on `activeEffects` so timestamp queries (`objectEntryTimestamp`, `attachmentTimestamp`, `counterTimestamp`, `effectTimestamp`) are `O(1)` instead of `O(E)`.
   - [`Movement.lean`](Mtg/Engine/Game/Movement.lean): skip the redundant second `buildArrival` (`applyEtbReplacements`) call in [`move`](Mtg/Engine/Game/Movement.lean) whenever `old.zone != .battlefield`, unify repeated arrival-effect installation into one `installArrivalEffects` helper, and avoid copying `g.objects` solely to take `afterSnap`.
   - [`Damage.lean`](Mtg/Engine/Game/Damage.lean): unify [`dealDamageToPermanent`](Mtg/Engine/Game/Damage.lean), [`dealDamageFrom`](Mtg/Engine/Game/Damage.lean), and [`dealDamageToPlayer`](Mtg/Engine/Game/Damage.lean) around one pipeline (`applyMarkedDamage`, `recordDamagePrevented`, `lifelinkControllerOf`), drop redundant post-replacement [`preventsAllDamageTo`](Mtg/Engine/Game/Damage.lean) rescans, and merge [`replaceDamage`](Mtg/Engine/Game/Damage.lean)'s multiple `g.activeEffects` scans into a single pass.
   - [`Tokens.lean`](Mtg/Engine/Game/Tokens.lean): unify [`customTokenPrinted?`](Mtg/Engine/Game/Tokens.lean), [`resolveCustomTokenPrinted`](Mtg/Engine/Game/Tokens.lean), and [`replaceTokenBatchesChoice`](Mtg/Engine/Game/Tokens.lean) (fixing dropped `s.abilities` and hardcoded `treasureToken` in `.extraTokenWith`), store `CardDef` directly on `EnteringAttackItem.token` to delete [`tokenSpecOfCardDef?`](Mtg/Engine/Game/Tokens.lean)'s linear table scan, unify repeated batch-expansion loops, and hoist [`tokenBatchProbe`](Mtg/Engine/Game/Tokens.lean).
   - [`Targeting.lean`](Mtg/Engine/Game/Targeting.lean), [`SpellTargets.lean`](Mtg/Engine/Game/SpellTargets.lean), and [`Combat.lean`](Mtg/Engine/Game/Combat.lean): add an `O(1)` unconstrained fast path, `startIdx` combination symmetry-breaking, and precomputed candidate attributes in [`findValidAssignment`](Mtg/Engine/Game/Targeting.lean) / [`legalProposedTargets`](Mtg/Engine/Game/SpellTargets.lean); delete duplicate [`legalEffectTargets`](Mtg/Engine/Game/SpellTargets.lean) and [`spellModeIsChoosable`](Mtg/Engine/Game/SpellTargets.lean); replace unguarded `g.object!` calls in [`declareAttackers`](Mtg/Engine/Game/Combat.lean) / [`declareBlockers`](Mtg/Engine/Game/Combat.lean) with `findObject?` and validate duplicate attacker IDs; and replace [`dealAssignedCombatDamage`](Mtg/Engine/Game/Combat.lean)'s `O(|E| × |C|)` full-history `.lifelink` event scan with batch-local damage tracking.
4. **Decompose [`Core.lean`](Mtg/Engine/Game/Core.lean) & re-enable selective `-O1`**:
   - Decouple low-level state mutation (`Game/State.lean`) from `closeBatch`/`matchTriggers` (`Game/TriggerMatch.lean`), splitting `Core.lean` into focused, parallelizable modules: `Game/State.lean`, `Game/Layers/Base.lean` (Layers 1–4), `Game/Layers/EvalExpr.lean`, `Game/Layers/Full.lean` (Layers 5–7d + `snapshot`), `Game/Effects.lean`, `Game/EtbReplacements.lean`, `Game/TriggerMatch.lean`, and `Game/ProposalReversal.lean` (placed above `Leaving`/`Casting`/`Movement` to remove the remaining `@[extern]` hooks).
   - Drop unused `deriving Repr` on large internal runtime types (`Pending`, `ResolutionChoice`, `ReplacementEffectKind`, `EventObject`) and move slimmed hot core modules (`State`, `Event`, `Layers/*`, `EvalExpr`) back to `-O1 -mllvm -regalloc=fast` so `#guard`s and gameplay run at native optimized speed without Clang blowup.

**Expected Improvement**: Dramatic runtime speedup across layer evaluation, snapshots, movement, damage, targeting, and event queries; clean modular boundaries across `Mtg.Engine.Game`; re-enabled `-O1` on hot core code.

---

#### Phase 8: Unify Casting, Non-Mana Costs, Single `ManaSolver`, `Agent.lean` & `Demo.lean`

**Problem**: Spell casting, permission ranking, proposal transitions, source-cost payment, and mana solving are each implemented multiple times with live drift bugs, while a large fraction of [`Demo.lean`](Mtg/Demo.lean) duplicates rules legality and runs a mutually recursive Card-AST walker plus exponential subset-bitmask enumeration.

**Concrete Changes**:
1. **Unify spell casting & CR 601.2b–c proposal transitions**:
   - Unify [`castSpell`](Mtg/Engine/Game/CastSpell.lean), [`castAsPartOfResolution`](Mtg/Engine/Game/Decisions.lean), [`castFreeCopy`](Mtg/Engine/Game/ResolutionChoices.lean), and [`castExiledAsAbilityResolves`](Mtg/Engine/Game/Decisions.lean) around one parameterized `beginSpellProposal` helper.
   - Collapse all `PlayPermission` ranking/filtering copies (`CastSpell.castSpell`, `Casting.paidResolutionOrigPerm?`, `Casting.proposalAltCleanPerm?`, `Agent.chooseCast`, `Core.playPermissionFor?`, `Core.bestActivePlayPermission?`) into one shared function.
   - Separate Morph and Impending from Kicker (`AlternativeCastChoice`) instead of overloading `prop.kicked` and `Pending.chooseKicker`.
   - Introduce one `ProposedSpell.effectiveFaceAndCost` and one `advanceProposalWindow` replacing duplicated stage ladders across [`CastSpell.lean`](Mtg/Engine/Game/CastSpell.lean), [`Decisions.lean`](Mtg/Engine/Game/Decisions.lean), [`PriorityActions.lean`](Mtg/Engine/Game/PriorityActions.lean), and [`CastExtras.lean`](Mtg/Engine/Game/CastExtras.lean)—directly fixing the live Beam Me Up and Sneak cost bugs in [`announceAdditionalCost`](Mtg/Engine/Game/PriorityActions.lean) and [`applyKickerToProposed`](Mtg/Engine/Game/CastExtras.lean).
   - Simplify [`playManaCost`](Mtg/Engine/Game/Costs.lean) to evaluate `evalSpellCostMods` once per call instead of across multiple reduction branches; unify [`paySneak`](Mtg/Engine/Game/Costs.lean) and [`payBeamMeUp`](Mtg/Engine/Game/Costs.lean) bounce-cost deferral; unify duplicated [`canPayAnnouncedAdditional`](Mtg/Engine/Game/Casting.lean) helpers; unify [`Timing.lean`](Mtg/Engine/Game/Timing.lean)'s repeated `.mayPlayFrom` battlefield scans; and retire [`Core.coreSorceryTimingOk`](Mtg/Engine/Game/Core.lean) in favor of one shared [`Casting.timingAllowsCast`](Mtg/Engine/Game/Casting.lean).
2. **Unify non-mana cost & mana-ability pipelines**:
   - Slim [`ManaAbilityDef`](Mtg/Engine/Game/ManaAbilities.lean) to wrap [`ActivatedAbility`](Mtg/Engine/Card/Ability.lean) directly instead of mirroring its cost/limit fields; unify [`manaAbilityDefUsable`](Mtg/Engine/Game/ManaAbilities.lean) with [`validateActivation`](Mtg/Engine/Game/Activation.lean); factor a shared helper parameterized by effective cost for `ManaAbilityDef.isPlainTap` (which checks `d.cost`) vs. [`isPlainTapManaAbilityDef`](Mtg/Engine/Game/ManaAbilities.lean) (which checks `manaAbilityEffectiveCost` after cost reductions); and share the modal-output summary helper between [`manaAbilityDefOfActivated`](Mtg/Engine/Game/ManaAbilities.lean) and [`manaAbilityDefAtZeroPlusOnes`](Mtg/Engine/Game/ManaAbilities.lean).
   - Collapse duplicated source battlefield-cost execution across [`ActivationCosts.lean`](Mtg/Engine/Game/ActivationCosts.lean) (`payCostPick`, `payActivationExtraCosts`, `finishActivationExtraCosts`) and [`ManaAbilities.lean`](Mtg/Engine/Game/ManaAbilities.lean) (`activateManaAbility`, `finishActivateManaAbilityPicksCore`) into one resumable `paySourceCosts` runner.
   - Introduce shared `CostPick.isTapPick` and `CostPick.isBfSacRemoval` helpers (replacing the diverging private/local classifiers in [`Agent.lean`](Mtg/Engine/Agent.lean), [`ActivationCosts.lean`](Mtg/Engine/Game/ActivationCosts.lean), [`ManaAbilities.lean`](Mtg/Engine/Game/ManaAbilities.lean), and [`LandsAndMana.lean`](Mtg/Engine/Game/LandsAndMana.lean)) and unify the duplicated Crew + `CostPick` backtracking solvers—fixing the live `beamMeUpCreature` reservation drift and Crew negative-power clamping bugs in [`ManaAbilities.lean`](Mtg/Engine/Game/ManaAbilities.lean).
3. **Single sound `ManaSolver` & slim [`Demo.lean`](Mtg/Demo.lean) / [`Agent.lean`](Mtg/Engine/Agent.lean)**:
   - Create `Mtg/Engine/Game/ManaSolver.lean` replacing all overlapping pool/source/subset/convoke/X solvers across [`Mana.lean`](Mtg/Engine/Mana.lean), [`ManaAbilities.lean`](Mtg/Engine/Game/ManaAbilities.lean), [`LandsAndMana.lean`](Mtg/Engine/Game/LandsAndMana.lean), [`Casting.lean`](Mtg/Engine/Game/Casting.lean), [`Agent.lean`](Mtg/Engine/Agent.lean), and [`Demo.lean`](Mtg/Demo.lean):
     - Compute [`tapChoicesForSource`](Mtg/Engine/Game/ManaAbilities.lean) once per source (eliminating [`addTapManaToPool`](Mtg/Engine/Game/ManaAbilities.lean)'s repeated Layer-6 evaluations and [`Demo.plainTapChoicesForUniqueness`](Mtg/Demo.lean)).
     - Group equivalent sources by `(choicesSignature, postManaCostProfile)` with compact mana-type × spending-tier counts over the six mana types (`W`, `U`, `B`, `R`, `G`, `C`) solved via small min-cost max-flow returning a concrete `ManaPlan`—fixing [`solveTwobridsPay`](Mtg/Engine/Mana.lean)'s greediness, `LandsAndMana`'s exponential ungrouped `searchEff`, [`applyAutopaySteps`](Mtg/Demo.lean)'s `O(S^2)` re-solving, and [`Agent.maxAffordableX`](Mtg/Engine/Agent.lean)'s linear `0..maxPossibleMana` scan.
   - Precompute `CardDef.manaSpentInterest` in `Mtg.Engine.CardModel` ([`CardDef.lean`](Mtg/Engine/Card/CardDef.lean), deleting [`spellManaSpentInterest`](Mtg/Demo.lean)'s mutually recursive runtime AST walker from [`Demo.lean`](Mtg/Demo.lean)) and replace [`uniquePayingSourceSet`](Mtg/Demo.lean)'s exponential `1 <<< n` bitmask enumeration and [`uniquePayingSourceSetLarge`](Mtg/Demo.lean) with `O(|P|)` forced-source probing against `ManaSolver`. *(See [Decision D2](#d2-demolean-auto-pay-uniqueness-contract-phase-8).)*
   - Move [`hasGameStatePriorityAction`](Mtg/Demo.lean) into `Mtg/Engine/Game/PriorityActions.lean` shared by `Demo` and `Agent` (fixing Beam Me Up parity); split [`Demo.lean`](Mtg/Demo.lean) into `Demo/{Cli,Commands,Shortcuts,Loop}.lean`; split [`Agent.choose`](Mtg/Engine/Agent.lean) into focused helpers; merge [`applyScry`](Mtg/Demo.lean) and [`applySurveil`](Mtg/Demo.lean); and optimize [`Render.changedZones`](Mtg/Demo/Render.lean) and [`withoutPayingManaClause`](Mtg/Demo/Render.lean) to avoid repeated Layer-7 and `playManaCost` evaluations per render.

**Expected Improvement**: Closes the recurring `Demo.hasUniqueManaPayment` and `playManaCost` regression factories, fixes live casting/mana/Crew bugs, and makes both `Demo.lean` compilation and mana solving substantially faster.

---

### Wave 4 — Card AST, Canonical `ToOracle` & Compositional Parser Simplification (Phases 9–10)

Every change in Wave 4 preserves full structural `BEq CardDef` round-trip (`parseOracleCard (renderFullOracle c) == .ok c`) across all cards in `supportedCatalogCards`, verified via `lake exe oracle-roundtrip`.

#### Phase 9: Unified `PrintOracle`, Zero-Alloc `TextScan` & Parallel Parser Decomposition

**Problem**: `Mtg.Engine.CardModel` and `Mtg.Engine.OracleParser` still compile largely serially because parallel `ToOracle` printers sit on the parser's import path and [`SubGrammars.lean`](Mtg/Engine/Card/Parser/SubGrammars.lean) + [`InstructionGrammar.lean`](Mtg/Engine/Card/Parser/InstructionGrammar.lean) form one long linear chain containing huge monolithic `Id.run do` functions (`parseAtomicInstr`, `parseCompositionalEffect`, `parseNounPhrase`). Meanwhile, string-slicing helpers (`dropPrefixCI?`, `pDropPrefixCI?`, `splitFirstCI?`, `pSplitFirstCI?`, `splitTopLevelList`, `peelTrailingDuration`) allocate fresh lowercased strings and `Array Char` conversions on every branch.

**Concrete Changes**:
1. **Single `Mtg/Engine/Card/PrintOracle.lean` mutual printer**:
   - Consolidate all `Ability`-layer `ToOracle` rendering currently duplicated across [`Token.lean`](Mtg/Engine/Card/Token.lean), [`Effect.lean`](Mtg/Engine/Card/Effect.lean), [`ActivatedAbility.lean`](Mtg/Engine/Card/ActivatedAbility.lean), [`TriggeredAbility.lean`](Mtg/Engine/Card/TriggeredAbility.lean), and [`StaticAbility.lean`](Mtg/Engine/Card/StaticAbility.lean) into one `mutual` block registered in `Mtg.Engine.CardModel`'s explicit `roots` in [`lakefile.toml`](lakefile.toml) (since `Mtg.Engine.Game` modules call `toNotation` via `CardModel`) and imported only by [`CardDef.lean`](Mtg/Engine/Card/CardDef.lean) / [`ParseOracle.lean`](Mtg/Engine/Card/ParseOracle.lean), removing printers from the `Parser/*` critical path.
   - Remove the specific card-hardcoded pattern arms above the compositional `| _ => Instruction.toOracleWith` fallback in [`instrTriggerPhrase`](Mtg/Engine/Card/TriggeredAbility.lean) so triggered abilities render compositionally through the unified `Instruction` printer.
   - Deduplicate `CardType.oracleWord` / `Supertype.oracleWord`, `Text.indefinite`, `Cost.renderCostPredNoun`, `modalHeader`, and `scopeEquippedCreature`.
2. **Zero-alloc `Parser/TextScan.lean` (`LowerSlice`) & `Std.HashMap` dispatch**:
   - Replace duplicated case-insensitive slicing helpers (`dropPrefixCI?`/`pDropPrefixCI?`/`splitFirstCI?`/`pSplitFirstCI?`/etc.) with a shared `structure LowerSlice where orig : String; low : String` (lowercased once per clause) using byte-index `String.Pos` scanning with no per-branch `toList.toArray` / `String.ofList` allocations.
   - Eliminate per-character `Array Char` allocations in [`splitTopLevelList`](Mtg/Engine/Card/Parser/TokenEmblemGrammar.lean) and redundant per-suffix lowercasing in [`peelTrailingDuration`](Mtg/Engine/Card/Parser/InstructionGrammar.lean).
   - Convert long exact-string `if bLow == "..."` chains (especially in [`AbilityGrammar.lean`](Mtg/Engine/Card/Parser/AbilityGrammar.lean) and [`SubGrammars.lean`](Mtg/Engine/Card/Parser/SubGrammars.lean)) into `O(1)` `Std.HashMap` lookup tables.
3. **Decompose [`SubGrammars.lean`](Mtg/Engine/Card/Parser/SubGrammars.lean) and [`InstructionGrammar.lean`](Mtg/Engine/Card/Parser/InstructionGrammar.lean) into parallel domain grammars**:
   - **Parallel leaf grammars**: `Parser/ExprGrammar.lean` (unifying [`parseCondition`](Mtg/Engine/Card/Parser/SubGrammars.lean), [`parseStaticCondition?`](Mtg/Engine/Card/Parser/SubGrammars.lean), [`parseInstrCondition?`](Mtg/Engine/Card/Parser/InstructionGrammar.lean), and `AbilityGrammar.parseStaticCondExtra?` into one parameterized parser), `Parser/TargetGrammar.lean`, `Parser/CostKeywordGrammar.lean`, `Parser/ManaGrammar.lean` (absorbing [`ManaSpendRestriction.parseOracle?`](Mtg/Engine/Card/ManaTypes.lean)), and `Parser/TriggerGrammar.lean`.
   - **Parallel effect/ability grammars**: `Parser/DiscourseBind.lean`, `Parser/TokenEmblemGrammar.lean`, `Parser/RefObjGrammar.lean` + `Parser/InspectSearchGrammar.lean` + `Parser/ContinuousModGrammar.lean`, `Parser/StaticGrammar.lean` (unifying [`parseStaticAbilityLine`](Mtg/Engine/Card/Parser/SubGrammars.lean), [`parseNovelStaticAbilityLine`](Mtg/Engine/Card/Parser/SubGrammars.lean), and [`parseStaticAbilityComp`](Mtg/Engine/Card/Parser/AbilityGrammar.lean)), and verb-dispatched `Parser/AtomicInstr/{ZoneMove,PermanentCounter,DamageLifePlayer,ContinuousRule}.lean` modules replacing monolithic [`parseAtomicInstr`](Mtg/Engine/Card/Parser/InstructionGrammar.lean). (All new modules under `Mtg/Engine/Card/Parser/` are picked up automatically by `"Mtg.Engine.Card.Parser.+"` in `Mtg.Engine.OracleParser`'s `globs`.)
   - Replace [`parseCompositionalEffect`](Mtg/Engine/Card/Parser/InstructionGrammar.lean)'s wide positional parameter list and monolithic loop with an `EffectParseOpts` structure and a clean sentence-combinator pipeline.

**Expected Improvement**: Cuts `Mtg.Engine.CardModel` and `Mtg.Engine.OracleParser`'s serial build depth dramatically, eliminates huge single-function C hotspots, removes card-hardcoded trigger-printer overrides, and speeds up `parseOracleCard!` across every catalog load.

---

#### Phase 10: Derived AST Traversals, Interned `CardSubtype` & AST Hygiene

**Problem**: Handwritten `HasTextChange` instances and multiple partial AST walkers in [`DiscourseBind.lean`](Mtg/Engine/Card/Parser/DiscourseBind.lean) already miss fields; [`TypeLine.lean`](Mtg/Engine/TypeLine.lean) maintains a massive `CardSubtype` enum (exceeding `LeanMaxCtorTag = 243`, compiling only because every constructor is nullary) glued via fragile positional `CardSubtype.ofNat` alongside `abbrev Subtype := String`; and [`ObjectPred`](Mtg/Engine/Card/Expr.lean) sits right at the `< 40`-constructor budget.

**Concrete Changes**:
1. **`deriving HasTextChange` handler & single total `AstTransform`/`AstFold`**:
   - Implement a small Lean 4 `deriving HasTextChange` handler (`Mtg/Engine/Card/TextChangeDerive.lean`, registered in `Mtg.Engine.CardModel`'s explicit `roots` in [`lakefile.toml`](lakefile.toml)) covering structures, inductives, and `mutual` blocks—deleting handwritten `HasTextChange` boilerplate across `Mtg/Engine/Card/` and automatically fixing the missed `EnterMods.attackingPlayer?` field.
   - Replace [`DiscourseBind.lean`](Mtg/Engine/Card/Parser/DiscourseBind.lean)'s separate manual walkers (`instrMentionsVar`, `substInstrX`, `normalizeBoundVars`) and ad-hoc rewriters in `InstructionGrammar` / `InspectSearchGrammar` with one complete `AstTransform`/`AstFold` traversal over `Expr` and `Instruction`, closing the missed-field bugs in `instrMentionsVar`, `substInstrX`, and [`Condition.mentionsTarget`](Mtg/Engine/Card/Expr.lean).
2. **Interned `CardSubtype` in [`TypeLine.lean`](Mtg/Engine/TypeLine.lean)**:
   - Replace the nullary `CardSubtype` inductive enum and positional `CardSubtype.ofNat` mapping with a single-source-of-truth `Array SubtypeEntry` built directly from the subtype tables, a compact `structure CardSubtype where id : UInt16` wrapper, named `def` constants for subtypes referenced directly in Lean code, and a concise custom `Repr`.
   - Retire `abbrev Subtype := String` so `CardDef.subtypes` and `SubFace.subtypes` store `Array CardSubtype`, and merge `SubtypeClass` with [`SubtypeCategory`](Mtg/Engine/Card/Expr.lean).
3. **AST deduplication & constructor-budget headroom**:
   - Merge identical [`DestOwnerSpec`](Mtg/Engine/Card/Ability.lean) and [`MoveChooser`](Mtg/Engine/Card/Ability.lean).
   - Collapse [`KeywordTag`](Mtg/Engine/Card/Expr.lean) to wrap [`SimpleKeyword`](Mtg/Engine/Card/Keywords.lean) alongside `ParamKeywordTag` (`.simple (k : SimpleKeyword) | .param (k : ParamKeywordTag)`), eliminating `SimpleKeyword` ↔ `KeywordTag` duplication.
   - Group [`ObjectPred`](Mtg/Engine/Card/Expr.lean)'s turn-history predicates (`.enteredThisTurn`, `.attackedThisTurn`, `.dealtDamageThisTurn`, `.wasDealtDamageThisTurn`, `.receivedCounterThisTurn`, `.putIntoGraveyardFromBattlefieldThisTurn`) into a single `.history (p : ObjectHistoryPred)` constructor to keep generous headroom below the `< 40`-constructor budget.
   - Prune unused constructors/fields (`TriggerPlayerRole.attackedPlayer`/`targetPlayer`, `StepAnchor.beginningOfNextUpkeep`, `InspectAction.splitIntoPiles.canDrawInsteadOfPile?`, `TriggerPattern.attacks.countIntoLastKnown`, `TriggerPattern.stackObjectResolves.finalSagaChapterOnly`, `EventHistoryPred.firstResolutionThisTurn` → `nthResolutionThisTurn 1`, `DurationExpr.whileOnBattlefield` → `whileInZone _ .battlefield`, and formatting-only booleans `ManaProductionSpec.chooseColorPrefix` / `filterPairFormat` / `CustomTokenSpec.useCardNameShorthand` once canonicalized in `PrintOracle.lean`).
4. **Refresh living documentation**: Update [`README.md`](README.md) and [`docs/`](docs) to reflect the simplified module layout and runtime architecture in compliance with [`AGENTS.md`](AGENTS.md).

**Expected Improvement**: Eliminates silent AST-traversal bugs permanently, removes massive generated `CardSubtype` `Repr`/`ofNat` code, unifies subtype representation across `CardDef` and `Expr`, and preserves durable `< 40`-constructor headroom across all `Mtg/Engine/Card/` inductives.

---

## 4. Verification Gates & Benchmark Tracking

Every phase (and each PR-sized milestone within Waves 2–4) must pass all existing gates cleanly:

1. **Zero-warning, zero-panic build and compile-time test suite**:
   ```sh
   LEAN_ABORT_ON_PANIC=1 bash scripts/ci-lake-build.sh --wfail
   ```
2. **Full-catalog invariants & structural `BEq CardDef` round-trip verification** (`modellingError?`, per-set sizes and name uniqueness, FRA prepare-face completeness, catalog-to-ruling card-name coverage, and structural round-trip across `supportedCatalogCards`):
   ```sh
   lake exe oracle-roundtrip
   ```
3. **All scripted game replays**:
   ```sh
   for f in examples/*.txt; do lake exe mtg-demo -- --check --input "$f"; done
   ```
4. **Before/after metrics per phase**: record clean `lake build` wall-clock time, incremental rebuild time on core modules, and `lake exe oracle-roundtrip` runtime in each PR description to verify speed gains directly.

---

## 5. Design Decisions

### D1: Bulk Test Execution Model (Phase 1)
**Status**: Resolved in PR #731 — **Option A** selected.
- **Option A (Keep `#guard`s, accelerate elaboration — *implemented*)**: Kept all gameplay tests as compile-time `#guard`s while precompiling [`OracleData.lean`](Mtg/Engine/OracleData.lean) (`-O0`), splitting `CardModel` and `OracleParser`, moving full-catalog and ruling-coverage checks into [`OracleRoundtrip.lean`](Mtg/OracleRoundtrip.lean), adding minimal [`Fixture.lean`](Mtg/Engine/Fixture.lean) presets, and flattening/sharding test DAGs. This brought CI cleanly inside the job timeout with zero change to the compile-time `#guard` verification model.
- **Option B (Native test runner for bulk gameplay suites — *deferred optional follow-up*)**: Move bulk runtime gameplay suites (`Events/Part*`, `*OracleTests*`, `FraCardTests*`, `CatalogModelTests`, `Demo/Check*`, `RenderTests`) into a compiled native executable (`lake exe mtg-tests`) invoked in CI alongside `oracle-roundtrip` and `mtg-demo --check`, so every catalog card and shared fixture initializes once per process in native code rather than repeatedly in Lean's bytecode interpreter. Can be reconsidered later if bulk `#guard` elaboration (notably `Events/Part*` and `RenderTests`) becomes a bottleneck again after Phases 2 and 7 (which parallelize `Mtg.Engine.Game` and re-enable selective `-O1` on hot core modules).

### D2: `Demo.lean` Auto-Pay Uniqueness Contract (Phase 8)
**Status**: Open.
- **Option A (Preserve exact `Check9` observational-equivalence contract)**: Keep rider/leftover outcome-uniqueness checks, powered by precomputed `CardDef.manaSpentInterest` and `O(|P|)` forced-source probing in `ManaSolver` (replacing the runtime AST walker and exponential bitmask loop).
- **Option B (Conservative sound auto-pay)**: Auto-pay only when payment is trivially forced (no active `manaSpentInterest`, riders, leftover mana, convoke/improvise, or non-plain mana abilities; unique forced source set with one viable choice per source), leaving ambiguous boards for explicit `autopay`/`tap` commands.

### D3: Internal `EngineChange` Event-Log Shape (Phases 3–5)
**Status**: Open.
- Confirm that internal `EngineChange` constructors inside `Game.events` (such as `pauseBatch`, `materializeObject`, `logPlayFromExileExpired`, and `TaskFrame` transitions) may be reshaped freely as long as `RulesEvent` semantics, `Game.replayEvents g.events == g`, all Oracle ruling tests, and all `examples/*.txt` replays are preserved.
