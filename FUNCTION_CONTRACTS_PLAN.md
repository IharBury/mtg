# Explicit Function Pre-Conditions & Post-Conditions Plan — `Mtg.Engine`

> **Status Snapshot**: On `main`, the engine runs on Lean `v4.36.0` ([`lean-toolchain`](lean-toolchain)) with `autoImplicit = false` and `relaxedAutoImplicit = false` ([`lakefile.toml`](lakefile.toml)), zero `sorry` / `axiom` / `admit` declarations, and three dual-OS (`ubuntu-latest` + `windows-latest`) CI verification gates. **Phase 0 (PR #796), Phase 1 (PR #799), and Phase 2 (PR #805) are complete**: [`Mtg/Engine/Proofs.lean`](Mtg/Engine/Proofs.lean) is wired into non-precompiled `Mtg.Engine` ([`Mtg/Engine.lean`](Mtg/Engine.lean)) with Tier-B proof suites [`Mtg/Engine/Proofs/Primitives.lean`](Mtg/Engine/Proofs/Primitives.lean), [`Mtg/Engine/Proofs/TypeLineDeck.lean`](Mtg/Engine/Proofs/TypeLineDeck.lean), and [`Mtg/Engine/Proofs/ColorMana.lean`](Mtg/Engine/Proofs/ColorMana.lean), [`scripts/check-lean-soundness.py`](scripts/check-lean-soundness.py) is active in [`scripts/ci-lake-build.sh`](scripts/ci-lake-build.sh) ahead of `lake build --wfail`, standardized naming/placement/soundness policies are codified in [`AGENTS.md`](AGENTS.md) and [`docs/architecture.md`](docs/architecture.md), explicit proof-carrying pre-conditions landed in `Rng` (`next`, `shuffleLoop`, `shuffle`), `TypeLine` (`CardSubtype.entry`, `CardSubtype.ofName`), `Mana.lean` (private `ManaPool.singleColorTierCounts`, `hybridTierCounts`, and `hybridTierScore` taking explicit tier-array bounds proofs, plus `ManaPool.payFlexiblePass` taking `tbRem`/`hybARem`/`hybBRem` size proofs), `Game/Decisions.lean` (`resolveOneRandom`, `resolvePendingRandom`), and `Agent.lean` (`Agent.playWithRng`), unchecked `[i]!`/`set!` indexing was eliminated across [`Mana.lean`](Mtg/Engine/Mana.lean) (`ManaCost.addGeneric`, `ManaCost.convokePayOne`, `ManaPool.groupFlexibleSymbols`, `ManaPool.payUnits?`) and [`Card/ManaTypes.lean`](Mtg/Engine/Card/ManaTypes.lean) (`ManaOutput.multisetChoices` via `multisetChoicesLoop` / `multisetChoicesGo`) while `ManaPool.eraseFirst?` dropped its dead runtime bounds branch, and kernel-checked Tier-A/Tier-B post-condition theorems landed across the Phase 1 leaf modules (`Color`, `Zone`, and `Turn`—already total, covered in `Proofs/Primitives.lean`—plus `Rng`, `TypeLine`, `Card/Counter`, and `Deck`'s constructed/limited boundary, where `validateDeck` remains an `Except` boundary characterized by `DeckValid` via `validateDeck_ok_iff` and `isLegalDeck_eq_true_iff`, while PR #802 subsequently added Commander deck construction—standalone `partial` helpers `costSpecColors` and `cardMatchesDeckPred`, `cardFullColorIdentity` dispatching on `otherFace` to `faceFullColorIdentity` (which calls `costSpecColors` directly on `additionalCosts`/`activatedAbilities` and via `keywordColors` on `keywords`, plus `AstFold.foldEffect`/`foldStaticAbility` via `instructionManaColors`, whose callbacks also call `keywordColors` and `costSpecColors`), and `validateCommanderDeck` / `isLegalCommanderDeck` with `extraCandidates[0]!`—whose helper de-partialization, bounds-proven indexing, `CommanderDeckValid` characterization, and `cardFullColorIdentity` equation/inclusion lemmas are targeted in Phase 3), the Phase 2 mana modules ([`Mana.lean`](Mtg/Engine/Mana.lean)'s Tier-A private `solveHybridsPayAux` / `solveTwobridsPayAux` / `solveTwobridsPay` length/multiplicity specs alongside pre-existing `ManaPool.empty_isEmpty`, plus Tier-B `ManaCost`, `ManaUnit`, `ManaPool`, and `ManaOutput` theorems in [`Proofs/ColorMana.lean`](Mtg/Engine/Proofs/ColorMana.lean)), and RNG non-zero theorems in `Game/Decisions.lean` (`resolveOneRandom_ne_zero`, `resolvePendingRandom_ne_zero`) and `Game/Start.lean` (`startWithRng_ok_rng_ne_zero`); `Demo/{Cli,Loop}.lean`, `Demo.lean`, and the RNG tests (`Tests/{GameGuards,Events/Part28c,Events/Part28g}.lean`) thread those `rng.state ≠ 0` proofs, `CatalogModelTests.lean` and `Tests/{CardModelGuards,ParseOracleA,StaticAbilities,Step,Builders/TriggerEffects}.lean` migrated `CardSubtype.ofName!` callers onto `CardSubtype.ofName` (with `CardSubtype.ofName?` in `ParseOracleA.lean` and `CardModelGuards.lean`), and [`docs/card-and-ability-model.md`](docs/card-and-ability-model.md) documents the updated `CardSubtype` API (`Valid`, `entry`, `ofName`, `ofName?`). Beyond these landed leaf and mana contracts, localized proof-carrying byte/index helpers in [`TextScan.lean`](Mtg/Engine/Card/Parser/TextScan.lean), and `termination_by` measures in a few parser and cost-search helpers, function pre-conditions and post-conditions across the remaining `Mtg.Engine` and `Mtg.Demo` subsystems remain implicit—enforced via unchecked indexing (`[i]!`, `set!`, `eraseIdx!`), `panic!`, silent fallbacks, docstring prose, or runtime `#guard` suites—and are targeted by Phases 3–8 below.
>
> This plan specifies how to make **function pre-conditions explicit** (by taking `Prop` proof arguments) and **function post-conditions explicit** (by adding kernel-checked `theorem`s about function results) systematically across the entire codebase, without regressing runtime performance, incremental or CI build times, acyclic native linking, or Windows-safe Lake shared-library load order.

---

## 1. Problem Analysis & Blockers

### 1.1 Five Classes of Implicit Contracts

Auditing `Mtg/Engine/` and `Mtg/Demo/` reveals five recurring classes of implicit pre-conditions and unproved post-conditions:

1. **Bounds, fixed-width, and non-emptiness assumptions (`[i]!`, `set!`, `eraseIdx!`, `[0]!`)**:
   - [`CardSubtype.entry`](Mtg/Engine/TypeLine.lean) *(resolved in Phase 1 — PR #799)*: previously indexed `subtypeEntries[s.id.toNat]!`; now requires `(h : s.Valid)` with checked [`CardSubtype.entry?`](Mtg/Engine/TypeLine.lean) and proof-carrying [`CardSubtype.ofName`](Mtg/Engine/TypeLine.lean) (while [`NamedCardToken.toCardDef`](Mtg/Engine/Card/CardDef.lean) added in PR #802 still falls back via `(CardSubtype.ofName? "Badger").getD .beast` instead of proof-carrying `CardSubtype.ofName "Badger"`).
   - [`ManaVec`](Mtg/Engine/Game/ManaSolver/Flow.lean) is an unrefined `Array Nat` whose operations (`manaVecTotal`, `manaVecAdd`, `manaVecGe`, `manaVecSingleIdx?`, `solveSingleUnitFlow`) assume length `6` (the six mana types `W, U, B, R, G, C`) and index `[0]!`–`[5]!` directly.
   - [`foldMultisetVecs`](Mtg/Engine/Game/ManaSolver/Flow.lean) documents `vecs.size ≥ 1` in prose and indexes `vecs[vIdx]!`.
   - [`defaultLegendToKeep`](Mtg/Engine/Game/StateBasedActions.lean) indexes `ids[0]!`, implicitly assuming non-empty `ids` (guaranteed upstream by [`legendRuleGroups`](Mtg/Engine/Game/StateBasedActions.lean), which filters `group.size ≥ 2`).
   - [`singleColorTierCounts`](Mtg/Engine/Mana.lean) *(resolved in Phase 2 — PR #805)*: previously looped `i in [0 : k]` and read `tiers[i]!`; now takes an explicit `(hk : k ≤ tiers.size)` pre-condition using bounds-proven `tiers[i]'hi` in a tail-recursive loop (and private `hybridTierCounts` / `hybridTierScore` likewise take `(hka : ka ≤ tiersA.size)` and `(hkb : kb ≤ tiersB.size)`).
   - [`selectNextReplacementStep`](Mtg/Engine/Game/Layers/ReplacementLoop.lean) reads `inTier[0]!`, relying implicitly on `unapplied` being non-empty and every [`ReplacementTier.rank`](Mtg/Engine/Card/Primitives.lean) being `≤ 5 < 100`.
   - [`Game.player`](Mtg/Engine/Game/State/Core.lean) indexes `g.players[p.idx]!`, [`Game.formatPlayerNames`](Mtg/Engine/Game/State/Core.lean) indexes `names[0]!`/`names[1]!`/`names[n - 1]!`, [`describeStackTarget`](Mtg/Demo/Render.lean) indexes `e.targets[i]!`, [`validateCommanderDeck`](Mtg/Engine/Deck.lean) (added in PR #802) indexes `extraCandidates[0]!` after `!extraCandidates.isEmpty`, the CR 613.8 dependency-order loops across `Mtg/Engine/Game/Layers/` (`evalLayer1CopyChain`, `effectiveControllerWithApplied`, `evalLayer3`, `evalLayer4Full`, `evalLayer5Aux`, `evalLayer6Aux`, `evalLayer7bAux`, `staticContinuousPTBonusAux`) index `applicable[0]!` / `rem[0]!` after checking emptiness, and [`Game.stackTriggers`](Mtg/Engine/Game/Decisions.lean) indexes `mine[idx]!` right after an explicit `< size` check ([`countNames`](Mtg/Engine/Deck.lean) was resolved in Phase 1 / PR #799 via pure recursive [`incName`](Mtg/Engine/Deck.lean); in Phase 2 / PR #805, [`ManaCost.addGeneric`](Mtg/Engine/Mana.lean) and [`ManaCost.convokePayOne`](Mtg/Engine/Mana.lean) (generic `{n}` arm) discharged `symbols[i]'hi` / `symbols.set` via `Array.findIdx?_eq_some_iff_getElem`, [`ManaPool.groupFlexibleSymbols`](Mtg/Engine/Mana.lean) combined `Array.foldl` with `Array.findIdx?_eq_some_iff_getElem`, [`ManaPool.eraseFirst?`](Mtg/Engine/Mana.lean) dropped its redundant runtime bounds check via `Array.findIdx?_eq_some_iff_getElem`, and [`ManaOutput.multisetChoices`](Mtg/Engine/Card/ManaTypes.lean) replaced its `Id.run do` loop and `ts[idx]!` with index-bounded recursion via `multisetChoicesLoop` / `multisetChoicesGo`).

2. **Data-structure and representation invariants**:
   - [`Game.setObjectAt`](Mtg/Engine/Game/State/Core.lean) explicitly documents its pre-condition in prose (*"when its `id` and `zone` are unchanged ($O(1)$, leaving `g.stateIndex` untouched)"*), yet accepts an arbitrary `i : Nat` and `o : GameObject` and executes `g.objects.set! i o` without proof. Two distinct failure modes result: an out-of-range `i` panics in compiled code (`lean_array_set` → `lean_array_set_panic`) while reducing to the no-op `Array.setIfInBounds` in the Lean kernel (splitting logic from compiled runtime), and an in-range write whose `id` or `zone` differs updates `g.objects` while leaving `g.stateIndex` stale. Switching to `Array.set i o hi` with `(hid : g.objects[i].id = o.id)` and `(hzone : g.objects[i].zone = o.zone)` aligns kernel logic with compiled runtime and prevents stale-index writes statically.
   - [`StateIndex.recordInsert`](Mtg/Engine/Game/State/Index.lean), [`StateIndex.recordReplace`](Mtg/Engine/Game/State/Index.lean), [`StateIndex.recordRemove`](Mtg/Engine/Game/State/Index.lean), [`StateIndex.recordEvent`](Mtg/Engine/Game/State/Index.lean), and [`StateIndex.truncateEvents`](Mtg/Engine/Game/State/Index.lean) (which documents `newSize ≤ ix.indexedEventsSize`) maintain derived $O(1)$ lookup tables without formal synchronization contracts connecting `StateIndex` to `Game.objects` and `Game.events`.
   - [`LowerSlice`](Mtg/Engine/Card/Parser/TextScan.lean) assumes `sl.low = OracleNorm.lowerAscii sl.orig` so byte offsets in `sl.low` align with UTF-8 character boundaries in `sl.orig` (relying on an unproved claim that [`OracleNorm.lowerAscii`](Mtg/Engine/Card/OracleNorm.lean) preserves `utf8ByteSize`).
   - [`Rng.next`](Mtg/Engine/Rng.lean) *(resolved in Phase 1 — PR #799)*: implements xorshift64, for which `state = 0` is a degenerate fixed point; `next`, `shuffleLoop`, and `shuffle` now require `self.state ≠ 0` with non-zero preservation theorems (`next_ne_zero`, `shuffleLoop_ne_zero`, `shuffle_ne_zero`), and `shuffleLoop` / `shuffle` additionally carry size and permutation theorems (`shuffleLoop_size`, `shuffle_size`, `shuffleLoop_perm`, `shuffle_perm`, `shuffle_small`).
   - [`CounterBag`](Mtg/Engine/Card/Counter.lean) *(resolved in Phase 1 — PR #799)*: now defines [`CounterBag.Canonical`](Mtg/Engine/Card/Counter.lean) with formal theorems covering canonical order, positivity, uniqueness, idempotence, and count arithmetic across `canonical`, `add`, `sub`, `set`, and `merge`.

3. **Object/player existence and lifecycle preconditions**:
   - [`Game.object!`](Mtg/Engine/Game/State/Core.lean) panics on missing `ObjectId`, even at internal sites like [`Game.allocObject`](Mtg/Engine/Game/Allocation.lean) (immediately after `g.change (.materializeObject obj)`) and [`Game.applyEntersWith`](Mtg/Engine/Game/Allocation.lean) (called from [`Game.afterPermanentEntersInBatch`](Mtg/Engine/Game/Allocation.lean) right after `match g.findObject? o.id with | some cur => ...`).
   - [`Game.stillInGame`](Mtg/Engine/Game/State/Core.lean) calls `g.player p` with no bounds check, forcing callers like [`Game.isOnActiveTeam`](Mtg/Engine/Game/State/Core.lean) and [`Game.controllingPlayerOf?`](Mtg/Engine/Game/Layers/ReplacementLoop.lean) to repeat `p.idx < g.players.size` defensively.
   - [`Game.modifyTopFrame`](Mtg/Engine/Game/State/Core.lean) silently no-ops on an empty `g.continuations` stack instead of distinguishing optional updates from frame-required updates.
   - [`Pending`](Mtg/Engine/Game/Pending.lean) invariants (e.g., `Pending.chooseReplacement` carries non-empty `choices`; `Pending.chooseLegend` carries `ids.size ≥ 2`; `Pending.chooseTargets` aligns with `Game.objectAwaitingTargets`) are checked only by runtime `panic!` in [`Game.applyIdle`](Mtg/Engine/Game.lean) or defensive fallbacks in [`Agent.choose`](Mtg/Engine/Agent.lean).

4. **Algorithmic and relational post-conditions**:
   - [`ManaPool.payUnits?`](Mtg/Engine/Mana.lean) *(resolved in Phase 2 — PR #805)*: private [`solveTwobridsPay`](Mtg/Engine/Mana.lean) (via private `solveHybridsPayAux_spec` and `solveTwobridsPayAux_spec`) now carries Tier-A length and multiplicity theorems (`solveTwobridsPay_spec`, `solveTwobridsPay_twobridJs_length`, `solveTwobridsPay_hybridAs_length`, `solveTwobridsPay_hybridAs_le`), with the length theorems discharging `tbRem` / `hybARem` / `hybBRem` size invariants for bounds-proven [`ManaPool.payFlexiblePass`](Mtg/Engine/Mana.lean) (eliminating all `[i]!` and `set!` calls) and `solveTwobridsPay_hybridAs_le` establishing each hybrid split count `ka ≤ k`, while [`Mtg/Engine/Proofs/ColorMana.lean`](Mtg/Engine/Proofs/ColorMana.lean) proves `ManaPool.payUnits?_conservation`, `spendOneUnit?_sound`, `spendAnyUnit?_sound`, and `coveredMana_le_manaValue`.
   - [`Game.replayEvent`](Mtg/Engine/Game/TriggerMatch/Replay.lean) and [`Game.replayEvents`](Mtg/Engine/Game/TriggerMatch/Replay.lean), [`EngineChange.toReplayable?`](Mtg/Engine/Game/Event/Tasks.lean) / [`ReplayableEngineChange.toEngineChange`](Mtg/Engine/Game/Event/Tasks.lean), [`GameEvent.toCheckpointReplayEvent?`](Mtg/Engine/Game/Event/Tasks.lean) / [`CheckpointReplayEvent.toGameEvent`](Mtg/Engine/Game/Event/Tasks.lean), and [`Game.restoreProposalCheckpoint`](Mtg/Engine/Game/Layers/ProposalCheckpoint.lean) have crisp algebraic and invariant-preservation contracts that are currently tested only via finite `#guard` examples.
   - [`validateCommanderDeck`](Mtg/Engine/Deck.lean) (added in PR #802), [`Game.checkLookedPiles`](Mtg/Engine/Game/Decisions.lean), [`Game.checkCombatAssignment`](Mtg/Engine/Game/Combat.lean), and [`Game.solveSingleUnitFlow`](Mtg/Engine/Game/ManaSolver/Flow.lean) lack soundness/completeness post-condition theorems tying boolean/`Except` checks to declarative `Prop` specifications ([`validateDeck`](Mtg/Engine/Deck.lean) was resolved in Phase 1 / PR #799 via [`DeckValid`](Mtg/Engine/Deck.lean), [`validateDeck_ok_iff`](Mtg/Engine/Proofs/TypeLineDeck.lean), and [`isLegalDeck_eq_true_iff`](Mtg/Engine/Proofs/TypeLineDeck.lean)).

5. **Untrusted-boundary vs. internal-core conflation**:
   - External entry points (`parseOracleCard`, `CardSubtype.ofOracle?`, `CardSubtype.ofName?`, `validateDeck`, `validateCommanderDeck`, `Start.startWithRng`, `Game.apply`, `Demo/Commands`, `Demo/DeckList`) legitimately accept untrusted input and must keep returning `Option`/`Except`. Phase 1 (PR #799) added proof-carrying soundness theorems for `CardSubtype.ofOracle?`, `CardSubtype.ofName?`, `validateDeck`, and `Start.startWithRng`'s RNG non-zero state (`ofOracle?_valid`, `ofName?_valid`, `validateDeck_ok_iff`, `startWithRng_ok_rng_ne_zero`); across the remaining boundaries, the proof established by validation is still discarded, forcing downstream internal functions either to re-validate defensively or to fall back to `[i]!` / `panic!`.

### 1.2 The `partial def` Kernel-Opacity Blocker

In Lean 4, a `partial def` is compiled via an opaque kernel constant (`Inhabited.default` / `opaque`), which means **the Lean kernel cannot unfold a `partial def` inside a theorem proof**. Proving any non-trivial post-condition theorem about a function requires that function (and the helper calls its proof unfolds) to be a total `def`—or factored around total single-step functions.

Existing `partial def`s in `Mtg/` fall into two fundamentally different categories:

| Category | Examples in `Mtg/` | Root Cause | Resolution Strategy |
| :--- | :--- | :--- | :--- |
| **A. Structurally terminating / well-founded functions** | [`ExprTraverse.lean`](Mtg/Engine/Card/ExprTraverse.lean) (`fold*`, `map*`), [`AstFold.lean`](Mtg/Engine/Card/AstFold.lean), [`AstTransform.lean`](Mtg/Engine/Card/AstTransform.lean), [`CardDef.lean`](Mtg/Engine/Card/CardDef.lean) (`beqCardDef`), [`Ability.lean`](Mtg/Engine/Card/Ability.lean) (`flatten`), [`TextChangeDerive.lean`](Mtg/Engine/Card/TextChangeDerive.lean) (generated recursive `applyTc_*`), [`Effect.lean`](Mtg/Engine/Card/Effect.lean), [`Deck.lean`](Mtg/Engine/Deck.lean) (`costSpecColors`, `cardMatchesDeckPred`), [`DiscourseBind.lean`](Mtg/Engine/Card/Parser/DiscourseBind.lean) (`normalizeBoundVarsAux`), [`Layer13.lean`](Mtg/Engine/Game/Layers/Layer13.lean) (`modAnyLeaf`), [`EvalExprViews.lean`](Mtg/Engine/Game/Layers/EvalExprViews.lean), [`EvalExprCore.lean`](Mtg/Engine/Game/Layers/EvalExprCore.lean), [`EvalExpr.lean`](Mtg/Engine/Game/Layers/EvalExpr.lean), [`Layer4.lean`](Mtg/Engine/Game/Layers/Layer4.lean), [`Layer6Helpers.lean`](Mtg/Engine/Game/Layers/Layer6Helpers.lean) (`evalStaticPredMaybeTargetKw`), [`Layer7.lean`](Mtg/Engine/Game/Layers/Layer7.lean) (`cdaBasePTAux`..`snapshotPTAux`), [`ZoneReducers.lean`](Mtg/Engine/Game/State/ZoneReducers.lean) (`followMoved`), [`Targeting.lean`](Mtg/Engine/Game/Targeting.lean), [`SpellTargets.lean`](Mtg/Engine/Game/SpellTargets.lean) (`shiftInstrTargetSlots`), [`ManaSolver/Flow.lean`](Mtg/Engine/Game/ManaSolver/Flow.lean) (`solveFlowForParsedCost`, `foldMultisetVecs`, `canPayPrepared`), [`ManaSolver/{Plan,Reachability,Uniqueness}.lean`](Mtg/Engine/Game/ManaSolver/Plan.lean), [`ActivationCosts/Search.lean`](Mtg/Engine/Game/ActivationCosts/Search.lean) (`searchDisjointPicks`), and pure recursive grammar helpers under `Mtg/Engine/Card/Parser/` (including [`StaticGrammar.lean`](Mtg/Engine/Card/Parser/StaticGrammar.lean)'s `parseNovelStaticFallback`). | Nested recursion through `Array`/`Option`, explicit `visited` cycle guards without a fuel/cardinality measure, or convenience `partial` annotations. | Convert to total `def`s via `Array.attach`/`Option.attach` + `sizeOf` / `termination_by` (matching [`TextScan.lean`](Mtg/Engine/Card/Parser/TextScan.lean), `assembleBoundSteps` (`termination_by steps.size - idx`) in [`DiscourseBind.lean`](Mtg/Engine/Card/Parser/DiscourseBind.lean), and `searchCombinations` / `searchCrewSelections` in [`ActivationCosts/Search.lean`](Mtg/Engine/Game/ActivationCosts/Search.lean)), or bounded `Nat` fuel decrement (as in [`Layer5.lean`](Mtg/Engine/Game/Layers/Layer5.lean)'s `evalLayer5Aux`). |
| **B. Genuinely unbounded operational / fixpoint loops** | [`Trampoline.lean`](Mtg/Engine/Game/Trampoline.lean) (`stepTaskFrame`, `runTrampolineLoop`, `runUntilIdleOrPrompt`), [`StateBasedActions.lean`](Mtg/Engine/Game/StateBasedActions.lean) (`runSbaFixpointCoreWith`), [`Movement.lean`](Mtg/Engine/Game/Movement.lean) (`move`, `runLinkedExileBatch`, `flushQueuedLinkedExile`, `returnLinkedExileMoves`, `runEndControlExileLoop`), [`Expiry/Core.lean`](Mtg/Engine/Game/Expiry/Core.lean) (`reconcileControl*With`, `expireEffectByIdWith`, `restoreCopiesWhereWith`), [`ProposalResume.lean`](Mtg/Engine/Game/ProposalResume.lean), [`Decisions.lean`](Mtg/Engine/Game/Decisions.lean) (`resolvePendingRandomAux`, backing `resolvePendingRandom`—whose total single-step `resolveOneRandom` and `resolvePendingRandom_ne_zero` already landed in Phase 1), [`Demo/Loop.lean`](Mtg/Demo/Loop.lean) (interactive REPL). | *Magic: The Gathering* admits mandatory infinite loops (CR 730) and interactive CLI loops are unbounded; direct termination proofs do not exist in general. | **Factor total single-step transitions** (event reducers `applyChange` / `applyRulesEvent` / `applyEngineChange`, `runSingleSbaPass`, atomic task-frame steppers) out of the fixpoint driver, prove **inductive single-step invariant preservation** (`Inv g → Inv (step g)`), and provide **fueled total wrappers** (`*Fuel (fuel : Nat)`) or an inductive reachability relation (`Step*`) to lift single-step post-conditions to multi-step runs. |

### 1.3 `Id.run do` Imperative-Loop Friction

Many functions in `Mtg.Engine` use `Id.run do` (or `Except` `do`) with `let mut`, `for ... in`, `while`, `break`, and early `return` (for example [`StateIndex.rebuildObjects`](Mtg/Engine/Game/State/Index.lean), [`StateIndex.truncateEvents`](Mtg/Engine/Game/State/Index.lean), [`solveSingleUnitFlow`](Mtg/Engine/Game/ManaSolver/Flow.lean), [`Decisions.uniqueObjectIds`](Mtg/Engine/Game/Decisions.lean), and [`validateCommanderDeck`](Mtg/Engine/Deck.lean)). While Lean 4 elaborates `do` loops into transparent `ForIn` / `StateT` / `ExceptT` combinators, proving loop invariants over deeply nested mutable `do` blocks with early `return`/`break` is brittle and produces slow proof terms.

**Policy**: Whenever a function targeted for post-condition theorems uses an `Id.run do` loop whose invariant needs induction, refactor the hot loop into a clean structural recursion or `Array.foldl` / tail-recursive helper with explicit accumulator arguments (preserving $O(n)$ in-place array linearity via Lean's FBIP reference-count uniqueness) so post-condition proofs reduce to short, stable structural/fold inductions (as applied in Phase 2 / PR #805 across [`Mana.lean`](Mtg/Engine/Mana.lean)—refactoring `ManaCost.{stripColored,stripColorless,resolveFirstPhyrexian}`, `ManaPool.{spendAnyUnit?,groupFlexibleSymbols,payUnits?,coveredMana,solveHybridsCover,solveTwobridsCover}`, and private `singleColorTierCounts` / `solveHybridsPayAux` / `solveTwobridsPayAux` off `Id.run do`—and [`Card/ManaTypes.lean`](Mtg/Engine/Card/ManaTypes.lean)'s `ManaOutput.multisetChoices`).

---

## 2. Architecture & Design Decisions

### D1: Pre-Condition Encoding — Explicit `Prop` Proof Arguments on Functions

- **Mechanism**: Functions with non-trivial pre-conditions accept explicit `Prop` proof parameters—for example:
  ```lean
  def setObjectAt (g : Game) (i : Nat) (o : GameObject)
      (hi : i < g.objects.size)
      (hid : g.objects[i].id = o.id)
      (hzone : g.objects[i].zone = o.zone) : Game :=
    { g with objects := g.objects.set i o hi }
  ```
- **Binder explicitness (`lakefile.toml`)**: Because [`lakefile.toml`](lakefile.toml) sets `autoImplicit = false` and `relaxedAutoImplicit = false`, every type and proof parameter is declared explicitly.
- **Auto-discharged defaults (`:= by ...`)**: Use `:= by ...` (such as `:= by decide` or `:= by omega`) **only** for leaf constant-time obligations (e.g., `CardSubtype.ofName "Aura"` literal lookup or fixed constant bounds). Never attach open-ended `simp` / search tactics as default argument fillers on heavily called engine functions, as that hides proof failures and slows elaboration.
- **Zero runtime overhead**: Lean 4 erases `Prop` terms and `Prop`-typed parameters during LCNF/IR compilation, so proof arguments add zero heap allocations and zero runtime branches, while replacing `[i]!` / `set!` / `eraseIdx!` / `panic!` removes runtime bounds-check and panic branches.
- **Unpolluted core data structures**: Core runtime and AST types (`Game`, `CoreGameState`, `GameObject`, `CardDef`, `CardSubtype`, `ManaPool`, `StateIndex`, `LowerSlice`) keep their existing plain data fields without embedded `Prop` fields. This preserves `BEq` (including `Game.replayEvents g.events == g`), `Inhabited`, `Hashable`, `Repr`, `HasTextChange`, and [`ProposalCheckpoint`](Mtg/Engine/Game/State/Core.lean) projection cleanly, while functions carry the proofs of external predicates (`CardSubtype.Valid`, `LowerSlice.Valid`, `ManaVec.Valid`, `StateIndex.Valid`, `Game.HasPlayer`, `Game.HasObject`, `Game.CoreInv`).

### D2: Post-Condition Encoding — Extrinsic Kernel-Checked `theorem`s

- **Mechanism**: Every target function keeps its clean computational return type (`Game`, `ManaPool`, `Option ManaPool`, `Array GameObject`, `Except String Game`, etc.) and is paired with named `theorem`s about its result:
  ```lean
  theorem findObjectIdx?_lt (g : Game) (id : ObjectId) (i : Nat)
      (h : g.findObjectIdx? id = some i) : i < g.objects.size

  theorem findObjectIdx?_get_id (g : Game) (id : ObjectId) (i : Nat)
      (h : g.findObjectIdx? id = some i) :
      (g.objects[i]'(g.findObjectIdx?_lt id i h)).id = id
  ```
- **Why extrinsic theorems compose cleanly with proof-carrying pre-conditions**:
  1. Callers stay free of `.val` / `.1` subtype unwrapping and proof-transport `cast` boilerplate.
  2. Multiple orthogonal post-conditions (`*_lt`, `*_size`, `*_valid`, `*_preserves_*`, `*_sound`, `*_complete`) can be stated and proved independently and reused selectively as `@[simp]` or explicit lemmas.
  3. Downstream callers feed step 1's post-condition theorem directly into step 2's pre-condition proof argument (e.g., `findObjectIdx?_lt` + `GameObject.applyChange_id` + `GameObject.applyChange_zone` discharge `Game.setObjectAt` in [`applyObjectOrStackChange`](Mtg/Engine/Game/Layers/ProposalCheckpoint.lean)).

### D3: Two-Tier Proof Placement, Build Speed & Windows-Safe Lake Topology

Adding proofs must not slow down the critical path of `-O1` precompiled libraries (`CardModel`, `OracleParser`, `GameCore`) or violate [`AGENTS.md`](AGENTS.md)'s acyclic-module and Windows `dynlib` → `plugin` invariants:

```mermaid
flowchart TD
    subgraph Precompiled["Precompiled dynlib Libraries (C codegen; lean theorems erased)"]
        CM["Mtg.Engine.CardModel (-O1)<br/>Predicates + Composable Contract Lemmas"]
        OP["Mtg.Engine.OracleParser (-O1)<br/>LowerSlice.Valid + Composable Lemmas"]
        GC["Mtg.Engine.GameCore (-O1)<br/>StateIndex.Valid, Game.HasPlayer/HasObject/CoreInv<br/>+ Composable Lemmas"]
        GM["Mtg.Engine.Game (-O0)<br/>ManaVec.Valid + Proof-Carrying Rules Cores"]
        AG["Mtg.Engine.Agent (-O0)"]
        DC["MtgDemoCore (-O0)"]
        CM --> OP
        CM --> GC --> GM --> AG --> DC
    end

    subgraph Interpreted["Non-Precompiled Mtg.Engine (Zero C codegen; parallel with Tests)"]
        PF["Mtg.Engine.Proofs<br/>(Mtg/Engine/Proofs/*.lean)<br/>Deep Algebraic, Relational & Preservation Suites"]
        TS["Mtg.Engine.Tests<br/>(#guard Regression Suites)"]
        EN["Mtg.Engine (defaultTarget)"]
        PF --> EN
        TS --> EN
    end

    CM -.-> PF
    OP -.-> PF
    GC -.-> PF
    GM -.-> PF
    AG -.-> PF
    DC -.-> PF
```

1. **Tier A — Co-located in the defining module**:
   - Pre-condition `Prop` predicates (e.g., `CardSubtype.Valid`, `CounterBag.Canonical`, `DeckValid`, `ManaVec.Valid`, `LowerSlice.Valid`, `StateIndex.ObjectsValid`, `StateIndex.EventsValid`, `StateIndex.Valid`, `Game.HasPlayer`, `Game.HasObject`, `Game.CoreInv`).
   - Fast, lightweight **composable post-condition theorems** actually needed by downstream runtime callers to discharge subsequent pre-condition proof arguments (e.g., `Rng.ofSeed_ne_zero`, `Rng.next_ne_zero`, `Game.findObjectIdx?_lt`, `Game.putObject_hasObject`, `GameObject.applyChange_id`, `GameObject.applyChange_zone`, `ReplacementTier.rank_le_five`, `ManaVec` preservation lemmas, `LowerSlice.of_valid`).
   - Lean 4 emits zero C runtime code for `Prop` definitions and `theorem`s, and keeping Tier-A proofs small/structural avoids elongating `.olean` elaboration on the critical path.
2. **Tier B — Dedicated non-precompiled `Mtg/Engine/Proofs/*.lean` modules**:
   - Multi-step behavioral, algebraic, soundness/completeness, and cross-reducer preservation theorem suites live under `Mtg/Engine/Proofs/`, aggregated by a thin `Mtg/Engine/Proofs.lean` umbrella imported by [`Mtg/Engine.lean`](Mtg/Engine.lean) (mirroring `Mtg/Engine/Tests.lean`).
   - Because `Mtg.Engine` is non-precompiled (`precompileModules = false`) and no reachable `:shared` library (`dynlib` or `plugin`—`OracleData`, `CardModel`, `CardPrint`, `OracleParser`, `Catalog`, `GameCore`, `Game`, `Agent`, `Fixture`, `MtgDemoCore`) imports `Mtg.Engine.Proofs`, this topology:
     - Passes [`scripts/check-lake-dynlib-order.py`](scripts/check-lake-dynlib-order.py) with zero `dynlib` → `plugin` edges.
     - Emits zero C/DLL compilation work for deep proofs.
     - Compiles `Mtg/Engine/Proofs/*` in parallel with `Mtg/Engine/Tests/*`, `OracleRulings`, and `MtgDemo`.
     - Keeps `mtg-demo` and `oracle-roundtrip` completely decoupled from `Mtg.Engine.Proofs`.
3. **Preserving `@[irreducible, noinline]` barriers**:
   - [`parseOracleCard`](Mtg/Engine/Card/ParseOracle.lean), [`parseOracleCard!`](Mtg/Engine/Card/ParseOracle.lean), [`Catalog.lean`](Mtg/Engine/Catalog.lean) builders, [`supportedCatalogCards`](Mtg/Engine/Catalog/Supported.lean), and [`Fixture.lean`](Mtg/Engine/Fixture.lean) fixtures remain `@[irreducible, noinline]` so `#guard` elaboration throughput never regresses.
   - Post-condition theorems about `parseOracleCard` prove properties of transparent `Parser.parseOracleCardCompositional` and lift them via local `unfold parseOracleCard` inside the `theorem` body without removing `@[irreducible, noinline]`.
4. **Strict acyclic module discipline**:
   - Zero `@[extern]` / `@[export]` attributes (enforced by [`scripts/ci-lake-build.sh`](scripts/ci-lake-build.sh)). Where lower-module helpers take callbacks (`MovementHooks` in [`Expiry/Core.lean`](Mtg/Engine/Game/Expiry/Core.lean), `TrampolineDrain` in [`TriggerMatch/Batch.lean`](Mtg/Engine/Game/TriggerMatch/Batch.lean)), pre-condition / post-condition specifications parameterize over the callback's contract predicate (assumption-guarantee style: *"if `hooks` preserves `Inv`, then `expireEffectByIdWith` preserves `Inv`"*).

### D4: External Validation Boundaries vs. Internal Proof-Carrying Cores ("Validate Once, Carry Proof")

- **Runtime validation stays at untrusted boundaries**:
  - Card text parsing: [`parseOracleCard`](Mtg/Engine/Card/ParseOracle.lean), [`CardSubtype.ofOracle?`](Mtg/Engine/TypeLine.lean), [`Parser.parseTypeLine`](Mtg/Engine/Card/Parser/FrameSplit.lean).
  - Deck & game setup: [`validateDeck`](Mtg/Engine/Deck.lean), [`validateCommanderDeck`](Mtg/Engine/Deck.lean), [`Start.startWithRng`](Mtg/Engine/Game/Start.lean), [`Mtg.Demo.parseDeckListWithSideboard`](Mtg/Demo/DeckList.lean).
  - Gameplay & CLI actions: [`Game.apply`](Mtg/Engine/Game/Actions.lean), [`Game.applyAction`](Mtg/Engine/Game/Actions.lean), decision entry points in [`Decisions.lean`](Mtg/Engine/Game/Decisions.lean), [`Demo/Commands.lean`](Mtg/Demo/Commands.lean).
- **Proof-carrying handoff**: Each boundary validator gets an `ok`-soundness / `some`-soundness post-condition theorem connecting its runtime check to a `Prop` predicate, and internal functions called after validation accept that proof directly instead of panicking or re-validating.
- **Incremental migration for high-fan-in unsafe accessors**:
  - Low-fan-in internal functions (`Game.setObjectAt`, `StateIndex.record*`, `StateIndex.truncateEvents`, `Rng.next`, `ManaVec` ops, `foldMultisetVecs`, `singleColorTierCounts`, `defaultLegendToKeep`, `describeStackTarget`) are updated **directly in place** within their phase.
  - High-fan-in unsafe accessors (`Game.player` and `Game.object!`) follow a **three-step migration**:
    1. Introduce proof-carrying `Game.playerOf` (`(h : g.HasPlayer p)`) and `Game.object` (`(h : g.HasObject id)`) in [`State/Core.lean`](Mtg/Engine/Game/State/Core.lean) in Phase 4 alongside composable preservation theorems.
    2. Migrate callers subsystem-by-subsystem across Phases 4–8.
    3. Retire `Game.object!` and unchecked `Game.player` from production engine modules in Phase 8 (keeping explicitly test-only conveniences such as [`Game.mustApply`](Mtg/Engine/Game.lean) and [`Fixture.lean`](Mtg/Engine/Fixture.lean) clearly segregated from rules execution).

### D5: Proof Discipline & Soundness Guardrails

- **Zero `sorry`, zero `axiom`, zero `admit`**:
  - `lake build --wfail` fails on any `sorry` (which emits a warning).
  - Implemented in Phase 0 (PR #796): [`scripts/ci-lake-build.sh`](scripts/ci-lake-build.sh) invokes [`scripts/check-lean-soundness.py`](scripts/check-lean-soundness.py) before `lake build`, using a Lean 4 comment/string/raw-string/interpolated-string/char-literal/guillemet-aware lexer to reject bare `axiom` declarations, bare `admit` tactics (including tactic bullets such as `.admit` / `·admit` and `{...}` code inside `s!"..."`/`f!"..."`/`m!"..."` interpolations), and soundness-weakening option overrides (`warningAsError false`, `warn.sorry false`, `debug.skipKernelTC true`, `debug.proofAsSorry true`, `debug.byAsSorry true`, `debug.terminalTacticsAsSorry true`) across `Mtg/` (`set_option`) and [`lakefile.toml`](lakefile.toml) (`leanOptions` table and array forms, `moreLeanArgs`, and `weakLeanArgs`, stripping one leading `weak.` component per `Lean.Language.Lean.reparseOptions` and parsing `getopt_long` short-flag clusters before `-D`).
- **Deterministic, low-heartbeat proofs**:
  - Prefer explicit lemma application, `simp only [...]`, `omega`, `cases`, `induction`, and `rfl` over broad `simp_all` or kernel `decide` on large terms.
  - Avoid `local syntax ... : tactic` declarations inside heavily imported precompiled root modules (registering `[tactic_parser]` forces Lean to rebuild the global tactic parser table); use ordinary theorem/lemma combinators instead, and avoid `by decide` over unbalanced search trees or repeated big-`Nat` key encodings on large sorted tables (both concrete bottlenecks observed in [`TypeLine.lean`](Mtg/Engine/TypeLine.lean) and [`Proofs/TypeLineDeck.lean`](Mtg/Engine/Proofs/TypeLineDeck.lean) and targeted for cleanup in Wave 14 Phase 30 of [`SIMPLIFICATION_PLAN.md`](SIMPLIFICATION_PLAN.md)).
  - Guard against heartbeat bloat by keeping each `Mtg/Engine/Proofs/*` module focused on one domain so proof elaboration stays parallel and fast under CI's 15-minute Windows timeout.

### D6: Rejected Alternatives

- **Alternative A — Intrinsic `{ r // Q r }` Subtype return types everywhere**: Pollutes every call site with `.val`, breaks `do`-notation and `BEq` ergonomics, and forces bundling unrelated post-conditions into a single return type.
- **Alternative B — Embedding `Game.WellFormed` proof fields directly inside `CoreGameState` / `Game`**: Breaks structural `BEq Game` (`Game.replayEvents g.events == g`), `Inhabited Game`, `ProposalCheckpoint` field sharing, and incremental adoption (every test fixture and reducer would have to construct full well-formedness proofs simultaneously before anything compiles).
- **Alternative C — Putting all deep theorem suites inside `-O1` `CardModel` / `GameCore` modules**: Serializes heavy proof elaboration ahead of all downstream modules and `#guard` shards.
- **Alternative D — Forcing termination proofs on `Trampoline.runUntilIdleOrPrompt`, `runSbaFixpointCoreWith`, or `Demo/Loop`**: Unsound in general because MTG has mandatory infinite loops (CR 730) and interactive loops are unbounded; factoring total single-step transitions plus fueled wrappers achieves full rigor without false termination claims.

---

## 3. Detailed Phased Implementation Plan

Each phase is scoped to land as 1–2 focused, green PRs passing all three CI verification gates on both `ubuntu-latest` and `windows-latest`. Phases follow the Lake module DAG bottom-up so every layer's post-condition theorems are ready before downstream layers depend on them.

### Phase 0 — Proof Infrastructure, Naming Conventions & CI Guardrails *(Completed — PR #796)*

**Goal**: Establish the shared proof scaffolding, naming/style rules, and automated soundness checks before modifying production signatures.

**Completed Changes**:
1. **Created proof umbrella ([`Mtg/Engine/Proofs.lean`](Mtg/Engine/Proofs.lean))**:
   - Added [`Mtg/Engine/Proofs.lean`](Mtg/Engine/Proofs.lean) as the non-precompiled Tier-B proof umbrella for future `Mtg/Engine/Proofs/<Domain>.lean` suites and imported `Mtg.Engine.Proofs` in [`Mtg/Engine.lean`](Mtg/Engine.lean).
   - Verified via [`scripts/check-lake-dynlib-order.py`](scripts/check-lake-dynlib-order.py) that zero topology violations exist and that `Mtg.Engine.Proofs` and `Mtg.Engine.Proofs.*` belong to non-precompiled `Mtg.Engine`.
2. **Added static soundness guards ([`scripts/check-lean-soundness.py`](scripts/check-lean-soundness.py) + [`scripts/ci-lake-build.sh`](scripts/ci-lake-build.sh))**:
   - Added [`scripts/check-lean-soundness.py`](scripts/check-lean-soundness.py) and invoked it from [`scripts/ci-lake-build.sh`](scripts/ci-lake-build.sh) before `lake build`, rejecting bare `axiom` declarations, bare `admit` tactics (including tactic bullets and interpolated-string `{...}` code), and soundness-weakening option overrides (`warningAsError false`, `warn.sorry false`, `debug.skipKernelTC true`, `debug.proofAsSorry true`, `debug.byAsSorry true`, `debug.terminalTacticsAsSorry true`) across `Mtg/` (`set_option`) and [`lakefile.toml`](lakefile.toml) (`leanOptions` table & array forms, `moreLeanArgs`, and `weakLeanArgs`, mirroring `Lake.decodeLeanOptions`, `Lean.Language.Lean.reparseOptions`'s `weak.` strip, and Lean 4.36.0's `getopt_long` short-flag clusters).
   - Kept `lake build --wfail` enforcing zero warnings (including `sorry`) and [`scripts/ci-lake-build.sh`](scripts/ci-lake-build.sh) enforcing zero runtime panics (via `LEAN_ABORT_ON_PANIC=1` and the `PANIC at ` log scan), and updated the `Build` step comment in [`.github/workflows/lean_action_ci.yml`](.github/workflows/lean_action_ci.yml).
3. **Standardized naming, placement & soundness policies ([`AGENTS.md`](AGENTS.md) + [`docs/architecture.md`](docs/architecture.md))**:
   - Documented pre-condition predicate names (`<Type>.Valid`, `Game.HasPlayer`, `Game.HasObject`, `Game.CoreInv`, `StateIndex.ObjectsValid`, `StateIndex.EventsValid`, `StateIndex.Valid`, `DeckValid`, `CounterBag.Canonical`), `h`-prefixed proof-argument binders (`hvalid`, `hplayer`, `hobj`, `hi`, `hid`, `hzone`, `hne`, `hle`), post-condition theorem naming (`<fn>_<property>`), Tier-A/Tier-B module placement (`Mtg/Engine/Proofs/<Domain>.lean`), non-precompiled proof topology, and zero-`sorry`/`axiom`/`admit` enforcement in [`AGENTS.md`](AGENTS.md).
   - Updated [`docs/architecture.md`](docs/architecture.md) (`Mtg.Engine` Lake library row and Verification Gate 1) to reflect `Proofs.lean` and [`scripts/check-lean-soundness.py`](scripts/check-lean-soundness.py).

**Outcome (PR #796)**: Green dual-OS CI (`ubuntu-latest` + `windows-latest`) with [`Mtg/Engine/Proofs.lean`](Mtg/Engine/Proofs.lean) wired into non-precompiled `Mtg.Engine` and [`scripts/check-lean-soundness.py`](scripts/check-lean-soundness.py) active alongside `lake build --wfail`.

---

### Phase 1 — Leaf Primitives (`Color`, `Zone`, `Turn`, `Rng`, `TypeLine`, `Counter`, `Deck`) *(Completed — PR #799)*

**Goal**: Make every leaf primitive module in `Mtg.Engine.CardModel` and `Mtg.Engine.GameCore` panic-free with explicit pre-conditions and foundational post-conditions.

**Completed Changes**:

| Module | Explicit Pre-Conditions & Refactors Landed | Post-Condition Theorems Landed (Tier A + [`Proofs/Primitives.lean`](Mtg/Engine/Proofs/Primitives.lean) & [`Proofs/TypeLineDeck.lean`](Mtg/Engine/Proofs/TypeLineDeck.lean)) |
| :--- | :--- | :--- |
| [`Mtg/Engine/Color.lean`](Mtg/Engine/Color.lean) | *(all functions already total)* | **Tier B (`Proofs/Primitives.lean`)**: `Color.all_complete`, `Color.all_nodup`, `ColorSet.count_le_five`, `isColorless_iff_count_zero`, `isMonocolored_iff`, `isMulticolored_iff`, `isColorPair_iff`, `union_contains`, `union_comm`, `union_assoc`, `diff_contains`, `ofList_toList`, `toList_length`, `colorPairs_length` (`= 10`), `colorPairs_all_isColorPair`. |
| [`Mtg/Engine/Zone.lean`](Mtg/Engine/Zone.lean) | *(all functions already total)* | **Tier B (`Proofs/Primitives.lean`)**: `Zone.isHidden_eq_not_isPublic`, `Zone.isOwned_imp_owner?_isSome`, `Zone.owner?_isSome_iff` (`z.isOwned = true ∨ ∃ p, z = .outside p`), `Zone.isOwned_owner?`. |
| [`Mtg/Engine/Turn.lean`](Mtg/Engine/Turn.lean) | *(all functions already total)* | **Tier B (`Proofs/Primitives.lean`)**: `Step.all_complete`, `Step.all_nodup`, `Step.next?_none_iff` (`s.next? = none ↔ s = .cleanup`), `Step.isCombatPhase_iff`, `Step.isMainPhase_iff`, `Step.phase_beginning_iff`, `Step.phase_ending_iff`, `Step.playersReceivePriority_iff`. |
| [`Mtg/Engine/Rng.lean`](Mtg/Engine/Rng.lean) | `Rng.next (self : Rng) (h : self.state ≠ 0)`, tail-recursive `Rng.shuffleLoop` using bounds-proven `Array.swap` (eliminating `swapIfInBounds`), and `Rng.shuffle (self : Rng) (h : self.state ≠ 0) (arr : Array α)`. | **Tier A**: `Rng.ofSeed_ne_zero`, `Rng.next_ne_zero`, `Rng.shuffleLoop_ne_zero`, `Rng.shuffleLoop_size`, `Rng.shuffle_ne_zero`, `Rng.shuffle_size`. **Tier B (`Proofs/Primitives.lean`)**: `Rng.shuffleLoop_perm`, `Rng.shuffle_perm` (`List.Perm (self.shuffle h arr).2.toList arr.toList`), `Rng.shuffle_small` (`arr.size ≤ 1 → (self.shuffle h arr).2 = arr`). |
| [`Mtg/Engine/TypeLine.lean`](Mtg/Engine/TypeLine.lean) | Added `CardSubtype.Valid (s : CardSubtype) : Prop := s.id.toNat < subtypeEntries.size`, bounds-proven `CardSubtype.entry (s : CardSubtype) (h : s.Valid)`, checked `CardSubtype.entry?`, panic-free `englishName`/`pluralName`/`kind`, `CardSubtype.isCanonicalName`, checked `CardSubtype.ofName?`, `subtypeByCanonicalKey`, chunked `subtypeNameChunks`, and proof-carrying `CardSubtype.ofName (name : String) (h : isCanonicalName name = true := by decide)` replacing `ofName!` across all built-in named subtype constants (via local macro `ofChunk` delegating to `CardSubtype.ofName`) and `Repr CardSubtype`. | **Tier A**: `subtypeEntries_size_lt_uint16`, `subtypeEntries_id_eq`, `subtypeEntries_names_nodup`, `mem_subtypeEntries_plural`, `CardSubtype.mem_subtypeEntries_name_iff`, `CardSubtype.isCanonicalName_iff_mem_chunks`, `CardSubtype.mem_subtypeEntries_valid`, `CardSubtype.ofName_valid`, `CardSubtype.ofName_englishName`, `CardSubtype.ofName?_valid`, `CardSubtype.ofOracle?_valid`, `CardSubtype.all_valid`, `CardSubtype.allCreatureSubtypes_valid`, `CardSubtype.ofSubtypes_valid`. **Tier B (`Proofs/TypeLineDeck.lean`)**: `isNoncreature_eq_not_isCreatureType`, `CardSubtype.all_nodup`, `ofOracle?_of_canonical_name`, `ofName?_of_canonical_name`, `ofOracle?_englishName`. |
| [`Mtg/Engine/Card/Counter.lean`](Mtg/Engine/Card/Counter.lean) | Replaced `article.toNat!` in `CounterKind.matchPhrase` with `article.toNat?`. | Defined `CounterBag.Canonical`. **Tier A**: `canonical_toList`, `canonical_isCanonical`, `add_isCanonical`, `sub_isCanonical`, `set_isCanonical`, `merge_isCanonical`. **Tier B (`Proofs/Primitives.lean`)**: `CounterKind.all_complete`, `CounterKind.all_nodup`, `CounterKind.matchPhrase_consumed_le`, `CounterBag.Canonical.nodup`, `canonical_count`, `canonical_eq_self`, `canonical_idem`, `add_count`, `sub_count`, `set_count`, `merge_count`. |
| [`Mtg/Engine/Deck.lean`](Mtg/Engine/Deck.lean) | Eliminated `acc[i]!` in `countNames` via pure recursive `incName` + `Array.foldl`; factored `cardDeckCopyLimit?` and `checkConstructedCounts`. *(PR #802 subsequently added Commander deck construction—standalone `partial` helpers `costSpecColors`/`cardMatchesDeckPred`, `cardFullColorIdentity` dispatching on `otherFace` to `faceFullColorIdentity` (which calls `costSpecColors` directly on `additionalCosts`/`activatedAbilities` and via `keywordColors` on `keywords`, plus `AstFold.foldEffect`/`foldStaticAbility` via `instructionManaColors`, whose callbacks also call `keywordColors` and `costSpecColors`), and `validateCommanderDeck`/`isLegalCommanderDeck`—targeted in Phase 3.)* | Defined `DeckValid (fmt : Format) (cards : Array CardDef) : Prop`. **Tier B (`Proofs/TypeLineDeck.lean`)**: `countNames_nodup`, `countNames_sum`, `validateDeck_ok_iff : validateDeck fmt cards = .ok () ↔ DeckValid fmt cards`, `isLegalDeck_eq_true_iff`. |

- **Call-site & documentation updates**:
  - Wired [`Mtg/Engine/Proofs/Primitives.lean`](Mtg/Engine/Proofs/Primitives.lean) and [`Mtg/Engine/Proofs/TypeLineDeck.lean`](Mtg/Engine/Proofs/TypeLineDeck.lean) into non-precompiled [`Mtg/Engine/Proofs.lean`](Mtg/Engine/Proofs.lean).
  - Threaded `rng.state ≠ 0` proofs through [`Decisions.lean`](Mtg/Engine/Game/Decisions.lean) (`resolveOneRandom`, `resolveOneRandom_ne_zero`, `resolvePendingRandom`, `resolvePendingRandom_ne_zero`, `resolveRandom` taking `seed : UInt64 := 1`, plus bounds-proven indexing in `.chooseObject`), [`Start.lean`](Mtg/Engine/Game/Start.lean) (`startWithRng_ok_rng_ne_zero`), [`Agent.lean`](Mtg/Engine/Agent.lean) (`playWithRng` + `play` taking `seed : UInt64 := 1`), [`Demo/Cli.lean`](Mtg/Demo/Cli.lean) (`assignDecider`, `startGameWithRng`, `startDemoWithRng`), [`Demo/Loop.lean`](Mtg/Demo/Loop.lean) (`replayCompleteGameGo`, `replayCompleteGameWithRng`, `replayCompleteGame` taking `seed : UInt64 := 1`, `interactiveLoop`, `runAuto`, `checkCompleteGame`), [`Demo.lean`](Mtg/Demo.lean), and tests (`Tests/{GameGuards,Events/Part28c,Events/Part28g}.lean`, where the `Part28g` RNG tests originally lived in `Events/Part28b.lean` prior to Phase 29 / PR #801 sharding).
  - Migrated all remaining `CardSubtype.ofName!` references in tests (`CatalogModelTests.lean`, `Tests/{CardModelGuards,ParseOracleA,StaticAbilities,Step,Builders/TriggerEffects}.lean`, where `Tests/ParseOracle.lean` was sharded into `ParseOracleA`–`ParseOracleC` in Phase 29 / PR #801) and [`docs/card-and-ability-model.md`](docs/card-and-ability-model.md) onto `CardSubtype.ofName` / `CardSubtype.ofName?` / `CardSubtype.Valid` / `CardSubtype.entry`.

**Outcome (PR #799)**: Green dual-OS CI (`ubuntu-latest` + `windows-latest`) across all three gates (soundness/dynlib/zero-warning/zero-panic build, `oracle-roundtrip`, and `examples/*.txt`), with `Mtg/Engine/Proofs/{Primitives,TypeLineDeck}.lean` owned by non-precompiled `Mtg.Engine` and zero `sorry` / `axiom` / `admit`.

---

### Phase 2 — Mana Cost & Mana Pool Arithmetic (`Mana.lean`, `Card/ManaTypes.lean`) *(Completed — PR #805)*

**Goal**: Eliminate every unchecked `[i]!` / `set!` in [`Mtg/Engine/Mana.lean`](Mtg/Engine/Mana.lean) and [`Mtg/Engine/Card/ManaTypes.lean`](Mtg/Engine/Card/ManaTypes.lean) and prove conservation, restriction-soundness, Phyrexian-resolution, and cost-reduction theorems.

**Completed Changes**:

| Module | Explicit Pre-Conditions & Refactors Landed | Post-Condition Theorems Landed (Tier A + [`Proofs/ColorMana.lean`](Mtg/Engine/Proofs/ColorMana.lean)) |
| :--- | :--- | :--- |
| [`Mtg/Engine/Mana.lean`](Mtg/Engine/Mana.lean) | Discharged `symbols[i]'hi` / `symbols.set i _ hi` in `ManaCost.addGeneric` and `ManaCost.convokePayOne`, exposed `ManaPool.eraseFirst?` (replacing its dead runtime bounds branch with `Array.findIdx?_eq_some_iff_getElem`), and exposed `ManaPool.groupFlexibleSymbols` (refactored off `Id.run do` onto `Array.foldl` with `Array.findIdx?_eq_some_iff_getElem`, eliminating `twobrids[i]!`/`hybrids[i]!`/`set!`). Added explicit tier-array bounds proofs to private `ManaPool.singleColorTierCounts (hk : k ≤ tiers.size)` (tail-recursive `go` using `tiers[i]'hi`), `hybridTierCounts (hka : ka ≤ tiersA.size) (hkb : kb ≤ tiersB.size)`, and `hybridTierScore (hka : ka ≤ tiersA.size) (hkb : kb ≤ tiersB.size)`. Refactored `ManaCost.{stripColored,stripColorless,resolveFirstPhyrexian}` (`Array.foldl`), `ManaPool.spendAnyUnit?` (`order.findSome?`), private `solveHybridsPayAux` (subtype candidates `{ ka : Nat // ka ≤ k ∧ ka ≤ tiersA.size ∧ k - ka ≤ tiersB.size }` + private `foldRange` + `Array.foldl`) and `solveTwobridsPayAux` (`foldRange`), `ManaPool.payUnits?` (pure `Option` `do` chaining `payFixedPass`, bounds-proven `payFlexiblePass (htb : tbRem.size = twobrids.size) (hhybA : hybARem.size = hybrids.size) (hhybB : hybBRem.size = hybrids.size)` eliminating `tbRem[i]!`/`hybARem[i]!`/`hybBRem[i]!`/`set!`, and `payGenericPass`), and `ManaPool.coveredMana` (exposing `ColorCounts`, `ColorCounts.{get,sub}`, `coverFixedPass`, `solveHybridsCover`/`solveHybridsCoverLoop`, and `solveTwobridsCover`/`solveTwobridsCoverLoop`) off `Id.run do`. | **Tier A** (in `namespace ManaPool`): private `foldRange_inv`, `array_foldl_inv`, `solveHybridsPayAux_spec`, `solveTwobridsPayAux_spec`, `solveTwobridsPay_spec`, `solveTwobridsPay_twobridJs_length`, `solveTwobridsPay_hybridAs_length`, and `solveTwobridsPay_hybridAs_le` (alongside pre-existing `ManaPool.empty_isEmpty`). **Tier B (`Proofs/ColorMana.lean`)**: `ManaCost` (`manaValue_empty`, `manaValue_zero`, `manaValue_addCost`, `manaValue_addGeneric`, `manaValue_reduceGeneric_le`, `manaValue_reduceByCost_le`, `substituteX_not_containsX`, `convokePayOne_manaValue_lt` including `.phyrexian`, `colors_addCost`, `phyrexianAsColored_not_hasPhyrexian`, `phyrexianAsColored_manaValue`, `phyrexianAsColored_colors`, `resolveFirstPhyrexian_phyrexianCount_lt`, `phyrexianVariants_not_hasPhyrexian`), `ManaUnit` (`spendPriorityTier_isSome_iff : (u.spendPriorityTier spend).isSome = true ↔ ∀ r, u.restriction = some r → r.allows spend = true`), and `ManaPool` (`total_empty`, `isEmpty_iff_total_zero`, `total_addUnit`, `total_addUnits`, `total_add`, `spendOneUnit?_sound`, `spendAnyUnit?_sound`, `payUnits?_conservation : p.payUnits? cost spend = some (p', units) → p'.total + units.size = p.total ∧ ∀ u ∈ units, (u.spendPriorityTier spend).isSome = true`, `pay?_eq_map_fst`, `canPay_iff_pay?_isSome`, `coveredMana_le_manaValue`). |
| [`Mtg/Engine/Card/ManaTypes.lean`](Mtg/Engine/Card/ManaTypes.lean) | Replaced nested `Id.run do` + `ts[idx]!` in `ManaOutput.multisetChoices` with bounds-proven `ManaOutput.multisetChoicesLoop` (`termination_by ts.size - idx`, `ts[idx]'hidx`) and `ManaOutput.multisetChoicesGo`. | **Tier B (`Proofs/ColorMana.lean`)**: `ManaOutput.allows_of_mem_allChoices` (generalized over any subset-preserving `dedupTypes` satisfying `∀ xs t, t ∈ dedupTypes xs → t ∈ xs`) and `ManaOutput.allows_of_mem_allChoices_default`. |

- **Wiring & call-site compatibility**:
  - Wired [`Mtg/Engine/Proofs/ColorMana.lean`](Mtg/Engine/Proofs/ColorMana.lean) into non-precompiled [`Mtg/Engine/Proofs.lean`](Mtg/Engine/Proofs.lean).
  - Existing public `ManaCost`, `ManaPool`, and `ManaOutput` call sites required no signature migrations because all new proof-carrying pre-conditions live on internal payment helpers (private `singleColorTierCounts`, `hybridTierCounts`, and `hybridTierScore`, plus `ManaPool.payFlexiblePass`).

**Outcome (PR #805)**: Green dual-OS CI (`ubuntu-latest` + `windows-latest`) across all three gates (soundness/dynlib/zero-warning/zero-panic build, `oracle-roundtrip`, and `examples/*.txt`), with zero unchecked `[i]!` / `set!` / `eraseIdx!` / `panic!` remaining in [`Mtg/Engine/Mana.lean`](Mtg/Engine/Mana.lean) and [`Mtg/Engine/Card/ManaTypes.lean`](Mtg/Engine/Card/ManaTypes.lean), `Mtg/Engine/Proofs/ColorMana.lean` owned by non-precompiled `Mtg.Engine`, and zero `sorry` / `axiom` / `admit`.

---

### Phase 3 — Card AST De-Partialization, Layer-3 Text Changes, Commander Deck Validation & Oracle Parser Scanning (`Mtg/Engine/Card/*`, `Deck.lean`)

**Goal**: Make structurally terminating Card AST traversals, `CardDef` equality, and Commander deck-validation helpers total so the kernel can prove post-conditions about them, prove the foundational `LowerSlice` UTF-8 invariant, and add contracts across `Card/Parser/*` and `Deck.lean`.

1. **De-partialize structurally terminating AST & deck-validation functions (unblocking kernel proofs)**:
   - [`CardDef.lean`](Mtg/Engine/Card/CardDef.lean): convert `beqCardDef` from `private partial def` to a total `def` using `termination_by sizeOf a` (recursing over `otherFace : Option CardDef`), and replace the `(CardSubtype.ofName? "Badger").getD .beast` silent fallback in `NamedCardToken.toCardDef` (`.giantBadger`) with proof-carrying `CardSubtype.ofName "Badger"`.
   - [`Ability.lean`](Mtg/Engine/Card/Ability.lean): convert `StaticReplacementSpec.flatten` and `Instruction.flatten` to total `def`s via `Array.attach` / `sizeOf`.
   - [`ExprTraverse.lean`](Mtg/Engine/Card/ExprTraverse.lean), [`AstFold.lean`](Mtg/Engine/Card/AstFold.lean), and [`AstTransform.lean`](Mtg/Engine/Card/AstTransform.lean): convert the mutual `fold*` and `map*` traversals from `partial def` to total `def`s via `Array.attach` / `Option.attach` (matching the existing `Array.attach` guidance in [`docs/architecture.md`](docs/architecture.md#lean-4-engineering-invariants)). Keep C-compilation overhead neutral by preserving the existing parallel `AstFold` / `AstTransform` module split and measuring build time.
   - [`Effect.lean`](Mtg/Engine/Card/Effect.lean) & [`Card/Cost.lean`](Mtg/Engine/Card/Cost.lean) & [`Card/StaticAbility.lean`](Mtg/Engine/Card/StaticAbility.lean): replace residual structural `partial def`s with total `def`s (or `AstFold` calls where appropriate).
   - [`Deck.lean`](Mtg/Engine/Deck.lean) *(Commander construction added in PR #802)*: convert `costSpecColors` (recursing on `CostSpec.or` branches) and `cardMatchesDeckPred` (recursing on `ObjectPred` `.all`/`.any`/`.not`) from `partial def` to total `def`s via standalone `Array.attach` / `sizeOf` (independent of `AstFold`), eliminate `extraCandidates[0]!` in `validateCommanderDeck` via dependent bounds (`if h : 0 < extraCandidates.size`), expose `colorSetSubset` (and `faceFullColorIdentity` if referenced by Tier-B `otherFace` equation lemmas) by dropping `private` where needed, and factor the `let mut extraCandidates` / singleton / color-identity loops into clean structural/fold helpers matching `checkConstructedCounts` (note: both `cardFullColorIdentity` and `faceFullColorIdentity` are already non-partial `def`s; `cardFullColorIdentity`'s top-level `otherFace` match already reduces directly in the kernel, whereas full kernel reduction of `faceFullColorIdentity` requires both this bullet's `costSpecColors` conversion—called directly across `additionalCosts` and `activatedAbilities` as well as via `keywordColors` and `instructionManaColors`—and the `AstFold` mutual `fold*` de-partialization above for `foldEffect` / `foldStaticAbility` and the mutual helpers they call).
   - [`TextChangeDerive.lean`](Mtg/Engine/Card/TextChangeDerive.lean): optionally update `mkAuxDef` so recursive/mutual cliques emit total `def`s (using `Array.attach`/`List.attach`/`Option.attach`) instead of `private partial def`, unlocking non-empty Layer-3 text-change composition theorems.
2. **Card AST & Commander deck post-condition theorems (`Mtg/Engine/Proofs/CardAst.lean`, `Mtg/Engine/Proofs/TypeLineDeck.lean` / `Proofs/Deck.lean`)**:
   - `ExprTransform` & `AstTransform` identity laws: default identity `ExprTransform := {}` and `AstTransform := {}` satisfy `map* {} x = x` across `Expr` and `Ability` AST types.
   - `HasTextChange` identity law: `HasTextChange.applyTextChanges #[] x = x` across `Primitives`, `Expr`, `Cost`, `Targeting`, `TriggerPattern`, `Ability`, `StaticManaSpentInterest`, and `CardDef` (note: [`TextChangeDerive.lean`](Mtg/Engine/Card/TextChangeDerive.lean)'s generated instances already short-circuit `if tcs.isEmpty then x`, so empty-change identity holds immediately!). Once `TextChangeDerive.lean` emits total `def`s, add non-empty sequential composition / preservation theorems for `TextChange.applyColor`, `TextChange.applySubtype`, and `TypeSetMod.apply` / `ColorSetMod.apply`.
   - [`Targeting.lean`](Mtg/Engine/Card/Targeting.lean): `CountRange.ofBounds_min_le_max`, `TargetSpec.resolveChosenXBounds_slots_size`, `TargetSpec.resolveEventAmountBounds_slots_size`, `TargetSpec.distinctPosGroups` in-bounds positions (`∀ grp ∈ spec.distinctPosGroups, ∀ pos ∈ grp, pos < spec.totalPositions`) alongside replacing `ts.slots[i]!` in `slotAtPos?`, `posRangeOfSlot`, and `distinctPosGroups` with bounds-proven `ts.slots[i]'hi`.
   - [`KeywordExpand.lean`](Mtg/Engine/Card/KeywordExpand.lean): CR 702.61b / 702.37e separation invariant (`KeywordAbility.expand (.morph ..)` populates `specialActions` and leaves `activatedAbilities` empty so Split second never blocks Morph).
   - [`CardDef.lean`](Mtg/Engine/Card/CardDef.lean): `CardDef.beqCardDef` reflexivity (`c == c = true` under component `LawfulBEq`), `CardDef.withKeyword` preserves printed characteristics.
   - [`Deck.lean`](Mtg/Engine/Deck.lean): define `CommanderDeckValid (commanders cards : Array CardDef) (extraColor? : Option Color) : Prop` and prove `validateCommanderDeck_ok_iff : validateCommanderDeck commanders cards extraColor? = .ok () ↔ CommanderDeckValid commanders cards extraColor?` and `isLegalCommanderDeck_eq_true_iff`; for `colorSetSubset` (made public in `Deck.lean`, or proved co-located in `Deck.lean`), prove `colorSetSubset_iff`, reflexivity (`colorSetSubset s s = true`), and transitivity; for `cardFullColorIdentity` directly (once `faceFullColorIdentity` is exposed or co-located in `Deck.lean`, without waiting on `AstFold`), prove its defining `otherFace` equations (`c.otherFace = none → cardFullColorIdentity c = faceFullColorIdentity c` and `c.otherFace = some back → cardFullColorIdentity c = (faceFullColorIdentity c).union (faceFullColorIdentity back)`); and once `AstFold`'s mutual `fold*` (`foldEffect` / `foldStaticAbility`) is total, prove the `colorSetSubset` inclusion lemmas (`colorSetSubset c.faceColorIdentity (cardFullColorIdentity c) = true`, and `c.otherFace = some back → colorSetSubset back.faceColorIdentity (cardFullColorIdentity c) = true`, where extensiveness of the folds suffices even while `costSpecColors` is opaque because `ColorSet.union` preserves its left argument).
3. **Oracle parser scanning & discourse binding contracts (`Mtg/Engine/Card/OracleNorm.lean`, `Card/Parser/{TextScan,FrameSplit,DiscourseBind,Lexer,ParagraphClass}.lean`, `ParseOracle.lean`, `Proofs/ParserText.lean`)**:
   - **Foundational UTF-8 invariant**: prove `OracleNorm.lowerAscii_utf8ByteSize (s : String) : (OracleNorm.lowerAscii s).utf8ByteSize = s.utf8ByteSize` (formally verifying the exact assumption documented at the top of [`TextScan.lean`](Mtg/Engine/Card/Parser/TextScan.lean)!).
   - **`LowerSlice` pre-condition & post-conditions**:
     - Define `LowerSlice.Valid (sl : LowerSlice) : Prop := sl.low = OracleNorm.lowerAscii sl.orig`.
     - Tier-A post-conditions: `LowerSlice.of_valid`, `LowerSlice.ofClean_valid`, `LowerSlice.Valid.utf8ByteSize_eq : sl.Valid → sl.orig.utf8ByteSize = sl.low.utf8ByteSize`.
     - Parameterize `LowerSlice` slicing operations (`dropPrefixLow?`, `dropSuffixLow?`, `splitFirstLow?`, `splitLastLow?`, `splitTopLevelParenLow?`) by `(h : sl.Valid)` (or provide proof-carrying core helpers) and prove byte-index safety plus strict byte-length decrease on non-empty prefix/suffix/separator matches (which directly supports `termination_by` proofs in recursive parser modules, including [`StaticGrammar.lean`](Mtg/Engine/Card/Parser/StaticGrammar.lean)'s `parseNovelStaticFallback`!).
     - Prove bounds post-conditions on `trimAsciiLeft`, `trimAsciiRight`, `trimCleanRight`, and `extractTrimmed` in [`TextScan.lean`](Mtg/Engine/Card/Parser/TextScan.lean).
   - [`FrameSplit.lean`](Mtg/Engine/Card/Parser/FrameSplit.lean): `parseModifier_renderModifier : parseModifier (renderModifier n) = some n`, `readNatPrefix_shorter` (strictly consumes ≥ 1 char), `parseManaSymbol_shorter` (strictly shrinks remaining string).
   - [`DiscourseBind.lean`](Mtg/Engine/Card/Parser/DiscourseBind.lean): de-partialize `normalizeBoundVarsAux` (via total `AstTransform` / `Instruction` structural recursion), and prove `pushTargetSlot_result` (`(pushTargetSlot ctx slot).1 = ctx.slots.size ∧ (pushTargetSlot ctx slot).2.slots.size = ctx.slots.size + 1`), `allocVar_fresh` (`(allocVar ctx).1 = ⟨ctx.nextVarIdx⟩ ∧ (allocVar ctx).2.nextVarIdx = ctx.nextVarIdx + 1`), `allocLoopVar_fresh` (`(allocLoopVar ctx).1 = ⟨ctx.nextVarIdx⟩ ∧ (allocLoopVar ctx).2.nextVarIdx = ctx.nextVarIdx + 1`), and `flattenInstrSeq` semantic equivalence.
   - [`ParseOracle.lean`](Mtg/Engine/Card/ParseOracle.lean): `parseOracleCard_ok_modellingError_none : parseOracleCard text = .ok c → c.modellingError? = none` (proved by local `unfold parseOracleCard` over transparent [`Parser.parseOracleCardCompositional`](Mtg/Engine/Card/Parser/ParagraphClass.lean) while keeping `@[irreducible, noinline]`), `oracleRoundtripDiff_none_iff : oracleRoundtripDiff a b = none ↔ (a == b) = true`.
   - Eliminate residual `[i]!` / `set!` in [`Lexer.lean`](Mtg/Engine/Card/Parser/Lexer.lean), [`OracleNorm.lean`](Mtg/Engine/Card/OracleNorm.lean), [`PrintOracle/Instruction.lean`](Mtg/Engine/Card/PrintOracle/Instruction.lean), and the remaining `Card/Parser/*` grammar modules (including `ExprAtoms.lean`, `ExprNounValue.lean`, `InstructionClause.lean`, `InstructionIdioms.lean`, `InstructionPostModifiers.lean`, `KeywordGrammar.lean`, `StaticGrammar.lean`, and `AtomicInstr/*`) via explicit index bounds proofs.

---

### Phase 4 — Core Game State, `StateIndex`, Event Journal & Deterministic Replay (`Game/State/*`, `Game/Event/*`, `ProposalCheckpoint`, `TriggerMatch/{Tasks,Replay}`)

**Goal**: Formalize the foundational `StateIndex` and `Game` core invariants, add proof arguments to low-level state mutators, introduce proof-carrying `Game.playerOf` and `Game.object`, and prove single-event reducer preservation and replay contracts.

1. **Invariant predicates (Tier A in [`State/Index.lean`](Mtg/Engine/Game/State/Index.lean) and [`State/Core.lean`](Mtg/Engine/Game/State/Core.lean))**:
   - `Game.HasPlayer (g : Game) (p : PlayerId) : Prop := p.idx < g.players.size`
   - `Game.HasObject (g : Game) (id : ObjectId) : Prop := (g.findObject? id).isSome`
   - `Game.PlayerSeatsAligned (players : Array Player) : Prop := ∀ i (h : i < players.size), players[i].id.idx = i`
   - `Game.DistinctObjectIds (objs : Array GameObject) : Prop := ∀ i j (hi : i < objs.size) (hj : j < objs.size), objs[i].id = objs[j].id → i = j`
   - `StateIndex.ObjectsValid (ix : StateIndex) (objs : Array GameObject) : Prop`:
     - `ix.objCount = objs.size`
     - `∀ id, ix.findObjIdx? id = objs.findIdx? (·.id == id)` (under `DistinctObjectIds objs`)
     - For each non-owned zone (`battlefieldIds`, `stackIds`, `exileIds`, `commandIds`, `anteIds`, `outsideIds`): no duplicate IDs, and exact membership equivalence with `{ o.id | o ∈ objs ∧ o.zone.kind = zk }`.
     - *Concrete invariant subtlety discovered in audit*: [`StateIndex.recordReplace`](Mtg/Engine/Game/State/Index.lean) currently calls `(ix.removeZoneId oldObj.id oldObj.zone).addZoneId newObj.id newObj.zone`, which pushes `newObj.id` to the end of the zone array even when `idx < objs.size - 1`, whereas `rebuildObjects`, `recordInsert`, and `recordRemove` preserve `objs` order. During Phase 4, explicitly decide whether to tighten `recordReplace` to preserve `objs` order (if any consumer depends on `objects` order) or keep `ObjectsValid` as nodup exact membership and update the field docstrings in [`State/Index.lean`](Mtg/Engine/Game/State/Index.lean) accordingly so docs, code, and theorem match 100%.
   - `StateIndex.EventsValid (ix : StateIndex) (evs : Array GameEvent) : Prop`:
     - `ix.indexedEventsSize = evs.size`
     - **Effect-creation completeness (allowing harmless post-truncation stale entries)**: for every `eid` whose latest `.rules (.continuousEffect (.created eid _))` event in `evs` occurs at index `i < evs.size`, `ix.effectCreatedIdx? eid = some i` (explicitly matching [`StateIndex.truncateEvents`](Mtg/Engine/Game/State/Index.lean)'s design, where stale entries for rolled-back `eid`s are filtered by [`Game.effectTimestamp`](Mtg/Engine/Game/State/Queries.lean)'s `i < g.events.size` and payload `id == eid` check!).
     - **Monotonic turn ranges**: when `ix.turnsMonotonic = true`, `evs` event turns are non-decreasing with maximum `≤ ix.maxRecordedTurn`, and for every `t`, the half-open slice `ix.turnRanges[t]?` (or `(0, 0)` if out of range) contains every `i < evs.size` with `evs[i].turn = t`.
   - `StateIndex.Valid (ix : StateIndex) (objs : Array GameObject) (evs : Array GameEvent) : Prop := ix.ObjectsValid objs ∧ ix.EventsValid evs`
   - `Game.CoreInv (g : Game) : Prop`: bundles `PlayerSeatsAligned g.players`, `DistinctObjectIds g.objects`, `StateIndex.Valid g.stateIndex g.objects g.events`, monotonic ID allocator bounds (`∀ o ∈ g.objects, o.id.raw < g.nextObjectId`, `∀ (eid, _) ∈ g.activeEffects, eid.raw < g.nextEffectId`), owned-zone list / stack-entry referential integrity, and `TaskFrame.proposalScope` ↔ `g.proposalCheckpoints` pairing.

2. **Explicit pre-condition proof arguments on `State/Index.lean` & `State/Core.lean`**:
   - [`StateIndex.recordInsert`](Mtg/Engine/Game/State/Index.lean): takes `(hidx : idx = objs.size)` (or uses `objs` ghost parameter in theorem) and replaces `set!` / `eraseIdx!` inside `StateIndex` (`setSlot`, `eraseZoneId`, `recordRemove`, `rebuildObjects`, `recordEvent`, `truncateEvents`, `rebuildEvents`) with bounds-proven `Array.set` / `Array.eraseIdx` / `arr[i]'h`.
   - [`StateIndex.truncateEvents`](Mtg/Engine/Game/State/Index.lean): takes `(hle : newSize ≤ ix.indexedEventsSize)` directly encoding its docstring precondition (with a thin wrapper or clamping where callers pass arbitrary `newSize`). Note that when `ix.turnsMonotonic = false` and `0 < newSize < ix.indexedEventsSize`, `truncateEvents` intentionally invalidates the event cache (`indexedEventsSize := 0`) so readers fall back to full scan until the next `rebuildEvents`; therefore `truncateEvents_valid` holds under `ix.turnsMonotonic = true ∧ newSize ≤ ix.indexedEventsSize` (and callers such as [`restoreProposalCheckpoint`](Mtg/Engine/Game/Layers/ProposalCheckpoint.lean) either preserve monotonicity or rebuild on the non-monotonic path).
   - [`Game.setObjectAt`](Mtg/Engine/Game/State/Core.lean): takes `(hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone)` and uses `g.objects.set i o hi` (eliminating `set!` and making `StateIndex` preservation statically verified at every call site in [`PermanentReducers.lean`](Mtg/Engine/Game/State/PermanentReducers.lean), [`ZoneReducers.lean`](Mtg/Engine/Game/State/ZoneReducers.lean), [`PlayerReducers.lean`](Mtg/Engine/Game/State/PlayerReducers.lean), [`ApplyChange.lean`](Mtg/Engine/Game/Layers/ApplyChange.lean), [`ProposalCheckpoint.lean`](Mtg/Engine/Game/Layers/ProposalCheckpoint.lean), and [`Movement.lean`](Mtg/Engine/Game/Movement.lean)!).
   - Introduce `Game.playerOf (g : Game) (p : PlayerId) (h : g.HasPlayer p) : Player := g.players[p.idx]` and `Game.object (g : Game) (id : ObjectId) (h : g.HasObject id) : GameObject` (extracting the `some` via `(g.findObject? id).get h`) in [`State/Core.lean`](Mtg/Engine/Game/State/Core.lean).
   - [`Game.formatPlayerNames`](Mtg/Engine/Game/State/Core.lean): takes `(h : ∀ p ∈ pids, g.HasPlayer p)` and eliminates `names[0]!`/`names[1]!`/`names[n - 1]!` via match on `names.size` with equality hypotheses (`hsz : names.size = ...`).
   - [`Game.teamMembers`](Mtg/Engine/Game/State/Core.lean): eliminate `g.players[a.idx]!`, `g.players[b.idx]!`, `comp[idx]!` using dependent `if h : ...`.

3. **Post-condition theorems (Tier A composable + `Proofs/StateIndex.lean` & `Proofs/ReducersReplay.lean`)**:
   - **Unconditional & conditional `State/Core` lookup theorems**:
     - `findObjectIdx?_lt` and `findObjectIdx?_get_id` (hold **unconditionally** for every `g : Game`!).
     - `findObjectIdx?_eq_linear` (completeness under `StateIndex.ObjectsValid` + `DistinctObjectIds`).
     - `findObject?_some_iff_findObjectIdx?_some`, `putObject_hasObject : (g.putObject o).HasObject o.id`, `putObject_preserves_hasObject`, `removeObjectById_not_hasObject`, `zoneObjects_mem_iff` (under `StateIndex.ObjectsValid`), `turnEventRange_covers` (under `StateIndex.EventsValid`).
   - **`StateIndex` preservation across all mutators**:
     - `setSlot_get`, `recordInsert_valid`, `recordReplace_valid`, `recordRemove_valid`, `rebuildObjects_valid`, `recordEvent_valid`, `clearEventCaches_valid`, `truncateEvents_valid` (under `ix.turnsMonotonic = true ∧ newSize ≤ ix.indexedEventsSize`, plus `truncateEvents_invalidates_nonmonotonic` when `ix.turnsMonotonic = false ∧ 0 < newSize ∧ newSize < ix.indexedEventsSize`), `rebuildEvents_valid`.
     - Lifted to `Game`: `setObjectAt_preserves_indexValid`, `withObjects_indexValid`, `putObject_preserves_indexValid`, `removeObjectById_preserves_indexValid`, `replaceObjectMoved_preserves_indexValid`, `swapObjectById_preserves_indexValid`, `pushEvent_preserves_indexValid`.
   - **`State/Changes.lean` field-preservation theorems (Tier A)**:
     - `GameObject.applyChange_id : (o.applyChange c).id = o.id` and `GameObject.applyChange_zone : (o.applyChange c).zone = o.zone` (immediately discharging `Game.setObjectAt` in [`applyObjectOrStackChange`](Mtg/Engine/Game/Layers/ProposalCheckpoint.lean)!).
     - `Player.applyChange_id : (pl.applyChange c).id = pl.id`.
     - `Status.applyCounterDelta_canonical : (s.applyCounterDelta k d).counters.Canonical`.
   - **`Event/Tasks.lean` round-trip theorems**:
     - `ReplayableEngineChange.toEngineChange_toReplayable? : r.toEngineChange.toReplayable? = some r`.
     - `GameEvent.toCheckpointReplayEvent?_toGameEvent : e.toCheckpointReplayEvent? = some ce → ce.toGameEvent = e`.
   - **Single-event reducer & replay theorems**:
     - De-partialize [`Game.followMoved`](Mtg/Engine/Game/State/ZoneReducers.lean) using an explicit visited set / fuel bounded by `g.events.size` (avoiding any false acyclicity assumption on arbitrary `g.events`), and prove post-conditions for `followMovedToZone?`, `followMovedWithOrigin?`, and `followMilledPublic?` (returned object exists in `g` and satisfies `expectedZone` / `isPublicZone`).
     - Replace residual unchecked `g.players.set!` / `g.objects[i]!` writes inside [`State/PlayerReducers.lean`](Mtg/Engine/Game/State/PlayerReducers.lean) (including `.speedSet`) and [`State/PermanentReducers.lean`](Mtg/Engine/Game/State/PermanentReducers.lean) (including `.attachedToPlayer`, `.unattachedFromPlayer`, `.notedManaType`), and prove `StateIndex.Valid` preservation for every single-event reducer: `applyContinuousEffectEvent`, `applyPermanentEvent`, `applyDamageEvent`, `applyLifeEvent`, `applyPlayerEvent`, `applyTriggerQueueEvent`, `applyZoneEvent`, `applyStackObjectEvent`, `applyCombatEvent`, `applyDelayedTriggerEvent`, `applyTurnEvent`, `applyCastEvent`, `applyEngineChange`, `applyRulesEvent`, and `applyChange`.
     - [`ProposalCheckpoint.lean`](Mtg/Engine/Game/Layers/ProposalCheckpoint.lean): `remapTaskDepth_le : remapTaskDepth cur next stop ≤ next.size`, `restoreProposalCheckpoint_events_size : (g.restoreProposalCheckpoint ckpt).events.size = min ckpt.eventsSize g.events.size`, `restoreProposalCheckpoint_preserves_indexValid`, `playersDepartedSinceCheckpoint_nodup`.
     - [`TriggerMatch/Tasks.lean`](Mtg/Engine/Game/TriggerMatch/Tasks.lean): `pushStopDepth_monotone`, `pushStopDepth_le_tasks_size`, `withFreshTaskScope_restores_base`, `change_events_size`, and `mergeStepOutcomeOverride` field-preservation theorems (`succeeded` monotonicity, `excessDamage` max monotonicity, `<|>` option fallback).
     - [`TriggerMatch/Replay.lean`](Mtg/Engine/Game/TriggerMatch/Replay.lean): `replayEvent_events_size`, `replayEvents_events_eq : (replayEvents es init).events = init.events ++ es`, `replayEvents_preserves_indexValid`, and `replayEvent_matches_live_engine` / `replayEvent_matches_live_rules` connecting live event application to deterministic replay.

---

### Phase 5 — CR 613 Layers, History, `EvalExpr` & Replacement Loop (`Mtg/Engine/Game/Layers/*`)

**Goal**: De-partialize layer and expression evaluators, eliminate bounds panics in dependency-order and replacement-selection loops, and prove CR 613 / CR 614–616 contracts.

1. **De-partialize layer & expression evaluators**:
   - [`Layer13.lean`](Mtg/Engine/Game/Layers/Layer13.lean): make `modAnyLeaf` total via `Array.attach` / `sizeOf`.
   - [`EvalExprViews.lean`](Mtg/Engine/Game/Layers/EvalExprViews.lean): make `predMentionsPhasedOut`, `predHasHoistableRefs`, and `collectHoistableRefs` total via `Array.attach`.
   - [`Layer4.lean`](Mtg/Engine/Game/Layers/Layer4.lean) (`evalObjPredL4`, `evalCondL4`), [`Layer6Helpers.lean`](Mtg/Engine/Game/Layers/Layer6Helpers.lean) (`evalStaticPredMaybeTargetKw`), [`EvalExprCore.lean`](Mtg/Engine/Game/Layers/EvalExprCore.lean) (`evalPlayerPredWith`..`evalValueWith`), and [`EvalExpr.lean`](Mtg/Engine/Game/Layers/EvalExpr.lean) (`evalConditionWith`): convert structural `Expr` evaluators from `partial def` to total `def`s over the `Expr` AST.
   - [`Layer7.lean`](Mtg/Engine/Game/Layers/Layer7.lean): convert the mutual P/T block (`cdaBasePTAux`, `evalLayer7bAux`, `characteristicBasePTAux`, `staticContinuousPTBonusAux`, `snapshotPTAux`) from `partial def` to a total fueled recursion—reusing the structural `Nat` fuel-decrement pattern (`0` base case, `fuel' + 1` recursive step) from [`Layer5.lean`](Mtg/Engine/Game/Layers/Layer5.lean)'s `evalLayer5Aux` (where `colors` passes fuel `1`), with a Layer-7-specific initial bound `fuel := g.objects.size + 1` so recursive P/T queries cannot diverge even if called on synthetic objects outside `g.objects`, while keeping `visited` cycle short-circuiting intact.
2. **Explicit pre-conditions & bounds-proven layer/replacement indexing**:
   - **CR 613.8 dependency-order loops across `Mtg/Engine/Game/Layers/`**: replace every `applicable[0]!` / `rem[0]!` fallback after emptiness checks with bounds-proven `[0]'h` across [`Layer13.lean`](Mtg/Engine/Game/Layers/Layer13.lean) (`evalLayer1CopyChain`, `effectiveControllerWithApplied`, `evalLayer3`), [`Layer4.lean`](Mtg/Engine/Game/Layers/Layer4.lean) (`evalLayer4Full`), [`Layer5.lean`](Mtg/Engine/Game/Layers/Layer5.lean) (`evalLayer5Aux`), [`Layer6.lean`](Mtg/Engine/Game/Layers/Layer6.lean) (`evalLayer6Aux`, including `pending[0]!`), and [`Layer7.lean`](Mtg/Engine/Game/Layers/Layer7.lean) (`evalLayer7bAux`, plus `depEntries[0]!` and `rem[0]!` in `staticContinuousPTBonusAux`).
   - [`Game.nextLiving`](Mtg/Engine/Game/Layers/ReplacementLoop.lean): because `for k in [1 : n + 1]` with `n = g.players.size` is empty when `n = 0` (returning `p` immediately without reaching `%` or `stillInGame`), no caller pre-condition is needed; inside the loop body (`1 ≤ k < n + 1`, hence `0 < n`), `Nat.mod_lt (p.idx + k) (by omega)` discharges `q.idx < g.players.size` directly for `g.playerOf q hq`.
   - [`poolAllCommute`](Mtg/Engine/Game/Layers/ReplacementLoop.lean) & [`selectNextReplacementStep`](Mtg/Engine/Game/Layers/ReplacementLoop.lean): replace `pool[i]!`, `pool[j]!`, and `inTier[0]!` with proven bounds (`ReplacementTier.rank_le_five : t.rank ≤ 5` proves `minRank ≤ 5 < 100`, hence `inTier` is non-empty when `unapplied` is non-empty!).
   - [`Event/TurnQueries.lean`](Mtg/Engine/Game/Event/TurnQueries.lean), [`Event/CastQueries.lean`](Mtg/Engine/Game/Event/CastQueries.lean), [`State/Queries.lean`](Mtg/Engine/Game/State/Queries.lean), [`Layers/History.lean`](Mtg/Engine/Game/Layers/History.lean), [`Layers/EffectQueries.lean`](Mtg/Engine/Game/Layers/EffectQueries.lean), & [`Layers/CombatQueries.lean`](Mtg/Engine/Game/Layers/CombatQueries.lean): eliminate `events[i]!` / `g.events[i]!` via dependent range bounds.
3. **Post-condition theorems (`Mtg/Engine/Proofs/Layers.lean`)**:
   - **Timestamps ([`State/Queries.lean`](Mtg/Engine/Game/State/Queries.lean))**: `maxTs_comm`, `maxTs_assoc`, `maxTs_le_left`, `maxTs_le_right`, `maxTs_idem`.
   - **Layer 1 & 3 ([`Layer13.lean`](Mtg/Engine/Game/Layers/Layer13.lean))**: `copiableValues_faceDown` (CR 708.2: face-down on battlefield or stack evaluates to nameless 2/2 colorless creature), `unmaskedCopiableValues_lki` (LKI snapshot returns `o.printed`).
   - **Layer 4 & 6 ([`Layer4.lean`](Mtg/Engine/Game/Layers/Layer4.lean), [`Layer6.lean`](Mtg/Engine/Game/Layers/Layer6.lean))**: `evalLayer4Full` CR 305.7 `Layer4Result.strippedRulesTextByBasicLandSet` semantics; `evalLayer6Fast` agreement with `evalLayer6` on shared keyword/removal projections.
   - **LKI Snapshots ([`Snapshot.lean`](Mtg/Engine/Game/Layers/Snapshot.lean))**: `snapshot_id_eq : (g.snapshot o).id = some o.id`, `snapshot_owner_eq : (g.snapshot o).owner = o.owner`.
   - **CR 614–616 Replacement Loop ([`ReplacementLoop.lean`](Mtg/Engine/Game/Layers/ReplacementLoop.lean))**:
     - `ReplacementTier.rank_le_five : t.rank ≤ 5`.
     - `replacementPairCommutes_symm : replacementPairCommutes a b = replacementPairCommutes b a`.
     - `selectNextReplacementStep_chosen_mem` & `selectNextReplacementStep_chosen_not_applied` (CR 614.5: no replacement effect applies twice to the same event!).
     - `selectNextReplacementStep_chosen_min_tier` (CR 616.1a–e: chosen candidate achieves minimum `ReplacementTier.rank` among unapplied candidates!).
     - `selectNextReplacementStep_needChoice_nonempty` (`choices.size ≥ 1`, guaranteeing [`Pending.chooseReplacement`](Mtg/Engine/Game/Pending.lean) never presents an empty choice list!).
     - `runReplacementLoop_applied_subset` (`∀ id ∈ applied, id ∈ result.applied`) and step-count bound (`result.applied.size ≤ applied.size + maxSteps`).
     - `nextLiving_hasPlayer` (`g.HasPlayer p → g.HasPlayer (g.nextLiving p)`), `nextLiving_stillInGame` (`(∃ q, g.HasPlayer q ∧ g.stillInGame q) → g.HasPlayer (g.nextLiving p) ∧ g.stillInGame (g.nextLiving p)`), `apnapPlayers_nodup`, `apnapPlayers_valid` (`∀ p ∈ g.apnapPlayers, g.HasPlayer p ∧ g.stillInGame p`), `resolveAttackDestination_ok_livingOpponent`.

---

### Phase 6 — Mana Solver & Activation-Cost Search (`Game/ManaSolver/*`, `Game/ActivationCosts/*`)

**Goal**: Eliminate the dense `[i]!` / `set!` surface across `ManaSolver/Flow.lean` and its siblings via `ManaVec.Valid` and explicit graph-index bounds, de-partialize the solver search helpers, and prove solver soundness and binary-search invariants.

1. **Explicit pre-conditions in [`ManaSolver/Flow.lean`](Mtg/Engine/Game/ManaSolver/Flow.lean)**:
   - Define `ManaVec.Valid (v : ManaVec) : Prop := v.size = 6` (with helper lemma `manaTypeIdx_lt_six : manaTypeIdx t < 6`).
   - Parameterize core vector ops by proof arguments:
     - `manaVecTotal (v : ManaVec) (hv : v.Valid)`
     - `manaVecAdd (a b : ManaVec) (ha : a.Valid) (hb : b.Valid)`
     - `manaVecGe (a b : ManaVec) (ha : a.Valid) (hb : b.Valid)`
     - `manaVecSingleIdx? (v : ManaVec) (hv : v.Valid)`
     - `foldMultisetVecs` takes `(hvecs : 0 < vecs.size) (hvalid : ∀ v ∈ vecs, v.Valid)`—directly formalizing its existing docstring precondition `vecs.size ≥ 1` and eliminating every `vecs[vIdx]!`, `curVec[0..5]!`, `v[0..5]!`.
     - `solveSingleUnitFlow` takes `(hpool : basePoolVec.Valid) (hfixed : fixedNeed.Valid) (hhyb : ∀ (a, b, _) ∈ hybrids, a < 6 ∧ b < 6)` and maintains internal graph-index invariants (`e.to < numNodes`, `e.rev < edges.size`, `adj.size = numNodes`, `dist.size = numNodes`, `parentNode.size = numNodes`, `parentEdge.size = numNodes`) to replace all unchecked array indexing in the Bellman-Ford augmenting-path loop with bounds-proven accesses.
     - `solveFlowForParsedCost` takes `(hpool : basePoolVec.Valid) (hpc : pc.Valid)` (where `ParsedManaCost.Valid pc := pc.fixedNeed.Valid ∧ (∀ (a, b, _) ∈ pc.hybrids, a < 6 ∧ b < 6) ∧ (∀ (c, _) ∈ pc.twobrids, c < 6)`).
     - `canPayPrepared` takes `(hpool : poolVec.Valid) (hsrc : ∀ s ∈ sources, s.Valid) (hpc : pc.Valid)`.
2. **De-partialize solver & activation-cost search helpers**:
   - [`ManaSolver/Flow.lean`](Mtg/Engine/Game/ManaSolver/Flow.lean): convert `solveFlowForParsedCost` (`termination_by pc.twobrids.size - idx`), `foldMultisetVecs` (`termination_by vecs.size - vIdx`), and `canPayPrepared` (`termination_by branchGroups.size - gIdx`) to total `def`s.
   - [`ActivationCosts/Search.lean`](Mtg/Engine/Game/ActivationCosts/Search.lean): convert `searchDisjointPicks` to a total `def` (`termination_by picks.size - idx`, matching `searchCombinations` and `searchCrewSelections`, which already have `termination_by` in this file!).
   - [`ManaSolver/Plan.lean`](Mtg/Engine/Game/ManaSolver/Plan.lean), [`ManaSolver/Reachability.lean`](Mtg/Engine/Game/ManaSolver/Reachability.lean), and [`ManaSolver/Uniqueness.lean`](Mtg/Engine/Game/ManaSolver/Uniqueness.lean): de-partialize bounded subset/order search helpers with explicit `termination_by` measures and eliminate `singleViable[0]!` in `pickViableTapChoice` via `!singleViable.isEmpty`.
3. **Post-condition theorems (Tier A + `Mtg/Engine/Proofs/ManaSolver.lean`)**:
   - **Tier A**: `manaTypeIdx_lt_six`, `idxManaType_manaTypeIdx`, `manaVecZero_valid`, `manaVecAdd_valid`, `TapManaChoice.spendableVec_valid`, `ManaPool.spendableVec_valid`, `parseManaCost_valid`, `prepareManaSource_valid` (every `some ps` has non-empty `spendableChoices`, each `(v, tot, idx)` satisfies `v.Valid ∧ tot > 0 ∧ idx < ps.choices.size`, and `ps.singleChoiceIdx.size = 6`).
   - **Tier B**:
     - `manaVecTotal_add : manaVecTotal (manaVecAdd a b ha hb) _ = manaVecTotal a ha + manaVecTotal b hb`.
     - `manaVecSingleIdx?_some_iff`: `manaVecSingleIdx? v hv = some i → i < 6 ∧ v[i] = 1 ∧ manaVecTotal v hv = 1`.
     - `solveSingleUnitFlow_sound`: if `solveSingleUnitFlow ... = some (_, assigns)`, then `assigns.size = buckets.size`, each row has size `6`, every bucket's outgoing flow is `≤ b.cap` and nonzero only on enabled `b.mask` bits, and total supply covers `fixedNeed`, `hybrids`, and `genericNeed`.
     - `maxAffordableX_post`: if `x = g.maxAffordableX ...` and `x > 0`, then `canPayAt x = true`, and if `x < probeCap`, `canPayAt (x + 1) = false` (assuming monotone `costAt`).
     - `searchCombinations_size_and_subset`: every combination emitted by [`searchCombinations`](Mtg/Engine/Game/ActivationCosts/Search.lean) has size `k` and distinct elements drawn from `cands`.
     - `searchDisjointPicks_disjoint`: every assignment passed to `onComplete` has pairwise disjoint `tappedIds` / `removedIds` (per-pick disjointness invariant).
     - `ManaSpentInterest.merge` commutativity/idempotence on field membership.

---

### Phase 7 — Rules Engine Pipelines, Pending/Action Contracts & Trampoline Single-Step Invariants (`Mtg/Engine/Game/*`)

**Goal**: Migrate the rules-engine pipelines from unchecked `Game.player` / `Game.object!` onto proof-carrying `Game.playerOf` / `Game.object`, formalize key gameplay pre-conditions/post-conditions, and prove single-step invariant preservation across the trampoline and action boundary.

1. **Concrete rules-module pre-conditions & post-conditions**:
   - [`Allocation.lean`](Mtg/Engine/Game/Allocation.lean):
     - Prove `allocObject_hasObject : (g.allocObject ...).1.HasObject (g.allocObject ...).2.id` (discharging `g.object! id` inside `allocObject` via `change_materializeObject_hasObject`).
     - Make `applyEntersWith` take `(h : g.HasObject o.id)`; prove each logging/prepare helper (`enterWithLoyalty`, `enterWithPlusOnes`, `enterWithIndestructibleCounter`, `enterWithShield`, `enterWithXPlusOnes`, `ensurePreparedCopy`, `enterWithHope`) preserves `HasObject id`, eliminating all `g.object! id` calls in `Allocation.lean` (including [`afterPermanentEntersInBatch`](Mtg/Engine/Game/Allocation.lean), which already checks `match g.findObject? o.id with | some cur => ...`).
   - [`Start.lean`](Mtg/Engine/Game/Start.lean):
     - Prove `seatTeamSize_pos : 1 ≤ Start.seatTeamSize seats idx` and eliminate `seats[a]!`/`team[idx]!`/`cfg.seats[i]!`/`teamFirstSeats[...]!` via bounds proofs.
     - Prove `materializeSeat_players_size` and `materializeSeat_preserves_coreInv`.
     - Prove `startWithRng_ok_coreInv`: extending Phase 1's `Start.startWithRng_ok_rng_ne_zero` (`rng.state ≠ 0`), if `Start.startWithRng cfg = .ok (g, rng)`, then `g.CoreInv`, `g.players.size = cfg.seats.size`, `2 ≤ g.players.size`, and every seat's deck satisfied `DeckValid cfg.format seat.deck`.
   - [`StateBasedActions.lean`](Mtg/Engine/Game/StateBasedActions.lean):
     - Update `defaultLegendToKeep (g : Game) (ids : Array ObjectId) (h : 0 < ids.size) : ObjectId` using `ids[0]'h`, with post-condition `defaultLegendToKeep_mem : g.defaultLegendToKeep ids h ∈ ids`.
     - Prove `legendRuleGroups_size_ge_two : ∀ (_, _, ids) ∈ g.legendRuleGroups onlyIds, 2 ≤ ids.size` (discharging `defaultLegendToKeep` and `Pending.chooseLegend` non-emptiness!).
     - Prove `runSingleSbaPass` single-step `CoreInv` preservation.
   - [`Decisions.lean`](Mtg/Engine/Game/Decisions.lean):
     - Prove `uniqueObjectIds_iff_nodup` and `isPermutation_iff_perm` (connecting the boolean validators to `List.Nodup` and `List.Perm`).
     - Prove `checkLookedPiles_ok_iff` (`p = q ∧ List.Nodup (top ++ rest).toList ∧ List.Perm (top ++ rest).toList (g.scryLookedIds p count).toList`).
     - Make `logPutOnTop` take `(hp : g.HasPlayer p) (hids : ∀ id ∈ top, g.HasObject id)` (discharged directly by `checkLookedPiles_ok_iff` in `finishScry` / `finishSurveil`!).
     - Eliminate `mine[idx]!` in `stackTriggers` using the explicit `idx < mine.size` guard already present in the loop (bounds-proven indexing in `resolveOneRandom`'s `.chooseObject` arm already landed in Phase 1 / PR #799).
   - [`Combat.lean`](Mtg/Engine/Game/Combat.lean) & [`CombatAssignment.lean`](Mtg/Engine/Game/CombatAssignment.lean):
     - Prove `checkCombatAssignment_ok_iff` formalizing CR 510.1c–d (exact total damage conservation, non-negative shares, lethal damage assigned to every preceding blocker before subsequent blockers or trample overflow).
     - Prove `defaultCombatAssignment` satisfies `checkCombatAssignment` for every valid attacking/blocking creature.
   - [`SpellTargets.lean`](Mtg/Engine/Game/SpellTargets.lean) & [`Targeting.lean`](Mtg/Engine/Game/Targeting.lean):
     - De-partialize `shiftInstrTargetSlots` (via total `AstTransform` from Phase 3) and `targetDomainMentionsTarget` (via structural recursion on `TargetDomain`).
     - Prove `combineTriggerModes` target-slot shifting preserves slot indices within `combinedSpec.totalPositions`, and prove `targetsAllIllegalForSpec` reflects CR 608.2b / 115.1c (`targets` non-empty ∧ `spec` has targets ∧ every announced target illegal for its non-skipped slot).
   - [`Interpreter/Common.lean`](Mtg/Engine/Game/Interpreter/Common.lean) & `Interpreter/*`:
     - Make `summarizeStepOutcome` take `(hstart : startIdx ≤ g.events.size)` (or clamp cleanly) and eliminate `g.events[i]!`, proving post-conditions on its slice scan (`g.events[startIdx..]`, excluding `.stateBased`/`.turnBased` causes and lower `EffectId`s) and inline `override?` handling (`some {}` returns `{}`; non-empty `ov` merges with `out` preserving `succeeded` and taking `max` on count/damage fields).
     - Migrate `Interpreter/*` modules off `g.player` / `g.object!` onto `g.playerOf` / `g.object`.
   - [`ProposalReversal/Remap.lean`](Mtg/Engine/Game/ProposalReversal/Remap.lean):
     - Prove `resolveProposalRevId #[] oid = oid`, `resolveProposalEffId #[] eid = eid`, and identity-preservation lemmas (`remapProposalGameObj id o = o`, `remapProposalEffSpec id e = e`).
   - [`TriggerMatch/{Match,Patterns}.lean`](Mtg/Engine/Game/TriggerMatch/Match.lean), [`Expiry/Core.lean`](Mtg/Engine/Game/Expiry/Core.lean), [`Movement.lean`](Mtg/Engine/Game/Movement.lean), [`Entering.lean`](Mtg/Engine/Game/Entering.lean), [`Leaving/*`](Mtg/Engine/Game/Leaving.lean), [`Casting.lean`](Mtg/Engine/Game/Casting.lean), [`Casting/Completion.lean`](Mtg/Engine/Game/Casting/Completion.lean), [`CastSpell.lean`](Mtg/Engine/Game/CastSpell.lean), [`Turns.lean`](Mtg/Engine/Game/Turns.lean), [`Damage.lean`](Mtg/Engine/Game/Damage.lean), [`Tokens.lean`](Mtg/Engine/Game/Tokens.lean), [`Library.lean`](Mtg/Engine/Game/Library.lean), [`Mulligans.lean`](Mtg/Engine/Game/Mulligans.lean), [`Phasing.lean`](Mtg/Engine/Game/Phasing.lean), [`Attachments.lean`](Mtg/Engine/Game/Attachments.lean), [`Pumps.lean`](Mtg/Engine/Game/Pumps.lean), [`ResolutionChoices/*`](Mtg/Engine/Game/ResolutionChoices.lean), [`ProposalResume.lean`](Mtg/Engine/Game/ProposalResume.lean):
     - Systematically migrate `g.player` → `g.playerOf` and `g.object!` → `g.object` and replace remaining `[i]!` accesses (including `post.events[i]!`, `batch[eIdx]!`, and `OptionChoiceKind` candidate/winner indexing) with proven bounds.
     - For callback-parameterized modules (`MovementHooks`, `TrampolineDrain`), state assumption-guarantee post-condition theorems (*"given a hook preserving `CoreInv`, the parameterized transition preserves `CoreInv`"*).
2. **Trampoline & Public Action Boundary ([`Trampoline.lean`](Mtg/Engine/Game/Trampoline.lean), [`Actions.lean`](Mtg/Engine/Game/Actions.lean), `Proofs/RulesCore.lean`)**:
   - Factor the body of one trampoline iteration into a total single-step helper (`stepTaskFrameOnce` / `stepTrampolineOnce`) parameterized by a `step` callback or fueled recursion `runUntilIdleOrPromptFuel (g : Game) (stopDepth fuel : Nat)`.
   - Prove inductive single-step preservation (`CoreInv g → CoreInv (stepTrampolineOnce g)`) and stopping-condition post-condition for `runUntilIdleOrPromptFuel` (when `fuel` does not run out, the returned state satisfies `g'.over ∨ g'.pending ≠ .none ∨ g'.afterRandom ≠ .none ∨ g'.tasks.size ≤ stop ∨ g'.tasks.back?.any TaskFrame.isProposalScope`).
   - Prove [`Game.applyAction`](Mtg/Engine/Game/Actions.lean) / [`Game.apply`](Mtg/Engine/Game/Actions.lean) boundary post-conditions: `.ok g'` implies `!g.over`, `g.actor = some caller` (for `applyAction`), and `g'.CoreInv` (for total/fueled core transitions).

---

### Phase 8 — Heuristic Agent, Console Demo, Unsafe-Accessor Retirement & Living Docs (`Agent.lean`, `Mtg/Demo/*`, `Game.lean`, `docs/`)

**Goal**: Close out remaining contracts in `Agent` and `Demo`, retire unchecked `Game.object!` and `Game.player` from production code, and codify the invariant/proof architecture in living documentation.

1. **[`Mtg/Engine/Agent.lean`](Mtg/Engine/Agent.lean)**:
   - Migrate `Agent` off `g.player` onto `g.playerOf` and pass the non-emptiness proof to `defaultLegendToKeep` (using `Pending.chooseLegend` validity or explicit `if h : 0 < cands.size`). *(Threading `rng.state ≠ 0` into `resolvePendingRandom` already landed in Phase 1 / PR #799 via `Agent.playWithRng (g : Game) (fuel : Nat) (rng : Rng) (hrng : rng.state ≠ 0)` and `Agent.play (g : Game) (fuel : Nat := 400) (seed : UInt64 := 1)`.)*
   - Prove post-conditions (`Mtg/Engine/Proofs/DemoAgent.lean`):
     - `Agent.choose_some_pre`: `Agent.choose g actor = some a → !g.over ∧ g.actor = some actor`.
     - `Agent.playWithRng_over_eq`: `(g.resolvePendingRandom rng hrng).2.over = true → Agent.playWithRng g (n + 1) rng hrng = (g.resolvePendingRandom rng hrng).2` (and corollary `Agent.play_over_eq` for `Agent.play g (n + 1) seed` — no extra actions taken once a game is over, and fuel-0 logs the action-limit stop message).
2. **[`Mtg/Demo/DeckList.lean`](Mtg/Demo/DeckList.lean), [`Commands.lean`](Mtg/Demo/Commands.lean), [`Shortcuts.lean`](Mtg/Demo/Shortcuts.lean), [`Render.lean`](Mtg/Demo/Render.lean), [`Cli.lean`](Mtg/Demo/Cli.lean)**:
   - [`Render.lean`](Mtg/Demo/Render.lean): make `describeStackTarget` take `(hi : i < e.targets.size)` (replacing `e.targets[i]!`), eliminate `[i]!` in `objectLine` / `stackObjectLine` / `targetClause` / `header` (`OptionChoiceKind` candidate/option lists), and migrate `g.player` → `g.playerOf`.
   - [`DeckList.lean`](Mtg/Demo/DeckList.lean): prove `parseDeckCountPrefix_pos` (returned count `> 0` when `some (n, _)`), `parseDeckListWithSideboard_supported` (every returned card appears in `supportedCatalogCards`).
   - [`Shortcuts.lean`](Mtg/Demo/Shortcuts.lean): prove `applyPassUntilGoalSteps` post-conditions (for `.named` goals, `.ok res` with `!res.game.over ∧ !reachedPassUntilGoal res.game goal` implies `!res.commands.isEmpty`; every recorded command in `res.commands` came from `passUntilGoalCommand?` and succeeded under `applyPassUntilLine`).
   - [`Commands.lean`](Mtg/Demo/Commands.lean): eliminate remaining `[i]!` accesses in attack/block/assign parsing and prove basic parser post-conditions (`parseObjectIds`, `parseBlockAssignments` non-empty/paired structure).
3. **Retire unchecked production accessors & audit residual panics**:
   - Once zero production callers remain in `Mtg/Engine/` and `Mtg/Demo/` (outside test/fixture helpers), remove unchecked `Game.player` and panicking `Game.object!` from [`State/Core.lean`](Mtg/Engine/Game/State/Core.lean) (moving any test-only `object!` / `player!` shorthands strictly into [`Mtg/Engine/Tests/Common.lean`](Mtg/Engine/Tests/Common.lean) / [`Mtg/Engine/Fixture.lean`](Mtg/Engine/Fixture.lean) / [`Mtg/Engine/Game.lean`](Mtg/Engine/Game.lean) smoke helpers).
   - Audit every remaining `[i]!`, `set!`, `eraseIdx!`, and `panic!` outside `Mtg/Engine/Tests/`, `Mtg/Engine/Fixture.lean`, and `Mtg/Demo/Check*.lean` to confirm each is either eliminated or explicitly justified as an untrusted-input / test-harness panic boundary.
4. **Update living documentation** *(contract naming/placement/soundness rules in [`AGENTS.md`](AGENTS.md) and the `Mtg.Engine` table row + Gate 1 soundness guard in [`docs/architecture.md`](docs/architecture.md) already landed in Phase 0 / PR #796, and [`docs/card-and-ability-model.md`](docs/card-and-ability-model.md) already reflects Phase 1's `CardSubtype` contracts from PR #799)*:
   - Refresh [`AGENTS.md`](AGENTS.md) to reflect retired unchecked `Game.player` / `Game.object!` accessors and any finalized contract guidelines.
   - Update [`docs/architecture.md`](docs/architecture.md) to add an Engineering Invariant for explicit proof-carrying pre-conditions and kernel-checked post-condition theorems and list the landed `Mtg/Engine/Proofs/*.lean` suites.
   - Update [`docs/event-architecture.md`](docs/event-architecture.md) and [`docs/game-evaluation.md`](docs/game-evaluation.md) to link to the formal `StateIndex.Valid`, `Game.CoreInv`, replacement-loop, and mana-solver theorems.

---

## 4. Verification Plan (Per Phase & Final Gate)

Every phase PR must pass all of the following checks on both `ubuntu-latest` and `windows-latest`:

1. **Gate 1 — Zero-Warning, Zero-Panic, Zero-`sorry`/`axiom`/`admit`, Acyclic, Windows-Safe Build**:
   ```sh
   LEAN_ABORT_ON_PANIC=1 bash scripts/ci-lake-build.sh --wfail
   ```
   - Verifies zero `extern`/`export` attributes under `Mtg/`.
   - Runs [`scripts/check-lean-soundness.py`](scripts/check-lean-soundness.py) to reject bare `axiom` declarations, bare `admit` tactics, and soundness-weakening option overrides (`warningAsError false`, `warn.sorry false`, `debug.skipKernelTC true`, `debug.proofAsSorry true`, `debug.byAsSorry true`, `debug.terminalTacticsAsSorry true`) across `Mtg/` (`set_option`) and [`lakefile.toml`](lakefile.toml) (`leanOptions` table/array forms, `moreLeanArgs`, and `weakLeanArgs`, including `weak.` prefixes and `-D` short-flag clusters).
   - Verifies [`scripts/check-lake-dynlib-order.py`](scripts/check-lake-dynlib-order.py) passes (`0` `dynlib` → `plugin` violations; `Mtg.Engine.Proofs*` owned by non-precompiled `Mtg.Engine`).
   - Elaborates and kernel-checks every `theorem` in Tier A modules and `Mtg/Engine/Proofs/*`, plus every `#guard` test suite, with zero warnings (`--wfail`, catching any `sorry` or unused variable) and zero runtime panics (via [`scripts/ci-lake-build.sh`](scripts/ci-lake-build.sh)'s `LEAN_ABORT_ON_PANIC=1` and `PANIC at ` log scan).
2. **Gate 2 — Full-Catalog Structural Round-Trip**:
   ```sh
   lake exe oracle-roundtrip
   ```
   Confirms `model_fails 0 roundtrip_fails 0 fails 0` across all cards in `supportedCatalogCards` (especially important in Phase 3 when de-partializing AST traversals and `beqCardDef` and modifying `TextScan`/`LowerSlice`).
3. **Gate 3 — Demo Session Replay Checks**:
   ```sh
   for f in examples/*.txt; do lake exe mtg-demo -- --check --input "$f"; done
   ```
   Confirms zero behavioral regressions across all scripted gameplay replays.
4. **Build-Time & Compile-Time Regression Check**:
   - Monitor total CI job duration on both `ubuntu-latest` and `windows-latest` (staying comfortably within the 15-minute Windows timeout in [`.github/workflows/lean_action_ci.yml`](.github/workflows/lean_action_ci.yml)) after each de-partialization PR (especially Phase 3 `ExprTraverse`/`AstFold`/`AstTransform` and Phase 5 `EvalExprCore`) to confirm removing `partial` does not trigger Lean well-founded equation-compiler blowups or C codegen regressions.

---

## 5. Risks, Trade-Offs & Mitigations

- **Well-founded recursion elaboration blowup when removing `partial`**:
  - *Risk*: Converting large mutual blocks (`ExprTraverse`, `AstFold`, `AstTransform`, `EvalExprCore`) from `partial def` to well-founded recursion can trigger slow Lean `WellFounded` splitter / equation-lemma generation and inflate `.olean` build times.
  - *Mitigation*: Follow the repo's proven pattern in [`docs/architecture.md`](docs/architecture.md#lean-4-engineering-invariants) (explicit `mutual` structural recursion with `Array.attach`/`Option.attach` instead of monolithic well-founded splitters over wide enums), benchmark elaboration time per module before merging, and where a wide mutual dispatcher hits Lean equation-compiler limits, isolate a clean structural sub-block or use explicit `Nat` fuel (matching [`Layer5.lean`](Mtg/Engine/Game/Layers/Layer5.lean)'s `evalLayer5Aux`) instead of forcing fragile `decreasing_by` tactics.
- **Proof maintenance churn during ongoing engine feature work**:
  - *Risk*: Over-specifying internal helper details (e.g., pinning exact log strings or transient intermediate fields) creates brittle proofs that break on harmless refactors.
  - *Mitigation*: Anchor post-conditions to **durable rules and data invariants** (bounds safety, `StateIndex` equivalence, `CoreInv`, mana conservation, CR 614.5 / 616.1 replacement laws, CR 708.2 face-down masking, CR 510.1c–d combat assignment, UTF-8 byte-length preservation, permutation/nodup laws) rather than cosmetic formatting details.
- **Proof-argument call-site ergonomics**:
  - *Risk*: Threading five separate proof arguments through deeply nested gameplay helpers (`Decisions`, `Interpreter/*`, `ProposalResume`) can hurt readability.
  - *Mitigation*: Bundle closely related state invariants into cohesive records/conjunctions (`Game.CoreInv`, `ParsedManaCost.Valid`, `StateIndex.Valid`) with crisp projection lemmas (`h.hasPlayer`, `h.indexValid`, `h.distinctIds`) so callers pass a single proof argument (`hinv : g.CoreInv`) rather than long proof tuples.
- **Silent drift between `StateIndex` zone ordering and docstrings**:
  - *Risk*: [`StateIndex.recordReplace`](Mtg/Engine/Game/State/Index.lean) currently appends to non-owned zone arrays on `id`/`zone` change, whereas `rebuildObjects` preserves `objects` order.
  - *Mitigation*: Explicitly resolve this discrepancy in Phase 4 (either preserve `objects` order in `recordReplace` or specify nodup set-membership equivalence in `StateIndex.ObjectsValid` and update the docstring) before proving downstream `zoneObjects` theorems.
- **Performance regressions from refactoring `Id.run do` loops**:
  - *Risk*: Naively rewriting array-mutating loops into non-linear `List` pipelines could reintroduce quadratic allocations in hot paths (`StateIndex`, `ManaSolver/Flow`, `TextScan`).
  - *Mitigation*: Keep hot loops over `Array` with single-threaded FBIP ownership (`Array.foldl`, tail-recursive `Nat`-indexed `Array` accumulators with `Array.set` / `Array.push`), and verify runtime via `oracle-roundtrip`, `#guard` suites, and `examples/*.txt` replays.
