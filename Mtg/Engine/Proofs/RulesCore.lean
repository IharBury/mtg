import Mtg.Engine.Proofs.RulesCoreBase
import Mtg.Engine.Proofs.RulesCoreBatchSba
import Mtg.Engine.Proofs.RulesCoreTrampoline
import Mtg.Engine.Proofs.RulesCoreActions

/-!
# Rules Engine Core, SBA, Trampoline & Action Boundary Contracts (`Mtg.Engine.Proofs.RulesCore`)

Thin re-export umbrella over the parallel non-precompiled Phase 7 shards:
- `Mtg.Engine.Proofs.RulesCoreBase` — shared `Game.CoreInv` building blocks,
  `EngineChange` lemmas, and task-stack lemmas (depending only on
  `Mtg.Engine.GameReplay` + `Mtg.Engine.Proofs.StateIndex`).
- `Mtg.Engine.Proofs.RulesCoreBatchSba` — atomic batch, `closeBatch`,
  `flushPendingPfeCheck`, `withBatchCoreReturn`, `MovementHooks`/`TrampolineDrain`
  contracts, and `StateBasedActions` single-step invariants.
- `Mtg.Engine.Proofs.RulesCoreTrampoline` — continuation-frame popping and
  trampoline single-step & fueled multi-step invariants.
- `Mtg.Engine.Proofs.RulesCoreActions` — public `Actions.lean` boundary contracts.
-/
