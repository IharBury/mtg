# Event-Sourcing, Batch, Replacement, Turn, and SBA Architecture (`Mtg.Engine.Game`)

`Mtg.Engine.Game` records every state transition on an append-only event journal (`Game.events`) aligned with the *Magic: The Gathering* Comprehensive Rules **effective 6 November 2026** (`MagicCompRules 20261106.txt`, pinned in [`Rules.effectiveDate`](../Mtg/Engine/Rules.lean)). Every CR-level occurrence has a single writer, a mandatory CR cause, an optional simultaneous batch identifier, and deterministic replay (`Game.replayEvents g.events == g`).

See [`architecture.md`](./architecture.md) for the overall system map, [`card-and-ability-model.md`](./card-and-ability-model.md) for the `Mtg.Engine.Card` AST, [`oracle-parser.md`](./oracle-parser.md) for the compositional Oracle parser, and [`game-evaluation.md`](./game-evaluation.md) for expression evaluation, CR 613 layers, targeting, the resumable `Instruction` interpreter, and the `TaskFrame` trampoline.

---

## Single-Writer Event-Sourcing Principles

1. **Single writer per piece of game state**: Every authoritative field of `Status`, `GameObject`, `Player`, and `CoreGameState` has one event kind that mutates it inside [`Game.applyChange`](../Mtg/Engine/Game/Layers/ApplyChange.lean). A `RulesEvent` either performs its state transition in [`applyRulesEvent`](../Mtg/Engine/Game/Layers/ApplyChange.lean) or records a pure fact with no state of its own (for example `DamageEvent.dealt`, `CastEvent.spellCast`, or `TriggerQueueEvent.triggered`). Rules actions are never dual-recorded as a semantic marker plus a separate raw field mutator.
2. **Two kinds of change, one journal**: [`GameChange`](../Mtg/Engine/Game/Event/Tasks.lean) splits cleanly into:
   - [`RulesEvent`](../Mtg/Engine/Game/Event/Rules.lean) — CR-level occurrences (zone changes, permanent status/counters/attachments/designations, damage, life, player keyword/resource actions, turn structure, casting/activating/stack/trigger milestones, combat, continuous effects, and delayed triggers). Trigger matching ([`matchTriggers`](../Mtg/Engine/Game/TriggerMatch/Match.lean)) and turn-scoped history folds ([`GameEvent.foldTurnRange`](../Mtg/Engine/Game/Event/TurnQueries.lean)) read **only** `RulesEvent`.
   - [`EngineChange`](../Mtg/Engine/Game/Event/Tasks.lean) — internal engine control and bookkeeping state (pending prompts, in-progress proposals and CR 734.1 scopes, the unified `TaskFrame` stack, `ContinuationFrame` registers, waiting-trigger / linked-exile / `.playFromExile`-check queues, priority holder, pregame/mulligan bookkeeping, non-token object materialization, player/starting-seat registration, CR 607 linked-object mutations, SBA check markers, and log lines).

   Both variants pass through [`Game.applyChange`](../Mtg/Engine/Game/Layers/ApplyChange.lean) and are appended in order onto [`Game.events`](../Mtg/Engine/Game/State/Core.lean), so [`Game.replayEvents`](../Mtg/Engine/Game/TriggerMatch/Replay.lean) reconstructs the exact authoritative game state deterministically. While trigger matching and `foldTurnRange` queries read only `RulesEvent`, historical queries—including `EffectDuration` checks, LKI, timestamp, cast-bound, play-permission, shared-turn, and SBA-boundary lookups—also consult the `EngineChange` records that establish non-token object births, player/starting-seat setup, CR 607 linked-object bookkeeping, and SBA boundaries:
   - `EngineChange.materializeObject`: read as object birth/initial state by [`objectZoneAndPhasedOutAt?`](../Mtg/Engine/Game/State/Core.lean) and [`abilitySourceLiveAt`](../Mtg/Engine/Game/State/Core.lean) in [`State/Core.lean`](../Mtg/Engine/Game/State/Core.lean), [`objectCounterCountAt`](../Mtg/Engine/Game/Layers/History.lean) and [`objectTappedAt`](../Mtg/Engine/Game/Layers/History.lean) in [`Layers/History.lean`](../Mtg/Engine/Game/Layers/History.lean) (and reached indirectly by [`durationActiveAt`](../Mtg/Engine/Game/Layers/History.lean) via `objectZoneAndPhasedOutAt?`, `objectCounterCountAt`, `objectTappedAt`, and historical `.whileControlledBy` controller reconstruction), [`wasPreparedAtDeparture?`](../Mtg/Engine/Game/Layers/LkiHelpers.lean) in [`Layers/LkiHelpers.lean`](../Mtg/Engine/Game/Layers/LkiHelpers.lean), and [`objectEntryTimestamp`](../Mtg/Engine/Game/State/Queries.lean) in [`State/Queries.lean`](../Mtg/Engine/Game/State/Queries.lean). Separately, [`durationActiveContinuouslySince`](../Mtg/Engine/Game/Layers/History.lean) checks later `materializeObject` and control/loss/departure events on `.whileSourceOnBattlefield`, `.whileControlledBy`, `.whileTapped`, `.untilSourceLeaves`, `.whileSourceHasCounter`, `.whilePlayerHasCounter`, and `.whileInZone` (ending the duration if the zone, phased-out flag, controller, tapped flag, counter count, or living-player status fails); [`castEventBound`](../Mtg/Engine/Game/Event/TurnQueries.lean) in [`Event/TurnQueries.lean`](../Mtg/Engine/Game/Event/TurnQueries.lean) treats a materialized ability or battlefield permanent as a non-spell when no spell proposal is present; and `latestExileToStackAfter?` in [`Layers/PlayPermissions.lean`](../Mtg/Engine/Game/Layers/PlayPermissions.lean) aborts its backward search (returning `none`) upon hitting a non-stack `materializeObject`.
   - `EngineChange.object` ([`ObjectChange`](../Mtg/Engine/Game/Event/Specs.lean)): [`departedLinkedExiles`](../Mtg/Engine/Game/Layers/LkiHelpers.lean) copies initial `(leaveTriggerExile, linkedExile)` from `materializeObject` and folds `.leaveTriggerExile`, `.pushLeaveTriggerExile`, `.linkedExile`, and `.pushLinkedExile`, whereas [`departedLinkedObjects`](../Mtg/Engine/Game/Layers/LkiHelpers.lean) copies initial `linkedObjects` from `materializeObject` and folds `.linkedObjects` and `.pushLinkedObject`.
   - `EngineChange.addPlayer`: matched directly by `playerStillInGameAt` in [`Layers/EffectQueries.lean`](../Mtg/Engine/Game/Layers/EffectQueries.lean) and [`inferPreLogTurnIsExtra`](../Mtg/Engine/Game/State/Queries.lean) in [`State/Queries.lean`](../Mtg/Engine/Game/State/Queries.lean) (and reached indirectly by [`currentSharedTurnState`](../Mtg/Engine/Game/State/Queries.lean) and [`lastRegularTurnSeat`](../Mtg/Engine/Game/State/Queries.lean) when `inferPreLogTurnIsExtra` reconstructs a pre-log turn).
   - `EngineChange.startingPlayer`: matched directly by [`inferPreLogTurnIsExtra`](../Mtg/Engine/Game/State/Queries.lean), [`currentSharedTurnState`](../Mtg/Engine/Game/State/Queries.lean), [`lastRegularTurnSeat`](../Mtg/Engine/Game/State/Queries.lean), [`hasTurnBegunSince`](../Mtg/Engine/Game/State/Queries.lean), and [`hasTurnAfterBegunSince`](../Mtg/Engine/Game/State/Queries.lean) in [`State/Queries.lean`](../Mtg/Engine/Game/State/Queries.lean), and by [`skipsFirstDraw`](../Mtg/Engine/Game/Timing.lean) in [`Timing.lean`](../Mtg/Engine/Game/Timing.lean).
   - `EngineChange.sbaChecked`: read as the SBA-pass boundary by [`deathtouchDealtSinceLastSba`](../Mtg/Engine/Game/Layers/History.lean) in [`Layers/History.lean`](../Mtg/Engine/Game/Layers/History.lean).
3. **Mandatory envelope and CR cause**: Every `.rules` [`GameEvent`](../Mtg/Engine/Game/Event/Tasks.lean) carries its turn number, an explicit [`EventCause`](../Mtg/Engine/Game/Object.lean) (with no unclassified fallback), and an `Option BatchId` (`none` for unbatched/proposed events; real batches start at `BatchId ⟨0⟩`), whereas `.engine` changes are cause-free (`GameEvent.cause?` returns `none`).
4. **Event-allocated IDs and timestamps, advanced by reducers**: Callers creating objects, effects, or batches read `nextObjectId`, `nextEffectId`, `nextBatchId`, and `timestamp` without mutating them directly (or leave `after.id` / `object.id` / `copy.id` as `none` for [`applySingleRulesEventInBatch`](../Mtg/Engine/Game/TriggerMatch/Batch.lean) to stamp from `g.nextObjectId`). The reducers advance `nextObjectId`, `nextEffectId`, `nextBatchId`, and `timestamp` monotonically during both live execution and [`replayEvent`](../Mtg/Engine/Game/TriggerMatch/Replay.lean). Likewise, `PlayerEvent.shuffled` carries the resulting `newOrder`; resolving randomness (`Rng` or `--norandom`) stays outside the event.
5. **Snapshots pair CR 109.3 characteristics with CR 110.5 status**: [`EventObject`](../Mtg/Engine/Game/Object.lean) captures layer-evaluated characteristics (CR 109.3) alongside permanent status and designations (CR 110.5 / 903.3), produced in a single pass by [`Game.snapshot`](../Mtg/Engine/Game/Layers/Snapshot.lean) for CR 113.7a / 608.2h last-known-information (LKI) queries.
6. **Prompts and continuations stay out of rules history**: In-flight interactive choices live in [`Game.continuations`](../Mtg/Engine/Game/State/Core.lean) (`ContinuationFrame`) and [`Game.tasks`](../Mtg/Engine/Game/State/Core.lean) (`TaskFrame`). Rules events record the completed CR action (for example a single `PlayerEvent.scried` or `PlayerEvent.surveilled` once piles are ordered).

---

## The `GameEvent` Envelope and `EventCause` Taxonomy

```lean
-- Mtg/Engine/Zone.lean
structure PlayerId where idx : Nat
structure ObjectId where raw : Nat
structure EffectId where raw : Nat
structure BatchId  where raw : Nat

-- Mtg/Engine/Game/Event/Tasks.lean
inductive GameChange where
  | rules (e : RulesEvent)
  | engine (c : EngineChange)

inductive GameEvent where
  | rules (turn : Nat) (e : RulesEvent) (cause : EventCause) (batch : Option BatchId := none)
  | engine (turn : Nat) (c : EngineChange) (batch : Option BatchId := none)
```

Every `.rules` event classifies **why** it occurred through [`EventCause`](../Mtg/Engine/Game/Object.lean):

| `EventCause` Constructor | CR Basis | Supporting Enum / Payload |
| :--- | :--- | :--- |
| `.gameRule rule` | CR 103.5, 303.4h, 304.2, 307.2, 602.2b, 603.3, 608.3, 700.2b, 701.3d, 702.176, 716.3d, 734.1, 800.4a | [`GameRuleKind`](../Mtg/Engine/Game/Object.lean) (opening hand/mulligan, spell/ability resolution cleanup, unattach on host leave, player departure, step advance, spell/ability/trigger/static/continuous/leaving-zone rules, impending, no legal mode). |
| `.turnBased action` | CR 703.4 / 500.4–5 / 511.3 | [`TurnBasedAction`](../Mtg/Engine/Game/Object.lean) (`phaseInOut`, `dayNightCheck`, `untapAll`, `drawStepDraw`, `sagaLoreOnMain`, `chooseDefendingPlayer`, `declareAttackers`, `declareBlockers`, `assignCombatDamage`, `dealCombatDamage`, `removeFromCombatAtEndOfCombat`, `cleanupDiscard`, `cleanupClear`, `emptyManaPools`, `expireAtStepBegin`, `expireAtStepEnd`). |
| `.stateBased sba` | CR 704.5 / 704.6 | [`StateBasedAction`](../Mtg/Engine/Game/Object.lean) (life/deck/poison losses, token/copy cease-to-exist, 0 toughness, lethal/deathtouch damage, 0 loyalty, legend/world rules, illegal Aura/Equipment/creature attachments, +1/+1 & −1/−1 annihilation, counter limit, final-chapter Saga, plus algebraic slots for dungeon/space/battle/role SBAs). |
| `.specialAction kind player` | CR 116.2 | [`SpecialActionKind`](../Mtg/Engine/Game/Object.lean) (`playLand`, `turnFaceUp`, `suspend`, plus slots for `companionToHand`, `foretell`, `plot`, `unlockDoor`). |
| `.costPayment kind payer forObject` | CR 118 / 601.2h / 602.2b | [`CostKind`](../Mtg/Engine/Card/Primitives.lean) (`mana`, `tap`, `untap`, `life`, `sacrifice`, `discard`, `exile`, `removeCounters`, `loyalty`, `collectEvidence`, `behold`, `waterbend`, `convoke`, `ward`, `teamwork`, `returnToHand`, `putOnLibrary`, `putCounters`, `cycle`, `reveal`, etc.). Explicitly distinct from one-shot effects; `forObject` is `some spellOrAbilityId` for spell/ability costs and `none` for ward, unless-pays, or optional resolving costs without a proposed object. |
| `.oneShotEffect id source controller` | CR 610.1 | Carries `Option EffectId`, `Option ObjectId`, and `Option PlayerId`. Inside a batch, [`Game.resolveCauseInBatch`](../Mtg/Engine/Game/TriggerMatch/Tasks.lean) (called by [`applySingleRulesEventInBatch`](../Mtg/Engine/Game/TriggerMatch/Batch.lean), which advances `nextEffectId` when the event is pushed) mints and shares one `EffectId` across all `.oneShotEffect` events in that batch only when an event is actually recorded. |
| `.replaced replacement original` | CR 614 / 615 | Wraps `original` with the applied [`ReplacementId`](../Mtg/Engine/Game/Object.lean) (`ReplacementEffectKind` + optional `object`, `grantor`, `player`, `counterKind`, `effectId`). [`EventCause.unreplaced`](../Mtg/Engine/Game/Object.lean), [`EventCause.oneShotEffectId?`](../Mtg/Engine/Game/Object.lean), and [`EventCause.oneShotSourceId?`](../Mtg/Engine/Game/Object.lean) peel outer `.replaced` wrappers so CR 614.6 outcome queries match replaced one-shot effects. |

---

## Object Snapshots (`EventObject`) and LKI Reconstruction

[`EventObject`](../Mtg/Engine/Game/Object.lean) is the immutable snapshot embedded in rules events. Single-pass [`Game.snapshot`](../Mtg/Engine/Game/Layers/Snapshot.lean) populates it from full CR 613 Layers 1–7 evaluation:

- **Identity**: `id : Option ObjectId` (`some o.id` for real objects; `none` for proposed pre-allocation objects or source-less damage/triggers after stripping [`noSourceSentinelId`](../Mtg/Engine/Game/Object.lean)), `controller`, `defaultController`, `owner`.
- **CR 109.3 Characteristics**: `name`, `colors`, `manaValue` (0 when face down on battlefield/stack per CR 708.2a; substituting `chosenX` on stack per CR 107.3a / 202.3e), `supertypes`, `types`, `subtypes` (including Layer 4 changeling creature-subtype expansion per CR 613.3 / 702.73a), `power`, `toughness`, `loyalty`, `keywords`, `toxic`, `staticAbilities`, `triggeredAbilities`.
- **CR 110.5 / 903.3 Status, Combat & Designations**: `zone`, `tapped`, `attacking`, `blocked`, `attackingAlone` (counting all attacking creatures across controllers including 2HG teammates, CR 506.5), `blocking`, `blockingIds`, `phasedOut`, `faceDown`, `manifested`, `transformed`, `prepared`, `harnessed`, `goaded` / `goadedBy` / `goadedUntilNextTurnOf`, `ringBearer`, `attachedTo`, `counters : CounterBag`, `token`, `isCopy`, `isCommander`, `changeling`, and CR 614.12 as-enters choices (`chosenOdd`, `chosenCreatureType`, `chosenColor`, `chosenName`, `chosenCardType`, `chosenAnchor`, `chosenNumber`). (`castDuringMainPhase` stays `false` on `Game.snapshot` and is overlaid solely by [`putCastTriggersOnStack`](../Mtg/Engine/Game/Entering.lean) onto the `CastEvent.spellCast` `EventObject` when the spell is cast during a main phase of the caster's active team.)
- **Arrival Reconstruction & Layer-1 / Layer-6 LKI Fields**:
  - `summoningSick`, `attackingTarget`, `printed : Option CardDef`, `adventurerCard`, and `chosenX` allow [`applyZoneEvent`](../Mtg/Engine/Game/State/ZoneReducers.lean) to materialize the exact arrival `GameObject` without a follow-up engine mutator.
  - `copiable : Option CardDef` (`some (g.baseCard o)`) preserves Layer 1 copiable values (CR 707.2) for off-battlefield LKI readers without being written back onto `GameObject.printed`.
  - `retainsPrintedAbilities`, `prowessCount`, `ironFistTapGrants`, `wardCosts`, and `activatedAbilities` capture evaluated Layer 6 state (CR 613.1f).
- **LKI Materialization**: When an object has left its zone or phased out, [`lkiEventObjectAsGameObject`](../Mtg/Engine/Game/Layers/LkiHelpers.lean) / [`damageSourceObjectFromLki`](../Mtg/Engine/Game/Layers/LkiHelpers.lean) reconstructs a transient `GameObject` marked `isLkiSnapshot := true` with [`LkiLayer6`](../Mtg/Engine/Game/Object.lean) so Layer 1–7 and `EvalExpr` readers consume the frozen snapshot characteristics directly without re-applying post-departure continuous effects or counter deltas (CR 113.7a / 608.2h).

---

## `RulesEvent` Families and Single-Writer Semantics

All CR-level occurrences are partitioned across the [`RulesEvent`](../Mtg/Engine/Game/Event/Rules.lean) sub-unions and applied by the pure reducers in [`State/ZoneReducers.lean`](../Mtg/Engine/Game/State/ZoneReducers.lean), [`State/PermanentReducers.lean`](../Mtg/Engine/Game/State/PermanentReducers.lean), [`State/PlayerReducers.lean`](../Mtg/Engine/Game/State/PlayerReducers.lean), [`Layers/ApplyChange.lean`](../Mtg/Engine/Game/Layers/ApplyChange.lean), and [`Layers/ProposalCheckpoint.lean`](../Mtg/Engine/Game/Layers/ProposalCheckpoint.lean):

### 1. Zone Changes (`ZoneEvent`, CR 400.6–7 / 111 / 704.5d–e)

- **`moved (before after : EventObject) (fromZone toZone : Zone) (verb : ZoneVerb) (actor) (entersWith : CounterBag) (libraryPosition)`**: Atomic CR 400.7 zone transition. `before` carries the pre-move LKI snapshot and old `ObjectId`; `after` carries the new object in `toZone` with its new `ObjectId`, timestamp, and every CR 614.1c / 614.12 enters-with modification already applied.
  - **Enters-with counters have one writer**: Loyalty (CR 306.5b), Saga starting lore (CR 715.3a), and enters-with counter replacements are baked into `after` and `entersWith` on entry rather than written post-entry. [`GameEvent.countersPutInEvent`](../Mtg/Engine/Game/Event/TurnQueries.lean) / [`GameEvent.countersPut`](../Mtg/Engine/Game/Event/TurnQueries.lean) project standalone `PermanentEvent.counters`, `moved.entersWith`, and `created` counters uniformly per CR 122.6.
  - **Draws are single `moved` events**: A card draw is `ZoneEvent.moved` with `verb := .draw nth firstOfOwnDrawStep`, keeping one pre-move ID and one post-move ID in hand.
  - **CR 400.7 object-identity tracing**: Forward followers ([`Game.followMoved`](../Mtg/Engine/Game/State/ZoneReducers.lean), single-hop [`Game.followMovedToZone?`](../Mtg/Engine/Game/State/ZoneReducers.lean) / [`followMovedWithOrigin?`](../Mtg/Engine/Game/State/ZoneReducers.lean) per CR 400.7e, and CR 701.17c [`Game.followMilledPublic?`](../Mtg/Engine/Game/State/ZoneReducers.lean)) walk `moved.before.id → moved.after.id` forward over `Game.events`, whereas reverse ancestry resolvers ([`GameEvent.stackSpellIdOf`](../Mtg/Engine/Game/Event/CastQueries.lean) per CR 400.7d and [`GameEvent.rootCopiedSpellId`](../Mtg/Engine/Game/Event/CastQueries.lean) per CR 707.10) fold from the end of `Game.events`, mapping `moved.after.id → moved.before.id` (across `.stack → .battlefield` and subsequent battlefield departures) and `StackObjectEvent.copied`'s `copy.id → original` to recover the earlier stack or root spell ID—all directly over `Game.events` with no bounded ring buffers.
  - **Replaced zone moves never record the replaced verb**: Under CR 614.6, if a graveyard move is replaced by exile, only the exile move is recorded (with `cause := .replaced ...`).
- **`created (object : EventObject) (controller : PlayerId)`**: Used exclusively for CR 111.1 / 701.7 tokens, CR 707.12 non-stack card copies (created in the copied card's zone such as exile, graveyard, or library), and CR 723 exiled preparation copies (distinguishing creator `controller` from entering permanent controller `object.controller.getD controller`). Non-token materialization—pregame decks/sideboards, CR 114 command-zone emblems, CR 602.2a pre-materialized stack abilities, and test fixtures—uses [`EngineChange.materializeObject`](../Mtg/Engine/Game/Event/Tasks.lean) (`isInitial : Bool`) via [`Allocation.allocObject`](../Mtg/Engine/Game/Allocation.lean).
- **`ceasedToExist (object : EventObject)`**: CR 704.5d–e (tokens/copies ceasing to exist) and CR 800.4a (departed player's objects leaving the game); removes the object without placing it into any zone.

### 2. Permanents, Counters, Attachments, and Designations (`PermanentEvent`, CR 110.5 / 122 / 701 / 702.26)

- **`tapped` / `untapped`** (CR 701.26a–b): Single writer for `Status.tapped`. A stun-counter replacement (CR 122.1d) records `counters ... .stun (.removed 1)` and **no** `untapped` event (CR 614.6).
- **`phasedOut` / `phasedIn`** (CR 702.26b–c,g): [`applyPermanentEvent`](../Mtg/Engine/Game/State/PermanentReducers.lean) updates `Status.phasedOut` and `Status.phasedWith` (and clears `Status.phasedOutController` and `Status.phasedOutEventIdx` on `.phasedIn`), while [`Game.applyChange`](../Mtg/Engine/Game/Layers/ApplyChange.lean) deterministically stamps `phasedOutController` and `phasedOutEventIdx` on `.phasedOut` and phased-out arrivals/materializations across live execution and replay.
- **`transformed`** (CR 701.27a / 712.15), **`turnedFaceUp`** (CR 116.2b / 708.8), and **`turnedFaceDown`** (CR 708.2): Single writers for DFC face swapping (`printed` / `otherFace`, `Status.transformed`) and face-down / manifested status (`Status.faceDown`, `Status.manifested`).
- **`counters (target : CounterTarget) (kind : CounterKind) (delta : CounterDelta) (actor)`** (CR 122.1): Unifies permanent counters (`Status.counters : CounterBag` plus $O(1)$ `GameObject.counterEventIdx` timestamps for CR 613.7c) and player counters (`Player.counters`, storing `.poison` alongside all other player counter kinds, with CR 810.10b teammate spill on poison removal). CR 704.5q +1/+1 and −1/−1 annihilation emits paired `.removed` events with `cause := .stateBased .counterAnnihilation` via [`recordRemoveCountersMulti`](../Mtg/Engine/Game/Leaving/Permanent.lean).
- **`attached` / `unattached`** (CR 701.3a,d / 303.4 / 301.5 / 704.5n,p): Single writers for `GameObject.attachedTo`, advancing `timestamp` and updating $O(1)$ `GameObject.attachedEventIdx` (CR 613.7e).
- **`designation (object) (d : PermanentDesignation) (gained)`**: Single writer for `.ringBearer` (updating `Player.ringBearerId`, CR 701.54), `.goaded byPlayer untilNextTurn` (`Status.goadedBy` / `goadedUntilNextTurnOf`, CR 701.15b), `.prepared` (CR 723), and `.harnessed` (CR 701.64).
- **`exerted` / `exertCleared`** (CR 701.43a): Single writers for `Status.exertedUntilNextUntapOf`.
- **Layer 2 control changes are continuous effects**: Control changes are recorded via `ContinuousEffectEvent` (`LayerEffect.control`), not `PermanentEvent`; [`Game.applyChange`](../Mtg/Engine/Game/Layers/ApplyChange.lean) incrementally maintains CR 302.6 `Status.summoningSick` and `Status.controlChanged` whenever an event can alter Layer 2 control.

### 3. Damage and Life (`DamageEvent`, `LifeEvent`, CR 119 / 120 / 615)

One deal-damage action commits **one simultaneous batch** containing a [`DamageEvent.dealt`](../Mtg/Engine/Game/Event/Rules.lean) fact (`packets : Array DamagePacket`, where `DamagePacket.source : EventObject` carries keywords such as deathtouch, lifelink, and toxic without duplicating booleans on the packet) plus one single-writer sibling event per damage result:

| Damage Result | CR | Single-Writer Sibling Event |
| :--- | :--- | :--- |
| Life loss (player) | CR 120.3a | `LifeEvent.lost (fromDamage := true) (combat := ...)` |
| Loyalty loss (planeswalker) | CR 120.3c | `PermanentEvent.counters (.object pw) .loyalty (.removed n)` |
| Marked damage (creature) | CR 120.3e | `DamageEvent.marked objectId amount` |
| Lifelink | CR 120.3f / 702.15b | `LifeEvent.gained controller amount` |
| Toxic | CR 120.3g | `PermanentEvent.counters (.player p) .poison (.put n)` |
| *(Algebraic slots for non-goals)* | CR 120.3b,d,h | Infect/wither poison & −1/−1 counters; battle `.defense` counter removal (`DamageRecipient.battle`). |

- **`DamageEvent.dealt`** writes no state itself; **`DamageEvent.marked`** and **`DamageEvent.markedCleared`** (CR 514.2 / 703.4p) are the sole writers of `Status.damage`.
- **`DamageEvent.prevented`** (CR 615.1 / 615.6) records prevented damage (`> 0`).
- **CR 704.5h deathtouch SBA**: Derived via [`Game.deathtouchDealtSinceLastSba`](../Mtg/Engine/Game/Layers/History.lean) from `DamageEvent.dealt` packets committed since the last `EngineChange.sbaChecked` where `pkt.recipient` is `.permanent c`, `pkt.source.hasDeathtouch`, and `pkt.amount > 0` (CR 120.8). Combined with `toughness > 0`, creatures at toughness ≤ 0 are put into their owner's graveyard by CR 704.5f rather than destroyed by CR 704.5h.
- **`LifeEvent.gained` / `LifeEvent.lost`** ([`applyLifeEvent`](../Mtg/Engine/Game/State/PlayerReducers.lean)): Sole writers of `Player.life`, synchronizing Two-Headed Giant team life totals (CR 810.9) and honoring active `.lifeLocked` / `.lifeCantChange` player rules.

### 4. Mana, Keyword Actions, and Players (`PlayerEvent`, CR 104 / 106 / 701 / 726 / 800.4a)

- **Mana provenance (`manaAdded`, `manaSpent`, `manaEmptied`)**: [`ManaPool`](../Mtg/Engine/Mana.lean) stores individual [`ManaUnit`](../Mtg/Engine/Mana.lean) values (`mana`, `source`, `restriction`, `fromTreasure`, `riders`, `keepUntilEndOfTurn`) updated solely by these three events. `manaEmptied` preserves `keepUntilEndOfTurn` units across non-cleanup steps and supports `keptColorless` (converting unspent mana to colorless instead of emptying). `manaSpent` carries `forObject : Option ObjectId` (`none` for ward/unless-pays/optional resolving costs without a proposed object) so Treasure-mana and source-mana queries read unit provenance directly.
- **Completed keyword actions**: `scried` (CR 701.22) and `surveilled` (CR 701.25) record once after piles are ordered (carrying `lookedAt` and `asked`; surveilled graveyard cards also emit `ZoneEvent.moved`); `lookedAt`, `revealed` (CR 701.20), `searched` (CR 701.23), `shuffled` (CR 701.24, writing `newOrder` to `Player.library`), `proliferated` (CR 701.34, alongside each `PermanentEvent.counters` event), `ringTempted` (CR 701.54, updating `theRingAbilities` and `ringBearerId`), `beheld` (CR 701.4, backing [`Game.beheldQualities`](../Mtg/Engine/Game/Layers/History.lean)), `facedDilemma` (CR 700.17), and once-each-turn optional action markers (`sheHulkDealtDamage`, `optionalOnceActed`).
- **Player status & game lifecycle**: `drawFromEmptyAttempted` (CR 121.4 / 704.5b, backing [`Game.drewFromEmpty`](../Mtg/Engine/Game/Layers/History.lean)), `becameMonarch` (CR 726, sole writer of `Player.isMonarch`), `gainedDesignation` (`.citysBlessing` CR 702.131 / `.enduringStory`), `lost` (`LossReason`, CR 104.3 / 704.5a–c), `leftGame` (CR 800.4a, also clearing the departing player's `waitingTriggers` and `delayedTriggers`), and `gameEnded` (`GameResult`).

### 5. Turn Structure (`TurnEvent`, CR 500 / 302.6 / 805 / 810)

[`applyTurnEvent`](../Mtg/Engine/Game/Layers/ApplyChange.lean) handles `turnBegan`, `phaseBegan`, `stepBegan`, `stepEnded`, `phaseEnded`, `turnEnded`, `dayNightChanged` (CR 732.2 slot), `extraTurnAdded` (queuing [`QueuedExtraTurn`](../Mtg/Engine/Game/Event/Rules.lean) entries with 2HG shared-turn awareness), `extraPhaseAdded` (extra combat and paired post-combat main phases, CR 500.8), `extraStepAdded` (CR 500.9, including `.combatDamage .afterCurrent` for CR 510.4 / 702.7b first-strike combat damage steps, from which [`firstStrikeDamageDone`](../Mtg/Engine/Game/Layers/ReplacementLoop.lean) and [`pendingRegularCombatDamage`](../Mtg/Engine/Game/Layers/ReplacementLoop.lean) are derived), and `departedTurnSkipped` (CR 702.26m–n / 800.4j). Starting a new turn (or a 2HG shared turn's first seat) clears `Status.summoningSick` on battlefield permanents controlled by the active player/team (including phased-out and Layer-2-controlled permanents, CR 302.6 / 702.26d / 805.4a).

### 6. Casting, Trigger Queueing, and Stack Objects (`CastEvent`, `TriggerQueueEvent`, `StackObjectEvent`)

In-progress proposal state (`ProposedSpell`) and waiting triggers (`Game.waitingTriggers`) are engine state (`EngineChange`); only CR milestones enter `RulesEvent`:

- **`CastEvent`** (`proposed`, `announced`, `targeted`, `spellCast`, `abilityActivated`):
  - `announced` writes stack-object `chosenX`, impending `.time` counters, morph `faceDown`, and `StackEntry` `chosenMode`/`extraModes`; `targeted` writes `StackEntry` `targets`, `dividedDamage`, `skippedOptionalSlots`, and `targetsAnnounced := true`; `abilityActivated` (`ActivationKind.nonMana`) installs the stack ability `GameObject` and `StackEntry` if not already pre-materialized.
  - Cast metadata (`wasCast`, `castFromGraveyard`, `castFromHand`, `isPreparedSpell`, `wasKicked`, `giftPromisedTo?`, `teamworkPaid`, `sneakPaid`, `sneakAttackTarget?`, `treasureManaSpent`, `boastExiledOf`, `chosenXOf?`, `isUncastStackCopy`) is derived from `CastEvent`, `PlayerEvent.manaSpent`, and `ZoneEvent.moved` joined through [`GameEvent.stackSpellIdOf`](../Mtg/Engine/Game/Event/CastQueries.lean) (CR 400.7d) and [`GameEvent.rootCopiedSpellId`](../Mtg/Engine/Game/Event/CastQueries.lean) (CR 707.10) rather than duplicated on `GameObject`.
- **`TriggerQueueEvent`** (`triggered`, `putOnStack`, `modeChosen`):
  - `triggered` (recorded via [`recordTriggeredWithOrigin`](../Mtg/Engine/Game/TriggerMatch/Batch.lean)) backs "once each turn" gating ([`Game.loggedTriggeredThisTurn`](../Mtg/Engine/Game/Layers/History.lean) / [`GameEvent.abilityTriggeredThisTurn`](../Mtg/Engine/Game/Event/TurnQueries.lean)).
  - `putOnStack` carries [`StackTriggerSpec`](../Mtg/Engine/Game/Event/Rules.lean) so [`applyTriggerQueueEvent`](../Mtg/Engine/Game/State/PlayerReducers.lean) materializes the triggered or CR 603.12 reflexive stack `GameObject` and `StackEntry` directly (preserving `delayedTrigger`, `delayedStepEnv`, LKI P/T, and `triggerCause*` metadata).
  - `modeChosen` records CR 603.3c / 700.2 mode selections (`lifetime : Bool` distinguishing `unusedThisTurn` from `unusedEver`).
- **`StackObjectEvent`** (`copied`, `resolved`, `removedOnResolution`):
  - `copied` installs CR 707.10 uncast stack copies directly onto `.stack` (preserving face-down status, impending `.time` counters, modes, targets, divisions, skipped slots, and `chosenX`, distinct from CR 707.12 non-stack card copies and CR 723 exiled preparation copies created via `ZoneEvent.created`).
  - `resolved` carries `nth` (`nth > 0` for counted resolutions queried by [`Game.loggedResolutions`](../Mtg/Engine/Game/Layers/History.lean); `nth := 0` for uncounted CR 608.2n / 608.3 / Saga final-chapter resolutions).
  - `removedOnResolution` records spells/abilities removed on resolution due to failed CR 603.4 intervening `"if"` or all-illegal targets (CR 608.2a–b).

### 7. Combat (`CombatEvent`, CR 506–511)

- **`attackersDeclared`** (CR 508.1 / 703.4i) is strictly distinct from **`becameAttacking`** (CR 508.4 — permanents put onto the battlefield attacking or made attacking by an effect): only `attackersDeclared` matches *"whenever … attacks"* triggers (CR 508.3a) and `declaredAsAttackerThisTurn`.
- [`AttackTarget`](../Mtg/Engine/Game/Status.lean) (`.player`, `.planeswalker`, `.battle`) unifies attack targets across `Status.attackingTarget` (from which `Status.attacking` is derived), `CombatEvent`, and pre-entry CR 508.4 target choices ([`legalEnteringAttackTargets`](../Mtg/Engine/Game/Layers/ReplacementLoop.lean), [`promptEnteringAttackItems`](../Mtg/Engine/Game/ResolutionEffects.lean), [`commitEnteringAttackItems`](../Mtg/Engine/Game/ResolutionEffects.lean)).
- **`blockersDeclared`**, **`becameBlocked`**, **`remainedUnblocked`** (CR 509.1 / 509.1h), **`damageAssigned`** (CR 510.1 / 510.4), and **`removedFromCombat`** (CR 506.4 / 511.3) maintain combat status authoritatively. First-strike and regular combat damage steps (CR 510.4 / 702.7b) commit separate `damageAssigned` events and separate [`dealAssignedCombatDamage`](../Mtg/Engine/Game/Trampoline.lean) batches (`cause := .turnBased (.dealCombatDamage firstStrike)`).

### 8. Continuous Effects and Delayed Triggers (`ContinuousEffectEvent`, `DelayedTriggerEvent`, CR 611 / 603.7)

- **`ContinuousEffectEvent`** (`created`, `expired`) is the sole writer of `Game.activeEffects` ([`applyContinuousEffectEvent`](../Mtg/Engine/Game/State/PermanentReducers.lean)). There is no `effectUpdated` mutator: lifetimes are declarative [`EffectDuration`](../Mtg/Engine/Game/Event/Specs.lean) values evaluated against live state and `Game.events` via [`Game.durationActive`](../Mtg/Engine/Game/State/Core.lean) and [`Game.hasTurnBegunSince`](../Mtg/Engine/Game/State/Queries.lean) / [`hasTurnAfterBegunSince`](../Mtg/Engine/Game/State/Queries.lean). In particular, `.whileSourceOnBattlefield src` (CR 611.2b / 702.26f) requires `src` to be phased in on the battlefield, `.whileControlledBy src ctrl` additionally requires `ctrl` to remain in the game and control `src`, `.whilePlayerHasCounter p k` requires `p` to remain in the game (`!pl.lost && !pl.leftTheGame`) with at least one `k` counter, and `.untilSourceLeaves src` (CR 611.2a / 702.26d) remains active if `src` phases out. [`ContinuousEffectSpec`](../Mtg/Engine/Game/Event/Specs.lean) uses closed-data [`ObjectScope`](../Mtg/Engine/Game/Event/Specs.lean) and covers `.layered` ([`LayerEffect`](../Mtg/Engine/Game/Event/Specs.lean) across CR 613 Layers 1–7d), `.playerRule`, `.gameRule`, `.replacement`, `.prevention`, and `.permission`.
- **`DelayedTriggerEvent`** (`created`, `consumed`, `expired`) is the sole writer of `Game.delayedTriggers` ([`applyDelayedTriggerEvent`](../Mtg/Engine/Game/Layers/ProposalCheckpoint.lean)), supporting specialized kinds alongside general CR 603.7 [`DelayedTriggerKind.generic`](../Mtg/Engine/Game/Object.lean) with [`DelayedTriggerExpiry`](../Mtg/Engine/Game/Object.lean) (including `.whilePlayerHasCounter`, which remains active through the tracked player's `PlayerEvent.lost` look-back matching on `pre` before expiring) and [`DelayedTriggerKind.isOneShot`](../Mtg/Engine/Game/Object.lean).

---

## Simultaneous Batches, `closeBatch`, and Deterministic Replay

Simultaneous rules actions (CR 603.2c / 608.2f / 510.2 / 704.3) execute inside re-entrant batch scopes so nested helpers join the enclosing `BatchId` and triggers evaluate once over the full batch:

```mermaid
flowchart TD
    Open["withBatchReturn / withBatchCoreReturn"] -->|"Already inside batch"| Join["Join currentBatch (same BatchId)"]
    Open -->|"Outermost batch"| Snap["Capture OpenBatchSnapshot (startIdx?)"]
    Snap --> Body["Run batch body; stamp .rules events with batchId"]
    Body -->|"Finished synchronously"| Sync["finishOpenBatchSync -> closeBatch -> flushPendingPfeCheck"]
    Body -->|"Paused on chooseReplacement / chooseLegend"| Pause["EngineChange.pauseBatch (startIdx? only) + WorkStep.closeBatch"]
    Pause -->|"Resume via Trampoline"| Res["finishOpenBatch -> EngineChange.clearPausedBatch -> closeBatch -> flushPendingPfeCheck"]
    Sync & Res --> Linked["Movement.flushQueuedLinkedExile (CR 610.3 separate batch)"]
```

- **Batch entry points**:
  - [`withBatchCoreReturn`](../Mtg/Engine/Game/TriggerMatch/Batch.lean) / [`withBatchCore`](../Mtg/Engine/Game/TriggerMatch/Batch.lean) manage the core batch lifecycle without depending on `Movement.lean`.
  - [`withBatchReturn`](../Mtg/Engine/Game/Movement.lean) / [`withBatch`](../Mtg/Engine/Game/Movement.lean) / [`withBatchExcept`](../Mtg/Engine/Game/Movement.lean) / [`withBatchM`](../Mtg/Engine/Game/Movement.lean) wrap `withBatchCoreReturn` and call [`flushQueuedLinkedExile`](../Mtg/Engine/Game/Movement.lean) once the outermost batch closes so CR 610.3 *"until ~ leaves"* exiled cards return in a separate post-departure batch.
  - [`commitBatchWithCauses`](../Mtg/Engine/Game/TriggerMatch/Batch.lean) and [`commitBatch`](../Mtg/Engine/Game/TriggerMatch/Batch.lean) commit explicit arrays of `RulesEvent`s under one `BatchId` (`commitBatch` resolves `resolveOneShotCause` once so every event shares one `EffectId`).
  - Calling [`applyEvent`](../Mtg/Engine/Game/TriggerMatch/Batch.lean) / [`record`](../Mtg/Engine/Game/TriggerMatch/Batch.lean) on a `.rules` event outside any open batch automatically wraps it in a single-event batch and invokes `closeBatch`.
- **Synchronous vs. paused close**:
  - When an outermost batch completes without pausing, `finishOpenBatchSync` clears `currentBatch` and `openBatch` in memory (emitting no extra engine events), reconstructs `pre : GameSnapshot` from [`OpenBatchSnapshot`](../Mtg/Engine/Game/Event/InterpFrames.lean) and `events.extract 0 startIdx`, calls `closeBatch` if any `.rules` event was stamped with `batchId` (empty batches neither advance `nextBatchId` nor match triggers), and calls [`flushPendingPfeCheck`](../Mtg/Engine/Game/TriggerMatch/Batch.lean).
  - When a CR 616.1 replacement or CR 704.5j legend-rule prompt pauses the batch, [`pauseBatchWithSnapshot`](../Mtg/Engine/Game/TriggerMatch/Tasks.lean) journals `EngineChange.pauseBatch` storing only `startIdx?` (never embedding board arrays in `Game.events`) and chains `WorkStep.closeBatch batchId startIdx`; upon completion, [`finishOpenBatch`](../Mtg/Engine/Game/TriggerMatch/Batch.lean) journals `EngineChange.clearPausedBatch`, evaluates `closeBatch`, and flushes `pendingPfeCheck`, while [`finishOpenBatchAndLinkedExile`](../Mtg/Engine/Game/Movement.lean) wraps it to also flush `queuedLinkedExile`.
- **`closeBatch` sequence ([`TriggerMatch/Batch.lean`](../Mtg/Engine/Game/TriggerMatch/Batch.lean))**:
  1. Checks permanent-count player designations (`enduringStory` and CR 702.131b,d `citysBlessing`) and records `PlayerEvent.gainedDesignation` inside `batchId` so static abilities and trigger doublers see them immediately.
  2. Clears stale `Player.ringBearerId` via `PermanentEvent.designation _ .ringBearer false` when the bearer left the battlefield or changed controllers (preserving `ringBearerId` while the bearer is phased out per CR 701.54a / 702.26d).
  3. Runs [`matchTriggers`](../Mtg/Engine/Game/TriggerMatch/Match.lean) `(pre, post, batchEvents)` and filters out controllers who have lost or left the game (CR 800.4d).
  4. Removes fired one-shot `DelayedTrigger`s via `DelayedTriggerEvent.consumed` (CR 603.7b).
  5. Coalesces batched self-dealt-damage triggers already waiting in `Game.waitingTriggers`, records `TriggerQueueEvent.triggered` via [`recordTriggeredWithOrigin`](../Mtg/Engine/Game/TriggerMatch/Batch.lean) (stripping `noSourceSentinelId` to `id := none`), and enqueues the new `WaitingTrigger`s.
- **Deterministic replay ([`TriggerMatch/Replay.lean`](../Mtg/Engine/Game/TriggerMatch/Replay.lean))**: [`Game.replayEvents`](../Mtg/Engine/Game/TriggerMatch/Replay.lean) pre-scans for `EngineChange.pauseBatch` `startIdx?` indices, captures `OpenBatchSnapshot` at those indices in a single forward pass, and folds `replayEventCore` without re-minting IDs or re-triggering `closeBatch`, guaranteeing exact reconstruction (`Game.replayEvents g.events == g` modulo derived [`StateIndex`](../Mtg/Engine/Game/State/Index.lean) caches whose `BEq` ignores cache layout).

---

## Replacement and Prevention Pipeline (CR 614–616)

Before a replaceable event is committed, callers build a proposed `GameEvent` (consulted via [`GameEvent.ReplacementWatch`](../Mtg/Engine/Game/Event/TurnQueries.lean) / [`GameEvent.watches`](../Mtg/Engine/Game/Event/TurnQueries.lean)) and run the shared CR 616.1 loop combinators [`Game.runReplacementLoop`](../Mtg/Engine/Game/Layers/ReplacementLoop.lean) / [`Game.runReplacementLoopPure`](../Mtg/Engine/Game/Layers/ReplacementLoop.lean) backed by [`Game.selectNextReplacementStep`](../Mtg/Engine/Game/Layers/ReplacementLoop.lean):

1. **Once-per-chain filter (CR 614.5)**: Exclude any [`ReplacementCandidate`](../Mtg/Engine/Game/Event/Specs.lean) whose [`ReplacementId`](../Mtg/Engine/Game/Object.lean) is already in `applied`. If none remain, commit the modified event.
2. **Tier restriction (CR 616.1a–e & CR 303.4f–g)**: Restrict to the lowest [`ReplacementTier.rank`](../Mtg/Engine/Card/Primitives.lean):
   - `.self` (CR 616.1a / 614.15 self-replacement effects)
   - `.control` (CR 616.1b control-on-entry effects)
   - `.copy` (CR 616.1c enter-as-copy effects)
   - `.backFaceUp` (CR 616.1d enter back face up)
   - `.auraHost` (CR 303.4f–g non-cast Aura host selection)
   - `.other` (CR 616.1e all other replacement and prevention effects)
3. **APNAP affected-player selection (CR 101.4 / 616.1)**: Pick the first living affected player in `apnapPlayers` and filter the tier pool to candidates affecting that player.
4. **Preference consultation, commutativity, or pause**:
   - If an entry in `g.replacementOrder` (supplied via `Action.chooseReplacement`) matches a candidate in `pool` (including wildcard `counterKind := none` matches for counter replacements), select and consume it.
   - Otherwise, if a non-prompt candidate commutes with every other candidate in `pool` under [`replacementPairCommutes`](../Mtg/Engine/Game/Layers/ReplacementLoop.lean) (finite prevention shields and `shieldCounterPreventDamage` are non-commuting with other preventions and damage modifiers), or all candidates pairwise commute and no open-ended prompt is present, apply it automatically without pausing.
   - Otherwise return `.needChoice chooser choices remainingOrder`, pausing on `Pending.chooseReplacement` and chaining the resuming `WorkStep` onto `Game.tasks`.
5. **Re-evaluation and commit (CR 616.1f / 614.6)**: Mark the applied `ReplacementId` in `applied`, wrap the event cause with [`wrapReplacedCause`](../Mtg/Engine/Game/Layers/ReplacementLoop.lean) (`EventCause.replaced`), and re-collect only the effects that are *now* applicable. When the event finishes, [`consumeReplacementOrder`](../Mtg/Engine/Game/TriggerMatch/Tasks.lean) clears applied preferences from `g.replacementOrder`. The original replaced event never occurs and is never recorded.

---

## Trigger Look-Back Semantics (CR 603.10a–f)

[`matchTriggers`](../Mtg/Engine/Game/TriggerMatch/Match.lean) flattens each trigger's [`TriggerPattern`](../Mtg/Engine/Card/TriggerPattern.lean) via `flattenDisjuncts` and evaluates each disjunct against either `pre : GameSnapshot` or `post : Game` according to [`TriggerPattern.usesLookBack`](../Mtg/Engine/Card/TriggerPattern.lean):

- **Look-back pass (`pre`, CR 603.10a–f)**:
  - **CR 603.10a**: Leaves-the-battlefield (including dies and `ZoneEvent.ceasedToExist` from `.battlefield` when `!snap.phasedOut` per CR 603.6c / 702.26b / 800.4a), sacrificing a permanent, cards leaving a graveyard, and public-zone objects put into a hand or library.
  - **CR 603.10b**: Phasing out (`PermanentEvent.phasedOut`).
  - **CR 603.10c**: Becoming unattached (`PermanentEvent.unattached`).
  - **CR 603.10d**: Losing control of a permanent (detected once per batch across `pre.battlefield` → `post` into `controlLostList`).
  - **CR 603.10e**: A spell being countered (`ZoneEvent.moved` from `.stack` with `verb == .counter`).
  - **CR 603.10f**: A player losing the game (`PlayerEvent.lost`).
- **Current-state pass (`post`)**: Everything else, including enters-the-battlefield (CR 603.6a), tapping/untapping (CR 603.2e), damage dealt, casting spells, and **discard / cycling** (CR 701.9 / 702.29a,c–d — leaving a hidden zone is not in CR 603.10a, so triggers evaluate `post` and `moved.after` in the destination zone).

---

## Turn Structure, Turn-Based Actions (CR 703.4), and Simultaneous SBA Passes (CR 704.3)

### Turn State Machine and CR 703.4 Ordering ([`Turns.lean`](../Mtg/Engine/Game/Turns.lean))

[`TurnMachineState`](../Mtg/Engine/Game/Event/Tasks.lean) steps every turn, phase, and step transition through `TaskFrame.driver (.turnStep st)` so any replacement, legend-rule, or player-choice pause suspends uniformly:

1. **Step / phase exit (CR 500.5 / 703.4q)**: Empty mana pools ([`emptyManaPools`](../Mtg/Engine/Game/Leaving/Permanent.lean) → `PlayerEvent.manaEmptied` with `cause := .turnBased .emptyManaPools`), record `TurnEvent.stepEnded`, expire `untilEndOfStepOrPhase (.step _)` effects (`cause := .turnBased .expireAtStepEnd`), and when crossing a phase boundary record `TurnEvent.phaseEnded` and expire `untilEndOfStepOrPhase (.phase _)` / `untilEndOfCombat` effects (removing creatures/planeswalkers from combat at end of combat via [`clearCombat`](../Mtg/Engine/Game/Combat.lean) per CR 511.3).
2. **Step / phase entry (CR 500.4)**: Record `TurnEvent.phaseBegan` (if phase start) and `TurnEvent.stepBegan`, expiring `untilStepOrPhase` effects (`cause := .turnBased .expireAtStepBegin`).
3. **Turn-based actions (CR 703.4, committed with `cause := .turnBased ...`)**:
   - **Untap step**: Phase in phased-out permanents the active player controlled when they phased out (or their teammates' on a shared turn's first seat) via [`phaseInControlled`](../Mtg/Engine/Game/Phasing.lean) (CR 703.4a / 502.1; nothing in the turn machine phases permanents out—[`phaseOut`](../Mtg/Engine/Game/Phasing.lean) and [`phaseOutPermanents`](../Mtg/Engine/Game/Phasing.lean) are effect instructions, not this turn-based action) → untap permanents via [`untapStepPermanents`](../Mtg/Engine/Game/Turns.lean) (CR 703.4c / 502.3; stun-counter replacements and post-untap simultaneous `.whileTapped` expirations via [`Expiry.expireWhileTappedEffects`](../Mtg/Engine/Game/Expiry.lean) pause safely inside the `untapAll` batch, and resuming `untapStepPermanents #[]` still runs the CR 701.43a `exertCleared` loop) → no priority (CR 502.4), advancing straight to upkeep.
   - **Draw step**: Skipped entirely on the first turn of two-player and Two-Headed Giant games (CR 103.8a–b / 810.6 — no `stepBegan .draw`, no draw, no priority); otherwise turn-based draw (CR 703.4d / 504.1) before triggers and priority.
   - **Precombat main phase**: Saga lore counters added to active player's Sagas (CR 703.4f / 715.3c via [`addLoreAfterDrawStep`](../Mtg/Engine/Game/Triggers.lean)) before priority.
   - **Combat phase**: Declare attackers (CR 703.4i / 508.1; skips directly to end of combat if no creature attacked or entered attacking per CR 508.8) → declare blockers in APNAP team order (CR 703.4j / 509.1) → combat damage assignment (CR 703.4k / 510.1) & simultaneous combat damage (CR 703.4m / 510.2), inserting an extra combat damage step when first strike / double strike applies (CR 510.4 / 702.7b).
   - **Cleanup step**: Discard to maximum hand size (CR 703.4n / 514.1, [`discardToMaxHandSize`](../Mtg/Engine/Game/Turns.lean)) → clear marked damage and expire `"until end of turn"` / `"this turn"` effects simultaneously (CR 703.4p / 514.2, [`clearEOT`](../Mtg/Engine/Game/Turns.lean)) → run cleanup SBAs via `TaskFrame.sbaFixpoint { forCleanup := true }`. If any SBA performed an action or triggers are waiting, set `cleanupGivesPriority := true`, grant priority, and start another cleanup step afterward (CR 514.3a); otherwise end cleanup and begin the next living player's turn (expiring departed players' skipped-turn effects via `TurnEvent.departedTurnSkipped` per CR 800.4j–m).

### Simultaneous SBA Fixpoint ([`StateBasedActions.lean`](../Mtg/Engine/Game/StateBasedActions.lean))

CR 704.3 requires all applicable SBAs to be evaluated simultaneously, performed together, and then checked repeatedly until no SBA applies:

1. **Start-of-pass snapshot (`runSingleSbaPass`)**: Opens one `withBatchReturn none` batch, captures `preBf := g.battlefield`, and evaluates all start-of-pass permanent SBA candidate sets *before* mutating the board:
   - Dying creatures: 0 or less toughness (CR 704.5f), lethal damage (CR 704.5g), deathtouch damage since `sbaChecked` (CR 704.5h)
   - Zero-loyalty planeswalkers (CR 704.5i, unless `planeswalkersSurviveZeroLoyalty`)
   - Legend-rule groups (CR 704.5j via `legendRuleGroups` in APNAP order)
   - Tokens outside `.battlefield` (CR 704.5d) and non-token copies outside `.stack`/`.battlefield` (CR 704.5e)
   - Final-chapter Sagas with no chapter ability on the stack (CR 704.5s / 715.4)
   - Illegal Auras (CR 704.5m), illegal Equipment attachments incl. protection (CR 704.5n), and illegal creature/battle/non-Aura/non-Equipment attachments (CR 704.5p)
2. **Player losses (CR 704.5a–c / 704.6a–b / 810.8a,c,d / 810.11)**: Checks zero-or-less life, `drewFromEmpty`, and poison threshold (10 solo, `10 + 5 * (team.size - 1)` in 2HG/team play), recording `PlayerEvent.lost` with the appropriate `.stateBased` cause and checking `decideGameIfFinished`.
3. **Pause-safe staged sweep (`finishSbaSweep` / [`SbaSweepStage`](../Mtg/Engine/Game/Event/InterpFrames.lean))**: Executes `.counterAnnihilation` (CR 704.5q), `.dyingCreatures` (followed by `EngineChange.sbaChecked`), `.planeswalkersAndLegend` (pausing on `Pending.chooseLegend` inside the still-open SBA batch), `.tokensOutside`, `.copiesOutside`, `.finalChapterSagas`, and `.illegalAttachments` in order. Any `Pending.chooseReplacement` or `Pending.chooseLegend` pause chains `WorkStep.finishSbaSweep` carrying the remaining start-of-pass candidate arrays so newly stranded permanents wait for the next CR 704.3 pass.
4. **Player departure and fixpoint loop (`runSbaFixpointCoreWith` / `stepSbaFixpointWith`)**: After each pass, `leavePlayersWhoLostCoreWith` executes CR 800.4a departures for newly lost players and repeats until neither SBAs nor departures occur (or the game ends / pauses, chaining `TaskFrame.sbaFixpoint`).

---

## CR 734.1 Illegal-Proposal Checkpoints and Reversal

Casting a spell (CR 601.2), activating an ability (CR 602.2 / 605.3), or turning a face-down permanent face up (CR 116.2b / 702.37e) runs inside a delimited CR 734.1 proposal boundary:

- **Checkpoint & scope pairing**: `EngineChange.pushProposalScope caster onComplete` captures a [`ProposalCheckpoint`](../Mtg/Engine/Game/State/Core.lean) (`eventsSize` + full [`CoreGameState`](../Mtg/Engine/Game/State/Core.lean)) on `Game.proposalCheckpoints` paired with a [`TaskFrame.proposalScope`](../Mtg/Engine/Game/Event/Tasks.lean) boundary on `Game.tasks` (keeping `CoreGameState` out of `Game.events`).
- **Action bracketing**: [`withProposalAction`](../Mtg/Engine/Game/TriggerMatch/Batch.lean) / [`withProposalActionM`](../Mtg/Engine/Game/TriggerMatch/Batch.lean) wrap discrete mana abilities and cost actions inside `EngineChange.beginProposalAction` / `endProposalAction` so reversal retains or reverses each action as a unit.
- **Rewind & kept-stream replay ([`ProposalReversal/*`](../Mtg/Engine/Game/ProposalReversal.lean), [`Layers/ProposalCheckpoint.lean`](../Mtg/Engine/Game/Layers/ProposalCheckpoint.lean))**:
  - When a proposal becomes illegal or unpayable, [`restoreProposalCheckpoint`](../Mtg/Engine/Game/Layers/ProposalCheckpoint.lean) restores `ckpt.state`, truncates `Game.events` to `ckpt.eventsSize`, unwinds `Game.tasks` to the scope boundary, and remaps enclosing `Game.taskStopDepths`.
  - Non-scaffolding events that legally remain under CR 734.1–734.2 (such as certain mana abilities or player departures during the proposal) are projected into acyclic [`CheckpointReplayEvent`](../Mtg/Engine/Game/Event/Tasks.lean) / [`ReplayableEngineChange`](../Mtg/Engine/Game/Event/Tasks.lean) streams (`GameEvent.toCheckpointReplayEvent?`), remapped for `ObjectId` / `EffectId` alignment in [`ProposalReversal/Remap.lean`](../Mtg/Engine/Game/ProposalReversal/Remap.lean), replayed via [`ProposalReversal/Replay.lean`](../Mtg/Engine/Game/ProposalReversal/Replay.lean) (resumable across pauses via `WorkStep.continueCheckpointReplay` / [`CheckpointReplayState`](../Mtg/Engine/Game/Event/Tasks.lean)), and reconciled for post-replay departures and CR 800.4c control cleanup in [`ProposalReversal/ControlCleanup.lean`](../Mtg/Engine/Game/ProposalReversal/ControlCleanup.lean).

---

## Authoritative State Ownership Map

Each runtime struct separates authoritative stored state (mutated by a single event writer) from log-derived queries (`Game.events`), layer-evaluated characteristics (`Game.activeEffects`), derived caches, and engine control state:

| Structure | Stored Authoritative State (Single Writer) | Derived from `Game.events` / `Game.activeEffects` (Never Mirrored as Flags) |
| :--- | :--- | :--- |
| [`Status`](../Mtg/Engine/Game/Status.lean) | `tapped`, `damage`, `summoningSick`, `controlChanged`, `attackingTarget` (deriving `attacking`), `blocking`, `blocked`, `counters : CounterBag`, `prepared`, `phasedOut`, `phasedWith`, `phasedOutController`, `phasedOutEventIdx`, `harnessed`, `transformed`, `faceDown`, `manifested`, `exertedUntilNextUntapOf`, `goadedBy` / `goadedUntilNextTurnOf` (deriving `goaded`), and CR 614.12 `chosen*` fields. | Layer 1–7 characteristics/P/T/abilities/keywords (`Game.activeEffects`), deathtouch SBA (`deathtouchDealtSinceLastSba`), per-turn activation/trigger/attack/damage/counter/mode/mana-spent history (`CastEvent`, `TriggerQueueEvent`, `CombatEvent`, `DamageEvent`, `PermanentEvent`, `PlayerEvent`). |
| [`GameObject`](../Mtg/Engine/Game/Object.lean) | `id`, `printed`, `owner`, `controller`, `defaultController`, `zone`, `status`, `timestamp`, `attachedTo`, `adventurerCard`, `isCopy`, `isCommander`, stack metadata (`abilityEffect`, `triggeredAbility`, `isReflexive`, `sourceId`, `triggerCause*`, `chosenX` on `.stack`), CR 607/610.3 linked arrays (`linkedExile`, `returnToZone`, `leaveTriggerExile`, `linkedObjects`, `exiledBy`), `exilePlayPermissions`, transient LKI markers (`isLkiSnapshot`, `lkiLayer6`), and $O(1)$ CR 613.7 timestamp caches (`entryEventIdx`, `attachedEventIdx`, `counterEventIdx`). | Cast metadata (`wasCast`, `castFromGraveyard`, `castFromHand`, `isPreparedSpell`, `wasKicked`, `giftPromisedTo?`, `teamworkPaid`, `sneakPaid`, `treasureManaSpent`, `boastExiledOf`, off-stack `chosenX`) via `CastEvent` + CR 400.7d `stackSpellIdOf` / `rootCopiedSpellId`; LKI snapshots via `moved.before`; copy/control/flashback/exile-replacement/uncounterable continuous effects via `Game.activeEffects`. |
| [`Player`](../Mtg/Engine/Game/Player.lean) | Seat/setup metadata (`id`, `name`, `startingHandSize`, `sideboard`, `hasCommander`, `commanderColorIdentity`, `commanderCreatureTypes`, `teammate`), `life`, base `maxHandSize`, `manaPool : ManaPool`, `counters` (including `.poison`, deriving `Player.poison`), `lost`, `leftTheGame`, `mulligansTaken`, `keptOpeningHand`, `library`, `hand`, `graveyard`, `isMonarch`, `citysBlessing`, `enduringStory`, `theRingAbilities`, `ringBearerId`. | Player rules (`additionalLandsThisTurn`, `protectionFromEverything`, `lifeLocked`, `lifeCantChange`, `cantCastSpellsThisTurn`, cost reductions, `legendRuleOffThisTurn`, `playerControl`, etc.) via `Game.activeEffects`; `beheldQualities` (`PlayerEvent.beheld`) and `drewFromEmpty` (`PlayerEvent.drawFromEmptyAttempted`); delayed triggers (`Game.delayedTriggers`). |
| [`CoreGameState`](../Mtg/Engine/Game/State/Core.lean) / [`Game`](../Mtg/Engine/Game/State/Core.lean) | **Rules state**: `players`, `objects`, `stack`, `activePlayer`, `step`, `turnNumber`, `startingPlayer`, `isFirstTurn`, `nextObjectId`, `nextEffectId`, `nextBatchId`, `activeEffects`, `timestamp`, `result`, `format`, `brawl`, `isNight`, `delayedTriggers`, `extraTurns`, extra combat/main queues (`additionalCombatPhases`, `scheduledPostMainCombats`, `pendingAfterCurrentMainCombats`, `pendingExtraMainAfterCombat`), turn phase-tracking flags (`firstPostcombatMainEnded`, `regularCombatPending`, `extraCombatUntapAttacked`), `assignedCombatDamage`, and append-only `events`. **Derived caches**: `stateIndex` (`StateIndex`). **Engine control state** (`EngineChange`): `priority`, `pending`, `currentBatch`, `openBatch`, `pregameRandom`, `proposedSpell`, `continuations`, `tasks`, `proposalCheckpoints`, `consecutivePasses`, `cleanupGivesPriority`, `awaitingOpeningBegin`, `pendingBlockerAssignments`, mulligan/blocker/waiting-trigger/linked-exile/pfe-check queues, `replacementOrder`, `castingFromTop`, `log`, and transient runtime registers (`openBatchSuppressInteractive`, `taskInsertBase`, `taskStopDepths`). | First-strike combat-step state (`firstStrikeDamageDone`, `pendingRegularCombatDamage`), `suppressInteractiveReplay` (derived from `Game.tasks`), LKI object chains (`followMoved*`, `lastKnownBefore?`, `lastKnownTargetsOf?`), and effect/turn timestamps (`effectCreatedInfo?`, `hasTurnBegunSince`, `turnEventRange`). |
| [`ContinuationFrame`](../Mtg/Engine/Game/Event/Tasks.lean) | Scoped mid-resolution state pushed on `Game.continuations` for nested resolutions (reflexive triggers, cast-during-resolution): `resolvingContext`, `stashedCause`, `resolvingSpell`, `resolvingAbility`, `resolvingModes`, `resolvingDivision`, `resolvingSkippedSlots`, `afterRandom`, `resolutionFinish`, `pendingResolvedEvent`, lexical `stepEnv`, and multi-step resolution registers (`pendingMayCastFromExile`/`pendingMayCastSpec`, `pendingFreeCopies`, `postCastCleanup`, `discardBatch`, `stagedAttackTokenBatches`, etc.). | Not rules history; cleared automatically when its frame pops, while post-replacement `stepEnv` summaries are computed directly from `Game.events` slices filtered by `EventCause.oneShotEffectId?`. |
