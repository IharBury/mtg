# Comprehensive Rules Support — Section 5: Turn Structure (CR 500–514)

Rule-by-rule support audit for **Section 5: Turn Structure** of the *Magic: The Gathering* Comprehensive Rules **effective 6 November 2026** (pinned in [`Rules.effectiveDate`](../../Mtg/Engine/Rules.lean)).

See [`comprehensive-rules.md`](../comprehensive-rules.md) for the support-status legend and section index.

---

## 500. General

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **500.1–500.3, 500.6, 500.12** | Five phases, twelve steps, priority/non-priority progression, step-begin triggers, no events between steps | **Supported** | `Phase` (`.beginning`, `.precombatMain`, `.combat`, `.postcombatMain`, `.ending`) and `Step` (`untap` through `cleanup`) advance through `TurnMachineState` and `stepTurnMachineWith` with step-begin triggers and atomic transitions. | [`Phase`](../../Mtg/Engine/Turn.lean), [`Step`](../../Mtg/Engine/Turn.lean), [`TurnMachineState`](../../Mtg/Engine/Game/Event/Tasks.lean), [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean), [`Game.pass`](../../Mtg/Engine/Game/PriorityActions.lean) |
| **500.4–500.5** (500.5a–b) | Step/phase begin/end effect expiry & unspent mana emptying | **Supported** | `expireAtStepBegin` / `expireAtPhaseBegin` / `expireAtStepEnd` / `expireAtPhaseEnd` expire durations; `emptyManaPools` empties pools on step/phase exit respecting `keepUntilEndOfTurn`, `keepUntilEndOfCombat`, and `unspentManaBecomesColorless`. | [`Turns.lean`](../../Mtg/Engine/Game/Turns.lean), [`Game.emptyManaPools`](../../Mtg/Engine/Game/Leaving/Permanent.lean) |
| **500.7** | Extra turns | **Supported** | LIFO `CoreGameState.extraTurns` (`QueuedExtraTurn`), 2HG shared extra turns, departed-player skipping (CR 800.4k/m), and optional turn-scoped rules. | [`TurnEvent.extraTurnAdded`](../../Mtg/Engine/Game/Event/Rules.lean), [`QueuedExtraTurn`](../../Mtg/Engine/Game/Event/Rules.lean), [`prepareStartNextTurn`](../../Mtg/Engine/Game/Turns.lean), [`stepContinueStartNextTurn`](../../Mtg/Engine/Game/Turns.lean) |
| **500.8** | Additional phases | **Partial** | Extra combat phases (and optional paired postcombat main phase + `untapAttackedAtStart`), extra beginning phases (`pendingExtraBeginningPhases`, `inExtraBeginningPhase`, `skipsFirstDraw`, inserting untap → upkeep → draw after postcombat main per CR 500.8 / 501.1, e.g., *Shadow of the Second Sun*), and LIFO-ordered extra phases added after the current phase (`pendingAfterPhaseStack`, `ExtraAfterPhaseKind`, `inUpkeepOnlyBeginningPhase`, ordering extra combat phases and upkeep-only beginning phases created at the same point most-recently-created first per CR 500.8 / *Obeka, Splitter of Seconds*) are supported via `TurnEvent.extraPhaseAdded`, `TurnEvent.extraStepAdded`, and `stepTurnMachineWith`. **Gap**: extra ending phases and standalone extra main phases still fall through to `else g` in `applyTurnExtraAndDayNightEvent`. | [`TurnEvent.extraPhaseAdded`](../../Mtg/Engine/Game/Event/Rules.lean), [`ExtraAfterPhaseKind`](../../Mtg/Engine/Game/State/Core.lean), [`applyTurnExtraAndDayNightEvent`](../../Mtg/Engine/Game/Layers/ApplyChange.lean), [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean), [`Game.skipsFirstDraw`](../../Mtg/Engine/Game/Timing.lean), [`Game.nextStepIsExtraCombat`](../../Mtg/Engine/Game/Layers/CombatQueries.lean) |
| **500.9–500.10** (500.10a) | Additional steps (and steps added after a phase) | **Partial** | `StepAnchor.afterCurrent` extra steps (`TurnEvent.extraStepAdded`, `pendingExtraSteps`) support extra combat damage steps (first/double strike) and extra upkeep steps; `StepAnchor.afterCurrentPhase` creates LIFO-queued upkeep-only beginning phases (`pendingAfterPhaseStack`, `ExtraAfterPhaseKind.upkeepOnlyBeginning`, `inUpkeepOnlyBeginningPhase`, skipping untap and draw per CR 500.10a, e.g., *Obeka, Splitter of Seconds*). **Gap**: other non-upkeep step types added after a phase are not yet modeled. | [`StepAnchor`](../../Mtg/Engine/Turn.lean), [`TurnEvent.extraStepAdded`](../../Mtg/Engine/Game/Event/Rules.lean), [`Turns.lean`](../../Mtg/Engine/Game/Turns.lean) |
| **500.11** | Skipping steps, phases, or turns | **Partial** | Skipping full turns (`Player.skippedTurns`), skipping the draw step (`skipsFirstDraw`, `skipsStepByRule .draw`), and skipping next-turn combat phases (`TurnOp.skipPhaseNextTurn`, `Player.skipAllCombatThisTurn`) are supported. **Gap**: although `StaticPlayerRule.skipStep` accepts any `Step`, `stepTurnMachineWith` checks `skipsStepByRule` only for `.draw`, not for untap, upkeep, combat, main, end, or arbitrary other phases. | [`Player.skippedTurns`](../../Mtg/Engine/Game/Player.lean), [`Player.skipAllCombatThisTurn`](../../Mtg/Engine/Game/Player.lean), [`TurnOp.skipPhaseNextTurn`](../../Mtg/Engine/Card/AbilityTypes.lean), [`Game.skipsFirstDraw`](../../Mtg/Engine/Game/Timing.lean), [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean), [`StaticPlayerRule.skipStep`](../../Mtg/Engine/Card/AbilityTypes.lean) |

---

## 501. Beginning Phase

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **501.1** | Untap, upkeep, and draw steps | **Supported** | `Phase.beginning` sequences `Step.untap` → `Step.upkeep` → `Step.draw`. | [`Phase`](../../Mtg/Engine/Turn.lean), [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean) |

---

## 502. Untap Step

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **502.1** | Phasing in and phasing out | **Partial** | `Game.phaseInControlled` phases in phased-out permanents controlled by the active player/team (and orphaned departed-controller permanents per CR 702.26m–n), respecting `cantPhaseIn` and indirectly co-phased attachments. **Gap**: permanents with the *Phasing* keyword (CR 702.26a) do not automatically phase out during the untap step (phasing out is effect-driven only). | [`Game.phaseInControlled`](../../Mtg/Engine/Game/Phasing.lean), [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean) |
| **502.2** | Day/night check | **AST / Reserved** | `TurnBasedAction.dayNightCheck` and `TurnEvent.dayNightChanged` exist as reserved slots but are never run in `Turns.lean` (see CR 732). | [`TurnBasedAction.dayNightCheck`](../../Mtg/Engine/Game/Object.lean), [`TurnEvent.dayNightChanged`](../../Mtg/Engine/Game/Event/Rules.lean) |
| **502.3** | Untapping active player's permanents | **Partial** | `untapStepPermanents` untaps active player's tapped permanents (plus `untapsDuringOtherUntapStep` like *Unwinding Clock*), honoring `hostSkipsUntapStep`, `hostCantBecomeUntapped`, exert (`exertedUntilNextUntapOf` + `exertCleared`), `.untilControllersNextUntap` expiry, and stun-counter replacements (CR 122.1d). **Gap**: `StaticGameRule.mayChooseNotToUntap` / `Game.mayChooseNotToUntap` is not consulted in `untapStepPermanents` (no interactive prompt to keep a permanent tapped). | [`untapStepPermanents`](../../Mtg/Engine/Game/Turns.lean), [`Game.mayChooseNotToUntap`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`Game.hostCantBecomeUntapped`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`Leaving/Permanent.lean`](../../Mtg/Engine/Game/Leaving/Permanent.lean), [`Pumps.lean`](../../Mtg/Engine/Game/Pumps.lean) |
| **502.4** | No player receives priority during untap step | **Formally proved** | `Step.untap.playersReceivePriority = false` and `Game.playersReceivePriority` unconditionally returns `false` during `.untap` (with no CR 514.3a exception), blocking `hasPriority`, `asSorcery?`, `canPlayLand`, `canUnlockDoor`, `rawActor`/`actor`, `timingAllowsCast` (even for Instants/Flash), `canCastFrontFace`/`canCastMorphFaceDown`/`canCast` (without `ignoreTiming`), `canActivateManaAbility` (across idle, `.chooseReplacement`, and `.chooseLegend` untap pending states), `validateActivation`/`canActivate`, `castSpell` (all casting modes), `activateManaAbility*`/`tapForMana*`/`payLifeForColorlessMana`, `activateAbility` (face-down turn-face-up, mana, loyalty, and non-mana abilities), `pass` (preventing stack resolution via passing priority), `playLand*`/`playBackFaceLand*`/`suspendCard`/`foretellCard`/`plotCard`/`putCompanionIntoHand`/`unlockDoor`, and `applyActionFor`/`applyAction`/`apply` for every untap-blocked action. Untap-step event reducers and batch closers (`applyTurnEvent`, `applyPermanentEvent`, `enqueueWaitingTriggers`, `recordTriggeredWithOrigin`, `closeBatch`, `flushPendingPfeCheck`, `record`, `finishOpenBatchSync`, and outermost `withBatchCoreReturn`) never push triggers directly onto `stack` or schedule priority/resolution frames and positively hold matched non-damage triggers in `waitingTriggers`. All turn-machine entries into `.untap` (turn start and additional beginning phases) chain `.beginStep .untap` on top of `.beginStepCont .upkeep` (LIFO `tasks ++ #[.beginStepCont .upkeep, .beginStep .untap]`), none of the untap-step stages schedule `.receivePriority` or `.finishResolution`, and `.beginStepBody .upkeep` preserves held `waitingTriggers` and schedules `.receivePriority` where `stepReceivePriority` runs SBAs and stacks all held triggers (or prompts CR 603.3b ordering) before granting priority. Formally proved in [`Proofs/RulesUntapStepPriority.lean`](../../Mtg/Engine/Proofs/RulesUntapStepPriority.lean) (with Tier-A [`applyEngineChange_clearProposalScope_tasks_size_lt`](../../Mtg/Engine/Game/Layers/ProposalCheckpoint.lean) backing total [`Game.clearProposalScopesFuel`](../../Mtg/Engine/Game/Turns.lean)). | [`Step.playersReceivePriority`](../../Mtg/Engine/Turn.lean), [`Game.playersReceivePriority`](../../Mtg/Engine/Game/Timing.lean), [`Casting.lean`](../../Mtg/Engine/Game/Casting.lean), [`CastSpell.lean`](../../Mtg/Engine/Game/CastSpell.lean), [`Activation.lean`](../../Mtg/Engine/Game/Activation.lean), [`ManaAbilities.lean`](../../Mtg/Engine/Game/ManaAbilities.lean), [`LandsAndMana.lean`](../../Mtg/Engine/Game/LandsAndMana.lean), [`PriorityActions.lean`](../../Mtg/Engine/Game/PriorityActions.lean), [`Actions.lean`](../../Mtg/Engine/Game/Actions.lean), [`TriggerMatch/Batch.lean`](../../Mtg/Engine/Game/TriggerMatch/Batch.lean), [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean), [`stepReceivePriority`](../../Mtg/Engine/Game/Entering.lean), [`stepTrampolineOnceWith`](../../Mtg/Engine/Game/Trampoline.lean), [`Proofs/RulesUntapStepPriority.lean`](../../Mtg/Engine/Proofs/RulesUntapStepPriority.lean) |

---

## 503. Upkeep Step

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **503.1–503.2** | Upkeep triggers and priority | **Supported** | `Step.upkeep` fires beginning-of-upkeep triggers (including Echo CR 702.30a) and delayed triggers, grants active player priority, and clears prior-control `echoUnpaid` designations at upkeep end while preserving control gains that occurred during that upkeep (`echoControlEventIdx`). | [`Step.upkeep`](../../Mtg/Engine/Turn.lean), [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean), [`Triggers.lean`](../../Mtg/Engine/Game/Triggers.lean) |

---

## 504. Draw Step

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **504.1–504.2** | Turn-based draw, draw replacements, priority | **Supported** | `Step.draw` draws via `Game.draw` (`.turnBased .drawStepDraw`, honoring CR 616.1 draw replacements and Miracle), skips cleanly under CR 103.8a–b / 810.6 / `skipsStepByRule .draw`, then fires draw-step triggers and grants priority. | [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean), [`Game.draw`](../../Mtg/Engine/Game/Library.lean), [`Game.skipsFirstDraw`](../../Mtg/Engine/Game/Timing.lean) |

---

## 505. Main Phase

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **505.1–505.2, 505.6** (505.1a–b, 505.6a–b) | Precombat/postcombat main phases, sorcery-speed & land plays, priority | **Supported** | `Step.precombatMain` and `Step.postcombatMain` (`Step.isMainPhase`) govern sorcery-speed spells/abilities (`asSorcery?`) and land plays (`canPlayLand`). | [`Step.isMainPhase`](../../Mtg/Engine/Turn.lean), [`Game.asSorcery?`](../../Mtg/Engine/Game/Timing.lean), [`Game.canPlayLand`](../../Mtg/Engine/Game/Timing.lean) |
| **505.3** | Archenemy scheme turn-based action | **Not supported** | Archenemy (CR 904) is unmodeled. | — |
| **505.4** | Precombat main Saga lore counter | **Supported** | `addLoreAfterDrawStep` puts a lore counter simultaneously on each active-player Saga during `.precombatMain` with CR 616.1 pause safety. | [`Game.addLoreAfterDrawStep`](../../Mtg/Engine/Game/Triggers.lean), [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean) |
| **505.5** | Precombat main Attraction roll | **Not supported** | Attractions (CR 718) are unmodeled. | — |

---

## 506. Combat Phase

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **506.1** | Five combat steps | **Supported** | `beginningOfCombat`, `declareAttackers`, `declareBlockers`, `combatDamage`, `endOfCombat`. | [`Step`](../../Mtg/Engine/Turn.lean), [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean) |
| **506.2–506.3** (506.2a–b, 506.3a–g) | Attacking/defending players, legal attack targets (players, planeswalkers, battles), reselection | **Partial** | Attacking players, planeswalkers, and Battles whose protector is a living opponent (`AttackTarget.player`, `AttackTarget.planeswalker`, `AttackTarget.battle`, CR 310.9b), multiplayer defending-player queries (`defendingPlayers`, `defendingPlayerOf`), and attack-target reselection (`PermanentOp.reselectAttackTarget`, `legalReselectAttackTargets`, including legal Battles per CR 310.9b) are supported. **Gap**: multiplayer always uses Attack Multiple Players (CR 802) rather than a 507.1 single defending player choice. | [`AttackTarget`](../../Mtg/Engine/Game/Status.lean), [`Game.declareAttackersWith`](../../Mtg/Engine/Game/Combat.lean), [`Game.defendingPlayers`](../../Mtg/Engine/Game/Layers/LkiHelpers.lean), [`Game.legalReselectAttackTargets`](../../Mtg/Engine/Game/Leaving/Permanent.lean) |
| **506.4** (506.4a–e) | Removal from combat | **Supported** | Triggered on leaving battlefield, changing controller, ceasing to be a creature (`closeBatchNonCreatureCombat`), phasing out, regeneration, and departed defending player/planeswalker (`hasLiveAttackDestination`). | [`Game.removeFromCombat`](../../Mtg/Engine/Game/TriggerMatch/Batch.lean), [`Expiry/Core.lean`](../../Mtg/Engine/Game/Expiry/Core.lean), [`hasLiveAttackDestination`](../../Mtg/Engine/Game/CombatAssignment.lean) |
| **506.5–506.6** | Attacking alone & attacking a player alone | **Supported** | `EventObject.attackingAlone` is stamped onto `CombatEvent.attackersDeclared` / `becameAttacking` across all attacking creatures (including 2HG teammates). | [`Game.snapshot`](../../Mtg/Engine/Game/Layers/Snapshot.lean), [`Combat.lean`](../../Mtg/Engine/Game/Combat.lean) |
| **506.7–506.8** (506.8a–g) | "Had to attack" & combat-relative cast timing restrictions | **Partial** | Step-gated cast timing (such as Sneak during `.declareBlockers`, `Condition.duringStep` / `duringPhase`) is supported; general `"cast only before blockers are declared"` / `"had to attack"` checks are not separately tracked across arbitrary spells. | [`Condition`](../../Mtg/Engine/Card/Expr.lean), [`Timing.lean`](../../Mtg/Engine/Game/Timing.lean) |

---

## 507. Beginning of Combat Step

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **507.1–507.2** | Defending player choice (non-CR 802), triggers, priority | **Partial** | `Step.beginningOfCombat` handles extra-combat attacker untapping (`extraCombatUntapAttacked`), beginning-of-combat triggers, and priority. **Gap**: `TurnBasedAction.chooseDefendingPlayer` (507.1) is reserved/unused because multiplayer always uses Attack Multiple Players (CR 802). | [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean), [`TurnBasedAction.chooseDefendingPlayer`](../../Mtg/Engine/Game/Object.lean) |

---

## 508. Declare Attackers Step

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **508.1** (508.1a–m) | Declaring attackers, restrictions, requirements, tapping, vigilance, exert, attack costs, triggers | **Partial** | **Supported**: untapped/non-defender/summoning-sickness checks (508.1a), player, planeswalker, and opponent-protected Battle targets (508.1b / CR 310.9b), restrictions (`cantAttack`, `cantAttackAlone`, `cantAttackUnless`, `cantAttackPlayer`, max attackers per combat/player/planeswalker, 508.1c), requirements (`attacksEachCombatIfAble`, goad maximization, `mustAttackPlayer` incl. Encore, cost-free exemption, 508.1d), tapping unless Vigilance & exert (508.1f), generic-mana attack taxes (incl. `includePlaneswalkers` and `perCounterOnAttacker`) with `.declareAttackers` mana-ability window (508.1h–k), and simultaneous `CombatEvent.attackersDeclared` batch (508.1m). **Gaps**: general global combinatorial maximization of arbitrary conflicting requirements (508.1d–e), non-mana attack costs, and `StaticCombatRule.attackPlaneswalkerTax` (AST-only, not enforced in `declareAttackersWith`). | [`Game.declareAttackersWith`](../../Mtg/Engine/Game/Combat.lean), [`Game.canAttack`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`Game.effectiveGoadersOf`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`Game.attackTaxPerCreature`](../../Mtg/Engine/Game/Layers/Layer7.lean), [`Game.mustAttackIfAble`](../../Mtg/Engine/Game/Choices.lean) |
| **508.2–508.3, 508.5–508.7** | Priority after declaring attackers, attack triggers, attacking-creature timing | **Supported** | Priority granted after `attackersDeclared`; only declared attackers fire `"whenever ~ attacks"` triggers (508.3a). | [`Combat.lean`](../../Mtg/Engine/Game/Combat.lean), [`TriggerMatch/Patterns.lean`](../../Mtg/Engine/Game/TriggerMatch/Patterns.lean) |
| **508.4** (508.4a–c) | Permanents entering the battlefield attacking | **Supported** | Emits `CombatEvent.becameAttacking` (distinct from `attackersDeclared`), supports pre-entry attack-target choices (`promptEnteringAttackItems`, `commitEnteringAttackItems`), and respects active-team guards. | [`promptEnteringAttackItems`](../../Mtg/Engine/Game/ResolutionEffects.lean), [`commitEnteringAttackItems`](../../Mtg/Engine/Game/ResolutionEffects.lean), [`CombatEvent.becameAttacking`](../../Mtg/Engine/Game/Event/Rules.lean) |
| **508.8** | Skipping declare blockers and combat damage when no attackers | **Supported** | `Turns.lean` checks `hadAttackersThisCombat` (across `attackersDeclared` and `becameAttacking`) and jumps directly to `.endOfCombat`. | [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean) |

---

## 509. Declare Blockers Step

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **509.1** (509.1a–i) | Declaring blockers, evasion, restrictions, requirements, costs, blocked/unblocked events | **Partial** | **Supported**: APNAP `blockersQueue` for multiplayer/2HG; evasion & restrictions (Flying/Reach, Fear, Intimidate, Horsemanship, Shadow, Skulk, Landwalk, Protection, Decayed, Menace / `minBlockers`, `maxBlockers`, `maxBlockersForPlayer`, `maxBlockersEachCombat`, `cantBeBlocked*`, `cantBlock*`, `cantBlockAlone` incl. 2HG); `"must be blocked if able"` (`StaticCombatRule.mustBeBlockedIfAble` / `Game.mustBeBlockedIfAble`), `"all creatures able to block it do so"` (`StaticCombatRule.mustBeBlockedByAll` / `Game.mustBeBlockedByAll`, *Taunting Challenge* / *Lure*-style), and per-blocker `"must block <attacker> if able"` (`GameRule.mustBlockObject` / `Game.mustBlockObjectTargets` preserving per-effect multiplicity, *Maraleaf Rider*, Provoke CR 702.39) requirements solved jointly in `optimalMustBlockAssignments` (CR 509.1c, excluding taxed blockers per CR 509.1c); per-creature blocking taxes (`StaticCombatRule.blockTax`, `Game.blockTaxForCreature`, per-controller locked tax splitting in `declareBlockersWith`, CR 509.1e–f post-declaration mana-ability and payment window via `OptionChoiceKind.payBlockTax` / `Game.payBlockTaxForPlayer` with CR 734.1 reversal on decline, e.g. *Archangel of Tithes*); `blockersDeclared`, `becameBlocked`, and `remainedUnblocked` events (509.1h). **Gaps**: (1) `declareBlockersWith` validates each `(blocker, attacker)` pair before mutating state without rejecting duplicate blocker entries in one `assignments` array, and `"can block an additional creature"` capacity is not tracked (509.1b); (2) generic untargeted per-blocker `"blocks each combat if able"` requirements (509.1c) are not separately modeled; (3) non-mana blocking costs (509.1d–f) are not separately modeled. | [`Game.declareBlockersWith`](../../Mtg/Engine/Game/Combat.lean), [`Game.blockTaxForCreature`](../../Mtg/Engine/Game/Layers/Layer7.lean), [`Game.canBlock`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`Game.hasCantBlockAlone`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`Game.minBlockersRequired`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`Game.maxBlockersAllowed`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`Game.mustBeBlockedIfAble`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`Game.mustBeBlockedByAll`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`Game.mustBlockObjectTargets`](../../Mtg/Engine/Game/Layers/CombatQueries.lean) |
| **509.2–509.3** (509.2a, 509.3a–g) | Priority (no damage assignment order under modern rules) & block triggers | **Supported** | Matches the modern Foundations/Nov 2026 CR (damage assignment order removed; arbitrary distribution occurs directly in CR 510.1c–d); triggers on blocking, becoming blocked, and becoming unblocked fire from `blockersDeclared` / `becameBlocked` / `remainedUnblocked`. | [`Combat.lean`](../../Mtg/Engine/Game/Combat.lean), [`TriggerMatch/Patterns.lean`](../../Mtg/Engine/Game/TriggerMatch/Patterns.lean) |
| **509.4** (509.4a–b) | Creatures put onto the battlefield blocking | **Partial** | **Supported**: `EnterMods.blocking?` puts created tokens onto the battlefield already blocking an attacking creature via `applyAfterTokensEnter` (`ObjectChange.blocking`, e.g., *Brimaz, King of Oreskos*), enforcing the CR 509.4a / 506.3e / 805.10a defending-player / 2HG-teammate check per token (non-defending controllers' tokens enter not blocking), emitting `CombatEvent.becameBlocked` when the attacker was not yet blocked (CR 509.1h / 509.3c–e), and emitting `CombatEvent.addedBlockers` when the attacker was already blocked so CR 509.3d (`"becomes blocked by a creature"`, e.g. Flanking) and CR 509.3e (`"becomes blocked by N or more creatures"` when total newly reaches N) fire without re-firing CR 509.3c (`"becomes blocked"`) or declared-blocker triggers (`blockersDeclared`). **Gap**: non-token `MoveMods` entering-blocking placement is not separately wired. | [`EnterMods`](../../Mtg/Engine/Card/AbilityTypes.lean), [`applyAfterTokensEnter`](../../Mtg/Engine/Game/Interpreter/Common.lean), [`CombatEvent.addedBlockers`](../../Mtg/Engine/Game/Event/Rules.lean), [`matchCombatPattern`](../../Mtg/Engine/Game/TriggerMatch/Patterns.lean), [`Interpreter/Permanent.lean`](../../Mtg/Engine/Game/Interpreter/Permanent.lean) |

---

## 510. Combat Damage Step

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **510.1** (510.1a–e) | Assigning combat damage (arbitrary distribution, lethal, Trample, Deathtouch, unblocked/no-abilities) | **Supported** | `beginCombatDamageAssignmentWith`, `announceCombatDamageWith`, `checkCombatAssignment`, and `defaultCombatAssignment` implement modern arbitrary distribution among blockers/attackers, toughness-based & negative-power overrides, blocked-with-0-blockers handling, Trample + Deathtouch lethal calculations (`lethalRemaining`), `creatureMayAssignDamageAsUnblocked` (*Ruxa*), and APNAP blocker assignment (`continueBlockerCombatAssignmentWith`). | [`Combat.lean`](../../Mtg/Engine/Game/Combat.lean), [`CombatAssignment.lean`](../../Mtg/Engine/Game/CombatAssignment.lean), [`Proofs/RulesCombat.lean`](../../Mtg/Engine/Proofs/RulesCombat.lean) |
| **510.2–510.3** | Simultaneous combat damage dealing & priority | **Supported** | `dealAssignedCombatDamageWith` commits all combat damage in one simultaneous batch with CR 616.1 replacement/prevention pause-safety, Lifelink, Infect, Toxic, planeswalker loyalty removal, redirection, and deal-back. | [`Game.dealAssignedCombatDamageWith`](../../Mtg/Engine/Game/Combat.lean), [`Damage.lean`](../../Mtg/Engine/Game/Damage.lean) |
| **510.4** | First strike & double strike extra combat damage step | **Supported** | Schedules `.extraStepAdded .combatDamage .afterCurrent` and tracks `firstStrikeDamageDone` / `pendingRegularCombatDamage`. | [`combatHasFirstStrike`](../../Mtg/Engine/Game/CombatAssignment.lean), [`Game.firstStrikeDamageDone`](../../Mtg/Engine/Game/Layers/ReplacementLoop.lean), [`Turns.lean`](../../Mtg/Engine/Game/Turns.lean) |

---

## 511. End of Combat Step

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **511.1–511.3** | End-of-combat triggers, priority, until-end-of-combat expiry, removal from combat | **Supported** | Fires end-of-combat triggers and delayed triggers, expires `.untilEndOfCombat` effects, and calls `Game.clearCombat` emitting `removedFromCombat`. | [`Step.endOfCombat`](../../Mtg/Engine/Turn.lean), [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean), [`Game.clearCombat`](../../Mtg/Engine/Game/Combat.lean) |

---

## 512. Ending Phase

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **512.1** | End step and cleanup step | **Supported** | `Phase.ending` sequences `Step.end` → `Step.cleanup`. | [`Phase`](../../Mtg/Engine/Turn.lean), [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean) |

---

## 513. End Step

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **513.1–513.2** | Beginning-of-end-step triggers, delayed triggers, Monarch draw, priority | **Supported** | `Step.end` triggers standard end-step abilities, delayed triggers (`.endStepReturn`, `.endStepExile`, `.endStepSacrifice`, `.endStepGraveReturn`, `.generic`), and the Monarch draw trigger before granting priority. | [`Step.end`](../../Mtg/Engine/Turn.lean), [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean), [`SpellResolution.lean`](../../Mtg/Engine/Game/SpellResolution.lean) |

---

## 514. Cleanup Step

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **514.1** | Active player discards down to maximum hand size | **Partial** | `discardToMaxHandSize` computes `effectiveMaxHandSize` and runs CR 616.1 discard replacements, **but** automatically discards from the back of the hand array instead of prompting the active player to choose which cards to discard. | [`Game.discardToMaxHandSize`](../../Mtg/Engine/Game/Turns.lean), [`Game.effectiveMaxHandSize`](../../Mtg/Engine/Game/Pumps.lean) |
| **514.2** | Simultaneous damage clearing and "until end of turn" / "this turn" expiry | **Supported** | `Game.clearEOT` clears marked damage (including phased-out permanents), expires `.untilEndOfTurn` / cleanup-ending effects, clears saddled and unused regeneration shields, and expires play permissions & delayed triggers in one batch. | [`Game.clearEOT`](../../Mtg/Engine/Game/Turns.lean), [`EffectDuration.endsAtCleanup`](../../Mtg/Engine/Game/Event/Specs.lean) |
| **514.3** (514.3a) | No priority unless SBAs or triggers occur, followed by another cleanup step | **Supported** | Runs `TaskFrame.sbaFixpoint { forCleanup := true }`; if any SBA fired or triggers await stacking, sets `cleanupGivesPriority := true`, grants priority, and chains another `.cleanup` step afterward. | [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean), [`StateBasedActions.lean`](../../Mtg/Engine/Game/StateBasedActions.lean) |
