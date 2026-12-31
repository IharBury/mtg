# Comprehensive Rules Support — Section 8: Multiplayer Rules (CR 800–811)

Rule-by-rule support audit for **Section 8: Multiplayer Rules** of the *Magic: The Gathering* Comprehensive Rules **effective 6 November 2026** (pinned in [`Rules.effectiveDate`](../../Mtg/Engine/Rules.lean)).

See [`comprehensive-rules.md`](../comprehensive-rules.md) for the support-status legend and section index.

---

## 800. General

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **800.1** | Multiplayer game definition (`> 2` players) | **Supported** | `Start.startWithRng` supports `≥ 2` seats; `Game.isMultiplayer` checks `g.players.size > 2`. | [`Start.startWithRng`](../../Mtg/Engine/Game/Start.lean), [`Game.isMultiplayer`](../../Mtg/Engine/Game/Timing.lean) |
| **800.2** | Multiplayer options and variants framework | **Partial** | Implicitly supports Free-for-All + Attack Multiple Players (`Seat.teammate = none`) and Shared Team Turns + Two-Headed Giant (`Seat.teammate = some _`). **Gap**: no configurable option/variant selector on `StartConfig` for Limited Range of Influence, Attack Left/Right, Deploy Creatures, Grand Melee, Team vs. Team, Emperor, or Alternating Teams. | [`Seat`](../../Mtg/Engine/Game/Player.lean), [`StartConfig`](../../Mtg/Engine/Game/Player.lean) |
| **800.3** | Multiplayer tournament rules cross-reference | **N/A** | Outside single-game rules-engine scope. | — |
| **800.4a** | Leaving game: owned objects leave, control effects end, non-card stack/command objects cease, leftover controlled objects exiled (not an SBA) | **Supported** | `playerLeavesGameCoreWith` runs immediately on concession and after SBA loss (not as an SBA), removes owned non-ante objects (`objectLeavesTheGame`), unattaches Auras on the leaving player, empties mana, ends control effects (`endControlEffectsSimultaneously`) and CR 724 player-control effects, ceases non-card stack/command objects (`representedByCard`), exiles remaining controlled objects (`runEndControlExileLoop`), transfers Monarch (CR 726.4), and rewinds aborted proposals (`rewindAbortedProposalOnLeaveWith`). | [`Leaving/PlayerLeave.lean`](../../Mtg/Engine/Game/Leaving/PlayerLeave.lean), [`objectLeavesTheGame`](../../Mtg/Engine/Game/Leaving/Permanent.lean), [`Expiry/Core.lean`](../../Mtg/Engine/Game/Expiry/Core.lean), [`Movement.lean`](../../Mtg/Engine/Game/Movement.lean), [`Concede.lean`](../../Mtg/Engine/Game/Concede.lean) |
| **800.4b** | No control change, battlefield entry, or token creation under a departed player | **Supported** | Enforced in `Game.changeControl`, `Game.createOneToken`, `returnLinkedExileMoves`, `putOntoBattlefield`, and delayed return handlers. | [`Game.changeControl`](../../Mtg/Engine/Game/ProposalReversal/ControlCleanup.lean), [`Game.createOneToken`](../../Mtg/Engine/Game/Tokens.lean), [`Movement.lean`](../../Mtg/Engine/Game/Movement.lean) |
| **800.4c** | Control effect ends with departed default controller → object exiled | **Supported** | `reconcileControlWithSnapshotWith` / `reconcileControlAfterTransitionWith` detect expired control effects whose default controller left (both phased-in and phased-out) and exile via `runEndControlExileLoop`. | [`Expiry/Core.lean`](../../Mtg/Engine/Game/Expiry/Core.lean), [`reconcilePostReplayDepartures`](../../Mtg/Engine/Game/ProposalReversal/ControlCleanup.lean), [`Turns.lean`](../../Mtg/Engine/Game/Turns.lean), [`Phasing.lean`](../../Mtg/Engine/Game/Phasing.lean) |
| **800.4d** | Departed player's triggers not stacked; copies/objects not created | **Supported** | `.leftGame` strips waiting/delayed triggers; `enqueueWaitingTriggers`, `recordReflexiveTrigger`, and `copyStackSpellWithId` drop departed controllers. | [`State/PlayerReducers.lean`](../../Mtg/Engine/Game/State/PlayerReducers.lean), [`TriggerMatch/Patterns.lean`](../../Mtg/Engine/Game/TriggerMatch/Patterns.lean), [`ResolutionEffects.lean`](../../Mtg/Engine/Game/ResolutionEffects.lean) |
| **800.4e** | Combat damage not assigned to a departed player | **Supported** | Enforced by `hasLiveAttackDestination`, `defaultCombatAssignment`, `checkCombatAssignment`, and `dealCombatStepToPlayerOrPw`. | [`hasLiveAttackDestination`](../../Mtg/Engine/Game/CombatAssignment.lean), [`Combat.lean`](../../Mtg/Engine/Game/Combat.lean) |
| **800.4f** | Cost requiring departed player → cost not paid | **Supported** | Declines `.unlessPays`, optional mana costs, `.payWard`, and `.costPick` when the payer departed. | [`Leaving/Redirect.lean`](../../Mtg/Engine/Game/Leaving/Redirect.lean) |
| **800.4g** | Non-cost object choice by departed player → controller chooses another player | **Partial** | Handled for `riddlesChoosePile`, `extrapolatePick`, search-controller handoff, and `resolveLivingMoveChooser`. **Gaps**: `riddlesChoosePile` and `extrapolatePick` auto-select `(g.livingOpponents controller)[0]?` rather than prompting the controller to choose which remaining opponent decides; general `ResolutionChoice` prompts decline/skip when the chooser departs instead of asking the controller for a replacement chooser. | [`Leaving/Redirect.lean`](../../Mtg/Engine/Game/Leaving/Redirect.lean), [`Interpreter/Common.lean`](../../Mtg/Engine/Game/Interpreter/Common.lean) |
| **800.4h** | Rule-required choice by departed player → next player in turn order chooses | **Partial** | Combat damage assignment, `declareBlockers`, `beginOnBattlefield`, and search-controller choices redirect to the next living player/teammate. **Gap**: pending `.chooseReplacement` / `.chooseLegend` for the leaving player are cleared rather than passed to the next living player (normally the affected object departed with them). | [`Leaving/Redirect.lean`](../../Mtg/Engine/Game/Leaving/Redirect.lean), [`Continuations.lean`](../../Mtg/Engine/Game/Continuations.lean) |
| **800.4i** | Last known information for a departed player | **Partial** | `evalHistPlayersWith`, `opponentsAttackedThisTurn`, and `playerStillInGameAt` preserve departed players in historical queries. **Gap**: live `PlayerExpr` / `PlayerFilter` evaluation in `EvalExprCore.lean` filters out `!st.stillInGame p`, so reading a departed player's last-known life, hand size, or poison via general `PlayerExpr` returns empty instead of LKI. | [`Layers/EvalExpr.lean`](../../Mtg/Engine/Game/Layers/EvalExpr.lean), [`Layers/EvalExprCore.lean`](../../Mtg/Engine/Game/Layers/EvalExprCore.lean), [`Layers/LkiHelpers.lean`](../../Mtg/Engine/Game/Layers/LkiHelpers.lean) |
| **800.4j–n** | Turn finishes without active player (j), departed regular/extra turns skipped (k), until-next-turn expiry (m), ante objects remain (n) | **Supported** | Turn continues via `priorityInstead` / `nextLiving` (800.4j); `stepContinueStartNextTurn` skips departed turns (800.4k) and emits `TurnEvent.departedTurnSkipped` to expire `.untilNextTurnOf` effects and advance phasing (800.4m); `o.zone != .ante` preserves ante objects (800.4n). | [`Turns.lean`](../../Mtg/Engine/Game/Turns.lean), [`TurnEvent.departedTurnSkipped`](../../Mtg/Engine/Game/Event/Rules.lean), [`Phasing.lean`](../../Mtg/Engine/Game/Phasing.lean), [`Leaving/PlayerLeave.lean`](../../Mtg/Engine/Game/Leaving/PlayerLeave.lean) |
| **800.4p** | Planechase planar controller transfer on leave | **Not supported** | While Planechase planeswalking is partially modeled under CR 901, automatic planar-controller transfer when the planar controller leaves the game is not modeled. | — |
| **800.5–800.7** | Seating order, free first mulligan, no turn-1 draw skip outside 2HG | **Supported** | Seat order comes from `StartConfig.seats` (no random seat shuffler); `freeFirstMulligan` grants free first mulligans (800.6); `skipsFirstDraw` returns `false` whenever `teamCount ≠ 2` or multiplayer teams have unequal sizes (800.7; formally proved under CR 103.8 in [`section-1-game-concepts.md`](./section-1-game-concepts.md#103-starting-the-game)). | [`Start.lean`](../../Mtg/Engine/Game/Start.lean), [`Mulligans.lean`](../../Mtg/Engine/Game/Mulligans.lean), [`Game.skipsFirstDraw`](../../Mtg/Engine/Game/Timing.lean), [`Proofs/RulesFirstTurn.lean`](../../Mtg/Engine/Proofs/RulesFirstTurn.lean) |

---

## 801. Limited Range of Influence Option

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **801.1–801.18** | Range-of-influence distance, visibility, effect scoping, localized win/loss/draw | **Not supported** | All multiplayer games operate with infinite range of influence. | — |

---

## 802. Attack Multiple Players Option

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **802.1–802.5** | Multiple defending players, per-attacker targets, APNAP blocker declaration and combat damage assignment | **Supported** | Default multiplayer combat mode: `resolveAttackDestination`, `defendingPlayers`, per-attacker `defendingPlayerOf` across players, planeswalkers, and opponent-protected Battles (`AttackTarget.battle`, CR 310.9b / 508.1b), APNAP `blockersQueue`, and APNAP `continueBlockerCombatAssignmentWith`. | [`Combat.lean`](../../Mtg/Engine/Game/Combat.lean), [`Layers/ReplacementLoop.lean`](../../Mtg/Engine/Game/Layers/ReplacementLoop.lean), [`Layers/LkiHelpers.lean`](../../Mtg/Engine/Game/Layers/LkiHelpers.lean), [`Mtg/Demo/Commands.lean`](../../Mtg/Demo/Commands.lean) |

---

## 803. Attack Left and Attack Right Options

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **803.1** | Directional seat-adjacency attack restrictions | **Not supported** | No directional attack-target restriction option exists. | — |

---

## 804. Deploy Creatures Option

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **804.1–804.2** | Transferring creature control to teammates during main phase | **Not supported** | No deploy-creatures action exists. | — |

---

## 805. Shared Team Turns Option

> [!NOTE]
> Shared team turns (`Seat.teammate = some _`) are modeled by grouping teammates into **sequential per-seat sub-turns sharing one `Game.turnNumber`** (`currentSharedTurnState`, `isSharedTurnFirstSeat`, `isSharedTurnFinalSeat`) rather than running a single truly simultaneous team step/phase. Shared turn numbers, summoning sickness, phasing, EOT/turn-start expiry, step triggers, joint team blocking, and team extra turns work cleanly; simultaneous step execution, primary-player tiebreaking, and simultaneous team attacking are not modeled.

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **805.1** | Shared team turns setup | **Partial** | Enabled whenever any `Seat.teammate` is set (`teamMembers` / `areTeammates`); no option toggle separate from Two-Headed Giant shared life/poison. | [`Seat`](../../Mtg/Engine/Game/Player.lean), [`Game.teamMembers`](../../Mtg/Engine/Game/State/Core.lean) |
| **805.2** | Primary player resolves teammate disagreements | **Not supported** | No primary-player concept exists. | — |
| **805.3** | Starting team & shared team mulligans | **Partial** | `Start.startAfterSeats` chooses among team representatives (`teamFirstSeats`). **Gap**: `Mulligans.lean` iterates individual players in seat order rather than deciding keep/mulligan jointly as a team. | [`Start.startAfterSeats`](../../Mtg/Engine/Game/Start.lean), [`Mulligans.lean`](../../Mtg/Engine/Game/Mulligans.lean) |
| **805.4** (805.4a–c) | Shared turn progression, untap/draw/steps, `"your turn"` | **Partial** | Shared `turnNumber`, first-seat team summoning-sickness clear & phase-in, final-seat EOT/permission expiry, and `isOnActiveTeam` `"during your turn"` / step triggers work. **Gap**: teammates take sequential sub-turns rather than simultaneous untap/draw/cleanup/main steps (`asSorcery?` requires `g.activePlayer == p`, so a teammate cannot cast sorceries or play lands during the first teammate's sub-turn). | [`State/Queries.lean`](../../Mtg/Engine/Game/State/Queries.lean), [`Game.isOnActiveTeam`](../../Mtg/Engine/Game/State/Core.lean), [`Turns.lean`](../../Mtg/Engine/Game/Turns.lean), [`Timing.lean`](../../Mtg/Engine/Game/Timing.lean) |
| **805.5–805.7** | Priority passing, team APNAP order, team trigger stacking | **Partial** | `apnapPlayers` orders active-team members ahead of nonactive teams. **Gaps**: priority passes per individual player rather than team-wide priority (805.5); within-team APNAP and trigger order follow fixed seat order rather than team-chosen interleaving (805.6–7). | [`PriorityActions.lean`](../../Mtg/Engine/Game/PriorityActions.lean), [`Game.apnapPlayers`](../../Mtg/Engine/Game/Layers/ReplacementLoop.lean) |
| **805.8** | Extra turns, skipped turns, extra phases/steps apply to team | **Partial** | `applyExtraTurnAddedEvent` queues all `teamMembers` as one shared extra turn. **Gaps**: `skippedTurns` in `stepContinueStartNextTurn` skips only one seat rather than the whole team; extra combats/steps occur within the active seat's sub-turn. | [`applyExtraTurnAddedEvent`](../../Mtg/Engine/Game/Layers/ApplyChange.lean), [`Turns.lean`](../../Mtg/Engine/Game/Turns.lean) |
| **805.9** | Effects referring to "active player" | **Partial** | `"during your turn"` and step triggers use `isOnActiveTeam`; `PlayerPred.isActivePlayer` and `PlayerExpr.activePlayer` match only the single `st.activePlayer` rather than prompting for an active-team member. | [`Layers/EvalExprCore.lean`](../../Mtg/Engine/Game/Layers/EvalExprCore.lean), [`Layers/EvalExpr.lean`](../../Mtg/Engine/Game/Layers/EvalExpr.lean) |
| **805.10** (805.10a–f) | Shared team combat (joint attacking and joint blocking) | **Partial** | **Joint team blocking (805.10d–e) Supported**: team-deduplicated `blockersQueue`, `canBlock`, `declareBlockersWith`, and `hasLegalBlock` (`Mtg/Demo/Commands.lean`) let either teammate's creatures block any attacker targeting their team. **Gaps**: `canAttack` and `declareAttackersWith` restrict attacking to `g.activePlayer` only (no simultaneous two-teammate attack declaration, 805.10a); attackers target an individual opponent rather than the defending team as a whole (805.10b); `greedyBlockAssignments` (`Mtg/Demo/Commands.lean`) filters only the single defender. | [`Combat.lean`](../../Mtg/Engine/Game/Combat.lean), [`Layers/CombatQueries.lean`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`Turns.lean`](../../Mtg/Engine/Game/Turns.lean), [`Mtg/Demo/Commands.lean`](../../Mtg/Demo/Commands.lean) |

---

## 806. Free-for-All Variant

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **806.1–806.3** | Individual multiplayer FFA, Attack Multiple Players default, seating order | **Partial** | Default multiplayer mode when `seats.size > 2` and `teammate = none` (Attack Multiple Players active, free first mulligan, no turn-1 draw skip, last survivor wins). **Gaps**: Limited Range of Influence and Attack Left/Right options are unavailable; seat order is caller-supplied rather than randomly shuffled (806.3). | [`Start.lean`](../../Mtg/Engine/Game/Start.lean), [`Game.decideGameIfFinished`](../../Mtg/Engine/Game/ProposalReversal/ControlCleanup.lean), [`Mulligans.lean`](../../Mtg/Engine/Game/Mulligans.lean) |

---

## 807. Grand Melee Variant

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **807.1–807.5** | Simultaneous turn markers and 10+-player Grand Melee rules | **Not supported** | No simultaneous turn-marker system exists. | — |

---

## 808. Team vs. Team Variant

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **808.1–808.5** | Separate-life, separate-turn team play | **Not supported** | Setting `Seat.teammate` always activates Two-Headed Giant shared life, poison, and turns. | — |

---

## 809. Emperor Variant

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **809.1–809.7** | Emperor/general seats, Limited Range, Deploy Creatures, Emperor win/loss | **Not supported** | No Emperor roles or variant mechanics exist. | — |

---

## 810. Two-Headed Giant Variant

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **810.1–810.4, 810.6, 810.11** | Two-player teams, Shared Team Turns, 30 starting life, skipped first draw for starting team, N-Headed Giant scaling (`+15` life / `+5` poison per extra teammate) | **Partial** | `Start.materializeSeat` sets starting life to `15 * teamSize` (810.4, 810.11); `sbaApplyPlayerLosses` scales poison threshold to `10 + 5 * (team.size - 1)` (810.11); `Game.skipsFirstDraw` skips the first draw step for both teammates on the starting team (810.6). **Gaps**: inherits CR 805 sub-turn limits (810.2); `Start.startWithRng` does not validate equal team sizes or adjacent seating (810.1, 810.3). | [`Start.materializeSeat`](../../Mtg/Engine/Game/Start.lean), [`Game.skipsFirstDraw`](../../Mtg/Engine/Game/Timing.lean), [`sbaApplyPlayerLosses`](../../Mtg/Engine/Game/StateBasedActions.lean), [`miniTwoHeadedGiant`](../../Mtg/Engine/Fixture.lean) |
| **810.5** | Unshared non-life/poison resources; teammate hand visibility & hexproof targeting | **Partial** | Libraries, hands, graveyards, mana pools, and permanents remain per-player; teammates can target each other's hexproof permanents (`canBeTargetedBy`). **Gap**: `Game.canSeeAs` (`Layers/ReplacementLoop.lean`) checks only `viewer == whose \|\| g.controlsPlayer viewer whose`, so `--visible` mode does not automatically reveal teammates' hands to each other. | [`Player`](../../Mtg/Engine/Game/Player.lean), [`Targeting.lean`](../../Mtg/Engine/Game/Targeting.lean), [`Game.canSeeAs`](../../Mtg/Engine/Game/Layers/ReplacementLoop.lean) |
| **810.7** | 2HG combat (uses CR 805.10 shared team turns combat rules) | **Partial** | Joint team blocking and shared-life combat damage work. **Gaps**: attackers declare against an individual opponent player rather than against the defending team as a whole (CR 805.10b); teammates declare attackers in sequential sub-turns rather than simultaneously (CR 805.10a). | [`Combat.lean`](../../Mtg/Engine/Game/Combat.lean), [`Layers/CombatQueries.lean`](../../Mtg/Engine/Game/Layers/CombatQueries.lean) |
| **810.8** (810.8a–d) | Teams win/lose together; can't-win / can't-lose across team; 0-life & 15-poison team SBAs | **Partial** | SBA losses (`sbaApplyPlayerLosses`), concessions (`Game.concede`), `cantLoseGame`, `cantWinGame`, 0-life team loss, and 15-poison team loss all operate at the team level. **Gap (810.8a)**: `execPlayer .loseGame` (`Interpreter/Player.lean`) records `PlayerEvent.lost` only for the individual player `p` without marking living teammates as lost. | [`sbaApplyPlayerLosses`](../../Mtg/Engine/Game/StateBasedActions.lean), [`Game.concede`](../../Mtg/Engine/Game/PriorityActions.lean), [`Game.decideGameIfFinished`](../../Mtg/Engine/Game/ProposalReversal/ControlCleanup.lean), [`Interpreter/Player.lean`](../../Mtg/Engine/Game/Interpreter/Player.lean) |
| **810.9** (810.9a–h) | Shared team life total, life locks, can't gain/lose life, setting/exchanging life | **Partial** | `applyLifeEvent` synchronizes team life on every gain/loss; `playerLifeTotalCantChange`, `playerCantGainLife` (810.9g), and `playerCantLoseLife` (810.9h) propagate both active rules and static abilities across teammates via `teamMembers`. **Gaps**: (1) `execLife .set` applies to each player sequentially rather than letting the team pick one member (810.9d); (2) simultaneous team life-payment caps and life exchange/redistribution (810.9b, e, f) are unmodeled. | [`applyLifeEvent`](../../Mtg/Engine/Game/State/PlayerReducers.lean), [`Game.playerCantGainLife`](../../Mtg/Engine/Game/Layers/Layer7.lean), [`Game.playerCantLoseLife`](../../Mtg/Engine/Game/Layers/Layer7.lean), [`Layers/ReplacementLoop.lean`](../../Mtg/Engine/Game/Layers/ReplacementLoop.lean), [`Damage.lean`](../../Mtg/Engine/Game/Damage.lean), [`Interpreter/DamageLife.lean`](../../Mtg/Engine/Game/Interpreter/DamageLife.lean) |
| **810.10** (810.10a–d) | Shared team poison counters, removal spill, counter-kind lookup | **Partial** | `Game.teamPoison` sums team poison; `applyPermanentCounterEvent` spills poison removal across teammates (810.10b); `finishProliferate` / `finishProliferateLoop` check `teamPoison > 0` for poisoned-player counter presence (810.10d) and deduplicate teammates via `areTeammates` so at most one teammate receives an additional poison counter (CR 701.34b). **Gaps**: (1) `EvalExprViews.lean` reads individual `pl.poison` instead of `st.teamPoison p` for `PlayerMetric.poisonCounters` (810.10a); (2) no `"can't get poison counters"` static rule exists (810.10c). | [`Game.teamPoison`](../../Mtg/Engine/Game/State/Core.lean), [`State/PermanentReducers.lean`](../../Mtg/Engine/Game/State/PermanentReducers.lean), [`Decisions.lean`](../../Mtg/Engine/Game/Decisions.lean), [`ProposalResume.lean`](../../Mtg/Engine/Game/ProposalResume.lean), [`Layers/EvalExprViews.lean`](../../Mtg/Engine/Game/Layers/EvalExprViews.lean) |

---

## 811. Alternating Teams Variant

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **811.1–811.5** | Alternating-seat team variant with Attack Left/Right | **Not supported** | Not modeled. | — |
