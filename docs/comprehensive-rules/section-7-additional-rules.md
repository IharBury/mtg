# Comprehensive Rules Support — Section 7: Additional Rules (CR 700, 703–734)

Rule-by-rule support audit for **Section 7: Additional Rules** of the *Magic: The Gathering* Comprehensive Rules **effective 6 November 2026** (pinned in [`Rules.effectiveDate`](../../Mtg/Engine/Rules.lean)).

- **CR 701 (Keyword Actions, 701.1–701.72)** has its own dedicated table in [`section-701-keyword-actions.md`](./section-701-keyword-actions.md).
- **CR 702 (Keyword Abilities, 702.1–702.196)** has its own dedicated table in [`section-702-keyword-abilities.md`](./section-702-keyword-abilities.md).

See [`comprehensive-rules.md`](../comprehensive-rules.md) for the support-status legend and section index.

---

## 700. General

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **700.1** | Events and simultaneous batching | **Supported** | `GameEvent`, `RulesEvent`, `EventCause`, and `BatchGrouping` (`.perOccurrence`, `.oncePerBatch`, `.perPlayerInBatch`, `.perSourceInBatch`, `.counterThreshold`) separate individual occurrences from batch-level events. | [`BatchGrouping`](../../Mtg/Engine/Card/TriggerPattern.lean), [`RulesEvent`](../../Mtg/Engine/Game/Event/Rules.lean), [`TriggerMatch/Batch.lean`](../../Mtg/Engine/Game/TriggerMatch/Batch.lean) |
| **700.2** (700.2a–i) | Modal spells and abilities | **Supported** | `ModalSpec` / `Instruction.chooseModes` across spells, activated abilities, and triggered abilities; modes with printed additional costs (700.2h, e.g., Spree), Escalate, and Entwine; pawprint `{P}` modal budgets (`ModalSpec.pawprintBudget?`, `ModalSpec.modePawprints`, 700.2i, e.g., *Season of the Burrow*, *Season of Gathering*) allowing repeatable mode selection up to the pawprint budget, 0-mode decline, and printed-order execution; target-legality mode gating (`legalModes`, `triggerModeChoosable`, `GameRuleKind.noLegalMode`); unused-this-turn / unused-ever tracking (`modesChosenThisTurn`, `modesChosenEver`), and stack-copy mode preservation. | [`ModalSpec`](../../Mtg/Engine/Card/Ability.lean), [`tryParseModalEffect?`](../../Mtg/Engine/Card/Parser/InstructionModal.lean), [`Game.legalModes`](../../Mtg/Engine/Game/SpellTargets.lean), [`SpellResolution.lean`](../../Mtg/Engine/Game/SpellResolution.lean), [`BlbOracleTests.lean`](../../Mtg/Engine/BlbOracleTests.lean) |
| **700.3** | Grouping objects into piles | **Partial** | 2-pile library inspection splits (`InspectAction.splitIntoPiles`, `promptSplitPiles`, `BoolChoiceKind.riddlesChoosePile`) work (e.g., *Fact or Fiction*, *Riddles in the Dark*). **Gaps**: general `N`-pile splits (`N > 2`) and separating battlefield permanents into piles are not supported. | [`InspectAction.splitIntoPiles`](../../Mtg/Engine/Card/AbilityTypes.lean), [`promptSplitPiles`](../../Mtg/Engine/Game/Interpreter/Player.lean), [`BoolChoiceKind.riddlesChoosePile`](../../Mtg/Engine/Game/Pending.lean) |
| **700.4** | "Dies" (battlefield to graveyard) | **Supported** | Modeled in `TriggerPattern`, `EventPattern.permanentDied`, `ValueExpr.countTurnEvents .died` (Gravestorm), `ObjectHistoryPred.putIntoGraveyardFromBattlefieldThisTurn`, and `GameEvent.isCreatureToGraveyard` / `isPermanentToGraveyard`. | [`TriggerPattern`](../../Mtg/Engine/Card/TriggerPattern.lean), [`EventPattern`](../../Mtg/Engine/Card/Expr.lean), [`ValueExpr.countTurnEvents`](../../Mtg/Engine/Card/Expr.lean), [`GameEvent.isPermanentToGraveyard`](../../Mtg/Engine/Game/Event/TurnQueries.lean) |
| **700.5** | Devotion to color(s) | **Supported** | `ValueExpr.manaSymbols` / `evalManaSymbols` / `ManaCost.symbolsIncludingColors` count hybrid, twobrid, and Phyrexian symbols at most once per symbol for dual-color devotion, ignore `{X}`/generic, mask face-down permanents, and drive Layer 4 God thresholds. | [`ValueExpr.manaSymbols`](../../Mtg/Engine/Card/Expr.lean), [`ManaCost.symbolsIncludingColors`](../../Mtg/Engine/Mana.lean), [`Layers/EvalExprCore.lean`](../../Mtg/Engine/Game/Layers/EvalExprCore.lean), [`Layers/Layer4.lean`](../../Mtg/Engine/Game/Layers/Layer4.lean) |
| **700.6** | "Historic" (legendary, artifact, or Saga) | **Supported** | `ObjectPred.historic` (and `storied` alias) parsed and evaluated uniformly. | [`ObjectPred.historic`](../../Mtg/Engine/Card/Expr.lean), [`Layers/EvalExprCore.lean`](../../Mtg/Engine/Game/Layers/EvalExprCore.lean) |
| **700.7** | "This [something]" identity reference | **Supported** | Discourse binding resolves `"this [noun]"` / `"that [noun]"` to object identity (`ObjectExpr.this`, `.target`, `.triggerSubject`, `.stepObjects`) without re-checking the noun's type on resolution. | [`DiscourseBind.lean`](../../Mtg/Engine/Card/Parser/DiscourseBind.lean), [`RefObjCore.lean`](../../Mtg/Engine/Card/Parser/RefObjCore.lean) |
| **700.8** | Party (Cleric, Rogue, Warrior, Wizard) | **Partial** | **Supported (full party)**: `PlayerPred.hasFullParty` parses `"you have a full party"` / `"has a full party"` (`ExprConditionGeneral.lean`, `ExprAtoms.lean`) and evaluates exact distinct-creature bipartite matching across Cleric, Rogue, Warrior, and Wizard creatures you control (including multi-type creatures and Changeling, where one creature fills at most one role per 700.8a–b) in `EvalExprCore.lean`. **Gap**: numeric party-size `ValueExpr` (counting 0–4 party members) is not yet modeled. | [`PlayerPred.hasFullParty`](../../Mtg/Engine/Card/Expr.lean), [`EvalExprCore.lean`](../../Mtg/Engine/Game/Layers/EvalExprCore.lean), [`OracleRulingSuites04.lean`](../../Mtg/Engine/OracleRulingSuites04.lean) |
| **700.9** | Modified permanents | **Supported** | `ObjectPred.isModified` and `EventObject.modified` check counters, Equipment (any controller), and controller's own Auras. *(Minor LKI nuance: a transient `isLkiSnapshot` `.live` view checks only counters, whereas `.lki eo` uses `eo.modified \|\| !eo.counters.isEmpty`.)* | [`ObjectPred.isModified`](../../Mtg/Engine/Card/Expr.lean), [`EventObject`](../../Mtg/Engine/Game/Object.lean), [`Game.snapshot`](../../Mtg/Engine/Game/Layers/Snapshot.lean), [`Layers/EvalExprCore.lean`](../../Mtg/Engine/Game/Layers/EvalExprCore.lean) |
| **700.10** | "Activated this turn" | **Supported** | `ObjectHistoryPred.activatedThisTurn`, `GameEvent.isPermanentAbilityActivated`, `GameEvent.permanentWasActivatedThisTurn`, and `Game.wasActivatedThisTurn` track whether a permanent on the battlefield was the source of an activated ability (non-mana, loyalty per CR 606, or activated mana per CR 605.1a / 605.3b) during the current turn, persisting even if the ability is still on the stack, resolved, countered, or fizzled, if the permanent later loses that ability (CR 613.1f), changes types or controllers, or phases out and back in (CR 702.26d), or if the player who activated it leaves the game (CR 800.4a), while excluding prior turns, CR 400.7 new objects after zone changes, CR 114.5 emblems and other non-battlefield activations, triggered abilities (including triggered mana abilities), static abilities, CR 116.2 special actions, CR 707.10 stack copies, Convoke cost tapping, and CR 734.1 reversed activation proposals. Full Oracle parser, canonical `ToOracle` printer, `EvalExpr`, and CR 613 Layer 4–7 support covers official Gatherer *Cut Short* (`"Destroy target planeswalker that was activated this turn or tapped creature."`) as well as singular/plural positive and negated noun-phrase clauses, target/trigger/self conditions, activation restrictions, LKI triggers, and Layer 4/6/7 static abilities. Scoped kernel-checked formal proofs in `Proofs/RulesActivatedThisTurn.lean` cover AST/`ExprFold`/`ExprTransform`/Layer-3 `HasTextChange`, `GameEvent.isPermanentAbilityActivated` across all `RulesEvent`/`CastEvent` cases and non-battlefield exclusions, universal `permanentWasActivatedThisTurn` recurrences and CR 700.10 ability-loss / departed-player / resolved-ability / removed-ability persistence, `Game.wasActivatedThisTurn`, `EvalExpr.evalObjectPredWith` (live, non-battlefield, LKI, and negated), and Layer-4 `evalObjPredL4` / `evalCondL4` contracts; runtime activation-emission and gameplay paths are verified by end-to-end tests in `Tests/ActivatedThisTurn.lean`. | [`ObjectHistoryPred.activatedThisTurn`](../../Mtg/Engine/Card/Expr.lean), [`ExprPrint.lean`](../../Mtg/Engine/Card/ExprPrint.lean), [`ExprNounValue.lean`](../../Mtg/Engine/Card/Parser/ExprNounValue.lean), [`ExprCondition.lean`](../../Mtg/Engine/Card/Parser/ExprCondition.lean), [`ExprConditionGeneral.lean`](../../Mtg/Engine/Card/Parser/ExprConditionGeneral.lean), [`GameEvent.permanentWasActivatedThisTurn`](../../Mtg/Engine/Game/Event/TurnQueries.lean), [`Game.wasActivatedThisTurn`](../../Mtg/Engine/Game/Layers/History.lean), [`EvalExprCore.lean`](../../Mtg/Engine/Game/Layers/EvalExprCore.lean), [`Layer4.lean`](../../Mtg/Engine/Game/Layers/Layer4.lean), [`RulesActivatedThisTurn.lean`](../../Mtg/Engine/Proofs/RulesActivatedThisTurn.lean), [`ActivatedThisTurn.lean`](../../Mtg/Engine/Tests/ActivatedThisTurn.lean) |
| **700.11** | Descended | **Supported** | `EventPattern.descended`, `PlayerMetric.timesDescendedThisTurn`, `EventObject.isPermanentCard`, `GameEvent.isPermanentCardToGraveyardFor`, `GameEvent.timesDescended`, `GameEvent.descended`, `Game.timesDescendedThisTurn`, and `Game.descendedThisTurn` track permanent cards put into a player's graveyard from anywhere during a turn (`ZoneEvent.moved` into `.graveyard p` from a different zone where `!after.token && !after.isCopy && after.types.any CardType.isPermanentType`, covering all six CR 110.4a permanent types, CR 700.11 sentence-4 persistence after cards leave the graveyard, turn-boundary reset, CR 713.8e melded permanent pairs via `meldSplitSecondary`, CR 708.2a / 708.9 face-down permanents revealed as their front-face cards when moving to the graveyard, CR 712.6a MDFC front-face characteristics, CR 716.4 / 721.4 Adventurer & Omen normal characteristics, CR 400.3 ownership vs. control, CR 614.1 / 614.6 replacement exclusions, CR 108.2b / 111.6 token exclusions, CR 108.2 / 707.10 non-card spell-copy exclusions with CR 707.10f for resolving permanent-spell copies becoming tokens, and per-player non-pooled evaluation across multiplayer FFA and CR 810.5 Two-Headed Giant), paired with Oracle parser and canonical `ToOracle` printer support across conditions (`"if you descended this turn"`, `"if you've descended this turn"`, `"if you haven't descended this turn"`, `"if no player/opponent descended this turn"`, `"<who> descended <N> or more times this/last turn"`), modal headers (*Molten Collapse*), player metrics & multipliers (`"the number of times <who> descended this turn"`, `"for each time you/you've descended this turn"`), player filters (`"each player/opponent who descended / didn't descend this turn"`), activation restrictions, and CR 613 Layer 4–7 static abilities (`OracleNorm.lean` continues stripping CR 207.2c `"Descend 4"`/`"Descend 8"`/`"Fathomless descent"` ability words). Scoped kernel-checked formal proofs in `Proofs/RulesDescended.lean` cover AST/`ExprFold`/`ExprTransform`/Layer-3 `HasTextChange`, `EventObject.isPermanentCard` (CR 108.2 / 108.2b / 110.4a / 111.6 / 707.10), `GameEvent.isPermanentCardToGraveyardFor` across all `RulesEvent`/`ZoneEvent` cases and CR 713.8e meld pairs, universal `timesDescended`/`descended` recurrences and CR 700.11 sentence-4 graveyard-exit persistence, `Game.descendedThisTurn`, `EvalExpr.evalPlayerMetricSingleWith`, `EvalExpr.evalEventPatternOnTurnWith` (`.you`, `.opponent`, `.any`), and Layer-4 `matchPlayerFilterL4` / `evalCondL4` contracts; `Movement.lean` arrival/snapshot paths are verified by end-to-end gameplay tests in `Tests/Descended.lean`. | [`EventPattern.descended`](../../Mtg/Engine/Card/Expr.lean), [`PlayerMetric.timesDescendedThisTurn`](../../Mtg/Engine/Card/ExprTypes.lean), [`EventObject.isPermanentCard`](../../Mtg/Engine/Game/Object.lean), [`GameEvent.timesDescended`](../../Mtg/Engine/Game/Event/TurnQueries.lean), [`Game.timesDescendedThisTurn`](../../Mtg/Engine/Game/Layers/History.lean), [`EvalExpr.lean`](../../Mtg/Engine/Game/Layers/EvalExpr.lean), [`Layer4.lean`](../../Mtg/Engine/Game/Layers/Layer4.lean), [`OracleNorm.lean`](../../Mtg/Engine/Card/OracleNorm.lean), [`RulesDescended.lean`](../../Mtg/Engine/Proofs/RulesDescended.lean), [`Descended.lean`](../../Mtg/Engine/Tests/Descended.lean) |
| **700.12** | Outlaw | **Supported** | `ObjectCategory.outlaw` matches permanents, spells, and cards having any of the five outlaw subtypes (Assassin, Mercenary, Pirate, Rogue, or Warlock) across Layer-4 evaluated subtypes (including Changeling) in `EvalExprCore.lean`, with full Oracle parsing (`ExprAtoms.lean`), printing (`ExprPrint.lean`), and OTJ gameplay/ruling coverage (*Shoot the Sheriff*, *Rakish Crew*). | [`ObjectCategory.outlaw`](../../Mtg/Engine/Card/ExprTypes.lean), [`EvalExprCore.lean`](../../Mtg/Engine/Game/Layers/EvalExprCore.lean), [`ExprPrint.lean`](../../Mtg/Engine/Card/ExprPrint.lean), [`OtjOracleTests.lean`](../../Mtg/Engine/OtjOracleTests.lean) |
| **700.13** | Committing a crime | **Supported** | `PlayerEvent.committedCrime`, `PlayerActionTrigger.commitCrime`, `Game.targetsCommitCrime`, and `Game.recordCrimeIfCommitted` emit at most one crime per cast spell, non-mana activated ability, or triggered ability targeting an opponent, a permanent/spell/ability an opponent controls, or a card in an opponent's graveyard (excluding uncast copies, non-graveyard zones such as exile, and target changes per CR 700.13 and Gatherer rulings). | [`PlayerEvent.committedCrime`](../../Mtg/Engine/Game/Event/Rules.lean), [`PlayerActionTrigger.commitCrime`](../../Mtg/Engine/Card/TriggerPattern.lean), [`Game.targetsCommitCrime`](../../Mtg/Engine/Game/Targeting.lean), [`Game.recordCrimeIfCommitted`](../../Mtg/Engine/Game/Triggers.lean) |
| **700.14** | Expend `N` | **Supported** | `PlayerEvent.expended`, `PlayerActionTrigger.expend`, and `GameEvent.spellManaSpentThisTurn` track the running cumulative total of mana a player has spent to cast spells during the turn (including mana spent earlier in the turn and mana spent to cast the permanent itself before it entered, while excluding non-spell mana payments) and emit threshold crossings (`prev < N ≤ new`) once per turn when paying spell mana costs (CR 700.14, e.g., *Hoarder's Overflow*, *Brambleguard Veteran*). | [`PlayerEvent.expended`](../../Mtg/Engine/Game/Event/Rules.lean), [`PlayerActionTrigger.expend`](../../Mtg/Engine/Card/TriggerPattern.lean), [`Casting.lean`](../../Mtg/Engine/Game/Casting.lean), [`TriggerMatch/Patterns.lean`](../../Mtg/Engine/Game/TriggerMatch/Patterns.lean), [`BlbOracleTests.lean`](../../Mtg/Engine/BlbOracleTests.lean) |
| **700.15** | "Enters" shorthand for "enters the battlefield" | **Supported** | Supported across trigger, static, and condition parsers. | [`TriggerGrammar.lean`](../../Mtg/Engine/Card/Parser/TriggerGrammar.lean), [`StaticBoardReplRules.lean`](../../Mtg/Engine/Card/Parser/StaticBoardReplRules.lean) |
| **700.16** | Worthy creatures | **Supported** | `ObjectPred.worthy`, `CardDef.isWorthy`, `TargetDomain.worthyCreatureYouControl`, and Equip Worthy expansion. | [`ObjectPred.worthy`](../../Mtg/Engine/Card/Expr.lean), [`CardDef.isWorthy`](../../Mtg/Engine/Card/CardDef.lean), [`KeywordExpand.lean`](../../Mtg/Engine/Card/KeywordExpand.lean) |
| **700.17** | Facing a dilemma | **Supported** | `PlayerEvent.facedDilemma`, `PlayerActionTrigger.faceDilemma`, `PlayerMetric.dilemmasFacedThisTurn`, emitted when choosing ≥ 1 mode (skipped on 0 modes). | [`PlayerEvent.facedDilemma`](../../Mtg/Engine/Game/Event/Rules.lean), [`PlayerActionTrigger.faceDilemma`](../../Mtg/Engine/Card/TriggerPattern.lean), [`CastSpell.lean`](../../Mtg/Engine/Game/CastSpell.lean), [`ResolutionChoices/Option.lean`](../../Mtg/Engine/Game/ResolutionChoices/Option.lean) |

---

## 701. Keyword Actions

See [`section-701-keyword-actions.md`](./section-701-keyword-actions.md) for the complete rule-by-rule table covering **CR 701.1–701.72**.

---

## 702. Keyword Abilities

See [`section-702-keyword-abilities.md`](./section-702-keyword-abilities.md) for the complete rule-by-rule table covering **CR 702.1–702.196**.

---

## 703. Turn-Based Actions

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **703.1–703.3** | Automatic stackless turn-based actions before priority | **Supported** | Executed by `stepTurnMachineWith` with `EventCause.turnBased`. | [`TurnBasedAction`](../../Mtg/Engine/Game/Object.lean), [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean) |
| **703.4a** | Untap step phasing in/out | **Partial** | `phaseInControlled` phases in active player/team permanents and orphaned departed-controller permanents; automatic phase-out for the *Phasing* keyword is not modeled. | [`Game.phaseInControlled`](../../Mtg/Engine/Game/Phasing.lean), [`Turns.lean`](../../Mtg/Engine/Game/Turns.lean) |
| **703.4b** | Untap step day/night check | **AST / Reserved** | `TurnBasedAction.dayNightCheck` declared in `Object.lean`, never invoked in `Turns.lean`. | [`TurnBasedAction.dayNightCheck`](../../Mtg/Engine/Game/Object.lean) |
| **703.4c** | Untap step untapping | **Partial** | `untapStepPermanents` untaps permanents, handles stun/exert/skip-untap; `mayChooseNotToUntap` is not interactively prompted (see CR 502.3). | [`untapStepPermanents`](../../Mtg/Engine/Game/Turns.lean) |
| **703.4d** | Draw step draw | **Supported** | `Game.draw` with `.turnBased .drawStepDraw`, honoring CR 103.8a–b / 810.6 / CR 616.1 draw replacements. | [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean), [`Game.draw`](../../Mtg/Engine/Game/Library.lean) |
| **703.4e** | Archenemy precombat main scheme | **Not supported** | Archenemy is unmodeled. | — |
| **703.4f** | Precombat main Saga lore counter | **Supported** | `addLoreAfterDrawStep` puts lore counters simultaneously on active-player Sagas. | [`Game.addLoreAfterDrawStep`](../../Mtg/Engine/Game/Triggers.lean), [`Turns.lean`](../../Mtg/Engine/Game/Turns.lean) |
| **703.4g** | Precombat main roll to visit Attractions | **Not supported** | Attractions are unmodeled. | — |
| **703.4h** | Beginning of combat choose defending player | **AST / Reserved** | `TurnBasedAction.chooseDefendingPlayer` declared in `Object.lean`, unused because multiplayer uses Attack Multiple Players (CR 802). | [`TurnBasedAction.chooseDefendingPlayer`](../../Mtg/Engine/Game/Object.lean) |
| **703.4i–m** | Declare attackers, declare blockers, assign & deal combat damage | **Supported** | Driven by `stepTurnMachineWith` and `Combat.lean` / `CombatAssignment.lean`. | [`Combat.lean`](../../Mtg/Engine/Game/Combat.lean), [`CombatAssignment.lean`](../../Mtg/Engine/Game/CombatAssignment.lean) |
| **703.4n** | Cleanup discard to max hand size | **Partial** | `discardToMaxHandSize` runs discard replacements, **but** auto-discards from the back of the hand instead of prompting the active player (see CR 514.1). | [`Game.discardToMaxHandSize`](../../Mtg/Engine/Game/Turns.lean) |
| **703.4p** | Cleanup clear damage & end until-EOT effects | **Supported** | `clearEOT` clears damage and expires cleanup-ending effects simultaneously. | [`Game.clearEOT`](../../Mtg/Engine/Game/Turns.lean) |
| **703.4q** | Empty mana pools at step/phase end | **Supported** | `emptyManaPools` empties pools on step/phase exit (respecting Firebending, `keepUntilEndOfTurn`, and colorless retention). | [`Game.emptyManaPools`](../../Mtg/Engine/Game/Leaving/Permanent.lean) |

---

## 704. State-Based Actions

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **704.1–704.4, 704.7–704.8** | Automatic simultaneous SBA checks & fixpoint before priority, replacement interaction, simultaneous-leave snapshot | **Supported** | `runSingleSbaPassWith` / `finishSbaSweep` / `runSbaFixpointCoreWith` evaluate all candidate sets from a pre-pass snapshot (`preBf`) inside one batch and repeat until fixpoint (CR 704.3 / 704.8). | [`Game.runSingleSbaPassWith`](../../Mtg/Engine/Game/StateBasedActions.lean), [`Game.finishSbaSweep`](../../Mtg/Engine/Game/StateBasedActions.lean), [`Game.runSbaFixpointCoreWith`](../../Mtg/Engine/Game/StateBasedActions.lean) |
| **704.5a–c** | Player loss: ≤ 0 life, empty-library draw, 10+ poison | **Supported** | Handled in `sbaApplyPlayerLosses` honoring `dontLoseForZeroLife`, `cantLoseGame`, and 2HG team rules. | [`sbaApplyPlayerLosses`](../../Mtg/Engine/Game/StateBasedActions.lean) |
| **704.5d–e** | Off-battlefield tokens and off-stack/battlefield copies cease to exist | **Supported** | Handled in `.tokensOutside` and `.copiesOutside` stages (preserving CR 723 exiled preparation copies). | [`Game.finishSbaSweep`](../../Mtg/Engine/Game/StateBasedActions.lean) |
| **704.5f–h** | Creature 0 toughness, lethal damage, deathtouch damage | **Supported** | `0` toughness moves with `.put` (bypasses indestructible/regeneration); lethal and `deathtouchDealtSinceLastSba` destroy with `.destroy`. | [`Game.runSingleSbaPassWith`](../../Mtg/Engine/Game/StateBasedActions.lean), [`Game.deathtouchDealtSinceLastSba`](../../Mtg/Engine/Game/Layers/History.lean) |
| **704.5i** | Zero-loyalty planeswalker | **Supported** | Moves 0-loyalty planeswalkers to owner's graveyard unless `planeswalkersSurviveZeroLoyalty`. | [`Game.runSingleSbaPassWith`](../../Mtg/Engine/Game/StateBasedActions.lean) |
| **704.5j** | Legend rule | **Supported** | APNAP `legendRuleGroups` with interactive `Pending.chooseLegend`, respecting `legendRuleOffThisTurn` and `legendRuleExemptForObject`. *(Minor edge note: see CR 201.2a regarding empty-name `""` face-down legendary permanents.)* | [`Game.legendRuleGroups`](../../Mtg/Engine/Game/StateBasedActions.lean), [`Game.finishSbaSweep`](../../Mtg/Engine/Game/StateBasedActions.lean) |
| **704.5k** | World rule | **AST / Reserved** | `StateBasedAction.worldRule` declared in `Object.lean`, never checked. | [`StateBasedAction.worldRule`](../../Mtg/Engine/Game/Object.lean) |
| **704.5m** | Illegal or unattached Aura | **Supported** | Checks `auraObjCanEnchant` / `auraObjCanEnchantPlayer`, unattaching bestowed Auras back into enchantment creatures per CR 702.103f (`finishSbaSweep`) and moving other illegal Auras to graveyard. | [`Game.runSingleSbaPassWith`](../../Mtg/Engine/Game/StateBasedActions.lean), [`Game.finishSbaSweep`](../../Mtg/Engine/Game/StateBasedActions.lean) |
| **704.5n** | Illegal Equipment or Fortification | **Supported** | Unattaches Equipment and Fortifications attached to illegal permanents (missing, off-battlefield/phased-out, self, non-creature for Equipment, non-land for Fortification, non-land-creature for dual Equipment+Fortification per CR 101.2, or protected hosts per CR 702.16d) or attached to a player (`illegalPlayerAtts` emitting `GameEvent.unattachedFromPlayer` with `.stateBased .illegalEquipmentOrFortification`), leaving them on the battlefield. Scoped kernel-checked SBA candidate-collection (`SbaFortificationSpec`), `runSingleSbaPassWith` sweep-callback congruence, and unattachment-reducer proofs live in `Proofs/RulesFortify.lean`. | [`Game.runSingleSbaPassWith`](../../Mtg/Engine/Game/StateBasedActions.lean), [`Game.finishSbaSweep`](../../Mtg/Engine/Game/StateBasedActions.lean), [`RulesFortify.lean`](../../Mtg/Engine/Proofs/RulesFortify.lean) |
| **704.5p** | Attached battle, creature, or non-Aura/non-Equipment/non-Fortification | **Supported** | Unattaches attached creatures, battles (CR 310.10), and non-Aura/non-Equipment/non-Fortification permanents from both objects (`illegalCreatureAtts`) and players (`illegalPlayerAtts` with `.stateBased .illegalCreatureAttachment`), leaving them on the battlefield. Scoped kernel-checked SBA candidate-collection (`SbaFortificationSpec`), `runSingleSbaPassWith` sweep-callback congruence, and unattachment-reducer proofs live in `Proofs/RulesFortify.lean`. | [`Game.runSingleSbaPassWith`](../../Mtg/Engine/Game/StateBasedActions.lean), [`Game.finishSbaSweep`](../../Mtg/Engine/Game/StateBasedActions.lean), [`RulesFortify.lean`](../../Mtg/Engine/Proofs/RulesFortify.lean) |
| **704.5q** | `+1/+1` and `-1/-1` counter annihilation | **Supported** | Removes matched pairs via `.counterAnnihilation` (`recordRemoveCountersMulti`). | [`Game.finishSbaSweep`](../../Mtg/Engine/Game/StateBasedActions.lean), [`recordRemoveCountersMulti`](../../Mtg/Engine/Game/Leaving/Permanent.lean) |
| **704.5r** | Permanent counter-limit SBA | **Supported** | Removes excess counters down to the tightest active `StaticGameRule.maxCounters` limit (`min` across stacked sources per CR 101.2) via `Game.counterLimitRemovalsOf` and `SbaSweepStage.counterLimit` inside `Game.finishSbaSweep` (immediately after `.counterAnnihilation` so CR 704.5q pair annihilation never under-shoots a `+1/+1` counter limit), emitting `PermanentEvent.counters` removals with `byPlayer = none` and `EventCause.stateBased .counterLimit` (`recordRemoveCountersMulti`), respecting CR 101.2 `cantRemoveCounterFrom` (preventing infinite SBA loops), CR 114.4 emblems vs. CR 113.6 inactive commanders, CR 613.1a/f copies & Layer-6 ability grants/loss, CR 702.26b phasing, CR 708.2a face-down masking, multi-kind simultaneous removal, `limit = 0` cascading to CR 704.5f, and pause-safe SBA resumption (see also CR 122.4 for counter-placement capping, counter-putting cost guards, and CR 122.5 counter-moving limits). Scoped kernel-checked formal proofs live in `Proofs/RulesCounterLimit.lean` (`maxCountersLimitsOf_lookup_eq`, `counterLimitRemovalsOf_mem_iff`, `counterLimitRemovalsOf_cantRemove_blocked`, `status_counterLimit_704_5r`, `status_counterAnnihilation_then_counterLimit_704_5qr`, `applyPermanentCounterEvent_counterLimit_704_5r`, `finishSbaSweep_counterLimit_empty`). | [`Game.counterLimitRemovalsOf`](../../Mtg/Engine/Game/Layers/Layer7.lean), [`Game.finishSbaSweep`](../../Mtg/Engine/Game/StateBasedActions.lean), [`SbaSweepStage.counterLimit`](../../Mtg/Engine/Game/Event/InterpFrames.lean), [`StateBasedAction.counterLimit`](../../Mtg/Engine/Game/Object.lean), [`RulesCounterLimit.lean`](../../Mtg/Engine/Proofs/RulesCounterLimit.lean), [`CounterLimit.lean`](../../Mtg/Engine/Tests/CounterLimit.lean) |
| **704.5s** | Final-chapter Saga sacrifice | **Supported** | Checks `finalChapterNumber` and `sagaChapterPending` before sacrificing. | [`Game.runSingleSbaPassWith`](../../Mtg/Engine/Game/StateBasedActions.lean), [`Game.sagaChapterPending`](../../Mtg/Engine/Game/Layers/CombatQueries.lean) |
| **704.5t–u** | Dungeon completion (t), Space sculptor (u) | **AST / Reserved** | `StateBasedAction.{dungeonCompleted,spaceSculptor}` declared in `Object.lean`, never checked. | [`StateBasedAction`](../../Mtg/Engine/Game/Object.lean) |
| **704.5v–y** | Zero-defense Siege (v) & non-Siege Battle (w); Battle protector reassignment & no-legal-protector SBA (x–y) | **Supported** | `runSingleSbaPassWith` moves zero-defense Sieges with no waiting or stacked triggered ability of that Siege (`!g.siegeTriggeredAbilityPending o.id`, `StateBasedAction.siegeCompleted`, 704.5v), zero-defense non-Siege battles unconditionally (`StateBasedAction.zeroDefenseBattle`, 704.5w), and Sieges with no living opponent protector (`StateBasedAction.illegalBattleProtector`, 704.5x–y / 310.11) to their owners' graveyards; `sbaApplySiegeProtectors` reassigns missing/departed protectors when no creatures are attacking the battle (704.5x via `battleIsBeingAttacked`) and illegal living protectors immediately (704.5y), handling both Sieges (310.12a) and non-Siege battles (310.9a). | [`Game.runSingleSbaPassWith`](../../Mtg/Engine/Game/StateBasedActions.lean), [`sbaApplySiegeProtectors`](../../Mtg/Engine/Game/StateBasedActions.lean), [`Game.siegeTriggeredAbilityPending`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`Game.battleIsBeingAttacked`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`OracleRulingSuites03.lean`](../../Mtg/Engine/OracleRulingSuites03.lean) |
| **704.5z** | Role Aura limit per controller per permanent | **Supported** | `supersededRoles` keeps only the latest-timestamp Role per controller on a permanent. *(Minor attribution quirk: appended to `illegalAuras` so it logs `StateBasedAction.illegalAura` rather than `StateBasedAction.roleLimit`.)* | [`Game.runSingleSbaPassWith`](../../Mtg/Engine/Game/StateBasedActions.lean), [`StateBasedAction.roleLimit`](../../Mtg/Engine/Game/Object.lean) |
| **704.5aa** | Start your engines! speed initialization | **Supported** | `sbaApplyStartYourEngines` sets speed to 1 when a player controls a permanent with Start your engines! and has no speed. | [`sbaApplyStartYourEngines`](../../Mtg/Engine/Game/StateBasedActions.lean) |
| **704.6a–b** | Two-Headed Giant ≤ 0 team life & 15+ team poison | **Supported** | Enforced in `sbaApplyPlayerLosses` (`poisonThreshold := 10 + 5 * (team.size - 1)`). | [`sbaApplyPlayerLosses`](../../Mtg/Engine/Game/StateBasedActions.lean) |
| **704.6c–f** | Commander 21 damage (c), Commander graveyard/exile return (d), Archenemy scheme (e), Planechase phenomenon (f) | **Not supported** | Not implemented in `StateBasedActions.lean` (see CR 901, 903, 904). | — |

---

## 705. Flipping a Coin

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **705.1–705.3** | Flipping a coin, calling/winning a flip, reroll/ignore replacements | **Partial** | `PlayerOp.flipCoin` and `execFlipCoinLoopStep` resolve flips via `Pending.resolveRandom (.chooseIndex 2)` (`Rng` or `--norandom`) and bind `StepOutcome.{headsCount,succeeded}`. **Gaps**: does not emit `GameEvent.randomAction`, has no explicit player heads/tails call step, no dedicated win/lose-a-flip trigger, and no CR 705.3 flip replacement/reroll effects (*Krark's Thumb*). | [`PlayerOp.flipCoin`](../../Mtg/Engine/Card/AbilityTypes.lean), [`execFlipCoinLoopStep`](../../Mtg/Engine/Game/Interpreter/Player.lean), [`Decisions.lean`](../../Mtg/Engine/Game/Decisions.lean) |

---

## 706. Rolling a Die

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **706.1–706.8** | Rolling dice, modifiers, ignoring lowest/highest, result tables, planar die | **Partial** | `PlayerOp.rollDie` and `execRollDieLoopStep` roll `1..sides` (and multi-die odd/even rolls like *Clown Car*) via `Pending.resolveRandom (.chooseIndex effSides)`, binding `StepOutcome.{dieResult,oddCount,evenCount}`. **Gaps**: does not emit `GameEvent.randomAction`, no die-roll modifiers or ignore-lowest/highest (706.2, 706.6), no result tables (706.3), no die-roll triggers, and no planar die (706.7). | [`PlayerOp.rollDie`](../../Mtg/Engine/Card/AbilityTypes.lean), [`execRollDieLoopStep`](../../Mtg/Engine/Game/Interpreter/Player.lean), [`Decisions.lean`](../../Mtg/Engine/Game/Decisions.lean) |

---

## 707. Copying Objects

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **707.1–707.9** | Copiable values, copy chains, face-down copy, enters-as-copy, copy modifications/exceptions | **Partial** | Layer 1a `evalLayer1CopyChain`, `asEntersMayCopy` (`EtbReplacements.lean`), `CopyModification` (`applyCopyModification` in `LkiHelpers.lean`, `finalizeCopyTokenPrinted` in `Tokens.lean`) handle copy chains, P/T overrides stripping P/T CDAs (707.9d), added/removed characteristics and abilities, and copying face-down permanents as 2/2s. **Gaps**: `asEntersMayCopy` supports `.indefinite` and `.untilEndOfTurn` durations; merged/prototype/sticker copiable values are unmodeled. | [`evalLayer1CopyChain`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Game.applyCopyModification`](../../Mtg/Engine/Game/Layers/LkiHelpers.lean), [`Game.applyEtbReplacements`](../../Mtg/Engine/Game/EtbReplacements.lean), [`Tokens.lean`](../../Mtg/Engine/Game/Tokens.lean) |
| **707.10** (707.10a–g) | Copying spells and abilities on the stack (incl. retargeting & permanent spell copies becoming tokens) | **Supported** | `copyStackSpellWithId` / `copySingleStackOrCardCollecting` / `StackObjectEvent.copied` preserve modes, targets, `{X}`, divisions, and skipped slots; `ResolutionChoice.retargetStackObjects` supports optional retargeting (707.10c); permanent spell copies become tokens on entry (707.10f). | [`copyStackSpellWithId`](../../Mtg/Engine/Game/ResolutionEffects.lean), [`Interpreter/Stack.lean`](../../Mtg/Engine/Game/Interpreter/Stack.lean), [`StackObjectEvent.copied`](../../Mtg/Engine/Game/Event/Rules.lean), [`Entering.lean`](../../Mtg/Engine/Game/Entering.lean) |
| **707.11–707.13** | Copying cards in non-stack zones and creating named card copies outside the game | **Supported** | `copySingleStackOrCardCollecting` / `finishCopyAndCastCopies` copy exiled/graveyard/library cards to cast (707.12); `NamedCopyCard` + `StackOp.createNamedCopyAndMayCast` support *Garth One-Eye* (707.13). | [`Interpreter/Stack.lean`](../../Mtg/Engine/Game/Interpreter/Stack.lean), [`NamedCopyCard`](../../Mtg/Engine/Card/AbilityTypes.lean), [`NamedCopyCard.toCardDef`](../../Mtg/Engine/Card/NamedCards.lean) |
| **707.14** | Copying a card from a noted card name (*Magar of the Magic Strings*) | **Not supported** | Not modeled. | — |

---

## 708. Face-Down Spells and Permanents

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **708.1–708.8, 708.10–708.12** | 2/2 colorless nameless characteristics, Morph/Disguise/Manifest/Cloak entry & casting, turning face up special action | **Partial** | `isFaceDownMasked`, `copiableValues`, `mkLayer6InitState`, `evalLayer6SelfPending`, and `objectManaValue` mask battlefield/stack face-down objects as 2/2 nameless colorless MV-0 creatures (with `ward {2}` when `Status.faceDownWard` is set for Disguise/Cloak, preserved across stack copies via `applyStackObjectEvent` and stack-to-battlefield entry in `Movement.lean`); Morph/Disguise face-down cast (including from graveyard/library under clean origin permissions via `canPlayFaceDownFromOrigin`), Manifest/Cloak entry, CR 116.2b turn-face-up special actions (distinguishing ability-stripped Morph/Disguise suppression from Manifest/Cloak printed creature-card mana-cost turning), and CR 701.40g / 701.58g instant/sorcery reveal blocking in `turnPermanentFaceUp` work. **Gap**: no turn-face-down `PermanentOp` instruction (only reducer `PermanentEvent.turnedFaceDown`). | [`Game.isFaceDownMasked`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Game.canCastMorphFaceDown`](../../Mtg/Engine/Game/Casting.lean), [`Game.turnPermanentFaceUp`](../../Mtg/Engine/Game/Casting/Completion.lean), [`Activation.lean`](../../Mtg/Engine/Game/Activation.lean) |
| **708.9** | Revealing face-down permanents/spells when leaving battlefield/stack or at game end | **Not supported** | No automatic `PlayerEvent.revealed` event is emitted when a face-down permanent or spell leaves play or when the game ends. | [`Movement.lean`](../../Mtg/Engine/Game/Movement.lean), [`State/ZoneReducers.lean`](../../Mtg/Engine/Game/State/ZoneReducers.lean) |

---

## 709. Split Cards

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **709.1–709.5** | Split cards, Fuse, Aftermath, Rooms (`unlockDoor`) | **Supported** | Two-half split cards (`SubFaceKind.split` / `//SPLIT//`, `CardDef.leftSplitCardDef`, `CardDef.rightSplitCardDef?`, `CardDef.combinedName`) support combined off-stack mana value & color identity (CR 202.3d / 709.4b), casting the left half (`Action.cast`), right half (`Action.castSplitRight` → `Game.castSpell` with `asSplitRight := true`, including graveyard-only Aftermath halves per CR 702.127a that exile on leaving the stack), or both halves fused from hand (`Action.castFused` → `Game.castSpell` with `asFused := true` / `fusedCardDef?`, CR 702.102), and full-card restoration on leaving the stack. Room split enchantments (CR 709.5a–j, `CardDef.isRoomCard` / `CardDef.roomActiveCardDef` / `CardDef.roomUnlockedNames`) preserve the shared `Enchantment — Room` type line and both halves' copiable values (709.5a–b), track non-copiable `Status.leftDoorUnlocked` / `rightDoorUnlocked` designations (709.5c), grant an unlocked designation on entry only if that half was cast as a spell—leaving direct-to-battlefield entries, clones, and uncast stack spell copies (CR 707.10) with neither designation (709.5d)—remove locked halves' names (CR 201.2a / 709.4a / 709.5 via `Game.effectiveNames` / `EventObject.effectiveNames`, including the Legend Rule and turn-history `.named`), mana costs (yielding mana value `0` when both doors are locked per CR 709.5 / 202.3a in `Game.objectManaValue`), and abilities in Layers 1–7, support sorcery-speed stackless `Action.unlockDoor` (`Game.unlockDoor`, CR 116.2m / 709.5e) honoring door-unlock cost reductions (`Game.unlockDoorManaCost?`), unlock/lock effects (`PermanentOp.changeRoomDoor`, CR 709.5f–g), unlock-time static timestamps (`Game.doorUnlockTimestamp`, matching *Porcelain Gallery*'s Gatherer ruling), `"When you unlock this door"` triggers (709.5h), and Eerie `"whenever you fully unlock a Room"` triggers (709.5i; doors per 709.5j; `Tests/Duskmourn.lean`). | [`SubFaceKind.split`](../../Mtg/Engine/Card/CardDef.lean), [`CardDef.isRoomCard`](../../Mtg/Engine/Card/CardDef.lean), [`Action.castSplitRight`](../../Mtg/Engine/Game/Player.lean), [`Action.castFused`](../../Mtg/Engine/Game/Player.lean), [`Action.unlockDoor`](../../Mtg/Engine/Game/Player.lean), [`Game.unlockDoor`](../../Mtg/Engine/Game/Activation.lean), [`Game.effectiveNames`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Game.doorUnlockTimestamp`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`PermanentOp.changeRoomDoor`](../../Mtg/Engine/Card/AbilityTypes.lean), [`Duskmourn.lean`](../../Mtg/Engine/Tests/Duskmourn.lean) |

---

## 710. Flip Cards

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **710.1–710.5** | Kamigawa flip cards and flipped status | **Not supported** | No flip-half representation on `CardDef` or `flipped` status on `Status`. | — |

---

## 711. Leveler Cards

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **711.1–711.7** | Leveler striated text boxes and level counters | **Supported** | `KeywordAbility.levelUp` (CR 702.87a), `CounterKind.level`, and `parseLevelAndPlaytestBlockStatic?` (`StaticGrammar.lean`, round-tripped in `PrintOracle/Abilities.lean`) parse and evaluate `LEVEL lo-hi` (711.2a) and `LEVEL lo+` (711.2b) striations as level-counter-gated Layer 6 ability grants and Layer 7b `setBasePT` static abilities (`evalLayer7bAux`, e.g., *Transcendent Master*): non-symbol abilities including `level up` remain active at every level-counter count (711.4), fewer than `N1` level counters or off-battlefield zones use the printed uppermost P/T box (`CardDef.power` / `CardDef.toughness`, 711.5–711.6), and Class levels (`Status.classLevel`, CR 717) are tracked independently from `CounterKind.level` (711.7). *(Note: see CR 702.87 for `Deck.keywordColors` omitting `.levelUp` from CR 903.4 Commander color identity.)* | [`KeywordAbility.levelUp`](../../Mtg/Engine/Card/Keywords.lean), [`CounterKind.level`](../../Mtg/Engine/Card/Counter.lean), [`StaticGrammar.lean`](../../Mtg/Engine/Card/Parser/StaticGrammar.lean), [`PrintOracle/Abilities.lean`](../../Mtg/Engine/Card/PrintOracle/Abilities.lean), [`Layers/Layer7.lean`](../../Mtg/Engine/Game/Layers/Layer7.lean), [`Status.classLevel`](../../Mtg/Engine/Game/Status.lean) |

---

## 712. Double-Faced Cards

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **712.1–712.5, 712.7, 712.10–712.16** | DFC structure, DFC transformation, entering back face up, instant/sorcery entry/transform bans, face-down rules, same-object persistence, choosing either face name | **Supported** | `CardDef.otherFace`, `CardDef.isModalDfc`, `splitBackFaceKind` (`//` for TDFCs and `//MDFC//` for MDFCs, CR 712.3), `Status.transformed`, `PermanentEvent.transformed`, `ReplacementEffectKind.entersBackFaceUp`, bidirectional front↔back transformation for double-faced permanents (including MDFCs with permanent faces per CR 712.3 / 701.27a; `Game.cantTransform` restricts only night-entered daybound permanents), CR 701.27g double-transform guards (stack-entry and delayed-trigger creation clocks), CR 712.11a entering-transformed guard keeping non-DFCs in their prior zone while allowing DFCs (including MDFCs with permanent back faces) to enter back face up (`MoveMods.enterTransformed`), instant/sorcery DFC entry/transform blocks (honoring pending `.entersBackFaceUp` so Sorcery-front DFCs such as *Esper Origins // Summon: Esper Maduin* enter transformed while refusing face-up instant/sorcery entry per CR 712.11b / 701.27j or transforming into an instant/sorcery face per CR 701.27e, e.g., *Soporific Springs* cannot transform into *Sink into Stupor*), face-down non-transformation, front-face reversion on leave, double-faced token copies, and `choosableNames` work. | [`CardDef.otherFace`](../../Mtg/Engine/Card/CardDef.lean), [`CardDef.isModalDfc`](../../Mtg/Engine/Card/CardDef.lean), [`splitBackFaceKind`](../../Mtg/Engine/Card/Parser/FrameSplit.lean), [`Game.transformPermanent`](../../Mtg/Engine/Game/ResolutionHelpers.lean), [`Game.cantTransform`](../../Mtg/Engine/Game/Layers/EffectQueries.lean), [`EtbReplacements.lean`](../../Mtg/Engine/Game/EtbReplacements.lean) |
| **712.6** (712.6a–e) | Characteristics of front/back faces by zone (incl. TDFC back-face MV = front face's MV; MDFC back-face MV = back face's MV; copy of back face = `0`) | **Supported** | Front/back printed characteristics swap via `printed` ↔ `otherFace` (preserving `isModalDfc`), back faces use their color indicator, and `Game.nonStackManaValue` / `Game.objectManaValue` / `snapshotManaValue` evaluate transformed nonmodal DFCs and CR 707.8a double-faced tokens from their front face's mana cost (CR 712.6d) while modal DFC back faces have only the characteristics of the face that is up (CR 712.6e, so a land back face with no mana cost has mana value `0` under CR 202.3a) and copies of back faces evaluate to `0` even if the copying object is itself double-faced (`Game.isCopyObject`, CR 202.3b / 712.6d). | [`Game.nonStackManaValue`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Game.objectManaValue`](../../Mtg/Engine/Game/Layers/LkiHelpers.lean), [`Game.isCopyObject`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Game.snapshot`](../../Mtg/Engine/Game/Layers/Snapshot.lean) |
| **712.8–712.9** (712.8a–d) | Casting MDFC/transformed back faces & playing MDFC land back faces | **Partial** | Casting MDFC spell back faces with non-empty mana costs (`modalBackFaceCardDef?`, `canCastBackFace`, `Action.castBackFace`, CR 712.8b) and playing MDFC land back faces (`modalLandBackFaceCardDef?`, `canPlayBackFaceLand`, `Action.playBackFaceLand`, `playBackFaceLandWith`, `playBackFaceLandDuringResolution`, CR 712.9, e.g., MH3 bolt-land MDFCs) are supported. **Gap**: `{0}`/no-cost spell back faces are not detected by `modalBackFaceCardDef?`. | [`Game.canCastBackFace`](../../Mtg/Engine/Game/Casting.lean), [`Game.canPlayBackFaceLand`](../../Mtg/Engine/Game/Casting.lean), [`Action.playBackFaceLand`](../../Mtg/Engine/Game/Player.lean), [`Game.playBackFaceLandWith`](../../Mtg/Engine/Game/LandsAndMana.lean), [`CastSpell.lean`](../../Mtg/Engine/Game/CastSpell.lean), [`Mh3OracleTests.lean`](../../Mtg/Engine/Mh3OracleTests.lean) |

---

## 713. Meld Cards

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **713.1–713.9** | Meld pairs and melded back-face permanents | **Partial** | `NamedMeldCard`, `PermanentOp.meld`, and `GameObject.meldCards` model melded permanents represented by two physical front-face cards (*Fang, Fearless l'Cie* + *Vanille, Cheerful l'Cie* → *Ragnarok, Divine Deliverance*; *Bruna, the Fading Light* + *Gisela, the Broken Blade* → *Brisela, Voice of Nightmares*; *Graf Rats* + *Midnight Scavengers* → *Chittering Host*; *Hanweir Battlements* + *Hanweir Garrison* → *Hanweir, the Writhing Township*), prompting when multiple legal partner permanents exist, enforcing meld-pair validation (tokens and clones remain in exile per 701.42b–c), combined front-face mana value with `0` MV for copies (713.5c / 202.3c via `Game.objectManaValue`), transform/convert immunity (713.1c via `Game.transformPermanent`), and face-up splitting back into both front-face cards via real `ZoneEvent.moved` records in the same leave batch (713.8 via `Movement.lean`, firing dies/LTB triggers once, arrival-zone triggers twice, finding both cards via `followMovedAllToZone` per 713.8c, and counting two moved cards per 713.8e). **Gaps**: only cataloged pairs in `NamedMeldCard` are registered; relative library/graveyard order (713.8a) and relative exile timestamp order (713.8b) are deterministic rather than interactive. | [`NamedMeldCard`](../../Mtg/Engine/Card/NamedCards.lean), [`GameObject.meldCards`](../../Mtg/Engine/Game/Object.lean), [`Interpreter/Permanent.lean`](../../Mtg/Engine/Game/Interpreter/Permanent.lean), [`Game.objectManaValue`](../../Mtg/Engine/Game/Layers/LkiHelpers.lean), [`Movement.lean`](../../Mtg/Engine/Game/Movement.lean), [`OracleRulingSuites10.lean`](../../Mtg/Engine/OracleRulingSuites10.lean), [`OracleRulingSuites03.lean`](../../Mtg/Engine/OracleRulingSuites03.lean) |

---

## 714. Substitute Cards

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **714.1–714.5** | Physical checklist/substitute helper cards | **N/A** | Tabletop opaque-sleeve helper cards; not applicable to a digital engine. | — |

---

## 715. Saga Cards

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **715.1–715.4** | Saga chapter symbols, lore counters on ETB and precombat main, Read Ahead, Layer 6 dynamic chapters, final-chapter sacrifice SBA | **Supported** | Full Saga lifecycle supported across `ParagraphClass.lean`, `TriggeredAbility.sagaChapters`, `entersWithSagaLore` / `entersWithSagaLoreChoice` (715.3a / 702.155a), `addLoreAfterDrawStep` (715.3c), Read Ahead entering-turn chapter-skip matching (`TriggerMatch/Patterns.lean`, 702.155b), Layer 6 `finalChapterNumber` (715.2d), `sagaChapterPending`, and CR 704.5s sacrifice SBA (715.4). | [`TriggeredAbility.sagaChapters`](../../Mtg/Engine/Card/TriggeredAbility.lean), [`Game.finalChapterNumber`](../../Mtg/Engine/Game/Layers/Layer56.lean), [`Game.addLoreAfterDrawStep`](../../Mtg/Engine/Game/Triggers.lean), [`EtbReplacements.lean`](../../Mtg/Engine/Game/EtbReplacements.lean), [`TriggerMatch/Patterns.lean`](../../Mtg/Engine/Game/TriggerMatch/Patterns.lean), [`StateBasedActions.lean`](../../Mtg/Engine/Game/StateBasedActions.lean) |

---

## 716. Adventurer Cards

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **716.1–716.5** | Adventure inset face, casting as Adventure, exiling to play main face (including Adventure Lands), normal characteristics off stack, choosing Adventure name | **Supported** | Full support via `SubFaceKind.adventure`, `splitAdventure` (`//ADV//`), `canCastAdventure`, `resolveAdventureSpell`, `PlayPermission.fromAdventure` (`landsAllowed := true`, `mayPlayLandFromExile` in `Timing.lean` for Adventure Lands such as FIN Towns per CR 716.3d), `CardDef.choosableNames`, and copy-cease handling. | [`SubFaceKind.adventure`](../../Mtg/Engine/Card/CardDef.lean), [`splitAdventure`](../../Mtg/Engine/Card/Parser/FrameSplit.lean), [`Game.canCastAdventure`](../../Mtg/Engine/Game/Casting.lean), [`Game.resolveAdventureSpell`](../../Mtg/Engine/Game/Entering.lean), [`Game.mayPlayLandFromExile`](../../Mtg/Engine/Game/Timing.lean), [`PlayPermissions.lean`](../../Mtg/Engine/Game/Layers/PlayPermissions.lean) |

---

## 717. Class Cards

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **717.1–717.4** | Class level bars, level tracking, level-up activated abilities | **Partial** | **Supported (717.1–717.2b, 717.2d, 717.3–717.4)**: `CardSubtype.«class»`, Level 1 default non-copiable designation (`Status.classLevel`, 717.2b/d), sorcery-speed `{cost}: Level N` activated abilities gated on `classLevel == N - 1` (`AbilityGrammar.lean`), `"When this Class becomes level N"` triggered abilities (`TriggerPattern.becomesDesignation`, `TriggerMatch/Patterns.lean`), and Layer 6 level-gated keyword/activated/triggered/static abilities (`MechanicLabel.classLevel`, `ParagraphClass.lean`, 717.2a), plus always-on top-section abilities (717.3). **Gaps**: `"to gain a Class level"` phrasing (717.2c) is not separately modeled. | [`Status.classLevel`](../../Mtg/Engine/Game/Status.lean), [`MechanicLabel.classLevel`](../../Mtg/Engine/Card/Parser/Lexer.lean), [`AbilityGrammar.lean`](../../Mtg/Engine/Card/Parser/AbilityGrammar.lean), [`ParagraphClass.lean`](../../Mtg/Engine/Card/Parser/ParagraphClass.lean), [`TriggerPattern.becomesDesignation`](../../Mtg/Engine/Card/TriggerPattern.lean) |

---

## 718. Attraction Cards

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **718.1–718.6** | Attraction deck, lit-up numbers, open/visit mechanics | **Not supported** | Only `CardSubtype.attraction` exists in `TypeLine.lean`; listed as a non-goal in [`architecture.md`](../architecture.md#non-goals-unmodeled-cr-subsystems). | [`artifactTypes`](../../Mtg/Engine/TypeLine.lean) |

---

## 719. Prototype Cards

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **719.1–719.5** | Prototype alternative cost/color/P/T box | **Supported** | `KeywordAbility.prototype`, `CardDef.prototypeSpec?` / `CardDef.prototypedCardDef`, `Action.castPrototyped`, `ProposedSpell.asPrototyped`, and `GameObject.unprototypedCard` implement Prototype cards (*Frogmyr Enforcer*): off-stack/off-battlefield objects use unprototyped characteristics (719.4), casting prototyped substitutes the prototype mana cost, color, and base power/toughness on the stack and battlefield while preserving abilities and copiable values (719.3), and leaving the stack or battlefield restores `unprototypedCard` (`Movement.lean` `buildMoveArrival` and `State/ZoneReducers.lean`). | [`KeywordAbility.prototype`](../../Mtg/Engine/Card/Keywords.lean), [`CardDef.prototypedCardDef`](../../Mtg/Engine/Card/CardDef.lean), [`Action.castPrototyped`](../../Mtg/Engine/Game/Player.lean), [`GameObject.unprototypedCard`](../../Mtg/Engine/Game/Object.lean), [`CastSpell.lean`](../../Mtg/Engine/Game/CastSpell.lean), [`buildMoveArrival`](../../Mtg/Engine/Game/Movement.lean), [`State/ZoneReducers.lean`](../../Mtg/Engine/Game/State/ZoneReducers.lean), [`Mh3OracleTests.lean`](../../Mtg/Engine/Mh3OracleTests.lean) |

---

## 720. Case Cards

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **720.1–720.3** (720.3a–c) | Case frame, `To solve —` end-step trigger, `Solved —` designation & abilities | **Supported** | `CardSubtype.«case»`, `PermanentDesignation.solved`, non-copiable `Status.solved` / `EventObject.solved` LKI designation (persisting across control change, phasing, and Layer 6 ability loss until leaving the battlefield), `MechanicLabel.toSolve` (end-step intervening-if trigger setting `.solved`, 720.3a), and `Solved —` **static** (`StaticGrammar.lean`, `ParagraphClass.lean`), **triggered** (`AbilityGrammar.lean`, `TriggerGrammar.lean`, `ManaAbilities/Defs.lean`, `Entering.lean` — including look-back LKI, state, and triggered mana abilities), and **activated** (`AbilityGrammar.lean`, `ManaGrammar.lean` — including activated mana abilities) abilities with canonical `ToOracle` round-trip (`PrintOracle/RuleHelpers.lean`, `PrintOracle/Abilities.lean`). | [`PermanentDesignation.solved`](../../Mtg/Engine/Card/Primitives.lean), [`Status.solved`](../../Mtg/Engine/Game/Status.lean), [`StaticGrammar.lean`](../../Mtg/Engine/Card/Parser/StaticGrammar.lean), [`AbilityGrammar.lean`](../../Mtg/Engine/Card/Parser/AbilityGrammar.lean), [`ParagraphClass.lean`](../../Mtg/Engine/Card/Parser/ParagraphClass.lean), [`ManaAbilities/Defs.lean`](../../Mtg/Engine/Game/ManaAbilities/Defs.lean) |

---

## 721. Omen Cards

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **721.1–721.5** | Omen inset sub-face, casting as Omen, shuffle-on-resolution, and Omen name choices | **Supported** | Full support via `SubFaceKind.omen`, `CardDef.omenFace` / `CardDef.hasOmen`, `splitOmen` (`//OMEN//`), `Action.castOmen`, `Game.canCastOmen`, `Game.castSpell (asOmen := true)`, mid-resolution Omen casting (`castOmenDuringResolution`), `Game.resolveOmenSpell` (moving resolving Omen spells and CR 721.3c–d Omen copies into their owner's library and shuffling during resolution, with copies subsequently ceasing via CR 704.5e state-based actions; moving countered/fizzled Omen spells to graveyard without shuffling; and honoring Flashback/Harmonize leave-stack exile), main-face-only off-stack characteristics, and Omen name legality via `Game.knownCardFaces` / `Game.isNonlandCardName` (e.g., *Dirgur Island Dragon // Skimming Strike*, *Disruptive Stormbrood // Petty Revenge*, *Bloomvine Regent // Claim Territory*). | [`SubFaceKind.omen`](../../Mtg/Engine/Card/CardDef.lean), [`CardDef.omenFace`](../../Mtg/Engine/Card/CardDef.lean), [`splitOmen`](../../Mtg/Engine/Card/Parser/FrameSplit.lean), [`Action.castOmen`](../../Mtg/Engine/Game/Player.lean), [`Game.canCastOmen`](../../Mtg/Engine/Game/Casting.lean), [`Game.resolveOmenSpell`](../../Mtg/Engine/Game/Entering.lean), [`OracleRulingSuites09.lean`](../../Mtg/Engine/OracleRulingSuites09.lean) |

---

## 722. Station Cards

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **722.1–722.4** | Station striated boxes, charge-counter thresholds adding Creature type, abilities, and base P/T | **Supported** | Full support for `SimpleKeyword.station`, `ActivatedAbility.stationAbility`, `parseStationStriationStatic?` (`N+ \| [P/T] ...`), Layer 4 `.creature` addition, Layer 6 ability grants, Layer 7b base P/T, and `crewStationPowerMultiplier`. | [`ActivatedAbility.stationAbility`](../../Mtg/Engine/Card/ActivatedAbility.lean), [`parseStationStriationStatic?`](../../Mtg/Engine/Card/Parser/StaticGrammar.lean), [`StaticAbility.isStationStriationMod`](../../Mtg/Engine/Card/StaticAbility.lean), [`Layers/Layer7.lean`](../../Mtg/Engine/Game/Layers/Layer7.lean) |

---

## 723. Preparation Cards

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **723.1–723.5** | Prepare sub-face (`//PREP//`), `prepared` designation, exiled preparation copies, casting & unpreparing | **Supported** | Full support across `SubFaceKind.prepare`, `splitPrepare`, `PermanentDesignation.prepared`, `Status.prepared`, `createPreparedCopy` / `ensurePreparedCopy`, `becomePrepared` / `unprepare`, CR 704.5e exemption for exiled prepared copies, and token-copy handling. | [`SubFaceKind.prepare`](../../Mtg/Engine/Card/CardDef.lean), [`splitPrepare`](../../Mtg/Engine/Card/Parser/FrameSplit.lean), [`createPreparedCopy`](../../Mtg/Engine/Game/Allocation.lean), [`Game.becomePrepared`](../../Mtg/Engine/Game/Movement.lean), [`StateBasedActions.lean`](../../Mtg/Engine/Game/StateBasedActions.lean) |

---

## 724. Controlling Another Player

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **724.1–724.9** | Turn-long and limited-duration player control (*Opposition Agent*), visibility, choices, concession prohibition | **Partial** | **Supported**: `PlayerRule.controlsPlayer` (both turn-long and combat-phase-only windows), `setPlayerControl`, `hasTurnAfterBegunSince` next-turn expiry, `controllingPlayerOf?` (latest-wins + 2HG teammate propagation), `decidesFor`, `canSeeAs`, `visibleHand`, `canConcedeAs` (724.6 concession stays with controlled player), `searchControllerOverride?` (*Opposition Agent*, 724.2), `canSeeSearch`, `canSeeScry` (and `redactLogLine` for scry/surveil/fateseal library puts), and departure expiry. **Gaps**: (1) `Demo/Render.lean` `canSeeZoneFaces` checks `viewer == p` for hands and cards outside the game (and `redactLogLine` checks `pl.id != viewer` for draws) without consulting `controllingPlayerOf?` (724.4 UI gap); (2) `canChooseOutsideGame` (724.5b) is not enforced inside `.outsideTheGame` resolution in `Interpreter/Player.lean`. | [`PlayerRule.controlsPlayer`](../../Mtg/Engine/Game/Event/Specs.lean), [`Game.controllingPlayerOf?`](../../Mtg/Engine/Game/Layers/ReplacementLoop.lean), [`Game.canConcedeAs`](../../Mtg/Engine/Game/Layers/ReplacementLoop.lean), [`Game.canChooseOutsideGame`](../../Mtg/Engine/Game/Layers/ReplacementLoop.lean), [`LibrarySearch.lean`](../../Mtg/Engine/Game/LibrarySearch.lean), [`Mtg/Demo/Render.lean`](../../Mtg/Demo/Render.lean) |

---

## 725. Ending Turns and Phases

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **725.1** (725.1a–f) | Ending the turn | **Supported** | `execTurn` / `endTurnContinue` clear waiting triggers and remaining resolution frames, exile the stack, run SBAs, remove from combat, expire phase/step/until-EOC effects, empty mana pools, and jump to `.cleanup`. | [`TurnOp.endTurn`](../../Mtg/Engine/Card/AbilityTypes.lean), [`Interpreter/DamageLife.lean`](../../Mtg/Engine/Game/Interpreter/DamageLife.lean) |
| **725.2** (725.2a–g) | Ending the combat phase | **Supported** | Four-stage pause-safe `endCombatPhaseContinue` (`EndCombatPhaseStage`: `exileStack` → `afterSba` → `afterCombatExpiry` → `afterPhaseBegin`), no-oping outside combat (725.2g). | [`TurnOp.endPhase`](../../Mtg/Engine/Card/AbilityTypes.lean), [`EndCombatPhaseStage`](../../Mtg/Engine/Game/Event/InterpFrames.lean), [`endCombatPhaseContinue`](../../Mtg/Engine/Game/Interpreter/DamageLife.lean) |

---

## 726. The Monarch

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **726.1–726.5** | Monarch designation, end-step draw & combat-damage takeover triggers, succession on leave | **Supported** | `Player.isMonarch`, `PlayerEvent.becameMonarch`, both CR 726.2 inherent triggers (`matchBuiltinAndDelayedTriggers`), CR 726.4 leave-game succession (`playerLeavesGameCoreWith`), and Monarch-triggered linked-exile return (`returnExiledOnOpponentMonarchLoop`). | [`Player.isMonarch`](../../Mtg/Engine/Game/Player.lean), [`PlayerEvent.becameMonarch`](../../Mtg/Engine/Game/Event/Rules.lean), [`TriggerMatch/Match.lean`](../../Mtg/Engine/Game/TriggerMatch/Match.lean), [`Leaving/PlayerLeave.lean`](../../Mtg/Engine/Game/Leaving/PlayerLeave.lean) |

---

## 727. The Initiative

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **727.1–727.5** | The Initiative designation and Undercity dungeon progression | **Not supported** | Intentionally unmodeled (see [`architecture.md`](../architecture.md#non-goals-unmodeled-cr-subsystems)). | — |

---

## 728. Restarting the Game

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **728.1–728.7** | Restarting the game (*Karn Liberated*) | **Not supported** | No game-restart mechanism exists. | — |

---

## 729. Rad Counters

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **729.1** (729.1a) | Rad counters and precombat-main mill/life-loss trigger | **Supported** | `CounterKind.rad` player counter with the CR 729.1 inherent precombat-main-phase triggered ability queued in `matchBuiltinAndDelayedTriggers` (`TriggerMatch/Match.lean`), dispatched via `PlayerOp.resolveRadiation` in `Game.execPlayer` (`Interpreter/Player.lean`), and completed by `Game.runRadMillFollowUp` (`ResolutionHelpers.lean` / `WorkStep.finishRadMill` in `Continuations.lean`): mills cards equal to the active player's rad counters in a single batch, removes 1 rad counter per nonland card milled, and loses 1 life per nonland card milled as life loss from radiation (CR 729.1a, honoring life-loss replacements such as *Strong, the Brutish Thespian* via `Game.playerGainsLifeFromRadiation`). | [`CounterKind.rad`](../../Mtg/Engine/Card/Counter.lean), [`PlayerOp.resolveRadiation`](../../Mtg/Engine/Card/AbilityTypes.lean), [`TriggerMatch/Match.lean`](../../Mtg/Engine/Game/TriggerMatch/Match.lean), [`Game.execPlayer`](../../Mtg/Engine/Game/Interpreter/Player.lean), [`Game.runRadMillFollowUp`](../../Mtg/Engine/Game/ResolutionHelpers.lean), [`Game.playerGainsLifeFromRadiation`](../../Mtg/Engine/Game/Layers/Layer7.lean), [`PipOracleTests.lean`](../../Mtg/Engine/PipOracleTests.lean) |

---

## 730. Subgames

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **730.1–730.6** | *Shahrazad*-style nested subgames | **Not supported** | No nested subgame stack exists. | — |

---

## 731. Merging with Permanents

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **731.1–731.3** | Mutate merged-permanent stacks | **Partial** | `MergedComponent` / `GameObject.mergedUnder` component stack on permanents, Layer 1a copiable-value merge with underlying printed abilities (`GameRule.mergedPermanent` / `Game.unmaskedCopiableValues` in `Layers/Layer13.lean`), topmost-component token status including resolving copies of mutating creature spells (CR 707.10f / 731.2d via `OptionChoiceKind.mutateOverOrUnder` in `ResolutionChoices/Option.lean`), `PermanentEvent.mutated` / `TriggerPattern.mutates`, zone-change splitting of all merged components into separate objects in the same leave batch (CR 731.3c in `Movement.lean`), and CR 731.3e card-only graveyard replacement routing (`replaceMergedCardComponent` in `Movement.lean`, applying card-only replacements like *Leyline of the Void* / *Dauthi Voidwalker* to all components including tokens when the merged permanent is not a token, and individually to card components while token components move normally when the merged permanent is a token). **Gaps**: relative library/graveyard order (731.3a) and relative exile timestamp order (731.3b) are deterministic rather than interactive. | [`MergedComponent`](../../Mtg/Engine/Game/Object.lean), [`GameObject.mergedUnder`](../../Mtg/Engine/Game/Object.lean), [`GameRule.mergedPermanent`](../../Mtg/Engine/Game/Event/Specs.lean), [`PermanentEvent.mutated`](../../Mtg/Engine/Game/Event/Rules.lean), [`TriggerPattern.mutates`](../../Mtg/Engine/Card/TriggerPattern.lean), [`OptionChoiceKind.mutateOverOrUnder`](../../Mtg/Engine/Game/Pending.lean), [`Game.unmaskedCopiableValues`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Movement.lean`](../../Mtg/Engine/Game/Movement.lean), [`ResolutionChoices/Option.lean`](../../Mtg/Engine/Game/ResolutionChoices/Option.lean), [`PipOracleTests.lean`](../../Mtg/Engine/PipOracleTests.lean) |

---

## 732. Day and Night

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **732.1–732.2** | Day/night game designation & automatic untap-step transitions | **AST / Reserved** | `CoreGameState.isNight`, `Condition.isNight`, `TurnEvent.dayNightChanged`, `TurnBasedAction.dayNightCheck`, and daybound ETB inspection exist, but automatic day/night initialization, untap-step 0/2-spell transitions, and automatic daybound/nightbound transformations are intentionally unmodeled (see [`architecture.md`](../architecture.md#non-goals-unmodeled-cr-subsystems)). | [`CoreGameState.isNight`](../../Mtg/Engine/Game/State/Core.lean), [`Condition.isNight`](../../Mtg/Engine/Card/Expr.lean), [`TurnEvent.dayNightChanged`](../../Mtg/Engine/Game/Event/Rules.lean), [`TurnBasedAction.dayNightCheck`](../../Mtg/Engine/Game/Object.lean) |

---

## 733. Taking Shortcuts

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **733.1–733.6** | Rules-level loop shortcut proposals and interruption points | **Not supported** | `Mtg/Demo/Shortcuts.lean` (`applyPassUntil`, `shouldAutoPass`) provides console UI pass-until convenience commands that expand to primitive passes; rules-level `N`-iteration action-loop shortcut negotiation and general mandatory-loop detection (733.4) are not modeled. | [`Mtg/Demo/Shortcuts.lean`](../../Mtg/Demo/Shortcuts.lean) |

---

## 734. Handling Illegal Actions

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **734.1–734.2** | Reversing illegal proposals while preserving irreversible library/randomness/departure events | **Supported** | Delimited `ProposalCheckpoint` / `TaskFrame.proposalScope` capture and reversal (`restoreProposalCheckpoint`, `reverseToProposalCheckpointCore?With`, `ProposalReversal/{Remap,ControlCleanup,Replay}.lean`) unwind illegal casts, activations, and face-up proposals while replaying whole irreversible CR 734.1 mana abilities, upstream dependencies, and mid-proposal player departures. | [`ProposalCheckpoint`](../../Mtg/Engine/Game/State/Core.lean), [`restoreProposalCheckpoint`](../../Mtg/Engine/Game/Layers/ProposalCheckpoint.lean), [`ProposalReversal.lean`](../../Mtg/Engine/Game/ProposalReversal.lean), [`ProposalReversal/Remap.lean`](../../Mtg/Engine/Game/ProposalReversal/Remap.lean), [`ProposalReversal/Replay.lean`](../../Mtg/Engine/Game/ProposalReversal/Replay.lean), [`ProposalReversal/ControlCleanup.lean`](../../Mtg/Engine/Game/ProposalReversal/ControlCleanup.lean) |
