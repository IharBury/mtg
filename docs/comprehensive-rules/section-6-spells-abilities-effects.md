# Comprehensive Rules Support — Section 6: Spells, Abilities, and Effects (CR 600–616)

Rule-by-rule support audit for **Section 6: Spells, Abilities, and Effects** of the *Magic: The Gathering* Comprehensive Rules **effective 6 November 2026** (pinned in [`Rules.effectiveDate`](../../Mtg/Engine/Rules.lean)).

See [`comprehensive-rules.md`](../comprehensive-rules.md) for the support-status legend, full section index, and cross-cutting gap summary.

---

## 600. General

*(CR 600 has no numbered rules; it introduces the Section 6 spell, ability, and effect rules.)*

- **Status**: **Supported** — unified AST and runtime architecture across [`Ability.lean`](../../Mtg/Engine/Card/Ability.lean), [`Event/Specs.lean`](../../Mtg/Engine/Game/Event/Specs.lean), and [`Interpreter.lean`](../../Mtg/Engine/Game/Interpreter.lean).

---

## 601. Casting Spells

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **601.1** (601.1a) | Terminology ("cast" vs. legacy "play") | **Supported** | Play-permission and parser layers distinguish casting spells from playing lands (`landsAllowed`). | [`Timing.lean`](../../Mtg/Engine/Game/Timing.lean) |
| **601.2a** | Propose casting and move card/copy to stack | **Supported** | `beginSpellProposalWith` opens a CR 734.1 `proposalScope` checkpoint and moves the spell onto `.stack` (`GameEvent.proposed`). | [`Game.beginSpellProposalWith`](../../Mtg/Engine/Game/ProposalResume.lean), [`CastSpell.lean`](../../Mtg/Engine/Game/CastSpell.lean) |
| **601.2b** | Announce modes, splice, alternative/additional costs, X, hybrid, Phyrexian | **Partial** | **Supported**: modes (incl. Spree, Escalate, Entwine), `{X}`, Morph, Impending, Flashback, Escape, Mayhem, Evoke, Overload, Web-slinging, Sneak, Beam me up, Miracle, static alt costs, Kicker/Multikicker/Squad/Replicate/Casualty/Gift/Teamwork, additional sacrifice/discard/behold, and interactive Phyrexian mana payment. **Gaps**: (1) **Splice** (CR 702.47) is not supported; (2) **Hybrid / twobrid** mana symbols are resolved automatically by `ManaPool.payUnits?` / `ManaSolver` rather than announced at 601.2b; (3) **Phyrexian** `{C/P}` life-vs.-mana choices are prompted in `finalizeProposalPaymentWith` (after targets/601.2f rather than strictly at 601.2b). | [`Game.advanceProposalWindowWith`](../../Mtg/Engine/Game/ProposalResume.lean), [`CastSpell.lean`](../../Mtg/Engine/Game/CastSpell.lean), [`CastExtras.lean`](../../Mtg/Engine/Game/CastExtras.lean), [`Mana.lean`](../../Mtg/Engine/Mana.lean) |
| **601.2c–d** | Announce targets and divide/distribute effects | **Supported** | Multi-slot / same-word targeting (`announceTargetChoices`, `TargetSpec`, `GroupTargetConstraint`, `CrossSlotConstraint`) and unified `DivisionKind.{damage,counters}` distribution. | [`Game.announceTargetChoices`](../../Mtg/Engine/Game/CastSpell.lean), [`SpellTargets.lean`](../../Mtg/Engine/Game/SpellTargets.lean), [`Targeting.lean`](../../Mtg/Engine/Game/Targeting.lean) |
| **601.2e** | Legality check & illegal-proposal reversal | **Supported** | Full CR 734.1 checkpoint reversal (`reverseProposedSpellCore?With`, `ProposalReversal/*`) unwinding illegal proposals while preserving irreversible library/departure actions. | [`Casting/Completion.lean`](../../Mtg/Engine/Game/Casting/Completion.lean), [`ProposalReversal.lean`](../../Mtg/Engine/Game/ProposalReversal.lean) |
| **601.2f** | Determining total cost | **Partial** | `ProposedSpell.effectiveFaceAndCost`, `Game.playManaCost`, and `lockInTargetCostReduction` apply base/alternative costs + increases/additional costs − reductions (affinity, generic, colored, target-based). **Gap**: step-4 minimum-cost / cost-setting effects (e.g., *Trinisphere*) have no `CostModification` constructor or pass in `playManaCost`. | [`ProposedSpell.effectiveFaceAndCost`](../../Mtg/Engine/Game/Casting.lean), [`Game.playManaCost`](../../Mtg/Engine/Game/Costs.lean), [`Game.lockInTargetCostReduction`](../../Mtg/Engine/Game/Casting.lean) |
| **601.2g** | Activating mana abilities | **Supported** | `Pending.activateManaAbilities`, `canActivateManaAbility`, Assist mana window (CR 702.132a), Convoke, Improvise, and Delve. | [`ManaAbilities.lean`](../../Mtg/Engine/Game/ManaAbilities.lean), [`ProposalResume.lean`](../../Mtg/Engine/Game/ProposalResume.lean), [`PriorityActions.lean`](../../Mtg/Engine/Game/PriorityActions.lean) |
| **601.2h** | Paying total cost | **Partial** | Pays mana and non-mana costs (`payAndFinishProposedSpellWith`, `finishProposedSpellCostsWith`, `payCostPickWith`), respecting CR 601.2h non-random ordering. **Gap**: non-mana costs run in a fixed stage sequence (`ProposedSpellCostStage`) rather than allowing arbitrary caster-chosen payment order. | [`ProposalResume.lean`](../../Mtg/Engine/Game/ProposalResume.lean), [`Casting/Completion.lean`](../../Mtg/Engine/Game/Casting/Completion.lean), [`PriorityActions.lean`](../../Mtg/Engine/Game/PriorityActions.lean) |
| **601.2i** | Spell becomes cast & triggers fire | **Supported** | `becomeCastWith` emits `CastEvent.spellCast`, queues cast triggers (`putCastTriggersOnStack`), and returns priority. | [`Casting/Completion.lean`](../../Mtg/Engine/Game/Casting/Completion.lean), [`Entering.lean`](../../Mtg/Engine/Game/Entering.lean) |
| **601.3–601.6, 601.8** | Cast permissions/restrictions, mid-proposal immutability, uncastable reversal, cost changes don't affect stack | **Supported** | `selectPlayPermission?`, `timingAllowsCast`, `castRestrictionError?`, `spellNameForbidden`, `spellCastRuleForbiddenError?`, CR 734.1 reversal, and cast-time cost locking. | [`Timing.lean`](../../Mtg/Engine/Game/Timing.lean), [`Casting.lean`](../../Mtg/Engine/Game/Casting.lean), [`CastSpell.lean`](../../Mtg/Engine/Game/CastSpell.lean) |
| **601.7** (601.7a–b) | Opponent choosing modes/targets/costs during spell casting | **Partial** | Supported for Assist (CR 702.132) and villainous/opponent resolution choices; rare cards where an opponent chooses a spell's targets during CR 601.2c are not separately modeled. | [`ProposalResume.lean`](../../Mtg/Engine/Game/ProposalResume.lean) |

---

## 602. Activating Activated Abilities

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **602.1–602.4** | Format (`Cost: Effect`), putting on stack, CR 601.2 proposal reuse, timing restrictions | **Partial** | `validateActivation`, `canActivate`, `activateAbility`, `validateActivationZone` (battlefield, hand, graveyard, exile), `validateActivationRules` (sorcery/loyalty/boast/exhaust/power-up/turn-limit/lifetime-limit/condition/`anyPlayerCanActivate`), and CR 602.2b cost payment via `beginActivationPaymentWith` / `payActivationExtraCostsWith`. **Gaps**: inherits the CR 601.2b/2f/2h caveats (automatic hybrid solver, fixed non-mana payment order, no cost-setting floor) and `validateActivationZone` rejects `.command`/`.stack`/`.library` (see CR 113.6 / 114.4). | [`Activation.lean`](../../Mtg/Engine/Game/Activation.lean), [`ManaAbilities/PlainTap.lean`](../../Mtg/Engine/Game/ManaAbilities/PlainTap.lean), [`Casting/Completion.lean`](../../Mtg/Engine/Game/Casting/Completion.lean), [`ProposalResume.lean`](../../Mtg/Engine/Game/ProposalResume.lean) |
| **602.5** (602.5a–e) | Activation restrictions (summoning sickness `{T}`/`{Q}`, once-per-turn, only-as-sorcery, opponent-only) | **Partial** | Enforces `{T}` summoning sickness (`hasSummoningSickness`, `activatesAsThoughHaste`), `turnLimit?`, `lifetimeLimit?`, `ActivationTiming`, and `cantActivateAbilities*`. **Gap (602.5a)**: `{Q}` untap-symbol (`CostItem.untapSelf`) summoning-sickness / tapped checks and untap execution are not implemented. | [`Activation.lean`](../../Mtg/Engine/Game/Activation.lean), [`ManaAbilities/PlainTap.lean`](../../Mtg/Engine/Game/ManaAbilities/PlainTap.lean), [`CostItem.untapSelf`](../../Mtg/Engine/Card/Cost.lean) |

---

## 603. Handling Triggered Abilities

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **603.1–603.2** (603.2a–g) | Trigger words (`When`/`Whenever`/`At`), event matching, batching, extra triggers (`extraTriggerCopies`), tapping/untapping | **Supported** | `TriggerWord`, `TriggerPattern`, `BatchGrouping`, `TriggerLimit`, `extraTriggerCopies` (603.2d), and `becomeTapped` (603.2e). | [`TriggerPattern.lean`](../../Mtg/Engine/Card/TriggerPattern.lean), [`TriggerMatch/Patterns.lean`](../../Mtg/Engine/Game/TriggerMatch/Patterns.lean), [`TriggerMatch/Match.lean`](../../Mtg/Engine/Game/TriggerMatch/Match.lean) |
| **603.3** (603.3a–d) | APNAP trigger stacking, player ordering, modes, targets, targetless removal | **Supported** | `stepReceivePriority` stacks waiting triggers in APNAP order with per-player ordering (`Pending.chooseTriggerToStack`), modal selection (`beginTriggerModeChoice`, `GameRuleKind.noLegalMode`), and CR 603.3d removal when no legal targets exist (`putTriggerOrFizzle`). | [`Entering.lean`](../../Mtg/Engine/Game/Entering.lean), [`Triggers.lean`](../../Mtg/Engine/Game/Triggers.lean), [`TriggeredAbilities.lean`](../../Mtg/Engine/Game/TriggeredAbilities.lean) |
| **603.4** | Intervening `"if"` clause | **Supported** | Checked at trigger time (`triggerConditionHolds` in `TriggerMatch/Patterns.lean`) and rechecked at resolution (`triggerInterveningHolds` in `ResolutionEffects.lean`, emitting `StackObjectEvent.removedOnResolution`). | [`triggerConditionHolds`](../../Mtg/Engine/Game/TriggerMatch/Patterns.lean), [`triggerInterveningHolds`](../../Mtg/Engine/Game/ResolutionEffects.lean), [`SpellResolution.lean`](../../Mtg/Engine/Game/SpellResolution.lean) |
| **603.5–603.6** (603.6a–d) | Trigger resolution, ETB/LTB/static-enters distinctions, `suppressEnteringTriggers` | **Supported** | ETB triggers evaluate `post` state and respect `suppressEnteringTriggers` (*Torpor Orb* / *Elesh Norn*); LTB triggers evaluate `pre` state; static ETB replacements evaluate before entry (603.6d). | [`TriggerMatch/Match.lean`](../../Mtg/Engine/Game/TriggerMatch/Match.lean), [`EtbReplacements.lean`](../../Mtg/Engine/Game/EtbReplacements.lean) |
| **603.7** (603.7a–g) | Delayed triggered abilities | **Supported** | `DelayedTrigger` / `DelayedTriggerKind` (including general pattern-driven `.generic` with `DelayedTriggerExpiry`, captured targets, and `stepEnv`), one-shot consumption (`DelayedTriggerEvent.consumed`), and CR 400.7c/e one-hop follow. | [`DelayedTrigger`](../../Mtg/Engine/Game/Object.lean), [`Interpreter/InstallEffect.lean`](../../Mtg/Engine/Game/Interpreter/InstallEffect.lean), [`TriggerMatch/Match.lean`](../../Mtg/Engine/Game/TriggerMatch/Match.lean), [`SpellResolution.lean`](../../Mtg/Engine/Game/SpellResolution.lean) |
| **603.8** | State-triggered abilities | **Partial** | `TriggerPattern.stateCondition` + `Game.queueStateTriggers` (invoked before priority in `Entering.lean`) trigger when the condition holds and suppress re-triggering while already waiting or on the stack. **Gap**: `queueStateTriggers` scans only `g.battlefield` (non-battlefield state triggers are not scanned). | [`TriggerPattern.stateCondition`](../../Mtg/Engine/Card/TriggerPattern.lean), [`Game.queueStateTriggers`](../../Mtg/Engine/Game/Entering.lean) |
| **603.9** | Triggered abilities of instants/sorceries (rare; e.g., Foretell/Miracle/Storm) | **Supported** | Zone-specific `activeZones` (`.stack`, `.hand`, `.exile`, `.graveyard`) handle cast/draw/exile triggers on instants and sorceries (Storm, Replicate, Miracle, Suspend, Demonstrate). | [`TriggerMatch/Match.lean`](../../Mtg/Engine/Game/TriggerMatch/Match.lean), [`KeywordExpand.lean`](../../Mtg/Engine/Card/KeywordExpand.lean) |
| **603.10** (603.10a–g) | Look-back triggers | **Partial** | Two-pass `matchTriggers` gated on `TriggerPattern.usesLookBack` supports **603.10a** (LTB/dies/sacrifice/leaves graveyard/public-to-hand-or-library), **603.10b** (phases out), **603.10c** (becomes unattached), **603.10d** (control lost), **603.10e** (spell countered), and **603.10f** (player loses). **Not supported**: **603.10g** (planeswalking away — Planechase unmodeled). | [`TriggerPattern.usesLookBack`](../../Mtg/Engine/Card/TriggerPattern.lean), [`TriggerMatch/Match.lean`](../../Mtg/Engine/Game/TriggerMatch/Match.lean) |
| **603.11** | Triggers on events replaced out of existence | **Supported** | Under CR 614.6, replaced events are never recorded in `Game.events`, so triggers watching the original event never fire. | [`Movement.lean`](../../Mtg/Engine/Game/Movement.lean), [`TriggerMatch/Batch.lean`](../../Mtg/Engine/Game/TriggerMatch/Batch.lean) |
| **603.12** | Reflexive triggered abilities (`"When you do"`) | **Supported** | `Instruction.queueReflexiveTrigger`, `putReflexiveTrigger`, `recordReflexiveTrigger`, and `StackTriggerSpec.isReflexive` (bypassing intervening-if recheck on resolution). | [`Instruction.queueReflexiveTrigger`](../../Mtg/Engine/Card/Ability.lean), [`mkReflexiveWhenYouDo`](../../Mtg/Engine/Card/Parser/DiscourseBind.lean), [`TriggerMatch/Batch.lean`](../../Mtg/Engine/Game/TriggerMatch/Batch.lean) |

---

## 604. Handling Static Abilities

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **604.1–604.2, 604.4–604.7** | Continuous evaluation, Aura/Equipment statics, stack/cast-zone statics, no LKI for statics | **Supported** | Stratified `StaticAbility` applies continuously on battlefield permanents and command emblems (`battlefieldAndEmblems`), stack/cast-zone cost modifiers and self-replacements, Aura/Equipment host statics, and live-only state queries (604.7). | [`StaticAbility`](../../Mtg/Engine/Card/Ability.lean), [`StaticAbility.lean`](../../Mtg/Engine/Card/StaticAbility.lean), [`Layers/Layer4.lean`](../../Mtg/Engine/Game/Layers/Layer4.lean), [`Layers/Layer6.lean`](../../Mtg/Engine/Game/Layers/Layer6.lean), [`Layers/Layer7.lean`](../../Mtg/Engine/Game/Layers/Layer7.lean) |
| **604.3** (604.3a) | Characteristic-defining abilities (CDAs) in all zones | **Supported** | `CdaSpec` (`.setPT`, `.setTypes`, `.allCreatureTypes`, `.setColors`) functions in all zones (`evalLayer4NonBattlefield`, `baseColorsL5`, `cdaBasePTAux`) and applies first in its layer per CR 613.3. | [`CdaSpec`](../../Mtg/Engine/Card/AbilityTypes.lean), [`evalLayer4NonBattlefield`](../../Mtg/Engine/Game/Layers/Layer4.lean), [`Game.cdaBasePT`](../../Mtg/Engine/Game/Layers/Layer7.lean) |

---

## 605. Mana Abilities

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **605.1** (605.1a–b) | Activated and triggered mana-ability criteria (incl. Nov 2026 library-move exclusion) | **Supported** | `ActivatedAbility.isManaAbility` enforces all four CR 605.1a criteria (no targets, could add mana, not loyalty, neither cost nor effect moves cards to/from a library); `TriggeredAbility.isManaAbility` enforces all three CR 605.1b criteria. | [`ActivatedAbility.isManaAbility`](../../Mtg/Engine/Card/ActivatedAbility.lean), [`TriggeredAbility.isManaAbility`](../../Mtg/Engine/Card/Trigger.lean) |
| **605.2–605.3, 605.5** | Stackless resolution, priority & cost-payment windows, CR 734.1 reversal | **Supported** | `activateManaAbilityWith` / `tapForManaWith` / `canActivateManaAbility` resolve immediately without using the stack, work during priority and mana-payment windows, and participate in CR 734.1 proposal scopes. | [`ManaAbilities.lean`](../../Mtg/Engine/Game/ManaAbilities.lean), [`ManaAbilities/Defs.lean`](../../Mtg/Engine/Game/ManaAbilities/Defs.lean), [`ManaAbilities/PlainTap.lean`](../../Mtg/Engine/Game/ManaAbilities/PlainTap.lean) |
| **605.4** (605.4a) | Triggered mana abilities resolving immediately without the stack | **Partial** | `triggeredTapForManaUnits`, `applyTriggeredTapForMana`, and `finishManaAbilityMountainTrigger` resolve `{T}`-triggered mana abilities stacklessly. **Gaps**: does not fire stacklessly for non-tap activated mana abilities or `PlayerActionTrigger.manaAdded`, and `triggeredTapForManaUnits` auto-picks the first branch of `.oneOf`/`.combination` without interactive color choice or non-mana side effects. | [`triggeredTapForManaUnits`](../../Mtg/Engine/Game/ManaAbilities/Defs.lean), [`applyTriggeredTapForMana`](../../Mtg/Engine/Game/ManaAbilities.lean) |

---

## 606. Loyalty Abilities

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **606.1–606.6** | Loyalty cost identification, once-per-turn sorcery-speed activation, cost sufficiency, loyalty netting | **Supported** | `ActivatedAbility.isLoyaltyAbility`, `CostSpec.netLoyaltyDelta` (606.5), `loyaltyActivatedThisTurn`, sorcery-speed check with instant-speed overrides (`mayActivateLoyaltyAtInstantSpeed`), loyalty cost application (606.4), negative-loyalty counter sufficiency check (606.6), and `loyaltyAbilitiesForbidden`. | [`ActivatedAbility.isLoyaltyAbility`](../../Mtg/Engine/Card/ActivatedAbility.lean), [`CostSpec.netLoyaltyDelta`](../../Mtg/Engine/Card/Cost.lean), [`Game.validateActivation`](../../Mtg/Engine/Game/Activation.lean), [`Game.payLoyaltyDelta`](../../Mtg/Engine/Game/ActivationCosts.lean) |

---

## 607. Linked Abilities

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **607.1–607.5** | Pairs of linked abilities (exile/imprint/hideaway/champion/as-enters choices/cards exiled with) | **Supported** | Tracked via `GameObject.{linkedExile,leaveTriggerExile,linkedObjects,exiledBy}`, `ObjectExpr.{linkedExile,linkedObjects}`, `mayCastExiledBySource`, `AbilitySet.boundStepEnv`, and `Status.chosen*` as-enters fields; copies do not inherit another object's linked cards (607.5). | [`ObjectChange`](../../Mtg/Engine/Game/Event/Specs.lean), [`ObjectExpr.linkedExile`](../../Mtg/Engine/Card/Expr.lean), [`Game.mayCastExiledBySource`](../../Mtg/Engine/Game/Layers/PlayPermissions.lean), [`Game.applyEtbReplacements`](../../Mtg/Engine/Game/EtbReplacements.lean) |

---

## 608. Resolving Spells and Abilities

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **608.1–608.2** (608.2a–n) | Target recheck & fizzling, written-order execution, choices, partial execution, mid-resolution casting, LKI, stack cleanup | **Supported** | `resolveTopWith` rechecks every target slot (608.2b, fizzling when all illegal), executes `Instruction` in written order with lexical `stepEnv` bindings (608.2c–f), supports mid-resolution casting via `castAsPartOfResolutionWith` (608.2g), resolves LKI via `lastKnownBefore?` / `EventObject` (608.2h), and cleans up instants/sorceries to graveyard/exile (608.2m–n). | [`Game.resolveTopWith`](../../Mtg/Engine/Game/SpellResolution.lean), [`Interpreter.lean`](../../Mtg/Engine/Game/Interpreter.lean), [`castAsPartOfResolutionWith`](../../Mtg/Engine/Game/ProposalResume.lean), [`Game.finishOneResolution`](../../Mtg/Engine/Game/Entering.lean) |
| **608.3** (608.3a–f) | Resolving permanent spells (incl. Auras and spell copies becoming tokens) | **Supported** | `finishOneResolution` puts permanent spells onto the battlefield (`resolveAuraSpell` for Auras; `buildMoveArrival` turns permanent spell copies into tokens per 608.3f). | [`Game.finishOneResolution`](../../Mtg/Engine/Game/Entering.lean), [`Game.resolveAuraSpell`](../../Mtg/Engine/Game/Entering.lean), [`buildMoveArrival`](../../Mtg/Engine/Game/Movement.lean) |

---

## 609. Effects

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **609.1–609.7** (609.4a–b, 609.7a–c) | Effect types, permanent default, impossible effects, "as though" (spend mana as any color), ties, damage-from-source | **Supported** | Partitions one-shot (`Instruction`), continuous (`ContinuousEffectSpec`), and replacement/prevention (`ReplacementSpec` / `PreventionSpec`) effects; `PlayerRule.spendManaAsAnyColor` integrates into `ManaPool` and `ManaSolver` (609.4b); damage-from-source rules handled in `Damage.lean` (609.7). | [`ContinuousEffectSpec`](../../Mtg/Engine/Game/Event/Specs.lean), [`Game.playerCanSpendManaAsAnyColor`](../../Mtg/Engine/Game/Layers/CombatQueries.lean), [`Damage.lean`](../../Mtg/Engine/Game/Damage.lean) |

---

## 610. One-Shot Effects

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **610.1–610.2, 610.5** | One-shot actions, delayed triggers created by one-shots, static cast-grant one-shots | **Supported** | Executed by the unified `Instruction` interpreter (`Mtg/Engine/Game/Interpreter/*`) with `EventCause.oneShotEffect` and `DelayedTriggerEvent.created`. | [`Interpreter.lean`](../../Mtg/Engine/Game/Interpreter.lean), [`Interpreter/InstallEffect.lean`](../../Mtg/Engine/Game/Interpreter/InstallEffect.lean) |
| **610.3** (610.3a–d) | Exile until a specified event occurs | **Supported** | `MoveMods.exileUntilSourceLeaves` / `exileUntilOpponentBecomesMonarch` return exiled cards in a separate post-departure batch (`flushQueuedLinkedExile`, `returnLinkedExileMoves`), checking Aura legality on `preBattlefield` and departed owners (CR 800.4b). | [`Game.flushQueuedLinkedExile`](../../Mtg/Engine/Game/Movement.lean), [`Game.returnLinkedExileMoves`](../../Mtg/Engine/Game/Movement.lean), [`Entering.lean`](../../Mtg/Engine/Game/Entering.lean) |
| **610.4** (610.4a–d) | Phase out until a specified event occurs | **Partial** | Phase-out effects (`PermanentOp.phaseOut`) and `cantPhaseIn` exist (`Phasing.lean`); linked `"phased out until this permanent leaves"` return tracking parallel to `linkedExile` is not separately wired on `GameObject`. | [`Phasing.lean`](../../Mtg/Engine/Game/Phasing.lean), [`StaticGameRule.cantPhaseIn`](../../Mtg/Engine/Card/AbilityTypes.lean) |

---

## 611. Continuous Effects

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **611.1–611.2** (611.2a–c) | Resolving-effect continuous effects, durations, and locked affected object set | **Supported** | `EffectDuration` covers timed, step/turn-anchored, source-bound, counter-bound, and indefinite/perpetual durations; `execInstallEffect` checks `effectDurationStillValid` at creation (611.2b), locks characteristic-modifying targets onto `ObjectScope.objects` at resolution (611.2c), and enforces phasing lock-in (`effectPhasingAllows`). | [`EffectDuration`](../../Mtg/Engine/Game/Event/Specs.lean), [`ObjectScope`](../../Mtg/Engine/Game/Event/Specs.lean), [`Interpreter/InstallEffect.lean`](../../Mtg/Engine/Game/Interpreter/InstallEffect.lean), [`Expiry/Core.lean`](../../Mtg/Engine/Game/Expiry/Core.lean) |
| **611.3** (611.3a–c) | Static-ability continuous effects (dynamic affected set) | **Supported** | Evaluated dynamically across live objects on every layer pass and cease immediately when their source leaves or loses the ability. | [`Layers/Layer4.lean`](../../Mtg/Engine/Game/Layers/Layer4.lean), [`Layers/Layer5.lean`](../../Mtg/Engine/Game/Layers/Layer5.lean), [`Layers/Layer6.lean`](../../Mtg/Engine/Game/Layers/Layer6.lean), [`Layers/Layer7.lean`](../../Mtg/Engine/Game/Layers/Layer7.lean) |

---

## 612. Text-Changing Effects

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **612.1–612.4** | Text-changing effects on color words & creature types, non-interaction with add/remove abilities, tokens | **Partial** | `TextChange` (`.replaceCreatureType`, `.replaceColorWord`) and derived functorial `HasTextChange` (`TextChangeDerive.lean`) apply uniformly once in Layer 3 (`evalLayer3`) across subtypes, keywords, abilities, spell effects, and additional costs, without touching mana symbols (`ManaOutput` identity instance). **Gap**: basic-land-type word changes (*Magical Hack* / *Mind Bend* land mode), mana-symbol text changes, and arbitrary number/word text changes are not modeled. | [`TextChange`](../../Mtg/Engine/Card/Primitives.lean), [`HasTextChange`](../../Mtg/Engine/Card/Primitives.lean), [`TextChangeDerive.lean`](../../Mtg/Engine/Card/TextChangeDerive.lean), [`Game.evalLayer3`](../../Mtg/Engine/Game/Layers/Layer13.lean) |
| **612.5–612.10** | *Exchange of Words*, *Volrath's Shapeshifter*, *Spy Kit*, name-setting, name stickers, Splice | **Not supported** | Text-box exchanges, full-text copying, all-names effects, name-setting continuous effects, name stickers, and Splice text additions are not modeled. | — |

---

## 613. Interaction of Continuous Effects

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **613.1a / 613.2** | Layer 1a (copy) and Layer 1b (face-down) | **Supported** | `evalLayer1CopyChain`, `unmaskedCopiableValuesWithTs`, `copiableValuesWithTs`, and `isFaceDownMasked` apply copy chains in timestamp/dependency order before face-down masking. | [`evalLayer1CopyChain`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Game.copiableValuesWithTs`](../../Mtg/Engine/Game/Layers/Layer13.lean) |
| **613.1b** | Layer 2 (control-changing effects) | **Supported** | `effectiveControllerWithApplied` and `controllerOf` evaluate in timestamp and dependency order. | [`Game.controllerOf`](../../Mtg/Engine/Game/Layers/Layer13.lean) |
| **613.1c** | Layer 3 (text-changing effects) | **Supported** | `evalLayer3` evaluates in timestamp and dependency order with single-application invariant. | [`Game.evalLayer3`](../../Mtg/Engine/Game/Layers/Layer13.lean) |
| **613.1d** | Layer 4 (type-changing effects) | **Supported** | `evalLayer4Full` applies type/Changeling CDAs first (CR 613.3), enforces CR 305.7 basic-land-type stripping (`stepLayer4Stripped`), subtype correlation, and timestamp/dependency ordering (incl. *Blood Moon* + *Urborg*). | [`Game.evalLayer4Full`](../../Mtg/Engine/Game/Layers/Layer4.lean), [`Game.stepLayer4Stripped`](../../Mtg/Engine/Game/Layers/Layer4.lean) |
| **613.1e** | Layer 5 (color-changing effects) | **Supported** | `baseColorsL5` and `evalLayer5Aux` apply color CDAs first, then color-changing effects in timestamp/dependency order. | [`Game.baseColorsL5`](../../Mtg/Engine/Game/Layers/Layer4.lean), [`evalLayer5Aux`](../../Mtg/Engine/Game/Layers/Layer5.lean) |
| **613.1f** | Layer 6 (ability adding, keyword counters, ability removing) | **Supported** | Authoritative `evalLayer6Aux` integrates retained printed abilities, CR 305.6 intrinsic basic-land mana, CR 122.1b keyword counters (at counter timestamps), suspected designation, and grants/removals in timestamp/dependency order. | [`evalLayer6Aux`](../../Mtg/Engine/Game/Layers/Layer6.lean), [`Layers/Layer56.lean`](../../Mtg/Engine/Game/Layers/Layer56.lean) |
| **613.1g / 613.4a–d** | Layer 7a (CDA P/T), 7b (set P/T), 7c (modify P/T & counters), 7d (switch P/T) | **Partial** | **7a–7b Supported**: `cdaBasePTAux` and `evalLayer7bAux`. **7c Partial**: `snapshotPTAux` combines `+1/+1`/`-1/-1` counters, Hone counters, active pumps, and static `.modifyPT` with pairwise dependency + timestamp ordering (non-standard P/T counters like `+2/+2` are unmodeled). **7d Partial**: `snapshotPTAux` swaps P/T for odd active `LayerEffect.ptSwitch` effects, **but** static abilities with `ContinuousModification.switchPT` are not evaluated in Layer 7d. | [`Game.cdaBasePT`](../../Mtg/Engine/Game/Layers/Layer7.lean), [`Game.evalLayer7b`](../../Mtg/Engine/Game/Layers/Layer7.lean), [`snapshotPTAux`](../../Mtg/Engine/Game/Layers/Layer7.lean) |
| **613.3, 613.5–613.6** | CDA precedence, multi-layer effects, persistence after Layer 6 removal | **Partial** | CDAs apply first in Layers 4, 5, and 7a (613.3), and Layer 4 → Layer 6 interactions (*Blood Moon* / *Urborg*) work cleanly. **Gap (613.6)**: no generic cross-layer tracker keeps arbitrary multi-layer static abilities alive in later layers if they were removed in Layer 6 after beginning in Layer 4/5. | [`Layers/Layer4.lean`](../../Mtg/Engine/Game/Layers/Layer4.lean), [`Layers/Layer6.lean`](../../Mtg/Engine/Game/Layers/Layer6.lean), [`Layers/Layer7.lean`](../../Mtg/Engine/Game/Layers/Layer7.lean) |
| **613.7** (613.7a–n) | Timestamps | **Partial** | Event-index timestamps cover static objects (`objectEntryTimestamp`, 613.7a/d), resolving effects (`effectTimestamp`, 613.7b), counters (`counterTimestamp`, 613.7c), attachments (`attachmentTimestamp`, 613.7e), and suspected designations. **Gaps**: face-up/transform timestamp updates (613.7f–g) are not tracked separately from `entryEventIdx` (outside copy-chain `maxTs`); simultaneous-entry APNAP timestamp ordering choice (613.7m) uses deterministic recording order; variant/sticker timestamps (613.7h–k) are unmodeled. | [`State/Queries.lean`](../../Mtg/Engine/Game/State/Queries.lean), [`Layers/Layer13.lean`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Layers/Layer6.lean`](../../Mtg/Engine/Game/Layers/Layer6.lean) |
| **613.8** | Dependencies | **Partial** | Pairwise `dependsOn` resolution runs in Layers 1a, 2, 3, 4, 5, 6, and 7c (breaking cycles by timestamp). **Gaps**: `evalLayer7bAux` orders by timestamp without a pairwise dependency pass; cross-object dependencies in Layers 4–6 use bounded `peerFuel` rather than a global multi-object dependency graph. | [`Layers/Layer13.lean`](../../Mtg/Engine/Game/Layers/Layer13.lean), [`Layers/Layer4.lean`](../../Mtg/Engine/Game/Layers/Layer4.lean), [`Layers/Layer5.lean`](../../Mtg/Engine/Game/Layers/Layer5.lean), [`Layers/Layer6.lean`](../../Mtg/Engine/Game/Layers/Layer6.lean), [`Layers/Layer7.lean`](../../Mtg/Engine/Game/Layers/Layer7.lean) |
| **613.9–613.11** | Continuous effects applied to players and game rules | **Supported** | `PlayerRule` and `GameRule` continuous effects evaluate in timestamp order (`effectiveMaxHandSize`, `controllingPlayerOf?`, play/combat/game rules). | [`Layers/ReplacementLoop.lean`](../../Mtg/Engine/Game/Layers/ReplacementLoop.lean), [`Game.effectiveMaxHandSize`](../../Mtg/Engine/Game/Pumps.lean) |

---

## 614. Replacement Effects

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **614.1–614.9, 614.11–614.14, 614.16–614.17** | Replacement types ("instead", "as enters", "enters with/tapped"), once-per-event rule (614.5), modified event (614.6), ETB look-ahead (614.12) | **Partial** | Extensive static (`StaticReplacementSpec`) and active (`ReplacementSpec`) coverage across zone moves (`replaceZoneMove`), ETB look-ahead (`applyEtbReplacements`), draws (`drawOneWithReplacements`), counters (`replaceCountersPutChoice`), damage (`replaceDamage`), life gain/loss, tokens, mills, untap stun counters, destroy/regeneration/shield, and search exile, strictly enforcing CR 614.5 (`applied : Array ReplacementId`) and CR 614.6 (`EventCause.replaced`). **Gap**: `replaceLifeLossAmount` (`Damage.lean`) applies life-loss replacements in fixed order instead of `runReplacementLoopPure`. | [`StaticReplacementSpec`](../../Mtg/Engine/Card/Ability.lean), [`ReplacementSpec`](../../Mtg/Engine/Game/Event/Specs.lean), [`Game.replaceZoneMove`](../../Mtg/Engine/Game/Movement.lean), [`Game.applyEtbReplacements`](../../Mtg/Engine/Game/EtbReplacements.lean), [`Game.drawOneWithReplacements`](../../Mtg/Engine/Game/Library.lean), [`Game.replaceCountersPutChoice`](../../Mtg/Engine/Game/Layers/Layer7.lean), [`Game.replaceLifeLossAmount`](../../Mtg/Engine/Game/Damage.lean) |
| **614.10** (614.10a–b) | Skipping events | **Partial** | Turn skipping (`Player.skippedTurns`) and draw-step skipping (`skipsStepByRule .draw`) work; skipping other steps/phases via `StaticPlayerRule.skipStep` is not wired into `Turns.lean` (see CR 500.11). | [`Player.skippedTurns`](../../Mtg/Engine/Game/Player.lean), [`stepTurnMachineWith`](../../Mtg/Engine/Game/Turns.lean) |
| **614.15** | Self-replacement effects | **AST / Reserved** | `ReplacementTier.self` is defined and ranked first in `ReplacementTier.rank`, but no `ReplacementKind` maps to `.self` in `ReplacementKind.tier`; card self-replacement branches are currently encoded inline in `Instruction.ifCond` rather than participating in CR 616.1a. | [`ReplacementTier.self`](../../Mtg/Engine/Card/Primitives.lean), [`ReplacementKind.tier`](../../Mtg/Engine/Game/Event/Specs.lean) |

---

## 615. Prevention Effects

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **615.1–615.13** | Prevention shields, protection, shield counters, finite "prevent next N", "prevent all but N", prevent-with-rider/deal-back, unpreventable damage (615.12), prevention triggers (615.13) | **Supported** | `PreventionSpec` / `PreventionKind`, `Game.replaceDamage`, `consumeFinitePreventions` (615.7 decrement/expiry), protection prevention, shield counters (CR 122.1c), prevent-and-put-counters (*Nine Lives*), prevent-and-deal-back (*Comeuppance*), `DamageEvent.prevented`, and `damageCantBePrevented` (preserving non-prevention riders per CR 615.12). | [`PreventionSpec`](../../Mtg/Engine/Game/Event/Specs.lean), [`Game.replaceDamage`](../../Mtg/Engine/Game/Damage.lean), [`Game.consumeFinitePreventions`](../../Mtg/Engine/Game/Damage.lean), [`DamageEvent.prevented`](../../Mtg/Engine/Game/Event/Rules.lean) |

---

## 616. Interaction of Replacement and/or Prevention Effects

| Rule | Topic | Status | Support & Gaps | Related Code |
| :--- | :--- | :--- | :--- | :--- |
| **616.1** (616.1a–g) | Affected-player choice, tier ordering (self → control → copy → backFaceUp → other), re-evaluation, contained events | **Partial** | `selectNextReplacementStep`, `runReplacementLoop`, `runReplacementLoopPure`, and `replacementPairCommutes` enforce CR 614.5 deduplication, tier ordering (`control` 616.1b → `copy` 616.1c → `backFaceUp` 616.1d → `auraHost` → `other` 616.1e), APNAP affected-player selection, commutativity short-circuiting, interactive `Pending.chooseReplacement` tie-breaking, and contained ETB counter replacement (616.1g). **Gaps**: no `ReplacementKind` emits tier `.self` (616.1a); `replaceLifeLossAmount` bypasses `runReplacementLoopPure`. | [`Game.selectNextReplacementStep`](../../Mtg/Engine/Game/Layers/ReplacementLoop.lean), [`Game.runReplacementLoop`](../../Mtg/Engine/Game/Layers/ReplacementLoop.lean), [`Game.replacementPairCommutes`](../../Mtg/Engine/Game/Layers/ReplacementLoop.lean), [`Proofs/LayersReplacement.lean`](../../Mtg/Engine/Proofs/LayersReplacement.lean) |
| **616.2** | Re-checking newly applicable effects after modification | **Supported** | `runReplacementLoop` re-collects applicable candidates after every modification (e.g., redirected damage re-checks preventions on the new recipient; replaced zone moves re-check destination replacements). | [`Game.runReplacementLoop`](../../Mtg/Engine/Game/Layers/ReplacementLoop.lean), [`Game.replaceDamage`](../../Mtg/Engine/Game/Damage.lean), [`Game.replaceZoneMove`](../../Mtg/Engine/Game/Movement.lean) |
