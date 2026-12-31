import Mtg.Engine.Card.ExprTraverse
import Mtg.Engine.Card.AstFold
import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.State.ZoneReducers
import Mtg.Engine.Game.Layers.EvalExpr
import Mtg.Engine.Game.Layers.Layer4
import Mtg.Engine.Game.TriggerMatch.Patterns
import Mtg.Engine.Game.Movement
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.CardAstExprFold
import Mtg.Engine.Proofs.CardAstExprTransform
import Mtg.Engine.Proofs.CardAstFold
import Mtg.Engine.Proofs.StateIndex
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 700.4 "Dies" Formal Proofs (`Mtg.Engine.Proofs.RulesDies`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 700.4**
(6 November 2026 Comprehensive Rules, `MagicCompRules 20261106.txt`):

> **700.4.** The term dies means “is put into a graveyard from the battlefield.”

The suite is organized into seven sections:

1. **Card AST, Structural Look-Back Classification, Fold/Transform & Layer-3
   `HasTextChange` (`Card/TriggerPattern.lean`, `Card/Expr.lean`,
   `Card/ExprTraverse.lean`, `Card/AstFold.lean`, `Card/AstTransform.lean`)**:
   - `ZoneEndpointSpec.battlefield_isBattlefieldOnly`,
     `ZoneEndpointSpec.graveyard_isGraveyardOnly`,
     `ZoneEndpointSpec.graveyard_not_isBattlefieldOnly`,
     `TriggerPattern.permanentDies_eq`, `TriggerPattern.thisDies_eq`,
     `TriggerPattern.permanentDies_usesLookBack`,
     `TriggerPattern.thisDies_usesLookBack`,
     `TriggerPattern.hauntedCreatureDies_usesLookBack`,
     `TriggerPattern.thisDies_label`,
     `TriggerPattern.permanentDies_creature_label`,
     `TriggerPattern.permanentDies_anyObject_label`,
     `TriggerPattern.permanentDies_not_manaTrigger`,
     `TriggerPattern.permanentDies_applyTextChanges_empty`,
     `TriggerPattern.thisDies_applyTextChanges_empty`,
     `TriggerPattern.hauntedCreatureDies_applyTextChanges_empty`,
     `EventPattern.permanentDied_applyTextChanges_empty`,
     `ObjectHistoryPred.putIntoGraveyardFromBattlefieldThisTurn_applyTextChanges_empty`,
     `ValueExpr.countTurnEvents_died_applyTextChanges_empty`,
     `ExprFold.foldEventPattern_permanentDied`,
     `ExprTransform.mapEventPattern_permanentDied`,
     `ExprTransform.id_mapEventPattern_permanentDied`,
     `ExprFold.foldObjectHistoryPred_putIntoGraveyardFromBattlefieldThisTurn`,
     `ExprTransform.mapObjectHistoryPred_putIntoGraveyardFromBattlefieldThisTurn`,
     `ExprFold.foldValueExpr_countTurnEvents_died`,
     `ExprTransform.mapValueExpr_countTurnEvents_died`,
     `ExprTransform.id_mapValueExpr_countTurnEvents_died`,
     `AstFold.foldTriggerPattern_permanentDies`,
     `AstTransform.mapTriggerPattern_permanentDies`.

2. **Single-Event & Replacement-Watch Characterizations
   (`Game/Event/TurnQueries.lean`, CR 700.4 / 111.7 / 614.6 / 702.26b / 713.8)**:
   - `GameEvent.isPermanentToGraveyard_iff`,
     `GameEvent.isCreatureToGraveyard_iff`,
     `GameEvent.isCreatureToGraveyard_implies_isPermanentToGraveyard`,
     `GameEvent.isPermanentToGraveyard_of_moved`,
     `GameEvent.isCreatureToGraveyard_of_moved`,
     `GameEvent.isPermanentToGraveyard_verb_independent`,
     `GameEvent.isCreatureToGraveyard_verb_independent`,
     `GameEvent.isPermanentToGraveyard_token_independent`,
     `GameEvent.isCreatureToGraveyard_token_independent`,
     `GameEvent.isPermanentToGraveyard_false_of_fromZone_ne_battlefield`,
     `GameEvent.isCreatureToGraveyard_false_of_fromZone_ne_battlefield`,
     `GameEvent.isPermanentToGraveyard_false_of_toZone_not_graveyard`,
     `GameEvent.isCreatureToGraveyard_false_of_toZone_not_graveyard`,
     `GameEvent.isPermanentToGraveyard_false_of_phasedOut`,
     `GameEvent.isCreatureToGraveyard_false_of_phasedOut`,
     `GameEvent.isPermanentToGraveyard_false_of_meldSplitSecondary`,
     `GameEvent.isCreatureToGraveyard_false_of_meldSplitSecondary`,
     `GameEvent.isCreatureToGraveyard_false_of_noncreature`,
     `GameEvent.isPermanentToGraveyard_false_of_created`,
     `GameEvent.isPermanentToGraveyard_false_of_ceasedToExist`,
     `GameEvent.isPermanentToGraveyard_false_of_engine`,
     `GameEvent.watches_wouldDie_eq`,
     `GameEvent.watches_wouldEnterGraveyardFromBattlefield_eq`,
     `GameEvent.watches_wouldDie_implies_wouldEnterGraveyardFromBattlefield`,
     `GameEvent.watches_wouldDie_false_of_fromZone_ne_battlefield`,
     `GameEvent.watches_wouldDie_false_of_toZone_not_graveyard`,
     `GameEvent.watches_wouldEnterGraveyardFromBattlefield_false_of_fromZone_ne_battlefield`,
     `GameEvent.watches_wouldEnterGraveyardFromBattlefield_false_of_toZone_not_graveyard`.

3. **Turn-Range Death Counting & History Queries
   (`Game/Event/TurnQueries.lean`, `Game/Layers/History.lean`)**:
   - `GameEvent.creatureDeaths_empty`,
     `GameEvent.creatureDeaths_push`,
     `GameEvent.creatureDeaths_push_non_death`,
     `GameEvent.creatureDeaths_push_leave_graveyard`,
     `GameEvent.creatureDeaths_mono_push`,
     `GameEvent.creatureDeaths_singleton_moved`,
     `GameEvent.creatureDeaths_meld_pair`,
     `GameEvent.creatureDeaths_other_turn_zero`,
     `GameEvent.creaturesToGraveyard_empty`,
     `GameEvent.creaturesToGraveyard_singleton_died`,
     `GameEvent.creaturesToGraveyard_singleton_non_battlefield`,
     `GameEvent.creaturesToGraveyard_singleton_non_graveyard`,
     `GameEvent.lastDiedAttacker_empty`,
     `GameEvent.lastDiedAttacker_push_died_attacker`,
     `GameEvent.lastDiedAttacker_push_meldSplitSecondary`,
     `GameEvent.lastDiedAttacker_push_non_battlefield`,
     `GameEvent.lastDiedAttacker_push_non_graveyard`,
     `GameEvent.lastDiedAttacker_push_non_attacking`,
     `Game.loggedCreatureDeaths_eq`,
     `Game.loggedCreatureDeaths_empty`.

4. **Unified `EvalExpr` & Layer-4 Evaluation
   (`Game/Layers/EvalExprCore.lean`, `Game/Layers/EvalExpr.lean`,
   `Game/Layers/Layer4.lean`)**:
   - `EvalExpr.evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_eq`,
     `EvalExpr.evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_false_of_none_id`,
     `EvalExpr.evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_empty`,
     `EvalExpr.evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_singleton_died`,
     `EvalExpr.evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_singleton_phasedOut`,
     `EvalExpr.evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_meld_pair`,
     `EvalExpr.evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_singleton_fromZone_ne_battlefield`,
     `EvalExpr.evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_singleton_toZone_not_graveyard`,
     `EvalExpr.countTurnEventsWith_died_empty`,
     `EvalExpr.evalValueWith_countTurnEvents_died_empty`,
     `EvalExpr.evalValueWith_countTurnEvents_died_singleton_moved_any`,
     `EvalExpr.evalValueWith_countTurnEvents_died_singleton_anyObject`,
     `EvalExpr.evalValueWith_countTurnEvents_died_singleton_hasType`,
     `EvalExpr.evalValueWith_countTurnEvents_died_singleton_creature_count`,
     `EvalExpr.evalValueWith_countTurnEvents_died_singleton_noncreature_creature_count_zero`,
     `EvalExpr.evalValueWith_countTurnEvents_died_singleton_you`,
     `EvalExpr.evalValueWith_countTurnEvents_died_singleton_fromZone_ne_battlefield`,
     `EvalExpr.evalValueWith_countTurnEvents_died_singleton_toZone_not_graveyard`,
     `EvalExpr.evalValueWith_countTurnEvents_died_singleton_phasedOut`,
     `EvalExpr.evalValueWith_countTurnEvents_died_singleton_meldSplitSecondary`,
     `EvalExpr.evalValueWith_countTurnEvents_died_singleton_other_turn_zero`,
     `EvalExpr.evalValueWith_countTurnEvents_died_singleton_verb_independent`,
     `EvalExpr.evalValueWith_countTurnEvents_died_meld_pair_anyObject`,
     `EvalExpr.evalValueWith_countTurnEvents_died_meld_pair_hasType`,
     `EvalExpr.evalEventPatternOnTurnWith_permanentDied_empty`,
     `EvalExpr.evalEventPatternOnTurnWith_permanentDied_singleton_moved_any`,
     `EvalExpr.evalEventPatternOnTurnWith_permanentDied_singleton_fromZone_ne_battlefield`,
     `EvalExpr.evalEventPatternOnTurnWith_permanentDied_singleton_toZone_not_graveyard`,
     `EvalExpr.evalEventPatternOnTurnWith_permanentDied_singleton_phasedOut`,
     `EvalExpr.evalEventPatternOnTurnWith_permanentDied_singleton_meldSplitSecondary`,
     `EvalExpr.evalEventHistoryWith_permanentDied_thisTurn_eq`,
     `EvalExpr.evalEventHistoryWith_permanentDied_lastTurn_eq`,
     `Game.evalCondL4_permanentDied_empty`,
     `Game.evalCondL4_permanentDied_singleton_moved_anyObject`,
     `Game.evalCondL4_permanentDied_singleton_fromZone_ne_battlefield`,
     `Game.evalCondL4_permanentDied_singleton_toZone_not_graveyard`,
     `Game.evalCondL4_permanentDied_singleton_phasedOut`,
     `Game.evalCondL4_permanentDied_singleton_meldSplitSecondary`.

5. **Trigger Matching & CR 603.2d Extra-Trigger Multipliers
   (`Game/TriggerMatch/Patterns.lean`, CR 700.4 / 603.10a / 603.2d / 702.55c)**:
   - `Game.zoneEndpointMatches_dies_battlefield_iff`,
     `Game.zoneEndpointMatches_dies_graveyard_iff`,
     `Game.patternCouldMatchMask_permanentDies`,
     `Game.batchEventMask_moved_battlefield_to_graveyard_hasZoneLeave`,
     `Game.matchZoneChangeOne_permanentDies_moved_iff`,
     `Game.matchZoneChangeOne_permanentDies_moved_verb_independent`,
     `Game.matchZoneChangeOne_permanentDies_none_of_fromZone_ne_battlefield`,
     `Game.matchZoneChangeOne_permanentDies_none_of_toZone_not_graveyard`,
     `Game.matchZoneChangeOne_permanentDies_none_of_phasedOut`,
     `Game.matchZoneChangeOne_permanentDies_none_of_meldSplitSecondary`,
     `Game.matchZoneChangeOne_permanentDies_none_of_created`,
     `Game.matchZoneChangeOne_permanentDies_none_of_ceasedToExist`,
     `Game.matchZoneChangeOne_permanentDies_none_of_engine`,
     `Game.matchZoneChangeOne_permanentDies_isSome_implies_isPermanentToGraveyard`,
     `Game.matchZoneAndResourcePattern_permanentDies_singleton_moved_iff`,
     `Game.matchZoneAndResourcePattern_permanentDies_all_isPermanentToGraveyard`,
     `Game.matchZoneAndResourcePattern_hauntedCreatureDies_all_isPermanentToGraveyard`,
     `Game.extraTriggerEvOk_permanentDied_moved_iff`,
     `Game.extraTriggerEvOk_permanentDied_false_of_fromZone_ne_battlefield`,
     `Game.extraTriggerEvOk_permanentDied_false_of_toZone_not_graveyard`,
     `Game.extraTriggerEvOk_permanentDied_false_of_phasedOut`,
     `Game.extraTriggerCopies_permanentDied_singleton_non_death_zero`,
     `Game.extraTriggerCopies_permanentDied_singleton_death_adds`.

6. **Runtime Zone-Move Reducer, Owner-Graveyard Routing & CR 614.6 Replacement
   Boundary (`Game/State/ZoneReducers.lean`, `Game/Movement.lean`)**:
   - `Game.applyZoneMovedEvent_battlefield_to_graveyard_zone`,
     `Game.replaceZoneMove_dies_dest_owner_clamped`,
     `Game.replaceZoneMove_dest_not_graveyard_not_dies`,
     `Game.replaceZoneMove_dest_exile_not_dies`,
     `Game.replaceZoneMove_dest_graveyard_dies`.

7. **Concrete End-to-End Non-Vacuity Witnesses**:
   - `Game.concrete_cr700_4_dies_verbs_tokens_and_triggers_witness`,
     `Game.concrete_cr700_4_non_death_exclusions_witness`,
     `Game.concrete_cr700_4_meld_and_phased_out_witness`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqPlayerIdDies : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqObjectIdDies : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqZoneDies : LawfulBEq Zone where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl
      | (rename_i x y; change (x == y) = true at h; exact congrArg _ (beq_iff_eq.mp h))
      | (change false = true at h; cases h)
  rfl {a} := by
    cases a <;> first | rfl | (rename_i x; exact beq_self_eq_true x)

/-! ### 1. Card AST, Structural Look-Back Classification, Fold/Transform & Layer-3 `HasTextChange` -/

namespace ZoneEndpointSpec

theorem battlefield_isBattlefieldOnly : ZoneEndpointSpec.battlefield.isBattlefieldOnly = true := by
  simp [ZoneEndpointSpec.battlefield, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isBattlefieldOnly]
  rfl

theorem graveyard_isGraveyardOnly : ZoneEndpointSpec.graveyard.isGraveyardOnly = true := by
  simp [ZoneEndpointSpec.graveyard, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isGraveyardOnly]
  rfl

theorem graveyard_not_isBattlefieldOnly : ZoneEndpointSpec.graveyard.isBattlefieldOnly = false := by
  simp [ZoneEndpointSpec.graveyard, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isBattlefieldOnly]
  rfl

end ZoneEndpointSpec

namespace TriggerPattern

/-- CR 700.4: `TriggerPattern.permanentDies subj` is definitionally a zone change from
`.battlefield` to `.graveyard` with no verb, actor, cause, or tapped restriction. -/
theorem permanentDies_eq (subj : ObjectPred) :
    TriggerPattern.permanentDies subj = .zoneChange subj .battlefield .graveyard := rfl

/-- CR 700.4: `TriggerPattern.thisDies` is `permanentDies (.sameAs .this)`. -/
theorem thisDies_eq :
    TriggerPattern.thisDies = .zoneChange (.sameAs .this) .battlefield .graveyard := rfl

/-- CR 700.4 / CR 603.10a: Every dies trigger is a look-back trigger inspecting pre-departure LKI. -/
theorem permanentDies_usesLookBack (subj : ObjectPred) :
    (TriggerPattern.permanentDies subj).usesLookBack = true := by
  unfold TriggerPattern.permanentDies TriggerPattern.usesLookBack
  rw [ZoneEndpointSpec.battlefield_isBattlefieldOnly, ZoneEndpointSpec.graveyard_not_isBattlefieldOnly]
  simp only [Bool.not_false, Bool.true_and, Bool.true_or, Bool.or_true]

/-- CR 700.4 / CR 603.10a: `"When ~ dies"` is a look-back trigger. -/
theorem thisDies_usesLookBack :
    TriggerPattern.thisDies.usesLookBack = true :=
  permanentDies_usesLookBack (.sameAs .this)

/-- CR 700.4 / CR 603.10a / CR 702.55c: `"When the creature it haunts dies"` is a look-back trigger. -/
theorem hauntedCreatureDies_usesLookBack :
    TriggerPattern.hauntedCreatureDies.usesLookBack = true := rfl

/-- CR 700.4: `thisDies` carries the canonical `"dies trigger"` label. -/
theorem thisDies_label :
    TriggerPattern.thisDies.label = "dies trigger" := by
  have h1 : TriggerPattern.thisDies.label =
      if ZoneEndpointSpec.graveyard.isBattlefieldOnly then _
      else if ZoneEndpointSpec.battlefield.isBattlefieldOnly && ZoneEndpointSpec.graveyard.isGraveyardOnly then
        "dies trigger"
      else _ := rfl
  rw [h1, ZoneEndpointSpec.graveyard_not_isBattlefieldOnly,
      ZoneEndpointSpec.battlefield_isBattlefieldOnly,
      ZoneEndpointSpec.graveyard_isGraveyardOnly]
  rfl

/-- CR 700.4: `permanentDies (.hasType .creature)` carries the canonical `"dies trigger"` label. -/
theorem permanentDies_creature_label :
    (TriggerPattern.permanentDies (.hasType .creature)).label = "dies trigger" := by
  have h1 : (TriggerPattern.permanentDies (.hasType .creature)).label =
      if ZoneEndpointSpec.graveyard.isBattlefieldOnly then _
      else if ZoneEndpointSpec.battlefield.isBattlefieldOnly && ZoneEndpointSpec.graveyard.isGraveyardOnly then
        "dies trigger"
      else _ := rfl
  rw [h1, ZoneEndpointSpec.graveyard_not_isBattlefieldOnly,
      ZoneEndpointSpec.battlefield_isBattlefieldOnly,
      ZoneEndpointSpec.graveyard_isGraveyardOnly]
  rfl

/-- CR 700.4: `permanentDies .anyObject` carries the canonical `"dies trigger"` label. -/
theorem permanentDies_anyObject_label :
    (TriggerPattern.permanentDies .anyObject).label = "dies trigger" := by
  have h1 : (TriggerPattern.permanentDies .anyObject).label =
      if ZoneEndpointSpec.graveyard.isBattlefieldOnly then _
      else if ZoneEndpointSpec.battlefield.isBattlefieldOnly && ZoneEndpointSpec.graveyard.isGraveyardOnly then
        "dies trigger"
      else _ := rfl
  rw [h1, ZoneEndpointSpec.graveyard_not_isBattlefieldOnly,
      ZoneEndpointSpec.battlefield_isBattlefieldOnly,
      ZoneEndpointSpec.graveyard_isGraveyardOnly]
  rfl

/-- CR 605.1b / CR 700.4: A dies trigger is never a triggered mana ability. -/
theorem permanentDies_not_manaTrigger (subj : ObjectPred) :
    (TriggerPattern.permanentDies subj).triggersOnActivatedManaAbilityOrManaAdded = false := rfl

/-- CR 612.2 / CR 613.1c: Empty Layer-3 text-change list leaves `permanentDies subj` unchanged. -/
theorem permanentDies_applyTextChanges_empty (subj : ObjectPred) :
    HasTextChange.applyTextChanges #[] (TriggerPattern.permanentDies subj) =
      TriggerPattern.permanentDies subj := rfl

/-- CR 612.2 / CR 613.1c: Empty Layer-3 text-change list leaves `thisDies` unchanged. -/
theorem thisDies_applyTextChanges_empty :
    HasTextChange.applyTextChanges #[] TriggerPattern.thisDies = TriggerPattern.thisDies := rfl

/-- CR 612.2 / CR 613.1c: Empty Layer-3 text-change list leaves `hauntedCreatureDies` unchanged. -/
theorem hauntedCreatureDies_applyTextChanges_empty :
    HasTextChange.applyTextChanges #[] TriggerPattern.hauntedCreatureDies =
      TriggerPattern.hauntedCreatureDies := rfl

end TriggerPattern

/-- CR 612.2 / CR 613.1c: Empty Layer-3 text-change list leaves `EventPattern.permanentDied` unchanged. -/
theorem EventPattern.permanentDied_applyTextChanges_empty (pred : ObjectPred) (minCount : Nat) :
    HasTextChange.applyTextChanges #[] (EventPattern.permanentDied pred minCount) =
      .permanentDied pred minCount := rfl

/-- CR 612.2 / CR 613.1c: Empty Layer-3 text-change list leaves
`ObjectHistoryPred.putIntoGraveyardFromBattlefieldThisTurn` unchanged. -/
theorem ObjectHistoryPred.putIntoGraveyardFromBattlefieldThisTurn_applyTextChanges_empty :
    HasTextChange.applyTextChanges #[] ObjectHistoryPred.putIntoGraveyardFromBattlefieldThisTurn =
      .putIntoGraveyardFromBattlefieldThisTurn := rfl

/-- CR 612.2 / CR 613.1c: Empty Layer-3 text-change list leaves
`ValueExpr.countTurnEvents .died who pred` unchanged. -/
theorem ValueExpr.countTurnEvents_died_applyTextChanges_empty (who : PlayerFilter)
    (pred : ObjectPred) :
    HasTextChange.applyTextChanges #[] (ValueExpr.countTurnEvents .died who pred) =
      .countTurnEvents .died who pred := rfl

theorem ExprFold.foldEventPattern_permanentDied {α : Type} (f : ExprFold α) (acc : α)
    (pred : ObjectPred) (minCount : Nat) :
    f.foldEventPattern acc (.permanentDied pred minCount) = f.foldObjectPred acc pred := rfl

theorem ExprTransform.mapEventPattern_permanentDied (tr : ExprTransform) (pred : ObjectPred)
    (minCount : Nat) :
    tr.mapEventPattern (.permanentDied pred minCount) =
      .permanentDied (tr.mapObjectPred pred) minCount := rfl

theorem ExprTransform.id_mapEventPattern_permanentDied (pred : ObjectPred) (minCount : Nat) :
    ({} : ExprTransform).mapEventPattern (.permanentDied pred minCount) =
      .permanentDied pred minCount := by
  rw [ExprTransform.mapEventPattern_permanentDied, ExprTransform.id_mapObjectPred]

theorem ExprFold.foldObjectHistoryPred_putIntoGraveyardFromBattlefieldThisTurn {α : Type}
    (f : ExprFold α) (acc : α) :
    f.foldObjectHistoryPred acc .putIntoGraveyardFromBattlefieldThisTurn = acc := by
  simp [ExprFold.foldObjectHistoryPred, ExprFold.foldObjectHistoryPredLeaf]

theorem ExprTransform.mapObjectHistoryPred_putIntoGraveyardFromBattlefieldThisTurn
    (tr : ExprTransform) :
    tr.mapObjectHistoryPred .putIntoGraveyardFromBattlefieldThisTurn =
      .putIntoGraveyardFromBattlefieldThisTurn := by
  simp [ExprTransform.mapObjectHistoryPred]

theorem ExprFold.foldValueExpr_countTurnEvents_died {α : Type} (f : ExprFold α) (acc : α)
    (who : PlayerFilter) (pred : ObjectPred) :
    f.foldValueExpr acc (.countTurnEvents .died who pred) =
      let a1 := f.onValueExpr (.countTurnEvents .died who pred) acc
      if f.shortCircuit a1 then a1
      else
        let a2 := f.foldPlayerFilter a1 who
        if f.shortCircuit a2 then a2 else f.foldObjectPred a2 pred := by
  simp [ExprFold.foldValueExpr, ExprFold.valueExprSingleObj?]

theorem ExprTransform.mapValueExpr_countTurnEvents_died (tr : ExprTransform)
    (who : PlayerFilter) (pred : ObjectPred) :
    tr.mapValueExpr (.countTurnEvents .died who pred) =
      tr.onValueExpr (.countTurnEvents .died (tr.mapPlayerFilter who) (tr.mapObjectPred pred)) := by
  simp [ExprTransform.mapValueExpr, ExprFold.valueExprSingleObj?]

theorem ExprTransform.id_mapValueExpr_countTurnEvents_died (who : PlayerFilter) (pred : ObjectPred) :
    ({} : ExprTransform).mapValueExpr (.countTurnEvents .died who pred) =
      .countTurnEvents .died who pred :=
  ExprTransform.id_mapValueExpr (.countTurnEvents .died who pred)

theorem AstFold.foldTriggerPattern_permanentDies {α : Type} (f : AstFold α) (acc : α)
    (subj : ObjectPred) :
    f.foldTriggerPattern acc (.permanentDies subj) =
      let a1 := f.expr.foldObjectPred acc subj
      if f.expr.shortCircuit a1 then a1
      else
        let a2 := f.foldZoneEndpointSpec a1 .battlefield
        if f.expr.shortCircuit a2 then a2 else f.foldZoneEndpointSpec a2 .graveyard := by
  change (let a1 := f.expr.foldObjectPred acc subj
          let a2 := if f.expr.shortCircuit a1 then a1 else f.foldZoneEndpointSpec a1 .battlefield
          if f.expr.shortCircuit a2 then a2 else f.foldZoneEndpointSpec a2 .graveyard) = _
  dsimp only
  cases h1 : f.expr.shortCircuit (f.expr.foldObjectPred acc subj) <;> simp [h1]

theorem AstTransform.mapTriggerPattern_permanentDies (tr : AstTransform) (subj : ObjectPred) :
    tr.mapTriggerPattern (.permanentDies subj) =
      .zoneChange (tr.expr.mapObjectPred subj)
        (tr.mapZoneEndpointSpec .battlefield)
        (tr.mapZoneEndpointSpec .graveyard) := rfl

/-! ### 2. Single-Event & Replacement-Watch Characterizations (CR 700.4) -/

namespace GameEvent

/-- CR 700.4 / CR 702.26b / CR 713.8: Exact characterization of `isPermanentToGraveyard`:
an event puts a permanent into a graveyard from the battlefield iff it is a primary
(`meldSplitSecondary = false`) `ZoneEvent.moved` from `.battlefield` to `.graveyard gyOwner`
for a phased-in permanent (`before.phasedOut = false`). -/
theorem isPermanentToGraveyard_iff (e : GameEvent) :
    e.isPermanentToGraveyard = true ↔
      ∃ before after gyOwner verb actor entersWith libPos,
        e.change = .rules (.zone (.moved before after .battlefield (.graveyard gyOwner)
          verb actor entersWith libPos false)) ∧
        before.phasedOut = false := by
  unfold isPermanentToGraveyard
  cases hch : e.change with
  | engine _ =>
    simp
  | rules r =>
    cases r with
    | zone z =>
      cases z with
      | moved before after fromZ toZ verb actor entersWith libPos meldSec =>
        cases fromZ with
        | battlefield =>
          cases toZ with
          | graveyard gyOwner =>
            cases meldSec with
            | false =>
              simp only [Bool.not_eq_true']
              constructor
              · intro hph
                exact ⟨before, after, gyOwner, verb, actor, entersWith, libPos, rfl, hph⟩
              · rintro ⟨before', _, _, _, _, _, _, heq, hph⟩
                cases heq
                exact hph
            | true =>
              simp
          | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
            simp
        | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ =>
          simp
      | created _ _ | ceasedToExist _ =>
        simp
    | turn _ | combat _ | damage _ | life _ | permanent _ | player _ | cast _
    | stackObject _ | continuousEffect _ | delayedTrigger _ | triggerQueue _ =>
      simp

/-- CR 700.4 / CR 702.26b / CR 713.8: Exact characterization of `isCreatureToGraveyard`:
a creature dies iff it is a primary `ZoneEvent.moved` from `.battlefield` to `.graveyard gyOwner`
with `before.phasedOut = false` and `before.creature = true`. -/
theorem isCreatureToGraveyard_iff (e : GameEvent) :
    e.isCreatureToGraveyard = true ↔
      ∃ before after gyOwner verb actor entersWith libPos,
        e.change = .rules (.zone (.moved before after .battlefield (.graveyard gyOwner)
          verb actor entersWith libPos false)) ∧
        before.phasedOut = false ∧ before.creature = true := by
  unfold isCreatureToGraveyard
  cases hch : e.change with
  | engine _ =>
    simp
  | rules r =>
    cases r with
    | zone z =>
      cases z with
      | moved before after fromZ toZ verb actor entersWith libPos meldSec =>
        cases fromZ with
        | battlefield =>
          cases toZ with
          | graveyard gyOwner =>
            cases meldSec with
            | false =>
              simp only [Bool.and_eq_true, Bool.not_eq_true']
              constructor
              · intro ⟨hph, hcr⟩
                exact ⟨before, after, gyOwner, verb, actor, entersWith, libPos, rfl, hph, hcr⟩
              · rintro ⟨before', _, _, _, _, _, _, heq, hph, hcr⟩
                cases heq
                exact ⟨hph, hcr⟩
            | true =>
              simp
          | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
            simp
        | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ =>
          simp
      | created _ _ | ceasedToExist _ =>
        simp
    | turn _ | combat _ | damage _ | life _ | permanent _ | player _ | cast _
    | stackObject _ | continuousEffect _ | delayedTrigger _ | triggerQueue _ =>
      simp

/-- Every dying creature event is a dying permanent event. -/
theorem isCreatureToGraveyard_implies_isPermanentToGraveyard (e : GameEvent)
    (h : e.isCreatureToGraveyard = true) :
    e.isPermanentToGraveyard = true := by
  rcases (isCreatureToGraveyard_iff e).mp h with ⟨b, a, gy, v, act, ew, lp, hch, hph, _⟩
  exact (isPermanentToGraveyard_iff e).mpr ⟨b, a, gy, v, act, ew, lp, hch, hph⟩

/-- CR 700.4: Moving any phased-in permanent from `.battlefield` to `.graveyard gyOwner`
(via any `ZoneVerb` — `.destroy`, `.sacrifice`, `.put`, etc., and whether token or card)
satisfies `isPermanentToGraveyard`. -/
theorem isPermanentToGraveyard_of_moved (turn : Nat) (before after : EventObject)
    (gyOwner : PlayerId) (verb : ZoneVerb) (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = false) :
    isPermanentToGraveyard
      (.rules turn (.zone (.moved before after .battlefield (.graveyard gyOwner)
        verb actor entersWith libPos false)) cause bid) = true := by
  simp [isPermanentToGraveyard, GameEvent.change, hph]

/-- CR 700.4: Moving any phased-in creature from `.battlefield` to `.graveyard gyOwner`
(via any `ZoneVerb`, including tokens) satisfies `isCreatureToGraveyard`. -/
theorem isCreatureToGraveyard_of_moved (turn : Nat) (before after : EventObject)
    (gyOwner : PlayerId) (verb : ZoneVerb) (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = false) (hcr : before.creature = true) :
    isCreatureToGraveyard
      (.rules turn (.zone (.moved before after .battlefield (.graveyard gyOwner)
        verb actor entersWith libPos false)) cause bid) = true := by
  simp [isCreatureToGraveyard, GameEvent.change, hph, hcr]

/-- CR 700.4: Dying depends solely on moving from `.battlefield` to a graveyard, never on
the `ZoneVerb` (`.destroy`, `.sacrifice`, `.put`, etc.). -/
theorem isPermanentToGraveyard_verb_independent (turn : Nat) (before after : EventObject)
    (fromZ toZ : Zone) (v1 v2 : ZoneVerb) (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (bid : Option BatchId) :
    isPermanentToGraveyard
      (.rules turn (.zone (.moved before after fromZ toZ v1 actor entersWith libPos meldSec)) cause bid) =
    isPermanentToGraveyard
      (.rules turn (.zone (.moved before after fromZ toZ v2 actor entersWith libPos meldSec)) cause bid) := by
  cases fromZ <;> cases toZ <;> cases meldSec <;> rfl

/-- CR 700.4: Creature death classification is likewise independent of `ZoneVerb`. -/
theorem isCreatureToGraveyard_verb_independent (turn : Nat) (before after : EventObject)
    (fromZ toZ : Zone) (v1 v2 : ZoneVerb) (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (bid : Option BatchId) :
    isCreatureToGraveyard
      (.rules turn (.zone (.moved before after fromZ toZ v1 actor entersWith libPos meldSec)) cause bid) =
    isCreatureToGraveyard
      (.rules turn (.zone (.moved before after fromZ toZ v2 actor entersWith libPos meldSec)) cause bid) := by
  cases fromZ <;> cases toZ <;> cases meldSec <;> rfl

/-- CR 700.4 / CR 111.7: Tokens die identically to non-token permanents when put into a
graveyard from the battlefield (before ceasing to exist as a CR 704.5d SBA). -/
theorem isPermanentToGraveyard_token_independent (turn : Nat) (before after : EventObject)
    (tok : Bool) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId) :
    isPermanentToGraveyard
      (.rules turn (.zone (.moved { before with token := tok } after fromZ toZ verb actor entersWith libPos meldSec)) cause bid) =
    isPermanentToGraveyard
      (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid) := by
  cases fromZ <;> cases toZ <;> cases meldSec <;> rfl

/-- CR 700.4 / CR 111.7: Creature death classification is independent of `EventObject.token`. -/
theorem isCreatureToGraveyard_token_independent (turn : Nat) (before after : EventObject)
    (tok : Bool) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId) :
    isCreatureToGraveyard
      (.rules turn (.zone (.moved { before with token := tok } after fromZ toZ verb actor entersWith libPos meldSec)) cause bid) =
    isCreatureToGraveyard
      (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid) := by
  cases fromZ <;> cases toZ <;> cases meldSec <;> rfl

/-- CR 700.4: Moving a card into a graveyard from any zone other than `.battlefield`
(discarding from hand, milling from library, countering/resolving from stack, exile,
command, ante, outside, or graveyard) is never dying. -/
theorem isPermanentToGraveyard_false_of_fromZone_ne_battlefield (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hfrom : fromZ ≠ .battlefield) :
    isPermanentToGraveyard
      (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid) = false := by
  cases fromZ with
  | battlefield => exact absurd rfl hfrom
  | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ =>
    simp [isPermanentToGraveyard, GameEvent.change]

/-- CR 700.4: A creature card put into a graveyard from any non-battlefield zone does not die. -/
theorem isCreatureToGraveyard_false_of_fromZone_ne_battlefield (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hfrom : fromZ ≠ .battlefield) :
    isCreatureToGraveyard
      (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid) = false := by
  cases fromZ with
  | battlefield => exact absurd rfl hfrom
  | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ =>
    simp [isCreatureToGraveyard, GameEvent.change]

/-- CR 700.4 / CR 614.6: Moving a permanent from `.battlefield` to any zone other than a
graveyard (exile — including CR 614.6 death replacements — hand, library, stack, command,
ante, outside, or battlefield) is never dying. -/
theorem isPermanentToGraveyard_false_of_toZone_not_graveyard (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hto : ∀ q, toZ ≠ .graveyard q) :
    isPermanentToGraveyard
      (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid) = false := by
  cases toZ with
  | graveyard q => exact absurd rfl (hto q)
  | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
    cases fromZ <;> simp [isPermanentToGraveyard, GameEvent.change]

/-- CR 700.4 / CR 614.6: A creature leaving the battlefield to any non-graveyard zone does not die. -/
theorem isCreatureToGraveyard_false_of_toZone_not_graveyard (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hto : ∀ q, toZ ≠ .graveyard q) :
    isCreatureToGraveyard
      (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid) = false := by
  cases toZ with
  | graveyard q => exact absurd rfl (hto q)
  | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
    cases fromZ <;> simp [isCreatureToGraveyard, GameEvent.change]

/-- CR 702.26b / CR 700.4: A phased-out permanent is treated as though it does not exist
on the battlefield and does not die. -/
theorem isPermanentToGraveyard_false_of_phasedOut (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = true) :
    isPermanentToGraveyard
      (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid) = false := by
  cases fromZ <;> cases toZ <;> cases meldSec <;> simp [isPermanentToGraveyard, GameEvent.change, hph]

/-- CR 702.26b / CR 700.4: A phased-out creature does not register as a creature death. -/
theorem isCreatureToGraveyard_false_of_phasedOut (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = true) :
    isCreatureToGraveyard
      (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid) = false := by
  cases fromZ <;> cases toZ <;> cases meldSec <;> simp [isCreatureToGraveyard, GameEvent.change, hph]

/-- CR 713.8 / CR 700.4: The secondary half of a splitting melded permanent does not double-count
as a second permanent dying. -/
theorem isPermanentToGraveyard_false_of_meldSplitSecondary (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId) :
    isPermanentToGraveyard
      (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos true)) cause bid) = false := by
  cases fromZ <;> cases toZ <;> simp [isPermanentToGraveyard, GameEvent.change]

/-- CR 713.8 / CR 700.4: The secondary half of a splitting melded creature does not double-count
as a second creature dying. -/
theorem isCreatureToGraveyard_false_of_meldSplitSecondary (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId) :
    isCreatureToGraveyard
      (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos true)) cause bid) = false := by
  cases fromZ <;> cases toZ <;> simp [isCreatureToGraveyard, GameEvent.change]

/-- A non-creature permanent put into a graveyard from the battlefield is not a creature death
(while still satisfying `isPermanentToGraveyard`). -/
theorem isCreatureToGraveyard_false_of_noncreature (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hnc : before.creature = false) :
    isCreatureToGraveyard
      (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid) = false := by
  cases fromZ <;> cases toZ <;> cases meldSec <;> simp [isCreatureToGraveyard, GameEvent.change, hnc]

/-- Creating an object is never dying. -/
theorem isPermanentToGraveyard_false_of_created (turn : Nat) (obj : EventObject)
    (ctrl : PlayerId) (cause : EventCause) (bid : Option BatchId) :
    isPermanentToGraveyard (.rules turn (.zone (.created obj ctrl)) cause bid) = false := rfl

/-- An object ceasing to exist (e.g., player departure CR 800.4a or token SBA CR 704.5d) is never dying. -/
theorem isPermanentToGraveyard_false_of_ceasedToExist (turn : Nat) (obj : EventObject)
    (cause : EventCause) (bid : Option BatchId) :
    isPermanentToGraveyard (.rules turn (.zone (.ceasedToExist obj)) cause bid) = false := rfl

/-- Engine-internal events are never dying. -/
theorem isPermanentToGraveyard_false_of_engine (turn : Nat) (c : EngineChange)
    (bid : Option BatchId) :
    isPermanentToGraveyard (.engine turn c bid) = false := rfl

/-- CR 700.4 / CR 614.1: `ReplacementWatch.wouldDie` watches exactly `isCreatureToGraveyard`. -/
theorem watches_wouldDie_eq (e : GameEvent) :
    e.watches .wouldDie = e.isCreatureToGraveyard := rfl

/-- CR 700.4 / CR 614.1: `ReplacementWatch.wouldEnterGraveyardFromBattlefield` watches
exactly `isPermanentToGraveyard`. -/
theorem watches_wouldEnterGraveyardFromBattlefield_eq (e : GameEvent) :
    e.watches .wouldEnterGraveyardFromBattlefield = e.isPermanentToGraveyard := rfl

theorem watches_wouldDie_implies_wouldEnterGraveyardFromBattlefield (e : GameEvent)
    (h : e.watches .wouldDie = true) :
    e.watches .wouldEnterGraveyardFromBattlefield = true :=
  isCreatureToGraveyard_implies_isPermanentToGraveyard e h

theorem watches_wouldDie_false_of_fromZone_ne_battlefield (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId) (hfrom : fromZ ≠ .battlefield) :
    watches (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid)
      .wouldDie = false :=
  isCreatureToGraveyard_false_of_fromZone_ne_battlefield turn before after fromZ toZ verb actor
    entersWith libPos meldSec cause bid hfrom

theorem watches_wouldDie_false_of_toZone_not_graveyard (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId) (hto : ∀ q, toZ ≠ .graveyard q) :
    watches (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid)
      .wouldDie = false :=
  isCreatureToGraveyard_false_of_toZone_not_graveyard turn before after fromZ toZ verb actor
    entersWith libPos meldSec cause bid hto

theorem watches_wouldEnterGraveyardFromBattlefield_false_of_fromZone_ne_battlefield (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId) (hfrom : fromZ ≠ .battlefield) :
    watches (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid)
      .wouldEnterGraveyardFromBattlefield = false :=
  isPermanentToGraveyard_false_of_fromZone_ne_battlefield turn before after fromZ toZ verb actor
    entersWith libPos meldSec cause bid hfrom

theorem watches_wouldEnterGraveyardFromBattlefield_false_of_toZone_not_graveyard (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId) (hto : ∀ q, toZ ≠ .graveyard q) :
    watches (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid)
      .wouldEnterGraveyardFromBattlefield = false :=
  isPermanentToGraveyard_false_of_toZone_not_graveyard turn before after fromZ toZ verb actor
    entersWith libPos meldSec cause bid hto

/-! ### 3. Turn-Range Death Counting & History Queries -/

private def countListDies (l : List Nat) (f : (i : Nat) → i ∈ l → Bool) (init : Nat) : Nat :=
  Id.run (forIn' l init fun i hi acc => pure (ForInStep.yield (if f i hi then acc + 1 else acc)))

private theorem countListDies_nil (f : (i : Nat) → i ∈ [] → Bool) (init : Nat) :
    countListDies [] f init = init := rfl

private theorem countListDies_cons (a : Nat) (t : List Nat) (f : (i : Nat) → i ∈ a :: t → Bool)
    (init : Nat) :
    countListDies (a :: t) f init =
      countListDies t (fun i hi => f i (List.mem_cons_of_mem a hi))
        (if f a List.mem_cons_self then init + 1 else init) := by
  unfold countListDies
  simp only [List.forIn'_cons]
  rfl

private theorem countListDies_congr (l : List Nat) (f g : (i : Nat) → i ∈ l → Bool) (init : Nat)
    (h : ∀ i (hi : i ∈ l), f i hi = g i hi) :
    countListDies l f init = countListDies l g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    rw [countListDies_cons, countListDies_cons, h a List.mem_cons_self]
    exact ih (fun i hi => f i (List.mem_cons_of_mem a hi))
      (fun i hi => g i (List.mem_cons_of_mem a hi)) _
      (fun i hi => h i (List.mem_cons_of_mem a hi))

private theorem countListDies_cast (l1 l2 : List Nat) (hl : l1 = l2)
    (f : (i : Nat) → i ∈ l1 → Bool) (g : (i : Nat) → i ∈ l2 → Bool) (init : Nat)
    (hfg : ∀ i (h1 : i ∈ l1) (h2 : i ∈ l2), f i h1 = g i h2) :
    countListDies l1 f init = countListDies l2 g init := by
  subst hl
  exact countListDies_congr l1 f g init (fun i hi => hfg i hi hi)

private theorem countListDies_append (l1 l2 : List Nat) (f : (i : Nat) → i ∈ l1 ++ l2 → Bool)
    (init : Nat) :
    countListDies (l1 ++ l2) f init =
      countListDies l2 (fun i hi => f i (List.mem_append_right l1 hi))
        (countListDies l1 (fun i hi => f i (List.mem_append_left l2 hi)) init) := by
  induction l1 generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append]
    rw [countListDies_cons, countListDies_cons]
    exact ih (fun i hi => f i (List.mem_cons_of_mem a hi)) _

private theorem forIn'_id_congr_dies {α : Type} (l : List Nat) (init : α)
    (f g : (i : Nat) → i ∈ l → α → Id (ForInStep α))
    (h : ∀ i (hi : i ∈ l) acc, f i hi acc = g i hi acc) :
    Id.run (forIn' l init f) = Id.run (forIn' l init g) := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.forIn'_cons]
    rw [h a List.mem_cons_self init]
    cases g a List.mem_cons_self init with
    | done b => rfl
    | yield b =>
      exact ih b
        (fun i hi acc => f i (List.mem_cons_of_mem a hi) acc)
        (fun i hi acc => g i (List.mem_cons_of_mem a hi) acc)
        (fun i hi acc => h i (List.mem_cons_of_mem a hi) acc)

private theorem range_size_eq_dies (lo stop : Nat) : [lo:stop].size = stop - lo := by
  simp [Std.Legacy.Range.size]

private theorem forIn'_id_nil_of_eq {α : Type} {l : List Nat} (hl : l = []) (init : α)
    (f : (a : Nat) → a ∈ l → α → Id (ForInStep α)) :
    Id.run (forIn' l init f) = init := by
  subst hl
  rfl

private theorem creatureDeaths_eq_countListDies (events : Array GameEvent) (turn : Nat)
    (lo hi : Nat) :
    creatureDeaths events turn lo hi =
      countListDies (List.range' lo (min hi events.size - lo)) (fun i hiMem =>
        have hlt : i < events.size := by
          have hmem := List.mem_range'.mp hiMem
          omega
        (events[i]'hlt).turn == turn && (events[i]'hlt).isCreatureToGraveyard) 0 := by
  unfold creatureDeaths foldTurnRange
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  have h1 :
      Id.run (forIn' (List.range' lo [lo:min hi events.size].size) 0 fun a h __s =>
        have hlt : a < events.size := by
          have hmem := List.mem_range'.mp h
          have hsz := range_size_eq_dies lo (min hi events.size)
          omega
        if (events[a]'hlt).turn == turn then
          pure (ForInStep.yield
            (if (events[a]'hlt).isCreatureToGraveyard then __s + 1 else __s))
        else pure (ForInStep.yield __s)) =
      countListDies (List.range' lo [lo:min hi events.size].size) (fun a h =>
        have hlt : a < events.size := by
          have hmem := List.mem_range'.mp h
          have hsz := range_size_eq_dies lo (min hi events.size)
          omega
        (events[a]'hlt).turn == turn && (events[a]'hlt).isCreatureToGraveyard) 0 := by
    unfold countListDies
    apply forIn'_id_congr_dies
    intro a h acc
    have hlt : a < events.size := by
      have hmem := List.mem_range'.mp h
      have hsz := range_size_eq_dies lo (min hi events.size)
      omega
    cases ht : (events[a]'hlt).turn == turn <;>
      cases hc : (events[a]'hlt).isCreatureToGraveyard <;>
      simp [ht, hc]
  refine Eq.trans h1 ?_
  exact countListDies_cast _ _ (by rw [range_size_eq_dies]) _ _ 0 (fun _ _ _ => rfl)

theorem creatureDeaths_empty (turn : Nat) :
    creatureDeaths #[] turn = 0 := by
  rw [creatureDeaths_eq_countListDies]
  rfl

/-- Exact push recurrence for `GameEvent.creatureDeaths`: appending `e` increases the count
by `1` iff `e.turn = turn` and `e.isCreatureToGraveyard = true`. -/
theorem creatureDeaths_push (events : Array GameEvent) (e : GameEvent) (turn : Nat) :
    creatureDeaths (events.push e) turn =
      creatureDeaths events turn +
        if e.turn == turn && e.isCreatureToGraveyard then 1 else 0 := by
  rw [creatureDeaths_eq_countListDies, creatureDeaths_eq_countListDies]
  have hpushL : List.range' 0 (min (events.push e).size (events.push e).size - 0) =
      List.range' 0 events.size ++ [events.size] := by
    simp only [Array.size_push, Nat.min_self, Nat.sub_zero]
    simpa [List.range'_one] using
      (List.range'_append (s := 0) (m := events.size) (n := 1) (step := 1)).symm
  have hselfL : List.range' 0 (min events.size events.size - 0) = List.range' 0 events.size := by
    simp only [Nat.min_self, Nat.sub_zero]
  have hcast1 := countListDies_cast _ _ hpushL
    (fun i hiMem =>
      have hlt : i < (events.push e).size := by
        have hmem := List.mem_range'.mp hiMem; omega
      ((events.push e)[i]'hlt).turn == turn && ((events.push e)[i]'hlt).isCreatureToGraveyard)
    (fun i hiMem =>
      have hlt : i < (events.push e).size := by
        rw [← hpushL] at hiMem
        have hmem := List.mem_range'.mp hiMem; omega
      ((events.push e)[i]'hlt).turn == turn && ((events.push e)[i]'hlt).isCreatureToGraveyard)
    0 (fun _ _ _ => rfl)
  have hcast2 := countListDies_cast _ _ hselfL
    (fun i hiMem =>
      have hlt : i < events.size := by
        have hmem := List.mem_range'.mp hiMem; omega
      (events[i]'hlt).turn == turn && (events[i]'hlt).isCreatureToGraveyard)
    (fun i hiMem =>
      have hlt : i < events.size := by
        have hmem := List.mem_range'.mp hiMem; omega
      (events[i]'hlt).turn == turn && (events[i]'hlt).isCreatureToGraveyard)
    0 (fun _ _ _ => rfl)
  rw [hcast1, hcast2, countListDies_append]
  have hleft :
      countListDies (List.range' 0 events.size)
        (fun i hiMem =>
          ((events.push e)[i]'(by
            have hmem := List.mem_range'.mp hiMem
            simp only [Array.size_push]
            omega)).turn == turn &&
          ((events.push e)[i]'(by
            have hmem := List.mem_range'.mp hiMem
            simp only [Array.size_push]
            omega)).isCreatureToGraveyard) 0 =
      countListDies (List.range' 0 events.size)
        (fun i hiMem =>
          (events[i]'(by have hmem := List.mem_range'.mp hiMem; omega)).turn == turn &&
          (events[i]'(by have hmem := List.mem_range'.mp hiMem; omega)).isCreatureToGraveyard) 0 := by
    apply countListDies_congr
    intro i hiMem
    have hlt : i < events.size := by have hmem := List.mem_range'.mp hiMem; omega
    simp [Array.getElem_push_lt hlt]
  rw [hleft, countListDies_cons, countListDies_nil]
  simp only [Array.getElem_push_eq]
  cases (e.turn == turn && e.isCreatureToGraveyard) <;> simp

/-- Pushing any non-creature-death event (e.g., discard, mill, exile, bounce, non-creature
permanent, phased-out, meld secondary, or other turn) leaves `creatureDeaths` unchanged. -/
theorem creatureDeaths_push_non_death (events : Array GameEvent) (e : GameEvent) (turn : Nat)
    (hnd : e.turn ≠ turn ∨ e.isCreatureToGraveyard = false) :
    creatureDeaths (events.push e) turn = creatureDeaths events turn := by
  rw [creatureDeaths_push]
  rcases hnd with hne | hfalse
  · have hb : (e.turn == turn) = false := beq_false_of_ne hne
    simp [hb]
  · simp [hfalse]

/-- Moving a card out of a graveyard later in the turn does not alter `creatureDeaths`. -/
theorem creatureDeaths_push_leave_graveyard (events : Array GameEvent) (turn : Nat)
    (before after : EventObject) (gyOwner : PlayerId) (toZ : Zone) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId) :
    creatureDeaths (events.push (.rules turn (.zone (.moved before after (.graveyard gyOwner) toZ
      verb actor entersWith libPos meldSec)) cause bid)) turn =
    creatureDeaths events turn :=
  creatureDeaths_push_non_death events _ turn
    (Or.inr (isCreatureToGraveyard_false_of_fromZone_ne_battlefield turn before after
      (.graveyard gyOwner) toZ verb actor entersWith libPos meldSec cause bid (fun h => by cases h)))

theorem creatureDeaths_mono_push (events : Array GameEvent) (e : GameEvent) (turn : Nat) :
    creatureDeaths events turn ≤ creatureDeaths (events.push e) turn := by
  rw [creatureDeaths_push]
  omega

theorem creatureDeaths_singleton_moved (turn : Nat) (before after : EventObject)
    (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (bid : Option BatchId) :
    creatureDeaths #[.rules turn (.zone (.moved before after fromZ toZ
      verb actor entersWith libPos meldSec)) cause bid] turn =
    if isCreatureToGraveyard (.rules turn (.zone (.moved before after fromZ toZ
      verb actor entersWith libPos meldSec)) cause bid) then 1 else 0 := by
  have h := creatureDeaths_push #[] (.rules turn (.zone (.moved before after fromZ toZ
    verb actor entersWith libPos meldSec)) cause bid) turn
  rw [creatureDeaths_empty] at h
  simpa [GameEvent.turn] using h

/-- CR 700.4 / CR 713.8: A melded creature dying (primary `meldSplitSecondary = false` plus
secondary `meldSplitSecondary = true`) counts as exactly `1` creature death. -/
theorem creatureDeaths_meld_pair (turn : Nat) (before after1 after2 : EventObject)
    (gyOwner : PlayerId) (verb : ZoneVerb) (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = false) (hcr : before.creature = true) :
    let e1 : GameEvent := .rules turn (.zone (.moved before after1 .battlefield (.graveyard gyOwner)
      verb actor entersWith libPos false)) cause bid
    let e2 : GameEvent := .rules turn (.zone (.moved before after2 .battlefield (.graveyard gyOwner)
      verb actor entersWith libPos true)) cause bid
    creatureDeaths #[e1, e2] turn = 1 := by
  intro e1 e2
  have hpush2 : #[e1, e2] = (#[e1] : Array GameEvent).push e2 := rfl
  rw [hpush2, creatureDeaths_push]
  have he2 : e2.isCreatureToGraveyard = false :=
    isCreatureToGraveyard_false_of_meldSplitSecondary turn before after2 .battlefield
      (.graveyard gyOwner) verb actor entersWith libPos cause bid
  simp only [he2, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [creatureDeaths_singleton_moved]
  have he1 : isCreatureToGraveyard (.rules turn (.zone (.moved before after1 .battlefield (.graveyard gyOwner)
      verb actor entersWith libPos false)) cause bid) = true :=
    isCreatureToGraveyard_of_moved turn before after1 gyOwner verb actor entersWith libPos cause bid hph hcr
  simp [he1]

theorem creatureDeaths_other_turn_zero (e : GameEvent) (turn : Nat) (hne : e.turn ≠ turn) :
    creatureDeaths #[e] turn = 0 := by
  have h := creatureDeaths_push_non_death #[] e turn (Or.inl hne)
  rw [creatureDeaths_empty] at h
  exact h

theorem creaturesToGraveyard_empty (turn : Nat) :
    creaturesToGraveyard #[] turn = #[] := by
  simp [creaturesToGraveyard, foldTurnRange]

theorem creaturesToGraveyard_singleton_died (turn : Nat) (before after : EventObject)
    (gyOwner : PlayerId) (afterId : ObjectId) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = false) (hcr : before.creature = true)
    (hid : after.id = some afterId) :
    creaturesToGraveyard #[.rules turn (.zone (.moved before after .battlefield (.graveyard gyOwner)
      verb actor entersWith libPos false)) cause bid] turn = #[afterId] := by
  unfold creaturesToGraveyard foldTurnRange
  simp [GameEvent.turn, GameEvent.change, hph, hcr, hid]

theorem creaturesToGraveyard_singleton_non_battlefield (turn : Nat) (before after : EventObject)
    (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (bid : Option BatchId)
    (hfrom : fromZ ≠ .battlefield) :
    creaturesToGraveyard #[.rules turn (.zone (.moved before after fromZ toZ
      verb actor entersWith libPos meldSec)) cause bid] turn = #[] := by
  cases fromZ with
  | battlefield => exact absurd rfl hfrom
  | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ =>
    unfold creaturesToGraveyard foldTurnRange
    simp [GameEvent.turn, GameEvent.change]

theorem creaturesToGraveyard_singleton_non_graveyard (turn : Nat) (before after : EventObject)
    (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (bid : Option BatchId)
    (hto : ∀ q, toZ ≠ .graveyard q) :
    creaturesToGraveyard #[.rules turn (.zone (.moved before after fromZ toZ
      verb actor entersWith libPos meldSec)) cause bid] turn = #[] := by
  cases toZ with
  | graveyard q => exact absurd rfl (hto q)
  | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
    cases fromZ <;> unfold creaturesToGraveyard foldTurnRange <;> simp [GameEvent.turn, GameEvent.change]

theorem lastDiedAttacker_empty : lastDiedAttacker #[] = none := rfl

theorem lastDiedAttacker_push_died_attacker (events : Array GameEvent) (turn : Nat)
    (before after : EventObject) (gyOwner : PlayerId) (afterId : ObjectId) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = false) (hcr : before.creature = true)
    (hatk : before.attacking = true) (hid : after.id = some afterId) :
    lastDiedAttacker (events.push (.rules turn (.zone (.moved before after .battlefield
      (.graveyard gyOwner) verb actor entersWith libPos false)) cause bid)) = some afterId := by
  unfold lastDiedAttacker
  rw [Array.findSomeRev?_push]
  simp [GameEvent.change, hph, hcr, hatk, hid]

theorem lastDiedAttacker_push_meldSplitSecondary (events : Array GameEvent) (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId) :
    lastDiedAttacker (events.push (.rules turn (.zone (.moved before after fromZ toZ
      verb actor entersWith libPos true)) cause bid)) = lastDiedAttacker events := by
  unfold lastDiedAttacker
  rw [Array.findSomeRev?_push]
  cases fromZ <;> cases toZ <;> simp [GameEvent.change]

theorem lastDiedAttacker_push_non_battlefield (events : Array GameEvent) (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId) (hfrom : fromZ ≠ .battlefield) :
    lastDiedAttacker (events.push (.rules turn (.zone (.moved before after fromZ toZ
      verb actor entersWith libPos meldSec)) cause bid)) = lastDiedAttacker events := by
  unfold lastDiedAttacker
  rw [Array.findSomeRev?_push]
  cases fromZ with
  | battlefield => exact absurd rfl hfrom
  | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ =>
    simp [GameEvent.change]

theorem lastDiedAttacker_push_non_graveyard (events : Array GameEvent) (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId) (hto : ∀ q, toZ ≠ .graveyard q) :
    lastDiedAttacker (events.push (.rules turn (.zone (.moved before after fromZ toZ
      verb actor entersWith libPos meldSec)) cause bid)) = lastDiedAttacker events := by
  unfold lastDiedAttacker
  rw [Array.findSomeRev?_push]
  cases toZ with
  | graveyard q => exact absurd rfl (hto q)
  | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
    cases fromZ <;> simp [GameEvent.change]

theorem lastDiedAttacker_push_non_attacking (events : Array GameEvent) (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId) (hnatk : before.attacking = false) :
    lastDiedAttacker (events.push (.rules turn (.zone (.moved before after fromZ toZ
      verb actor entersWith libPos meldSec)) cause bid)) = lastDiedAttacker events := by
  unfold lastDiedAttacker
  rw [Array.findSomeRev?_push]
  cases fromZ <;> cases toZ <;> cases meldSec <;> simp [GameEvent.change, hnatk]

end GameEvent

namespace Game

theorem loggedCreatureDeaths_eq (g : Game) :
    g.loggedCreatureDeaths =
      let (lo, hi) := g.turnEventRange g.turnNumber
      GameEvent.creatureDeaths g.events g.turnNumber lo hi := rfl

theorem loggedCreatureDeaths_empty (g : Game) (he : g.events = #[]) :
    g.loggedCreatureDeaths = 0 := by
  unfold loggedCreatureDeaths
  dsimp only
  rw [GameEvent.creatureDeaths_eq_countListDies, he]
  have h0 : min (g.turnEventRange g.turnNumber).2 (#[] : Array GameEvent).size -
      (g.turnEventRange g.turnNumber).1 = 0 := by simp
  rw [GameEvent.countListDies_cast _ [] (by rw [h0]; rfl) _ (fun _ _ => false) 0
    (fun _ _ h2 => by cases h2)]
  rfl

end Game

/-! ### 4. Unified `EvalExpr` & Layer-4 Evaluation (CR 700.4) -/

namespace EvalExpr

/-- CR 700.4 / CR 702.26b: Exact characterization of
`ObjectHistoryPred.putIntoGraveyardFromBattlefieldThisTurn` under `evalObjectPredWith`: holds
iff `v` has an `ObjectId` `oid` and some event in the current turn range moved a phased-in
(`!before.phasedOut`) permanent from `.battlefield` to `.graveyard _` resulting in
`after.id = some oid` (covering both meld halves under CR 713.8). -/
theorem evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_eq
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (v : ObjectView) :
    evalObjectPredWith ops g env v (.history .putIntoGraveyardFromBattlefieldThisTurn) =
      match v.id? with
      | none => false
      | some oid =>
        let st := boardState g env
        let (lo, hi) := st.turnEventRange st.turnNumber
        GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
          match e.change with
          | .rules (.zone (.moved before after .battlefield (.graveyard _) ..)) =>
            !before.phasedOut && after.id == some oid
          | _ => false) lo hi := by
  unfold evalObjectPredWith defaultEvalFuel evalObjectPredFuel
  rfl

theorem evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_false_of_none_id
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (v : ObjectView)
    (hnone : v.id? = none) :
    evalObjectPredWith ops g env v (.history .putIntoGraveyardFromBattlefieldThisTurn) = false := by
  rw [evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_eq, hnone]

theorem evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_empty
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (v : ObjectView)
    (he : (boardState g env).events = #[]) :
    evalObjectPredWith ops g env v (.history .putIntoGraveyardFromBattlefieldThisTurn) = false := by
  rw [evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_eq]
  cases v.id? with
  | none => rfl
  | some oid =>
    dsimp only
    unfold GameEvent.anyTurnRange
    rw [he]
    simp

/-- CR 700.4 / CR 702.26b / CR 713.8: When the sole event on the current turn moved a phased-in
(`before.phasedOut = false`) object from `.battlefield` to `.graveyard gyOwner` with
`after.id = some oid`, `putIntoGraveyardFromBattlefieldThisTurn` holds for any view with
`v.id? = some oid` (for both `meldSec = false` and `meldSec = true`). -/
theorem evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_singleton_died
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (v : ObjectView) (oid : ObjectId)
    (before after : EventObject) (gyOwner : PlayerId) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hvid : v.id? = some oid)
    (hph : before.phasedOut = false)
    (hid : after.id = some oid)
    (hev : (boardState g env).events = #[.rules (boardState g env).turnNumber
      (.zone (.moved before after .battlefield (.graveyard gyOwner) verb actor entersWith libPos meldSec))
      cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 1)) :
    evalObjectPredWith ops g env v (.history .putIntoGraveyardFromBattlefieldThisTurn) = true := by
  rw [evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_eq, hvid]
  dsimp only
  rw [hrange]
  unfold GameEvent.anyTurnRange
  simp [hev, GameEvent.turn, GameEvent.change, hph, hid]

/-- CR 700.4 / CR 702.26b: A phased-out permanent (`before.phasedOut = true`) is treated as
though it does not exist, so moving it to a graveyard never satisfies
`putIntoGraveyardFromBattlefieldThisTurn`. -/
theorem evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_singleton_phasedOut
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (v : ObjectView)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = true)
    (hev : (boardState g env).events = #[.rules (boardState g env).turnNumber
      (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec))
      cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 1)) :
    evalObjectPredWith ops g env v (.history .putIntoGraveyardFromBattlefieldThisTurn) = false := by
  rw [evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_eq]
  cases v.id? with
  | none => rfl
  | some oid =>
    dsimp only
    rw [hrange]
    unfold GameEvent.anyTurnRange
    cases fromZ <;> cases toZ <;> simp [hev, GameEvent.turn, GameEvent.change, hph]

private theorem forIn'_id_two_of_eq {α β : Type} {xs : List α} {x0 x1 : α}
    (h : xs = [x0, x1]) (init : β) (f : (a : α) → a ∈ xs → β → Id (ForInStep β)) :
    forIn' xs init f =
      match (f x0 (h ▸ List.mem_cons_self) init).run with
      | .done b => pure b
      | .yield b =>
        match (f x1 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self) b).run with
        | .done b' => pure b'
        | .yield b' => pure b' := by
  subst h
  rfl

/-- CR 700.4 / CR 713.8: When a phased-in melded permanent dies and splits into two graveyard
cards (primary `meldSplitSecondary = false` with `after1.id = some oid1`, secondary
`meldSplitSecondary = true` with `after2.id = some oid2`), BOTH graveyard cards satisfy
`putIntoGraveyardFromBattlefieldThisTurn`. -/
theorem evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_meld_pair
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v1 v2 : ObjectView) (oid1 oid2 : ObjectId)
    (before after1 after2 : EventObject) (gyOwner : PlayerId) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId)
    (hv1 : v1.id? = some oid1) (hv2 : v2.id? = some oid2)
    (hph : before.phasedOut = false)
    (hid1 : after1.id = some oid1) (hid2 : after2.id = some oid2)
    (hev : (boardState g env).events = #[
      .rules (boardState g env).turnNumber
        (.zone (.moved before after1 .battlefield (.graveyard gyOwner) verb actor entersWith libPos false))
        cause bid,
      .rules (boardState g env).turnNumber
        (.zone (.moved before after2 .battlefield (.graveyard gyOwner) verb actor entersWith libPos true))
        cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 2)) :
    evalObjectPredWith ops g env v1 (.history .putIntoGraveyardFromBattlefieldThisTurn) = true ∧
    evalObjectPredWith ops g env v2 (.history .putIntoGraveyardFromBattlefieldThisTurn) = true := by
  have hlist : List.range' 0 [:min 2 #[
      GameEvent.rules (boardState g env).turnNumber
        (.zone (.moved before after1 .battlefield (.graveyard gyOwner) verb actor entersWith libPos false))
        cause bid,
      GameEvent.rules (boardState g env).turnNumber
        (.zone (.moved before after2 .battlefield (.graveyard gyOwner) verb actor entersWith libPos true))
        cause bid].size].size = [0, 1] := by
    simp [Std.Legacy.Range.size, List.range']
  constructor
  · rw [evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_eq, hv1]
    dsimp only
    rw [hrange]
    unfold GameEvent.anyTurnRange
    rw [hev]
    dsimp only [Id.run]
    rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    dsimp only [Std.Legacy.Range.start, Std.Legacy.Range.step, Bind.bind, Pure.pure]
    rw [forIn'_id_two_of_eq hlist]
    simp [Id.run, GameEvent.turn, GameEvent.change, hph, hid1]
    rfl
  · rw [evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_eq, hv2]
    dsimp only
    rw [hrange]
    unfold GameEvent.anyTurnRange
    rw [hev]
    dsimp only [Id.run]
    rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    dsimp only [Std.Legacy.Range.start, Std.Legacy.Range.step, Bind.bind, Pure.pure]
    rw [forIn'_id_two_of_eq hlist]
    simp [Id.run, GameEvent.turn, GameEvent.change, hph, hid2]
    by_cases h12 : after1.id = some oid2
    · simp [h12]; rfl
    · simp [h12]; rfl

/-- CR 700.4: Putting a card into a graveyard from any non-battlefield zone (hand, library,
stack, exile, etc.) never satisfies `putIntoGraveyardFromBattlefieldThisTurn`. -/
theorem evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_singleton_fromZone_ne_battlefield
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (v : ObjectView)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hfrom : fromZ ≠ .battlefield)
    (hev : (boardState g env).events = #[.rules (boardState g env).turnNumber
      (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec))
      cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 1)) :
    evalObjectPredWith ops g env v (.history .putIntoGraveyardFromBattlefieldThisTurn) = false := by
  rw [evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_eq]
  cases v.id? with
  | none => rfl
  | some oid =>
    dsimp only
    rw [hrange]
    unfold GameEvent.anyTurnRange
    cases fromZ with
    | battlefield => exact absurd rfl hfrom
    | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ =>
      simp [hev, GameEvent.turn, GameEvent.change]

/-- CR 700.4 / CR 614.6: Leaving the battlefield to any non-graveyard zone (exile, hand,
library, etc.) never satisfies `putIntoGraveyardFromBattlefieldThisTurn`. -/
theorem evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_singleton_toZone_not_graveyard
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (v : ObjectView)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hto : ∀ q, toZ ≠ .graveyard q)
    (hev : (boardState g env).events = #[.rules (boardState g env).turnNumber
      (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec))
      cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 1)) :
    evalObjectPredWith ops g env v (.history .putIntoGraveyardFromBattlefieldThisTurn) = false := by
  rw [evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_eq]
  cases v.id? with
  | none => rfl
  | some oid =>
    dsimp only
    rw [hrange]
    unfold GameEvent.anyTurnRange
    cases toZ with
    | graveyard q => exact absurd rfl (hto q)
    | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
      cases fromZ <;> simp [hev, GameEvent.turn, GameEvent.change]

/-- CR 700.4: On an empty event log, `countTurnEventsWith st .died` returns `0`. -/
theorem countTurnEventsWith_died_empty (st : Game) (pids : Array PlayerId) (anyPlayer : Bool)
    (matchesPred : Nat → EventObject → Bool)
    (he : st.events = #[]) :
    countTurnEventsWith st .died pids anyPlayer matchesPred = 0 := by
  cases st with
  | mk core s1 s2 s3 s4 evs =>
    dsimp only at he
    subst he
    unfold countTurnEventsWith
    dsimp only [Id.run]
    rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    dsimp only [Std.Legacy.Range.start, Std.Legacy.Range.step, Bind.bind, Pure.pure]
    have hnil : List.range' ((Game.mk core s1 s2 s3 s4 #[]).turnEventRange core.turnNumber).1
      [((Game.mk core s1 s2 s3 s4 #[]).turnEventRange core.turnNumber).1 :
       min ((Game.mk core s1 s2 s3 s4 #[]).turnEventRange core.turnNumber).2
        (#[] : Array GameEvent).size].size = [] := by
      simp [Std.Legacy.Range.size]
    change Int.ofNat (Id.run (forIn' (List.range' ((Game.mk core s1 s2 s3 s4 #[]).turnEventRange core.turnNumber).1
      [((Game.mk core s1 s2 s3 s4 #[]).turnEventRange core.turnNumber).1 :
       min ((Game.mk core s1 s2 s3 s4 #[]).turnEventRange core.turnNumber).2
        (#[] : Array GameEvent).size].size) ((0 : Nat), (#[] : Array ObjectId), (#[] : Array ObjectId)) _)).1 = 0
    rw [GameEvent.forIn'_id_nil_of_eq hnil]
    rfl

private theorem evalValueWith_countTurnEvents_died_zero_of_count
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (who : PlayerFilter) (pred : ObjectPred)
    (hzero : ∀ pids anyPlayer,
      countTurnEventsWith (boardState g env) .died pids anyPlayer (fun i snap =>
        evalObjectPredFuel ops g { env with eventIdx? := some i } (.lki snap) pred {} 4095) = 0) :
    evalValueWith ops g env (.countTurnEvents .died who pred) = 0 := by
  have h : ∃ (pids : Array PlayerId) (anyPlayer : Bool),
      evalValueWith ops g env (.countTurnEvents .died who pred) =
        if pids.isEmpty then 0
        else countTurnEventsWith (boardState g env) .died pids anyPlayer (fun i snap =>
          evalObjectPredFuel ops g { env with eventIdx? := some i } (.lki snap) pred {} 4095) :=
    ⟨_, _, rfl⟩
  rcases h with ⟨pids, anyPlayer, heq⟩
  rw [heq]
  split
  · rfl
  · exact hzero pids anyPlayer

private theorem evalValueWith_countTurnEvents_died_any_eq
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (pred : ObjectPred) :
    evalValueWith ops g env (.countTurnEvents .died .any pred) =
      let st := boardState g env
      let pids := st.players.filterMap fun pl => some pl.id
      if pids.isEmpty then 0
      else countTurnEventsWith st .died pids true (fun i snap =>
        evalObjectPredFuel ops g { env with eventIdx? := some i } (.lki snap) pred {} 4095) := rfl

private theorem evalValueWith_countTurnEvents_died_you_eq
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (pred : ObjectPred) :
    evalValueWith ops g env (.countTurnEvents .died .you pred) =
      let st := boardState g env
      let pids := st.players.filterMap fun pl =>
        if pl.id == env.controller then some pl.id else none
      if pids.isEmpty then 0
      else countTurnEventsWith st .died pids false (fun i snap =>
        evalObjectPredFuel ops g { env with eventIdx? := some i } (.lki snap) pred {} 4095) := rfl

/-- CR 700.4: On an empty event log, `EvalExpr.evalValueWith` for `ValueExpr.countTurnEvents .died`
returns `0` for every player filter `who` and object predicate `pred`. -/
theorem evalValueWith_countTurnEvents_died_empty (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (who : PlayerFilter) (pred : ObjectPred)
    (he : (boardState g env).events = #[]) :
    evalValueWith ops g env (.countTurnEvents .died who pred) = 0 :=
  evalValueWith_countTurnEvents_died_zero_of_count ops g env who pred fun pids anyPlayer =>
    countTurnEventsWith_died_empty (boardState g env) pids anyPlayer _ he

private theorem array_filterMap_players_id_nonempty_of_mem {ps : Array Player} {pl : Player}
    (hmem : pl ∈ ps) :
    (ps.filterMap fun pl => some pl.id).isEmpty = false := by
  have hmemId : pl.id ∈ (ps.filterMap fun pl => some pl.id) := by
    rw [Array.mem_filterMap]
    exact ⟨pl, hmem, rfl⟩
  cases his : (ps.filterMap fun pl => some pl.id).isEmpty with
  | false => rfl
  | true =>
    have hsz : (ps.filterMap fun pl => some pl.id).size = 0 := by
      simpa [Array.isEmpty] using his
    have hpos : 0 < (ps.filterMap fun pl => some pl.id).size := Array.size_pos_of_mem hmemId
    omega

/-- CR 700.4 / CR 702.69a / CR 702.26b / CR 713.8: Exact runtime evaluation of
`ValueExpr.countTurnEvents .died .any pred` under `EvalExpr.evalValueWith` on a singleton
phased-in primary `.battlefield → .graveyard gyOwner` move on the current turn: equals `1` if
the LKI pre-snapshot `before` satisfies `pred` and `0` otherwise, regardless of `ZoneVerb`
(`.destroy`, `.sacrifice`, `.put` / 0-toughness SBA) or token status (CR 111.7). -/
theorem evalValueWith_countTurnEvents_died_singleton_moved_any (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (pred : ObjectPred)
    (before after : EventObject) (gyOwner : PlayerId) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = false)
    (hctrl : match before.controller with
      | some ctrl => ∃ pl ∈ (boardState g env).players, pl.id = ctrl
      | none => ∃ pl ∈ (boardState g env).players, True)
    (hev : (boardState g env).events = #[.rules (boardState g env).turnNumber
      (.zone (.moved before after .battlefield (.graveyard gyOwner) verb actor entersWith libPos false))
      cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 1)) :
    evalValueWith ops g env (.countTurnEvents .died .any pred) =
      if evalObjectPredFuel ops g { env with eventIdx? := some 0 } (.lki before) pred {}
          (defaultEvalFuel - 1) then 1 else 0 := by
  rw [evalValueWith_countTurnEvents_died_any_eq]
  dsimp only
  have hpidsNonEmpty :
      ((boardState g env).players.filterMap fun pl => some pl.id).isEmpty = false := by
    cases hc : before.controller with
    | some ctrl =>
      rw [hc] at hctrl
      rcases hctrl with ⟨pl, hmem, _⟩
      exact array_filterMap_players_id_nonempty_of_mem hmem
    | none =>
      rw [hc] at hctrl
      rcases hctrl with ⟨pl, hmem, _⟩
      exact array_filterMap_players_id_nonempty_of_mem hmem
  simp only [hpidsNonEmpty, Bool.false_eq_true, ↓reduceIte]
  unfold countTurnEventsWith
  dsimp only
  rw [hrange]
  cases hc : before.controller with
  | some ctrl =>
    rw [hc] at hctrl
    rcases hctrl with ⟨pl, hmem, hid⟩
    have hex : ∃ a, a ∈ (boardState g env).players ∧ a.id = ctrl := ⟨pl, hmem, hid⟩
    cases hpred : evalObjectPredFuel ops g { env with eventIdx? := some 0 } (.lki before) pred {} 4095 with
    | true => simp [hev, GameEvent.turn, GameEvent.change, hph, hc, hex, hpred, defaultEvalFuel]
    | false => simp [hev, GameEvent.turn, GameEvent.change, hph, hc, hpred, defaultEvalFuel]
  | none =>
    cases hpred : evalObjectPredFuel ops g { env with eventIdx? := some 0 } (.lki before) pred {} 4095 <;>
      simp [hev, GameEvent.turn, GameEvent.change, hph, hc, hpred, defaultEvalFuel]

/-- CR 700.4 / CR 702.69a / CR 111.7: Any phased-in primary permanent dying (creature, artifact,
enchantment, land, planeswalker, or token; via `.destroy`, `.sacrifice`, or `.put` / SBA)
evaluates `ValueExpr.countTurnEvents .died .any .anyObject` (Gravestorm) to `1`. -/
theorem evalValueWith_countTurnEvents_died_singleton_anyObject (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv)
    (before after : EventObject) (gyOwner : PlayerId) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = false)
    (hctrl : match before.controller with
      | some ctrl => ∃ pl ∈ (boardState g env).players, pl.id = ctrl
      | none => ∃ pl ∈ (boardState g env).players, True)
    (hev : (boardState g env).events = #[.rules (boardState g env).turnNumber
      (.zone (.moved before after .battlefield (.graveyard gyOwner) verb actor entersWith libPos false))
      cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 1)) :
    evalValueWith ops g env (.countTurnEvents .died .any .anyObject) = 1 := by
  rw [evalValueWith_countTurnEvents_died_singleton_moved_any ops g env .anyObject before after
    gyOwner verb actor entersWith libPos cause bid hph hctrl hev hrange]
  have hpred : evalObjectPredFuel ops g { env with eventIdx? := some 0 } (.lki before) .anyObject {}
      (defaultEvalFuel - 1) = true := by
    unfold defaultEvalFuel evalObjectPredFuel ObjectPred.anyObject
    simp
  rw [hpred]
  rfl

/-- CR 700.4: Evaluating `ValueExpr.countTurnEvents .died .any (.hasType ty)` on a dying
permanent yields `1` iff its LKI pre-snapshot `before.types` contains `ty`, and `0` otherwise. -/
theorem evalValueWith_countTurnEvents_died_singleton_hasType (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (ty : CardType)
    (before after : EventObject) (gyOwner : PlayerId) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = false)
    (hctrl : match before.controller with
      | some ctrl => ∃ pl ∈ (boardState g env).players, pl.id = ctrl
      | none => ∃ pl ∈ (boardState g env).players, True)
    (hev : (boardState g env).events = #[.rules (boardState g env).turnNumber
      (.zone (.moved before after .battlefield (.graveyard gyOwner) verb actor entersWith libPos false))
      cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 1)) :
    evalValueWith ops g env (.countTurnEvents .died .any (.hasType ty)) =
      if before.types.contains ty then 1 else 0 := by
  rw [evalValueWith_countTurnEvents_died_singleton_moved_any ops g env (.hasType ty) before after
    gyOwner verb actor entersWith libPos cause bid hph hctrl hev hrange]
  have hpred : evalObjectPredFuel ops g { env with eventIdx? := some 0 } (.lki before) (.hasType ty) {}
      (defaultEvalFuel - 1) = before.types.contains ty := rfl
  rw [hpred]

/-- CR 700.4: A creature dying yields `1` for `ValueExpr.countTurnEvents .died .any (.hasType .creature)`. -/
theorem evalValueWith_countTurnEvents_died_singleton_creature_count (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv)
    (before after : EventObject) (gyOwner : PlayerId) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = false)
    (hcr : before.types.contains .creature = true)
    (hctrl : match before.controller with
      | some ctrl => ∃ pl ∈ (boardState g env).players, pl.id = ctrl
      | none => ∃ pl ∈ (boardState g env).players, True)
    (hev : (boardState g env).events = #[.rules (boardState g env).turnNumber
      (.zone (.moved before after .battlefield (.graveyard gyOwner) verb actor entersWith libPos false))
      cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 1)) :
    evalValueWith ops g env (.countTurnEvents .died .any (.hasType .creature)) = 1 := by
  rw [evalValueWith_countTurnEvents_died_singleton_hasType ops g env .creature before after
    gyOwner verb actor entersWith libPos cause bid hph hctrl hev hrange, hcr]
  rfl

/-- CR 700.4: A non-creature permanent (e.g., an artifact) dying yields `0` for the creature-only
filter `ValueExpr.countTurnEvents .died .any (.hasType .creature)` (while still yielding `1`
for `.anyObject`). -/
theorem evalValueWith_countTurnEvents_died_singleton_noncreature_creature_count_zero
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (before after : EventObject) (gyOwner : PlayerId) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = false)
    (hnc : before.types.contains .creature = false)
    (hctrl : match before.controller with
      | some ctrl => ∃ pl ∈ (boardState g env).players, pl.id = ctrl
      | none => ∃ pl ∈ (boardState g env).players, True)
    (hev : (boardState g env).events = #[.rules (boardState g env).turnNumber
      (.zone (.moved before after .battlefield (.graveyard gyOwner) verb actor entersWith libPos false))
      cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 1)) :
    evalValueWith ops g env (.countTurnEvents .died .any (.hasType .creature)) = 0 := by
  rw [evalValueWith_countTurnEvents_died_singleton_hasType ops g env .creature before after
    gyOwner verb actor entersWith libPos cause bid hph hctrl hev hrange, hnc]
  rfl

/-- CR 700.4: Controller-scoped `ValueExpr.countTurnEvents .died .you .anyObject` counts a dying
permanent iff its pre-leave controller equals `env.controller`. -/
theorem evalValueWith_countTurnEvents_died_singleton_you (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (ctrl : PlayerId)
    (before after : EventObject) (gyOwner : PlayerId) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = false)
    (hctrl : before.controller = some ctrl)
    (hyou : ∃ pl ∈ (boardState g env).players, pl.id = env.controller)
    (hev : (boardState g env).events = #[.rules (boardState g env).turnNumber
      (.zone (.moved before after .battlefield (.graveyard gyOwner) verb actor entersWith libPos false))
      cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 1)) :
    evalValueWith ops g env (.countTurnEvents .died .you .anyObject) =
      if ctrl == env.controller then 1 else 0 := by
  rw [evalValueWith_countTurnEvents_died_you_eq]
  dsimp only
  rcases hyou with ⟨pl, hplMem, hplId⟩
  have hmemYou : env.controller ∈ ((boardState g env).players.filterMap fun pl =>
      if pl.id == env.controller then some pl.id else none) := by
    rw [Array.mem_filterMap]
    exact ⟨pl, hplMem, by simp [hplId]⟩
  have hpidsNonEmpty :
      ((boardState g env).players.filterMap fun pl =>
        if pl.id == env.controller then some pl.id else none).isEmpty = false := by
    cases his : ((boardState g env).players.filterMap fun pl =>
        if pl.id == env.controller then some pl.id else none).isEmpty with
    | false => rfl
    | true =>
      have hsz : ((boardState g env).players.filterMap fun pl =>
          if pl.id == env.controller then some pl.id else none).size = 0 := by
        simpa [Array.isEmpty] using his
      have hpos : 0 < ((boardState g env).players.filterMap fun pl =>
          if pl.id == env.controller then some pl.id else none).size := Array.size_pos_of_mem hmemYou
      omega
  have hpred : evalObjectPredFuel ops g { env with eventIdx? := some 0 } (.lki before) .anyObject {} 4095 = true := by
    unfold evalObjectPredFuel ObjectPred.anyObject
    simp
  simp only [hpidsNonEmpty, Bool.false_eq_true, ↓reduceIte]
  unfold countTurnEventsWith
  dsimp only
  rw [hrange]
  cases hce : (ctrl == env.controller) with
  | true =>
    have hex : ∃ a, a ∈ (boardState g env).players ∧ a.id = env.controller ∧ a.id = ctrl :=
      ⟨pl, hplMem, hplId, by rw [hplId]; exact (eq_of_beq hce).symm⟩
    simp [hev, GameEvent.turn, GameEvent.change, hph, hctrl, hex, hpred]
  | false =>
    have hnex : ¬ ∃ a, a ∈ (boardState g env).players ∧ a.id = env.controller ∧ a.id = ctrl := by
      rintro ⟨a, _, ha1, ha2⟩
      have hEq : ctrl = env.controller := ha2.symm.trans ha1
      rw [hEq, beq_self_eq_true] at hce
      cases hce
    simp [hev, GameEvent.turn, GameEvent.change, hph, hctrl, hnex]

/-- CR 700.4: Putting a card into a graveyard from any non-battlefield zone (discard from hand,
mill from library, spell resolution from stack, etc.) yields `0` for `countTurnEvents .died`. -/
theorem evalValueWith_countTurnEvents_died_singleton_fromZone_ne_battlefield
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (who : PlayerFilter) (pred : ObjectPred)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hfrom : fromZ ≠ .battlefield)
    (hev : (boardState g env).events = #[.rules (boardState g env).turnNumber
      (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 1)) :
    evalValueWith ops g env (.countTurnEvents .died who pred) = 0 := by
  refine evalValueWith_countTurnEvents_died_zero_of_count ops g env who pred fun pids anyPlayer => ?_
  unfold countTurnEventsWith
  dsimp only
  rw [hrange]
  cases fromZ with
  | battlefield => exact absurd rfl hfrom
  | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ =>
    simp [hev, GameEvent.turn, GameEvent.change]

/-- CR 700.4 / CR 614.6: Leaving the battlefield to any non-graveyard zone (exile, bounce to hand,
tuck to library, finality counter / Rest in Peace replacement) yields `0` for
`countTurnEvents .died`. -/
theorem evalValueWith_countTurnEvents_died_singleton_toZone_not_graveyard
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (who : PlayerFilter) (pred : ObjectPred)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hto : ∀ q, toZ ≠ .graveyard q)
    (hev : (boardState g env).events = #[.rules (boardState g env).turnNumber
      (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 1)) :
    evalValueWith ops g env (.countTurnEvents .died who pred) = 0 := by
  refine evalValueWith_countTurnEvents_died_zero_of_count ops g env who pred fun pids anyPlayer => ?_
  unfold countTurnEventsWith
  dsimp only
  rw [hrange]
  cases toZ with
  | graveyard q => exact absurd rfl (hto q)
  | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
    cases fromZ <;> simp [hev, GameEvent.turn, GameEvent.change]

/-- CR 700.4 / CR 702.26b: A phased-out permanent (`before.phasedOut = true`) moving to a
graveyard yields `0` for `countTurnEvents .died`. -/
theorem evalValueWith_countTurnEvents_died_singleton_phasedOut
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (who : PlayerFilter) (pred : ObjectPred)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = true)
    (hev : (boardState g env).events = #[.rules (boardState g env).turnNumber
      (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 1)) :
    evalValueWith ops g env (.countTurnEvents .died who pred) = 0 := by
  refine evalValueWith_countTurnEvents_died_zero_of_count ops g env who pred fun pids anyPlayer => ?_
  unfold countTurnEventsWith
  dsimp only
  rw [hrange]
  cases fromZ <;> cases toZ <;> cases meldSec <;> simp [hev, GameEvent.turn, GameEvent.change, hph]

/-- CR 700.4 / CR 713.8: The secondary card event (`meldSplitSecondary = true`) of a dying melded
permanent yields `0` for `countTurnEvents .died`. -/
theorem evalValueWith_countTurnEvents_died_singleton_meldSplitSecondary
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (who : PlayerFilter) (pred : ObjectPred)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId)
    (hev : (boardState g env).events = #[.rules (boardState g env).turnNumber
      (.zone (.moved before after fromZ toZ verb actor entersWith libPos true)) cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 1)) :
    evalValueWith ops g env (.countTurnEvents .died who pred) = 0 := by
  refine evalValueWith_countTurnEvents_died_zero_of_count ops g env who pred fun pids anyPlayer => ?_
  unfold countTurnEventsWith
  dsimp only
  rw [hrange]
  cases fromZ <;> cases toZ <;> simp [hev, GameEvent.turn, GameEvent.change]

/-- CR 700.4: A death recorded on another turn (`evTurn ≠ st.turnNumber`) contributes `0` to
`countTurnEvents .died` on the current turn. -/
theorem evalValueWith_countTurnEvents_died_singleton_other_turn_zero
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (who : PlayerFilter) (pred : ObjectPred)
    (evTurn : Nat) (ch : RulesEvent) (cause : EventCause) (bid : Option BatchId)
    (hne : evTurn ≠ (boardState g env).turnNumber)
    (hev : (boardState g env).events = #[.rules evTurn ch cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 1)) :
    evalValueWith ops g env (.countTurnEvents .died who pred) = 0 := by
  refine evalValueWith_countTurnEvents_died_zero_of_count ops g env who pred fun pids anyPlayer => ?_
  unfold countTurnEventsWith
  dsimp only
  rw [hrange]
  have hbeq : (evTurn == (boardState g env).turnNumber) = false := beq_false_of_ne hne
  simp [hev, GameEvent.turn, hbeq]

/-- CR 700.4: `evalValueWith` for `countTurnEvents .died` is invariant across all `ZoneVerb`
values (`.destroy`, `.sacrifice`, `.put` / SBA, etc.) on a single moved event. -/
theorem evalValueWith_countTurnEvents_died_singleton_verb_independent
    (ops : CharacteristicOps) (g1 g2 : Game) (env : EvalEnv)
    (who : PlayerFilter) (pred : ObjectPred)
    (before after : EventObject) (fromZ toZ : Zone) (v1 v2 : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = false)
    (hctrl : match before.controller with
      | some ctrl => ∃ pl ∈ (boardState g1 env).players, pl.id = ctrl
      | none => ∃ pl ∈ (boardState g1 env).players, True)
    (hpl : (boardState g2 env).players = (boardState g1 env).players)
    (hev1 : (boardState g1 env).events = #[.rules (boardState g1 env).turnNumber
      (.zone (.moved before after fromZ toZ v1 actor entersWith libPos meldSec)) cause bid])
    (hev2 : (boardState g2 env).events = #[.rules (boardState g2 env).turnNumber
      (.zone (.moved before after fromZ toZ v2 actor entersWith libPos meldSec)) cause bid])
    (hrange1 : (boardState g1 env).turnEventRange (boardState g1 env).turnNumber = (0, 1))
    (hrange2 : (boardState g2 env).turnEventRange (boardState g2 env).turnNumber = (0, 1))
    (hwho : who = .any)
    (hpredEq : evalObjectPredFuel ops g1 { env with eventIdx? := some 0 } (.lki before) pred {} (defaultEvalFuel - 1) =
      evalObjectPredFuel ops g2 { env with eventIdx? := some 0 } (.lki before) pred {} (defaultEvalFuel - 1)) :
    evalValueWith ops g1 env (.countTurnEvents .died who pred) =
      evalValueWith ops g2 env (.countTurnEvents .died who pred) := by
  subst hwho
  cases fromZ with
  | battlefield =>
    cases toZ with
    | graveyard gyOwner =>
      cases meldSec with
      | false =>
        have hctrl2 : match before.controller with
            | some ctrl => ∃ pl ∈ (boardState g2 env).players, pl.id = ctrl
            | none => ∃ pl ∈ (boardState g2 env).players, True := by
          rw [hpl]; exact hctrl
        rw [evalValueWith_countTurnEvents_died_singleton_moved_any ops g1 env pred before after
          gyOwner v1 actor entersWith libPos cause bid hph hctrl hev1 hrange1]
        rw [evalValueWith_countTurnEvents_died_singleton_moved_any ops g2 env pred before after
          gyOwner v2 actor entersWith libPos cause bid hph hctrl2 hev2 hrange2]
        rw [hpredEq]
      | true =>
        rw [evalValueWith_countTurnEvents_died_singleton_meldSplitSecondary ops g1 env .any pred
          before after .battlefield (.graveyard gyOwner) v1 actor entersWith libPos cause bid hev1 hrange1]
        rw [evalValueWith_countTurnEvents_died_singleton_meldSplitSecondary ops g2 env .any pred
          before after .battlefield (.graveyard gyOwner) v2 actor entersWith libPos cause bid hev2 hrange2]
    | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
      rw [evalValueWith_countTurnEvents_died_singleton_toZone_not_graveyard ops g1 env .any pred
        before after .battlefield _ v1 actor entersWith libPos meldSec cause bid (fun _ h => by cases h) hev1 hrange1]
      rw [evalValueWith_countTurnEvents_died_singleton_toZone_not_graveyard ops g2 env .any pred
        before after .battlefield _ v2 actor entersWith libPos meldSec cause bid (fun _ h => by cases h) hev2 hrange2]
  | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ =>
    rw [evalValueWith_countTurnEvents_died_singleton_fromZone_ne_battlefield ops g1 env .any pred
      before after _ toZ v1 actor entersWith libPos meldSec cause bid (fun h => by cases h) hev1 hrange1]
    rw [evalValueWith_countTurnEvents_died_singleton_fromZone_ne_battlefield ops g2 env .any pred
      before after _ toZ v2 actor entersWith libPos meldSec cause bid (fun h => by cases h) hev2 hrange2]

private theorem countTurnEventsWith_died_meld_pair (st : Game) (pids : Array PlayerId)
    (anyPlayer : Bool) (matchesPred : Nat → EventObject → Bool)
    (before after1 after2 : EventObject) (gyOwner : PlayerId) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = false)
    (hev : st.events = #[
      .rules st.turnNumber
        (.zone (.moved before after1 .battlefield (.graveyard gyOwner) verb actor entersWith libPos false))
        cause bid,
      .rules st.turnNumber
        (.zone (.moved before after2 .battlefield (.graveyard gyOwner) verb actor entersWith libPos true))
        cause bid])
    (hrange : st.turnEventRange st.turnNumber = (0, 2)) :
    countTurnEventsWith st .died pids anyPlayer matchesPred =
      if (match before.controller with | some p => pids.contains p | none => anyPlayer) &&
          matchesPred 0 before then 1 else 0 := by
  cases st with
  | mk core s1 s2 s3 s4 evs =>
    dsimp only at hev hrange
    subst hev
    have hlist : List.range' 0 [:min 2 #[
        GameEvent.rules core.turnNumber
          (.zone (.moved before after1 .battlefield (.graveyard gyOwner) verb actor entersWith libPos false))
          cause bid,
        GameEvent.rules core.turnNumber
          (.zone (.moved before after2 .battlefield (.graveyard gyOwner) verb actor entersWith libPos true))
          cause bid].size].size = [0, 1] := by
      simp [Std.Legacy.Range.size, List.range']
    unfold countTurnEventsWith
    dsimp only
    rw [hrange]
    dsimp only [Id.run]
    rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    dsimp only [Std.Legacy.Range.start, Std.Legacy.Range.step, Bind.bind, Pure.pure]
    rw [forIn'_id_two_of_eq hlist]
    cases hc : before.controller with
    | some p =>
      cases hp : pids.contains p with
      | true =>
        have hmem : p ∈ pids := by simpa using hp
        cases hmp : matchesPred 0 before with
        | true => simp [Id.run, GameEvent.turn, GameEvent.change, hph, hc, hmem, hmp]; rfl
        | false => simp [Id.run, GameEvent.turn, GameEvent.change, hph, hc, hmp]; rfl
      | false =>
        have hmem : p ∉ pids := by simpa using hp
        cases hmp : matchesPred 0 before with
        | true => simp [Id.run, GameEvent.turn, GameEvent.change, hph, hc, hmem, hmp]; rfl
        | false => simp [Id.run, GameEvent.turn, GameEvent.change, hph, hc, hmp]; rfl
    | none =>
      cases ha : anyPlayer with
      | true =>
        cases hmp : matchesPred 0 before with
        | true => simp [Id.run, GameEvent.turn, GameEvent.change, hph, hc, hmp]; rfl
        | false => simp [Id.run, GameEvent.turn, GameEvent.change, hph, hc, hmp]; rfl
      | false =>
        cases hmp : matchesPred 0 before with
        | true => simp [Id.run, GameEvent.turn, GameEvent.change, hph, hc, hmp]; rfl
        | false => simp [Id.run, GameEvent.turn, GameEvent.change, hph, hc, hmp]; rfl

/-- CR 700.4 / CR 713.8: When a phased-in melded permanent dies and emits its primary
(`meldSplitSecondary = false`) and secondary (`meldSplitSecondary = true`) battlefield-to-graveyard
events, `ValueExpr.countTurnEvents .died .any .anyObject` counts exactly `1` death, never `2`. -/
theorem evalValueWith_countTurnEvents_died_meld_pair_anyObject (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv)
    (before after1 after2 : EventObject) (gyOwner : PlayerId) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = false)
    (hctrl : match before.controller with
      | some ctrl => ∃ pl ∈ (boardState g env).players, pl.id = ctrl
      | none => ∃ pl ∈ (boardState g env).players, True)
    (hev : (boardState g env).events = #[
      .rules (boardState g env).turnNumber
        (.zone (.moved before after1 .battlefield (.graveyard gyOwner) verb actor entersWith libPos false))
        cause bid,
      .rules (boardState g env).turnNumber
        (.zone (.moved before after2 .battlefield (.graveyard gyOwner) verb actor entersWith libPos true))
        cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 2)) :
    evalValueWith ops g env (.countTurnEvents .died .any .anyObject) = 1 := by
  rw [evalValueWith_countTurnEvents_died_any_eq]
  dsimp only
  have hpidsNonEmpty :
      ((boardState g env).players.filterMap fun pl => some pl.id).isEmpty = false := by
    cases hc : before.controller with
    | some ctrl =>
      rw [hc] at hctrl; rcases hctrl with ⟨pl, hmem, _⟩
      exact array_filterMap_players_id_nonempty_of_mem hmem
    | none =>
      rw [hc] at hctrl; rcases hctrl with ⟨pl, hmem, _⟩
      exact array_filterMap_players_id_nonempty_of_mem hmem
  have hpred : evalObjectPredFuel ops g { env with eventIdx? := some 0 } (.lki before) .anyObject {} 4095 = true := by
    unfold evalObjectPredFuel ObjectPred.anyObject
    simp
  simp only [hpidsNonEmpty, Bool.false_eq_true, ↓reduceIte]
  rw [countTurnEventsWith_died_meld_pair (boardState g env) _ true _ before after1 after2
    gyOwner verb actor entersWith libPos cause bid hph hev hrange]
  cases hc : before.controller with
  | some ctrl =>
    rw [hc] at hctrl
    rcases hctrl with ⟨pl, hmem, hid⟩
    have hex : ∃ a, a ∈ (boardState g env).players ∧ a.id = ctrl := ⟨pl, hmem, hid⟩
    simp [hex, hpred]
  | none =>
    simp [hpred]

/-- CR 700.4 / CR 713.8: On a dying melded permanent pair (`meldSplitSecondary = false` + `true`),
`ValueExpr.countTurnEvents .died .any (.hasType ty)` counts `1` if `before.types.contains ty`
and `0` otherwise (never double-counting the secondary meld card). -/
theorem evalValueWith_countTurnEvents_died_meld_pair_hasType (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (ty : CardType)
    (before after1 after2 : EventObject) (gyOwner : PlayerId) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = false)
    (hctrl : match before.controller with
      | some ctrl => ∃ pl ∈ (boardState g env).players, pl.id = ctrl
      | none => ∃ pl ∈ (boardState g env).players, True)
    (hev : (boardState g env).events = #[
      .rules (boardState g env).turnNumber
        (.zone (.moved before after1 .battlefield (.graveyard gyOwner) verb actor entersWith libPos false))
        cause bid,
      .rules (boardState g env).turnNumber
        (.zone (.moved before after2 .battlefield (.graveyard gyOwner) verb actor entersWith libPos true))
        cause bid])
    (hrange : (boardState g env).turnEventRange (boardState g env).turnNumber = (0, 2)) :
    evalValueWith ops g env (.countTurnEvents .died .any (.hasType ty)) =
      if before.types.contains ty then 1 else 0 := by
  rw [evalValueWith_countTurnEvents_died_any_eq]
  dsimp only
  have hpidsNonEmpty :
      ((boardState g env).players.filterMap fun pl => some pl.id).isEmpty = false := by
    cases hc : before.controller with
    | some ctrl =>
      rw [hc] at hctrl; rcases hctrl with ⟨pl, hmem, _⟩
      exact array_filterMap_players_id_nonempty_of_mem hmem
    | none =>
      rw [hc] at hctrl; rcases hctrl with ⟨pl, hmem, _⟩
      exact array_filterMap_players_id_nonempty_of_mem hmem
  have hpred : evalObjectPredFuel ops g { env with eventIdx? := some 0 } (.lki before) (.hasType ty) {} 4095 =
      before.types.contains ty := rfl
  simp only [hpidsNonEmpty, Bool.false_eq_true, ↓reduceIte]
  rw [countTurnEventsWith_died_meld_pair (boardState g env) _ true _ before after1 after2
    gyOwner verb actor entersWith libPos cause bid hph hev hrange]
  cases hc : before.controller with
  | some ctrl =>
    rw [hc] at hctrl
    rcases hctrl with ⟨pl, hmem, hid⟩
    have hex : ∃ a, a ∈ (boardState g env).players ∧ a.id = ctrl := ⟨pl, hmem, hid⟩
    cases hty : before.types.contains ty with
    | true => simp [hex, hpred, hty]
    | false => simp [hpred, hty]
  | none =>
    cases hty : before.types.contains ty <;> simp [hpred, hty]

/-- CR 700.4: On an empty event log, `EventPattern.permanentDied pred minCount` is `false`
for every `minCount ≥ 1` (and every player filter `who`). -/
theorem evalEventPatternOnTurnWith_permanentDied_empty (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (targetTurn : Nat) (who : PlayerFilter) (pred : ObjectPred) (minCount : Nat)
    (hmin : 1 ≤ minCount)
    (he : (boardState g env).events = #[]) :
    evalEventPatternOnTurnWith ops g env targetTurn who (.permanentDied pred minCount) = false := by
  have hgo : ∀ (st : Game), st.events = #[] →
      (let (lo, hi) := st.turnEventRange targetTurn
       let hi' := min hi st.events.size
       let pids := evalHistPlayersWith ops g env who
       let anyPlayer := who == .any
       let matchesOwnerOrCtrl (p? : Option PlayerId) : Bool :=
         match p? with
         | some p => pids.contains p
         | none => anyPlayer
       let count : Nat := Id.run do
         let mut n := 0
         for h : i in [lo:hi'] do
           let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
           if e.turn == targetTurn then
             match e.change with
             | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _ false)) =>
               if !before.phasedOut && matchesOwnerOrCtrl before.controller &&
                   evalObjectPredWith ops g { env with eventIdx? := some i } (.lki before) pred then
                 n := n + 1
             | _ => pure ()
         return n
       decide (count ≥ minCount)) = false := by
    intro st hst
    cases st with
    | mk core s1 s2 s3 s4 evs =>
      dsimp only at hst
      subst hst
      dsimp only [Id.run]
      rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
      dsimp only [Std.Legacy.Range.start, Std.Legacy.Range.step, Bind.bind, Pure.pure]
      have hnil : List.range' ((Game.mk core s1 s2 s3 s4 #[]).turnEventRange targetTurn).1
        [((Game.mk core s1 s2 s3 s4 #[]).turnEventRange targetTurn).1 :
         min ((Game.mk core s1 s2 s3 s4 #[]).turnEventRange targetTurn).2
          (#[] : Array GameEvent).size].size = [] := by
        simp [Std.Legacy.Range.size]
      change decide (Id.run (forIn' (List.range' ((Game.mk core s1 s2 s3 s4 #[]).turnEventRange targetTurn).1
        [((Game.mk core s1 s2 s3 s4 #[]).turnEventRange targetTurn).1 :
         min ((Game.mk core s1 s2 s3 s4 #[]).turnEventRange targetTurn).2
          (#[] : Array GameEvent).size].size) 0 _) ≥ minCount) = false
      rw [GameEvent.forIn'_id_nil_of_eq hnil 0]
      simp only [decide_eq_false_iff_not]
      omega
  unfold evalEventPatternOnTurnWith
  dsimp only
  split
  · rfl
  · exact hgo (boardState g env) he

/-- CR 700.4 / CR 110.2: On a single `ZoneEvent.moved` event on `targetTurn` with `who = .any`
for a permanent controlled by a player in the game (`before.controller = some ctrl`),
`EventPattern.permanentDied pred 1` holds iff the move is from `.battlefield` to `.graveyard _`,
with `before.phasedOut = false`, `meldSec = false`, and `before` satisfies `pred`. -/
theorem evalEventPatternOnTurnWith_permanentDied_singleton_moved_any (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (targetTurn : Nat) (pred : ObjectPred)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId) (ctrl : PlayerId)
    (hctrl : before.controller = some ctrl)
    (hctrlMem : ∃ pl ∈ (boardState g env).players, pl.id = ctrl)
    (hev : (boardState g env).events = #[.rules targetTurn
      (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid])
    (hrange : (boardState g env).turnEventRange targetTurn = (0, 1)) :
    evalEventPatternOnTurnWith ops g env targetTurn .any (.permanentDied pred 1) = true ↔
      fromZ = .battlefield ∧ (∃ gyOwner, toZ = .graveyard gyOwner) ∧
        before.phasedOut = false ∧ meldSec = false ∧
        evalObjectPredWith ops g { env with eventIdx? := some 0 } (.lki before) pred = true := by
  unfold evalEventPatternOnTurnWith evalHistPlayersWith
  dsimp only [PlayerFilter.any]
  rw [hrange]
  rcases hctrlMem with ⟨pl, hplMem, hplId⟩
  have hpidsNonEmpty :
      (((boardState g env).players.filterMap fun pl => some pl.id).isEmpty) = false := by
    have hmem : ctrl ∈ ((boardState g env).players.filterMap fun pl => some pl.id) := by
      rw [Array.mem_filterMap]
      exact ⟨pl, hplMem, by simp [hplId]⟩
    cases his : (((boardState g env).players.filterMap fun pl => some pl.id).isEmpty) with
    | false => rfl
    | true =>
      have hsz : (((boardState g env).players.filterMap fun pl => some pl.id).size) = 0 := by
        simpa [Array.isEmpty] using his
      have hpos : 0 < (((boardState g env).players.filterMap fun pl => some pl.id).size) :=
        Array.size_pos_of_mem hmem
      omega
  simp only [hpidsNonEmpty, Bool.false_eq_true, ↓reduceIte]
  cases fromZ with
  | battlefield =>
    cases toZ with
    | graveyard gyOwner =>
      cases meldSec with
      | false =>
        cases hph : before.phasedOut with
        | false =>
          cases hp : evalObjectPredWith ops g { env with eventIdx? := some 0 } (.lki before) pred with
          | true =>
            have hex : ∃ a, a ∈ (boardState g env).players ∧ a.id = ctrl := ⟨pl, hplMem, hplId⟩
            simp [hev, GameEvent.turn, GameEvent.change, hph, hp, hctrl, hex]
          | false =>
            simp [hev, GameEvent.turn, GameEvent.change, hph, hp]
        | true =>
          simp [hev, GameEvent.turn, GameEvent.change, hph]
      | true =>
        simp [hev, GameEvent.turn, GameEvent.change]
    | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
      simp [hev, GameEvent.turn, GameEvent.change]
  | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ =>
    simp [hev, GameEvent.turn, GameEvent.change]

/-- CR 700.4: Moving a card into a graveyard from any non-battlefield zone never satisfies
`EventPattern.permanentDied pred minCount` for `minCount ≥ 1` (for any player filter `who`). -/
theorem evalEventPatternOnTurnWith_permanentDied_singleton_fromZone_ne_battlefield
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (targetTurn : Nat)
    (who : PlayerFilter) (pred : ObjectPred) (minCount : Nat) (hmin : 1 ≤ minCount)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hfrom : fromZ ≠ .battlefield)
    (hev : (boardState g env).events = #[.rules targetTurn
      (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid])
    (hrange : (boardState g env).turnEventRange targetTurn = (0, 1)) :
    evalEventPatternOnTurnWith ops g env targetTurn who (.permanentDied pred minCount) = false := by
  unfold evalEventPatternOnTurnWith
  dsimp only
  rw [hrange]
  cases fromZ with
  | battlefield => exact absurd rfl hfrom
  | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ =>
    simp [hev, GameEvent.turn, GameEvent.change]
    omega

/-- CR 700.4 / CR 614.6: Leaving the battlefield to any non-graveyard zone never satisfies
`EventPattern.permanentDied pred minCount` for `minCount ≥ 1`. -/
theorem evalEventPatternOnTurnWith_permanentDied_singleton_toZone_not_graveyard
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (targetTurn : Nat)
    (who : PlayerFilter) (pred : ObjectPred) (minCount : Nat) (hmin : 1 ≤ minCount)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hto : ∀ q, toZ ≠ .graveyard q)
    (hev : (boardState g env).events = #[.rules targetTurn
      (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid])
    (hrange : (boardState g env).turnEventRange targetTurn = (0, 1)) :
    evalEventPatternOnTurnWith ops g env targetTurn who (.permanentDied pred minCount) = false := by
  unfold evalEventPatternOnTurnWith
  dsimp only
  rw [hrange]
  cases toZ with
  | graveyard q => exact absurd rfl (hto q)
  | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
    cases fromZ <;> (simp [hev, GameEvent.turn, GameEvent.change]; omega)

/-- CR 702.26b / CR 700.4: A phased-out permanent never satisfies `EventPattern.permanentDied`. -/
theorem evalEventPatternOnTurnWith_permanentDied_singleton_phasedOut
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (targetTurn : Nat)
    (who : PlayerFilter) (pred : ObjectPred) (minCount : Nat) (hmin : 1 ≤ minCount)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = true)
    (hev : (boardState g env).events = #[.rules targetTurn
      (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid])
    (hrange : (boardState g env).turnEventRange targetTurn = (0, 1)) :
    evalEventPatternOnTurnWith ops g env targetTurn who (.permanentDied pred minCount) = false := by
  unfold evalEventPatternOnTurnWith
  dsimp only
  rw [hrange]
  cases fromZ <;> cases toZ <;> cases meldSec <;>
    (simp [hev, GameEvent.turn, GameEvent.change, hph]; omega)

/-- CR 713.8 / CR 700.4: A secondary meld-split event never satisfies `EventPattern.permanentDied`. -/
theorem evalEventPatternOnTurnWith_permanentDied_singleton_meldSplitSecondary
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (targetTurn : Nat)
    (who : PlayerFilter) (pred : ObjectPred) (minCount : Nat) (hmin : 1 ≤ minCount)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId)
    (hev : (boardState g env).events = #[.rules targetTurn
      (.zone (.moved before after fromZ toZ verb actor entersWith libPos true)) cause bid])
    (hrange : (boardState g env).turnEventRange targetTurn = (0, 1)) :
    evalEventPatternOnTurnWith ops g env targetTurn who (.permanentDied pred minCount) = false := by
  unfold evalEventPatternOnTurnWith
  dsimp only
  rw [hrange]
  cases fromZ <;> cases toZ <;> (simp [hev, GameEvent.turn, GameEvent.change]; omega)

/-- CR 700.4: `evalEventHistoryWith` for `.eventOccurredThisTurn who (.permanentDied pred minCount)`
delegates directly to `evalEventPatternOnTurnWith` at `(boardState g env).turnNumber`. -/
theorem evalEventHistoryWith_permanentDied_thisTurn_eq (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (who : PlayerFilter) (pred : ObjectPred) (minCount : Nat) :
    evalEventHistoryWith ops g env (.eventOccurredThisTurn who (.permanentDied pred minCount)) =
      evalEventPatternOnTurnWith ops g env (boardState g env).turnNumber who
        (.permanentDied pred minCount) := rfl

/-- CR 700.4: `evalEventHistoryWith` for `.eventOccurredLastTurn who (.permanentDied pred minCount)`
delegates to `turnNumber - 1` when `turnNumber > 1` and is `false` on turn 1. -/
theorem evalEventHistoryWith_permanentDied_lastTurn_eq (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (who : PlayerFilter) (pred : ObjectPred) (minCount : Nat) :
    evalEventHistoryWith ops g env (.eventOccurredLastTurn who (.permanentDied pred minCount)) =
      if (boardState g env).turnNumber > 1 then
        evalEventPatternOnTurnWith ops g env ((boardState g env).turnNumber - 1) who
          (.permanentDied pred minCount)
      else false := rfl

end EvalExpr

namespace Game

/-- CR 700.4: Layer-4 evaluation of `.eventOccurredThisTurn who (.permanentDied pred minCount)`
on an empty event log is `false` for every `minCount ≥ 1`. -/
theorem evalCondL4_permanentDied_empty (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (o : GameObject) (cur : Array CardType × Array CardSubtype × Array Supertype)
    (who : PlayerFilter) (pred : ObjectPred) (minCount : Nat) (hmin : 1 ≤ minCount)
    (he : g.events = #[]) :
    g.evalCondL4 src srcCtrl o cur (.turnHistory (.eventOccurredThisTurn who (.permanentDied pred minCount))) =
      false := by
  cases g with
  | mk core s1 s2 s3 s4 evs =>
    dsimp only at he
    subst he
    simp only [evalCondL4, evalCondL4With]
    unfold evalCondL4AtomWith
    dsimp only
    split
    · rfl
    · dsimp only [Id.run]
      rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
      dsimp only [Std.Legacy.Range.start, Std.Legacy.Range.step, Bind.bind, Pure.pure]
      have hnil : List.range' ((Game.mk core s1 s2 s3 s4 #[]).turnEventRange core.turnNumber).1
        [((Game.mk core s1 s2 s3 s4 #[]).turnEventRange core.turnNumber).1 :
         min ((Game.mk core s1 s2 s3 s4 #[]).turnEventRange core.turnNumber).2
          (#[] : Array GameEvent).size].size = [] := by
        simp [Std.Legacy.Range.size]
      change decide (Id.run (forIn' (List.range' ((Game.mk core s1 s2 s3 s4 #[]).turnEventRange core.turnNumber).1
        [((Game.mk core s1 s2 s3 s4 #[]).turnEventRange core.turnNumber).1 :
         min ((Game.mk core s1 s2 s3 s4 #[]).turnEventRange core.turnNumber).2
          (#[] : Array GameEvent).size].size) 0 _) ≥ minCount) = false
      rw [GameEvent.forIn'_id_nil_of_eq hnil 0]
      simp only [decide_eq_false_iff_not]
      omega

/-- CR 700.4 / CR 110.2: Layer-4 exact characterization of
`.eventOccurredThisTurn .any (.permanentDied .anyObject 1)` on a single `ZoneEvent.moved` event
for a permanent controlled by a player in the game (`before.controller = some ctrl`): holds iff
the move is a phased-in primary `.battlefield → .graveyard _` transition. -/
theorem evalCondL4_permanentDied_singleton_moved_anyObject (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (o : GameObject)
    (cur : Array CardType × Array CardSubtype × Array Supertype)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId) (ctrl : PlayerId)
    (hctrl : before.controller = some ctrl)
    (hctrlMem : ∃ pl ∈ g.players, pl.id = ctrl)
    (hev : g.events = #[.rules g.turnNumber
      (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid])
    (hrange : g.turnEventRange g.turnNumber = (0, 1)) :
    g.evalCondL4 src srcCtrl o cur (.turnHistory (.eventOccurredThisTurn .any (.permanentDied .anyObject 1))) =
      true ↔
      fromZ = .battlefield ∧ (∃ gyOwner, toZ = .graveyard gyOwner) ∧
        before.phasedOut = false ∧ meldSec = false := by
  simp only [evalCondL4, evalCondL4With]
  unfold evalCondL4AtomWith
  dsimp only [PlayerFilter.any]
  rw [hrange]
  rcases hctrlMem with ⟨pl, hplMem, hplId⟩
  have hmatchAny : ∀ (p : PlayerId),
      g.matchPlayerFilterL4With (fun p => g.partySizeL4 p (some (o.id, cur))) srcCtrl
        { relation := .anyPlayer, pred := .any } p = true := fun _ => rfl
  have hexPl : ∃ x, x ∈ g.players ∧
      g.matchPlayerFilterL4With (fun p => g.partySizeL4 p (some (o.id, cur))) srcCtrl
        { relation := .anyPlayer, pred := .any } x.id = true :=
    ⟨pl, hplMem, rfl⟩
  have hanyObj : evalCondL4AtomWith.go g src srcCtrl (fun p => g.partySizeL4 p (some (o.id, cur)))
      before .anyObject = true := by
    unfold ObjectPred.anyObject evalCondL4AtomWith.go
    simp
  cases fromZ with
  | battlefield =>
    cases toZ with
    | graveyard gyOwner =>
      cases meldSec with
      | false =>
        cases hph : before.phasedOut with
        | false =>
          have hexCtrl : ∃ a, a ∈ g.players ∧
              g.matchPlayerFilterL4With (fun p => g.partySizeL4 p (some (o.id, cur))) srcCtrl
                { relation := .anyPlayer, pred := .any } a.id = true ∧ a.id = ctrl :=
            ⟨pl, hplMem, hmatchAny pl.id, hplId⟩
          simp [hev, GameEvent.turn, GameEvent.change, hph, hexPl, hanyObj, hctrl, hexCtrl]
        | true =>
          simp [hev, GameEvent.turn, GameEvent.change, hph]
      | true =>
        simp [hev, GameEvent.turn, GameEvent.change]
    | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
      simp [hev, GameEvent.turn, GameEvent.change]
  | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ =>
    simp [hev, GameEvent.turn, GameEvent.change]

/-- CR 700.4: Layer-4 evaluation of `.permanentDied` on a non-battlefield move is `false`
for `minCount ≥ 1`. -/
theorem evalCondL4_permanentDied_singleton_fromZone_ne_battlefield (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (o : GameObject)
    (cur : Array CardType × Array CardSubtype × Array Supertype)
    (who : PlayerFilter) (pred : ObjectPred) (minCount : Nat) (hmin : 1 ≤ minCount)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hfrom : fromZ ≠ .battlefield)
    (hev : g.events = #[.rules g.turnNumber
      (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid])
    (hrange : g.turnEventRange g.turnNumber = (0, 1)) :
    g.evalCondL4 src srcCtrl o cur (.turnHistory (.eventOccurredThisTurn who (.permanentDied pred minCount))) =
      false := by
  simp only [evalCondL4, evalCondL4With]
  unfold evalCondL4AtomWith
  dsimp only
  rw [hrange]
  cases fromZ with
  | battlefield => exact absurd rfl hfrom
  | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ =>
    simp [hev, GameEvent.turn, GameEvent.change]
    omega

/-- CR 700.4 / CR 614.6: Layer-4 evaluation of `.permanentDied` on a non-graveyard move is `false`
for `minCount ≥ 1`. -/
theorem evalCondL4_permanentDied_singleton_toZone_not_graveyard (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (o : GameObject)
    (cur : Array CardType × Array CardSubtype × Array Supertype)
    (who : PlayerFilter) (pred : ObjectPred) (minCount : Nat) (hmin : 1 ≤ minCount)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hto : ∀ q, toZ ≠ .graveyard q)
    (hev : g.events = #[.rules g.turnNumber
      (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid])
    (hrange : g.turnEventRange g.turnNumber = (0, 1)) :
    g.evalCondL4 src srcCtrl o cur (.turnHistory (.eventOccurredThisTurn who (.permanentDied pred minCount))) =
      false := by
  simp only [evalCondL4, evalCondL4With]
  unfold evalCondL4AtomWith
  dsimp only
  rw [hrange]
  cases toZ with
  | graveyard q => exact absurd rfl (hto q)
  | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
    cases fromZ <;> (simp [hev, GameEvent.turn, GameEvent.change]; omega)

/-- CR 702.26b / CR 700.4: Layer-4 evaluation of `.permanentDied` ignores phased-out permanents. -/
theorem evalCondL4_permanentDied_singleton_phasedOut (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (o : GameObject)
    (cur : Array CardType × Array CardSubtype × Array Supertype)
    (who : PlayerFilter) (pred : ObjectPred) (minCount : Nat) (hmin : 1 ≤ minCount)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = true)
    (hev : g.events = #[.rules g.turnNumber
      (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec)) cause bid])
    (hrange : g.turnEventRange g.turnNumber = (0, 1)) :
    g.evalCondL4 src srcCtrl o cur (.turnHistory (.eventOccurredThisTurn who (.permanentDied pred minCount))) =
      false := by
  simp only [evalCondL4, evalCondL4With]
  unfold evalCondL4AtomWith
  dsimp only
  rw [hrange]
  cases fromZ <;> cases toZ <;> cases meldSec <;>
    (simp [hev, GameEvent.turn, GameEvent.change, hph]; omega)

/-- CR 713.8 / CR 700.4: Layer-4 evaluation of `.permanentDied` ignores secondary meld-split halves. -/
theorem evalCondL4_permanentDied_singleton_meldSplitSecondary (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (o : GameObject)
    (cur : Array CardType × Array CardSubtype × Array Supertype)
    (who : PlayerFilter) (pred : ObjectPred) (minCount : Nat) (hmin : 1 ≤ minCount)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId)
    (hev : g.events = #[.rules g.turnNumber
      (.zone (.moved before after fromZ toZ verb actor entersWith libPos true)) cause bid])
    (hrange : g.turnEventRange g.turnNumber = (0, 1)) :
    g.evalCondL4 src srcCtrl o cur (.turnHistory (.eventOccurredThisTurn who (.permanentDied pred minCount))) =
      false := by
  simp only [evalCondL4, evalCondL4With]
  unfold evalCondL4AtomWith
  dsimp only
  rw [hrange]
  cases fromZ <;> cases toZ <;> (simp [hev, GameEvent.turn, GameEvent.change]; omega)

/-! ### 5. Trigger Matching & CR 603.2d Extra-Trigger Multipliers (CR 700.4) -/

/-- Exact characterization of `zoneEndpointMatches` for `ZoneEndpointSpec.battlefield`. -/
theorem zoneEndpointMatches_dies_battlefield_iff (board : Game) (src : GameObject)
    (srcCtrl : PlayerId) (z : Zone) (matchCtx? : Option TriggerMatchCtx := none) :
    zoneEndpointMatches board src srcCtrl .battlefield z matchCtx? = true ↔ z = .battlefield := by
  unfold zoneEndpointMatches ZoneEndpointSpec.battlefield ZoneEndpointSpec.ofZone Array.contains
  cases z <;> simp <;> decide

/-- Exact characterization of `zoneEndpointMatches` for `ZoneEndpointSpec.graveyard`. -/
theorem zoneEndpointMatches_dies_graveyard_iff (board : Game) (src : GameObject)
    (srcCtrl : PlayerId) (z : Zone) (matchCtx? : Option TriggerMatchCtx := none) :
    zoneEndpointMatches board src srcCtrl .graveyard z matchCtx? = true ↔
      ∃ p, z = .graveyard p := by
  unfold zoneEndpointMatches ZoneEndpointSpec.graveyard ZoneEndpointSpec.ofZone Array.contains
  cases z with
  | graveyard gOwner =>
    constructor
    · intro _; exact ⟨gOwner, rfl⟩
    · intro _; simp; decide
  | _ =>
    constructor
    · intro h
      simp at h
      exact absurd h (by decide)
    · rintro ⟨_, h⟩; cases h

/-- CR 700.4: `patternCouldMatchMask` for `TriggerPattern.permanentDies subj` checks `hasZoneLeave`. -/
theorem patternCouldMatchMask_permanentDies (m : BatchEventMask) (subj : ObjectPred) :
    patternCouldMatchMask m (.permanentDies subj) = m.hasZoneLeave := by
  unfold patternCouldMatchMask TriggerPattern.permanentDies
  dsimp only
  rw [ZoneEndpointSpec.graveyard_not_isBattlefieldOnly, ZoneEndpointSpec.battlefield_isBattlefieldOnly]
  rfl

/-- CR 700.4 / CR 702.26b: Recording a phased-in `.battlefield → .graveyard gyOwner` move sets
`hasZoneLeave = true` on `BatchEventMask`. -/
theorem batchEventMask_moved_battlefield_to_graveyard_hasZoneLeave (m : BatchEventMask)
    (before after : EventObject) (gyOwner : PlayerId) (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (meldSec : Bool)
    (hph : before.phasedOut = false) :
    (BatchEventMask.addRuleChange m (.zone (.moved before after .battlefield (.graveyard gyOwner)
      verb actor entersWith libPos meldSec))).hasZoneLeave = true := by
  unfold BatchEventMask.addRuleChange BatchEventMask.addZoneChange
  simp [hph]

/-- CR 700.4 / CR 603.10a / CR 702.26b / CR 713.8: Exact necessary and sufficient
characterization of `matchZoneChangeOne` for `TriggerPattern.permanentDies subj` on any
`ZoneEvent.moved` event: it matches iff the object moved from `.battlefield` to `.graveyard gyOwner`,
was phased in (`before.phasedOut = false`), is the primary leave (`meldSec = false`), and its
pre-departure `pre` LKI satisfies `subj`. -/
theorem matchZoneChangeOne_permanentDies_moved_iff (pre : GameSnapshot) (post board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping) (subj : ObjectPred)
    (matchCtx? : Option TriggerMatchCtx) (eIdx : Nat) (turn : Nat)
    (before after : EventObject) (evFrom evTo : Zone) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId) :
    (matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
      subj .battlefield .graveyard none none none none matchCtx? eIdx
      (.rules turn (.zone (.moved before after evFrom evTo evVerb evActor entersWith libPos meldSec))
        cause bid)).isSome = true ↔
      evFrom = .battlefield ∧ (∃ gyOwner, evTo = .graveyard gyOwner) ∧
        before.phasedOut = false ∧ meldSec = false ∧
        board.evalTriggerPred src srcCtrl (findTriggerEventObj pre before) subj
          (matchCtx? := matchCtx?) = true := by
  unfold matchZoneChangeOne
  dsimp only [GameEvent.change]
  rw [TriggerPattern.permanentDies_usesLookBack]
  cases evFrom with
  | battlefield =>
    cases evTo with
    | graveyard gyOwner =>
      have hzBf : zoneEndpointMatches board src srcCtrl .battlefield .battlefield matchCtx? = true :=
        (zoneEndpointMatches_dies_battlefield_iff board src srcCtrl .battlefield matchCtx?).mpr rfl
      have hzGy : zoneEndpointMatches board src srcCtrl .graveyard (.graveyard gyOwner) matchCtx? = true :=
        (zoneEndpointMatches_dies_graveyard_iff board src srcCtrl (.graveyard gyOwner) matchCtx?).mpr ⟨gyOwner, rfl⟩
      have hneAny : (ZoneEndpointSpec.battlefield != ZoneEndpointSpec.any) = true := by decide
      cases meldSec with
      | true =>
        simp
      | false =>
        cases hph : before.phasedOut with
        | true =>
          simp
        | false =>
          cases hpred : board.evalTriggerPred src srcCtrl (findTriggerEventObj pre before) subj
              (matchCtx? := matchCtx?) with
          | true =>
            simp [hzBf, hzGy, hneAny, hpred]
          | false =>
            simp [hzBf, hzGy, hneAny, hpred]
    | library p =>
      have hzNotGy : zoneEndpointMatches board src srcCtrl .graveyard (.library p) matchCtx? = false :=
        Bool.eq_false_iff.mpr fun h => by
          rcases (zoneEndpointMatches_dies_graveyard_iff board src srcCtrl (.library p) matchCtx?).mp h with ⟨_, hc⟩
          cases hc
      simp [hzNotGy]
    | hand p =>
      have hzNotGy : zoneEndpointMatches board src srcCtrl .graveyard (.hand p) matchCtx? = false :=
        Bool.eq_false_iff.mpr fun h => by
          rcases (zoneEndpointMatches_dies_graveyard_iff board src srcCtrl (.hand p) matchCtx?).mp h with ⟨_, hc⟩
          cases hc
      simp [hzNotGy]
    | battlefield =>
      have hzNotGy : zoneEndpointMatches board src srcCtrl .graveyard .battlefield matchCtx? = false :=
        Bool.eq_false_iff.mpr fun h => by
          rcases (zoneEndpointMatches_dies_graveyard_iff board src srcCtrl .battlefield matchCtx?).mp h with ⟨_, hc⟩
          cases hc
      simp [hzNotGy]
    | stack =>
      have hzNotGy : zoneEndpointMatches board src srcCtrl .graveyard .stack matchCtx? = false :=
        Bool.eq_false_iff.mpr fun h => by
          rcases (zoneEndpointMatches_dies_graveyard_iff board src srcCtrl .stack matchCtx?).mp h with ⟨_, hc⟩
          cases hc
      simp [hzNotGy]
    | exile =>
      have hzNotGy : zoneEndpointMatches board src srcCtrl .graveyard .exile matchCtx? = false :=
        Bool.eq_false_iff.mpr fun h => by
          rcases (zoneEndpointMatches_dies_graveyard_iff board src srcCtrl .exile matchCtx?).mp h with ⟨_, hc⟩
          cases hc
      simp [hzNotGy]
    | command =>
      have hzNotGy : zoneEndpointMatches board src srcCtrl .graveyard .command matchCtx? = false :=
        Bool.eq_false_iff.mpr fun h => by
          rcases (zoneEndpointMatches_dies_graveyard_iff board src srcCtrl .command matchCtx?).mp h with ⟨_, hc⟩
          cases hc
      simp [hzNotGy]
    | ante =>
      have hzNotGy : zoneEndpointMatches board src srcCtrl .graveyard .ante matchCtx? = false :=
        Bool.eq_false_iff.mpr fun h => by
          rcases (zoneEndpointMatches_dies_graveyard_iff board src srcCtrl .ante matchCtx?).mp h with ⟨_, hc⟩
          cases hc
      simp [hzNotGy]
    | outside p =>
      have hzNotGy : zoneEndpointMatches board src srcCtrl .graveyard (.outside p) matchCtx? = false :=
        Bool.eq_false_iff.mpr fun h => by
          rcases (zoneEndpointMatches_dies_graveyard_iff board src srcCtrl (.outside p) matchCtx?).mp h with ⟨_, hc⟩
          cases hc
      simp [hzNotGy]
  | library p =>
    have hzNotBf : zoneEndpointMatches board src srcCtrl .battlefield (.library p) matchCtx? = false :=
      Bool.eq_false_iff.mpr fun h => by
        cases (zoneEndpointMatches_dies_battlefield_iff board src srcCtrl (.library p) matchCtx?).mp h
    simp [hzNotBf]
  | hand p =>
    have hzNotBf : zoneEndpointMatches board src srcCtrl .battlefield (.hand p) matchCtx? = false :=
      Bool.eq_false_iff.mpr fun h => by
        cases (zoneEndpointMatches_dies_battlefield_iff board src srcCtrl (.hand p) matchCtx?).mp h
    simp [hzNotBf]
  | graveyard p =>
    have hzNotBf : zoneEndpointMatches board src srcCtrl .battlefield (.graveyard p) matchCtx? = false :=
      Bool.eq_false_iff.mpr fun h => by
        cases (zoneEndpointMatches_dies_battlefield_iff board src srcCtrl (.graveyard p) matchCtx?).mp h
    simp [hzNotBf]
  | stack =>
    have hzNotBf : zoneEndpointMatches board src srcCtrl .battlefield .stack matchCtx? = false :=
      Bool.eq_false_iff.mpr fun h => by
        cases (zoneEndpointMatches_dies_battlefield_iff board src srcCtrl .stack matchCtx?).mp h
    simp [hzNotBf]
  | exile =>
    have hzNotBf : zoneEndpointMatches board src srcCtrl .battlefield .exile matchCtx? = false :=
      Bool.eq_false_iff.mpr fun h => by
        cases (zoneEndpointMatches_dies_battlefield_iff board src srcCtrl .exile matchCtx?).mp h
    simp [hzNotBf]
  | command =>
    have hzNotBf : zoneEndpointMatches board src srcCtrl .battlefield .command matchCtx? = false :=
      Bool.eq_false_iff.mpr fun h => by
        cases (zoneEndpointMatches_dies_battlefield_iff board src srcCtrl .command matchCtx?).mp h
    simp [hzNotBf]
  | ante =>
    have hzNotBf : zoneEndpointMatches board src srcCtrl .battlefield .ante matchCtx? = false :=
      Bool.eq_false_iff.mpr fun h => by
        cases (zoneEndpointMatches_dies_battlefield_iff board src srcCtrl .ante matchCtx?).mp h
    simp [hzNotBf]
  | outside p =>
    have hzNotBf : zoneEndpointMatches board src srcCtrl .battlefield (.outside p) matchCtx? = false :=
      Bool.eq_false_iff.mpr fun h => by
        cases (zoneEndpointMatches_dies_battlefield_iff board src srcCtrl (.outside p) matchCtx?).mp h
    simp [hzNotBf]

/-- CR 700.4: Dies trigger matching is completely independent of `ZoneVerb` (`.destroy`,
`.sacrifice`, `.put`, etc.). -/
theorem matchZoneChangeOne_permanentDies_moved_verb_independent (pre : GameSnapshot)
    (post board : Game) (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (subj : ObjectPred) (matchCtx? : Option TriggerMatchCtx) (eIdx : Nat) (turn : Nat)
    (before after : EventObject) (evFrom evTo : Zone) (v1 v2 : ZoneVerb)
    (evActor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId) :
    matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
      subj .battlefield .graveyard none none none none matchCtx? eIdx
      (.rules turn (.zone (.moved before after evFrom evTo v1 evActor entersWith libPos meldSec))
        cause bid) =
    matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
      subj .battlefield .graveyard none none none none matchCtx? eIdx
      (.rules turn (.zone (.moved before after evFrom evTo v2 evActor entersWith libPos meldSec))
        cause bid) := by
  unfold matchZoneChangeOne
  dsimp only [GameEvent.change]
  cases evFrom <;> cases evTo <;> rfl

theorem matchZoneChangeOne_permanentDies_none_of_fromZone_ne_battlefield (pre : GameSnapshot)
    (post board : Game) (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (subj : ObjectPred) (matchCtx? : Option TriggerMatchCtx) (eIdx : Nat) (turn : Nat)
    (before after : EventObject) (evFrom evTo : Zone) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId)
    (hfrom : evFrom ≠ .battlefield) :
    matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
      subj .battlefield .graveyard none none none none matchCtx? eIdx
      (.rules turn (.zone (.moved before after evFrom evTo evVerb evActor entersWith libPos meldSec))
        cause bid) = none := by
  cases hres : matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
      subj .battlefield .graveyard none none none none matchCtx? eIdx
      (.rules turn (.zone (.moved before after evFrom evTo evVerb evActor entersWith libPos meldSec))
        cause bid) with
  | none => rfl
  | some p =>
    have his : (Option.some p).isSome = true := rfl
    rw [← hres, matchZoneChangeOne_permanentDies_moved_iff] at his
    exact absurd his.1 hfrom

theorem matchZoneChangeOne_permanentDies_none_of_toZone_not_graveyard (pre : GameSnapshot)
    (post board : Game) (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (subj : ObjectPred) (matchCtx? : Option TriggerMatchCtx) (eIdx : Nat) (turn : Nat)
    (before after : EventObject) (evFrom evTo : Zone) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId)
    (hto : ∀ q, evTo ≠ .graveyard q) :
    matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
      subj .battlefield .graveyard none none none none matchCtx? eIdx
      (.rules turn (.zone (.moved before after evFrom evTo evVerb evActor entersWith libPos meldSec))
        cause bid) = none := by
  cases hres : matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
      subj .battlefield .graveyard none none none none matchCtx? eIdx
      (.rules turn (.zone (.moved before after evFrom evTo evVerb evActor entersWith libPos meldSec))
        cause bid) with
  | none => rfl
  | some p =>
    have his : (Option.some p).isSome = true := rfl
    rw [← hres, matchZoneChangeOne_permanentDies_moved_iff] at his
    rcases his.2.1 with ⟨q, hq⟩
    exact absurd hq (hto q)

theorem matchZoneChangeOne_permanentDies_none_of_phasedOut (pre : GameSnapshot)
    (post board : Game) (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (subj : ObjectPred) (matchCtx? : Option TriggerMatchCtx) (eIdx : Nat) (turn : Nat)
    (before after : EventObject) (evFrom evTo : Zone) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = true) :
    matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
      subj .battlefield .graveyard none none none none matchCtx? eIdx
      (.rules turn (.zone (.moved before after evFrom evTo evVerb evActor entersWith libPos meldSec))
        cause bid) = none := by
  cases hres : matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
      subj .battlefield .graveyard none none none none matchCtx? eIdx
      (.rules turn (.zone (.moved before after evFrom evTo evVerb evActor entersWith libPos meldSec))
        cause bid) with
  | none => rfl
  | some p =>
    have his : (Option.some p).isSome = true := rfl
    rw [← hres, matchZoneChangeOne_permanentDies_moved_iff] at his
    rw [hph] at his
    cases his.2.2.1

theorem matchZoneChangeOne_permanentDies_none_of_meldSplitSecondary (pre : GameSnapshot)
    (post board : Game) (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (subj : ObjectPred) (matchCtx? : Option TriggerMatchCtx) (eIdx : Nat) (turn : Nat)
    (before after : EventObject) (evFrom evTo : Zone) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (cause : EventCause) (bid : Option BatchId) :
    matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
      subj .battlefield .graveyard none none none none matchCtx? eIdx
      (.rules turn (.zone (.moved before after evFrom evTo evVerb evActor entersWith libPos true))
        cause bid) = none := by
  cases hres : matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
      subj .battlefield .graveyard none none none none matchCtx? eIdx
      (.rules turn (.zone (.moved before after evFrom evTo evVerb evActor entersWith libPos true))
        cause bid) with
  | none => rfl
  | some p =>
    have his : (Option.some p).isSome = true := rfl
    rw [← hres, matchZoneChangeOne_permanentDies_moved_iff] at his
    cases his.2.2.2.1

theorem matchZoneChangeOne_permanentDies_none_of_created (pre : GameSnapshot)
    (post board : Game) (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (subj : ObjectPred) (matchCtx? : Option TriggerMatchCtx) (eIdx : Nat) (turn : Nat)
    (obj : EventObject) (ctrl : PlayerId) (cause : EventCause) (bid : Option BatchId) :
    matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
      subj .battlefield .graveyard none none none none matchCtx? eIdx
      (.rules turn (.zone (.created obj ctrl)) cause bid) = none := by
  unfold matchZoneChangeOne
  dsimp only [GameEvent.change]
  have hzo : zoneEndpointMatches board src srcCtrl .battlefield (.outside ctrl) matchCtx? = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hc := (zoneEndpointMatches_dies_battlefield_iff board src srcCtrl (.outside ctrl) matchCtx?).mp h
    cases hc
  simp [hzo]

theorem matchZoneChangeOne_permanentDies_none_of_ceasedToExist (pre : GameSnapshot)
    (post board : Game) (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (subj : ObjectPred) (matchCtx? : Option TriggerMatchCtx) (eIdx : Nat) (turn : Nat)
    (snap : EventObject) (cause : EventCause) (bid : Option BatchId) :
    matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
      subj .battlefield .graveyard none none none none matchCtx? eIdx
      (.rules turn (.zone (.ceasedToExist snap)) cause bid) = none := by
  unfold matchZoneChangeOne
  dsimp only [GameEvent.change]
  have hnotGy : zoneEndpointMatches board src srcCtrl .graveyard (.outside snap.owner) matchCtx? = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rcases (zoneEndpointMatches_dies_graveyard_iff board src srcCtrl (.outside snap.owner) matchCtx?).mp h with ⟨_, hc⟩
    cases hc
  simp [hnotGy]

theorem matchZoneChangeOne_permanentDies_none_of_engine (pre : GameSnapshot)
    (post board : Game) (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (subj : ObjectPred) (matchCtx? : Option TriggerMatchCtx) (eIdx : Nat) (turn : Nat)
    (c : EngineChange) (bid : Option BatchId) :
    matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
      subj .battlefield .graveyard none none none none matchCtx? eIdx
      (.engine turn c bid) = none := rfl

/-- CR 700.4 Soundness Bridge: Whenever `matchZoneChangeOne` matches `TriggerPattern.permanentDies subj`
on ANY event `e`, that event satisfies `e.isPermanentToGraveyard = true`. -/
theorem matchZoneChangeOne_permanentDies_isSome_implies_isPermanentToGraveyard
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (grouping : BatchGrouping) (subj : ObjectPred) (matchCtx? : Option TriggerMatchCtx)
    (eIdx : Nat) (e : GameEvent)
    (h : (matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
      subj .battlefield .graveyard none none none none matchCtx? eIdx e).isSome = true) :
    e.isPermanentToGraveyard = true := by
  cases e with
  | engine turn c bid =>
    rw [matchZoneChangeOne_permanentDies_none_of_engine] at h
    cases h
  | rules turn r cause bid =>
    cases r with
    | zone z =>
      cases z with
      | created obj ctrl =>
        rw [matchZoneChangeOne_permanentDies_none_of_created] at h
        cases h
      | ceasedToExist snap =>
        rw [matchZoneChangeOne_permanentDies_none_of_ceasedToExist] at h
        cases h
      | moved before after evFrom evTo evVerb evActor entersWith libPos meldSec =>
        rw [matchZoneChangeOne_permanentDies_moved_iff] at h
        rcases h with ⟨rfl, ⟨gyOwner, rfl⟩, hph, rfl, _⟩
        exact GameEvent.isPermanentToGraveyard_of_moved turn before after gyOwner evVerb evActor
          entersWith libPos cause bid hph
    | turn _ | combat _ | damage _ | life _ | permanent _ | player _ | cast _
    | stackObject _ | continuousEffect _ | delayedTrigger _ | triggerQueue _ =>
      cases h

/-- CR 700.4: Singleton-batch biconditional lifting `matchZoneChangeOne_permanentDies_moved_iff`
to `matchZoneAndResourcePattern`. -/
theorem matchZoneAndResourcePattern_permanentDies_singleton_moved_iff
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (grouping : BatchGrouping) (subj : ObjectPred) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx) (turn : Nat)
    (before after : EventObject) (evFrom evTo : Zone) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId) :
    !(matchZoneAndResourcePattern pre post
        #[.rules turn (.zone (.moved before after evFrom evTo evVerb evActor entersWith libPos meldSec))
          cause bid]
        board src srcCtrl grouping (.permanentDies subj) limit matchCtx?).isEmpty = true ↔
      evFrom = .battlefield ∧ (∃ gyOwner, evTo = .graveyard gyOwner) ∧
        before.phasedOut = false ∧ meldSec = false ∧
        board.evalTriggerPred src srcCtrl (findTriggerEventObj pre before) subj
          (matchCtx? := matchCtx?) = true := by
  let e : GameEvent := .rules turn (.zone (.moved before after evFrom evTo evVerb evActor entersWith libPos meldSec)) cause bid
  have h1 :
      matchZoneAndResourcePattern pre post #[e] board src srcCtrl grouping (.permanentDies subj) limit matchCtx? =
      match matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
          subj .battlefield .graveyard none none none none matchCtx? 0 e with
      | some h => #[h]
      | none => #[] := by
    unfold matchZoneAndResourcePattern
    simp [TriggerPattern.permanentDies]
    cases matchZoneChangeOne pre post board src srcCtrl grouping (.zoneChange subj .battlefield .graveyard)
        subj .battlefield .graveyard none none none none matchCtx? 0 e <;> rfl
  rw [h1]
  rw [← matchZoneChangeOne_permanentDies_moved_iff pre post board src srcCtrl grouping subj matchCtx? 0
    turn before after evFrom evTo evVerb evActor entersWith libPos meldSec cause bid]
  cases matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
      subj .battlefield .graveyard none none none none matchCtx? 0 e <;> simp

private theorem forIn_id_congr_dies {α : Type} (l : List Nat) (init : α)
    (f g : Nat → α → Id (ForInStep α))
    (h : ∀ i acc, f i acc = g i acc) :
    Id.run (forIn (m := Id) l init f) = Id.run (forIn (m := Id) l init g) := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [Id.run, List.forIn_cons, Bind.bind, Pure.pure]
    rw [h a init]
    cases g a init with
    | done b => rfl
    | yield b => exact ih b

private theorem forIn_range_all_hits_pred (batch : Array GameEvent)
    (f : Nat → GameEvent → Option TriggerMatchPayload)
    (P : GameEvent → Prop)
    (hstep : ∀ i e p, batch[i]? = some e → f i e = some p → p.eventIdx = i ∧ P e) :
    ∀ (l : List Nat) (acc : Array TriggerMatchPayload),
      (∀ hit ∈ acc, ∃ e, batch[hit.eventIdx]? = some e ∧ P e) →
      ∀ hit ∈ Id.run (forIn (m := Id) l acc (fun i hits =>
        match batch[i]? with
        | some e =>
          match f i e with
          | some h => pure (ForInStep.yield (hits.push h))
          | none => pure (ForInStep.yield hits)
        | none => pure (ForInStep.yield hits))),
        ∃ e, batch[hit.eventIdx]? = some e ∧ P e := by
  intro l
  induction l with
  | nil =>
    intro acc hacc hit hmem
    exact hacc hit hmem
  | cons i rest ih =>
    intro acc hacc hit hmem
    simp only [Id.run, List.forIn_cons, Bind.bind, Pure.pure] at hmem
    cases hget : batch[i]? with
    | none =>
      simp only [hget] at hmem
      exact ih acc hacc hit hmem
    | some e =>
      simp only [hget] at hmem
      cases hf : f i e with
      | none =>
        simp only [hf] at hmem
        exact ih acc hacc hit hmem
      | some h =>
        simp only [hf] at hmem
        apply ih (acc.push h) _ hit hmem
        intro x hx
        rcases Array.mem_push.mp hx with hxold | rfl
        · exact hacc x hxold
        · obtain ⟨hidx, hpe⟩ := hstep i e x hget hf
          exact ⟨e, by rw [hidx]; exact hget, hpe⟩

/-- CR 700.4 Batch-Wide Soundness: For any batch of events, every trigger hit produced by
`matchZoneAndResourcePattern` for `TriggerPattern.permanentDies subj` corresponds to an
event in `batch` satisfying `e.isPermanentToGraveyard = true`. -/
theorem matchZoneAndResourcePattern_permanentDies_all_isPermanentToGraveyard
    (pre : GameSnapshot) (post : Game) (batch : Array GameEvent) (board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping) (subj : ObjectPred)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) :
    ∀ hit ∈ matchZoneAndResourcePattern pre post batch board src srcCtrl grouping
        (.permanentDies subj) limit matchCtx?,
      ∃ e, batch[hit.eventIdx]? = some e ∧ e.isPermanentToGraveyard = true := by
  have hidx_eq : ∀ i e p,
      matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
        subj .battlefield .graveyard none none none none matchCtx? i e = some p →
      p.eventIdx = i ∧ e.isPermanentToGraveyard = true := by
    intro i e p hp
    have his : (matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
        subj .battlefield .graveyard none none none none matchCtx? i e).isSome = true := by
      simp [hp]
    have hperm := matchZoneChangeOne_permanentDies_isSome_implies_isPermanentToGraveyard
      pre post board src srcCtrl grouping subj matchCtx? i e his
    refine ⟨?_, hperm⟩
    rcases (GameEvent.isPermanentToGraveyard_iff e).mp hperm with
      ⟨b, a, gy, v, act, ew, lp, hch, hph⟩
    unfold matchZoneChangeOne at hp
    rw [hch, TriggerPattern.permanentDies_usesLookBack] at hp
    simp only [↓reduceIte] at hp
    repeat (split at hp <;> try cases hp)
    rfl
  unfold matchZoneAndResourcePattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  intro hit hmem
  have hcongr :
      Id.run (forIn (m := Id) (List.range' 0 [0:batch.size].size) #[] (fun eIdx __s =>
        match batch[eIdx]? with
        | some e =>
          match matchZoneChangeOne pre post board src srcCtrl grouping
              (.zoneChange subj .battlefield .graveyard) subj .battlefield .graveyard none none none none matchCtx? eIdx e with
          | some h => pure (ForInStep.yield (__s.push h))
          | _ => pure (ForInStep.yield __s)
        | _ => pure (ForInStep.yield __s))) =
      Id.run (forIn (m := Id) (List.range' 0 [0:batch.size].size) #[] (fun i hits =>
        match batch[i]? with
        | some e =>
          match matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
              subj .battlefield .graveyard none none none none matchCtx? i e with
          | some h => pure (ForInStep.yield (hits.push h))
          | none => pure (ForInStep.yield hits)
        | none => pure (ForInStep.yield hits))) := by
    apply forIn_id_congr_dies
    intro i acc
    unfold TriggerPattern.permanentDies
    cases batch[i]? with
    | none => rfl
    | some e =>
      dsimp only
      cases matchZoneChangeOne pre post board src srcCtrl grouping
          (.zoneChange subj .battlefield .graveyard) subj .battlefield .graveyard none none none none matchCtx? i e <;> rfl
  have hmem' : hit ∈ Id.run (forIn (m := Id) (List.range' 0 [0:batch.size].size) #[] (fun i hits =>
      match batch[i]? with
      | some e =>
        match matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
            subj .battlefield .graveyard none none none none matchCtx? i e with
        | some h => pure (ForInStep.yield (hits.push h))
        | none => pure (ForInStep.yield hits)
      | none => pure (ForInStep.yield hits))) := by
    rw [← hcongr]
    exact hmem
  exact forIn_range_all_hits_pred batch
    (fun i e => matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
      subj .battlefield .graveyard none none none none matchCtx? i e)
    (fun e => e.isPermanentToGraveyard = true)
    (fun i e p _ hp => hidx_eq i e p hp)
    (List.range' 0 [0:batch.size].size) #[]
    (fun _ hx => by simp at hx)
    hit hmem'

/-- CR 700.4 / CR 702.55c Batch-Wide Soundness: Every hit produced by `matchZoneAndResourcePattern`
for `TriggerPattern.hauntedCreatureDies` corresponds to a battlefield-to-graveyard death event
(`e.isPermanentToGraveyard = true`). -/
theorem matchZoneAndResourcePattern_hauntedCreatureDies_all_isPermanentToGraveyard
    (pre : GameSnapshot) (post : Game) (batch : Array GameEvent) (board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) :
    ∀ hit ∈ matchZoneAndResourcePattern pre post batch board src srcCtrl grouping
        .hauntedCreatureDies limit matchCtx?,
      ∃ e, batch[hit.eventIdx]? = some e ∧ e.isPermanentToGraveyard = true := by
  let hauntOne (i : Nat) (e : GameEvent) : Option TriggerMatchPayload :=
    if src.zone != .exile then none
    else
      match src.status.hauntingId, e with
      | some hid, .rules _ (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _ meldSec)) _ _ =>
        if !before.phasedOut && !meldSec && before.id == some hid then
          let beforeObj := findTriggerEventObj pre before
          some {
            eventIdx := i, cause := some beforeObj,
            causeController := (before.controller.orElse (fun _ => pre.controllerOf beforeObj)),
            lastKnownPower := some (pre.snapshotPower beforeObj),
            groupSourceId? := some beforeObj.id }
        else none
      | _, _ => none
  have hstep : ∀ i e p, batch[i]? = some e → hauntOne i e = some p →
      p.eventIdx = i ∧ e.isPermanentToGraveyard = true := by
    intro i e p _ hp
    dsimp only [hauntOne] at hp
    split at hp
    · cases hp
    · cases hhid : src.status.hauntingId with
      | none => simp [hhid] at hp
      | some hid =>
        cases e with
        | engine _ _ _ => simp [hhid] at hp
        | rules turn r cause bid =>
          cases r with
          | zone z =>
            cases z with
            | moved before after fromZ toZ verb actor entersWith libPos meldSec =>
              cases fromZ with
              | battlefield =>
                cases toZ with
                | graveyard gyOwner =>
                  cases meldSec with
                  | true =>
                    simp [hhid] at hp
                  | false =>
                    simp only [hhid] at hp
                    split at hp
                    · rename_i hcond
                      cases hp
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                      exact ⟨rfl, GameEvent.isPermanentToGraveyard_of_moved turn before after gyOwner
                        verb actor entersWith libPos cause bid hcond.1.1⟩
                    · cases hp
                | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
                  simp [hhid] at hp
              | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ =>
                simp [hhid] at hp
            | created _ _ | ceasedToExist _ => simp [hhid] at hp
          | turn _ | combat _ | damage _ | life _ | permanent _ | player _ | cast _
          | stackObject _ | continuousEffect _ | delayedTrigger _ | triggerQueue _ => simp [hhid] at hp
  unfold matchZoneAndResourcePattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  intro hit hmem
  have hcongr :
      Id.run (forIn (m := Id) (List.range' 0 [0:batch.size].size) #[] (fun eIdx __s =>
        match batch[eIdx]? with
        | some e =>
          match hauntOne eIdx e with
          | some h => pure (ForInStep.yield (__s.push h))
          | _ => pure (ForInStep.yield __s)
        | _ => pure (ForInStep.yield __s))) =
      Id.run (forIn (m := Id) (List.range' 0 [0:batch.size].size) #[] (fun i hits =>
        match batch[i]? with
        | some e =>
          match hauntOne i e with
          | some h => pure (ForInStep.yield (hits.push h))
          | none => pure (ForInStep.yield hits)
        | none => pure (ForInStep.yield hits))) := by
    apply forIn_id_congr_dies
    intro i acc
    cases batch[i]? with
    | none => rfl
    | some e =>
      dsimp only
      cases hauntOne i e <;> rfl
  have hmem' : hit ∈ Id.run (forIn (m := Id) (List.range' 0 [0:batch.size].size) #[] (fun i hits =>
      match batch[i]? with
      | some e =>
        match hauntOne i e with
        | some h => pure (ForInStep.yield (hits.push h))
        | none => pure (ForInStep.yield hits)
      | none => pure (ForInStep.yield hits))) := by
    rw [← hcongr]
    exact hmem
  exact forIn_range_all_hits_pred batch hauntOne (fun e => e.isPermanentToGraveyard = true) hstep
    (List.range' 0 [0:batch.size].size) #[] (fun _ hx => by simp at hx) hit hmem'

/-- CR 700.4 / CR 603.2d: Exact characterization of `TriggerCombatShared.extraTriggerEvOk` for
`EventPattern.permanentDied pred minCount` (e.g., *Teysa Karlov*): matches only
zone-change patterns caused by a phased-in battlefield-to-graveyard `ZoneEvent.moved`
whose pre-departure snapshot satisfies `pred`. -/
theorem extraTriggerEvOk_permanentDied_moved_iff (g : Game) (o : GameObject) (controller : PlayerId)
    (pred : ObjectPred) (minCount : Nat) (matchedPat? : Option TriggerPattern)
    (turn : Nat) (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId) :
    TriggerCombatShared.extraTriggerEvOk g o controller (some (.permanentDied pred minCount))
      (some (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec))
        cause bid)) matchedPat? = true ↔
      fromZ = .battlefield ∧ (∃ gyOwner, toZ = .graveyard gyOwner) ∧
        (matchedPat? = none ∨ ∃ s f t v a c et, matchedPat? = some (.zoneChange s f t v a c et)) ∧
        before.phasedOut = false ∧
        g.evalStaticPredFull o controller (lkiEventObjectAsGameObject before) pred = true := by
  unfold TriggerCombatShared.extraTriggerEvOk
  dsimp only [GameEvent.change]
  cases fromZ with
  | battlefield =>
    cases toZ with
    | graveyard gyOwner =>
      cases matchedPat? with
      | none =>
        simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', true_and, true_or]
        constructor
        · intro ⟨hph, hp⟩
          exact ⟨⟨gyOwner, rfl⟩, hph, hp⟩
        · intro ⟨_, hph, hp⟩
          exact ⟨hph, hp⟩
      | some pat =>
        cases pat with
        | zoneChange s f t v a c et =>
          simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', true_and]
          constructor
          · intro ⟨hph, hp⟩
            exact ⟨⟨gyOwner, rfl⟩, Or.inr ⟨s, f, t, v, a, c, et, rfl⟩, hph, hp⟩
          · intro ⟨_, _, hph, hp⟩
            exact ⟨hph, hp⟩
        | _ =>
          simp
    | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
      simp
  | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ =>
    simp

theorem extraTriggerEvOk_permanentDied_false_of_fromZone_ne_battlefield (g : Game) (o : GameObject)
    (controller : PlayerId) (pred : ObjectPred) (minCount : Nat)
    (matchedPat? : Option TriggerPattern) (turn : Nat) (before after : EventObject)
    (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (bid : Option BatchId)
    (hfrom : fromZ ≠ .battlefield) :
    TriggerCombatShared.extraTriggerEvOk g o controller (some (.permanentDied pred minCount))
      (some (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec))
        cause bid)) matchedPat? = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [extraTriggerEvOk_permanentDied_moved_iff] at h
  exact hfrom h.1

theorem extraTriggerEvOk_permanentDied_false_of_toZone_not_graveyard (g : Game) (o : GameObject)
    (controller : PlayerId) (pred : ObjectPred) (minCount : Nat)
    (matchedPat? : Option TriggerPattern) (turn : Nat) (before after : EventObject)
    (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (bid : Option BatchId)
    (hto : ∀ q, toZ ≠ .graveyard q) :
    TriggerCombatShared.extraTriggerEvOk g o controller (some (.permanentDied pred minCount))
      (some (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec))
        cause bid)) matchedPat? = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [extraTriggerEvOk_permanentDied_moved_iff] at h
  rcases h.2.1 with ⟨q, hq⟩
  exact hto q hq

theorem extraTriggerEvOk_permanentDied_false_of_phasedOut (g : Game) (o : GameObject)
    (controller : PlayerId) (pred : ObjectPred) (minCount : Nat)
    (matchedPat? : Option TriggerPattern) (turn : Nat) (before after : EventObject)
    (fromZ toZ : Zone) (verb : ZoneVerb) (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (bid : Option BatchId)
    (hph : before.phasedOut = true) :
    TriggerCombatShared.extraTriggerEvOk g o controller (some (.permanentDied pred minCount))
      (some (.rules turn (.zone (.moved before after fromZ toZ verb actor entersWith libPos meldSec))
        cause bid)) matchedPat? = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [extraTriggerEvOk_permanentDied_moved_iff] at h
  rw [hph] at h
  cases h.2.2.2.1

/-- CR 700.4 / CR 603.2d: A death-trigger doubler (`.permanentDied`) adds `0` extra copies
when the cause event is not a battlefield-to-graveyard move (e.g., discard, mill, or exile). -/
theorem extraTriggerCopies_permanentDied_singleton_non_death_zero (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (causeEv : GameEvent) (matchedPat? : Option TriggerPattern)
    (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred) (minCount : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra (some (.permanentDied pred minCount)) incEmb))])
    (hnoEv : TriggerCombatShared.extraTriggerEvOk g doubler controller (some (.permanentDied pred minCount))
      (some causeEv) matchedPat? = false)
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.extraTriggerCopies controller source (some causeEv) matchedPat? = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some causeEv) matchedPat? sc extra (some (.permanentDied pred minCount)) incEmb
    hsrcBf hperms hstat hnoEv hnoEff

/-- CR 700.4 / CR 603.2d: Conversely, when a phased-in permanent dies (`.battlefield → .graveyard gyOwner`)
satisfying `pred` and triggers a `TriggerPattern.permanentDies` ability on a battlefield permanent
in scope of a `.permanentDied` doubler (e.g., *Teysa Karlov*), `extraTriggerCopies` adds at least `extra`. -/
theorem extraTriggerCopies_permanentDied_singleton_death_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (subj : ObjectPred)
    (turn : Nat) (before after : EventObject) (gyOwner : PlayerId) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId)
    (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred) (minCount : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra (some (.permanentDied pred minCount)) incEmb))])
    (hph : before.phasedOut = false)
    (hpred : g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject before) pred = true)
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source
      (some (.rules turn (.zone (.moved before after .battlefield (.graveyard gyOwner)
        verb actor entersWith libPos meldSec)) cause bid))
      (some (.permanentDies subj)) ≥ extra := by
  have hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false := by
    cases hz : source.zone <;> simp only [GameObject.isOnBattlefield, hz, Bool.and_eq_true] at hsrcBf <;>
      first | rfl | exact Bool.noConfusion hsrcBf.1
  have hevOk : TriggerCombatShared.extraTriggerEvOk g doubler controller (some (.permanentDied pred minCount))
      (some (.rules turn (.zone (.moved before after .battlefield (.graveyard gyOwner)
        verb actor entersWith libPos meldSec)) cause bid))
      (some (.permanentDies subj)) = true :=
    (extraTriggerEvOk_permanentDied_moved_iff g doubler controller pred minCount
      (some (.permanentDies subj)) turn before after .battlefield (.graveyard gyOwner)
      verb actor entersWith libPos meldSec cause bid).mpr
      ⟨rfl, ⟨gyOwner, rfl⟩, Or.inr ⟨subj, .battlefield, .graveyard, none, none, none, none, rfl⟩, hph, hpred⟩
  exact TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source
    doubler _ (some (.permanentDies subj)) sc extra (some (.permanentDied pred minCount)) incEmb
    hsrcBf hnotEmb hperms hstat hevOk hscope

/-! ### 6. Runtime Zone-Move Reducer, Owner-Graveyard Routing & CR 614.6 Replacement Boundary -/

/-- CR 700.4 / CR 400.3: Applying a `.battlefield → .graveyard gyOwner` move via
`applyZoneMovedEvent` places the resulting object in `after.owner`'s graveyard. -/
theorem applyZoneMovedEvent_battlefield_to_graveyard_zone (g : Game)
    (before after : EventObject) (gyOwner : PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (evIdx? : Option Nat) (existing : GameObject)
    (hex : before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == .battlefield)) = some existing)
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects) :
    let g' := g.applyZoneMovedEvent before after .battlefield (.graveyard gyOwner) entersWith libPos evIdx?
    let newId := after.id.getD ⟨g.nextObjectId⟩
    (g'.findObject? newId).map (·.zone) = some (.graveyard after.owner) := by
  dsimp only
  unfold applyZoneMovedEvent
  simp only [hex, Zone.toOwnerZone]
  have hstripVal : (g.stripFromZoneList existing.id .battlefield).stateIndex.ObjectsValid
      (g.stripFromZoneList existing.id .battlefield).objects := by
    unfold stripFromZoneList
    exact hval
  have hstripDist : DistinctObjectIds (g.stripFromZoneList existing.id .battlefield).objects := by
    unfold stripFromZoneList
    exact hdist
  have hfind_modifyPlayer : ∀ (g0 : Game) (p : PlayerId) (f : Player → Player) (nid : ObjectId),
      (g0.modifyPlayer p f).findObject? nid = g0.findObject? nid := by
    intro g0 p f nid
    unfold modifyPlayer
    split <;> rfl
  have hfind_after_insert :
      ∀ (g0 : Game) (nid : ObjectId) (z : Zone) (lp : Option LibraryPosition),
        (g0.insertIntoZoneList nid z lp).findObject? nid = g0.findObject? nid := by
    intro g0 nid z lp
    unfold insertIntoZoneList
    cases z with
    | library p =>
      cases lp with
      | none => exact hfind_modifyPlayer g0 p _ nid
      | some pos => cases pos <;> exact hfind_modifyPlayer g0 p _ nid
    | hand p => exact hfind_modifyPlayer g0 p _ nid
    | graveyard p => exact hfind_modifyPlayer g0 p _ nid
    | battlefield | stack | exile | command | ante | outside _ => rfl
  rw [hfind_after_insert]
  have hfind_next_ts :
      ∀ (g0 : Game) (nid : ObjectId) (n1 n2 : Nat),
        ({ g0 with nextObjectId := n1, timestamp := n2 }).findObject? nid = g0.findObject? nid := by
    intro g0 nid n1 n2
    rfl
  rw [hfind_next_ts]
  have hfind_remap :
      ∀ (g0 : Game) (oldId nid : ObjectId),
        (g0.remapPerpetualEffects oldId nid).findObject? nid = g0.findObject? nid := by
    intro g0 oldId nid
    unfold remapPerpetualEffects
    split
    · rfl
    · split <;> rfl
  rw [hfind_remap]
  have hnotStack : (Zone.battlefield == Zone.stack) = false := rfl
  simp only [hnotStack, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  let g1 := g.stripFromZoneList existing.id .battlefield
  let newId := after.id.getD ⟨g.nextObjectId⟩
  let fresh := materializeMovedObject before after (.graveyard after.owner) entersWith evIdx? newId (g.timestamp + 1)
    (adjustTokenCardDef after.token (match after.printed with
      | some p => p
      | none =>
        if let some origCard := existing.unprototypedCard then origCard
        else if existing.status.transformed then
          match existing.printed.otherFace with
          | some front =>
            let keepToken := existing.printed.isToken
            let keepModal := existing.printed.isModalDfc
            { front with
              isToken := keepToken
              isModalDfc := keepModal
              otherFace := some { existing.printed with isToken := keepToken, isModalDfc := keepModal, otherFace := none } }
          | none => existing.printed
        else existing.printed)) (some existing)
  have hfreshId : fresh.id = newId := rfl
  have hfreshZone : fresh.zone = .graveyard after.owner := rfl
  have hfind_rep : (g1.replaceObjectMoved existing.id fresh).findObject? fresh.id = some fresh := by
    have hremVal := removeObjectById_preserves_objectsValid (g := g1) existing.id hstripVal hstripDist
    have hremDist := removeObjectById_preserves_distinctIds (g := g1) existing.id hstripDist
    have hputVal := putObject_preserves_objectsValid (g := g1.removeObjectById existing.id) fresh hremVal hremDist
    have hputDist := putObject_preserves_distinctIds (g := g1.removeObjectById existing.id) fresh hremVal hremDist
    have hmem : fresh ∈ ((g1.removeObjectById existing.id).putObject fresh).objects := by
      unfold putObject
      have hcnt : ((g1.removeObjectById existing.id).stateIndex.objCount ==
          (g1.removeObjectById existing.id).objects.size) = true := beq_iff_eq.mpr hremVal.1
      dsimp only
      simp only [hcnt, ↓reduceIte]
      split
      · rename_i i hfind
        simp only [hcnt, ↓reduceIte] at hfind
        exact Array.mem_set (g1.removeObjectById existing.id |>.findObjectIdx?_lt fresh.id i hfind)
      · exact Array.mem_push_self
    unfold replaceObjectMoved
    rw [findObject?_eq_linear hputVal hputDist fresh.id]
    obtain ⟨idx, hidx, hget⟩ := Array.getElem_of_mem hmem
    have hidxEq : ((g1.removeObjectById existing.id).putObject fresh).objects.findIdx? (·.id == fresh.id) = some idx := by
      rw [Array.findIdx?_eq_some_iff_getElem]
      refine ⟨hidx, by simp [hget], ?_⟩
      intro j hj hbeq
      have heq := beq_iff_eq.mp hbeq
      have hjeq := hputDist j idx (Nat.lt_trans hj hidx) hidx (by rw [heq, hget])
      omega
    rw [hidxEq]
    simp [hidx, hget]
  change ((g1.replaceObjectMoved existing.id fresh).findObject? newId).map (·.zone) = some (.graveyard after.owner)
  rw [← hfreshId, hfind_rep]
  simp [hfreshZone]

private theorem zone_toOwnerZone_idem (z : Zone) (owner : PlayerId) :
    (z.toOwnerZone owner).toOwnerZone owner = z.toOwnerZone owner := by
  cases z <;> rfl

/-- CR 700.4 / CR 400.3: `replaceZoneMove` always produces a CR 400.3 owner-clamped destination. -/
theorem replaceZoneMove_dies_dest_owner_clamped (g : Game) (old : GameObject)
    (beforeSnap : EventObject) (initialDest : Zone) (verb : Option ZoneVerb)
    (actor : Option PlayerId) (libPos : Option LibraryPosition)
    (preBf : Option (Array GameObject)) (applied : Array ReplacementId)
    (cause : Option EventCause) (lkiCtrl? : Option PlayerId) :
    let res := g.replaceZoneMove old beforeSnap initialDest verb actor libPos preBf applied cause lkiCtrl?
    res.dest = res.dest.toOwnerZone old.owner := by
  unfold replaceZoneMove
  dsimp only
  exact (zone_toOwnerZone_idem _ old.owner).symm

/-- CR 700.4 / CR 614.6: Whenever `replaceZoneMove` redirects a battlefield permanent's move
to any non-graveyard destination (for example, `.exile` under *Rest in Peace*, *Leyline of the
Void*, finality counter CR 122.1h, or an until-EOT exile-if-dies effect), the resulting
`ZoneEvent.moved` is NEVER a dying event (`isPermanentToGraveyard = false` and
`isCreatureToGraveyard = false`). -/
theorem replaceZoneMove_dest_not_graveyard_not_dies (g : Game) (old : GameObject)
    (beforeSnap afterSnap : EventObject) (initialDest : Zone) (verb : Option ZoneVerb)
    (actor : Option PlayerId) (libPos : Option LibraryPosition)
    (preBf : Option (Array GameObject)) (applied : Array ReplacementId)
    (cause : Option EventCause) (lkiCtrl? : Option PlayerId)
    (evVerb : ZoneVerb) (entersWith : CounterBag) (meldSec : Bool) (evCause : EventCause)
    (bid : Option BatchId)
    (hnotGy : ∀ q,
      (g.replaceZoneMove old beforeSnap initialDest verb actor libPos preBf applied cause lkiCtrl?).dest ≠
        .graveyard q) :
    let res := g.replaceZoneMove old beforeSnap initialDest verb actor libPos preBf applied cause lkiCtrl?
    let ev : GameEvent :=
      .rules g.turnNumber (.zone (.moved beforeSnap afterSnap old.zone res.dest
        evVerb actor entersWith libPos meldSec)) evCause bid
    ev.isPermanentToGraveyard = false ∧ ev.isCreatureToGraveyard = false :=
  ⟨GameEvent.isPermanentToGraveyard_false_of_toZone_not_graveyard g.turnNumber beforeSnap afterSnap
      old.zone _ evVerb actor entersWith libPos meldSec evCause bid hnotGy,
   GameEvent.isCreatureToGraveyard_false_of_toZone_not_graveyard g.turnNumber beforeSnap afterSnap
      old.zone _ evVerb actor entersWith libPos meldSec evCause bid hnotGy⟩

/-- CR 700.4 / CR 614.6: Specialization for exile replacements (`res.dest = .exile`): the
modified event never counts as dying and never triggers `TriggerPattern.permanentDies`. -/
theorem replaceZoneMove_dest_exile_not_dies (g : Game) (old : GameObject)
    (beforeSnap afterSnap : EventObject) (initialDest : Zone) (verb : Option ZoneVerb)
    (actor : Option PlayerId) (libPos : Option LibraryPosition)
    (preBf : Option (Array GameObject)) (applied : Array ReplacementId)
    (cause : Option EventCause) (lkiCtrl? : Option PlayerId)
    (evVerb : ZoneVerb) (entersWith : CounterBag) (meldSec : Bool) (evCause : EventCause)
    (bid : Option BatchId)
    (hexile : (g.replaceZoneMove old beforeSnap initialDest verb actor libPos preBf applied cause lkiCtrl?).dest = .exile) :
    let res := g.replaceZoneMove old beforeSnap initialDest verb actor libPos preBf applied cause lkiCtrl?
    let ev : GameEvent :=
      .rules g.turnNumber (.zone (.moved beforeSnap afterSnap old.zone res.dest
        evVerb actor entersWith libPos meldSec)) evCause bid
    ev.isPermanentToGraveyard = false ∧ ev.isCreatureToGraveyard = false ∧
      ∀ (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
        (grouping : BatchGrouping) (subj : ObjectPred) (matchCtx? : Option TriggerMatchCtx) (eIdx : Nat),
        matchZoneChangeOne pre post board src srcCtrl grouping (.permanentDies subj)
          subj .battlefield .graveyard none none none none matchCtx? eIdx ev = none := by
  have hnotGy : ∀ q,
      (g.replaceZoneMove old beforeSnap initialDest verb actor libPos preBf applied cause lkiCtrl?).dest ≠
        .graveyard q := by
    intro q hq; rw [hexile] at hq; cases hq
  obtain ⟨hp, hc⟩ := replaceZoneMove_dest_not_graveyard_not_dies g old beforeSnap afterSnap
    initialDest verb actor libPos preBf applied cause lkiCtrl? evVerb entersWith meldSec evCause bid hnotGy
  refine ⟨hp, hc, ?_⟩
  intro pre post board src srcCtrl grouping subj matchCtx? eIdx
  exact matchZoneChangeOne_permanentDies_none_of_toZone_not_graveyard pre post board src srcCtrl
    grouping subj matchCtx? eIdx g.turnNumber beforeSnap afterSnap old.zone _ evVerb actor
    entersWith libPos meldSec evCause bid hnotGy

/-- CR 700.4: Conversely, when a phased-in battlefield permanent's `replaceZoneMove` keeps its
destination as `.graveyard old.owner`, the resulting primary `ZoneEvent.moved` satisfies
`isPermanentToGraveyard = true` (and `isCreatureToGraveyard = beforeSnap.creature`). -/
theorem replaceZoneMove_dest_graveyard_dies (g : Game) (old : GameObject)
    (beforeSnap afterSnap : EventObject) (initialDest : Zone) (verb : Option ZoneVerb)
    (actor : Option PlayerId) (libPos : Option LibraryPosition)
    (preBf : Option (Array GameObject)) (applied : Array ReplacementId)
    (cause : Option EventCause) (lkiCtrl? : Option PlayerId)
    (evVerb : ZoneVerb) (entersWith : CounterBag) (evCause : EventCause) (bid : Option BatchId)
    (hbf : old.zone = .battlefield) (hph : beforeSnap.phasedOut = false)
    (hgy : (g.replaceZoneMove old beforeSnap initialDest verb actor libPos preBf applied cause lkiCtrl?).dest =
      .graveyard old.owner) :
    let res := g.replaceZoneMove old beforeSnap initialDest verb actor libPos preBf applied cause lkiCtrl?
    let ev : GameEvent :=
      .rules g.turnNumber (.zone (.moved beforeSnap afterSnap old.zone res.dest
        evVerb actor entersWith libPos false)) evCause bid
    ev.isPermanentToGraveyard = true ∧ ev.isCreatureToGraveyard = beforeSnap.creature := by
  dsimp only
  rw [hbf, hgy]
  refine ⟨GameEvent.isPermanentToGraveyard_of_moved g.turnNumber beforeSnap afterSnap old.owner
    evVerb actor entersWith libPos evCause bid hph, ?_⟩
  simp [GameEvent.isCreatureToGraveyard, GameEvent.change, hph]

/-! ### 7. Concrete End-to-End Non-Vacuity Witnesses -/

private def cr700_4BearCard : CardDef :=
  { name := "Grizzly Bears"
    manaCost := { symbols := #[.generic 1, .colored .green] }
    types := #[.creature]
    subtypes := #[CardSubtype.ofName "Bear"]
    power := some (.fixed 2)
    toughness := some (.fixed 2) }

private def cr700_4TokenCard : CardDef :=
  { name := "Soldier"
    types := #[.creature]
    subtypes := #[CardSubtype.ofName "Soldier"]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
    isToken := true }

private def cr700_4ArtifactCard : CardDef :=
  { name := "Sol Ring"
    manaCost := { symbols := #[.generic 1] }
    types := #[.artifact] }

private def cr700_4InstantCard : CardDef :=
  { name := "Shock"
    manaCost := { symbols := #[.colored .red] }
    types := #[.instant] }

private def cr700_4TwoPlayerBase : Game :=
  let p0 : Player := { id := ⟨0⟩, name := "Alice" }
  let p1 : Player := { id := ⟨1⟩, name := "Bob" }
  { players := #[p0, p1], turnNumber := 1, activePlayer := ⟨0⟩, priority := ⟨0⟩ }

private def cr700_4MkObj (id : Nat) (card : CardDef) (z : Zone)
    (ctrl : Option PlayerId) (status : Status := {}) : GameObject :=
  { id := ⟨id⟩, printed := card, owner := ⟨0⟩, controller := ctrl,
    defaultController := if z == .battlefield then ctrl else none,
    zone := z, status := status, timestamp := id + 1 }

private def cr700_4MkSnap (id : Nat) (card : CardDef) (z : Zone)
    (ctrl : Option PlayerId) (isTok : Bool := false)
    (attacking : Bool := false) : EventObject :=
  { id := some ⟨id⟩, name := card.name, owner := ⟨0⟩, controller := ctrl,
    zone := z, types := card.types, subtypes := card.subtypes,
    token := isTok, attacking := attacking,
    printed := some card }

private def cr700_4PosObjs : Array GameObject :=
  #[cr700_4MkObj 0 cr700_4BearCard .battlefield (some ⟨0⟩),
    cr700_4MkObj 1 cr700_4BearCard .battlefield (some ⟨0⟩),
    cr700_4MkObj 2 cr700_4BearCard .battlefield (some ⟨0⟩),
    cr700_4MkObj 3 cr700_4TokenCard .battlefield (some ⟨0⟩),
    cr700_4MkObj 4 cr700_4ArtifactCard .battlefield (some ⟨0⟩),
    cr700_4MkObj 5 cr700_4BearCard .battlefield (some ⟨0⟩)]

private def cr700_4PosBoard : Game :=
  { cr700_4TwoPlayerBase.withObjects cr700_4PosObjs with nextObjectId := 6 }

private def cr700_4EvD : GameEvent :=
  .rules 1 (.zone (.moved
    (cr700_4MkSnap 0 cr700_4BearCard .battlefield (some ⟨0⟩) false true)
    (cr700_4MkSnap 100 cr700_4BearCard (.graveyard ⟨0⟩) none)
    .battlefield (.graveyard ⟨0⟩) .destroy (some ⟨1⟩) #[] none false)) (.gameRule .spellCast) none

private def cr700_4EvS : GameEvent :=
  .rules 1 (.zone (.moved
    (cr700_4MkSnap 1 cr700_4BearCard .battlefield (some ⟨0⟩))
    (cr700_4MkSnap 101 cr700_4BearCard (.graveyard ⟨0⟩) none)
    .battlefield (.graveyard ⟨0⟩) .sacrifice (some ⟨0⟩) #[] none false)) (.costPayment .sacrifice ⟨0⟩ none) none

private def cr700_4EvP : GameEvent :=
  .rules 1 (.zone (.moved
    (cr700_4MkSnap 2 cr700_4BearCard .battlefield (some ⟨0⟩))
    (cr700_4MkSnap 102 cr700_4BearCard (.graveyard ⟨0⟩) none)
    .battlefield (.graveyard ⟨0⟩) .put none #[] none false)) (.stateBased .zeroOrLessToughness) none

private def cr700_4EvT : GameEvent :=
  .rules 1 (.zone (.moved
    (cr700_4MkSnap 3 cr700_4TokenCard .battlefield (some ⟨0⟩) true)
    (cr700_4MkSnap 103 cr700_4TokenCard (.graveyard ⟨0⟩) none true)
    .battlefield (.graveyard ⟨0⟩) .destroy (some ⟨1⟩) #[] none false)) (.gameRule .spellCast) none

private def cr700_4EvA : GameEvent :=
  .rules 1 (.zone (.moved
    (cr700_4MkSnap 4 cr700_4ArtifactCard .battlefield (some ⟨0⟩))
    (cr700_4MkSnap 104 cr700_4ArtifactCard (.graveyard ⟨0⟩) none)
    .battlefield (.graveyard ⟨0⟩) .destroy (some ⟨1⟩) #[] none false)) (.gameRule .spellCast) none

private def cr700_4PosEvents : Array GameEvent :=
  #[cr700_4EvD, cr700_4EvS, cr700_4EvP, cr700_4EvT, cr700_4EvA]

private theorem cr700_4_bear_creature (id : Nat) (z : Zone) (ctrl : Option PlayerId)
    (isTok atk : Bool) :
    (cr700_4MkSnap id cr700_4BearCard z ctrl isTok atk).creature = true := by
  unfold EventObject.creature EventObject.hasType cr700_4MkSnap cr700_4BearCard
  rw [← Array.any_toList]
  simp
  rfl

private theorem cr700_4_token_creature (id : Nat) (z : Zone) (ctrl : Option PlayerId)
    (isTok atk : Bool) :
    (cr700_4MkSnap id cr700_4TokenCard z ctrl isTok atk).creature = true := by
  unfold EventObject.creature EventObject.hasType cr700_4MkSnap cr700_4TokenCard
  rw [← Array.any_toList]
  simp
  rfl

private theorem cr700_4_artifact_not_creature (id : Nat) (z : Zone) (ctrl : Option PlayerId)
    (isTok atk : Bool) :
    (cr700_4MkSnap id cr700_4ArtifactCard z ctrl isTok atk).creature = false := by
  unfold EventObject.creature EventObject.hasType cr700_4MkSnap cr700_4ArtifactCard
  rw [← Array.any_toList]
  simp
  rfl

/-- Concrete end-to-end witness for CR 700.4 positive cases:
1. A creature destroyed (`.destroy`), a creature sacrificed (`.sacrifice`), a creature moved by
   0-toughness SBA (`.put`), a creature token dying (`isToken = true`, CR 111.7), and a
   non-creature artifact moving from `.battlefield` to `.graveyard` ALL satisfy
   `isPermanentToGraveyard` and `watches .wouldEnterGraveyardFromBattlefield`;
2. The four creature deaths satisfy `isCreatureToGraveyard` and `watches .wouldDie`, increment
   `loggedCreatureDeaths` to `4`, and populate `lastDiedAttacker`, while the non-creature artifact
   death increments `isPermanentToGraveyard` without incrementing `loggedCreatureDeaths`;
3. For any `ops : EvalExpr.CharacteristicOps`, `EvalExpr.evalObjectPredWith`
   (`.putIntoGraveyardFromBattlefieldThisTurn`), `EvalExpr.evalValueWith`
   (`.countTurnEvents .died .any .anyObject` = `1` for both creature and non-creature artifact,
   `.countTurnEvents .died .any (.hasType .creature)` = `1` for creature and `0` for artifact),
   `EvalExpr.evalEventPatternOnTurnWith` (`.permanentDied .anyObject 1`), `Game.evalCondL4`
   (`.permanentDied .anyObject 1`), and `Game.matchZoneAndResourcePattern`
   (`TriggerPattern.permanentDies .anyObject`) all hold, and `Game.applyZoneMovedEvent` places
   the dying object in `⟨0⟩`'s graveyard. -/
theorem concrete_cr700_4_dies_verbs_tokens_and_triggers_witness (ops : EvalExpr.CharacteristicOps) :
    let g6 := cr700_4PosBoard
    let watcher := cr700_4MkObj 5 cr700_4BearCard .battlefield (some ⟨0⟩)
    let snapD := cr700_4MkSnap 0 cr700_4BearCard .battlefield (some ⟨0⟩) false true
    let afterD := cr700_4MkSnap 100 cr700_4BearCard (.graveyard ⟨0⟩) none
    let gMoved := g6.applyZoneMovedEvent snapD afterD .battlefield (.graveyard ⟨0⟩) #[] none (some 0)
    let evs := cr700_4PosEvents
    let gDone := { g6 with events := evs }
    let gSingle := { g6 with events := #[cr700_4EvD] }
    let gSingleArt := { g6 with events := #[cr700_4EvA] }
    let env : EvalEnv := { controller := ⟨0⟩, sourceId := some watcher.id }
    (gMoved.findObject? ⟨100⟩).map (·.zone) = some (.graveyard ⟨0⟩) ∧
    (evs.map GameEvent.isPermanentToGraveyard) = #[true, true, true, true, true] ∧
    (evs.map GameEvent.isCreatureToGraveyard) = #[true, true, true, true, false] ∧
    (evs.map (·.watches .wouldDie)) = #[true, true, true, true, false] ∧
    (evs.map (·.watches .wouldEnterGraveyardFromBattlefield)) = #[true, true, true, true, true] ∧
    gDone.loggedCreatureDeaths = 4 ∧
    gSingleArt.loggedCreatureDeaths = 0 ∧
    GameEvent.lastDiedAttacker evs = some ⟨100⟩ ∧
    EvalExpr.evalObjectPredWith ops gSingle env (.lki afterD) (.history .putIntoGraveyardFromBattlefieldThisTurn) = true ∧
    EvalExpr.evalValueWith ops gSingle env (.countTurnEvents .died .any .anyObject) = 1 ∧
    EvalExpr.evalValueWith ops gSingle env (.countTurnEvents .died .any (.hasType .creature)) = 1 ∧
    EvalExpr.evalValueWith ops gSingleArt env (.countTurnEvents .died .any .anyObject) = 1 ∧
    EvalExpr.evalValueWith ops gSingleArt env (.countTurnEvents .died .any (.hasType .creature)) = 0 ∧
    EvalExpr.evalEventPatternOnTurnWith ops gSingle env 1 .any (.permanentDied .anyObject 1) = true ∧
    gSingle.evalCondL4 watcher ⟨0⟩ watcher (#[.creature], #[], #[])
      (.turnHistory (.eventOccurredThisTurn .any (.permanentDied .anyObject 1))) = true ∧
    !(Game.matchZoneAndResourcePattern g6 gSingle #[cr700_4EvD] g6 watcher ⟨0⟩ .perOccurrence
      (.permanentDies .anyObject) .unlimited).isEmpty = true := by
  intro g6 watcher snapD afterD gMoved evs gDone gSingle gSingleArt env
  have hcrD : cr700_4EvD.isCreatureToGraveyard = true :=
    GameEvent.isCreatureToGraveyard_of_moved 1 _ _ ⟨0⟩ .destroy (some ⟨1⟩) #[] none (.gameRule .spellCast) none
      rfl (cr700_4_bear_creature 0 .battlefield (some ⟨0⟩) false true)
  have hcrS : cr700_4EvS.isCreatureToGraveyard = true :=
    GameEvent.isCreatureToGraveyard_of_moved 1 _ _ ⟨0⟩ .sacrifice (some ⟨0⟩) #[] none (.costPayment .sacrifice ⟨0⟩ none) none
      rfl (cr700_4_bear_creature 1 .battlefield (some ⟨0⟩) false false)
  have hcrP : cr700_4EvP.isCreatureToGraveyard = true :=
    GameEvent.isCreatureToGraveyard_of_moved 1 _ _ ⟨0⟩ .put none #[] none (.stateBased .zeroOrLessToughness) none
      rfl (cr700_4_bear_creature 2 .battlefield (some ⟨0⟩) false false)
  have hcrT : cr700_4EvT.isCreatureToGraveyard = true :=
    GameEvent.isCreatureToGraveyard_of_moved 1 _ _ ⟨0⟩ .destroy (some ⟨1⟩) #[] none (.gameRule .spellCast) none
      rfl (cr700_4_token_creature 3 .battlefield (some ⟨0⟩) true false)
  have hcrA : cr700_4EvA.isCreatureToGraveyard = false :=
    GameEvent.isCreatureToGraveyard_false_of_noncreature 1 _ _ .battlefield (.graveyard ⟨0⟩) .destroy (some ⟨1⟩)
      #[] none false (.gameRule .spellCast) none (cr700_4_artifact_not_creature 4 .battlefield (some ⟨0⟩) false false)
  have hpermMap : evs.map GameEvent.isPermanentToGraveyard = #[true, true, true, true, true] := by
    simp [evs, cr700_4PosEvents, cr700_4EvD, cr700_4EvS, cr700_4EvP, cr700_4EvT, cr700_4EvA,
      GameEvent.isPermanentToGraveyard, GameEvent.change, cr700_4MkSnap]
  have hcrMap : evs.map GameEvent.isCreatureToGraveyard = #[true, true, true, true, false] := by
    simp [evs, cr700_4PosEvents, hcrD, hcrS, hcrP, hcrT, hcrA]
  have hdist : DistinctObjectIds cr700_4PosObjs := by
    intro i j hi hj heq
    have hget : ∀ (k : Nat) (hk : k < cr700_4PosObjs.size), (cr700_4PosObjs[k]'hk).id = ⟨k⟩ := by
      intro k hk
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
      | 5 => rfl
      | k + 6 => simp [cr700_4PosObjs] at hk; omega
    rw [hget i hi, hget j hj] at heq
    exact congrArg ObjectId.raw heq
  have hval : g6.stateIndex.ObjectsValid g6.objects :=
    Game.withObjects_objectsValid cr700_4TwoPlayerBase cr700_4PosObjs hdist
  have hEvIdx : g6.stateIndex.indexedEventsSize = 0 :=
    ((Game.withObjects_preserves_eventsValid cr700_4TwoPlayerBase cr700_4PosObjs).mpr
      StateIndex.empty_valid.2).1
  have hrest6 : g6.restartEventIdx = 0 := rfl
  have hmovedZone : (gMoved.findObject? ⟨100⟩).map (·.zone) = some (.graveyard ⟨0⟩) := by
    have hfind0 : g6.findObject? ⟨0⟩ = some (cr700_4MkObj 0 cr700_4BearCard .battlefield (some ⟨0⟩)) := by
      rw [Game.findObject?_eq_linear hval hdist ⟨0⟩]
      have hidx : g6.objects.findIdx? (·.id == ⟨0⟩) = some 0 := by
        rw [Array.findIdx?_eq_some_iff_getElem]
        exact ⟨by simp [g6, cr700_4PosBoard, Game.withObjects, cr700_4PosObjs], rfl, fun j hj => by omega⟩
      rw [hidx]
      rfl
    have hex : snapD.id.bind (fun bid => (g6.findObject? bid).filter (·.zone == .battlefield)) =
        some (cr700_4MkObj 0 cr700_4BearCard .battlefield (some ⟨0⟩)) := by
      change (g6.findObject? ⟨0⟩).filter (·.zone == .battlefield) = _
      rw [hfind0]
      rfl
    exact Game.applyZoneMovedEvent_battlefield_to_graveyard_zone g6 snapD afterD ⟨0⟩ #[] none (some 0)
      (cr700_4MkObj 0 cr700_4BearCard .battlefield (some ⟨0⟩)) hex hval hdist
  have hlogged : gDone.loggedCreatureDeaths = 4 := by
    have htr : gDone.turnEventRange 1 = (0, evs.size) := by
      unfold Game.turnEventRange
      simp [gDone, hEvIdx, hrest6, evs, cr700_4PosEvents]
    rw [Game.loggedCreatureDeaths_eq]
    have hturn : gDone.turnNumber = 1 := rfl
    rw [hturn, htr]
    change GameEvent.creatureDeaths evs 1 = 4
    have hevsEq : evs = (((((#[] : Array GameEvent).push cr700_4EvD).push cr700_4EvS).push
        cr700_4EvP).push cr700_4EvT).push cr700_4EvA := rfl
    rw [hevsEq]
    repeat rw [GameEvent.creatureDeaths_push]
    rw [GameEvent.creatureDeaths_empty]
    rw [hcrD, hcrS, hcrP, hcrT, hcrA]
    simp [cr700_4EvD, cr700_4EvS, cr700_4EvP, cr700_4EvT, cr700_4EvA, GameEvent.turn]
  have htrArt : gSingleArt.turnEventRange 1 = (0, 1) := by
    unfold Game.turnEventRange
    simp [gSingleArt, hEvIdx, hrest6]
  have hloggedArt : gSingleArt.loggedCreatureDeaths = 0 := by
    rw [Game.loggedCreatureDeaths_eq]
    have hturn : gSingleArt.turnNumber = 1 := rfl
    rw [hturn, htrArt]
    change GameEvent.creatureDeaths #[cr700_4EvA] 1 = 0
    have hcrA' : (GameEvent.rules 1 (.zone (.moved
        (cr700_4MkSnap 4 cr700_4ArtifactCard .battlefield (some ⟨0⟩))
        (cr700_4MkSnap 104 cr700_4ArtifactCard (.graveyard ⟨0⟩) none)
        .battlefield (.graveyard ⟨0⟩) .destroy (some ⟨1⟩) #[] none false))
        (.gameRule .spellCast) none).isCreatureToGraveyard = false := hcrA
    dsimp only [cr700_4EvA]
    rw [GameEvent.creatureDeaths_singleton_moved, hcrA']
    rfl
  have hlastAtk : GameEvent.lastDiedAttacker evs = some ⟨100⟩ := by
    have hevsEq : evs = (((((#[] : Array GameEvent).push cr700_4EvD).push cr700_4EvS).push
        cr700_4EvP).push cr700_4EvT).push cr700_4EvA := rfl
    rw [hevsEq]
    dsimp only [cr700_4EvD, cr700_4EvS, cr700_4EvP, cr700_4EvT, cr700_4EvA]
    rw [GameEvent.lastDiedAttacker_push_non_attacking _ 1 _ _ _ _ _ _ _ _ _ _ _ rfl]
    rw [GameEvent.lastDiedAttacker_push_non_attacking _ 1 _ _ _ _ _ _ _ _ _ _ _ rfl]
    rw [GameEvent.lastDiedAttacker_push_non_attacking _ 1 _ _ _ _ _ _ _ _ _ _ _ rfl]
    rw [GameEvent.lastDiedAttacker_push_non_attacking _ 1 _ _ _ _ _ _ _ _ _ _ _ rfl]
    exact GameEvent.lastDiedAttacker_push_died_attacker #[] 1 _ _ ⟨0⟩ ⟨100⟩ .destroy (some ⟨1⟩) #[] none
      (.gameRule .spellCast) none rfl (cr700_4_bear_creature 0 .battlefield (some ⟨0⟩) false true) rfl rfl
  have htrSingle : gSingle.turnEventRange 1 = (0, 1) := by
    unfold Game.turnEventRange
    simp [gSingle, hEvIdx, hrest6]
  have hhist : EvalExpr.evalObjectPredWith ops gSingle env (.lki afterD)
      (.history .putIntoGraveyardFromBattlefieldThisTurn) = true :=
    EvalExpr.evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_singleton_died
      ops gSingle env (.lki afterD) ⟨100⟩ snapD afterD ⟨0⟩
      .destroy (some ⟨1⟩) #[] none false (.gameRule .spellCast) none rfl rfl rfl rfl htrSingle
  have hplMem : ∃ pl ∈ gSingle.players, pl.id = ⟨0⟩ :=
    ⟨{ id := ⟨0⟩, name := "Alice" }, by simp [gSingle, g6, cr700_4PosBoard, Game.withObjects, cr700_4TwoPlayerBase], rfl⟩
  have hplMemArt : ∃ pl ∈ gSingleArt.players, pl.id = ⟨0⟩ := hplMem
  have hcntAnyD : EvalExpr.evalValueWith ops gSingle env (.countTurnEvents .died .any .anyObject) = 1 :=
    EvalExpr.evalValueWith_countTurnEvents_died_singleton_anyObject ops gSingle env
      snapD afterD ⟨0⟩ .destroy (some ⟨1⟩) #[] none (.gameRule .spellCast) none rfl hplMem rfl htrSingle
  have hcntCrD : EvalExpr.evalValueWith ops gSingle env (.countTurnEvents .died .any (.hasType .creature)) = 1 :=
    EvalExpr.evalValueWith_countTurnEvents_died_singleton_creature_count ops gSingle env
      snapD afterD ⟨0⟩ .destroy (some ⟨1⟩) #[] none (.gameRule .spellCast) none rfl
      (by simp [snapD, cr700_4MkSnap, cr700_4BearCard]; rfl) hplMem rfl htrSingle
  have hcntAnyA : EvalExpr.evalValueWith ops gSingleArt env (.countTurnEvents .died .any .anyObject) = 1 :=
    EvalExpr.evalValueWith_countTurnEvents_died_singleton_anyObject ops gSingleArt env
      (cr700_4MkSnap 4 cr700_4ArtifactCard .battlefield (some ⟨0⟩))
      (cr700_4MkSnap 104 cr700_4ArtifactCard (.graveyard ⟨0⟩) none)
      ⟨0⟩ .destroy (some ⟨1⟩) #[] none (.gameRule .spellCast) none rfl hplMemArt rfl htrArt
  have hcntCrA : EvalExpr.evalValueWith ops gSingleArt env (.countTurnEvents .died .any (.hasType .creature)) = 0 :=
    EvalExpr.evalValueWith_countTurnEvents_died_singleton_noncreature_creature_count_zero ops gSingleArt env
      (cr700_4MkSnap 4 cr700_4ArtifactCard .battlefield (some ⟨0⟩))
      (cr700_4MkSnap 104 cr700_4ArtifactCard (.graveyard ⟨0⟩) none)
      ⟨0⟩ .destroy (some ⟨1⟩) #[] none (.gameRule .spellCast) none rfl
      (by simp [cr700_4MkSnap, cr700_4ArtifactCard]; rfl) hplMemArt rfl htrArt
  have hevPat : EvalExpr.evalEventPatternOnTurnWith ops gSingle env 1 .any
      (.permanentDied .anyObject 1) = true := by
    rw [EvalExpr.evalEventPatternOnTurnWith_permanentDied_singleton_moved_any
      ops gSingle env 1 .anyObject snapD afterD
      .battlefield (.graveyard ⟨0⟩) .destroy (some ⟨1⟩) #[] none false (.gameRule .spellCast) none
      ⟨0⟩ rfl hplMem rfl htrSingle]
    refine ⟨rfl, ⟨⟨0⟩, rfl⟩, rfl, rfl, ?_⟩
    unfold EvalExpr.evalObjectPredWith EvalExpr.defaultEvalFuel EvalExpr.evalObjectPredFuel ObjectPred.anyObject
    simp
  have hl4 : gSingle.evalCondL4 watcher ⟨0⟩ watcher (#[.creature], #[], #[])
      (.turnHistory (.eventOccurredThisTurn .any (.permanentDied .anyObject 1))) = true := by
    rw [Game.evalCondL4_permanentDied_singleton_moved_anyObject gSingle watcher ⟨0⟩ watcher
      (#[.creature], #[], #[]) snapD afterD .battlefield (.graveyard ⟨0⟩) .destroy (some ⟨1⟩)
      #[] none false (.gameRule .spellCast) none ⟨0⟩ rfl hplMem rfl htrSingle]
    exact ⟨rfl, ⟨⟨0⟩, rfl⟩, rfl, rfl⟩
  have htrig : !(Game.matchZoneAndResourcePattern g6 gSingle #[cr700_4EvD] g6 watcher ⟨0⟩ .perOccurrence
      (.permanentDies .anyObject) .unlimited).isEmpty = true := by
    have hpred : g6.evalTriggerPred watcher ⟨0⟩ (Game.findTriggerEventObj g6 snapD) .anyObject (matchCtx? := none) = true := by
      unfold Game.evalTriggerPred Game.evalStaticPredL5 Game.evalStaticPredCore
        EvalExpr.evalObjectPredWith EvalExpr.defaultEvalFuel EvalExpr.evalObjectPredFuel ObjectPred.anyObject
      simp
    exact (Game.matchZoneAndResourcePattern_permanentDies_singleton_moved_iff g6 gSingle g6 watcher ⟨0⟩
      .perOccurrence .anyObject .unlimited none 1 snapD afterD .battlefield (.graveyard ⟨0⟩) .destroy
      (some ⟨1⟩) #[] none false (.gameRule .spellCast) none).mpr ⟨rfl, ⟨⟨0⟩, rfl⟩, rfl, rfl, hpred⟩
  exact ⟨hmovedZone, hpermMap, hcrMap, hcrMap, hpermMap, hlogged, hloggedArt, hlastAtk,
    hhist, hcntAnyD, hcntCrD, hcntAnyA, hcntCrA, hevPat, hl4, htrig⟩

private def cr700_4NegBoard : Game :=
  let oHand := cr700_4MkObj 0 cr700_4BearCard (.hand ⟨0⟩) none
  let oLib := cr700_4MkObj 1 cr700_4BearCard (.library ⟨0⟩) none
  let oStack := cr700_4MkObj 2 cr700_4InstantCard .stack (some ⟨0⟩)
  let oFin := cr700_4MkObj 3 cr700_4BearCard .battlefield (some ⟨0⟩) (Status.withCounterBag {} #[(.finality, 1)])
  let oW := cr700_4MkObj 4 cr700_4BearCard .battlefield (some ⟨0⟩)
  { cr700_4TwoPlayerBase with objects := #[oHand, oLib, oStack, oFin, oW], nextObjectId := 5 }

private def cr700_4EvDisc : GameEvent :=
  .rules 1 (.zone (.moved
    (cr700_4MkSnap 0 cr700_4BearCard (.hand ⟨0⟩) none)
    (cr700_4MkSnap 200 cr700_4BearCard (.graveyard ⟨0⟩) none)
    (.hand ⟨0⟩) (.graveyard ⟨0⟩) .discard (some ⟨0⟩) #[] none false)) (.gameRule .spellCast) none

private def cr700_4EvMill : GameEvent :=
  .rules 1 (.zone (.moved
    (cr700_4MkSnap 1 cr700_4BearCard (.library ⟨0⟩) none)
    (cr700_4MkSnap 201 cr700_4BearCard (.graveyard ⟨0⟩) none)
    (.library ⟨0⟩) (.graveyard ⟨0⟩) .mill (some ⟨0⟩) #[] none false)) (.gameRule .spellCast) none

private def cr700_4EvStack : GameEvent :=
  .rules 1 (.zone (.moved
    (cr700_4MkSnap 2 cr700_4InstantCard .stack (some ⟨0⟩))
    (cr700_4MkSnap 202 cr700_4InstantCard (.graveyard ⟨0⟩) none)
    .stack (.graveyard ⟨0⟩) .resolve (some ⟨0⟩) #[] none false)) (.gameRule .spellCast) none

private def cr700_4EvBounce : GameEvent :=
  .rules 1 (.zone (.moved
    (cr700_4MkSnap 3 cr700_4BearCard .battlefield (some ⟨0⟩))
    (cr700_4MkSnap 203 cr700_4BearCard (.hand ⟨0⟩) none)
    .battlefield (.hand ⟨0⟩) .put none #[] none false)) (.gameRule .spellCast) none

private def cr700_4EvExile : GameEvent :=
  .rules 1 (.zone (.moved
    (cr700_4MkSnap 3 cr700_4BearCard .battlefield (some ⟨0⟩))
    (cr700_4MkSnap 204 cr700_4BearCard .exile none)
    .battlefield .exile .destroy (some ⟨1⟩) #[] none false)) (.gameRule .spellCast) none

private def cr700_4NegEvents : Array GameEvent :=
  #[cr700_4EvDisc, cr700_4EvMill, cr700_4EvStack, cr700_4EvBounce, cr700_4EvExile]

/-- Concrete end-to-end witness for CR 700.4 negative exclusions:
Hand discard (`.hand → .graveyard`), library mill (`.library → .graveyard`), stack resolution
(`.stack → .graveyard`), battlefield bounce (`.battlefield → .hand`), and battlefield exile
(`.battlefield → .exile`, e.g., after a CR 122.1h finality counter or CR 614.6 replacement)
ALL have `isPermanentToGraveyard = false`, `isCreatureToGraveyard = false`, `watches .wouldDie = false`,
`loggedCreatureDeaths = 0`, `lastDiedAttacker = none`, `EvalExpr` `.permanentDied = false`,
`putIntoGraveyardFromBattlefieldThisTurn = false`, `evalCondL4` `.permanentDied = false`, and
`matchZoneAndResourcePattern` (`TriggerPattern.permanentDies`) = `#[]`. -/
theorem concrete_cr700_4_non_death_exclusions_witness (ops : EvalExpr.CharacteristicOps) :
    let gFin := cr700_4NegBoard
    let watcher := cr700_4MkObj 4 cr700_4BearCard .battlefield (some ⟨0⟩)
    let afterHand := cr700_4MkSnap 200 cr700_4BearCard (.graveyard ⟨0⟩) none
    let afterExile := cr700_4MkSnap 204 cr700_4BearCard .exile none
    let evs := cr700_4NegEvents
    let gDone := { gFin with events := evs }
    let gDisc := { gFin with events := #[cr700_4EvDisc] }
    let gMill := { gFin with events := #[cr700_4EvMill] }
    let gBounce := { gFin with events := #[cr700_4EvBounce] }
    let gExile := { gFin with events := #[cr700_4EvExile] }
    let env : EvalEnv := { controller := ⟨0⟩, sourceId := some watcher.id }
    (evs.map GameEvent.isPermanentToGraveyard) = #[false, false, false, false, false] ∧
    (evs.map GameEvent.isCreatureToGraveyard) = #[false, false, false, false, false] ∧
    (evs.map (·.watches .wouldDie)) = #[false, false, false, false, false] ∧
    gDone.loggedCreatureDeaths = 0 ∧
    GameEvent.lastDiedAttacker evs = none ∧
    EvalExpr.evalObjectPredWith ops gDisc env (.lki afterHand) (.history .putIntoGraveyardFromBattlefieldThisTurn) = false ∧
    EvalExpr.evalObjectPredWith ops gExile env (.lki afterExile) (.history .putIntoGraveyardFromBattlefieldThisTurn) = false ∧
    EvalExpr.evalValueWith ops gDisc env (.countTurnEvents .died .any .anyObject) = 0 ∧
    EvalExpr.evalValueWith ops gMill env (.countTurnEvents .died .any .anyObject) = 0 ∧
    EvalExpr.evalValueWith ops gBounce env (.countTurnEvents .died .any .anyObject) = 0 ∧
    EvalExpr.evalValueWith ops gExile env (.countTurnEvents .died .any .anyObject) = 0 ∧
    EvalExpr.evalEventPatternOnTurnWith ops gDisc env 1 .any (.permanentDied .anyObject 1) = false ∧
    EvalExpr.evalEventPatternOnTurnWith ops gExile env 1 .any (.permanentDied .anyObject 1) = false ∧
    gDisc.evalCondL4 watcher ⟨0⟩ watcher (#[.creature], #[], #[])
      (.turnHistory (.eventOccurredThisTurn .any (.permanentDied .anyObject 1))) = false ∧
    gExile.evalCondL4 watcher ⟨0⟩ watcher (#[.creature], #[], #[])
      (.turnHistory (.eventOccurredThisTurn .any (.permanentDied .anyObject 1))) = false ∧
    (Game.matchZoneAndResourcePattern gFin gDone evs gFin watcher ⟨0⟩
      .perOccurrence (.permanentDies .anyObject) .unlimited).isEmpty = true := by
  intro gFin watcher afterHand afterExile evs gDone gDisc gMill gBounce gExile env
  have hpermMap : evs.map GameEvent.isPermanentToGraveyard = #[false, false, false, false, false] := by
    simp [evs, cr700_4NegEvents, cr700_4EvDisc, cr700_4EvMill, cr700_4EvStack, cr700_4EvBounce,
      cr700_4EvExile, GameEvent.isPermanentToGraveyard, GameEvent.change]
  have hcrMap : evs.map GameEvent.isCreatureToGraveyard = #[false, false, false, false, false] := by
    simp [evs, cr700_4NegEvents, cr700_4EvDisc, cr700_4EvMill, cr700_4EvStack, cr700_4EvBounce,
      cr700_4EvExile, GameEvent.isCreatureToGraveyard, GameEvent.change]
  have hlogged : gDone.loggedCreatureDeaths = 0 := by
    have htr : gDone.turnEventRange 1 = (0, evs.size) := by
      simp [gDone, gFin, cr700_4NegBoard, cr700_4TwoPlayerBase, Game.turnEventRange, evs, cr700_4NegEvents]
    rw [Game.loggedCreatureDeaths_eq]
    have hturn : gDone.turnNumber = 1 := rfl
    rw [hturn, htr]
    change GameEvent.creatureDeaths evs 1 = 0
    have hevsEq : evs = (((((#[] : Array GameEvent).push cr700_4EvDisc).push cr700_4EvMill).push
        cr700_4EvStack).push cr700_4EvBounce).push cr700_4EvExile := rfl
    rw [hevsEq]
    repeat rw [GameEvent.creatureDeaths_push]
    rw [GameEvent.creatureDeaths_empty]
    simp [cr700_4EvDisc, cr700_4EvMill, cr700_4EvStack, cr700_4EvBounce, cr700_4EvExile,
      GameEvent.isCreatureToGraveyard, GameEvent.change]
  have hlastAtk : GameEvent.lastDiedAttacker evs = none := by
    have hevsEq : evs = (((((#[] : Array GameEvent).push cr700_4EvDisc).push cr700_4EvMill).push
        cr700_4EvStack).push cr700_4EvBounce).push cr700_4EvExile := rfl
    rw [hevsEq]
    dsimp only [cr700_4EvDisc, cr700_4EvMill, cr700_4EvStack, cr700_4EvBounce, cr700_4EvExile]
    rw [GameEvent.lastDiedAttacker_push_non_graveyard _ 1 _ _ .battlefield .exile _ _ _ _ _ _ _ (fun _ h => by cases h)]
    rw [GameEvent.lastDiedAttacker_push_non_graveyard _ 1 _ _ .battlefield (.hand ⟨0⟩) _ _ _ _ _ _ _ (fun _ h => by cases h)]
    rw [GameEvent.lastDiedAttacker_push_non_battlefield _ 1 _ _ .stack _ _ _ _ _ _ _ _ (fun h => by cases h)]
    rw [GameEvent.lastDiedAttacker_push_non_battlefield _ 1 _ _ (.library ⟨0⟩) _ _ _ _ _ _ _ _ (fun h => by cases h)]
    rw [GameEvent.lastDiedAttacker_push_non_battlefield _ 1 _ _ (.hand ⟨0⟩) _ _ _ _ _ _ _ _ (fun h => by cases h)]
    exact GameEvent.lastDiedAttacker_empty
  have htrDisc : gDisc.turnEventRange 1 = (0, 1) := by
    simp [gDisc, gFin, cr700_4NegBoard, cr700_4TwoPlayerBase, Game.turnEventRange]
  have htrMill : gMill.turnEventRange 1 = (0, 1) := by
    simp [gMill, gFin, cr700_4NegBoard, cr700_4TwoPlayerBase, Game.turnEventRange]
  have htrBounce : gBounce.turnEventRange 1 = (0, 1) := by
    simp [gBounce, gFin, cr700_4NegBoard, cr700_4TwoPlayerBase, Game.turnEventRange]
  have htrExile : gExile.turnEventRange 1 = (0, 1) := by
    simp [gExile, gFin, cr700_4NegBoard, cr700_4TwoPlayerBase, Game.turnEventRange]
  have hhistDisc : EvalExpr.evalObjectPredWith ops gDisc env (.lki afterHand)
      (.history .putIntoGraveyardFromBattlefieldThisTurn) = false :=
    EvalExpr.evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_singleton_fromZone_ne_battlefield
      ops gDisc env (.lki afterHand) _ afterHand (.hand ⟨0⟩) (.graveyard ⟨0⟩)
      .discard (some ⟨0⟩) #[] none false (.gameRule .spellCast) none (fun h => by cases h) rfl htrDisc
  have hhistExile : EvalExpr.evalObjectPredWith ops gExile env (.lki afterExile)
      (.history .putIntoGraveyardFromBattlefieldThisTurn) = false :=
    EvalExpr.evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_singleton_toZone_not_graveyard
      ops gExile env (.lki afterExile) _ afterExile .battlefield .exile
      .destroy (some ⟨1⟩) #[] none false (.gameRule .spellCast) none (fun _ h => by cases h) rfl htrExile
  have hcntDisc : EvalExpr.evalValueWith ops gDisc env (.countTurnEvents .died .any .anyObject) = 0 :=
    EvalExpr.evalValueWith_countTurnEvents_died_singleton_fromZone_ne_battlefield
      ops gDisc env .any .anyObject _ afterHand (.hand ⟨0⟩) (.graveyard ⟨0⟩)
      .discard (some ⟨0⟩) #[] none false (.gameRule .spellCast) none (fun h => by cases h) rfl htrDisc
  have hcntMill : EvalExpr.evalValueWith ops gMill env (.countTurnEvents .died .any .anyObject) = 0 :=
    EvalExpr.evalValueWith_countTurnEvents_died_singleton_fromZone_ne_battlefield
      ops gMill env .any .anyObject _ _ (.library ⟨0⟩) (.graveyard ⟨0⟩)
      .mill (some ⟨0⟩) #[] none false (.gameRule .spellCast) none (fun h => by cases h) rfl htrMill
  have hcntBounce : EvalExpr.evalValueWith ops gBounce env (.countTurnEvents .died .any .anyObject) = 0 :=
    EvalExpr.evalValueWith_countTurnEvents_died_singleton_toZone_not_graveyard
      ops gBounce env .any .anyObject _ _ .battlefield (.hand ⟨0⟩)
      .put none #[] none false (.gameRule .spellCast) none (fun _ h => by cases h) rfl htrBounce
  have hcntExile : EvalExpr.evalValueWith ops gExile env (.countTurnEvents .died .any .anyObject) = 0 :=
    EvalExpr.evalValueWith_countTurnEvents_died_singleton_toZone_not_graveyard
      ops gExile env .any .anyObject _ afterExile .battlefield .exile
      .destroy (some ⟨1⟩) #[] none false (.gameRule .spellCast) none (fun _ h => by cases h) rfl htrExile
  have hevDisc : EvalExpr.evalEventPatternOnTurnWith ops gDisc env 1 .any
      (.permanentDied .anyObject 1) = false :=
    EvalExpr.evalEventPatternOnTurnWith_permanentDied_singleton_fromZone_ne_battlefield
      ops gDisc env 1 .any .anyObject 1 (Nat.le_refl 1)
      _ afterHand (.hand ⟨0⟩) (.graveyard ⟨0⟩) .discard (some ⟨0⟩) #[] none false (.gameRule .spellCast) none
      (fun h => by cases h) rfl htrDisc
  have hevExile : EvalExpr.evalEventPatternOnTurnWith ops gExile env 1 .any
      (.permanentDied .anyObject 1) = false :=
    EvalExpr.evalEventPatternOnTurnWith_permanentDied_singleton_toZone_not_graveyard
      ops gExile env 1 .any .anyObject 1 (Nat.le_refl 1)
      _ afterExile .battlefield .exile .destroy (some ⟨1⟩) #[] none false (.gameRule .spellCast) none
      (fun _ h => by cases h) rfl htrExile
  have hl4Disc : gDisc.evalCondL4 watcher ⟨0⟩ watcher (#[.creature], #[], #[])
      (.turnHistory (.eventOccurredThisTurn .any (.permanentDied .anyObject 1))) = false :=
    Game.evalCondL4_permanentDied_singleton_fromZone_ne_battlefield gDisc watcher ⟨0⟩ watcher
      (#[.creature], #[], #[]) .any .anyObject 1 (Nat.le_refl 1) _ afterHand (.hand ⟨0⟩) (.graveyard ⟨0⟩)
      .discard (some ⟨0⟩) #[] none false (.gameRule .spellCast) none (fun h => by cases h) rfl htrDisc
  have hl4Exile : gExile.evalCondL4 watcher ⟨0⟩ watcher (#[.creature], #[], #[])
      (.turnHistory (.eventOccurredThisTurn .any (.permanentDied .anyObject 1))) = false :=
    Game.evalCondL4_permanentDied_singleton_toZone_not_graveyard gExile watcher ⟨0⟩ watcher
      (#[.creature], #[], #[]) .any .anyObject 1 (Nat.le_refl 1) _ afterExile .battlefield .exile
      .destroy (some ⟨1⟩) #[] none false (.gameRule .spellCast) none (fun _ h => by cases h) rfl htrExile
  have htrig : (Game.matchZoneAndResourcePattern gFin gDone evs gFin watcher ⟨0⟩
      .perOccurrence (.permanentDies .anyObject) .unlimited).isEmpty = true := by
    cases hne : (Game.matchZoneAndResourcePattern gFin gDone evs gFin watcher ⟨0⟩
        .perOccurrence (.permanentDies .anyObject) .unlimited).isEmpty with
    | true => rfl
    | false =>
      have hpos : 0 < (Game.matchZoneAndResourcePattern gFin gDone evs gFin watcher ⟨0⟩
          .perOccurrence (.permanentDies .anyObject) .unlimited).size := by
        cases hsz : (Game.matchZoneAndResourcePattern gFin gDone evs gFin watcher ⟨0⟩
            .perOccurrence (.permanentDies .anyObject) .unlimited).size with
        | zero => simp [Array.isEmpty, hsz] at hne
        | succ k => omega
      have hmem := Array.getElem_mem hpos
      obtain ⟨e, he, hperm⟩ := Game.matchZoneAndResourcePattern_permanentDies_all_isPermanentToGraveyard
        gFin gDone evs gFin watcher ⟨0⟩ .perOccurrence .anyObject .unlimited none _ hmem
      have hmemEv : e ∈ evs := by
        have ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp he
        rw [← hget]
        exact Array.getElem_mem hlt
      have hallFalse : ∀ x ∈ evs, x.isPermanentToGraveyard = false := by
        intro x hx
        simp [evs, cr700_4NegEvents] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hallFalse e hmemEv] at hperm
      cases hperm
  exact ⟨hpermMap, hcrMap, hcrMap, hlogged, hlastAtk, hhistDisc, hhistExile,
    hcntDisc, hcntMill, hcntBounce, hcntExile, hevDisc, hevExile, hl4Disc, hl4Exile, htrig⟩

/-- Concrete witness for CR 700.4 edge cases with CR 713.8 (meld split) and CR 702.26b (phased out):
1. A melded creature dying (primary `meldSplitSecondary = false` + secondary `meldSplitSecondary = true`)
   counts as exactly `1` death in both `creatureDeaths` and `ValueExpr.countTurnEvents .died`
   (for both `.anyObject` and `.hasType .creature`), while BOTH graveyard cards satisfy
   `ObjectHistoryPred.putIntoGraveyardFromBattlefieldThisTurn` (CR 713.8);
2. A phased-out creature moving from `.battlefield → .graveyard` satisfies neither
   `isPermanentToGraveyard`, `isCreatureToGraveyard`, nor `putIntoGraveyardFromBattlefieldThisTurn`
   and produces `0` deaths in both `creatureDeaths` and `ValueExpr.countTurnEvents .died`
   (CR 702.26b). -/
theorem concrete_cr700_4_meld_and_phased_out_witness (ops : EvalExpr.CharacteristicOps) :
    let snapMeld := cr700_4MkSnap 0 cr700_4BearCard .battlefield (some ⟨0⟩)
    let after1 := cr700_4MkSnap 300 cr700_4BearCard (.graveyard ⟨0⟩) none
    let after2 := cr700_4MkSnap 301 cr700_4BearCard (.graveyard ⟨0⟩) none
    let eMeld1 : GameEvent := .rules 1 (.zone (.moved snapMeld after1 .battlefield (.graveyard ⟨0⟩)
      .destroy (some ⟨1⟩) #[] none false)) (.gameRule .spellCast) none
    let eMeld2 : GameEvent := .rules 1 (.zone (.moved snapMeld after2 .battlefield (.graveyard ⟨0⟩)
      .destroy (some ⟨1⟩) #[] none true)) (.gameRule .spellCast) none
    let snapPh : EventObject := { snapMeld with phasedOut := true }
    let ePh : GameEvent := .rules 1 (.zone (.moved snapPh after1 .battlefield (.graveyard ⟨0⟩)
      .destroy (some ⟨1⟩) #[] none false)) (.gameRule .spellCast) none
    let gMeld := { cr700_4TwoPlayerBase with events := #[eMeld1, eMeld2] }
    let gPh := { cr700_4TwoPlayerBase with events := #[ePh] }
    let env : EvalEnv := { controller := ⟨0⟩ }
    GameEvent.creatureDeaths #[eMeld1, eMeld2] 1 = 1 ∧
    eMeld2.isPermanentToGraveyard = false ∧
    eMeld2.isCreatureToGraveyard = false ∧
    EvalExpr.evalValueWith ops gMeld env (.countTurnEvents .died .any .anyObject) = 1 ∧
    EvalExpr.evalValueWith ops gMeld env (.countTurnEvents .died .any (.hasType .creature)) = 1 ∧
    EvalExpr.evalObjectPredWith ops gMeld env (.lki after1) (.history .putIntoGraveyardFromBattlefieldThisTurn) = true ∧
    EvalExpr.evalObjectPredWith ops gMeld env (.lki after2) (.history .putIntoGraveyardFromBattlefieldThisTurn) = true ∧
    ePh.isPermanentToGraveyard = false ∧
    ePh.isCreatureToGraveyard = false ∧
    GameEvent.creatureDeaths #[ePh] 1 = 0 ∧
    EvalExpr.evalValueWith ops gPh env (.countTurnEvents .died .any .anyObject) = 0 ∧
    EvalExpr.evalObjectPredWith ops gPh env (.lki after1) (.history .putIntoGraveyardFromBattlefieldThisTurn) = false := by
  intro snapMeld after1 after2 eMeld1 eMeld2 snapPh ePh gMeld gPh env
  have hcr : snapMeld.creature = true := cr700_4_bear_creature 0 .battlefield (some ⟨0⟩) false false
  have hplMem : ∃ pl ∈ gMeld.players, pl.id = ⟨0⟩ :=
    ⟨{ id := ⟨0⟩, name := "Alice" }, by simp [gMeld, cr700_4TwoPlayerBase], rfl⟩
  have htrMeld : gMeld.turnEventRange 1 = (0, 2) := by
    simp [gMeld, cr700_4TwoPlayerBase, Game.turnEventRange]
  have htrPh : gPh.turnEventRange 1 = (0, 1) := by
    simp [gPh, cr700_4TwoPlayerBase, Game.turnEventRange]
  have hcntMeldAny : EvalExpr.evalValueWith ops gMeld env (.countTurnEvents .died .any .anyObject) = 1 :=
    EvalExpr.evalValueWith_countTurnEvents_died_meld_pair_anyObject ops gMeld env
      snapMeld after1 after2 ⟨0⟩ .destroy (some ⟨1⟩) #[] none (.gameRule .spellCast) none rfl hplMem rfl htrMeld
  have hcntMeldCr : EvalExpr.evalValueWith ops gMeld env (.countTurnEvents .died .any (.hasType .creature)) = 1 := by
    rw [EvalExpr.evalValueWith_countTurnEvents_died_meld_pair_hasType ops gMeld env .creature
      snapMeld after1 after2 ⟨0⟩ .destroy (some ⟨1⟩) #[] none (.gameRule .spellCast) none rfl hplMem rfl htrMeld]
    have hty : snapMeld.types.contains .creature = true := by simp [snapMeld, cr700_4MkSnap, cr700_4BearCard]; rfl
    rw [hty]
    rfl
  have ⟨hhistM1, hhistM2⟩ :=
    EvalExpr.evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_meld_pair ops gMeld env
      (.lki after1) (.lki after2) ⟨300⟩ ⟨301⟩ snapMeld after1 after2 ⟨0⟩ .destroy (some ⟨1⟩)
      #[] none (.gameRule .spellCast) none rfl rfl rfl rfl rfl rfl htrMeld
  have hcntPh : EvalExpr.evalValueWith ops gPh env (.countTurnEvents .died .any .anyObject) = 0 :=
    EvalExpr.evalValueWith_countTurnEvents_died_singleton_phasedOut ops gPh env .any .anyObject
      snapPh after1 .battlefield (.graveyard ⟨0⟩) .destroy (some ⟨1⟩) #[] none false
      (.gameRule .spellCast) none rfl rfl htrPh
  have hhistPh : EvalExpr.evalObjectPredWith ops gPh env (.lki after1)
      (.history .putIntoGraveyardFromBattlefieldThisTurn) = false :=
    EvalExpr.evalObjectPredWith_putIntoGraveyardFromBattlefieldThisTurn_singleton_phasedOut ops gPh env
      (.lki after1) snapPh after1 .battlefield (.graveyard ⟨0⟩) .destroy (some ⟨1⟩) #[] none false
      (.gameRule .spellCast) none rfl rfl htrPh
  refine ⟨GameEvent.creatureDeaths_meld_pair 1 snapMeld after1 after2 ⟨0⟩ .destroy (some ⟨1⟩) #[] none
      (.gameRule .spellCast) none rfl hcr,
    GameEvent.isPermanentToGraveyard_false_of_meldSplitSecondary 1 snapMeld after2 .battlefield
      (.graveyard ⟨0⟩) .destroy (some ⟨1⟩) #[] none (.gameRule .spellCast) none,
    GameEvent.isCreatureToGraveyard_false_of_meldSplitSecondary 1 snapMeld after2 .battlefield
      (.graveyard ⟨0⟩) .destroy (some ⟨1⟩) #[] none (.gameRule .spellCast) none,
    hcntMeldAny, hcntMeldCr, hhistM1, hhistM2,
    GameEvent.isPermanentToGraveyard_false_of_phasedOut 1 snapPh after1 .battlefield
      (.graveyard ⟨0⟩) .destroy (some ⟨1⟩) #[] none false (.gameRule .spellCast) none rfl,
    GameEvent.isCreatureToGraveyard_false_of_phasedOut 1 snapPh after1 .battlefield
      (.graveyard ⟨0⟩) .destroy (some ⟨1⟩) #[] none false (.gameRule .spellCast) none rfl,
    ?_, hcntPh, hhistPh⟩
  rw [GameEvent.creatureDeaths_singleton_moved]
  rw [GameEvent.isCreatureToGraveyard_false_of_phasedOut 1 snapPh after1 .battlefield
    (.graveyard ⟨0⟩) .destroy (some ⟨1⟩) #[] none false (.gameRule .spellCast) none rfl]
  rfl

end Game

end Mtg.Engine
