import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Proofs.CardAstExprTransform

/-!
# Layer-2/3 `AstTransform` Identity Proofs (`Mtg.Engine.Proofs.CardAstTransform`)

Non-precompiled Tier-B kernel-checked default-identity laws for `AstTransform`
across Layer-2/3 ability, instruction, and effect ASTs.
-/

namespace Mtg.Engine

private theorem array_attach_map_id {α : Type} {xs : Array α} {f : { x // x ∈ xs } → α}
    (hf : ∀ x (hx : x ∈ xs), f ⟨x, hx⟩ = x) :
    xs.attach.map f = xs := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_map, Array.getElem_attach]
    exact hf xs[i] (Array.getElem_mem hi2)

private theorem array_map_id_of {α : Type} {xs : Array α} {f : α → α}
    (hf : ∀ x, f x = x) :
    xs.map f = xs := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_map]
    exact hf xs[i]

private theorem option_map_id_of {α : Type} {o : Option α} {f : α → α}
    (hf : ∀ x, f x = x) :
    o.map f = o := by
  cases o with
  | none => rfl
  | some x => simp [hf x]

/-! ### `AstTransform` Default Identity Laws -/

namespace AstTransform

theorem id_mapManaPoolPalette (pal : ManaPoolPalette) :
    ({} : AstTransform).mapManaPoolPalette pal = pal := by
  cases pal <;> simp [mapManaPoolPalette, ExprTransform.id_mapPlayerExpr, ExprTransform.id_mapObjectExpr]

theorem id_mapManaSpec (ms : ManaSpec) : ({} : AstTransform).mapManaSpec ms = ms := by
  cases ms with
  | sequence items =>
    simp only [mapManaSpec]
    congr 1
    exact array_map_id_of (fun (t, v) => by simp [ExprTransform.id_mapValueExpr])
  | oneOf pal amt => simp [mapManaSpec, id_mapManaPoolPalette, ExprTransform.id_mapValueExpr]
  | combination pal amt => simp [mapManaSpec, id_mapManaPoolPalette, ExprTransform.id_mapValueExpr]
  | colorAmong pal _ => simp [mapManaSpec, id_mapManaPoolPalette]
  | oneOfEachColor objs => simp [mapManaSpec, ExprTransform.id_mapObjectExpr]

theorem id_mapManaProductionSpec (m : ManaProductionSpec) :
    ({} : AstTransform).mapManaProductionSpec m = m := by
  cases m; simp [mapManaProductionSpec, id_mapManaSpec]

theorem id_mapCostCountSpec (c : CostCountSpec) :
    ({} : AstTransform).mapCostCountSpec c = c := by
  cases c <;> simp [mapCostCountSpec, ExprTransform.id_mapValueExpr]

theorem id_mapSelfOrFilter (s : SelfOrFilter) :
    ({} : AstTransform).mapSelfOrFilter s = s := by
  cases s <;> simp [mapSelfOrFilter, ExprTransform.id_mapObjectPred]

theorem id_mapDiscardCostTarget (d : DiscardCostTarget) :
    ({} : AstTransform).mapDiscardCostTarget d = d := by
  cases d <;> simp [mapDiscardCostTarget, ExprTransform.id_mapObjectPred]

theorem id_mapCounterCostTarget (c : CounterCostTarget) :
    ({} : AstTransform).mapCounterCostTarget c = c := by
  cases c <;> simp [mapCounterCostTarget, ExprTransform.id_mapObjectPred]

mutual

theorem id_mapCostItem (item : CostItem) : ({} : AstTransform).mapCostItem item = item := by
  match item with
  | .mana _ | .loyalty _ | .tapSelf | .untapSelf | .payAnyLife | .behold _ | .forage => unfold mapCostItem; rfl
  | .tapObjects cnt flt | .reveal cnt flt =>
    unfold mapCostItem; rw [id_mapCostCountSpec cnt, ExprTransform.id_mapObjectPred flt]
  | .payLife amt | .waterbend amt =>
    unfold mapCostItem; rw [ExprTransform.id_mapValueExpr amt]
  | .sacrifice cnt what | .removeCounters cnt _ what | .returnToHand cnt what =>
    unfold mapCostItem; rw [id_mapCostCountSpec cnt, id_mapSelfOrFilter what]
  | .discard cnt what =>
    unfold mapCostItem; rw [id_mapCostCountSpec cnt, id_mapDiscardCostTarget what]
  | .exile cnt zs what _ | .putOnLibrary cnt zs what _ =>
    unfold mapCostItem
    rw [id_mapCostCountSpec cnt, ExprTransform.id_mapZoneSetSpec zs, id_mapSelfOrFilter what]
  | .putCounters cnt _ tgt =>
    unfold mapCostItem; rw [ExprTransform.id_mapValueExpr cnt, id_mapCounterCostTarget tgt]
  | .unattach cnt pred host =>
    unfold mapCostItem
    rw [id_mapCostCountSpec cnt, ExprTransform.id_mapObjectPred pred, id_mapSelfOrFilter host]
  | .havePlayerDraw who cnt | .havePlayerGainLife who cnt =>
    unfold mapCostItem; rw [ExprTransform.id_mapPlayerExpr who, ExprTransform.id_mapValueExpr cnt]
  | .or choices =>
    unfold mapCostItem
    rw [array_attach_map_id]
    intro c hc
    have : sizeOf c < sizeOf (CostItem.or choices) := by
      have := Array.sizeOf_lt_of_mem hc; simp only [CostItem.or.sizeOf_spec]; omega
    exact id_mapCostSpec c
termination_by sizeOf item

theorem id_mapCostSpec (cs : CostSpec) : ({} : AstTransform).mapCostSpec cs = cs := by
  match cs with
  | ⟨items, bindVar?⟩ =>
    unfold mapCostSpec
    congr 1
    rw [array_attach_map_id]
    intro i hi
    have : sizeOf i < sizeOf (CostSpec.mk items bindVar?) := by
      have := Array.sizeOf_lt_of_mem hi; simp; omega
    exact id_mapCostItem i
termination_by sizeOf cs

end

theorem id_mapAdditionalCostSpec (ac : AdditionalCostSpec) :
    ({} : AstTransform).mapAdditionalCostSpec ac = ac := by
  cases ac; simp [mapAdditionalCostSpec, id_mapCostSpec]

theorem id_mapAlternativeCostSpec (ac : AlternativeCostSpec) :
    ({} : AstTransform).mapAlternativeCostSpec ac = ac := by
  cases ac
  simp [mapAlternativeCostSpec, id_mapCostSpec, option_map_id_of ExprTransform.id_mapCondition]

theorem id_mapQualityFilter (qf : QualityFilter) :
    ({} : AstTransform).mapQualityFilter qf = qf := by
  cases qf <;> simp [mapQualityFilter, ExprTransform.id_mapColorRef,
    ExprTransform.id_mapSubtypeRef, ExprTransform.id_mapObjectPred]

theorem id_mapProtectionQuality (pq : ProtectionQuality) :
    ({} : AstTransform).mapProtectionQuality pq = pq := by
  cases pq <;> simp [mapProtectionQuality, ExprTransform.id_mapColorRef,
    ExprTransform.id_mapSubtypeRef, ExprTransform.id_mapObjectPred]

theorem id_mapKeywordAbility (kw : KeywordAbility) :
    ({} : AstTransform).mapKeywordAbility kw = kw := by
  cases kw <;> simp [mapKeywordAbility, option_map_id_of id_mapQualityFilter,
    id_mapCostSpec, id_mapProtectionQuality, ExprTransform.id_mapObjectPred,
    ExprTransform.id_mapObjectFilter, option_map_id_of ExprTransform.id_mapObjectPred]

theorem id_mapGroupTargetConstraint (gc : GroupTargetConstraint) :
    ({} : AstTransform).mapGroupTargetConstraint gc = gc := by
  cases gc <;> simp [mapGroupTargetConstraint, ExprTransform.id_mapValueExpr]

theorem id_mapRecipientPred (rp : RecipientPred) :
    ({} : AstTransform).mapRecipientPred rp = rp := by
  cases rp <;> simp [mapRecipientPred, ExprTransform.id_mapObjectRef,
    ExprTransform.id_mapObjectPred, ExprTransform.id_mapPlayerFilter]

theorem id_mapTargetDomain (td : TargetDomain) :
    ({} : AstTransform).mapTargetDomain td = td := by
  match td with
  | .object zs pred =>
    unfold mapTargetDomain; rw [ExprTransform.id_mapZoneSetSpec zs, ExprTransform.id_mapObjectPred pred]
  | .player pf => unfold mapTargetDomain; rw [ExprTransform.id_mapPlayerFilter pf]
  | .anyTarget rp => unfold mapTargetDomain; rw [id_mapRecipientPred rp]
  | .stackAbility ctrl src _ =>
    unfold mapTargetDomain; rw [ExprTransform.id_mapPlayerFilter ctrl, ExprTransform.id_mapObjectPred src]
  | .anyOf ds =>
    unfold mapTargetDomain
    rw [array_attach_map_id]
    intro d hd
    have : sizeOf d < sizeOf (TargetDomain.anyOf ds) := by
      have := Array.sizeOf_lt_of_mem hd; simp only [TargetDomain.anyOf.sizeOf_spec]; omega
    exact id_mapTargetDomain d
termination_by sizeOf td

theorem id_mapTargetSlot (sl : TargetSlot) :
    ({} : AstTransform).mapTargetSlot sl = sl := by
  cases sl
  simp [mapTargetSlot, id_mapTargetDomain,
    option_map_id_of (f := fun (p : DivisionKind × ValueExpr) => (p.1, ({} : ExprTransform).mapValueExpr p.2))
      (fun ⟨_, _⟩ => by simp [ExprTransform.id_mapValueExpr]),
    option_map_id_of id_mapGroupTargetConstraint,
    option_map_id_of ExprTransform.id_mapPlayerFilter,
    option_map_id_of (f := fun (p : Condition × TargetDomain) =>
      (({} : ExprTransform).mapCondition p.1, p.2))
      (fun ⟨_, _⟩ => by simp [ExprTransform.id_mapCondition]),
    option_map_id_of ExprTransform.id_mapCondition,
    option_map_id_of ExprTransform.id_mapValueExpr]

theorem id_mapCrossSlotRelation (r : CrossSlotRelation) :
    ({} : AstTransform).mapCrossSlotRelation r = r := by
  cases r <;> simp [mapCrossSlotRelation, id_mapGroupTargetConstraint]

theorem id_mapCrossSlotConstraint (c : CrossSlotConstraint) :
    ({} : AstTransform).mapCrossSlotConstraint c = c := by
  cases c; simp [mapCrossSlotConstraint, id_mapCrossSlotRelation]

theorem id_mapTargetSpec (ts : TargetSpec) :
    ({} : AstTransform).mapTargetSpec ts = ts := by
  cases ts
  simp [mapTargetSpec, array_map_id_of id_mapTargetSlot, array_map_id_of id_mapCrossSlotConstraint]

theorem id_mapTurnOwnerSpec (t : TurnOwnerSpec) :
    ({} : AstTransform).mapTurnOwnerSpec t = t := by
  cases t <;> simp [mapTurnOwnerSpec, ExprTransform.id_mapPlayerFilter, ExprTransform.id_mapObjectExpr]

theorem id_mapZoneEndpointSpec (z : ZoneEndpointSpec) :
    ({} : AstTransform).mapZoneEndpointSpec z = z := by
  cases z <;> simp [mapZoneEndpointSpec, ExprTransform.id_mapZoneSetSpec]

theorem id_mapAttackTargetFilter (a : AttackTargetFilter) :
    ({} : AstTransform).mapAttackTargetFilter a = a := by
  cases a <;> simp [mapAttackTargetFilter, ExprTransform.id_mapPlayerFilter]

theorem id_mapTargetSubjectFilter (t : TargetSubjectFilter) :
    ({} : AstTransform).mapTargetSubjectFilter t = t := by
  cases t <;> simp [mapTargetSubjectFilter, ExprTransform.id_mapObjectPred]

theorem id_mapTriggerPattern (tp : TriggerPattern) :
    ({} : AstTransform).mapTriggerPattern tp = tp := by
  match tp with
  | .whenCond inner c =>
    unfold mapTriggerPattern; rw [id_mapTriggerPattern inner, ExprTransform.id_mapCondition c]
  | .or a b =>
    unfold mapTriggerPattern; rw [id_mapTriggerPattern a, id_mapTriggerPattern b]
  | .zoneChange .. | .createTokens .. | .sacrifice .. | .drawCard .. | .discard ..
  | .becomesTapped .. | .becomesUntapped .. | .phasesOut .. | .becomesUnattached ..
  | .controlLost .. | .putCounters .. | .lastCounterRemoved .. | .championed ..
  | .attacks .. | .attackersUnblocked .. | .blocks .. | .becomesBlocked .. | .connives ..
  | .exerts .. | .damageDealt .. | .gainLife .. | .loseLife .. | .castSpell ..
  | .copySpell .. | .playLand ..
  | .activateAbility .. | .becomesTarget .. | .spellCountered .. | .playerAction ..
  | .stepBegins .. | .stackObjectResolves .. | .abilityTriggers .. | .stateCondition .. =>
    simp [mapTriggerPattern, ExprTransform.id_mapObjectPred, id_mapZoneEndpointSpec,
      ExprTransform.id_mapPlayerFilter, id_mapAttackTargetFilter, ExprTransform.id_mapRecipientFilter,
      id_mapTargetSubjectFilter, id_mapTurnOwnerSpec, ExprTransform.id_mapCondition,
      option_map_id_of ExprTransform.id_mapPlayerFilter,
      option_map_id_of ExprTransform.id_mapRecipientFilter]
termination_by sizeOf tp

theorem id_mapActivationMechanicTag (t : ActivationMechanicTag) :
    ({} : AstTransform).mapActivationMechanicTag t = t := by
  cases t <;> simp [mapActivationMechanicTag, option_map_id_of ExprTransform.id_mapObjectPred]

theorem id_mapActivationCostReduction (r : ActivationCostReduction) :
    ({} : AstTransform).mapActivationCostReduction r = r := by
  cases r
  simp [mapActivationCostReduction, ExprTransform.id_mapValueExpr,
    option_map_id_of ExprTransform.id_mapCondition]

theorem id_mapCdaSpec (c : CdaSpec) : ({} : AstTransform).mapCdaSpec c = c := by
  cases c <;> simp [mapCdaSpec, option_map_id_of ExprTransform.id_mapValueExpr]

theorem id_mapStaticSubject (s : StaticSubject) : ({} : AstTransform).mapStaticSubject s = s := by
  cases s <;> simp [mapStaticSubject, ExprTransform.id_mapObjectFilter]

theorem id_mapStaticPlayerRule (r : StaticPlayerRule) :
    ({} : AstTransform).mapStaticPlayerRule r = r := by
  cases r <;> simp [mapStaticPlayerRule, ExprTransform.id_mapPlayerFilter,
    option_map_id_of id_mapQualityFilter, id_mapProtectionQuality,
    ExprTransform.id_mapObjectPred, ExprTransform.id_mapObjectFilter,
    id_mapActivationMechanicTag]

theorem id_mapRulebreakerSpec (r : RulebreakerSpec) :
    ({} : AstTransform).mapRulebreakerSpec r = r := by
  cases r <;> simp [mapRulebreakerSpec, ExprTransform.id_mapObjectPred]

theorem id_mapStaticPlayRule (r : StaticPlayRule) :
    ({} : AstTransform).mapStaticPlayRule r = r := by
  cases r <;> simp [mapStaticPlayRule, ExprTransform.id_mapPlayerFilter,
    ExprTransform.id_mapObjectPred, option_map_id_of ExprTransform.id_mapPlayerFilter,
    option_map_id_of ExprTransform.id_mapObjectPred, id_mapKeywordAbility, id_mapCostSpec,
    option_map_id_of id_mapCostSpec, ExprTransform.id_mapCondition, id_mapRulebreakerSpec]

theorem id_mapStaticCombatRule (r : StaticCombatRule) :
    ({} : AstTransform).mapStaticCombatRule r = r := by
  cases r <;> simp [mapStaticCombatRule, id_mapStaticSubject, ExprTransform.id_mapCondition,
    ExprTransform.id_mapObjectPred, ExprTransform.id_mapPlayerFilter, id_mapCostSpec,
    option_map_id_of ExprTransform.id_mapObjectPred, option_map_id_of ExprTransform.id_mapCondition,
    option_map_id_of ExprTransform.id_mapPlayerExpr,
    ExprTransform.id_mapObjectFilter]

theorem id_mapStaticTriggerRule (r : StaticTriggerRule) :
    ({} : AstTransform).mapStaticTriggerRule r = r := by
  cases r <;> simp [mapStaticTriggerRule, ExprTransform.id_mapObjectFilter,
    option_map_id_of ExprTransform.id_mapEventPattern]

theorem id_mapStaticGameRule (r : StaticGameRule) :
    ({} : AstTransform).mapStaticGameRule r = r := by
  cases r <;> simp [mapStaticGameRule, id_mapStaticSubject,
    option_map_id_of ExprTransform.id_mapCondition, ExprTransform.id_mapObjectFilter,
    ExprTransform.id_mapObjectPred, option_map_id_of ExprTransform.id_mapObjectPred,
    ExprTransform.id_mapPlayerFilter]

theorem id_mapCostTargetSpec (c : CostTargetSpec) :
    ({} : AstTransform).mapCostTargetSpec c = c := by
  cases c <;> simp [mapCostTargetSpec, ExprTransform.id_mapPlayerFilter,
    ExprTransform.id_mapObjectPred, option_map_id_of id_mapActivationMechanicTag,
    ExprTransform.id_mapObjectFilter, option_map_id_of ExprTransform.id_mapObjectPred]

theorem id_mapCostModification (m : CostModification) :
    ({} : AstTransform).mapCostModification m = m := by
  cases m <;> simp [mapCostModification, ExprTransform.id_mapValueExpr, id_mapCostSpec]

theorem id_mapRuleModification (rm : RuleModification) :
    ({} : AstTransform).mapRuleModification rm = rm := by
  match rm with
  | .player r => unfold mapRuleModification; rw [id_mapStaticPlayerRule r]
  | .play r => unfold mapRuleModification; rw [id_mapStaticPlayRule r]
  | .combat r => unfold mapRuleModification; rw [id_mapStaticCombatRule r]
  | .trigger r => unfold mapRuleModification; rw [id_mapStaticTriggerRule r]
  | .game r => unfold mapRuleModification; rw [id_mapStaticGameRule r]
  | .costMod tgt mod _ =>
    unfold mapRuleModification; rw [id_mapCostTargetSpec tgt, id_mapCostModification mod]
  | .all rs =>
    unfold mapRuleModification
    rw [array_attach_map_id]
    intro r hr
    have : sizeOf r < sizeOf (RuleModification.all rs) := by
      have := Array.sizeOf_lt_of_mem hr; simp only [RuleModification.all.sizeOf_spec]; omega
    exact id_mapRuleModification r
termination_by sizeOf rm

theorem id_mapDestOwnerSpec (d : DestOwnerSpec) :
    ({} : AstTransform).mapDestOwnerSpec d = d := by
  cases d <;> simp [mapDestOwnerSpec, ExprTransform.id_mapPlayerExpr]

theorem id_mapDestZoneSpec (d : DestZoneSpec) :
    ({} : AstTransform).mapDestZoneSpec d = d := by
  cases d <;> simp [mapDestZoneSpec, id_mapDestOwnerSpec, ExprTransform.id_mapLibraryPosSpec]

theorem id_mapGrantPlayPermSpec (g : GrantPlayPermSpec) :
    ({} : AstTransform).mapGrantPlayPermSpec g = g := by
  cases g
  simp [mapGrantPlayPermSpec, ExprTransform.id_mapDurationExpr,
    option_map_id_of ExprTransform.id_mapValueExpr,
    option_map_id_of ExprTransform.id_mapCondition,
    option_map_id_of ExprTransform.id_mapObjectPred,
    option_map_id_of ExprTransform.id_mapPlayerExpr]

theorem id_mapDelayedReturnSpec (d : DelayedReturnSpec) :
    ({} : AstTransform).mapDelayedReturnSpec d = d := by
  cases d <;> simp [mapDelayedReturnSpec, id_mapDestOwnerSpec, ExprTransform.id_mapObjectPred,
    option_map_id_of ExprTransform.id_mapObjectPred]

theorem id_mapExprCountRange (c : ExprCountRange) :
    ({} : AstTransform).mapExprCountRange c = c := by
  cases c <;> simp [mapExprCountRange, ExprTransform.id_mapValueExpr]

theorem id_mapMoveChoiceSpec (c : MoveChoiceSpec) :
    ({} : AstTransform).mapMoveChoiceSpec c = c := by
  cases c
  simp [mapMoveChoiceSpec, id_mapDestOwnerSpec, id_mapExprCountRange,
    option_map_id_of ExprTransform.id_mapObjectPred,
    option_map_id_of id_mapGroupTargetConstraint]

theorem id_mapMoveMods (m : MoveMods) :
    ({} : AstTransform).mapMoveMods m = m := by
  cases m
  simp [mapMoveMods,
    option_map_id_of ExprTransform.id_mapObjectExpr,
    array_map_id_of (f := fun (p : CounterKind × ValueExpr) => (p.1, ({} : ExprTransform).mapValueExpr p.2))
      (fun ⟨_, _⟩ => by simp [ExprTransform.id_mapValueExpr]),
    array_map_id_of (f := fun (p : ObjectPred × CounterKind × ValueExpr) =>
      (({} : ExprTransform).mapObjectPred p.1, p.2.1, ({} : ExprTransform).mapValueExpr p.2.2))
      (fun ⟨_, _, _⟩ => by simp [ExprTransform.id_mapObjectPred, ExprTransform.id_mapValueExpr]),
    option_map_id_of id_mapDelayedReturnSpec,
    option_map_id_of id_mapGrantPlayPermSpec,
    option_map_id_of id_mapMoveChoiceSpec,
    array_map_id_of id_mapKeywordAbility]

theorem id_mapDelayedTokenAction (d : DelayedTokenAction) :
    ({} : AstTransform).mapDelayedTokenAction d = d := by
  cases d <;> simp [mapDelayedTokenAction, ExprTransform.id_mapCondition]

theorem id_mapEnterMods (m : EnterMods) :
    ({} : AstTransform).mapEnterMods m = m := by
  cases m
  simp [mapEnterMods,
    option_map_id_of ExprTransform.id_mapPlayerExpr,
    option_map_id_of ExprTransform.id_mapObjectExpr,
    array_map_id_of (f := fun (p : CounterKind × ValueExpr) => (p.1, ({} : ExprTransform).mapValueExpr p.2))
      (fun ⟨_, _⟩ => by simp [ExprTransform.id_mapValueExpr]),
    array_map_id_of id_mapKeywordAbility,
    option_map_id_of id_mapDelayedTokenAction]

theorem id_mapRecipientExpr (r : RecipientExpr) :
    ({} : AstTransform).mapRecipientExpr r = r := by
  cases r <;> simp [mapRecipientExpr, ExprTransform.id_mapObjectExpr, ExprTransform.id_mapPlayerExpr]

theorem id_mapDamageOp (op : DamageOp) : ({} : AstTransform).mapDamageOp op = op := by
  cases op <;> simp [mapDamageOp, ExprTransform.id_mapObjectExpr, id_mapRecipientExpr,
    ExprTransform.id_mapValueExpr]

theorem id_mapLifeOp (op : LifeOp) : ({} : AstTransform).mapLifeOp op = op := by
  cases op <;> simp [mapLifeOp, ExprTransform.id_mapPlayerExpr, ExprTransform.id_mapValueExpr]

theorem id_mapCounterModifyMode (m : CounterModifyMode) :
    ({} : AstTransform).mapCounterModifyMode m = m := by
  cases m <;> simp [mapCounterModifyMode, ExprTransform.id_mapValueExpr,
    id_mapExprCountRange, ExprTransform.id_mapObjectExpr]

theorem id_mapPermanentOp (op : PermanentOp) : ({} : AstTransform).mapPermanentOp op = op := by
  cases op <;> simp [mapPermanentOp, ExprTransform.id_mapObjectExpr,
    option_map_id_of id_mapMoveChoiceSpec, id_mapCounterModifyMode,
    ExprTransform.id_mapPlayerExpr, option_map_id_of ExprTransform.id_mapPlayerExpr,
    ExprTransform.id_mapObjectFilter, ExprTransform.id_mapDurationExpr,
    ExprTransform.id_mapValueExpr]

theorem id_mapInspectSource (s : InspectSource) :
    ({} : AstTransform).mapInspectSource s = s := by
  cases s <;> simp [mapInspectSource, ExprTransform.id_mapPlayerExpr,
    ExprTransform.id_mapValueExpr, ExprTransform.id_mapObjectPred]

theorem id_mapInspectAction (a : InspectAction) :
    ({} : AstTransform).mapInspectAction a = a := by
  cases a with
  | takeMatching flt cnt dest mods rev rand sec? split? =>
    cases sec? <;> cases split? <;>
      simp [mapInspectAction, ExprTransform.id_mapObjectPred, id_mapExprCountRange,
        id_mapDestZoneSpec, id_mapMoveMods]
  | _ =>
    simp [mapInspectAction, ExprTransform.id_mapObjectPred,
      id_mapDestZoneSpec, id_mapMoveMods, ExprTransform.id_mapPlayerExpr]

theorem id_mapInspectLibrarySpec (s : InspectLibrarySpec) :
    ({} : AstTransform).mapInspectLibrarySpec s = s := by
  cases s
  simp [mapInspectLibrarySpec, id_mapInspectSource, id_mapInspectAction, ExprTransform.id_mapPlayerExpr]

theorem id_mapSearchLibrarySpec (s : SearchLibrarySpec) :
    ({} : AstTransform).mapSearchLibrarySpec s = s := by
  cases s with
  | mk _ _ _ _ _ _ _ _ secondDest? altDest? _ _ _ =>
    cases secondDest? <;> cases altDest? <;>
      simp [mapSearchLibrarySpec, ExprTransform.id_mapPlayerExpr, ExprTransform.id_mapZoneSetSpec,
        ExprTransform.id_mapObjectPred, id_mapExprCountRange,
        option_map_id_of id_mapGroupTargetConstraint, id_mapDestZoneSpec, id_mapMoveMods,
        option_map_id_of ExprTransform.id_mapCondition]

theorem id_mapResolutionChoiceKind (k : ResolutionChoiceKind) :
    ({} : AstTransform).mapResolutionChoiceKind k = k := by
  cases k <;> simp [mapResolutionChoiceKind, array_map_id_of id_mapKeywordAbility,
    option_map_id_of ExprTransform.id_mapObjectExpr]

theorem id_mapPlayerOp (op : PlayerOp) : ({} : AstTransform).mapPlayerOp op = op := by
  cases op <;> simp [mapPlayerOp, ExprTransform.id_mapPlayerExpr, ExprTransform.id_mapValueExpr,
    id_mapInspectLibrarySpec, id_mapSearchLibrarySpec, ExprTransform.id_mapObjectExpr,
    option_map_id_of id_mapExprCountRange, id_mapManaProductionSpec,
    option_map_id_of ExprTransform.id_mapObjectExpr, option_map_id_of ExprTransform.id_mapCondition,
    id_mapResolutionChoiceKind, ExprTransform.id_mapPlayerFilter]

theorem id_mapTurnOp (op : TurnOp) : ({} : AstTransform).mapTurnOp op = op := by
  cases op <;> simp [mapTurnOp, ExprTransform.id_mapPlayerExpr, ExprTransform.id_mapValueExpr,
    option_map_id_of id_mapRuleModification]

theorem id_mapStackOp (op : StackOp) : ({} : AstTransform).mapStackOp op = op := by
  cases op <;> simp [mapStackOp, ExprTransform.id_mapObjectExpr, ExprTransform.id_mapValueExpr,
    id_mapGrantPlayPermSpec, option_map_id_of ExprTransform.id_mapObjectPred,
    option_map_id_of ExprTransform.id_mapPlayerExpr, option_map_id_of id_mapEnterMods]

theorem id_mapForEachSpec (fe : ForEachSpec) : ({} : AstTransform).mapForEachSpec fe = fe := by
  cases fe <;> simp [mapForEachSpec, ExprTransform.id_mapPlayerFilter,
    ExprTransform.id_mapPlayerExpr, ExprTransform.id_mapObjectExpr, ExprTransform.id_mapValueExpr,
    id_mapExprCountRange]

mutual

theorem id_mapGrantedAbility (ga : GrantedAbility) :
    ({} : AstTransform).mapGrantedAbility ga = ga := by
  match ga with
  | .keyword kw => unfold mapGrantedAbility; rw [id_mapKeywordAbility kw]
  | .activated ab => unfold mapGrantedAbility; rw [id_mapActivatedAbility ab]
  | .triggered ab => unfold mapGrantedAbility; rw [id_mapTriggeredAbility ab]
  | .static sa => unfold mapGrantedAbility; rw [id_mapStaticAbility sa]
termination_by sizeOf ga

theorem id_mapCustomTokenSpec (cs : CustomTokenSpec) :
    ({} : AstTransform).mapCustomTokenSpec cs = cs := by
  match cs with
  | ⟨name?, supertypes, types, subtypes, colors, power?, toughness?, loyalty?, keywords, abilities⟩ =>
    unfold mapCustomTokenSpec
    rw [option_map_id_of ExprTransform.id_mapValueExpr,
        option_map_id_of ExprTransform.id_mapValueExpr,
        array_map_id_of id_mapKeywordAbility,
        array_attach_map_id]
    intro ga hga
    have : sizeOf ga < sizeOf (CustomTokenSpec.mk name? supertypes types subtypes colors power? toughness? loyalty? keywords abilities) := by
      have := Array.sizeOf_lt_of_mem hga; simp; omega
    exact id_mapGrantedAbility ga
termination_by sizeOf cs

theorem id_mapCopyModification (cm : CopyModification) :
    ({} : AstTransform).mapCopyModification cm = cm := by
  match cm with
  | .setName _ | .setBasePT _ _ | .setHalfOriginalPT _ | .addSupertypes _ | .addTypes _
  | .addSubtypes _ | .replaceCreatureSubtypes _ | .addColors _ | .removeSupertype _
  | .keepSelfAbility => unfold mapCopyModification; rfl
  | .addKeywords ks =>
    unfold mapCopyModification; rw [array_map_id_of id_mapKeywordAbility]
  | .addKeywordIfMissing _ kw =>
    unfold mapCopyModification; rw [id_mapKeywordAbility kw]
  | .addAbilities abs =>
    unfold mapCopyModification
    rw [array_attach_map_id]
    intro ga hga
    have : sizeOf ga < sizeOf (CopyModification.addAbilities abs) := by
      have := Array.sizeOf_lt_of_mem hga; simp only [CopyModification.addAbilities.sizeOf_spec]; omega
    exact id_mapGrantedAbility ga
termination_by sizeOf cm

theorem id_mapTokenSpec (ts : TokenSpec) : ({} : AstTransform).mapTokenSpec ts = ts := by
  match ts with
  | .predefined _ | .namedCard _ => unfold mapTokenSpec; rfl
  | .custom cs => unfold mapTokenSpec; rw [id_mapCustomTokenSpec cs]
  | .copyOf ref mods =>
    unfold mapTokenSpec
    rw [ExprTransform.id_mapObjectExpr ref, array_attach_map_id]
    intro m hm
    have : sizeOf m < sizeOf (TokenSpec.copyOf ref mods) := by
      have := Array.sizeOf_lt_of_mem hm; simp only [TokenSpec.copyOf.sizeOf_spec]; omega
    exact id_mapCopyModification m
termination_by sizeOf ts

theorem id_mapStaticReplacementSpec (sr : StaticReplacementSpec) :
    ({} : AstTransform).mapStaticReplacementSpec sr = sr := by
  match sr with
  | .asEntersMayCopy flt dur mods cc ecIf =>
    unfold mapStaticReplacementSpec
    rw [ExprTransform.id_mapObjectFilter flt, ExprTransform.id_mapDurationExpr dur,
        array_map_id_of (f := fun (p : ObjectPred × CounterKind × ValueExpr) =>
          (({} : ExprTransform).mapObjectPred p.1, p.2.1, ({} : ExprTransform).mapValueExpr p.2.2))
          (fun ⟨_, _, _⟩ => by simp [ExprTransform.id_mapObjectPred, ExprTransform.id_mapValueExpr]),
        array_attach_map_id]
    intro m hm
    have : sizeOf m < sizeOf (StaticReplacementSpec.asEntersMayCopy flt dur mods cc ecIf) := by
      have := Array.sizeOf_lt_of_mem hm; simp only [StaticReplacementSpec.asEntersMayCopy.sizeOf_spec]; omega
    exact id_mapCopyModification m
  | .exileInsteadOfDying sc tok? =>
    unfold mapStaticReplacementSpec
    rw [ExprTransform.id_mapObjectFilter sc]
    match tok? with
    | none => rfl
    | some tok => dsimp only [id]; rw [id_mapTokenSpec tok]
  | .extraTokenWith w tp tok n =>
    unfold mapStaticReplacementSpec
    rw [ExprTransform.id_mapPlayerFilter w, ExprTransform.id_mapObjectPred tp, id_mapTokenSpec tok]
  | .replaceTokens w tp tok opt =>
    unfold mapStaticReplacementSpec
    rw [ExprTransform.id_mapPlayerFilter w, ExprTransform.id_mapObjectPred tp, id_mapTokenSpec tok]
  | .all specs =>
    unfold mapStaticReplacementSpec
    rw [array_attach_map_id]
    intro s hs
    have : sizeOf s < sizeOf (StaticReplacementSpec.all specs) := by
      have := Array.sizeOf_lt_of_mem hs; simp only [StaticReplacementSpec.all.sizeOf_spec]; omega
    exact id_mapStaticReplacementSpec s
  | .entersTapped .. | .entersTappedUnlessPay .. | .entersUntapped ..
  | .entersTappedAndAttacking .. | .entersWithCounters .. | .entersWithDesignation ..
  | .asEntersChoose .. | .saveFromDestroyRemoveCounters .. | .multiplyTokens ..
  | .extraDraw .. | .extraDrawOnConnive .. | .modifyCountersPut .. | .preventDamage ..
  | .preventDamageToPlayer .. | .redirectDamage .. | .modifyDamage .. | .healOtherDamageWhenDealt ..
  | .unspentManaBecomesColorless .. | .exileOnLeaveStack
  | .entersTappedAndAttackingSameDefender | .modifyLifeGain .. | .modifyLifeLoss ..
  | .replaceDrawWithRevealUntil .. | .modifyMill ..
  | .redirectDraw .. | .shuffleIntoLibraryInsteadOfGraveyard ..
  | .exileInsteadOfGraveyard .. | .discardToLibraryTop .. | .winOnEmptyLibraryDraw ..
  | .exileFoundWhileSearching .. =>
    simp [mapStaticReplacementSpec, id_mapStaticSubject,
      option_map_id_of ExprTransform.id_mapCondition, id_mapCostSpec,
      ExprTransform.id_mapObjectFilter, ExprTransform.id_mapValueExpr,
      ExprTransform.id_mapPlayerFilter, option_map_id_of ExprTransform.id_mapPlayerFilter,
      option_map_id_of ExprTransform.id_mapValueExpr, option_map_id_of ExprTransform.id_mapObjectPred,
      ExprTransform.id_mapRecipientFilter, ExprTransform.id_mapObjectExpr]
termination_by sizeOf sr

theorem id_mapEmblemSpec (e : EmblemSpec) : ({} : AstTransform).mapEmblemSpec e = e := by
  match e with
  | ⟨sas, tas, aas⟩ =>
    unfold mapEmblemSpec
    have h1 : sas.attach.map (fun ⟨sa, _⟩ => ({} : AstTransform).mapStaticAbility sa) = sas :=
      array_attach_map_id (fun sa hsa =>
        have : sizeOf sa < sizeOf (EmblemSpec.mk sas tas aas) := by
          have := Array.sizeOf_lt_of_mem hsa; simp; omega
        id_mapStaticAbility sa)
    have h2 : tas.attach.map (fun ⟨ta, _⟩ => ({} : AstTransform).mapTriggeredAbility ta) = tas :=
      array_attach_map_id (fun ta hta =>
        have : sizeOf ta < sizeOf (EmblemSpec.mk sas tas aas) := by
          have := Array.sizeOf_lt_of_mem hta; simp; omega
        id_mapTriggeredAbility ta)
    have h3 : aas.attach.map (fun ⟨aa, _⟩ => ({} : AstTransform).mapActivatedAbility aa) = aas :=
      array_attach_map_id (fun aa haa =>
        have : sizeOf aa < sizeOf (EmblemSpec.mk sas tas aas) := by
          have := Array.sizeOf_lt_of_mem haa; simp; omega
        id_mapActivatedAbility aa)
    rw [h1, h2, h3]
termination_by sizeOf e

theorem id_mapCreateOp (op : CreateOp) : ({} : AstTransform).mapCreateOp op = op := by
  match op with
  | .tokens who cnt spec mods =>
    unfold mapCreateOp
    rw [ExprTransform.id_mapPlayerExpr who, ExprTransform.id_mapValueExpr cnt,
        id_mapTokenSpec spec, id_mapEnterMods mods]
  | .emblem who emb =>
    unfold mapCreateOp; rw [ExprTransform.id_mapPlayerExpr who, id_mapEmblemSpec emb]
  | .conjure who cnt _ dest mods _ =>
    unfold mapCreateOp
    rw [ExprTransform.id_mapPlayerExpr who, ExprTransform.id_mapValueExpr cnt,
        id_mapDestZoneSpec dest, id_mapEnterMods mods]
  | .populate who =>
    unfold mapCreateOp; rw [ExprTransform.id_mapPlayerExpr who]
termination_by sizeOf op

theorem id_mapDelayedTriggerSpec (d : DelayedTriggerSpec) :
    ({} : AstTransform).mapDelayedTriggerSpec d = d := by
  match d with
  | ⟨pattern, grouping, duration, oneShot, interveningIf?, effect⟩ =>
    unfold mapDelayedTriggerSpec
    dsimp only [id]
    rw [id_mapTriggerPattern pattern, ExprTransform.id_mapDurationExpr duration,
        option_map_id_of ExprTransform.id_mapCondition, id_mapEffect effect]
termination_by sizeOf d

theorem id_mapModalSpec (m : ModalSpec) : ({} : AstTransform).mapModalSpec m = m := by
  match m with
  | ⟨minModes, maxModes, altCountIf?, allowRepeat, chooseAtResolution, unusedThisTurn, unusedEver, chooser?, randomUnless?, modes, modeCosts⟩ =>
    unfold mapModalSpec
    rw [ExprTransform.id_mapValueExpr minModes, ExprTransform.id_mapValueExpr maxModes,
        option_map_id_of (fun (c, lo, hi) => by simp [ExprTransform.id_mapCondition, ExprTransform.id_mapValueExpr]),
        option_map_id_of ExprTransform.id_mapPlayerExpr,
        option_map_id_of ExprTransform.id_mapCondition,
        array_attach_map_id, array_map_id_of id_mapCostSpec]
    intro eff heff
    have : sizeOf eff < sizeOf (ModalSpec.mk minModes maxModes altCountIf? allowRepeat chooseAtResolution unusedThisTurn unusedEver chooser? randomUnless? modes modeCosts) := by
      have := Array.sizeOf_lt_of_mem heff; simp; omega
    exact id_mapEffect eff
termination_by sizeOf m

theorem id_mapInstallEffectOp (op : InstallEffectOp) :
    ({} : AstTransform).mapInstallEffectOp op = op := by
  match op with
  | .applyContinuous dur aff mod =>
    unfold mapInstallEffectOp
    rw [ExprTransform.id_mapDurationExpr dur, ExprTransform.id_mapObjectExpr aff,
        id_mapContinuousModification mod]
  | .applyRule dur r =>
    unfold mapInstallEffectOp
    rw [ExprTransform.id_mapDurationExpr dur, id_mapRuleModification r]
  | .applyReplacement dur spec =>
    unfold mapInstallEffectOp
    rw [ExprTransform.id_mapDurationExpr dur, id_mapStaticReplacementSpec spec]
  | .createDelayedTrigger spec =>
    unfold mapInstallEffectOp; rw [id_mapDelayedTriggerSpec spec]
termination_by sizeOf op

theorem id_mapInstruction (instr : Instruction) :
    ({} : AstTransform).mapInstruction instr = instr := by
  match instr with
  | .moveZone objs dest _ mods =>
    unfold mapInstruction; dsimp only [id]
    rw [ExprTransform.id_mapObjectExpr objs, id_mapDestZoneSpec dest, id_mapMoveMods mods]
  | .create op => unfold mapInstruction; dsimp only [id]; rw [id_mapCreateOp op]
  | .permanent op => unfold mapInstruction; dsimp only [id]; rw [id_mapPermanentOp op]
  | .damage op => unfold mapInstruction; dsimp only [id]; rw [id_mapDamageOp op]
  | .life op => unfold mapInstruction; dsimp only [id]; rw [id_mapLifeOp op]
  | .player op => unfold mapInstruction; dsimp only [id]; rw [id_mapPlayerOp op]
  | .turn op => unfold mapInstruction; dsimp only [id]; rw [id_mapTurnOp op]
  | .stack op => unfold mapInstruction; dsimp only [id]; rw [id_mapStackOp op]
  | .installEffect op => unfold mapInstruction; dsimp only [id]; rw [id_mapInstallEffectOp op]
  | .queueReflexiveTrigger ab => unfold mapInstruction; dsimp only [id]; rw [id_mapTriggeredAbility ab]
  | .noop => unfold mapInstruction; rfl
  | .seq steps =>
    unfold mapInstruction; dsimp only [id]
    rw [array_attach_map_id]
    intro s hs
    have : sizeOf s < sizeOf (Instruction.seq steps) := by
      have := Array.sizeOf_lt_of_mem hs; simp only [Instruction.seq.sizeOf_spec]; omega
    exact id_mapInstruction s
  | .bind _ step cont =>
    unfold mapInstruction; dsimp only [id]; rw [id_mapInstruction step, id_mapInstruction cont]
  | .ifCond cond t e =>
    unfold mapInstruction; dsimp only [id]
    rw [ExprTransform.id_mapCondition cond, id_mapInstruction t, id_mapInstruction e]
  | .optional who cost? y n _ =>
    unfold mapInstruction; dsimp only [id]
    rw [ExprTransform.id_mapPlayerExpr who, option_map_id_of id_mapCostSpec,
        id_mapInstruction y, id_mapInstruction n]
  | .unlessPays payer cost u =>
    unfold mapInstruction; dsimp only [id]
    rw [ExprTransform.id_mapPlayerExpr payer, id_mapCostSpec cost, id_mapInstruction u]
  | .chooseModes spec => unfold mapInstruction; dsimp only [id]; rw [id_mapModalSpec spec]
  | .forEach iter _ body =>
    unfold mapInstruction; dsimp only [id]; rw [id_mapForEachSpec iter, id_mapInstruction body]
  | .repeatWhile cond _ step =>
    unfold mapInstruction; dsimp only [id]; rw [ExprTransform.id_mapCondition cond, id_mapInstruction step]
  | .councilsDilemma _ _ _ onA onB =>
    unfold mapInstruction; dsimp only [id]; rw [id_mapInstruction onA, id_mapInstruction onB]
termination_by sizeOf instr

theorem id_mapEffect (eff : Effect) : ({} : AstTransform).mapEffect eff = eff := by
  match eff with
  | ⟨targets, body⟩ =>
    unfold mapEffect; dsimp only [id]; rw [id_mapTargetSpec targets, id_mapInstruction body]
termination_by sizeOf eff

theorem id_mapActivatedAbility (ab : ActivatedAbility) :
    ({} : AstTransform).mapActivatedAbility ab = ab := by
  match ab with
  | ⟨cost, effect, timing, activeZones, turnLimit?, lifetimeLimit?, condition?, costReductions, tag?, anyPlayerCanActivate⟩ =>
    unfold mapActivatedAbility; dsimp only [id]
    rw [id_mapCostSpec cost, id_mapEffect effect,
        option_map_id_of ExprTransform.id_mapCondition,
        array_map_id_of id_mapActivationCostReduction,
        option_map_id_of id_mapActivationMechanicTag]
termination_by sizeOf ab

theorem id_mapTriggeredAbility (ab : TriggeredAbility) :
    ({} : AstTransform).mapTriggeredAbility ab = ab := by
  match ab with
  | ⟨word, pattern, grouping, interveningIf?, activeZones, limit, effect⟩ =>
    unfold mapTriggeredAbility; dsimp only [id]
    rw [id_mapTriggerPattern pattern, option_map_id_of ExprTransform.id_mapCondition, id_mapEffect effect]
termination_by sizeOf ab

theorem id_mapContinuousModification (cm : ContinuousModification) :
    ({} : AstTransform).mapContinuousModification cm = cm := by
  match cm with
  | .modifyTypes _ | .addAllCreatureTypes | .addChosenCreatureType | .modifyColors _
  | .loseAllAbilities | .switchPT | .doublePT => unfold mapContinuousModification; rfl
  | .grantKeywords ks =>
    unfold mapContinuousModification; dsimp only [id]; rw [array_map_id_of id_mapKeywordAbility]
  | .loseKeywords ks =>
    unfold mapContinuousModification; dsimp only [id]; rw [array_map_id_of id_mapKeywordAbility]
  | .grantActivated abs =>
    unfold mapContinuousModification; dsimp only [id]
    rw [array_attach_map_id]
    intro ab hab
    have : sizeOf ab < sizeOf (ContinuousModification.grantActivated abs) := by
      have := Array.sizeOf_lt_of_mem hab; simp only [ContinuousModification.grantActivated.sizeOf_spec]; omega
    exact id_mapActivatedAbility ab
  | .grantTriggered abs =>
    unfold mapContinuousModification; dsimp only [id]
    rw [array_attach_map_id]
    intro ab hab
    have : sizeOf ab < sizeOf (ContinuousModification.grantTriggered abs) := by
      have := Array.sizeOf_lt_of_mem hab; simp only [ContinuousModification.grantTriggered.sizeOf_spec]; omega
    exact id_mapTriggeredAbility ab
  | .grantStatic sas =>
    unfold mapContinuousModification; dsimp only [id]
    rw [array_attach_map_id]
    intro sa hsa
    have : sizeOf sa < sizeOf (ContinuousModification.grantStatic sas) := by
      have := Array.sizeOf_lt_of_mem hsa; simp only [ContinuousModification.grantStatic.sizeOf_spec]; omega
    exact id_mapStaticAbility sa
  | .copyActivatedFrom src =>
    unfold mapContinuousModification; dsimp only [id]; rw [ExprTransform.id_mapObjectFilter src]
  | .setEnchantRestriction sl =>
    unfold mapContinuousModification; dsimp only [id]; rw [id_mapTargetSlot sl]
  | .setBasePT p? t? =>
    unfold mapContinuousModification; dsimp only [id]
    rw [option_map_id_of ExprTransform.id_mapValueExpr, option_map_id_of ExprTransform.id_mapValueExpr]
  | .modifyPT p t =>
    unfold mapContinuousModification; dsimp only [id]
    rw [ExprTransform.id_mapValueExpr p, ExprTransform.id_mapValueExpr t]
  | .gainControl who =>
    unfold mapContinuousModification; dsimp only [id]; rw [ExprTransform.id_mapPlayerExpr who]
  | .exchangeControl o =>
    unfold mapContinuousModification; dsimp only [id]; rw [ExprTransform.id_mapObjectExpr o]
  | .becomeCopyOf src mods =>
    unfold mapContinuousModification; dsimp only [id]
    rw [ExprTransform.id_mapObjectExpr src, array_attach_map_id]
    intro m hm
    have : sizeOf m < sizeOf (ContinuousModification.becomeCopyOf src mods) := by
      have := Array.sizeOf_lt_of_mem hm; simp only [ContinuousModification.becomeCopyOf.sizeOf_spec]; omega
    exact id_mapCopyModification m
  | .applyRule r =>
    unfold mapContinuousModification; dsimp only [id]; rw [id_mapRuleModification r]
  | .all ms =>
    unfold mapContinuousModification; dsimp only [id]
    rw [array_attach_map_id]
    intro m hm
    have : sizeOf m < sizeOf (ContinuousModification.all ms) := by
      have := Array.sizeOf_lt_of_mem hm; simp only [ContinuousModification.all.sizeOf_spec]; omega
    exact id_mapContinuousModification m
termination_by sizeOf cm

theorem id_mapStaticAbility (sa : StaticAbility) :
    ({} : AstTransform).mapStaticAbility sa = sa := by
  match sa with
  | .characteristicDefining cda => unfold mapStaticAbility; rw [id_mapCdaSpec cda]
  | .continuous cond? sc mod =>
    unfold mapStaticAbility
    rw [option_map_id_of ExprTransform.id_mapCondition, ExprTransform.id_mapObjectFilter sc,
        id_mapContinuousModification mod]
  | .ruleModifying cond? rule =>
    unfold mapStaticAbility
    rw [option_map_id_of ExprTransform.id_mapCondition, id_mapRuleModification rule]
  | .costModifier cond? tgt mod =>
    unfold mapStaticAbility
    rw [option_map_id_of ExprTransform.id_mapCondition, id_mapCostTargetSpec tgt,
        id_mapCostModification mod]
  | .replacement cond? spec =>
    unfold mapStaticAbility
    rw [option_map_id_of ExprTransform.id_mapCondition, id_mapStaticReplacementSpec spec]
  | .enchantRestriction slot => unfold mapStaticAbility; rw [id_mapTargetSlot slot]
termination_by sizeOf sa

end

theorem id_mapSpellAbility (sa : SpellAbility) :
    ({} : AstTransform).mapSpellAbility sa = sa := by
  cases sa
  simp [mapSpellAbility, id_mapEffect, array_map_id_of id_mapAdditionalCostSpec]

end AstTransform

end Mtg.Engine
