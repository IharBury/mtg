import Mtg.Engine.Card.AstFold
import Mtg.Engine.Proofs.CardAstExprFold

/-!
# Layer-2/3 `AstFold` Contract Proofs (`Mtg.Engine.Proofs.CardAstFold`)

Non-precompiled Tier-B kernel-checked preorder-preservation (extensiveness) and
default-identity laws for `AstFold` across Layer-2/3 ability, instruction, and
effect ASTs (re-exporting `Mtg.Engine.Proofs.CardAstExprFold` for downstream
callers such as `Mtg.Engine.Proofs.Deck`).
-/

namespace Mtg.Engine

/-! ### `AstFold` Preorder Preservation (Extensiveness) & Default Identity -/

namespace AstFold

/-- `f` respects a preorder `R` when its `ExprFold` and all Layer-2/3 callbacks are `R`-extensive. -/
structure Preserves {α : Type} (f : AstFold α) (R : α → α → Prop) : Prop where
  expr : f.expr.Preserves R
  onKeyword : ∀ kw a, R a (f.onKeyword kw a)
  onRecipientExpr : ∀ re a, R a (f.onRecipientExpr re a)
  onInstruction : ∀ instr a, R a (f.onInstruction instr a)

theorem default_preserves_eq {α : Type} : ({} : AstFold α).Preserves Eq :=
  { expr := ExprFold.default_preserves_eq
    onKeyword := fun _ _ => rfl
    onRecipientExpr := fun _ _ => rfl
    onInstruction := fun _ _ => rfl }

private theorem step_if {α : Type} {R : α → α → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {a b c : α} {cond : Bool} (h1 : R a b) (h2 : R b c) :
    R a (if cond then b else c) := by
  cases cond
  · exact htrans a b c h1 h2
  · exact h1

private theorem step_sc {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) {a b c : α} (h1 : R a b) (h2 : R b c) :
    R a (if f.expr.shortCircuit b then b else c) := by
  cases f.expr.shortCircuit b
  · exact h.expr.trans a b c h1 h2
  · exact h1

theorem foldManaPoolPalette_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (pal : ManaPoolPalette) :
    R acc (f.foldManaPoolPalette acc pal) := by
  cases pal with
  | explicit _ | anyColor | chosenColorOnSource | explicitPlusChosenColor _ | lastNotedManaType | typesProducedByTrigger => exact h.expr.refl acc
  | chosenColorFromStep v => exact h.expr.onVar v acc
  | commanderColorIdentity who => exact ExprFold.foldPlayerExpr_rel h.expr acc who
  | colorsAmong objs | typesLandsCouldProduce objs => exact ExprFold.foldObjectExpr_rel h.expr acc objs

theorem foldManaSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ms : ManaSpec) :
    R acc (f.foldManaSpec acc ms) := by
  cases ms with
  | sequence items =>
    exact f.expr.foldArray_rel R h.expr.refl h.expr.trans _
      (fun a (_, v) => ExprFold.foldValueExpr_rel h.expr a v) acc items
  | oneOf pal amt | combination pal amt | distinctColors pal amt =>
    exact step_if h.expr.trans (foldManaPoolPalette_rel h acc pal) (ExprFold.foldValueExpr_rel h.expr _ amt)
  | colorAmong pal _ => exact foldManaPoolPalette_rel h acc pal
  | oneOfEachColor objs => exact ExprFold.foldObjectExpr_rel h.expr acc objs

theorem foldManaProductionSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (m : ManaProductionSpec) :
    R acc (f.foldManaProductionSpec acc m) :=
  foldManaSpec_rel h acc m.spec

theorem foldCostCountSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (c : CostCountSpec) :
    R acc (f.foldCostCountSpec acc c) := by
  cases c with
  | anyNumber | oneOrMore | distinctCardTypesAtLeast _ | atLeast _ | countSharingCardType _ | countSharingCreatureType _ => exact h.expr.refl acc
  | count n | countDistinctNames n | totalPowerAtLeast n | totalManaValueAtLeast n
  | totalManaValueExact n _ | totalManaSymbolsAtLeast _ n => exact ExprFold.foldValueExpr_rel h.expr acc n
  | oneOfEach preds =>
    exact f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (ExprFold.foldObjectPred_rel h.expr) acc preds

theorem foldSelfOrFilter_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (s : SelfOrFilter) :
    R acc (f.foldSelfOrFilter acc s) := by
  cases s with
  | self | grantor => exact h.expr.refl acc
  | filter pred => exact ExprFold.foldObjectPred_rel h.expr acc pred

theorem foldDiscardCostTarget_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (d : DiscardCostTarget) :
    R acc (f.foldDiscardCostTarget acc d) := by
  cases d with
  | self | hand | random | entireHand => exact h.expr.refl acc
  | matching pred => exact ExprFold.foldObjectPred_rel h.expr acc pred

theorem foldCounterCostTarget_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (c : CounterCostTarget) :
    R acc (f.foldCounterCostTarget acc c) := by
  cases c with
  | self | payer => exact h.expr.refl acc
  | filter pred => exact ExprFold.foldObjectPred_rel h.expr acc pred

private theorem foldCostItemLeaf_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (item : CostItem) :
    R acc (f.foldCostItemLeaf acc item) := by
  cases item with
  | mana _ | loyalty _ | tapSelf | tapGrantor | untapSelf | exertSelf | payAnyLife | payAnyMana _ | behold _ _ _ | chooseTypeAndBehold _ | forage | revealSecretChoice | revealSecretPlayer | revealSelf | or _ =>
    exact h.expr.refl acc
  | tapObjects cnt flt | untapObjects cnt flt | reveal cnt flt =>
    exact step_if h.expr.trans (foldCostCountSpec_rel h acc cnt) (ExprFold.foldObjectPred_rel h.expr _ flt)
  | payLife amt | payGenericValue amt | manaBoundedX _ amt | waterbend amt | mill amt | blight amt | haveSourceDealDamage amt => exact ExprFold.foldValueExpr_rel h.expr acc amt
  | sacrifice cnt what | returnToHand cnt what =>
    exact step_if h.expr.trans (foldCostCountSpec_rel h acc cnt) (foldSelfOrFilter_rel h _ what)
  | payPlayerCounters cnt _ =>
    exact foldCostCountSpec_rel h acc cnt
  | discard cnt what =>
    exact step_if h.expr.trans (foldCostCountSpec_rel h acc cnt) (foldDiscardCostTarget_rel h _ what)
  | exile cnt zs what _ | putOnLibrary cnt zs what _ | putIntoGraveyard cnt zs what | removeCounters cnt _ what zs =>
    have h1 := step_sc h (foldCostCountSpec_rel h acc cnt) (ExprFold.foldZoneSetSpec_rel h.expr _ zs)
    exact step_if h.expr.trans h1 (foldSelfOrFilter_rel h _ what)
  | putCounters cnt _ tgt =>
    exact step_if h.expr.trans (ExprFold.foldValueExpr_rel h.expr acc cnt) (foldCounterCostTarget_rel h _ tgt)
  | unattach cnt pred host =>
    have h1 := step_sc h (foldCostCountSpec_rel h acc cnt) (ExprFold.foldObjectPred_rel h.expr _ pred)
    exact step_if h.expr.trans h1 (foldSelfOrFilter_rel h _ host)
  | havePlayerDraw who cnt | havePlayerGainLife who cnt =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc who) (ExprFold.foldValueExpr_rel h.expr _ cnt)
  | chooseObject cnt opts =>
    exact step_if h.expr.trans (foldCostCountSpec_rel h acc cnt)
      (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (ExprFold.foldObjectFilter_rel h.expr) _ opts)

mutual

theorem foldCostItem_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (item : CostItem) :
    R acc (f.foldCostItem acc item) := by
  unfold foldCostItem
  split
  · rename_i choices
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans choices acc _ (fun a c hc =>
      have : sizeOf c < sizeOf (CostItem.or choices) := by
        have := Array.sizeOf_lt_of_mem hc; simp only [CostItem.or.sizeOf_spec]; omega
      foldCostSpec_rel h a c)
  · exact foldCostItemLeaf_rel h acc _
termination_by sizeOf item

theorem foldCostSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (cs : CostSpec) :
    R acc (f.foldCostSpec acc cs) := by
  match cs with
  | ⟨items, bv⟩ =>
    unfold foldCostSpec
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans items acc _ (fun a i hi =>
      have : sizeOf i < sizeOf (CostSpec.mk items bv) := by
        have := Array.sizeOf_lt_of_mem hi; simp; omega
      foldCostItem_rel h a i)
termination_by sizeOf cs

end

theorem foldAdditionalCostSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ac : AdditionalCostSpec) :
    R acc (f.foldAdditionalCostSpec acc ac) :=
  foldCostSpec_rel h acc ac.cost

theorem foldAlternativeCostSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ac : AlternativeCostSpec) :
    R acc (f.foldAlternativeCostSpec acc ac) :=
  step_if h.expr.trans (foldCostSpec_rel h acc ac.cost)
    (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ ac.condition?)

theorem foldQualityFilter_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (qf : QualityFilter) :
    R acc (f.foldQualityFilter acc qf) := by
  cases qf with
  | color c => exact ExprFold.foldColorRef_rel h.expr acc c
  | subtype s => exact ExprFold.foldSubtypeRef_rel h.expr acc s
  | objectPred p => exact ExprFold.foldObjectPred_rel h.expr acc p
  | cardType _ | multicolored | eachOfItsColors | allColors | activatedOrTriggeredAbilities => exact h.expr.refl acc

theorem foldProtectionQuality_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (pq : ProtectionQuality) :
    R acc (f.foldProtectionQuality acc pq) := by
  cases pq with
  | color c => exact ExprFold.foldColorRef_rel h.expr acc c
  | subtype s => exact ExprFold.foldSubtypeRef_rel h.expr acc s
  | quality p => exact ExprFold.foldObjectPred_rel h.expr acc p
  | colorOrColorlessFromStep v | cardTypeFromStep v => exact h.expr.onVar v acc
  | eachColorOf o => exact ExprFold.foldObjectExpr_rel h.expr acc o
  | cardType _ | chosenCardType | everything | allColors | notInCommanderIdentity | colorless | opponents | any | spellsAndPermanentsCastThisTurn => exact h.expr.refl acc

theorem foldPlaytestParamKeyword_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (kw : PlaytestParamKeyword) :
    R acc (f.foldPlaytestParamKeyword acc kw) := by
  cases kw with
  | equipmentSwap c | shackle c | libraryNinjutsu c | multicleave c
  | spliceInstantOrSorcery c | assistKicker c | flashforward c | host c
  | teach c | negamorph c => exact foldCostSpec_rel h acc c
  | spaceship _ | landCasualty _ => exact h.expr.refl acc

theorem foldKeywordAbility_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (kw : KeywordAbility) :
    R acc (f.foldKeywordAbility acc kw) := by
  unfold foldKeywordAbility
  apply step_if h.expr.trans (h.onKeyword kw acc)
  cases kw with
  | simple _ | toxic _ | gift _ | crew _ | teamwork _ | prototype _ _ _
  | livingWeapon | assist | demonstrate | startYourEngines
  | partnerLabel _ | partnerWith _ | companion _ | counted _ _ => exact h.expr.refl _
  | hexproof q? => exact f.expr.foldOption_rel R h.expr.refl _ (foldQualityFilter_rel h) _ q?
  | ward c | kicker c | offspring c | flashback c | harmonize c | morph c | megamorph c | disguise c | impending _ c | sneak c
  | beamMeUp c | squad c | multikicker c | suspend _ c | replicate c
  | evoke c | escape c | overload c | cleave c | webSlinging c | mayhem c | unearth c | miracle c | escalate c | entwine c | buyback c
  | echo c | encore c | bestow c | foretell c | cumulativeUpkeep c | outlast c | warp c
  | blitz c | ninjutsu c | commanderNinjutsu c | dash c | spectacle c | reinforce _ c
  | transfigure c | transmute c | eternalize c | embalm c
  | madness c | disturb c | splice _ c | freerunning c | surge c | prowl c | levelUp c | scavenge c | reconfigure c | plot c | recover c | fortify c | auraSwap c | mutate c | moreThanMeetsTheEye c =>
    exact foldCostSpec_rel h _ c
  | emerge c q? =>
    apply step_if h.expr.trans _ (foldCostSpec_rel h _ c)
    exact f.expr.foldOption_rel R h.expr.refl f.expr.foldObjectPred (ExprFold.foldObjectPred_rel h.expr) _ q?
  | playtest kw => exact foldPlaytestParamKeyword_rel h _ kw
  | protection q => exact foldProtectionQuality_rel h _ q
  | landwalk pred | champion pred | offering pred => exact ExprFold.foldObjectPred_rel h.expr _ pred
  | firebendingX amt | mobilizeX amt | annihilatorX amt => exact ExprFold.foldValueExpr_rel h.expr _ amt
  | affinity flt => exact ExprFold.foldObjectFilter_rel h.expr _ flt
  | equip pred c =>
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr _ pred) (foldCostSpec_rel h _ c)
  | cycling pred? c =>
    apply step_if h.expr.trans _ (foldCostSpec_rel h _ c)
    exact f.expr.foldOption_rel R h.expr.refl f.expr.foldObjectPred (ExprFold.foldObjectPred_rel h.expr) _ pred?
  | craft mat cnt c _ =>
    apply step_if h.expr.trans _ (foldCostSpec_rel h _ c)
    exact step_sc h (ExprFold.foldObjectPred_rel h.expr _ mat) (foldCostCountSpec_rel h _ cnt)

theorem foldGroupTargetConstraint_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (gc : GroupTargetConstraint) :
    R acc (f.foldGroupTargetConstraint acc gc) := by
  cases gc with
  | totalManaValueAtMost cap | totalPowerAtMost cap => exact ExprFold.foldValueExpr_rel h.expr acc cap
  | shareCharacteristic _ | distinctControllers | distinctNames | distinctCardTypes | sameOwner
  | sameController | distinctPowers | distinctManaValues | atLeastOneCombined | minCardTypes _ | sameToughness =>
    exact h.expr.refl acc

theorem foldRecipientPred_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (rp : RecipientPred) :
    R acc (f.foldRecipientPred acc rp) := by
  cases rp with
  | any => exact h.expr.refl acc
  | otherThan ref => exact ExprFold.foldObjectRef_rel h.expr acc ref
  | filtered op pf =>
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr acc op) (ExprFold.foldPlayerFilter_rel h.expr _ pf)

theorem foldTargetDomain_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (td : TargetDomain) :
    R acc (f.foldTargetDomain acc td) := by
  match td with
  | .object zs pred =>
    unfold foldTargetDomain
    exact step_if h.expr.trans (ExprFold.foldZoneSetSpec_rel h.expr acc zs) (ExprFold.foldObjectPred_rel h.expr _ pred)
  | .player pf => unfold foldTargetDomain; exact ExprFold.foldPlayerFilter_rel h.expr acc pf
  | .anyTarget rp => unfold foldTargetDomain; exact foldRecipientPred_rel h acc rp
  | .stackAbility ctrl src _ _ tgts? =>
    unfold foldTargetDomain
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc ctrl) (ExprFold.foldObjectPred_rel h.expr _ src)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectOrPlayerExpr_rel h.expr) _ tgts?)
  | .anyOf ds =>
    unfold foldTargetDomain
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans ds acc _ (fun a d hd =>
      have : sizeOf d < sizeOf (TargetDomain.anyOf ds) := by
        have := Array.sizeOf_lt_of_mem hd; simp only [TargetDomain.anyOf.sizeOf_spec]; omega
      foldTargetDomain_rel h a d)
  | .gameZone | .emblemOrTracker => unfold foldTargetDomain; exact h.expr.refl acc
termination_by sizeOf td

theorem foldTargetSlot_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (sl : TargetSlot) :
    R acc (f.foldTargetSlot acc sl) := by
  unfold foldTargetSlot
  have h1 := foldTargetDomain_rel h acc sl.domain
  have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl (fun a (_, v) => f.expr.foldValueExpr a v) (fun a (_, v) => ExprFold.foldValueExpr_rel h.expr a v) _ sl.division?)
  have h3 := h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (foldGroupTargetConstraint_rel h) _ sl.groupConstraint?)
  have h4 := h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ sl.forEach?)
  have h5 := h.expr.trans _ _ _ h4 (f.expr.foldOption_rel R h.expr.refl (fun a (c, d) =>
    let a := f.expr.foldCondition a c
    if f.expr.shortCircuit a then a else f.foldTargetDomain a d) (fun a (c, d) =>
    step_sc h (ExprFold.foldCondition_rel h.expr a c) (foldTargetDomain_rel h _ d)) _ sl.altDomainIf?)
  have h5b := h.expr.trans _ _ _ h5 (f.expr.foldOption_rel R h.expr.refl (fun a (c, _) =>
    f.expr.foldCondition a c) (fun a (c, _) => ExprFold.foldCondition_rel h.expr a c) _ sl.altCountIf?)
  have h6 := h.expr.trans _ _ _ h5b (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ sl.onlyIf?)
  have h7 := h.expr.trans _ _ _ h6 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ sl.xBound?)
  exact h.expr.trans _ _ _ h7 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ sl.chooser?)

theorem foldCrossSlotRelation_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : CrossSlotRelation) :
    R acc (f.foldCrossSlotRelation acc r) := by
  cases r with
  | distinct => exact h.expr.refl acc
  | group gc => exact foldGroupTargetConstraint_rel h acc gc

theorem foldCrossSlotConstraint_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (c : CrossSlotConstraint) :
    R acc (f.foldCrossSlotConstraint acc c) :=
  foldCrossSlotRelation_rel h acc c.relation

theorem foldTargetSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ts : TargetSpec) :
    R acc (f.foldTargetSpec acc ts) := by
  unfold foldTargetSpec
  have h1 := f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldTargetSlot_rel h) acc ts.slots
  exact step_if h.expr.trans h1
    (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldCrossSlotConstraint_rel h) _ ts.crossSlotConstraints)

theorem foldTurnOwnerSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (t : TurnOwnerSpec) :
    R acc (f.foldTurnOwnerSpec acc t) := by
  cases t with
  | player pf => exact ExprFold.foldPlayerFilter_rel h.expr acc pf
  | controllerOf oe => exact ExprFold.foldObjectExpr_rel h.expr acc oe
  | enchantedPlayer => exact h.expr.refl acc

theorem foldZoneEndpointSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (z : ZoneEndpointSpec) :
    R acc (f.foldZoneEndpointSpec acc z) := by
  cases z with
  | any | notIn _ => exact h.expr.refl acc
  | inZones zs => exact ExprFold.foldZoneSetSpec_rel h.expr acc zs

theorem foldAttackTargetFilter_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (a : AttackTargetFilter) :
    R acc (f.foldAttackTargetFilter acc a) := by
  cases a with
  | any | battle => exact h.expr.refl acc
  | player pf | playerOrPlaneswalker pf => exact ExprFold.foldPlayerFilter_rel h.expr acc pf

theorem foldTargetSubjectFilter_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (t : TargetSubjectFilter) :
    R acc (f.foldTargetSubjectFilter acc t) := by
  cases t with
  | playerOrPermanent => exact h.expr.refl acc
  | object pred => exact ExprFold.foldObjectPred_rel h.expr acc pred

private theorem foldTriggerPatternLeaf_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (tp : TriggerPattern) :
    R acc (f.foldTriggerPatternLeaf acc tp) := by
  cases tp with
  | zoneChange subj fromZ toZ _ actor? causedBy? _ =>
    have h1 := step_sc h (ExprFold.foldObjectPred_rel h.expr acc subj) (foldZoneEndpointSpec_rel h _ fromZ)
    have h2 := step_sc h h1 (foldZoneEndpointSpec_rel h _ toZ)
    have h3 := h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ actor?)
    exact h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ causedBy?)
  | createTokens who p | sacrifice who p | discard who p _
  | copySpell who p | playLand who p _ _ =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc who) (ExprFold.foldObjectPred_rel h.expr _ p)
  | activateAbility who p _ _ _ _ tgt? _ _ =>
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc who) (ExprFold.foldObjectPred_rel h.expr _ p)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldRecipientFilter_rel h.expr) _ tgt?)
  | drawCard who _ _ | playerAction who _ _ | bend who _ | getPlayerCounters who _ | rollDie who _ | rollPlanarDie who _ =>
    exact ExprFold.foldPlayerFilter_rel h.expr acc who
  | gainLife who sp? =>
    exact h.expr.trans _ _ _ (ExprFold.foldPlayerFilter_rel h.expr acc who)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ sp?)
  | loseLife who _ fromCtrl? _ _ =>
    exact h.expr.trans _ _ _ (ExprFold.foldPlayerFilter_rel h.expr acc who)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ fromCtrl?)
  | becomesTapped subj _ _ _ byP? =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectPred_rel h.expr acc subj)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ byP?)
  | becomesUntapped subj _ | phasesOut subj | phasesIn subj | becomesDesignation subj _ _ | becomesPlotted subj
  | blocks subj | becomesBlocked subj _ | connives subj | evolves subj | trains subj | mutates subj
  | attacksWithGreaterPower subj
  | stackObjectResolves subj | abilityTriggers subj _
  | lastCounterRemoved _ subj =>
    exact ExprFold.foldObjectPred_rel h.expr acc subj
  | exerts subj who _ =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectPred_rel h.expr acc subj)
      (ExprFold.foldPlayerFilter_rel h.expr _ who)
  | spellCountered subj byCtrl? =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectPred_rel h.expr acc subj)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ byCtrl?)
  | transformsInto subj _ intoPred? =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectPred_rel h.expr acc subj)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ intoPred?)
  | turnedFaceUp subj actor? =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectPred_rel h.expr acc subj)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ actor?)
  | explores subj rev? =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectPred_rel h.expr acc subj)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ rev?)
  | exiledWhileActivating subj fromZ _ =>
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr acc subj) (foldZoneEndpointSpec_rel h _ fromZ)
  | becomesUnattached att host | becomesAttached att host _ | championed att host | blocksCreature att host | becomesBlockedBy att host
  | mentors att host | saddlesOrCrews att host _ | exploits att host =>
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr acc att) (ExprFold.foldObjectPred_rel h.expr _ host)
  | controlLost subj fc nc? =>
    have h1 := step_sc h (ExprFold.foldObjectPred_rel h.expr acc subj) (ExprFold.foldPlayerFilter_rel h.expr _ fc)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ nc?)
  | counterRemoved rem? _ subj =>
    exact step_if h.expr.trans
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) acc rem?)
      (ExprFold.foldObjectPred_rel h.expr _ subj)
  | damagePrevented rec => exact ExprFold.foldRecipientFilter_rel h.expr acc rec
  | putCounters putter? _ subj _ =>
    have h1 := f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) acc putter?
    exact step_if h.expr.trans h1 (ExprFold.foldObjectPred_rel h.expr _ subj)
  | attacks att tgt _ _ _ _ _ _ otherAtt? =>
    have h1 := step_sc h (ExprFold.foldObjectPred_rel h.expr acc att) (foldAttackTargetFilter_rel h _ tgt)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ otherAtt?)
  | attackersUnblocked att tgt =>
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr acc att) (foldAttackTargetFilter_rel h _ tgt)
  | damageDealt src rec _ _ _ _ _ _ singleTgt? =>
    have h1 := step_sc h (ExprFold.foldObjectPred_rel h.expr acc src) (ExprFold.foldRecipientFilter_rel h.expr _ rec)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ singleTgt?)
  | excessDamageDealt src rec _ =>
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr acc src) (ExprFold.foldRecipientFilter_rel h.expr _ rec)
  | castSpell caster sp _ manaSpent? _ _ tgt? _ duringTurnOf? _ _ _ _ _ =>
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc caster) (ExprFold.foldObjectPred_rel h.expr _ sp)
    have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl (fun a mp => f.expr.onManaSpentPred mp a) (fun a mp => h.expr.onManaSpentPred mp a) _ manaSpent?)
    have h3 := h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldRecipientFilter_rel h.expr) _ tgt?)
    exact h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ duringTurnOf?)
  | becomesTarget subj byCtrl _ =>
    exact step_if h.expr.trans (foldTargetSubjectFilter_rel h acc subj) (ExprFold.foldPlayerFilter_rel h.expr _ byCtrl)
  | stepBegins _ whoseTurn _ _ => exact foldTurnOwnerSpec_rel h acc whoseTurn
  | stateCondition cond => exact ExprFold.foldCondition_rel h.expr acc cond
  | attacksInBand ctrl _ | gainCardAdvantage ctrl =>
    exact ExprFold.foldPlayerFilter_rel h.expr acc ctrl
  | playLandOrCastSpell ctrl pred =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc ctrl) (ExprFold.foldObjectPred_rel h.expr _ pred)
  | paysTax payer srcCtrl =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc payer) (ExprFold.foldPlayerFilter_rel h.expr _ srcCtrl)
  | enchantedZoneCardMove | unlockThisDoor | setSchemeInMotion _ _ | hauntedCreatureDies
  | entersViaEscapeReplacement
  | planeswalkToThis | planeswalkAwayFromThis | planeswalk | chaosEnsues | encounterThis | whenCond _ _ | or _ _ => exact h.expr.refl acc
  | fullyUnlockRoom who => exact ExprFold.foldPlayerFilter_rel h.expr acc who

theorem foldTriggerPattern_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (tp : TriggerPattern) :
    R acc (f.foldTriggerPattern acc tp) := by
  unfold foldTriggerPattern
  split
  · rename_i inner cond
    exact step_if h.expr.trans (foldTriggerPattern_rel h acc inner) (ExprFold.foldCondition_rel h.expr _ cond)
  · rename_i a b
    exact step_if h.expr.trans (foldTriggerPattern_rel h acc a) (foldTriggerPattern_rel h _ b)
  · exact foldTriggerPatternLeaf_rel h acc _

theorem foldActivationMechanicTag_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (t : ActivationMechanicTag) :
    R acc (f.foldActivationMechanicTag acc t) := by
  cases t with
  | equip pred? => exact f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) acc pred?
  | fortify | auraSwap | cycling _ | boast | powerUp | exhaust | crew _ | saddle _ | station | loyalty | outlast
  | ninjutsu | commanderNinjutsu | reinforce _ | transfigure | transmute | scavenge
  | levelUp | shackle | host | equipmentSwap | libraryNinjutsu | forecast | craft
  | reconfigureAttach | reconfigureUnattach =>
    exact h.expr.refl acc

theorem foldActivationCostReduction_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : ActivationCostReduction) :
    R acc (f.foldActivationCostReduction acc r) :=
  h.expr.trans _ _ _ (ExprFold.foldValueExpr_rel h.expr acc r.amount)
    (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ r.condition?)

theorem foldCdaSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (c : CdaSpec) :
    R acc (f.foldCdaSpec acc c) := by
  cases c with
  | setPT p? t? =>
    exact h.expr.trans _ _ _ (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) acc p?)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ t?)
  | setTypes _ | allCreatureTypes | allNonbasicLandTypes | setColors _ | allCardNames => exact h.expr.refl acc

theorem foldStaticSubject_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (s : StaticSubject) :
    R acc (f.foldStaticSubject acc s) := by
  cases s with
  | self => exact h.expr.refl acc
  | matching flt => exact ExprFold.foldObjectFilter_rel h.expr acc flt

theorem foldStaticPlayerRule_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : StaticPlayerRule) :
    R acc (f.foldStaticPlayerRule acc r) := by
  cases r with
  | maxHandSize w _ | maxHandSizeDelta w _ | additionalLands w _ | cantGainLife w | cantLoseLife w | cantDrawCards w | cantGetCounters w _ | cantLoseGame w
  | dontLoseForZeroLife w | cantWinGame w | cantAttack w | lifeTotalCantChange w
  | gainDesignation w _ | controlPlayer w _ _ | cantActivateAbilities w
  | playWithHandRevealed w | skipStep w _ | cantPlayLands w
  | controlWhileSearching w | dontLoseUnspentMana w
  | payLifeForColorlessAsManaAbility w | damageReducesLifeToAtLeastOne w | damageDealtAsInfect w
  | mayPayLifeForColoredMana w _ _ | castSpellsOnlyAsSorcery w | mayActivateExhaustAsUnused w
  | maxDrawsPerTurn w _ | maxLifeTotal w _ | ignoreSorceryActivationTiming w | loseAtEndOfTurn w | gainLifeFromRadiation w
  | drawFromBottom w | extraVote w _ _ => exact ExprFold.foldPlayerFilter_rel h.expr acc w
  | cantPlayFromZone w _ p =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
  | maxHandSizeExpr w lim =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldValueExpr_rel h.expr _ lim)
  | spendManaAsAnyColor w _ _ sp? _ abSrc? =>
    have h1 := h.expr.trans _ _ _ (ExprFold.foldPlayerFilter_rel h.expr acc w)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ sp?)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ abSrc?)
  | hexproof w q? =>
    exact h.expr.trans _ _ _ (ExprFold.foldPlayerFilter_rel h.expr acc w)
      (f.expr.foldOption_rel R h.expr.refl _ (foldQualityFilter_rel h) _ q?)
  | protectionFrom w q =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (foldProtectionQuality_rel h _ q)
  | cantCastSpells w p _ _ | cantSacrifice w p _ | maxSpellsPerTurn w _ p
  | cantSacrificeOrExileFromOwnTriggers w p =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
  | activateAsThoughHaste w sc =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectFilter_rel h.expr _ sc)
  | extraAbilityActivation tag sc _ _ =>
    exact step_if h.expr.trans (foldActivationMechanicTag_rel h acc tag) (ExprFold.foldObjectFilter_rel h.expr _ sc)
  | forbidAbilityActivation w tag =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (foldActivationMechanicTag_rel h _ tag)

theorem foldRulebreakerSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : RulebreakerSpec) :
    R acc (f.foldRulebreakerSpec acc r) := by
  cases r with
  | anyColorIdentity pred _ | extraColorFor pred _ => exact ExprFold.foldObjectPred_rel h.expr acc pred
  | noMaxDeckSize | chooseCommanderColor => exact h.expr.refl acc

theorem foldStaticPlayRule_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : StaticPlayRule) :
    R acc (f.foldStaticPlayRule acc r) := by
  cases r with
  | lookAtTopOfLibrary w _ | lookAtOpponentsFaceDown w | cascadeMayPutLandTapped w
  | activateEquipAsInstant w | grantPlotTopOfLibrary w => exact ExprFold.foldPlayerFilter_rel h.expr acc w
  | mayPlotFrom w _ p =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
  | mayPlayFrom w _ p _ _ _ _ _ _ _ _ _ zo? ec? ac? _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
    have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ zo?)
    have h3 := h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (foldCostSpec_rel h) _ ec?)
    exact h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (foldCostSpec_rel h) _ ac?)
  | castAsThoughFlash w p _ _ _ ec? _ =>
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (foldCostSpec_rel h) _ ec?)
  | nextSpellCantBeCountered w p | activateLoyaltyAsInstant w p
  | cardsNotOnBattlefieldHaveFlash w p =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
  | spellCantBeCountered p? | spellCantBeCopied p? =>
    exact f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) acc p?
  | grantKeywordToSpells w p kw _ _ _ manaSpent? _ _ _ _ _ =>
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
    have h2 := step_sc h h1 (foldKeywordAbility_rel h _ kw)
    exact h.expr.trans _ _ _ h2
      (f.expr.foldOption_rel R h.expr.refl (fun a mp => f.expr.onManaSpentPred mp a)
        (fun a mp => h.expr.onManaSpentPred mp a) _ manaSpent?)
  | grantForetell w p _ =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
  | grantEscape w p cs =>
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
    exact step_if h.expr.trans h1 (foldCostSpec_rel h _ cs)
  | grantFlashback w p cs? | grantMayhem w p cs? | grantMadness w p cs? =>
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
    exact step_if h.expr.trans h1 (f.expr.foldOption_rel R h.expr.refl _ (foldCostSpec_rel h) _ cs?)
  | grantEmerge w p q? cs? =>
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
    have h2 := step_sc h h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ q?)
    exact step_if h.expr.trans h2 (f.expr.foldOption_rel R h.expr.refl _ (foldCostSpec_rel h) _ cs?)
  | grantMiracle w p cs _ | grantSneak w p cs | grantWarp w p cs =>
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
    exact step_if h.expr.trans h1 (foldCostSpec_rel h _ cs)
  | castRestriction c => exact ExprFold.foldCondition_rel h.expr acc c
  | maxXValue lim => exact ExprFold.foldValueExpr_rel h.expr acc lim
  | rulebreaker spec => exact foldRulebreakerSpec_rel h acc spec
  | mayBeginOnBattlefield _ _ _ | mayRevealOpeningHandUpkeepLook _ _ | canBeCommander | cantSpendManaToCast | mulliganAction _ | castOnlyFromZone _ => exact h.expr.refl acc

theorem foldStaticCombatRule_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : StaticCombatRule) :
    R acc (f.foldStaticCombatRule acc r) := by
  cases r with
  | cantAttack s | cantAttackAlone s | canOnlyAttackAlone s | cantBlockAlone s | goaded s
  | mayExertAsItAttacks s _ | attackDespiteDefender s _ | maxAttackersPerPermanent s _
  | cantAttackPlayerAlreadyAttackedThisTurn s | cantAttackOwner s
  | cantBeBlocked s | minBlockers s _ | maxBlockers s _ | mustBeBlockedIfAble s
  | mustBlockIfAble s | mustAttackOrBlockIfAble s | mustBeBlockedByAll s
  | assignNegativePowerAsPositive s | canBlockAnyNumber s | assignsNoCombatDamage s
  | cantBeBlockedUnlessAttackingOwner s | canBlockAdditional s _ | cantBeBlockedUnlessAllBlock s => exact foldStaticSubject_rel h acc s
  | youChooseBlockers => exact h.expr.refl acc
  | attackNearestOpponent v => exact h.expr.onVar v acc
  | mustBlockObject s atk =>
    exact step_if h.expr.trans (foldStaticSubject_rel h acc s) (ExprFold.foldObjectExpr_rel h.expr _ atk)
  | attacksEachCombatIfAble s tgt? unless? otherThan? tgtObj? =>
    have h1 := h.expr.trans _ _ _ (foldStaticSubject_rel h acc s)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) _ tgt?)
    have h2 := h.expr.trans _ _ _ h1
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ unless?)
    have h3 := h.expr.trans _ _ _ h2
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) _ otherThan?)
    exact h.expr.trans _ _ _ h3
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ tgtObj?)
  | maxAttackersEachCombat _ | maxBlockersEachCombat _ => exact h.expr.refl acc
  | maxAttackersAtPlayer df _ | maxBlockersPerPlayer df _ =>
    exact ExprFold.foldPlayerFilter_rel h.expr acc df
  | cantAttackUnless s c =>
    exact step_if h.expr.trans (foldStaticSubject_rel h acc s) (ExprFold.foldCondition_rel h.expr _ c)
  | attackTax ap df cs _ _ dyn? =>
    have h1 := step_sc h (ExprFold.foldObjectPred_rel h.expr acc ap) (ExprFold.foldPlayerFilter_rel h.expr _ df)
    have h2 := step_sc h h1 (foldCostSpec_rel h _ cs)
    exact h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ dyn?)
  | attackPlaneswalkerTax ap pp cs =>
    have h1 := step_sc h (ExprFold.foldObjectPred_rel h.expr acc ap) (ExprFold.foldObjectPred_rel h.expr _ pp)
    exact step_if h.expr.trans h1 (foldCostSpec_rel h _ cs)
  | blockTax bp cs =>
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr acc bp) (foldCostSpec_rel h _ cs)
  | cantAttackPlayer ap df pw? _ =>
    have h1 := step_sc h (ExprFold.foldObjectPred_rel h.expr acc ap) (ExprFold.foldPlayerFilter_rel h.expr _ df)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ pw?)
  | cantBlock s c? =>
    exact h.expr.trans _ _ _ (foldStaticSubject_rel h acc s)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ c?)
  | cantBlockMatching bp ap =>
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr acc bp) (ExprFold.foldObjectPred_rel h.expr _ ap)
  | cantBeBlockedBy s bp | mustBeBlockedByMatching s bp =>
    exact step_if h.expr.trans (foldStaticSubject_rel h acc s) (ExprFold.foldObjectPred_rel h.expr _ bp)
  | assignCombatDamageByToughness sc _ | mayAssignDamageAsUnblocked sc
  | assignCombatDamageByManaValue sc =>
    exact ExprFold.foldObjectFilter_rel h.expr acc sc
  | cantAttackWithParity w pr =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldParityRef_rel h.expr _ pr)
  | mustAttackWithAtLeastOne w t _ =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldPlayerFilter_rel h.expr _ t)

theorem foldStaticTriggerRule_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : StaticTriggerRule) :
    R acc (f.foldStaticTriggerRule acc r) := by
  cases r with
  | extraTrigger sc _ ev? _ incSp? =>
    have h1 := h.expr.trans _ _ _ (ExprFold.foldObjectFilter_rel h.expr acc sc)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldEventPattern_rel h.expr) _ ev?)
    exact h.expr.trans _ _ _ h1
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ incSp?)
  | suppressEnteringTriggers sc trigSc? =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectFilter_rel h.expr acc sc)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectFilter_rel h.expr) _ trigSc?)

theorem foldStaticGameRule_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : StaticGameRule) :
    R acc (f.foldStaticGameRule acc r) := by
  cases r with
  | doesntUntapDuringUntapStep s c? =>
    exact h.expr.trans _ _ _ (foldStaticSubject_rel h acc s)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ c?)
  | untapDuringOthersUntapStep sc | cantPhaseIn sc | cantBecomeTappedExceptAttacking sc
  | planeswalkersSurviveZeroLoyalty sc | cantHaveCountersPutOn sc _ | cantRemoveCounters sc _
  | stationByToughness sc _ =>
    exact ExprFold.foldObjectFilter_rel h.expr acc sc
  | mayChooseNotToUntap s | cantBecomeUntapped s
  | crewStationPowerMultiplier s _ | saddleCrewPowerBonus s _ | saddleCrewByToughness s | cantBeBeamedUp s | cantBeRegenerated s
  | damageNotRemovedDuringCleanup s | cantTransform s
  | cantBeTurnedFaceUp s | cantBecomeSuspected s | maxCounters s _ _ | countersRemainAcrossZones s _ =>
    exact foldStaticSubject_rel h acc s
  | cantActivateAbilitiesOf s _ w =>
    exact step_if h.expr.trans (foldStaticSubject_rel h acc s) (ExprFold.foldPlayerFilter_rel h.expr _ w)
  | ignoreHexproofAndWard sc | lethalDamageByPower sc =>
    exact ExprFold.foldObjectFilter_rel h.expr acc sc
  | firstCoinFlipsComeUpHeads w => exact ExprFold.foldPlayerFilter_rel h.expr acc w
  | damageCantBePrevented _ sp? =>
    cases sp? with
    | none => exact h.expr.refl acc
    | some sp => exact ExprFold.foldObjectPred_rel h.expr acc sp
  | allDamageDealtAsWither | blankPlanarDieIsChaos => exact h.expr.refl acc
  | cantHaveKeywords sc kws =>
    exact step_if h.expr.trans (ExprFold.foldObjectFilter_rel h.expr acc sc)
      (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) _ kws)
  | cantBeTargetedBy s sp ctrl _ =>
    have h1 := step_sc h (foldStaticSubject_rel h acc s) (ExprFold.foldObjectPred_rel h.expr _ sp)
    exact step_if h.expr.trans h1 (ExprFold.foldPlayerFilter_rel h.expr _ ctrl)
  | lockNonManaDuringPhase _ w => exact ExprFold.foldPlayerFilter_rel h.expr acc w
  | legendRuleDisabled w sc? =>
    exact h.expr.trans _ _ _ (ExprFold.foldPlayerFilter_rel h.expr acc w)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ sc?)
  | cantEnterFromZones p _ => exact ExprFold.foldObjectPred_rel h.expr acc p
  | maxUntapsDuringUntapStep w _ => exact ExprFold.foldPlayerFilter_rel h.expr acc w

theorem foldCostTargetSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (c : CostTargetSpec) :
    R acc (f.foldCostTargetSpec acc c) := by
  cases c with
  | thisSpell | thisDisguise => exact h.expr.refl acc
  | spells caster pred _ _ _ _ _ _ _ _ =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc caster) (ExprFold.foldObjectPred_rel h.expr _ pred)
  | abilities act tag? sc tgt? _ _ _ =>
    have h1 := h.expr.trans _ _ _ (ExprFold.foldPlayerFilter_rel h.expr acc act)
      (f.expr.foldOption_rel R h.expr.refl _ (foldActivationMechanicTag_rel h) _ tag?)
    have h2 := step_sc h h1 (ExprFold.foldObjectFilter_rel h.expr _ sc)
    exact h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ tgt?)
  | unlockDoors who | plotFromHand who => exact ExprFold.foldPlayerFilter_rel h.expr acc who

theorem foldCostModification_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (m : CostModification) :
    R acc (f.foldCostModification acc m) := by
  cases m with
  | reduceGeneric v | increaseGeneric v | increaseLife v | reduceGenericMin v _ | reduceColorOrGeneric _ v => exact ExprFold.foldValueExpr_rel h.expr acc v
  | reduceMana _ | alternativeFree | increaseManaPerExtraTarget _ => exact h.expr.refl acc
  | alternativeCost cs => exact foldCostSpec_rel h acc cs

theorem foldPlaytestRuleMod_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : PlaytestRuleMod) :
    R acc (f.foldPlaytestRuleMod acc r) := by
  cases r with
  | mayFindWhileSearching | eurogameProductionRule | allCreaturesAreTokens
  | winnerWinsMatch | nameCantBeChosen | sequentialPhases => exact h.expr.refl acc
  | drawFromAnywhereInLibrary w => exact ExprFold.foldPlayerFilter_rel h.expr acc w
  | toughnessIsLoyalty sc | makeAllChoicesFor sc | monoAndContinuousArtifacts sc =>
    exact ExprFold.foldObjectFilter_rel h.expr acc sc
  | castAsNamedCard w p _ _ =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
  | cantBeChosen s => exact foldStaticSubject_rel h acc s

theorem foldRuleModification_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (rm : RuleModification) :
    R acc (f.foldRuleModification acc rm) := by
  match rm with
  | .player r => unfold foldRuleModification; exact foldStaticPlayerRule_rel h acc r
  | .play r => unfold foldRuleModification; exact foldStaticPlayRule_rel h acc r
  | .combat r => unfold foldRuleModification; exact foldStaticCombatRule_rel h acc r
  | .trigger r => unfold foldRuleModification; exact foldStaticTriggerRule_rel h acc r
  | .game r => unfold foldRuleModification; exact foldStaticGameRule_rel h acc r
  | .costMod tgt mod _ =>
    unfold foldRuleModification
    exact step_if h.expr.trans (foldCostTargetSpec_rel h acc tgt) (foldCostModification_rel h _ mod)
  | .playtest r => unfold foldRuleModification; exact foldPlaytestRuleMod_rel h acc r
  | .all rs =>
    unfold foldRuleModification
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans rs acc _ (fun a r hr =>
      have : sizeOf r < sizeOf (RuleModification.all rs) := by
        have := Array.sizeOf_lt_of_mem hr; simp only [RuleModification.all.sizeOf_spec]; omega
      foldRuleModification_rel h a r)
termination_by sizeOf rm

theorem foldDestOwnerSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (d : DestOwnerSpec) :
    R acc (f.foldDestOwnerSpec acc d) := by
  cases d with
  | controller | owner => exact h.expr.refl acc
  | player who => exact ExprFold.foldPlayerExpr_rel h.expr acc who

theorem foldDestZoneSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (d : DestZoneSpec) :
    R acc (f.foldDestZoneSpec acc d) := by
  cases d with
  | graveyard | exile | command => exact h.expr.refl acc
  | battlefield u | hand u => exact foldDestOwnerSpec_rel h acc u
  | library u pos _ =>
    exact step_if h.expr.trans (foldDestOwnerSpec_rel h acc u) (ExprFold.foldLibraryPosSpec_rel h.expr _ pos)

theorem foldGrantPlayPermSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (g : GrantPlayPermSpec) :
    R acc (f.foldGrantPlayPermSpec acc g) := by
  unfold foldGrantPlayPermSpec
  have h1 := ExprFold.foldDurationExpr_rel h.expr acc g.duration
  have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ g.maxTotalManaValue?)
  have h3 := h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ g.condition?)
  have h4 := h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ g.filter?)
  have h5 := h.expr.trans _ _ _ h4 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) _ g.beneficiary?)
  have h5b := h.expr.trans _ _ _ h5 (f.expr.foldOption_rel R h.expr.refl _ (foldCostSpec_rel h) _ g.extraCost?)
  have h6 := h.expr.trans _ _ _ h5b (f.expr.foldOption_rel R h.expr.refl _ (foldCostSpec_rel h) _ g.altCost?)
  have h7 := h.expr.trans _ _ _ h6 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ g.lesserMvThanObj?)
  have h8 := h.expr.trans _ _ _ h7 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ g.optionalFreeCastFilter?)
  exact h.expr.trans _ _ _ h8 (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) _ g.grantKeywords)

theorem foldDelayedReturnSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (d : DelayedReturnSpec) :
    R acc (f.foldDelayedReturnSpec acc d) := by
  cases d with
  | immediately _ u _ | returnThenExileAtEndStep _ u =>
    exact foldDestOwnerSpec_rel h acc u
  | atNextEndStep _ u tappedIf? enterCounters ifUnder? enterCountersIf =>
    have h1 := h.expr.trans _ _ _ (foldDestOwnerSpec_rel h acc u)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ tappedIf?)
    have h2 := h.expr.trans _ _ _ h1
      (f.expr.foldArray_rel R h.expr.refl h.expr.trans (fun a (_, v) => f.expr.foldValueExpr a v)
        (fun a (_, v) => ExprFold.foldValueExpr_rel h.expr a v) _ enterCounters)
    have h3 := h.expr.trans _ _ _ h2
      (f.expr.foldOption_rel R h.expr.refl (fun a (_, v) => f.expr.foldValueExpr a v)
        (fun a (_, v) => ExprFold.foldValueExpr_rel h.expr a v) _ ifUnder?)
    exact h.expr.trans _ _ _ h3
      (f.expr.foldArray_rel R h.expr.refl h.expr.trans
        (fun a (p, _, v) =>
          let a := f.expr.foldObjectPred a p
          if f.expr.shortCircuit a then a else f.expr.foldValueExpr a v)
        (fun a (p, _, v) => step_sc h (ExprFold.foldObjectPred_rel h.expr a p) (ExprFold.foldValueExpr_rel h.expr _ v)) _ enterCountersIf)
  | atNextEndStepUnlessPays cs _ u =>
    exact step_if h.expr.trans (foldCostSpec_rel h acc cs) (foldDestOwnerSpec_rel h _ u)
  | returnIfThenExileAtEndStep p _ u =>
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr acc p) (foldDestOwnerSpec_rel h _ u)
  | atNextUpkeep whose _ u =>
    exact step_if h.expr.trans (foldTurnOwnerSpec_rel h acc whose) (foldDestOwnerSpec_rel h _ u)
  | atOwnersNextDeclareAttackers _ _ _ => exact h.expr.refl acc
  | toZoneAtStep _ dest => exact foldDestZoneSpec_rel h acc dest

theorem foldExprCountRange_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (c : ExprCountRange) :
    R acc (f.foldExprCountRange acc c) := by
  cases c with
  | exact n | upTo n => exact ExprFold.foldValueExpr_rel h.expr acc n
  | between lo hi =>
    exact step_if h.expr.trans (ExprFold.foldValueExpr_rel h.expr acc lo) (ExprFold.foldValueExpr_rel h.expr _ hi)
  | anyNumber => exact h.expr.refl acc

theorem foldMoveChoiceSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (c : MoveChoiceSpec) :
    R acc (f.foldMoveChoiceSpec acc c) := by
  unfold foldMoveChoiceSpec
  have h1 := step_sc h (foldDestOwnerSpec_rel h acc c.chooser) (foldExprCountRange_rel h _ c.count)
  have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ c.filter?)
  have h3 := h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (foldGroupTargetConstraint_rel h) _ c.groupConstraint?)
  exact h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ c.unlessMatching?)

theorem foldMoveMods_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (m : MoveMods) :
    R acc (f.foldMoveMods acc m) := by
  unfold foldMoveMods
  have h0 := f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) acc m.attackingPlayer?
  have h1 := h.expr.trans _ _ _ h0 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ m.attachTo?)
  have h1b := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) _ m.attachToPlayer?)
  have h2 := h.expr.trans _ _ _ h1b (f.expr.foldArray_rel R h.expr.refl h.expr.trans (fun a (_, v) => f.expr.foldValueExpr a v)
    (fun a (_, v) => ExprFold.foldValueExpr_rel h.expr a v) _ m.enterCounters)
  have h3 := h.expr.trans _ _ _ h2 (f.expr.foldArray_rel R h.expr.refl h.expr.trans
    (fun a (p, _, v) =>
      let a := f.expr.foldObjectPred a p
      if f.expr.shortCircuit a then a else f.expr.foldValueExpr a v)
    (fun a (p, _, v) => step_sc h (ExprFold.foldObjectPred_rel h.expr a p) (ExprFold.foldValueExpr_rel h.expr _ v)) _ m.enterCountersIf)
  have h4 := h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (foldDelayedReturnSpec_rel h) _ m.delayedReturn?)
  have h5 := h.expr.trans _ _ _ h4 (f.expr.foldOption_rel R h.expr.refl _ (foldGrantPlayPermSpec_rel h) _ m.grantPlayPerm?)
  have h6 := h.expr.trans _ _ _ h5 (f.expr.foldOption_rel R h.expr.refl _ (foldMoveChoiceSpec_rel h) _ m.choice?)
  have h7 := h.expr.trans _ _ _ h6 (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) _ m.enterKeywords)
  have h7b := h.expr.trans _ _ _ h7 (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) _ m.enterKeywordsUntilEot)
  have h8 := h.expr.trans _ _ _ h7b (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ m.enterTappedAndAttackingIf?)
  have h9 := h.expr.trans _ _ _ h8 (f.expr.foldOption_rel R h.expr.refl _ (foldTargetSlot_rel h) _ m.enterAsEnchant?)
  have h10 := h.expr.trans _ _ _ h9 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ m.blocking?)
  have h11 := h.expr.trans _ _ _ h10 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ m.exileUntilLeaves?)
  exact h.expr.trans _ _ _ h11 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ m.hauntTarget?)

theorem foldDelayedTokenAction_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (d : DelayedTokenAction) :
    R acc (f.foldDelayedTokenAction acc d) := by
  cases d with
  | sacrificeAtEndStep | sacrificeAtYourEndStep | sacrificeAtNextUpkeep | destroyAtEndStep | exileAtEndStep | exileAtEndOfCombat | sacrificeAtEndOfCombat
  | exileWhenSourceLeaves => exact h.expr.refl acc
  | sacrificeAtEndStepUnless c | exileAtEndStepUnless c => exact ExprFold.foldCondition_rel h.expr acc c

theorem foldEnterMods_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (m : EnterMods) :
    R acc (f.foldEnterMods acc m) := by
  unfold foldEnterMods
  have h1 := f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) acc m.attackingPlayer?
  have h1b := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) _ m.mustAttackPlayer?)
  have h1c := h.expr.trans _ _ _ h1b (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ m.linkObjects?)
  have h2 := h.expr.trans _ _ _ h1c (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ m.attachTo?)
  have h3 := h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) _ m.attachToPlayer?)
  have h4 := h.expr.trans _ _ _ h3 (f.expr.foldArray_rel R h.expr.refl h.expr.trans (fun a (_, v) => f.expr.foldValueExpr a v)
    (fun a (_, v) => ExprFold.foldValueExpr_rel h.expr a v) _ m.counters)
  have h5 := h.expr.trans _ _ _ h4 (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) _ m.grantKeywordsUntilEot)
  have h6 := h.expr.trans _ _ _ h5 (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) _ m.grantKeywordsIndefinite)
  have h6b := h.expr.trans _ _ _ h6 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ m.blocking?)
  exact h.expr.trans _ _ _ h6b (f.expr.foldOption_rel R h.expr.refl _ (foldDelayedTokenAction_rel h) _ m.delayedAction?)

theorem foldRecipientExpr_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : RecipientExpr) :
    R acc (f.foldRecipientExpr acc r) := by
  unfold foldRecipientExpr
  apply step_if h.expr.trans (h.onRecipientExpr r acc)
  cases r with
  | objects o | defendingTargetOf o => exact ExprFold.foldObjectExpr_rel h.expr _ o
  | players p | playerOrControlledPlaneswalker p => exact ExprFold.foldPlayerExpr_rel h.expr _ p
  | both o p => exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr _ o) (ExprFold.foldPlayerExpr_rel h.expr _ p)
  | targetSlot _ | allTargets | chosenCreatureOrPlayer => exact h.expr.refl _

theorem foldDamageOp_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : DamageOp) :
    R acc (f.foldDamageOp acc op) := by
  cases op with
  | deal src to amt _ =>
    have h1 := step_sc h (ExprFold.foldObjectExpr_rel h.expr acc src) (foldRecipientExpr_rel h _ to)
    exact step_if h.expr.trans h1 (ExprFold.foldValueExpr_rel h.expr _ amt)
  | dealConditional src branches =>
    refine step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc src) ?_
    exact f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (fun a (c, to, amt) => by
      have h1 := step_sc h (ExprFold.foldCondition_rel h.expr a c) (foldRecipientExpr_rel h _ to)
      exact step_if h.expr.trans h1 (ExprFold.foldValueExpr_rel h.expr _ amt)) _ branches
  | fight a b _ | pairFights a b =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc a) (ExprFold.foldObjectExpr_rel h.expr _ b)
  | eachDealsPowerTo srcs to =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc srcs) (foldRecipientExpr_rel h _ to)
  | dealDividedAtResolution src ch cands amt =>
    have h1 := step_sc h (ExprFold.foldObjectExpr_rel h.expr acc src) (ExprFold.foldPlayerExpr_rel h.expr _ ch)
    have h2 := step_sc h h1 (ExprFold.foldObjectExpr_rel h.expr _ cands)
    exact step_if h.expr.trans h2 (ExprFold.foldValueExpr_rel h.expr _ amt)

theorem foldLifeOp_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : LifeOp) :
    R acc (f.foldLifeOp acc op) := by
  cases op with
  | gain w a | lose w a | set w a =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldValueExpr_rel h.expr _ a)
  | exchangeWithToughness w o =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldObjectExpr_rel h.expr _ o)
  | exchangePlayers a b =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc a) (ExprFold.foldPlayerExpr_rel h.expr _ b)
  | redistribute => exact h.expr.refl acc

theorem foldCounterModifyMode_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (m : CounterModifyMode) :
    R acc (f.foldCounterModifyMode acc m) := by
  cases m with
  | put _ c _ | distribute _ c _ => exact ExprFold.foldValueExpr_rel h.expr acc c
  | remove _ c => exact foldExprCountRange_rel h acc c
  | moveAll src _ | moveOne src _ | moveAnyOne src | moveAnyNumber src _ _
  | moveOneOfEachMissingKind src | copyFromLki src | copyMissingKeywords src =>
    exact ExprFold.foldObjectExpr_rel h.expr acc src
  | moveCount src _ c =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc src) (ExprFold.foldValueExpr_rel h.expr _ c)
  | removeAnyAmong _ maxC? =>
    exact f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) acc maxC?
  | double _ | putAnotherOfChosen | putEventCounters _ | putChoiceOf _ => exact h.expr.refl acc

theorem foldPermanentOp_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : PermanentOp) :
    R acc (f.foldPermanentOp acc op) := by
  cases op with
  | setTapped o _ ch? | assimilate o ch? _ | turnFaceUp o ch? =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectExpr_rel h.expr acc o)
      (f.expr.foldOption_rel R h.expr.refl _ (foldMoveChoiceSpec_rel h) _ ch?)
  | modifyCounters m o ch? =>
    have h1 := step_sc h (foldCounterModifyMode_rel h acc m) (ExprFold.foldObjectExpr_rel h.expr _ o)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (foldMoveChoiceSpec_rel h) _ ch?)
  | attach a b _ =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc a) (ExprFold.foldObjectExpr_rel h.expr _ b)
  | unattach o => exact ExprFold.foldObjectExpr_rel h.expr acc o
  | meld p _ _ _ => exact ExprFold.foldObjectPred_rel h.expr acc p
  | attachToPlayer a w =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc a) (ExprFold.foldPlayerExpr_rel h.expr _ w)
  | transform o | turnFaceDown o _ | setDesignation o _ _ | reselectAttackTarget o _
  | removeFromCombat o | noteActivationManaType o | regenerate o | detain o | evolve o | train o | mentor o | tapOrUntap o
  | phaseIn o | chooseCounterModify o _ _ _ =>
    exact ExprFold.foldObjectExpr_rel h.expr acc o
  | setAttackTarget a p | setAttacking a p =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc a) (ExprFold.foldPlayerExpr_rel h.expr _ p)
  | phaseOut o p? _ =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectExpr_rel h.expr acc o)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) _ p?)
  | shareKeywords fromSc toObjs _ dur =>
    have h1 := step_sc h (ExprFold.foldObjectFilter_rel h.expr acc fromSc) (ExprFold.foldObjectExpr_rel h.expr _ toObjs)
    exact step_if h.expr.trans h1 (ExprFold.foldDurationExpr_rel h.expr _ dur)
  | monstrosity o n | earthbend o n | endure o n =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc o) (ExprFold.foldValueExpr_rel h.expr _ n)
  | putCounterPerColor pred _ _ => exact ExprFold.foldObjectPred_rel h.expr acc pred
  | cumulativeUpkeep cs => exact foldCostSpec_rel h acc cs
  | exploit | removeAllCountersFromTarget _ => exact h.expr.refl acc
  | removeCountersFromTarget _ _ cnt => exact foldExprCountRange_rel h acc cnt
  | pairSoulbond subj? =>
    exact f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) acc subj?
  | indicate o | writeTypeToBuddyList o | swapEquipmentWithHand o | swapAuraWithHand o
  | changeRoomDoor o _ | revealAndMayTurnFaceUp o _ | moveAuraToAnotherSameController o =>
    exact ExprFold.foldObjectExpr_rel h.expr acc o
  | spellEntersWithCounters o _ cnt? | healDamage o cnt? _ =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectExpr_rel h.expr acc o)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ cnt?)
  | exert o actor? =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectExpr_rel h.expr acc o)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) _ actor?)
  | becomeBlockedBy a b | hostAtRealm a b =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc a) (ExprFold.foldObjectExpr_rel h.expr _ b)

theorem foldInspectSource_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (s : InspectSource) :
    R acc (f.foldInspectSource acc s) := by
  cases s with
  | topCards w c _ | millCards w c | exileUntilTotalMv w c =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldValueExpr_rel h.expr _ c)
  | revealUntil w p c _ =>
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
    exact step_if h.expr.trans h1 (ExprFold.foldValueExpr_rel h.expr _ c)
  | allButBottom w | exileAsManyAsYouChoose w | outsideTheGame w _ => exact ExprFold.foldPlayerExpr_rel h.expr acc w
  | revealSideboardRandomUntil w p =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)

theorem foldInspectAction_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (a : InspectAction) :
    R acc (f.foldInspectAction acc a) := by
  cases a with
  | takeMatching flt cnt dest mods _ _ sec? split? gc? eqTo? altDest? _ =>
    have h1 := step_sc h (ExprFold.foldObjectPred_rel h.expr acc flt) (foldExprCountRange_rel h _ cnt)
    have h2 := step_sc h h1 (foldDestZoneSpec_rel h _ dest)
    have h3 := step_sc h h2 (foldMoveMods_rel h _ mods)
    have h4 := h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl
      (fun a (p2, c2, d2, m2) =>
        let a := f.expr.foldObjectPred a p2
        let a := if f.expr.shortCircuit a then a else f.foldExprCountRange a c2
        let a := if f.expr.shortCircuit a then a else f.foldDestZoneSpec a d2
        if f.expr.shortCircuit a then a else f.foldMoveMods a m2)
      (fun a (p2, c2, d2, m2) =>
        have ha1 := step_sc h (ExprFold.foldObjectPred_rel h.expr a p2) (foldExprCountRange_rel h _ c2)
        have ha2 := step_sc h ha1 (foldDestZoneSpec_rel h _ d2)
        step_sc h ha2 (foldMoveMods_rel h _ m2)) _ sec?)
    have h5 := h.expr.trans _ _ _ h4 (f.expr.foldOption_rel R h.expr.refl
      (fun a (sp, sd, sm) =>
        let a := f.expr.foldObjectPred a sp
        let a := if f.expr.shortCircuit a then a else f.foldDestZoneSpec a sd
        if f.expr.shortCircuit a then a else f.foldMoveMods a sm)
      (fun a (sp, sd, sm) =>
        have hs1 := step_sc h (ExprFold.foldObjectPred_rel h.expr a sp) (foldDestZoneSpec_rel h _ sd)
        step_sc h hs1 (foldMoveMods_rel h _ sm)) _ split?)
    have h6 := h.expr.trans _ _ _ h5 (f.expr.foldOption_rel R h.expr.refl _ (foldGroupTargetConstraint_rel h) _ gc?)
    have h7 := h.expr.trans _ _ _ h6 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ eqTo?)
    exact h.expr.trans _ _ _ h7 (f.expr.foldOption_rel R h.expr.refl
      (fun a (ac, ad, am) =>
        let a := f.expr.foldCondition a ac
        let a := if f.expr.shortCircuit a then a else f.foldDestZoneSpec a ad
        if f.expr.shortCircuit a then a else f.foldMoveMods a am)
      (fun a (ac, ad, am) =>
        have ha1 := step_sc h (ExprFold.foldCondition_rel h.expr a ac) (foldDestZoneSpec_rel h _ ad)
        step_sc h ha1 (foldMoveMods_rel h _ am)) _ altDest?)
  | sequentialPicks picks _ =>
    exact f.expr.foldArray_rel R h.expr.refl h.expr.trans _
      (fun a (d, m) => step_sc h (foldDestZoneSpec_rel h a d) (foldMoveMods_rel h _ m)) acc picks
  | splitIntoPiles sp ch _ d1 d2 _ =>
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc sp) (ExprFold.foldPlayerExpr_rel h.expr _ ch)
    have h2 := step_sc h h1 (foldDestZoneSpec_rel h _ d1)
    exact step_if h.expr.trans h2 (foldDestZoneSpec_rel h _ d2)
  | faceDownFaceUpPiles cnt ch cd perm rd =>
    have h1 := step_sc h (ExprFold.foldValueExpr_rel h.expr acc cnt) (ExprFold.foldPlayerExpr_rel h.expr _ ch)
    have h2 := step_sc h h1 (foldDestZoneSpec_rel h _ cd)
    have h3 := step_sc h h2 (foldGrantPlayPermSpec_rel h _ perm)
    exact step_if h.expr.trans h3 (foldDestZoneSpec_rel h _ rd)
  | excludeOneThenCast ch perm =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc ch) (foldGrantPlayPermSpec_rel h _ perm)
  | exileOnePerControlledColor perm => exact foldGrantPlayPermSpec_rel h acc perm
  | takeOnePerCardType dest onlyTypesOf? =>
    exact h.expr.trans _ _ _ (foldDestZoneSpec_rel h acc dest)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ onlyTypesOf?)
  | takeOnePerExactColorPair dest => exact foldDestZoneSpec_rel h acc dest
  | distributeEachOpponent dest mods =>
    exact step_if h.expr.trans (foldDestZoneSpec_rel h acc dest) (foldMoveMods_rel h _ mods)
  | moveAll dest mods flt =>
    have h1 := step_sc h (foldDestZoneSpec_rel h acc dest) (foldMoveMods_rel h _ mods)
    exact step_if h.expr.trans h1 (ExprFold.foldObjectPred_rel h.expr _ flt)
  | none => exact h.expr.refl acc

theorem foldInspectLibrarySpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (s : InspectLibrarySpec) :
    R acc (f.foldInspectLibrarySpec acc s) := by
  unfold foldInspectLibrarySpec
  have h1 := step_sc h (foldInspectSource_rel h acc s.source) (foldInspectAction_rel h _ s.action)
  exact step_if h.expr.trans h1 (ExprFold.foldPlayerExpr_rel h.expr _ s.chooser)

theorem foldSearchLibrarySpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (s : SearchLibrarySpec) :
    R acc (f.foldSearchLibrarySpec acc s) := by
  unfold foldSearchLibrarySpec
  have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc s.searcher) (ExprFold.foldZoneSetSpec_rel h.expr _ s.zones)
  have h2 := step_sc h h1 (ExprFold.foldObjectPred_rel h.expr _ s.filter)
  have h3 := step_sc h h2 (foldExprCountRange_rel h _ s.count)
  have h4 := h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (foldGroupTargetConstraint_rel h) _ s.groupConstraint?)
  have h5 := step_sc h h4 (foldDestZoneSpec_rel h _ s.dest)
  have h6 := step_sc h h5 (foldMoveMods_rel h _ s.mods)
  have h7 := h.expr.trans _ _ _ h6 (f.expr.foldOption_rel R h.expr.refl
    (fun a (d, m) =>
      let a := f.foldDestZoneSpec a d
      if f.expr.shortCircuit a then a else f.foldMoveMods a m)
    (fun a (d, m) => step_sc h (foldDestZoneSpec_rel h a d) (foldMoveMods_rel h _ m)) _ s.secondDest?)
  have h8 := h.expr.trans _ _ _ h7 (f.expr.foldOption_rel R h.expr.refl
    (fun a (d, m) =>
      let a := f.foldDestZoneSpec a d
      if f.expr.shortCircuit a then a else f.foldMoveMods a m)
    (fun a (d, m) => step_sc h (foldDestZoneSpec_rel h a d) (foldMoveMods_rel h _ m)) _ s.altDest?)
  have h8b := h.expr.trans _ _ _ h8 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ s.altDestIf?)
  have h9 := h.expr.trans _ _ _ h8b (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ s.untapIf?)
  have h10 := h.expr.trans _ _ _ h9 (f.expr.foldOption_rel R h.expr.refl
    (fun a (w, _) => f.expr.foldPlayerExpr a w)
    (fun a (w, _) => ExprFold.foldPlayerExpr_rel h.expr a w) _ s.oppChooseToHand?)
  have h11 := h.expr.trans _ _ _ h10 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ s.alsoPutToDest?)
  have h12 := h.expr.trans _ _ _ h11 (f.expr.foldOption_rel R h.expr.refl
    (fun a (cond, pred, d, m) =>
      let a := f.expr.foldCondition a cond
      let a := if f.expr.shortCircuit a then a else f.expr.foldObjectPred a pred
      let a := if f.expr.shortCircuit a then a else f.foldDestZoneSpec a d
      if f.expr.shortCircuit a then a else f.foldMoveMods a m)
    (fun a (cond, pred, d, m) =>
      have hc1 := step_sc h (ExprFold.foldCondition_rel h.expr a cond) (ExprFold.foldObjectPred_rel h.expr _ pred)
      have hc2 := step_sc h hc1 (foldDestZoneSpec_rel h _ d)
      step_sc h hc2 (foldMoveMods_rel h _ m)) _ s.conditionalDest?)
  have h13 := h.expr.trans _ _ _ h12 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ s.secondFilter?)
  have h14 := h.expr.trans _ _ _ h13 (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (ExprFold.foldObjectPred_rel h.expr) _ s.extraFilters)
  have h15 := h.expr.trans _ _ _ h14 (f.expr.foldOption_rel R h.expr.refl
    (fun a (d, m) =>
      let a := f.foldDestZoneSpec a d
      if f.expr.shortCircuit a then a else f.foldMoveMods a m)
    (fun a (d, m) => step_sc h (foldDestZoneSpec_rel h a d) (foldMoveMods_rel h _ m)) _ s.oppChooseDest?)
  exact step_if h.expr.trans h15 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ s.attachToMatching?)

theorem foldResolutionChoiceKind_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (k : ResolutionChoiceKind) :
    R acc (f.foldResolutionChoiceKind acc k) := by
  cases k with
  | keyword ks r? _ =>
    exact h.expr.trans _ _ _
      (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) acc ks)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ r?)
  | opponentAtRandom pred | playerAtRandom pred => exact ExprFold.foldPlayerPred_rel h.expr acc pred
  | creatureType _ | color | colorOrColorless | oddOrEven | playerWithMostLife | cardName | landCardName | creatureCardName _ | opponent | player | numberRange _ _ | nonbasicLandType | basicLandType | cardType _ | twoPlayers | landOrNonland | planeswalkerType | leftOrRight => exact h.expr.refl acc

theorem foldPlayerOp_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : PlayerOp) :
    R acc (f.foldPlayerOp acc op) := by
  cases op with
  | drawCards w a _ _ | scry w a | surveil w a | fateseal w a | timeTravel w a | learn w a | amass w _ a | discover w a
  | giveCounters w _ a | rollDie w _ a | flipCoin w a _ | blight w a | bolster w a =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldValueExpr_rel h.expr _ a)
  | chooseObjects ch o cnt _ _ _ =>
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc ch) (ExprFold.foldObjectExpr_rel h.expr _ o)
    exact step_if h.expr.trans h1 (foldExprCountRange_rel h _ cnt)
  | chooseOnePerPlayerThenSacrificeUnshared ch p =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc ch) (ExprFold.foldObjectPred_rel h.expr _ p)
  | chooseOnePerSubtype ch _ pool =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc ch) (ExprFold.foldObjectFilter_rel h.expr _ pool)
  | eachOpponentChoosesDistinctToBattlefield zs flt =>
    exact step_if h.expr.trans (ExprFold.foldZoneSetSpec_rel h.expr acc zs) (ExprFold.foldObjectPred_rel h.expr _ flt)
  | eachMayDiscardHandAndDraw _ _ | resolveRadiation | rollPlanarDie | planeswalkRevealPlanes _ _ _ => exact h.expr.refl acc
  | secretNumberMatch opp _ _ | drawThenDiscardCompareMv opp => exact ExprFold.foldPlayerExpr_rel h.expr acc opp
  | flipCoinForEach objs _ => exact ExprFold.foldObjectExpr_rel h.expr acc objs
  | clash w opp =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldPlayerExpr_rel h.expr _ opp)
  | secretNumberBid pf => exact ExprFold.foldPlayerFilter_rel h.expr acc pf
  | emptyManaPool w to? =>
    exact h.expr.trans _ _ _ (ExprFold.foldPlayerExpr_rel h.expr acc w)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) _ to?)
  | removeCounters w _ | doubleCounters w _ | mutualTopCardRevealLifeLoss w | modifySpeed w _ _ =>
    exact ExprFold.foldPlayerExpr_rel h.expr acc w
  | inspectLibrary s => exact foldInspectLibrarySpec_rel h acc s
  | searchLibrary s => exact foldSearchLibrarySpec_rel h acc s
  | reveal w o cnt? _ _ =>
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldObjectExpr_rel h.expr _ o)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (foldExprCountRange_rel h) _ cnt?)
  | shuffle w | temptWithRing w => exact ExprFold.foldPlayerExpr_rel h.expr acc w
  | addMana w spec =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc w) (foldManaProductionSpec_rel h _ spec)
  | proliferate w t tgt? =>
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldValueExpr_rel h.expr _ t)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ tgt?)
  | explore o times =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc o) (ExprFold.foldValueExpr_rel h.expr _ times)
  | airbend o => exact ExprFold.foldObjectExpr_rel h.expr acc o
  | chooseSubsetTotalPowerThenSacrificeRest _ => exact h.expr.refl acc
  | choosePartyThenSacrificeRest who => exact ExprFold.foldPlayerExpr_rel h.expr acc who
  | eachPlayerChoosesThenExile flt _ _ _ _ _ _ _ => exact ExprFold.foldObjectPred_rel h.expr acc flt
  | willOfTheCouncilExile flt _ _ _ zones dest? =>
    have h1 := step_sc h (ExprFold.foldObjectPred_rel h.expr acc flt) (ExprFold.foldZoneSetSpec_rel h.expr _ zones)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (foldDestZoneSpec_rel h) _ dest?)
  | chooseLinkedObject src flt =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc src) (ExprFold.foldObjectPred_rel h.expr _ flt)
  | connive o a =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc o) (ExprFold.foldValueExpr_rel h.expr _ a)
  | empowerPlaneswalker _ a => exact ExprFold.foldValueExpr_rel h.expr acc a
  | setStatus w _ c? =>
    exact h.expr.trans _ _ _ (ExprFold.foldPlayerExpr_rel h.expr acc w)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ c?)
  | choose w k =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc w) (foldResolutionChoiceKind_rel h _ k)
  | discardHandThenDrawDelta pf _ => exact ExprFold.foldPlayerFilter_rel h.expr acc pf
  | chooseUpToThenSacrificeRest flt _ _ destFlt? =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectPred_rel h.expr acc flt)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ destFlt?)
  | exileAndCloakPile obj cnt _ =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc obj) (ExprFold.foldValueExpr_rel h.expr _ cnt)
  | eachDiscardOrSacrifice players cardPred permPred =>
    have h1 := f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (ExprFold.foldPlayerExpr_rel h.expr) acc players
    have h2 := step_sc h h1 (ExprFold.foldObjectPred_rel h.expr _ cardPred)
    exact step_if h.expr.trans h2 (ExprFold.foldObjectPred_rel h.expr _ permPred)
  | separatePermanentsAndSacrificePile victim splitter =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc victim) (ExprFold.foldPlayerExpr_rel h.expr _ splitter)
  | anyOpponentMayTakeDamage src amt =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc src) (ExprFold.foldValueExpr_rel h.expr _ amt)
  | revealTopOpponentMayMillForDamage src who =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc src) (ExprFold.foldPlayerExpr_rel h.expr _ who)
  | anyOpponentMaySacrifice pred => exact ExprFold.foldObjectPred_rel h.expr acc pred
  | manifestDread w n =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldValueExpr_rel h.expr _ n)
  | opponentPicksOneOfTwoTargets amt =>
    exact ExprFold.foldValueExpr_rel h.expr acc amt
  | eachMayDiscardOrSacrifice pf cardPred permPred =>
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc pf) (ExprFold.foldObjectPred_rel h.expr _ cardPred)
    exact step_if h.expr.trans h1 (ExprFold.foldObjectPred_rel h.expr _ permPred)
  | killingWave sc x =>
    exact step_if h.expr.trans (ExprFold.foldObjectFilter_rel h.expr acc sc) (ExprFold.foldValueExpr_rel h.expr _ x)
  | limDulsVault w _ _ | mergeTopTwoIntoMdfcToHand w => exact ExprFold.foldPlayerExpr_rel h.expr acc w
  | parley _ _ _ | eachPlayerMayDrawThenGainLife _ _ => exact h.expr.refl acc
  | temptingOfferSearch flt dest mods =>
    have h1 := step_sc h (ExprFold.foldObjectPred_rel h.expr acc flt) (foldDestZoneSpec_rel h _ dest)
    exact step_if h.expr.trans h1 (foldMoveMods_rel h _ mods)
  | crossOutDigitAndCheckWin o | putOnePerCardTypeFromHand o => exact ExprFold.foldObjectExpr_rel h.expr acc o
  | eachMayExileHandAndDraw cnt => exact ExprFold.foldValueExpr_rel h.expr acc cnt
  | revealHandOrTopAndPut w p =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
  | eachMayShuffleHandGraveyardDraw _ => exact h.expr.refl acc
  | eachDiscardThenDrawIfNot w p =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
  | planeswalk | chooseRandomDigits _ | passTheBall | schemeAction _ | selectiveObliteration
  | secretChooseSubtype _ | secretChooseOpponent | secretCouncilVoteOtherPlayer _ _
  | secretBinaryChoiceDamage _ _ _ => exact h.expr.refl acc
  | eachPlayerMayPutCounters _ cnt _ _ => exact ExprFold.foldValueExpr_rel h.expr acc cnt
  | eachExilesCardOrPermanent pf cp pp =>
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc pf) (ExprFold.foldObjectPred_rel h.expr _ cp)
    exact step_if h.expr.trans h1 (ExprFold.foldObjectPred_rel h.expr _ pp)
  | collectEvidence who amt? _ =>
    exact h.expr.trans _ _ _ (ExprFold.foldPlayerExpr_rel h.expr acc who)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ amt?)
  | noteUnusedCreatureType src => exact ExprFold.foldObjectExpr_rel h.expr acc src
  | opponentGuessesTopCardKind who => exact ExprFold.foldPlayerExpr_rel h.expr acc who
  | secretCouncilVotePlayer | eachPlayerReturnsFromGraveyard _ => exact h.expr.refl acc
  | secretCouncilVotePermanentCounters pred _ _ =>
    exact ExprFold.foldObjectPred_rel h.expr acc pred
  | eachOpponentChoosesPermanent pred who =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectPred_rel h.expr acc pred) (ExprFold.foldPlayerExpr_rel h.expr _ who)
  | eachOpponentExilesGreatestPower cond? =>
    exact f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) acc cond?
  | exileHandWithMvSuspend who cardPred _ =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc who) (ExprFold.foldObjectPred_rel h.expr _ cardPred)
  | chooseNamedAnchor who _ _ => exact ExprFold.foldPlayerExpr_rel h.expr acc who
  | mayCastWithSuspendCostFromHand | seventhDoctorGuess | toymakersTrapGuess
  | eachPlayerMayDrawNoAttackNextTurn | secretVoteCount _ _ | chaosEnsues
  | eachPlayerCopiesLeftCreature _ | humanTimeLordMetaCrisis
  | eachPlayerChoosesCreatureType | joinForcesPayMana => exact h.expr.refl acc
  | eachExileUntilNonlandAndCast who => exact ExprFold.foldPlayerExpr_rel h.expr acc who
  | revealHandChooseAndGraveyardExile who hp gp =>
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc who) (ExprFold.foldObjectPred_rel h.expr _ hp)
    exact step_if h.expr.trans h1 (ExprFold.foldObjectPred_rel h.expr _ gp)
  | twoFaceDownPilesTurnOneUp _ ch d1 d2 =>
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc ch) (foldDestZoneSpec_rel h _ d1)
    exact step_if h.expr.trans h1 (foldDestZoneSpec_rel h _ d2)
  | eachRevealCountPutRest cp pp rd =>
    have h1 := step_sc h (ExprFold.foldObjectPred_rel h.expr acc cp) (ExprFold.foldObjectPred_rel h.expr _ pp)
    exact step_if h.expr.trans h1 (foldDestZoneSpec_rel h _ rd)

theorem foldTurnOp_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : TurnOp) :
    R acc (f.foldTurnOp acc op) := by
  cases op with
  | extraTurn w r? _ c =>
    have h1 := h.expr.trans _ _ _ (ExprFold.foldPlayerExpr_rel h.expr acc w)
      (f.expr.foldOption_rel R h.expr.refl _ (foldRuleModification_rel h) _ r?)
    exact step_if h.expr.trans h1 (ExprFold.foldValueExpr_rel h.expr _ c)
  | skipTurns w c =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldValueExpr_rel h.expr _ c)
  | skipPhaseNextTurn w _ => exact ExprFold.foldPlayerExpr_rel h.expr acc w
  | extraPhase _ _ _ _ _ ap? _ =>
    exact f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) acc ap?
  | extraStep _ _ cnt _ => exact ExprFold.foldValueExpr_rel h.expr acc cnt
  | endPhase _ | endTurn | reverseTurnOrder => exact h.expr.refl acc
  | restartGame ke? eu? =>
    exact h.expr.trans _ _ _ (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) acc ke?)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) _ eu?)

theorem foldStackOp_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : StackOp) :
    R acc (f.foldStackOp acc op) := by
  cases op with
  | counterStack o _ _ matchPred? _ _ _ _ _ =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectExpr_rel h.expr acc o)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ matchPred?)
  | chooseNewTargets o _ ft? =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectExpr_rel h.expr acc o)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ ft?)
  | demonstrateCopy o =>
    exact ExprFold.foldObjectExpr_rel h.expr acc o
  | copyStackObject o c _ copier? _ _ em? fOlt? _ kws ft? _ =>
    have h1 := step_sc h (ExprFold.foldObjectExpr_rel h.expr acc o) (ExprFold.foldValueExpr_rel h.expr _ c)
    have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) _ copier?)
    have h3 := h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (foldEnterMods_rel h) _ em?)
    have h4 := h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectFilter_rel h.expr) _ fOlt?)
    have h5 := h.expr.trans _ _ _ h4 (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) _ kws)
    exact h.expr.trans _ _ _ h5 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ ft?)
  | setChosenX o c =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc o) (ExprFold.foldValueExpr_rel h.expr _ c)
  | mayCastOrPlay o p =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc o) (foldGrantPlayPermSpec_rel h _ p)
  | createNamedCopyAndMayCast _ _ _ _ | copyAllSpellsThenOtherAbilities => exact h.expr.refl acc
  | copySagaChapter o _ | temptingOfferCopySpell o => exact ExprFold.foldObjectExpr_rel h.expr acc o
  | copyForEachChosenTarget sp pred cost =>
    have h1 := step_sc h (ExprFold.foldObjectExpr_rel h.expr acc sp) (ExprFold.foldObjectPred_rel h.expr _ pred)
    exact step_if h.expr.trans h1 (foldCostSpec_rel h _ cost)

theorem foldForEachSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (fe : ForEachSpec) :
    R acc (f.foldForEachSpec acc fe) := by
  cases fe with
  | eachPlayer pf _ => exact ExprFold.foldPlayerFilter_rel h.expr acc pf
  | eachObject o => exact ExprFold.foldObjectExpr_rel h.expr acc o
  | chosenObjects ch o cnt =>
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc ch) (ExprFold.foldObjectExpr_rel h.expr _ o)
    exact step_if h.expr.trans h1 (foldExprCountRange_rel h _ cnt)
  | eachTargetSlot => exact h.expr.refl acc
  | repeatTimes c => exact ExprFold.foldValueExpr_rel h.expr acc c

private theorem foldCopyModificationLeaf_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (cm : CopyModification) :
    R acc (f.foldCopyModificationLeaf acc cm) := by
  cases cm with
  | addKeywords ks => exact f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) acc ks
  | addKeywordIfMissing _ kw => exact foldKeywordAbility_rel h acc kw
  | _ => exact h.expr.refl acc

private theorem foldStaticReplacementSpecLeaf_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (sr : StaticReplacementSpec) :
    R acc (f.foldStaticReplacementSpecLeaf acc sr) := by
  cases sr with
  | entersTapped subj c? =>
    exact h.expr.trans _ _ _ (foldStaticSubject_rel h acc subj)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ c?)
  | entersTappedUnlessPay cs cond? =>
    exact h.expr.trans _ _ _ (foldCostSpec_rel h acc cs)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ cond?)
  | entersUntapped sc | entersTappedAndAttacking sc | saveFromDestroyRemoveCounters sc _ =>
    exact ExprFold.foldObjectFilter_rel h.expr acc sc
  | entersWithAddedSubtypes sc _ counters? =>
    exact step_if h.expr.trans (ExprFold.foldObjectFilter_rel h.expr acc sc)
      (f.expr.foldOption_rel R h.expr.refl _
        (fun a ⟨_, cnt, _⟩ => ExprFold.foldValueExpr_rel h.expr a cnt) _ counters?)
  | asEntersMayBounceForCounters sc _ cnt =>
    exact step_if h.expr.trans (ExprFold.foldObjectFilter_rel h.expr acc sc) (ExprFold.foldValueExpr_rel h.expr _ cnt)
  | entersBackFaceUp subj =>
    exact foldStaticSubject_rel h acc subj
  | entersWithCounters subj _ cnt _ =>
    exact step_if h.expr.trans (foldStaticSubject_rel h acc subj) (ExprFold.foldValueExpr_rel h.expr _ cnt)
  | multiplyTokens w _ _ tp? =>
    exact h.expr.trans _ _ _ (ExprFold.foldPlayerFilter_rel h.expr acc w)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ tp?)
  | extraDraw w _ _ _ _ | replaceMultiDraw w _ | unspentManaBecomesColorless w _
  | modifyLifeGain w _ _ | modifyLifeLoss w _ _ | replaceDrawWithRevealUntil w _
  | modifyMill w _ _ | discardToLibraryTop w _ _
  | winOnEmptyLibraryDraw w | skipEmptyLibraryDraw w | exileFoundWhileSearching w _ _ | skipExtraTurn w
  | modifyProliferate w _ | replaceLearnReturnSelf w _
  | replaceLifeLossWithLinkedShield w | replaceCoinFlipWithD20 w | replaceD20WithCoinFlip w
  | replaceTokensWithChosenCreatureCopy w _ _ _ | extraSurveil w _ _ =>
    exact ExprFold.foldPlayerFilter_rel h.expr acc w
  | preventHalfDamage rec _ => exact ExprFold.foldRecipientFilter_rel h.expr acc rec
  | replaceDamageWithCounters subj _ => exact foldStaticSubject_rel h acc subj
  | exileInsteadOfGraveyard w _ _ pred =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ pred)
  | redirectDraw fromW toW _ =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc fromW) (ExprFold.foldPlayerFilter_rel h.expr _ toW)
  | shuffleIntoLibraryInsteadOfGraveyard subj _ => exact foldStaticSubject_rel h acc subj
  | extraDrawOnConnive w sc _ =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectFilter_rel h.expr _ sc)
  | modifyCountersPut sc _ byP? _ _ _ _ _ =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectFilter_rel h.expr acc sc)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ byP?)
  | preventDamage subj amt? srcPred? _ _ _ _ _ _ _ _ _ =>
    have h1 := h.expr.trans _ _ _ (foldStaticSubject_rel h acc subj)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ amt?)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ srcPred?)
  | preventDamageToPlayer w amt? _ srcPred? _ _ _ _ _ _ _ =>
    have h1 := h.expr.trans _ _ _ (ExprFold.foldPlayerFilter_rel h.expr acc w)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ amt?)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ srcPred?)
  | redirectDamage fromRec toObj amt? =>
    have h1 := step_sc h (ExprFold.foldRecipientFilter_rel h.expr acc fromRec) (ExprFold.foldObjectExpr_rel h.expr _ toObj)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ amt?)
  | modifyDamage sc _ rec _ addAmt minAmt? _ =>
    have h1 := step_sc h (ExprFold.foldObjectFilter_rel h.expr acc sc) (ExprFold.foldRecipientFilter_rel h.expr _ rec)
    have h2 := step_sc h h1 (ExprFold.foldValueExpr_rel h.expr _ addAmt)
    exact h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ minAmt?)
  | healOtherDamageWhenDealt subj | preventCombatDamageToPlayerDrawHalf subj | preventCombatDamageToCreatureShuffle subj =>
    exact foldStaticSubject_rel h acc subj
  | exileSpellOnResolve spell _ _ _ _ _ => exact ExprFold.foldObjectExpr_rel h.expr acc spell
  | entersRemovingAllCounters sc _ _ | entersWithEachCounterKindOf sc => exact ExprFold.foldObjectFilter_rel h.expr acc sc
  | asEntersDiscardForKeywordCounters pred _ => exact ExprFold.foldObjectPred_rel h.expr acc pred
  | entersExilingCardsForCounters zs pred maxCnt _ _ _ =>
    have h1 := step_sc h (ExprFold.foldZoneSetSpec_rel h.expr acc zs) (ExprFold.foldObjectPred_rel h.expr _ pred)
    exact step_if h.expr.trans h1 (ExprFold.foldValueExpr_rel h.expr _ maxCnt)
  | multiplyTappedMana w _ sp? =>
    exact h.expr.trans _ _ _ (ExprFold.foldPlayerFilter_rel h.expr acc w)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ sp?)
  | modifyPlayerCounters w _ _ _ | capPlayerCountersOncePerTurn w _ _ | replacePayLifeWithExileTop w =>
    exact ExprFold.foldPlayerFilter_rel h.expr acc w
  | exileIfNotCast sc | asEntersExileTwoCopyAndCounters sc => exact ExprFold.foldObjectFilter_rel h.expr acc sc
  | replaceTappedMana p _ _ | preventDamageFrom p _ _ | asEntersExileAsBackFace _ p _ _ =>
    exact ExprFold.foldObjectPred_rel h.expr acc p
  | entersWithKeywords kws =>
    exact f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) acc kws
  | entersWithChosenCounter opts =>
    exact f.expr.foldArray_rel R h.expr.refl h.expr.trans (fun a (_, cnt) => f.expr.foldValueExpr a cnt)
      (fun a (_, cnt) => ExprFold.foldValueExpr_rel h.expr a cnt) acc opts
  | asEntersChoosePtAndKeyword opts =>
    exact f.expr.foldArray_rel R h.expr.refl h.expr.trans (fun a (_, _, kw) => f.foldKeywordAbility a kw)
      (fun a (_, _, kw) => foldKeywordAbility_rel h a kw) acc opts
  | entersUnderChosenOpponentControl => exact h.expr.refl acc
  | asTurnedFaceUpWithCounters _ cnt _ => exact ExprFold.foldValueExpr_rel h.expr acc cnt
  | replaceExploreDouble subj | replaceExploreScry subj _ => exact foldStaticSubject_rel h acc subj
  | asAttachedChooseCraftCard pred => exact ExprFold.foldObjectPred_rel h.expr acc pred
  | untapStepRemoveCounterInstead subj _ => exact foldStaticSubject_rel h acc subj
  | extraVillainousChoice w _ | planeswalkLookTopTwo w | rollPlanarDieExtraIgnore w => exact ExprFold.foldPlayerFilter_rel h.expr acc w
  | shuffleInsteadOfEnteringFromExile sc | keepOneLoyaltyOnFatalDamage sc => exact ExprFold.foldObjectFilter_rel h.expr acc sc
  | modifyScry w _ => exact ExprFold.foldPlayerFilter_rel h.expr acc w
  | redirectDamageFromSource src toP _ _ =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc src) (ExprFold.foldPlayerExpr_rel h.expr _ toP)
  | asAttachedChoose _ | planeswalkBecomesChaos => exact h.expr.refl acc
  | _ => exact h.expr.refl acc

private theorem foldInstructionLeaf_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (instr : Instruction) :
    R acc (f.foldInstructionLeaf acc instr) := by
  cases instr with
  | moveZone objs dest _ mods =>
    apply step_if h.expr.trans _ (foldMoveMods_rel h _ mods)
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc objs) (foldDestZoneSpec_rel h _ dest)
  | permanent op => exact foldPermanentOp_rel h acc op
  | damage op => exact foldDamageOp_rel h acc op
  | life op => exact foldLifeOp_rel h acc op
  | player op => exact foldPlayerOp_rel h acc op
  | turn op => exact foldTurnOp_rel h acc op
  | stack op => exact foldStackOp_rel h acc op
  | _ => exact h.expr.refl acc

private theorem foldContinuousModificationLeaf_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (cm : ContinuousModification) :
    R acc (f.foldContinuousModificationLeaf acc cm) := by
  cases cm with
  | grantKeywords ks | loseKeywords ks =>
    exact f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) acc ks
  | copyActivatedFrom src _ _ _ _ => exact ExprFold.foldObjectFilter_rel h.expr acc src
  | copyActivatedFromExpr src _ => exact ExprFold.foldObjectExpr_rel h.expr acc src
  | gainOtherAbilitiesOf src => exact ExprFold.foldObjectExpr_rel h.expr acc src
  | setEnchantRestriction sl => exact foldTargetSlot_rel h acc sl
  | setBasePT p? t? =>
    exact h.expr.trans _ _ _ (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) acc p?)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ t?)
  | modifyPT p t =>
    exact step_if h.expr.trans (ExprFold.foldValueExpr_rel h.expr acc p) (ExprFold.foldValueExpr_rel h.expr _ t)
  | gainControl who => exact ExprFold.foldPlayerExpr_rel h.expr acc who
  | exchangeControl o => exact ExprFold.foldObjectExpr_rel h.expr acc o
  | applyRule r => exact foldRuleModification_rel h acc r
  | setCreatureTypeFromStep v | setBasicLandTypeFromStep v => exact h.expr.onVar v acc
  | shareKeywordsFrom src _ => exact ExprFold.foldObjectExpr_rel h.expr acc src
  | replaceSubtypeText ft tt =>
    exact step_if h.expr.trans (ExprFold.foldSubtypeRef_rel h.expr acc ft) (ExprFold.foldSubtypeRef_rel h.expr _ tt)
  | grantEscapeEqualManaCost ec => exact foldCostSpec_rel h acc ec
  | _ => exact h.expr.refl acc

mutual

theorem foldGrantedAbility_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ga : GrantedAbility) :
    R acc (f.foldGrantedAbility acc ga) := by
  match ga with
  | .keyword kw => unfold foldGrantedAbility; exact foldKeywordAbility_rel h acc kw
  | .activated ab => unfold foldGrantedAbility; exact foldActivatedAbility_rel h acc ab
  | .triggered ab => unfold foldGrantedAbility; exact foldTriggeredAbility_rel h acc ab
  | .static sa => unfold foldGrantedAbility; exact foldStaticAbility_rel h acc sa
termination_by sizeOf ga

theorem foldCustomTokenSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (cs : CustomTokenSpec) :
    R acc (f.foldCustomTokenSpec acc cs) := by
  match cs with
  | ⟨nm, sup, ty, sub, col, power?, toughness?, loy, keywords, abilities⟩ =>
    unfold foldCustomTokenSpec
    have h1 := f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) acc power?
    have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ toughness?)
    have h3 := h.expr.trans _ _ _ h2 (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) _ keywords)
    exact h.expr.trans _ _ _ h3 (f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans abilities _ _ (fun a ga hga =>
      have : sizeOf ga < sizeOf (CustomTokenSpec.mk nm sup ty sub col power? toughness? loy keywords abilities) := by
        have := Array.sizeOf_lt_of_mem hga; simp; omega
      foldGrantedAbility_rel h a ga))
termination_by sizeOf cs

theorem foldCopyModification_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (cm : CopyModification) :
    R acc (f.foldCopyModification acc cm) := by
  unfold foldCopyModification
  split
  · rename_i abs
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans abs acc _ (fun a ga hga =>
      have : sizeOf ga < sizeOf (CopyModification.addAbilities abs) := by
        have := Array.sizeOf_lt_of_mem hga; simp only [CopyModification.addAbilities.sizeOf_spec]; omega
      foldGrantedAbility_rel h a ga)
  · exact foldCopyModificationLeaf_rel h acc _
termination_by sizeOf cm

theorem foldTokenSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ts : TokenSpec) :
    R acc (f.foldTokenSpec acc ts) := by
  match ts with
  | .predefined k mods =>
    unfold foldTokenSpec
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans mods acc _ (fun a m hm =>
      have : sizeOf m < sizeOf (TokenSpec.predefined k mods) := by
        have := Array.sizeOf_lt_of_mem hm; simp only [TokenSpec.predefined.sizeOf_spec]; omega
      foldCopyModification_rel h a m)
  | .namedCard _ => unfold foldTokenSpec; exact h.expr.refl acc
  | .custom cs => unfold foldTokenSpec; exact foldCustomTokenSpec_rel h acc cs
  | .copyOf ref mods =>
    unfold foldTokenSpec
    apply step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc ref)
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans mods _ _ (fun a m hm =>
      have : sizeOf m < sizeOf (TokenSpec.copyOf ref mods) := by
        have := Array.sizeOf_lt_of_mem hm; simp only [TokenSpec.copyOf.sizeOf_spec]; omega
      foldCopyModification_rel h a m)
termination_by sizeOf ts

theorem foldStaticReplacementSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (sr : StaticReplacementSpec) :
    R acc (f.foldStaticReplacementSpec acc sr) := by
  unfold foldStaticReplacementSpec
  split
  · rename_i flt dur mods cc ecIf exCop entTap onlyEmb
    have h1 := step_sc h (ExprFold.foldObjectFilter_rel h.expr acc flt) (ExprFold.foldDurationExpr_rel h.expr _ dur)
    have h2 := step_sc h h1 (f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans mods _ _ (fun a m hm =>
      have : sizeOf m < sizeOf (StaticReplacementSpec.asEntersMayCopy flt dur mods cc ecIf exCop entTap onlyEmb) := by
        have := Array.sizeOf_lt_of_mem hm; simp only [StaticReplacementSpec.asEntersMayCopy.sizeOf_spec]; omega
      foldCopyModification_rel h a m))
    exact step_if h.expr.trans h2 (f.expr.foldArray_rel R h.expr.refl h.expr.trans
      (fun a (p, _, v) =>
        let a := f.expr.foldObjectPred a p
        if f.expr.shortCircuit a then a else f.expr.foldValueExpr a v)
      (fun a (p, _, v) => step_sc h (ExprFold.foldObjectPred_rel h.expr a p) (ExprFold.foldValueExpr_rel h.expr _ v)) _ ecIf)
  · rename_i emb
    exact foldEmblemSpec_rel h acc emb
  · rename_i sc tok? _ _ _
    have h1 := ExprFold.foldObjectFilter_rel h.expr acc sc
    cases tok? with
    | none => exact h1
    | some tok => exact step_if h.expr.trans h1 (foldTokenSpec_rel h _ tok)
  · rename_i w _ tok srcObj? _
    have h1 := h.expr.trans _ _ _ (ExprFold.foldPlayerFilter_rel h.expr acc w)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ srcObj?)
    exact step_if h.expr.trans h1 (foldTokenSpec_rel h _ tok)
  · rename_i subj _ srcPred? eff
    have h1 := h.expr.trans _ _ _ (foldStaticSubject_rel h acc subj)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ srcPred?)
    exact step_if h.expr.trans h1 (foldEffect_rel h _ eff)
  · rename_i w amt? _ srcPred? _ eff
    have h1 := h.expr.trans _ _ _ (ExprFold.foldPlayerFilter_rel h.expr acc w)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ amt?)
    have h2 := h.expr.trans _ _ _ h1
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ srcPred?)
    exact step_if h.expr.trans h2 (foldEffect_rel h _ eff)
  · rename_i w tp tok _ _
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ tp)
    exact step_if h.expr.trans h1 (foldTokenSpec_rel h _ tok)
  · rename_i w tp tok _ _
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ tp)
    exact step_if h.expr.trans h1 (foldTokenSpec_rel h _ tok)
  · rename_i w tp toks
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ tp)
    exact step_if h.expr.trans h1 (f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans toks _ _ (fun a t ht =>
      have : sizeOf t < sizeOf (StaticReplacementSpec.replaceTokensWithSet w tp toks) := by
        have := Array.sizeOf_lt_of_mem ht; simp only [StaticReplacementSpec.replaceTokensWithSet.sizeOf_spec]; omega
      foldTokenSpec_rel h a t))
  · rename_i w _ repl
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (foldInstruction_rel h _ repl)
  · rename_i w repl
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (foldInstruction_rel h _ repl)
  · rename_i kws trigs sz
    have h1 := f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) acc kws
    exact step_if h.expr.trans h1 (f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans trigs _ _ (fun a eff heff =>
      have : sizeOf eff < sizeOf (StaticReplacementSpec.asEntersChooseModular kws trigs sz) := by
        have := Array.sizeOf_lt_of_mem heff; simp only [StaticReplacementSpec.asEntersChooseModular.sizeOf_spec]; omega
      foldEffect_rel h a eff))
  · rename_i specs
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans specs acc _ (fun a s hs =>
      have : sizeOf s < sizeOf (StaticReplacementSpec.all specs) := by
        have := Array.sizeOf_lt_of_mem hs; simp only [StaticReplacementSpec.all.sizeOf_spec]; omega
      foldStaticReplacementSpec_rel h a s)
  · exact foldStaticReplacementSpecLeaf_rel h acc _
termination_by sizeOf sr

theorem foldEmblemSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (e : EmblemSpec) :
    R acc (f.foldEmblemSpec acc e) := by
  match e with
  | ⟨sas, tas, aas⟩ =>
    unfold foldEmblemSpec
    have h1 := f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans sas acc _ (fun a sa hsa =>
      have : sizeOf sa < sizeOf (EmblemSpec.mk sas tas aas) := by
        have := Array.sizeOf_lt_of_mem hsa; simp; omega
      foldStaticAbility_rel h a sa)
    have h2 := h.expr.trans _ _ _ h1 (f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans tas _ _ (fun a ta hta =>
      have : sizeOf ta < sizeOf (EmblemSpec.mk sas tas aas) := by
        have := Array.sizeOf_lt_of_mem hta; simp; omega
      foldTriggeredAbility_rel h a ta))
    exact h.expr.trans _ _ _ h2 (f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans aas _ _ (fun a aa haa =>
      have : sizeOf aa < sizeOf (EmblemSpec.mk sas tas aas) := by
        have := Array.sizeOf_lt_of_mem haa; simp; omega
      foldActivatedAbility_rel h a aa))
termination_by sizeOf e

theorem foldCreateOp_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : CreateOp) :
    R acc (f.foldCreateOp acc op) := by
  match op with
  | .tokens who cnt spec mods =>
    unfold foldCreateOp
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc who) (ExprFold.foldValueExpr_rel h.expr _ cnt)
    have h2 := step_sc h h1 (foldTokenSpec_rel h _ spec)
    exact step_if h.expr.trans h2 (foldEnterMods_rel h _ mods)
  | .emblem who emb =>
    unfold foldCreateOp
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc who) (foldEmblemSpec_rel h _ emb)
  | .conjure who cnt _ dest mods _ _ =>
    unfold foldCreateOp
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc who) (ExprFold.foldValueExpr_rel h.expr _ cnt)
    have h2 := step_sc h h1 (foldDestZoneSpec_rel h _ dest)
    exact step_if h.expr.trans h2 (foldEnterMods_rel h _ mods)
  | .populate who =>
    unfold foldCreateOp; exact ExprFold.foldPlayerExpr_rel h.expr acc who
  | .repeatPayLifeTokens spec =>
    unfold foldCreateOp; exact foldTokenSpec_rel h acc spec
  | .temptingOfferTokens cnt spec mods _ =>
    unfold foldCreateOp
    have h1 := step_sc h (ExprFold.foldValueExpr_rel h.expr acc cnt) (foldTokenSpec_rel h _ spec)
    exact step_if h.expr.trans h1 (foldEnterMods_rel h _ mods)
  | .multiTokens who counts specs mods =>
    unfold foldCreateOp
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc who)
      (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (ExprFold.foldValueExpr_rel h.expr) _ counts)
    have h2 := step_sc h h1 (f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans specs _ _ (fun a s hs =>
      have : sizeOf s < sizeOf (CreateOp.multiTokens who counts specs mods) := by
        have := Array.sizeOf_lt_of_mem hs; simp only [CreateOp.multiTokens.sizeOf_spec]; omega
      foldTokenSpec_rel h a s))
    exact step_if h.expr.trans h2 (foldEnterMods_rel h _ mods)
  | .benthicAnomalyCopy => unfold foldCreateOp; exact h.expr.refl acc
  | .eachPlayerChoosesToken tokA tokB =>
    unfold foldCreateOp
    exact step_if h.expr.trans (foldTokenSpec_rel h acc tokA) (foldTokenSpec_rel h _ tokB)
termination_by sizeOf op

theorem foldDelayedTriggerSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (d : DelayedTriggerSpec) :
    R acc (f.foldDelayedTriggerSpec acc d) := by
  unfold foldDelayedTriggerSpec
  split
  · exact h.expr.refl acc
  · match d with
    | ⟨pattern, _, duration, _, interveningIf?, _, effect⟩ =>
      have h1 := step_sc h (foldTriggerPattern_rel h acc pattern) (ExprFold.foldDurationExpr_rel h.expr _ duration)
      have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ interveningIf?)
      exact step_if h.expr.trans h2 (foldEffect_rel h _ effect)
termination_by sizeOf d

theorem foldModalSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (m : ModalSpec) :
    R acc (f.foldModalSpec acc m) := by
  match m with
  | ⟨minModes, maxModes, altCountIf?, ar, cr, ut, ue, chooser?, isVc, randomUnless?, atRandom, modeCosts, pb?, mp, opt, dt, alwaysEffect?, modes⟩ =>
    unfold foldModalSpec
    have h1 := step_sc h (ExprFold.foldValueExpr_rel h.expr acc minModes) (ExprFold.foldValueExpr_rel h.expr _ maxModes)
    have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl
      (fun a (c, lo, hi) =>
        let a := f.expr.foldCondition a c
        let a := if f.expr.shortCircuit a then a else f.expr.foldValueExpr a lo
        if f.expr.shortCircuit a then a else f.expr.foldValueExpr a hi)
      (fun a (c, lo, hi) =>
        have ha1 := step_sc h (ExprFold.foldCondition_rel h.expr a c) (ExprFold.foldValueExpr_rel h.expr _ lo)
        step_sc h ha1 (ExprFold.foldValueExpr_rel h.expr _ hi)) _ altCountIf?)
    have h3 := h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) _ chooser?)
    have h4 := h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ randomUnless?)
    have h5 := h.expr.trans _ _ _ h4 (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldCostSpec_rel h) _ modeCosts)
    cases alwaysEffect? with
    | none =>
      exact h.expr.trans _ _ _ h5 (f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans modes _ _ (fun a eff heff =>
        have : sizeOf eff < sizeOf (ModalSpec.mk minModes maxModes altCountIf? ar cr ut ue chooser? isVc randomUnless? atRandom modeCosts pb? mp opt dt none modes) := by
          have := Array.sizeOf_lt_of_mem heff; simp; omega
        foldEffect_rel h a eff))
    | some ae =>
      have haeSz : sizeOf ae < sizeOf (ModalSpec.mk minModes maxModes altCountIf? ar cr ut ue chooser? isVc randomUnless? atRandom modeCosts pb? mp opt dt (some ae) modes) := by
        simp; omega
      have h6 := step_sc h h5 (foldInstruction_rel h _ ae)
      exact h.expr.trans _ _ _ h6 (f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans modes _ _ (fun a eff heff =>
        have : sizeOf eff < sizeOf (ModalSpec.mk minModes maxModes altCountIf? ar cr ut ue chooser? isVc randomUnless? atRandom modeCosts pb? mp opt dt (some ae) modes) := by
          have := Array.sizeOf_lt_of_mem heff; simp; omega
        foldEffect_rel h a eff))
termination_by sizeOf m

theorem foldInstallEffectOp_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : InstallEffectOp) :
    R acc (f.foldInstallEffectOp acc op) := by
  match op with
  | .applyContinuous dur aff mod =>
    unfold foldInstallEffectOp
    have h1 := step_sc h (ExprFold.foldDurationExpr_rel h.expr acc dur) (ExprFold.foldObjectExpr_rel h.expr _ aff)
    exact step_if h.expr.trans h1 (foldContinuousModification_rel h _ mod)
  | .applyRule dur r =>
    unfold foldInstallEffectOp
    exact step_if h.expr.trans (ExprFold.foldDurationExpr_rel h.expr acc dur) (foldRuleModification_rel h _ r)
  | .applyReplacement dur spec =>
    unfold foldInstallEffectOp
    exact step_if h.expr.trans (ExprFold.foldDurationExpr_rel h.expr acc dur) (foldStaticReplacementSpec_rel h _ spec)
  | .createDelayedTrigger spec =>
    unfold foldInstallEffectOp; exact foldDelayedTriggerSpec_rel h acc spec
termination_by sizeOf op

theorem foldInstruction_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (instr : Instruction) :
    R acc (f.foldInstruction acc instr) := by
  unfold foldInstruction
  apply step_if h.expr.trans (h.onInstruction instr acc)
  split
  · rename_i op; exact foldCreateOp_rel h _ op
  · rename_i op; exact foldInstallEffectOp_rel h _ op
  · rename_i ab; exact foldTriggeredAbility_rel h _ ab
  · rename_i steps
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans steps _ _ (fun a s hs =>
      have : sizeOf s < sizeOf (Instruction.seq steps) := by
        have := Array.sizeOf_lt_of_mem hs; simp only [Instruction.seq.sizeOf_spec]; omega
      foldInstruction_rel h a s)
  · rename_i _ step cont
    exact step_if h.expr.trans (foldInstruction_rel h _ step) (foldInstruction_rel h _ cont)
  · rename_i cond t e
    apply step_if h.expr.trans _ (foldInstruction_rel h _ e)
    exact step_if h.expr.trans (ExprFold.foldCondition_rel h.expr _ cond) (foldInstruction_rel h _ t)
  · rename_i who cost? y n _
    apply step_if h.expr.trans _ (foldInstruction_rel h _ n)
    apply step_if h.expr.trans _ (foldInstruction_rel h _ y)
    exact h.expr.trans _ _ _ (ExprFold.foldPlayerExpr_rel h.expr _ who)
      (f.expr.foldOption_rel R h.expr.refl f.foldCostSpec (foldCostSpec_rel h) _ cost?)
  · rename_i payer cost u
    apply step_if h.expr.trans _ (foldInstruction_rel h _ u)
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr _ payer) (foldCostSpec_rel h _ cost)
  · rename_i spec; exact foldModalSpec_rel h _ spec
  · rename_i iter _ body
    exact step_if h.expr.trans (foldForEachSpec_rel h _ iter) (foldInstruction_rel h _ body)
  · rename_i cond _ step _
    exact step_if h.expr.trans (foldInstruction_rel h _ step) (ExprFold.foldCondition_rel h.expr _ cond)
  · rename_i _ _ _ onA onB _ voters _ _
    dsimp only
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr _ voters)
      (step_if h.expr.trans (foldInstruction_rel h _ onA) (foldInstruction_rel h _ onB))
  · rename_i _ _ onA onB
    exact step_if h.expr.trans (foldInstruction_rel h _ onA) (foldInstruction_rel h _ onB)
  · exact foldInstructionLeaf_rel h _ _
termination_by sizeOf instr

theorem foldEffect_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (eff : Effect) :
    R acc (f.foldEffect acc eff) := by
  unfold foldEffect
  split
  · exact h.expr.refl acc
  · match eff with
    | ⟨targets, body⟩ =>
      exact step_if h.expr.trans (foldTargetSpec_rel h acc targets) (foldInstruction_rel h _ body)
termination_by sizeOf eff

theorem foldActivatedAbility_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ab : ActivatedAbility) :
    R acc (f.foldActivatedAbility acc ab) := by
  unfold foldActivatedAbility
  split
  · exact h.expr.refl acc
  · match ab with
    | ⟨cost, effect, _, _, _, _, condition?, costReductions, tag?, _, _, _, _, _, _, _, _⟩ =>
      have h1 := step_sc h (foldCostSpec_rel h acc cost) (foldEffect_rel h _ effect)
      have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ condition?)
      have h3 := h.expr.trans _ _ _ h2 (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldActivationCostReduction_rel h) _ costReductions)
      exact h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (foldActivationMechanicTag_rel h) _ tag?)
termination_by sizeOf ab

theorem foldTriggeredAbility_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ab : TriggeredAbility) :
    R acc (f.foldTriggeredAbility acc ab) := by
  unfold foldTriggeredAbility
  split
  · exact h.expr.refl acc
  · match ab with
    | ⟨_, pattern, _, interveningIf?, _, _, effect, _⟩ =>
      have h1 := h.expr.trans _ _ _ (foldTriggerPattern_rel h acc pattern)
        (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ interveningIf?)
      exact step_if h.expr.trans h1 (foldEffect_rel h _ effect)
termination_by sizeOf ab

theorem foldContinuousModification_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (cm : ContinuousModification) :
    R acc (f.foldContinuousModification acc cm) := by
  unfold foldContinuousModification
  split
  · rename_i abs
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans abs acc _ (fun a ab hab =>
      have : sizeOf ab < sizeOf (ContinuousModification.grantActivated abs) := by
        have := Array.sizeOf_lt_of_mem hab; simp only [ContinuousModification.grantActivated.sizeOf_spec]; omega
      foldActivatedAbility_rel h a ab)
  · rename_i abs
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans abs acc _ (fun a ab hab =>
      have : sizeOf ab < sizeOf (ContinuousModification.grantTriggered abs) := by
        have := Array.sizeOf_lt_of_mem hab; simp only [ContinuousModification.grantTriggered.sizeOf_spec]; omega
      foldTriggeredAbility_rel h a ab)
  · rename_i sas
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans sas acc _ (fun a sa hsa =>
      have : sizeOf sa < sizeOf (ContinuousModification.grantStatic sas) := by
        have := Array.sizeOf_lt_of_mem hsa; simp only [ContinuousModification.grantStatic.sizeOf_spec]; omega
      foldStaticAbility_rel h a sa)
  · rename_i src mods
    apply step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc src)
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans mods _ _ (fun a m hm =>
      have : sizeOf m < sizeOf (ContinuousModification.becomeCopyOf src mods) := by
        have := Array.sizeOf_lt_of_mem hm; simp only [ContinuousModification.becomeCopyOf.sizeOf_spec]; omega
      foldCopyModification_rel h a m)
  · rename_i ms
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans ms acc _ (fun a m hm =>
      have : sizeOf m < sizeOf (ContinuousModification.all ms) := by
        have := Array.sizeOf_lt_of_mem hm; simp only [ContinuousModification.all.sizeOf_spec]; omega
      foldContinuousModification_rel h a m)
  · exact foldContinuousModificationLeaf_rel h acc _
termination_by sizeOf cm

theorem foldPlaytestStaticSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ps : PlaytestStaticSpec) :
    R acc (f.foldPlaytestStaticSpec acc ps) := by
  match ps with
  | .secretMission objs rew =>
    unfold foldPlaytestStaticSpec
    have h1 := f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (ExprFold.foldCondition_rel h.expr) acc objs
    exact step_if h.expr.trans h1 (foldEffect_rel h _ rew)
  | .questChecklist objs rew =>
    unfold foldPlaytestStaticSpec
    have h1 := f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldTriggerPattern_rel h) acc objs
    exact step_if h.expr.trans h1 (foldEffect_rel h _ rew)
  | .legacyOptions costs abilities =>
    unfold foldPlaytestStaticSpec
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans abilities acc _ (fun a ga hga =>
      have : sizeOf ga < sizeOf (PlaytestStaticSpec.legacyOptions costs abilities) := by
        have := Array.sizeOf_lt_of_mem hga; simp only [PlaytestStaticSpec.legacyOptions.sizeOf_spec]; omega
      foldGrantedAbility_rel h a ga)
  | .grantAdventureInHand pred _ _ _ eff =>
    unfold foldPlaytestStaticSpec
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr acc pred) (foldEffect_rel h _ eff)
termination_by sizeOf ps

theorem foldStaticAbility_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (sa : StaticAbility) :
    R acc (f.foldStaticAbility acc sa) := by
  match sa with
  | .characteristicDefining cda =>
    unfold foldStaticAbility; exact foldCdaSpec_rel h acc cda
  | .continuous cond? sc mod =>
    unfold foldStaticAbility
    have h1 := f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) acc cond?
    have h2 := step_sc h h1 (ExprFold.foldObjectFilter_rel h.expr _ sc)
    exact step_if h.expr.trans h2 (foldContinuousModification_rel h _ mod)
  | .ruleModifying cond? rule =>
    unfold foldStaticAbility
    have h1 := f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) acc cond?
    exact step_if h.expr.trans h1 (foldRuleModification_rel h _ rule)
  | .costModifier cond? tgt mod =>
    unfold foldStaticAbility
    have h1 := f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) acc cond?
    have h2 := step_sc h h1 (foldCostTargetSpec_rel h _ tgt)
    exact step_if h.expr.trans h2 (foldCostModification_rel h _ mod)
  | .replacement cond? spec =>
    unfold foldStaticAbility
    have h1 := f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) acc cond?
    exact step_if h.expr.trans h1 (foldStaticReplacementSpec_rel h _ spec)
  | .enchantRestriction slot =>
    unfold foldStaticAbility; exact foldTargetSlot_rel h acc slot
  | .playtest ps =>
    unfold foldStaticAbility; exact foldPlaytestStaticSpec_rel h acc ps
termination_by sizeOf sa

end

theorem foldSpellAbility_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (sa : SpellAbility) :
    R acc (f.foldSpellAbility acc sa) :=
  step_if h.expr.trans (foldEffect_rel h acc sa.effect)
    (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldAdditionalCostSpec_rel h) _ sa.additionalCosts)

theorem default_foldInstruction {α : Type} (acc : α) (instr : Instruction) :
    ({} : AstFold α).foldInstruction acc instr = acc :=
  (foldInstruction_rel default_preserves_eq acc instr).symm

theorem default_foldEffect {α : Type} (acc : α) (eff : Effect) :
    ({} : AstFold α).foldEffect acc eff = acc :=
  (foldEffect_rel default_preserves_eq acc eff).symm

theorem default_foldStaticAbility {α : Type} (acc : α) (sa : StaticAbility) :
    ({} : AstFold α).foldStaticAbility acc sa = acc :=
  (foldStaticAbility_rel default_preserves_eq acc sa).symm

theorem default_foldSpellAbility {α : Type} (acc : α) (sa : SpellAbility) :
    ({} : AstFold α).foldSpellAbility acc sa = acc :=
  (foldSpellAbility_rel default_preserves_eq acc sa).symm

end AstFold

end Mtg.Engine
