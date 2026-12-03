import Mtg.Engine.Card.Ability

/-!
# Total Card-AST Fold & Transform (`AstFold`, `AstTransform`)

Single exhaustive traversal layer over all Layer-2 (`ManaSpec`, `Cost`,
`Keywords`, `Targeting`, `TriggerPattern`) and Layer-3 (`Ability` — including
all 16 mutual types and `SpellAbility`) card AST nodes, composing directly over
`ExprFold` / `ExprTransform` in `Mtg/Engine/Card/Expr.lean`.

Every pattern match lists all constructors explicitly (no wildcard fallthroughs
on AST types) so adding a new AST constructor or expression-bearing field fails
at compile time here instead of silently dropping sub-expressions in
`DiscourseBind`, `CardDef.manaSpentInterest`, or grammar rewriters.
-/

namespace Mtg.Engine

/-! ### 1. Total `AstFold` -/

/-- Exhaustive accumulator fold over the full Card AST (`Expr`, `ManaSpec`,
`Cost`, `Keywords`, `Targeting`, `TriggerPattern`, `Ability`). -/
structure AstFold (α : Type) where
  expr : ExprFold α := {}
  onKeyword : KeywordAbility → α → α := fun _ acc => acc
  onRecipientExpr : RecipientExpr → α → α := fun _ acc => acc
  onInstruction : Instruction → α → α := fun _ acc => acc
  skipInstructionChildren : Instruction → Bool := fun _ => false
  skipEffect : Effect → Bool := fun _ => false
  skipActivated : ActivatedAbility → Bool := fun _ => false
  skipTriggered : TriggeredAbility → Bool := fun _ => false
  skipDelayed : DelayedTriggerSpec → Bool := fun _ => false
  /-- When `skipBoundBody v` is true, skip the body lexically shadowed by `v`
  in `.bind v _ cont`, `.forEach _ v body`, and `.optional _ (some { bindVar? := some v, .. })`. -/
  skipBoundBody : VarId → Bool := fun _ => false

namespace AstFold

@[inline] private def sc {α : Type} (f : AstFold α) (acc : α) : Bool :=
  f.expr.shortCircuit acc

@[inline] def foldArray {α β : Type} (f : AstFold α) (step : α → β → α) (acc : α)
    (xs : Array β) : α :=
  f.expr.foldArray step acc xs

@[inline] def foldOption {α β : Type} (f : AstFold α) (step : α → β → α) (acc : α)
    (x? : Option β) : α :=
  f.expr.foldOption step acc x?

-- Layer 2: ManaSpec

def foldManaPoolPalette {α : Type} (f : AstFold α) (acc : α) : ManaPoolPalette → α
  | .explicit _ | .anyColor | .chosenColorOnSource => acc
  | .commanderColorIdentity who => f.expr.foldPlayerExpr acc who
  | .colorsAmong objs | .typesLandsCouldProduce objs => f.expr.foldObjectExpr acc objs

def foldManaSpec {α : Type} (f : AstFold α) (acc : α) : ManaSpec → α
  | .sequence items => f.foldArray (fun a (_, v) => f.expr.foldValueExpr a v) acc items
  | .oneOf pal amt | .combination pal amt =>
    let acc := f.foldManaPoolPalette acc pal
    if f.sc acc then acc else f.expr.foldValueExpr acc amt
  | .colorAmong pal _ => f.foldManaPoolPalette acc pal

def foldManaProductionSpec {α : Type} (f : AstFold α) (acc : α) (m : ManaProductionSpec) : α :=
  f.foldManaSpec acc m.spec

-- Layer 2: Cost

def foldCostCountSpec {α : Type} (f : AstFold α) (acc : α) : CostCountSpec → α
  | .anyNumber => acc
  | .count n | .totalPowerAtLeast n | .totalManaValueAtLeast n
  | .totalManaSymbolsAtLeast _ n => f.expr.foldValueExpr acc n

def foldSelfOrFilter {α : Type} (f : AstFold α) (acc : α) : SelfOrFilter → α
  | .self => acc
  | .filter pred => f.expr.foldObjectPred acc pred

def foldDiscardCostTarget {α : Type} (f : AstFold α) (acc : α) : DiscardCostTarget → α
  | .self | .hand | .random => acc
  | .matching pred => f.expr.foldObjectPred acc pred

def foldCounterCostTarget {α : Type} (f : AstFold α) (acc : α) : CounterCostTarget → α
  | .self | .payer => acc
  | .filter pred => f.expr.foldObjectPred acc pred

mutual

partial def foldCostItem {α : Type} (f : AstFold α) (acc : α) : CostItem → α
  | .mana _ | .loyalty _ | .tapSelf | .untapSelf | .behold _ => acc
  | .tapObjects cnt flt | .reveal cnt flt =>
    let acc := f.foldCostCountSpec acc cnt
    if f.sc acc then acc else f.expr.foldObjectPred acc flt
  | .payLife amt | .waterbend amt => f.expr.foldValueExpr acc amt
  | .sacrifice cnt what | .removeCounters cnt _ what | .returnToHand cnt what =>
    let acc := f.foldCostCountSpec acc cnt
    if f.sc acc then acc else f.foldSelfOrFilter acc what
  | .discard cnt what =>
    let acc := f.foldCostCountSpec acc cnt
    if f.sc acc then acc else f.foldDiscardCostTarget acc what
  | .exile cnt zs what _ | .putOnLibrary cnt zs what _ =>
    let acc := f.foldCostCountSpec acc cnt
    let acc := if f.sc acc then acc else f.expr.foldZoneSetSpec acc zs
    if f.sc acc then acc else f.foldSelfOrFilter acc what
  | .putCounters cnt _ tgt =>
    let acc := f.expr.foldValueExpr acc cnt
    if f.sc acc then acc else f.foldCounterCostTarget acc tgt
  | .or choices => f.foldArray (foldCostSpec f) acc choices

partial def foldCostSpec {α : Type} (f : AstFold α) (acc : α) (cs : CostSpec) : α :=
  f.foldArray (foldCostItem f) acc cs.items

end

def foldAdditionalCostSpec {α : Type} (f : AstFold α) (acc : α) (ac : AdditionalCostSpec) : α :=
  f.foldCostSpec acc ac.cost

def foldAlternativeCostSpec {α : Type} (f : AstFold α) (acc : α) (ac : AlternativeCostSpec) : α :=
  let acc := f.foldCostSpec acc ac.cost
  if f.sc acc then acc else f.foldOption f.expr.foldCondition acc ac.condition?

-- Layer 2: Keywords

def foldQualityFilter {α : Type} (f : AstFold α) (acc : α) : QualityFilter → α
  | .color c => f.expr.foldColorRef acc c
  | .subtype s => f.expr.foldSubtypeRef acc s
  | .objectPred p => f.expr.foldObjectPred acc p
  | .cardType _ | .multicolored => acc

def foldProtectionQuality {α : Type} (f : AstFold α) (acc : α) : ProtectionQuality → α
  | .color c => f.expr.foldColorRef acc c
  | .subtype s => f.expr.foldSubtypeRef acc s
  | .quality p => f.expr.foldObjectPred acc p
  | .cardType _ | .chosenCardType | .everything | .allColors | .colorless => acc

def foldKeywordAbility {α : Type} (f : AstFold α) (acc : α) (kw : KeywordAbility) : α :=
  let acc := f.onKeyword kw acc
  if f.sc acc then acc
  else
    match kw with
    | .simple _ | .toxic _ | .gift _ | .crew _ | .teamwork _ | .hideaway _ => acc
    | .hexproof q? => f.foldOption f.foldQualityFilter acc q?
    | .ward c | .kicker c | .flashback c | .morph c | .impending _ c | .sneak c
    | .beamMeUp c | .squad c | .multikicker c | .suspend _ c | .replicate c =>
      f.foldCostSpec acc c
    | .protection q => f.foldProtectionQuality acc q
    | .landwalk pred => f.expr.foldObjectPred acc pred
    | .affinity flt => f.expr.foldObjectFilter acc flt
    | .equip pred c =>
      let acc := f.expr.foldObjectPred acc pred
      if f.sc acc then acc else f.foldCostSpec acc c
    | .cycling pred? c =>
      let acc := f.foldOption f.expr.foldObjectPred acc pred?
      if f.sc acc then acc else f.foldCostSpec acc c

-- Layer 2: Targeting

def foldGroupTargetConstraint {α : Type} (f : AstFold α) (acc : α) : GroupTargetConstraint → α
  | .totalManaValueAtMost cap => f.expr.foldValueExpr acc cap
  | .shareCharacteristic _ | .distinctControllers | .distinctNames | .distinctCardTypes => acc

def foldRecipientPred {α : Type} (f : AstFold α) (acc : α) : RecipientPred → α
  | .any => acc
  | .otherThan ref => f.expr.foldObjectRef acc ref
  | .filtered op pf =>
    let acc := f.expr.foldObjectPred acc op
    if f.sc acc then acc else f.expr.foldPlayerFilter acc pf

partial def foldTargetDomain {α : Type} (f : AstFold α) (acc : α) : TargetDomain → α
  | .object zs pred =>
    let acc := f.expr.foldZoneSetSpec acc zs
    if f.sc acc then acc else f.expr.foldObjectPred acc pred
  | .player pf => f.expr.foldPlayerFilter acc pf
  | .anyTarget rp => f.foldRecipientPred acc rp
  | .stackAbility ctrl src =>
    let acc := f.expr.foldPlayerFilter acc ctrl
    if f.sc acc then acc else f.expr.foldObjectPred acc src
  | .anyOf ds => f.foldArray (foldTargetDomain f) acc ds

def foldTargetSlot {α : Type} (f : AstFold α) (acc : α) (sl : TargetSlot) : α :=
  let acc := f.foldTargetDomain acc sl.domain
  let acc := f.foldOption (fun a (_, v) => f.expr.foldValueExpr a v) acc sl.division?
  let acc := f.foldOption f.foldGroupTargetConstraint acc sl.groupConstraint?
  let acc := f.foldOption f.expr.foldPlayerFilter acc sl.forEach?
  let acc := f.foldOption (fun a (c, d) =>
    let a := f.expr.foldCondition a c
    if f.sc a then a else f.foldTargetDomain a d) acc sl.altDomainIf?
  let acc := f.foldOption f.expr.foldCondition acc sl.onlyIf?
  f.foldOption f.expr.foldValueExpr acc sl.xBound?

def foldCrossSlotRelation {α : Type} (f : AstFold α) (acc : α) : CrossSlotRelation → α
  | .distinct => acc
  | .group gc => f.foldGroupTargetConstraint acc gc

def foldCrossSlotConstraint {α : Type} (f : AstFold α) (acc : α) (c : CrossSlotConstraint) : α :=
  f.foldCrossSlotRelation acc c.relation

def foldTargetSpec {α : Type} (f : AstFold α) (acc : α) (ts : TargetSpec) : α :=
  let acc := f.foldArray f.foldTargetSlot acc ts.slots
  if f.sc acc then acc else f.foldArray f.foldCrossSlotConstraint acc ts.crossSlotConstraints

-- Layer 2: TriggerPattern

def foldTurnOwnerSpec {α : Type} (f : AstFold α) (acc : α) : TurnOwnerSpec → α
  | .player pf => f.expr.foldPlayerFilter acc pf
  | .controllerOf oe => f.expr.foldObjectExpr acc oe

def foldZoneEndpointSpec {α : Type} (f : AstFold α) (acc : α) : ZoneEndpointSpec → α
  | .any | .notIn _ => acc
  | .inZones zs => f.expr.foldZoneSetSpec acc zs

def foldAttackTargetFilter {α : Type} (f : AstFold α) (acc : α) : AttackTargetFilter → α
  | .any => acc
  | .player pf | .playerOrPlaneswalker pf => f.expr.foldPlayerFilter acc pf

def foldTargetSubjectFilter {α : Type} (f : AstFold α) (acc : α) : TargetSubjectFilter → α
  | .playerOrPermanent => acc
  | .object pred => f.expr.foldObjectPred acc pred

partial def foldTriggerPattern {α : Type} (f : AstFold α) (acc : α) : TriggerPattern → α
  | .zoneChange subj fromZ toZ _ actor? =>
    let acc := f.expr.foldObjectPred acc subj
    let acc := if f.sc acc then acc else f.foldZoneEndpointSpec acc fromZ
    let acc := if f.sc acc then acc else f.foldZoneEndpointSpec acc toZ
    f.foldOption f.expr.foldPlayerFilter acc actor?
  | .createTokens who tp | .sacrifice who tp | .discard who tp _
  | .activateAbility who tp _ =>
    let acc := f.expr.foldPlayerFilter acc who
    if f.sc acc then acc else f.expr.foldObjectPred acc tp
  | .drawCard who _ | .gainLife who | .loseLife who | .playerAction who _ =>
    f.expr.foldPlayerFilter acc who
  | .becomesTapped subj _ _ _ | .becomesUntapped subj | .phasesOut subj
  | .blocks subj | .becomesBlocked subj | .exerts subj
  | .spellCountered subj | .stackObjectResolves subj | .abilityTriggers subj =>
    f.expr.foldObjectPred acc subj
  | .becomesUnattached att host =>
    let acc := f.expr.foldObjectPred acc att
    if f.sc acc then acc else f.expr.foldObjectPred acc host
  | .controlLost subj fc =>
    let acc := f.expr.foldObjectPred acc subj
    if f.sc acc then acc else f.expr.foldPlayerFilter acc fc
  | .putCounters putter? _ subj =>
    let acc := f.foldOption f.expr.foldPlayerFilter acc putter?
    if f.sc acc then acc else f.expr.foldObjectPred acc subj
  | .attacks att tgt _ _ _ =>
    let acc := f.expr.foldObjectPred acc att
    if f.sc acc then acc else f.foldAttackTargetFilter acc tgt
  | .damageDealt src rec _ _ _ =>
    let acc := f.expr.foldObjectPred acc src
    if f.sc acc then acc else f.expr.foldRecipientFilter acc rec
  | .castSpell caster sp _ manaSpent? _ _ tgt? _ =>
    let acc := f.expr.foldPlayerFilter acc caster
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc sp
    let acc := f.foldOption (fun a mp => f.expr.onManaSpentPred mp a) acc manaSpent?
    f.foldOption f.expr.foldRecipientFilter acc tgt?
  | .becomesTarget subj byCtrl _ =>
    let acc := f.foldTargetSubjectFilter acc subj
    if f.sc acc then acc else f.expr.foldPlayerFilter acc byCtrl
  | .stepBegins _ whoseTurn => f.foldTurnOwnerSpec acc whoseTurn
  | .whenCond inner cond =>
    let acc := foldTriggerPattern f acc inner
    if f.sc acc then acc else f.expr.foldCondition acc cond
  | .or a b =>
    let acc := foldTriggerPattern f acc a
    if f.sc acc then acc else foldTriggerPattern f acc b

-- Layer 3: Ability supporting types

def foldActivationMechanicTag {α : Type} (f : AstFold α) (acc : α) : ActivationMechanicTag → α
  | .equip pred? => f.foldOption f.expr.foldObjectPred acc pred?
  | .cycling _ | .boast | .powerUp | .exhaust | .crew _ | .station | .loyalty => acc

def foldActivationCostReduction {α : Type} (f : AstFold α) (acc : α)
    (r : ActivationCostReduction) : α :=
  let acc := f.expr.foldValueExpr acc r.amount
  f.foldOption f.expr.foldCondition acc r.condition?

def foldCdaSpec {α : Type} (f : AstFold α) (acc : α) : CdaSpec → α
  | .setPT p? t? =>
    let acc := f.foldOption f.expr.foldValueExpr acc p?
    f.foldOption f.expr.foldValueExpr acc t?
  | .setTypes _ | .allCreatureTypes | .setColors _ => acc

def foldStaticSubject {α : Type} (f : AstFold α) (acc : α) : StaticSubject → α
  | .self => acc
  | .matching flt => f.expr.foldObjectFilter acc flt

def foldStaticPlayerRule {α : Type} (f : AstFold α) (acc : α) : StaticPlayerRule → α
  | .maxHandSize w _ | .additionalLands w _ | .cantGainLife w | .cantLoseGame w
  | .dontLoseForZeroLife w | .cantWinGame w | .cantAttack w | .lifeTotalCantChange w
  | .gainDesignation w _ | .controlPlayer w => f.expr.foldPlayerFilter acc w
  | .hexproof w q? =>
    let acc := f.expr.foldPlayerFilter acc w
    f.foldOption f.foldQualityFilter acc q?
  | .protectionFrom w q =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.foldProtectionQuality acc q
  | .cantCastSpells w p | .cantSacrifice w p =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.expr.foldObjectPred acc p
  | .activateAsThoughHaste w sc =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.expr.foldObjectFilter acc sc
  | .extraAbilityActivation tag sc _ =>
    let acc := f.foldActivationMechanicTag acc tag
    if f.sc acc then acc else f.expr.foldObjectFilter acc sc
  | .forbidAbilityActivation w tag =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.foldActivationMechanicTag acc tag

def foldStaticPlayRule {α : Type} (f : AstFold α) (acc : α) : StaticPlayRule → α
  | .lookAtTopOfLibrary w _ => f.expr.foldPlayerFilter acc w
  | .mayPlayFrom w _ p _ _ _ _ _ _ _ _ _ | .castAsThoughFlash w p _ _
  | .nextSpellCantBeCountered w p | .activateLoyaltyAsInstant w p =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.expr.foldObjectPred acc p
  | .spellCantBeCountered p? => f.foldOption f.expr.foldObjectPred acc p?
  | .grantKeywordToSpells w p kw _ =>
    let acc := f.expr.foldPlayerFilter acc w
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc p
    if f.sc acc then acc else f.foldKeywordAbility acc kw
  | .castRestriction c => f.expr.foldCondition acc c
  | .mayBeginOnBattlefield | .canBeCommander => acc

def foldStaticCombatRule {α : Type} (f : AstFold α) (acc : α) : StaticCombatRule → α
  | .cantAttack s | .cantAttackAlone s | .attacksEachCombatIfAble s | .goaded s
  | .mayExertAsItAttacks s _ | .attackDespiteDefender s | .maxAttackersPerPermanent s _
  | .cantBeBlocked s | .minBlockers s _ | .maxBlockers s _
  | .assignNegativePowerAsPositive s => f.foldStaticSubject acc s
  | .cantAttackUnless s c =>
    let acc := f.foldStaticSubject acc s
    if f.sc acc then acc else f.expr.foldCondition acc c
  | .attackTax ap df cs =>
    let acc := f.expr.foldObjectPred acc ap
    let acc := if f.sc acc then acc else f.expr.foldPlayerFilter acc df
    if f.sc acc then acc else f.foldCostSpec acc cs
  | .attackPlaneswalkerTax ap pp cs =>
    let acc := f.expr.foldObjectPred acc ap
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc pp
    if f.sc acc then acc else f.foldCostSpec acc cs
  | .cantAttackPlayer ap df pw? _ =>
    let acc := f.expr.foldObjectPred acc ap
    let acc := if f.sc acc then acc else f.expr.foldPlayerFilter acc df
    f.foldOption f.expr.foldObjectPred acc pw?
  | .cantBlock s c? =>
    let acc := f.foldStaticSubject acc s
    f.foldOption f.expr.foldCondition acc c?
  | .cantBlockMatching bp ap =>
    let acc := f.expr.foldObjectPred acc bp
    if f.sc acc then acc else f.expr.foldObjectPred acc ap
  | .cantBeBlockedBy s bp =>
    let acc := f.foldStaticSubject acc s
    if f.sc acc then acc else f.expr.foldObjectPred acc bp
  | .assignCombatDamageByToughness sc _ => f.expr.foldObjectFilter acc sc

def foldStaticTriggerRule {α : Type} (f : AstFold α) (acc : α) : StaticTriggerRule → α
  | .extraTrigger sc _ ev? =>
    let acc := f.expr.foldObjectFilter acc sc
    f.foldOption f.expr.foldEventPattern acc ev?
  | .suppressEnteringTriggers sc => f.expr.foldObjectFilter acc sc

def foldStaticGameRule {α : Type} (f : AstFold α) (acc : α) : StaticGameRule → α
  | .doesntUntapDuringUntapStep s c? =>
    let acc := f.foldStaticSubject acc s
    f.foldOption f.expr.foldCondition acc c?
  | .untapDuringOthersUntapStep sc | .cantPhaseIn sc
  | .planeswalkersSurviveZeroLoyalty sc | .cantHaveCountersPutOn sc _ =>
    f.expr.foldObjectFilter acc sc
  | .mayChooseNotToUntap s | .cantBecomeUntapped s
  | .crewStationPowerMultiplier s _ | .cantBeBeamedUp s => f.foldStaticSubject acc s
  | .cantBeTargetedBy s sp ctrl _ =>
    let acc := f.foldStaticSubject acc s
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc sp
    if f.sc acc then acc else f.expr.foldPlayerFilter acc ctrl
  | .lockNonManaDuringPhase _ w | .legendRuleDisabled w => f.expr.foldPlayerFilter acc w

def foldCostTargetSpec {α : Type} (f : AstFold α) (acc : α) : CostTargetSpec → α
  | .thisSpell => acc
  | .spells caster pred _ _ _ =>
    let acc := f.expr.foldPlayerFilter acc caster
    if f.sc acc then acc else f.expr.foldObjectPred acc pred
  | .abilities act tag? sc tgt? _ =>
    let acc := f.expr.foldPlayerFilter acc act
    let acc := f.foldOption f.foldActivationMechanicTag acc tag?
    let acc := if f.sc acc then acc else f.expr.foldObjectFilter acc sc
    f.foldOption f.expr.foldObjectPred acc tgt?

def foldCostModification {α : Type} (f : AstFold α) (acc : α) : CostModification → α
  | .reduceGeneric v | .increaseGeneric v => f.expr.foldValueExpr acc v
  | .alternativeFree => acc

partial def foldRuleModification {α : Type} (f : AstFold α) (acc : α) : RuleModification → α
  | .player r => f.foldStaticPlayerRule acc r
  | .play r => f.foldStaticPlayRule acc r
  | .combat r => f.foldStaticCombatRule acc r
  | .trigger r => f.foldStaticTriggerRule acc r
  | .game r => f.foldStaticGameRule acc r
  | .costMod tgt mod _ =>
    let acc := f.foldCostTargetSpec acc tgt
    if f.sc acc then acc else f.foldCostModification acc mod
  | .all rs => f.foldArray (foldRuleModification f) acc rs

def foldDestOwnerSpec {α : Type} (f : AstFold α) (acc : α) : DestOwnerSpec → α
  | .controller | .owner => acc
  | .player who => f.expr.foldPlayerExpr acc who

def foldDestZoneSpec {α : Type} (f : AstFold α) (acc : α) : DestZoneSpec → α
  | .graveyard | .exile => acc
  | .battlefield u | .hand u => f.foldDestOwnerSpec acc u
  | .library u pos _ =>
    let acc := f.foldDestOwnerSpec acc u
    if f.sc acc then acc else f.expr.foldLibraryPosSpec acc pos

def foldGrantPlayPermSpec {α : Type} (f : AstFold α) (acc : α) (g : GrantPlayPermSpec) : α :=
  let acc := f.expr.foldDurationExpr acc g.duration
  let acc := f.foldOption f.expr.foldValueExpr acc g.maxTotalManaValue?
  let acc := f.foldOption f.expr.foldCondition acc g.condition?
  let acc := f.foldOption f.expr.foldObjectPred acc g.filter?
  f.foldOption f.expr.foldPlayerExpr acc g.beneficiary?

def foldDelayedReturnSpec {α : Type} (f : AstFold α) (acc : α) : DelayedReturnSpec → α
  | .immediately _ u | .atNextEndStep _ u | .returnThenExileAtEndStep _ u =>
    f.foldDestOwnerSpec acc u
  | .returnIfThenExileAtEndStep p _ u =>
    let acc := f.expr.foldObjectPred acc p
    if f.sc acc then acc else f.foldDestOwnerSpec acc u

def foldExprCountRange {α : Type} (f : AstFold α) (acc : α) : ExprCountRange → α
  | .exact n | .upTo n => f.expr.foldValueExpr acc n
  | .between lo hi =>
    let acc := f.expr.foldValueExpr acc lo
    if f.sc acc then acc else f.expr.foldValueExpr acc hi
  | .anyNumber => acc

def foldMoveChoiceSpec {α : Type} (f : AstFold α) (acc : α) (c : MoveChoiceSpec) : α :=
  let acc := f.foldDestOwnerSpec acc c.chooser
  let acc := if f.sc acc then acc else f.foldExprCountRange acc c.count
  let acc := f.foldOption f.expr.foldObjectPred acc c.filter?
  let acc := f.foldOption f.foldGroupTargetConstraint acc c.groupConstraint?
  f.foldOption f.expr.foldObjectPred acc c.unlessMatching?

def foldMoveMods {α : Type} (f : AstFold α) (acc : α) (m : MoveMods) : α :=
  let acc := f.foldOption f.expr.foldObjectExpr acc m.attachTo?
  let acc := f.foldArray (fun a (_, v) => f.expr.foldValueExpr a v) acc m.enterCounters
  let acc := f.foldArray (fun a (p, _, v) =>
    let a := f.expr.foldObjectPred a p
    if f.sc a then a else f.expr.foldValueExpr a v) acc m.enterCountersIf
  let acc := f.foldOption f.foldDelayedReturnSpec acc m.delayedReturn?
  let acc := f.foldOption f.foldGrantPlayPermSpec acc m.grantPlayPerm?
  let acc := f.foldOption f.foldMoveChoiceSpec acc m.choice?
  f.foldArray f.foldKeywordAbility acc m.enterKeywords

def foldDelayedTokenAction {α : Type} (f : AstFold α) (acc : α) : DelayedTokenAction → α
  | .sacrificeAtEndStep | .exileAtEndStep | .exileAtEndOfCombat => acc
  | .sacrificeAtEndStepUnless c => f.expr.foldCondition acc c

def foldEnterMods {α : Type} (f : AstFold α) (acc : α) (m : EnterMods) : α :=
  let acc := f.foldOption f.expr.foldPlayerExpr acc m.attackingPlayer?
  let acc := f.foldOption f.expr.foldObjectExpr acc m.attachTo?
  let acc := f.foldArray (fun a (_, v) => f.expr.foldValueExpr a v) acc m.counters
  let acc := f.foldArray f.foldKeywordAbility acc m.grantKeywordsUntilEot
  f.foldOption f.foldDelayedTokenAction acc m.delayedAction?

def foldRecipientExpr {α : Type} (f : AstFold α) (acc : α) (r : RecipientExpr) : α :=
  let acc := f.onRecipientExpr r acc
  if f.sc acc then acc
  else
    match r with
    | .objects o => f.expr.foldObjectExpr acc o
    | .players p => f.expr.foldPlayerExpr acc p
    | .both o p =>
      let acc := f.expr.foldObjectExpr acc o
      if f.sc acc then acc else f.expr.foldPlayerExpr acc p
    | .targetSlot _ | .allTargets => acc

def foldDamageOp {α : Type} (f : AstFold α) (acc : α) : DamageOp → α
  | .deal src to amt _ =>
    let acc := f.expr.foldObjectExpr acc src
    let acc := if f.sc acc then acc else f.foldRecipientExpr acc to
    if f.sc acc then acc else f.expr.foldValueExpr acc amt
  | .fight a b _ =>
    let acc := f.expr.foldObjectExpr acc a
    if f.sc acc then acc else f.expr.foldObjectExpr acc b

def foldLifeOp {α : Type} (f : AstFold α) (acc : α) : LifeOp → α
  | .gain w a | .lose w a | .set w a =>
    let acc := f.expr.foldPlayerExpr acc w
    if f.sc acc then acc else f.expr.foldValueExpr acc a

def foldCounterModifyMode {α : Type} (f : AstFold α) (acc : α) : CounterModifyMode → α
  | .put _ c | .distribute _ c => f.expr.foldValueExpr acc c
  | .remove _ c => f.foldExprCountRange acc c
  | .moveAll src _ | .moveOne src _ | .copyFromLki src | .copyMissingKeywords src =>
    f.expr.foldObjectExpr acc src
  | .double _ | .putAnotherOfChosen => acc

def foldPermanentOp {α : Type} (f : AstFold α) (acc : α) : PermanentOp → α
  | .setTapped o _ ch? =>
    let acc := f.expr.foldObjectExpr acc o
    f.foldOption f.foldMoveChoiceSpec acc ch?
  | .modifyCounters m o ch? =>
    let acc := f.foldCounterModifyMode acc m
    let acc := if f.sc acc then acc else f.expr.foldObjectExpr acc o
    f.foldOption f.foldMoveChoiceSpec acc ch?
  | .attach a b _ =>
    let acc := f.expr.foldObjectExpr acc a
    if f.sc acc then acc else f.expr.foldObjectExpr acc b
  | .transform o | .turnFaceUp o | .setDesignation o _ _ | .reselectAttackTarget o _ =>
    f.expr.foldObjectExpr acc o
  | .phaseOut o p? =>
    let acc := f.expr.foldObjectExpr acc o
    f.foldOption f.expr.foldPlayerExpr acc p?
  | .assimilate o ch? _ =>
    let acc := f.expr.foldObjectExpr acc o
    f.foldOption f.foldMoveChoiceSpec acc ch?
  | .shareKeywords fromSc toObjs _ dur =>
    let acc := f.expr.foldObjectFilter acc fromSc
    let acc := if f.sc acc then acc else f.expr.foldObjectExpr acc toObjs
    if f.sc acc then acc else f.expr.foldDurationExpr acc dur

def foldInspectSource {α : Type} (f : AstFold α) (acc : α) : InspectSource → α
  | .topCards w c _ | .millCards w c =>
    let acc := f.expr.foldPlayerExpr acc w
    if f.sc acc then acc else f.expr.foldValueExpr acc c
  | .revealUntil w p c _ =>
    let acc := f.expr.foldPlayerExpr acc w
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc p
    if f.sc acc then acc else f.expr.foldValueExpr acc c
  | .allButBottom w | .outsideTheGame w _ => f.expr.foldPlayerExpr acc w

def foldInspectAction {α : Type} (f : AstFold α) (acc : α) : InspectAction → α
  | .takeMatching flt cnt dest mods _ _ =>
    let acc := f.expr.foldObjectPred acc flt
    let acc := if f.sc acc then acc else f.foldExprCountRange acc cnt
    let acc := if f.sc acc then acc else f.foldDestZoneSpec acc dest
    if f.sc acc then acc else f.foldMoveMods acc mods
  | .splitIntoPiles sp ch _ d1 d2 =>
    let acc := f.expr.foldPlayerExpr acc sp
    let acc := if f.sc acc then acc else f.expr.foldPlayerExpr acc ch
    let acc := if f.sc acc then acc else f.foldDestZoneSpec acc d1
    if f.sc acc then acc else f.foldDestZoneSpec acc d2
  | .distributeEachOpponent dest mods =>
    let acc := f.foldDestZoneSpec acc dest
    if f.sc acc then acc else f.foldMoveMods acc mods
  | .moveAll dest mods flt =>
    let acc := f.foldDestZoneSpec acc dest
    let acc := if f.sc acc then acc else f.foldMoveMods acc mods
    if f.sc acc then acc else f.expr.foldObjectPred acc flt
  | .none => acc

def foldInspectLibrarySpec {α : Type} (f : AstFold α) (acc : α) (s : InspectLibrarySpec) : α :=
  let acc := f.foldInspectSource acc s.source
  let acc := if f.sc acc then acc else f.foldInspectAction acc s.action
  if f.sc acc then acc else f.expr.foldPlayerExpr acc s.chooser

def foldSearchLibrarySpec {α : Type} (f : AstFold α) (acc : α) (s : SearchLibrarySpec) : α :=
  let acc := f.expr.foldPlayerExpr acc s.searcher
  let acc := if f.sc acc then acc else f.expr.foldZoneSetSpec acc s.zones
  let acc := if f.sc acc then acc else f.expr.foldObjectPred acc s.filter
  let acc := if f.sc acc then acc else f.foldExprCountRange acc s.count
  let acc := f.foldOption f.foldGroupTargetConstraint acc s.groupConstraint?
  let acc := if f.sc acc then acc else f.foldDestZoneSpec acc s.dest
  let acc := if f.sc acc then acc else f.foldMoveMods acc s.mods
  let acc := f.foldOption (fun a (d, m) =>
    let a := f.foldDestZoneSpec a d
    if f.sc a then a else f.foldMoveMods a m) acc s.secondDest?
  f.foldOption f.expr.foldCondition acc s.untapIf?

def foldResolutionChoiceKind {α : Type} (f : AstFold α) (acc : α) : ResolutionChoiceKind → α
  | .keyword ks => f.foldArray f.foldKeywordAbility acc ks
  | .creatureType | .color | .oddOrEven | .playerWithMostLife => acc

def foldPlayerOp {α : Type} (f : AstFold α) (acc : α) : PlayerOp → α
  | .drawCards w a | .scry w a | .surveil w a | .amass w _ a | .discover w a =>
    let acc := f.expr.foldPlayerExpr acc w
    if f.sc acc then acc else f.expr.foldValueExpr acc a
  | .inspectLibrary s => f.foldInspectLibrarySpec acc s
  | .searchLibrary s => f.foldSearchLibrarySpec acc s
  | .reveal w o cnt? =>
    let acc := f.expr.foldPlayerExpr acc w
    let acc := if f.sc acc then acc else f.expr.foldObjectExpr acc o
    f.foldOption f.foldExprCountRange acc cnt?
  | .shuffle w | .temptWithRing w => f.expr.foldPlayerExpr acc w
  | .addMana w spec =>
    let acc := f.expr.foldPlayerExpr acc w
    if f.sc acc then acc else f.foldManaProductionSpec acc spec
  | .proliferate w t tgt? =>
    let acc := f.expr.foldPlayerExpr acc w
    let acc := if f.sc acc then acc else f.expr.foldValueExpr acc t
    f.foldOption f.expr.foldObjectExpr acc tgt?
  | .explore o | .connive o => f.expr.foldObjectExpr acc o
  | .empowerPlaneswalker _ a => f.expr.foldValueExpr acc a
  | .setStatus w _ c? =>
    let acc := f.expr.foldPlayerExpr acc w
    f.foldOption f.expr.foldCondition acc c?
  | .choose w k =>
    let acc := f.expr.foldPlayerExpr acc w
    if f.sc acc then acc else f.foldResolutionChoiceKind acc k

def foldTurnOp {α : Type} (f : AstFold α) (acc : α) : TurnOp → α
  | .extraTurn w r? =>
    let acc := f.expr.foldPlayerExpr acc w
    f.foldOption f.foldRuleModification acc r?
  | .extraPhase _ _ _ _ _ | .extraStep _ _ | .endPhase _ => acc

def foldStackOp {α : Type} (f : AstFold α) (acc : α) : StackOp → α
  | .counterStack o _ _ | .chooseNewTargets o _ => f.expr.foldObjectExpr acc o
  | .copyStackObject o c _ =>
    let acc := f.expr.foldObjectExpr acc o
    if f.sc acc then acc else f.expr.foldValueExpr acc c
  | .mayCastOrPlay o p =>
    let acc := f.expr.foldObjectExpr acc o
    if f.sc acc then acc else f.foldGrantPlayPermSpec acc p

def foldForEachSpec {α : Type} (f : AstFold α) (acc : α) : ForEachSpec → α
  | .eachPlayer pf => f.expr.foldPlayerFilter acc pf
  | .eachObject o => f.expr.foldObjectExpr acc o
  | .eachTargetSlot => acc
  | .repeatTimes c => f.expr.foldValueExpr acc c

-- Layer 3: 16-way mutual Ability block

mutual

partial def foldGrantedAbility {α : Type} (f : AstFold α) (acc : α) : GrantedAbility → α
  | .keyword kw => f.foldKeywordAbility acc kw
  | .activated ab => foldActivatedAbility f acc ab
  | .triggered ab => foldTriggeredAbility f acc ab
  | .static sa => foldStaticAbility f acc sa

partial def foldCustomTokenSpec {α : Type} (f : AstFold α) (acc : α) (cs : CustomTokenSpec) : α :=
  let acc := f.foldOption f.expr.foldValueExpr acc cs.power?
  let acc := f.foldOption f.expr.foldValueExpr acc cs.toughness?
  let acc := f.foldArray f.foldKeywordAbility acc cs.keywords
  f.foldArray (foldGrantedAbility f) acc cs.abilities

partial def foldCopyModification {α : Type} (f : AstFold α) (acc : α) : CopyModification → α
  | .setName _ | .setBasePT _ _ | .addSupertypes _ | .addTypes _
  | .addSubtypes _ | .replaceCreatureSubtypes _ | .addColors _ | .removeSupertype _ => acc
  | .addKeywords ks => f.foldArray f.foldKeywordAbility acc ks
  | .addAbilities abs => f.foldArray (foldGrantedAbility f) acc abs

partial def foldTokenSpec {α : Type} (f : AstFold α) (acc : α) : TokenSpec → α
  | .predefined _ => acc
  | .custom cs => foldCustomTokenSpec f acc cs
  | .copyOf ref mods =>
    let acc := f.expr.foldObjectExpr acc ref
    if f.sc acc then acc else f.foldArray (foldCopyModification f) acc mods

partial def foldStaticReplacementSpec {α : Type} (f : AstFold α) (acc : α) :
    StaticReplacementSpec → α
  | .entersTapped subj c? =>
    let acc := f.foldStaticSubject acc subj
    f.foldOption f.expr.foldCondition acc c?
  | .entersTappedUnlessPay cs => f.foldCostSpec acc cs
  | .entersUntapped sc | .entersTappedAndAttacking sc
  | .saveFromDestroyRemoveCounters sc _ => f.expr.foldObjectFilter acc sc
  | .entersWithCounters subj _ cnt _ =>
    let acc := f.foldStaticSubject acc subj
    if f.sc acc then acc else f.expr.foldValueExpr acc cnt
  | .entersWithDesignation _ | .asEntersChoose _ | .exileOnLeaveStack
  | .entersTappedAndAttackingSameDefender => acc
  | .asEntersMayCopy flt dur mods _ =>
    let acc := f.expr.foldObjectFilter acc flt
    let acc := if f.sc acc then acc else f.expr.foldDurationExpr acc dur
    if f.sc acc then acc else f.foldArray (foldCopyModification f) acc mods
  | .exileInsteadOfDying sc tok? =>
    let acc := f.expr.foldObjectFilter acc sc
    f.foldOption (foldTokenSpec f) acc tok?
  | .multiplyTokens w _ | .extraDraw w _ _ | .unspentManaBecomesColorless w
  | .modifyLifeGain w _ _ | .replaceDrawWithRevealUntil w _ => f.expr.foldPlayerFilter acc w
  | .extraTokenWith w tp tok _ | .replaceTokens w tp tok =>
    let acc := f.expr.foldPlayerFilter acc w
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc tp
    if f.sc acc then acc else foldTokenSpec f acc tok
  | .extraDrawOnConnive w sc _ =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.expr.foldObjectFilter acc sc
  | .modifyCountersPut sc _ byP? _ _ =>
    let acc := f.expr.foldObjectFilter acc sc
    f.foldOption f.expr.foldPlayerFilter acc byP?
  | .preventDamage subj amt? =>
    let acc := f.foldStaticSubject acc subj
    f.foldOption f.expr.foldValueExpr acc amt?
  | .preventDamageToPlayer w amt? =>
    let acc := f.expr.foldPlayerFilter acc w
    f.foldOption f.expr.foldValueExpr acc amt?
  | .modifyDamage sc _ rec _ addAmt =>
    let acc := f.expr.foldObjectFilter acc sc
    let acc := if f.sc acc then acc else f.expr.foldRecipientFilter acc rec
    if f.sc acc then acc else f.expr.foldValueExpr acc addAmt
  | .healOtherDamageWhenDealt subj => f.foldStaticSubject acc subj
  | .all specs => f.foldArray (foldStaticReplacementSpec f) acc specs

partial def foldEmblemSpec {α : Type} (f : AstFold α) (acc : α) (e : EmblemSpec) : α :=
  let acc := f.foldArray (foldStaticAbility f) acc e.staticAbilities
  let acc := f.foldArray (foldTriggeredAbility f) acc e.triggeredAbilities
  f.foldArray (foldActivatedAbility f) acc e.activatedAbilities

partial def foldCreateOp {α : Type} (f : AstFold α) (acc : α) : CreateOp → α
  | .tokens who cnt spec mods =>
    let acc := f.expr.foldPlayerExpr acc who
    let acc := if f.sc acc then acc else f.expr.foldValueExpr acc cnt
    let acc := if f.sc acc then acc else foldTokenSpec f acc spec
    if f.sc acc then acc else f.foldEnterMods acc mods
  | .emblem who emb =>
    let acc := f.expr.foldPlayerExpr acc who
    if f.sc acc then acc else foldEmblemSpec f acc emb

partial def foldDelayedTriggerSpec {α : Type} (f : AstFold α) (acc : α)
    (d : DelayedTriggerSpec) : α :=
  if f.skipDelayed d then acc
  else
    let acc := f.foldTriggerPattern acc d.pattern
    let acc := if f.sc acc then acc else f.expr.foldDurationExpr acc d.duration
    let acc := f.foldOption f.expr.foldCondition acc d.interveningIf?
    if f.sc acc then acc else foldEffect f acc d.effect

partial def foldModalSpec {α : Type} (f : AstFold α) (acc : α) (m : ModalSpec) : α :=
  let acc := f.expr.foldValueExpr acc m.minModes
  let acc := if f.sc acc then acc else f.expr.foldValueExpr acc m.maxModes
  let acc := f.foldOption (fun a (c, lo, hi) =>
    let a := f.expr.foldCondition a c
    let a := if f.sc a then a else f.expr.foldValueExpr a lo
    if f.sc a then a else f.expr.foldValueExpr a hi) acc m.altCountIf?
  f.foldArray (foldEffect f) acc m.modes

partial def foldInstallEffectOp {α : Type} (f : AstFold α) (acc : α) : InstallEffectOp → α
  | .applyContinuous dur aff mod =>
    let acc := f.expr.foldDurationExpr acc dur
    let acc := if f.sc acc then acc else f.expr.foldObjectExpr acc aff
    if f.sc acc then acc else foldContinuousModification f acc mod
  | .applyRule dur r =>
    let acc := f.expr.foldDurationExpr acc dur
    if f.sc acc then acc else f.foldRuleModification acc r
  | .applyReplacement dur spec =>
    let acc := f.expr.foldDurationExpr acc dur
    if f.sc acc then acc else foldStaticReplacementSpec f acc spec
  | .createDelayedTrigger spec => foldDelayedTriggerSpec f acc spec

partial def foldInstruction {α : Type} (f : AstFold α) (acc : α) (instr : Instruction) : α :=
  let acc := f.onInstruction instr acc
  if f.sc acc || f.skipInstructionChildren instr then acc
  else
    match instr with
    | .moveZone objs dest _ mods =>
      let acc := f.expr.foldObjectExpr acc objs
      let acc := if f.sc acc then acc else f.foldDestZoneSpec acc dest
      if f.sc acc then acc else f.foldMoveMods acc mods
    | .create op => foldCreateOp f acc op
    | .permanent op => f.foldPermanentOp acc op
    | .damage op => f.foldDamageOp acc op
    | .life op => f.foldLifeOp acc op
    | .player op => f.foldPlayerOp acc op
    | .turn op => f.foldTurnOp acc op
    | .stack op => f.foldStackOp acc op
    | .installEffect op => foldInstallEffectOp f acc op
    | .queueReflexiveTrigger ab => foldTriggeredAbility f acc ab
    | .noop => acc
    | .seq steps => f.foldArray (foldInstruction f) acc steps
    | .bind v step cont =>
      let acc := foldInstruction f acc step
      if f.sc acc || f.skipBoundBody v then acc else foldInstruction f acc cont
    | .ifCond cond t e =>
      let acc := f.expr.foldCondition acc cond
      let acc := if f.sc acc then acc else foldInstruction f acc t
      if f.sc acc then acc else foldInstruction f acc e
    | .optional who cost? y n _ =>
      let acc := f.expr.foldPlayerExpr acc who
      let acc := f.foldOption f.foldCostSpec acc cost?
      let shadowY :=
        match cost?.bind (·.bindVar?) with
        | some v => f.skipBoundBody v
        | none => false
      let acc := if f.sc acc || shadowY then acc else foldInstruction f acc y
      if f.sc acc then acc else foldInstruction f acc n
    | .unlessPays payer cost u =>
      let acc := f.expr.foldPlayerExpr acc payer
      let acc := if f.sc acc then acc else f.foldCostSpec acc cost
      if f.sc acc then acc else foldInstruction f acc u
    | .chooseModes spec => foldModalSpec f acc spec
    | .forEach iter v body =>
      let acc := f.foldForEachSpec acc iter
      if f.sc acc || f.skipBoundBody v then acc else foldInstruction f acc body

partial def foldEffect {α : Type} (f : AstFold α) (acc : α) (eff : Effect) : α :=
  if f.skipEffect eff then acc
  else
    let acc := f.foldTargetSpec acc eff.targets
    if f.sc acc then acc else foldInstruction f acc eff.body

partial def foldActivatedAbility {α : Type} (f : AstFold α) (acc : α)
    (ab : ActivatedAbility) : α :=
  if f.skipActivated ab then acc
  else
    let acc := f.foldCostSpec acc ab.cost
    let acc := if f.sc acc then acc else foldEffect f acc ab.effect
    let acc := f.foldOption f.expr.foldCondition acc ab.condition?
    let acc := f.foldArray f.foldActivationCostReduction acc ab.costReductions
    f.foldOption f.foldActivationMechanicTag acc ab.tag?

partial def foldTriggeredAbility {α : Type} (f : AstFold α) (acc : α)
    (ab : TriggeredAbility) : α :=
  if f.skipTriggered ab then acc
  else
    let acc := f.foldTriggerPattern acc ab.pattern
    let acc := f.foldOption f.expr.foldCondition acc ab.interveningIf?
    if f.sc acc then acc else foldEffect f acc ab.effect

partial def foldContinuousModification {α : Type} (f : AstFold α) (acc : α) :
    ContinuousModification → α
  | .modifyTypes _ | .addAllCreatureTypes | .modifyColors _ | .loseAllAbilities => acc
  | .grantKeywords ks | .loseKeywords ks => f.foldArray f.foldKeywordAbility acc ks
  | .grantActivated abs => f.foldArray (foldActivatedAbility f) acc abs
  | .grantTriggered abs => f.foldArray (foldTriggeredAbility f) acc abs
  | .grantStatic sas => f.foldArray (foldStaticAbility f) acc sas
  | .copyActivatedFrom src => f.expr.foldObjectFilter acc src
  | .setBasePT p? t? =>
    let acc := f.foldOption f.expr.foldValueExpr acc p?
    f.foldOption f.expr.foldValueExpr acc t?
  | .modifyPT p t =>
    let acc := f.expr.foldValueExpr acc p
    if f.sc acc then acc else f.expr.foldValueExpr acc t
  | .gainControl who => f.expr.foldPlayerExpr acc who
  | .exchangeControl o => f.expr.foldObjectExpr acc o
  | .becomeCopyOf src mods =>
    let acc := f.expr.foldObjectExpr acc src
    if f.sc acc then acc else f.foldArray (foldCopyModification f) acc mods
  | .applyRule r => f.foldRuleModification acc r
  | .all ms => f.foldArray (foldContinuousModification f) acc ms

partial def foldStaticAbility {α : Type} (f : AstFold α) (acc : α) : StaticAbility → α
  | .characteristicDefining cda => f.foldCdaSpec acc cda
  | .continuous cond? sc mod =>
    let acc := f.foldOption f.expr.foldCondition acc cond?
    let acc := if f.sc acc then acc else f.expr.foldObjectFilter acc sc
    if f.sc acc then acc else foldContinuousModification f acc mod
  | .ruleModifying cond? rule =>
    let acc := f.foldOption f.expr.foldCondition acc cond?
    if f.sc acc then acc else f.foldRuleModification acc rule
  | .costModifier cond? tgt mod =>
    let acc := f.foldOption f.expr.foldCondition acc cond?
    let acc := if f.sc acc then acc else f.foldCostTargetSpec acc tgt
    if f.sc acc then acc else f.foldCostModification acc mod
  | .replacement cond? spec =>
    let acc := f.foldOption f.expr.foldCondition acc cond?
    if f.sc acc then acc else foldStaticReplacementSpec f acc spec
  | .enchantRestriction slot => f.foldTargetSlot acc slot

end

def foldSpellAbility {α : Type} (f : AstFold α) (acc : α) (sa : SpellAbility) : α :=
  let acc := f.foldEffect acc sa.effect
  if f.sc acc then acc else f.foldArray f.foldAdditionalCostSpec acc sa.additionalCosts

end AstFold

/-! ### 2. Total `AstTransform` -/

/-- Exhaustive structural rewriter over the full Card AST (`Expr`, `ManaSpec`,
`Cost`, `Keywords`, `Targeting`, `TriggerPattern`, `Ability`). -/
structure AstTransform where
  expr : ExprTransform := {}
  onRecipientExpr : RecipientExpr → RecipientExpr := id
  /-- Optional pre-traversal override on `Instruction`. Return `some instr'` to
  control recursion explicitly (e.g., lexical binder renaming in `normalizeBoundVars`). -/
  onInstr? : Instruction → Option Instruction := fun _ => none
  /-- Post-traversal hook applied after structurally rewriting an `Instruction`'s children. -/
  onInstrPost : Instruction → Instruction := id
  /-- Post-traversal hook applied after structurally rewriting a `ContinuousModification`'s children. -/
  onContinuousModPost : ContinuousModification → ContinuousModification := id
  /-- Optional override on `Effect` (e.g., guarding nested effects that declare their
  own target slots). -/
  onEffect? : Effect → Option Effect := fun _ => none
  /-- Optional override on `ActivatedAbility` (e.g., resetting lexical binder depth in
  granted activated abilities or guarding `costReductions` on targeted abilities). -/
  onActivatedAbility? : ActivatedAbility → Option ActivatedAbility := fun _ => none
  /-- Optional override on `TriggeredAbility` (e.g., resetting lexical binder depth in
  granted triggered abilities). -/
  onTriggeredAbility? : TriggeredAbility → Option TriggeredAbility := fun _ => none
  /-- Optional override on `DelayedTriggerSpec` (e.g., custom scoping of delayed triggers). -/
  onDelayedTriggerSpec? : DelayedTriggerSpec → Option DelayedTriggerSpec := fun _ => none

namespace AstTransform

-- Layer 2: ManaSpec

def mapManaPoolPalette (tr : AstTransform) : ManaPoolPalette → ManaPoolPalette
  | .explicit ts => .explicit ts
  | .anyColor => .anyColor
  | .chosenColorOnSource => .chosenColorOnSource
  | .commanderColorIdentity who => .commanderColorIdentity (tr.expr.mapPlayerExpr who)
  | .colorsAmong objs => .colorsAmong (tr.expr.mapObjectExpr objs)
  | .typesLandsCouldProduce lands => .typesLandsCouldProduce (tr.expr.mapObjectExpr lands)

def mapManaSpec (tr : AstTransform) : ManaSpec → ManaSpec
  | .sequence items => .sequence (items.map fun (t, v) => (t, tr.expr.mapValueExpr v))
  | .oneOf pal amt => .oneOf (tr.mapManaPoolPalette pal) (tr.expr.mapValueExpr amt)
  | .combination pal amt => .combination (tr.mapManaPoolPalette pal) (tr.expr.mapValueExpr amt)
  | .colorAmong pal incC => .colorAmong (tr.mapManaPoolPalette pal) incC

def mapManaProductionSpec (tr : AstTransform) (m : ManaProductionSpec) : ManaProductionSpec :=
  { m with spec := tr.mapManaSpec m.spec }

-- Layer 2: Cost

def mapCostCountSpec (tr : AstTransform) : CostCountSpec → CostCountSpec
  | .count n => .count (tr.expr.mapValueExpr n)
  | .anyNumber => .anyNumber
  | .totalPowerAtLeast n => .totalPowerAtLeast (tr.expr.mapValueExpr n)
  | .totalManaValueAtLeast n => .totalManaValueAtLeast (tr.expr.mapValueExpr n)
  | .totalManaSymbolsAtLeast col? n => .totalManaSymbolsAtLeast col? (tr.expr.mapValueExpr n)

def mapSelfOrFilter (tr : AstTransform) : SelfOrFilter → SelfOrFilter
  | .self => .self
  | .filter pred => .filter (tr.expr.mapObjectPred pred)

def mapDiscardCostTarget (tr : AstTransform) : DiscardCostTarget → DiscardCostTarget
  | .self => .self
  | .hand => .hand
  | .random => .random
  | .matching pred => .matching (tr.expr.mapObjectPred pred)

def mapCounterCostTarget (tr : AstTransform) : CounterCostTarget → CounterCostTarget
  | .self => .self
  | .filter pred => .filter (tr.expr.mapObjectPred pred)
  | .payer => .payer

mutual

partial def mapCostItem (tr : AstTransform) : CostItem → CostItem
  | .mana c => .mana c
  | .loyalty s => .loyalty s
  | .tapSelf => .tapSelf
  | .untapSelf => .untapSelf
  | .tapObjects cnt flt => .tapObjects (tr.mapCostCountSpec cnt) (tr.expr.mapObjectPred flt)
  | .payLife amt => .payLife (tr.expr.mapValueExpr amt)
  | .sacrifice cnt what => .sacrifice (tr.mapCostCountSpec cnt) (tr.mapSelfOrFilter what)
  | .discard cnt what => .discard (tr.mapCostCountSpec cnt) (tr.mapDiscardCostTarget what)
  | .exile cnt zs what ce =>
    .exile (tr.mapCostCountSpec cnt) (tr.expr.mapZoneSetSpec zs) (tr.mapSelfOrFilter what) ce
  | .removeCounters cnt k? what =>
    .removeCounters (tr.mapCostCountSpec cnt) k? (tr.mapSelfOrFilter what)
  | .putCounters cnt k tgt =>
    .putCounters (tr.expr.mapValueExpr cnt) k (tr.mapCounterCostTarget tgt)
  | .returnToHand cnt what => .returnToHand (tr.mapCostCountSpec cnt) (tr.mapSelfOrFilter what)
  | .putOnLibrary cnt zs what pos =>
    .putOnLibrary (tr.mapCostCountSpec cnt) (tr.expr.mapZoneSetSpec zs) (tr.mapSelfOrFilter what) pos
  | .behold sub => .behold sub
  | .reveal cnt flt => .reveal (tr.mapCostCountSpec cnt) (tr.expr.mapObjectPred flt)
  | .waterbend amt => .waterbend (tr.expr.mapValueExpr amt)
  | .or choices => .or (choices.map (mapCostSpec tr))

partial def mapCostSpec (tr : AstTransform) (cs : CostSpec) : CostSpec :=
  { cs with items := cs.items.map (mapCostItem tr) }

end

def mapAdditionalCostSpec (tr : AstTransform) (ac : AdditionalCostSpec) : AdditionalCostSpec :=
  { ac with cost := tr.mapCostSpec ac.cost }

def mapAlternativeCostSpec (tr : AstTransform) (ac : AlternativeCostSpec) : AlternativeCostSpec :=
  { ac with
    cost := tr.mapCostSpec ac.cost
    condition? := ac.condition?.map tr.expr.mapCondition }

-- Layer 2: Keywords

def mapQualityFilter (tr : AstTransform) : QualityFilter → QualityFilter
  | .color c => .color (tr.expr.mapColorRef c)
  | .cardType t => .cardType t
  | .subtype s => .subtype (tr.expr.mapSubtypeRef s)
  | .objectPred p => .objectPred (tr.expr.mapObjectPred p)
  | .multicolored => .multicolored

def mapProtectionQuality (tr : AstTransform) : ProtectionQuality → ProtectionQuality
  | .color c => .color (tr.expr.mapColorRef c)
  | .cardType t => .cardType t
  | .chosenCardType => .chosenCardType
  | .subtype s => .subtype (tr.expr.mapSubtypeRef s)
  | .quality p => .quality (tr.expr.mapObjectPred p)
  | .everything => .everything
  | .allColors => .allColors
  | .colorless => .colorless

def mapKeywordAbility (tr : AstTransform) : KeywordAbility → KeywordAbility
  | .simple k => .simple k
  | .hexproof q? => .hexproof (q?.map tr.mapQualityFilter)
  | .ward c => .ward (tr.mapCostSpec c)
  | .protection q => .protection (tr.mapProtectionQuality q)
  | .landwalk pred => .landwalk (tr.expr.mapObjectPred pred)
  | .toxic n => .toxic n
  | .affinity flt => .affinity (tr.expr.mapObjectFilter flt)
  | .equip pred c => .equip (tr.expr.mapObjectPred pred) (tr.mapCostSpec c)
  | .cycling pred? c => .cycling (pred?.map tr.expr.mapObjectPred) (tr.mapCostSpec c)
  | .kicker c => .kicker (tr.mapCostSpec c)
  | .gift k => .gift k
  | .flashback c => .flashback (tr.mapCostSpec c)
  | .morph c => .morph (tr.mapCostSpec c)
  | .impending n c => .impending n (tr.mapCostSpec c)
  | .sneak c => .sneak (tr.mapCostSpec c)
  | .crew n => .crew n
  | .teamwork n => .teamwork n
  | .beamMeUp c => .beamMeUp (tr.mapCostSpec c)
  | .squad c => .squad (tr.mapCostSpec c)
  | .multikicker c => .multikicker (tr.mapCostSpec c)
  | .suspend n c => .suspend n (tr.mapCostSpec c)
  | .replicate c => .replicate (tr.mapCostSpec c)
  | .hideaway n => .hideaway n

-- Layer 2: Targeting

def mapGroupTargetConstraint (tr : AstTransform) : GroupTargetConstraint → GroupTargetConstraint
  | .totalManaValueAtMost cap => .totalManaValueAtMost (tr.expr.mapValueExpr cap)
  | .shareCharacteristic ch => .shareCharacteristic ch
  | .distinctControllers => .distinctControllers
  | .distinctNames => .distinctNames
  | .distinctCardTypes => .distinctCardTypes

def mapRecipientPred (tr : AstTransform) : RecipientPred → RecipientPred
  | .any => .any
  | .otherThan ref => .otherThan (tr.expr.mapObjectRef ref)
  | .filtered op pf => .filtered (tr.expr.mapObjectPred op) (tr.expr.mapPlayerFilter pf)

partial def mapTargetDomain (tr : AstTransform) : TargetDomain → TargetDomain
  | .object zs pred => .object (tr.expr.mapZoneSetSpec zs) (tr.expr.mapObjectPred pred)
  | .player pf => .player (tr.expr.mapPlayerFilter pf)
  | .anyTarget rp => .anyTarget (tr.mapRecipientPred rp)
  | .stackAbility ctrl src =>
    .stackAbility (tr.expr.mapPlayerFilter ctrl) (tr.expr.mapObjectPred src)
  | .anyOf ds => .anyOf (ds.map (mapTargetDomain tr))

def mapTargetSlot (tr : AstTransform) (sl : TargetSlot) : TargetSlot :=
  { sl with
    domain := tr.mapTargetDomain sl.domain
    division? := sl.division?.map fun (dk, v) => (dk, tr.expr.mapValueExpr v)
    groupConstraint? := sl.groupConstraint?.map tr.mapGroupTargetConstraint
    forEach? := sl.forEach?.map tr.expr.mapPlayerFilter
    altDomainIf? := sl.altDomainIf?.map fun (c, d) => (tr.expr.mapCondition c, tr.mapTargetDomain d)
    onlyIf? := sl.onlyIf?.map tr.expr.mapCondition
    xBound? := sl.xBound?.map tr.expr.mapValueExpr }

def mapCrossSlotRelation (tr : AstTransform) : CrossSlotRelation → CrossSlotRelation
  | .distinct => .distinct
  | .group gc => .group (tr.mapGroupTargetConstraint gc)

def mapCrossSlotConstraint (tr : AstTransform) (c : CrossSlotConstraint) : CrossSlotConstraint :=
  { c with relation := tr.mapCrossSlotRelation c.relation }

def mapTargetSpec (tr : AstTransform) (ts : TargetSpec) : TargetSpec :=
  { slots := ts.slots.map tr.mapTargetSlot
    crossSlotConstraints := ts.crossSlotConstraints.map tr.mapCrossSlotConstraint }

-- Layer 2: TriggerPattern

def mapTurnOwnerSpec (tr : AstTransform) : TurnOwnerSpec → TurnOwnerSpec
  | .player pf => .player (tr.expr.mapPlayerFilter pf)
  | .controllerOf oe => .controllerOf (tr.expr.mapObjectExpr oe)

def mapZoneEndpointSpec (tr : AstTransform) : ZoneEndpointSpec → ZoneEndpointSpec
  | .any => .any
  | .inZones zs => .inZones (tr.expr.mapZoneSetSpec zs)
  | .notIn z => .notIn z

def mapAttackTargetFilter (tr : AstTransform) : AttackTargetFilter → AttackTargetFilter
  | .any => .any
  | .player pf => .player (tr.expr.mapPlayerFilter pf)
  | .playerOrPlaneswalker pf => .playerOrPlaneswalker (tr.expr.mapPlayerFilter pf)

def mapTargetSubjectFilter (tr : AstTransform) : TargetSubjectFilter → TargetSubjectFilter
  | .object pred => .object (tr.expr.mapObjectPred pred)
  | .playerOrPermanent => .playerOrPermanent

partial def mapTriggerPattern (tr : AstTransform) : TriggerPattern → TriggerPattern
  | .zoneChange subj fromZ toZ verb? actor? =>
    .zoneChange (tr.expr.mapObjectPred subj) (tr.mapZoneEndpointSpec fromZ)
      (tr.mapZoneEndpointSpec toZ) verb? (actor?.map tr.expr.mapPlayerFilter)
  | .createTokens who tp =>
    .createTokens (tr.expr.mapPlayerFilter who) (tr.expr.mapObjectPred tp)
  | .sacrifice who subj =>
    .sacrifice (tr.expr.mapPlayerFilter who) (tr.expr.mapObjectPred subj)
  | .drawCard who ex => .drawCard (tr.expr.mapPlayerFilter who) ex
  | .discard who cp cyc =>
    .discard (tr.expr.mapPlayerFilter who) (tr.expr.mapObjectPred cp) cyc
  | .becomesTapped subj yt ft ck => .becomesTapped (tr.expr.mapObjectPred subj) yt ft ck
  | .becomesUntapped subj => .becomesUntapped (tr.expr.mapObjectPred subj)
  | .phasesOut subj => .phasesOut (tr.expr.mapObjectPred subj)
  | .becomesUnattached att host =>
    .becomesUnattached (tr.expr.mapObjectPred att) (tr.expr.mapObjectPred host)
  | .controlLost subj fc =>
    .controlLost (tr.expr.mapObjectPred subj) (tr.expr.mapPlayerFilter fc)
  | .putCounters putter? k? subj =>
    .putCounters (putter?.map tr.expr.mapPlayerFilter) k? (tr.expr.mapObjectPred subj)
  | .attacks att tgt al ma mp =>
    .attacks (tr.expr.mapObjectPred att) (tr.mapAttackTargetFilter tgt) al ma mp
  | .blocks b => .blocks (tr.expr.mapObjectPred b)
  | .becomesBlocked a => .becomesBlocked (tr.expr.mapObjectPred a)
  | .exerts s => .exerts (tr.expr.mapObjectPred s)
  | .damageDealt src rec co nco yt =>
    .damageDealt (tr.expr.mapObjectPred src) (tr.expr.mapRecipientFilter rec) co nco yt
  | .gainLife who => .gainLife (tr.expr.mapPlayerFilter who)
  | .loseLife who => .loseLife (tr.expr.mapPlayerFilter who)
  | .castSpell caster sp fz ms prep nth tgt? msc? =>
    .castSpell (tr.expr.mapPlayerFilter caster) (tr.expr.mapObjectPred sp) fz ms prep nth
      (tgt?.map tr.expr.mapRecipientFilter) msc?
  | .activateAbility act src k =>
    .activateAbility (tr.expr.mapPlayerFilter act) (tr.expr.mapObjectPred src) k
  | .becomesTarget subj byCtrl sk =>
    .becomesTarget (tr.mapTargetSubjectFilter subj) (tr.expr.mapPlayerFilter byCtrl) sk
  | .spellCountered sp => .spellCountered (tr.expr.mapObjectPred sp)
  | .playerAction who act => .playerAction (tr.expr.mapPlayerFilter who) act
  | .stepBegins st who => .stepBegins st (tr.mapTurnOwnerSpec who)
  | .stackObjectResolves p => .stackObjectResolves (tr.expr.mapObjectPred p)
  | .abilityTriggers s => .abilityTriggers (tr.expr.mapObjectPred s)
  | .whenCond inner c => .whenCond (mapTriggerPattern tr inner) (tr.expr.mapCondition c)
  | .or a b => .or (mapTriggerPattern tr a) (mapTriggerPattern tr b)

-- Layer 3: Ability supporting types

def mapActivationMechanicTag (tr : AstTransform) : ActivationMechanicTag → ActivationMechanicTag
  | .equip pred? => .equip (pred?.map tr.expr.mapObjectPred)
  | .cycling sub? => .cycling sub?
  | .boast => .boast
  | .powerUp => .powerUp
  | .exhaust => .exhaust
  | .crew n => .crew n
  | .station => .station
  | .loyalty => .loyalty

def mapActivationCostReduction (tr : AstTransform)
    (r : ActivationCostReduction) : ActivationCostReduction :=
  { amount := tr.expr.mapValueExpr r.amount
    condition? := r.condition?.map tr.expr.mapCondition }

def mapCdaSpec (tr : AstTransform) : CdaSpec → CdaSpec
  | .setPT p? t? => .setPT (p?.map tr.expr.mapValueExpr) (t?.map tr.expr.mapValueExpr)
  | .setTypes m => .setTypes m
  | .allCreatureTypes => .allCreatureTypes
  | .setColors cs => .setColors cs

def mapStaticSubject (tr : AstTransform) : StaticSubject → StaticSubject
  | .self => .self
  | .matching flt => .matching (tr.expr.mapObjectFilter flt)

def mapStaticPlayerRule (tr : AstTransform) : StaticPlayerRule → StaticPlayerRule
  | .maxHandSize w lim => .maxHandSize (tr.expr.mapPlayerFilter w) lim
  | .additionalLands w n => .additionalLands (tr.expr.mapPlayerFilter w) n
  | .cantGainLife w => .cantGainLife (tr.expr.mapPlayerFilter w)
  | .cantLoseGame w => .cantLoseGame (tr.expr.mapPlayerFilter w)
  | .dontLoseForZeroLife w => .dontLoseForZeroLife (tr.expr.mapPlayerFilter w)
  | .cantWinGame w => .cantWinGame (tr.expr.mapPlayerFilter w)
  | .hexproof w q? => .hexproof (tr.expr.mapPlayerFilter w) (q?.map tr.mapQualityFilter)
  | .protectionFrom w q => .protectionFrom (tr.expr.mapPlayerFilter w) (tr.mapProtectionQuality q)
  | .cantCastSpells w p => .cantCastSpells (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p)
  | .cantSacrifice w p => .cantSacrifice (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p)
  | .cantAttack w => .cantAttack (tr.expr.mapPlayerFilter w)
  | .activateAsThoughHaste w sc =>
    .activateAsThoughHaste (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectFilter sc)
  | .extraAbilityActivation tag sc n =>
    .extraAbilityActivation (tr.mapActivationMechanicTag tag) (tr.expr.mapObjectFilter sc) n
  | .lifeTotalCantChange w => .lifeTotalCantChange (tr.expr.mapPlayerFilter w)
  | .forbidAbilityActivation w tag =>
    .forbidAbilityActivation (tr.expr.mapPlayerFilter w) (tr.mapActivationMechanicTag tag)
  | .gainDesignation w d => .gainDesignation (tr.expr.mapPlayerFilter w) d
  | .controlPlayer w => .controlPlayer (tr.expr.mapPlayerFilter w)

def mapStaticPlayRule (tr : AstTransform) : StaticPlayRule → StaticPlayRule
  | .lookAtTopOfLibrary w rev => .lookAtTopOfLibrary (tr.expr.mapPlayerFilter w) rev
  | .mayPlayFrom w z p la le anyC free once z2? ec? bmu crs =>
    .mayPlayFrom (tr.expr.mapPlayerFilter w) z (tr.expr.mapObjectPred p)
      la le anyC free once z2? ec? bmu crs
  | .castAsThoughFlash w p ts nth =>
    .castAsThoughFlash (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p) ts nth
  | .spellCantBeCountered p? => .spellCantBeCountered (p?.map tr.expr.mapObjectPred)
  | .nextSpellCantBeCountered w p =>
    .nextSpellCantBeCountered (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p)
  | .grantKeywordToSpells w p kw nextOnly =>
    .grantKeywordToSpells (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p)
      (tr.mapKeywordAbility kw) nextOnly
  | .castRestriction c => .castRestriction (tr.expr.mapCondition c)
  | .mayBeginOnBattlefield => .mayBeginOnBattlefield
  | .canBeCommander => .canBeCommander
  | .activateLoyaltyAsInstant w p =>
    .activateLoyaltyAsInstant (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p)

def mapStaticCombatRule (tr : AstTransform) : StaticCombatRule → StaticCombatRule
  | .cantAttack s => .cantAttack (tr.mapStaticSubject s)
  | .cantAttackAlone s => .cantAttackAlone (tr.mapStaticSubject s)
  | .cantAttackUnless s c => .cantAttackUnless (tr.mapStaticSubject s) (tr.expr.mapCondition c)
  | .attackTax ap df cs =>
    .attackTax (tr.expr.mapObjectPred ap) (tr.expr.mapPlayerFilter df) (tr.mapCostSpec cs)
  | .attackPlaneswalkerTax ap pp cs =>
    .attackPlaneswalkerTax (tr.expr.mapObjectPred ap) (tr.expr.mapObjectPred pp) (tr.mapCostSpec cs)
  | .cantAttackPlayer ap df pw? incl =>
    .cantAttackPlayer (tr.expr.mapObjectPred ap) (tr.expr.mapPlayerFilter df)
      (pw?.map tr.expr.mapObjectPred) incl
  | .attacksEachCombatIfAble s => .attacksEachCombatIfAble (tr.mapStaticSubject s)
  | .goaded s => .goaded (tr.mapStaticSubject s)
  | .mayExertAsItAttacks s once => .mayExertAsItAttacks (tr.mapStaticSubject s) once
  | .attackDespiteDefender s => .attackDespiteDefender (tr.mapStaticSubject s)
  | .maxAttackersPerPermanent s n => .maxAttackersPerPermanent (tr.mapStaticSubject s) n
  | .cantBlock s c? => .cantBlock (tr.mapStaticSubject s) (c?.map tr.expr.mapCondition)
  | .cantBlockMatching bp ap =>
    .cantBlockMatching (tr.expr.mapObjectPred bp) (tr.expr.mapObjectPred ap)
  | .cantBeBlocked s => .cantBeBlocked (tr.mapStaticSubject s)
  | .cantBeBlockedBy s bp => .cantBeBlockedBy (tr.mapStaticSubject s) (tr.expr.mapObjectPred bp)
  | .minBlockers s n => .minBlockers (tr.mapStaticSubject s) n
  | .maxBlockers s n => .maxBlockers (tr.mapStaticSubject s) n
  | .assignCombatDamageByToughness sc onlyGt =>
    .assignCombatDamageByToughness (tr.expr.mapObjectFilter sc) onlyGt
  | .assignNegativePowerAsPositive s => .assignNegativePowerAsPositive (tr.mapStaticSubject s)

def mapStaticTriggerRule (tr : AstTransform) : StaticTriggerRule → StaticTriggerRule
  | .extraTrigger sc n ev? =>
    .extraTrigger (tr.expr.mapObjectFilter sc) n (ev?.map tr.expr.mapEventPattern)
  | .suppressEnteringTriggers sc => .suppressEnteringTriggers (tr.expr.mapObjectFilter sc)

def mapStaticGameRule (tr : AstTransform) : StaticGameRule → StaticGameRule
  | .doesntUntapDuringUntapStep s c? =>
    .doesntUntapDuringUntapStep (tr.mapStaticSubject s) (c?.map tr.expr.mapCondition)
  | .untapDuringOthersUntapStep sc => .untapDuringOthersUntapStep (tr.expr.mapObjectFilter sc)
  | .mayChooseNotToUntap s => .mayChooseNotToUntap (tr.mapStaticSubject s)
  | .cantBecomeUntapped s => .cantBecomeUntapped (tr.mapStaticSubject s)
  | .crewStationPowerMultiplier s n => .crewStationPowerMultiplier (tr.mapStaticSubject s) n
  | .cantBeBeamedUp s => .cantBeBeamedUp (tr.mapStaticSubject s)
  | .cantPhaseIn sc => .cantPhaseIn (tr.expr.mapObjectFilter sc)
  | .cantBeTargetedBy s sp ctrl abOnly =>
    .cantBeTargetedBy (tr.mapStaticSubject s) (tr.expr.mapObjectPred sp)
      (tr.expr.mapPlayerFilter ctrl) abOnly
  | .lockNonManaDuringPhase ph w => .lockNonManaDuringPhase ph (tr.expr.mapPlayerFilter w)
  | .planeswalkersSurviveZeroLoyalty sc =>
    .planeswalkersSurviveZeroLoyalty (tr.expr.mapObjectFilter sc)
  | .cantHaveCountersPutOn sc k? => .cantHaveCountersPutOn (tr.expr.mapObjectFilter sc) k?
  | .legendRuleDisabled w => .legendRuleDisabled (tr.expr.mapPlayerFilter w)

def mapCostTargetSpec (tr : AstTransform) : CostTargetSpec → CostTargetSpec
  | .thisSpell => .thisSpell
  | .spells caster pred nth notFrom az =>
    .spells (tr.expr.mapPlayerFilter caster) (tr.expr.mapObjectPred pred) nth notFrom az
  | .abilities act tag? sc tgt? nth =>
    .abilities (tr.expr.mapPlayerFilter act) (tag?.map tr.mapActivationMechanicTag)
      (tr.expr.mapObjectFilter sc) (tgt?.map tr.expr.mapObjectPred) nth

def mapCostModification (tr : AstTransform) : CostModification → CostModification
  | .reduceGeneric v => .reduceGeneric (tr.expr.mapValueExpr v)
  | .increaseGeneric v => .increaseGeneric (tr.expr.mapValueExpr v)
  | .alternativeFree => .alternativeFree

partial def mapRuleModification (tr : AstTransform) : RuleModification → RuleModification
  | .player r => .player (tr.mapStaticPlayerRule r)
  | .play r => .play (tr.mapStaticPlayRule r)
  | .combat r => .combat (tr.mapStaticCombatRule r)
  | .trigger r => .trigger (tr.mapStaticTriggerRule r)
  | .game r => .game (tr.mapStaticGameRule r)
  | .costMod tgt mod next =>
    .costMod (tr.mapCostTargetSpec tgt) (tr.mapCostModification mod) next
  | .all rs => .all (rs.map (mapRuleModification tr))

def mapDestOwnerSpec (tr : AstTransform) : DestOwnerSpec → DestOwnerSpec
  | .controller => .controller
  | .owner => .owner
  | .player who => .player (tr.expr.mapPlayerExpr who)

def mapDestZoneSpec (tr : AstTransform) : DestZoneSpec → DestZoneSpec
  | .battlefield u => .battlefield (tr.mapDestOwnerSpec u)
  | .graveyard => .graveyard
  | .hand u => .hand (tr.mapDestOwnerSpec u)
  | .exile => .exile
  | .library u pos opt =>
    .library (tr.mapDestOwnerSpec u) (tr.expr.mapLibraryPosSpec pos) opt

def mapGrantPlayPermSpec (tr : AstTransform) (g : GrantPlayPermSpec) : GrantPlayPermSpec :=
  { g with
    duration := tr.expr.mapDurationExpr g.duration
    maxTotalManaValue? := g.maxTotalManaValue?.map tr.expr.mapValueExpr
    condition? := g.condition?.map tr.expr.mapCondition
    filter? := g.filter?.map tr.expr.mapObjectPred
    beneficiary? := g.beneficiary?.map tr.expr.mapPlayerExpr }

def mapDelayedReturnSpec (tr : AstTransform) : DelayedReturnSpec → DelayedReturnSpec
  | .immediately tap u => .immediately tap (tr.mapDestOwnerSpec u)
  | .atNextEndStep tap u => .atNextEndStep tap (tr.mapDestOwnerSpec u)
  | .returnThenExileAtEndStep tap u => .returnThenExileAtEndStep tap (tr.mapDestOwnerSpec u)
  | .returnIfThenExileAtEndStep p tap u =>
    .returnIfThenExileAtEndStep (tr.expr.mapObjectPred p) tap (tr.mapDestOwnerSpec u)

def mapExprCountRange (tr : AstTransform) : ExprCountRange → ExprCountRange
  | .exact n => .exact (tr.expr.mapValueExpr n)
  | .upTo n => .upTo (tr.expr.mapValueExpr n)
  | .between lo hi => .between (tr.expr.mapValueExpr lo) (tr.expr.mapValueExpr hi)
  | .anyNumber => .anyNumber

def mapMoveChoiceSpec (tr : AstTransform) (c : MoveChoiceSpec) : MoveChoiceSpec :=
  { c with
    chooser := tr.mapDestOwnerSpec c.chooser
    count := tr.mapExprCountRange c.count
    filter? := c.filter?.map tr.expr.mapObjectPred
    groupConstraint? := c.groupConstraint?.map tr.mapGroupTargetConstraint
    unlessMatching? := c.unlessMatching?.map tr.expr.mapObjectPred }

def mapMoveMods (tr : AstTransform) (m : MoveMods) : MoveMods :=
  { m with
    attachTo? := m.attachTo?.map tr.expr.mapObjectExpr
    enterCounters := m.enterCounters.map fun (k, v) => (k, tr.expr.mapValueExpr v)
    enterCountersIf := m.enterCountersIf.map fun (p, k, v) =>
      (tr.expr.mapObjectPred p, k, tr.expr.mapValueExpr v)
    delayedReturn? := m.delayedReturn?.map tr.mapDelayedReturnSpec
    grantPlayPerm? := m.grantPlayPerm?.map tr.mapGrantPlayPermSpec
    choice? := m.choice?.map tr.mapMoveChoiceSpec
    enterKeywords := m.enterKeywords.map tr.mapKeywordAbility }

def mapDelayedTokenAction (tr : AstTransform) : DelayedTokenAction → DelayedTokenAction
  | .sacrificeAtEndStep => .sacrificeAtEndStep
  | .exileAtEndStep => .exileAtEndStep
  | .exileAtEndOfCombat => .exileAtEndOfCombat
  | .sacrificeAtEndStepUnless c => .sacrificeAtEndStepUnless (tr.expr.mapCondition c)

def mapEnterMods (tr : AstTransform) (m : EnterMods) : EnterMods :=
  { m with
    attackingPlayer? := m.attackingPlayer?.map tr.expr.mapPlayerExpr
    attachTo? := m.attachTo?.map tr.expr.mapObjectExpr
    counters := m.counters.map fun (k, v) => (k, tr.expr.mapValueExpr v)
    grantKeywordsUntilEot := m.grantKeywordsUntilEot.map tr.mapKeywordAbility
    delayedAction? := m.delayedAction?.map tr.mapDelayedTokenAction }

def mapRecipientExpr (tr : AstTransform) (r : RecipientExpr) : RecipientExpr :=
  let r' :=
    match r with
    | .objects o => .objects (tr.expr.mapObjectExpr o)
    | .players p => .players (tr.expr.mapPlayerExpr p)
    | .targetSlot i => .targetSlot i
    | .both o p => .both (tr.expr.mapObjectExpr o) (tr.expr.mapPlayerExpr p)
    | .allTargets => .allTargets
  tr.onRecipientExpr r'

def mapDamageOp (tr : AstTransform) : DamageOp → DamageOp
  | .deal src to amt fl =>
    .deal (tr.expr.mapObjectExpr src) (tr.mapRecipientExpr to) (tr.expr.mapValueExpr amt) fl
  | .fight a b ow => .fight (tr.expr.mapObjectExpr a) (tr.expr.mapObjectExpr b) ow

def mapLifeOp (tr : AstTransform) : LifeOp → LifeOp
  | .gain w a => .gain (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr a)
  | .lose w a => .lose (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr a)
  | .set w a => .set (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr a)

def mapCounterModifyMode (tr : AstTransform) : CounterModifyMode → CounterModifyMode
  | .put k c => .put k (tr.expr.mapValueExpr c)
  | .distribute k c => .distribute k (tr.expr.mapValueExpr c)
  | .remove k? c => .remove k? (tr.mapExprCountRange c)
  | .moveAll src k? => .moveAll (tr.expr.mapObjectExpr src) k?
  | .moveOne src k => .moveOne (tr.expr.mapObjectExpr src) k
  | .copyFromLki src => .copyFromLki (tr.expr.mapObjectExpr src)
  | .copyMissingKeywords src => .copyMissingKeywords (tr.expr.mapObjectExpr src)
  | .double k? => .double k?
  | .putAnotherOfChosen => .putAnotherOfChosen

def mapPermanentOp (tr : AstTransform) : PermanentOp → PermanentOp
  | .setTapped o t ch? =>
    .setTapped (tr.expr.mapObjectExpr o) t (ch?.map tr.mapMoveChoiceSpec)
  | .modifyCounters m o ch? =>
    .modifyCounters (tr.mapCounterModifyMode m) (tr.expr.mapObjectExpr o)
      (ch?.map tr.mapMoveChoiceSpec)
  | .attach a b ch => .attach (tr.expr.mapObjectExpr a) (tr.expr.mapObjectExpr b) ch
  | .transform o => .transform (tr.expr.mapObjectExpr o)
  | .turnFaceUp o => .turnFaceUp (tr.expr.mapObjectExpr o)
  | .phaseOut o p? => .phaseOut (tr.expr.mapObjectExpr o) (p?.map tr.expr.mapPlayerExpr)
  | .setDesignation o tag v => .setDesignation (tr.expr.mapObjectExpr o) tag v
  | .assimilate o ch? link =>
    .assimilate (tr.expr.mapObjectExpr o) (ch?.map tr.mapMoveChoiceSpec) link
  | .reselectAttackTarget o opt => .reselectAttackTarget (tr.expr.mapObjectExpr o) opt
  | .shareKeywords fromSc toObjs kws dur =>
    .shareKeywords (tr.expr.mapObjectFilter fromSc) (tr.expr.mapObjectExpr toObjs) kws
      (tr.expr.mapDurationExpr dur)

def mapInspectSource (tr : AstTransform) : InspectSource → InspectSource
  | .topCards w c rev => .topCards (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr c) rev
  | .revealUntil w p c ex =>
    .revealUntil (tr.expr.mapPlayerExpr w) (tr.expr.mapObjectPred p) (tr.expr.mapValueExpr c) ex
  | .millCards w c => .millCards (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr c)
  | .allButBottom w => .allButBottom (tr.expr.mapPlayerExpr w)
  | .outsideTheGame w n => .outsideTheGame (tr.expr.mapPlayerExpr w) n

def mapInspectAction (tr : AstTransform) : InspectAction → InspectAction
  | .takeMatching flt cnt dest mods rev rand =>
    .takeMatching (tr.expr.mapObjectPred flt) (tr.mapExprCountRange cnt)
      (tr.mapDestZoneSpec dest) (tr.mapMoveMods mods) rev rand
  | .splitIntoPiles sp ch n d1 d2 =>
    .splitIntoPiles (tr.expr.mapPlayerExpr sp) (tr.expr.mapPlayerExpr ch) n
      (tr.mapDestZoneSpec d1) (tr.mapDestZoneSpec d2)
  | .distributeEachOpponent dest mods =>
    .distributeEachOpponent (tr.mapDestZoneSpec dest) (tr.mapMoveMods mods)
  | .moveAll dest mods flt => .moveAll (tr.mapDestZoneSpec dest) (tr.mapMoveMods mods) (tr.expr.mapObjectPred flt)
  | .none => .none

def mapInspectLibrarySpec (tr : AstTransform) (s : InspectLibrarySpec) : InspectLibrarySpec :=
  { s with
    source := tr.mapInspectSource s.source
    action := tr.mapInspectAction s.action
    chooser := tr.expr.mapPlayerExpr s.chooser }

def mapSearchLibrarySpec (tr : AstTransform) (s : SearchLibrarySpec) : SearchLibrarySpec :=
  { s with
    searcher := tr.expr.mapPlayerExpr s.searcher
    zones := tr.expr.mapZoneSetSpec s.zones
    filter := tr.expr.mapObjectPred s.filter
    count := tr.mapExprCountRange s.count
    groupConstraint? := s.groupConstraint?.map tr.mapGroupTargetConstraint
    dest := tr.mapDestZoneSpec s.dest
    mods := tr.mapMoveMods s.mods
    secondDest? := s.secondDest?.map fun (d, m) => (tr.mapDestZoneSpec d, tr.mapMoveMods m)
    untapIf? := s.untapIf?.map tr.expr.mapCondition }

def mapResolutionChoiceKind (tr : AstTransform) : ResolutionChoiceKind → ResolutionChoiceKind
  | .creatureType => .creatureType
  | .color => .color
  | .oddOrEven => .oddOrEven
  | .keyword ks => .keyword (ks.map tr.mapKeywordAbility)
  | .playerWithMostLife => .playerWithMostLife

def mapPlayerOp (tr : AstTransform) : PlayerOp → PlayerOp
  | .drawCards w a => .drawCards (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr a)
  | .scry w a => .scry (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr a)
  | .surveil w a => .surveil (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr a)
  | .inspectLibrary s => .inspectLibrary (tr.mapInspectLibrarySpec s)
  | .searchLibrary s => .searchLibrary (tr.mapSearchLibrarySpec s)
  | .reveal w o cnt? =>
    .reveal (tr.expr.mapPlayerExpr w) (tr.expr.mapObjectExpr o) (cnt?.map tr.mapExprCountRange)
  | .shuffle w => .shuffle (tr.expr.mapPlayerExpr w)
  | .addMana w s => .addMana (tr.expr.mapPlayerExpr w) (tr.mapManaProductionSpec s)
  | .proliferate w t tgt? =>
    .proliferate (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr t)
      (tgt?.map tr.expr.mapObjectExpr)
  | .temptWithRing w => .temptWithRing (tr.expr.mapPlayerExpr w)
  | .explore o => .explore (tr.expr.mapObjectExpr o)
  | .amass w sub a => .amass (tr.expr.mapPlayerExpr w) sub (tr.expr.mapValueExpr a)
  | .connive o => .connive (tr.expr.mapObjectExpr o)
  | .empowerPlaneswalker sub a => .empowerPlaneswalker sub (tr.expr.mapValueExpr a)
  | .discover w a => .discover (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr a)
  | .setStatus w k c? =>
    .setStatus (tr.expr.mapPlayerExpr w) k (c?.map tr.expr.mapCondition)
  | .choose w k => .choose (tr.expr.mapPlayerExpr w) (tr.mapResolutionChoiceKind k)

def mapTurnOp (tr : AstTransform) : TurnOp → TurnOp
  | .extraTurn w r? => .extraTurn (tr.expr.mapPlayerExpr w) (r?.map tr.mapRuleModification)
  | .extraPhase ph ac ap fm ua => .extraPhase ph ac ap fm ua
  | .extraStep st ac => .extraStep st ac
  | .endPhase ph => .endPhase ph

def mapStackOp (tr : AstTransform) : StackOp → StackOp
  | .counterStack o ex fc => .counterStack (tr.expr.mapObjectExpr o) ex fc
  | .copyStackObject o n nt =>
    .copyStackObject (tr.expr.mapObjectExpr o) (tr.expr.mapValueExpr n) nt
  | .chooseNewTargets o opt => .chooseNewTargets (tr.expr.mapObjectExpr o) opt
  | .mayCastOrPlay o p => .mayCastOrPlay (tr.expr.mapObjectExpr o) (tr.mapGrantPlayPermSpec p)

def mapForEachSpec (tr : AstTransform) : ForEachSpec → ForEachSpec
  | .eachPlayer pf => .eachPlayer (tr.expr.mapPlayerFilter pf)
  | .eachObject o => .eachObject (tr.expr.mapObjectExpr o)
  | .eachTargetSlot => .eachTargetSlot
  | .repeatTimes c => .repeatTimes (tr.expr.mapValueExpr c)

-- Layer 3: 16-way mutual Ability block

mutual

partial def mapGrantedAbility (tr : AstTransform) : GrantedAbility → GrantedAbility
  | .keyword kw => .keyword (tr.mapKeywordAbility kw)
  | .activated ab => .activated (mapActivatedAbility tr ab)
  | .triggered ab => .triggered (mapTriggeredAbility tr ab)
  | .static sa => .static (mapStaticAbility tr sa)

partial def mapCustomTokenSpec (tr : AstTransform) (cs : CustomTokenSpec) : CustomTokenSpec :=
  { cs with
    power? := cs.power?.map tr.expr.mapValueExpr
    toughness? := cs.toughness?.map tr.expr.mapValueExpr
    keywords := cs.keywords.map tr.mapKeywordAbility
    abilities := cs.abilities.map (mapGrantedAbility tr) }

partial def mapCopyModification (tr : AstTransform) : CopyModification → CopyModification
  | .setName n => .setName n
  | .setBasePT p t => .setBasePT p t
  | .addSupertypes ss => .addSupertypes ss
  | .addTypes ts => .addTypes ts
  | .addSubtypes subs => .addSubtypes subs
  | .replaceCreatureSubtypes subs => .replaceCreatureSubtypes subs
  | .addColors cs => .addColors cs
  | .removeSupertype s => .removeSupertype s
  | .addKeywords ks => .addKeywords (ks.map tr.mapKeywordAbility)
  | .addAbilities abs => .addAbilities (abs.map (mapGrantedAbility tr))

partial def mapTokenSpec (tr : AstTransform) : TokenSpec → TokenSpec
  | .predefined k => .predefined k
  | .custom cs => .custom (mapCustomTokenSpec tr cs)
  | .copyOf ref mods => .copyOf (tr.expr.mapObjectExpr ref) (mods.map (mapCopyModification tr))

partial def mapStaticReplacementSpec (tr : AstTransform) :
    StaticReplacementSpec → StaticReplacementSpec
  | .entersTapped subj c? =>
    .entersTapped (tr.mapStaticSubject subj) (c?.map tr.expr.mapCondition)
  | .entersTappedUnlessPay cs => .entersTappedUnlessPay (tr.mapCostSpec cs)
  | .entersUntapped sc => .entersUntapped (tr.expr.mapObjectFilter sc)
  | .entersTappedAndAttacking sc => .entersTappedAndAttacking (tr.expr.mapObjectFilter sc)
  | .entersWithCounters subj k cnt add =>
    .entersWithCounters (tr.mapStaticSubject subj) k (tr.expr.mapValueExpr cnt) add
  | .entersWithDesignation tag => .entersWithDesignation tag
  | .asEntersChoose kind => .asEntersChoose kind
  | .asEntersMayCopy flt dur mods cc =>
    .asEntersMayCopy (tr.expr.mapObjectFilter flt) (tr.expr.mapDurationExpr dur)
      (mods.map (mapCopyModification tr)) cc
  | .exileInsteadOfDying sc tok? =>
    .exileInsteadOfDying (tr.expr.mapObjectFilter sc) (tok?.map (mapTokenSpec tr))
  | .saveFromDestroyRemoveCounters sc k =>
    .saveFromDestroyRemoveCounters (tr.expr.mapObjectFilter sc) k
  | .multiplyTokens w n => .multiplyTokens (tr.expr.mapPlayerFilter w) n
  | .extraTokenWith w tp tok n =>
    .extraTokenWith (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred tp) (mapTokenSpec tr tok) n
  | .replaceTokens w tp tok =>
    .replaceTokens (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred tp) (mapTokenSpec tr tok)
  | .extraDraw w n ex => .extraDraw (tr.expr.mapPlayerFilter w) n ex
  | .extraDrawOnConnive w sc n =>
    .extraDrawOnConnive (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectFilter sc) n
  | .modifyCountersPut sc k? byP? add mult =>
    .modifyCountersPut (tr.expr.mapObjectFilter sc) k? (byP?.map tr.expr.mapPlayerFilter) add mult
  | .preventDamage subj amt? =>
    .preventDamage (tr.mapStaticSubject subj) (amt?.map tr.expr.mapValueExpr)
  | .preventDamageToPlayer w amt? =>
    .preventDamageToPlayer (tr.expr.mapPlayerFilter w) (amt?.map tr.expr.mapValueExpr)
  | .modifyDamage sc nc rec mult addAmt =>
    .modifyDamage (tr.expr.mapObjectFilter sc) nc (tr.expr.mapRecipientFilter rec) mult
      (tr.expr.mapValueExpr addAmt)
  | .healOtherDamageWhenDealt subj => .healOtherDamageWhenDealt (tr.mapStaticSubject subj)
  | .unspentManaBecomesColorless w => .unspentManaBecomesColorless (tr.expr.mapPlayerFilter w)
  | .exileOnLeaveStack => .exileOnLeaveStack
  | .entersTappedAndAttackingSameDefender => .entersTappedAndAttackingSameDefender
  | .modifyLifeGain w add mult => .modifyLifeGain (tr.expr.mapPlayerFilter w) add mult
  | .replaceDrawWithRevealUntil w opt =>
    .replaceDrawWithRevealUntil (tr.expr.mapPlayerFilter w) opt
  | .all specs => .all (specs.map (mapStaticReplacementSpec tr))

partial def mapEmblemSpec (tr : AstTransform) (e : EmblemSpec) : EmblemSpec :=
  { staticAbilities := e.staticAbilities.map (mapStaticAbility tr)
    triggeredAbilities := e.triggeredAbilities.map (mapTriggeredAbility tr)
    activatedAbilities := e.activatedAbilities.map (mapActivatedAbility tr) }

partial def mapCreateOp (tr : AstTransform) : CreateOp → CreateOp
  | .tokens who cnt spec mods =>
    .tokens (tr.expr.mapPlayerExpr who) (tr.expr.mapValueExpr cnt)
      (mapTokenSpec tr spec) (tr.mapEnterMods mods)
  | .emblem who emb => .emblem (tr.expr.mapPlayerExpr who) (mapEmblemSpec tr emb)

partial def mapDelayedTriggerSpec (tr : AstTransform)
    (d : DelayedTriggerSpec) : DelayedTriggerSpec :=
  match tr.onDelayedTriggerSpec? d with
  | some custom => custom
  | none =>
    { d with
      pattern := tr.mapTriggerPattern d.pattern
      duration := tr.expr.mapDurationExpr d.duration
      interveningIf? := d.interveningIf?.map tr.expr.mapCondition
      effect := mapEffect tr d.effect }

partial def mapModalSpec (tr : AstTransform) (m : ModalSpec) : ModalSpec :=
  { m with
    minModes := tr.expr.mapValueExpr m.minModes
    maxModes := tr.expr.mapValueExpr m.maxModes
    altCountIf? := m.altCountIf?.map fun (c, lo, hi) =>
      (tr.expr.mapCondition c, tr.expr.mapValueExpr lo, tr.expr.mapValueExpr hi)
    modes := m.modes.map (mapEffect tr) }

partial def mapInstallEffectOp (tr : AstTransform) : InstallEffectOp → InstallEffectOp
  | .applyContinuous dur aff mod =>
    .applyContinuous (tr.expr.mapDurationExpr dur) (tr.expr.mapObjectExpr aff)
      (mapContinuousModification tr mod)
  | .applyRule dur r => .applyRule (tr.expr.mapDurationExpr dur) (tr.mapRuleModification r)
  | .applyReplacement dur spec =>
    .applyReplacement (tr.expr.mapDurationExpr dur) (mapStaticReplacementSpec tr spec)
  | .createDelayedTrigger spec => .createDelayedTrigger (mapDelayedTriggerSpec tr spec)

partial def mapInstruction (tr : AstTransform) (instr : Instruction) : Instruction :=
  match tr.onInstr? instr with
  | some custom => custom
  | none =>
    let instr' :=
      match instr with
      | .moveZone objs dest verb mods =>
        .moveZone (tr.expr.mapObjectExpr objs) (tr.mapDestZoneSpec dest) verb (tr.mapMoveMods mods)
      | .create op => .create (mapCreateOp tr op)
      | .permanent op => .permanent (tr.mapPermanentOp op)
      | .damage op => .damage (tr.mapDamageOp op)
      | .life op => .life (tr.mapLifeOp op)
      | .player op => .player (tr.mapPlayerOp op)
      | .turn op => .turn (tr.mapTurnOp op)
      | .stack op => .stack (tr.mapStackOp op)
      | .installEffect op => .installEffect (mapInstallEffectOp tr op)
      | .queueReflexiveTrigger ab => .queueReflexiveTrigger (mapTriggeredAbility tr ab)
      | .noop => .noop
      | .seq steps => .seq (steps.map (mapInstruction tr))
      | .bind v step cont => .bind v (mapInstruction tr step) (mapInstruction tr cont)
      | .ifCond cond t e =>
        .ifCond (tr.expr.mapCondition cond) (mapInstruction tr t) (mapInstruction tr e)
      | .optional who cost? y n mt =>
        .optional (tr.expr.mapPlayerExpr who) (cost?.map tr.mapCostSpec)
          (mapInstruction tr y) (mapInstruction tr n) mt
      | .unlessPays payer cost u =>
        .unlessPays (tr.expr.mapPlayerExpr payer) (tr.mapCostSpec cost) (mapInstruction tr u)
      | .chooseModes spec => .chooseModes (mapModalSpec tr spec)
      | .forEach iter v body => .forEach (tr.mapForEachSpec iter) v (mapInstruction tr body)
    tr.onInstrPost instr'

partial def mapEffect (tr : AstTransform) (eff : Effect) : Effect :=
  match tr.onEffect? eff with
  | some custom => custom
  | none =>
    { targets := tr.mapTargetSpec eff.targets
      body := mapInstruction tr eff.body }

partial def mapActivatedAbility (tr : AstTransform) (ab : ActivatedAbility) : ActivatedAbility :=
  match tr.onActivatedAbility? ab with
  | some custom => custom
  | none =>
    { ab with
      cost := tr.mapCostSpec ab.cost
      effect := mapEffect tr ab.effect
      condition? := ab.condition?.map tr.expr.mapCondition
      costReductions := ab.costReductions.map tr.mapActivationCostReduction
      tag? := ab.tag?.map tr.mapActivationMechanicTag }

partial def mapTriggeredAbility (tr : AstTransform) (ab : TriggeredAbility) : TriggeredAbility :=
  match tr.onTriggeredAbility? ab with
  | some custom => custom
  | none =>
    { ab with
      pattern := tr.mapTriggerPattern ab.pattern
      interveningIf? := ab.interveningIf?.map tr.expr.mapCondition
      effect := mapEffect tr ab.effect }

partial def mapContinuousModification (tr : AstTransform) (cm : ContinuousModification) :
    ContinuousModification :=
  let cm' :=
    match cm with
    | .modifyTypes m => .modifyTypes m
    | .addAllCreatureTypes => .addAllCreatureTypes
    | .modifyColors m => .modifyColors m
    | .grantKeywords ks => .grantKeywords (ks.map tr.mapKeywordAbility)
    | .loseKeywords ks => .loseKeywords (ks.map tr.mapKeywordAbility)
    | .grantActivated abs => .grantActivated (abs.map (mapActivatedAbility tr))
    | .grantTriggered abs => .grantTriggered (abs.map (mapTriggeredAbility tr))
    | .grantStatic sas => .grantStatic (sas.map (mapStaticAbility tr))
    | .copyActivatedFrom src => .copyActivatedFrom (tr.expr.mapObjectFilter src)
    | .loseAllAbilities => .loseAllAbilities
    | .setBasePT p? t? => .setBasePT (p?.map tr.expr.mapValueExpr) (t?.map tr.expr.mapValueExpr)
    | .modifyPT p t => .modifyPT (tr.expr.mapValueExpr p) (tr.expr.mapValueExpr t)
    | .gainControl who => .gainControl (tr.expr.mapPlayerExpr who)
    | .exchangeControl o => .exchangeControl (tr.expr.mapObjectExpr o)
    | .becomeCopyOf src mods =>
      .becomeCopyOf (tr.expr.mapObjectExpr src) (mods.map (mapCopyModification tr))
    | .applyRule r => .applyRule (tr.mapRuleModification r)
    | .all ms => .all (ms.map (mapContinuousModification tr))
  tr.onContinuousModPost cm'

partial def mapStaticAbility (tr : AstTransform) : StaticAbility → StaticAbility
  | .characteristicDefining cda => .characteristicDefining (tr.mapCdaSpec cda)
  | .continuous cond? sc mod =>
    .continuous (cond?.map tr.expr.mapCondition) (tr.expr.mapObjectFilter sc)
      (mapContinuousModification tr mod)
  | .ruleModifying cond? rule =>
    .ruleModifying (cond?.map tr.expr.mapCondition) (tr.mapRuleModification rule)
  | .costModifier cond? tgt mod =>
    .costModifier (cond?.map tr.expr.mapCondition) (tr.mapCostTargetSpec tgt)
      (tr.mapCostModification mod)
  | .replacement cond? spec =>
    .replacement (cond?.map tr.expr.mapCondition) (mapStaticReplacementSpec tr spec)
  | .enchantRestriction slot => .enchantRestriction (tr.mapTargetSlot slot)

end

def mapSpellAbility (tr : AstTransform) (sa : SpellAbility) : SpellAbility :=
  { effect := tr.mapEffect sa.effect
    additionalCosts := sa.additionalCosts.map tr.mapAdditionalCostSpec }

end AstTransform

end Mtg.Engine
