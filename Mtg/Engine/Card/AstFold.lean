import Mtg.Engine.Card.Ability

/-!
# Total Card-AST Fold (`AstFold`)

Exhaustive accumulator fold over all Layer-2 (`ManaSpec`, `Cost`, `Keywords`,
`Targeting`, `TriggerPattern`) and Layer-3 (`Ability` — including all 16 mutual
types and `SpellAbility`) card AST nodes, composing directly over `ExprFold` in
`Mtg/Engine/Card/ExprTraverse.lean`.

Compiles in parallel with `AstTransform` (`Mtg/Engine/Card/AstTransform.lean`)
so `Effect.lean`, `CardDef.lean`, and `Mtg.Engine.GameCore` never wait on
`AstTransform` elaboration or C compilation.
-/

namespace Mtg.Engine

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

@[inline] def foldArrayAttach {α β : Type} (f : AstFold α) (xs : Array β) (acc : α)
    (step : α → (x : β) → x ∈ xs → α) : α :=
  f.expr.foldArrayAttach xs acc step

@[inline] def foldArray {α β : Type} (f : AstFold α) (step : α → β → α) (acc : α)
    (xs : Array β) : α :=
  f.expr.foldArray step acc xs

@[inline] def foldOption {α β : Type} (f : AstFold α) (step : α → β → α) (acc : α)
    (x? : Option β) : α :=
  f.expr.foldOption step acc x?

-- Layer 2: ManaSpec

def foldManaPoolPalette {α : Type} (f : AstFold α) (acc : α) : ManaPoolPalette → α
  | .explicit _ | .explicitPlusChosenColor _ | .anyColor | .chosenColorOnSource
  | .lastNotedManaType | .typesProducedByTrigger => acc
  | .chosenColorFromStep v => f.expr.onVar v acc
  | .commanderColorIdentity who => f.expr.foldPlayerExpr acc who
  | .colorsAmong objs | .typesLandsCouldProduce objs => f.expr.foldObjectExpr acc objs

def foldManaSpec {α : Type} (f : AstFold α) (acc : α) : ManaSpec → α
  | .sequence items => f.foldArray (fun a (_, v) => f.expr.foldValueExpr a v) acc items
  | .oneOf pal amt | .combination pal amt | .distinctColors pal amt =>
    let acc := f.foldManaPoolPalette acc pal
    if f.sc acc then acc else f.expr.foldValueExpr acc amt
  | .colorAmong pal _ => f.foldManaPoolPalette acc pal
  | .oneOfEachColor objs => f.expr.foldObjectExpr acc objs

def foldManaProductionSpec {α : Type} (f : AstFold α) (acc : α) (m : ManaProductionSpec) : α :=
  f.foldManaSpec acc m.spec

-- Layer 2: Cost

def foldCostCountSpec {α : Type} (f : AstFold α) (acc : α) : CostCountSpec → α
  | .anyNumber | .oneOrMore => acc
  | .count n | .countDistinctNames n | .totalPowerAtLeast n | .totalManaValueAtLeast n
  | .totalManaValueExact n _ | .totalManaSymbolsAtLeast _ n => f.expr.foldValueExpr acc n
  | .distinctCardTypesAtLeast _ | .atLeast _ | .countSharingCardType _ | .countSharingCreatureType _ => acc
  | .oneOfEach preds => f.foldArray f.expr.foldObjectPred acc preds

def foldSelfOrFilter {α : Type} (f : AstFold α) (acc : α) : SelfOrFilter → α
  | .self | .grantor => acc
  | .filter pred => f.expr.foldObjectPred acc pred

def foldDiscardCostTarget {α : Type} (f : AstFold α) (acc : α) : DiscardCostTarget → α
  | .self | .hand | .entireHand | .random => acc
  | .matching pred => f.expr.foldObjectPred acc pred

def foldCounterCostTarget {α : Type} (f : AstFold α) (acc : α) : CounterCostTarget → α
  | .self | .payer => acc
  | .filter pred => f.expr.foldObjectPred acc pred

def foldCostItemLeaf {α : Type} (f : AstFold α) (acc : α) : CostItem → α
  | .tapObjects cnt flt | .untapObjects cnt flt | .reveal cnt flt =>
    let acc := f.foldCostCountSpec acc cnt
    if f.sc acc then acc else f.expr.foldObjectPred acc flt
  | .payLife amt | .payGenericValue amt | .manaBoundedX _ amt | .waterbend amt | .mill amt | .blight amt | .haveSourceDealDamage amt => f.expr.foldValueExpr acc amt
  | .sacrifice cnt what | .returnToHand cnt what =>
    let acc := f.foldCostCountSpec acc cnt
    if f.sc acc then acc else f.foldSelfOrFilter acc what
  | .removeCounters cnt _ what zs _ =>
    let acc := f.foldCostCountSpec acc cnt
    let acc := if f.sc acc then acc else f.expr.foldZoneSetSpec acc zs
    if f.sc acc then acc else f.foldSelfOrFilter acc what
  | .payPlayerCounters cnt _ => f.foldCostCountSpec acc cnt
  | .discard cnt what =>
    let acc := f.foldCostCountSpec acc cnt
    if f.sc acc then acc else f.foldDiscardCostTarget acc what
  | .exile cnt zs what _ | .putOnLibrary cnt zs what _ | .putIntoGraveyard cnt zs what =>
    let acc := f.foldCostCountSpec acc cnt
    let acc := if f.sc acc then acc else f.expr.foldZoneSetSpec acc zs
    if f.sc acc then acc else f.foldSelfOrFilter acc what
  | .putCounters cnt _ tgt =>
    let acc := f.expr.foldValueExpr acc cnt
    if f.sc acc then acc else f.foldCounterCostTarget acc tgt
  | .havePlayerDraw who cnt | .havePlayerGainLife who cnt =>
    let acc := f.expr.foldPlayerExpr acc who
    if f.sc acc then acc else f.expr.foldValueExpr acc cnt
  | .unattach cnt flt fromObj =>
    let acc := f.foldCostCountSpec acc cnt
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc flt
    if f.sc acc then acc else f.foldSelfOrFilter acc fromObj
  | .chooseObject cnt opts =>
    let acc := f.foldCostCountSpec acc cnt
    if f.sc acc then acc else f.foldArray f.expr.foldObjectFilter acc opts
  | _ => acc

mutual

def foldCostItem {α : Type} (f : AstFold α) (acc : α) (item : CostItem) : α :=
  match item with
  | .or choices => f.foldArrayAttach choices acc (fun a c _ => foldCostSpec f a c)
  | other => f.foldCostItemLeaf acc other
termination_by sizeOf item

def foldCostSpec {α : Type} (f : AstFold α) (acc : α) (cs : CostSpec) : α :=
  match cs with
  | ⟨items, _⟩ => f.foldArrayAttach items acc (fun a i _ => foldCostItem f a i)
termination_by sizeOf cs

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
  | .cardType _ | .multicolored | .eachOfItsColors | .allColors | .activatedOrTriggeredAbilities => acc

def foldProtectionQuality {α : Type} (f : AstFold α) (acc : α) : ProtectionQuality → α
  | .color c => f.expr.foldColorRef acc c
  | .subtype s => f.expr.foldSubtypeRef acc s
  | .quality p => f.expr.foldObjectPred acc p
  | .colorOrColorlessFromStep v | .cardTypeFromStep v => f.expr.onVar v acc
  | .eachColorOf o => f.expr.foldObjectExpr acc o
  | .cardType _ | .chosenCardType | .everything | .allColors | .colorless
  | .notInCommanderIdentity | .opponents | .spellsAndPermanentsCastThisTurn | .any => acc

def foldPlaytestParamKeyword {α : Type} (f : AstFold α) (acc : α) : PlaytestParamKeyword → α
  | .equipmentSwap c | .shackle c | .libraryNinjutsu c | .multicleave c
  | .spliceInstantOrSorcery c | .assistKicker c | .flashforward c | .host c
  | .teach c | .negamorph c => f.foldCostSpec acc c
  | .spaceship _ | .landCasualty _ => acc

def foldKeywordAbility {α : Type} (f : AstFold α) (acc : α) (kw : KeywordAbility) : α :=
  let acc := f.onKeyword kw acc
  if f.sc acc then acc
  else
    match kw with
    | .simple _ | .toxic _ | .gift _ | .crew _ _ | .teamwork _
    | .livingWeapon | .assist | .demonstrate | .startYourEngines
    | .partnerLabel _ | .partnerWith _ | .companion _ | .counted _ _ | .prototype _ _ _ => acc
    | .firebendingX amt | .mobilizeX amt | .annihilatorX amt => f.expr.foldValueExpr acc amt
    | .hexproof q? => f.foldOption f.foldQualityFilter acc q?
    | .ward c | .kicker c _ | .flashback c | .morph c | .megamorph c | .disguise c | .impending _ c | .sneak c
    | .beamMeUp c | .squad c | .multikicker c | .suspend _ c | .replicate c
    | .evoke c | .escape c | .overload c | .webSlinging c
    | .mayhem c | .unearth c | .miracle c | .escalate c | .entwine c | .buyback c
    | .echo c | .encore c | .bestow c | .foretell c | .cumulativeUpkeep c | .outlast c
    | .warp c | .ninjutsu c | .commanderNinjutsu c | .blitz c | .dash c | .spectacle c | .freerunning c | .surge c | .prowl c
    | .reinforce _ c | .transfigure c | .transmute c | .harmonize c | .eternalize c | .embalm c
    | .madness c | .disturb c | .moreThanMeetsTheEye c | .splice _ c | .levelUp c | .scavenge c | .offspring c | .reconfigure c | .plot c | .cleave c | .recover c | .fortify c | .auraSwap c | .mutate c =>
      f.foldCostSpec acc c
    | .emerge c q? =>
      let acc := f.foldOption f.expr.foldObjectPred acc q?
      if f.sc acc then acc else f.foldCostSpec acc c
    | .playtest kw => f.foldPlaytestParamKeyword acc kw
    | .protection q => f.foldProtectionQuality acc q
    | .landwalk pred | .champion pred | .offering pred => f.expr.foldObjectPred acc pred
    | .affinity flt => f.expr.foldObjectFilter acc flt
    | .equip pred c =>
      let acc := f.expr.foldObjectPred acc pred
      if f.sc acc then acc else f.foldCostSpec acc c
    | .cycling pred? c =>
      let acc := f.foldOption f.expr.foldObjectPred acc pred?
      if f.sc acc then acc else f.foldCostSpec acc c
    | .craft mat cnt c _ =>
      let acc := f.expr.foldObjectPred acc mat
      let acc := if f.sc acc then acc else f.foldCostCountSpec acc cnt
      if f.sc acc then acc else f.foldCostSpec acc c

-- Layer 2: Targeting

def foldGroupTargetConstraint {α : Type} (f : AstFold α) (acc : α) : GroupTargetConstraint → α
  | .totalManaValueAtMost cap | .totalPowerAtMost cap => f.expr.foldValueExpr acc cap
  | .shareCharacteristic _ | .distinctControllers | .distinctNames | .distinctCardTypes
  | .sameOwner | .sameController | .distinctPowers | .distinctManaValues | .atLeastOneCombined | .minCardTypes _ | .sameToughness => acc

def foldRecipientPred {α : Type} (f : AstFold α) (acc : α) : RecipientPred → α
  | .any => acc
  | .otherThan ref => f.expr.foldObjectRef acc ref
  | .filtered op pf =>
    let acc := f.expr.foldObjectPred acc op
    if f.sc acc then acc else f.expr.foldPlayerFilter acc pf

def foldTargetDomain {α : Type} (f : AstFold α) (acc : α) (td : TargetDomain) : α :=
  match td with
  | .object zs pred =>
    let acc := f.expr.foldZoneSetSpec acc zs
    if f.sc acc then acc else f.expr.foldObjectPred acc pred
  | .player pf => f.expr.foldPlayerFilter acc pf
  | .anyTarget rp => f.foldRecipientPred acc rp
  | .stackAbility ctrl src _ _ tgts? =>
    let acc := f.expr.foldPlayerFilter acc ctrl
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc src
    f.foldOption f.expr.foldObjectOrPlayerExpr acc tgts?
  | .anyOf ds => f.foldArrayAttach ds acc (fun a d _ => foldTargetDomain f a d)
  | .gameZone | .emblemOrTracker => acc
termination_by sizeOf td

def foldTargetSlot {α : Type} (f : AstFold α) (acc : α) (sl : TargetSlot) : α :=
  let acc := f.foldTargetDomain acc sl.domain
  let acc := f.foldOption (fun a (_, v) => f.expr.foldValueExpr a v) acc sl.division?
  let acc := f.foldOption f.foldGroupTargetConstraint acc sl.groupConstraint?
  let acc := f.foldOption f.expr.foldPlayerFilter acc sl.forEach?
  let acc := f.foldOption (fun a (c, d) =>
    let a := f.expr.foldCondition a c
    if f.sc a then a else f.foldTargetDomain a d) acc sl.altDomainIf?
  let acc := f.foldOption (fun a (c, _) => f.expr.foldCondition a c) acc sl.altCountIf?
  let acc := f.foldOption f.expr.foldCondition acc sl.onlyIf?
  let acc := f.foldOption f.expr.foldValueExpr acc sl.xBound?
  f.foldOption f.expr.foldPlayerFilter acc sl.chooser?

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
  | .enchantedPlayer => acc

def foldZoneEndpointSpec {α : Type} (f : AstFold α) (acc : α) : ZoneEndpointSpec → α
  | .any | .notIn _ => acc
  | .inZones zs => f.expr.foldZoneSetSpec acc zs

def foldAttackTargetFilter {α : Type} (f : AstFold α) (acc : α) : AttackTargetFilter → α
  | .any | .battle => acc
  | .player pf | .playerOrPlaneswalker pf => f.expr.foldPlayerFilter acc pf

def foldTargetSubjectFilter {α : Type} (f : AstFold α) (acc : α) : TargetSubjectFilter → α
  | .playerOrPermanent => acc
  | .object pred => f.expr.foldObjectPred acc pred

def foldTriggerPatternLeaf {α : Type} (f : AstFold α) (acc : α) : TriggerPattern → α
  | .zoneChange subj fromZ toZ _ actor? causedBy? _ =>
    let acc := f.expr.foldObjectPred acc subj
    let acc := if f.sc acc then acc else f.foldZoneEndpointSpec acc fromZ
    let acc := if f.sc acc then acc else f.foldZoneEndpointSpec acc toZ
    let acc := f.foldOption f.expr.foldPlayerFilter acc actor?
    f.foldOption f.expr.foldPlayerFilter acc causedBy?
  | .createTokens who tp | .sacrifice who tp | .discard who tp _
  | .copySpell who tp | .playLand who tp _ _ =>
    let acc := f.expr.foldPlayerFilter acc who
    if f.sc acc then acc else f.expr.foldObjectPred acc tp
  | .activateAbility who tp _ _ _ _ tgt? _ _ =>
    let acc := f.expr.foldPlayerFilter acc who
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc tp
    f.foldOption f.expr.foldRecipientFilter acc tgt?
  | .drawCard who _ _ | .playerAction who _ _ _ | .bend who _ =>
    f.expr.foldPlayerFilter acc who
  | .gainLife who sp? =>
    let acc := f.expr.foldPlayerFilter acc who
    f.foldOption f.expr.foldObjectPred acc sp?
  | .loseLife who _ fromCtrl? _ _ =>
    let acc := f.expr.foldPlayerFilter acc who
    f.foldOption f.expr.foldPlayerFilter acc fromCtrl?
  | .becomesTapped subj _ _ _ byP? =>
    let acc := f.expr.foldObjectPred acc subj
    f.foldOption f.expr.foldPlayerFilter acc byP?
  | .becomesUntapped subj _ | .phasesOut subj | .phasesIn subj
  | .blocks subj | .becomesBlocked subj _
  | .connives subj | .evolves subj | .trains subj | .mutates subj | .attacksWithGreaterPower subj
  | .becomesDesignation subj _ _ | .becomesPlotted subj
  | .stackObjectResolves subj | .abilityTriggers subj _
  | .lastCounterRemoved _ subj =>
    f.expr.foldObjectPred acc subj
  | .exerts subj who _ =>
    let acc := f.expr.foldObjectPred acc subj
    f.expr.foldPlayerFilter acc who
  | .spellCountered subj byCtrl? =>
    let acc := f.expr.foldObjectPred acc subj
    f.foldOption f.expr.foldPlayerFilter acc byCtrl?
  | .transformsInto subj _ intoPred? =>
    let acc := f.expr.foldObjectPred acc subj
    f.foldOption f.expr.foldObjectPred acc intoPred?
  | .turnedFaceUp subj actor? =>
    let acc := f.expr.foldObjectPred acc subj
    f.foldOption f.expr.foldPlayerFilter acc actor?
  | .explores subj rev? =>
    let acc := f.expr.foldObjectPred acc subj
    f.foldOption f.expr.foldObjectPred acc rev?
  | .exiledWhileActivating subj fromZ _ =>
    let acc := f.expr.foldObjectPred acc subj
    if f.sc acc then acc else f.foldZoneEndpointSpec acc fromZ
  | .becomesUnattached att host | .becomesAttached att host _ | .championed att host | .becomesBlockedBy att host
  | .blocksCreature att host | .mentors att host
  | .saddlesOrCrews att host _ | .exploits att host =>
    let acc := f.expr.foldObjectPred acc att
    if f.sc acc then acc else f.expr.foldObjectPred acc host
  | .controlLost subj fc nc? =>
    let acc := f.expr.foldObjectPred acc subj
    let acc := if f.sc acc then acc else f.expr.foldPlayerFilter acc fc
    f.foldOption f.expr.foldPlayerFilter acc nc?
  | .putCounters putter? _ subj _ =>
    let acc := f.foldOption f.expr.foldPlayerFilter acc putter?
    if f.sc acc then acc else f.expr.foldObjectPred acc subj
  | .counterRemoved rem? _ subj =>
    let acc := f.foldOption f.expr.foldPlayerFilter acc rem?
    if f.sc acc then acc else f.expr.foldObjectPred acc subj
  | .damagePrevented rec => f.expr.foldRecipientFilter acc rec
  | .getPlayerCounters who _ | .rollDie who _ => f.expr.foldPlayerFilter acc who
  | .attacks att tgt _ _ _ _ _ _ otherPred? =>
    let acc := f.expr.foldObjectPred acc att
    let acc := if f.sc acc then acc else f.foldAttackTargetFilter acc tgt
    f.foldOption f.expr.foldObjectPred acc otherPred?
  | .attackersUnblocked att tgt =>
    let acc := f.expr.foldObjectPred acc att
    if f.sc acc then acc else f.foldAttackTargetFilter acc tgt
  | .damageDealt src rec _ _ _ _ _ _ singleTgt? _ =>
    let acc := f.expr.foldObjectPred acc src
    let acc := if f.sc acc then acc else f.expr.foldRecipientFilter acc rec
    f.foldOption f.expr.foldObjectPred acc singleTgt?
  | .excessDamageDealt src rec _ =>
    let acc := f.expr.foldObjectPred acc src
    if f.sc acc then acc else f.expr.foldRecipientFilter acc rec
  | .castSpell caster sp _ manaSpent? _ _ tgt? _ duringTurnOf? _ _ _ _ _ _ =>
    let acc := f.expr.foldPlayerFilter acc caster
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc sp
    let acc := f.foldOption (fun a mp => f.expr.onManaSpentPred mp a) acc manaSpent?
    let acc := f.foldOption f.expr.foldRecipientFilter acc tgt?
    f.foldOption f.expr.foldPlayerFilter acc duringTurnOf?
  | .becomesTarget subj byCtrl _ _ _ =>
    let acc := f.foldTargetSubjectFilter acc subj
    if f.sc acc then acc else f.expr.foldPlayerFilter acc byCtrl
  | .stepBegins _ whoseTurn _ _ => f.foldTurnOwnerSpec acc whoseTurn
  | .stateCondition cond => f.expr.foldCondition acc cond
  | .attacksInBand ctrl _ | .gainCardAdvantage ctrl =>
    f.expr.foldPlayerFilter acc ctrl
  | .playLandOrCastSpell ctrl pred =>
    let acc := f.expr.foldPlayerFilter acc ctrl
    if f.sc acc then acc else f.expr.foldObjectPred acc pred
  | .paysTax payer srcCtrl =>
    let acc := f.expr.foldPlayerFilter acc payer
    if f.sc acc then acc else f.expr.foldPlayerFilter acc srcCtrl
  | .enchantedZoneCardMove | .unlockThisDoor | .setSchemeInMotion _ _ | .hauntedCreatureDies
  | .entersViaEscapeReplacement
  | .planeswalkToThis | .planeswalkAwayFromThis | .planeswalk | .chaosEnsues | .encounterThis => acc
  | .rollPlanarDie who _ => f.expr.foldPlayerFilter acc who
  | .fullyUnlockRoom who => f.expr.foldPlayerFilter acc who
  | .whenCond .. | .or .. => acc

def foldTriggerPattern {α : Type} (f : AstFold α) (acc : α) : TriggerPattern → α
  | .whenCond inner cond =>
    let acc := foldTriggerPattern f acc inner
    if f.sc acc then acc else f.expr.foldCondition acc cond
  | .or a b =>
    let acc := foldTriggerPattern f acc a
    if f.sc acc then acc else foldTriggerPattern f acc b
  | other => f.foldTriggerPatternLeaf acc other

-- Layer 3: Ability supporting types

def foldActivationMechanicTag {α : Type} (f : AstFold α) (acc : α) : ActivationMechanicTag → α
  | .equip pred? => f.foldOption f.expr.foldObjectPred acc pred?
  | .fortify | .auraSwap | .cycling _ | .boast | .powerUp | .exhaust | .crew _ | .saddle _ | .station | .loyalty | .outlast
  | .ninjutsu | .commanderNinjutsu | .reinforce _ | .transfigure | .transmute | .scavenge
  | .levelUp | .shackle | .host | .equipmentSwap | .libraryNinjutsu
  | .reconfigureAttach | .reconfigureUnattach | .forecast | .craft => acc

def foldActivationCostReduction {α : Type} (f : AstFold α) (acc : α)
    (r : ActivationCostReduction) : α :=
  let acc := f.expr.foldValueExpr acc r.amount
  f.foldOption f.expr.foldCondition acc r.condition?

def foldCdaSpec {α : Type} (f : AstFold α) (acc : α) : CdaSpec → α
  | .setPT p? t? =>
    let acc := f.foldOption f.expr.foldValueExpr acc p?
    f.foldOption f.expr.foldValueExpr acc t?
  | .setTypes _ | .allCreatureTypes | .allNonbasicLandTypes | .setColors _ | .allCardNames => acc

def foldStaticSubject {α : Type} (f : AstFold α) (acc : α) : StaticSubject → α
  | .self => acc
  | .matching flt => f.expr.foldObjectFilter acc flt

def foldStaticPlayerRule {α : Type} (f : AstFold α) (acc : α) : StaticPlayerRule → α
  | .maxHandSize w _ | .maxHandSizeDelta w _ | .additionalLands w _ | .cantGainLife w | .cantLoseLife w | .cantDrawCards w | .cantGetCounters w _ | .cantLoseGame w
  | .dontLoseForZeroLife w | .cantWinGame w | .cantAttack w | .lifeTotalCantChange w
  | .gainDesignation w _ | .controlPlayer w _ _
  | .cantActivateAbilities w | .playWithHandRevealed w | .skipStep w _
  | .cantPlayLands w | .gainLifeFromRadiation w | .controlWhileSearching w
  | .payLifeForColorlessAsManaAbility w | .damageReducesLifeToAtLeastOne w | .damageDealtAsInfect w
  | .dontLoseUnspentMana w _ | .mayPayLifeForColoredMana w _ _ | .castSpellsOnlyAsSorcery w
  | .mayActivateExhaustAsUnused w | .maxDrawsPerTurn w _ | .maxLifeTotal w _
  | .ignoreSorceryActivationTiming w | .loseAtEndOfTurn w
  | .drawFromBottom w | .extraVote w _ _ =>
    f.expr.foldPlayerFilter acc w
  | .cantSacrificeOrExileFromOwnTriggers w p =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.expr.foldObjectPred acc p
  | .cantPlayFromZone w _ p =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.expr.foldObjectPred acc p
  | .spendManaAsAnyColor w _ _ sp? _ abSrc? =>
    let acc := f.expr.foldPlayerFilter acc w
    let acc := f.foldOption f.expr.foldObjectPred acc sp?
    f.foldOption f.expr.foldObjectPred acc abSrc?
  | .hexproof w q? =>
    let acc := f.expr.foldPlayerFilter acc w
    f.foldOption f.foldQualityFilter acc q?
  | .protectionFrom w q =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.foldProtectionQuality acc q
  | .cantCastSpells w p _ _ | .cantSacrifice w p _ | .maxSpellsPerTurn w _ p =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.expr.foldObjectPred acc p
  | .activateAsThoughHaste w sc =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.expr.foldObjectFilter acc sc
  | .extraAbilityActivation tag sc _ _ =>
    let acc := f.foldActivationMechanicTag acc tag
    if f.sc acc then acc else f.expr.foldObjectFilter acc sc
  | .forbidAbilityActivation w tag =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.foldActivationMechanicTag acc tag
  | .maxHandSizeExpr w lim =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.expr.foldValueExpr acc lim

def foldRulebreakerSpec {α : Type} (f : AstFold α) (acc : α) : RulebreakerSpec → α
  | .anyColorIdentity pred _ | .extraColorFor pred _ => f.expr.foldObjectPred acc pred
  | .noMaxDeckSize | .chooseCommanderColor => acc

def foldStaticPlayRule {α : Type} (f : AstFold α) (acc : α) : StaticPlayRule → α
  | .lookAtTopOfLibrary w _ | .cascadeMayPutLandTapped w | .lookAtOpponentsFaceDown w
  | .activateEquipAsInstant w | .grantPlotTopOfLibrary w =>
    f.expr.foldPlayerFilter acc w
  | .mayPlotFrom w _ p =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.expr.foldObjectPred acc p
  | .mayPlayFrom w _ p _ _ _ _ _ _ _ _ _ zo? ec? ac? _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    let acc := f.expr.foldPlayerFilter acc w
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc p
    let acc := f.foldOption f.expr.foldPlayerFilter acc zo?
    let acc := f.foldOption f.foldCostSpec acc ec?
    f.foldOption f.foldCostSpec acc ac?
  | .castAsThoughFlash w p _ _ _ extraCost? _ =>
    let acc := f.expr.foldPlayerFilter acc w
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc p
    f.foldOption f.foldCostSpec acc extraCost?
  | .nextSpellCantBeCountered w p | .activateLoyaltyAsInstant w p
  | .cardsNotOnBattlefieldHaveFlash w p =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.expr.foldObjectPred acc p
  | .spellCantBeCountered p? _ | .spellCantBeCopied p? => f.foldOption f.expr.foldObjectPred acc p?
  | .grantKeywordToSpells w p kw _ _ _ manaSpent? _ _ _ _ _ =>
    let acc := f.expr.foldPlayerFilter acc w
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc p
    let acc := if f.sc acc then acc else f.foldKeywordAbility acc kw
    f.foldOption (fun a mp => f.expr.onManaSpentPred mp a) acc manaSpent?
  | .grantForetell w p _ =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.expr.foldObjectPred acc p
  | .grantEscape w p cs | .grantMiracle w p cs _ | .grantSneak w p cs | .grantWarp w p cs =>
    let acc := f.expr.foldPlayerFilter acc w
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc p
    if f.sc acc then acc else f.foldCostSpec acc cs
  | .grantFlashback w p cs? | .grantMayhem w p cs? | .grantMadness w p cs? =>
    let acc := f.expr.foldPlayerFilter acc w
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc p
    if f.sc acc then acc else f.foldOption f.foldCostSpec acc cs?
  | .grantEmerge w p q? cs? =>
    let acc := f.expr.foldPlayerFilter acc w
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc p
    let acc := if f.sc acc then acc else f.foldOption f.expr.foldObjectPred acc q?
    if f.sc acc then acc else f.foldOption f.foldCostSpec acc cs?
  | .castRestriction c => f.expr.foldCondition acc c
  | .maxXValue lim => f.expr.foldValueExpr acc lim
  | .rulebreaker spec => f.foldRulebreakerSpec acc spec
  | .mayBeginOnBattlefield .. | .canBeCommander | .cantSpendManaToCast | .mulliganAction _
  | .mayRevealOpeningHandUpkeepLook _ _ | .castOnlyFromZone _ => acc

def foldStaticCombatRule {α : Type} (f : AstFold α) (acc : α) : StaticCombatRule → α
  | .cantAttack s | .cantAttackAlone s | .canOnlyAttackAlone s | .cantBlockAlone s | .goaded s
  | .mayExertAsItAttacks s _ | .attackDespiteDefender s _ | .maxAttackersPerPermanent s _
  | .cantAttackPlayerAlreadyAttackedThisTurn s
  | .cantAttackOwner s
  | .cantBeBlocked s | .minBlockers s _ | .maxBlockers s _ | .mustBeBlockedIfAble s | .mustBlockIfAble s | .mustAttackOrBlockIfAble s | .mustBeBlockedByAll s
  | .assignNegativePowerAsPositive s | .canBlockAnyNumber s | .assignsNoCombatDamage s
  | .cantBeBlockedUnlessAttackingOwner s | .canBlockAdditional s _ | .cantBeBlockedUnlessAllBlock s => f.foldStaticSubject acc s
  | .youChooseBlockers => acc
  | .attackNearestOpponent v => f.expr.onVar v acc
  | .mustAttackWithAtLeastOne who tgt _ =>
    let acc := f.expr.foldPlayerFilter acc who
    if f.sc acc then acc else f.expr.foldPlayerFilter acc tgt
  | .attacksEachCombatIfAble s tgt? unless? otherThan? tgtObj? _ =>
    let acc := f.foldStaticSubject acc s
    let acc := f.foldOption f.expr.foldPlayerExpr acc tgt?
    let acc := f.foldOption f.expr.foldCondition acc unless?
    let acc := f.foldOption f.expr.foldPlayerExpr acc otherThan?
    f.foldOption f.expr.foldObjectExpr acc tgtObj?
  | .maxAttackersAtPlayer df _ | .maxBlockersPerPlayer df _ => f.expr.foldPlayerFilter acc df
  | .maxAttackersEachCombat _ | .maxBlockersEachCombat _ => acc
  | .cantAttackUnless s c =>
    let acc := f.foldStaticSubject acc s
    if f.sc acc then acc else f.expr.foldCondition acc c
  | .attackTax ap df cs _ _ dyn? =>
    let acc := f.expr.foldObjectPred acc ap
    let acc := if f.sc acc then acc else f.expr.foldPlayerFilter acc df
    let acc := if f.sc acc then acc else f.foldCostSpec acc cs
    f.foldOption f.expr.foldValueExpr acc dyn?
  | .attackPlaneswalkerTax ap pp cs =>
    let acc := f.expr.foldObjectPred acc ap
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc pp
    if f.sc acc then acc else f.foldCostSpec acc cs
  | .blockTax bp cs =>
    let acc := f.expr.foldObjectPred acc bp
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
  | .cantBeBlockedBy s bp | .mustBeBlockedByMatching s bp =>
    let acc := f.foldStaticSubject acc s
    if f.sc acc then acc else f.expr.foldObjectPred acc bp
  | .mustBlockObject s atk =>
    let acc := f.foldStaticSubject acc s
    if f.sc acc then acc else f.expr.foldObjectExpr acc atk
  | .assignCombatDamageByToughness sc _ | .mayAssignDamageAsUnblocked sc
  | .assignCombatDamageByManaValue sc =>
    f.expr.foldObjectFilter acc sc
  | .cantAttackWithParity w pr =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.expr.foldParityRef acc pr

def foldStaticTriggerRule {α : Type} (f : AstFold α) (acc : α) : StaticTriggerRule → α
  | .extraTrigger sc _ ev? _ spellPred? =>
    let acc := f.expr.foldObjectFilter acc sc
    let acc := f.foldOption f.expr.foldEventPattern acc ev?
    f.foldOption f.expr.foldObjectPred acc spellPred?
  | .suppressEnteringTriggers sc trigSc? =>
    let acc := f.expr.foldObjectFilter acc sc
    f.foldOption f.expr.foldObjectFilter acc trigSc?

def foldStaticGameRule {α : Type} (f : AstFold α) (acc : α) : StaticGameRule → α
  | .doesntUntapDuringUntapStep s c? =>
    let acc := f.foldStaticSubject acc s
    f.foldOption f.expr.foldCondition acc c?
  | .untapDuringOthersUntapStep sc | .cantPhaseIn sc
  | .planeswalkersSurviveZeroLoyalty sc | .cantHaveCountersPutOn sc _ | .cantRemoveCounters sc _
  | .stationByToughness sc _ =>
    f.expr.foldObjectFilter acc sc
  | .mayChooseNotToUntap s | .cantBecomeUntapped s
  | .crewStationPowerMultiplier s _ | .saddleCrewPowerBonus s _ _ | .saddleCrewByToughness s _ | .cantBeBeamedUp s
  | .cantBeRegenerated s
  | .damageNotRemovedDuringCleanup s | .cantTransform s => f.foldStaticSubject acc s
  | .cantActivateAbilitiesOf s _ w =>
    let acc := f.foldStaticSubject acc s
    if f.sc acc then acc else f.expr.foldPlayerFilter acc w
  | .firstCoinFlipsComeUpHeads w => f.expr.foldPlayerFilter acc w
  | .damageCantBePrevented _ sp? =>
    match sp? with | some sp => f.expr.foldObjectPred acc sp | none => acc
  | .allDamageDealtAsWither | .blankPlanarDieIsChaos => acc
  | .cantHaveKeywords sc kws =>
    let acc := f.expr.foldObjectFilter acc sc
    if f.sc acc then acc else f.foldArray f.foldKeywordAbility acc kws
  | .cantBeTargetedBy s sp ctrl _ =>
    let acc := f.foldStaticSubject acc s
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc sp
    if f.sc acc then acc else f.expr.foldPlayerFilter acc ctrl
  | .lockNonManaDuringPhase _ w => f.expr.foldPlayerFilter acc w
  | .legendRuleDisabled w sc? =>
    let acc := f.expr.foldPlayerFilter acc w
    f.foldOption f.expr.foldObjectPred acc sc?
  | .cantEnterFromZones p _ => f.expr.foldObjectPred acc p
  | .maxUntapsDuringUntapStep w _ => f.expr.foldPlayerFilter acc w
  | .cantBeTurnedFaceUp s | .cantBecomeSuspected s | .countersRemainAcrossZones s _ => f.foldStaticSubject acc s
  | .maxCounters s _ _ => f.foldStaticSubject acc s
  | .ignoreHexproofAndWard sc | .cantBecomeTappedExceptAttacking sc | .lethalDamageByPower sc => f.expr.foldObjectFilter acc sc

def foldCostTargetSpec {α : Type} (f : AstFold α) (acc : α) : CostTargetSpec → α
  | .thisSpell | .thisDisguise => acc
  | .spells caster pred _ _ _ _ _ _ _ _ =>
    let acc := f.expr.foldPlayerFilter acc caster
    if f.sc acc then acc else f.expr.foldObjectPred acc pred
  | .abilities act tag? sc tgt? _ _ _ =>
    let acc := f.expr.foldPlayerFilter acc act
    let acc := f.foldOption f.foldActivationMechanicTag acc tag?
    let acc := if f.sc acc then acc else f.expr.foldObjectFilter acc sc
    f.foldOption f.expr.foldObjectPred acc tgt?
  | .unlockDoors who | .plotFromHand who => f.expr.foldPlayerFilter acc who

def foldCostModification {α : Type} (f : AstFold α) (acc : α) : CostModification → α
  | .reduceGeneric v | .reduceGenericMin v _ | .increaseGeneric v | .increaseLife v | .reduceColorOrGeneric _ v => f.expr.foldValueExpr acc v
  | .reduceMana _ _ | .alternativeFree | .increaseManaPerExtraTarget _ => acc
  | .alternativeCost cs _ => f.foldCostSpec acc cs

def foldPlaytestRuleMod {α : Type} (f : AstFold α) (acc : α) : PlaytestRuleMod → α
  | .mayFindWhileSearching | .eurogameProductionRule | .allCreaturesAreTokens
  | .winnerWinsMatch | .nameCantBeChosen | .sequentialPhases => acc
  | .drawFromAnywhereInLibrary w => f.expr.foldPlayerFilter acc w
  | .toughnessIsLoyalty sc | .makeAllChoicesFor sc | .monoAndContinuousArtifacts sc =>
    f.expr.foldObjectFilter acc sc
  | .castAsNamedCard w p _ _ =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.expr.foldObjectPred acc p
  | .cantBeChosen s => f.foldStaticSubject acc s

def foldRuleModification {α : Type} (f : AstFold α) (acc : α) (rm : RuleModification) : α :=
  match rm with
  | .player r => f.foldStaticPlayerRule acc r
  | .play r => f.foldStaticPlayRule acc r
  | .combat r => f.foldStaticCombatRule acc r
  | .trigger r => f.foldStaticTriggerRule acc r
  | .game r => f.foldStaticGameRule acc r
  | .costMod tgt mod _ =>
    let acc := f.foldCostTargetSpec acc tgt
    if f.sc acc then acc else f.foldCostModification acc mod
  | .playtest r => f.foldPlaytestRuleMod acc r
  | .all rs => f.foldArrayAttach rs acc (fun a r _ => foldRuleModification f a r)
termination_by sizeOf rm

def foldDestOwnerSpec {α : Type} (f : AstFold α) (acc : α) : DestOwnerSpec → α
  | .controller | .owner => acc
  | .player who => f.expr.foldPlayerExpr acc who

def foldDestZoneSpec {α : Type} (f : AstFold α) (acc : α) : DestZoneSpec → α
  | .graveyard | .exile | .command => acc
  | .battlefield u | .hand u => f.foldDestOwnerSpec acc u
  | .library u pos _ _ =>
    let acc := f.foldDestOwnerSpec acc u
    if f.sc acc then acc else f.expr.foldLibraryPosSpec acc pos

def foldGrantPlayPermSpec {α : Type} (f : AstFold α) (acc : α) (g : GrantPlayPermSpec) : α :=
  let acc := f.expr.foldDurationExpr acc g.duration
  let acc := f.foldOption f.expr.foldValueExpr acc g.maxTotalManaValue?
  let acc := f.foldOption f.expr.foldCondition acc g.condition?
  let acc := f.foldOption f.expr.foldObjectPred acc g.filter?
  let acc := f.foldOption f.expr.foldPlayerExpr acc g.beneficiary?
  let acc := f.foldOption f.foldCostSpec acc g.extraCost?
  let acc := f.foldOption f.foldCostSpec acc g.altCost?
  let acc := f.foldOption f.expr.foldObjectExpr acc g.lesserMvThanObj?
  let acc := f.foldOption f.expr.foldObjectPred acc g.optionalFreeCastFilter?
  f.foldArray f.foldKeywordAbility acc g.grantKeywords

def foldDelayedReturnSpec {α : Type} (f : AstFold α) (acc : α) : DelayedReturnSpec → α
  | .immediately _ u _ | .returnThenExileAtEndStep _ u =>
    f.foldDestOwnerSpec acc u
  | .atNextEndStep _ u tappedIf? enterCounters ifCtrl? enterCountersIf =>
    let acc := f.foldDestOwnerSpec acc u
    let acc := f.foldOption f.expr.foldObjectPred acc tappedIf?
    let acc := f.foldArray (fun a (_, v) => f.expr.foldValueExpr a v) acc enterCounters
    let acc := f.foldOption (fun a (_, v) => f.expr.foldValueExpr a v) acc ifCtrl?
    f.foldArray (fun a (p, _, v) =>
      let a := f.expr.foldObjectPred a p
      if f.sc a then a else f.expr.foldValueExpr a v) acc enterCountersIf
  | .atNextEndStepUnlessPays cs _ u =>
    let acc := f.foldCostSpec acc cs
    if f.sc acc then acc else f.foldDestOwnerSpec acc u
  | .returnIfThenExileAtEndStep p _ u =>
    let acc := f.expr.foldObjectPred acc p
    if f.sc acc then acc else f.foldDestOwnerSpec acc u
  | .atOwnersNextDeclareAttackers .. => acc
  | .atNextUpkeep whose _ u =>
    let acc := f.foldTurnOwnerSpec acc whose
    if f.sc acc then acc else f.foldDestOwnerSpec acc u
  | .toZoneAtStep _ dest => f.foldDestZoneSpec acc dest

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
  let acc := f.foldOption f.expr.foldPlayerExpr acc m.attackingPlayer?
  let acc := f.foldOption f.expr.foldObjectExpr acc m.attachTo?
  let acc := f.foldOption f.expr.foldPlayerExpr acc m.attachToPlayer?
  let acc := f.foldArray (fun a (_, v) => f.expr.foldValueExpr a v) acc m.enterCounters
  let acc := f.foldArray (fun a (p, _, v) =>
    let a := f.expr.foldObjectPred a p
    if f.sc a then a else f.expr.foldValueExpr a v) acc m.enterCountersIf
  let acc := f.foldOption f.foldDelayedReturnSpec acc m.delayedReturn?
  let acc := f.foldOption f.foldGrantPlayPermSpec acc m.grantPlayPerm?
  let acc := f.foldOption f.foldMoveChoiceSpec acc m.choice?
  let acc := f.foldArray f.foldKeywordAbility acc m.enterKeywords
  let acc := f.foldArray f.foldKeywordAbility acc m.enterKeywordsUntilEot
  let acc := f.foldOption f.expr.foldObjectPred acc m.enterTappedAndAttackingIf?
  let acc := f.foldOption f.foldTargetSlot acc m.enterAsEnchant?
  let acc := f.foldOption f.expr.foldObjectExpr acc m.blocking?
  let acc := f.foldOption f.expr.foldObjectExpr acc m.exileUntilLeaves?
  f.foldOption f.expr.foldObjectExpr acc m.hauntTarget?

def foldDelayedTokenAction {α : Type} (f : AstFold α) (acc : α) : DelayedTokenAction → α
  | .sacrificeAtEndStep | .sacrificeAtYourEndStep | .sacrificeAtNextUpkeep | .destroyAtEndStep | .exileAtEndStep | .exileAtEndOfCombat | .sacrificeAtEndOfCombat
  | .exileWhenSourceLeaves => acc
  | .sacrificeAtEndStepUnless c | .exileAtEndStepUnless c => f.expr.foldCondition acc c

def foldEnterMods {α : Type} (f : AstFold α) (acc : α) (m : EnterMods) : α :=
  let acc := f.foldOption f.expr.foldPlayerExpr acc m.attackingPlayer?
  let acc := f.foldOption f.expr.foldPlayerExpr acc m.mustAttackPlayer?
  let acc := f.foldOption f.expr.foldObjectExpr acc m.linkObjects?
  let acc := f.foldOption f.expr.foldObjectExpr acc m.attachTo?
  let acc := f.foldOption f.expr.foldPlayerExpr acc m.attachToPlayer?
  let acc := f.foldArray (fun a (_, v) => f.expr.foldValueExpr a v) acc m.counters
  let acc := f.foldArray f.foldKeywordAbility acc m.grantKeywordsUntilEot
  let acc := f.foldArray f.foldKeywordAbility acc m.grantKeywordsIndefinite
  let acc := f.foldOption f.expr.foldObjectExpr acc m.blocking?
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
    | .playerOrControlledPlaneswalker p => f.expr.foldPlayerExpr acc p
    | .defendingTargetOf o => f.expr.foldObjectExpr acc o
    | .targetSlot _ | .allTargets | .chosenCreatureOrPlayer => acc

def foldDamageOp {α : Type} (f : AstFold α) (acc : α) : DamageOp → α
  | .deal src to amt _ =>
    let acc := f.expr.foldObjectExpr acc src
    let acc := if f.sc acc then acc else f.foldRecipientExpr acc to
    if f.sc acc then acc else f.expr.foldValueExpr acc amt
  | .dealConditional src branches =>
    let acc := f.expr.foldObjectExpr acc src
    if f.sc acc then acc
    else f.expr.foldArray (fun a (c, to, amt) =>
      let a := f.expr.foldCondition a c
      let a := if f.sc a then a else f.foldRecipientExpr a to
      if f.sc a then a else f.expr.foldValueExpr a amt) acc branches
  | .fight a b _ _ | .pairFights a b =>
    let acc := f.expr.foldObjectExpr acc a
    if f.sc acc then acc else f.expr.foldObjectExpr acc b
  | .eachDealsPowerTo srcs to =>
    let acc := f.expr.foldObjectExpr acc srcs
    if f.sc acc then acc else f.foldRecipientExpr acc to
  | .dealDividedAtResolution src ch cands amt =>
    let acc := f.expr.foldObjectExpr acc src
    let acc := if f.sc acc then acc else f.expr.foldPlayerExpr acc ch
    let acc := if f.sc acc then acc else f.expr.foldObjectExpr acc cands
    if f.sc acc then acc else f.expr.foldValueExpr acc amt

def foldLifeOp {α : Type} (f : AstFold α) (acc : α) : LifeOp → α
  | .gain w a | .lose w a | .set w a =>
    let acc := f.expr.foldPlayerExpr acc w
    if f.sc acc then acc else f.expr.foldValueExpr acc a
  | .exchangeWithToughness w o =>
    let acc := f.expr.foldPlayerExpr acc w
    if f.sc acc then acc else f.expr.foldObjectExpr acc o
  | .exchangePlayers a b =>
    let acc := f.expr.foldPlayerExpr acc a
    if f.sc acc then acc else f.expr.foldPlayerExpr acc b
  | .redistribute => acc

def foldCounterModifyMode {α : Type} (f : AstFold α) (acc : α) : CounterModifyMode → α
  | .put _ c _ | .distribute _ c _ => f.expr.foldValueExpr acc c
  | .remove _ c _ _ => f.foldExprCountRange acc c
  | .moveAll src _ | .moveOne src _ | .moveAnyOne src | .moveAnyNumber src _ _
  | .moveOneOfEachMissingKind src | .copyFromLki src | .copyMissingKeywords src =>
    f.expr.foldObjectExpr acc src
  | .moveCount src _ cnt =>
    let acc := f.expr.foldObjectExpr acc src
    if f.sc acc then acc else f.expr.foldValueExpr acc cnt
  | .removeAnyAmong _ maxC? _ => f.foldOption f.expr.foldValueExpr acc maxC?
  | .double _ | .putAnotherOfChosen | .putEventCounters _ | .putChoiceOf _ => acc

def foldPermanentOp {α : Type} (f : AstFold α) (acc : α) : PermanentOp → α
  | .setTapped o _ ch? =>
    let acc := f.expr.foldObjectExpr acc o
    f.foldOption f.foldMoveChoiceSpec acc ch?
  | .tapOrUntap o => f.expr.foldObjectExpr acc o
  | .modifyCounters m o ch? =>
    let acc := f.foldCounterModifyMode acc m
    let acc := if f.sc acc then acc else f.expr.foldObjectExpr acc o
    f.foldOption f.foldMoveChoiceSpec acc ch?
  | .attach a b _ =>
    let acc := f.expr.foldObjectExpr acc a
    if f.sc acc then acc else f.expr.foldObjectExpr acc b
  | .unattach o => f.expr.foldObjectExpr acc o
  | .meld p _ _ _ => f.expr.foldObjectPred acc p
  | .attachToPlayer a w _ =>
    let acc := f.expr.foldObjectExpr acc a
    if f.sc acc then acc else f.expr.foldPlayerExpr acc w
  | .transform o | .turnFaceDown o _ | .phaseIn o | .chooseCounterModify o _ _ _ | .setDesignation o _ _ | .reselectAttackTarget o _
  | .removeFromCombat o | .noteActivationManaType o | .regenerate o | .detain o | .evolve o | .train o | .mentor o =>
    f.expr.foldObjectExpr acc o
  | .setAttackTarget a p | .setAttacking a p =>
    let acc := f.expr.foldObjectExpr acc a
    if f.sc acc then acc else f.expr.foldPlayerExpr acc p
  | .turnFaceUp o ch? =>
    let acc := f.expr.foldObjectExpr acc o
    f.foldOption f.foldMoveChoiceSpec acc ch?
  | .phaseOut o p? _ _ =>
    let acc := f.expr.foldObjectExpr acc o
    f.foldOption f.expr.foldPlayerExpr acc p?
  | .assimilate o ch? _ =>
    let acc := f.expr.foldObjectExpr acc o
    f.foldOption f.foldMoveChoiceSpec acc ch?
  | .shareKeywords fromSc toObjs _ dur =>
    let acc := f.expr.foldObjectFilter acc fromSc
    let acc := if f.sc acc then acc else f.expr.foldObjectExpr acc toObjs
    if f.sc acc then acc else f.expr.foldDurationExpr acc dur
  | .monstrosity o n | .earthbend o n | .endure o n =>
    let acc := f.expr.foldObjectExpr acc o
    if f.sc acc then acc else f.expr.foldValueExpr acc n
  | .putCounterPerColor pred _ _ => f.expr.foldObjectPred acc pred
  | .cumulativeUpkeep cs => f.foldCostSpec acc cs
  | .exploit => acc
  | .pairSoulbond p? => f.foldOption f.expr.foldObjectExpr acc p?
  | .indicate o | .writeTypeToBuddyList o | .swapEquipmentWithHand o | .swapAuraWithHand o
  | .changeRoomDoor o _ | .revealAndMayTurnFaceUp o _ | .moveAuraToAnotherSameController o =>
    f.expr.foldObjectExpr acc o
  | .removeAllCountersFromTarget _ => acc
  | .removeCountersFromTarget _ _ cnt => f.foldExprCountRange acc cnt
  | .spellEntersWithCounters o _ cnt? | .healDamage o cnt? _ =>
    let acc := f.expr.foldObjectExpr acc o
    f.foldOption f.expr.foldValueExpr acc cnt?
  | .exert o actor? =>
    let acc := f.expr.foldObjectExpr acc o
    f.foldOption f.expr.foldPlayerExpr acc actor?
  | .becomeBlockedBy a b | .hostAtRealm a b =>
    let acc := f.expr.foldObjectExpr acc a
    if f.sc acc then acc else f.expr.foldObjectExpr acc b

def foldInspectSource {α : Type} (f : AstFold α) (acc : α) : InspectSource → α
  | .topCards w c _ | .millCards w c | .exileUntilTotalMv w c =>
    let acc := f.expr.foldPlayerExpr acc w
    if f.sc acc then acc else f.expr.foldValueExpr acc c
  | .revealUntil w p c _ =>
    let acc := f.expr.foldPlayerExpr acc w
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc p
    if f.sc acc then acc else f.expr.foldValueExpr acc c
  | .allButBottom w _ | .exileAsManyAsYouChoose w | .outsideTheGame w _ => f.expr.foldPlayerExpr acc w
  | .revealSideboardRandomUntil w p =>
    let acc := f.expr.foldPlayerExpr acc w
    if f.sc acc then acc else f.expr.foldObjectPred acc p

def foldInspectAction {α : Type} (f : AstFold α) (acc : α) : InspectAction → α
  | .takeMatching flt cnt dest mods _ _ sec? split? gc? eqTo? altDest? _ =>
    let acc := f.expr.foldObjectPred acc flt
    let acc := if f.sc acc then acc else f.foldExprCountRange acc cnt
    let acc := if f.sc acc then acc else f.foldDestZoneSpec acc dest
    let acc := if f.sc acc then acc else f.foldMoveMods acc mods
    let acc := f.foldOption (fun a (p2, c2, d2, m2) =>
      let a := f.expr.foldObjectPred a p2
      let a := if f.sc a then a else f.foldExprCountRange a c2
      let a := if f.sc a then a else f.foldDestZoneSpec a d2
      if f.sc a then a else f.foldMoveMods a m2) acc sec?
    let acc := f.foldOption (fun a (sp, sd, sm) =>
      let a := f.expr.foldObjectPred a sp
      let a := if f.sc a then a else f.foldDestZoneSpec a sd
      if f.sc a then a else f.foldMoveMods a sm) acc split?
    let acc := f.foldOption f.foldGroupTargetConstraint acc gc?
    let acc := f.foldOption f.expr.foldObjectPred acc eqTo?
    f.foldOption (fun a (ac, ad, am) =>
      let a := f.expr.foldCondition a ac
      let a := if f.sc a then a else f.foldDestZoneSpec a ad
      if f.sc a then a else f.foldMoveMods a am) acc altDest?
  | .sequentialPicks picks _ =>
    f.foldArray (fun a (d, m) =>
      let a := f.foldDestZoneSpec a d
      if f.sc a then a else f.foldMoveMods a m) acc picks
  | .splitIntoPiles sp ch _ d1 d2 _ =>
    let acc := f.expr.foldPlayerExpr acc sp
    let acc := if f.sc acc then acc else f.expr.foldPlayerExpr acc ch
    let acc := if f.sc acc then acc else f.foldDestZoneSpec acc d1
    if f.sc acc then acc else f.foldDestZoneSpec acc d2
  | .faceDownFaceUpPiles cnt ch cd perm rd =>
    let acc := f.expr.foldValueExpr acc cnt
    let acc := if f.sc acc then acc else f.expr.foldPlayerExpr acc ch
    let acc := if f.sc acc then acc else f.foldDestZoneSpec acc cd
    let acc := if f.sc acc then acc else f.foldGrantPlayPermSpec acc perm
    if f.sc acc then acc else f.foldDestZoneSpec acc rd
  | .excludeOneThenCast ch perm =>
    let acc := f.expr.foldPlayerExpr acc ch
    if f.sc acc then acc else f.foldGrantPlayPermSpec acc perm
  | .exileOnePerControlledColor perm => f.foldGrantPlayPermSpec acc perm
  | .takeOnePerCardType dest onlyTypesOf? =>
    let acc := f.foldDestZoneSpec acc dest
    f.foldOption f.expr.foldObjectExpr acc onlyTypesOf?
  | .takeOnePerExactColorPair dest => f.foldDestZoneSpec acc dest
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
  let acc := f.foldOption (fun a (d, m) =>
    let a := f.foldDestZoneSpec a d
    if f.sc a then a else f.foldMoveMods a m) acc s.altDest?
  let acc := f.foldOption f.expr.foldCondition acc s.altDestIf?
  let acc := f.foldOption f.expr.foldCondition acc s.untapIf?
  let acc := f.foldOption (fun a (who, _) => f.expr.foldPlayerExpr a who) acc s.oppChooseToHand?
  let acc := f.foldOption f.expr.foldObjectExpr acc s.alsoPutToDest?
  let acc := f.foldOption (fun a (cond, pred, d, m) =>
    let a := f.expr.foldCondition a cond
    let a := if f.sc a then a else f.expr.foldObjectPred a pred
    let a := if f.sc a then a else f.foldDestZoneSpec a d
    if f.sc a then a else f.foldMoveMods a m) acc s.conditionalDest?
  let acc := f.foldOption f.expr.foldObjectPred acc s.secondFilter?
  let acc := f.foldArray f.expr.foldObjectPred acc s.extraFilters
  let acc :=
    f.foldOption (fun a (d, m) =>
      let a := f.foldDestZoneSpec a d
      if f.sc a then a else f.foldMoveMods a m) acc s.oppChooseDest?
  if f.sc acc then acc else f.foldOption f.expr.foldObjectPred acc s.attachToMatching?

def foldResolutionChoiceKind {α : Type} (f : AstFold α) (acc : α) : ResolutionChoiceKind → α
  | .keyword ks r? _ =>
    let acc := f.foldArray f.foldKeywordAbility acc ks
    f.foldOption f.expr.foldObjectExpr acc r?
  | .opponentAtRandom p | .playerAtRandom p => f.expr.foldPlayerPred acc p
  | .creatureType _ | .color | .colorOrColorless | .oddOrEven | .playerWithMostLife | .cardName | .landCardName | .creatureCardName _ | .opponent | .player | .numberRange _ _ | .nonbasicLandType | .basicLandType | .cardType _ | .twoPlayers | .landOrNonland | .planeswalkerType | .leftOrRight => acc

def foldPlayerOp {α : Type} (f : AstFold α) (acc : α) : PlayerOp → α
  | .drawCards w a _ _ | .scry w a | .surveil w a | .fateseal w a | .timeTravel w a
  | .learn w a | .amass w _ a | .discover w a
  | .giveCounters w _ a | .rollDie w _ a | .flipCoin w a _ | .blight w a | .bolster w a =>
    let acc := f.expr.foldPlayerExpr acc w
    if f.sc acc then acc else f.expr.foldValueExpr acc a
  | .chooseObjects ch objs cnt _ _ _ =>
    let acc := f.expr.foldPlayerExpr acc ch
    let acc := if f.sc acc then acc else f.expr.foldObjectExpr acc objs
    if f.sc acc then acc else f.foldExprCountRange acc cnt
  | .chooseOnePerPlayerThenSacrificeUnshared ch flt =>
    let acc := f.expr.foldPlayerExpr acc ch
    if f.sc acc then acc else f.expr.foldObjectPred acc flt
  | .chooseOnePerSubtype ch _ pool =>
    let acc := f.expr.foldPlayerExpr acc ch
    if f.sc acc then acc else f.expr.foldObjectFilter acc pool
  | .flipCoinForEach objs _ => f.expr.foldObjectExpr acc objs
  | .clash who opp =>
    let acc := f.expr.foldPlayerExpr acc who
    if f.sc acc then acc else f.expr.foldPlayerExpr acc opp
  | .airbend objs => f.expr.foldObjectExpr acc objs
  | .chooseSubsetTotalPowerThenSacrificeRest _ => acc
  | .choosePartyThenSacrificeRest who => f.expr.foldPlayerExpr acc who
  | .eachPlayerChoosesThenExile flt _ _ _ _ _ _ _ => f.expr.foldObjectPred acc flt
  | .chooseLinkedObject src flt =>
    let acc := f.expr.foldObjectExpr acc src
    if f.sc acc then acc else f.expr.foldObjectPred acc flt
  | .discardHandThenDrawDelta who _ => f.expr.foldPlayerFilter acc who
  | .mutualTopCardRevealLifeLoss who => f.expr.foldPlayerExpr acc who
  | .chooseUpToThenSacrificeRest flt _ _ destFlt? =>
    let acc := f.expr.foldObjectPred acc flt
    f.foldOption f.expr.foldObjectPred acc destFlt?
  | .eachDiscardOrSacrifice players cardPred permPred =>
    let acc := f.expr.foldArray f.expr.foldPlayerExpr acc players
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc cardPred
    if f.sc acc then acc else f.expr.foldObjectPred acc permPred
  | .eachOpponentChoosesDistinctToBattlefield zs flt =>
    let acc := f.expr.foldZoneSetSpec acc zs
    if f.sc acc then acc else f.expr.foldObjectPred acc flt
  | .eachMayDiscardHandAndDraw _ _ => acc
  | .modifySpeed w _ _ => f.expr.foldPlayerExpr acc w
  | .separatePermanentsAndSacrificePile owner splitter =>
    let acc := f.expr.foldPlayerExpr acc owner
    if f.sc acc then acc else f.expr.foldPlayerExpr acc splitter
  | .anyOpponentMayTakeDamage src amt =>
    let acc := f.expr.foldObjectExpr acc src
    if f.sc acc then acc else f.expr.foldValueExpr acc amt
  | .revealTopOpponentMayMillForDamage src who =>
    let acc := f.expr.foldObjectExpr acc src
    if f.sc acc then acc else f.expr.foldPlayerExpr acc who
  | .anyOpponentMaySacrifice pred => f.expr.foldObjectPred acc pred
  | .killingWave sc lifeCost =>
    let acc := f.expr.foldObjectFilter acc sc
    if f.sc acc then acc else f.expr.foldValueExpr acc lifeCost
  | .secretNumberBid pf _ => f.expr.foldPlayerFilter acc pf
  | .emptyManaPool w to? =>
    let acc := f.expr.foldPlayerExpr acc w
    f.foldOption f.expr.foldPlayerExpr acc to?
  | .removeCounters w _ | .doubleCounters w _ => f.expr.foldPlayerExpr acc w
  | .inspectLibrary s => f.foldInspectLibrarySpec acc s
  | .searchLibrary s => f.foldSearchLibrarySpec acc s
  | .reveal w o cnt? _ _ =>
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
  | .explore o times =>
    let acc := f.expr.foldObjectExpr acc o
    if f.sc acc then acc else f.expr.foldValueExpr acc times
  | .connive o a =>
    let acc := f.expr.foldObjectExpr acc o
    if f.sc acc then acc else f.expr.foldValueExpr acc a
  | .empowerPlaneswalker _ a => f.expr.foldValueExpr acc a
  | .setStatus w _ c? =>
    let acc := f.expr.foldPlayerExpr acc w
    f.foldOption f.expr.foldCondition acc c?
  | .choose w k =>
    let acc := f.expr.foldPlayerExpr acc w
    if f.sc acc then acc else f.foldResolutionChoiceKind acc k
  | .limDulsVault w _ _ | .mergeTopTwoIntoMdfcToHand w => f.expr.foldPlayerExpr acc w
  | .crossOutDigitAndCheckWin o => f.expr.foldObjectExpr acc o
  | .planeswalk | .chooseRandomDigits _ | .passTheBall => acc
  | .manifestDread w times =>
    let acc := f.expr.foldPlayerExpr acc w
    if f.sc acc then acc else f.expr.foldValueExpr acc times
  | .opponentPicksOneOfTwoTargets dmg => f.expr.foldValueExpr acc dmg
  | .eachMayDiscardOrSacrifice pf cp pp =>
    let acc := f.expr.foldPlayerFilter acc pf
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc cp
    if f.sc acc then acc else f.expr.foldObjectPred acc pp
  | .schemeAction _ => acc
  | .putOnePerCardTypeFromHand src => f.expr.foldObjectExpr acc src
  | .parley .. | .eachPlayerMayDrawThenGainLife .. => acc
  | .temptingOfferSearch flt dest mods =>
    let acc := f.expr.foldObjectPred acc flt
    let acc := if f.sc acc then acc else f.foldDestZoneSpec acc dest
    if f.sc acc then acc else f.foldMoveMods acc mods
  | .exileAndCloakPile objs topCnt _ =>
    let acc := f.expr.foldObjectExpr acc objs
    if f.sc acc then acc else f.expr.foldValueExpr acc topCnt
  | .selectiveObliteration => acc
  | .eachMayExileHandAndDraw cnt => f.expr.foldValueExpr acc cnt
  | .revealHandOrTopAndPut who pred =>
    let acc := f.expr.foldPlayerExpr acc who
    if f.sc acc then acc else f.expr.foldObjectPred acc pred
  | .eachMayShuffleHandGraveyardDraw _ => acc
  | .eachDiscardThenDrawIfNot who pred =>
    let acc := f.expr.foldPlayerExpr acc who
    if f.sc acc then acc else f.expr.foldObjectPred acc pred
  | .willOfTheCouncilExile pred _ _ _ zones dest? =>
    let acc := f.expr.foldObjectPred acc pred
    let acc := if f.sc acc then acc else f.expr.foldZoneSetSpec acc zones
    f.foldOption f.foldDestZoneSpec acc dest?
  | .resolveRadiation => acc
  | .secretNumberMatch opp _ _ => f.expr.foldPlayerExpr acc opp
  | .drawThenDiscardCompareMv other => f.expr.foldPlayerExpr acc other
  | .collectEvidence who amt? _ =>
    let acc := f.expr.foldPlayerExpr acc who
    f.foldOption f.expr.foldValueExpr acc amt?
  | .secretChooseSubtype _ | .secretChooseOpponent
  | .secretCouncilVoteOtherPlayer .. | .secretBinaryChoiceDamage .. => acc
  | .eachPlayerMayPutCounters _ cnt _ _ => f.expr.foldValueExpr acc cnt
  | .eachExilesCardOrPermanent pf cp pp =>
    let acc := f.expr.foldPlayerFilter acc pf
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc cp
    if f.sc acc then acc else f.expr.foldObjectPred acc pp
  | .noteUnusedCreatureType src => f.expr.foldObjectExpr acc src
  | .opponentGuessesTopCardKind who => f.expr.foldPlayerExpr acc who
  | .secretCouncilVotePlayer | .eachPlayerReturnsFromGraveyard _ => acc
  | .secretCouncilVotePermanentCounters pred _ _ =>
    f.expr.foldObjectPred acc pred
  | .eachOpponentChoosesPermanent pred who =>
    f.expr.foldPlayerExpr (f.expr.foldObjectPred acc pred) who
  | .eachOpponentExilesGreatestPower cond? =>
    f.foldOption f.expr.foldCondition acc cond?
  | .exileHandWithMvSuspend who cardPred _ =>
    let acc := f.expr.foldPlayerExpr acc who
    if f.sc acc then acc else f.expr.foldObjectPred acc cardPred
  | .chooseNamedAnchor who _ _ => f.expr.foldPlayerExpr acc who
  | .mayCastWithSuspendCostFromHand | .seventhDoctorGuess | .toymakersTrapGuess
  | .eachPlayerMayDrawNoAttackNextTurn | .secretVoteCount _ _ | .chaosEnsues
  | .eachPlayerCopiesLeftCreature _ | .humanTimeLordMetaCrisis
  | .eachPlayerChoosesCreatureType | .joinForcesPayMana
  | .rollPlanarDie | .planeswalkRevealPlanes .. => acc
  | .eachExileUntilNonlandAndCast who => f.expr.foldPlayerExpr acc who
  | .revealHandChooseAndGraveyardExile who hp gp =>
    let acc := f.expr.foldPlayerExpr acc who
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc hp
    if f.sc acc then acc else f.expr.foldObjectPred acc gp
  | .twoFaceDownPilesTurnOneUp _ ch d1 d2 =>
    let acc := f.expr.foldPlayerExpr acc ch
    let acc := if f.sc acc then acc else f.foldDestZoneSpec acc d1
    if f.sc acc then acc else f.foldDestZoneSpec acc d2
  | .eachRevealCountPutRest cp pp rd =>
    let acc := f.expr.foldObjectPred acc cp
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc pp
    if f.sc acc then acc else f.foldDestZoneSpec acc rd

def foldTurnOp {α : Type} (f : AstFold α) (acc : α) : TurnOp → α
  | .extraTurn w r? _ c =>
    let acc := f.expr.foldPlayerExpr acc w
    let acc := f.foldOption f.foldRuleModification acc r?
    if f.sc acc then acc else f.expr.foldValueExpr acc c
  | .skipTurns w c =>
    let acc := f.expr.foldPlayerExpr acc w
    if f.sc acc then acc else f.expr.foldValueExpr acc c
  | .skipPhaseNextTurn w _ => f.expr.foldPlayerExpr acc w
  | .extraPhase _ _ _ _ _ pred? _ _ _ => f.foldOption f.expr.foldObjectPred acc pred?
  | .extraStep _ _ cnt _ => f.expr.foldValueExpr acc cnt
  | .endPhase _ | .endTurn | .reverseTurnOrder => acc
  | .restartGame ke? eu? =>
    let acc := f.foldOption f.expr.foldObjectExpr acc ke?
    f.foldOption f.expr.foldPlayerExpr acc eu?

def foldStackOp {α : Type} (f : AstFold α) (acc : α) : StackOp → α
  | .counterStack o _ _ matchPred? _ _ _ _ _ =>
    let acc := f.expr.foldObjectExpr acc o
    f.foldOption f.expr.foldObjectPred acc matchPred?
  | .chooseNewTargets o _ fixedTgt? =>
    let acc := f.expr.foldObjectExpr acc o
    f.foldOption f.expr.foldObjectExpr acc fixedTgt?
  | .demonstrateCopy o => f.expr.foldObjectExpr acc o
  | .copyStackObject o c _ copier? _ _ em? fOlt? _ grantKws fixedTgt? _ _ =>
    let acc := f.expr.foldObjectExpr acc o
    let acc := if f.sc acc then acc else f.expr.foldValueExpr acc c
    let acc := f.foldOption f.expr.foldPlayerExpr acc copier?
    let acc := f.foldOption f.foldEnterMods acc em?
    let acc := f.foldOption f.expr.foldObjectFilter acc fOlt?
    let acc := f.foldArray f.foldKeywordAbility acc grantKws
    f.foldOption f.expr.foldObjectExpr acc fixedTgt?
  | .setChosenX o c =>
    let acc := f.expr.foldObjectExpr acc o
    if f.sc acc then acc else f.expr.foldValueExpr acc c
  | .mayCastOrPlay o p =>
    let acc := f.expr.foldObjectExpr acc o
    if f.sc acc then acc else f.foldGrantPlayPermSpec acc p
  | .createNamedCopyAndMayCast _ _ _ _ => acc
  | .copySagaChapter o _ | .temptingOfferCopySpell o => f.expr.foldObjectExpr acc o
  | .copyAllSpellsThenOtherAbilities => acc
  | .copyForEachChosenTarget sp pred cost =>
    let acc := f.expr.foldObjectExpr acc sp
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc pred
    if f.sc acc then acc else f.foldCostSpec acc cost

def foldForEachSpec {α : Type} (f : AstFold α) (acc : α) : ForEachSpec → α
  | .eachPlayer pf _ => f.expr.foldPlayerFilter acc pf
  | .eachObject o => f.expr.foldObjectExpr acc o
  | .chosenObjects ch o cnt =>
    let acc := f.expr.foldPlayerExpr acc ch
    let acc := if f.sc acc then acc else f.expr.foldObjectExpr acc o
    if f.sc acc then acc else f.foldExprCountRange acc cnt
  | .eachTargetSlot => acc
  | .repeatTimes c => f.expr.foldValueExpr acc c

def foldCopyModificationLeaf {α : Type} (f : AstFold α) (acc : α) : CopyModification → α
  | .addKeywords ks => f.foldArray f.foldKeywordAbility acc ks
  | .addKeywordIfMissing _ kw => f.foldKeywordAbility acc kw
  | _ => acc

def foldStaticReplacementSpecLeaf {α : Type} (f : AstFold α) (acc : α) : StaticReplacementSpec → α
  | .entersTapped subj c? =>
    let acc := f.foldStaticSubject acc subj
    f.foldOption f.expr.foldCondition acc c?
  | .entersTappedUnlessPay cs c? =>
    let acc := f.foldCostSpec acc cs
    f.foldOption f.expr.foldCondition acc c?
  | .mayEnterTappedGetCounters _ _ => acc
  | .entersUntapped sc | .entersTappedAndAttacking sc | .entersWithEachCounterKindOf sc
  | .saveFromDestroyRemoveCounters sc _ | .entersRemovingAllCounters sc _ _ => f.expr.foldObjectFilter acc sc
  | .asEntersDiscardForKeywordCounters pred _ => f.expr.foldObjectPred acc pred
  | .entersWithAddedSubtypes sc _ counters? _ _ =>
    let acc := f.expr.foldObjectFilter acc sc
    if f.sc acc then acc
    else f.foldOption (fun a (_, cnt, _) => f.expr.foldValueExpr a cnt) acc counters?
  | .asEntersMayBounceForCounters flt _ cnt =>
    let acc := f.expr.foldObjectFilter acc flt
    if f.sc acc then acc else f.expr.foldValueExpr acc cnt
  | .entersBackFaceUp subj => f.foldStaticSubject acc subj
  | .entersExilingCardsForCounters zs pred maxCnt _ _ _ =>
    let acc := f.expr.foldZoneSetSpec acc zs
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc pred
    if f.sc acc then acc else f.expr.foldValueExpr acc maxCnt
  | .entersWithCounters subj _ cnt _ =>
    let acc := f.foldStaticSubject acc subj
    if f.sc acc then acc else f.expr.foldValueExpr acc cnt
  | .entersWithChosenCounter opts =>
    f.foldArray (fun a (_, cnt) => f.expr.foldValueExpr a cnt) acc opts
  | .entersWithKeywords kws => f.foldArray f.foldKeywordAbility acc kws
  | .asEntersChoosePtAndKeyword opts =>
    f.foldArray (fun a (_, _, kw) => f.foldKeywordAbility a kw) acc opts
  | .multiplyTokens w _ _ tp? =>
    let acc := f.expr.foldPlayerFilter acc w
    f.foldOption f.expr.foldObjectPred acc tp?
  | .extraDraw w _ _ _ _ | .replaceMultiDraw w _ | .unspentManaBecomesColorless w _
  | .modifyLifeGain w _ _ | .modifyLifeLoss w _ _ | .replaceDrawWithRevealUntil w _
  | .modifyMill w _ _ | .discardToLibraryTop w _ _
  | .winOnEmptyLibraryDraw w | .skipEmptyLibraryDraw w | .exileFoundWhileSearching w _ _ | .skipExtraTurn w
  | .modifyProliferate w _ | .replaceLearnReturnSelf w _
  | .replacePayLifeWithExileTop w
  | .replaceLifeLossWithLinkedShield w | .replaceCoinFlipWithD20 w | .replaceD20WithCoinFlip w =>
    f.expr.foldPlayerFilter acc w
  | .multiplyTappedMana w _ sp? =>
    let acc := f.expr.foldPlayerFilter acc w
    f.foldOption f.expr.foldObjectPred acc sp?
  | .exileInsteadOfGraveyard w _ _ pred _ =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.expr.foldObjectPred acc pred
  | .redirectDraw fromW toW _ =>
    let acc := f.expr.foldPlayerFilter acc fromW
    if f.sc acc then acc else f.expr.foldPlayerFilter acc toW
  | .shuffleIntoLibraryInsteadOfGraveyard subj _ => f.foldStaticSubject acc subj
  | .exileSelfInsteadOfGraveyard | .exileSelfIfWouldLeaveBattlefield | .discardSelfToBattlefieldIfOpponent _ | .umbraArmor => acc
  | .extraDrawOnConnive w sc _ =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else f.expr.foldObjectFilter acc sc
  | .modifyCountersPut sc _ byP? _ _ _ _ _ =>
    let acc := f.expr.foldObjectFilter acc sc
    f.foldOption f.expr.foldPlayerFilter acc byP?
  | .modifyPlayerCounters w _ _ _ | .capPlayerCountersOncePerTurn w _ _ => f.expr.foldPlayerFilter acc w
  | .preventDamage subj amt? srcPred? _ _ _ _ _ _ _ _ _ =>
    let acc := f.foldStaticSubject acc subj
    let acc := f.foldOption f.expr.foldValueExpr acc amt?
    f.foldOption f.expr.foldObjectPred acc srcPred?
  | .preventCombatDamageToPlayerDrawHalf subj =>
    f.foldStaticSubject acc subj
  | .preventHalfDamage rec _ => f.expr.foldRecipientFilter acc rec
  | .replaceDamageWithCounters subj _ => f.foldStaticSubject acc subj
  | .replaceTokensWithChosenCreatureCopy w _ _ _ | .extraSurveil w _ _ =>
    f.expr.foldPlayerFilter acc w
  | .preventDamageToPlayer w amt? _ srcPred? _ _ _ _ _ _ _ =>
    let acc := f.expr.foldPlayerFilter acc w
    let acc := f.foldOption f.expr.foldValueExpr acc amt?
    f.foldOption f.expr.foldObjectPred acc srcPred?
  | .redirectDamage fromRec toObj amt? =>
    let acc := f.expr.foldRecipientFilter acc fromRec
    let acc := if f.sc acc then acc else f.expr.foldObjectExpr acc toObj
    f.foldOption f.expr.foldValueExpr acc amt?
  | .modifyDamage sc _ rec _ addAmt minAmt? _ =>
    let acc := f.expr.foldObjectFilter acc sc
    let acc := if f.sc acc then acc else f.expr.foldRecipientFilter acc rec
    let acc := if f.sc acc then acc else f.expr.foldValueExpr acc addAmt
    f.foldOption f.expr.foldValueExpr acc minAmt?
  | .healOtherDamageWhenDealt subj => f.foldStaticSubject acc subj
  | .exileSpellOnResolve sp _ _ _ _ _ => f.expr.foldObjectExpr acc sp
  | .exileIfNotCast sc | .asEntersExileTwoCopyAndCounters sc => f.expr.foldObjectFilter acc sc
  | .replaceTappedMana p _ _ | .preventDamageFrom p _ _ | .asEntersExileAsBackFace _ p _ _ =>
    f.expr.foldObjectPred acc p
  | .entersUnderChosenOpponentControl => acc
  | .asTurnedFaceUpWithCounters _ cnt _ => f.expr.foldValueExpr acc cnt
  | .replaceExploreDouble subj | .replaceExploreScry subj _ => f.foldStaticSubject acc subj
  | .asAttachedChooseCraftCard pred => f.expr.foldObjectPred acc pred
  | .untapStepRemoveCounterInstead subj _ => f.foldStaticSubject acc subj
  | .extraVillainousChoice w _ | .planeswalkLookTopTwo w | .rollPlanarDieExtraIgnore w => f.expr.foldPlayerFilter acc w
  | .shuffleInsteadOfEnteringFromExile sc | .keepOneLoyaltyOnFatalDamage sc => f.expr.foldObjectFilter acc sc
  | .modifyScry w _ => f.expr.foldPlayerFilter acc w
  | .redirectDamageFromSource src toP _ _ =>
    let acc := f.expr.foldObjectExpr acc src
    if f.sc acc then acc else f.expr.foldPlayerExpr acc toP
  | .preventCombatDamageToCreatureShuffle subj => f.foldStaticSubject acc subj
  | .asAttachedChoose _ | .planeswalkBecomesChaos => acc
  | _ => acc

def foldInstructionLeaf {α : Type} (f : AstFold α) (acc : α) : Instruction → α
  | .moveZone objs dest _ mods =>
    let acc := f.expr.foldObjectExpr acc objs
    let acc := if f.sc acc then acc else f.foldDestZoneSpec acc dest
    if f.sc acc then acc else f.foldMoveMods acc mods
  | .permanent op => f.foldPermanentOp acc op
  | .damage op => f.foldDamageOp acc op
  | .life op => f.foldLifeOp acc op
  | .player op => f.foldPlayerOp acc op
  | .turn op => f.foldTurnOp acc op
  | .stack op => f.foldStackOp acc op
  | _ => acc

def foldContinuousModificationLeaf {α : Type} (f : AstFold α) (acc : α) : ContinuousModification → α
  | .grantKeywords ks _ | .loseKeywords ks => f.foldArray f.foldKeywordAbility acc ks
  | .grantEscapeEqualManaCost ec => f.foldCostSpec acc ec
  | .copyActivatedFrom src _ _ _ _ => f.expr.foldObjectFilter acc src
  | .copyActivatedFromExpr src _ => f.expr.foldObjectExpr acc src
  | .gainOtherAbilitiesOf src => f.expr.foldObjectExpr acc src
  | .setBasePT p? t? =>
    let acc := f.foldOption f.expr.foldValueExpr acc p?
    f.foldOption f.expr.foldValueExpr acc t?
  | .modifyPT p t =>
    let acc := f.expr.foldValueExpr acc p
    if f.sc acc then acc else f.expr.foldValueExpr acc t
  | .gainControl who => f.expr.foldPlayerExpr acc who
  | .exchangeControl o => f.expr.foldObjectExpr acc o
  | .setEnchantRestriction sl => f.foldTargetSlot acc sl
  | .applyRule r => f.foldRuleModification acc r
  | .setCreatureTypeFromStep v | .setBasicLandTypeFromStep v => f.expr.onVar v acc
  | .shareKeywordsFrom src _ => f.expr.foldObjectExpr acc src
  | .copyChosenCraftCard => acc
  | .replaceSubtypeText ft tt =>
    let acc := f.expr.foldSubtypeRef acc ft
    if f.sc acc then acc else f.expr.foldSubtypeRef acc tt
  | _ => acc

-- Layer 3: 16-way mutual Ability block

mutual

def foldGrantedAbility {α : Type} (f : AstFold α) (acc : α) (ga : GrantedAbility) : α :=
  match ga with
  | .keyword kw => f.foldKeywordAbility acc kw
  | .activated ab => foldActivatedAbility f acc ab
  | .triggered ab => foldTriggeredAbility f acc ab
  | .static sa => foldStaticAbility f acc sa
termination_by sizeOf ga

def foldCustomTokenSpec {α : Type} (f : AstFold α) (acc : α) (cs : CustomTokenSpec) : α :=
  match cs with
  | ⟨_, _, _, _, _, power?, toughness?, _, keywords, abilities⟩ =>
    let acc := f.foldOption f.expr.foldValueExpr acc power?
    let acc := f.foldOption f.expr.foldValueExpr acc toughness?
    let acc := f.foldArray f.foldKeywordAbility acc keywords
    f.foldArrayAttach abilities acc (fun a ga _ => foldGrantedAbility f a ga)
termination_by sizeOf cs

def foldCopyModification {α : Type} (f : AstFold α) (acc : α) (cm : CopyModification) : α :=
  match cm with
  | .addAbilities abs => f.foldArrayAttach abs acc (fun a ga _ => foldGrantedAbility f a ga)
  | other => f.foldCopyModificationLeaf acc other
termination_by sizeOf cm

def foldTokenSpec {α : Type} (f : AstFold α) (acc : α) (ts : TokenSpec) : α :=
  match ts with
  | .predefined _ mods => f.foldArrayAttach mods acc (fun a m _ => foldCopyModification f a m)
  | .namedCard _ => acc
  | .custom cs => foldCustomTokenSpec f acc cs
  | .copyOf ref mods =>
    let acc := f.expr.foldObjectExpr acc ref
    if f.sc acc then acc else f.foldArrayAttach mods acc (fun a m _ => foldCopyModification f a m)
termination_by sizeOf ts

def foldStaticReplacementSpec {α : Type} (f : AstFold α) (acc : α)
    (sr : StaticReplacementSpec) : α :=
  match sr with
  | .asEntersMayCopy flt dur mods _ ecIf _ _ _ =>
    let acc := f.expr.foldObjectFilter acc flt
    let acc := if f.sc acc then acc else f.expr.foldDurationExpr acc dur
    let acc := if f.sc acc then acc else f.foldArrayAttach mods acc (fun a m _ => foldCopyModification f a m)
    if f.sc acc then acc else f.foldArray (fun a (p, _, v) =>
      let a := f.expr.foldObjectPred a p
      if f.sc a then a else f.expr.foldValueExpr a v) acc ecIf
  | .asTransformsCreateEmblem emb => foldEmblemSpec f acc emb
  | .exileInsteadOfDying sc tok? _ _ _ =>
    let acc := f.expr.foldObjectFilter acc sc
    match tok? with
    | none => acc
    | some tok => if f.sc acc then acc else foldTokenSpec f acc tok
  | .preventDamageCreateTokens w _ tok srcObj? _ =>
    let acc := f.expr.foldPlayerFilter acc w
    let acc := f.foldOption f.expr.foldObjectExpr acc srcObj?
    if f.sc acc then acc else foldTokenSpec f acc tok
  | .preventDamageToPermanentReflexive subj _ srcPred? eff =>
    let acc := f.foldStaticSubject acc subj
    let acc := f.foldOption f.expr.foldObjectPred acc srcPred?
    if f.sc acc then acc else foldEffect f acc eff
  | .preventDamageToPlayerReflexive w amt? _ srcPred? _ eff =>
    let acc := f.expr.foldPlayerFilter acc w
    let acc := f.foldOption f.expr.foldValueExpr acc amt?
    let acc := f.foldOption f.expr.foldObjectPred acc srcPred?
    if f.sc acc then acc else foldEffect f acc eff
  | .extraTokenWith w tp tok _ _ | .replaceTokens w tp tok _ _ =>
    let acc := f.expr.foldPlayerFilter acc w
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc tp
    if f.sc acc then acc else foldTokenSpec f acc tok
  | .replaceTokensWithSet w tp toks =>
    let acc := f.expr.foldPlayerFilter acc w
    let acc := if f.sc acc then acc else f.expr.foldObjectPred acc tp
    if f.sc acc then acc else f.foldArrayAttach toks acc (fun a t _ => foldTokenSpec f a t)
  | .replaceDraw w _ repl =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else foldInstruction f acc repl
  | .replaceLoseGame w repl =>
    let acc := f.expr.foldPlayerFilter acc w
    if f.sc acc then acc else foldInstruction f acc repl
  | .asEntersChooseModular kws trigs _ =>
    let acc := f.foldArray f.foldKeywordAbility acc kws
    if f.sc acc then acc else f.foldArrayAttach trigs acc (fun a eff _ => foldEffect f a eff)
  | .all specs => f.foldArrayAttach specs acc (fun a s _ => foldStaticReplacementSpec f a s)
  | other => f.foldStaticReplacementSpecLeaf acc other
termination_by sizeOf sr

def foldEmblemSpec {α : Type} (f : AstFold α) (acc : α) (e : EmblemSpec) : α :=
  match e with
  | ⟨staticAbilities, triggeredAbilities, activatedAbilities⟩ =>
    let acc := f.foldArrayAttach staticAbilities acc (fun a sa _ => foldStaticAbility f a sa)
    let acc := f.foldArrayAttach triggeredAbilities acc (fun a ta _ => foldTriggeredAbility f a ta)
    f.foldArrayAttach activatedAbilities acc (fun a aa _ => foldActivatedAbility f a aa)
termination_by sizeOf e

def foldCreateOp {α : Type} (f : AstFold α) (acc : α) (op : CreateOp) : α :=
  match op with
  | .tokens who cnt spec mods =>
    let acc := f.expr.foldPlayerExpr acc who
    let acc := if f.sc acc then acc else f.expr.foldValueExpr acc cnt
    let acc := if f.sc acc then acc else foldTokenSpec f acc spec
    if f.sc acc then acc else f.foldEnterMods acc mods
  | .emblem who emb =>
    let acc := f.expr.foldPlayerExpr acc who
    if f.sc acc then acc else foldEmblemSpec f acc emb
  | .conjure who cnt _ dest mods _ _ =>
    let acc := f.expr.foldPlayerExpr acc who
    let acc := if f.sc acc then acc else f.expr.foldValueExpr acc cnt
    let acc := if f.sc acc then acc else f.foldDestZoneSpec acc dest
    if f.sc acc then acc else f.foldEnterMods acc mods
  | .populate who => f.expr.foldPlayerExpr acc who
  | .repeatPayLifeTokens spec => foldTokenSpec f acc spec
  | .temptingOfferTokens cnt spec mods _ =>
    let acc := f.expr.foldValueExpr acc cnt
    let acc := if f.sc acc then acc else foldTokenSpec f acc spec
    if f.sc acc then acc else f.foldEnterMods acc mods
  | .multiTokens who counts specs mods =>
    let acc := f.expr.foldPlayerExpr acc who
    let acc := if f.sc acc then acc else f.foldArray f.expr.foldValueExpr acc counts
    let acc := if f.sc acc then acc else f.foldArrayAttach specs acc (fun a s _ => foldTokenSpec f a s)
    if f.sc acc then acc else f.foldEnterMods acc mods
  | .benthicAnomalyCopy => acc
  | .eachPlayerChoosesToken tokA tokB =>
    let acc := foldTokenSpec f acc tokA
    if f.sc acc then acc else foldTokenSpec f acc tokB
termination_by sizeOf op

def foldDelayedTriggerSpec {α : Type} (f : AstFold α) (acc : α)
    (d : DelayedTriggerSpec) : α :=
  if f.skipDelayed d then acc
  else
    match d with
    | ⟨pattern, _, duration, _, interveningIf?, _, effect⟩ =>
      let acc := f.foldTriggerPattern acc pattern
      let acc := if f.sc acc then acc else f.expr.foldDurationExpr acc duration
      let acc := f.foldOption f.expr.foldCondition acc interveningIf?
      if f.sc acc then acc else foldEffect f acc effect
termination_by sizeOf d

def foldModalSpec {α : Type} (f : AstFold α) (acc : α) (m : ModalSpec) : α :=
  match m with
  | ⟨minModes, maxModes, altCountIf?, _, _, _, _, chooser?, _, randomUnless?, _, modeCosts, _, _, _, _, alwaysEffect?, modes⟩ =>
    let acc := f.expr.foldValueExpr acc minModes
    let acc := if f.sc acc then acc else f.expr.foldValueExpr acc maxModes
    let acc := f.foldOption (fun a (c, lo, hi) =>
      let a := f.expr.foldCondition a c
      let a := if f.sc a then a else f.expr.foldValueExpr a lo
      if f.sc a then a else f.expr.foldValueExpr a hi) acc altCountIf?
    let acc := f.foldOption f.expr.foldPlayerExpr acc chooser?
    let acc := f.foldOption f.expr.foldCondition acc randomUnless?
    let acc := f.foldArray f.foldCostSpec acc modeCosts
    let acc :=
      match alwaysEffect? with
      | none => acc
      | some ae => if f.sc acc then acc else foldInstruction f acc ae
    f.foldArrayAttach modes acc (fun a eff _ => foldEffect f a eff)
termination_by sizeOf m

def foldInstallEffectOp {α : Type} (f : AstFold α) (acc : α) (op : InstallEffectOp) : α :=
  match op with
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
termination_by sizeOf op

def foldInstruction {α : Type} (f : AstFold α) (acc : α) (instr : Instruction) : α :=
  let acc := f.onInstruction instr acc
  if f.sc acc || f.skipInstructionChildren instr then acc
  else
    match instr with
    | .create op => foldCreateOp f acc op
    | .installEffect op => foldInstallEffectOp f acc op
    | .queueReflexiveTrigger ab => foldTriggeredAbility f acc ab
    | .seq steps => f.foldArrayAttach steps acc (fun a s _ => foldInstruction f a s)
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
    | .repeatWhile cond v step _ =>
      let acc := foldInstruction f acc step
      if f.sc acc || f.skipBoundBody v then acc else f.expr.foldCondition acc cond
    | .councilsDilemma _ _ v onA onB _ voters _ _ =>
      let acc := f.expr.foldPlayerFilter acc voters
      if f.sc acc || f.skipBoundBody v then acc
      else
        let acc := foldInstruction f acc onA
        if f.sc acc then acc else foldInstruction f acc onB
    | .willOfTheCouncilChoice _ _ onA onB =>
      let acc := foldInstruction f acc onA
      if f.sc acc then acc else foldInstruction f acc onB
    | other => f.foldInstructionLeaf acc other
termination_by sizeOf instr

def foldEffect {α : Type} (f : AstFold α) (acc : α) (eff : Effect) : α :=
  if f.skipEffect eff then acc
  else
    match eff with
    | ⟨targets, body⟩ =>
      let acc := f.foldTargetSpec acc targets
      if f.sc acc then acc else foldInstruction f acc body
termination_by sizeOf eff

def foldActivatedAbility {α : Type} (f : AstFold α) (acc : α)
    (ab : ActivatedAbility) : α :=
  if f.skipActivated ab then acc
  else
    match ab with
    | ⟨cost, effect, _, _, _, _, condition?, costReductions, tag?, _, _, _, _, _, _, _, _⟩ =>
      let acc := f.foldCostSpec acc cost
      let acc := if f.sc acc then acc else foldEffect f acc effect
      let acc := f.foldOption f.expr.foldCondition acc condition?
      let acc := f.foldArray f.foldActivationCostReduction acc costReductions
      f.foldOption f.foldActivationMechanicTag acc tag?
termination_by sizeOf ab

def foldTriggeredAbility {α : Type} (f : AstFold α) (acc : α)
    (ab : TriggeredAbility) : α :=
  if f.skipTriggered ab then acc
  else
    match ab with
    | ⟨_, pattern, _, interveningIf?, _, _, effect, _⟩ =>
      let acc := f.foldTriggerPattern acc pattern
      let acc := f.foldOption f.expr.foldCondition acc interveningIf?
      if f.sc acc then acc else foldEffect f acc effect
termination_by sizeOf ab

def foldContinuousModification {α : Type} (f : AstFold α) (acc : α)
    (cm : ContinuousModification) : α :=
  match cm with
  | .grantActivated abs => f.foldArrayAttach abs acc (fun a ab _ => foldActivatedAbility f a ab)
  | .grantTriggered abs => f.foldArrayAttach abs acc (fun a ab _ => foldTriggeredAbility f a ab)
  | .grantStatic sas => f.foldArrayAttach sas acc (fun a sa _ => foldStaticAbility f a sa)
  | .becomeCopyOf src mods =>
    let acc := f.expr.foldObjectExpr acc src
    if f.sc acc then acc else f.foldArrayAttach mods acc (fun a m _ => foldCopyModification f a m)
  | .all ms => f.foldArrayAttach ms acc (fun a m _ => foldContinuousModification f a m)
  | other => f.foldContinuousModificationLeaf acc other
termination_by sizeOf cm

def foldPlaytestStaticSpec {α : Type} (f : AstFold α) (acc : α) (ps : PlaytestStaticSpec) : α :=
  match ps with
  | .secretMission objs rew =>
    let acc := f.foldArray f.expr.foldCondition acc objs
    if f.sc acc then acc else foldEffect f acc rew
  | .questChecklist objs rew =>
    let acc := f.foldArray f.foldTriggerPattern acc objs
    if f.sc acc then acc else foldEffect f acc rew
  | .legacyOptions _ abilities =>
    f.foldArrayAttach abilities acc (fun a ga _ => foldGrantedAbility f a ga)
  | .grantAdventureInHand pred _ _ _ eff =>
    let acc := f.expr.foldObjectPred acc pred
    if f.sc acc then acc else foldEffect f acc eff
termination_by sizeOf ps

def foldStaticAbility {α : Type} (f : AstFold α) (acc : α) (sa : StaticAbility) : α :=
  match sa with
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
  | .playtest ps => foldPlaytestStaticSpec f acc ps
termination_by sizeOf sa

end

def foldSpellAbility {α : Type} (f : AstFold α) (acc : α) (sa : SpellAbility) : α :=
  let acc := f.foldEffect acc sa.effect
  if f.sc acc then acc else f.foldArray f.foldAdditionalCostSpec acc sa.additionalCosts

end AstFold

end Mtg.Engine
