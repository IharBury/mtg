import Mtg.Engine.Card.Ability

/-!
# Total Card-AST Transform (`AstTransform`)

Exhaustive structural rewriter over all Layer-2 (`ManaSpec`, `Cost`, `Keywords`,
`Targeting`, `TriggerPattern`) and Layer-3 (`Ability` — including all 16 mutual
types and `SpellAbility`) card AST nodes, composing directly over `ExprTransform`
in `Mtg/Engine/Card/ExprTraverse.lean`.

Compiles in parallel with `AstFold` (`Mtg/Engine/Card/AstFold.lean`) off the
`CardDef` / `Mtg.Engine.GameCore` critical path.
-/

namespace Mtg.Engine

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
  | .explicitPlusChosenColor ts => .explicitPlusChosenColor ts
  | .anyColor => .anyColor
  | .chosenColorOnSource => .chosenColorOnSource
  | .chosenColorFromStep v => .chosenColorFromStep (tr.expr.onVar v)
  | .lastNotedManaType => .lastNotedManaType
  | .typesProducedByTrigger => .typesProducedByTrigger
  | .commanderColorIdentity who => .commanderColorIdentity (tr.expr.mapPlayerExpr who)
  | .colorsAmong objs => .colorsAmong (tr.expr.mapObjectExpr objs)
  | .typesLandsCouldProduce lands => .typesLandsCouldProduce (tr.expr.mapObjectExpr lands)

def mapManaSpec (tr : AstTransform) : ManaSpec → ManaSpec
  | .sequence items => .sequence (items.map fun (t, v) => (t, tr.expr.mapValueExpr v))
  | .oneOf pal amt => .oneOf (tr.mapManaPoolPalette pal) (tr.expr.mapValueExpr amt)
  | .combination pal amt => .combination (tr.mapManaPoolPalette pal) (tr.expr.mapValueExpr amt)
  | .distinctColors pal amt => .distinctColors (tr.mapManaPoolPalette pal) (tr.expr.mapValueExpr amt)
  | .colorAmong pal incC => .colorAmong (tr.mapManaPoolPalette pal) incC
  | .oneOfEachColor objs => .oneOfEachColor (tr.expr.mapObjectExpr objs)

def mapManaProductionSpec (tr : AstTransform) (m : ManaProductionSpec) : ManaProductionSpec :=
  { m with spec := tr.mapManaSpec m.spec }

-- Layer 2: Cost

def mapCostCountSpec (tr : AstTransform) : CostCountSpec → CostCountSpec
  | .count n => .count (tr.expr.mapValueExpr n)
  | .countDistinctNames n => .countDistinctNames (tr.expr.mapValueExpr n)
  | .anyNumber => .anyNumber
  | .oneOrMore => .oneOrMore
  | .totalPowerAtLeast n => .totalPowerAtLeast (tr.expr.mapValueExpr n)
  | .totalManaValueAtLeast n => .totalManaValueAtLeast (tr.expr.mapValueExpr n)
  | .totalManaValueExact n ne => .totalManaValueExact (tr.expr.mapValueExpr n) ne
  | .totalManaSymbolsAtLeast col? n => .totalManaSymbolsAtLeast col? (tr.expr.mapValueExpr n)
  | .distinctCardTypesAtLeast n => .distinctCardTypesAtLeast n
  | .atLeast n => .atLeast n
  | .countSharingCardType n => .countSharingCardType n
  | .countSharingCreatureType n => .countSharingCreatureType n
  | .oneOfEach preds => .oneOfEach (preds.map tr.expr.mapObjectPred)

def mapSelfOrFilter (tr : AstTransform) : SelfOrFilter → SelfOrFilter
  | .self => .self
  | .grantor => .grantor
  | .filter pred => .filter (tr.expr.mapObjectPred pred)

def mapDiscardCostTarget (tr : AstTransform) : DiscardCostTarget → DiscardCostTarget
  | .self => .self
  | .hand => .hand
  | .entireHand => .entireHand
  | .random => .random
  | .matching pred => .matching (tr.expr.mapObjectPred pred)

def mapCounterCostTarget (tr : AstTransform) : CounterCostTarget → CounterCostTarget
  | .self => .self
  | .filter pred => .filter (tr.expr.mapObjectPred pred)
  | .payer => .payer

def mapCostItemLeaf (tr : AstTransform) : CostItem → CostItem
  | .tapObjects cnt flt => .tapObjects (tr.mapCostCountSpec cnt) (tr.expr.mapObjectPred flt)
  | .untapObjects cnt flt => .untapObjects (tr.mapCostCountSpec cnt) (tr.expr.mapObjectPred flt)
  | .payLife amt => .payLife (tr.expr.mapValueExpr amt)
  | .payGenericValue amt => .payGenericValue (tr.expr.mapValueExpr amt)
  | .manaBoundedX mc maxX => .manaBoundedX mc (tr.expr.mapValueExpr maxX)
  | .sacrifice cnt what => .sacrifice (tr.mapCostCountSpec cnt) (tr.mapSelfOrFilter what)
  | .discard cnt what => .discard (tr.mapCostCountSpec cnt) (tr.mapDiscardCostTarget what)
  | .exile cnt zs what ce =>
    .exile (tr.mapCostCountSpec cnt) (tr.expr.mapZoneSetSpec zs) (tr.mapSelfOrFilter what) ce
  | .removeCounters cnt k? what zones ak =>
    .removeCounters (tr.mapCostCountSpec cnt) k? (tr.mapSelfOrFilter what) (tr.expr.mapZoneSetSpec zones) ak
  | .payPlayerCounters cnt k =>
    .payPlayerCounters (tr.mapCostCountSpec cnt) k
  | .putCounters cnt k tgt =>
    .putCounters (tr.expr.mapValueExpr cnt) k (tr.mapCounterCostTarget tgt)
  | .returnToHand cnt what => .returnToHand (tr.mapCostCountSpec cnt) (tr.mapSelfOrFilter what)
  | .putOnLibrary cnt zs what pos =>
    .putOnLibrary (tr.mapCostCountSpec cnt) (tr.expr.mapZoneSetSpec zs) (tr.mapSelfOrFilter what) pos
  | .putIntoGraveyard cnt zs what =>
    .putIntoGraveyard (tr.mapCostCountSpec cnt) (tr.expr.mapZoneSetSpec zs) (tr.mapSelfOrFilter what)
  | .reveal cnt flt => .reveal (tr.mapCostCountSpec cnt) (tr.expr.mapObjectPred flt)
  | .waterbend amt => .waterbend (tr.expr.mapValueExpr amt)
  | .havePlayerDraw who cnt => .havePlayerDraw (tr.expr.mapPlayerExpr who) (tr.expr.mapValueExpr cnt)
  | .haveSourceDealDamage amt => .haveSourceDealDamage (tr.expr.mapValueExpr amt)
  | .havePlayerGainLife who amt => .havePlayerGainLife (tr.expr.mapPlayerExpr who) (tr.expr.mapValueExpr amt)
  | .unattach cnt flt fromObj =>
    .unattach (tr.mapCostCountSpec cnt) (tr.expr.mapObjectPred flt) (tr.mapSelfOrFilter fromObj)
  | .mill amt => .mill (tr.expr.mapValueExpr amt)
  | .chooseObject cnt opts =>
    .chooseObject (tr.mapCostCountSpec cnt) (opts.map tr.expr.mapObjectFilter)
  | .blight amt => .blight (tr.expr.mapValueExpr amt)
  | other => other

mutual

def mapCostItem (tr : AstTransform) (item : CostItem) : CostItem :=
  match item with
  | .or choices => .or (choices.attach.map fun ⟨c, _⟩ => mapCostSpec tr c)
  | other => tr.mapCostItemLeaf other
termination_by sizeOf item

def mapCostSpec (tr : AstTransform) (cs : CostSpec) : CostSpec :=
  match cs with
  | ⟨items, bindVar?⟩ => ⟨items.attach.map fun ⟨i, _⟩ => mapCostItem tr i, bindVar?⟩
termination_by sizeOf cs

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
  | .eachOfItsColors => .eachOfItsColors
  | .allColors => .allColors
  | .activatedOrTriggeredAbilities => .activatedOrTriggeredAbilities

def mapProtectionQuality (tr : AstTransform) : ProtectionQuality → ProtectionQuality
  | .color c => .color (tr.expr.mapColorRef c)
  | .cardType t => .cardType t
  | .chosenCardType => .chosenCardType
  | .subtype s => .subtype (tr.expr.mapSubtypeRef s)
  | .quality p => .quality (tr.expr.mapObjectPred p)
  | .everything => .everything
  | .allColors => .allColors
  | .colorless => .colorless
  | .notInCommanderIdentity => .notInCommanderIdentity
  | .opponents => .opponents
  | .colorOrColorlessFromStep v => .colorOrColorlessFromStep (tr.expr.onVar v)
  | .cardTypeFromStep v => .cardTypeFromStep (tr.expr.onVar v)
  | .eachColorOf o => .eachColorOf (tr.expr.mapObjectExpr o)
  | .spellsAndPermanentsCastThisTurn => .spellsAndPermanentsCastThisTurn
  | .any => .any

def mapPlaytestParamKeyword (tr : AstTransform) : PlaytestParamKeyword → PlaytestParamKeyword
  | .equipmentSwap c => .equipmentSwap (tr.mapCostSpec c)
  | .shackle c => .shackle (tr.mapCostSpec c)
  | .libraryNinjutsu c => .libraryNinjutsu (tr.mapCostSpec c)
  | .multicleave c => .multicleave (tr.mapCostSpec c)
  | .spliceInstantOrSorcery c => .spliceInstantOrSorcery (tr.mapCostSpec c)
  | .assistKicker c => .assistKicker (tr.mapCostSpec c)
  | .flashforward c => .flashforward (tr.mapCostSpec c)
  | .host c => .host (tr.mapCostSpec c)
  | .teach c => .teach (tr.mapCostSpec c)
  | .spaceship n => .spaceship n
  | .negamorph c => .negamorph (tr.mapCostSpec c)
  | .landCasualty n => .landCasualty n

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
  | .kicker c xnz => .kicker (tr.mapCostSpec c) xnz
  | .gift k => .gift k
  | .flashback c => .flashback (tr.mapCostSpec c)
  | .morph c => .morph (tr.mapCostSpec c)
  | .megamorph c => .megamorph (tr.mapCostSpec c)
  | .disguise c => .disguise (tr.mapCostSpec c)
  | .impending n c => .impending n (tr.mapCostSpec c)
  | .sneak c => .sneak (tr.mapCostSpec c)
  | .crew n oet => .crew n oet
  | .teamwork n => .teamwork n
  | .beamMeUp c => .beamMeUp (tr.mapCostSpec c)
  | .squad c => .squad (tr.mapCostSpec c)
  | .multikicker c => .multikicker (tr.mapCostSpec c)
  | .suspend n c => .suspend n (tr.mapCostSpec c)
  | .replicate c => .replicate (tr.mapCostSpec c)
  | .livingWeapon => .livingWeapon
  | .assist => .assist
  | .demonstrate => .demonstrate
  | .startYourEngines => .startYourEngines
  | .evoke c => .evoke (tr.mapCostSpec c)
  | .escape c => .escape (tr.mapCostSpec c)
  | .champion pred => .champion (tr.expr.mapObjectPred pred)
  | .overload c => .overload (tr.mapCostSpec c)
  | .webSlinging c => .webSlinging (tr.mapCostSpec c)
  | .mayhem c => .mayhem (tr.mapCostSpec c)
  | .unearth c => .unearth (tr.mapCostSpec c)
  | .miracle c => .miracle (tr.mapCostSpec c)
  | .escalate c => .escalate (tr.mapCostSpec c)
  | .entwine c => .entwine (tr.mapCostSpec c)
  | .buyback c => .buyback (tr.mapCostSpec c)
  | .echo c => .echo (tr.mapCostSpec c)
  | .encore c => .encore (tr.mapCostSpec c)
  | .bestow c => .bestow (tr.mapCostSpec c)
  | .partnerLabel lbl => .partnerLabel lbl
  | .partnerWith name => .partnerWith name
  | .foretell c => .foretell (tr.mapCostSpec c)
  | .companion req => .companion req
  | .cumulativeUpkeep c => .cumulativeUpkeep (tr.mapCostSpec c)
  | .outlast c => .outlast (tr.mapCostSpec c)
  | .warp c => .warp (tr.mapCostSpec c)
  | .ninjutsu c => .ninjutsu (tr.mapCostSpec c)
  | .commanderNinjutsu c => .commanderNinjutsu (tr.mapCostSpec c)
  | .blitz c => .blitz (tr.mapCostSpec c)
  | .dash c => .dash (tr.mapCostSpec c)
  | .spectacle c => .spectacle (tr.mapCostSpec c)
  | .freerunning c => .freerunning (tr.mapCostSpec c)
  | .surge c => .surge (tr.mapCostSpec c)
  | .prowl c => .prowl (tr.mapCostSpec c)
  | .reinforce n c => .reinforce n (tr.mapCostSpec c)
  | .transfigure c => .transfigure (tr.mapCostSpec c)
  | .transmute c => .transmute (tr.mapCostSpec c)
  | .harmonize c => .harmonize (tr.mapCostSpec c)
  | .eternalize c => .eternalize (tr.mapCostSpec c)
  | .embalm c => .embalm (tr.mapCostSpec c)
  | .madness c => .madness (tr.mapCostSpec c)
  | .emerge c q? => .emerge (tr.mapCostSpec c) (q?.map tr.expr.mapObjectPred)
  | .offering q => .offering (tr.expr.mapObjectPred q)
  | .disturb c => .disturb (tr.mapCostSpec c)
  | .moreThanMeetsTheEye c => .moreThanMeetsTheEye (tr.mapCostSpec c)
  | .splice sub c => .splice sub (tr.mapCostSpec c)
  | .levelUp c => .levelUp (tr.mapCostSpec c)
  | .scavenge c => .scavenge (tr.mapCostSpec c)
  | .offspring c => .offspring (tr.mapCostSpec c)
  | .reconfigure c => .reconfigure (tr.mapCostSpec c)
  | .prototype mc p t => .prototype mc p t
  | .plot c => .plot (tr.mapCostSpec c)
  | .cleave c => .cleave (tr.mapCostSpec c)
  | .recover c => .recover (tr.mapCostSpec c)
  | .fortify c => .fortify (tr.mapCostSpec c)
  | .auraSwap c => .auraSwap (tr.mapCostSpec c)
  | .mutate c => .mutate (tr.mapCostSpec c)
  | .craft mat cnt c go =>
    .craft (tr.expr.mapObjectPred mat) (tr.mapCostCountSpec cnt) (tr.mapCostSpec c) go
  | .playtest kw => .playtest (tr.mapPlaytestParamKeyword kw)
  | .counted k n => .counted k n
  | .firebendingX amt => .firebendingX (tr.expr.mapValueExpr amt)
  | .mobilizeX amt => .mobilizeX (tr.expr.mapValueExpr amt)
  | .annihilatorX amt => .annihilatorX (tr.expr.mapValueExpr amt)

-- Layer 2: Targeting

def mapGroupTargetConstraint (tr : AstTransform) : GroupTargetConstraint → GroupTargetConstraint
  | .totalManaValueAtMost cap => .totalManaValueAtMost (tr.expr.mapValueExpr cap)
  | .totalPowerAtMost cap => .totalPowerAtMost (tr.expr.mapValueExpr cap)
  | .shareCharacteristic ch => .shareCharacteristic ch
  | .distinctControllers => .distinctControllers
  | .distinctNames => .distinctNames
  | .distinctCardTypes => .distinctCardTypes
  | .sameOwner => .sameOwner
  | .sameController => .sameController
  | .distinctPowers => .distinctPowers
  | .distinctManaValues => .distinctManaValues
  | .atLeastOneCombined => .atLeastOneCombined
  | .minCardTypes n => .minCardTypes n
  | .sameToughness => .sameToughness

def mapRecipientPred (tr : AstTransform) : RecipientPred → RecipientPred
  | .any => .any
  | .otherThan ref => .otherThan (tr.expr.mapObjectRef ref)
  | .filtered op pf => .filtered (tr.expr.mapObjectPred op) (tr.expr.mapPlayerFilter pf)

def mapTargetDomain (tr : AstTransform) (td : TargetDomain) : TargetDomain :=
  match td with
  | .object zs pred => .object (tr.expr.mapZoneSetSpec zs) (tr.expr.mapObjectPred pred)
  | .player pf => .player (tr.expr.mapPlayerFilter pf)
  | .anyTarget rp => .anyTarget (tr.mapRecipientPred rp)
  | .stackAbility ctrl src kind singleOnly tgts? =>
    .stackAbility (tr.expr.mapPlayerFilter ctrl) (tr.expr.mapObjectPred src) kind singleOnly
      (tgts?.map tr.expr.mapObjectOrPlayerExpr)
  | .anyOf ds => .anyOf (ds.attach.map fun ⟨d, _⟩ => mapTargetDomain tr d)
  | .gameZone => .gameZone
  | .emblemOrTracker => .emblemOrTracker
termination_by sizeOf td

def mapTargetSlot (tr : AstTransform) (sl : TargetSlot) : TargetSlot :=
  { sl with
    domain := tr.mapTargetDomain sl.domain
    division? := sl.division?.map fun (dk, v) => (dk, tr.expr.mapValueExpr v)
    groupConstraint? := sl.groupConstraint?.map tr.mapGroupTargetConstraint
    forEach? := sl.forEach?.map tr.expr.mapPlayerFilter
    altDomainIf? := sl.altDomainIf?.map fun (c, d) => (tr.expr.mapCondition c, tr.mapTargetDomain d)
    altCountIf? := sl.altCountIf?.map fun (c, cnt) => (tr.expr.mapCondition c, cnt)
    onlyIf? := sl.onlyIf?.map tr.expr.mapCondition
    xBound? := sl.xBound?.map tr.expr.mapValueExpr
    chooser? := sl.chooser?.map tr.expr.mapPlayerFilter }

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
  | .enchantedPlayer => .enchantedPlayer

def mapZoneEndpointSpec (tr : AstTransform) : ZoneEndpointSpec → ZoneEndpointSpec
  | .any => .any
  | .inZones zs => .inZones (tr.expr.mapZoneSetSpec zs)
  | .notIn z => .notIn z

def mapAttackTargetFilter (tr : AstTransform) : AttackTargetFilter → AttackTargetFilter
  | .any => .any
  | .battle => .battle
  | .player pf => .player (tr.expr.mapPlayerFilter pf)
  | .playerOrPlaneswalker pf => .playerOrPlaneswalker (tr.expr.mapPlayerFilter pf)

def mapTargetSubjectFilter (tr : AstTransform) : TargetSubjectFilter → TargetSubjectFilter
  | .object pred => .object (tr.expr.mapObjectPred pred)
  | .playerOrPermanent => .playerOrPermanent

def mapTriggerPatternLeaf (tr : AstTransform) : TriggerPattern → TriggerPattern
  | .zoneChange subj fromZ toZ verb? actor? causedBy? et? =>
    .zoneChange (tr.expr.mapObjectPred subj) (tr.mapZoneEndpointSpec fromZ)
      (tr.mapZoneEndpointSpec toZ) verb? (actor?.map tr.expr.mapPlayerFilter)
      (causedBy?.map tr.expr.mapPlayerFilter) et?
  | .createTokens who tp =>
    .createTokens (tr.expr.mapPlayerFilter who) (tr.expr.mapObjectPred tp)
  | .sacrifice who subj =>
    .sacrifice (tr.expr.mapPlayerFilter who) (tr.expr.mapObjectPred subj)
  | .drawCard who ex nth? => .drawCard (tr.expr.mapPlayerFilter who) ex nth?
  | .discard who cp cyc =>
    .discard (tr.expr.mapPlayerFilter who) (tr.expr.mapObjectPred cp) cyc
  | .becomesTapped subj yt ft ck byP? =>
    .becomesTapped (tr.expr.mapObjectPred subj) yt ft ck (byP?.map tr.expr.mapPlayerFilter)
  | .becomesUntapped subj dyu => .becomesUntapped (tr.expr.mapObjectPred subj) dyu
  | .phasesOut subj => .phasesOut (tr.expr.mapObjectPred subj)
  | .phasesIn subj => .phasesIn (tr.expr.mapObjectPred subj)
  | .becomesUnattached att host =>
    .becomesUnattached (tr.expr.mapObjectPred att) (tr.expr.mapObjectPred host)
  | .becomesAttached att host mvLe =>
    .becomesAttached (tr.expr.mapObjectPred att) (tr.expr.mapObjectPred host) mvLe
  | .becomesPlotted subj =>
    .becomesPlotted (tr.expr.mapObjectPred subj)
  | .controlLost subj fc nc? =>
    .controlLost (tr.expr.mapObjectPred subj) (tr.expr.mapPlayerFilter fc) (nc?.map tr.expr.mapPlayerFilter)
  | .putCounters putter? k? subj inclP =>
    .putCounters (putter?.map tr.expr.mapPlayerFilter) k? (tr.expr.mapObjectPred subj) inclP
  | .getPlayerCounters who k => .getPlayerCounters (tr.expr.mapPlayerFilter who) k
  | .rollDie who m => .rollDie (tr.expr.mapPlayerFilter who) m
  | .lastCounterRemoved k subj => .lastCounterRemoved k (tr.expr.mapObjectPred subj)
  | .championed subj byObj =>
    .championed (tr.expr.mapObjectPred subj) (tr.expr.mapObjectPred byObj)
  | .attacks att tgt al ma mp mis ea ftet otherPred? =>
    .attacks (tr.expr.mapObjectPred att) (tr.mapAttackTargetFilter tgt) al ma mp mis ea ftet
      (otherPred?.map tr.expr.mapObjectPred)
  | .attacksWithGreaterPower s => .attacksWithGreaterPower (tr.expr.mapObjectPred s)
  | .attackersUnblocked att tgt =>
    .attackersUnblocked (tr.expr.mapObjectPred att) (tr.mapAttackTargetFilter tgt)
  | .blocks b => .blocks (tr.expr.mapObjectPred b)
  | .blocksCreature b a => .blocksCreature (tr.expr.mapObjectPred b) (tr.expr.mapObjectPred a)
  | .becomesBlocked a minB => .becomesBlocked (tr.expr.mapObjectPred a) minB
  | .becomesBlockedBy a b => .becomesBlockedBy (tr.expr.mapObjectPred a) (tr.expr.mapObjectPred b)
  | .saddlesOrCrews a b dym => .saddlesOrCrews (tr.expr.mapObjectPred a) (tr.expr.mapObjectPred b) dym
  | .exploits a b => .exploits (tr.expr.mapObjectPred a) (tr.expr.mapObjectPred b)
  | .exerts s who atk => .exerts (tr.expr.mapObjectPred s) (tr.expr.mapPlayerFilter who) atk
  | .transformsInto s fn? intoPred? =>
    .transformsInto (tr.expr.mapObjectPred s) fn? (intoPred?.map tr.expr.mapObjectPred)
  | .turnedFaceUp s actor? =>
    .turnedFaceUp (tr.expr.mapObjectPred s) (actor?.map tr.expr.mapPlayerFilter)
  | .connives s => .connives (tr.expr.mapObjectPred s)
  | .explores s rev? => .explores (tr.expr.mapObjectPred s) (rev?.map tr.expr.mapObjectPred)
  | .evolves s => .evolves (tr.expr.mapObjectPred s)
  | .trains s => .trains (tr.expr.mapObjectPred s)
  | .mentors m t => .mentors (tr.expr.mapObjectPred m) (tr.expr.mapObjectPred t)
  | .mutates s => .mutates (tr.expr.mapObjectPred s)
  | .damageDealt src rec co nco yt exact? minAmt? eqTough singleTgt? ftet =>
    .damageDealt (tr.expr.mapObjectPred src) (tr.expr.mapRecipientFilter rec) co nco yt exact? minAmt? eqTough
      (singleTgt?.map tr.expr.mapObjectPred) ftet
  | .excessDamageDealt src rec nco =>
    .excessDamageDealt (tr.expr.mapObjectPred src) (tr.expr.mapRecipientFilter rec) nco
  | .exiledWhileActivating subj fromZ ck =>
    .exiledWhileActivating (tr.expr.mapObjectPred subj) (tr.mapZoneEndpointSpec fromZ) ck
  | .gainLife who sp? => .gainLife (tr.expr.mapPlayerFilter who) (sp?.map tr.expr.mapObjectPred)
  | .loseLife who exact? fromCtrl? dtt ftet =>
    .loseLife (tr.expr.mapPlayerFilter who) exact? (fromCtrl?.map tr.expr.mapPlayerFilter) dtt ftet
  | .castSpell caster sp fz ms prep nth tgt? msc? duringTurnOf? hasX nfz ost reqTgt nobc otf =>
    .castSpell (tr.expr.mapPlayerFilter caster) (tr.expr.mapObjectPred sp) fz ms prep nth
      (tgt?.map tr.expr.mapRecipientFilter) msc?
      (duringTurnOf?.map tr.expr.mapPlayerFilter) hasX nfz ost reqTgt nobc otf
  | .copySpell copier sp =>
    .copySpell (tr.expr.mapPlayerFilter copier) (tr.expr.mapObjectPred sp)
  | .playLand who land fz? nfz? =>
    .playLand (tr.expr.mapPlayerFilter who) (tr.expr.mapObjectPred land) fz? nfz?
  | .activateAbility act src k hasX permOnly fz? tgt? ost sp =>
    .activateAbility (tr.expr.mapPlayerFilter act) (tr.expr.mapObjectPred src) k hasX permOnly fz?
      (tgt?.map tr.expr.mapRecipientFilter) ost sp
  | .becomesTarget subj byCtrl sk ft ot =>
    .becomesTarget (tr.mapTargetSubjectFilter subj) (tr.expr.mapPlayerFilter byCtrl) sk ft ot
  | .spellCountered sp byCtrl? =>
    .spellCountered (tr.expr.mapObjectPred sp) (byCtrl?.map tr.expr.mapPlayerFilter)
  | .playerAction who act dyt ftet => .playerAction (tr.expr.mapPlayerFilter who) act dyt ftet
  | .counterRemoved rem? ck? subj =>
    .counterRemoved (rem?.map tr.expr.mapPlayerFilter) ck? (tr.expr.mapObjectPred subj)
  | .damagePrevented rec => .damagePrevented (tr.expr.mapRecipientFilter rec)
  | .bend who kinds => .bend (tr.expr.mapPlayerFilter who) kinds
  | .stepBegins st who fo fog => .stepBegins st (tr.mapTurnOwnerSpec who) fo fog
  | .stackObjectResolves p => .stackObjectResolves (tr.expr.mapObjectPred p)
  | .abilityTriggers s ca => .abilityTriggers (tr.expr.mapObjectPred s) ca
  | .stateCondition c => .stateCondition (tr.expr.mapCondition c)
  | .becomesDesignation subj tag ftet => .becomesDesignation (tr.expr.mapObjectPred subj) tag ftet
  | .attacksInBand ctrl n => .attacksInBand (tr.expr.mapPlayerFilter ctrl) n
  | .paysTax p s => .paysTax (tr.expr.mapPlayerFilter p) (tr.expr.mapPlayerFilter s)
  | .playLandOrCastSpell w p =>
    .playLandOrCastSpell (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p)
  | .gainCardAdvantage w => .gainCardAdvantage (tr.expr.mapPlayerFilter w)
  | .enchantedZoneCardMove => .enchantedZoneCardMove
  | .unlockThisDoor => .unlockThisDoor
  | .fullyUnlockRoom who => .fullyUnlockRoom (tr.expr.mapPlayerFilter who)
  | .setSchemeInMotion ts noo => .setSchemeInMotion ts noo
  | .hauntedCreatureDies => .hauntedCreatureDies
  | .entersViaEscapeReplacement => .entersViaEscapeReplacement
  | .planeswalkToThis => .planeswalkToThis
  | .planeswalkAwayFromThis => .planeswalkAwayFromThis
  | .planeswalk => .planeswalk
  | .chaosEnsues => .chaosEnsues
  | .encounterThis => .encounterThis
  | .rollPlanarDie who bo => .rollPlanarDie (tr.expr.mapPlayerFilter who) bo
  | other => other

def mapTriggerPattern (tr : AstTransform) : TriggerPattern → TriggerPattern
  | .whenCond inner c => .whenCond (mapTriggerPattern tr inner) (tr.expr.mapCondition c)
  | .or a b => .or (mapTriggerPattern tr a) (mapTriggerPattern tr b)
  | other => tr.mapTriggerPatternLeaf other

-- Layer 3: Ability supporting types

def mapActivationMechanicTag (tr : AstTransform) : ActivationMechanicTag → ActivationMechanicTag
  | .equip pred? => .equip (pred?.map tr.expr.mapObjectPred)
  | .fortify => .fortify
  | .auraSwap => .auraSwap
  | .cycling sub? => .cycling sub?
  | .boast => .boast
  | .powerUp => .powerUp
  | .exhaust => .exhaust
  | .crew n => .crew n
  | .saddle n => .saddle n
  | .station => .station
  | .loyalty => .loyalty
  | .outlast => .outlast
  | .ninjutsu => .ninjutsu
  | .commanderNinjutsu => .commanderNinjutsu
  | .reinforce n => .reinforce n
  | .transfigure => .transfigure
  | .transmute => .transmute
  | .scavenge => .scavenge
  | .levelUp => .levelUp
  | .shackle => .shackle
  | .host => .host
  | .equipmentSwap => .equipmentSwap
  | .libraryNinjutsu => .libraryNinjutsu
  | .reconfigureAttach => .reconfigureAttach
  | .reconfigureUnattach => .reconfigureUnattach
  | .forecast => .forecast
  | .craft => .craft

def mapActivationCostReduction (tr : AstTransform)
    (r : ActivationCostReduction) : ActivationCostReduction :=
  { r with
    amount := tr.expr.mapValueExpr r.amount
    condition? := r.condition?.map tr.expr.mapCondition }

def mapCdaSpec (tr : AstTransform) : CdaSpec → CdaSpec
  | .setPT p? t? => .setPT (p?.map tr.expr.mapValueExpr) (t?.map tr.expr.mapValueExpr)
  | .setTypes m => .setTypes m
  | .allCreatureTypes => .allCreatureTypes
  | .allNonbasicLandTypes => .allNonbasicLandTypes
  | .setColors cs => .setColors cs
  | .allCardNames => .allCardNames

def mapStaticSubject (tr : AstTransform) : StaticSubject → StaticSubject
  | .self => .self
  | .matching flt => .matching (tr.expr.mapObjectFilter flt)

def mapStaticPlayerRule (tr : AstTransform) : StaticPlayerRule → StaticPlayerRule
  | .maxHandSize w lim => .maxHandSize (tr.expr.mapPlayerFilter w) lim
  | .maxHandSizeExpr w lim => .maxHandSizeExpr (tr.expr.mapPlayerFilter w) (tr.expr.mapValueExpr lim)
  | .maxHandSizeDelta w d => .maxHandSizeDelta (tr.expr.mapPlayerFilter w) d
  | .additionalLands w n => .additionalLands (tr.expr.mapPlayerFilter w) n
  | .cantGainLife w => .cantGainLife (tr.expr.mapPlayerFilter w)
  | .cantLoseLife w => .cantLoseLife (tr.expr.mapPlayerFilter w)
  | .cantDrawCards w => .cantDrawCards (tr.expr.mapPlayerFilter w)
  | .cantGetCounters w k? => .cantGetCounters (tr.expr.mapPlayerFilter w) k?
  | .cantLoseGame w => .cantLoseGame (tr.expr.mapPlayerFilter w)
  | .dontLoseForZeroLife w => .dontLoseForZeroLife (tr.expr.mapPlayerFilter w)
  | .cantWinGame w => .cantWinGame (tr.expr.mapPlayerFilter w)
  | .hexproof w q? => .hexproof (tr.expr.mapPlayerFilter w) (q?.map tr.mapQualityFilter)
  | .protectionFrom w q => .protectionFrom (tr.expr.mapPlayerFilter w) (tr.mapProtectionQuality q)
  | .cantCastSpells w p ooz fz => .cantCastSpells (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p) ooz fz
  | .cantSacrifice w p oppOnly => .cantSacrifice (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p) oppOnly
  | .cantAttack w => .cantAttack (tr.expr.mapPlayerFilter w)
  | .activateAsThoughHaste w sc =>
    .activateAsThoughHaste (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectFilter sc)
  | .extraAbilityActivation tag sc n smpt =>
    .extraAbilityActivation (tr.mapActivationMechanicTag tag) (tr.expr.mapObjectFilter sc) n smpt
  | .lifeTotalCantChange w => .lifeTotalCantChange (tr.expr.mapPlayerFilter w)
  | .forbidAbilityActivation w tag =>
    .forbidAbilityActivation (tr.expr.mapPlayerFilter w) (tr.mapActivationMechanicTag tag)
  | .gainDesignation w d => .gainDesignation (tr.expr.mapPlayerFilter w) d
  | .controlPlayer w co et => .controlPlayer (tr.expr.mapPlayerFilter w) co et
  | .cantActivateAbilities w => .cantActivateAbilities (tr.expr.mapPlayerFilter w)
  | .playWithHandRevealed w => .playWithHandRevealed (tr.expr.mapPlayerFilter w)
  | .maxSpellsPerTurn w lim p =>
    .maxSpellsPerTurn (tr.expr.mapPlayerFilter w) lim (tr.expr.mapObjectPred p)
  | .skipStep w st => .skipStep (tr.expr.mapPlayerFilter w) st
  | .cantPlayLands w => .cantPlayLands (tr.expr.mapPlayerFilter w)
  | .cantPlayFromZone w z p => .cantPlayFromZone (tr.expr.mapPlayerFilter w) z (tr.expr.mapObjectPred p)
  | .gainLifeFromRadiation w => .gainLifeFromRadiation (tr.expr.mapPlayerFilter w)
  | .spendManaAsAnyColor w c? thisOnly sp? anyT abSrc? =>
    .spendManaAsAnyColor (tr.expr.mapPlayerFilter w) c? thisOnly (sp?.map tr.expr.mapObjectPred) anyT
      (abSrc?.map tr.expr.mapObjectPred)
  | .controlWhileSearching w => .controlWhileSearching (tr.expr.mapPlayerFilter w)
  | .payLifeForColorlessAsManaAbility w => .payLifeForColorlessAsManaAbility (tr.expr.mapPlayerFilter w)
  | .damageReducesLifeToAtLeastOne w => .damageReducesLifeToAtLeastOne (tr.expr.mapPlayerFilter w)
  | .damageDealtAsInfect w => .damageDealtAsInfect (tr.expr.mapPlayerFilter w)
  | .dontLoseUnspentMana w c? => .dontLoseUnspentMana (tr.expr.mapPlayerFilter w) c?
  | .mayPayLifeForColoredMana w col amt =>
    .mayPayLifeForColoredMana (tr.expr.mapPlayerFilter w) col amt
  | .castSpellsOnlyAsSorcery w => .castSpellsOnlyAsSorcery (tr.expr.mapPlayerFilter w)
  | .mayActivateExhaustAsUnused w => .mayActivateExhaustAsUnused (tr.expr.mapPlayerFilter w)
  | .maxDrawsPerTurn w lim => .maxDrawsPerTurn (tr.expr.mapPlayerFilter w) lim
  | .maxLifeTotal w lim => .maxLifeTotal (tr.expr.mapPlayerFilter w) lim
  | .ignoreSorceryActivationTiming w => .ignoreSorceryActivationTiming (tr.expr.mapPlayerFilter w)
  | .loseAtEndOfTurn w => .loseAtEndOfTurn (tr.expr.mapPlayerFilter w)
  | .drawFromBottom w => .drawFromBottom (tr.expr.mapPlayerFilter w)
  | .extraVote w ex opt => .extraVote (tr.expr.mapPlayerFilter w) ex opt
  | .cantSacrificeOrExileFromOwnTriggers w p =>
    .cantSacrificeOrExileFromOwnTriggers (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p)

def mapRulebreakerSpec (tr : AstTransform) : RulebreakerSpec → RulebreakerSpec
  | .anyColorIdentity pred anyBasic => .anyColorIdentity (tr.expr.mapObjectPred pred) anyBasic
  | .extraColorFor pred anyBasic => .extraColorFor (tr.expr.mapObjectPred pred) anyBasic
  | .noMaxDeckSize => .noMaxDeckSize
  | .chooseCommanderColor => .chooseCommanderColor

def mapStaticPlayRule (tr : AstTransform) : StaticPlayRule → StaticPlayRule
  | .lookAtTopOfLibrary w rev => .lookAtTopOfLibrary (tr.expr.mapPlayerFilter w) rev
  | .mayPlayFrom w z p la le anyC free once z2? ec? bmu crs zo? exc? ac? tco gd? asSn ecCr ett ppt asf dyt anyT payL asW asBl entTap gHaste oll olos asBe addSub? notOwn exLtb refFood =>
    .mayPlayFrom (tr.expr.mapPlayerFilter w) z (tr.expr.mapObjectPred p)
      la le anyC free once z2? ec? bmu crs (zo?.map tr.expr.mapPlayerFilter) (exc?.map tr.mapCostSpec)
      (ac?.map tr.mapCostSpec) tco gd? asSn ecCr ett ppt asf dyt anyT payL asW asBl entTap gHaste oll olos asBe addSub? notOwn exLtb refFood
  | .castAsThoughFlash w p ts nth no ec? sacClean =>
    .castAsThoughFlash (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p) ts nth no (ec?.map tr.mapCostSpec) sacClean
  | .spellCantBeCountered p? incAb => .spellCantBeCountered (p?.map tr.expr.mapObjectPred) incAb
  | .spellCantBeCopied p? => .spellCantBeCopied (p?.map tr.expr.mapObjectPred)
  | .nextSpellCantBeCountered w p =>
    .nextSpellCantBeCountered (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p)
  | .grantKeywordToSpells w p kw nextOnly nth? yourTurn msp? gayc fz? nfz? cemc cnt =>
    .grantKeywordToSpells (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p)
      (tr.mapKeywordAbility kw) nextOnly nth? yourTurn msp? gayc fz? nfz? cemc cnt
  | .grantForetell w p red =>
    .grantForetell (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p) red
  | .grantEscape w p cs =>
    .grantEscape (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p) (tr.mapCostSpec cs)
  | .grantFlashback w p cs? =>
    .grantFlashback (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p) (cs?.map tr.mapCostSpec)
  | .grantMayhem w p cs? =>
    .grantMayhem (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p) (cs?.map tr.mapCostSpec)
  | .grantMadness w p cs? =>
    .grantMadness (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p) (cs?.map tr.mapCostSpec)
  | .grantEmerge w p q? cs? =>
    .grantEmerge (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p)
      (q?.map tr.expr.mapObjectPred) (cs?.map tr.mapCostSpec)
  | .grantMiracle w p cs red? =>
    .grantMiracle (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p) (tr.mapCostSpec cs) red?
  | .grantSneak w p cs =>
    .grantSneak (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p) (tr.mapCostSpec cs)
  | .grantWarp w p cs =>
    .grantWarp (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p) (tr.mapCostSpec cs)
  | .grantPlotTopOfLibrary w => .grantPlotTopOfLibrary (tr.expr.mapPlayerFilter w)
  | .mayPlotFrom w z p => .mayPlotFrom (tr.expr.mapPlayerFilter w) z (tr.expr.mapObjectPred p)
  | .castRestriction c => .castRestriction (tr.expr.mapCondition c)
  | .mayBeginOnBattlefield ns ctr ex => .mayBeginOnBattlefield ns ctr ex
  | .canBeCommander => .canBeCommander
  | .rulebreaker spec => .rulebreaker (tr.mapRulebreakerSpec spec)
  | .activateLoyaltyAsInstant w p =>
    .activateLoyaltyAsInstant (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p)
  | .maxXValue lim => .maxXValue (tr.expr.mapValueExpr lim)
  | .cardsNotOnBattlefieldHaveFlash w p =>
    .cardsNotOnBattlefieldHaveFlash (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p)
  | .cascadeMayPutLandTapped w => .cascadeMayPutLandTapped (tr.expr.mapPlayerFilter w)
  | .cantSpendManaToCast => .cantSpendManaToCast
  | .mulliganAction k => .mulliganAction k
  | .mayRevealOpeningHandUpkeepLook l k => .mayRevealOpeningHandUpkeepLook l k
  | .lookAtOpponentsFaceDown w => .lookAtOpponentsFaceDown (tr.expr.mapPlayerFilter w)
  | .activateEquipAsInstant w => .activateEquipAsInstant (tr.expr.mapPlayerFilter w)
  | .castOnlyFromZone z => .castOnlyFromZone z

def mapStaticCombatRule (tr : AstTransform) : StaticCombatRule → StaticCombatRule
  | .cantAttack s => .cantAttack (tr.mapStaticSubject s)
  | .cantAttackAlone s => .cantAttackAlone (tr.mapStaticSubject s)
  | .canOnlyAttackAlone s => .canOnlyAttackAlone (tr.mapStaticSubject s)
  | .cantBlockAlone s => .cantBlockAlone (tr.mapStaticSubject s)
  | .cantAttackUnless s c => .cantAttackUnless (tr.mapStaticSubject s) (tr.expr.mapCondition c)
  | .attackTax ap df cs ipw pc dyn? =>
    .attackTax (tr.expr.mapObjectPred ap) (tr.expr.mapPlayerFilter df) (tr.mapCostSpec cs) ipw pc
      (dyn?.map tr.expr.mapValueExpr)
  | .attackPlaneswalkerTax ap pp cs =>
    .attackPlaneswalkerTax (tr.expr.mapObjectPred ap) (tr.expr.mapObjectPred pp) (tr.mapCostSpec cs)
  | .blockTax bp cs =>
    .blockTax (tr.expr.mapObjectPred bp) (tr.mapCostSpec cs)
  | .cantAttackPlayer ap df pw? incl =>
    .cantAttackPlayer (tr.expr.mapObjectPred ap) (tr.expr.mapPlayerFilter df)
      (pw?.map tr.expr.mapObjectPred) incl
  | .attacksEachCombatIfAble s tgt? unless? otherThan? tgtObj? pOnly =>
    .attacksEachCombatIfAble (tr.mapStaticSubject s)
      (tgt?.map tr.expr.mapPlayerExpr) (unless?.map tr.expr.mapCondition)
      (otherThan?.map tr.expr.mapPlayerExpr) (tgtObj?.map tr.expr.mapObjectExpr) pOnly
  | .goaded s => .goaded (tr.mapStaticSubject s)
  | .mayExertAsItAttacks s once => .mayExertAsItAttacks (tr.mapStaticSubject s) once
  | .attackDespiteDefender s pOnly => .attackDespiteDefender (tr.mapStaticSubject s) pOnly
  | .maxAttackersPerPermanent s n => .maxAttackersPerPermanent (tr.mapStaticSubject s) n
  | .maxAttackersAtPlayer df n => .maxAttackersAtPlayer (tr.expr.mapPlayerFilter df) n
  | .maxAttackersEachCombat n => .maxAttackersEachCombat n
  | .cantAttackPlayerAlreadyAttackedThisTurn s =>
    .cantAttackPlayerAlreadyAttackedThisTurn (tr.mapStaticSubject s)
  | .cantAttackOwner s =>
    .cantAttackOwner (tr.mapStaticSubject s)
  | .cantBlock s c? => .cantBlock (tr.mapStaticSubject s) (c?.map tr.expr.mapCondition)
  | .cantBlockMatching bp ap =>
    .cantBlockMatching (tr.expr.mapObjectPred bp) (tr.expr.mapObjectPred ap)
  | .maxBlockersPerPlayer w n => .maxBlockersPerPlayer (tr.expr.mapPlayerFilter w) n
  | .maxBlockersEachCombat n => .maxBlockersEachCombat n
  | .cantBeBlocked s => .cantBeBlocked (tr.mapStaticSubject s)
  | .cantBeBlockedBy s bp => .cantBeBlockedBy (tr.mapStaticSubject s) (tr.expr.mapObjectPred bp)
  | .minBlockers s n => .minBlockers (tr.mapStaticSubject s) n
  | .maxBlockers s n => .maxBlockers (tr.mapStaticSubject s) n
  | .mustBeBlockedIfAble s => .mustBeBlockedIfAble (tr.mapStaticSubject s)
  | .mustBlockIfAble s => .mustBlockIfAble (tr.mapStaticSubject s)
  | .mustAttackOrBlockIfAble s => .mustAttackOrBlockIfAble (tr.mapStaticSubject s)
  | .mustBlockObject s atk => .mustBlockObject (tr.mapStaticSubject s) (tr.expr.mapObjectExpr atk)
  | .mustBeBlockedByAll s => .mustBeBlockedByAll (tr.mapStaticSubject s)
  | .assignCombatDamageByToughness sc onlyGt =>
    .assignCombatDamageByToughness (tr.expr.mapObjectFilter sc) onlyGt
  | .assignNegativePowerAsPositive s => .assignNegativePowerAsPositive (tr.mapStaticSubject s)
  | .mayAssignDamageAsUnblocked sc => .mayAssignDamageAsUnblocked (tr.expr.mapObjectFilter sc)
  | .cantAttackWithParity w pr => .cantAttackWithParity (tr.expr.mapPlayerFilter w) (tr.expr.mapParityRef pr)
  | .canBlockAnyNumber s => .canBlockAnyNumber (tr.mapStaticSubject s)
  | .assignCombatDamageByManaValue sc => .assignCombatDamageByManaValue (tr.expr.mapObjectFilter sc)
  | .assignsNoCombatDamage s => .assignsNoCombatDamage (tr.mapStaticSubject s)
  | .mustBeBlockedByMatching s bp => .mustBeBlockedByMatching (tr.mapStaticSubject s) (tr.expr.mapObjectPred bp)
  | .cantBeBlockedUnlessAttackingOwner s => .cantBeBlockedUnlessAttackingOwner (tr.mapStaticSubject s)
  | .canBlockAdditional s ex => .canBlockAdditional (tr.mapStaticSubject s) ex
  | .cantBeBlockedUnlessAllBlock s => .cantBeBlockedUnlessAllBlock (tr.mapStaticSubject s)
  | .youChooseBlockers => .youChooseBlockers
  | .attackNearestOpponent v => .attackNearestOpponent (tr.expr.onVar v)
  | .mustAttackWithAtLeastOne who tgt ipw =>
    .mustAttackWithAtLeastOne (tr.expr.mapPlayerFilter who) (tr.expr.mapPlayerFilter tgt) ipw

def mapStaticTriggerRule (tr : AstTransform) : StaticTriggerRule → StaticTriggerRule
  | .extraTrigger sc n ev? incEmb spellPred? =>
    .extraTrigger (tr.expr.mapObjectFilter sc) n (ev?.map tr.expr.mapEventPattern) incEmb
      (spellPred?.map tr.expr.mapObjectPred)
  | .suppressEnteringTriggers sc trigSc? =>
    .suppressEnteringTriggers (tr.expr.mapObjectFilter sc) (trigSc?.map tr.expr.mapObjectFilter)

def mapStaticGameRule (tr : AstTransform) : StaticGameRule → StaticGameRule
  | .doesntUntapDuringUntapStep s c? =>
    .doesntUntapDuringUntapStep (tr.mapStaticSubject s) (c?.map tr.expr.mapCondition)
  | .untapDuringOthersUntapStep sc => .untapDuringOthersUntapStep (tr.expr.mapObjectFilter sc)
  | .mayChooseNotToUntap s => .mayChooseNotToUntap (tr.mapStaticSubject s)
  | .cantBecomeUntapped s => .cantBecomeUntapped (tr.mapStaticSubject s)
  | .crewStationPowerMultiplier s n => .crewStationPowerMultiplier (tr.mapStaticSubject s) n
  | .saddleCrewPowerBonus s b co => .saddleCrewPowerBonus (tr.mapStaticSubject s) b co
  | .saddleCrewByToughness s co => .saddleCrewByToughness (tr.mapStaticSubject s) co
  | .cantBeBeamedUp s => .cantBeBeamedUp (tr.mapStaticSubject s)
  | .cantPhaseIn sc => .cantPhaseIn (tr.expr.mapObjectFilter sc)
  | .cantBeTargetedBy s sp ctrl abOnly =>
    .cantBeTargetedBy (tr.mapStaticSubject s) (tr.expr.mapObjectPred sp)
      (tr.expr.mapPlayerFilter ctrl) abOnly
  | .lockNonManaDuringPhase ph w => .lockNonManaDuringPhase ph (tr.expr.mapPlayerFilter w)
  | .planeswalkersSurviveZeroLoyalty sc =>
    .planeswalkersSurviveZeroLoyalty (tr.expr.mapObjectFilter sc)
  | .cantHaveCountersPutOn sc k? => .cantHaveCountersPutOn (tr.expr.mapObjectFilter sc) k?
  | .maxCounters s k lim => .maxCounters (tr.mapStaticSubject s) k lim
  | .cantRemoveCounters sc k? => .cantRemoveCounters (tr.expr.mapObjectFilter sc) k?
  | .legendRuleDisabled w sc? =>
    .legendRuleDisabled (tr.expr.mapPlayerFilter w) (sc?.map tr.expr.mapObjectPred)
  | .cantBeRegenerated s => .cantBeRegenerated (tr.mapStaticSubject s)
  | .cantActivateAbilitiesOf s um w => .cantActivateAbilitiesOf (tr.mapStaticSubject s) um (tr.expr.mapPlayerFilter w)
  | .damageCantBePrevented combatOnly sp? =>
    .damageCantBePrevented combatOnly (sp?.map tr.expr.mapObjectPred)
  | .stationByToughness sc onlyGt => .stationByToughness (tr.expr.mapObjectFilter sc) onlyGt
  | .allDamageDealtAsWither => .allDamageDealtAsWither
  | .cantHaveKeywords sc kws => .cantHaveKeywords (tr.expr.mapObjectFilter sc) (kws.map tr.mapKeywordAbility)
  | .damageNotRemovedDuringCleanup s => .damageNotRemovedDuringCleanup (tr.mapStaticSubject s)
  | .firstCoinFlipsComeUpHeads w => .firstCoinFlipsComeUpHeads (tr.expr.mapPlayerFilter w)
  | .cantTransform s => .cantTransform (tr.mapStaticSubject s)
  | .cantEnterFromZones p zs => .cantEnterFromZones (tr.expr.mapObjectPred p) zs
  | .maxUntapsDuringUntapStep w n => .maxUntapsDuringUntapStep (tr.expr.mapPlayerFilter w) n
  | .cantBeTurnedFaceUp s => .cantBeTurnedFaceUp (tr.mapStaticSubject s)
  | .cantBecomeSuspected s => .cantBecomeSuspected (tr.mapStaticSubject s)
  | .ignoreHexproofAndWard sc => .ignoreHexproofAndWard (tr.expr.mapObjectFilter sc)
  | .countersRemainAcrossZones s ez => .countersRemainAcrossZones (tr.mapStaticSubject s) ez
  | .cantBecomeTappedExceptAttacking sc => .cantBecomeTappedExceptAttacking (tr.expr.mapObjectFilter sc)
  | .lethalDamageByPower sc => .lethalDamageByPower (tr.expr.mapObjectFilter sc)
  | .blankPlanarDieIsChaos => .blankPlanarDieIsChaos

def mapCostTargetSpec (tr : AstTransform) : CostTargetSpec → CostTargetSpec
  | .thisSpell => .thisSpell
  | .thisDisguise => .thisDisguise
  | .spells caster pred nth notFrom az fromZ yourTurn once fromZ2 exceptCtrlTurn =>
    .spells (tr.expr.mapPlayerFilter caster) (tr.expr.mapObjectPred pred) nth notFrom az
      fromZ yourTurn once fromZ2 exceptCtrlTurn
  | .abilities act tag? sc tgt? nth dyt exMana =>
    .abilities (tr.expr.mapPlayerFilter act) (tag?.map tr.mapActivationMechanicTag)
      (tr.expr.mapObjectFilter sc) (tgt?.map tr.expr.mapObjectPred) nth dyt exMana
  | .unlockDoors who => .unlockDoors (tr.expr.mapPlayerFilter who)
  | .plotFromHand who => .plotFromHand (tr.expr.mapPlayerFilter who)

def mapCostModification (tr : AstTransform) : CostModification → CostModification
  | .reduceGeneric v => .reduceGeneric (tr.expr.mapValueExpr v)
  | .reduceGenericMin v m => .reduceGenericMin (tr.expr.mapValueExpr v) m
  | .reduceMana m co => .reduceMana m co
  | .reduceColorOrGeneric c v => .reduceColorOrGeneric c (tr.expr.mapValueExpr v)
  | .increaseGeneric v => .increaseGeneric (tr.expr.mapValueExpr v)
  | .increaseLife v => .increaseLife (tr.expr.mapValueExpr v)
  | .alternativeFree => .alternativeFree
  | .alternativeCost cs asF => .alternativeCost (tr.mapCostSpec cs) asF
  | .increaseManaPerExtraTarget m => .increaseManaPerExtraTarget m

def mapPlaytestRuleMod (tr : AstTransform) : PlaytestRuleMod → PlaytestRuleMod
  | .mayFindWhileSearching => .mayFindWhileSearching
  | .eurogameProductionRule => .eurogameProductionRule
  | .allCreaturesAreTokens => .allCreaturesAreTokens
  | .drawFromAnywhereInLibrary w => .drawFromAnywhereInLibrary (tr.expr.mapPlayerFilter w)
  | .toughnessIsLoyalty sc => .toughnessIsLoyalty (tr.expr.mapObjectFilter sc)
  | .winnerWinsMatch => .winnerWinsMatch
  | .castAsNamedCard w p fz ac => .castAsNamedCard (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p) fz ac
  | .makeAllChoicesFor sc => .makeAllChoicesFor (tr.expr.mapObjectFilter sc)
  | .cantBeChosen s => .cantBeChosen (tr.mapStaticSubject s)
  | .nameCantBeChosen => .nameCantBeChosen
  | .monoAndContinuousArtifacts sc => .monoAndContinuousArtifacts (tr.expr.mapObjectFilter sc)
  | .sequentialPhases => .sequentialPhases

def mapRuleModification (tr : AstTransform) (rm : RuleModification) : RuleModification :=
  match rm with
  | .player r => .player (tr.mapStaticPlayerRule r)
  | .play r => .play (tr.mapStaticPlayRule r)
  | .combat r => .combat (tr.mapStaticCombatRule r)
  | .trigger r => .trigger (tr.mapStaticTriggerRule r)
  | .game r => .game (tr.mapStaticGameRule r)
  | .costMod tgt mod next =>
    .costMod (tr.mapCostTargetSpec tgt) (tr.mapCostModification mod) next
  | .playtest r => .playtest (tr.mapPlaytestRuleMod r)
  | .all rs => .all (rs.attach.map fun ⟨r, _⟩ => mapRuleModification tr r)
termination_by sizeOf rm

def mapDestOwnerSpec (tr : AstTransform) : DestOwnerSpec → DestOwnerSpec
  | .controller => .controller
  | .owner => .owner
  | .player who => .player (tr.expr.mapPlayerExpr who)

def mapDestZoneSpec (tr : AstTransform) : DestZoneSpec → DestZoneSpec
  | .battlefield u => .battlefield (tr.mapDestOwnerSpec u)
  | .graveyard => .graveyard
  | .hand u => .hand (tr.mapDestOwnerSpec u)
  | .exile => .exile
  | .command => .command
  | .library u pos opt copt =>
    .library (tr.mapDestOwnerSpec u) (tr.expr.mapLibraryPosSpec pos) opt copt

def mapGrantPlayPermSpec (tr : AstTransform) (g : GrantPlayPermSpec) : GrantPlayPermSpec :=
  { g with
    duration := tr.expr.mapDurationExpr g.duration
    maxTotalManaValue? := g.maxTotalManaValue?.map tr.expr.mapValueExpr
    condition? := g.condition?.map tr.expr.mapCondition
    filter? := g.filter?.map tr.expr.mapObjectPred
    beneficiary? := g.beneficiary?.map tr.expr.mapPlayerExpr
    extraCost? := g.extraCost?.map tr.mapCostSpec
    altCost? := g.altCost?.map tr.mapCostSpec
    lesserMvThanObj? := g.lesserMvThanObj?.map tr.expr.mapObjectExpr
    optionalFreeCastFilter? := g.optionalFreeCastFilter?.map tr.expr.mapObjectPred
    grantKeywords := g.grantKeywords.map tr.mapKeywordAbility }

def mapDelayedReturnSpec (tr : AstTransform) : DelayedReturnSpec → DelayedReturnSpec
  | .immediately tap u atk => .immediately tap (tr.mapDestOwnerSpec u) atk
  | .atNextEndStep tap u tappedIf? enterCounters ifCtrl? enterCountersIf =>
    .atNextEndStep tap (tr.mapDestOwnerSpec u) (tappedIf?.map tr.expr.mapObjectPred)
      (enterCounters.map fun (k, v) => (k, tr.expr.mapValueExpr v))
      (ifCtrl?.map fun (k, v) => (k, tr.expr.mapValueExpr v))
      (enterCountersIf.map fun (p, k, v) => (tr.expr.mapObjectPred p, k, tr.expr.mapValueExpr v))
  | .atNextEndStepUnlessPays cs tap u =>
    .atNextEndStepUnlessPays (tr.mapCostSpec cs) tap (tr.mapDestOwnerSpec u)
  | .returnThenExileAtEndStep tap u => .returnThenExileAtEndStep tap (tr.mapDestOwnerSpec u)
  | .returnIfThenExileAtEndStep p tap u =>
    .returnIfThenExileAtEndStep (tr.expr.mapObjectPred p) tap (tr.mapDestOwnerSpec u)
  | .atOwnersNextDeclareAttackers tap atk cbb => .atOwnersNextDeclareAttackers tap atk cbb
  | .atNextUpkeep whose tap u =>
    .atNextUpkeep (tr.mapTurnOwnerSpec whose) tap (tr.mapDestOwnerSpec u)
  | .toZoneAtStep st dest => .toZoneAtStep st (tr.mapDestZoneSpec dest)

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
    attackingPlayer? := m.attackingPlayer?.map tr.expr.mapPlayerExpr
    attachTo? := m.attachTo?.map tr.expr.mapObjectExpr
    attachToPlayer? := m.attachToPlayer?.map tr.expr.mapPlayerExpr
    enterCounters := m.enterCounters.map fun (k, v) => (k, tr.expr.mapValueExpr v)
    enterCountersIf := m.enterCountersIf.map fun (p, k, v) =>
      (tr.expr.mapObjectPred p, k, tr.expr.mapValueExpr v)
    delayedReturn? := m.delayedReturn?.map tr.mapDelayedReturnSpec
    grantPlayPerm? := m.grantPlayPerm?.map tr.mapGrantPlayPermSpec
    choice? := m.choice?.map tr.mapMoveChoiceSpec
    enterKeywords := m.enterKeywords.map tr.mapKeywordAbility
    enterKeywordsUntilEot := m.enterKeywordsUntilEot.map tr.mapKeywordAbility
    enterTappedAndAttackingIf? := m.enterTappedAndAttackingIf?.map tr.expr.mapObjectPred
    enterAsEnchant? := m.enterAsEnchant?.map tr.mapTargetSlot
    blocking? := m.blocking?.map tr.expr.mapObjectExpr
    exileUntilLeaves? := m.exileUntilLeaves?.map tr.expr.mapObjectExpr
    hauntTarget? := m.hauntTarget?.map tr.expr.mapObjectExpr }

def mapDelayedTokenAction (tr : AstTransform) : DelayedTokenAction → DelayedTokenAction
  | .sacrificeAtEndStep => .sacrificeAtEndStep
  | .sacrificeAtYourEndStep => .sacrificeAtYourEndStep
  | .sacrificeAtNextUpkeep => .sacrificeAtNextUpkeep
  | .destroyAtEndStep => .destroyAtEndStep
  | .exileAtEndStep => .exileAtEndStep
  | .exileAtEndOfCombat => .exileAtEndOfCombat
  | .sacrificeAtEndOfCombat => .sacrificeAtEndOfCombat
  | .sacrificeAtEndStepUnless c => .sacrificeAtEndStepUnless (tr.expr.mapCondition c)
  | .exileAtEndStepUnless c => .exileAtEndStepUnless (tr.expr.mapCondition c)
  | .exileWhenSourceLeaves => .exileWhenSourceLeaves

def mapEnterMods (tr : AstTransform) (m : EnterMods) : EnterMods :=
  { m with
    attackingPlayer? := m.attackingPlayer?.map tr.expr.mapPlayerExpr
    mustAttackPlayer? := m.mustAttackPlayer?.map tr.expr.mapPlayerExpr
    linkObjects? := m.linkObjects?.map tr.expr.mapObjectExpr
    attachTo? := m.attachTo?.map tr.expr.mapObjectExpr
    attachToPlayer? := m.attachToPlayer?.map tr.expr.mapPlayerExpr
    counters := m.counters.map fun (k, v) => (k, tr.expr.mapValueExpr v)
    grantKeywordsUntilEot := m.grantKeywordsUntilEot.map tr.mapKeywordAbility
    grantKeywordsIndefinite := m.grantKeywordsIndefinite.map tr.mapKeywordAbility
    blocking? := m.blocking?.map tr.expr.mapObjectExpr
    delayedAction? := m.delayedAction?.map tr.mapDelayedTokenAction }

def mapRecipientExpr (tr : AstTransform) (r : RecipientExpr) : RecipientExpr :=
  let r' :=
    match r with
    | .objects o => .objects (tr.expr.mapObjectExpr o)
    | .players p => .players (tr.expr.mapPlayerExpr p)
    | .targetSlot i => .targetSlot i
    | .both o p => .both (tr.expr.mapObjectExpr o) (tr.expr.mapPlayerExpr p)
    | .playerOrControlledPlaneswalker p => .playerOrControlledPlaneswalker (tr.expr.mapPlayerExpr p)
    | .defendingTargetOf o => .defendingTargetOf (tr.expr.mapObjectExpr o)
    | .chosenCreatureOrPlayer => .chosenCreatureOrPlayer
    | .allTargets => .allTargets
  tr.onRecipientExpr r'

def mapDamageOp (tr : AstTransform) : DamageOp → DamageOp
  | .deal src to amt fl =>
    .deal (tr.expr.mapObjectExpr src) (tr.mapRecipientExpr to) (tr.expr.mapValueExpr amt) fl
  | .dealConditional src branches =>
    .dealConditional (tr.expr.mapObjectExpr src)
      (branches.map fun (c, to, amt) =>
        (tr.expr.mapCondition c, tr.mapRecipientExpr to, tr.expr.mapValueExpr amt))
  | .fight a b ow ut => .fight (tr.expr.mapObjectExpr a) (tr.expr.mapObjectExpr b) ow ut
  | .pairFights a b => .pairFights (tr.expr.mapObjectExpr a) (tr.expr.mapObjectExpr b)
  | .eachDealsPowerTo srcs to =>
    .eachDealsPowerTo (tr.expr.mapObjectExpr srcs) (tr.mapRecipientExpr to)
  | .dealDividedAtResolution src ch cands amt =>
    .dealDividedAtResolution (tr.expr.mapObjectExpr src) (tr.expr.mapPlayerExpr ch)
      (tr.expr.mapObjectExpr cands) (tr.expr.mapValueExpr amt)

def mapLifeOp (tr : AstTransform) : LifeOp → LifeOp
  | .gain w a => .gain (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr a)
  | .lose w a => .lose (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr a)
  | .set w a => .set (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr a)
  | .exchangeWithToughness w o =>
    .exchangeWithToughness (tr.expr.mapPlayerExpr w) (tr.expr.mapObjectExpr o)
  | .exchangePlayers a b =>
    .exchangePlayers (tr.expr.mapPlayerExpr a) (tr.expr.mapPlayerExpr b)
  | .redistribute => .redistribute

def mapCounterModifyMode (tr : AstTransform) : CounterModifyMode → CounterModifyMode
  | .put k c upTo => .put k (tr.expr.mapValueExpr c) upTo
  | .distribute k c upTo => .distribute k (tr.expr.mapValueExpr c) upTo
  | .remove k? c allC leaveC => .remove k? (tr.mapExprCountRange c) allC leaveC
  | .moveAll src k? => .moveAll (tr.expr.mapObjectExpr src) k?
  | .moveOne src k => .moveOne (tr.expr.mapObjectExpr src) k
  | .moveAnyOne src => .moveAnyOne (tr.expr.mapObjectExpr src)
  | .removeAnyAmong k? maxC? ex => .removeAnyAmong k? (maxC?.map tr.expr.mapValueExpr) ex
  | .moveCount src k c => .moveCount (tr.expr.mapObjectExpr src) k (tr.expr.mapValueExpr c)
  | .moveAnyNumber src k minOne => .moveAnyNumber (tr.expr.mapObjectExpr src) k minOne
  | .moveOneOfEachMissingKind src => .moveOneOfEachMissingKind (tr.expr.mapObjectExpr src)
  | .copyFromLki src => .copyFromLki (tr.expr.mapObjectExpr src)
  | .copyMissingKeywords src => .copyMissingKeywords (tr.expr.mapObjectExpr src)
  | .double k? => .double k?
  | .putAnotherOfChosen => .putAnotherOfChosen
  | .putEventCounters onePerKind => .putEventCounters onePerKind
  | .putChoiceOf ks => .putChoiceOf ks

def mapPermanentOp (tr : AstTransform) : PermanentOp → PermanentOp
  | .setTapped o t ch? =>
    .setTapped (tr.expr.mapObjectExpr o) t (ch?.map tr.mapMoveChoiceSpec)
  | .tapOrUntap o => .tapOrUntap (tr.expr.mapObjectExpr o)
  | .modifyCounters m o ch? =>
    .modifyCounters (tr.mapCounterModifyMode m) (tr.expr.mapObjectExpr o)
      (ch?.map tr.mapMoveChoiceSpec)
  | .attach a b ch => .attach (tr.expr.mapObjectExpr a) (tr.expr.mapObjectExpr b) ch
  | .unattach o => .unattach (tr.expr.mapObjectExpr o)
  | .meld p res tap atk => .meld (tr.expr.mapObjectPred p) res tap atk
  | .attachToPlayer a w r => .attachToPlayer (tr.expr.mapObjectExpr a) (tr.expr.mapPlayerExpr w) r
  | .transform o => .transform (tr.expr.mapObjectExpr o)
  | .turnFaceUp o ch? => .turnFaceUp (tr.expr.mapObjectExpr o) (ch?.map tr.mapMoveChoiceSpec)
  | .turnFaceDown o ac => .turnFaceDown (tr.expr.mapObjectExpr o) ac
  | .phaseOut o p? usl upw => .phaseOut (tr.expr.mapObjectExpr o) (p?.map tr.expr.mapPlayerExpr) usl upw
  | .phaseIn o => .phaseIn (tr.expr.mapObjectExpr o)
  | .chooseCounterModify o ar aa opt => .chooseCounterModify (tr.expr.mapObjectExpr o) ar aa opt
  | .setAttacking o d => .setAttacking (tr.expr.mapObjectExpr o) (tr.expr.mapPlayerExpr d)
  | .setDesignation o tag v => .setDesignation (tr.expr.mapObjectExpr o) tag v
  | .removeFromCombat o => .removeFromCombat (tr.expr.mapObjectExpr o)
  | .noteActivationManaType o => .noteActivationManaType (tr.expr.mapObjectExpr o)
  | .assimilate o ch? link =>
    .assimilate (tr.expr.mapObjectExpr o) (ch?.map tr.mapMoveChoiceSpec) link
  | .reselectAttackTarget o opt => .reselectAttackTarget (tr.expr.mapObjectExpr o) opt
  | .setAttackTarget a p => .setAttackTarget (tr.expr.mapObjectExpr a) (tr.expr.mapPlayerExpr p)
  | .shareKeywords fromSc toObjs kws dur =>
    .shareKeywords (tr.expr.mapObjectFilter fromSc) (tr.expr.mapObjectExpr toObjs) kws
      (tr.expr.mapDurationExpr dur)
  | .monstrosity o n =>
    .monstrosity (tr.expr.mapObjectExpr o) (tr.expr.mapValueExpr n)
  | .regenerate o => .regenerate (tr.expr.mapObjectExpr o)
  | .detain o => .detain (tr.expr.mapObjectExpr o)
  | .evolve o => .evolve (tr.expr.mapObjectExpr o)
  | .train o => .train (tr.expr.mapObjectExpr o)
  | .mentor o => .mentor (tr.expr.mapObjectExpr o)
  | .earthbend o n => .earthbend (tr.expr.mapObjectExpr o) (tr.expr.mapValueExpr n)
  | .endure o n => .endure (tr.expr.mapObjectExpr o) (tr.expr.mapValueExpr n)
  | .putCounterPerColor pred k win? => .putCounterPerColor (tr.expr.mapObjectPred pred) k win?
  | .cumulativeUpkeep cs => .cumulativeUpkeep (tr.mapCostSpec cs)
  | .exploit => .exploit
  | .pairSoulbond p? => .pairSoulbond (p?.map tr.expr.mapObjectExpr)
  | .indicate o => .indicate (tr.expr.mapObjectExpr o)
  | .writeTypeToBuddyList o => .writeTypeToBuddyList (tr.expr.mapObjectExpr o)
  | .becomeBlockedBy a b => .becomeBlockedBy (tr.expr.mapObjectExpr a) (tr.expr.mapObjectExpr b)
  | .hostAtRealm c r => .hostAtRealm (tr.expr.mapObjectExpr c) (tr.expr.mapObjectExpr r)
  | .swapEquipmentWithHand e => .swapEquipmentWithHand (tr.expr.mapObjectExpr e)
  | .swapAuraWithHand a => .swapAuraWithHand (tr.expr.mapObjectExpr a)
  | .spellEntersWithCounters s cs cnt? =>
    .spellEntersWithCounters (tr.expr.mapObjectExpr s) cs (cnt?.map tr.expr.mapValueExpr)
  | .changeRoomDoor o m => .changeRoomDoor (tr.expr.mapObjectExpr o) m
  | .revealAndMayTurnFaceUp o cco => .revealAndMayTurnFaceUp (tr.expr.mapObjectExpr o) cco
  | .removeAllCountersFromTarget slot => .removeAllCountersFromTarget slot
  | .removeCountersFromTarget slot k? cnt => .removeCountersFromTarget slot k? (tr.mapExprCountRange cnt)
  | .moveAuraToAnotherSameController o => .moveAuraToAnotherSameController (tr.expr.mapObjectExpr o)
  | .healDamage o amt? passive =>
    .healDamage (tr.expr.mapObjectExpr o) (amt?.map tr.expr.mapValueExpr) passive
  | .exert o actor? =>
    .exert (tr.expr.mapObjectExpr o) (actor?.map tr.expr.mapPlayerExpr)

def mapInspectSource (tr : AstTransform) : InspectSource → InspectSource
  | .topCards w c rev => .topCards (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr c) rev
  | .revealUntil w p c ex =>
    .revealUntil (tr.expr.mapPlayerExpr w) (tr.expr.mapObjectPred p) (tr.expr.mapValueExpr c) ex
  | .exileUntilTotalMv w c =>
    .exileUntilTotalMv (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr c)
  | .millCards w c => .millCards (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr c)
  | .allButBottom w k => .allButBottom (tr.expr.mapPlayerExpr w) k
  | .exileAsManyAsYouChoose w => .exileAsManyAsYouChoose (tr.expr.mapPlayerExpr w)
  | .outsideTheGame w n => .outsideTheGame (tr.expr.mapPlayerExpr w) n
  | .revealSideboardRandomUntil w p => .revealSideboardRandomUntil (tr.expr.mapPlayerExpr w) (tr.expr.mapObjectPred p)

def mapInspectAction (tr : AstTransform) : InspectAction → InspectAction
  | .takeMatching flt cnt dest mods rev rand sec? split? gc? eqTo? altDest? splitOpt =>
    .takeMatching (tr.expr.mapObjectPred flt) (tr.mapExprCountRange cnt)
      (tr.mapDestZoneSpec dest) (tr.mapMoveMods mods) rev rand
      (sec?.map fun (p2, c2, d2, m2) =>
        (tr.expr.mapObjectPred p2, tr.mapExprCountRange c2,
         tr.mapDestZoneSpec d2, tr.mapMoveMods m2))
      (split?.map fun (sp, sd, sm) =>
        (tr.expr.mapObjectPred sp, tr.mapDestZoneSpec sd, tr.mapMoveMods sm))
      (gc?.map tr.mapGroupTargetConstraint)
      (eqTo?.map tr.expr.mapObjectPred)
      (altDest?.map fun (ac, ad, am) =>
        (tr.expr.mapCondition ac, tr.mapDestZoneSpec ad, tr.mapMoveMods am))
      splitOpt
  | .sequentialPicks picks byOpp =>
    .sequentialPicks (picks.map fun (d, m) => (tr.mapDestZoneSpec d, tr.mapMoveMods m)) byOpp
  | .splitIntoPiles sp ch n d1 d2 fdfu =>
    .splitIntoPiles (tr.expr.mapPlayerExpr sp) (tr.expr.mapPlayerExpr ch) n
      (tr.mapDestZoneSpec d1) (tr.mapDestZoneSpec d2) fdfu
  | .faceDownFaceUpPiles cnt ch cd perm rd =>
    .faceDownFaceUpPiles (tr.expr.mapValueExpr cnt) (tr.expr.mapPlayerExpr ch)
      (tr.mapDestZoneSpec cd) (tr.mapGrantPlayPermSpec perm) (tr.mapDestZoneSpec rd)
  | .excludeOneThenCast ch perm =>
    .excludeOneThenCast (tr.expr.mapPlayerExpr ch) (tr.mapGrantPlayPermSpec perm)
  | .exileOnePerControlledColor perm =>
    .exileOnePerControlledColor (tr.mapGrantPlayPermSpec perm)
  | .takeOnePerCardType dest onlyTypesOf? =>
    .takeOnePerCardType (tr.mapDestZoneSpec dest) (onlyTypesOf?.map tr.expr.mapObjectExpr)
  | .takeOnePerExactColorPair dest => .takeOnePerExactColorPair (tr.mapDestZoneSpec dest)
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
    altDest? := s.altDest?.map fun (d, m) => (tr.mapDestZoneSpec d, tr.mapMoveMods m)
    altDestIf? := s.altDestIf?.map tr.expr.mapCondition
    untapIf? := s.untapIf?.map tr.expr.mapCondition
    oppChooseToHand? := s.oppChooseToHand?.map fun (who, n) => (tr.expr.mapPlayerExpr who, n)
    alsoPutToDest? := s.alsoPutToDest?.map tr.expr.mapObjectExpr
    conditionalDest? := s.conditionalDest?.map fun (cond, pred, d, m) =>
      (tr.expr.mapCondition cond, tr.expr.mapObjectPred pred, tr.mapDestZoneSpec d, tr.mapMoveMods m)
    secondFilter? := s.secondFilter?.map tr.expr.mapObjectPred
    extraFilters := s.extraFilters.map tr.expr.mapObjectPred
    oppChooseDest? := s.oppChooseDest?.map fun (d, m) => (tr.mapDestZoneSpec d, tr.mapMoveMods m)
    attachToMatching? := s.attachToMatching?.map tr.expr.mapObjectPred }

def mapResolutionChoiceKind (tr : AstTransform) : ResolutionChoiceKind → ResolutionChoiceKind
  | .creatureType excl => .creatureType excl
  | .color => .color
  | .colorOrColorless => .colorOrColorless
  | .oddOrEven => .oddOrEven
  | .keyword ks r? atRand => .keyword (ks.map tr.mapKeywordAbility) (r?.map tr.expr.mapObjectExpr) atRand
  | .playerWithMostLife => .playerWithMostLife
  | .cardName => .cardName
  | .landCardName => .landCardName
  | .opponent => .opponent
  | .player => .player
  | .opponentAtRandom p => .opponentAtRandom (tr.expr.mapPlayerPred p)
  | .playerAtRandom p => .playerAtRandom (tr.expr.mapPlayerPred p)
  | .creatureCardName r => .creatureCardName r
  | .numberRange lo hi => .numberRange lo hi
  | .nonbasicLandType => .nonbasicLandType
  | .basicLandType => .basicLandType
  | .cardType opts => .cardType opts
  | .twoPlayers => .twoPlayers
  | .landOrNonland => .landOrNonland
  | .planeswalkerType => .planeswalkerType
  | .leftOrRight => .leftOrRight

def mapPlayerOp (tr : AstTransform) : PlayerOp → PlayerOp
  | .drawCards w a ut rev => .drawCards (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr a) ut rev
  | .scry w a => .scry (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr a)
  | .surveil w a => .surveil (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr a)
  | .fateseal w a => .fateseal (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr a)
  | .inspectLibrary s => .inspectLibrary (tr.mapInspectLibrarySpec s)
  | .searchLibrary s => .searchLibrary (tr.mapSearchLibrarySpec s)
  | .reveal w o cnt? ar lo =>
    .reveal (tr.expr.mapPlayerExpr w) (tr.expr.mapObjectExpr o) (cnt?.map tr.mapExprCountRange) ar lo
  | .shuffle w => .shuffle (tr.expr.mapPlayerExpr w)
  | .addMana w s => .addMana (tr.expr.mapPlayerExpr w) (tr.mapManaProductionSpec s)
  | .emptyManaPool w to? =>
    .emptyManaPool (tr.expr.mapPlayerExpr w) (to?.map tr.expr.mapPlayerExpr)
  | .proliferate w t tgt? =>
    .proliferate (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr t)
      (tgt?.map tr.expr.mapObjectExpr)
  | .timeTravel w t => .timeTravel (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr t)
  | .learn w t => .learn (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr t)
  | .temptWithRing w => .temptWithRing (tr.expr.mapPlayerExpr w)
  | .explore o times => .explore (tr.expr.mapObjectExpr o) (tr.expr.mapValueExpr times)
  | .amass w sub a => .amass (tr.expr.mapPlayerExpr w) sub (tr.expr.mapValueExpr a)
  | .connive o a => .connive (tr.expr.mapObjectExpr o) (tr.expr.mapValueExpr a)
  | .empowerPlaneswalker sub a => .empowerPlaneswalker sub (tr.expr.mapValueExpr a)
  | .discover w a => .discover (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr a)
  | .setStatus w k c? =>
    .setStatus (tr.expr.mapPlayerExpr w) k (c?.map tr.expr.mapCondition)
  | .choose w k => .choose (tr.expr.mapPlayerExpr w) (tr.mapResolutionChoiceKind k)
  | .giveCounters w k a => .giveCounters (tr.expr.mapPlayerExpr w) k (tr.expr.mapValueExpr a)
  | .removeCounters w k? => .removeCounters (tr.expr.mapPlayerExpr w) k?
  | .doubleCounters w k? => .doubleCounters (tr.expr.mapPlayerExpr w) k?
  | .secretNumberBid pf tae => .secretNumberBid (tr.expr.mapPlayerFilter pf) tae
  | .flipCoin w c unc => .flipCoin (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr c) unc
  | .flipCoinForEach objs kh => .flipCoinForEach (tr.expr.mapObjectExpr objs) kh
  | .rollDie w s c => .rollDie (tr.expr.mapPlayerExpr w) s (tr.expr.mapValueExpr c)
  | .blight w a => .blight (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr a)
  | .bolster w a => .bolster (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr a)
  | .chooseObjects ch o cnt link rand gc? =>
    .chooseObjects (tr.expr.mapPlayerExpr ch) (tr.expr.mapObjectExpr o) (tr.mapExprCountRange cnt) link rand gc?
  | .chooseOnePerPlayerThenSacrificeUnshared ch flt =>
    .chooseOnePerPlayerThenSacrificeUnshared (tr.expr.mapPlayerExpr ch) (tr.expr.mapObjectPred flt)
  | .chooseOnePerSubtype ch subs pool =>
    .chooseOnePerSubtype (tr.expr.mapPlayerExpr ch) subs (tr.expr.mapObjectFilter pool)
  | .clash who opp =>
    .clash (tr.expr.mapPlayerExpr who) (tr.expr.mapPlayerExpr opp)
  | .airbend objs => .airbend (tr.expr.mapObjectExpr objs)
  | .chooseSubsetTotalPowerThenSacrificeRest mp => .chooseSubsetTotalPowerThenSacrificeRest mp
  | .choosePartyThenSacrificeRest who => .choosePartyThenSacrificeRest (tr.expr.mapPlayerExpr who)
  | .eachPlayerChoosesThenExile flt mpp dest swno oco ec usl pou =>
    .eachPlayerChoosesThenExile (tr.expr.mapObjectPred flt) mpp dest swno oco ec usl pou
  | .chooseLinkedObject src flt =>
    .chooseLinkedObject (tr.expr.mapObjectExpr src) (tr.expr.mapObjectPred flt)
  | .discardHandThenDrawDelta who d =>
    .discardHandThenDrawDelta (tr.expr.mapPlayerFilter who) d
  | .mutualTopCardRevealLifeLoss who =>
    .mutualTopCardRevealLifeLoss (tr.expr.mapPlayerExpr who)
  | .chooseUpToThenSacrificeRest flt maxKeep destInst destFlt? =>
    .chooseUpToThenSacrificeRest (tr.expr.mapObjectPred flt) maxKeep destInst
      (destFlt?.map tr.expr.mapObjectPred)
  | .eachDiscardOrSacrifice players cardPred permPred =>
    .eachDiscardOrSacrifice (players.map tr.expr.mapPlayerExpr) (tr.expr.mapObjectPred cardPred)
      (tr.expr.mapObjectPred permPred)
  | .eachOpponentChoosesDistinctToBattlefield zs flt =>
    .eachOpponentChoosesDistinctToBattlefield (tr.expr.mapZoneSetSpec zs) (tr.expr.mapObjectPred flt)
  | .eachMayDiscardHandAndDraw dc oppOnly => .eachMayDiscardHandAndDraw dc oppOnly
  | .modifySpeed w d minS => .modifySpeed (tr.expr.mapPlayerExpr w) d minS
  | .separatePermanentsAndSacrificePile owner splitter =>
    .separatePermanentsAndSacrificePile (tr.expr.mapPlayerExpr owner) (tr.expr.mapPlayerExpr splitter)
  | .anyOpponentMayTakeDamage src amt =>
    .anyOpponentMayTakeDamage (tr.expr.mapObjectExpr src) (tr.expr.mapValueExpr amt)
  | .revealTopOpponentMayMillForDamage src who =>
    .revealTopOpponentMayMillForDamage (tr.expr.mapObjectExpr src) (tr.expr.mapPlayerExpr who)
  | .anyOpponentMaySacrifice pred =>
    .anyOpponentMaySacrifice (tr.expr.mapObjectPred pred)
  | .killingWave sc lifeCost =>
    .killingWave (tr.expr.mapObjectFilter sc) (tr.expr.mapValueExpr lifeCost)
  | .limDulsVault w lc lcost => .limDulsVault (tr.expr.mapPlayerExpr w) lc lcost
  | .planeswalk => .planeswalk
  | .mergeTopTwoIntoMdfcToHand w => .mergeTopTwoIntoMdfcToHand (tr.expr.mapPlayerExpr w)
  | .chooseRandomDigits n => .chooseRandomDigits n
  | .crossOutDigitAndCheckWin o => .crossOutDigitAndCheckWin (tr.expr.mapObjectExpr o)
  | .passTheBall => .passTheBall
  | .manifestDread w times => .manifestDread (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr times)
  | .opponentPicksOneOfTwoTargets dmg => .opponentPicksOneOfTwoTargets (tr.expr.mapValueExpr dmg)
  | .eachMayDiscardOrSacrifice pf cp pp =>
    .eachMayDiscardOrSacrifice (tr.expr.mapPlayerFilter pf) (tr.expr.mapObjectPred cp) (tr.expr.mapObjectPred pp)
  | .schemeAction a => .schemeAction a
  | .putOnePerCardTypeFromHand src => .putOnePerCardTypeFromHand (tr.expr.mapObjectExpr src)
  | .parley c life draws inv => .parley c life draws inv
  | .temptingOfferSearch flt dest mods =>
    .temptingOfferSearch (tr.expr.mapObjectPred flt) (tr.mapDestZoneSpec dest) (tr.mapMoveMods mods)
  | .eachPlayerMayDrawThenGainLife dc life => .eachPlayerMayDrawThenGainLife dc life
  | .exileAndCloakPile objs topCnt et =>
    .exileAndCloakPile (tr.expr.mapObjectExpr objs) (tr.expr.mapValueExpr topCnt) et
  | .selectiveObliteration => .selectiveObliteration
  | .eachMayExileHandAndDraw cnt => .eachMayExileHandAndDraw (tr.expr.mapValueExpr cnt)
  | .revealHandOrTopAndPut who pred =>
    .revealHandOrTopAndPut (tr.expr.mapPlayerExpr who) (tr.expr.mapObjectPred pred)
  | .eachMayShuffleHandGraveyardDraw dc => .eachMayShuffleHandGraveyardDraw dc
  | .eachDiscardThenDrawIfNot who pred =>
    .eachDiscardThenDrawIfNot (tr.expr.mapPlayerExpr who) (tr.expr.mapObjectPred pred)
  | .willOfTheCouncilExile pred sec upTo dest zones dest? =>
    .willOfTheCouncilExile (tr.expr.mapObjectPred pred) sec upTo dest
      (tr.expr.mapZoneSetSpec zones) (dest?.map tr.mapDestZoneSpec)
  | .resolveRadiation => .resolveRadiation
  | .secretNumberMatch opp lo hi => .secretNumberMatch (tr.expr.mapPlayerExpr opp) lo hi
  | .drawThenDiscardCompareMv other => .drawThenDiscardCompareMv (tr.expr.mapPlayerExpr other)
  | .collectEvidence who amt? opt =>
    .collectEvidence (tr.expr.mapPlayerExpr who) (amt?.map tr.expr.mapValueExpr) opt
  | .secretChooseSubtype opts => .secretChooseSubtype opts
  | .secretChooseOpponent => .secretChooseOpponent
  | .eachPlayerMayPutCounters ck cnt gp cay =>
    .eachPlayerMayPutCounters ck (tr.expr.mapValueExpr cnt) gp cay
  | .secretCouncilVoteOtherPlayer dpo dpy => .secretCouncilVoteOtherPlayer dpo dpy
  | .secretBinaryChoiceDamage a b da db dm => .secretBinaryChoiceDamage a b da db dm
  | .eachExilesCardOrPermanent pf cp pp =>
    .eachExilesCardOrPermanent (tr.expr.mapPlayerFilter pf) (tr.expr.mapObjectPred cp) (tr.expr.mapObjectPred pp)
  | .noteUnusedCreatureType src => .noteUnusedCreatureType (tr.expr.mapObjectExpr src)
  | .opponentGuessesTopCardKind who => .opponentGuessesTopCardKind (tr.expr.mapPlayerExpr who)
  | .secretCouncilVotePlayer => .secretCouncilVotePlayer
  | .secretCouncilVotePermanentCounters pred ck tapAfter =>
    .secretCouncilVotePermanentCounters (tr.expr.mapObjectPred pred) ck tapAfter
  | .eachOpponentExilesGreatestPower cond? =>
    .eachOpponentExilesGreatestPower (cond?.map tr.expr.mapCondition)
  | .eachPlayerReturnsFromGraveyard n => .eachPlayerReturnsFromGraveyard n
  | .eachOpponentChoosesPermanent pred who =>
    .eachOpponentChoosesPermanent (tr.expr.mapObjectPred pred) (tr.expr.mapPlayerExpr who)
  | .mayCastWithSuspendCostFromHand => .mayCastWithSuspendCostFromHand
  | .seventhDoctorGuess => .seventhDoctorGuess
  | .toymakersTrapGuess => .toymakersTrapGuess
  | .exileHandWithMvSuspend who cp opt =>
    .exileHandWithMvSuspend (tr.expr.mapPlayerExpr who) (tr.expr.mapObjectPred cp) opt
  | .eachPlayerMayDrawNoAttackNextTurn => .eachPlayerMayDrawNoAttackNextTurn
  | .secretVoteCount a b => .secretVoteCount a b
  | .chaosEnsues => .chaosEnsues
  | .chooseNamedAnchor who opts sw => .chooseNamedAnchor (tr.expr.mapPlayerExpr who) opts sw
  | .eachPlayerCopiesLeftCreature gm => .eachPlayerCopiesLeftCreature gm
  | .humanTimeLordMetaCrisis => .humanTimeLordMetaCrisis
  | .eachPlayerChoosesCreatureType => .eachPlayerChoosesCreatureType
  | .joinForcesPayMana => .joinForcesPayMana
  | .eachExileUntilNonlandAndCast who => .eachExileUntilNonlandAndCast (tr.expr.mapPlayerExpr who)
  | .rollPlanarDie => .rollPlanarDie
  | .planeswalkRevealPlanes cnt ke co => .planeswalkRevealPlanes cnt ke co
  | .revealHandChooseAndGraveyardExile who hp gp =>
    .revealHandChooseAndGraveyardExile (tr.expr.mapPlayerExpr who)
      (tr.expr.mapObjectPred hp) (tr.expr.mapObjectPred gp)
  | .twoFaceDownPilesTurnOneUp sz ch d1 d2 =>
    .twoFaceDownPilesTurnOneUp sz (tr.expr.mapPlayerExpr ch)
      (tr.mapDestZoneSpec d1) (tr.mapDestZoneSpec d2)
  | .eachRevealCountPutRest cp pp rd =>
    .eachRevealCountPutRest (tr.expr.mapObjectPred cp)
      (tr.expr.mapObjectPred pp) (tr.mapDestZoneSpec rd)

def mapTurnOp (tr : AstTransform) : TurnOp → TurnOp
  | .extraTurn w r? lae cnt =>
    .extraTurn (tr.expr.mapPlayerExpr w) (r?.map tr.mapRuleModification) lae (tr.expr.mapValueExpr cnt)
  | .extraPhase ph ac ap fm ua pred? uac mo cnt =>
    .extraPhase ph ac ap fm ua (pred?.map tr.expr.mapObjectPred) uac mo cnt
  | .extraStep st ac cnt ap => .extraStep st ac (tr.expr.mapValueExpr cnt) ap
  | .endPhase ph => .endPhase ph
  | .endTurn => .endTurn
  | .skipTurns w c => .skipTurns (tr.expr.mapPlayerExpr w) (tr.expr.mapValueExpr c)
  | .skipPhaseNextTurn w ph => .skipPhaseNextTurn (tr.expr.mapPlayerExpr w) ph
  | .reverseTurnOrder => .reverseTurnOrder
  | .restartGame ke? eu? =>
    .restartGame (ke?.map tr.expr.mapObjectExpr) (eu?.map tr.expr.mapPlayerExpr)

def mapStackOp (tr : AstTransform) : StackOp → StackOp
  | .counterStack o ex fc mp? incAb anyFc toHand whileEx exPerm =>
    .counterStack (tr.expr.mapObjectExpr o) ex fc (mp?.map tr.expr.mapObjectPred) incAb anyFc toHand whileEx exPerm
  | .copyStackObject o n nt copier? chooseOne nonleg em? fOlt? aa grantKws fixedTgt? rad addTys =>
    .copyStackObject (tr.expr.mapObjectExpr o) (tr.expr.mapValueExpr n) nt
      (copier?.map tr.expr.mapPlayerExpr) chooseOne nonleg (em?.map tr.mapEnterMods)
      (fOlt?.map tr.expr.mapObjectFilter) aa (grantKws.map tr.mapKeywordAbility)
      (fixedTgt?.map tr.expr.mapObjectExpr) rad addTys
  | .chooseNewTargets o opt fixedTgt? =>
    .chooseNewTargets (tr.expr.mapObjectExpr o) opt (fixedTgt?.map tr.expr.mapObjectExpr)
  | .mayCastOrPlay o p => .mayCastOrPlay (tr.expr.mapObjectExpr o) (tr.mapGrantPlayPermSpec p)
  | .setChosenX o v => .setChosenX (tr.expr.mapObjectExpr o) (tr.expr.mapValueExpr v)
  | .demonstrateCopy o => .demonstrateCopy (tr.expr.mapObjectExpr o)
  | .createNamedCopyAndMayCast opts ar fc mc => .createNamedCopyAndMayCast opts ar fc mc
  | .copySagaChapter o ch => .copySagaChapter (tr.expr.mapObjectExpr o) ch
  | .copyAllSpellsThenOtherAbilities => .copyAllSpellsThenOtherAbilities
  | .temptingOfferCopySpell o => .temptingOfferCopySpell (tr.expr.mapObjectExpr o)
  | .copyForEachChosenTarget sp pred cost =>
    .copyForEachChosenTarget (tr.expr.mapObjectExpr sp) (tr.expr.mapObjectPred pred) (tr.mapCostSpec cost)

def mapForEachSpec (tr : AstTransform) : ForEachSpec → ForEachSpec
  | .eachPlayer pf sim => .eachPlayer (tr.expr.mapPlayerFilter pf) sim
  | .eachObject o => .eachObject (tr.expr.mapObjectExpr o)
  | .chosenObjects ch o cnt =>
    .chosenObjects (tr.expr.mapPlayerExpr ch) (tr.expr.mapObjectExpr o) (tr.mapExprCountRange cnt)
  | .eachTargetSlot => .eachTargetSlot
  | .repeatTimes c => .repeatTimes (tr.expr.mapValueExpr c)

def mapCopyModificationLeaf (tr : AstTransform) : CopyModification → CopyModification
  | .addKeywords ks => .addKeywords (ks.map tr.mapKeywordAbility)
  | .addKeywordIfMissing tag kw => .addKeywordIfMissing tag (tr.mapKeywordAbility kw)
  | other => other

def mapStaticReplacementSpecLeaf (tr : AstTransform) : StaticReplacementSpec → StaticReplacementSpec
  | .entersTapped subj c? =>
    .entersTapped (tr.mapStaticSubject subj) (c?.map tr.expr.mapCondition)
  | .entersBackFaceUp subj =>
    .entersBackFaceUp (tr.mapStaticSubject subj)
  | .entersTappedUnlessPay cs c? => .entersTappedUnlessPay (tr.mapCostSpec cs) (c?.map tr.expr.mapCondition)
  | .mayEnterTappedGetCounters k n => .mayEnterTappedGetCounters k n
  | .entersUntapped sc => .entersUntapped (tr.expr.mapObjectFilter sc)
  | .entersTappedAndAttacking sc => .entersTappedAndAttacking (tr.expr.mapObjectFilter sc)
  | .entersWithCounters subj k cnt add =>
    .entersWithCounters (tr.mapStaticSubject subj) k (tr.expr.mapValueExpr cnt) add
  | .entersWithAddedSubtypes sc subs counters? addT basePT? =>
    .entersWithAddedSubtypes (tr.expr.mapObjectFilter sc) subs
      (counters?.map fun (k, cnt, add) => (k, tr.expr.mapValueExpr cnt, add)) addT basePT?
  | .asEntersMayBounceForCounters flt k cnt =>
    .asEntersMayBounceForCounters (tr.expr.mapObjectFilter flt) k (tr.expr.mapValueExpr cnt)
  | .asTurnedFaceUpWithCounters k cnt alsoEnt =>
    .asTurnedFaceUpWithCounters k (tr.expr.mapValueExpr cnt) alsoEnt
  | .entersWithKeywords kws => .entersWithKeywords (kws.map tr.mapKeywordAbility)
  | .entersWithChosenCounter opts =>
    .entersWithChosenCounter (opts.map fun (k, cnt) => (k, tr.expr.mapValueExpr cnt))
  | .asEntersChoosePtAndKeyword opts =>
    .asEntersChoosePtAndKeyword (opts.map fun (p, t, kw) => (p, t, tr.mapKeywordAbility kw))
  | .saveFromDestroyRemoveCounters sc k =>
    .saveFromDestroyRemoveCounters (tr.expr.mapObjectFilter sc) k
  | .multiplyTokens w n d tp? => .multiplyTokens (tr.expr.mapPlayerFilter w) n d (tp?.map tr.expr.mapObjectPred)
  | .extraDraw w n ex oet ba => .extraDraw (tr.expr.mapPlayerFilter w) n ex oet ba
  | .replaceMultiDraw w mc => .replaceMultiDraw (tr.expr.mapPlayerFilter w) mc
  | .redirectDraw fw tw ex =>
    .redirectDraw (tr.expr.mapPlayerFilter fw) (tr.expr.mapPlayerFilter tw) ex
  | .extraDrawOnConnive w sc n =>
    .extraDrawOnConnive (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectFilter sc) n
  | .modifyCountersPut sc k? byP? add mult effOnly div inclP =>
    .modifyCountersPut (tr.expr.mapObjectFilter sc) k? (byP?.map tr.expr.mapPlayerFilter) add mult effOnly div inclP
  | .modifyPlayerCounters w k? add mult =>
    .modifyPlayerCounters (tr.expr.mapPlayerFilter w) k? add mult
  | .capPlayerCountersOncePerTurn w k cap =>
    .capPlayerCountersOncePerTurn (tr.expr.mapPlayerFilter w) k cap
  | .preventDamage subj amt? srcPred? co ab? pck? db toPerm rck? nco gepc? urc =>
    .preventDamage (tr.mapStaticSubject subj) (amt?.map tr.expr.mapValueExpr)
      (srcPred?.map tr.expr.mapObjectPred) co ab? pck? db toPerm rck? nco gepc? urc
  | .preventCombatDamageToPlayerDrawHalf subj =>
    .preventCombatDamageToPlayerDrawHalf (tr.mapStaticSubject subj)
  | .preventHalfDamage rec ru => .preventHalfDamage (tr.expr.mapRecipientFilter rec) ru
  | .replaceDamageWithCounters subj k => .replaceDamageWithCounters (tr.mapStaticSubject subj) k
  | .replaceTokensWithChosenCreatureCopy w ex ftet dyt =>
    .replaceTokensWithChosenCreatureCopy (tr.expr.mapPlayerFilter w) ex ftet dyt
  | .extraSurveil w ex opt => .extraSurveil (tr.expr.mapPlayerFilter w) ex opt
  | .preventDamageToPlayer w amt? co srcPred? ab? db pcs? nto dbc meo nco =>
    .preventDamageToPlayer (tr.expr.mapPlayerFilter w) (amt?.map tr.expr.mapValueExpr) co
      (srcPred?.map tr.expr.mapObjectPred) ab? db pcs? nto dbc meo nco
  | .redirectDamage fromRec toObj amt? =>
    .redirectDamage (tr.expr.mapRecipientFilter fromRec) (tr.expr.mapObjectExpr toObj) (amt?.map tr.expr.mapValueExpr)
  | .modifyDamage sc nc rec mult addAmt minAmt? co =>
    .modifyDamage (tr.expr.mapObjectFilter sc) nc (tr.expr.mapRecipientFilter rec) mult
      (tr.expr.mapValueExpr addAmt) (minAmt?.map tr.expr.mapValueExpr) co
  | .healOtherDamageWhenDealt subj => .healOtherDamageWhenDealt (tr.mapStaticSubject subj)
  | .unspentManaBecomesColorless w c? => .unspentManaBecomesColorless (tr.expr.mapPlayerFilter w) c?
  | .shuffleIntoLibraryInsteadOfGraveyard subj rev =>
    .shuffleIntoLibraryInsteadOfGraveyard (tr.mapStaticSubject subj) rev
  | .exileInsteadOfGraveyard owner incTok wc? pred notCtrl =>
    .exileInsteadOfGraveyard (tr.expr.mapPlayerFilter owner) incTok wc? (tr.expr.mapObjectPred pred) notCtrl
  | .exileSelfInsteadOfGraveyard => .exileSelfInsteadOfGraveyard
  | .exileSelfIfWouldLeaveBattlefield => .exileSelfIfWouldLeaveBattlefield
  | .discardSelfToBattlefieldIfOpponent wc? => .discardSelfToBattlefieldIfOpponent wc?
  | .umbraArmor => .umbraArmor
  | .discardToLibraryTop w eo opt =>
    .discardToLibraryTop (tr.expr.mapPlayerFilter w) eo opt
  | .modifyLifeGain w add mult => .modifyLifeGain (tr.expr.mapPlayerFilter w) add mult
  | .modifyLifeLoss w add mult => .modifyLifeLoss (tr.expr.mapPlayerFilter w) add mult
  | .replaceDrawWithRevealUntil w opt =>
    .replaceDrawWithRevealUntil (tr.expr.mapPlayerFilter w) opt
  | .modifyMill w add mult => .modifyMill (tr.expr.mapPlayerFilter w) add mult
  | .winOnEmptyLibraryDraw w => .winOnEmptyLibraryDraw (tr.expr.mapPlayerFilter w)
  | .skipEmptyLibraryDraw w => .skipEmptyLibraryDraw (tr.expr.mapPlayerFilter w)
  | .exileFoundWhileSearching w cmp acm =>
    .exileFoundWhileSearching (tr.expr.mapPlayerFilter w) cmp acm
  | .skipExtraTurn w => .skipExtraTurn (tr.expr.mapPlayerFilter w)
  | .modifyProliferate w factor => .modifyProliferate (tr.expr.mapPlayerFilter w) factor
  | .replaceLearnReturnSelf w opt => .replaceLearnReturnSelf (tr.expr.mapPlayerFilter w) opt
  | .entersRemovingAllCounters sc k mult => .entersRemovingAllCounters (tr.expr.mapObjectFilter sc) k mult
  | .entersExilingCardsForCounters zs p mc k pc l =>
    .entersExilingCardsForCounters (tr.expr.mapZoneSetSpec zs) (tr.expr.mapObjectPred p) (tr.expr.mapValueExpr mc) k pc l
  | .entersWithEachCounterKindOf sc => .entersWithEachCounterKindOf (tr.expr.mapObjectFilter sc)
  | .asEntersDiscardForKeywordCounters p ks => .asEntersDiscardForKeywordCounters (tr.expr.mapObjectPred p) ks
  | .multiplyTappedMana w factor sp? =>
    .multiplyTappedMana (tr.expr.mapPlayerFilter w) factor (sp?.map tr.expr.mapObjectPred)
  | .replacePayLifeWithExileTop w => .replacePayLifeWithExileTop (tr.expr.mapPlayerFilter w)
  | .exileSpellOnResolve sp wc? bp cc gs lts => .exileSpellOnResolve (tr.expr.mapObjectExpr sp) wc? bp cc gs lts
  | .exileIfNotCast sc => .exileIfNotCast (tr.expr.mapObjectFilter sc)
  | .asEntersExileTwoCopyAndCounters sc => .asEntersExileTwoCopyAndCounters (tr.expr.mapObjectFilter sc)
  | .replaceTappedMana p mt ma => .replaceTappedMana (tr.expr.mapObjectPred p) mt ma
  | .entersUnderChosenOpponentControl => .entersUnderChosenOpponentControl
  | .preventDamageFrom p co gl => .preventDamageFrom (tr.expr.mapObjectPred p) co gl
  | .preventDividedDamage slot => .preventDividedDamage slot
  | .replaceLifeLossWithLinkedShield w => .replaceLifeLossWithLinkedShield (tr.expr.mapPlayerFilter w)
  | .asEntersExileAsBackFace zs p gn dfh => .asEntersExileAsBackFace zs (tr.expr.mapObjectPred p) gn dfh
  | .replaceCoinFlipWithD20 w => .replaceCoinFlipWithD20 (tr.expr.mapPlayerFilter w)
  | .replaceD20WithCoinFlip w => .replaceD20WithCoinFlip (tr.expr.mapPlayerFilter w)
  | .replaceExploreDouble subj => .replaceExploreDouble (tr.mapStaticSubject subj)
  | .replaceExploreScry subj sc => .replaceExploreScry (tr.mapStaticSubject subj) sc
  | .asAttachedChooseCraftCard pred => .asAttachedChooseCraftCard (tr.expr.mapObjectPred pred)
  | .untapStepRemoveCounterInstead subj k => .untapStepRemoveCounterInstead (tr.mapStaticSubject subj) k
  | .extraVillainousChoice w ex => .extraVillainousChoice (tr.expr.mapPlayerFilter w) ex
  | .shuffleInsteadOfEnteringFromExile sc => .shuffleInsteadOfEnteringFromExile (tr.expr.mapObjectFilter sc)
  | .asAttachedChoose k => .asAttachedChoose k
  | .preventCombatDamageToCreatureShuffle subj => .preventCombatDamageToCreatureShuffle (tr.mapStaticSubject subj)
  | .planeswalkLookTopTwo w => .planeswalkLookTopTwo (tr.expr.mapPlayerFilter w)
  | .planeswalkBecomesChaos => .planeswalkBecomesChaos
  | .rollPlanarDieExtraIgnore w => .rollPlanarDieExtraIgnore (tr.expr.mapPlayerFilter w)
  | .keepOneLoyaltyOnFatalDamage sc => .keepOneLoyaltyOnFatalDamage (tr.expr.mapObjectFilter sc)
  | .modifyScry w ac => .modifyScry (tr.expr.mapPlayerFilter w) ac
  | .redirectDamageFromSource src toP co nto =>
    .redirectDamageFromSource (tr.expr.mapObjectExpr src) (tr.expr.mapPlayerExpr toP) co nto
  | other => other

def mapInstructionLeaf (tr : AstTransform) : Instruction → Instruction
  | .moveZone objs dest verb mods =>
    .moveZone (tr.expr.mapObjectExpr objs) (tr.mapDestZoneSpec dest) verb (tr.mapMoveMods mods)
  | .permanent op => .permanent (tr.mapPermanentOp op)
  | .damage op => .damage (tr.mapDamageOp op)
  | .life op => .life (tr.mapLifeOp op)
  | .player op => .player (tr.mapPlayerOp op)
  | .turn op => .turn (tr.mapTurnOp op)
  | .stack op => .stack (tr.mapStackOp op)
  | other => other

def mapContinuousModificationLeaf (tr : AstTransform) : ContinuousModification → ContinuousModification
  | .grantKeywords ks keepAura => .grantKeywords (ks.map tr.mapKeywordAbility) keepAura
  | .grantEscapeEqualManaCost ec => .grantEscapeEqualManaCost (tr.mapCostSpec ec)
  | .loseKeywords ks => .loseKeywords (ks.map tr.mapKeywordAbility)
  | .copyActivatedFrom src it lo em sac => .copyActivatedFrom (tr.expr.mapObjectFilter src) it lo em sac
  | .copyActivatedFromExpr src oet => .copyActivatedFromExpr (tr.expr.mapObjectExpr src) oet
  | .gainOtherAbilitiesOf src => .gainOtherAbilitiesOf (tr.expr.mapObjectExpr src)
  | .setBasePT p? t? => .setBasePT (p?.map tr.expr.mapValueExpr) (t?.map tr.expr.mapValueExpr)
  | .modifyPT p t => .modifyPT (tr.expr.mapValueExpr p) (tr.expr.mapValueExpr t)
  | .gainControl who => .gainControl (tr.expr.mapPlayerExpr who)
  | .exchangeControl o => .exchangeControl (tr.expr.mapObjectExpr o)
  | .setEnchantRestriction sl => .setEnchantRestriction (tr.mapTargetSlot sl)
  | .applyRule r => .applyRule (tr.mapRuleModification r)
  | .setCreatureTypeFromStep v => .setCreatureTypeFromStep (tr.expr.onVar v)
  | .setBasicLandTypeFromStep v => .setBasicLandTypeFromStep (tr.expr.onVar v)
  | .shareKeywordsFrom src kws => .shareKeywordsFrom (tr.expr.mapObjectExpr src) kws
  | .copyChosenCraftCard => .copyChosenCraftCard
  | .replaceSubtypeText ft tt =>
    .replaceSubtypeText (tr.expr.mapSubtypeRef ft) (tr.expr.mapSubtypeRef tt)
  | other => other

-- Layer 3: 16-way mutual Ability block

mutual

def mapGrantedAbility (tr : AstTransform) (ga : GrantedAbility) : GrantedAbility :=
  match ga with
  | .keyword kw => .keyword (tr.mapKeywordAbility kw)
  | .activated ab => .activated (mapActivatedAbility tr ab)
  | .triggered ab => .triggered (mapTriggeredAbility tr ab)
  | .static sa => .static (mapStaticAbility tr sa)
termination_by sizeOf ga

def mapCustomTokenSpec (tr : AstTransform) (cs : CustomTokenSpec) : CustomTokenSpec :=
  match cs with
  | ⟨name?, supertypes, types, subtypes, colors, power?, toughness?, loyalty?, keywords, abilities⟩ =>
    ⟨name?, supertypes, types, subtypes, colors,
     power?.map tr.expr.mapValueExpr,
     toughness?.map tr.expr.mapValueExpr,
     loyalty?,
     keywords.map tr.mapKeywordAbility,
     abilities.attach.map fun ⟨ga, _⟩ => mapGrantedAbility tr ga⟩
termination_by sizeOf cs

def mapCopyModification (tr : AstTransform) (cm : CopyModification) : CopyModification :=
  match cm with
  | .addAbilities abs => .addAbilities (abs.attach.map fun ⟨ga, _⟩ => mapGrantedAbility tr ga)
  | other => tr.mapCopyModificationLeaf other
termination_by sizeOf cm

def mapTokenSpec (tr : AstTransform) (ts : TokenSpec) : TokenSpec :=
  match ts with
  | .predefined k mods =>
    .predefined k (mods.attach.map fun ⟨m, _⟩ => mapCopyModification tr m)
  | .custom cs => .custom (mapCustomTokenSpec tr cs)
  | .copyOf ref mods =>
    .copyOf (tr.expr.mapObjectExpr ref) (mods.attach.map fun ⟨m, _⟩ => mapCopyModification tr m)
  | .namedCard c => .namedCard c
termination_by sizeOf ts

def mapStaticReplacementSpec (tr : AstTransform)
    (sr : StaticReplacementSpec) : StaticReplacementSpec :=
  match sr with
  | .asEntersMayCopy flt dur mods cc ecIf exCop entTap embOnly =>
    .asEntersMayCopy (tr.expr.mapObjectFilter flt) (tr.expr.mapDurationExpr dur)
      (mods.attach.map fun ⟨m, _⟩ => mapCopyModification tr m) cc
      (ecIf.map fun (p, k, v) => (tr.expr.mapObjectPred p, k, tr.expr.mapValueExpr v)) exCop entTap embOnly
  | .asTransformsCreateEmblem emb => .asTransformsCreateEmblem (mapEmblemSpec tr emb)
  | .exileInsteadOfDying sc tok? gl refl cll =>
    let tok'? := match tok? with | none => none | some tok => some (mapTokenSpec tr tok)
    .exileInsteadOfDying (tr.expr.mapObjectFilter sc) tok'? gl refl cll
  | .preventDamageCreateTokens w co tok srcObj? nto =>
    .preventDamageCreateTokens (tr.expr.mapPlayerFilter w) co (mapTokenSpec tr tok)
      (srcObj?.map tr.expr.mapObjectExpr) nto
  | .preventDamageToPermanentReflexive subj co srcPred? eff =>
    .preventDamageToPermanentReflexive (tr.mapStaticSubject subj) co
      (srcPred?.map tr.expr.mapObjectPred) (mapEffect tr eff)
  | .preventDamageToPlayerReflexive w amt? co srcPred? nto eff =>
    .preventDamageToPlayerReflexive (tr.expr.mapPlayerFilter w) (amt?.map tr.expr.mapValueExpr) co
      (srcPred?.map tr.expr.mapObjectPred) nto (mapEffect tr eff)
  | .extraTokenWith w tp tok n pe =>
    .extraTokenWith (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred tp) (mapTokenSpec tr tok) n pe
  | .replaceTokens w tp tok opt ftet =>
    .replaceTokens (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred tp) (mapTokenSpec tr tok) opt ftet
  | .replaceTokensWithSet w tp toks =>
    .replaceTokensWithSet (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred tp)
      (toks.attach.map fun ⟨t, _⟩ => mapTokenSpec tr t)
  | .replaceDraw w ex repl =>
    .replaceDraw (tr.expr.mapPlayerFilter w) ex (mapInstruction tr repl)
  | .replaceLoseGame w repl =>
    .replaceLoseGame (tr.expr.mapPlayerFilter w) (mapInstruction tr repl)
  | .asEntersChooseModular kws trigs sz =>
    .asEntersChooseModular (kws.map tr.mapKeywordAbility)
      (trigs.attach.map fun ⟨eff, _⟩ => mapEffect tr eff) sz
  | .all specs => .all (specs.attach.map fun ⟨s, _⟩ => mapStaticReplacementSpec tr s)
  | other => tr.mapStaticReplacementSpecLeaf other
termination_by sizeOf sr

def mapEmblemSpec (tr : AstTransform) (e : EmblemSpec) : EmblemSpec :=
  match e with
  | ⟨staticAbilities, triggeredAbilities, activatedAbilities⟩ =>
    ⟨staticAbilities.attach.map fun ⟨sa, _⟩ => mapStaticAbility tr sa,
     triggeredAbilities.attach.map fun ⟨ta, _⟩ => mapTriggeredAbility tr ta,
     activatedAbilities.attach.map fun ⟨aa, _⟩ => mapActivatedAbility tr aa⟩
termination_by sizeOf e

def mapCreateOp (tr : AstTransform) (op : CreateOp) : CreateOp :=
  match op with
  | .tokens who cnt spec mods =>
    .tokens (tr.expr.mapPlayerExpr who) (tr.expr.mapValueExpr cnt)
      (mapTokenSpec tr spec) (tr.mapEnterMods mods)
  | .emblem who emb => .emblem (tr.expr.mapPlayerExpr who) (mapEmblemSpec tr emb)
  | .conjure who cnt spec dest mods shuf rev =>
    .conjure (tr.expr.mapPlayerExpr who) (tr.expr.mapValueExpr cnt) spec
      (tr.mapDestZoneSpec dest) (tr.mapEnterMods mods) shuf rev
  | .populate who => .populate (tr.expr.mapPlayerExpr who)
  | .repeatPayLifeTokens spec => .repeatPayLifeTokens (mapTokenSpec tr spec)
  | .temptingOfferTokens cnt spec mods dc =>
    .temptingOfferTokens (tr.expr.mapValueExpr cnt) (mapTokenSpec tr spec) (tr.mapEnterMods mods) dc
  | .multiTokens who counts specs mods =>
    .multiTokens (tr.expr.mapPlayerExpr who) (counts.map tr.expr.mapValueExpr)
      (specs.attach.map fun ⟨s, _⟩ => mapTokenSpec tr s) (tr.mapEnterMods mods)
  | .benthicAnomalyCopy => .benthicAnomalyCopy
  | .eachPlayerChoosesToken tokA tokB =>
    .eachPlayerChoosesToken (mapTokenSpec tr tokA) (mapTokenSpec tr tokB)
termination_by sizeOf op

def mapDelayedTriggerSpec (tr : AstTransform)
    (d : DelayedTriggerSpec) : DelayedTriggerSpec :=
  match tr.onDelayedTriggerSpec? d with
  | some custom => custom
  | none =>
    match d with
    | ⟨pattern, grouping, duration, oneShot, interveningIf?, afterCurrentTurn, effect⟩ =>
      ⟨tr.mapTriggerPattern pattern, grouping, tr.expr.mapDurationExpr duration, oneShot,
       interveningIf?.map tr.expr.mapCondition, afterCurrentTurn, mapEffect tr effect⟩
termination_by sizeOf d

def mapModalSpec (tr : AstTransform) (m : ModalSpec) : ModalSpec :=
  match m with
  | ⟨minModes, maxModes, altCountIf?, allowRepeat, chooseAtResolution, unusedThisTurn, unusedEver, chooser?, isVillainousChoice, randomUnless?, atRandom, modeCosts, pawprintBudget?, modePawprints, optional, distinctTargets, alwaysEffect?, modes⟩ =>
    ⟨tr.expr.mapValueExpr minModes,
     tr.expr.mapValueExpr maxModes,
     altCountIf?.map fun (c, lo, hi) =>
       (tr.expr.mapCondition c, tr.expr.mapValueExpr lo, tr.expr.mapValueExpr hi),
     allowRepeat, chooseAtResolution, unusedThisTurn, unusedEver,
     chooser?.map tr.expr.mapPlayerExpr,
     isVillainousChoice,
     randomUnless?.map tr.expr.mapCondition,
     atRandom,
     modeCosts.map tr.mapCostSpec,
     pawprintBudget?, modePawprints,
     optional, distinctTargets,
     match alwaysEffect? with | none => none | some ae => some (mapInstruction tr ae),
     modes.attach.map fun ⟨eff, _⟩ => mapEffect tr eff⟩
termination_by sizeOf m

def mapInstallEffectOp (tr : AstTransform) (op : InstallEffectOp) : InstallEffectOp :=
  match op with
  | .applyContinuous dur aff mod =>
    .applyContinuous (tr.expr.mapDurationExpr dur) (tr.expr.mapObjectExpr aff)
      (mapContinuousModification tr mod)
  | .applyRule dur r => .applyRule (tr.expr.mapDurationExpr dur) (tr.mapRuleModification r)
  | .applyReplacement dur spec =>
    .applyReplacement (tr.expr.mapDurationExpr dur) (mapStaticReplacementSpec tr spec)
  | .createDelayedTrigger spec => .createDelayedTrigger (mapDelayedTriggerSpec tr spec)
termination_by sizeOf op

def mapInstruction (tr : AstTransform) (instr : Instruction) : Instruction :=
  match tr.onInstr? instr with
  | some custom => custom
  | none =>
    let instr' :=
      match instr with
      | .create op => .create (mapCreateOp tr op)
      | .installEffect op => .installEffect (mapInstallEffectOp tr op)
      | .queueReflexiveTrigger ab => .queueReflexiveTrigger (mapTriggeredAbility tr ab)
      | .seq steps => .seq (steps.attach.map fun ⟨s, _⟩ => mapInstruction tr s)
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
      | .repeatWhile cond v step opt =>
        .repeatWhile (tr.expr.mapCondition cond) v (mapInstruction tr step) opt
      | .councilsDilemma optA optB v onA onB batched voters isVote secret =>
        .councilsDilemma optA optB v (mapInstruction tr onA) (mapInstruction tr onB) batched
          (tr.expr.mapPlayerFilter voters) isVote secret
      | .willOfTheCouncilChoice optA optB onA onB =>
        .willOfTheCouncilChoice optA optB (mapInstruction tr onA) (mapInstruction tr onB)
      | other => tr.mapInstructionLeaf other
    tr.onInstrPost instr'
termination_by sizeOf instr

def mapEffect (tr : AstTransform) (eff : Effect) : Effect :=
  match tr.onEffect? eff with
  | some custom => custom
  | none =>
    match eff with
    | ⟨targets, body⟩ => ⟨tr.mapTargetSpec targets, mapInstruction tr body⟩
termination_by sizeOf eff

def mapActivatedAbility (tr : AstTransform) (ab : ActivatedAbility) : ActivatedAbility :=
  match tr.onActivatedAbility? ab with
  | some custom => custom
  | none =>
    match ab with
    | ⟨cost, effect, timing, activeZones, turnLimit?, lifetimeLimit?, condition?, costReductions, tag?, anyPlayerCanActivate, opponentsOnlyCanActivate, xCantBeZero, cantBeCopied, convokeCreatures, spendOnlyChosenColor, spendManaAsAnyColor, spendOnlyColorOnX?⟩ =>
      ⟨tr.mapCostSpec cost,
       mapEffect tr effect,
       timing, activeZones, turnLimit?, lifetimeLimit?,
       condition?.map tr.expr.mapCondition,
       costReductions.map tr.mapActivationCostReduction,
       tag?.map tr.mapActivationMechanicTag,
       anyPlayerCanActivate,
       opponentsOnlyCanActivate,
       xCantBeZero,
       cantBeCopied,
       convokeCreatures,
       spendOnlyChosenColor,
       spendManaAsAnyColor,
       spendOnlyColorOnX?⟩
termination_by sizeOf ab

def mapTriggeredAbility (tr : AstTransform) (ab : TriggeredAbility) : TriggeredAbility :=
  match tr.onTriggeredAbility? ab with
  | some custom => custom
  | none =>
    match ab with
    | ⟨word, pattern, grouping, interveningIf?, activeZones, limit, effect, isBackup⟩ =>
      ⟨word,
       tr.mapTriggerPattern pattern,
       grouping,
       interveningIf?.map tr.expr.mapCondition,
       activeZones, limit,
       mapEffect tr effect,
       isBackup⟩
termination_by sizeOf ab

def mapContinuousModification (tr : AstTransform) (cm : ContinuousModification) :
    ContinuousModification :=
  let cm' :=
    match cm with
    | .grantActivated abs => .grantActivated (abs.attach.map fun ⟨ab, _⟩ => mapActivatedAbility tr ab)
    | .grantTriggered abs => .grantTriggered (abs.attach.map fun ⟨ab, _⟩ => mapTriggeredAbility tr ab)
    | .grantStatic sas => .grantStatic (sas.attach.map fun ⟨sa, _⟩ => mapStaticAbility tr sa)
    | .becomeCopyOf src mods =>
      .becomeCopyOf (tr.expr.mapObjectExpr src) (mods.attach.map fun ⟨m, _⟩ => mapCopyModification tr m)
    | .all ms => .all (ms.attach.map fun ⟨m, _⟩ => mapContinuousModification tr m)
    | other => tr.mapContinuousModificationLeaf other
  tr.onContinuousModPost cm'
termination_by sizeOf cm

def mapPlaytestStaticSpec (tr : AstTransform) (ps : PlaytestStaticSpec) : PlaytestStaticSpec :=
  match ps with
  | .secretMission objs rew =>
    .secretMission (objs.map tr.expr.mapCondition) (mapEffect tr rew)
  | .questChecklist objs rew =>
    .questChecklist (objs.map tr.mapTriggerPattern) (mapEffect tr rew)
  | .legacyOptions costs abilities =>
    .legacyOptions costs (abilities.attach.map fun ⟨ga, _⟩ => mapGrantedAbility tr ga)
  | .grantAdventureInHand pred nm mc ts eff =>
    .grantAdventureInHand (tr.expr.mapObjectPred pred) nm mc ts (mapEffect tr eff)
termination_by sizeOf ps

def mapStaticAbility (tr : AstTransform) (sa : StaticAbility) : StaticAbility :=
  match sa with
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
  | .playtest ps => .playtest (mapPlaytestStaticSpec tr ps)
termination_by sizeOf sa

end

def mapSpellAbility (tr : AstTransform) (sa : SpellAbility) : SpellAbility :=
  { effect := tr.mapEffect sa.effect
    additionalCosts := sa.additionalCosts.map tr.mapAdditionalCostSpec }

end AstTransform

/-- Shift all target-slot indices in `eff` by `+slotShift` and all `VarId` indices by `+varShift`
so two spell effects can be concatenated cleanly (e.g., fusing both halves of a split card, CR 702.102). -/
def shiftEffectSlotsAndVars (slotShift varShift : Nat) (eff : Effect) : Effect :=
  if slotShift == 0 && varShift == 0 then eff
  else
    let shiftVar (v : VarId) : VarId := ⟨v.idx + varShift⟩
    let tr : AstTransform := {
      expr := {
        onVar := shiftVar
        onObjectRef := fun
          | .target i => .target (i + slotShift)
          | r => r
        onObjectExpr := fun
          | .target i => .target (i + slotShift)
          | o => o
        onPlayerExpr := fun
          | .target i => .target (i + slotShift)
          | .targetOrController i => .targetOrController (i + slotShift)
          | p => p
      }
      onRecipientExpr := fun
        | .targetSlot i => .targetSlot (i + slotShift)
        | r => r
    }
    let shiftedSlots := eff.targets.slots.map tr.mapTargetSlot
    let shiftedCross := eff.targets.crossSlotConstraints.map fun c =>
      { c with slots := c.slots.map (· + slotShift) }
    { targets := { slots := shiftedSlots, crossSlotConstraints := shiftedCross }
      body := tr.mapInstruction eff.body }

end Mtg.Engine
