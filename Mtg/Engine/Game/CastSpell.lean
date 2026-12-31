import Mtg.Engine.Card.PrintOracle
import Mtg.Engine.Game.Trampoline

/-!
# The casting process (CR 601.2)

Entering the proposal window, `castSpell`, and announcing modes, a value
for `{X}` (CR 107.3a), targets, divided damage, and triggered-ability
targets.
-/

namespace Mtg.Engine
namespace Game

private structure CastSpellPermResolution where
  origPerm : Option PlayPermission
  isFlashbackCast : Bool
  isHarmonizeCast : Bool
  isEscapeCast : Bool
  isJumpStartCast : Bool := false
  hadFlashbackPerm : Bool
  hadHarmonizePerm : Bool
  needsGyChoice : Bool
  gyOpts : Array GyCastOption
  fbAnnounced : Bool
  fbSpec? : Option CostSpec
  harmAnnounced : Bool
  harmSpec? : Option CostSpec
  singleEscSpec? : Option CostSpec
  singleMayhemSpec? : Option CostSpec := none
  singleSelfGyExtraSpec? : Option CostSpec := none
  singleSelfGyAltSpec? : Option CostSpec := none
  singleWarpSpec? : Option CostSpec := none
  singleBlitzSpec? : Option CostSpec := none
  singleBestowSpec? : Option CostSpec := none
  singleDisturbSpec? : Option CostSpec := none
  staticGyOnceSourceId? : Option ObjectId := none
  staticGyExtraCost? : Option CostSpec := none
  grantDieExileGainLife? : Option Nat := none
  staticEnterCounter? : Option CounterKind := none
  staticEnterAddSubtype? : Option CardSubtype := none
  consumedGyRuleEffectId? : Option EffectId := none
  gyCastChoseNormalStatic : Bool := false
  staticGyEntersTapped : Bool := false
  muldrothaSlot? : Option (ObjectId × CardType) := none
  muldrothaSlotAnnounced : Bool := true
  muldrothaCandidates : Array (ObjectId × CardType) := #[]
  frontGyBlocked : Bool := false
  needsFlashbackDiscard : Bool
  discardCardPred? : Option ObjectPred := none
  altCost : Bool
  mustCastFaceDown : Bool := false
  mustCastConverted : Bool := false

@[noinline] private def validateCastSpellSpecialCosts (g : Game) (p : PlayerId)
    (card : GameObject) (rawFace kwFace : CardDef)
    (sneakAttacker beamMeUpCreature : Option ObjectId) :
    Except String (Option ManaCost × Array ManaCost × Option ManaCost) := do
  let (sneakCost, sneakCostOptions) ← match sneakAttacker with
    | none => pure (none, #[])
    | some a =>
      let costs := g.effectiveSneakCosts p card kwFace
      let some c := costs[0]? | throw s!"{rawFace.name} has no sneak cost"
      if !g.canCastForSneak p then
        throw "Sneak can be paid only during the declare blockers step on your turn"
      let some att := g.findObject? a | throw "no such object"
      if !(att.isOnBattlefield && g.isCreature att && g.controlledBy att p &&
          att.status.attacking && !att.status.blocked) then
        throw s!"{g.name att} is not an unblocked attacker you control"
      pure (some c, if costs.size > 1 then costs else #[])
  -- Explicit `.castWithBeamMeUp` selects Beam me up upfront; normal `.cast` leaves
  -- `beamMeUpCreature = none` (so `chosenBeamMeUpCost = none`), allowing Escape or
  -- other graveyard permissions on cards that also have Beam me up.
  let chosenBeamMeUpCost ← match beamMeUpCreature with
    | none => pure none
    | some cid =>
      if card.zone != .graveyard p then
        throw "Beam me up can only be paid from your graveyard (CR 702.196a)"
      if !(rawFace.types.contains .instant || rawFace.types.contains .sorcery) then
        throw s!"{rawFace.name} must be an instant or sorcery to cast with beam me up (CR 702.196a)"
      let some _ := g.effectiveBeamMeUpCost? p card
        | throw s!"{rawFace.name} has no beam me up cost"
      let some crea := g.findObject? cid | throw "no such object"
      if !(crea.isOnBattlefield && g.isCreature crea && g.controlledBy crea p) then
        throw s!"{g.name crea} is not a creature you control"
      if g.cantBeBeamedUp crea then
        throw s!"{g.name crea} can't be beamed up (CR 702.196b)"
      let some bmuSpec := g.effectiveBeamMeUpCostFor? p card (some cid)
        | throw s!"{g.name crea} can't be beamed up to cast {rawFace.name} this way (CR 702.196b)"
      pure (some bmuSpec.mana)
  return (sneakCost, sneakCostOptions, chosenBeamMeUpCost)

private structure GyCastPermCheck where
  fromGraveyard : Bool
  hadFlashbackPerm : Bool
  hadHarmonizePerm : Bool
  gyOpts : Array GyCastOption
  needsGyChoice : Bool
  isFlashbackCast : Bool
  isHarmonizeCast : Bool
  isEscapeCast : Bool
  isMayhemCast : Bool
  isJumpStartCast : Bool := false
  singleEscSpec? : Option CostSpec
  singleMayhemSpec? : Option CostSpec
  singleSelfGyExtraSpec? : Option CostSpec
  singleSelfGyAltSpec? : Option CostSpec
  singleWarpSpec? : Option CostSpec := none
  singleBlitzSpec? : Option CostSpec := none
  singleBestowSpec? : Option CostSpec := none
  singleDisturbSpec? : Option CostSpec := none
  staticGyOnceSourceId? : Option ObjectId := none
  staticGyExtraCost? : Option CostSpec := none
  grantDieExileGainLife? : Option Nat := none
  staticEnterCounter? : Option CounterKind := none
  staticEnterAddSubtype? : Option CardSubtype := none
  consumedGyRuleEffectId? : Option EffectId := none
  gyCastChoseNormalStatic : Bool := false
  staticGyEntersTapped : Bool := false
  muldrothaSlot? : Option (ObjectId × CardType) := none
  muldrothaSlotAnnounced : Bool := true
  muldrothaCandidates : Array (ObjectId × CardType) := #[]
  frontGyBlocked : Bool := false

@[noinline] private def checkPreparedSpellPermission (g : Game) (p : PlayerId)
    (card : GameObject) (allPerms : Array PlayPermission) (origPerm : Option PlayPermission) :
    Except String Unit := do
  let prepPerm :=
    origPerm <|>
      (if card.zone == .exile && allPerms.isEmpty && !g.mayCastExiledBySource p card then
        (g.playPermissionEntriesOf card.id).findSome? (fun (_, _, pm, _) =>
          if pm.prepareSource.isSome then some pm else none)
       else none)
  match prepPerm.bind (·.prepareSource) with
  | some src =>
    match g.findObject? src with
    | some perm =>
      if !perm.isOnBattlefield || !perm.status.prepared then
        throw s!"{g.name perm} is not prepared"
      if !g.controlledBy perm p then
        throw s!"Only {g.name perm}'s controller may cast this copy (ruling 744)"
    | none => throw "The prepared permanent is gone"
  | none => pure ()

@[noinline] private def checkCastSpellGraveyardPerms (g : Game) (p : PlayerId)
    (card : GameObject) (rawFace kwFace : CardDef) (asAdventure asOmen : Bool)
    (sneakCost chosenBeamMeUpCost : Option ManaCost) : Except String GyCastPermCheck := do
  let fromGraveyard := card.zone == .graveyard card.owner
  let hadFlashbackPerm := fromGraveyard && chosenBeamMeUpCost.isNone && g.flashbackUntilEot card
  let hadHarmonizePerm := fromGraveyard && chosenBeamMeUpCost.isNone && g.harmonizeUntilEot card
  let checkGyObj := if asAdventure || asOmen then { card with printed := rawFace } else card
  let hasExplicitGyPerm :=
    let perms := (g.allPlayPermissionsFor p card).filter (fun pm =>
      pm.fromGraveyard && g.playPermMatchesFace card pm (some rawFace))
    if asAdventure then perms.any (!·.fromAdventure) else perms.any (!·.asAdventureOnly)
  let hasNonOneShotStaticGy := fromGraveyard &&
    (hasExplicitGyPerm || g.controlsNonOneShotStaticPlayFromZone p checkGyObj .graveyard ||
      g.hasSelfStaticPlayFromZone p card rawFace .graveyard ||
      (g.staticPlayFromZoneExtraCost? p checkGyObj .graveyard).isSome)
  let hasStaticGy := hasNonOneShotStaticGy ||
    (fromGraveyard && (g.activeGyOneShotGrant? p checkGyObj).isSome)
  let hasStaticGySneak := fromGraveyard && g.controlsStaticPlayFromZoneAsSneak p checkGyObj .graveyard
  let hasJumpStartGy := fromGraveyard && g.canCastWithJumpStart p card rawFace
  let fbCosts :=
    if fromGraveyard && chosenBeamMeUpCost.isNone then
      g.playableFlashbackCosts card rawFace hadFlashbackPerm
    else #[]
  let harmCosts :=
    if fromGraveyard && chosenBeamMeUpCost.isNone then
      g.playableHarmonizeCosts card rawFace hadHarmonizePerm
    else #[]
  let escCosts :=
    if fromGraveyard && chosenBeamMeUpCost.isNone then
      g.playableEscapeCosts p card rawFace
    else #[]
  let gyOpts0 : Array GyCastOption :=
    if fromGraveyard && chosenBeamMeUpCost.isNone then
      if sneakCost.isNone then
        g.legalGraveyardCastOptions p card rawFace hadFlashbackPerm hadHarmonizePerm
      else if hasStaticGy then
        let o1 : Array GyCastOption := if hasNonOneShotStaticGy || hasStaticGySneak then #[.normalStatic] else #[]
        match g.activeGyOneShotGrant? p checkGyObj with
        | some (eid, ck?, sub?) => o1.push (.oneShotStatic eid ck? sub?)
        | none => o1
      else #[]
    else #[]
  let fdFace := morphCharacteristicFace kwFace.disguiseCost?.isSome
  let fdGyStaticOk :=
    fromGraveyard && !asAdventure && !asOmen &&
      sneakCost.isNone && chosenBeamMeUpCost.isNone &&
      kwFace.morphCost?.isSome && g.canCastMorphFaceDown p card
  let mtmteBackFace? := g.transformedBackFaceCardDef? card
  let mtmteGyStaticOk :=
    fromGraveyard && !asAdventure && !asOmen &&
      sneakCost.isNone && chosenBeamMeUpCost.isNone &&
      kwFace.moreThanMeetsTheEyeCost?.isSome && mtmteBackFace?.isSome &&
      g.canCastMoreThanMeetsTheEye p card
  let gyOpts : Array GyCastOption :=
    let gyOpts1 :=
      if fdGyStaticOk then
        let fdProbe := g.morphFaceDownProbe card
        let hasExplicitFdGyPerm :=
          (g.allPlayPermissionsFor p card).any fun pm =>
            pm.fromGraveyard && pm.isCleanAlt && !pm.asAdventureOnly &&
              g.playPermMatchesFace card pm (some fdFace)
        let hasNonOneShotFd :=
          hasExplicitGyPerm || hasExplicitFdGyPerm ||
            g.controlsNonOneShotStaticPlayFromZone p fdProbe .graveyard ||
            (g.staticPlayFromZoneExtraCost? p fdProbe .graveyard).isSome
        let o1 := if hasNonOneShotFd && !gyOpts0.contains .normalStatic then gyOpts0.push .normalStatic else gyOpts0
        let hasOneShotOpt := o1.any fun | .oneShotStatic .. => true | _ => false
        match g.activeGyOneShotGrant? p fdProbe with
        | some (eid, ck?, sub?) => if !hasOneShotOpt then o1.push (.oneShotStatic eid ck? sub?) else o1
        | none => o1
      else gyOpts0
    match mtmteGyStaticOk, mtmteBackFace? with
    | true, some backFace =>
      let backProbe : GameObject :=
        { card with printed := backFace, status := { card.status with transformed := true } }
      let hasExplicitBackGyPerm :=
        (g.allPlayPermissionsFor p card).any fun pm =>
          pm.fromGraveyard && pm.isCleanAlt && !pm.asAdventureOnly &&
            g.playPermMatchesFace card pm (some backFace)
      let hasNonOneShotBack :=
        hasExplicitGyPerm || hasExplicitBackGyPerm ||
          g.controlsNonOneShotStaticPlayFromZone p backProbe .graveyard ||
          (g.staticPlayFromZoneExtraCost? p backProbe .graveyard).isSome
      let o1 := if hasNonOneShotBack && !gyOpts1.contains .normalStatic then gyOpts1.push .normalStatic else gyOpts1
      let hasOneShotOpt := o1.any fun | .oneShotStatic .. => true | _ => false
      match g.activeGyOneShotGrant? p backProbe with
      | some (eid, ck?, sub?) => if !hasOneShotOpt then o1.push (.oneShotStatic eid ck? sub?) else o1
      | none => o1
    | _, _ => gyOpts1
  let frontGyBlocked :=
    fromGraveyard && chosenBeamMeUpCost.isNone && sneakCost.isNone &&
      gyOpts0.isEmpty && !gyOpts.isEmpty
  let effCheckGyObj :=
    if fdGyStaticOk && !hasNonOneShotStaticGy then g.morphFaceDownProbe card
    else match mtmteGyStaticOk && !hasNonOneShotStaticGy, mtmteBackFace? with
      | true, some backFace =>
        { card with printed := backFace, status := { card.status with transformed := true } }
      | _, _ => checkGyObj
  if fromGraveyard && sneakCost.isSome && !hasStaticGy && !hasStaticGySneak && !hasJumpStartGy then
    throw "You can't apply more than one alternative cost to a spell (CR 118.9a)"
  if fromGraveyard && chosenBeamMeUpCost.isNone && sneakCost.isNone && gyOpts.isEmpty then
    if !fbCosts.isEmpty then
      if fbCosts.any Game.flashbackRequiresDiscard && (g.discardableHandIds p).isEmpty then
        throw s!"{rawFace.name}'s flashback cost requires discarding a card"
      else
        throw s!"{rawFace.name}'s flashback cost cannot be paid (CR 702.34a)"
    else if kwFace.flashback.isSome || hadFlashbackPerm then
      throw s!"{rawFace.name}'s flashback cost is unpayable (CR 118.6 / 702.34a)"
    else if !harmCosts.isEmpty then
      throw s!"{rawFace.name}'s harmonize cost cannot be paid (CR 702.180a)"
    else if kwFace.harmonize.isSome || hadHarmonizePerm then
      throw s!"{rawFace.name}'s harmonize cost is unpayable (CR 118.6 / 702.180a)"
    else if (g.effectiveBeamMeUpCost? p card).isSome then
      throw s!"Cast {rawFace.name} from your graveyard with its beam me up cost (CR 702.196a)"
    else if hasStaticGySneak && !(g.effectiveSneakCosts p card kwFace).isEmpty then
      throw s!"Cast {rawFace.name} from your graveyard using its sneak ability"
    else if !escCosts.isEmpty then
      throw s!"{rawFace.name}'s escape cost cannot be paid (CR 702.138a)"
    else if g.hasJumpStartInGraveyardForFace p card rawFace then
      throw s!"{rawFace.name}'s jump-start ability requires discarding a card (CR 702.133a)"
    else
      throw s!"You may not cast {rawFace.name} from your graveyard"
  let allFbGy := !gyOpts.isEmpty && gyOpts.all (fun | .flashback _ => true | _ => false)
  let allHarmGy := !gyOpts.isEmpty && gyOpts.all (fun | .harmonize _ => true | _ => false)
  let singleEscSpec? : Option CostSpec :=
    match gyOpts.toList with
    | [.escape cs] => some cs
    | _ => none
  let singleMayhemSpec? : Option CostSpec :=
    match gyOpts.toList with
    | [.mayhem cs] => some cs
    | _ => none
  let singleSelfGyExtraSpec? : Option CostSpec :=
    match gyOpts.toList with
    | [.selfGraveyardExtra cs] => some cs
    | _ => none
  let singleSelfGyAltSpec? : Option CostSpec :=
    match gyOpts.toList with
    | [.selfGraveyardAlt cs] => some cs
    | _ => none
  let singleWarpSpec? : Option CostSpec :=
    match gyOpts.toList with
    | [.warp cs] => some cs
    | _ => none
  let singleBlitzSpec? : Option CostSpec :=
    match gyOpts.toList with
    | [.blitz cs] => some cs
    | _ => none
  let singleBestowSpec? : Option CostSpec :=
    match gyOpts.toList with
    | [.bestow cs] => some cs
    | _ => none
  let singleDisturbSpec? : Option CostSpec :=
    match gyOpts.toList with
    | [.disturb cs] => some cs
    | _ => none
  let singleOneShotStatic? : Option (EffectId × Option CounterKind × Option CardSubtype) :=
    match gyOpts.toList with
    | [.oneShotStatic eid ck? sub?] => some (eid, ck?, sub?)
    | _ => none
  let isSoleNormalStatic := gyOpts == #[.normalStatic]
  let staticGyEntersTapped : Bool :=
    isSoleNormalStatic &&
      !hasExplicitGyPerm && g.staticPlayFromZoneEntersTapped p effCheckGyObj .graveyard
  let staticGyExtraPair? : Option (CostSpec × Option ObjectId) :=
    if isSoleNormalStatic then
      g.staticPlayFromZoneExtraCost? p effCheckGyObj .graveyard
    else none
  let (staticGyOnceSourceId?, grantDieExileGainLife?, staticEnterCounter?,
       staticEnterAddSubtype?, consumedGyRuleEffectId?) :
      Option ObjectId × Option Nat × Option CounterKind × Option CardSubtype × Option EffectId :=
    match singleOneShotStatic? with
    | some (eid, ck?, sub?) => (none, none, ck?, sub?, some eid)
    | none =>
      if isSoleNormalStatic then
        match g.staticPlayFromZoneGrants? p effCheckGyObj .graveyard with
        | some (onceId?, gd?, ctr?) => (onceId?, gd?, ctr?, none, none)
        | none => (staticGyExtraPair?.bind Prod.snd, none, none, none, none)
      else (none, none, none, none, none)
  let staticGyExtraCost? : Option CostSpec := staticGyExtraPair?.map Prod.fst
  let muldrothaSlots : Array (ObjectId × CardType) :=
    if isSoleNormalStatic &&
        (g.staticPlayFromZoneGrants? p effCheckGyObj .graveyard).isNone &&
        staticGyExtraPair?.isNone &&
        !g.hasSelfStaticPlayFromZone p card rawFace .graveyard then
      g.availableMuldrothaSlotsFor p effCheckGyObj (g.types effCheckGyObj)
    else #[]
  let hasBestow := kwFace.keywords.any fun | .bestow _ => true | _ => false
  let (muldrothaSlot?, muldrothaSlotAnnounced, muldrothaCandidates) :
      Option (ObjectId × CardType) × Bool × Array (ObjectId × CardType) :=
    if muldrothaSlots.isEmpty then (none, true, #[])
    else if muldrothaSlots.size == 1 && !hasBestow then (muldrothaSlots[0]?, true, #[])
    else (none, false, muldrothaSlots)
  let singleJumpStart := gyOpts == #[.jumpStart]
  let isJumpStartCast :=
    singleJumpStart ||
      (fromGraveyard && sneakCost.isSome && !hasStaticGy && !hasStaticGySneak && hasJumpStartGy)
  let needsGyChoice :=
    !gyOpts.isEmpty && !allFbGy && !allHarmGy && !isSoleNormalStatic &&
      singleOneShotStatic?.isNone && !singleJumpStart &&
      singleEscSpec?.isNone && singleMayhemSpec?.isNone &&
      singleSelfGyExtraSpec?.isNone && singleSelfGyAltSpec?.isNone &&
      singleWarpSpec?.isNone && singleBlitzSpec?.isNone && singleBestowSpec?.isNone && singleDisturbSpec?.isNone
  return {
    fromGraveyard, hadFlashbackPerm, hadHarmonizePerm, gyOpts, needsGyChoice,
    isFlashbackCast := allFbGy,
    isHarmonizeCast := allHarmGy,
    isEscapeCast := singleEscSpec?.isSome,
    isMayhemCast := singleMayhemSpec?.isSome,
    isJumpStartCast,
    singleEscSpec?, singleMayhemSpec?, singleSelfGyExtraSpec?, singleSelfGyAltSpec?, singleWarpSpec?, singleBlitzSpec?, singleBestowSpec?, singleDisturbSpec?,
    staticGyOnceSourceId?, staticGyExtraCost?, grantDieExileGainLife?, staticEnterCounter?,
    staticEnterAddSubtype?, consumedGyRuleEffectId?, gyCastChoseNormalStatic := isSoleNormalStatic,
    staticGyEntersTapped,
    muldrothaSlot?, muldrothaSlotAnnounced, muldrothaCandidates,
    frontGyBlocked
  }

@[noinline] private def resolveCastSpellPermissions (g : Game) (p : PlayerId)
    (card : GameObject) (rawFace kwFace : CardDef) (asAdventure asOmen : Bool)
    (sneakAttacker : Option ObjectId) (sneakCost chosenBeamMeUpCost : Option ManaCost) :
    Except String CastSpellPermResolution := do
  let allPerms := g.allPlayPermissionsFor p card
  let fdFace := morphCharacteristicFace kwFace.disguiseCost?.isSome
  let cleanPerms := allPerms.filter fun pm =>
    pm.isCleanAlt && !pm.asAdventureOnly && g.playPermMatchesFace card pm (some fdFace)
  let origPerm : Option PlayPermission :=
    g.selectPlayPermission? p card {
      face? := some rawFace
      asAdventure
      asOmen
      preferNonAlt := sneakCost.isSome
      baseTimingOk? := if sneakCost.isSome then some true else none
      timingMode := .preferLegal
    }
  checkPreparedSpellPermission g p card allPerms origPerm
  let gy ← checkCastSpellGraveyardPerms g p card rawFace kwFace asAdventure asOmen sneakCost chosenBeamMeUpCost
  if (sneakCost.isSome || chosenBeamMeUpCost.isSome) &&
      ((sneakCost.isSome && chosenBeamMeUpCost.isSome) || gy.isFlashbackCast || gy.isHarmonizeCast ||
        gy.isEscapeCast || gy.isMayhemCast ||
        gy.singleWarpSpec?.isSome || gy.singleBlitzSpec?.isSome || gy.singleBestowSpec?.isSome ||
        (origPerm.any (fun pm => pm.withoutManaCost || pm.payLifeEqualManaValue || pm.foretellCost?.isSome || pm.waterbendManaValue || pm.altCost?.isSome) &&
          !g.mayCastExiledBySource p card)) then
    throw "You can't apply more than one alternative cost to a spell (CR 118.9a)"
  let origPerm :=
    if sneakCost.isSome &&
        origPerm.any (fun pm => pm.withoutManaCost || pm.payLifeEqualManaValue || pm.foretellCost?.isSome || pm.waterbendManaValue || pm.altCost?.isSome) &&
        g.mayCastExiledBySource p card then
      g.exiledBySourcePlayPermission? p card
    else origPerm
  let morphPermOk :=
    allPerms.isEmpty || !cleanPerms.isEmpty || g.mayCastExiledBySource p card
  let morphCandidateOk :=
    !asAdventure && !asOmen && sneakCost.isNone && chosenBeamMeUpCost.isNone &&
      !gy.isFlashbackCast && !gy.isHarmonizeCast && !gy.isEscapeCast && !gy.isMayhemCast && morphPermOk &&
      kwFace.morphCost?.isSome && g.canCastMorphFaceDown p card
  let mtmteBackFace? := g.transformedBackFaceCardDef? card
  let mtmteCleanPerms : Array PlayPermission :=
    match mtmteBackFace? with
    | some bf =>
      allPerms.filter fun (pm : PlayPermission) =>
        pm.isCleanAlt && !pm.asAdventureOnly && g.playPermMatchesFace card pm (some bf)
    | none => #[]
  let mtmtePermOk :=
    allPerms.isEmpty || !mtmteCleanPerms.isEmpty || g.mayCastExiledBySource p card
  let mtmteCandidateOk :=
    !asAdventure && !asOmen && !card.status.transformed &&
      sneakCost.isNone && chosenBeamMeUpCost.isNone &&
      !gy.isFlashbackCast && !gy.isHarmonizeCast && !gy.isEscapeCast && !gy.isMayhemCast &&
      mtmtePermOk && kwFace.moreThanMeetsTheEyeCost?.isSome && mtmteBackFace?.isSome &&
      g.canCastMoreThanMeetsTheEye p card
  let frontExileBlocked : Bool :=
    card.zone == .exile && origPerm.isNone &&
      !g.hasSelfStaticPlayFromZone p card rawFace .exile
  let frontLibraryBlocked : Bool :=
    card.zone == .library p && origPerm.isNone &&
      !(rawFace.isCreature && g.controlsCastCreaturesFromTop p) &&
      !g.controlsStaticPlayFromZone p { card with printed := rawFace } .library
  let frontZoneBlocked : Bool :=
    frontExileBlocked || frontLibraryBlocked || gy.frontGyBlocked
  let frontInvalid : Bool :=
    frontZoneBlocked ||
      !(g.validateFrontFaceCast p card rawFace (sneakCost := sneakCost)
          (sneakAttacker := sneakAttacker) (origPermOverride := origPerm)).isOk
  let morphPerm? : Option PlayPermission :=
    if morphCandidateOk && frontInvalid then
      g.selectPlayPermission? p card {
        face? := some fdFace
        cleanOnly := true
        timingMode := .requireLegal
      }
    else none
  let useMorphPerm : Bool :=
    morphCandidateOk && frontInvalid &&
      (origPerm.isNone || (origPerm.bind (·.prepareSource)).isSome || morphPerm?.isSome)
  let mtmtePerm? : Option PlayPermission :=
    if !useMorphPerm && mtmteCandidateOk && frontInvalid then
      mtmteBackFace?.bind fun bf =>
        g.selectPlayPermission? p card {
          face? := some bf
          cleanOnly := true
          timingMode := .requireLegal
        }
    else none
  let useMtmtePerm : Bool :=
    !useMorphPerm && mtmteCandidateOk && frontInvalid &&
      (origPerm.isNone || (origPerm.bind (·.prepareSource)).isSome || mtmtePerm?.isSome)
  let origPerm :=
    if useMorphPerm then morphPerm?
    else if useMtmtePerm then mtmtePerm?
    else origPerm
  let altCost :=
    sneakCost.isSome || chosenBeamMeUpCost.isSome || gy.isFlashbackCast || gy.isHarmonizeCast ||
      gy.isEscapeCast || gy.isMayhemCast ||
      gy.singleSelfGyAltSpec?.isSome || gy.singleWarpSpec?.isSome || gy.singleBlitzSpec?.isSome || gy.singleBestowSpec?.isSome || gy.singleDisturbSpec?.isSome ||
      origPerm.any (fun pm => pm.withoutManaCost || pm.payLifeEqualManaValue || pm.foretellCost?.isSome || pm.waterbendManaValue || pm.altCost?.isSome)
  let hasMorphChoice :=
    morphCandidateOk && (origPerm.bind (·.prepareSource)).isNone
  let hasMtmteChoice :=
    mtmteCandidateOk && (origPerm.bind (·.prepareSource)).isNone
  if card.zone == .exile && origPerm.isNone &&
      !g.hasSelfStaticPlayFromZone p card rawFace .exile then
    throw "You may not play that card from exile"
  if card.zone == .library p && origPerm.isNone &&
      !(g.libraryTopPlayPermissionsFor p card).isEmpty &&
      !(rawFace.isCreature && g.controlsCastCreaturesFromTop p) &&
      !g.controlsStaticPlayFromZone p { card with printed := rawFace } .library &&
      (!hasMorphChoice ||
        !(g.controlsCastCreaturesFromTop p ||
          g.controlsStaticPlayFromZone p (g.morphFaceDownProbe card) .library)) &&
      (!hasMtmteChoice ||
        !(mtmteBackFace?.any fun bf =>
          (bf.isCreature && g.controlsCastCreaturesFromTop p) ||
            g.controlsStaticPlayFromZone p { card with printed := bf, status := { card.status with transformed := true } } .library)) then
    throw "You may not play that card from your library"
  let mustCastFaceDown : Bool :=
    hasMorphChoice && !hasMtmteChoice &&
      (frontZoneBlocked ||
        (useMorphPerm && origPerm.any (fun pm => !g.playPermMatchesFace card pm (some rawFace))))
  let mustCastConverted : Bool :=
    hasMtmteChoice && !hasMorphChoice &&
      (frontZoneBlocked ||
        (useMtmtePerm && origPerm.any (fun pm => !g.playPermMatchesFace card pm (some rawFace))))
  if !hasMorphChoice && !hasMtmteChoice then
    let valFace :=
      if gy.singleDisturbSpec?.isSome then (g.transformedBackFaceCardDef? card).getD rawFace
      else rawFace
    let valCard :=
      if gy.singleDisturbSpec?.isSome then { card with printed := valFace, status := { card.status with transformed := true } }
      else if gy.singleBestowSpec?.isSome then { card with status := { card.status with bestowed := true } }
      else card
    let allowCleanAlt :=
      !altCost && (origPerm.bind (·.prepareSource)).isNone && !asAdventure && !asOmen
    g.validateFrontFaceCast p valCard valFace (sneakCost := sneakCost)
      (sneakAttacker := sneakAttacker) (origPermOverride := origPerm)
      (allowCleanAlt? := some allowCleanAlt)
  let fbOnly := gy.gyOpts.filterMap (fun | .flashback cs => some cs | _ => none)
  let (fbAnnounced, fbSpec?, needsFlashbackDiscard, discardCardPred?) :
      Bool × Option CostSpec × Bool × Option ObjectPred :=
    if !gy.isFlashbackCast then
      let needsSelfExtraDisc := gy.singleSelfGyExtraSpec?.any fun cs =>
        isSimpleSelfGyExtraCost cs && cs.items.any fun | .discard .. => true | _ => false
      let discPred? := gy.singleSelfGyExtraSpec?.bind fun cs =>
        if isSimpleSelfGyExtraCost cs then discardPredOfCostSpec? cs else none
      (true, none, needsSelfExtraDisc, discPred?)
    else if h1 : fbOnly.size = 1 then
      let cs := fbOnly[0]'(by omega)
      (true, some cs, Game.flashbackRequiresDiscard cs, discardPredOfCostSpec? cs)
    else
      (false, none, false, none)
  let harmOnly := gy.gyOpts.filterMap (fun | .harmonize cs => some cs | _ => none)
  let (harmAnnounced, harmSpec?) : Bool × Option CostSpec :=
    if !gy.isHarmonizeCast then (true, none)
    else if h1 : harmOnly.size = 1 then (true, some (harmOnly[0]'(by omega)))
    else (false, none)
  return {
    origPerm,
    isFlashbackCast := gy.isFlashbackCast,
    isHarmonizeCast := gy.isHarmonizeCast,
    isEscapeCast := gy.isEscapeCast,
    isJumpStartCast := gy.isJumpStartCast,
    hadFlashbackPerm := gy.hadFlashbackPerm,
    hadHarmonizePerm := gy.hadHarmonizePerm,
    needsGyChoice := gy.needsGyChoice,
    gyOpts := gy.gyOpts,
    fbAnnounced, fbSpec?,
    harmAnnounced, harmSpec?,
    singleEscSpec? := gy.singleEscSpec?,
    singleMayhemSpec? := gy.singleMayhemSpec?,
    singleSelfGyExtraSpec? := gy.singleSelfGyExtraSpec?,
    singleSelfGyAltSpec? := gy.singleSelfGyAltSpec?,
    singleWarpSpec? := gy.singleWarpSpec?,
    singleBlitzSpec? := gy.singleBlitzSpec?,
    singleBestowSpec? := gy.singleBestowSpec?,
    singleDisturbSpec? := gy.singleDisturbSpec?,
    staticGyOnceSourceId? := gy.staticGyOnceSourceId?,
    staticGyExtraCost? := gy.staticGyExtraCost?,
    grantDieExileGainLife? := gy.grantDieExileGainLife?,
    staticEnterCounter? := gy.staticEnterCounter?,
    staticEnterAddSubtype? := gy.staticEnterAddSubtype?,
    consumedGyRuleEffectId? := gy.consumedGyRuleEffectId?,
    gyCastChoseNormalStatic := gy.gyCastChoseNormalStatic,
    staticGyEntersTapped := gy.staticGyEntersTapped,
    muldrothaSlot? := gy.muldrothaSlot?,
    muldrothaSlotAnnounced := gy.muldrothaSlotAnnounced,
    muldrothaCandidates := gy.muldrothaCandidates,
    needsFlashbackDiscard, discardCardPred?, altCost, mustCastFaceDown, mustCastConverted
  }

def castSpell (g : Game) (p : PlayerId) (id : ObjectId) (asAdventure : Bool := false)
    (sneakAttacker : Option ObjectId := none)
    (beamMeUpCreature : Option ObjectId := none)
    (asBackFace : Bool := false)
    (asSplitRight : Bool := false)
    (asFused : Bool := false)
    (asOmen : Bool := false)
    (asPrototyped : Bool := false) : Except String Game := do
  if !g.hasPriority p then
    throw "You don't have priority"
  if g.cantCastSpellsThisTurn p then
    throw "You can't cast spells this turn (CR 101.2)"
  if g.splitSecondOnStack then
    throw "A spell with split second is on the stack (CR 702.61a)"
  if g.combatLocksNonManaAbilities then
    throw "During combat, players can't cast spells (Yuriko, Blade of the Mighty)"
  if g.opponentsCantCastOnActiveTurn p then
    throw "Opponents can't cast spells during that player's turn"
  let modeFlags := (if asAdventure then 1 else 0) + (if asOmen then 1 else 0) +
    (if asBackFace then 1 else 0) + (if asSplitRight then 1 else 0) + (if asFused then 1 else 0) +
    (if asPrototyped then 1 else 0)
  if modeFlags > 1 then
    throw "Cannot combine multiple face/split cast modes"
  let some card := g.findObject? id | throw "no such object"
  if g.cantCastCardFromZone p card then
    throw "You can't cast spells from that zone (CR 101.2)"
  if !g.mayPlay p card then
    throw (g.playZoneError p card)
  let bc := g.playBaseCard card
  let cardName := bc.name
  if asAdventure then
    if bc.adventure.isNone then
      throw s!"{cardName} has no Adventure"
    if g.adventureExileForbidsRecast card (some p) then
      throw "You may not cast that card as an Adventure this way (CR 716.3d)"
  else
    if asOmen && bc.omenFace.isNone then
      throw s!"{cardName} has no Omen"
    let pPerms := g.playPermissionsFor p card
    if !pPerms.isEmpty && pPerms.all (·.asAdventureOnly) && !g.mayCastExiledBySource p card &&
        card.zone != .hand p then
      throw "You may cast that card only as an Adventure (CR 716.3)"
  let backFace? : Option CardDef ←
    if asBackFace then
      match g.modalBackFaceCardDef? card with
      | some bf => pure (some bf)
      | none => throw s!"{cardName} has no castable back face (CR 712.8b)"
    else pure none
  let splitOverride? : Option CardDef ←
    if asFused then
      if card.zone != .hand p then
        throw "You may cast both halves of a card with fuse only from your hand (CR 702.102a)"
      match fusedCardDef? bc with
      | some ff => pure (some ff)
      | none => throw s!"{cardName} does not have fuse (CR 702.102)"
    else if asSplitRight then
      match bc.rightSplitCardDef? with
      | some rf => pure (some rf)
      | none => throw s!"{cardName} is not a split card (CR 709)"
    else if !asAdventure && !asOmen && !asBackFace && bc.isSplitCard then
      pure (some bc.leftSplitCardDef)
    else pure none
  let protoFace? : Option CardDef ←
    if asPrototyped then
      match bc.prototypeSpec? with
      | some (mc, pw, tw) => pure (some (bc.prototypedCardDef mc pw tw))
      | none => throw s!"{cardName} does not have prototype (CR 702.160a)"
    else pure none
  let isSplitCast := splitOverride?.isSome
  let rawFace :=
    match asAdventure, bc.adventure, asOmen, bc.omenFace, backFace?, splitOverride?, protoFace? with
    | true, some adv, _, _, _, _, _ => adv.toCardDef
    | _, _, true, some om, _, _, _ => om.toCardDef
    | _, _, _, _, some bf, _, _ => bf
    | _, _, _, _, _, some sf, _ => sf
    | _, _, _, _, _, _, some pf => pf
    | _, _, _, _, _, _, _ => bc
  let evalCard :=
    match backFace?, splitOverride?, protoFace? with
    | some bf, _, _ => { card with printed := bf, status := { card.status with transformed := true } }
    | none, some sf, _ => { card with printed := sf }
    | none, none, some pf => { card with printed := pf, unprototypedCard := some bc }
    | none, none, none => card
  let unmaskedCard := unmaskExiledForPlay card
  let evalUnmasked := unmaskExiledForPlay evalCard
  let grantedSpellKws :=
    g.staticSpellKeywordGrants p evalUnmasked ++ g.matchingNextSpellKeywords p evalUnmasked
  let kwFace :=
    if asAdventure || asOmen || asBackFace || isSplitCast || asPrototyped then
      { rawFace with keywords := KeywordAbility.merge rawFace.keywords grantedSpellKws }
    else { bc with keywords := KeywordAbility.merge (g.currentKeywords unmaskedCard) grantedSpellKws }
  let pName := g.playerName p
  let (sneakCost, sneakCostOptions, chosenBeamMeUpCost) ←
    validateCastSpellSpecialCosts g p evalCard rawFace kwFace sneakAttacker beamMeUpCreature
  let res ←
    resolveCastSpellPermissions g p evalCard rawFace kwFace asAdventure asOmen sneakAttacker sneakCost chosenBeamMeUpCost
  let flashExtraCost? := g.spellFlashExtraCost? p evalCard rawFace
  let flashAltOnly? := g.spellFlashAltCostOnly? p evalCard rawFace
  let flashSacrificeAtCleanup := g.spellFlashSacrificeAtNextCleanup p evalCard rawFace
  let offeringRequiredForFlash := g.spellRequiresOfferingForFlash p evalCard rawFace
  let fromTop :=
    card.zone == .library p && ((g.findPlayer? p).bind (·.library.back?)) == some id
  let libGrant? :=
    if fromTop then
      let checkLibObj := if asAdventure || asOmen || asBackFace || isSplitCast then { evalCard with printed := rawFace } else evalCard
      g.staticPlayFromZoneGrants? p checkLibObj .library
    else none
  let staticGrantHaste :=
    if fromTop then
      let checkLibObj := if asAdventure || asOmen || asBackFace || isSplitCast then { evalCard with printed := rawFace } else evalCard
      g.staticPlayFromZoneGrantsHaste p checkLibObj .library
    else if card.zone == .graveyard card.owner && res.gyOpts == #[.normalStatic] && res.origPerm.isNone then
      let checkGyObj := if asAdventure || asOmen || asBackFace || isSplitCast then { evalCard with printed := rawFace } else evalCard
      let checkGyObj :=
        if !asAdventure && !asOmen && !asBackFace && !isSplitCast &&
            !g.controlsNonOneShotStaticPlayFromZone p checkGyObj .graveyard &&
            (g.staticPlayFromZoneExtraCost? p checkGyObj .graveyard).isNone &&
            !g.hasSelfStaticPlayFromZone p card rawFace .graveyard &&
            kwFace.morphCost?.isSome && g.canPlayFaceDownFromOrigin p evalCard then
          g.morphFaceDownProbe evalCard
        else checkGyObj
      g.staticPlayFromZoneGrantsHaste p checkGyObj .graveyard
    else false
  let staticGyOnceSourceId? :=
    (res.staticGyOnceSourceId?.orElse fun _ => libGrant?.bind (·.1)).orElse fun _ =>
      res.origPerm.bind (·.onceSourceId?)
  let grantDieExileGainLife? := res.grantDieExileGainLife?.orElse fun _ => libGrant?.bind (·.2.1)
  let staticEnterCounter? := res.staticEnterCounter?.orElse fun _ => libGrant?.bind (·.2.2)
  let prepSrc := res.origPerm.bind (·.prepareSource)
  let way : CastWay :=
    if prepSrc.isSome then .alternative "prepare"
    else if asAdventure then .alternative "adventure"
    else if sneakAttacker.isSome then .alternative "sneak"
    else if beamMeUpCreature.isSome then .alternative "beam me up"
    else if res.isFlashbackCast then .alternative "flashback"
    else if res.isHarmonizeCast then .alternative "harmonize"
    else if res.isEscapeCast then .alternative "escape"
    else if res.singleMayhemSpec?.isSome then .alternative "mayhem"
    else if res.singleWarpSpec?.isSome then .alternative "warp"
    else if res.singleBlitzSpec?.isSome then .alternative "blitz"
    else if res.singleBestowSpec?.isSome then .alternative "bestow"
    else if res.singleDisturbSpec?.isSome then .alternative "disturb"
    else if res.singleSelfGyAltSpec?.isSome then .alternative "graveyard"
    else if res.origPerm.any (·.foretellCost?.isSome) then .alternative "foretell"
    else if res.origPerm.isSome then .alternative "permission"
    else .normal
  let effOrigPerm : Option PlayPermission :=
    res.origPerm.orElse fun _ =>
      (res.staticGyExtraCost?.orElse fun _ =>
        res.singleSelfGyExtraSpec?.filter (!isSimpleSelfGyExtraCost ·)).map fun ec =>
        { player := p, landsAllowed := false, extraCost? := some ec }
  let isDisturbDirect := res.singleDisturbSpec?.isSome
  let disturbBackFace? := if isDisturbDirect then g.transformedBackFaceCardDef? card else none
  let baseChosenAltCast : Option AlternativeCastChoice :=
    if res.isEscapeCast then some .escape
    else if res.singleMayhemSpec?.isSome then some .mayhem
    else if res.singleWarpSpec?.isSome then some .warp
    else if res.singleBlitzSpec?.isSome then some .blitz
    else if res.singleBestowSpec?.isSome then some .bestow
    else if res.singleDisturbSpec?.isSome then some .disturb
    else if res.singleSelfGyAltSpec?.isSome then some .costSpec
    else none
  let baseAltCostSpec? : Option CostSpec :=
    res.singleEscSpec?.orElse (fun _ => res.singleMayhemSpec?.orElse (fun _ => res.singleWarpSpec?.orElse (fun _ => res.singleBlitzSpec?.orElse (fun _ => res.singleBestowSpec?.orElse (fun _ => res.singleDisturbSpec?.orElse (fun _ => res.singleSelfGyAltSpec?))))))
  let useFlashAlt := baseChosenAltCast.isNone && !res.altCost && flashAltOnly?.isSome
  let chosenAltCast := if useFlashAlt then some .costSpec else baseChosenAltCast
  let altCostSpec? := if useFlashAlt then flashAltOnly?.map Prod.fst else baseAltCostSpec?
  let altCostAnnounced := baseChosenAltCast.isSome || useFlashAlt
  let staticGyOnceSourceId? :=
    if useFlashAlt then staticGyOnceSourceId?.orElse (fun _ => flashAltOnly?.bind Prod.snd)
    else staticGyOnceSourceId?
  let permMaxMv? : Option Nat :=
    match effOrigPerm.bind (·.maxManaValue?), effOrigPerm.bind (·.maxManaValueExclusive?) with
    | some a, some b => some (min a (b - 1))
    | some a, none => some a
    | none, some b => some (b - 1)
    | none, none => none
  let (g', _) ← g.beginSpellProposal {
    caster := p
    card
    origPerm := effOrigPerm
    way
    isCopy := if prepSrc.isSome then some true else none
    overridePrinted :=
      if let some dbf := disturbBackFace? then some dbf
      else if asAdventure || asOmen || asBackFace || isSplitCast || asPrototyped then some rawFace
      else none
    adventurerCard := if asAdventure || asOmen || isSplitCast then some card.printed else none
    asBackFace := asBackFace || isDisturbDirect
    unprototypedCard := if asPrototyped then some bc else none
    asPrototyped
    moveCause := some (.gameRule .spellCast)
    grantPriorityOnComplete := true
    resolutionCast := false
    isFlashbackCast := res.isFlashbackCast
    hadFlashbackPerm := res.hadFlashbackPerm
    isHarmonizeCast := res.isHarmonizeCast
    hadHarmonizePerm := res.hadHarmonizePerm
    isJumpStartCast := res.isJumpStartCast
    gyCastAnnounced := !res.needsGyChoice
    gyCastOptions := if res.needsGyChoice then res.gyOpts else #[]
    flashbackCostAnnounced := res.fbAnnounced
    flashbackCostSpec? := res.fbSpec?
    harmonizeCostAnnounced := res.harmAnnounced
    harmonizeCostSpec? := res.harmSpec?
    flashExtraCost?
    flashSacrificeAtCleanup
    offeringRequiredForFlash
    chosenAltCast
    altCostAnnounced
    altCostSpec?
    fromTop
    sneakAttacker
    sneakCost
    sneakCostAnnounced := sneakCostOptions.size ≤ 1
    sneakCostOptions
    beamMeUpCreature
    beamMeUpCost := chosenBeamMeUpCost
    needsDiscardCard := res.needsFlashbackDiscard
    needsJumpStartDiscard := res.isJumpStartCast
    discardCardPred? := res.discardCardPred?
    staticGyOnceSourceId?
    grantDieExileGainLife?
    staticEnterCounter?
    staticEnterAddSubtype? := res.staticEnterAddSubtype?
    consumedGyRuleEffectId? := res.consumedGyRuleEffectId?
    gyCastChoseNormalStatic := res.gyCastChoseNormalStatic
    permEntersTapped := res.staticGyEntersTapped || effOrigPerm.any (·.entersTapped)
    staticGrantHaste
    grantCreatureHasteAndEndStepSacrifice := effOrigPerm.any (·.grantCreatureHasteAndEndStepSacrifice)
    mustCastFaceDown := res.mustCastFaceDown
    mustCastConverted := res.mustCastConverted
    maxCastManaValue? := permMaxMv?
    muldrothaSlot? := res.muldrothaSlot?
    muldrothaSlotAnnounced := res.muldrothaSlotAnnounced
    muldrothaCandidates := res.muldrothaCandidates
    alternativeCost := res.altCost || useFlashAlt
    payLifeWhenPerm := true
    beginCastingLog? := some s!"{pName} begins casting {rawFace.name}"
    drainResCast := true
  }
  return g'

/-- Announce the chosen mode for a modal spell or activated ability
(CR 601.2b / 700.2). -/
def announceMode (g : Game) (p : PlayerId) (mode : Nat) : Except String Game := do
  match g.pending with
  | .chooseMode caster =>
    if caster != p then
      throw s!"Only {g.playerName caster} may choose a mode (CR 601.2b)"
    let some prop := g.proposedSpell
      | throw "No spell or ability is waiting for a mode (CR 601.2b)"
    match prop.kind with
    | .activatedAbility =>
      let some rawChosen := prop.abilityModes[mode]?
        | throw "No such mode (CR 601.2b)"
      let some _obj := g.findObject? prop.spellId | throw "The ability left the stack"
      if !g.sourceStillPayable prop then
        return (← g.reverseProposedSpell? (resumeContinuation := true))
      let chosen := g.expandEachOpponentEffect p rawChosen (some prop.spellId) (sourceId := prop.sourceId)
      if !g.modeIsChoosable p chosen prop.sourceId (stackSelfId := some prop.spellId) then
        throw "That mode requires a target (CR 700.2a)"
      let g := g.record (GameEvent.announced g.turnNumber prop.spellId (modes := #[mode]))
      let g := g.record (GameEvent.facedDilemma g.turnNumber p (source? := prop.sourceId))
      let g := g.changeObject prop.spellId (.abilityEffect (some chosen))
      let nextOverride :=
        if chosen.targetSpec != rawChosen.targetSpec then some chosen.targetSpec else none
      let g :=
        if prop.targetSpecOverride != nextOverride then
          g.change (.proposedSpell (some { prop with targetSpecOverride := nextOverride }))
        else g
      let g := g.logMsg
        s!"{g.playerName p} chooses a mode: {rawChosen.toNotation} (CR 601.2b)"
      if chosen.requiresTarget then
        let (pend, msg) :=
          match g.findObject? prop.spellId with
          | some spObj => g.nextTargetPromptFor spObj p
          | none => (.chooseTargets p, s!"{g.playerName p} must choose a target (CR 601.2c)")
        let g := g.change (.pending pend)
        return g.logMsg msg
      return g.afterTargetsChosen
    | .spell =>
      let some spell := g.findObject? prop.spellId | throw "The spell left the stack"
      let face := g.baseCard spell
      if !face.isModal then
        throw "That spell is not modal (CR 700.2)"
      let effModes := g.evalSpellModes p spell
      let some effect := effModes[mode]? | throw "No such mode (CR 700.2)"
      if !g.sourceStillPayable prop then
        return (← g.reverseProposedSpell? (resumeContinuation := true))
      if !g.modeIsChoosable p effect (some spell.id) then
        throw "That mode has no legal target (CR 700.2a)"
      let chosen := g.chosenModesOf spell
      let ms? := face.modalSpec?
      let allowRepeat := ms?.any (·.allowRepeat)
      if !allowRepeat && chosen.contains mode then
        throw "That mode was already chosen (CR 700.2)"
      let pawCostOf (idx : Nat) : Nat := (ms?.bind (·.modePawprints[idx]?)).getD 1
      let pawSpent0 : Nat := chosen.foldl (fun acc m => acc + pawCostOf m) 0
      if let some budget := ms?.bind (·.pawprintBudget?) then
        if pawSpent0 + pawCostOf mode > budget then
          throw s!"Not enough pawprints left for mode {mode + 1} (CR 700.2i)"
      if !chosen.isEmpty then
        let escSpecs := g.proposalEscalateCosts prop spell
        if let some tapPred := soleEscalateTapPred? escSpecs then
          let env : EvalEnv := { controller := p, sourceId := some spell.id }
          let untapped := (g.permanentsOf p).filter fun perm =>
            !perm.status.tapped && EvalExpr.evalObjectPred g env (.live perm) tapPred
          if untapped.size < chosen.size then
            throw s!"Not enough untapped permanents to pay escalate for {chosen.size + 1} modes (CR 702.120a)"
        else if let some discPred? := soleEscalateDiscardPred? escSpecs then
          let handCands := g.discardableHandIdsMatching p discPred? (some spell.id)
          if handCands.size < chosen.size then
            throw s!"Not enough cards in hand to discard for escalate ({chosen.size + 1} modes, CR 702.120a)"
      let g := if chosen.isEmpty then g.setProposedMode mode else g.addProposedExtraMode mode
      -- CR 700.17: facing a dilemma occurs once per modal spell/ability when one or more modes are chosen.
      let g := if chosen.isEmpty then g.record (GameEvent.facedDilemma g.turnNumber p (source? := some spell.id)) else g
      let g := g.logMsg
        s!"{g.playerName p} chooses mode {mode + 1} ({effect.toNotation}) (CR 601.2b)"
      let chosen := chosen.push mode
      let pawSpent := pawSpent0 + pawCostOf mode
      let pawCanPick (i : Nat) : Bool :=
        match ms?.bind (·.pawprintBudget?) with
        | none => true
        | some budget => pawSpent + pawCostOf i <= budget
      let more := (List.range effModes.size).any (fun i =>
        (allowRepeat || !chosen.contains i) && pawCanPick i &&
          (effModes[i]?).any (fun m => g.modeIsChoosable p m (some spell.id)))
      let minModes := g.minModesFor p face
      let maxModes := g.maxModesFor p face
      let underBudget :=
        match ms?.bind (·.pawprintBudget?) with
        | none => chosen.size < maxModes
        | some budget => pawSpent < budget
      if underBudget && more then
        let g := g.change (.pending (.chooseMode p))
        let promptMsg :=
          if chosen.size < minModes then
            s!"{g.playerName p} must choose another mode (CR 700.2)"
          else
            s!"{g.playerName p} may choose another mode, or decline (CR 700.2)"
        return g.logMsg promptMsg
      if chosen.size < minModes then
        return (← g.reverseProposedSpell? (resumeContinuation := true))
      return g.afterModesChosen p
    | .turnFaceUp | .unlockDoor _ => throw "Not time to choose a mode (CR 601.2b)"
  | _ => throw "Not time to choose a mode (CR 601.2b)"

/-- Announce the value of `{X}` for a proposed spell or ability
(CR 107.3a / 601.2b). Substitutes `{X}` into the locked-in cost and
continues the proposal window. -/
def announceX (g : Game) (p : PlayerId) (x : Nat) : Except String Game := do
  match g.pending with
  | .chooseX caster =>
    if caster != p then
      throw s!"Only {g.playerName caster} may choose a value for X (CR 601.2b)"
    let some prop := g.proposedSpell
      | throw "No spell or ability is waiting for X (CR 601.2b)"
    let some obj := g.findObject? prop.spellId
      | throw "The spell or ability left the stack"
    if !g.sourceStillPayable prop then
      return (← g.reverseProposedSpell? (resumeContinuation := true))
    if prop.kind == .spell then
      if let some mx := prop.maxCastManaValue? then
        let stackFace := g.baseCard obj
        if (stackFace.manaCost.substituteX x).manaValue > mx then
          throw s!"The resulting spell's mana value can't exceed {mx} (CR 701.57a)"
      if let some maxX := g.maxXForSpell? p obj then
        if x > maxX then
          throw s!"X can't be greater than {maxX} ({g.name obj})"
      if prop.original.zone == .library p && !g.isCreature obj &&
          (g.libraryTopPlayPermissionsFor p prop.original).isEmpty &&
          !g.controlsStaticPlayFromZone p { obj with chosenX := some x } .library then
        throw s!"{g.name obj} can't be cast from the top of your library with X = {x}"
    if prop.kind == .spell && prop.kicked && x == 0 &&
        (g.proposedSpellKeywords prop obj).any (fun | .kicker _ true => true | _ => false) then
      throw "X can't be 0"
    if prop.kind == .activatedAbility && prop.activation.any (·.xCantBeZero) && x == 0 then
      throw "X can't be 0"
    let hasPayXLife : Bool :=
      prop.kind == .spell &&
        (g.baseCard obj).additionalCosts.any fun ac =>
          !ac.optional && ac.cost.items.any fun | .payLife .chosenX => true | _ => false
    let entLifeX : Nat :=
      if prop.kind == .spell && prop.entwined then
        prop.entwineCostSpecs.foldl (fun acc entCs =>
          acc + g.entwineLifeCost prop entCs (chosenX? := some x) (onlyX := true)) 0
      else 0
    let escLifeX : Nat :=
      if prop.kind == .spell && !prop.escalateCostSpecs.isEmpty then
        prop.escalateCostSpecs.foldl (fun acc escCs =>
          acc + g.entwineLifeCost prop escCs (chosenX? := some x) (onlyX := true)) 0
      else 0
    let bbLifeX : Nat :=
      if prop.kind == .spell && prop.buybackPaid then
        prop.buybackCostSpecs.foldl (fun acc bbCs =>
          acc + g.entwineLifeCost prop bbCs (chosenX? := some x) (onlyX := true)) 0
      else 0
    let altLifeX : Nat :=
      if prop.kind == .spell then
        match prop.altCostSpec? with
        | some cs => g.entwineLifeCost prop cs (chosenX? := some x) (onlyX := true)
        | none => 0
      else 0
    let totalXLife : Nat := (if hasPayXLife then x else 0) + entLifeX + escLifeX + bbLifeX + altLifeX
    if totalXLife > 0 && !g.canPayLife p (prop.payLife + totalXLife) then
      throw s!"You don't have enough life to pay {totalXLife} life (CR 119.4)"
    let hasBlightX : Bool :=
      prop.kind == .spell &&
        (g.baseCard obj).additionalCosts.any fun ac =>
          !ac.optional && ac.cost.items.any fun | .blight .chosenX => true | _ => false
    if hasBlightX && x > 0 && (g.blightCandidates p (some prop.spellId) x).isEmpty then
      throw "You control no creature to blight (CR 701.68b)"
    let hasDiscardX? : Option (Option ObjectPred) :=
      if prop.kind == .spell then
        (g.baseCard obj).additionalCosts.findSome? fun ac =>
          if !ac.optional && !ac.repeatable then
            ac.cost.items.findSome? fun
              | .discard (.count .chosenX) .hand => some none
              | .discard (.count .chosenX) (.matching pred) => some (some pred)
              | _ => none
          else none
      else none
    if let some pred? := hasDiscardX? then
      if x > (g.discardableHandIdsMatching p pred?).size then
        throw s!"You don't have {x} card(s) in hand to discard"
    let g := g.record (GameEvent.announced g.turnNumber prop.spellId (x := some x))
    if prop.loyaltyX then
      let some src := prop.sourceId.bind g.findObject?
        | throw "The planeswalker left the battlefield"
      if let some k := prop.activation.bind (·.cost.netLoyaltyDelta x) then
        if k > 0 && g.cantPutCountersOn src .loyalty k.natAbs then
          throw s!"loyalty counters can't be put on {g.name src} (CR 118.3 / 606.4 / 122.4)"
        if k < 0 && (src.status.loyaltyCounters : Int) < -k then
          throw s!"{g.name src} doesn't have {-k} loyalty counters to remove (CR 606.4)"
    if prop.removePlusOneX then
      let some src := prop.sourceId.bind g.findObject?
        | throw "The source left the battlefield"
      if prop.activation.any (·.cost.removeOneOrMorePlusOne) && x == 0 then
        throw s!"You must remove at least one +1/+1 counter from {g.name src}"
      if src.status.plusOnePlusOne < x then
        throw s!"{g.name src} doesn't have {x} +1/+1 counters to remove"
    if let some pred := prop.activation.bind (·.cost.removeOneOrMoreFilterPlusOne?) then
      if x == 0 then
        throw "You must remove at least one +1/+1 counter"
      let env : EvalEnv := { controller := p, sourceId := prop.sourceId }
      let totalRemovable := (g.permanentsOf p).foldl (fun acc perm =>
        if EvalExpr.evalObjectPred g env (.live perm) pred && !g.cantRemoveCounterFrom perm .plusOnePlusOne then
          acc + perm.status.plusOnePlusOne
        else acc) 0
      if totalRemovable < x then
        throw s!"You don't have {x} removable +1/+1 counters among matching permanents"
    let cost :=
      match prop.kind, prop.activation, prop.sourceId.bind g.findObject? with
      | .activatedAbility, some ab, src =>
        g.activationManaCost p ab (source := src) (chosenX := some x)
          (useFirstEquipFree := if prop.altCostAnnounced then prop.alternativeCost else true)
      | .spell, _, _ =>
        let spell := (g.findObject? prop.spellId).getD obj
        (prop.effectiveFaceAndCost g spell (chosenX? := some x)).2
      | _, _, _ => prop.cost.substituteX x
    let wbCapChanges : Array ProposalChange :=
      match prop.kind with
      | .activatedAbility =>
        match prop.activation.bind (·.cost.waterbendExpr?) with
        | some wbExpr =>
          let rawCap := (EvalExpr.evalValue g { controller := p, sourceId := prop.sourceId, chosenX := x } wbExpr).toNat
          let cap := min rawCap cost.genericCount
          #[.waterbendActive true, .waterbendGenericCap cap]
        | none => #[]
      | .spell =>
        let stackFace := g.baseCard ((g.findObject? prop.spellId).getD obj)
        let entWbX : Nat :=
          if prop.entwined then
            prop.entwineCostSpecs.foldl (fun acc entCs =>
              acc + g.entwineWaterbendCap prop entCs (chosenX? := some x) (onlyX := true)) 0
          else 0
        let escWbX : Nat :=
          if !prop.escalateCostSpecs.isEmpty then
            prop.escalateCostSpecs.foldl (fun acc escCs =>
              acc + g.entwineWaterbendCap prop escCs (chosenX? := some x) (onlyX := true)) 0
          else 0
        let bbWbX : Nat :=
          if prop.buybackPaid then
            prop.buybackCostSpecs.foldl (fun acc bbCs =>
              acc + g.entwineWaterbendCap prop bbCs (chosenX? := some x) (onlyX := true)) 0
          else 0
        let altWbX : Nat :=
          match prop.altCostSpec? with
          | some cs => g.entwineWaterbendCap prop cs (chosenX? := some x) (onlyX := true)
          | none => 0
        let extraWbX : Nat := entWbX + escWbX + bbWbX + altWbX
        match spellMandatoryWaterbendExpr? stackFace with
        | some wbExpr =>
          let permWbCap :=
            if prop.origPerm.any (·.waterbendManaValue) then
              g.actualCastManaValue prop.original stackFace
            else 0
          let optWbCap :=
            if prop.optionalWaterbendPaid then
              match spellOptionalWaterbendExpr? stackFace with
              | some (.const n) => n.toNat
              | _ => 0
            else 0
          let entWbFixed : Nat :=
            if prop.entwined then
              prop.entwineCostSpecs.foldl (fun acc entCs =>
                acc + g.entwineWaterbendCap prop entCs (chosenX? := none) (onlyX := false)) 0
            else 0
          let escWbFixed : Nat :=
            if !prop.escalateCostSpecs.isEmpty then
              prop.escalateCostSpecs.foldl (fun acc escCs =>
                acc + g.entwineWaterbendCap prop escCs (chosenX? := none) (onlyX := false)) 0
            else 0
          let bbWbFixed : Nat :=
            if prop.buybackPaid then
              prop.buybackCostSpecs.foldl (fun acc bbCs =>
                acc + g.entwineWaterbendCap prop bbCs (chosenX? := none) (onlyX := false)) 0
            else 0
          let altWbFixed : Nat :=
            match prop.altCostSpec? with
            | some cs => g.entwineWaterbendCap prop cs (chosenX? := none) (onlyX := false)
            | none => 0
          let mandCap := (EvalExpr.evalValue g { controller := p, sourceId := some prop.spellId, chosenX := x } wbExpr).toNat
          #[.waterbendActive true, .waterbendGenericCap (permWbCap + mandCap + optWbCap + entWbFixed + escWbFixed + bbWbFixed + altWbFixed + extraWbX)]
        | none =>
          if extraWbX > 0 then
            #[.waterbendActive true, .waterbendGenericCap (prop.waterbendGenericCap + extraWbX)]
          else #[]
      | .turnFaceUp | .unlockDoor _ => #[]
    let extraChanges : Array ProposalChange :=
      (if prop.kind == .spell && prop.origPerm.any (·.payLifeEqualManaValue) then
        #[.payLife (g.objectManaValue ((g.findObject? prop.spellId).getD obj) + prop.additionalPayLife + entLifeX + escLifeX + bbLifeX + altLifeX)] ++
          (if entLifeX > 0 then #[.entwinePayLife (prop.entwinePayLife + entLifeX)] else #[]) ++
          (if escLifeX > 0 then #[.escalatePayLife (prop.escalatePayLife + escLifeX)] else #[]) ++
          (if bbLifeX > 0 then #[.buybackPayLife (prop.buybackPayLife + bbLifeX)] else #[])
      else if totalXLife > 0 then
        #[.payLife (prop.payLife + totalXLife)] ++
          (if entLifeX > 0 then #[.entwinePayLife (prop.entwinePayLife + entLifeX)] else #[]) ++
          (if escLifeX > 0 then #[.escalatePayLife (prop.escalatePayLife + escLifeX)] else #[]) ++
          (if bbLifeX > 0 then #[.buybackPayLife (prop.buybackPayLife + bbLifeX)] else #[])
      else #[]) ++
      (if hasBlightX then #[.needsBlight x] else #[]) ++
      wbCapChanges
    let wasLateChooseX := prop.lateChooseX
    let g := g.changeProposals
      (#[.cost cost] ++ extraChanges ++ (if wasLateChooseX then #[.lateChooseX false] else #[]))
    let prop := g.proposedSpell.getD prop
    let g := g.logMsg
      s!"{g.playerName p} chooses X = {x} (CR 107.3a / 601.2b)"
    match prop.kind with
    | .activatedAbility =>
      return g.advanceProposalWindow .afterX
    | .spell =>
      let nextStage : ProposalStage :=
        if wasLateChooseX then .afterAdditionalCost else .afterX
      if prop.resolutionCast then
        let g' := (g.change (.pending .none)).advanceProposalWindow nextStage (drainResCast := false)
        return if g'.pending == .none && (g'.findObject? prop.spellId).any (·.zone == .stack) then
          g'.finishResolutionChoice
        else g'
      else
        return g.advanceProposalWindow nextStage
    | .turnFaceUp =>
      if prop.cost.includesManaPayment then
        if g.costHasLifePayableSymbol p prop.cost then
          return g.advanceProposalWindow .afterTargets
        else
          let g := g.change (.pending (.activateManaAbilities p))
          return g.logMsg s!"{g.playerName p} may activate mana abilities to turn {g.name obj} face up (CR 601.2g / 702.168)"
      else
        return g.completeTurnFaceUp p prop.spellId
    | .unlockDoor _ =>
      throw "Not time to choose X (CR 601.2b)"
  | _ => throw "Not time to choose X (CR 601.2b)"

/-- Announce targets for the current instance of the word “target”
(CR 601.2c / 603.3d). Multiple targets of one instance (including a
“divided as you choose” division, CR 601.2d) are chosen together. Each
further instance is a later announcement. An omitted amount on a
divided-damage or divided-counters effect assigns all remaining damage or
counters to that one target. -/
def announceTargetChoices (g : Game) (p : PlayerId)
    (choices : Array (Target × Option Nat)) : Except String Game := do
  match g.pending with
  | .chooseTargets caster =>
    if caster != p then
      throw s!"Only {g.playerName caster} may choose targets (CR 601.2c)"
    let some obj := g.objectAwaitingTargets | throw "No spell is waiting for a target (CR 601.2c)"
    match (g.targetSpecOf obj).divisionInfo? with
    | some (kind, total, maxTargets) =>
      let some e := g.stackEntry? obj.id | throw "The ability left the stack"
      if !e.targets.isEmpty || assignedDividedDamage e != 0 then
        throw "Those targets must be chosen at the same time (CR 601.2c)"
      let (minTargets, _) := g.announcedTargetBounds obj
      let isUpTo := match kind with | .counters _ true => true | _ => false
      if choices.isEmpty && (total == 0 || isUpTo) && minTargets == 0 then
        let g := g.setStackEntryTargets obj.id #[] #[]
        if g.proposedSpell.any (·.spellId == obj.id) then
          return g.afterTargetsChosen
        return g.afterTriggerTargetsChosen
      if choices.isEmpty then
        throw "Choose a target (CR 601.2c)"
      let isDamage := kind == .damage || kind == .preventDamage
      let unitNoun :=
        match kind with
        | .damage => "damage"
        | .preventDamage => "damage prevention"
        | .counters ck _ => s!"{ck.oracleName} counters"
      if total == 0 then
        throw (if isDamage then "All damage has already been divided (CR 601.2d)"
          else s!"All {unitNoun} have already been divided (CR 601.2d)")
      let assignments : Array (Target × Nat) ←
        if h1 : choices.size = 1 then
          match choices[0]'(by omega) with
          | (t, none) => pure #[(t, total)]
          | (t, some n) => pure #[(t, n)]
        else if choices.any (fun c => c.2.isNone) then
          throw (if isDamage then "Each target must be assigned a damage amount (CR 601.2d)"
            else "Each target must be assigned a counter amount (CR 601.2d)")
        else
          pure (choices.map (fun c => (c.1, c.2.getD 0)))
      if assignments.size < minTargets then
        throw s!"Choose at least {minTargets} target(s) (CR 601.2c)"
      if assignments.size > maxTargets then
        throw s!"Cannot choose more than {maxTargets} targets (CR 601.2d)"
      let legal := g.legalProposedTargets e.controller obj
      let mut assigned : Nat := 0
      let mut targets : Array Target := #[]
      let mut amounts : Array Nat := #[]
      for (t, n) in assignments do
        if !legal.contains t then
          throw "Illegal target (CR 601.2c)"
        if targets.contains t then
          throw "Illegal target (CR 601.2c)"
        if n == 0 then
          throw (match kind with
            | .damage => "Each target must be dealt at least 1 damage (CR 601.2d)"
            | .preventDamage => "Each target must be assigned at least 1 damage prevention (CR 601.2d)"
            | .counters ck _ => s!"Each target must receive at least 1 {ck.oracleName} counter (CR 601.2d)")
        assigned := assigned + n
        targets := targets.push t
        amounts := amounts.push n
      if assigned > total then
        throw (if isDamage then s!"Only {total} damage remains to divide (CR 601.2d)"
          else s!"Only {total} {unitNoun} remain to divide (CR 601.2d)")
      if !isUpTo && assigned < total then
        throw (if isDamage then "Must assign all remaining damage among the chosen targets (CR 601.2d)"
          else s!"Must assign all remaining {unitNoun} among the chosen targets (CR 601.2d)")
      let isTriggerCrime := !g.proposedSpell.any (·.spellId == obj.id) && !obj.isCopy &&
        g.targetsCommitCrime e.controller targets
      let mut g :=
        if isTriggerCrime then
          g.withBatchCore (some (.gameRule .triggeredAbility)) fun g =>
            let g := g.setStackEntryTargets obj.id targets amounts
            g.recordCrimeIfCommitted e.controller targets (.gameRule .triggeredAbility)
        else
          g.setStackEntryTargets obj.id targets amounts
      for (t, n) in assignments do
        g := g.logMsg <|
          match kind with
          | .damage =>
            s!"{g.playerName p} chooses {g.targetLogName t} to be dealt {n} damage (CR 601.2d)"
          | .preventDamage =>
            s!"{g.playerName p} chooses {g.targetLogName t} to have the next {n} damage prevented (CR 601.2d)"
          | .counters ck _ =>
            s!"{g.playerName p} chooses {g.targetLogName t} to get {ck.countersPhrase n} (CR 601.2d)"
      if g.proposedSpell.any (·.spellId == obj.id) then
        return g.afterTargetsChosen
      return g.afterTriggerTargetsChosen
    | none =>
      if choices.isEmpty then
        throw "Choose a target (CR 601.2c)"
      if choices.any (fun c => c.2.isSome) then
        throw "That spell or ability does not divide damage (CR 601.2d)"
      let some e := g.stackEntry? obj.id | throw "The ability left the stack"
      let abilityCtrl := e.controller
      let spec := g.targetSpecOf obj
      let (minN, maxN) := g.announcedTargetBounds obj
      let selfSource := obj.sourceId.orElse (fun _ => if obj.zone == .stack then some obj.id else none)
      if !spec.isMultiSlot then
        if !e.targets.isEmpty then
          throw "Those targets must be chosen at the same time (CR 601.2c)"
        if choices.size < minN then
          throw s!"Choose at least {minN} target(s) (CR 601.2c)"
        if choices.size > maxN then
          throw s!"Cannot choose more than {maxN} targets (CR 601.2c)"
        let legal := g.legalProposedTargets abilityCtrl obj
        let mut targets : Array Target := #[]
        for (t, _) in choices do
          if !legal.contains t then
            throw "Illegal target (CR 601.2c)"
          if targets.contains t then
            throw "Illegal target (CR 601.2c)"
          targets := targets.push t
        if let some slot := spec.slots[0]? then
          if let some gc := slot.groupConstraint? then
            if !g.satisfiesGroupConstraint abilityCtrl selfSource gc targets then
              throw "Illegal target (CR 601.2c)"
        let isTriggerCrime := !g.proposedSpell.any (·.spellId == obj.id) && !obj.isCopy &&
          g.targetsCommitCrime abilityCtrl targets
        let mut g :=
          if isTriggerCrime then
            g.withBatchCore (some (.gameRule .triggeredAbility)) fun g =>
              let g := g.setStackEntryTargets obj.id targets
              g.recordCrimeIfCommitted abilityCtrl targets (.gameRule .triggeredAbility)
          else
            g.setStackEntryTargets obj.id targets
        for t in targets do
          g := g.logMsg
            s!"{g.playerName p} chooses {g.targetLogName t} as a target (CR 601.2c)"
        if g.proposedSpell.any (·.spellId == obj.id) then
          return g.afterTargetsChosen
        return g.afterTriggerTargetsChosen
      let curPos := g.currentTargetSlot obj
      let (grpStart, grpEnd) := spec.instanceGroupBounds curPos
      if curPos != grpStart || choices.size > grpEnd - grpStart then
        throw "Choose each instance of the word \"target\" separately (CR 601.2c)"
      let trailingPos := (List.range grpEnd).drop (curPos + choices.size)
      if !trailingPos.all spec.isOptionalPos then
        let reqCount := ((List.range grpEnd).drop grpStart).filter (!spec.isOptionalPos ·) |>.length
        throw s!"Choose at least {reqCount} target(s) (CR 601.2c)"
      let mut gCheck := g
      let mut curTargets := e.targets
      for (t, _) in choices do
        let some curObj := gCheck.findObject? obj.id
          | throw "The ability left the stack"
        if !(gCheck.legalProposedTargets abilityCtrl curObj).contains t then
          throw "Illegal target (CR 601.2c)"
        curTargets := curTargets.push t
        gCheck := gCheck.setStackEntryTargets obj.id curTargets
      let mut g := g
      for posIdx in trailingPos do
        g := g.change (.stackEntry obj.id (.skipOptionalSlot posIdx))
      let skippedAfter := ((g.stackEntry? obj.id).map (·.skippedOptionalSlots.size)).getD 0
      let isTriggerFinalCrime :=
        !g.proposedSpell.any (·.spellId == obj.id) && !obj.isCopy &&
          curTargets.size + skippedAfter ≥ spec.totalPositions &&
          g.targetsCommitCrime abilityCtrl curTargets
      g :=
        if isTriggerFinalCrime then
          g.withBatchCore (some (.gameRule .triggeredAbility)) fun g =>
            let g := g.setStackEntryTargets obj.id curTargets
            g.recordCrimeIfCommitted abilityCtrl curTargets (.gameRule .triggeredAbility)
        else
          g.setStackEntryTargets obj.id curTargets
      for (t, _) in choices do
        g := g.logMsg
          s!"{g.playerName p} chooses {g.targetLogName t} as a target (CR 601.2c)"
      if g.currentTargetSlot obj < spec.totalPositions then
        let (nextPend, nextMsg) := g.nextTargetPromptFor obj abilityCtrl
        g := (g.markTargetsAnnounced obj.id false).change (.pending nextPend)
        return if nextPend == .chooseTargets p then g else g.logMsg nextMsg
      if g.proposedSpell.any (·.spellId == obj.id) then
        return g.afterTargetsChosen
      return g.afterTriggerTargetsChosen
  | _ => throw "Not time to choose targets (CR 601.2c)"

/-- Announce one target of the current instance of the word “target”
(CR 601.2c / 603.3d). On a divided-damage ability this assigns all remaining
damage to that target (CR 601.2d). On “one or two target creatures” this
chooses that one creature and finishes the instance. -/
def announceTarget (g : Game) (p : PlayerId) (t : Target) : Except String Game :=
  g.announceTargetChoices p #[(t, none)]

/-- Announce every target of one instance of the word “target” together
(CR 601.2c), including “one or two target creatures”. -/
def announceTargets (g : Game) (p : PlayerId) (ts : Array Target) : Except String Game :=
  g.announceTargetChoices p (ts.map (fun t => (t, none)))

/-- Announce every target of one instance of the word “target” on a
“divided as you choose” effect (CR 601.2c / 601.2d). -/
def announceDividedDamage (g : Game) (p : PlayerId)
    (assignments : Array (Target × Nat)) : Except String Game :=
  g.announceTargetChoices p (assignments.map (fun (t, n) => (t, some n)))

end Game
end Mtg.Engine
