import Mtg.Engine.Game.Movement
import Mtg.Engine.Game.Timing

/-!
# Total costs (CR 601.2f–h)

Finishing a proposed spell or ability, cast cost reductions
(CR 601.2f / 118.7), and activation mana costs including power-up
reductions.
-/

namespace Mtg.Engine
namespace Game

/-- Move `id` to its owner's hand (enforcing CR 400.3 even when a caller supplies
a different `to` player) and log the return if it actually arrives in that hand,
deferring the log across `Pending.chooseReplacement`. -/
def returnToHand (g : Game) (id : ObjectId) (to : PlayerId)
    (cause : Option EventCause := none) : Game :=
  let _ := to
  match g.findObject? id with
  | none => g
  | some o =>
    let destOwner := o.owner
    let name := if Game.isFaceDownExiled o then "A face-down exiled card" else g.name o
    let (g, _) := g.move id (.hand destOwner) none (verb := some .returnToHand) (cause := cause)
    if let .chooseReplacement .. := g.pending then
      g.chainWork (.finishPostStep (.logReturnedToHand id destOwner name))
    else if (g.followMovedToZone? id (· == .hand destOwner)).isSome then
      g.logMsg s!"{name} is returned to {g.playerName destOwner}'s hand"
    else g

/-- Shared bounce-cost payment helper for Sneak and Beam Me Up (CR 702.196a / MSH sneak),
deferring the announcement and payment log across `Pending.chooseReplacement`. -/
private def payReturnToHandCost (g : Game) (p : PlayerId) (spellId returnedId : ObjectId)
    (owner : PlayerId) (choice : AdditionalCostChoice) (label : String) :
    Except String Game := do
  let some _spell := g.findObject? spellId | throw "The spell left the stack"
  let cause := some (EventCause.costPayment .returnToHand p (some spellId))
  let g := g.returnToHand returnedId owner (cause := cause)
  if g.sbaPaused then
    return g.chainWork (.finishPostStep (.finishBounceCost p spellId choice label cause))
  let g := g.record (GameEvent.announced g.turnNumber spellId (costs := #[choice]) (cause := cause))
  return g.logMsg s!"{g.playerName p} pays a {label} cost"

/-- Pay sneak: return an unblocked attacker you control to hand and mark
the spell. The creature enters tapped and attacking the same player. -/
def paySneak (g : Game) (p : PlayerId) (spellId : ObjectId) (attackerId : ObjectId) :
    Except String Game := do
  if !g.canCastForSneak p then
    throw "Sneak can be paid only during the declare blockers step on your turn"
  let some attacker := g.findObject? attackerId | throw "no such object"
  if !(attacker.isOnBattlefield && g.isCreature attacker && g.controlledBy attacker p) then
    throw s!"{g.name attacker} is not a creature you control"
  if !attacker.status.attacking then
    throw s!"{g.name attacker} is not attacking"
  if attacker.status.blocked then
    throw s!"{g.name attacker} is blocked"
  let defPlayer := g.defendingPlayerOf attacker
  let atkTarget := attacker.status.attackingTarget.getD (.player defPlayer)
  g.payReturnToHandCost p spellId attackerId attacker.owner (.sneak attackerId atkTarget) "sneak"

/-- Pay beam me up: return a creature you control that can be beamed up to its
owner's hand as part of casting an instant or sorcery from your graveyard
(CR 702.196a–b). -/
def payBeamMeUp (g : Game) (p : PlayerId) (spellId : ObjectId) (creatureId : ObjectId) :
    Except String Game := do
  let some creature := g.findObject? creatureId | throw "no such object"
  if !(creature.isOnBattlefield && g.isCreature creature && g.controlledBy creature p) then
    throw s!"{g.name creature} is not a creature you control"
  if g.cantBeBeamedUp creature then
    throw s!"{g.name creature} can't be beamed up (CR 702.196b)"
  g.payReturnToHandCost p spellId creatureId creature.owner (.beamMeUp creatureId) "beam me up"

/-- Starting mana cost of `face` before increases and reductions (CR 118.7).
The flashback cost replaces the mana cost only for a cast actually made via Flashback
(CR 702.34a / 601.2b,f): `flashback := some b` states it explicitly (the caster
knows how the spell is being cast); otherwise a card still in a graveyard is assumed
to be cast via its flashback ability (the only way `castSpell` casts a non-free
graveyard card with flashback), and a spell already cast reads
`GameEvent.castWithFlashback` rather than any graveyard origin (so *Bilbo, Thief in
the Night*'s `mayCastFromGraveyard` pays the normal mana cost). -/
def playCostStart (g : Game) (card : GameObject) (face : CardDef)
    (flashback : Option Bool := none) (harmonize : Option Bool := none) : ManaCost :=
  let inGy := match card.zone with | .graveyard _ => true | _ => false
  if flashback.getD (inGy || GameEvent.castWithFlashback g.events card.id) then
    let kwFace := { face with keywords := g.currentKeywords card }
    (kwFace.flashback.orElse fun _ => (g.grantedFlashbackCosts card face)[0]?.map (·.mana)).getD face.manaCost
  else if harmonize.getD (flashback.isNone && (inGy || GameEvent.castWithHarmonize g.events card.id)) then
    let kwFace := { face with keywords := g.currentKeywords card }
    kwFace.harmonize.getD face.manaCost
  else face.manaCost

/-- All playable flashback costs on `card` (`face`) when cast via Flashback (CR 702.34a),
combining printed/Layer-6 `.flashback` keywords and any active `flashbackUntilEot`
permission (whose cost equals `face.manaCost`), deduplicated and excluding unpayable
empty mana costs (CR 118.6). -/
def playableFlashbackCosts (g : Game) (card : GameObject) (face : CardDef)
    (hadFlashbackPerm : Bool) : Array CostSpec := Id.run do
  let kwFace :=
    if face == g.baseCard card then { face with keywords := g.currentKeywords card }
    else face
  let mut out : Array CostSpec := #[]
  for cs in kwFace.flashbackCosts do
    if !cs.items.isEmpty && !out.contains cs then
      out := out.push cs
  for cs in g.staticGrantedFlashbackCosts card.owner card face do
    if !cs.items.isEmpty && !out.contains cs then
      out := out.push cs
  if hadFlashbackPerm then
    for permCs in g.grantedFlashbackCosts card face do
      if !out.contains permCs then
        out := out.push permCs
  return out

/-- All playable harmonize costs on `card` (`face`) when cast via Harmonize (CR 702.180a),
combining printed/Layer-6 `.harmonize` keywords and any active `harmonizeUntilEot`
permission (whose cost equals `face.manaCost`, e.g. Songcrafter Mage), deduplicated and
excluding unpayable empty mana costs (CR 118.6). -/
def playableHarmonizeCosts (g : Game) (card : GameObject) (face : CardDef)
    (hadHarmonizePerm : Bool) : Array CostSpec := Id.run do
  let kwFace :=
    if face == g.baseCard card then { face with keywords := g.currentKeywords card }
    else face
  let mut out : Array CostSpec := #[]
  for cs in kwFace.harmonizeCosts do
    if !cs.items.isEmpty && !out.contains cs then
      out := out.push cs
  if hadHarmonizePerm && !face.manaCost.symbols.isEmpty then
    let permCs := CostSpec.ofMana face.manaCost
    if !out.contains permCs then
      out := out.push permCs
  return out

/-- Whether flashback `CostSpec` `cs` includes discarding a card (CR 702.34a). -/
@[inline] def flashbackRequiresDiscard (cs : CostSpec) : Bool :=
  cs.items.any fun | .discard _ _ => true | _ => false

/-- Result of a single-pass evaluation of spell cost modifiers and free-cast rules
across the spell itself, the battlefield, and the command zone (CR 601.2f / 118.7 / 118.9a). -/
structure SpellCostMods where
  increase : Nat := 0
  reduction : Nat := 0
  manaReds : Array ManaCost := #[]
  coloredOnlyManaReds : Array ManaCost := #[]
  freeSelf : Bool := false
  omnipresent : Bool := false

/-- Accumulate pre-target self-spell cost increases, generic reductions, and colored mana
reductions over a spell's static abilities (including expanded keyword static abilities such as
CR 702.125a Undaunted and CR 702.41a Affinity). -/
def foldSelfSpellCostMods (g : Game) (selfEnv : EvalEnv)
    (statics : Array StaticAbility) : Nat × Nat × Array ManaCost × Array ManaCost :=
  statics.foldl (fun (inc, red, mreds, cmreds) ab =>
    match ab with
    | .costModifier cond? .thisSpell mod =>
      if !cond?.any Condition.mentionsTarget && cond?.all (EvalExpr.evalCondition g selfEnv) then
        match mod with
        | .increaseGeneric amt =>
          if !amt.mentionsTarget then (inc + (EvalExpr.evalValue g selfEnv amt).toNat, red, mreds, cmreds) else (inc, red, mreds, cmreds)
        | .reduceGeneric amt | .reduceGenericMin amt _ =>
          if !amt.mentionsTarget then (inc, red + (EvalExpr.evalValue g selfEnv amt).toNat, mreds, cmreds) else (inc, red, mreds, cmreds)
        | .reduceMana mc false => (inc, red, mreds.push mc, cmreds)
        | .reduceMana mc true => (inc, red, mreds, cmreds.push mc)
        | .reduceColorOrGeneric col amt =>
          if !amt.mentionsTarget then
            let n := (EvalExpr.evalValue g selfEnv amt).toNat
            if n > 0 then (inc, red, mreds.push { symbols := Array.replicate n (.colored col) }, cmreds)
            else (inc, red, mreds, cmreds)
          else (inc, red, mreds, cmreds)
        | .alternativeFree | .alternativeCost _ _ | .increaseManaPerExtraTarget _ | .increaseLife _ => (inc, red, mreds, cmreds)
      else (inc, red, mreds, cmreds)
    | _ => (inc, red, mreds, cmreds)) (0, 0, (#[] : Array ManaCost), (#[] : Array ManaCost))

/-- Evaluate pre-target generic cost increases, reductions, self-free alternative cost,
and hand Omnipresence in a single pass over the spell, `g.battlefield`, and
`g.zoneObjects .command` (CR 601.2f / 118.7 / 118.9a). -/
def evalSpellCostMods (g : Game) (card : GameObject) (face : CardDef) (caster : PlayerId)
    (checkFreeAlt : Bool := false) (checkOmnipresent : Bool := false) : SpellCostMods :=
  let mv := g.actualCastManaValue card face
  let spellView := EvalExpr.spellFaceView g card face caster mv
  let costPaidObjs : Array ObjectId :=
    match g.proposedSpell with
    | some prop =>
      if prop.spellId == card.id || prop.original.id == card.id then prop.additionalSacrificeIds
      else #[]
    | none => #[]
  let selfEnv : EvalEnv :=
    { controller := caster
      sourceId := some card.id
      chosenX := card.chosenX.getD 0
      costPaidObjects := costPaidObjs }
  let isFaceDown := face.name == "" || (card.zone != .exile && card.status.faceDown)
  let spellObj : GameObject :=
    { card with
      printed := face
      zone := .stack
      controller := some caster
      status := { card.status with faceDown := isFaceDown } }
  let grantedKws := g.staticSpellKeywordGrants caster spellObj ++ g.matchingNextSpellKeywords caster spellObj
  let faceKws := KeywordAbility.merge (g.currentKeywords spellObj) grantedKws
  let baseFaceStatics := g.staticAbilities spellObj
  let freeSelf :=
    checkFreeAlt &&
      baseFaceStatics.any fun ab =>
        match ab with
        | .costModifier cond? .thisSpell .alternativeFree =>
          !cond?.any Condition.mentionsTarget && cond?.all (EvalExpr.evalCondition g selfEnv)
        | _ => false
  let faceStatics := baseFaceStatics ++ (KeywordAbility.expandAll faceKws).staticAbilities
  let (selfInc, selfRed, selfManaReds, selfColOnlyReds) := foldSelfSpellCostMods g selfEnv faceStatics
  let peerObjs := g.battlefield ++ g.zoneObjects .command
  let (peerInc, peerRed, peerManaReds, peerColOnlyReds, omnipresent) :=
    peerObjs.foldl (fun (inc, red, mreds, cmreds, omni) o =>
      let srcCtrl := (g.controllerOf o).getD o.owner
      let inGame := g.stillInGame srcCtrl
      let isCommandActive := o.zone == .command && isCommandActiveCard o (g.baseCard o)
      let isBfOrEmblem := o.isOnBattlefield || isCommandActive
      let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
      (g.staticAbilities o).foldl (fun (inc, red, mreds, cmreds, omni) ab =>
        match ab with
        | .costModifier cond? (.spells casterFilter spellPred nth? notFrom? activeZones fromZone? duringYourTurnOnly _ secondFromZone? exceptCtrlTurn) mod =>
          let fromZOk :=
            match fromZone?, secondFromZone? with
            | none, none => true
            | some z1, none => card.zone.kind == z1
            | none, some z2 => card.zone.kind == z2
            | some z1, some z2 => card.zone.kind == z1 || card.zone.kind == z2
          let activeZoneOk :=
            activeZones.contains o.zone.kind || (isCommandActive && activeZones.contains .battlefield)
          if inGame && activeZoneOk &&
              EvalExpr.matchesPlayerFilter g env casterFilter caster &&
              (!duringYourTurnOnly || g.isOnActiveTeam srcCtrl) &&
              (!exceptCtrlTurn || !g.isOnActiveTeam caster) &&
              notFrom?.all (fun zk => card.zone.kind != zk) &&
              fromZOk &&
              nth?.all (fun n => g.countMatchingSpellsCastThisTurn caster env spellPred + 1 == n) &&
              cond?.all (EvalExpr.evalCondition g env) &&
              EvalExpr.evalObjectPred g env spellView spellPred then
            let spellValOps : EvalExpr.CharacteristicOps :=
              { EvalExpr.fullOps with candidateView? := some spellView, sourceObj? := some o }
            match mod with
            | .increaseGeneric amt =>
              if !amt.mentionsTarget then (inc + (EvalExpr.evalValueWith spellValOps g env amt).toNat, red, mreds, cmreds, omni)
              else (inc, red, mreds, cmreds, omni)
            | .reduceGeneric amt | .reduceGenericMin amt _ =>
              if !amt.mentionsTarget then (inc, red + (EvalExpr.evalValueWith spellValOps g env amt).toNat, mreds, cmreds, omni)
              else (inc, red, mreds, cmreds, omni)
            | .reduceMana mc false => (inc, red, mreds.push mc, cmreds, omni)
            | .reduceMana mc true => (inc, red, mreds, cmreds.push mc, omni)
            | .reduceColorOrGeneric col amt =>
              if !amt.mentionsTarget then
                let n := (EvalExpr.evalValueWith spellValOps g env amt).toNat
                if n > 0 then (inc, red, mreds.push { symbols := Array.replicate n (.colored col) }, cmreds, omni)
                else (inc, red, mreds, cmreds, omni)
              else (inc, red, mreds, cmreds, omni)
            | .alternativeFree | .alternativeCost _ _ | .increaseManaPerExtraTarget _ | .increaseLife _ => (inc, red, mreds, cmreds, omni)
          else (inc, red, mreds, cmreds, omni)
        | _ =>
          if checkOmnipresent && !omni && isBfOrEmblem then
            let matched := ab.anyRule fun cond? r =>
              match r with
              | .play (.mayPlayFrom (who := who) (fromZone := .hand) (pred := pred)
                  (freeCast := true) ..) =>
                EvalExpr.matchesPlayerFilter g env who caster &&
                  cond?.all (EvalExpr.evalCondition g env) &&
                  EvalExpr.evalObjectPred g env spellView pred
              | _ => false
            (inc, red, mreds, cmreds, matched)
          else (inc, red, mreds, cmreds, omni)) (inc, red, mreds, cmreds, omni)) (0, 0, (#[] : Array ManaCost), (#[] : Array ManaCost), false)
  { increase := selfInc + peerInc
    reduction := selfRed + peerRed
    manaReds := selfManaReds ++ peerManaReds
    coloredOnlyManaReds := selfColOnlyReds ++ peerColOnlyReds
    freeSelf
    omnipresent }

/-- Generic cost reduction from temporary this-turn type/supertype/predicate and next-spell discounts. -/
def thisTurnSpellCostReduction (g : Game) (caster : PlayerId)
    (faceTypes : Array CardType) (faceSups : Array Supertype)
    (card? : Option GameObject := none) : Nat :=
  ((g.typeSpellCostLessThisTurn caster).foldl (fun acc (ty, n) =>
    if faceTypes.contains ty then acc + n else acc) 0) +
  ((g.supertypeSpellCostLessThisTurn caster).foldl (fun acc (s, n) =>
    if faceSups.contains s then acc + n else acc) 0) +
  ((g.spellsCostLessThisTurn caster).foldl (fun acc (pred, n) =>
    let ok :=
      match pred with
      | .anyObject => true
      | _ => card?.any (fun c => EvalExpr.evalObjectPred g { controller := caster } (.live c) pred)
    if ok then acc + n else acc) 0) +
  ((g.nextSpellCostLessThisTurn caster).foldl (fun acc (pred, n) =>
    let ok :=
      match pred with
      | .anyObject => true
      | _ => card?.any (fun c => EvalExpr.evalObjectPred g { controller := caster } (.live c) pred)
    if ok then acc + n else acc) 0)

/-- Apply cost reductions to `start` (CR 118.7 / 601.2f). Increases such as
kicker must already be included in `start`. -/
def applyCastCostReductions (g : Game) (card : GameObject) (face : CardDef)
    (start : ManaCost) (caster? : Option PlayerId := none) : ManaCost :=
  let caster := caster?.getD (card.controller.getD card.owner)
  let cardForCaster :=
    if card.controller.isSome then card else { card with controller := some caster }
  let spellForPred := { cardForCaster with printed := face }
  let start :=
    match card.chosenX with
    | none => start
    | some x => start.substituteX x
  let mods := evalSpellCostMods g cardForCaster face caster
  let (faceTypes, faceSups, _) := g.faceCdaCharacteristics cardForCaster face
  let afterColOnly := mods.coloredOnlyManaReds.foldl (fun acc r => acc.reduceColoredOnly r) start
  let afterManaReds := mods.manaReds.foldl (fun acc r => acc.reduceByCost r) afterColOnly
  afterManaReds.reduceGeneric (mods.reduction + thisTurnSpellCostReduction g caster faceTypes faceSups (some spellForPred))

/-- True when `caster` may spend mana of any type to cast `card` as `face` via
`origPerm`, a linked-exile static permission, or a static any-type mana ability
(CR 106.1b / 118.14 / 609.4b, e.g. Ian Malcolm, Chaotician). -/
def spellCanSpendAnyTypeMana (g : Game) (card : GameObject)
    (face : CardDef := g.baseCard card)
    (origPerm : Option PlayPermission := none)
    (useImplicitPermissions : Bool := true)
    (allowAnyTypeStatic : Bool := true) : Bool :=
  let effPerm :=
    origPerm <|>
      (if !useImplicitPermissions then none
       else
         match card.controller with
         | some c => g.playPermissionFor? c card (face? := some face)
         | none => g.bestActivePlayPermission? card (face? := some face))
  let caster := card.controller.getD ((effPerm.map (·.player)).getD card.owner)
  let cardForCaster :=
    if card.controller.isSome then card else { card with controller := some caster }
  (match effPerm with
   | some perm => perm.anyMana
   | none => useImplicitPermissions && card.zone == .exile &&
       (g.exiledBySourcePlayPermission? caster card).any (·.anyMana)) ||
  (allowAnyTypeStatic && g.playerCanSpendAnyTypeManaForSpell caster cardForCaster face)

/-- Mana to pay for `face` after alternative costs and pre-target reductions
(CR 118.7 / 118.9a,c / 601.2f). `withoutManaCost` and a reduction that removes
every mana symbol become `{0}`, not an unpayable empty cost (CR 107.4d / 202.1b).
Target-based reductions lock in after CR 601.2c. Cost increases (kicker, Thalia)
are applied before these reductions. -/
def playManaCost (g : Game) (card : GameObject) (face : CardDef)
    (increase : ManaCost := ManaCost.empty)
    (origPerm : Option PlayPermission := none)
    (flashback : Option Bool := none)
    (explicitAltCost : Bool := false)
    (useImplicitPermissions : Bool := true)
    (harmonize : Option Bool := none)
    (extraGenericReduction : Nat := 0)
    (offeringReduction? : Option ManaCost := none) : ManaCost :=
  let effPerm :=
    origPerm <|>
      (if !useImplicitPermissions then none
       else
         match card.controller with
         | some c => g.playPermissionFor? c card (face? := some face)
         | none => g.bestActivePlayPermission? card (face? := some face))
  let caster := card.controller.getD ((effPerm.map (·.player)).getD card.owner)
  let cardForCaster :=
    if card.controller.isSome then card else { card with controller := some caster }
  let inGy := match card.zone with | .graveyard _ => true | _ => false
  let kwFlashback? := ({ face with keywords := g.currentKeywords card }).flashback
  let attemptingFlashback :=
    flashback.getD (inGy || GameEvent.castWithFlashback g.events card.id) &&
      (kwFlashback?.isSome || g.hasFlashbackPermission card)
  let hasPlayableFb :=
    kwFlashback?.any (fun mc => !mc.symbols.isEmpty) ||
      !(g.grantedFlashbackCosts card face).isEmpty
  if attemptingFlashback && !hasPlayableFb then
    ManaCost.empty
  else
  let usedFlashback := attemptingFlashback && hasPlayableFb
  let kwHarmonize? := ({ face with keywords := g.currentKeywords card }).harmonize
  let attemptingHarmonize :=
    !usedFlashback &&
      harmonize.getD (flashback.isNone && (inGy || GameEvent.castWithHarmonize g.events card.id)) &&
      (kwHarmonize?.isSome || g.hasHarmonizePermission card)
  let hasPlayableHarm :=
    kwHarmonize?.any (fun mc => !mc.symbols.isEmpty) ||
      (g.hasHarmonizePermission card && !face.manaCost.symbols.isEmpty)
  if attemptingHarmonize && !hasPlayableHarm then
    ManaCost.empty
  else
  let usedHarmonize := attemptingHarmonize && hasPlayableHarm
  let permForetell? := effPerm.bind (·.foretellCost?)
  let permAltCost? := effPerm.bind (·.altCost?)
  let permWaterbendMv := effPerm.any (·.waterbendManaValue)
  let usedPermAlt := effPerm.any (fun pm =>
    pm.withoutManaCost || pm.payLifeEqualManaValue || pm.foretellCost?.isSome ||
      pm.waterbendManaValue || pm.altCost?.isSome)
  let printedMc? := g.actualPrintedManaCost? card face
  let usedMorph := printedMc?.isNone
  let usedSubstitutedAlt := printedMc?.any (fun mc => mc != face.manaCost)
  -- CR 118.9a: only one alternative cost can be applied to any one spell.
  let usedAltCost :=
    explicitAltCost || usedFlashback || usedHarmonize || usedPermAlt || usedMorph || usedSubstitutedAlt
  let (faceTypes, faceSups, faceCols) := g.faceCdaCharacteristics cardForCaster face
  let freeRG :=
    !usedAltCost &&
      match g.pendingFreeRGCreature with
      | some p =>
        caster == p && faceTypes.contains .creature &&
          (faceCols.contains .red || faceCols.contains .green)
      | none => false
  let checkFreeAlt := !usedAltCost && !freeRG
  let checkOmni :=
    checkFreeAlt && card.zone == .hand caster && printedMc?.any (fun mc => !mc.containsX)
  let mods := evalSpellCostMods g cardForCaster face caster checkFreeAlt checkOmni
  -- Cost-increasing static abilities (Thalia, Zero, Incorporeal Sensate, etc., CR 601.2f)
  -- plus CR 903.8 commander tax (`{2}` per prior cast from the command zone).
  let permExtra := (effPerm.map (·.extraGenericCost)).getD 0
  let cmdTax :=
    if card.zone == .command && card.isCommander then
      2 * GameEvent.commanderCastCountFromCommandFor g.currentGameEvents caster card.printed
    else 0
  let tax := mods.increase + permExtra + cmdTax + g.spellCostIncreaseByRule caster
  let increase := if tax == 0 then increase else increase.addCost (ManaCost.ofGeneric tax)
  let permRed := (effPerm.map (·.reduceGenericCost)).getD 0
  let permGrantRed :=
    match effPerm with
    | some pm =>
      if pm.grantKeywords.isEmpty then 0
      else
        let permSelfEnv : EvalEnv :=
          { controller := caster
            sourceId := some cardForCaster.id
            chosenX := cardForCaster.chosenX.getD 0 }
        (foldSelfSpellCostMods g permSelfEnv (KeywordAbility.expandAll pm.grantKeywords).staticAbilities).2.1
    | none => 0
  let totalRed := mods.reduction + thisTurnSpellCostReduction g caster faceTypes faceSups (some cardForCaster) + permRed + permGrantRed + extraGenericReduction
  let usePermFree :=
    effPerm.any (fun pm => pm.withoutManaCost || pm.payLifeEqualManaValue) &&
      !(explicitAltCost || usedFlashback || usedHarmonize || usedMorph || usedSubstitutedAlt)
  let usePermForetell :=
    permForetell?.isSome &&
      !(explicitAltCost || usedFlashback || usedHarmonize || usedMorph || usedSubstitutedAlt || usePermFree)
  let usePermAltCost :=
    permAltCost?.isSome &&
      !(explicitAltCost || usedFlashback || usedHarmonize || usedMorph || usedSubstitutedAlt || usePermFree || usePermForetell)
  let usePermWaterbendMv :=
    permWaterbendMv &&
      !(explicitAltCost || usedFlashback || usedHarmonize || usedMorph || usedSubstitutedAlt || usePermFree || usePermForetell || usePermAltCost)
  let omnipresent := checkOmni && mods.omnipresent
  let freeSelf := checkFreeAlt && !omnipresent && mods.freeSelf
  let useFreeAlt := freeRG || usePermFree || omnipresent || freeSelf
  let baseStart :=
    if useFreeAlt then ManaCost.empty
    else if usePermForetell then (permForetell?.map (·.mana)).getD ManaCost.empty
    else if usePermAltCost then (permAltCost?.map (·.mana)).getD ManaCost.empty
    else if usePermWaterbendMv then ManaCost.ofGeneric (g.actualCastManaValue card face)
    else g.playCostStart card face flashback harmonize
  let withIncrease := baseStart.addCost increase
  let withX :=
    match card.chosenX with
    | none => withIncrease
    | some x => withIncrease.substituteX x
  let afterColOnly := mods.coloredOnlyManaReds.foldl (fun acc r => acc.reduceColoredOnly r) withX
  let afterManaReds := mods.manaReds.foldl (fun acc r => acc.reduceByCost r) afterColOnly
  let afterOffering :=
    match offeringReduction? with
    | some omc => afterManaReds.reduceByCost omc
    | none => afterManaReds
  -- Preserve generic `{n}` vs non-generic pips (CR 106.6 / 107.4h / 609.4b);
  -- any-type spending is enforced via `ManaSpend.spendAsAnyType` so `.cantPayGeneric` mana can pay
  -- `{U}`/`{C}` pips without paying `{1}` and `{S}`/`{L}` still require snow/legendary sources.
  let cost := afterOffering.reduceGeneric totalRed
  let hasPlayableAlt := usedAltCost || freeRG || omnipresent || freeSelf
  if face.manaCost.symbols.isEmpty && !hasPlayableAlt then
    ManaCost.empty
  else
    let origCost := if face.manaCost.symbols.isEmpty then ManaCost.zero else face.manaCost
    ManaCost.afterReduction origCost cost

/-- True when `face` has a mana cost that would not be paid to play `card`. -/
def playsWithoutPayingManaCost (g : Game) (card : GameObject)
    (face : CardDef := g.baseCard card) : Bool :=
  face.manaCost.includesManaPayment && !(g.playManaCost card face).includesManaPayment

/-- Generic increases, generic reductions, and colored mana reductions applying to
CR 116.2m Room door unlock costs paid by `p` (e.g. Inquisitive Glimmer). -/
def unlockDoorCostMods (g : Game) (p : PlayerId) : Nat × Nat × Array ManaCost :=
  g.battlefieldAndEmblems.foldl (fun (inc, red, mreds) src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    if !g.stillInGame srcCtrl then (inc, red, mreds)
    else
      let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
      (g.staticAbilities src).foldl (fun (inc, red, mreds) ab =>
        match ab with
        | .costModifier cond? (.unlockDoors who) mod =>
          if EvalExpr.matchesPlayerFilter g env who p &&
              cond?.all (EvalExpr.evalCondition g env) then
            match mod with
            | .increaseGeneric amt => (inc + (EvalExpr.evalValue g env amt).toNat, red, mreds)
            | .reduceGeneric amt | .reduceGenericMin amt _ =>
              (inc, red + (EvalExpr.evalValue g env amt).toNat, mreds)
            | .reduceMana mc _ => (inc, red, mreds.push mc)
            | .reduceColorOrGeneric col amt =>
              let n := (EvalExpr.evalValue g env amt).toNat
              if n > 0 then (inc, red, mreds.push { symbols := Array.replicate n (.colored col) })
              else (inc, red, mreds)
            | _ => (inc, red, mreds)
          else (inc, red, mreds)
        | _ => (inc, red, mreds)) (inc, red, mreds)) (0, 0, #[])

/-- Total mana cost for `p` to unlock the left (`rightDoor = false`) or right
(`rightDoor = true`) locked door of Room `o` via CR 116.2m, or `none` if the
door is not lockable/payable. -/
def unlockDoorManaCost? (g : Game) (p : PlayerId) (o : GameObject) (rightDoor : Bool) :
    Option ManaCost :=
  if !o.isOnBattlefield || o.status.faceDown then none
  else
    let full := g.copiableValues o
    if !full.isRoomCard then none
    else
      let alreadyUnlocked := if rightDoor then o.status.rightDoorUnlocked else o.status.leftDoorUnlocked
      if alreadyUnlocked then none
      else
        match full.roomDoorCardDef? rightDoor with
        | none => none
        | some door =>
          if door.manaCost.symbols.isEmpty then none
          else
            let (inc, red, mreds) := g.unlockDoorCostMods p
            let increased := if inc > 0 then door.manaCost.addGeneric inc else door.manaCost
            let afterMana := mreds.foldl (fun acc r => acc.reduceByCost r) increased
            some (ManaCost.afterReduction door.manaCost (afterMana.reduceGeneric red))

/-- Generic increases, generic reductions, and mana reductions applying to plotting cards
from `p`'s hand (CR 702.170a, e.g. Doc Aurlock, Grizzled Genius). Does NOT apply when
plotting from the top of the library (Fblthp). -/
def plotFromHandCostMods (g : Game) (p : PlayerId) : Nat × Nat × Array ManaCost :=
  g.battlefieldAndEmblems.foldl (fun (inc, red, mreds) src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    if !g.stillInGame srcCtrl then (inc, red, mreds)
    else
      let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
      (g.staticAbilities src).foldl (fun (inc, red, mreds) ab =>
        match ab with
        | .costModifier cond? (.plotFromHand who) mod =>
          if EvalExpr.matchesPlayerFilter g env who p &&
              cond?.all (EvalExpr.evalCondition g env) then
            match mod with
            | .increaseGeneric amt => (inc + (EvalExpr.evalValue g env amt).toNat, red, mreds)
            | .reduceGeneric amt | .reduceGenericMin amt _ =>
              (inc, red + (EvalExpr.evalValue g env amt).toNat, mreds)
            | .reduceMana mc _ => (inc, red, mreds.push mc)
            | .reduceColorOrGeneric col amt =>
              let n := (EvalExpr.evalValue g env amt).toNat
              if n > 0 then (inc, red, mreds.push { symbols := Array.replicate n (.colored col) })
              else (inc, red, mreds)
            | _ => (inc, red, mreds)
          else (inc, red, mreds)
        | _ => (inc, red, mreds)) (inc, red, mreds)) (0, 0, #[])

/-- Whether `p` controls an active static ability permitting plotting `o` from its current zone
(`StaticPlayRule.mayPlotFrom`, e.g. Fblthp, Lost on the Range). -/
def mayPlotFromZone (g : Game) (p : PlayerId) (o : GameObject) (zk : ZoneKind) : Bool :=
  g.battlefieldAndEmblems.any fun src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    if !g.stillInGame srcCtrl then false
    else
      let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
      (g.staticAbilities src).any fun ab =>
        ab.anyRule fun cond? r =>
          match r with
          | .play (.mayPlotFrom who fromZ pred) =>
            fromZ == zk &&
              EvalExpr.matchesPlayerFilter g env who p &&
              cond?.all (EvalExpr.evalCondition g env) &&
              EvalExpr.evalObjectPred g env (.live o) pred
          | _ => false

/-- Whether `p` controls an active `StaticPlayRule.grantPlotTopOfLibrary` granting plot (with
plot cost equal to mana cost) to the top card of `p`'s library (Fblthp, Lost on the Range). -/
def topOfLibraryHasGrantedPlot (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  o.zone == .library p && (g.findPlayer? p).bind (·.library.back?) == some o.id &&
    g.battlefieldAndEmblems.any fun src =>
      let srcCtrl := (g.controllerOf src).getD src.owner
      if !g.stillInGame srcCtrl then false
      else
        let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
        (g.staticAbilities src).any fun ab =>
          ab.anyRule fun cond? r =>
            match r with
            | .play (.grantPlotTopOfLibrary who) =>
              EvalExpr.matchesPlayerFilter g env who p &&
                cond?.all (EvalExpr.evalCondition g env)
            | _ => false

/-- All distinct effective `(manaCost, payLife)` costs available to `p` for plotting `o`
from its current zone (CR 702.170a / 116.2k / Fblthp ruling 10618 / Doc Aurlock).
When plotting the top card of `p`'s library under *Fblthp, Lost on the Range* and that card
already has a distinct printed plot cost, returns both the printed plot cost(s) and
Fblthp's mana-cost plot (deduplicated). -/
def plotActionCosts (g : Game) (p : PlayerId) (o : GameObject) : Array (ManaCost × Nat) := Id.run do
  let bc := g.baseCard o
  let printedPlots : Array CostSpec :=
    (g.currentKeywords o).filterMap (fun | .plot cs => some cs | _ => none)
  let fromHand := o.zone == .hand p && isDiscardableCard o
  let fromTopLib :=
    o.zone == .library p && (g.findPlayer? p).bind (·.library.back?) == some o.id &&
      g.mayPlotFromZone p o .library
  let mut rawCosts : Array CostSpec := #[]
  if fromHand then
    for cs in printedPlots do
      if !rawCosts.contains cs then rawCosts := rawCosts.push cs
  else if fromTopLib then
    for cs in printedPlots do
      if !rawCosts.contains cs then rawCosts := rawCosts.push cs
    if g.topOfLibraryHasGrantedPlot p o && !bc.manaCost.symbols.isEmpty then
      let libCs := CostSpec.ofMana bc.manaCost
      if !rawCosts.contains libCs then rawCosts := rawCosts.push libCs
  let mut out : Array (ManaCost × Nat) := #[]
  for cs in rawCosts do
    let rawMana := cs.mana
    let eff : ManaCost × Nat :=
      if fromHand then
        let (inc, red, mreds) := g.plotFromHandCostMods p
        let increased := if inc > 0 then rawMana.addGeneric inc else rawMana
        let afterMana := mreds.foldl (fun acc r => acc.reduceByCost r) increased
        (ManaCost.afterReduction rawMana (afterMana.reduceGeneric red), cs.payLife)
      else
        (rawMana, cs.payLife)
    if !out.contains eff then
      out := out.push eff
  return out

/-- Effective `(manaCost, payLife)` to plot card `o` as `p` (CR 702.170a / 116.2k / Fblthp / Doc Aurlock),
or `none` if `o` cannot be plotted from its current zone. -/
def plotActionCost? (g : Game) (p : PlayerId) (o : GameObject)
    (useLibraryPlotCost : Bool := false) : Option (ManaCost × Nat) :=
  let bc := g.baseCard o
  let printedPlot? : Option CostSpec :=
    (g.currentKeywords o).findSome? (fun | .plot cs => some cs | _ => none)
  let fromHand := o.zone == .hand p && isDiscardableCard o
  let fromTopLib :=
    o.zone == .library p && (g.findPlayer? p).bind (·.library.back?) == some o.id &&
      g.mayPlotFromZone p o .library
  let baseCost? : Option CostSpec :=
    if fromHand && !useLibraryPlotCost then printedPlot?
    else if fromTopLib then
      if useLibraryPlotCost then
        if g.topOfLibraryHasGrantedPlot p o && !bc.manaCost.symbols.isEmpty then
          some (CostSpec.ofMana bc.manaCost)
        else none
      else
        printedPlot?.orElse fun _ =>
          if g.topOfLibraryHasGrantedPlot p o && !bc.manaCost.symbols.isEmpty then
            some (CostSpec.ofMana bc.manaCost)
          else none
    else none
  baseCost?.map fun cs =>
    let rawMana := cs.mana
    if fromHand then
      let (inc, red, mreds) := g.plotFromHandCostMods p
      let increased := if inc > 0 then rawMana.addGeneric inc else rawMana
      let afterMana := mreds.foldl (fun acc r => acc.reduceByCost r) increased
      (ManaCost.afterReduction rawMana (afterMana.reduceGeneric red), cs.payLife)
    else
      (rawMana, cs.payLife)

end Game
end Mtg.Engine
