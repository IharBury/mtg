import Mtg.Engine.Game.Layers.Layer7

/-!
# Single-Pass CR 113.7a / 613.1 `Game.snapshot`

Materializes an `EventObject` snapshot of a `GameObject` with full Layer 1–7
characteristics, combat designations, and Layer-6 ability summaries.
-/

namespace Mtg.Engine
namespace Game

@[noinline] private def snapshotPowerToughness (g : Game) (o : GameObject) (bc : CardDef)
    (isCrea : Bool) : Option Int × Option Int :=
  if o.isLkiSnapshot then
    (o.printed.powerValue, o.printed.toughnessValue)
  else if o.zone == .battlefield then
    let wantP := isCrea || bc.power.isSome
    let wantT := isCrea || bc.toughness.isSome
    if wantP || wantT then
      let (p, t) := g.snapshotPT o
      (if wantP then some p else none, if wantT then some t else none)
    else (none, none)
  else
    let lkp := g.lastKnownPowerOf? o.id
    let lkt := g.lastKnownToughnessOf? o.id
    let needP := lkp.isNone && (isCrea || bc.power.isSome)
    let needT := lkt.isNone && (isCrea || bc.toughness.isSome)
    if needP || needT then
      let (p, t) := g.snapshotPT o
      (lkp.orElse (fun _ => if needP then some p else none),
       lkt.orElse (fun _ => if needT then some t else none))
    else (lkp, lkt)

@[noinline] private def snapshotManaValue (g : Game) (o : GameObject) (bc : CardDef) : Nat :=
  if o.status.faceDown && (o.zone == .battlefield || o.zone == .stack) then 0
  else if o.zone == .battlefield && o.meldCards.isSome && !g.isCopyObject o then
    -- CR 713.5c / 202.3c: The mana value of a melded permanent is the sum of the
    -- mana values of its front faces; a copy of a melded permanent has mana value 0.
    match o.meldCards with
    | some (cardA, cardB) => cardA.manaCost.manaValue + cardB.manaCost.manaValue
    | none => 0
  else
    -- CR 202.3a–b / 712.6d–e / 707.8a: a real transformed nonmodal DFC or CR 707.8a double-faced
    -- token uses its front face's mana cost (712.6d), a modal DFC back face uses its own face's
    -- mana cost (712.6e), and a copy of a back face has mana value 0.
    let mc :=
      if !g.isCopyObject o && bc.manaCost.symbols.isEmpty && !bc.isLand && !bc.isModalDfc &&
          (o.status.transformed ||
            (o.printed.isToken && bc.otherFace.any (fun f => !f.manaCost.symbols.isEmpty))) then
        (bc.otherFace.map (·.manaCost)).getD bc.manaCost
      else bc.manaCost
    let splitExtra :=
      if o.zone != .stack && !o.isLkiSnapshot then
        (bc.splitFace.map (·.manaCost.manaValue)).getD 0
      else 0
    if o.zone != .stack then mc.manaValue + splitExtra
    else if o.isLkiSnapshot then
      match o.chosenX with
      | some x => (mc.substituteX x).manaValue + splitExtra
      | none => mc.manaValue + splitExtra
    else if !mc.symbols.contains .x then
      mc.manaValue + splitExtra
    else
      let x := (o.chosenX.orElse (fun _ => g.chosenXOf? o.id)).getD 0
      (mc.substituteX x).manaValue + splitExtra

@[noinline] private def snapshotAttackingAlone (g : Game) (o : GameObject) : Bool :=
  if o.isLkiSnapshot then (o.lkiLayer6.map (·.attackingAlone)).getD false
  else
    o.status.attacking &&
      (g.battlefield.filter (fun x => x.status.attacking)).size == 1

@[noinline] private def snapshotRingBearer (g : Game) (o : GameObject) (ctrl? : Option PlayerId) :
    Bool :=
  if o.isLkiSnapshot then (o.lkiLayer6.map (·.ringBearer)).getD false
  else o.isOnBattlefield &&
    g.players.any (fun pl => pl.ringBearerId == some o.id && ctrl? == some pl.id)

@[noinline] def snapshotIsCopy (g : Game) (o : GameObject) : Bool :=
  o.isCopy || (g.layerSummary.hasCopy && g.hasActiveCopy o)

/-- Snapshot `o` as an `EventObject` with Layer 1–7 characteristics (CR 113.7a / 613.1). -/
def snapshot (g : Game) (o : GameObject) : EventObject :=
  let cv := g.copiableValues o
  let bc :=
    if o.zone == .battlefield && !o.status.faceDown && !o.isLkiSnapshot && cv.isRoomCard then
      cv.roomActiveCardDef o.status.leftDoorUnlocked o.status.rightDoorUnlocked
    else cv
  let ctrl? := g.controllerOf o
  let l4 := g.evalLayer4Full o
  let isCrea := l4.types.contains .creature
  let l6 := g.evalLayer6Fast o
  let curKw := l6.kw
  let (pw, tg) := snapshotPowerToughness g o bc isCrea
  let mv := snapshotManaValue g o bc
  let (bpw, btg) : Option Int × Option Int :=
    if !isCrea then (none, none)
    else if o.isLkiSnapshot then (o.printed.powerValue, o.printed.toughnessValue)
    else
      let (bp, bt) := g.characteristicBasePT o
      (some bp, some bt)
  let isAtk := o.status.attacking || o.lkiLayer6.any (·.attacking)
  { id := some o.id
    controller := ctrl?
    defaultController := o.defaultController
    owner := o.owner
    name := g.name o
    colors := g.colors o
    manaValue := mv
    supertypes := l4.supertypes
    types := l4.types
    subtypes := l4.subtypes
    power := pw
    toughness := tg
    basePower := bpw
    baseToughness := btg
    loyalty := bc.loyalty.map Int.toNat
    keywords := curKw
    toxic := KeywordAbility.toxicTotal curKw
    staticAbilities := l6.staticsWithTs.map Prod.fst
    triggeredAbilities := l6.triggers
    zone := o.zone
    tapped := o.status.tapped
    attacking := isAtk
    blocked := isAtk && o.status.blocked
    attackingAlone := snapshotAttackingAlone g o
    blocking := !o.status.blocking.isEmpty
    blockingIds := o.status.blocking
    phasedOut := o.status.phasedOut
    faceDown := o.status.faceDown
    manifested := o.status.manifested
    faceDownForest := o.status.faceDownForest
    faceDownCyberman := o.status.faceDownCyberman
    faceDownWard := o.status.faceDownWard
    transformed := o.status.transformed
    prepared := o.status.prepared
    harnessed := o.status.harnessed
    saddled := o.status.saddled
    solved := o.status.solved
    suspected := o.status.suspected
    monstrous := o.status.monstrous
    monstrosityX := o.status.monstrosityX
    renowned := o.status.renowned
    classLevel := o.status.classLevel
    echoUnpaid := o.status.echoUnpaid
    bestowed := o.status.bestowed
    escaped := o.status.escaped
    escapeReplacementApplied := o.status.escapeReplacementApplied
    warpedTurn := o.status.warpedTurn
    modified :=
      o.isOnBattlefield &&
        (!o.status.counters.isEmpty ||
          g.battlefield.any fun att =>
            att.attachedTo == some o.id &&
              let attL4 := g.evalLayer4Full att
              (attL4.types.contains .artifact && attL4.subtypes.contains .equipment) ||
              (attL4.types.contains .enchantment && attL4.subtypes.contains .aura &&
                ctrl?.isSome && g.controllerOf att == ctrl?))
    goaded := o.status.goaded || o.lkiLayer6.any (·.goaded)
    goadedBy := o.status.goadedBy
    goadedUntilNextTurnOf := o.status.goadedUntilNextTurnOf
    ringBearer := snapshotRingBearer g o ctrl?
    attachedTo := o.attachedTo
    attachedToPlayer := o.attachedToPlayer
    notedManaType := o.status.notedManaType
    counters := o.status.toCounterBag
    token := o.printed.isToken
    isCopy := snapshotIsCopy g o
    isCommander := o.isCommander
    changeling := KeywordAbility.hasSimple curKw .changeling
    chosenOdd := o.status.chosenOdd
    chosenCreatureType := o.status.chosenCreatureType
    chosenPlaneswalkerType := o.status.chosenPlaneswalkerType
    notedCreatureTypes := o.status.notedCreatureTypes
    chosenColor := o.status.chosenColor
    chosenColors := o.status.chosenColors
    hauntingId := o.status.hauntingId
    chosenName := o.status.chosenName
    chosenCardType := o.status.chosenCardType
    craftedWith := o.status.craftedWith
    chosenBasicLandType := o.status.chosenBasicLandType
    chosenAnchor := o.status.chosenAnchor
    chosenNumber := o.status.chosenNumber
    etbLifePaid := o.status.etbLifePaid
    chosenPlayer := o.status.chosenPlayer
    secondChosenPlayer := o.status.secondChosenPlayer
    pairedWith := o.status.pairedWith
    protector := o.status.protector
    leftDoorUnlocked := o.status.leftDoorUnlocked
    rightDoorUnlocked := o.status.rightDoorUnlocked
    summoningSick := o.status.summoningSick
    attackingTarget := o.status.attackingTarget
    printed := some o.printed
    copiable := some cv
    adventurerCard := o.adventurerCard
    chosenX := o.chosenX
    castTimeMaxPower := o.castTimeMaxPower
    castTimeControlledSubtypes := o.castTimeControlledSubtypes
    retainsPrintedAbilities := some l6.retainsBase
    prowessCount := if o.isOnBattlefield || o.isLkiSnapshot then l6.prowessCount else 0
    ironFistTapGrants := l6.ironFistCount
    wardCosts := l6.wards
    activatedAbilities := some (g.finishActivatedAbilities o l6.activated l6.strippedAllAbilities) }

end Game
end Mtg.Engine
