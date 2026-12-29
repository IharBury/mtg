import Mtg.Engine.Game.Entering
import Mtg.Engine.Game.ManaAbilities.Defs

/-!
# Playing lands and mana abilities (CR 305 / 605)

Land drops, mana sources and their producible types, tapping for mana
with spending restrictions (CR 106.6), and available-mana calculation.
-/

namespace Mtg.Engine
namespace Game

/-- Record that `p` has used a land play this turn, without putting a land
onto the battlefield. Tests use this when the drop itself is not the action. -/
def recordLandPlayed (g : Game) (p : PlayerId) : Game :=
  let snap : EventObject := { id := some ⟨Nat.pow 2 60⟩, controller := some p, owner := p, zone := .outside p }
  g.record (GameEvent.moved g.turnNumber snap (.outside p) (.outside p)
    (after := some snap) (verb := some .playLand) (actor := some p)
    (cause := .specialAction .playLand p))

/-- Back-face land `CardDef` (with front face linked as `otherFace`) when `o` is a
modal double-faced card (`isModalDfc == true`) whose back face is a land (CR 712.3 / 712.9). -/
private def modalLandBackFaceOf? (g : Game) (o : GameObject) : Option CardDef :=
  let bc := g.playBaseCard o
  if !bc.isModalDfc then none
  else
    match bc.otherFace with
    | some back =>
      if back.isLand then
        some { back with
          isToken := bc.isToken
          isModalDfc := true
          otherFace := some { bc with isToken := bc.isToken, isModalDfc := true, otherFace := none } }
      else none
    | none => none

/-- Put `id` onto the battlefield as `p`'s land play and run its enters
processing (CR 305.1). -/
def finishPlayLand (g : Game) (p : PlayerId) (id : ObjectId) (tapped : Bool := false)
    (asBackFace : Bool := false) : Game :=
  match g.findObject? id with
  | none => g
  | some card =>
    let landObj : GameObject :=
      if asBackFace then
        match modalLandBackFaceOf? g card with
        | some bf => { card with printed := bf, status := { card.status with transformed := true } }
        | none => card
      else card
    let fromAnyGy : Bool := match card.zone with | .graveyard _ => true | _ => false
    let gyGrant? :=
      if fromAnyGy then g.staticPlayFromZoneGrants? p landObj .graveyard else none
    let muldrothaLandSlot? : Option (ObjectId × CardType) :=
      if fromAnyGy && gyGrant?.isNone &&
          !g.hasSelfStaticPlayFromZone p landObj (g.baseCard landObj) .graveyard (landsOnly := true) then
        (g.availableMuldrothaSlotsFor p landObj #[.land])[0]?
      else none
    let exileOnceSrc? : Option ObjectId :=
      if card.zone == .exile then
        (g.exiledBySourcePlayPermission? p card).bind (·.onceSourceId?)
      else
        match card.zone with
        | .graveyard _ =>
          ((g.playPermissionsFor p card).find? (fun pm => pm.fromGraveyard && pm.landsAllowed)).bind (·.onceSourceId?)
        | _ => none
    let g :=
      match (gyGrant?.bind (·.1)).orElse (fun _ => exileOnceSrc?) with
      | some onceSrc => g.record (GameEvent.optionalOnceActed g.turnNumber p onceSrc)
      | none => g
    let g :=
      match muldrothaLandSlot? with
      | some (mId, ct) =>
        g.record (GameEvent.muldrothaTypeUsed g.turnNumber p mId ct
          (cause := some (.specialAction .playLand p)))
      | none => g
    let permLandTapped : Bool :=
      if card.zone == .exile then
        let landPerms := (g.playPermissionsFor p card).filter (·.landsAllowed)
        !landPerms.isEmpty && landPerms.all (·.landEntersTapped)
      else false
    let ownerDrawPerm : Bool :=
      card.zone == .exile &&
        (g.playPermissionsFor p card).any (fun pm => pm.landsAllowed && pm.ownerDrawsOnPlay)
    let dealDamageEachPlayerPerm? : Option (Nat × Option ObjectId) :=
      if card.zone == .exile then
        (g.playPermissionsFor p card).findSome? fun pm =>
          if pm.landsAllowed && pm.dealDamageToEachPlayerOnPlay > 0 then
            some (pm.dealDamageToEachPlayerOnPlay, pm.dealDamageSourceId?)
          else none
      else none
    let reflexiveFoodSrc? : Option GameObject :=
      if card.zone == .library p then g.staticPlayReflexiveFoodSource? p card .library else none
    let (g, newId) := g.putOntoBattlefield id p
      (tapped := tapped || permLandTapped)
      (nightBack := asBackFace)
      (verb := some .playLand) (actor := some p)
      (cause := some (.specialAction .playLand p))
    let g :=
      match gyGrant?.bind (·.2.1) with
      | some lifeGain =>
        if (g.findObject? newId).any GameObject.isOnBattlefield then
          g.createEffect
            (.layered (.objects #[newId])
              (.abilities { triggeredAbilities := #[serraParagonDieTrigger lifeGain] } .none)
              .indefinite)
            (cause := some (.specialAction .playLand p))
        else g
      | none => g
    let cardName :=
      if asBackFace then landObj.printed.name
      else if isFaceDownExiled card then (g.unmaskedCopiableValues card).name
      else g.name card
    let g := g.logMsg s!"{g.playerName p} plays {cardName}"
    let g :=
      if ownerDrawPerm && g.stillInGame p then
        let drawEff : Effect := { body := .player (.drawCards (.ownerOf .triggerSubject) (.const 1)) }
        let drawAb : TriggeredAbility := TriggeredAbility.ofPattern .thisEnters drawEff.body (word := .whenever)
        g.recordReflexiveTrigger {
          controller := p
          source := card
          ability := drawAb
          pattern := drawAb.pattern
          causeId := some card.id
          cause := some card
          causeController := some card.owner
          eventCause := some (.specialAction .playLand p)
          abilityEffect := some drawEff
          isReflexive := true
          checked := true }
      else g
    let g :=
      match dealDamageEachPlayerPerm? with
      | some (dmgAmt, srcId?) =>
        if g.stillInGame p then
          let srcObj := (srcId?.bind g.damageSourceById?).getD card
          let dmgEff : Effect := { body := .damage (.deal .this (.players .eachPlayer) (.const (Int.ofNat dmgAmt))) }
          let dmgAb : TriggeredAbility := TriggeredAbility.ofPattern .thisEnters dmgEff.body (word := .when)
          g.recordReflexiveTrigger {
            controller := p
            source := srcObj
            ability := dmgAb
            pattern := dmgAb.pattern
            causeId := some card.id
            cause := some card
            causeController := some p
            eventCause := some (.specialAction .playLand p)
            abilityEffect := some dmgEff
            isReflexive := true
            checked := true }
        else g
      | none => g
    let g :=
      match reflexiveFoodSrc? with
      | some srcObj =>
        if g.stillInGame p then
          let foodEff : Effect := { body := Instruction.createTokensFixed .food 1 }
          let foodAb : TriggeredAbility := TriggeredAbility.ofPattern .thisEnters foodEff.body (word := .when)
          g.recordReflexiveTrigger {
            controller := p
            source := srcObj
            ability := foodAb
            pattern := foodAb.pattern
            causeId := some card.id
            cause := some card
            causeController := some p
            eventCause := some (.specialAction .playLand p)
            abilityEffect := some foodEff
            isReflexive := true
            checked := true }
        else g
      | none => g
    if let .chooseReplacement .. := g.pending then
      g.chainWork (.afterLastPermanentEnters (some id) (isPlayLand := true))
    else
      match g.findObject? newId with
      | some entered =>
        if !entered.isOnBattlefield then g
        else
          let g := if entered.status.tapped then g.logMsg s!"{g.name entered} enters tapped" else g
          g.afterLandEnters entered
      | none => g

def playLandWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (id : ObjectId) : Except String Game := do
  if !g.canPlayLand p then
    throw "Can't play a land now (CR 116.2a / 305.3)"
  let some card := g.findObject? id | throw "no such object"
  if !g.mayPlay p card then
    throw (g.playZoneError p card)
  let isLandCard := if isFaceDownExiled card then (g.unmaskedCopiableValues card).isLand else g.isLand card
  if !isLandCard then
    throw s!"{if isFaceDownExiled card then (g.unmaskedCopiableValues card).name else g.name card} is not a land"
  if !g.mayPlayLand p card then
    throw (g.playLandZoneError p card)
  let (g, stop, _) := g.withProtectedTaskPrefix fun g =>
    (g.withPushedTask (.driver (.receivePriority p)) fun g => g.finishPlayLand p id, ())
  return drain g stop

/-- Play the land back face of a modal double-faced card `id` (CR 712.8b / 305.1). -/
def playBackFaceLandWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (id : ObjectId) :
    Except String Game := do
  if !g.canPlayLand p then
    throw "Can't play a land now (CR 116.2a / 305.3)"
  let some card := g.findObject? id | throw "no such object"
  let some backFace := modalLandBackFaceOf? g card
    | throw s!"{g.name card} has no modal land back face (CR 712.8b)"
  let backObj : GameObject := { card with printed := backFace, status := { card.status with transformed := true } }
  if !g.mayPlayLand p backObj then
    throw (g.playLandZoneError p backObj)
  let (g, stop, _) := g.withProtectedTaskPrefix fun g =>
    (g.withPushedTask (.driver (.receivePriority p)) fun g =>
      g.finishPlayLand p id (asBackFace := true), ())
  return drain g stop

def manaSources (g : Game) (p : PlayerId) : Array (GameObject × Array ManaType) :=
  g.permanentsOf p |>.filterMap (fun o =>
    let types := g.manaAbilitiesOf o
    if types.isEmpty || o.status.tapped || g.cantBecomeTappedExceptAttacking o then none
    else if g.hasSummoningSickness o &&
        !(g.isCreature o && g.activatesAsThoughHaste p) then none
    else some (o, types))

/-- Permanents `p` currently controls with this subtype. -/
def countSubtype (g : Game) (p : PlayerId) (subtype : CardSubtype) : Nat :=
  (g.permanentsOf p).filter (fun o => g.hasSubtype o subtype) |>.size

/-- Mana in `p`'s pool plus mana from each of their untapped sources, skipping
any source in `excludeIds` (used when `{T}` or tap-cost picks reserve those
permanents). Each source is counted as its first mana type (green for any color),
with its spending restriction (leaving `.mountainExtraRed` extra `{R}`
unrestricted). -/
def availableManaExceptIds (g : Game) (p : PlayerId) (excludeIds : Array ObjectId) : ManaPool :=
  (g.manaSources p).foldl
    (fun pool (src, types) =>
      if excludeIds.contains src.id then pool
      else
        let defs := g.manaAbilityDefs src
        let green := ManaType.colored .green
        let ordered :=
          if types.size ≥ 5 && types.contains green then
            #[green] ++ types.filter (· != green)
          else types
        let evalType (t : ManaType) :
            Option (Array ManaType × Option ManaSpendRestriction × Array SpellRiderSpec × (Nat × Nat × Nat)) :=
          match g.manaAbilityIndexForWithDefs src defs t (plainOnly := true) with
          | some i =>
            match defs[i]? with
            | some d =>
              let base := (d.output.withType t).getD #[]
              let extra := g.extraMountainRedFromTap src base
              let isUnr := if d.restriction.isNone then 1 else 0
              some (base, d.restriction, d.riders, (isUnr, base.size + extra.size, extra.size))
            | none => none
          | none => none
        let best? :=
          ordered.foldl (fun acc? t =>
            match evalType t with
            | none => acc?
            | some info@(_, _, _, sc) =>
              match acc? with
              | none => some info
              | some (_, _, _, bestSc) =>
                if sc.1 > bestSc.1 ||
                    (sc.1 == bestSc.1 && sc.2.1 > bestSc.2.1) ||
                    (sc.1 == bestSc.1 && sc.2.1 == bestSc.2.1 && sc.2.2 > bestSc.2.2) then
                  some info
                else acc?) none
        match best? with
        | some (base, r, riders, _) =>
          let extra := g.extraMountainRedUnitsFromTap src base
          let isTreasure := g.hasSubtype src .treasure
          let isArtifact := g.hasType src .artifact
          let isCreature := g.isCreature src
          let isSnow := g.hasSupertype src .snow
          let isLegendary := g.hasSupertype src .legendary
          (addRestrictedMana pool base r riders (source := some src.id) (fromTreasure := isTreasure)
            (fromArtifact := isArtifact) (fromCreature := isCreature) (fromSnow := isSnow) (fromLegendary := isLegendary)).addUnits extra
        | none => pool)
    (((g.findPlayer? p).map (·.manaPool)).getD {})

/-- Mana in `p`'s pool plus mana from each of their untapped sources, skipping
`exclude` (used when that source's `{T}` is part of an activation cost).
Each source is counted as its best unrestricted/max-yield mana type (green for
five-color ties), with its spending restriction. -/
def availableManaExcept (g : Game) (p : PlayerId) (exclude : Option ObjectId) : ManaPool :=
  g.availableManaExceptIds p exclude.toArray

/-- Mana in `p`'s pool plus mana from each of their untapped sources. -/
def availableMana (g : Game) (p : PlayerId) : ManaPool :=
  g.availableManaExceptIds p #[]

/-- Mana types `src` can produce that may be spent on `prop` (CR 106.6). -/
def usableManaTypesForProposed (g : Game) (src : GameObject) (types : Array ManaType)
    (prop : ProposedSpell) : Array ManaType :=
  let defs := g.manaAbilityDefs src
  types.filter fun t =>
    match g.manaAbilityIndexForWithDefs src defs t (plainOnly := true) (prop? := some prop) with
    | some i =>
      match defs[i]? with
      | some d =>
        let base := (d.output.withType t).getD #[]
        g.restrictionAllowsProposed d.restriction prop ||
          (!(g.extraMountainRedFromTap src base).isEmpty && g.restrictionAllowsProposed none prop)
      | none => false
    | none => false

/-- Untapped mana sources `p` may activate while paying `prop` (CR 601.2g).
Sources reserved for `{T}` or another battlefield-source cost, or whose mana
cannot be spent on this spell or ability, are omitted. -/
def manaSourcesForProposed (g : Game) (p : PlayerId) (prop : ProposedSpell) :
    Array (GameObject × Array ManaType) :=
  let sinceIdx := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size
  let propTapReserved := g.proposedTapReservedIds prop sinceIdx
  (g.manaSources p).filterMap (fun (src, types) =>
    if propTapReserved.contains src.id then
      none
    else
      let usable := g.usableManaTypesForProposed src types prop
      if usable.isEmpty then none
      else some (src, usable))

/-- Minimum number of mana units needed to pay `cost` (1 per colored,
colorless, hybrid, or twobrid symbol, plus generic; `{X}` is 0). -/
def minManaUnitsForCost (cost : ManaCost) : Nat :=
  cost.symbols.foldl
    (fun acc s =>
      match s with
      | .generic n => acc + n
      | .colored _ | .colorless | .hybrid _ _ | .colorlessHybrid _ | .twobrid _ | .snow | .legendary => acc + 1
      | .phyrexian _ | .hybridPhyrexian _ _ | .phyrexianColorless | .landDrop | .x => acc)
    0

/-- Collapse multiple colored mana types on `src` that have zero symbols in
`cost` (`cost.symbolsIncludingColor c == 0`) and identical single-unit output
and restriction to a single representative, avoiding exponential branching on
any-color sources (CR 106.1 / 605). -/
def dedupZeroReqManaTypes (g : Game) (src : GameObject) (types : Array ManaType)
    (cost : ManaCost) (prop? : Option ProposedSpell := none)
    (spend : ManaSpend := {}) : Array ManaType :=
  if types.size ≤ 1 then types
  else Id.run do
    let defs := g.manaAbilityDefs src
    let mut out : Array ManaType := #[]
    let mut seenZero : Array (Option ManaSpendRestriction × Nat) := #[]
    for t in types do
      match t with
      | .colored c =>
        let (base, r) :=
          match g.manaAbilityIndexForWithDefs src defs t (plainOnly := true) (prop? := prop?) (spend := spend) with
          | some i =>
            match defs[i]? with
            | some d => ((d.output.withType t).getD #[], d.restriction)
            | none => (#[], none)
          | none => (#[], none)
        let extra := g.extraMountainRedFromTap src base
        if !spend.spendColorAsAny.contains c && cost.symbolsIncludingColor c == 0 && base == #[t] then
          let rn := (r, extra.size)
          if !seenZero.contains rn then
            seenZero := seenZero.push rn
            out := out.push t
        else
          out := out.push t
      | .colorless =>
        out := out.push t
    return out

/-- Whether `p` controls an untapped plain `{T}` mana ability whose output currently
produces 0 mana (`d.output.producibleTypes.isEmpty && d.output.allows #[]`) and can still be
legally activated to tap the permanent (CR 605.3a–b). -/
def hasUsableZeroOutputTapManaAbility (g : Game) (p : PlayerId) : Bool :=
  (g.permanentsOf p).any fun o =>
    (g.manaAbilityDefs o).any fun d =>
      g.isPlainTapManaAbilityDef p o d &&
        g.manaAbilityDefUsable p o d &&
        d.output.producibleTypes.isEmpty && d.output.allows #[] &&
        !o.status.tapped &&
        !(g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p))

end Game
end Mtg.Engine

