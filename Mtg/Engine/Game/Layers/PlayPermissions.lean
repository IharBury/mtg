import Mtg.Engine.Game.Layers.Layer7

/-!
# Exile/Graveyard Play Permissions & CDA Face Queries (`Layers.PlayPermissions`)

Exile/graveyard play-permission resolution (`mayCastExiledBySource`,
`playPermissionsFor`, `activePlayPermissions`) and face-level CDA / printed-cost
queries (`actualPrintedManaCost?`, `faceCdaCharacteristics`), compiling in
parallel with `Layers.CombatQueries` and `Layers.Snapshot`.
-/

namespace Mtg.Engine
namespace Game

private def latestExileToStackAfter? (g : Game) (id : ObjectId) :
    Option (Option ObjectId × Option PlayerId) := Id.run do
  for h : rev in [0:g.events.size] do
    have hrev : rev < g.events.size := h.upper
    let i := g.events.size - 1 - rev
    match (g.events[i]'(by omega)).change with
    | .rules (.zone (.moved before after fromZ toZ ..)) =>
      if fromZ == .exile && toZ == .stack && (before.id == some id || after.id == some id) then
        return some (after.id, after.controller)
      if (fromZ == .exile && toZ != .stack && (before.id == some id || after.id == some id)) ||
          (toZ != .stack && after.id == some id) then
        return none
    | .rules (.zone (.created obj _)) =>
      if obj.id == some id && obj.zone != .stack then
        return none
    | .engine (.materializeObject obj _ _) =>
      if obj.id == id && obj.zone != .stack then
        return none
    | _ => pure ()
  return none

/-- Null Summoner / Maralen, Fae Ascendant / Dawnhand Dissident / Tinybones, Bauble Burglar:
return `(PlayPermission, extraCost?)` when `p` may play/cast card `o` from exile via either a
linked-exile static ability (`linkedExile := true`) on `o.exiledBy` or a non-linked battlefield
static ability (`linkedExile := false`, `thisCardOnly := false`, e.g. Tinybones's stash-counter
permission). -/
def exiledBySourcePlaySpec? (g : Game) (p : PlayerId) (o : GameObject)
    (nonLinkedCands? : Option (Array GameObject) := none) :
    Option (PlayPermission × Option CostSpec) :=
  if o.zone != .exile then none
  else
    let matchSource (src : GameObject) (srcCtrl : PlayerId) (wantLinked : Bool) :
        Option (PlayPermission × Option CostSpec) :=
      (g.staticAbilities src).findSome? fun ab =>
        match ab with
        | .ruleModifying cond? rm =>
          if !cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then none
          else
            rm.flatten.findSome? fun r =>
              match r with
              | .play (.mayPlayFrom (who := who) (fromZone := .exile) (pred := pred)
                  (landsAllowed := landsAllowed) (linkedExile := linkedExile)
                  (castAnyColorMana := castAnyColorMana) (freeCast := freeCast)
                  (onceEachTurn := onceEachTurn) (zoneOwner? := zoneOwner?)
                  (extraCost? := extraCost?) (exiledThisTurnOnly := exiledThisTurnOnly)
                  (asFlash := asFlash) (duringYourTurnOnly := duringYourTurnOnly)
                  (castAnyTypeMana := castAnyTypeMana) (thisCardOnly := false)
                  (payLifeInsteadOfMana := payLifeInsteadOfMana)
                  (enterCounter? := enterCtr?)
                  (notOwnedByCaster := notOwnedByCaster) ..) =>
                if linkedExile != wantLinked then none
                else
                  let turnOk :=
                    if !exiledThisTurnOnly then true
                    else
                      let (lo, hi) := g.turnEventRange g.turnNumber
                      GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
                        match e.change with
                        | .rules (.zone (.moved _ after fromZ .exile ..)) =>
                          fromZ != .exile && after.id == some o.id
                        | _ => false) lo hi
                  let yourTurnOk := !duringYourTurnOnly || g.isOnActiveTeam p
                  let perPlayerOnce := onceEachTurn && who != .you
                  let onceOk :=
                    !onceEachTurn ||
                      if perPlayerOnce then !g.optionalOnceUsedByPlayerThisTurn p src.id
                      else !g.optionalOnceUsedThisTurn src.id
                  let ownerOk :=
                    zoneOwner?.all (fun zf => g.matchStaticPlayerFilterFull src srcCtrl zf o.owner)
                  let notOwnedOk := !notOwnedByCaster || o.owner != p
                  let evalO := if linkedExile then unmaskExiledForPlay o else o
                  if turnOk && yourTurnOk && onceOk && ownerOk && notOwnedOk &&
                      g.matchStaticPlayerFilterFull src srcCtrl who p &&
                      g.evalStaticPredFull src srcCtrl evalO pred then
                    some ({ player := p
                            anyMana := castAnyColorMana || castAnyTypeMana
                            withoutManaCost := freeCast
                            payLifeEqualManaValue := payLifeInsteadOfMana
                            landsAllowed := landsAllowed
                            asFlash := asFlash
                            extraCost? := extraCost?
                            onceSourceId? := if onceEachTurn then some src.id else none
                            oncePerPlayer := perPlayerOnce
                            enterCounter? := enterCtr? }, extraCost?)
                  else none
              | _ => none
        | _ => none
    let linked? : Option (PlayPermission × Option CostSpec) :=
      match o.exiledBy.bind g.findObject? with
      | some src =>
        let srcCtrl := (g.controllerOf src).getD src.owner
        if src.isOnBattlefield && g.stillInGame srcCtrl then matchSource src srcCtrl true else none
      | none => none
    linked?.orElse fun _ =>
      let cands := nonLinkedCands?.getD (g.boardStaticsCandidates staticHasNonLinkedExilePlay)
      cands.findSome? fun src =>
        let srcCtrl := (g.controllerOf src).getD src.owner
        if g.stillInGame srcCtrl then matchSource src srcCtrl false else none

/-- Synthetic `PlayPermission` when `p` may cast `o` via a linked-exile static ability. -/
def exiledBySourcePlayPermission? (g : Game) (p : PlayerId) (o : GameObject) : Option PlayPermission :=
  (g.exiledBySourcePlaySpec? p o).map Prod.fst

/-- Extra `CostSpec` required when casting `o` via a linked-exile static ability (e.g. Dawnhand Dissident). -/
def exiledBySourceExtraCost? (g : Game) (p : PlayerId) (o : GameObject) : Option CostSpec :=
  (g.exiledBySourcePlaySpec? p o).bind Prod.snd

/-- Null Summoner / Maralen, Fae Ascendant / Dawnhand Dissident: `p` may cast a card it exiled via a `.play (.mayPlayFrom .you .exile .. (linkedExile := true))` static. -/
def mayCastExiledBySource (g : Game) (p : PlayerId) (o : GameObject)
    (nonLinkedCands? : Option (Array GameObject) := none) : Bool :=
  (g.exiledBySourcePlaySpec? p o nonLinkedCands?).isSome

/-- Stable per-card-type slot offset for one-per-nonland-card-type play permissions (e.g. Aminatou's Augury). -/
def cardTypeSlotOffset : CardType → Nat
  | .artifact => 0
  | .battle => 1
  | .creature => 2
  | .enchantment => 3
  | .instant => 4
  | .land => 5
  | .planeswalker => 6
  | .sorcery => 7
  | .kindred => 8
  | .dungeon => 9
  | .plane => 10
  | .phenomenon => 11
  | .vanguard => 12
  | .scheme => 13
  | .conspiracy => 14

/-- Relax `.isKind .spell` (which checks `zone == .stack`) to `.not (.hasType .land)` when
evaluating a `PlayPermission.filter?` against a card outside the stack (CR 112.1 / 601.2). -/
private def relaxPlayPermFilterPred (pred : ObjectPred) : ObjectPred :=
  ExprTransform.mapObjectPred
    { onObjectPred := fun | .isKind .spell => .not (.hasType .land) | p => p } pred

/-- Un-substituted printed mana cost of `card` when cast as `face` (`none` when
cast face-down via Morph, whose mana value is `0` per CR 702.37c / 708.2a).
Recognizes Prototype, Adventure, Omen, Prepare, split-card halves, and modal
back faces (CR 709.3 / 712.8 / 715.3 / 719.3b / 721.3) while ignoring
alternative payment costs substituted onto `face.manaCost` (CR 118.9c). -/
def actualPrintedManaCost? (g : Game) (card : GameObject) (face : CardDef) : Option ManaCost :=
  if (card.zone != .exile && card.status.faceDown) || face.name == "" then none
  else
    let bc :=
      if card.zone == .exile && card.status.faceDown then g.unmaskedCopiableValues card
      else g.baseCard card
    let protoCost? : Option ManaCost :=
      if face.name == bc.name then
        bc.prototypeSpec?.bind fun (mc, p, t) =>
          if face.manaCost == mc &&
              face.power == some (.fixed p) &&
              face.toughness == some (.fixed t) then
            some mc
          else none
      else none
    match protoCost? with
    | some mc => some mc
    | none =>
      match bc.adventure.filter (·.name == face.name) with
      | some adv => some adv.manaCost
      | none =>
        match bc.omenFace.filter (·.name == face.name) with
        | some om => some om.manaCost
        | none =>
          match bc.prepareFace.filter (·.name == face.name) with
          | some pf => some pf.manaCost
          | none =>
            match bc.splitFace.filter (·.name == face.name) with
            | some sf => some sf.manaCost
            | none =>
              match bc.otherFace with
              | some of =>
                if of.name == face.name then
                  -- CR 712.6e / 712.6b,d / 202.3b: MDFC back face uses its own mana cost; TDFC back face uses front face's mana cost for mana value.
                  if of.manaCost.symbols.isEmpty then some bc.manaCost else some of.manaCost
                else if card.status.transformed && !g.isCopyObject card &&
                    bc.manaCost.symbols.isEmpty && !of.manaCost.symbols.isEmpty then
                  some of.manaCost
                else
                  match of.adventure.filter (·.name == face.name) with
                  | some adv => some adv.manaCost
                  | none =>
                    match of.prepareFace.filter (·.name == face.name) with
                    | some pf => some pf.manaCost
                    | none => some bc.manaCost
              | none => some bc.manaCost

/-- Whether `perm.filter?` and any mana-value cap (`maxManaValue?` / `maxManaValueExclusive?`)
accept `o` when played or cast using the characteristics of `face?` (`none` uses `o`'s
current/front face, restoring the actual printed mana cost per CR 118.9c so alternative
payment costs such as Overload do not alter the spell's mana value or colors). -/
def playPermMatchesFace (g : Game) (o : GameObject) (perm : PlayPermission)
    (face? : Option CardDef) : Bool :=
  let unmasked := unmaskExiledForPlay o
  let bc := g.playBaseCard o
  let actualFace? : Option CardDef :=
    face?.map fun fc =>
      match g.actualPrintedManaCost? o fc with
      | some mc => if mc == fc.manaCost then fc else { fc with manaCost := mc }
      | none => if fc.name.isEmpty then { fc with manaCost := { symbols := #[] } } else fc
  let faceObj : GameObject :=
    match face?, actualFace? with
    | none, _ => unmasked
    | some origFc, some fc =>
      if !fc.name.isEmpty && fc == bc then unmasked
      else
        let isTdfcBack :=
          bc.otherFace.any (fun of => of.name == origFc.name && of.manaCost.symbols.isEmpty) ||
            (unmasked.status.transformed && !g.isCopyObject unmasked &&
              bc.manaCost.symbols.isEmpty && bc.otherFace.any (!·.manaCost.symbols.isEmpty))
        if isTdfcBack then
          let frontRef :=
            if unmasked.status.transformed then bc.otherFace
            else some { bc with isToken := bc.isToken, otherFace := none }
          { unmasked with
            printed := { origFc with manaCost := ManaCost.empty, otherFace := frontRef }
            status := { unmasked.status with faceDown := false, transformed := true } }
        else
          { unmasked with
            printed := fc
            status := { unmasked.status with faceDown := false, transformed := false } }
    | _, none => unmasked
  let predOk :=
    match perm.filter? with
    | none => true
    | some pred =>
      let relaxedPred := relaxPlayPermFilterPred pred
      g.evalStaticPredFull faceObj perm.player faceObj relaxedPred
  let mvOk :=
    if perm.maxManaValue?.isNone && perm.maxManaValueExclusive?.isNone then true
    else
      let isLandFace :=
        match actualFace? with
        | some fc => fc.isLand
        | none => g.isLand unmasked
      if isLandFace && perm.landsAllowed then true
      else
        let mv :=
          match actualFace? with
          | some fc => if fc.name.isEmpty then 0 else fc.manaValue
          | none => g.objectManaValue unmasked
        perm.maxManaValue?.all (mv ≤ ·) &&
          perm.maxManaValueExclusive?.all (mv < ·)
  predOk && mvOk

/-- Whether `perm.filter?` and any mana-value cap (`maxManaValue?` / `maxManaValueExclusive?`)
accept at least one castable or playable face of `o` permitted by `perm` (front face, split
halves, Adventure, Omen, modal back face, Prototype, or face-down Morph/Disguise; CR 601.2 /
708.2a / 709.3 / 712.8 / 715.3 / 719.3 / 721.3). -/
def playPermMatchesAnyCastableFace (g : Game) (o : GameObject) (perm : PlayPermission) : Bool :=
  if perm.filter?.isNone && perm.maxManaValue?.isNone && perm.maxManaValueExclusive?.isNone then
    true
  else
    let evalO := unmaskExiledForPlay o
    let bc := g.playBaseCard o
    let frontOk :=
      !perm.asAdventureOnly &&
        if bc.isSplitCard then
          let lf := bc.leftSplitCardDef
          (!lf.isLand && g.playPermMatchesFace o perm (some lf)) ||
            (bc.rightSplitCardDef?.any fun rf => !rf.isLand && g.playPermMatchesFace o perm (some rf))
        else
          (!g.isLand evalO || perm.landsAllowed) && g.playPermMatchesFace o perm none
    let advOk :=
      !perm.fromAdventure &&
        bc.adventure.any fun adv =>
          let f := adv.toCardDef
          !f.isLand && g.playPermMatchesFace o perm (some f)
    let omenOk :=
      !perm.asAdventureOnly &&
        bc.omenFace.any fun om =>
          let f := om.toCardDef
          !f.isLand && g.playPermMatchesFace o perm (some f)
    let backOk :=
      !perm.asAdventureOnly &&
        bc.otherFace.any fun back =>
          ((!back.isLand && !back.manaCost.symbols.isEmpty) ||
            (bc.isModalDfc && back.isLand && perm.landsAllowed)) &&
            g.playPermMatchesFace o perm (some back)
    let protoOk :=
      !perm.asAdventureOnly &&
        bc.prototypeSpec?.any fun (mc, pw, tw) =>
          let f := bc.prototypedCardDef mc pw tw
          !f.isLand && g.playPermMatchesFace o perm (some f)
    let isCleanPerm : Bool :=
      !perm.withoutManaCost && !perm.payLifeEqualManaValue && perm.prepareSource.isNone &&
        perm.foretellCost?.isNone && !perm.waterbendManaValue && perm.altCost?.isNone
    let morphOk :=
      !perm.asAdventureOnly && isCleanPerm &&
        let kwFace := { bc with keywords := g.currentKeywords evalO }
        kwFace.morphCost?.isSome &&
          let fdFace : CardDef :=
            { name := ""
              types := #[.creature]
              power := some (.fixed 2)
              toughness := some (.fixed 2)
              keywords := if kwFace.disguiseCost?.isSome then #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))] else #[] }
          g.playPermMatchesFace o perm (some fdFace)
    let mtmteOk :=
      !perm.asAdventureOnly && isCleanPerm &&
        let kwFace := { bc with keywords := g.currentKeywords evalO }
        kwFace.moreThanMeetsTheEyeCost?.isSome &&
          bc.otherFace.any fun back =>
            !back.isLand && g.playPermMatchesFace o perm (some back)
    frontOk || advOk || omenOk || backOk || protoOk || morphOk || mtmteOk

/-- Check subtype and general `Condition` gates on an exile play permission
(using saved departure permissions once the card leaves exile for the stack). -/
private def playPermConditionHolds (g : Game) (o : GameObject) (perm : PlayPermission)
    (liveInExile : Bool) (savedDeparturePerms? : Option (Array PlayPermission)) : Bool :=
  let evalCond (cond : Condition) (srcId? : Option ObjectId) : Bool :=
    let srcObj? : Option GameObject :=
      srcId?.bind fun sid =>
        (g.findLiveSourceObject? sid).orElse fun _ =>
          (g.lastKnownBefore? sid).map (fun eo =>
            lkiEventObjectAsGameObject eo
              (prepared := if eo.copiable.isSome then none else g.wasPreparedAtDeparture? sid))
    g.evalTriggerCond perm.player (srcObj?.orElse (fun _ => some o)) none cond
  let subOk :=
    match perm.requireSubtype with
    | none => true
    | some t =>
      if liveInExile then g.controlsAnySubtype perm.player #[t]
      else
        match savedDeparturePerms? with
        | some sp => sp.any (fun q => q.player == perm.player && q.requireSubtype == some t)
        | none => g.controlsAnySubtype perm.player #[t]
  let condOk :=
    match perm.requireCondition? with
    | none => true
    | some (cond, srcId?) =>
      if liveInExile then evalCond cond srcId?
      else
        match savedDeparturePerms? with
        | some sp =>
          sp.any (fun q => q.player == perm.player && q.requireCondition? == some (cond, srcId?))
        | none => evalCond cond srcId?
  let turnOk := !perm.duringYourTurnOnly || !liveInExile || g.isOnActiveTeam perm.player
  let afterTurnOk := !liveInExile || perm.afterTurn.all (· < g.turnNumber)
  let onStackNow := (g.findObject? o.id).any (·.zone == .stack)
  let onceOk := onStackNow || perm.onceSourceId?.all fun sid =>
    if perm.oncePerPlayer then !g.optionalOnceUsedByPlayerThisTurn perm.player sid
    else !g.optionalOnceUsedThisTurn sid
  let filterOk :=
    onStackNow || !liveInExile || g.playPermMatchesAnyCastableFace o perm
  let nonlandTypeOk :=
    onStackNow || !liveInExile ||
      perm.onePerNonlandCardTypeGroup?.all (fun base =>
        let unmasked := if o.status.faceDown then g.unmaskedCopiableValues o else g.baseCard o
        unmasked.types.any fun ct => ct != .land && !g.optionalOnceUsedThisTurn ⟨base + cardTypeSlotOffset ct⟩)
  subOk && condOk && turnOk && afterTurnOk && onceOk && filterOk && nonlandTypeOk

/-- Synthetic `PlayPermission` when `o` is a foretold card in exile that
the player who foretold it (`foretoldBy`) may cast on a later turn for its foretell
cost (CR 702.143a / 702.143d: does not require `o` to remain face down). -/
def foretellPlayPermission? (g : Game) (p : PlayerId) (o : GameObject) : Option PlayPermission :=
  let foreteller := o.status.foretoldBy.getD o.owner
  if o.zone == .exile && foreteller == p &&
      o.status.foretoldTurn.any (· < g.turnNumber) && g.stillInGame p then
    let bc := g.unmaskedCopiableValues o
    match bc.keywords.findSome? (fun | .foretell cs => some cs | _ => none) with
    | some ftCost =>
      some { player := p
             whileExiled := true
             faceDown := o.status.faceDown
             landsAllowed := false
             foretellCost? := some ftCost }
    | none =>
      -- CR 702.143 (Singing Towers of Darillium, The Foretold Soldier): cards foretold without
      -- printed foretell gain a foretell cost equal to their mana cost reduced by {2}
      -- (unless an explicit `.playFromExile` permission already specifies a custom foretell cost).
      if !bc.isLand && !bc.manaCost.symbols.isEmpty &&
          !g.activeEffects.any (fun (_, eff) =>
            match eff with
            | .permission _ (.playFromExile oid pm) d =>
              oid == o.id && pm.foretellCost?.isSome && g.durationActive d
            | _ => false) then
        some { player := p
               whileExiled := true
               faceDown := o.status.faceDown
               landsAllowed := false
               foretellCost? := some (CostSpec.ofMana (bc.manaCost.reduceGeneric 2)) }
      else none
  else none

/-- Synthetic `PlayPermission` when `o` is a plotted card in exile that its owner may cast
as a sorcery on a later turn without paying its mana cost (CR 702.170d). -/
def plotPlayPermission? (g : Game) (p : PlayerId) (o : GameObject) : Option PlayPermission :=
  if o.zone == .exile && o.owner == p &&
      o.status.plottedTurn.any (· < g.turnNumber) && g.stillInGame p then
    some { player := p
           whileExiled := true
           landsAllowed := false
           withoutManaCost := true
           sorcerySpeedOnly := true }
  else none

/-- Shared resolver for active or pre-departure `.playFromExile` permissions on `o`,
optionally restricted to `onlyPlayer?` (`some p` for `playPermissionsFor`, `none`
for `activePlayPermissions`). -/
private def resolvePlayPermissions (g : Game) (o : GameObject)
    (onlyPlayer? : Option PlayerId) : Array PlayPermission :=
  let foretellPerms : Array PlayPermission :=
    match onlyPlayer? with
    | some p =>
      let fp := match g.foretellPlayPermission? p o with | some pm => #[pm] | none => #[]
      let pp := match g.plotPlayPermission? p o with | some pm => #[pm] | none => #[]
      fp ++ pp
    | none =>
      let fp := match g.foretellPlayPermission? (o.status.foretoldBy.getD o.owner) o with | some pm => #[pm] | none => #[]
      let pp := match g.plotPlayPermission? o.owner o with | some pm => #[pm] | none => #[]
      fp ++ pp
  if let some p := onlyPlayer? then
    if !g.stillInGame p then #[]
    else
      let entries := g.playPermissionEntriesOf o.id
      if entries.isEmpty then foretellPerms
      else go entries ++ foretellPerms
  else
    let entries := g.playPermissionEntriesOf o.id
    if entries.isEmpty then foretellPerms
    else go entries ++ foretellPerms
where
  go (entries : Array (EffectId × PlayerId × PlayPermission × EffectDuration)) :
      Array PlayPermission :=
    let liveObj? := g.findObject? o.id
    let liveInExile := liveObj?.any (·.zone == .exile)
    let latestAfter? := if liveInExile then none else g.latestExileToStackAfter? o.id
    let stackCtrl? : Option PlayerId :=
      match liveObj? with
      | some live => if live.zone == .stack then live.controller.orElse (fun _ => o.controller) else none
      | none => latestAfter?.bind Prod.snd
    let savedDeparturePerms? : Option (Array PlayPermission) :=
      if liveInExile then none
      else
        (liveObj?.bind (·.exilePlayPermissions)).orElse fun _ =>
          o.exilePlayPermissions.orElse fun _ =>
            (latestAfter?.bind Prod.fst).bind g.findObject? |>.bind (·.exilePlayPermissions)
    let livePreparedCtrl? (src : ObjectId) : Option PlayerId :=
      match g.findObject? src with
      | some prm =>
        if prm.isOnBattlefield && prm.status.prepared then g.controllerOf prm else none
      | none => none
    let matching :=
      entries.filterMap fun (_, grantee, perm, _) =>
        match onlyPlayer? with
        | some p =>
          let ok : Bool :=
            match perm.prepareSource with
            | some src =>
              if liveInExile then
                livePreparedCtrl? src == some p
              else
                match stackCtrl? with
                | some c => c == p
                | none =>
                  match savedDeparturePerms? with
                  | some sp => sp.any (fun q => q.player == p && q.prepareSource == some src)
                  | none => livePreparedCtrl? src == some p
            | none => grantee == p
          if ok then some { perm with player := p } else none
        | none =>
          let ctrl? : Option PlayerId :=
            match perm.prepareSource with
            | some src =>
              if liveInExile then
                livePreparedCtrl? src
              else
                stackCtrl? <|>
                  match savedDeparturePerms? with
                  | some sp => (sp.find? (fun q => q.prepareSource == some src)).map (·.player)
                  | none => livePreparedCtrl? src
            | none => some grantee
          match ctrl? with
          | some c => if g.stillInGame c then some { perm with player := c } else none
          | none => none
    let liveInGy := liveObj?.any (fun lo => match lo.zone with | .graveyard _ => true | _ => false)
    matching.filter fun perm =>
      (!liveInGy || perm.fromGraveyard) &&
      (!liveInExile || !perm.fromGraveyard) &&
      g.playPermConditionHolds o perm liveInExile savedDeparturePerms?

/-- Active or pre-departure `.playFromExile` permissions granting `p` permission
to play `o` from exile (CR 601.1a / 611.2a). -/
def playPermissionsFor (g : Game) (p : PlayerId) (o : GameObject) : Array PlayPermission :=
  g.resolvePlayPermissions o (some p)

/-- Layer-3 text-changed, CR 604.3 / 613.3 CDA-evaluated, and Layer-5 color-evaluated
`(types, supertypes, colors)` of `card` when cast as `face` (CR 601.2a,f / 613.1c–e / 708.2a). -/
def faceCdaCharacteristics (g : Game) (card : GameObject) (face : CardDef) :
    Array CardType × Array Supertype × ColorSet :=
  let base := g.faceCdaBase card face
  (base.types, base.supertypes, g.colors base.spellObj)

/-- Active or pre-departure `.playFromExile` permissions across all living players
(and live prepared `prepareSource` controllers while `o` is in exile). -/
def activePlayPermissions (g : Game) (o : GameObject) : Array PlayPermission :=
  g.resolvePlayPermissions o none


end Game
end Mtg.Engine
