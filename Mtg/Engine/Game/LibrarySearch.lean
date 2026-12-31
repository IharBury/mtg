import Mtg.Engine.Game.Damage
import Mtg.Engine.Game.Entering
import Mtg.Engine.Game.Library

/-!
# Searching the library (CR 701.23)

Finding cards in the library, search-to-battlefield and search-to-hand
resolutions, and exiling the top of the library for play. The player chooses
which cards to find (CR 701.23b).
-/

namespace Mtg.Engine
namespace Game

/-- Drop a leading "a " or "an " so logs read "finds no Forest card" or "finds no artifact creature card". -/
def searchNoun (kind : String) : String :=
  match kind.dropPrefix? "a " with
  | some rest => rest.toString
  | none =>
    match kind.dropPrefix? "an " with
    | some rest => rest.toString
    | none => kind

/-- What still happens after the library is shuffled. -/
def searchAfter (p : PlayerId) : Option Instruction → AfterRandom
  | some (.life (.gain _ (.const n))) => .gainLife p n.toNat
  | _ => .none

/-- Finish the post-entry ETB trigger checks of `placeSearched`. -/
def finishPlaceSearched (g : Game) (p : PlayerId) (fromId : ObjectId)
    (name : String) (tapped : Bool) (_cause : Option EventCause := none) : Game :=
  match g.followMovedToZone? fromId (· == .battlefield) with
  | none => g
  | some entered =>
    let phrase := if tapped then " onto the battlefield tapped" else " onto the battlefield"
    let g := g.logMsg s!"{g.playerName p} puts {name}{phrase}"
    match g.findObject? entered.id with
    | some cur =>
      if cur.isOnBattlefield then
        if g.isLand cur then g.afterLandEnters cur
        else g.afterPermanentEnters cur
      else g
    | none => g

/-- Put `id` onto the battlefield under `p`. Lands can tap immediately. -/
def placeSearched (g : Game) (p : PlayerId) (id : ObjectId) (tapped : Bool)
    (cause : Option EventCause := none) :
    Game × Option ObjectId :=
  match g.findObject? id with
  | none => (g, none)
  | some o =>
    let name := g.name o
    let (g, newId) := g.putOntoBattlefield id p (tapped := tapped)
      (cause := cause)
    if g.pending != .none then
      (g.chainWork (.finishPlaceSearched p id name tapped cause), some id)
    else
      (g.finishPlaceSearched p id name tapped cause, some newId)

/-- Reveal `ids` and put them into `p`'s hand sequentially inside an open batch,
pausing across `Pending.chooseReplacement` / `sbaPaused`. -/
def placeSearchedHandLoop (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (cause : Option EventCause := none)
    (pendingCard : Option (ObjectId × String) := none) : Game :=
  g.runMoveBatch ids (.searchedToHand p) cause
    (pendingCard.map fun (cid, nm) => (cid, p, nm))

/-- Put `ids` into their owners' graveyards sequentially inside an open batch,
deferring each `"is put into ...'s graveyard"` log across `Pending.chooseReplacement`
and emitting it only if the card actually arrived in `.graveyard owner`. -/
def placeSearchedGraveyardLoop (g : Game) (ids : Array ObjectId)
    (cause : Option EventCause := none)
    (pendingLog : Option (ObjectId × PlayerId × String) := none) : Game :=
  g.runMoveBatch ids .searchedToOwnerGraveyard cause pendingLog

/-- Exile `ids` sequentially inside an open batch and link each card that
arrives in `.exile` to `source`'s CR 607.2a `leaveTriggerExile` list, pausing
across `Pending.chooseReplacement`. -/
def exileSearchedLinkedLoop (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (source : Option ObjectId) (cause : Option EventCause := none)
    (pendingFromId : Option ObjectId := none) : Game :=
  g.runMoveBatch ids (.exileLinked p source) cause
    (pendingFromId.map fun fid => (fid, p, ""))

/-- Run a search's post-shuffle action when the shuffle did not pause. -/
def applySearchAfter (g : Game) : Game :=
  let after := g.afterRandom
  let g := g.change (.afterRandom .none)
  match after with
  | .putOnTop p ids => g.putIdsOnTop p ids
  | other => g.change (.afterRandom other)

/-- Shuffle, then run `onDone`. A random pause keeps `onDone` until the
host supplies the order. Any pending choice or random pause already waiting
completes first and then runs the shuffle via `WorkStep.shuffleThen`. -/
def shuffleThen (g : Game) (p : PlayerId) (onDone : AfterRandom) : Game :=
  if !g.stillInGame p then
    if onDone != .none && !onDone.player?.any (fun r => !g.stillInGame r) then
      if g.pending != .none then
        g.chainWork (.shuffleThen p onDone)
      else
        g.withContinuationFrame fun g =>
          let g := (g.change (.afterRandom onDone)).continueIfShuffled
          g.applySearchAfter
    else g
  else if g.pending != .none then
    g.chainWork (.shuffleThen p onDone)
  else
    g.withContinuationFrame fun g =>
      let g := g.requestShuffle p onDone
      if g.pendingRandom?.isSome then g
      else
        let g := g.continueIfShuffled
        g.applySearchAfter

/-- Shuffle, then run the search's after-action. -/
def shuffleSearch (g : Game) (p : PlayerId) (after : Option Instruction) : Game :=
  g.shuffleThen p (searchAfter p after)

/-- Place each searched card in `ids` onto the battlefield simultaneously in a
single `withBatch`, chaining `WorkStep.enterBattlefieldBatch` if an earlier placement or
untap replacement pauses on `Pending.chooseReplacement`. -/
def placeSearchedBatch (g : Game) (p : PlayerId) (ids : Array ObjectId) (tapped : Bool)
    (cause : Option EventCause := none)
    (entered : Array (ObjectId × String) := #[])
    (preBattlefield : Option (Array GameObject) := none)
    (extraEntersWith : CounterBag := #[]) : Game :=
  let run (g : Game) (preBf : Option (Array GameObject)) : Game :=
    g.enterBattlefieldBatch p ids (entered := entered) (tapped := tapped)
      (entryLog := .playerPuts p) (extraEntersWith := extraEntersWith)
      (cause := cause) (preBattlefield := preBf) (pauseOnAnyPending := true)
  if preBattlefield.isSome then run g preBattlefield
  else g.withBatch cause fun g => run g (some g.battlefield)

/-- Finish the post-`placeSearched` steps (moving remaining cards to hand for
`.battlefieldTappedThenHand`, delivering post-move `.hand` `StepOutcome`s, and
optionally shuffling) of `finishLibrarySearch`. -/
def finishSearchAfterPlace (g : Game) (p : PlayerId) (fromId : Option ObjectId)
    (dest : SearchDest) (after : Option Instruction) (shufflesLibrary : Bool)
    (handRest : Array ObjectId := #[]) (cause : Option EventCause := none)
    (libraryOwner? : Option PlayerId := none) : Game :=
  let libOwner := libraryOwner?.getD p
  match dest with
  | .battlefield _ _ _ (some hostPred) =>
    let eq? : Option GameObject :=
      fromId.bind fun fid => g.followMovedToZone? fid (· == .battlefield)
    match eq? with
    | some eq =>
      if eq.isOnBattlefield && g.isEquipment eq && g.stillInGame p then
        let env : EvalEnv := { controller := p, sourceId := some eq.id }
        let hosts : Array ObjectId :=
          (g.battlefield.filter fun host =>
            host.id != eq.id &&
              EvalExpr.evalObjectPred g env (.live host) hostPred &&
              g.canAttachEquipmentTo eq host).map (·.id)
        if !hosts.isEmpty then
          let effCause := cause.getD (g.resolvingOrRuleCause p)
          g.beginResolutionChoice p
            (.chooseObjects {
              candidates := hosts
              prompt := s!"choose a creature to attach {g.name eq} to"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .attachFoundEquipmentToHost eq.id libOwner shufflesLibrary after effCause
              liveZone? := some .battlefield
            })
            s!"{g.playerName p} attaches {g.name eq} to a creature"
        else if shufflesLibrary then g.shuffleSearch libOwner after else g
      else if shufflesLibrary then g.shuffleSearch libOwner after else g
    | none =>
      if shufflesLibrary then g.shuffleSearch libOwner after else g
  | _ =>
  let g :=
    match dest with
    | .battlefieldTappedThenHand _ =>
      if handRest.isEmpty then g
      else g.withBatch cause fun g =>
        g.placeSearchedHandLoop p handRest (cause := cause)
    | .hand =>
      let movedToHand := handRest.filterMap fun id =>
        (g.followMovedToZone? id (fun | .hand _ => true | _ => false)).map (·.id)
      (g.deliverStepOutcomeToInterp? {
        objects := movedToHand
        movedCount := movedToHand.size
        movedCardsCount? := some movedToHand.size
        succeeded := !movedToHand.isEmpty
      }).getD g
    | _ => g
  if shufflesLibrary then g.shuffleSearch libOwner after else g

/-- If an active permanent (e.g. Opposition Agent) instructs its controller to
control `searcher` while searching their library, return the controller with the
most recent timestamp (Opposition Agent ruling 142). -/
def searchControllerOverride? (g : Game) (searcher : PlayerId) : Option PlayerId := Id.run do
  let mut best : Option (Nat × PlayerId) := none
  for o in g.battlefield do
    if !o.status.faceDown then
      let oCtrl := (g.controllerOf o).getD o.owner
      if g.stillInGame oCtrl then
        let env : EvalEnv := { controller := oCtrl, sourceId := some o.id }
        let controls := (g.staticAbilities o).any fun ab =>
          ab.anyRule fun cond? r =>
            match r with
            | .player (.controlWhileSearching pf) =>
              cond?.all (EvalExpr.evalCondition g env) &&
                EvalExpr.matchesPlayerFilter g env pf searcher
            | _ => false
        if controls then
          match best with
          | none => best := some (o.timestamp, oCtrl)
          | some (ts, _) => if o.timestamp ≥ ts then best := some (o.timestamp, oCtrl)
  return best.map Prod.snd

/-- If an active permanent (e.g. Opposition Agent) replaces cards found while
`searcher` searches their library by exiling them and letting its controller play
them, return `(controller, anyManaColor)`. When `preferCtrl?` is set (the player
controlling `searcher` during the search), prefers that player's replacement
effect per Opposition Agent ruling 142. -/
def exileFoundWhileSearchingController? (g : Game) (searcher : PlayerId)
    (preferCtrl? : Option PlayerId := none) : Option (PlayerId × Bool) := Id.run do
  let mut bestPref : Option (Nat × PlayerId × Bool) := none
  let mut bestAny : Option (Nat × PlayerId × Bool) := none
  for o in g.battlefield do
    if !o.status.faceDown then
      let oCtrl := (g.controllerOf o).getD o.owner
      if g.stillInGame oCtrl then
        let env : EvalEnv := { controller := oCtrl, sourceId := some o.id }
        for ab in g.staticAbilities o do
          match ab with
          | .replacement cond? spec =>
            if cond?.all (EvalExpr.evalCondition g env) then
              for sp in spec.flatten do
                match sp with
                | .exileFoundWhileSearching pf ctrlMayPlay anyColor =>
                  if ctrlMayPlay && EvalExpr.matchesPlayerFilter g env pf searcher then
                    if preferCtrl? == some oCtrl then
                      match bestPref with
                      | none => bestPref := some (o.timestamp, oCtrl, anyColor)
                      | some (ts, _, _) => if o.timestamp ≥ ts then bestPref := some (o.timestamp, oCtrl, anyColor)
                    match bestAny with
                    | none => bestAny := some (o.timestamp, oCtrl, anyColor)
                    | some (ts, _, _) => if o.timestamp ≥ ts then bestAny := some (o.timestamp, oCtrl, anyColor)
                | _ => pure ()
          | _ => pure ()
  return (bestPref.orElse fun _ => bestAny).map fun (_, c, a) => (c, a)

/-- Send the chosen cards to `dest`, optionally shuffle, then do `after`. An empty `ids`
is "chooses not to find" (CR 701.23b), or "finds no ..." when `noneEligible`
is set. `p` is the player answering the choice (e.g., an Opposition Agent's
controller), `searcher?` is the player actually searching (CR 701.23; defaults
to `p`), and `libraryOwner?` is the owner of the library being searched
(defaults to `searcher`). -/
def finishLibrarySearch (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (dest : SearchDest) (after : Option Instruction) (kind : String)
    (noneEligible : Bool := false) (shufflesLibrary : Bool := true)
    (libraryOwner? : Option PlayerId := none)
    (exileRest : Bool := false) (searchZones : Array ZoneKind := #[.library])
    (exileForController? : Option (PlayerId × Bool) := none)
    (searcher? : Option PlayerId := none) : Game :=
  let searcher := searcher?.getD p
  let libOwner := libraryOwner?.getD searcher
  let allocSearchStepCause (g : Game) (source : Option ObjectId := none) : Game × EventCause :=
    match g.currentResolvingContext? with
    | some _ => g.allocDelayedCause (some searcher) source
    | none => (g, .gameRule .spellCast)
  let noun := searchNoun kind
  let exileUnchosen (g : Game) (cause : EventCause) : Game :=
    if !exileRest then g
    else
      match g.findPlayer? libOwner with
      | none => g
      | some libPl =>
        let allInZones : Array ObjectId :=
          (if searchZones.contains .library then libPl.library else #[]) ++
          (if searchZones.contains .graveyard then libPl.graveyard else #[]) ++
          (if searchZones.contains .hand then libPl.hand else #[])
        let toExile := allInZones.filter (!ids.contains ·)
        if toExile.isEmpty then g
        else
          let g := g.withBatch (some cause) fun g => g.runMoveBatch toExile .exile (some cause)
          g.logMsg s!"{g.playerName searcher} exiles {toExile.size} unchosen card(s)"
  let extraBfIds : Array ObjectId :=
    match dest with
    | .battlefield _ _ alsoIds _ => alsoIds.filter fun oid => (g.findObject? oid).isSome
    | _ => #[]
  if ids.isEmpty && !exileRest && extraBfIds.isEmpty then
    let msg :=
      if noneEligible then s!"{g.playerName searcher} finds no {noun}"
      else s!"{g.playerName searcher} chooses not to find a {noun}"
    let g :=
      if searchZones.contains .library || shufflesLibrary || libraryOwner?.isSome then
        g.record (GameEvent.searched g.turnNumber searcher libOwner #[]
          (cause := some (g.resolvingOrRuleCause searcher)))
      else g
    let g := g.logMsg msg
    let g := (g.deliverStepOutcomeToInterp? { objects := #[], movedCount := 0, succeeded := false }).getD g
    if shufflesLibrary then g.shuffleThen libOwner (searchAfter searcher after) else g
  else
    let recordSearchIfNeeded (g : Game) (cause : EventCause) : Game :=
      let libIds := ids.filter fun id => (g.findObject? id).any (·.zone == .library libOwner)
      if !searchZones.contains .library && !shufflesLibrary && !exileRest && libIds.isEmpty then g
      else g.record (GameEvent.searched g.turnNumber searcher libOwner libIds (cause := some cause))
    let effExile? :=
      exileForController?.orElse fun _ =>
        if searchZones.contains .library && libOwner == searcher then
          g.exileFoundWhileSearchingController? searcher
        else none
    match effExile? with
    | some (oppCtrl, anyColor) =>
      -- Opposition Agent (rulings 140–142): exile all found cards instead of moving
      -- them to `dest`, grant `oppCtrl` indefinite play-from-exile permission, and
      -- hide the exiled cards from follow-up spell effects (`stepObjects := #[]`).
      let (g, cause) := allocSearchStepCause g
      let g := recordSearchIfNeeded g cause
      let g := exileUnchosen g cause
      let g := g.withBatch (some cause) fun g => Id.run do
        let mut g := g
        for cid in ids do
          let cName := ((g.findObject? cid).map g.name).getD "card"
          let (g1, _) := g.move cid .exile none (verb := some .exile) (actor := some searcher)
            (cause := some cause)
          g := g1
          if let some exiledObj := g.followMovedToZone? cid (· == .exile) then
            let perm : PlayPermission := {
              player := oppCtrl
              whileExiled := true
              anyMana := anyColor
              landsAllowed := true
            }
            g := (g.createEffect (.playPermission exiledObj.id perm) (cause := some cause)).logMsg
              s!"{g.playerName oppCtrl} exiles {cName} and may play it for as long as it remains exiled"
        return g
      let g := (g.deliverStepOutcomeToInterp? { objects := #[], movedCount := 0, succeeded := false }).getD g
      let g :=
        if extraBfIds.isEmpty then g
        else g.placeSearchedBatch searcher extraBfIds false (cause := some cause)
      if g.pending != .none then
        g.chainWork (.finishSearchAfterPlace searcher none dest after shufflesLibrary #[] (some cause) libraryOwner?)
      else if shufflesLibrary then g.shuffleThen libOwner (searchAfter searcher after) else g
    | none =>
    match dest with
    | .battlefield tapped extraCounters alsoIds attachToMatching? =>
      let (g, cause) := allocSearchStepCause g
      let g := recordSearchIfNeeded g cause
      let g := exileUnchosen g cause
      let liveAlso := alsoIds.filter fun oid => (g.findObject? oid).isSome
      let g := g.placeSearchedBatch searcher (ids ++ liveAlso) tapped (cause := some cause)
        (extraEntersWith := extraCounters)
      let firstFromId? := if attachToMatching?.isSome then ids[0]? else none
      if g.pending != .none then
        g.chainWork (.finishSearchAfterPlace searcher firstFromId? dest after shufflesLibrary #[] (some cause) libraryOwner?)
      else
        g.finishSearchAfterPlace searcher firstFromId? dest after shufflesLibrary #[] (some cause) libraryOwner?
    | .hand =>
      let (g, cause) := allocSearchStepCause g
      let g := recordSearchIfNeeded g cause
      let g := exileUnchosen g cause
      let g := g.withBatch (some cause) fun g =>
        g.placeSearchedHandLoop searcher ids (cause := some cause)
      if g.pending != .none then
        g.chainWork (.finishSearchAfterPlace searcher none dest after shufflesLibrary ids (some cause) libraryOwner?)
      else
        g.finishSearchAfterPlace searcher none dest after shufflesLibrary ids (some cause) libraryOwner?
    | .graveyard =>
      let (g, cause) := allocSearchStepCause g
      let g := recordSearchIfNeeded g cause
      let g := exileUnchosen g cause
      let g := g.withBatch (some cause) fun g =>
        g.placeSearchedGraveyardLoop ids (cause := some cause)
      if g.pending != .none then
        g.chainWork (.finishSearchAfterPlace searcher none dest after shufflesLibrary #[] (some cause) libraryOwner?)
      else
        g.finishSearchAfterPlace searcher none dest after shufflesLibrary #[] (some cause) libraryOwner?
    | .topAfterShuffle =>
      let (g, cause) := allocSearchStepCause g
      let g := recordSearchIfNeeded g cause
      let g := exileUnchosen g cause
      let g := g.record (GameEvent.revealed g.turnNumber searcher ids (cause := some cause))
      let g := ids.foldl (fun g id =>
        match g.findObject? id with
        | some o => g.logMsg s!"{g.playerName searcher} reveals {g.name o}"
        | none => g) g
      g.shuffleThen libOwner (.putOnTop libOwner ids)
    | .topNoShuffle =>
      let (g, cause) := allocSearchStepCause g
      let g := recordSearchIfNeeded g cause
      let g := exileUnchosen g cause
      -- Move any chosen non-library cards (e.g. from graveyard in Doomsday) into libOwner's library,
      -- collecting the resulting live library ObjectIds in order.
      let (g, liveLibIds) := Id.run do
        let mut g := g
        let mut out : Array ObjectId := #[]
        for cid in ids do
          match g.findObject? cid with
          | some o =>
            if o.zone == .library libOwner then
              out := out.push o.id
            else
              let (g', movedId) := g.move cid (.library libOwner) none
                (verb := some .put) (actor := some searcher) (cause := some cause)
              g := g'
              if (g.findObject? movedId).any (·.zone == .library libOwner) then
                out := out.push movedId
          | none => pure ()
        return (g, out)
      if liveLibIds.size >= 2 then
        g.beginResolutionChoice searcher
          (.orderObjects liveLibIds (.library libOwner)
            s!"order {liveLibIds.size} cards on top of library (last listed on top)"
            (onTop := true))
          s!"{g.playerName searcher} puts {liveLibIds.size} cards on top of their library in any order"
      else if let some singleId := liveLibIds[0]? then
        let g := g.putIdsOnTop libOwner #[singleId]
        g.logMsg s!"{g.playerName searcher} puts 1 card on top of their library"
      else g
    | .exileLinked source =>
      let (g, linkCause) := allocSearchStepCause g source
      let g := recordSearchIfNeeded g linkCause
      let g := exileUnchosen g linkCause
      let g := g.withBatch (some linkCause) fun g =>
        g.exileSearchedLinkedLoop searcher ids source (cause := some linkCause)
      if shufflesLibrary then g.shuffleThen libOwner (searchAfter searcher after) else g
    | .battlefieldTappedThenHand tappedCount =>
      let (g, cause) := allocSearchStepCause g
      let g := recordSearchIfNeeded g cause
      let g := exileUnchosen g cause
      let bfIds := ids.extract 0 tappedCount
      let handRest := ids.extract tappedCount ids.size
      let g :=
        if bfIds.isEmpty then g
        else if bfIds.size == 1 then
          match bfIds[0]? with
          | some id => (g.placeSearched searcher id true (cause := some cause)).1
          | none => g
        else g.placeSearchedBatch searcher bfIds true (cause := some cause)
      if g.pending != .none then
        g.chainWork
          (.finishSearchAfterPlace searcher bfIds[0]? dest after shufflesLibrary handRest (some cause) libraryOwner?)
      else
        g.finishSearchAfterPlace searcher bfIds[0]? dest after shufflesLibrary handRest (some cause) libraryOwner?
    | .handOrGraveyard =>
      let (g, cause) := allocSearchStepCause g
      let g := recordSearchIfNeeded g cause
      let g := exileUnchosen g cause
      if ids.isEmpty then
        let g := (g.deliverStepOutcomeToInterp? { objects := #[], movedCount := 0, succeeded := false }).getD g
        if shufflesLibrary then g.shuffleThen libOwner (searchAfter searcher after) else g
      else if !g.stillInGame searcher then
        let g := (g.deliverStepOutcomeToInterp? { objects := #[], movedCount := 0, succeeded := false }).getD g
        if shufflesLibrary then g.shuffleThen libOwner .none else g
      else
        let g := g.record (GameEvent.revealed g.turnNumber searcher ids (cause := some cause))
        let g := ids.foldl (fun g id =>
          match g.findObject? id with
          | some o => g.logMsg s!"{g.playerName searcher} reveals {g.name o}"
          | none => g) g
        g.beginResolutionChoice searcher
          (.chooseOption (.searchHandOrGraveyard ids libOwner shufflesLibrary after cause))
          s!"{g.playerName searcher} chooses whether to put the card into their hand or graveyard"
    | .handOrBattlefield tapped =>
      let (g, cause) := allocSearchStepCause g
      let g := recordSearchIfNeeded g cause
      let g := exileUnchosen g cause
      if ids.isEmpty then
        let g := (g.deliverStepOutcomeToInterp? { objects := #[], movedCount := 0, succeeded := false }).getD g
        if shufflesLibrary then g.shuffleThen libOwner (searchAfter searcher after) else g
      else if !g.stillInGame searcher then
        let g := (g.deliverStepOutcomeToInterp? { objects := #[], movedCount := 0, succeeded := false }).getD g
        if shufflesLibrary then g.shuffleThen libOwner .none else g
      else
        let g := g.record (GameEvent.revealed g.turnNumber searcher ids (cause := some cause))
        let g := ids.foldl (fun g id =>
          match g.findObject? id with
          | some o => g.logMsg s!"{g.playerName searcher} reveals {g.name o}"
          | none => g) g
        g.beginResolutionChoice searcher
          (.chooseOption (.searchHandOrBattlefield ids tapped libOwner shufflesLibrary after cause))
          s!"{g.playerName searcher} chooses whether to put the card into their hand or onto the battlefield"
    | .oppChooseToHand opp toHandCount =>
      let (g, cause) := allocSearchStepCause g
      let g := recordSearchIfNeeded g cause
      let g := exileUnchosen g cause
      if ids.isEmpty then
        let g := (g.deliverStepOutcomeToInterp? { objects := #[], movedCount := 0, succeeded := false }).getD g
        if shufflesLibrary then g.shuffleThen libOwner (searchAfter searcher after) else g
      else
        let g := g.record (GameEvent.revealed g.turnNumber searcher ids (cause := some cause))
        let g := ids.foldl (fun g id =>
          match g.findObject? id with
          | some o => g.logMsg s!"{g.playerName searcher} reveals {g.name o}"
          | none => g) g
        if ids.size ≤ toHandCount || !g.stillInGame opp then
          let g := g.withBatch (some cause) fun g =>
            g.placeSearchedHandLoop searcher ids (cause := some cause)
          if g.pending != .none then
            g.chainWork (.finishSearchAfterPlace searcher none .hand after shufflesLibrary ids (some cause) (some libOwner))
          else
            g.finishSearchAfterPlace searcher none .hand after shufflesLibrary ids (some cause) (some libOwner)
        else
          g.beginResolutionChoice opp
            (.chooseObjects {
              candidates := ids
              prompt := s!"choose {toHandCount} of the revealed cards to put into {g.playerName searcher}'s hand"
              policy := .range toHandCount toHandCount false
              defaultPick := .first toHandCount
              action := .finishSearchOppHand searcher libOwner ids shufflesLibrary after cause
              subjectPlayer? := some searcher
            })
            s!"{g.playerName opp} chooses {toHandCount} of the revealed cards"
    | .handOrBattlefieldIfSubtype sub =>
      let (g, cause) := allocSearchStepCause g
      let g := recordSearchIfNeeded g cause
      let g := exileUnchosen g cause
      let g := g.record (GameEvent.revealed g.turnNumber searcher ids (cause := some cause))
      let g := ids.foldl (fun g id =>
        match g.findObject? id with
        | some o => g.logMsg s!"{g.playerName searcher} reveals {g.name o}"
        | none => g) g
      let bfIds := ids.filter fun id => (g.findObject? id).any (fun o => g.hasSubtype o sub)
      let handIds := ids.filter (!bfIds.contains ·)
      let g :=
        if bfIds.isEmpty then g
        else g.placeSearchedBatch searcher bfIds false (cause := some cause)
      let g :=
        if handIds.isEmpty then g
        else if g.pending != .none then
          g.chainWork (.finishSearchAfterPlace searcher none (.battlefieldTappedThenHand 1) after false handIds (some cause) libraryOwner?)
        else
          g.withBatch (some cause) fun g => g.placeSearchedHandLoop searcher handIds (cause := some cause)
      if g.pending != .none then
        g.chainWork (.finishSearchAfterPlace searcher none (.battlefield false) after shufflesLibrary #[] (some cause) libraryOwner?)
      else
        g.finishSearchAfterPlace searcher none (.battlefield false) after shufflesLibrary #[] (some cause) libraryOwner?
    | .handOrBattlefieldIfMaxMv maxMv =>
      let (g, cause) := allocSearchStepCause g
      let g := recordSearchIfNeeded g cause
      let g := exileUnchosen g cause
      let g := g.record (GameEvent.revealed g.turnNumber searcher ids (cause := some cause))
      let g := ids.foldl (fun g id =>
        match g.findObject? id with
        | some o => g.logMsg s!"{g.playerName searcher} reveals {g.name o}"
        | none => g) g
      let bfIds := ids.filter fun id => (g.findObject? id).any (fun o => g.objectManaValue o ≤ maxMv)
      let handIds := ids.filter (!bfIds.contains ·)
      let g :=
        if bfIds.isEmpty then g
        else g.placeSearchedBatch searcher bfIds false (cause := some cause)
      let g :=
        if handIds.isEmpty then g
        else if g.pending != .none then
          g.chainWork (.finishSearchAfterPlace searcher none (.battlefieldTappedThenHand 1) after false handIds (some cause) libraryOwner?)
        else
          g.withBatch (some cause) fun g => g.placeSearchedHandLoop searcher handIds (cause := some cause)
      if g.pending != .none then
        g.chainWork (.finishSearchAfterPlace searcher none (.battlefield false) after shufflesLibrary #[] (some cause) libraryOwner?)
      else
        g.finishSearchAfterPlace searcher none (.battlefield false) after shufflesLibrary #[] (some cause) libraryOwner?
    | .handOrBattlefieldIfType ty tapped =>
      let (g, cause) := allocSearchStepCause g
      let g := recordSearchIfNeeded g cause
      let g := exileUnchosen g cause
      let g := g.record (GameEvent.revealed g.turnNumber searcher ids (cause := some cause))
      let g := ids.foldl (fun g id =>
        match g.findObject? id with
        | some o => g.logMsg s!"{g.playerName searcher} reveals {g.name o}"
        | none => g) g
      let bfIds := ids.filter fun id => (g.findObject? id).any (fun o => g.hasType o ty)
      let handIds := ids.filter (!bfIds.contains ·)
      let g :=
        if bfIds.isEmpty then g
        else g.placeSearchedBatch searcher bfIds tapped (cause := some cause)
      let g :=
        if handIds.isEmpty then g
        else if g.pending != .none then
          g.chainWork (.finishSearchAfterPlace searcher none (.battlefieldTappedThenHand 1) after false handIds (some cause) libraryOwner?)
        else
          g.withBatch (some cause) fun g => g.placeSearchedHandLoop searcher handIds (cause := some cause)
      if g.pending != .none then
        g.chainWork (.finishSearchAfterPlace searcher none (.battlefield tapped) after shufflesLibrary #[] (some cause) libraryOwner?)
      else
        g.finishSearchAfterPlace searcher none (.battlefield tapped) after shufflesLibrary #[] (some cause) libraryOwner?
    | .oppChooseDest opp chooseCount chosenDest chosenMods restDest restMods =>
      let (g, cause) := allocSearchStepCause g
      let g := recordSearchIfNeeded g cause
      let g := exileUnchosen g cause
      if ids.isEmpty then
        let g := (g.deliverStepOutcomeToInterp? { objects := #[], movedCount := 0, succeeded := false }).getD g
        if shufflesLibrary then g.shuffleThen libOwner (searchAfter searcher after) else g
      else
        let g := g.record (GameEvent.revealed g.turnNumber searcher ids (cause := some cause))
        let g := ids.foldl (fun g id =>
          match g.findObject? id with
          | some o => g.logMsg s!"{g.playerName searcher} reveals {g.name o}"
          | none => g) g
        if ids.size ≤ chooseCount || !g.stillInGame opp then
          -- Elemental Teachings ruling: if 1 or 2 cards found, opponent must choose all of them for chosenDest.
          let g :=
            match chosenDest with
            | .graveyard => g.withBatch (some cause) fun g => g.placeSearchedGraveyardLoop ids (cause := some cause)
            | .hand _ => g.withBatch (some cause) fun g => g.placeSearchedHandLoop searcher ids (cause := some cause)
            | .battlefield _ => g.placeSearchedBatch searcher ids chosenMods.tapped (cause := some cause)
            | _ => g.withBatch (some cause) fun g => g.placeSearchedGraveyardLoop ids (cause := some cause)
          if g.pending != .none then
            g.chainWork (.finishSearchAfterPlace searcher none .graveyard after shufflesLibrary #[] (some cause) (some libOwner))
          else
            g.finishSearchAfterPlace searcher none .graveyard after shufflesLibrary #[] (some cause) (some libOwner)
        else
          g.beginResolutionChoice opp
            (.chooseObjects {
              candidates := ids
              prompt := s!"choose {chooseCount} of the revealed cards"
              policy := .range chooseCount chooseCount false
              defaultPick := .first chooseCount
              action := .finishSearchOppDest searcher libOwner ids chosenDest chosenMods restDest restMods shufflesLibrary after cause
              subjectPlayer? := some searcher
            })
            s!"{g.playerName opp} chooses {chooseCount} of the revealed cards"

/-- Finish a `SearchDest.oppChooseDest` search once `opp` chooses `chosen` from
`allFound`: put `chosen` into `chosenDest` (`chosenMods`), put the remaining cards
into `restDest` (`restMods`), then shuffle `libOwner`'s library (Elemental Teachings). -/
def finishLibrarySearchOppDest (g : Game) (_opp searcher libOwner : PlayerId)
    (chosen allFound : Array ObjectId)
    (chosenDest : DestZoneSpec) (chosenMods : MoveMods)
    (restDest : DestZoneSpec) (restMods : MoveMods)
    (shufflesLibrary : Bool) (after : Option Instruction) (cause : EventCause) : Game :=
  let rest := allFound.filter (!chosen.contains ·)
  let moveGroup (g : Game) (group : Array ObjectId) (dst : DestZoneSpec) (mods : MoveMods) : Game :=
    if group.isEmpty then g
    else
      match dst with
      | .graveyard => g.withBatch (some cause) fun g => g.placeSearchedGraveyardLoop group (cause := some cause)
      | .hand _ => g.withBatch (some cause) fun g => g.placeSearchedHandLoop searcher group (cause := some cause)
      | .battlefield _ => g.placeSearchedBatch searcher group mods.tapped (cause := some cause)
      | .exile => g.withBatch (some cause) fun g => g.runMoveBatch group .exile (some cause)
      | _ => g
  let g := moveGroup g chosen chosenDest chosenMods
  let g := moveGroup g rest restDest restMods
  if g.pending != .none then
    g.chainWork (.finishSearchAfterPlace searcher none (.battlefield restMods.tapped) after shufflesLibrary #[] (some cause) (some libOwner))
  else
    g.finishSearchAfterPlace searcher none (.battlefield restMods.tapped) after shufflesLibrary #[] (some cause) (some libOwner)

/-- Finish a `SearchDest.oppChooseToHand` search once `opp` chooses `chosen` from
`allFound`: put `chosen` into `searcher`'s hand, move the remaining cards (including
any from outside the game) into `libOwner`'s library, and shuffle `libOwner`'s library
(Turtles Forever). -/
def finishLibrarySearchOppHand (g : Game) (opp searcher libOwner : PlayerId)
    (chosen allFound : Array ObjectId) (shufflesLibrary : Bool)
    (after : Option Instruction) (cause : EventCause) : Game :=
  let chosenLive := chosen.filter fun id => (g.findObject? id).isSome
  let restLive := allFound.filter fun id => !chosen.contains id && (g.findObject? id).isSome
  let g :=
    if !chosenLive.isEmpty then
      let names := chosenLive.filterMap fun id => (g.findObject? id).map g.name
      g.logMsg s!"{g.playerName opp} chooses {String.intercalate ", " names.toList}"
    else g
  let g := g.withBatch (some cause) fun g =>
    let g := g.placeSearchedHandLoop searcher chosenLive (cause := some cause)
    restLive.foldl (fun g id =>
      match g.findObject? id with
      | some o =>
        if o.zone == .library libOwner then g
        else
          let (g', _) := g.move id (.library libOwner) none
            (verb := some .shuffleIntoLibrary) (actor := some searcher) (cause := some cause)
          g'.logMsg s!"{g'.playerName libOwner} shuffles {g.name o} into their library"
      | none => g) g
  if g.pending != .none then
    g.chainWork (.finishSearchAfterPlace searcher none .hand after shufflesLibrary chosenLive (some cause) (some libOwner))
  else
    g.finishSearchAfterPlace searcher none .hand after shufflesLibrary chosenLive (some cause) (some libOwner)

/-- Construct the declarative `ObjectChoiceSpec` for a CR 701.23 zone search. -/
def mkSearchObjectSpec (eligible : Array ObjectId) (count : Nat) (dest : SearchDest)
    (after : Option Instruction) (kind : String) (zones : Array ZoneKind := #[.library])
    (shufflesLibrary : Bool := true) (distinctNames : Bool := false)
    (libraryOwner? : Option PlayerId := none) (exileRest : Bool := false)
    (exileForController? : Option (PlayerId × Bool) := none)
    (searcher? : Option PlayerId := none) (shareLandType : Bool := false)
    (mustFind : Bool := false) (maxTotalManaValue? : Option Nat := none) : ObjectChoiceSpec :=
  let tappedThenHand := match dest with | .battlefieldTappedThenHand _ => true | _ => false
  let defaultPick : ObjectChoiceDefault :=
    if shareLandType then .shareLandType count
    else if distinctNames then .distinctNames count
    else .first count
  let minCount := if exileRest || mustFind then Nat.min count eligible.size else 0
  let canDecline := !(exileRest || (mustFind && !eligible.isEmpty))
  { candidates := eligible
    prompt := s!"search for {kind}"
    policy := .range minCount count canDecline distinctNames maxTotalManaValue?
    defaultPick
    action := .finishSearch dest after kind eligible.isEmpty shufflesLibrary libraryOwner?
      exileRest zones exileForController? searcher?
    searchDisplay? := some { kind, zones, shufflesLibrary, tappedThenHand, distinctNames, shareLandType }
    shareLandType }

/-- Search `p`'s (or `libraryOwner?`'s) library for up to `count` cards matching live-object predicate
`pred` (CR 701.23). The player looks at all cards in the library (CR 701.23a)
and chooses which matching cards to find, or none (CR 701.23b). `optional` (or a
hand/graveyard-and/or-library search) offers a choice to skip searching the
library, in which case the library is not looked at or shuffled. -/
def beginLibrarySearchObj (g : Game) (p : PlayerId) (pred : GameObject → Bool) (kind : String)
    (dest : SearchDest) (count : Nat := 1) (after : Option Instruction := none)
    (alsoHand : Bool := false) (optional : Bool := false)
    (alsoGraveyard : Bool := false) (includeLibrary : Bool := true)
    (distinctNames : Bool := false) (libraryOwner? : Option PlayerId := none)
    (shufflesLibrary? : Option Bool := none) (exileRest : Bool := false)
    (alsoOutside : Bool := false) (shareLandType : Bool := false)
    (mustFind : Bool := false) (maxTotalManaValue? : Option Nat := none)
    (mandatoryLibrary : Bool := false) : Game :=
  let libOwner := libraryOwner?.getD p
  let shuffles := shufflesLibrary?.getD includeLibrary
  if !g.stillInGame p || !g.stillInGame libOwner then g
  else
    match g.findPlayer? p, g.findPlayer? libOwner with
    | some pl, some libPl =>
      let oppCtrl? : Option PlayerId :=
        if includeLibrary && libOwner == p then g.searchControllerOverride? p else none
      let searchChooser := oppCtrl?.getD p
      let effectiveActor := (g.controllingPlayerOf? searchChooser).getD searchChooser
      let allowOutside := alsoOutside && g.canChooseOutsideGame effectiveActor libOwner
      let exileOverride? : Option (PlayerId × Bool) :=
        if includeLibrary && libOwner == p then g.exileFoundWhileSearchingController? p oppCtrl? else none
      let effLibOwner? : Option PlayerId :=
        if oppCtrl?.isSome then some libOwner else libraryOwner?
      let effSearcher? : Option PlayerId :=
        if oppCtrl?.isSome then some p else none
      let keep (id : ObjectId) := (g.findObject? id).any (fun o => isDiscardableCard o && pred o)
      let handElig := if count > 0 && alsoHand then libPl.hand.filter keep else #[]
      let gyElig := if count > 0 && alsoGraveyard then libPl.graveyard.filter keep else #[]
      let libElig := if count > 0 && includeLibrary then libPl.library.filter keep else #[]
      let outElig :=
        if count > 0 && allowOutside then
          g.objects.filterMap fun o =>
            if o.zone == .outside libOwner && isDiscardableCard o && pred o then some o.id else none
        else #[]
      let eligible := handElig ++ gyElig ++ libElig ++ outElig
      let searchZones : Array ZoneKind :=
        (if alsoHand then #[.hand] else #[]) ++
        (if alsoGraveyard then #[.graveyard] else #[]) ++
        (if includeLibrary then #[.library] else #[]) ++
        (if allowOutside then #[.outside] else #[])
      if !includeLibrary && !alsoHand && !alsoGraveyard && alsoOutside && !allowOutside then
        g.logMsg s!"{pl.name} cannot choose cards from outside the game while controlled by another player (CR 724.5b)"
      else
      let fullSpec := mkSearchObjectSpec eligible count dest after kind searchZones
        (shufflesLibrary := shuffles) (distinctNames := distinctNames)
        (libraryOwner? := effLibOwner?) (exileRest := exileRest)
        (exileForController? := exileOverride?) (searcher? := effSearcher?)
        (shareLandType := shareLandType) (mustFind := mustFind)
        (maxTotalManaValue? := maxTotalManaValue?)
      if optional then
        g.beginResolutionChoice p
          (.chooseBool s!"may search for {kind}: accept, or decline"
            (defaultAns := if eligible.isEmpty then .decline else .accept)
            (kind := .maySearch fullSpec none kind searchZones))
          s!"{pl.name} may search for {kind}"
      else if exileRest then
        -- Mandatory combined search (e.g. Doomsday): choose up to `count` (all available if fewer) and exile the rest.
        if eligible.isEmpty then
          g.finishLibrarySearch searchChooser #[] dest after kind (noneEligible := true)
            (shufflesLibrary := shuffles) (libraryOwner? := effLibOwner?)
            (exileRest := true) (searchZones := searchZones)
            (exileForController? := exileOverride?) (searcher? := effSearcher?)
        else if eligible.size <= count then
          -- Fewer than or equal to `count` total cards across searched zones: must choose all of them.
          g.finishLibrarySearch searchChooser eligible dest after kind (noneEligible := false)
            (shufflesLibrary := shuffles) (libraryOwner? := effLibOwner?)
            (exileRest := true) (searchZones := searchZones)
            (exileForController? := exileOverride?) (searcher? := effSearcher?)
        else
          g.beginResolutionChoice searchChooser (.chooseObjects fullSpec)
            s!"{g.playerName searchChooser} searches for {kind}"
      else if !mandatoryLibrary && includeLibrary && alsoHand then
        let handSpec := mkSearchObjectSpec handElig count dest after kind #[.hand]
          (shufflesLibrary := false) (distinctNames := distinctNames) (libraryOwner? := libraryOwner?)
          (maxTotalManaValue? := maxTotalManaValue?)
        g.beginResolutionChoice p
          (.chooseBool s!"may search library as well as hand for {kind}: accept, or decline for hand only"
            (defaultAns := if !handElig.isEmpty || eligible.isEmpty then .decline else .accept)
            (kind := .maySearch fullSpec (some handSpec) kind searchZones))
          s!"{pl.name} may search their hand and/or library for {kind}"
      else if !mandatoryLibrary && includeLibrary && alsoGraveyard then
        let gySpec := mkSearchObjectSpec gyElig count dest after kind #[.graveyard]
          (shufflesLibrary := false) (distinctNames := distinctNames) (libraryOwner? := libraryOwner?)
          (maxTotalManaValue? := maxTotalManaValue?)
        g.beginResolutionChoice p
          (.chooseBool s!"may search library as well as graveyard for {kind}: accept, or decline for graveyard only"
            (defaultAns := if !gyElig.isEmpty || eligible.isEmpty then .decline else .accept)
            (kind := .maySearch fullSpec (some gySpec) kind searchZones))
          s!"{pl.name} may search their library and/or graveyard for {kind}"
      else if !includeLibrary && alsoGraveyard then
        if eligible.isEmpty then
          g.logMsg s!"{pl.name} finds no {searchNoun kind}"
        else
          g.beginResolutionChoice p (.chooseObjects fullSpec)
            s!"{pl.name} searches their graveyard for {kind}"
      else if !includeLibrary && alsoHand then
        if eligible.isEmpty then
          g.logMsg s!"{pl.name} finds no {searchNoun kind}"
        else
          g.beginResolutionChoice p (.chooseObjects fullSpec)
            s!"{pl.name} searches their hand for {kind}"
      else if eligible.isEmpty && libPl.library.isEmpty then
        let g := g.record (GameEvent.searched g.turnNumber p libOwner #[] (cause := some (g.resolvingOrRuleCause p)))
        let g := g.logMsg s!"{pl.name} finds no {searchNoun kind}"
        if shuffles then g.shuffleThen libOwner (searchAfter p after) else g
      else
        g.beginResolutionChoice searchChooser (.chooseObjects fullSpec)
          (if oppCtrl?.isSome then
             s!"{g.playerName searchChooser} controls {pl.name} while searching for {kind}"
           else s!"{pl.name} searches for {kind}")
    | _, _ => g

/-- Search `p`'s library for up to `count` cards matching `pred` (CR 701.23). -/
def beginLibrarySearch (g : Game) (p : PlayerId) (pred : CardDef → Bool) (kind : String)
    (dest : SearchDest) (count : Nat := 1) (after : Option Instruction := none)
    (alsoHand : Bool := false) (optional : Bool := false)
    (alsoGraveyard : Bool := false) (includeLibrary : Bool := true)
    (distinctNames : Bool := false) : Game :=
  g.beginLibrarySearchObj p (fun o => pred (g.baseCard o)) kind dest count after
    alsoHand optional alsoGraveyard includeLibrary distinctNames

/-- `p` may search for `count` basic land cards and put them onto the
battlefield tapped (Settle the Wreckage, Avengers Disassembled). Declining
does not shuffle. -/
def offerMaySearchBasics (g : Game) (p : PlayerId) (count : Nat := 1) : Game :=
  if count == 0 || !g.stillInGame p then g
  else
    let kind :=
      if count == 1 then "a basic land card"
      else s!"{count} basic land cards"
    g.beginLibrarySearchObj p (fun o => g.hasSupertype o .basic && g.hasType o .land) kind
      (.battlefield true) count (optional := true)

end Game
end Mtg.Engine
