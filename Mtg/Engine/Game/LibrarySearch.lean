import Mtg.Engine.Game.Pumps
import Mtg.Engine.Game.SacrificeDiscard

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
    let g := g.logMsg s!"{(g.player p).name} puts {name}{phrase}"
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
      (g.chainPendingReplacement (.finishPlaceSearched p id name tapped cause), some id)
    else
      (g.finishPlaceSearched p id name tapped cause, some newId)

/-- Reveal `ids` and put them into `p`'s hand sequentially inside an open batch,
pausing across `Pending.chooseReplacement` / `sbaPaused` and emitting expired
`.playFromExile` logs once at batch exit. -/
def placeSearchedHandLoop (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (cause : Option EventCause := none)
    (pendingCard : Option (ObjectId × String) := none)
    (fromEventIdx? : Option Nat := none) : Game := Id.run do
  let loopFromIdx := fromEventIdx?.getD g.events.size
  if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
    return g.chainPendingReplacement
      (.finishPostStep (.placeSearchedHandLoop p ids cause pendingCard (some loopFromIdx)))
  let preLoopStart := g
  let mkPreLoop : Unit → Game := fun _ =>
    match fromEventIdx? with
    | some idx => g.mkHistoricalGameAt idx
    | none => preLoopStart
  let mut g := g
  if let some (fromId, name) := pendingCard then
    if (g.followMovedToZone? fromId (· == .hand p)).isSome then
      g := g.logMsg s!"{(g.player p).name} reveals {name} and puts it into their hand"
  for i in [0:ids.size] do
    let id := ids[i]!
    match g.findObject? id with
    | none => pure ()
    | some o =>
      let name := g.name o
      let revCause := some (cause.getD (g.resolvingOrRuleCause p))
      g := g.record (GameEvent.revealed g.turnNumber p #[id] (cause := revCause))
      let (g', _) := g.move id (.hand p) none (cause := cause) (deferPlayFromExileLogs := true)
      g := g'
      if g.sbaPaused then
        let rem := ids.extract (i + 1) ids.size
        return g.chainPendingReplacement
          (.finishPostStep (.placeSearchedHandLoop p rem cause (some (id, name)) (some loopFromIdx)))
      if (g.followMovedToZone? id (· == .hand p)).isSome then
        g := g.logMsg s!"{(g.player p).name} reveals {name} and puts it into their hand"
  return emitExpiredPlayFromExileLogsLazy mkPreLoop g loopFromIdx

/-- Put `ids` into their owners' graveyards sequentially inside an open batch,
deferring each `"is put into ...'s graveyard"` log across `Pending.chooseReplacement`
and emitting it only if the card actually arrived in `.graveyard owner`. -/
def placeSearchedGraveyardLoop (g : Game) (ids : Array ObjectId)
    (cause : Option EventCause := none)
    (pendingLog : Option (ObjectId × PlayerId × String) := none)
    (fromEventIdx? : Option Nat := none) : Game := Id.run do
  let loopFromIdx := fromEventIdx?.getD g.events.size
  if g.sbaPaused then
    return g.chainPendingReplacement
      (.placeSearchedGraveyardLoop ids cause pendingLog (some loopFromIdx))
  let preLoopStart := g
  let mkPreLoop : Unit → Game := fun _ =>
    match fromEventIdx? with
    | some idx => g.mkHistoricalGameAt idx
    | none => preLoopStart
  let mut g := g
  if let some (fromId, owner, name) := pendingLog then
    if (g.followMovedToZone? fromId (· == .graveyard owner)).isSome then
      g := g.logMsg s!"{name} is put into {(g.player owner).name}'s graveyard"
  for i in [0:ids.size] do
    let id := ids[i]!
    match g.findObject? id with
    | none => pure ()
    | some o =>
      let name := g.name o
      let owner := o.owner
      let (g', _) := g.move id (.graveyard owner) none (cause := cause) (deferPlayFromExileLogs := true)
      g := g'
      if g.sbaPaused then
        let rem := ids.extract (i + 1) ids.size
        return g.chainPendingReplacement
          (.placeSearchedGraveyardLoop rem cause (some (id, owner, name)) (some loopFromIdx))
      if (g.followMovedToZone? id (· == .graveyard owner)).isSome then
        g := g.logMsg s!"{name} is put into {(g.player owner).name}'s graveyard"
  return emitExpiredPlayFromExileLogsLazy mkPreLoop g loopFromIdx

/-- Exile `ids` sequentially inside an open batch and link each card that
arrives in `.exile` to `source`'s CR 607.2a `leaveTriggerExile` list, pausing
across `Pending.chooseReplacement` via `.exileSearchedLinkedLoop`. -/
def exileSearchedLinkedLoop (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (source : Option ObjectId) (cause : Option EventCause := none)
    (pendingFromId : Option ObjectId := none)
    (fromEventIdx? : Option Nat := none) : Game := Id.run do
  let loopFromIdx := fromEventIdx?.getD g.events.size
  if g.sbaPaused then
    return g.chainPendingReplacement
      (.finishPostStep (.exileSearchedLinkedLoop p ids source cause pendingFromId (some loopFromIdx)))
  let preLoopStart := g
  let mkPreLoop : Unit → Game := fun _ =>
    match fromEventIdx? with
    | some idx => g.mkHistoricalGameAt idx
    | none => preLoopStart
  let mut g := g
  if let some fid := pendingFromId then
    if let some moved := g.followMovedToZone? fid (· == .exile) then
      if let some src := source.bind g.findObject? then
        g := g.changeObject src.id (.pushLeaveTriggerExile moved.id)
      g := g.logMsg s!"{(g.player p).name} exiles {g.name moved}"
  for i in [0:ids.size] do
    let id := ids[i]!
    match g.findObject? id with
    | none => pure ()
    | some o =>
      let name := g.name o
      let (g1, linkCause) : Game × EventCause :=
        match cause with
        | some c => (g, c)
        | none =>
          match g.currentResolvingContext? with
          | some _ => g.allocDelayedCause (some p) source
          | none => (g, .gameRule .spellCast)
      let (g2, _) := g1.move id .exile none (cause := some linkCause) (deferPlayFromExileLogs := true)
      g := g2
      if g.sbaPaused then
        let rem := ids.extract (i + 1) ids.size
        return g.chainPendingReplacement
          (.finishPostStep (.exileSearchedLinkedLoop p rem source (some linkCause) (some id) (some loopFromIdx)))
      if let some moved := g.followMovedToZone? id (· == .exile) then
        if let some src := source.bind g.findObject? then
          g := g.changeObject src.id (.pushLeaveTriggerExile moved.id)
        g := g.logMsg s!"{(g.player p).name} exiles {name}"
  return emitExpiredPlayFromExileLogsLazy mkPreLoop g loopFromIdx

/-- Exile `id` and link the exiled card to `source` via CR 607.2a `leaveTriggerExile`. -/
def exileSearchedLinked (g : Game) (p : PlayerId) (id : ObjectId)
    (source : Option ObjectId) (cause : Option EventCause := none) : Game :=
  g.exileSearchedLinkedLoop p #[id] source cause

/-- Behold `subtype`. If you do, untap the land this search just found (CR 608.2c / 701.4). -/
def beholdAndMaybeUntap (g : Game) (p : PlayerId) (landId : ObjectId) (subtype : CardSubtype) : Game :=
  let instrCause (g : Game) (defaultCause : EventCause) : EventCause :=
    match g.currentResolvingContext? with
    | some (s, c) => .oneShotEffect none s (c.orElse (fun _ => some p))
    | none => defaultCause
  let g := g.beholdQuality p subtype (cause := some (instrCause g (.gameRule .spellCast)))
  if !g.qualityWasBeheld p subtype then g
  else
    match g.followMovedToZone? landId (· == .battlefield) with
    | some o =>
      if o.isOnBattlefield && o.status.tapped && !g.hostCantBecomeUntapped o then
        let untapCause := instrCause g (.turnBased .untapAll)
        g.untapPermanent o (cause := some untapCause)
      else g
    | none => g

/-- Run a search's post-shuffle action when the shuffle did not pause. -/
def applySearchAfter (g : Game) : Game :=
  let after := g.afterRandom
  let g := g.change (.afterRandom .none)
  match after with
  | .putOnTop p ids => g.putIdsOnTop p ids
  | .beholdUntap p landId subtype => g.beholdAndMaybeUntap p landId subtype
  | .discardRandom p =>
    let hand := g.discardableHandIds p
    if hand.isEmpty then g
    else if hand.size == 1 then g.discardFromHandRandomly p hand[0]!
    else g.changes #[.pending (.resolveRandom (.chooseObject hand)), .afterRandom (.discardRandom p)]
  | other => g.change (.afterRandom other)

/-- Shuffle, then run `onDone`. A random pause keeps `onDone` until the
host supplies the order. An as-enters or replacement choice already waiting
completes first and then runs the shuffle via `PendingReplacement.shuffleThen`. -/
def shuffleThen (g : Game) (p : PlayerId) (onDone : AfterRandom) : Game :=
  if !g.stillInGame p then
    if onDone != .none && !onDone.player?.any (fun r => !g.stillInGame r) then
      if g.pending != .none && g.pendingRandom?.isNone then
        g.chainPendingReplacement (.shuffleThen p onDone)
      else
        g.withContinuationFrame fun g =>
          let g := (g.change (.afterRandom onDone)).continueIfShuffled
          g.applySearchAfter
    else g
  else if g.pending != .none && g.pendingRandom?.isNone then
    g.chainPendingReplacement (.shuffleThen p onDone)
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

/-- Two-pass simultaneous battlefield placement for `placeSearchedBatch`:
first move every searched card in `remainingIds` onto `.battlefield` using
shared `preBf` (so co-entering permanents see each other's presence during
post-entry checks and share a single arrival `BatchId`), then run
`finishPlaceSearched` on each `entered` card. -/
def placeSearchedBatchCore (g : Game) (p : PlayerId) (remainingIds : Array ObjectId)
    (tapped : Bool) (cause : Option EventCause := none)
    (entered : Array (ObjectId × String) := #[])
    (preBattlefield : Option (Array GameObject) := none)
    (fromEventIdx? : Option Nat := none)
    (extraEntersWith : CounterBag := #[]) : Game := Id.run do
  let loopFromIdx := fromEventIdx?.getD g.events.size
  let preLoopStart := g
  let mkPreLoop : Unit → Game := fun _ =>
    match fromEventIdx? with
    | some idx => g.mkHistoricalGameAt idx
    | none => preLoopStart
  let preBf := preBattlefield.getD g.battlefield
  let mut g := g
  let mut entered := entered
  for i in [0:remainingIds.size] do
    let id := remainingIds[i]!
    match g.findObject? id with
    | none => pure ()
    | some o =>
      let name := g.name o
      let (g', _) := g.putOntoBattlefield id p (tapped := tapped)
        (extraEntersWith := extraEntersWith)
        (preBattlefield := some preBf) (cause := cause) (deferPlayFromExileLogs := true)
      g := g'
      entered := entered.push (id, name)
      if g.sbaPaused || g.pending != .none then
        let rem := remainingIds.extract (i + 1) remainingIds.size
        return g.chainPendingReplacement
          (.placeSearchedBatch p rem tapped cause entered (some preBf) (some loopFromIdx) extraEntersWith)
  for i in [0:entered.size] do
    let (fromId, name) := entered[i]!
    g := g.finishPlaceSearched p fromId name tapped cause
    if g.sbaPaused || g.pending != .none then
      let remEntered := entered.extract (i + 1) entered.size
      g := g.chainPendingReplacement
        (.placeSearchedBatch p #[] tapped cause remEntered (some preBf) (some loopFromIdx) extraEntersWith)
      return g
  return emitExpiredPlayFromExileLogsLazy mkPreLoop g loopFromIdx

/-- Place each searched card in `ids` onto the battlefield simultaneously in a
single `withBatch`, chaining `.placeSearchedBatch` if an earlier placement or
untap replacement pauses on `Pending.chooseReplacement`. -/
def placeSearchedBatch (g : Game) (p : PlayerId) (ids : Array ObjectId) (tapped : Bool)
    (cause : Option EventCause := none)
    (entered : Array (ObjectId × String) := #[])
    (preBattlefield : Option (Array GameObject) := none)
    (fromEventIdx? : Option Nat := none)
    (extraEntersWith : CounterBag := #[]) : Game :=
  if preBattlefield.isSome then
    g.placeSearchedBatchCore p ids tapped cause entered preBattlefield fromEventIdx? extraEntersWith
  else
    g.withBatch cause fun g =>
      g.placeSearchedBatchCore p ids tapped cause entered (some g.battlefield) fromEventIdx? extraEntersWith

/-- Finish the post-`placeSearched` steps (moving remaining cards to hand,
shuffling, behold-untap, or waiting `+1/+1` counter) of `finishLibrarySearch`. -/
def finishSearchAfterPlace (g : Game) (p : PlayerId) (fromId : Option ObjectId)
    (dest : SearchDest) (after : Option Instruction) (fromLibrary : Bool)
    (handRest : Array ObjectId := #[]) (cause : Option EventCause := none) : Game :=
  match dest with
  | .battlefield _ =>
    g.shuffleSearch p after
  | .battlefieldTappedThenHand =>
    let g :=
      if handRest.isEmpty then g
      else g.withBatch cause fun g =>
        g.placeSearchedHandLoop p handRest (cause := cause)
    g.shuffleSearch p after
  | .battlefieldTappedBeholdUntap subtype =>
    match fromId.bind (fun fid => g.followMovedToZone? fid (· == .battlefield)) with
    | some o => g.shuffleThen p (.beholdUntap p o.id subtype)
    | none => g.shuffleSearch p after
  | .battlefieldFromHandOrLibrary | .battlefieldFromGraveyardOrLibrary _ =>
    if fromLibrary then g.shuffleSearch p after else g
  | .battlefieldFromHandOnly | .battlefieldFromGraveyardOnly _ => g
  | _ => g.shuffleSearch p after

/-- Send the chosen cards to `dest`, shuffle, then do `after`. An empty `ids`
is "chooses not to find" (CR 701.23b), or "finds no ..." when `noneEligible`
is set. -/
def finishLibrarySearch (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (dest : SearchDest) (after : Option Instruction) (kind : String)
    (noneEligible : Bool := false) : Game :=
  let allocSearchStepCause (g : Game) (source : Option ObjectId := none) : Game × EventCause :=
    match g.currentResolvingContext? with
    | some _ => g.allocDelayedCause (some p) source
    | none => (g, .gameRule .spellCast)
  let noun := searchNoun kind
  if ids.isEmpty then
    let msg :=
      if noneEligible then s!"{(g.player p).name} finds no {noun}"
      else s!"{(g.player p).name} chooses not to find a {noun}"
    match dest with
    | .battlefieldFromHandOnly | .battlefieldFromGraveyardOnly _ => g.logMsg msg
    | _ =>
      let g := g.record (GameEvent.searched g.turnNumber p p #[] (cause := some (g.resolvingOrRuleCause p)))
      let g := g.logMsg msg
      match dest with
      | .handThenDiscardRandom => g.shuffleThen p (.discardRandom p)
      | _ => g.shuffleSearch p after
  else
    match dest with
    | .battlefield tapped =>
      let (g, cause) := allocSearchStepCause g
      let g := g.record (GameEvent.searched g.turnNumber p p ids (cause := some cause))
      let g := g.placeSearchedBatch p ids tapped (cause := some cause)
      if g.pending != .none then
        g.chainPendingReplacement (.finishSearchAfterPlace p none dest after true #[] (some cause))
      else
        g.finishSearchAfterPlace p none dest after true #[] (some cause)
    | .hand | .handDistinctNames =>
      let (g, cause) := allocSearchStepCause g
      let g := g.record (GameEvent.searched g.turnNumber p p ids (cause := some cause))
      let g := g.withBatch (some cause) fun g =>
        g.placeSearchedHandLoop p ids (cause := some cause)
      g.shuffleSearch p after
    | .handThenDiscardRandom =>
      let (g, cause) := allocSearchStepCause g
      let g := g.record (GameEvent.searched g.turnNumber p p ids (cause := some cause))
      let g := g.withBatch (some cause) fun g =>
        g.placeSearchedHandLoop p ids (cause := some cause)
      g.shuffleThen p (.discardRandom p)
    | .graveyard =>
      let (g, cause) := allocSearchStepCause g
      let g := g.record (GameEvent.searched g.turnNumber p p ids (cause := some cause))
      let g := g.withBatch (some cause) fun g =>
        g.placeSearchedGraveyardLoop ids (cause := some cause)
      if g.pending != .none then
        g.chainPendingReplacement (.finishSearchAfterPlace p none dest after true #[] (some cause))
      else
        g.finishSearchAfterPlace p none dest after true #[] (some cause)
    | .topAfterShuffle =>
      let (g, cause) := allocSearchStepCause g
      let g := g.record (GameEvent.searched g.turnNumber p p ids (cause := some cause))
      let g := g.record (GameEvent.revealed g.turnNumber p ids (cause := some cause))
      let g := ids.foldl (fun g id =>
        match g.findObject? id with
        | some o => g.logMsg s!"{(g.player p).name} reveals {g.name o}"
        | none => g) g
      g.shuffleThen p (.putOnTop p ids)
    | .exileLinked source =>
      let (g, linkCause) := allocSearchStepCause g source
      let g := g.record (GameEvent.searched g.turnNumber p p ids (cause := some linkCause))
      let g := g.withBatch (some linkCause) fun g =>
        g.exileSearchedLinkedLoop p ids source (cause := some linkCause)
      g.shuffleSearch p after
    | .battlefieldTappedThenHand =>
      let (g, cause) := allocSearchStepCause g
      let g := g.record (GameEvent.searched g.turnNumber p p ids (cause := some cause))
      let handRest := ids.extract 1 ids.size
      let g :=
        match ids[0]? with
        | some id => (g.placeSearched p id true (cause := some cause)).1
        | none => g
      if g.pending != .none then
        g.chainPendingReplacement
          (.finishSearchAfterPlace p ids[0]? dest after true handRest (some cause))
      else
        g.finishSearchAfterPlace p ids[0]? dest after true handRest (some cause)
    | .battlefieldTappedBeholdUntap _ =>
      match ids[0]? with
      | none => g.shuffleSearch p after
      | some id =>
        let (g, cause) := allocSearchStepCause g
        let g := g.record (GameEvent.searched g.turnNumber p p ids (cause := some cause))
        let (g, _) := g.placeSearched p id true (cause := some cause)
        if g.pending != .none then
          g.chainPendingReplacement
            (.finishSearchAfterPlace p (some id) dest after true #[] (some cause))
        else
          g.finishSearchAfterPlace p (some id) dest after true #[] (some cause)
    | .battlefieldFromHandOrLibrary =>
      let libIds := ids.filter (fun id =>
        (g.findObject? id).any (·.zone == .library p))
      let (g, cause) := allocSearchStepCause g
      let g := g.record (GameEvent.searched g.turnNumber p p libIds (cause := some cause))
      let g := g.placeSearchedBatch p ids false (cause := some cause)
      if g.pending != .none then
        g.chainPendingReplacement
          (.finishSearchAfterPlace p none dest after true #[] (some cause))
      else
        g.finishSearchAfterPlace p none dest after true #[] (some cause)
    | .battlefieldFromHandOnly =>
      let (g, cause) := allocSearchStepCause g
      let g := g.placeSearchedBatch p ids false (cause := some cause)
      if g.pending != .none then
        g.chainPendingReplacement
          (.finishSearchAfterPlace p none dest after false #[] (some cause))
      else
        g.finishSearchAfterPlace p none dest after false #[] (some cause)
    | .battlefieldFromGraveyardOrLibrary extraCounters =>
      let libIds := ids.filter (fun id =>
        (g.findObject? id).any (·.zone == .library p))
      let (g, cause) := allocSearchStepCause g
      let g := g.record (GameEvent.searched g.turnNumber p p libIds (cause := some cause))
      let g := g.placeSearchedBatch p ids false (cause := some cause)
        (extraEntersWith := extraCounters)
      if g.pending != .none then
        g.chainPendingReplacement
          (.finishSearchAfterPlace p none dest after true #[] (some cause))
      else
        g.finishSearchAfterPlace p none dest after true #[] (some cause)
    | .battlefieldFromGraveyardOnly extraCounters =>
      let (g, cause) := allocSearchStepCause g
      let g := g.placeSearchedBatch p ids false (cause := some cause)
        (extraEntersWith := extraCounters)
      if g.pending != .none then
        g.chainPendingReplacement
          (.finishSearchAfterPlace p none dest after false #[] (some cause))
      else
        g.finishSearchAfterPlace p none dest after false #[] (some cause)

/-- Search `p`'s library for up to `count` cards matching live-object predicate
`pred` (CR 701.23). The player looks at all cards in the library (CR 701.23a)
and chooses which matching cards to find, or none (CR 701.23b). `optional` (or a
hand/graveyard-and/or-library search) offers a choice to skip searching the
library, in which case the library is not looked at or shuffled. -/
def beginLibrarySearchObj (g : Game) (p : PlayerId) (pred : GameObject → Bool) (kind : String)
    (dest : SearchDest) (count : Nat := 1) (after : Option Instruction := none)
    (alsoHand : Bool := false) (optional : Bool := false)
    (alsoGraveyard : Bool := false) : Game :=
  if !g.stillInGame p then g
  else
    let keep (id : ObjectId) := (g.findObject? id).any (fun o => isDiscardableCard o && pred o)
    let pl := g.player p
    let isGyOrLib := match dest with | .battlefieldFromGraveyardOrLibrary _ => true | _ => false
    let isGyOnly := match dest with | .battlefieldFromGraveyardOnly _ => true | _ => false
    let eligible :=
      if count == 0 then #[]
      else if isGyOnly then pl.graveyard.filter keep
      else
        (if alsoHand then pl.hand.filter keep else #[]) ++
        (if alsoGraveyard then pl.graveyard.filter keep else #[]) ++
        pl.library.filter keep
    if optional then
      g.beginResolutionChoice p (.maySearchLibrary eligible count dest after kind)
        s!"{pl.name} may search for {kind}"
    else if dest == .battlefieldFromHandOrLibrary then
      g.beginResolutionChoice p (.maySearchLibrary eligible count dest after kind)
        s!"{pl.name} may search their hand and/or library for {kind}"
    else if isGyOrLib then
      g.beginResolutionChoice p (.maySearchLibrary eligible count dest after kind)
        s!"{pl.name} may search their library and/or graveyard for {kind}"
    else if isGyOnly then
      if eligible.isEmpty then
        g.logMsg s!"{pl.name} finds no {searchNoun kind}"
      else
        g.beginResolutionChoice p (.searchLibrary eligible count dest after kind)
          s!"{pl.name} searches their graveyard for {kind}"
    else if eligible.isEmpty && pl.library.isEmpty then
      let g := g.record (GameEvent.searched g.turnNumber p p #[] (cause := some (g.resolvingOrRuleCause p)))
      let g := g.logMsg s!"{pl.name} finds no {searchNoun kind}"
      match dest with
      | .handThenDiscardRandom => g.shuffleThen p (.discardRandom p)
      | _ => g.shuffleSearch p after
    else
      g.beginResolutionChoice p (.searchLibrary eligible count dest after kind)
        s!"{pl.name} searches for {kind}"

/-- Search `p`'s library for up to `count` cards matching `pred` (CR 701.23). -/
def beginLibrarySearch (g : Game) (p : PlayerId) (pred : CardDef → Bool) (kind : String)
    (dest : SearchDest) (count : Nat := 1) (after : Option Instruction := none)
    (alsoHand : Bool := false) (optional : Bool := false)
    (alsoGraveyard : Bool := false) : Game :=
  g.beginLibrarySearchObj p (fun o => pred (g.baseCard o)) kind dest count after alsoHand optional alsoGraveyard

/-- `p` may search for `count` basic land cards and put them onto the
battlefield tapped (Settle the Wreckage, Avengers Disassembled). Declining
does not shuffle. -/
def offerMaySearchBasics (g : Game) (p : PlayerId) (count : Nat := 1) : Game :=
  if count == 0 || !g.stillInGame p then g
  else
    let kind :=
      if count == 1 then "a basic land card"
      else s!"{count} basic land cards"
    g.beginLibrarySearch p isBasicLandCard kind (.battlefield true) count
      (optional := true)

/-- Search `p`'s library for a card matching `pred` and put it onto the
battlefield (tapped if `tapped`), then shuffle (CR 701.23). -/
def resolveSearchLibrary (g : Game) (p : PlayerId) (pred : CardDef → Bool)
    (tapped : Bool) (kind : String) : Game :=
  g.beginLibrarySearch p pred kind (.battlefield tapped)

/-- Search `p`'s library for a Forest card, put it onto the battlefield, then
shuffle (CR 701.23 / 305.7). -/
def resolveSearchForest (g : Game) (p : PlayerId) : Game :=
  g.resolveSearchLibrary p isForestCard false "a Forest card"

/-- Exile the top card of `p`'s library and grant permission to play it until
the end of that player's next turn (CR 701.18). -/
def resolveExileTopPlayUntilEndOfNextTurn (g : Game) (p : PlayerId) : Game :=
  if !g.stillInGame p then g
  else
    let pl := g.player p
    if pl.library.isEmpty then
      g.logMsg s!"{pl.name} has no cards in their library to exile"
    else
      let top := pl.library.back!
      let (g, cause) := g.allocDelayedCause (some p)
      let (g, _) := g.move top .exile none (cause := some cause)
      if let .chooseReplacement .. := g.pending then
        g.chainPendingReplacement
          (.finishPostStep (.grantPlayUntilEndOfNextTurn p top (some cause)))
      else
        match g.followMovedToZone? top (· == .exile) with
        | some moved =>
          let g := g.createEffect (.playPermission moved.id { player := p } (turnEnds := 2))
            (cause := some cause)
          g.logMsg
            s!"{pl.name} exiles {g.name moved} and may play it until the end of their next turn"
        | none => g

end Game
end Mtg.Engine
