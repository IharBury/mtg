import Mtg.Engine.Game.Casting.Completion
import Mtg.Engine.Game.Library
import Mtg.Engine.Game.Tokens

/-!
# Sacrifice and discard prompts (CR 701.21 / 701.9)

Multi-player sacrifice and discard flows resolved in APNAP order,
connive (CR 701.50), and sacrifices paid for activations.
-/

namespace Mtg.Engine
namespace Game

/-- Sacrifice each `(actor, oid)` in `remaining` sequentially inside an open or
standalone batch, pausing on `Pending.chooseReplacement` or `sbaPaused` and
optionally creating a 4/4 Beast token if `createBeastFor` is set. -/
def sacrificePermanentsLoop (g : Game) (remaining : Array (PlayerId × ObjectId))
    (preBattlefield : Option (Array GameObject) := none)
    (cause : Option EventCause := none)
    (createBeastFor : Option PlayerId := none)
    (passiveLog : Bool := false) : Game :=
  if g.sbaPaused then
    g.chainWork
      (.sacrificePermanentsLoop remaining preBattlefield cause createBeastFor passiveLog)
  else
    let runLoop (g : Game) : Game := Id.run do
      let mut g := g
      let preBf := preBattlefield.getD g.battlefield
      for h : i in [0:remaining.size] do
        let (who, id) := remaining[i]'h.upper
        match g.findObject? id with
        | some o =>
          if o.isOnBattlefield then
            let msg :=
              if passiveLog then s!"{g.name o} is sacrificed"
              else s!"{g.playerName who} sacrifices {g.name o}"
            g := g.sacrificeToGraveyard o msg
              (cause := cause) (preBattlefield := some preBf)
            if g.sbaPaused then
              let rem := remaining.extract (i + 1) remaining.size
              g := g.chainWork
                (.sacrificePermanentsLoop rem (some preBf) cause createBeastFor passiveLog)
              return g
        | none => pure ()
      if let some ctrl := createBeastFor then
        g := g.createKindTokens ctrl .beast44trample 1 (cause := cause)
      return g
    if remaining.size > 1 && g.currentBatch.isNone then
      g.withBatch cause runLoop
    else
      runLoop g

/-- CR 700.8d (*Stick Together*): each living player in `remainingPlayers` (APNAP order) chooses
a party from among creatures they control (up to one each of Cleric, Rogue, Warrior, and Wizard,
each creature filling at most one role); players with no party-eligible creatures automatically
have an empty party without opening a prompt; once every player has chosen, all living players in
`allPlayers` simultaneously sacrifice all other creatures they control via
`sacrificePermanentsLoop` (pause-safe across CR 616.1 replacements, honoring `cantSacrificeObject`). -/
def stepChooseParty (g : Game) (allPlayers : Array PlayerId)
    (remainingPlayers : Array PlayerId) (chosen : Array (PlayerId × Array ObjectId))
    (cause : EventCause) : Game := Id.run do
  for i in [0:remainingPlayers.size] do
    if let some p := remainingPlayers[i]? then
      if g.stillInGame p then
        let tail := remainingPlayers.extract (i + 1) remainingPlayers.size
        let eligible := g.partyEligibleCreatureIds p
        if !eligible.isEmpty then
          return g.beginResolutionChoice p
            (.chooseObjects {
              candidates := eligible
              prompt := "choose a party from among creatures you control (up to one each of Cleric, Rogue, Warrior, and Wizard)"
              policy := .party
              defaultPick := .maxParty
              action := .chooseParty allPlayers tail chosen cause
              liveZone? := some .battlefield
            })
            s!"{g.playerName p} chooses a party from among creatures they control"
  let causeCtrl? : Option PlayerId :=
    match cause.unreplaced with
    | .oneShotEffect _ _ c? => c?
    | _ => none
  let mut toSac : Array (PlayerId × ObjectId) := #[]
  for p in allPlayers do
    if g.stillInGame p then
      let kept := (chosen.find? (·.1 == p)).map Prod.snd |>.getD #[]
      for o in g.permanentsOf p do
        if g.isCreature o && !kept.contains o.id &&
            !g.cantSacrificeObject p o (causeCtrl? := causeCtrl?) then
          toSac := toSac.push (p, o.id)
  if toSac.isEmpty then return g
  return g.sacrificePermanentsLoop toSac (cause := some cause)

/-- Sacrifice the chosen creatures simultaneously. -/
def finishChosenSacrifices (g : Game) (chosen : Array ObjectId) : Game :=
  let pairs := chosen.filterMap (fun id =>
    match g.findObject? id with
    | some o =>
      if o.isOnBattlefield && g.isCreature o then
        some ((g.controllerOf o).getD o.owner, id)
      else none
    | none => none)
  let preBf := g.battlefield
  let g := if g.pending != .none then g.change (.pending .none) else g
  g.withBatch none fun g =>
    g.sacrificePermanentsLoop pairs (preBattlefield := some preBf)

/-- Close `g.discardBatch` when it owns `g.currentBatch`, evaluating batch-level
discard and graveyard-arrival triggers once (CR 603.2c / 701.9b). -/
def closeCurrentDiscardBatch (g : Game) : Game :=
  match g.discardBatch with
  | some (dbBid, dbStartIdx) =>
    let g := g.change (.discardBatch none)
    if g.currentBatch.map Prod.fst == some dbBid then
      g.finishOpenBatchAndLinkedExile dbBid dbStartIdx
    else g
  | none => g

/-- Record `PermanentEvent.connived` for `sid` (CR 701.50a–b), using its live
snapshot if on the battlefield or LKI snapshot if it left the battlefield. -/
def recordConnivedEvent (g : Game) (sid : ObjectId) (fallbackCtrl : PlayerId) : Game :=
  let (snap, ctrl) : EventObject × PlayerId :=
    match g.findObject? sid with
    | some o => (g.snapshot o, (g.controllerOf o).getD fallbackCtrl)
    | none =>
      match g.lastKnownBefore? sid with
      | some eo => (eo, eo.controller.getD fallbackCtrl)
      | none => ({ id := some sid, controller := some fallbackCtrl }, fallbackCtrl)
  g.record (GameEvent.connived g.turnNumber snap ctrl)

/-- Ask the next player who has a card to discard, or resume priority.
`count` is how many cards each player in `players` must discard, one at a time.
Across multi-card / multi-player prompts (`count > 1`, `thirstDiscardsLeft > 1`,
or multiple players), `discardCountPerPlayer` preserves `count` for later players
in `players` and a shared `pausedBatch` (`discardBatch`) stays open across the
individual per-card `.discard` moves so batch-level discard / graveyard-arrival
triggers evaluate once when the instruction finishes (CR 101.4 / 118.12a /
603.2c / 701.9b). -/
def beginDiscardCards (g : Game) (players : Array PlayerId) (count : Nat := 1)
    (samePlayer : Bool := false) (resuming : Bool := false) : Game :=
  if !resuming && count == 0 && g.thirstDiscardsLeft == 0 then g
  else
    match g.nextActorWithHandCard players with
    | none =>
      let skipped := players.filter (fun p => g.stillInGame p && (g.discardableHandIds p).isEmpty)
      let g := g.logForPlayers skipped (fun p =>
        s!"{g.playerName p} has no card to discard")
      let g :=
        match g.conniveSource with
        | some sid =>
          let ctrl := players[0]?.getD g.activePlayer
          ((g.change (.conniveSource none)).recordConnivedEvent sid ctrl).logMsg
            "No card is discarded; the conniving creature does not receive a +1/+1 counter"
        | none => g
      let g := g.changes #[
        .pending .none, .thirstDiscardsLeft 0,
        .pendingDiscardsLeft 0, .discardCountPerPlayer 0]
      g.closeCurrentDiscardBatch
    | some (p, rest) =>
      let prefixIdx := players.findIdx? (· == p) |>.getD 0
      let skipped := (players.extract 0 prefixIdx).filter (fun q =>
        g.stillInGame q && (g.discardableHandIds q).isEmpty)
      let g := g.logForPlayers skipped (fun q =>
        s!"{g.playerName q} has no card to discard")
      let keptSamePlayer := resuming && samePlayer && players[0]? == some p
      let isNonThirstMulti := g.thirstDiscardsLeft == 0 && (count > 1 || !rest.isEmpty)
      let needsBatch := isNonThirstMulti || g.thirstDiscardsLeft > 1
      let g :=
        if (count > 1 || needsBatch) && g.continuations.isEmpty then
          g.change (.pushContinuationFrame {})
        else g
      let g :=
        if !resuming && g.thirstDiscardsLeft == 0 then
          let perPlayer := if count > 1 then count else 0
          if g.discardCountPerPlayer != perPlayer then g.change (.discardCountPerPlayer perPlayer)
          else g
        else g
      let g :=
        if !keptSamePlayer && g.thirstDiscardsLeft == 0 then
          let nextLeft := if count > 1 then count else 0
          if g.pendingDiscardsLeft != nextLeft then g.change (.pendingDiscardsLeft nextLeft)
          else g
        else g
      let g :=
        if !resuming && needsBatch && g.currentBatch.isNone && g.discardBatch.isNone then
          let batchId : BatchId := ⟨g.nextBatchId⟩
          let startIdx := g.events.size
          let batchCause :=
            g.currentResolvingContext?.map fun (src, ctrl) => .oneShotEffect none src ctrl
          let g := g.change (.pauseBatch batchId batchCause (some startIdx) none)
          g.change (.discardBatch (some (batchId, startIdx)))
        else g
      let hand := g.discardableHandIds p
      let want := if g.pendingDiscardsLeft > 0 then g.pendingDiscardsLeft else 1
      let nReq := Nat.min want hand.size
      let policy : ObjectChoicePolicy :=
        if g.thirstDiscardsLeft > 0 then
          .discardOrType g.thirstDiscardsLeft g.thirstDiscardType
        else
          .range nReq nReq false
      let defaultPick : ObjectChoiceDefault :=
        if g.thirstDiscardsLeft > 0 then .last 1 else .last (max 1 nReq)
      g.beginResolutionChoice p
        (.chooseObjects {
          candidates := hand
          prompt := "discard a card"
          policy
          defaultPick
          action := .discardChain rest
          acceptDiscardAlias := true })
        s!"{g.playerName p} must discard a card"

/-- Execute the remaining `extraDraws`, connive draws, and discard prompt of
`applyConnive`. -/
def finishConniveDraws (g : Game) (controller : PlayerId)
    (extraDraws : Array (Nat × ReplacementId))
    (conniveDrawCause : Option EventCause)
    (stage : ConniveDrawStage := .draws)
    (count : Nat := 1) : Game := Id.run do
  if g.drawPaused then
    return g.chainWork
      (.finishConniveDraws controller extraDraws conniveDrawCause stage count)
  if !g.stillInGame controller then
    return g
  if count == 0 then
    return if g.conniveSource.isSome then g.change (.conniveSource none) else g
  let mut g := g
  if stage == .draws then
    for h : i in [0:extraDraws.size] do
      let (n, rid) := extraDraws[i]'h.upper
      let c := g.wrapReplacedCause rid none (some controller)
      g := g.draw controller n (cause := c)
      if g.drawPaused then
        let rem := extraDraws.extract (i + 1) extraDraws.size
        return g.chainWork
          (.finishConniveDraws controller rem conniveDrawCause .draws count)
    g := g.draw controller count (cause := conniveDrawCause)
    if g.drawPaused then
      return g.chainWork
        (.finishConniveDraws controller #[] conniveDrawCause .discardOnly count)
  if (g.discardableHandIds controller).isEmpty then
    let sid? := g.conniveSource
    g := g.change (.conniveSource none)
    if let some sid := sid? then
      g := g.recordConnivedEvent sid controller
    return g.logMsg "No card is discarded; the conniving creature does not receive a +1/+1 counter"
  else
    return g.beginDiscardCards #[controller] (count := count)

/-- Draw `count` cards, then discard `count` cards. For each nonland discarded,
if the source is still on the battlefield, put a +1/+1 counter on it (CR 701.50).
The creature still connives if it has left (CR 701.50b / Ruling 2474). -/
def applyConnive (g : Game) (controller : PlayerId) (sourceId : Option ObjectId)
    (count : Nat := 1) : Game :=
  if count == 0 then g
  else if g.drawPaused then
    g.chainWork (.connive controller sourceId count)
  else if !g.stillInGame controller then g
  else
  let run (g : Game) : Game :=
    -- CR 616.1 replacement loop for Leader's `.extraDrawOnConnive` ("If a
    -- creature you control would connive, draw a card, then that creature
    -- connives instead", CR 614.5).
    let res :=
      g.runReplacementLoopPure (#[] : Array (Nat × ReplacementId))
        (fun _ => Id.run do
          let mut pairs : Array (ReplacementCandidate × Nat) := #[]
          for o in g.battlefield do
            let srcCtrl := (g.controllerOf o).getD o.owner
            let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
            for ab in g.staticAbilities o do
              match ab with
              | .replacement cond? spec =>
                if cond?.all (EvalExpr.evalCondition g env) then
                  for sp in spec.flatten do
                    match sp with
                    | .extraDrawOnConnive who sc n =>
                      let conniverOk :=
                        match sourceId.bind (EvalExpr.resolveObjectView? g env) with
                        | some v => EvalExpr.evalObjectPred g env v sc.pred
                        | none => true
                      if n > 0 && EvalExpr.matchesPlayerFilter g env who controller && conniverOk then
                        let spec : ReplacementSpec :=
                          { id := { kind := .extraDrawOnConnive, object := some o.id }
                            source := some o.id
                            controller := some srcCtrl
                            affectedPlayer := controller
                            kind := .extraDrawOnConnive controller n }
                        pairs := pairs.push ((ReplacementOrPrevention.replacement spec).toCandidate, n)
                    | _ => pure ()
              | _ => pure ()
          for (_, eff) in g.activeEffects do
            match eff with
            | .replacement spec d =>
              if g.durationActive d then
                match spec.kind with
                | .extraDrawOnConnive who n =>
                  if who == controller then
                    pairs := pairs.push ((ReplacementOrPrevention.replacement { spec with affectedPlayer := controller }).toCandidate, n)
                | _ => pure ()
            | _ => pure ()
          return pairs)
        (fun draws chosen n => draws.push (n, chosen.id))
        (maxSteps := 32)
    match res.choice? with
    | some (chooser, choices) =>
      g.promptChooseReplacement chooser choices (.connive controller sourceId count)
    | none =>
      let g := g.consumeReplacementOrder res.applied
      let g := g.change (.conniveSource sourceId)
      let g := g.logMsg (if count == 1 then s!"{g.playerName controller}'s creature connives"
        else s!"{g.playerName controller}'s creature connives {count}")
      let conniveDrawCause :=
        res.state.foldl (fun acc (_, rid) =>
          g.wrapReplacedCause rid acc (some controller)) none
      g.finishConniveDraws controller res.state conniveDrawCause .draws count
  g.withContinuationFrame run

/-- Finish a pending connive after one or more cards are discarded (CR 701.50a). -/
def finishConniveDiscards (g : Game) (discarded : Array GameObject)
    (clearSource : Bool := true) : Game :=
  match g.conniveSource with
  | none => g
  | some sid =>
    let g := if clearSource then g.change (.conniveSource none) else g
    let nonlands := (discarded.filter (fun c => !g.isLand c)).size
    let fallbackCtrl := (discarded[0]?.map (·.owner)).getD g.activePlayer
    let g :=
      if nonlands == 0 then
        if clearSource then
          g.logMsg "A land was discarded; the conniving creature does not receive a +1/+1 counter"
        else g
      else
        match g.findObject? sid with
        | some o =>
          if o.isOnBattlefield then
            g.addPlusOnePlusOneTo o nonlands (byPlayer := g.controllerOf o)
          else
            g.logMsg "The conniving creature has left the battlefield; no +1/+1 counter is put"
        | none =>
          g.logMsg "The conniving creature has left the battlefield; no +1/+1 counter is put"
    if clearSource then g.recordConnivedEvent sid fallbackCtrl else g

/-- Finish a pending connive after a single card is discarded. -/
def finishConniveDiscard (g : Game) (discarded : GameObject)
    (clearSource : Bool := true) : Game :=
  g.finishConniveDiscards #[discarded] clearSource

/-- Villain that would connive for Baron Strucker: an announced target, the
causing object's id stored in `triggerCauseId`, or the newest other Villain
that entered this turn. -/
def villainConniveTarget? (g : Game) (controller : PlayerId) (sourceId : ObjectId)
    (targets : Array Target) : Option ObjectId :=
  match targets[0]? with
  | some (Target.permanent id) => some id
  | _ =>
    match (g.resolvingAbility.bind g.findObject?).bind (·.triggerCauseId) with
    | some cid => some cid
    | none =>
      let cands :=
        (g.permanentsOf controller).filter (fun x =>
          x.id != sourceId && g.hasSubtype x .villain && g.loggedEntered x.id)
      match cands[0]? with
      | none => none
      | some c0 =>
        some (cands.foldl (fun acc x =>
          if x.timestamp > acc.timestamp then x else acc) c0).id

/-- Sacrifice a permanent to pay a pending `.payWard` sacrifice cost (CR 702.21). -/
def sacrificeForActivationWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (id : ObjectId) : Except String Game := do
  match g.pending with
  | .payWard q spellId cost chosen =>
    if p != q then
      throw s!"Only {g.playerName q} may sacrifice for ward"
    let some sac := g.findObject? id | throw "no such object"
    match cost.items.toList with
    | [.sacrifice (.count (.const n)) (.filter pred)] =>
      let need := if n > 0 then n.toNat else 1
      let env : EvalEnv := { controller := p }
      let legal := g.battlefield.filter fun o =>
        g.controlledBy o p && EvalExpr.evalObjectPred g env (.live o) pred
      if !sac.isOnBattlefield || !g.controlledBy sac p || chosen.contains id ||
          !legal.any (·.id == id) then
        throw s!"Can't sacrifice {g.name sac} to pay ward"
      if chosen.isEmpty && legal.size < need then
        throw s!"{g.playerName p} can't sacrifice {need} permanents"
      let chosen' := chosen.push id
      if chosen'.size < need then
        return g.change (.pending (.payWard q spellId cost chosen'))
      else if need == 1 then
        let g := (g.withFreshTaskScope fun g =>
          ((g.change (.pending .none)).sacrificeToGraveyard sac
            s!"{g.playerName p} sacrifices {g.name sac} (ward)"
            (cause := some (.costPayment .ward p (some spellId))), ())).1
        return g.afterWardResolvedWith drain
      else
        let preBf := g.battlefield
        let wardCause := EventCause.costPayment .ward p (some spellId)
        let g := (g.withFreshTaskScope fun g =>
          let g := g.change (.pending .none)
          let g := g.withBatch (some wardCause) fun g =>
            g.sacrificePermanentsLoop (chosen'.map ((p, ·)))
              (preBattlefield := some preBf)
              (cause := some wardCause)
          (g, ())).1
        return g.afterWardResolvedWith drain
    | _ =>
      throw "Not time to sacrifice a permanent"
  | _ => throw "Not time to sacrifice a permanent"

/-- `p` discards `id` from their hand (CR 701.9 / 614.6). With `atRandom`, a
leading `"discards a card at random"` line is logged too. Logs only once the card
arrives in its owner's graveyard (CR 614.6 / 701.9a). -/
def discardFromHand (g : Game) (p : PlayerId) (id : ObjectId) (chooser : Option PlayerId := none)
    (cause : Option EventCause := none) (atRandom : Bool := false) :
    Game :=
  match g.findObject? id with
  | none => g
  | some card =>
    if card.zone != .hand p || !isDiscardableCard card then g
    else
      let owner := card.owner
      let msg :=
        match chooser with
        | some c => s!"{g.playerName c} chooses {g.name card}. {g.playerName p} discards it"
        | none => s!"{g.playerName p} discards {g.name card}"
      let randomMsg := s!"{g.playerName p} discards a card at random"
      let (g, _) :=
        if atRandom then
          g.withBatchReturn cause fun g =>
            let effCause := g.resolveOptionalCause cause (fallbackCtrl := some p)
            let (g, res) := g.move id (.graveyard owner) none (verb := some .discard)
              (actor := some p) (cause := cause)
            (g.record (GameEvent.randomAction g.turnNumber p (cause := effCause)), res)
        else
          g.move id (.graveyard owner) none (verb := some .discard)
            (actor := some p) (cause := cause)
      if let .chooseReplacement .. := g.pending then
        let g :=
          if atRandom then
            g.chainWork (.finishPostStep (.logDiscardIfInGraveyard id owner randomMsg))
          else g
        g.chainWork (.finishPostStep (.logDiscardIfInGraveyard id owner msg))
      else if (g.followMovedToZone? id (· == .graveyard owner)).isSome then
        let g := if atRandom then g.logMsg randomMsg else g
        g.logMsg msg
      else g

/-- `p` discards `id`, chosen at random (CR 701.9). -/
def discardFromHandRandomly (g : Game) (p : PlayerId) (id : ObjectId) : Game :=
  g.discardFromHand p id (atRandom := true)

end Game
end Mtg.Engine
