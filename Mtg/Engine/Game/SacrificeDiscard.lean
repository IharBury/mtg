import Mtg.Engine.Game.Choices

/-!
# Sacrifice and discard prompts (CR 701.21 / 701.9)

Multi-player sacrifice and discard flows resolved in APNAP order,
connive (CR 701.50), and sacrifices paid for activations.
-/

namespace Mtg.Engine
namespace Game

/-- Ask the next player who can sacrifice a creature, or finish if none remain. -/
def beginSacrificeCreatures (g : Game) (players : Array PlayerId)
    (chosen : Array ObjectId := #[]) : Game :=
  let players := players.filter g.stillInGame
  match g.nextActorWithCreatures players with
  | none =>
    let skipped := players.filter (fun p => (g.creaturesControlledBy p).isEmpty)
    let g := g.logForPlayers skipped (fun p =>
      s!"{(g.player p).name} has no creature to sacrifice")
    g.finishChosenSacrifices chosen
  | some (p, rest) =>
    let cands := (g.creaturesControlledBy p).map (·.id)
    let preChosen := if chosen.isEmpty then #[] else #[(p, chosen)]
    let g := g.chainTask (.interp {
      ctx := { controller := p }
      queue := #[]
      stack := #[.collectPlayersChoice (.sacrificeCreatures (.hasType .creature)) (some p) rest preChosen] })
    g.beginResolutionChoice p
      (.chooseObjects {
        candidates := cands
        prompt := "sacrifice a creature"
        policy := .range 1 1 false
        defaultPick := .first 1
        action := .resumeInterp
        acceptSacrificeAlias := true
        liveZone? := some .battlefield })
      s!"{(g.player p).name} must sacrifice a creature"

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
        s!"{(g.player p).name} has no card to discard")
      let g :=
        if g.conniveSource.isSome then
          (g.change (.conniveSource none)).logMsg
            "No card is discarded; the conniving creature does not receive a +1/+1 counter"
        else g
      let g := g.changes #[
        .pending .none, .thirstDiscardsLeft 0,
        .pendingDiscardsLeft 0, .discardCountPerPlayer 0]
      g.closeCurrentDiscardBatch
    | some (p, rest) =>
      let prefixIdx := players.findIdx? (· == p) |>.getD 0
      let skipped := (players.extract 0 prefixIdx).filter (fun q =>
        g.stillInGame q && (g.discardableHandIds q).isEmpty)
      let g := g.logForPlayers skipped (fun q =>
        s!"{(g.player q).name} has no card to discard")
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
      let policy : ObjectChoicePolicy :=
        if g.thirstDiscardsLeft > 0 then
          .discardOrType g.thirstDiscardsLeft g.thirstDiscardType
        else
          let want := if g.pendingDiscardsLeft > 0 then g.pendingDiscardsLeft else 1
          let nReq := Nat.min want hand.size
          .range nReq nReq false
      g.beginResolutionChoice p
        (.chooseObjects {
          candidates := hand
          prompt := "discard a card"
          policy
          defaultPick := .last 1
          action := .discardChain rest
          acceptDiscardAlias := true })
        s!"{(g.player p).name} must discard a card"

/-- Draw `cards`, then start `discardRounds` discard choices for `p`. -/
def drawThenBeginDiscard (g : Game) (p : PlayerId) (cards : Nat := 1)
    (discardRounds : Nat := 1) : Game :=
  let g := g.draw p cards
  if let .chooseReplacement .. := g.pending then
    g.chainWork (.finishDrawThenBeginDiscard p discardRounds)
  else
    g.beginDiscardCards #[p] discardRounds

/-- Execute the remaining `extraDraws`, connive draw, and discard prompt of
`applyConnive`. -/
def finishConniveDraws (g : Game) (controller : PlayerId)
    (extraDraws : Array (Nat × ReplacementId))
    (conniveDrawCause : Option EventCause)
    (stage : ConniveDrawStage := .draws) : Game := Id.run do
  if let .chooseReplacement .. := g.pending then
    return g.chainWork
      (.finishConniveDraws controller extraDraws conniveDrawCause stage)
  if !g.stillInGame controller then
    return g
  let mut g := g
  if stage == .draws then
    for i in [0:extraDraws.size] do
      let (n, rid) := extraDraws[i]!
      let c := g.wrapReplacedCause rid none (some controller)
      g := g.draw controller n (cause := c)
      if let .chooseReplacement .. := g.pending then
        let rem := extraDraws.extract (i + 1) extraDraws.size
        return g.chainWork
          (.finishConniveDraws controller rem conniveDrawCause .draws)
    g := g.draw controller 1 (cause := conniveDrawCause)
    if let .chooseReplacement .. := g.pending then
      return g.chainWork
        (.finishConniveDraws controller #[] conniveDrawCause .discardOnly)
  if (g.discardableHandIds controller).isEmpty then
    g := g.change (.conniveSource none)
    return g.logMsg "No card is discarded; the conniving creature does not receive a +1/+1 counter"
  else
    return g.beginDiscardCards #[controller]

/-- Draw, then discard. If a nonland is discarded and the source is still on
the battlefield, put a +1/+1 counter on it. The creature still connives if it
has left (MSH / CR 701.50). -/
def applyConnive (g : Game) (controller : PlayerId) (sourceId : Option ObjectId) : Game :=
  if let .chooseReplacement .. := g.pending then
    g.chainWork (.connive controller sourceId)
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
      g.promptChooseReplacement chooser choices (.connive controller sourceId)
    | none =>
      let g := g.consumeReplacementOrder res.applied
      let g := g.change (.conniveSource sourceId)
      let g := g.logMsg s!"{(g.player controller).name}'s creature connives"
      let conniveDrawCause :=
        res.state.foldl (fun acc (_, rid) =>
          g.wrapReplacedCause rid acc (some controller)) none
      g.finishConniveDraws controller res.state conniveDrawCause .draws
  g.withContinuationFrame run

/-- Finish a pending connive after a card is discarded. -/
def finishConniveDiscard (g : Game) (discarded : GameObject) : Game :=
  match g.conniveSource with
  | none => g
  | some sid =>
    let g := g.change (.conniveSource none)
    if g.isLand discarded then
      g.logMsg "A land was discarded; the conniving creature does not receive a +1/+1 counter"
    else
      match g.findObject? sid with
      | some o =>
        if o.isOnBattlefield then
          g.addPlusOnePlusOneTo o 1 (byPlayer := g.controllerOf o)
        else
          g.logMsg "The conniving creature has left the battlefield; no +1/+1 counter is put"
      | none =>
        g.logMsg "The conniving creature has left the battlefield; no +1/+1 counter is put"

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
      if cands.isEmpty then none
      else
        some (cands.foldl (fun acc x =>
          if x.timestamp > acc.timestamp then x else acc) cands[0]!).id

/-- Ask whether to have the entering Villain connive (MSH 422). -/
def beginMayHaveVillainConnive (g : Game) (controller : PlayerId)
    (sourceId villainId : ObjectId) : Game :=
  if !g.stillInGame controller then g
  else
    let who :=
      match g.findObject? villainId with
      | some o => g.name o
      | none => "the Villain"
    let g := g.chainTask (.interp {
      ctx := { controller, sourceId := some sourceId, triggerSubjectId := some villainId }
      queue := #[]
      stack := #[.onBoolChoice (.player (.connive .triggerSubject)) .noop] })
    g.beginResolutionChoice controller
      (.chooseBool s!"may have {who} connive"
        (defaultAns := .acceptForAgent)
        (kind := .interp)
        (sourceId := some sourceId)
        (guard := {
          optionalOnceSource? := some sourceId
          declineLog? := some s!"{(g.player controller).name} declines to have the Villain connive" }))
      s!"{(g.player controller).name} may have {who} connive (do this only once each turn)"

/-- Sacrifice a permanent to pay a pending `.payWard` sacrifice cost (CR 702.21). -/
def sacrificeForActivation (g : Game) (p : PlayerId) (id : ObjectId) : Except String Game := do
  match g.pending with
  | .payWard q spellId cost chosen =>
    if p != q then
      throw s!"Only {(g.player q).name} may sacrifice for ward"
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
        throw s!"{(g.player p).name} can't sacrifice {need} permanents"
      let chosen' := chosen.push id
      if chosen'.size < need then
        return g.change (.pending (.payWard q spellId cost chosen'))
      else if need == 1 then
        let g := (g.withFreshTaskScope fun g =>
          ((g.change (.pending .none)).sacrificeToGraveyard sac
            s!"{(g.player p).name} sacrifices {g.name sac} (ward)"
            (cause := some (.costPayment .ward p (some spellId))), ())).1
        return g.afterWardResolved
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
        return g.afterWardResolved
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
        | some c => s!"{(g.player c).name} chooses {g.name card}. {(g.player p).name} discards it"
        | none => s!"{(g.player p).name} discards {g.name card}"
      let randomMsg := s!"{(g.player p).name} discards a card at random"
      let (g, _) := g.move id (.graveyard owner) none (verb := some .discard)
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

/-- Ask the next player in `players` to sacrifice a creature, or sacrifice the
chosen creatures simultaneously in one batch and finish. -/
def continueSacrificeEach (g : Game) (controller : PlayerId) (players : Array PlayerId)
    (chosen : Array ObjectId) : Game :=
  let living := players.filter g.stillInGame
  match (living.filter (fun p => !(g.creaturesControlledBy p).isEmpty)).toList with
  | p :: rest =>
    let cands := (g.creaturesControlledBy p).map (·.id)
    let preChosen := if chosen.isEmpty then #[] else #[(controller, chosen)]
    let g := g.chainTask (.interp {
      ctx := { controller }
      queue := #[]
      stack := #[.collectPlayersChoice
        (.sacrificeCreatures (.hasType .creature) (allowEmptyMsg := false) (createBeastFor? := some controller))
        (some p) rest.toArray preChosen] })
    g.beginResolutionChoice p
      (.chooseObjects {
        candidates := cands
        prompt := "sacrifice a creature"
        policy := .range 1 1 false
        defaultPick := .first 1
        action := .resumeInterp
        acceptSacrificeAlias := true
        liveZone? := some .battlefield })
      s!"{(g.player p).name} sacrifices a creature"
  | [] =>
    let youSacrificed := chosen.any (fun id =>
      (g.findObject? id).any (fun o => o.isOnBattlefield && g.controlledBy o controller))
    let pairs := chosen.filterMap (fun id =>
      match g.findObject? id with
      | some o =>
        if o.isOnBattlefield then some ((g.controllerOf o).getD o.owner, id)
        else none
      | none => none)
    let preBf := g.battlefield
    g.withBatch none fun g =>
      g.sacrificePermanentsLoop pairs (preBattlefield := some preBf)
        (createBeastFor := if youSacrificed then some controller else none)

end Game
end Mtg.Engine
