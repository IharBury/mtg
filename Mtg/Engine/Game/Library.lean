import Mtg.Engine.Game.CombatAssignment

/-!
# Draws, shuffles, and library order (CR 121)

Drawing cards with draw replacements, recruit (MSH), shuffle requests
answered by outside randomness, and ordered placement of cards into a
zone (CR 401.4 / 404.3).
-/

namespace Mtg.Engine
namespace Game

/-- Draw one card with no replacement effects (CR 121). -/
def drawOneCard (g : Game) (p : PlayerId)
    (firstOfTheirDrawStep? : Option Bool := none)
    (cause : Option EventCause := none) : Game :=
  if !g.stillInGame p then g
  else
    let pl := g.player p
    if pl.library.isEmpty then
      let g := g.record (GameEvent.drawFromEmptyAttempted g.turnNumber p (cause := cause))
      g.logMsg s!"{pl.name} tries to draw from an empty library"
    else
      let top := pl.library.back!
      let cardName := g.name (g.object! top)
      let nth := GameEvent.draws g.events g.turnNumber p + 1
      let firstOfTheirDrawStep :=
        firstOfTheirDrawStep?.getD
          (g.step == .draw && g.isOnActiveTeam p &&
            !GameEvent.drewFirstOfDrawStep g.events g.turnNumber p)
      -- Opening hands are drawn before anyone keeps (CR 103.5). They are not
      -- “cards drawn this turn” once that counter is cleared for the first turn.
      let verb : Option ZoneVerb :=
        if pl.keptOpeningHand then some (.draw nth firstOfTheirDrawStep) else some .put
      let cause := cause.orElse (fun _ =>
        if !pl.keptOpeningHand then
          some (.gameRule (if pl.mulligansTaken > 0 then .mulligan else .openingHandDraw))
        else if firstOfTheirDrawStep then
          some (.turnBased .drawStepDraw)
        else none)
      let (g, _) := g.move top (.hand p) none (verb := verb) (actor := some p) (cause := cause)
      let pl := g.player p
      g.logMsg s!"{pl.name} draws {cardName}"

mutual
/-- Run the CR 616.1 replacement loop for a single card draw by `p`
(CR 121.2 / 614.5 / 614.6 / 616.1; ruling 193). Each selected draw replacement
replaces the single draw with `factor` sub-draws carrying `applied.push chosen.id`
and `cause := .replaced chosen.id origCause`. -/
partial def drawOneWithReplacements (g : Game) (p : PlayerId)
    (applied : Array ReplacementId := #[])
    (firstOfYourDrawStep? : Option Bool := none)
    (cause : Option EventCause := none) : Game :=
  if !g.stillInGame p || g.drewFromEmpty p then g
  else
    let pl := g.player p
    let firstOfYourDrawStep :=
      firstOfYourDrawStep?.getD
        (g.step == .draw && g.isOnActiveTeam p &&
          !GameEvent.drewFirstOfDrawStep g.events g.turnNumber p)
    let cause := cause.orElse (fun _ =>
      if !pl.keptOpeningHand then
        some (.gameRule (if pl.mulligansTaken > 0 then .mulligan else .openingHandDraw))
      else if firstOfYourDrawStep then
        some (.turnBased .drawStepDraw)
      else none)
    let topId := pl.library.back?.getD noSourceSentinelId
    let proposed :=
      GameEvent.drew g.turnNumber p topId (GameEvent.draws g.events g.turnNumber p + 1)
        firstOfYourDrawStep (cause := g.resolveOptionalCause cause (fallbackCtrl := some p))
    let specs : Array (ReplacementSpec × Option Nat × Bool) :=
      if !pl.keptOpeningHand || !proposed.watches .wouldDraw then #[]
      else Id.run do
        let mut acc : Array (ReplacementSpec × Option Nat × Bool) := #[]
        for o in g.battlefield do
          let oCtrl := (g.controllerOf o).getD o.owner
          let env : EvalEnv := { controller := oCtrl, sourceId := some o.id }
          for ab in g.staticAbilities o do
            match ab with
            | .replacement cond? spec =>
              if cond?.all (EvalExpr.evalCondition g env) then
                for sp in spec.flatten do
                  match sp with
                  | .extraDraw who factor exceptFirst =>
                    if EvalExpr.matchesPlayerFilter g env who p && (!exceptFirst || !firstOfYourDrawStep) then
                      acc := acc.push (
                        { id := { kind := .drawTwoExceptFirstDrawStep, object := some o.id }
                          source := some o.id
                          controller := some oCtrl
                          affectedPlayer := p
                          kind := .replaceDraw p factor exceptFirst }, some factor, false)
                  | .replaceDrawWithRevealUntil who optional =>
                    if EvalExpr.matchesPlayerFilter g env who p then
                      acc := acc.push (
                        { id := { kind := .replaceDrawWithRevealUntil, object := some o.id }
                          source := some o.id
                          controller := some oCtrl
                          affectedPlayer := p
                          kind := .replaceDrawWithRevealUntil p optional }, none, optional)
                  | _ => pure ()
            | _ => pure ()
        for (_, eff) in g.activeEffects do
          match eff with
          | .replacement spec d =>
            if g.durationActive d then
              match spec.kind with
              | .replaceDraw who factor exceptFirst =>
                if who == p && (!exceptFirst || !firstOfYourDrawStep) then
                  acc := acc.push ({ spec with affectedPlayer := p }, some factor, false)
              | .replaceDrawWithRevealUntil who optional =>
                if who == p then
                  acc := acc.push ({ spec with affectedPlayer := p }, none, optional)
              | _ => pure ()
          | _ => pure ()
        return acc
    let candidates := specs.map (fun (s, _, _) => (ReplacementOrPrevention.replacement s).toCandidate)
    match g.selectNextReplacementStep candidates applied with
    | .none =>
      g.drawOneCard p (firstOfTheirDrawStep? := some firstOfYourDrawStep) (cause := cause)
    | .needChoice chooser choices _ =>
      g.promptChooseReplacement chooser choices
        (.drawOne p applied firstOfYourDrawStep cause)
    | .chosen chosen _ =>
      let g := g.consumeReplacementOrder #[chosen.id]
      match specs.find? (fun (s, _, _) => s.id == chosen.id) with
      | none =>
        g.drawOneCard p (firstOfTheirDrawStep? := some firstOfYourDrawStep) (cause := cause)
      | some (_, some factor, _) =>
        let applied' := applied.push chosen.id
        let cause' := g.wrapReplacedCause chosen.id cause (some p)
        g.drawSubDraws p factor applied' cause'
      | some (_, none, optional) =>
        let applied' := applied.push chosen.id
        let cause' := g.wrapReplacedCause chosen.id cause (some p)
        if g.suppressInteractiveReplay || g.over then
          if optional then
            g.drawOneWithReplacements p (applied := applied')
              (firstOfYourDrawStep? := some firstOfYourDrawStep) (cause := cause)
          else g
        else
          g.beginResolutionChoice p
            (.replaceDrawRevealLandOrNonland optional applied' firstOfYourDrawStep cause cause')
            s!"{(g.player p).name} may choose land (mode 0) or nonland (mode 1) to replace the draw, or decline"

/-- Execute `remaining` replacement-expanded sub-draws for `p` carrying `applied`
and `cause`, chaining `.drawSubDraws` if any sub-draw pauses on
`Pending.chooseReplacement`. -/
partial def drawSubDraws (g : Game) (p : PlayerId) (remaining : Nat)
    (applied : Array ReplacementId) (cause : Option EventCause := none) : Game := Id.run do
  let mut g := g
  for i in [0:remaining] do
    if !g.stillInGame p || g.drewFromEmpty p then
      return g
    g := g.drawOneWithReplacements p (applied := applied) (cause := cause)
    if g.pending != .none then
      let rem := remaining - (i + 1)
      if rem > 0 then
        g := g.chainPendingReplacement (.drawSubDraws p rem applied cause)
      return g
  return g
end

def draw (g : Game) (p : PlayerId) (n : Nat := 1)
    (cause : Option EventCause := none) : Game :=
  if !g.stillInGame p then g
  else if g.sbaPaused then
    if n == 0 then g else g.chainPendingReplacement (.draw p n cause)
  else
  let (g0, cause?) : Game × Option EventCause :=
    match cause with
    | some c => (g, some c)
    | none =>
      let pl := g.player p
      let firstOfTheirDrawStep :=
        g.step == .draw && g.isOnActiveTeam p &&
          !GameEvent.drewFirstOfDrawStep g.events g.turnNumber p
      if n == 0 || g.drewFromEmpty p || pl.library.isEmpty || !pl.keptOpeningHand ||
          firstOfTheirDrawStep then
        (g, none)
      else
        match g.currentBatch with
        | some (_, some (.oneShotEffect (some bid) bsrc bctrl)) =>
          (g, some (.oneShotEffect (some bid) bsrc (bctrl.orElse (fun _ => some p))))
        | _ =>
          match g.currentResolvingContext? with
          | some (src, ctrl) =>
            let (g, c) := g.allocDelayedCause (ctrl.orElse (fun _ => some p)) src
            (g, some c)
          | none => (g, none)
  Id.run do
    let mut g := g0
    for i in [0:n] do
      if !g.stillInGame p || g.drewFromEmpty p then
        return g
      g := g.drawOneWithReplacements p (cause := cause?)
      if g.pending != .none then
        let rem := n - (i + 1)
        if rem > 0 then
          g := g.chainPendingReplacement (.draw p rem cause?)
        return g
    return g

/-- Finish the post-draw discard prompt of `beginRecruit`. -/
def finishBeginRecruit (g : Game) (p : PlayerId) : Game :=
  if !g.stillInGame p then g
  else if (g.discardableHandIds p).isEmpty then
    g.logMsg s!"{(g.player p).name} has no card to discard"
  else
    g.change (.pending (.recruitDiscard p)) |>.logMsg
      s!"{(g.player p).name} discards a card. If it is not a land, they create a Human Soldier token"

/-- Draw, then discard; if the discarded card is not a land, create a
1/1 white Human Soldier (the Recruit keyword action). -/
def beginRecruit (g : Game) (p : PlayerId) : Game :=
  let g := g.draw p 1
  if g.sbaPaused then
    g.chainPendingReplacement (.finishBeginRecruit p)
  else
    g.finishBeginRecruit p

/-- Complete the post-move log of `returnStackSpell` if the spell actually
entered its owner's hand (rather than redirecting to exile, e.g. under CR 702.34a). -/
def finishReturnStackSpell (g : Game) (spellId : ObjectId) (owner : PlayerId)
    (name : String) : Game :=
  if (g.followMovedToZone? spellId (· == .hand owner)).isSome then
    g.logMsg s!"{name} is returned to {(g.player owner).name}'s hand"
  else g

/-- Return a spell on the stack to its owner's hand. -/
def returnStackSpell (g : Game) (spellId : ObjectId) : Game :=
  if g.sbaPaused then
    let owner := (g.findObject? spellId).map (·.owner) |>.getD g.activePlayer
    let name := (g.findObject? spellId).map g.name |>.getD ""
    g.chainPendingReplacement (.returnStackSpell spellId owner name false)
  else
  match g.findObject? spellId with
  | none => g.logMsg "The spell is no longer on the stack"
  | some o =>
    if o.zone != .stack then
      g.logMsg s!"{g.name o} is no longer on the stack"
    else
      let name := g.name o
      let owner := o.owner
      let (g, _) := g.move spellId (.hand owner) none
      if g.sbaPaused then
        g.chainPendingReplacement (.returnStackSpell spellId owner name true)
      else
        g.finishReturnStackSpell spellId owner name

/-- True when a `--norandom` result is still required. -/
def pendingRandom? (g : Game) : Option RandomRequest :=
  match g.pending with
  | .resolveRandom req => some req
  | _ => none

/-- Shuffle `p`'s library (CR 103.3 / 701.24). Even a library of zero or one
card is shuffled for rules/event purposes (CR 701.24e); a library of two or more
cards becomes `Pending.resolveRandom`. -/
def shuffleLibrary (g : Game) (p : PlayerId) : Game :=
  if !g.stillInGame p then g
  else
    let pl := g.player p
    if pl.library.size ≤ 1 then
      let shuffleCause : EventCause :=
        match g.pregameRandom with
        | .openingShuffles _ => .gameRule .openingHandDraw
        | .mulliganDraw .. | .mulliganQueue .. => .gameRule .mulligan
        | _ => g.resolvingOrRuleCause p
      (g.record (GameEvent.shuffled g.turnNumber p pl.library (cause := some shuffleCause)))
        |>.logMsg s!"{pl.name} shuffles their library"
    else
      g.change (.pending (.resolveRandom (.shuffleLibrary p)))
        |>.logMsg s!"{pl.name} shuffles their library"

/-- Record `after` and shuffle. If `--norandom` pauses, `after` stays on the
game until the host supplies an order. -/
def requestShuffle (g : Game) (p : PlayerId) (after : AfterRandom := .none) : Game :=
  if !g.stillInGame p then g
  else
    let run (g : Game) : Game := (g.change (.afterRandom after)).shuffleLibrary p
    if after != .none then g.withContinuationFrame run
    else run g

/-- Pause-safe loop for `moveIdsInOrder`, tracking `placedCount` of cards that
actually entered `dest` across `Pending.chooseReplacement` pauses so
`LibraryPosition.fromTop` offsets stay accurate and arrival logs emit when at
least one card was placed (CR 401.4 / 616.1). -/
def moveIdsInOrderLoop (g : Game) (ids : Array ObjectId) (dest : Zone)
    (log : String := "") (cause : Option EventCause := none)
    (placedCount : Nat := 0)
    (prevMoved : Option (ObjectId × Zone) := none)
    (fromEventIdx? : Option Nat := none) : Game :=
  let isPaused (g : Game) : Bool :=
    match g.pending with
    | .chooseReplacement .. | .chooseLegend .. => true
    | _ => false
  let loopFromIdx := fromEventIdx?.getD g.events.size
  if isPaused g then
    g.chainPendingReplacement
      (.finishPostStep (.moveIdsInOrderLoop ids dest log cause placedCount prevMoved (some loopFromIdx)))
  else
  let preLoopStart := g
  let mkPreLoop : Unit → Game := fun _ =>
    match fromEventIdx? with
    | some idx => g.mkHistoricalGameAt idx
    | none => preLoopStart
  let placedCount :=
    match prevMoved with
    | some (prevId, z) =>
      if (g.followMovedToZone? prevId (· == z)).isSome then placedCount + 1
      else placedCount
    | none => placedCount
  if match dest with
    | .library p | .hand p | .graveyard p | .outside p => !g.stillInGame p
    | _ => false then
    let g := emitExpiredPlayFromExileLogsLazy mkPreLoop g loopFromIdx
    if !log.isEmpty && placedCount > 0 then g.logMsg log else g
  else
  match dest with
  | .library p =>
    Id.run do
      let mut g := g
      let mut placed := placedCount
      for i in [0:ids.size] do
        if !g.stillInGame p then
          g := emitExpiredPlayFromExileLogsLazy mkPreLoop g loopFromIdx
          if !log.isEmpty && placed > 0 then
            g := g.logMsg log
          return g
        let id := ids[i]!
        let libSize := ((g.player p).library.filter (· != id)).size
        let pos : LibraryPosition :=
          if placed == 0 then .bottom
          else .fromTop (libSize - Nat.min placed libSize)
        let (g', _) := g.move id dest none (libraryPosition := some pos) (cause := cause)
          (deferPlayFromExileLogs := true)
        g := g'
        if isPaused g then
          let rem := ids.extract (i + 1) ids.size
          g := g.chainPendingReplacement
            (.finishPostStep (.moveIdsInOrderLoop rem dest log cause placed (some (id, .library p)) (some loopFromIdx)))
          return g
        if (g.followMovedToZone? id (· == .library p)).isSome then
          placed := placed + 1
      g := emitExpiredPlayFromExileLogsLazy mkPreLoop g loopFromIdx
      if !log.isEmpty && (placed > 0 || (ids.isEmpty && prevMoved.isNone)) then
        g := g.logMsg log
      return g
  | _ =>
    Id.run do
      let mut g := g
      let mut placed := placedCount
      for i in [0:ids.size] do
        if match dest with
          | .hand p | .graveyard p | .outside p => !g.stillInGame p
          | _ => false then
          g := emitExpiredPlayFromExileLogsLazy mkPreLoop g loopFromIdx
          if !log.isEmpty && placed > 0 then
            g := g.logMsg log
          return g
        let id := ids[i]!
        let (g', _) := g.move id dest none (cause := cause) (deferPlayFromExileLogs := true)
        g := g'
        if isPaused g then
          let rem := ids.extract (i + 1) ids.size
          g := g.chainPendingReplacement
            (.finishPostStep (.moveIdsInOrderLoop rem dest log cause placed (some (id, dest)) (some loopFromIdx)))
          return g
        if (g.followMovedToZone? id (· == dest)).isSome then
          placed := placed + 1
      g := emitExpiredPlayFromExileLogsLazy mkPreLoop g loopFromIdx
      if !log.isEmpty && (placed > 0 || (ids.isEmpty && prevMoved.isNone)) then
        g := g.logMsg log
      return g

/-- Move `ids` into `dest` in this order. For a library, first listed becomes
the new bottom of that group. -/
def moveIdsInOrder (g : Game) (ids : Array ObjectId) (dest : Zone)
    (cause : Option EventCause := none) (log : String := "") : Game :=
  let (g, defaultCause) : Game × Option EventCause :=
    match cause with
    | some c => (g, some c)
    | none =>
      if ids.isEmpty then (g, none)
      else
        match g.currentResolvingContext? with
        | some (src, ctrl) =>
          let (g, c) := g.allocDelayedCause ctrl src
          (g, some c)
        | none => (g, none)
  g.withBatch defaultCause fun g =>
    g.moveIdsInOrderLoop ids dest log defaultCause

/-- Put `ids` on top of `p`'s library, last listed on top. Cards that are no
longer in that library are skipped (CR 401.4). -/
def putIdsOnTop (g : Game) (p : PlayerId) (ids : Array ObjectId) : Game :=
  if !ids.any (fun id => (g.findObject? id).any (·.zone == .library p)) then g
  else
    g.withBatch (g.resolvingBatchCause p) fun g =>
      Id.run do
        let mut g := g
        for id in ids do
          match g.findObject? id with
          | some o =>
            if o.zone == .library p then
              let name := g.name o
              let snap := g.snapshot o
              let moveCause := g.resolvingOrRuleCause p
              g := g.record (GameEvent.moved g.turnNumber snap (.library p) (.library p)
                (after := some snap) (verb := some .put) (actor := some p)
                (libraryPosition := some .top) (cause := moveCause))
              g := g.logMsg s!"{(g.player p).name} puts {name} on top of their library"
            else pure ()
          | none => pure ()
        return g

/-- Put `ids` into `dest` in a random order. With two or more cards and no
other pending choice, becomes `Pending.resolveRandom`. -/
def requestOrderInto (g : Game) (ids : Array ObjectId) (dest : Zone)
    (log : String) (cause : Option EventCause := none) : Game :=
  if match dest with
    | .library p | .hand p | .graveyard p | .outside p => !g.stillInGame p
    | _ => false then g
  else
  let (g, cause) : Game × Option EventCause :=
    match cause with
    | some c => (g, some c)
    | none =>
      if ids.isEmpty then (g, none)
      else
        match g.currentResolvingContext? with
        | some (src, ctrl) =>
          let (g, c) := g.allocDelayedCause ctrl src
          (g, some c)
        | none => (g, none)
  if let .chooseReplacement .. := g.pending then
    g.chainPendingReplacement (.requestOrderInto ids dest log cause)
  else if ids.size ≤ 1 || g.pending != .none then
    g.moveIdsInOrder ids dest (cause := cause) (log := log)
  else
    (g.change (.pending (.resolveRandom (.orderInto ids dest cause)))).logMsg log

/-- Put `ids` on the bottom of `p`'s library in a random order. The rest of
the library stays above them, in its current order. -/
def putRestOnBottomRandom (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (cause : Option EventCause := none) : Game :=
  if ids.isEmpty then g
  else
    g.requestOrderInto ids (.library p)
      s!"{(g.player p).name} puts the rest on the bottom of their library in a random order"
      (cause := cause)

/-- Execute a reveal-until land/nonland draw replacement (Pavel Chekov, First Posting):
reveal cards from the top of `p`'s library until a card with `isLand == wantLand` is
revealed, put that card into `p`'s hand (not a draw), and put all other revealed cards
on the bottom of `p`'s library in a random order. -/
def applyReplaceDrawRevealUntil (g : Game) (p : PlayerId) (wantLand : Bool)
    (cause : Option EventCause := none) : Game :=
  if !g.stillInGame p then g
  else
    let kindLabel := if wantLand then "land" else "nonland"
    let lib := (g.player p).library
    let (revealed, hit?) := Id.run do
      let mut rev : Array ObjectId := #[]
      let mut hit : Option ObjectId := none
      let mut i := lib.size
      while i > 0 && hit.isNone do
        i := i - 1
        let cid := lib[i]!
        rev := rev.push cid
        if let some o := g.findObject? cid then
          if g.isLand o == wantLand then
            hit := some cid
      return (rev, hit)
    let g := g.logMsg s!"{(g.player p).name} chooses {kindLabel}"
    let g :=
      if revealed.isEmpty then g
      else
        let names := revealed.filterMap (fun id => (g.findObject? id).map g.name)
        let effCause := g.resolveOptionalCause cause (fallbackCtrl := some p)
        (g.record (GameEvent.revealed g.turnNumber p revealed (cause := some effCause)))
          |>.logMsg s!"{(g.player p).name} reveals {String.intercalate ", " names.toList}"
    match hit? with
    | some hitId =>
      let hitName := ((g.findObject? hitId).map g.name).getD "a card"
      let (g, _) := g.move hitId (.hand p) none (verb := some .put) (actor := some p) (cause := cause)
      let g := g.logMsg s!"{(g.player p).name} puts {hitName} into their hand"
      let rest := revealed.filter (· != hitId)
      g.putRestOnBottomRandom p rest (cause := cause)
    | none =>
      g.putRestOnBottomRandom p revealed (cause := cause)

end Game
end Mtg.Engine
