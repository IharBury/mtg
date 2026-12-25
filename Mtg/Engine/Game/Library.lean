import Mtg.Engine.Game.Movement
import Mtg.Engine.Game.Timing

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
    match g.findPlayer? p with
    | none => g
    | some pl =>
      if pl.keptOpeningHand && g.playerCantDrawCards p then
        g.logMsg s!"{pl.name} can't draw cards"
      else
      let drawsFromBottom : Bool := pl.keptOpeningHand && g.playerDrawsFromBottom p
      let cardOpt? : Option ObjectId :=
        if drawsFromBottom then pl.library[0]? else pl.library.back?
      match cardOpt? with
      | none =>
        let g := g.record (GameEvent.drawFromEmptyAttempted g.turnNumber p (cause := cause))
        g.logMsg s!"{pl.name} tries to draw from an empty library"
      | some top =>
        let cardName := ((g.findObject? top).map g.name).getD ""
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
        let plName := g.playerName p
        let kept := ((g.findPlayer? p).map (·.keptOpeningHand)).getD pl.keptOpeningHand
        let g := g.logMsg s!"{plName} draws {cardName}"
        -- CR 702.94a Miracle: if this is the first card p drew this turn and it has miracle,
        -- p may reveal it as they draw it to put the miracle trigger on the stack.
        if kept && nth == 1 && !g.suppressInteractiveReplay && !g.over && g.pending == .none then
          match g.followMovedToZone? top (· == .hand p) with
          | some drawn =>
            match g.miracleCostOf? p drawn with
            | some miracleCs =>
              g.beginResolutionChoice p (.chooseOption (.miracleReveal drawn.id miracleCs))
                s!"{plName} may reveal {g.name drawn} for its miracle cost ({miracleCs.mana.toNotation}) (CR 702.94a)"
            | none => g
          | none => g
        else g

/-- Whether a card draw is currently paused awaiting a replacement/legend prompt
(`sbaPaused`), a reveal-until draw replacement choice
(`ModeChoiceTarget.replaceDraw`, e.g. *Abundance*), or a Miracle reveal choice
(`OptionChoiceKind.miracleReveal`, CR 702.94a). Unlike `g.pending != .none`,
this avoids false pauses when direct `g.draw` calls run while an unrelated
`.priority` or proposal prompt is open. -/
def drawPaused (g : Game) : Bool :=
  g.sbaPaused ||
    g.tasks.any (fun | .work (.runDrawReplacement ..) => true | _ => false) ||
    match g.pending with
    | .resolutionChoice _ (.chooseOption (.mode (.replaceDraw ..) _ _))
    | .resolutionChoice _ (.chooseOption (.miracleReveal ..)) => true
    | _ => false

private def cantWinGameLocal (g : Game) (p : PlayerId) : Bool :=
  let checkPlayer (targetP : PlayerId) : Bool :=
    let check (o : GameObject) : Bool :=
      let srcCtrl := (g.controllerOf o).getD o.owner
      g.stillInGame srcCtrl &&
        let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
        (g.staticAbilities o).any fun ab =>
          ab.anyRule fun cond? r =>
            match r with
            | .player (.cantWinGame who) =>
              cond?.all (EvalExpr.evalCondition g env) &&
                EvalExpr.matchesPlayerFilter g env who targetP
            | _ => false
    g.playerCantWinByRule targetP || g.battlefield.any check || (g.zoneObjects .command).any check
  checkPlayer p || g.livingPlayers.any (fun pl => g.areTeammates p pl.id && checkPlayer pl.id)

/-- Collect CR 121.2 / 614.1a / 616.1 multi-card draw replacement specs (`Alms Collector`)
applicable when `p` would draw `n ≥ 2` cards. -/
private def collectMultiDrawSpecs (g : Game) (p : PlayerId) (n : Nat)
    (applied : Array ReplacementId) : Array ReplacementSpec :=
  if n < 2 || g.playerCantDrawCards p then #[]
  else
    match g.findPlayer? p with
    | none => #[]
    | some pl =>
      if !pl.keptOpeningHand then #[]
      else Id.run do
        let mut acc : Array ReplacementSpec := #[]
        for o in g.battlefield do
          let oCtrl := (g.controllerOf o).getD o.owner
          let env : EvalEnv := { controller := oCtrl, sourceId := some o.id }
          for ab in g.staticAbilities o do
            match ab with
            | .replacement cond? spec =>
              if cond?.all (EvalExpr.evalCondition g env) then
                for sp in spec.flatten do
                  match sp with
                  | .replaceMultiDraw who minCards =>
                    if n ≥ minCards && EvalExpr.matchesPlayerFilter g env who p && g.stillInGame oCtrl then
                      let rid : ReplacementId := { kind := .replaceMultiDraw, object := some o.id, player := some oCtrl }
                      if !applied.contains rid && !acc.any (·.id == rid) then
                        acc := acc.push {
                          id := rid
                          source := some o.id
                          controller := some oCtrl
                          affectedPlayer := p
                          kind := .replaceMultiDraw p oCtrl minCards
                        }
                  | _ => pure ()
            | _ => pure ()
        return acc

mutual
/-- Run the CR 616.1 replacement loop for a single card draw by `p`
(CR 121.2 / 614.5 / 614.6 / 616.1 / 702.52; ruling 193). Each selected draw replacement
replaces the single draw with `factor` sub-draws carrying `applied.push chosen.id`
and `cause := .replaced chosen.id origCause`. -/
partial def drawOneWithReplacements (g : Game) (p : PlayerId)
    (applied : Array ReplacementId := #[])
    (firstOfYourDrawStep? : Option Bool := none)
    (cause : Option EventCause := none) : Game :=
  if !g.stillInGame p || g.drewFromEmpty p then g
  else
  match g.findPlayer? p with
  | none => g
  | some pl =>
    if pl.keptOpeningHand && g.playerCantDrawCards p then
      g.logMsg s!"{pl.name} can't draw cards"
    else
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
    let specs : Array ReplacementSpec :=
      if !pl.keptOpeningHand || !proposed.watches .wouldDraw then #[]
      else Id.run do
        let mut acc : Array ReplacementSpec := #[]
        for o in g.battlefield do
          let oCtrl := (g.controllerOf o).getD o.owner
          let env : EvalEnv := { controller := oCtrl, sourceId := some o.id }
          for ab in g.staticAbilities o do
            match ab with
            | .replacement cond? spec =>
              if cond?.all (EvalExpr.evalCondition g env) then
                for sp in spec.flatten do
                  match sp with
                  | .extraDraw who factor exceptFirst onceEachTurn batchAdd =>
                    if batchAdd > 0 then
                      let rid : ReplacementId := { kind := .batchExtraDraw, object := some o.id }
                      if EvalExpr.matchesPlayerFilter g env who p && (!exceptFirst || !firstOfYourDrawStep) then
                        acc := acc.push {
                          id := rid
                          source := some o.id
                          controller := some oCtrl
                          affectedPlayer := p
                          kind := .batchExtraDraw p batchAdd }
                    else
                    let rid : ReplacementId := { kind := .drawTwoExceptFirstDrawStep, object := some o.id }
                    let alreadyUsedThisTurn : Bool :=
                      if !onceEachTurn then false
                      else
                        let (lo, hi) := g.turnEventRange g.turnNumber
                        let hi' := min hi g.events.size
                        let rec causeHasRid (r : ReplacementId) : EventCause → Bool
                          | .replaced id inner => id == r || causeHasRid r inner
                          | _ => false
                        Id.run do
                          for h : i in [lo:hi'] do
                            let ev := g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi g.events.size))
                            if ev.cause?.any (causeHasRid rid) then
                              return true
                            match ev.change with
                            | .rules (.zone (.moved _ _ _ (.hand q) (.draw _ isFirstDs) _ _ _)) =>
                              if q == p && (!exceptFirst || !isFirstDs) then
                                return true
                            | _ => pure ()
                          return false
                    if EvalExpr.matchesPlayerFilter g env who p && (!exceptFirst || !firstOfYourDrawStep) &&
                        !alreadyUsedThisTurn then
                      acc := acc.push {
                        id := rid
                        source := some o.id
                        controller := some oCtrl
                        affectedPlayer := p
                        kind := .replaceDraw p factor exceptFirst }
                  | .redirectDraw fromWho toWho exceptFirst =>
                    if EvalExpr.matchesPlayerFilter g env fromWho p && (!exceptFirst || !firstOfYourDrawStep) then
                      let newDrawer :=
                        (g.players.find? fun pl' =>
                          g.stillInGame pl'.id && EvalExpr.matchesPlayerFilter g env toWho pl'.id).map (·.id)
                          |>.getD oCtrl
                      if newDrawer != p && g.stillInGame newDrawer then
                        acc := acc.push {
                          id := { kind := .redirectDraw, object := some o.id }
                          source := some o.id
                          controller := some oCtrl
                          affectedPlayer := p
                          kind := .redirectDraw p newDrawer exceptFirst }
                  | .replaceDrawWithRevealUntil who optional =>
                    if EvalExpr.matchesPlayerFilter g env who p then
                      acc := acc.push {
                        id := { kind := .replaceDrawWithRevealUntil, object := some o.id }
                        source := some o.id
                        controller := some oCtrl
                        affectedPlayer := p
                        kind := .replaceDrawWithRevealUntil p optional }
                  | .replaceDraw who exceptFirst repl =>
                    if EvalExpr.matchesPlayerFilter g env who p && (!exceptFirst || !firstOfYourDrawStep) then
                      acc := acc.push {
                        id := { kind := .replaceDrawInstr, object := some o.id }
                        source := some o.id
                        controller := some oCtrl
                        affectedPlayer := p
                        kind := .replaceDrawInstr p o.id oCtrl repl }
                  | .winOnEmptyLibraryDraw who =>
                    if pl.library.isEmpty && EvalExpr.matchesPlayerFilter g env who p then
                      acc := acc.push {
                        id := { kind := .winOnEmptyLibraryDraw, object := some o.id }
                        source := some o.id
                        controller := some oCtrl
                        affectedPlayer := p
                        kind := .winOnEmptyLibraryDraw p }
                  | .skipEmptyLibraryDraw who =>
                    if pl.library.isEmpty && EvalExpr.matchesPlayerFilter g env who p then
                      acc := acc.push {
                        id := { kind := .skipEmptyLibraryDraw, object := some o.id }
                        source := some o.id
                        controller := some oCtrl
                        affectedPlayer := p
                        kind := .skipEmptyLibraryDraw p }
                  | _ => pure ()
            | _ => pure ()
        for (_, eff) in g.activeEffects do
          match eff with
          | .replacement spec d =>
            if g.durationActive d then
              match spec.kind with
              | .replaceDraw who _ exceptFirst =>
                if who == p && (!exceptFirst || !firstOfYourDrawStep) then
                  acc := acc.push { spec with affectedPlayer := p }
              | .redirectDraw fromWho toWho exceptFirst =>
                if fromWho == p && (!exceptFirst || !firstOfYourDrawStep) && toWho != p && g.stillInGame toWho then
                  acc := acc.push { spec with affectedPlayer := p }
              | .replaceDrawWithRevealUntil who _ =>
                if who == p then
                  acc := acc.push { spec with affectedPlayer := p }
              | .replaceDrawInstr who _ _ _ =>
                if who == p then
                  acc := acc.push { spec with affectedPlayer := p }
              | .winOnEmptyLibraryDraw who =>
                if pl.library.isEmpty && who == p then
                  acc := acc.push { spec with affectedPlayer := p }
              | .skipEmptyLibraryDraw who =>
                if pl.library.isEmpty && who == p then
                  acc := acc.push { spec with affectedPlayer := p }
              | _ => pure ()
          | _ => pure ()
        -- CR 702.52a Dredge: optional draw replacement from cards in p's graveyard
        -- when library has at least N cards.
        let dredgeDeclined := applied.any (fun r =>
          match r.kind with
          | .dredgeDraw .. | .declineDredgeDraw => true
          | _ => false)
        if !g.suppressInteractiveReplay && !g.over && !dredgeDeclined then
          let mut dredgeSpecs : Array ReplacementSpec := #[]
          for cid in pl.graveyard do
            if let some o := g.findObject? cid then
              for kw in g.currentKeywords o do
                match kw with
                | .counted .dredge n =>
                  if pl.library.size ≥ n then
                    dredgeSpecs := dredgeSpecs.push {
                      id := { kind := .dredgeDraw cid n, object := some cid }
                      source := some cid
                      controller := some p
                      affectedPlayer := p
                      kind := .dredgeDraw p cid n }
                | _ => pure ()
          if !dredgeSpecs.isEmpty then
            acc := acc ++ dredgeSpecs
            acc := acc.push {
              id := { kind := .declineDredgeDraw, object := none }
              source := none
              controller := some p
              affectedPlayer := p
              kind := .declineDredgeDraw p }
        return acc
    let pairs := specs.map fun s =>
      ((ReplacementOrPrevention.replacement s).toCandidate, s)
    let res :=
      g.runReplacementLoopPure (none : Option ReplacementSpec)
        (fun _ => pairs)
        (fun _ _ spec => some spec)
        (applied := applied) (maxSteps := 1)
    match res.choice?, res.state with
    | some (chooser, choices), _ =>
      g.promptChooseReplacement chooser choices
        (.drawOne p applied firstOfYourDrawStep cause)
    | none, none =>
      g.drawOneCard p (firstOfTheirDrawStep? := some firstOfYourDrawStep) (cause := cause)
    | none, some chosenSpec =>
      let chosenId := chosenSpec.id
      let g := g.consumeReplacementOrder #[chosenId]
      let applied' := applied.push chosenId
      let cause' := g.wrapReplacedCause chosenId cause (some p)
      match chosenSpec.kind with
      | .replaceDraw _ factor _ =>
        g.drawSubDraws p factor applied' cause'
      | .batchExtraDraw _ add =>
        g.drawSubDraws p (1 + add) applied' cause'
      | .redirectDraw _ newDrawer _ =>
        g.drawOneWithReplacements newDrawer (applied := applied') (firstOfYourDrawStep? := none) (cause := cause')
      | .replaceDrawWithRevealUntil _ optional =>
        if g.suppressInteractiveReplay || g.over then
          if optional then
            g.drawOneWithReplacements p (applied := applied')
              (firstOfYourDrawStep? := some firstOfYourDrawStep) (cause := cause)
          else g
        else
          g.beginResolutionChoice p
            (.chooseOption (.mode (.replaceDraw optional applied' firstOfYourDrawStep cause cause') #[0, 1]
              "choose land (0) or nonland (1) for draw replacement"))
            s!"{g.playerName p} may choose land (mode 0) or nonland (mode 1) to replace the draw, or decline"
      | .replaceDrawInstr _ srcId ctrl repl =>
        g.chainWork (.runDrawReplacement srcId ctrl p repl applied' cause')
      | .winOnEmptyLibraryDraw _ =>
        if cantWinGameLocal g p then
          g.logMsg s!"{g.playerName p} can't win the game; empty-library draw replacement has no effect"
        else
          let mates := g.livingPlayers.filter (fun pl => pl.id != p && g.areTeammates p pl.id)
          let winners := (#[p] ++ mates.map (·.id)).filter (fun q => decide (q.idx < g.players.size))
          let msg := g.formatWinMessage winners (fun q hq => by
            simp only [winners, Array.mem_filter, decide_eq_true_eq] at hq
            exact hq.2)
          let g := g.revealFaceDownAtGameEnd
          (g.record (GameEvent.gameEnded g.turnNumber (.won p) (cause := cause'))).logMsg msg
      | .skipEmptyLibraryDraw _ =>
        g.logMsg s!"{g.playerName p} skips drawing a card from an empty library"
      | .dredgeDraw _ cardId n =>
        let lib := ((g.findPlayer? p).map (·.library)).getD #[]
        let stillInGy := (g.findObject? cardId).any (·.zone == .graveyard p)
        if stillInGy && lib.size ≥ n then
          let cardName := ((g.findObject? cardId).map g.name).getD ""
          let m := min n lib.size
          let topIds := (Array.finRange m).map fun k =>
            lib[lib.size - 1 - k.val]'(by
              have hk : k.val < lib.size := Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right n lib.size)
              omega)
          g.withBatch cause' fun g => Id.run do
            let mut g := g
            for mid in topIds do
              let owner := ((g.findObject? mid).map (·.owner)).getD p
              let (g', _) := g.move mid (.graveyard owner) none
                (verb := some .mill) (actor := some p) (cause := cause')
              g := g'
            let (g', _) := g.move cardId (.hand p) none
              (verb := some .returnToHand) (actor := some p) (cause := cause')
            return g'.logMsg s!"{g'.playerName p} dredges {cardName} (mills {n} and returns it to hand)"
        else
          g.drawOneCard p (firstOfTheirDrawStep? := some firstOfYourDrawStep) (cause := cause)
      | .declineDredgeDraw _ =>
        g.drawOneWithReplacements p (applied := applied')
          (firstOfYourDrawStep? := some firstOfYourDrawStep) (cause := cause)
      | _ =>
        g.drawOneCard p (firstOfTheirDrawStep? := some firstOfYourDrawStep) (cause := cause)

/-- Execute `remaining` replacement-expanded sub-draws for `p` carrying `applied`
and `cause`, chaining `.drawSubDraws` if any sub-draw pauses (`drawPaused`). Also checks
multi-card draw replacements (`Alms Collector`, rulings 14029/14091) when a draw doubler
or batch replacement expands a draw into 2 or more cards. -/
partial def drawSubDraws (g : Game) (p : PlayerId) (remaining : Nat)
    (applied : Array ReplacementId) (cause : Option EventCause := none) : Game :=
  if !g.stillInGame p || g.drewFromEmpty p then g
  else
  let multiDrawSpecs := collectMultiDrawSpecs g p remaining applied
  if !multiDrawSpecs.isEmpty then
    let pairs := multiDrawSpecs.map fun s =>
      ((ReplacementOrPrevention.replacement s).toCandidate, s)
    let res :=
      g.runReplacementLoopPure (none : Option ReplacementSpec)
        (fun _ => pairs)
        (fun _ _ spec => some spec)
        (applied := applied) (maxSteps := 1)
    match res.choice?, res.state with
    | some (chooser, choices), _ =>
      g.promptChooseReplacement chooser choices (.draw p remaining cause applied)
    | none, some chosenSpec =>
      let chosenId := chosenSpec.id
      let g1 := g.consumeReplacementOrder #[chosenId]
      let applied' := applied.push chosenId
      let cause' := g1.wrapReplacedCause chosenId cause (some p)
      match chosenSpec.kind with
      | .replaceMultiDraw _ ctrl _ =>
        let g2 := g1.drawOneWithReplacements ctrl (applied := applied')
          (firstOfYourDrawStep? := none) (cause := cause')
        if g2.drawPaused then
          g2.chainWork (.drawSubDraws p 1 applied' cause')
        else
          g2.drawOneWithReplacements p (applied := applied')
            (firstOfYourDrawStep? := none) (cause := cause')
      | _ => g1
    | none, none => g
  else Id.run do
  let mut g := g
  for i in [0:remaining] do
    if !g.stillInGame p || g.drewFromEmpty p then
      return g
    g := g.drawOneWithReplacements p (applied := applied) (cause := cause)
    if g.drawPaused then
      let rem := remaining - (i + 1)
      if rem > 0 then
        g := g.chainWork (.drawSubDraws p rem applied cause)
      return g
  return g
end

def draw (g : Game) (p : PlayerId) (n : Nat := 1)
    (cause : Option EventCause := none)
    (applied : Array ReplacementId := #[]) : Game :=
  if !g.stillInGame p then g
  else if g.drawPaused then
    if n == 0 then g else g.chainWork (.draw p n cause applied)
  else
  let (g0, cause?) : Game × Option EventCause :=
    match cause with
    | some c => (g, some c)
    | none =>
      match g.findPlayer? p with
      | none => (g, none)
      | some pl =>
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
  -- CR 121.2 / 614.1a / 616.1 (Alms Collector): multi-card draw replacement applies before
  -- per-card draw replacements; if multiple opponents control Alms Collector, the affected
  -- drawing player chooses which applies.
  let multiDrawSpecs : Array ReplacementSpec :=
    collectMultiDrawSpecs g0 p n applied
  if !multiDrawSpecs.isEmpty then
    let pairs := multiDrawSpecs.map fun s =>
      ((ReplacementOrPrevention.replacement s).toCandidate, s)
    let res :=
      g0.runReplacementLoopPure (none : Option ReplacementSpec)
        (fun _ => pairs)
        (fun _ _ spec => some spec)
        (applied := applied) (maxSteps := 1)
    match res.choice?, res.state with
    | some (chooser, choices), _ =>
      g0.promptChooseReplacement chooser choices (.draw p n cause? applied)
    | none, some chosenSpec =>
      let chosenId := chosenSpec.id
      let g1 := g0.consumeReplacementOrder #[chosenId]
      let applied' := applied.push chosenId
      let cause' := g1.wrapReplacedCause chosenId cause? (some p)
      match chosenSpec.kind with
      | .replaceMultiDraw _ ctrl _ =>
        let g2 := g1.drawOneWithReplacements ctrl (applied := applied')
          (firstOfYourDrawStep? := none) (cause := cause')
        if g2.drawPaused then
          g2.chainWork (.drawSubDraws p 1 applied' cause')
        else
          g2.drawOneWithReplacements p (applied := applied')
            (firstOfYourDrawStep? := none) (cause := cause')
      | _ => g1
    | none, none => g0
  else
  -- CR 121.2 / 614.5 (Quantum Riddler): batch draw replacements ("draw one or more cards"
  -- -> "draw that many cards plus N instead") apply once to a multi-card draw instruction
  -- before individual per-card draw replacements apply to each drawn card.
  let (totalDraws, batchApplied, batchCause?) : Nat × Array ReplacementId × Option EventCause :=
    if n < 2 || g0.playerCantDrawCards p then (n, #[], cause?)
    else
      match g0.findPlayer? p with
      | none => (n, #[], cause?)
      | some pl =>
        if !pl.keptOpeningHand then (n, #[], cause?)
        else Id.run do
          let mut extra : Nat := 0
          let mut rids : Array ReplacementId := #[]
          let mut c? := cause?
          for o in g0.battlefield do
            let oCtrl := (g0.controllerOf o).getD o.owner
            let env : EvalEnv := { controller := oCtrl, sourceId := some o.id }
            for ab in g0.staticAbilities o do
              match ab with
              | .replacement cond? spec =>
                if cond?.all (EvalExpr.evalCondition g0 env) then
                  for sp in spec.flatten do
                    match sp with
                    | .extraDraw who _ _ _ batchAdd =>
                      if batchAdd > 0 && EvalExpr.matchesPlayerFilter g0 env who p then
                        let rid : ReplacementId := { kind := .batchExtraDraw, object := some o.id }
                        if !applied.contains rid && !rids.contains rid then
                          extra := extra + batchAdd
                          rids := rids.push rid
                          c? := g0.wrapReplacedCause rid c? (some p)
                    | _ => pure ()
              | _ => pure ()
          return (n + extra, rids, c?)
  if !batchApplied.isEmpty then
    g0.drawSubDraws p totalDraws (applied ++ batchApplied) batchCause?
  else if !applied.isEmpty then
    g0.drawSubDraws p n applied cause?
  else
  Id.run do
    let mut g := g0
    for i in [0:n] do
      if !g.stillInGame p || g.drewFromEmpty p then
        return g
      g := g.drawOneWithReplacements p (cause := cause?)
      if g.drawPaused then
        let rem := n - (i + 1)
        if rem > 0 then
          g := g.chainWork (.draw p rem cause?)
        return g
    return g

/-- Finish the post-draw discard prompt of `beginRecruit`. -/
def finishBeginRecruit (g : Game) (p : PlayerId) : Game :=
  if !g.stillInGame p then g
  else if (g.discardableHandIds p).isEmpty then
    g.logMsg s!"{g.playerName p} has no card to discard"
  else
    let hand := g.discardableHandIds p
    g.beginResolutionChoice p
      (.chooseObjects {
        candidates := hand
        prompt := "recruit: discard a card"
        policy := .range 1 1 false
        defaultPick := .last 1
        action := .discardChain #[] (recruit := true)
        acceptDiscardAlias := true })
      s!"{g.playerName p} discards a card. If it is not a land, they create a Human Soldier token"

/-- Draw, then discard; if the discarded card is not a land, create a
1/1 white Human Soldier (the Recruit keyword action). -/
def beginRecruit (g : Game) (p : PlayerId) : Game :=
  let g := g.draw p 1
  if g.drawPaused then
    g.chainWork (.finishBeginRecruit p)
  else
    g.finishBeginRecruit p

/-- Complete the post-move log of `returnStackSpell` if the spell actually
entered its owner's hand (rather than redirecting to exile, e.g. under CR 702.34a). -/
def finishReturnStackSpell (g : Game) (spellId : ObjectId) (owner : PlayerId)
    (name : String) : Game :=
  if (g.followMovedToZone? spellId (· == .hand owner)).isSome then
    g.logMsg s!"{name} is returned to {g.playerName owner}'s hand"
  else g

/-- Return a spell on the stack to its owner's hand. -/
def returnStackSpell (g : Game) (spellId : ObjectId) : Game :=
  if g.sbaPaused then
    let owner := (g.findObject? spellId).map (·.owner) |>.getD g.activePlayer
    let name := (g.findObject? spellId).map g.name |>.getD ""
    g.chainWork (.returnStackSpell spellId owner name false)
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
        g.chainWork (.returnStackSpell spellId owner name true)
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
    match g.findPlayer? p with
    | none => g
    | some pl =>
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

/-- Look up how many cards have already been placed at the bottom of `owner`'s
library in `moveIdsInOrderLoop` relative to primary player `primary` (CR 400.3 / 401.4). -/
def ownerPlacedCount (primary owner : PlayerId) (placedCount : Nat)
    (extraPlaced : Array (PlayerId × Nat)) : Nat :=
  if owner == primary then placedCount
  else (extraPlaced.find? (·.1 == owner)).map (·.2) |>.getD 0

/-- Increment the placed count for `owner?` inside `(placedCount, extraPlaced)`
relative to primary player `primary?` (`some p` when `dest = .library p`, CR 400.3 / 401.4). -/
def bumpOwnerPlacedCount (primary? owner? : Option PlayerId)
    (placedCount : Nat) (extraPlaced : Array (PlayerId × Nat)) :
    Nat × Array (PlayerId × Nat) :=
  match primary?, owner? with
  | some p, some q =>
    if q == p then (placedCount + 1, extraPlaced)
    else
      match extraPlaced.findIdx? (·.1 == q) with
      | some idx =>
        let prev := (extraPlaced[idx]?.map (·.2)).getD 0
        (placedCount, extraPlaced.setIfInBounds idx (q, prev + 1))
      | none => (placedCount, extraPlaced.push (q, 1))
  | _, _ => (placedCount + 1, extraPlaced)

/-- Pause-safe loop for `moveIdsInOrder`, tracking `placedCount` (for `dest`'s primary
player) and per-owner `extraPlaced` counts (CR 400.3) across `Pending.chooseReplacement`
pauses so `LibraryPosition.fromTop` offsets stay accurate for every owner and arrival
logs emit when at least one card was placed (CR 400.3 / 401.4 / 616.1). -/
def moveIdsInOrderLoop (g : Game) (ids : Array ObjectId) (dest : Zone)
    (log : String := "") (cause : Option EventCause := none)
    (placedCount : Nat := 0)
    (prevMoved : Option (ObjectId × Zone) := none)
    (extraPlaced : Array (PlayerId × Nat) := #[]) : Game :=
  let isPaused (g : Game) : Bool :=
    match g.pending with
    | .chooseReplacement .. | .chooseLegend .. => true
    | _ => false
  if isPaused g then
    g.chainWork
      (.finishPostStep (.moveIdsInOrderLoop ids dest log cause placedCount prevMoved extraPlaced))
  else
  let primary? : Option PlayerId :=
    match dest with | .library p => some p | _ => none
  let (placedCount, extraPlaced) :=
    match prevMoved with
    | some (prevId, z) =>
      if (g.followMovedToZone? prevId (· == z)).isSome then
        bumpOwnerPlacedCount primary? z.owner? placedCount extraPlaced
      else (placedCount, extraPlaced)
    | none => (placedCount, extraPlaced)
  if match dest with
    | .outside p => !g.stillInGame p
    | _ => false then
    if !log.isEmpty && (placedCount > 0 || extraPlaced.any (·.2 > 0)) then g.logMsg log else g
  else
  match dest with
  | .library p =>
    Id.run do
      let mut g := g
      let mut placed := placedCount
      let mut extraPlaced := extraPlaced
      let mut anyPlaced : Bool := placedCount > 0 || extraPlaced.any (·.2 > 0)
      for h : i in [0:ids.size] do
        let id := ids[i]'h.upper
        let effOwner := match g.findObject? id with | some o => o.owner | none => p
        if !g.stillInGame effOwner then
          continue
        let effDest : Zone := .library effOwner
        let ownerPlaced : Nat := ownerPlacedCount p effOwner placed extraPlaced
        let libSize := ((g.findPlayer? effOwner).map (fun pl => (pl.library.filter (· != id)).size)).getD 0
        let pos : LibraryPosition :=
          if ownerPlaced == 0 then .bottom
          else .fromTop (libSize - Nat.min ownerPlaced libSize)
        let (g', _) := g.move id effDest none (libraryPosition := some pos) (cause := cause)
        g := g'
        if isPaused g then
          let rem := ids.extract (i + 1) ids.size
          g := g.chainWork
            (.finishPostStep (.moveIdsInOrderLoop rem dest log cause placed (some (id, effDest)) extraPlaced))
          return g
        if (g.followMovedToZone? id (· == effDest)).isSome then
          anyPlaced := true
          let (placed', extraPlaced') :=
            bumpOwnerPlacedCount (some p) (some effOwner) placed extraPlaced
          placed := placed'
          extraPlaced := extraPlaced'
      if !log.isEmpty && (anyPlaced || (ids.isEmpty && prevMoved.isNone && g.stillInGame p)) then
        g := g.logMsg log
      return g
  | _ =>
    Id.run do
      let mut g := g
      let mut placed := placedCount
      for h : i in [0:ids.size] do
        let id := ids[i]'h.upper
        let effDest :=
          match g.findObject? id with
          | some o => dest.toOwnerZone o.owner
          | none => dest
        if match effDest with
          | .library q | .hand q | .graveyard q | .outside q => !g.stillInGame q
          | _ => false then
          continue
        let (g', _) := g.move id effDest none (cause := cause)
        g := g'
        if isPaused g then
          let rem := ids.extract (i + 1) ids.size
          g := g.chainWork
            (.finishPostStep (.moveIdsInOrderLoop rem dest log cause placed (some (id, effDest)) extraPlaced))
          return g
        if (g.followMovedToZone? id (· == effDest)).isSome then
          placed := placed + 1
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

/-- Put `ids` onto the battlefield cloaked (and optionally tapped) under `ctrl`'s control
in the given order (CR 701.58). When cloaking multiple cards directly from a library
(CR 701.58e), each card is cloaked one at a time in its own batch; when cloaking an
already-exiled face-down pile (e.g. *Become Anonymous*), the exiled cards enter together
in a single simultaneous batch. -/
def cloakIdsInOrder (g : Game) (ctrl : PlayerId) (ids : Array ObjectId)
    (enterTapped : Bool) (cause : Option EventCause := none) : Game :=
  if ids.isEmpty || !g.stillInGame ctrl then g
  else
    let (g, effCause) : Game × Option EventCause :=
      match cause with
      | some c => (g, some c)
      | none => (g, some (g.resolvingOrRuleCause ctrl))
    let fromLibrary : Bool :=
      ids.any fun id => (g.findObject? id).any fun o =>
        match o.zone with | .library _ => true | _ => false
    let tapS := if enterTapped then " tapped" else ""
    if fromLibrary then
      -- CR 701.58e: Cloaking multiple cards from a library cloaks them one at a time.
      Id.run do
        let mut g := g
        let mut count := 0
        for id in ids do
          if (g.findObject? id).isSome then
            g := g.withBatch effCause fun g =>
              (g.move id .battlefield (some ctrl) (tapped := enterTapped)
                (enterMods := #[.cloak]) (verb := some .put) (actor := some ctrl) (cause := effCause)).1
            count := count + 1
        if count > 0 then
          g := g.logMsg s!"{g.playerName ctrl} cloaks {count} card(s){tapS}"
        return g
    else
      g.withBatch effCause fun g => Id.run do
        let mut g := g
        let mut count := 0
        for id in ids do
          if (g.findObject? id).isSome then
            let (g', _) := g.move id .battlefield (some ctrl) (tapped := enterTapped)
              (enterMods := #[.cloak]) (verb := some .put) (actor := some ctrl) (cause := effCause)
            g := g'
            count := count + 1
        if count > 0 then
          g := g.logMsg s!"{g.playerName ctrl} cloaks {count} card(s){tapS}"
        return g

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
              g := g.logMsg s!"{g.playerName p} puts {name} on top of their library"
            else pure ()
          | none => pure ()
        return g

/-- Put `ids` into `dest` in a random order. With two or more cards and no
other pending choice, becomes `Pending.resolveRandom`. -/
def requestOrderInto (g : Game) (ids : Array ObjectId) (dest : Zone)
    (log : String) (cause : Option EventCause := none) : Game :=
  let noLivingDest : Bool :=
    match dest with
    | .outside p => !g.stillInGame p
    | .library p | .hand p | .graveyard p =>
      if ids.isEmpty then !g.stillInGame p
      else !ids.any fun id =>
        match g.findObject? id with
        | some o => g.stillInGame o.owner
        | none => false
    | _ => false
  if noLivingDest then g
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
    g.chainWork (.requestOrderInto ids dest log cause)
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
      s!"{g.playerName p} puts the rest on the bottom of their library in a random order"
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
    let lib := ((g.findPlayer? p).map (·.library)).getD #[]
    let (revealed, hit?) := Id.run do
      let mut rev : Array ObjectId := #[]
      let mut hit : Option ObjectId := none
      for h : revIdx in [0:lib.size] do
        if hit.isSome then break
        have hrev : revIdx < lib.size := h.upper
        let cid := lib[lib.size - 1 - revIdx]'(by omega)
        rev := rev.push cid
        if let some o := g.findObject? cid then
          if g.isLand o == wantLand then
            hit := some cid
      return (rev, hit)
    let g := g.logMsg s!"{g.playerName p} chooses {kindLabel}"
    let g :=
      if revealed.isEmpty then g
      else
        let names := revealed.filterMap (fun id => (g.findObject? id).map g.name)
        let effCause := g.resolveOptionalCause cause (fallbackCtrl := some p)
        (g.record (GameEvent.revealed g.turnNumber p revealed (cause := some effCause)))
          |>.logMsg s!"{g.playerName p} reveals {String.intercalate ", " names.toList}"
    match hit? with
    | some hitId =>
      let hitName := ((g.findObject? hitId).map g.name).getD "a card"
      let (g, _) := g.move hitId (.hand p) none (verb := some .put) (actor := some p) (cause := cause)
      let g := g.logMsg s!"{g.playerName p} puts {hitName} into their hand"
      let rest := revealed.filter (· != hitId)
      g.putRestOnBottomRandom p rest (cause := cause)
    | none =>
      g.putRestOnBottomRandom p revealed (cause := cause)

/-- Run any deferred mid-resolution post-cast cleanup (`PostCastCleanup`) once
a cast-during-resolution spell finishes casting (`becomeCast`) or reverses
(`reverseProposedSpellCore?`). -/
def runPostCastCleanup (g : Game) : Game :=
  match g.postCastCleanup with
  | none => g
  | some cleanup =>
    let g := g.change (.postCastCleanup none)
    match cleanup with
    | .cascadeBottom caster cardId others =>
      if !g.stillInGame caster then g
      else
        let cause := g.lastMoveCauseOf? cardId
        let landed := g.followMoved cardId
        let cast := (g.findObject? landed).any (·.zone == .stack)
        let bottomed := if cast then others else others.push cardId
        let msg :=
          if cast then
            s!"{g.playerName caster} puts the other exiled cards on the bottom of their library in a random order"
          else
            s!"{g.playerName caster} puts the exiled cards on the bottom of their library in a random order"
        g.requestOrderInto bottomed (.library caster) msg (cause := cause)
    | .grimaBottom victim cardId others =>
      if !g.stillInGame victim then g
      else
        let cause := g.lastMoveCauseOf? cardId
        let landed := g.followMoved cardId
        let cast := (g.findObject? landed).any (·.zone == .stack)
        let uncast :=
          if cast then #[]
          else if (g.findObject? cardId).any (·.zone == .exile) then #[cardId]
          else if (g.findObject? landed).any (·.zone == .exile) then #[landed]
          else #[]
        let pile := (others ++ uncast).filter (fun id => (g.findObject? id).any (·.zone == .exile))
        let msg :=
          s!"{g.playerName victim} puts the exiled cards that weren't cast on the bottom of their library in a random order"
        g.requestOrderInto pile (.library victim) msg (cause := cause)
    | .copyCeaseToExist copyId =>
      let landed := g.followMoved copyId
      let onStack :=
        (g.findObject? landed).any (·.zone == .stack) ||
          (g.findObject? copyId).any (·.zone == .stack)
      if onStack then g
      else
        let copyCause := some (EventCause.stateBased .copyOutsideStackOrBf)
        match g.findObject? copyId with
        | some o =>
          if o.isCopy then
            let objName := g.name o
            (g.ceaseToExist o.id (cause := copyCause)).logMsg s!"The copy of {objName} ceases to exist"
          else g
        | none =>
          match g.findObject? landed with
          | some o =>
            if o.isCopy then
              let objName := g.name o
              (g.ceaseToExist o.id (cause := copyCause)).logMsg s!"The copy of {objName} ceases to exist"
            else g
          | none => g
    | .lookedBottom caster cardId allLooked =>
      if !g.stillInGame caster then g
      else
        let landed := g.followMoved cardId
        let cast := (g.findObject? landed).any (·.zone == .stack)
        let unchosen :=
          (if cast then allLooked.filter (· != cardId) else allLooked).filter (fun id =>
            (g.findObject? id).any (·.zone == .library caster))
        if unchosen.isEmpty then g
        else
          let msg :=
            s!"{g.playerName caster} puts the rest on the bottom of their library in a random order"
          g.requestOrderInto unchosen (.library caster) msg

end Game
end Mtg.Engine
