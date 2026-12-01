import Mtg.Engine.Game.Interpreter.MoveZone

/-!
# Interpreter Action Family 6: `player`

Player actions including draw, discard, scry/surveil, explore, discover,
library inspection, library search, and reveal loops.
-/

namespace Mtg.Engine
namespace Game

/-! ### Action Family 6: `player` -/

/-- Execute CR 701.44a/c & CR 400.3 Explore for `explorer?` (live permanent or LKI). -/
private def execExploreOne (g : Game) (ctx : InterpCtx) (explorer? : Option GameObject) : Game :=
  let explorerLki? :=
    if explorer?.isNone then ctx.sourceId.bind g.lastKnownBefore? else none
  let explorerCtrl :=
    match explorer? with
    | some o => (g.controllerOf o).getD ctx.controller
    | none =>
      (explorerLki?.bind (fun eo => eo.controller.orElse (fun _ => some eo.owner))).getD ctx.controller
  if !g.stillInGame explorerCtrl then g
  else
    let explorerPl := g.player explorerCtrl
    let lib := explorerPl.library
    if lib.isEmpty then
      let g := g.logMsg s!"{explorerPl.name} explores (empty library)"
      match explorer? with
      | some o =>
        if o.isOnBattlefield then g.addPlusOnePlusOneTo o 1 (byPlayer := some explorerCtrl) else g
      | none => g
    else
      let top := lib.back!
      let card := g.object! top
      let cName := g.name card
      let g := g.record (GameEvent.revealed g.turnNumber explorerCtrl #[top]
        (cause := some (interpCause g ctx)))
      if g.isLand card then
        let destOwner := card.owner
        let (g, _) := g.move top (.hand destOwner) none
        if g.sbaPaused then
          g.chainTask (.interp {
            ctx, queue := #[], stack := #[.exploreAfterLandMove explorerCtrl top destOwner cName] })
        else if (g.followMovedToZone? top (· == .hand destOwner)).isSome then
          let destDesc :=
            if destOwner == explorerCtrl then "their hand"
            else s!"{(g.player destOwner).name}'s hand"
          g.logMsg s!"{explorerPl.name} explores and puts {cName} into {destDesc}"
        else g
      else
        let g := g.logMsg s!"{explorerPl.name} explores and reveals {cName}"
        let g :=
          match explorer? with
          | some o =>
            if o.isOnBattlefield then g.addPlusOnePlusOneTo o 1 (byPlayer := some explorerCtrl) else g
          | none => g
        if g.sbaPaused then
          g.chainTask (.interp {
            ctx, queue := #[], stack := #[.exploreOfferGraveyard explorerCtrl top] })
        else
          g.offerExploreMayGraveyard explorerCtrl top

/-- Put `chosen` from the revealed cards onto the battlefield, then the other
revealed cards on the bottom of their owner's library in a random order. -/
def resolveRandomCreatureReveal (g : Game) (p : PlayerId) (revealed : Array ObjectId)
    (chosen : ObjectId) (cause : Option EventCause := none) : Game :=
  let stashed :=
    cause.orElse (fun _ => g.stashedCause.orElse (fun _ => revealed[0]?.bind g.lastMoveCauseOf?))
  let g := if g.stashedCause.isSome then g.change (.stashedCause none) else g
  let (g, cause) : Game × Option EventCause :=
    match stashed with
    | some c => (g, some c)
    | none =>
      let (g, c) := g.allocDelayedCause (some p)
      (g, some c)
  let rest := revealed.filter (fun id => id != chosen && (g.findObject? id).isSome)
  let libraryOwner :=
    match rest[0]?.bind g.findObject? with
    | some o => o.owner
    | none => p
  match g.findObject? chosen with
  | some _ =>
    let (g, newId) := g.putOntoBattlefield chosen p (cause := cause)
    if g.sbaPaused then
      g.chainWork
        (.finishPostStep (.enteredBattlefieldPutRestBottomRandom libraryOwner chosen rest cause))
    else
      let g :=
        match g.findObject? newId with
        | some entered =>
          if entered.isOnBattlefield then
            (g.logMsg s!"{g.name entered} enters the battlefield").afterPermanentEnters entered
          else g
        | none => g
      g.putRestOnBottomRandom libraryOwner rest (cause := cause)
  | none =>
    g.putRestOnBottomRandom libraryOwner rest (cause := cause)

def distinctSearchMoveStep (g : Game) (ctx : InterpCtx) (controller : PlayerId)
    (remainingIds : Array ObjectId) (cause : EventCause) : Game := Id.run do
  if !g.stillInGame controller then return g
  let mut g := g
  for i in [0:remainingIds.size] do
    let id := remainingIds[i]!
    match g.findObject? id with
    | some o =>
      let name := g.name o
      g := g.logMsg s!"{(g.player controller).name} reveals {name}"
      let (g', _) := g.move id (.hand controller) none (cause := some cause)
      g := g'
      if g.sbaPaused then
        let rem := remainingIds.extract (i + 1) remainingIds.size
        if !rem.isEmpty then
          g := g.chainTask (.interp {
            ctx, queue := #[], stack := #[.afterDistinctSearchMove controller rem cause] })
        return g
      if !g.stillInGame controller then return g
    | none => pure ()
  return g

/-- Place the remaining `rest` cards from `execInspectLibrary` after the chosen-cards
move batch has closed, opening a fresh batch for `.graveyard`/`.exile` (CR 608.2c / 616.1). -/
def finishInspectLibraryRest (g : Game) (p : PlayerId) (restSpec : RestPlacement)
    (rest : Array ObjectId) (cause : EventCause) : Game :=
  match restSpec with
  | .bottomRandom => g.putRestOnBottomRandom p rest (cause := some cause)
  | .bottomAnyOrder => g.offerBottomAnyOrder p rest (cause := some cause)
  | .topAnyOrder =>
    if rest.size ≤ 1 then g
    else g.beginResolutionChoice p
      (.orderObjects rest (.library p) "order the cards on top of your library (last listed on top)" (onTop := true))
      s!"{(g.player p).name} puts the cards back on top of their library in any order"
  | .shuffleIntoLibrary => g.shuffleThen p .none
  | .graveyard =>
    g.withBatch (some cause) fun g =>
      g.moveCardsToGraveyardLoop rest (cause := some cause)
  | .exile =>
    g.withBatch (some cause) fun g =>
      g.exileCardsLoop rest (cause := some cause)
  | .leaveInPlace => g

def execRevealUntilExileLoop (g : Game) (ctx : InterpCtx)
    (p : PlayerId) (matchPred : ObjectPred) (limit : Nat) (hits : Array ObjectId)
    (cause : EventCause) (pendingTop? : Option ObjectId := none) :
    Game × Option StepOutcome × Option InterpCont := Id.run do
  let mut g := g
  let mut hits := hits
  let mut stuck := false
  if let some prevTop := pendingTop? then
    let env := interpEnv g ctx
    match g.followMovedToZone? prevTop (· == .exile) with
    | some moved =>
      g := g.logMsg s!"{(g.player p).name} exiles {g.name moved}"
      if EvalExpr.evalObjectPred g env (.live moved) matchPred then
        hits := hits.push moved.id
    | none =>
      if (g.player p).library.back? == some prevTop then
        stuck := true
  while !stuck && hits.size < limit && g.stillInGame p && !(g.player p).library.isEmpty do
    let top := (g.player p).library.back!
    let (g', _) := g.move top .exile none (cause := some cause)
    g := g'
    if g.sbaPaused then
      return (g, none, some (.afterRevealUntilExileLoop p matchPred limit hits cause (some top)))
    let env := interpEnv g ctx
    match g.followMovedToZone? top (· == .exile) with
    | some moved =>
      g := g.logMsg s!"{(g.player p).name} exiles {g.name moved}"
      if EvalExpr.evalObjectPred g env (.live moved) matchPred then
        hits := hits.push moved.id
    | none =>
      if (g.player p).library.back? == some top then
        break
  return (g, some { objects := hits, movedCount := hits.size, succeeded := !hits.isEmpty }, none)

/-- Pause-safe CR 701.57a discover loop: exiles cards from top of `p`'s library until a
nonland card with mana value ≤ `maxMv` is exiled (pausing cleanly on `g.sbaPaused` via
`InterpCont.afterDiscoverLoop`), then offers a free cast with `InterpCont.afterDiscoverCast`
fallback to hand and random-bottom placement of missed cards. -/
def execDiscoverLoop (g : Game) (p : PlayerId) (maxMv : Nat)
    (missed : Array ObjectId) (cause : EventCause)
    (pendingFromId? : Option ObjectId := none) :
    Game × Option StepOutcome × Array InterpCont := Id.run do
  if g.sbaPaused then
    return (g, none, #[.afterDiscoverLoop p maxMv missed cause pendingFromId?])
  if !g.stillInGame p then
    return (g, none, #[])
  let mut g := g
  let mut missed := missed
  let mut hit? : Option ObjectId := none
  let mut stuck := false
  if let some prevTop := pendingFromId? then
    match g.followMovedToZone? prevTop (· == .exile) with
    | some o =>
      if !g.isLand o && g.objectManaValue o ≤ maxMv then
        hit? := some o.id
      else
        missed := missed.push o.id
    | none =>
      if (g.player p).library.back? == some prevTop then
        stuck := true
  let mut fuel := (g.player p).library.size
  while fuel > 0 && hit?.isNone && !stuck && g.stillInGame p do
    fuel := fuel - 1
    match (g.player p).library.back? with
    | none => break
    | some topId =>
      let (gNext, _) := g.move topId .exile none (cause := some cause)
      g := gNext
      if g.sbaPaused then
        return (g, none, #[.afterDiscoverLoop p maxMv missed cause (some topId)])
      match g.followMovedToZone? topId (· == .exile) with
      | some o =>
        if !g.isLand o && g.objectManaValue o ≤ maxMv then
          hit? := some o.id
        else
          missed := missed.push o.id
      | none =>
        if (g.player p).library.back? == some topId then
          stuck := true
  match hit? with
  | none =>
    g := g.putRestOnBottomRandom p missed (cause := some cause)
    return (g.logMsg s!"{(g.player p).name} discovers {maxMv} (no matching card found)", none, #[])
  | some hitId =>
    let hitName := ((g.findObject? hitId).map g.name).getD "a card"
    g := g.beginResolutionChoice p
      (.castDuringResolution {
        eligible := #[hitId]
        withoutPaying := true
        maxManaValue? := some (Int.ofNat maxMv)
        defaultTryCast := true
        agentTryCast := true
        prompt := s!"may cast {hitName} without paying its mana cost, or decline to put it into your hand"
      })
      s!"{(g.player p).name} discovers {maxMv} ({hitName}): may cast without paying its mana cost or put into hand"
    return (g, some { objects := #[hitId], movedCount := 1, succeeded := true },
      #[.afterDiscoverCast p hitId missed cause])

private def execInspectLibrary (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (spec : InspectLibrarySpec) (cause : EventCause) :
    Game × Option StepOutcome × Array InterpCont :=
  let chooser := (EvalExpr.evalPlayer g env spec.chooser)[0]?.getD ctx.controller
  match spec.source with
  | .topCards whoExpr countExpr reveal =>
    let p := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
    let n := (EvalExpr.evalValue g env countExpr).toNat
    if !g.stillInGame p || n == 0 then (g, none, #[])
    else
      let looked := g.scryLookedIds p n
      let g :=
        if reveal then
          let g := g.record (GameEvent.revealed g.turnNumber p looked (cause := some cause))
          looked.foldl (fun g id =>
            match g.findObject? id with
            | some c => g.logMsg s!"{(g.player p).name} reveals {g.name c}"
            | none => g) g
        else g.logLookAtTop p looked.size looked
      if looked.isEmpty then (g, some { objects := #[], succeeded := false }, #[])
      else
        match spec.action with
        | .none =>
          if spec.rest == .topAnyOrder && looked.size > 1 then
            (g.beginResolutionChoice chooser
              (.orderObjects looked (.library chooser) "order the cards on top of your library (last listed on top)" (onTop := true))
              s!"{(g.player chooser).name} puts the cards back on top of their library in any order",
             some { objects := looked, succeeded := true }, #[])
          else
            (g, some { objects := looked, succeeded := true }, #[])
        | .moveAll dest mods =>
          let g := g.withBatch (some cause) fun g =>
            execMoveLoopStep g env ctx looked dest .put mods cause
          (g, none, #[])
        | .takeMatching filter cnt dest mods _ chooseRandom =>
          let (_, hi) := evalInterpCountRange g env cnt
          let eligible := looked.filter fun id =>
            (g.findObject? id).any fun o => EvalExpr.evalObjectPred g env (.live o) filter
          let anyOrder := spec.rest == .bottomAnyOrder
          let takeAndPlaceRest (g : Game) : Game × Option StepOutcome × Array InterpCont :=
            let chosen := eligible.extract 0 (min hi eligible.size)
            let rest := looked.filter (!chosen.contains ·)
            let (g, paused) := g.withBatchReturn (some cause) fun g =>
              let g := execMoveLoopStep g env ctx chosen dest .put mods cause
              (g, g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false))
            let g :=
              if spec.rest == .leaveInPlace then g
              else if paused then
                g.chainWork (.finishPostStep (.finishInspectLibraryRest p spec.rest rest cause))
              else
                g.finishInspectLibraryRest p spec.rest rest cause
            (g, none, #[])
          if chooseRandom && dest == .battlefield .controller && spec.rest == .bottomRandom then
            if eligible.isEmpty then
              let g := g.logMsg "No creature card was revealed"
              (g.putRestOnBottomRandom p looked (cause := some cause), none, #[])
            else if eligible.size == 1 then
              (g.resolveRandomCreatureReveal p looked eligible[0]! (cause := some cause), none, #[])
            else
              let g := g.changes #[
                .stashedCause (some cause),
                .pending (.resolveRandom (.chooseObject eligible)),
                .afterRandom (.continueInterpreter p)]
              (g, none, #[.afterRandomObject (.putBattlefieldRestBottom p looked)])
          else
            match dest with
            | .hand _ =>
              if hi == 1 && (spec.rest == .bottomRandom || spec.rest == .bottomAnyOrder) then
                if eligible.isEmpty then
                  if anyOrder then (g.offerBottomAnyOrder p looked (cause := some cause), none, #[])
                  else (g.putRestOnBottomRandom p looked (cause := some cause), none, #[])
                else
                  (g.beginResolutionChoice chooser
                    (.chooseObjects {
                      candidates := eligible
                      prompt := "may reveal a matching card and put it into your hand, or decline"
                      policy := .range 0 1 true
                      defaultPick := .first 1
                      action := .resumeInterp
                    })
                    s!"{(g.player chooser).name} may reveal a card from among them and put it into their hand",
                   none,
                   #[.onObjectsChoice (.putLookedAndRest p looked dest mods spec.rest cause)])
              else
                takeAndPlaceRest g
            | .battlefield _ =>
              if mods.tapped && spec.rest == .shuffleIntoLibrary && hi ≥ 100 then
                (g.offerCardChoice chooser eligible hi (.landsTappedGainLife 0)
                  s!"{(g.player chooser).name} chooses land cards to put onto the battlefield tapped"
                  (cause := some cause), none, #[])
              else if spec.rest == .graveyard && (hi ≥ 100 || hi == 1) then
                let anyNum := hi ≥ 100
                if eligible.isEmpty then (g.finishRevealPutCreatures p looked #[], none, #[])
                else
                  (g.beginResolutionChoice chooser
                    (.chooseObjects {
                      candidates := eligible
                      prompt :=
                        if anyNum then "may put any number of matching cards onto the battlefield, or decline"
                        else "may put a matching creature card onto the battlefield, or decline"
                      policy := .range 0 (if anyNum then eligible.size else 1) true
                      defaultPick := if anyNum then .all else .first 1
                      action := .resumeInterp
                    })
                    (if anyNum then s!"{(g.player chooser).name} may put any number of matching cards onto the battlefield"
                     else s!"{(g.player chooser).name} may put a creature card from among them onto the battlefield"),
                   none,
                   #[.onObjectsChoice (.putLookedAndRest p looked dest mods spec.rest cause)])
              else if spec.rest == .bottomRandom && hi == 1 && mods.mayTransformOnEnter then
                if eligible.isEmpty then (g.putRestOnBottomRandom p looked (cause := some cause), none, #[])
                else
                  (g.beginResolutionChoice chooser
                    (.chooseObjects {
                      candidates := eligible
                      prompt := "may put a matching card onto the battlefield, or decline"
                      policy := .range 0 1 true
                      defaultPick := .decline
                      action := .resumeInterp
                    })
                    s!"{(g.player chooser).name} may put a card from among them onto the battlefield",
                   none,
                   #[.onObjectsChoice (.putLookedAndRest p looked dest mods spec.rest cause)])
              else
                takeAndPlaceRest g
            | _ =>
              takeAndPlaceRest g
        | .splitIntoPiles splitterExpr _ _ _ _ =>
          if splitterExpr == .you then
            (g.beginResolutionChoice p
              (.chooseObjects {
                candidates := looked
                prompt := "choose cards for the face-up pile"
                policy := .range 0 looked.size true
                defaultPick := .first ((looked.size + 1) / 2)
                action := .riddlesSplit looked
              })
              s!"{(g.player p).name} separates {looked.size} cards into a face-up pile and a face-down pile",
             none, #[])
          else
            let half := (looked.size + 1) / 2
            let pileA := looked.extract 0 half
            let pileB := looked.extract half looked.size
            let g :=
              if pileA.isEmpty || !g.stillInGame p then g
              else
                g.withBatch (some cause) fun g =>
                  execMoveLoopStep g env ctx pileA (.hand .controller) .put {} cause
            let conts : Array InterpCont :=
              if pileB.isEmpty then #[]
              else #[.afterMoveLoop pileB .graveyard .put {} cause]
            (g, none, conts)
        | .distributeEachOpponent _ _ =>
          (g.putHitsToBattlefield p looked (cause := some cause), none, #[])
  | .revealUntil whoExpr matchPred countExpr exileWhileRevealing =>
    let p? : Option PlayerId :=
      match (EvalExpr.evalPlayer g env whoExpr)[0]? with
      | some pid => some pid
      | none =>
        if whoExpr == .triggerPlayer .damagedPlayer then
          (match ctx.targets[0]? with | some (Target.player q) => some q | _ => none)
            |>.orElse (fun _ => g.loggedLastCombatDamagePlayer)
            |>.orElse (fun _ => if exileWhileRevealing then none else g.firstLivingOpponent? ctx.controller)
        else some ctx.controller
    match p? with
    | none =>
      let g :=
        if exileWhileRevealing then g.logMsg s!"{g.effectSourceName ctx.sourceId} didn't deal combat damage"
        else g
      (g, some { objects := #[], succeeded := false }, #[])
    | some p =>
    let limit := (EvalExpr.evalValue g env countExpr).toNat
    if !g.stillInGame p then (g, some { objects := #[], succeeded := false }, #[])
    else if limit == 0 then
      let g :=
        if !exileWhileRevealing && spec.rest == .shuffleIntoLibrary then
          g.restBottomCards p #[] true (cause := some cause)
        else g
      (g, some { objects := #[], succeeded := false }, #[])
    else if exileWhileRevealing then
      let (g, ov?, nextCont?) :=
        execRevealUntilExileLoop g ctx p matchPred limit #[] cause
      (g, ov?, nextCont?.toArray)
    else
      let (g, effCause) :=
        match cause with
        | .oneShotEffect .. => (g, cause)
        | _ => g.allocDelayedCause (some ctx.controller) ctx.sourceId
      let (g, hits, rest) := g.revealUntilCards p
        (fun o => EvalExpr.evalObjectPred g env (.live o) matchPred) limit (cause := some effCause)
      let shuffle := spec.rest == .shuffleIntoLibrary
      match spec.action with
      | .none =>
        let postConts : Array InterpCont :=
          if rest.isEmpty && !shuffle then #[]
          else #[.afterRevealUntil p rest shuffle #[] effCause]
        (g, some { objects := hits, movedCount := hits.size, succeeded := !hits.isEmpty }, postConts)
      | .moveAll (.battlefield _) mods =>
        let g := g.putHitsToBattlefield p hits (haste := mods.enterKeywords.contains Keyword.haste)
          (tapped := mods.tapped) (cause := some effCause)
        let g :=
          if g.sbaPaused then
            g.chainTask (.interp {
              ctx, queue := #[], stack := #[.afterRevealUntil p rest shuffle #[] effCause] })
          else
            g.restBottomCards p rest shuffle (cause := some effCause)
        (g, none, #[])
      | .distributeEachOpponent _ _ =>
        let g := g.putHitsToBattlefield p hits (cause := some effCause)
        let g :=
          if g.sbaPaused then
            g.chainTask (.interp {
              ctx, queue := #[], stack := #[.afterRevealUntil p rest shuffle hits effCause] })
          else
            let g := applyDackOnHits g p hits effCause
            g.restBottomCards p rest shuffle (cause := some effCause)
        (g, none, #[])
      | .moveAll dest mods =>
        let g := g.withBatch (some effCause) fun g =>
          execMoveLoopStep g env ctx hits dest .put mods effCause
        let g :=
          if g.sbaPaused then
            g.chainTask (.interp {
              ctx, queue := #[], stack := #[.afterRevealUntil p rest shuffle #[] effCause] })
          else
            g.restBottomCards p rest shuffle (cause := some effCause)
        (g, none, #[])
      | _ =>
        (g.restBottomCards p rest shuffle (cause := some effCause), none, #[])
  | .millCards whoExpr countExpr =>
    let p := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
    let n := (EvalExpr.evalValue g env countExpr).toNat
    if !g.stillInGame p then (g, none, #[])
    else
      let g :=
        match spec.action with
        | .takeMatching filter cnt (.hand _) _ _ _ =>
          let types : Array CardType :=
            match filter with
            | .hasType ty => #[ty]
            | .any ps => ps.filterMap fun | .hasType ty => some ty | _ => none
            | _ => #[]
          match cnt with
          | .anyNumber =>
            g.millThenPutFromGy p n (fun o => EvalExpr.evalObjectPred g env (.live o) filter) (types := types)
          | _ =>
            let (lo, hi) := evalInterpCountRange g env cnt
            g.millThenChooseForHand p n (fun o => EvalExpr.evalObjectPred g env (.live o) filter) hi (lo > 0) (types := types)
        | _ => g.mill p n (cause := some cause)
      (g, none, #[])
  | .allButBottom whoExpr =>
    let pids := EvalExpr.evalPlayer g env whoExpr
    let g := g.withBatch (some cause) fun g =>
      g.exileOpponentLibrariesLoop pids
    (g, none, #[])
  | .outsideTheGame _ _ =>
    let g1 := g.materializeSideboard chooser
    let outCards := g1.outsideCards chooser
    let names := outCards.foldl (fun acc o =>
      let nm := g1.name o
      if acc.contains nm then acc else acc.push nm) (#[] : Array String)
    if names.size < 2 then
      (g1.logMsg s!"{(g1.player chooser).name} has no two cards with different names outside the game", none, #[])
    else
      (g1.beginResolutionChoice chooser
        (.chooseObjects {
          candidates := outCards.map (·.id)
          prompt := "may reveal two cards with different names from outside the game, or decline"
          policy := .range 2 2 true (distinctNames := true)
          defaultPick := .distinctNames 2
          action := .resumeInterp
        })
        s!"{(g1.player chooser).name} may reveal two cards with different names from outside the game",
       none,
       #[.onObjectsChoice (.extrapolateReveal chooser)])

def execSearchLibrary (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (spec : SearchLibrarySpec) (optional : Bool := false)
    (searcherOverride? : Option PlayerId := none) : Game :=
  let searcher :=
    match searcherOverride? with
    | some p => p
    | none => (EvalExpr.evalPlayer g env spec.searcher)[0]?.getD ctx.controller
  if !g.stillInGame searcher then g
  else
    let alsoHand := spec.zones.zones.contains .hand
    let alsoGraveyard := spec.zones.zones.contains .graveyard
    let includeLibrary := spec.zones.zones.contains .library
    let distinctNames := spec.groupConstraint? == some .distinctNames
    let count :=
      match spec.count with
      | .anyNumber =>
        (if includeLibrary then (g.player searcher).library.size else 0) +
          (if alsoHand then (g.player searcher).hand.size else 0) +
          (if alsoGraveyard then (g.player searcher).graveyard.size else 0)
      | _ => (evalInterpCountRange g env spec.count).2
    let pred (o : GameObject) : Bool :=
      EvalExpr.evalObjectPred g env (.live o) spec.filter
    let rawLabel := ToOracle.toOracle {} spec.filter
    let label :=
      if rawLabel.endsWith " card" || rawLabel.endsWith " cards" ||
          rawLabel.contains " card " || rawLabel.contains " cards " then rawLabel
      else s!"{rawLabel} card"
    let extraCounters : CounterBag := spec.mods.enterCounters.filterMap fun (k, ve) =>
      let n := (EvalExpr.evalValue g env ve).toNat
      if n > 0 then some (k, n) else none
    let sdest : SearchDest :=
      match spec.dest, spec.secondDest? with
      | .battlefield _, some (.hand _, _) => .battlefieldTappedThenHand
      | .battlefield _, _ => .battlefield spec.mods.tapped extraCounters
      | .hand _, _ => .hand
      | .graveyard, _ => .graveyard
      | .exile, _ => .exileLinked (if spec.mods.linkToSource then ctx.sourceId else none)
      | .library _ _ _, _ => .topAfterShuffle
    g.beginLibrarySearchObj searcher pred label sdest (count := count)
      (alsoHand := alsoHand)
      (optional := optional)
      (alsoGraveyard := alsoGraveyard)
      (includeLibrary := includeLibrary)
      (distinctNames := distinctNames)

def execPlayer (g : Game) (ctx : InterpCtx) (op : PlayerOp) :
    Game × Option StepOutcome × Array InterpCont :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  match op with
  | .drawCards whoExpr amtExpr =>
    let pids := EvalExpr.evalPlayer g env whoExpr
    if pids.isEmpty && whoExpr == .controllerOf .attachedHost then
      (g.logMsg "The enchanted creature has left. No card is drawn.", none, #[])
    else
      let n :=
        match amtExpr with
        | .aggregate .sum (.stat .power) .costPaidObjects
        | .objectStat .power .costPaidObjects =>
          if env.costPaidObjects.isEmpty then env.eventAmount.toNat
          else (EvalExpr.evalValue g env amtExpr).toNat
        | _ => (EvalExpr.evalValue g env amtExpr).toNat
      if n == 0 then
        let g :=
          match amtExpr with
          | .binary .max (.const 0) (.binary .sub (.const k) (.playerMetric .handSize .you)) =>
            if k == 10 then g.logMsg "You already have ten or more cards in hand"
            else g.logMsg s!"You already have {k} or more cards in hand"
          | .playerMetric .one (.matching .anyPlayer (.metric .graveyardSize .ge (.const 7))) =>
            pids.foldl (fun g p => g.logMsg s!"{(g.player p).name} draws no cards") g
          | _ => g
        (g, none, #[])
      else
        (pids.foldl (fun g p => g.draw p n (cause := some cause)) g, none, #[])
  | .scry whoExpr amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    match (EvalExpr.evalPlayer g env whoExpr)[0]? with
    | some p => (g.beginScry p n, none, #[])
    | none => (g, none, #[])
  | .surveil whoExpr amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    match (EvalExpr.evalPlayer g env whoExpr)[0]? with
    | some p => (g.beginSurveil p n, none, #[])
    | none => (g, none, #[])
  | .inspectLibrary spec =>
    let preIdx := g.events.size
    let (g, ov?, conts) := execInspectLibrary g env ctx spec cause
    match ov?, spec.source, spec.action with
    | some ov, _, _ => (g, some ov, conts)
    | none, .revealUntil .., .moveAll (.battlefield _) _ =>
      let placedIds : Array ObjectId := (g.events.extract preIdx g.events.size).filterMap fun e =>
        match e.change with
        | .rules (.zone (.moved _ after _ .battlefield ..)) => after.id
        | _ => none
      let ov : StepOutcome := { objects := placedIds, movedCount := placedIds.size, succeeded := !placedIds.isEmpty }
      (g, some ov, conts)
    | none, _, _ => (g, none, conts)
  | .searchLibrary spec =>
    (execSearchLibrary g env ctx spec, none, #[])
  | .reveal whoExpr objsExpr count? =>
    match (EvalExpr.evalPlayer g env whoExpr)[0]? with
    | none => (g, none, #[])
    | some p =>
      if !g.stillInGame p then (g, none, #[])
      else
        match objsExpr, count? with
        | .inZones (.handOf _) .anyObject, some (.exact nExpr) =>
          let n := (EvalExpr.evalValue g env nExpr).toNat
          let hand := g.discardableHandIds p
          let shownIds := if hand.size ≤ n then hand else hand.take n
          let g :=
            if shownIds.isEmpty then g
            else g.record (GameEvent.revealed g.turnNumber p shownIds (cause := some cause))
          let g := (g.revealHand p (recordEvent := false)).logMsg
            s!"{(g.player p).name} reveals {shownIds.size} card(s) (all, if fewer than {n})"
          (g, some { objects := shownIds, succeeded := !shownIds.isEmpty }, #[])
        | .inZones (.handOf _) .anyObject, none =>
          let hand := g.discardableHandIds p
          let g := g.revealHand p
          (g, some { objects := hand, succeeded := !hand.isEmpty }, #[])
        | _, _ =>
          let rawIds := (resolveObjectIds g env objsExpr).filter fun id =>
            match g.findObject? id with
            | some o => o.isOnBattlefield || isDiscardableCard o
            | none => false
          let ids :=
            match count? with
            | some cr =>
              let (_, hi) := evalInterpCountRange g env cr
              rawIds.extract 0 (min hi rawIds.size)
            | none => rawIds
          if ids.isEmpty then (g, none, #[])
          else
            let g := g.record (GameEvent.revealed g.turnNumber p ids (cause := some cause))
            let g := ids.foldl (fun g id =>
              match g.findObject? id with
              | some c => g.logMsg s!"{(g.player p).name} reveals {g.name c}"
              | none => g) g
            (g, some { objects := ids, succeeded := true }, #[])
  | .shuffle whoExpr =>
    ((EvalExpr.evalPlayer g env whoExpr).foldl (fun g p => g.shuffleThen p .none) g, none, #[])
  | .addMana whoExpr mp =>
    let out := g.evalManaSpec env mp.spec
    let pids := EvalExpr.evalPlayer g env whoExpr
    match out, mp.restriction with
    | .combination _ n, some rest =>
      if n > 0 then
        match pids[0]? with
        | some p =>
          if !g.stillInGame p then (g, none, #[])
          else
            (g.beginResolutionChoice p
              (.chooseOption (.color n (some rest) s!"choose a color ({rest.label}): 0 white, 1 blue, 2 black, 3 red, 4 green"))
              s!"{(g.player p).name} chooses the colors of {englishNumber n} mana ({rest.label})",
             none, #[])
        | none => (g, none, #[])
      else (g, none, #[])
    | _, _ =>
      let manaTypes : Array ManaType :=
        match out with
        | .fixed ts => ts
        | .oneOf ts n =>
          if ts == anyColorMana then
            let defaultColor : Color :=
              match mp.restriction with
              | none => .green
              | some (.onlyForAbilities (.sourceMatches (.hasType .creature))) => .green
              | some (.onlyForSpellsOrAbilities (.hasSubtype s) _ _) =>
                if s == .elf then .green else if s == .villain then .black else .white
              | some _ => .white
            Array.replicate n (.colored defaultColor)
          else
            match ts[0]? with
            | some t => Array.replicate n t
            | none => #[]
        | .combination ts n =>
          match ts[0]? with
          | some t => Array.replicate n t
          | none => #[]
        | .colorAmong ts incC =>
          match ts[0]? with
          | some t => #[t]
          | none => if incC then #[.colorless] else #[]
      let g := pids.foldl (fun g p =>
        if !g.stillInGame p || manaTypes.isEmpty then g
        else
          let units := manaTypes.map fun t =>
            { mana := t, source := ctx.sourceId, restriction := mp.restriction,
              riders := mp.allRiders, keepUntilEndOfTurn := mp.dontLoseUntilEot : ManaUnit }
          let g := g.addManaUnits p units (cause := some cause)
          let g := if mp.damageYou > 0 then g.dealDamageToPlayer p mp.damageYou (source := ctx.sourceId.bind g.damageSourceById?) (cause := some cause) else g
          g.logMsg s!"{(g.player p).name} adds mana ({String.intercalate "" (manaTypes.toList.map toString)})") g
      (g, none, #[])
  | .proliferate whoExpr timesExpr tgtOnly? =>
    let times := (EvalExpr.evalValue g env timesExpr).toNat
    if times == 0 then (g, none, #[])
    else
      match tgtOnly? with
      | some tgtExpr =>
        let ts : Array Target := (resolveLiveObjects g env tgtExpr).map (fun o => .permanent o.id)
        if ts.isEmpty then (g, none, #[])
        else (g.proliferateTarget ctx.controller ts (sourceId := ctx.sourceId), none, #[])
      | none =>
        match (EvalExpr.evalPlayer g env whoExpr)[0]? with
        | some p =>
          ((g.change (.pending (.chooseProliferate p times))).logMsg
            s!"{(g.player p).name} proliferates {times} time(s)", none, #[])
        | none => (g, none, #[])
  | .temptWithRing whoExpr =>
    ((EvalExpr.evalPlayer g env whoExpr).foldl (fun g p => g.temptWithTheRing p) g, none, #[])
  | .explore objsExpr =>
    let live := resolveLiveObjects g env objsExpr
    if live.isEmpty then
      -- CR 701.44c: if the exploring permanent left the battlefield, still explore using LKI!
      (execExploreOne g ctx none, none, #[])
    else
      (live.foldl (fun g o => execExploreOne g ctx (some o)) g, none, #[])
  | .amass whoExpr subtype amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    ((EvalExpr.evalPlayer g env whoExpr).foldl (fun g p => g.amass p subtype n (cause := some cause)) g, none, #[])
  | .connive objsExpr =>
    let live := (resolveLiveObjects g env objsExpr).filter (·.isOnBattlefield)
    if live.isEmpty && objsExpr == .triggerSubject then
      -- CR 701.50a: if the conniving creature left the battlefield, its last-known controller still draws and discards.
      match ctx.triggerSubjectId with
      | some sid => (g.applyConnive ctx.controller (some sid), none, #[])
      | none => (g, none, #[])
    else
      (live.foldl (fun g o => g.applyConnive ((g.controllerOf o).getD ctx.controller) (some o.id)) g, none, #[])
  | .empowerPlaneswalker _ amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    (g.empowerJace ctx.controller n (cause := some cause), none, #[])
  | .setStatus whoExpr kind cond? =>
    let ok := cond?.all (EvalExpr.evalCondition g env)
    if !ok then (g, none, #[])
    else
      let pids := EvalExpr.evalPlayer g env whoExpr
      let g := pids.foldl (fun g p =>
        if !g.stillInGame p then g
        else
          match kind with
          | .monarch =>
            if (g.player p).isMonarch then g
            else
              let prev := g.players.find? (·.isMonarch) |>.map (·.id)
              (g.record (GameEvent.becameMonarch g.turnNumber p prev (cause := some cause))).logMsg
                s!"{(g.player p).name} becomes the monarch"
          | .designation .citysBlessing =>
            g.grantDesignationIfNeeded p (·.citysBlessing) (fun _ _ => true) .citysBlessing "gets the city's blessing"
          | .designation .enduringStory =>
            g.grantDesignationIfNeeded p (·.enduringStory) (fun _ _ => true) .enduringStory "has an enduring story"
          | .winGame =>
            -- CR 104.2b / 810.8b: a player or Two-Headed Giant team can't win while
            -- an opponent controls an `opponentsCantWin` effect on `.battlefield` or `.command`.
            let teamCantWin :=
              g.playerCantWin p ||
                g.livingPlayers.any (fun pl => g.areTeammates p pl.id && g.playerCantWin pl.id)
            if g.over || !g.stillInGame p || teamCantWin then g
            else
              let mates := g.livingPlayers.filter (fun pl => pl.id != p && g.areTeammates p pl.id)
              let msg := g.formatWinMessage (#[p] ++ mates.map (·.id))
              (g.record (GameEvent.gameEnded g.turnNumber (.won p) (cause := some cause))).logMsg msg
          | .loseGame =>
            -- CR 104.3a: a player instructed to lose the game loses unless shielded by cantLoseGame.
            let hasCantLose (g : Game) (pid : PlayerId) : Bool :=
              g.objects.any fun o =>
                (o.isOnBattlefield || o.zone == .command) &&
                  let srcCtrl := (g.controllerOf o).getD o.owner
                  g.stillInGame srcCtrl &&
                    let env' : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
                    (g.staticAbilities o).any fun ab =>
                      ab.anyRule fun cond? r =>
                        match r with
                        | .player (.cantLoseGame who) =>
                          cond?.all (EvalExpr.evalCondition g env') &&
                            EvalExpr.matchesPlayerFilter g env' who pid
                        | _ => false
            let shielded :=
              hasCantLose g p ||
                g.livingPlayers.any (fun mate => g.areTeammates p mate.id && hasCantLose g mate.id)
            if g.over || !g.stillInGame p || shielded then g
            else
              (g.record (GameEvent.playerLost g.turnNumber p .effect (cause := some cause))).logMsg
                s!"{(g.player p).name} loses the game") g
      (g, none, #[])
  | .discover whoExpr amtExpr =>
    -- CR 701.57a: Exile cards from the top of your library until you exile a nonland card
    -- with mana value N or less. Cast it without paying its mana cost or put it into your hand.
    -- Put the rest on the bottom in a random order.
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    match (EvalExpr.evalPlayer g env whoExpr)[0]? with
    | none => (g, none, #[])
    | some p => execDiscoverLoop g p n #[] cause
  | .choose whoExpr kind =>
    let chooser := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
    match kind with
    | .creatureType =>
      let bfTypes := g.battlefieldCreatureTypes
      if bfTypes.isEmpty then
        (g.logMsg s!"{(g.player chooser).name} has no creature type to choose", none, #[])
      else
        let pref := g.chooseCreatureTypeFor chooser
        let types := if bfTypes.contains pref then #[pref] ++ bfTypes.filter (· != pref) else bfTypes
        (g.beginResolutionChoice chooser (.chooseOption (.subtype types true "choose a creature type"))
          s!"{(g.player chooser).name} chooses a creature type", none, #[])
    | .oddOrEven =>
      (g.beginResolutionChoice chooser (.chooseOption (.parity "choose even (0) or odd (1)"))
        s!"{(g.player chooser).name} chooses odd or even", none, #[])
    | .keyword options =>
      match ctx.sourceId.bind g.findObject? with
      | some o =>
        if o.isOnBattlefield && !options.isEmpty then
          (g.beginChooseKeyword chooser o.id options, none, #[])
        else (g, none, #[])
      | none => (g, none, #[])
    | .playerWithMostLife =>
      let tied := g.playersWithMostLife
      match tied.toList with
      | [] => (g, none, #[])
      | [pid] => (g, some { players := #[pid], succeeded := true }, #[])
      | _ =>
        let reqObj? := (resolveLiveObjects g env (.target 0))[0]?.map (·.id)
        (g.beginResolutionChoice chooser
          (.chooseOption (.player tied reqObj? "choose a player with the most life"))
          s!"{(g.player chooser).name} chooses a player with the most life", none, #[])
    | .color =>
      (g.beginResolutionChoice chooser
        (.chooseOption (.color 0 none "choose a color: 0 white, 1 blue, 2 black, 3 red, 4 green"))
        s!"{(g.player chooser).name} chooses a color", none, #[])

end Game
end Mtg.Engine
