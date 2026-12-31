import Mtg.Engine.Game.Turns

/-!
# Opening hands and mulligans (CR 103.5)

The London mulligan including the free first mulligan in multiplayer and
Brawl (CR 103.5c), opening-hand actions, mulligan rounds, and bottoming
cards.
-/

namespace Mtg.Engine
namespace Game

/-- True while players are still keeping or taking mulligans (CR 103.5). -/
def openingHandsPending (g : Game) : Bool :=
  match g.pending with
  | .declareMulligan _ => true
  | .putOnBottom _ _ =>
    !g.mulliganToBottom.isEmpty || !g.mulliganToDeclare.isEmpty
  | _ => false

/-- Players who have not yet kept an opening hand, in turn order from the
starting player (CR 103.5). -/
def playersStillDecidingMulligan (g : Game) : Array PlayerId :=
  g.playersInOrderFrom g.startingPlayer (fun pl => g.stillInGame pl.id && !pl.keptOpeningHand)

def promptMulligan (g : Game) (p : PlayerId) : Game :=
  g.change (.pending (.declareMulligan p))
    |>.logMsg s!"{g.playerName p} may keep or take a mulligan (CR 103.5)"

/-- CR 103.5c / 903.12g: the first mulligan does not count in a multiplayer
game or in any Brawl game. -/
def freeFirstMulligan (g : Game) : Bool :=
  g.isMultiplayer || g.brawl

/-- Mulligans that count toward bottoming and the zero-card limit
(CR 103.5, 103.5c). -/
def countedMulligans (g : Game) (p : PlayerId) : Nat :=
  let n := ((g.findPlayer? p).map (·.mulligansTaken)).getD 0
  if g.freeFirstMulligan then n - 1 else n

def promptBottom (g : Game) (p : PlayerId) : Game :=
  let n := g.countedMulligans p
  let cards := if n == 1 then "1 card" else s!"{n} cards"
  g.change (.pending (.putOnBottom p n))
    |>.logMsg s!"{g.playerName p} puts {cards} on the bottom of their library (CR 103.5)"

/-- Opening-hand battlefield-placement specification `(notStartingPlayer, withCounter?, exileCardFromHand)`
on `o` (CR 103.6, e.g. Quicksilver, Gemstone Caverns). -/
def openingBeginSpec? (g : Game) (o : GameObject) : Option (Bool × Option CounterKind × Bool) :=
  (g.staticAbilities o).findSome? fun ab =>
    match ab with
    | .ruleModifying _ rule =>
      rule.flatten.findSome? fun
        | .play (.mayBeginOnBattlefield notStarting withCounter? exileHand) =>
          some (notStarting, withCounter?, exileHand)
        | _ => none
    | _ => none

/-- Opening-hand reveal-for-first-upkeep specification `(lookCount, keepTopCount)`
on `o` (CR 103.6, e.g. Devourer of Destiny). -/
def openingRevealUpkeepSpec? (g : Game) (o : GameObject) : Option (Nat × Nat) :=
  (g.staticAbilities o).findSome? fun ab =>
    match ab with
    | .ruleModifying _ rule =>
      rule.flatten.findSome? fun
        | .play (.mayRevealOpeningHandUpkeepLook lookCount keepTopCount) =>
          some (lookCount, keepTopCount)
        | _ => none
    | _ => none

/-- Cards that may begin the game on the battlefield from an opening hand
(CR 103.6, e.g. Quicksilver, Gemstone Caverns). -/
def beginsOnBattlefieldFromOpeningHand (g : Game) (o : GameObject) : Bool :=
  (g.openingBeginSpec? o).isSome

/-- Opening-hand cards that may begin the game on the battlefield or be revealed from an
opening hand for a first-upkeep delayed trigger, starting player first (CR 103.6). Cards
requiring `"you're not the starting player"` are skipped for `g.startingPlayer`. -/
def openingBeginCandidates (g : Game) : Array ObjectId :=
  Id.run do
    let mut ids : Array ObjectId := #[]
    for pid in g.playersInOrderFrom g.startingPlayer (fun pl => g.stillInGame pl.id) do
      for id in ((g.findPlayer? pid).map (·.hand)).getD #[] do
        match g.findObject? id with
        | some o =>
          match g.openingBeginSpec? o with
          | some (notStarting, _, _) =>
            if !notStarting || pid != g.startingPlayer then
              ids := ids.push id
          | none =>
            if (g.openingRevealUpkeepSpec? o).isSome then
              ids := ids.push id
        | none => pure ()
    return ids

/-- CR 727.1 (`Karn Liberated`): Put cards kept in exile onto the battlefield simultaneously
under their paired controllers against the shared pre-entry battlefield (`preBattlefield`)
after the restarted game's pregame procedure and before Turn 1 begins (CR 614.12 / 727.5).
Pass 1 evaluates all as-enters choices and moves every kept card onto the battlefield against
`preBf`; Pass 2 logs each entry and fires `afterPermanentEnters` once all have entered.
When invoked with empty `entries` and empty `entered` (chained after the entry batch closes),
starts Turn 1 of the restarted game. -/
def continuePostRestartEnterWith (g : Game) (drain : TrampolineDrain)
    (entries : Array (ObjectId × PlayerId))
    (entered : Array (ObjectId × PlayerId) := #[])
    (preBattlefield : Option (Array GameObject) := none) : Game := Id.run do
  let isPaused (gCur : Game) : Bool := gCur.sbaPaused || gCur.pending != .none
  if isPaused g then
    return g.chainWork (.continuePostRestartEnter entries entered preBattlefield)
  if entries.isEmpty && entered.isEmpty then
    return g.logMsg s!"{g.playerName g.startingPlayer} takes the first turn"
      |>.beginTurnWith drain
  let preBf := preBattlefield.getD g.battlefield
  let mut g := g
  let mut enteredAcc := entered
  for i in [0:entries.size] do
    let some (cid, ctrl) := entries[i]? | continue
    match g.findObject? cid with
    | none => pure ()
    | some o =>
      if o.zone == .exile && g.stillInGame ctrl then
        -- CR 727.5 / 302.6: Permanents put onto the battlefield by a restarted game enter
        -- before Turn 1 begins, so the starting player (and their teammates) already control
        -- them continuously from the start of Turn 1 and they do not have summoning sickness.
        let sick := !(ctrl == g.startingPlayer || g.areTeammates ctrl g.startingPlayer)
        let coIds := (entries.extract i entries.size).map Prod.fst
        let (g', _) := g.putOntoBattlefield cid ctrl
          (summoningSick := sick)
          (preBattlefield := some preBf)
          (verb := some .put) (actor := some ctrl)
          (cause := some (.oneShotEffect none none (some ctrl)))
          (coEnteringIds := coIds)
        g := g'
        enteredAcc := enteredAcc.push (cid, ctrl)
        if isPaused g then
          let rem := entries.extract (i + 1) entries.size
          return g.chainWork (.continuePostRestartEnter rem enteredAcc (some preBf))
  for j in [0:enteredAcc.size] do
    let some (fromId, ctrl) := enteredAcc[j]? | continue
    if let some enteredObj := g.followMovedToZone? fromId (· == .battlefield) then
      if enteredObj.isOnBattlefield then
        g := (g.logMsg s!"{g.name enteredObj} enters the battlefield under {g.playerName ctrl}'s control").afterPermanentEnters enteredObj
        if isPaused g then
          let remEntered := enteredAcc.extract (j + 1) enteredAcc.size
          return g.chainWork (.continuePostRestartEnter #[] remEntered (some preBf))
  return g

/-- Ask about the next “you may begin the game with this on the battlefield”
card, or start the first turn when that was why the game was waiting. -/
def continueOpeningBeginWith (g : Game) (drain : TrampolineDrain) (rest : Array ObjectId) : Game :=
  if h0 : 0 < rest.size then
    let firstId := rest[0]'h0
    match g.findObject? firstId with
    | some o =>
      if !g.stillInGame o.owner || o.zone != .hand o.owner then
        g.continueOpeningBeginWith drain (rest.extract 1 rest.size)
      else
        match g.openingRevealUpkeepSpec? o with
        | some (lookCount, keepTopCount) =>
          g.change (.pending (.resolutionChoice o.owner
            (.chooseBool s!"may reveal {g.name o} from your opening hand ({rest.size} left): accept, or decline"
              (defaultAns := .decline) (kind := .revealOpeningHandUpkeepLook rest lookCount keepTopCount))))
            |>.logMsg s!"{g.playerName o.owner} may reveal {g.name o} from their opening hand"
        | none =>
          g.change (.pending (.resolutionChoice o.owner
            (.chooseBool s!"may begin the game with it on the battlefield ({rest.size} left): accept, or decline"
              (defaultAns := .decline) (kind := .beginOnBattlefield rest))))
            |>.logMsg s!"{g.playerName o.owner} may begin the game with {g.name o} on the battlefield"
    | none => g.continueOpeningBeginWith drain (rest.extract 1 rest.size)
  else
    if g.awaitingOpeningBegin then
      let sp := if g.stillInGame g.startingPlayer then g.startingPlayer else g.nextLiving g.startingPlayer
      let g :=
        if sp != g.startingPlayer then
          g.changes #[.awaitingOpeningBegin false, .startingPlayer sp, .priority sp]
        else
          g.change (.awaitingOpeningBegin false)
      if !g.postRestartEnter.isEmpty then
        let entries := g.postRestartEnter
        let g := g.change .clearPostRestartEnter
        let g1 := g.withBatch none fun g => g.continuePostRestartEnterWith drain entries
        if g1.sbaPaused || g1.pending != .none then
          g1.chainWork (.continuePostRestartEnter #[] #[] none)
        else
          g1.logMsg s!"{g1.playerName g1.startingPlayer} takes the first turn"
            |>.beginTurnWith drain
      else
        g.logMsg s!"{g.playerName g.startingPlayer} takes the first turn"
          |>.beginTurnWith drain
    else g
termination_by rest.size
decreasing_by all_goals (simp only [Array.size_extract]; omega)

/-- Prompt `exileOwner?` to exile a card from their hand as instructed by a
CR 103.6 opening-hand action after CR 103.6a battlefield placement (e.g.
Gemstone Caverns: "If you do, exile a card from your hand"; skipping under
CR 609.3 if the hand is already empty), or advance directly to
`continueOpeningBeginWith drain remainingIds`. -/
def continueOpeningBeginOrExileWith (g : Game) (drain : TrampolineDrain)
    (remainingIds : Array ObjectId) (exileOwner? : Option PlayerId := none) : Game :=
  match exileOwner? with
  | some owner =>
    let hand := ((g.findPlayer? owner).map (·.hand)).getD #[]
    if g.stillInGame owner && !hand.isEmpty then
      g.change (.pending (.resolutionChoice owner (.chooseObjects {
        candidates := hand
        prompt := "choose a card from your hand to exile"
        policy := .range 1 1
        defaultPick := .first 1
        action := .openingBeginExileHand remainingIds
      })))
        |>.logMsg s!"{g.playerName owner} must exile a card from their hand"
    else
      g.continueOpeningBeginWith drain remainingIds
  | none =>
    g.continueOpeningBeginWith drain remainingIds

/-- Finish putting an opening-hand card onto the battlefield (`fromId`), then
exile a card from hand if required (`exileOwner?`) and advance to
`continueOpeningBeginWith drain remainingIds` (CR 103.6 / MSH 84). -/
def finishBeginOnBattlefieldWith (g : Game) (drain : TrampolineDrain) (fromId : ObjectId)
    (remainingIds : Array ObjectId) (exileOwner? : Option PlayerId := none) : Game :=
  let (g, entered) :=
    match g.followMovedToZone? fromId (· == Zone.battlefield) with
    | some newObj =>
      if newObj.isOnBattlefield then
        ((g.logMsg s!"{g.name newObj} begins the game on the battlefield").afterPermanentEnters newObj, true)
      else (g, false)
    | none => (g, false)
  let effExileOwner? := if entered then exileOwner? else none
  if let .chooseReplacement .. := g.pending then
    g.chainWork (.finishPostStep (.continueOpeningBegin remainingIds effExileOwner?))
  else
    g.continueOpeningBeginOrExileWith drain remainingIds effExileOwner?

/-- After mulligans, the starting player takes opening-hand actions first,
then each other player in turn order (MSH 84). -/
def applyOpeningHandActionsWith (g : Game) (drain : TrampolineDrain) : Game :=
  g.continueOpeningBeginWith drain g.openingBeginCandidates

/-- After every remaining player has kept, opening-hand actions resolve,
then the starting player takes their first turn (CR 103.8 / MSH 84). -/
def finishOpeningHandsWith (g : Game) (drain : TrampolineDrain) : Game :=
  let g := g.changes #[
    .pending .none,
    .mulliganToDeclare #[],
    .willMulligan #[],
    .mulliganToBottom #[],
    .awaitingOpeningBegin true ]
  g.applyOpeningHandActionsWith drain

/-- Start (or restart) a CR 103.5 round: eligible players declare in turn
order. When nobody remains, the game begins. -/
def beginMulliganRoundWith (g : Game) (drain : TrampolineDrain) : Game :=
  if g.over then g
  else
    let remaining := g.playersStillDecidingMulligan
    match remaining[0]? with
    | none =>
      g.finishOpeningHandsWith drain
    | some firstP =>
      promptMulligan
        (g.changes #[
          .mulliganToDeclare remaining,
          .willMulligan #[],
          .mulliganToBottom #[] ])
        firstP

/-- Shuffle the cards in `p`'s hand back into their library (CR 103.5). -/
def returnHandToLibrary (g : Game) (p : PlayerId) : Game :=
  let ids := ((g.findPlayer? p).map (·.hand)).getD #[]
  if ids.isEmpty then g
  else
    g.withBatch (some (.gameRule .mulligan)) fun g =>
      Id.run do
        let mut g := g
        for id in ids do
          let (g', _) := g.move id (.library p) (cause := some (.gameRule .mulligan))
          g := g'
        return g

/-- A player may mulligan until that mulligan would leave a zero-card opening
hand, after which they may not take further mulligans (CR 103.5). The first
mulligan in multiplayer or Brawl does not count toward that limit (CR 103.5c). -/
def canTakeMulligan (g : Game) (p : PlayerId) : Bool :=
  match g.findPlayer? p with
  | none => false
  | some pl => !g.over && !pl.keptOpeningHand && g.countedMulligans p < pl.startingHandSize

/-- Perform one already-declared mulligan: shuffle, then draw a new starting
hand (CR 103.5). Bottoming is a later choice. -/
def executeOneMulligan (g : Game) (p : PlayerId) : Game :=
  match g.findPlayer? p with
  | none => g
  | some pl =>
    let n := pl.mulligansTaken + 1
    let size := pl.startingHandSize
    let g := g.changePlayer p (.mulligansTaken n)
    let g := g.logMsg s!"{g.playerName p} takes a mulligan ({n})"
    let g := g.returnHandToLibrary p
    let g := (g.change (.pregameRandom (.mulliganDraw p size))).shuffleLibrary p
    match g.pendingRandom? with
    | some _ => g
    | none =>
      (g.change (.pregameRandom .none)).draw p size (cause := some (.gameRule .mulligan))

/-- Players whose first mulligan is free put no cards on the bottom
(CR 103.5c). -/
def skipFreeMulliganBottoms (g : Game) : Game :=
  Id.run do
    let mut g := g
    let mut need : Array PlayerId := #[]
    for p in g.mulliganToBottom do
      if g.stillInGame p then
        if g.countedMulligans p == 0 then
          g := g.logMsg
            s!"{g.playerName p} puts no cards on the bottom of their library (CR 103.5c)"
        else
          need := need.push p
    return g.change (.mulliganToBottom need)

/-- Take remaining declared mulligans, pausing if `--norandom` needs a
library order. `mulliganToBottom` is the original simultaneous group. -/
partial def executeMulliganQueueWith (g : Game) (drain : TrampolineDrain) (rest : Array PlayerId) : Game :=
  match rest[0]? with
  | none =>
    let g := g.skipFreeMulliganBottoms
    match g.mulliganToBottom[0]? with
    | none => g.beginMulliganRoundWith drain
    | some firstP => promptBottom g firstP
  | some p =>
    let more := rest.extract 1 rest.size
    if !g.stillInGame p then
      executeMulliganQueueWith g drain more
    else
      let g := g.executeOneMulligan p
      match g.pendingRandom? with
      | some _ =>
        g.change (.pregameRandom (.mulliganQueue p more))
      | none =>
        executeMulliganQueueWith g drain more

/-- After every remaining player has declared, those who chose to mulligan
do so at the same time (CR 103.5). -/
def resolveDeclaredMulligansWith (g : Game) (drain : TrampolineDrain) : Game :=
  if g.willMulligan.isEmpty then
    g.beginMulliganRoundWith drain
  else
    let order := g.playersStillDecidingMulligan.filter (fun p => g.willMulligan.contains p)
    let g := g.logMsg
      "Players who chose to mulligan do so at the same time (CR 103.5)"
    if order.isEmpty then
      g.beginMulliganRoundWith drain
    else
      let g := g.changes #[.pending .none, .willMulligan #[], .mulliganToBottom order]
      executeMulliganQueueWith g drain order

/-- Remove `who` from a sequential CR 103.5 queue, then finish or prompt the
next player. -/
def advancePlayerQueue (g : Game) (who : PlayerId) (queue : Array PlayerId)
    (store : Game → Array PlayerId → Game) (whenEmpty : Game → Game)
    (prompt : Game → PlayerId → Game) : Game :=
  if g.over then g
  else
    let rest := queue.filter (fun q => q != who && g.stillInGame q)
    let g := store g rest
    match rest[0]? with
    | none => whenEmpty g
    | some firstP => prompt g firstP

/-- After `who` has declared keep or mulligan, the next declarer in this round
acts. When the round's declarations are complete, pending mulligans are taken
together. -/
def afterDeclarationWith (g : Game) (drain : TrampolineDrain) (who : PlayerId) : Game :=
  g.advancePlayerQueue who g.mulliganToDeclare
    (fun g rest => g.change (.mulliganToDeclare rest))
    (·.resolveDeclaredMulligansWith drain) (·.promptMulligan)

/-- After `who` has put cards on the bottom, the next such player acts, or a
new declaration round begins. -/
def afterBottomWith (g : Game) (drain : TrampolineDrain) (who : PlayerId) : Game :=
  g.advancePlayerQueue who g.mulliganToBottom
    (fun g rest => g.change (.mulliganToBottom rest))
    (·.beginMulliganRoundWith drain) (·.promptBottom)

/-- Draw each living player's opening hand and start the CR 103.5 mulligan round. -/
def drawOpeningHandsAndBeginMulligansWith (g : Game) (drain : TrampolineDrain) : Game :=
  Id.run do
    let mut g := g.changes #[.pregameRandom .none, .pending .none]
    for pl in g.players do
      if g.stillInGame pl.id then
        let handSz := ((g.findPlayer? pl.id).map (·.startingHandSize)).getD pl.startingHandSize
        g := g.draw pl.id handSz
          (cause := some (.gameRule .openingHandDraw))
    return g.beginMulliganRoundWith drain

/-- Commanders in the command zone whose owner must choose a color before the game begins
(`RulebreakerSpec.chooseCommanderColor`, e.g. *Clara Oswald*, CR 105.4 / 903.4b / 903.6),
ordered in turn order from `g.startingPlayer`. -/
def pregameCommanderColorCandidates (g : Game) : Array ObjectId :=
  Id.run do
    let mut ids : Array ObjectId := #[]
    for pid in g.playersInOrderFrom g.startingPlayer (fun pl => g.stillInGame pl.id) do
      for o in g.zoneObjects .command do
        if o.isCommander && o.owner == pid &&
            o.printed.rulebreaker? == some .chooseCommanderColor then
          ids := ids.push o.id
    return ids

/-- Fueled total loop for CR 105.4 / 903.4b pre-game commander color choices:
prompt the owner of the next eligible commander in `rest` (before opening hands are drawn),
or draw opening hands and begin the CR 103.5 mulligan round once all choices are complete. -/
def continuePregameCommanderColorsFuelWith (g : Game) (drain : TrampolineDrain)
    (rest : Array ObjectId) : Nat → Game
  | 0 => g.drawOpeningHandsAndBeginMulligansWith drain
  | fuel + 1 =>
    match rest[0]? with
    | none => g.drawOpeningHandsAndBeginMulligansWith drain
    | some cmdId =>
      let more := rest.extract 1 rest.size
      match g.findObject? cmdId with
      | some o =>
        if !g.stillInGame o.owner || !o.isCommander || o.zone != .command ||
            o.printed.rulebreaker? != some .chooseCommanderColor then
          continuePregameCommanderColorsFuelWith g drain more fuel
        else
          g.changes #[
            .pregameRandom .none,
            .pending (.resolutionChoice o.owner
              (.chooseOption (.chooseCommanderColor cmdId more))) ]
            |>.logMsg s!"{g.playerName o.owner} must choose a color for {g.name o} before the game begins (CR 105.4)"
      | none =>
        continuePregameCommanderColorsFuelWith g drain more fuel

/-- Prompt for the next pre-game commander color choice (CR 105.4 / 903.4b), or draw
opening hands and begin the CR 103.5 mulligan round when none remain. -/
def continuePregameCommanderColorsWith (g : Game) (drain : TrampolineDrain)
    (rest : Array ObjectId) : Game :=
  continuePregameCommanderColorsFuelWith g drain rest (rest.size + 1)

/-- Start pre-game commander color choices after opening shuffles and before opening hands
are drawn (CR 103.2 / 105.4 / 903.4b). -/
def beginPregameCommanderColorsWith (g : Game) (drain : TrampolineDrain) : Game :=
  g.continuePregameCommanderColorsWith drain g.pregameCommanderColorCandidates

end Game
end Mtg.Engine
