import Mtg.Engine.Game.Layers.Layer13
import Mtg.Engine.Game.Event.CastQueries

/-!
# Layer-1–5 Static AST, LKI & Copy-Modification Helpers (`Game.Layers.LkiHelpers`)

Recursion-safe Layer-1–5 keyword/P/T AST predicates (`predMentionsKeyword`,
`objFilterReadsPT`), departed linked-exile/attachment queries, LKI `EventObject`
materialization (`lkiEventObjectAsGameObject`), shared face CDA evaluation
(`FaceCdaBase`, `faceCdaBase`), and `applyGrantedAbility` / `applyCopyModification`,
compiling in three-way parallel with `Layers.Layer4` and `Layers.EffectQueries`.
-/

namespace Mtg.Engine
namespace Game

/-- Defending player of an attacking status `s`: the player directly attacked,
the controller of the planeswalker being attacked, or the protector of the battle
being attacked (falling back to its controller if unset) (CR 310.9d / 506.2 / 506.4c / 508.5). -/
def defendingPlayerOfStatus (g : Game) (s : Status) : Option PlayerId :=
  match s.attackingTarget with
  | some (.player p) => some p
  | some (.planeswalker pw) =>
    match g.findLiveSourceObject? pw with
    | some o => some ((g.controllerOf o).getD o.owner)
    | none =>
      match GameEvent.lastKnownBefore? g.events pw with
      | some o => some (o.controller.getD o.owner)
      | none => none
  | some (.battle bid) =>
    match g.findLiveSourceObject? bid with
    | some o => some ((o.status.protector.orElse (fun _ => g.controllerOf o)).getD o.owner)
    | none =>
      match GameEvent.lastKnownBefore? g.events bid with
      | some o => some ((o.protector.orElse (fun _ => o.controller)).getD o.owner)
      | none => none
  | none => none

/-- Player being attacked this combat (CR 508.1). Taken from an attacking
creature's `attackingTarget`, or the next opponent if none is recorded. -/
def defendingPlayer (g : Game) : PlayerId :=
  match g.blockersQueue[0]? with
  | some p => p
  | none =>
    match g.battlefield.findSome? (fun o =>
      if o.status.attacking then
        let ctrl := (g.controllerOf o).getD g.activePlayer
        (g.defendingPlayerOfStatus o.status).filter (g.isLivingOpponentOf ctrl ·)
      else none) with
    | some p => p
    | none => g.opponent g.activePlayer

/-- Defending player of an attacking object `o` (CR 506.2 / 506.4c), falling
back to `g.defendingPlayer`. -/
def defendingPlayerOf (g : Game) (o : GameObject) : PlayerId :=
  (g.defendingPlayerOfStatus o.status).getD g.defendingPlayer

/-- Distinct players being attacked, in APNAP order (CR 508.1 / 101.4 / 810.7). -/
def defendingPlayers (g : Game) : Array PlayerId :=
  let attacked :=
    g.battlefield.filterMap (fun o =>
      if o.status.attacking then
        let ctrl := (g.controllerOf o).getD g.activePlayer
        (g.defendingPlayerOfStatus o.status).filter (g.isLivingOpponentOf ctrl ·)
      else none)
  let n := g.players.size
  Id.run do
    let mut acc : Array PlayerId := #[]
    for k in [0:n] do
      let q : PlayerId := ⟨(g.activePlayer.idx + k) % n⟩
      if q != g.activePlayer && g.stillInGame q && attacked.contains q then
        acc := acc.push q
    return acc

/-! ### Layer-1–5 Recursion-Safe Static Expression Helpers (CR 604 / 613) -/

/-- Resolve source-bound protection keywords (`.protection .chosenCardType`,
`.protection (.color .chosenOnSource)`, `.protection (.subtype .chosenOnSource)`)
concretely against `src.status` in Layer 6 (CR 613.1f / 702.16). When `dropUnchosen`
is `true` (static grants from a grantor permanent), unchosen protection entries are
omitted so they never leak onto the recipient's own `status`. -/
def resolveProtectionKeywords (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool := true) (cmdId? : Option ColorSet := none) : Array KeywordAbility :=
  ks.foldl (fun acc k =>
    match k with
    | .protection .chosenCardType =>
      match src.status.chosenCardType with
      | some t => acc.push (.protection (.cardType t))
      | none => if dropUnchosen then acc else acc.push (.protection .chosenCardType)
    | .protection (.color .chosenOnSource) =>
      match src.status.chosenColor with
      | some c => acc.push (.protection (.color (.literal c)))
      | none => if dropUnchosen then acc else acc.push (.protection (.color .chosenOnSource))
    | .protection (.subtype .chosenOnSource) =>
      match src.status.chosenCreatureType with
      | some ty => acc.push (.protection (.subtype (.literal ty)))
      | none => if dropUnchosen then acc else acc.push (.protection (.subtype .chosenOnSource))
    | .protection .notInCommanderIdentity =>
      match cmdId? with
      | some cmdCI =>
        Color.all.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) acc
      | none => if dropUnchosen then acc else acc.push (.protection .notInCommanderIdentity)
    | .hexproof (some (.color .chosenOnSource)) =>
      match src.status.chosenColor with
      | some c => acc.push (.hexproof (some (.color (.literal c))))
      | none => if dropUnchosen then acc else acc.push (.hexproof (some (.color .chosenOnSource)))
    | .hexproof (some (.subtype .chosenOnSource)) =>
      match src.status.chosenCreatureType with
      | some ty => acc.push (.hexproof (some (.subtype (.literal ty))))
      | none => if dropUnchosen then acc else acc.push (.hexproof (some (.subtype .chosenOnSource)))
    | other => acc.push other) #[]

/-- CR 122.1b keyword abilities granted by counters currently on `o`.
Cumulative keyword counters (e.g. exalted, CR 702.83b) contribute one instance per counter. -/
def keywordCounterAbilities (o : GameObject) : Array KeywordAbility :=
  if o.status.counters.isEmpty then #[]
  else
    CounterKind.keywordCounters.foldl (fun acc (k, kw) =>
      let cnt := o.status.counterCount k
      if cnt > 0 then
        let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
        KeywordAbility.merge acc kwArr
      else acc) #[]

/-- Printed keywords (after Layer 3 text changes) plus CR 122.1b keyword counters on `o`.
Used only as a recursion-safe fallback when Layer 6 peer fuel reaches 0. -/
def baseKeywordsWithCounters (g : Game) (o : GameObject) : Array KeywordAbility :=
  if o.isLkiSnapshot then resolveProtectionKeywords o o.printed.keywords (dropUnchosen := false)
  else if isFaceDownMasked o then keywordCounterAbilities o
  else
    let bc := g.baseCard o
    let oTcs := g.evalLayer3 o
    let rawKw :=
      if oTcs.isEmpty then bc.keywords
      else HasTextChange.applyTextChanges oTcs bc.keywords
    let printedKw := resolveProtectionKeywords o rawKw (dropUnchosen := false)
    KeywordAbility.merge printedKw (keywordCounterAbilities o)

private def mentionsKeywordFold : ExprFold Bool := {
  shortCircuit := id
  onObjectPred := fun p acc => acc || match p with | .hasKeyword _ => true | _ => false
}

def predMentionsKeyword (p : ObjectPred) : Bool :=
  mentionsKeywordFold.foldObjectPred false p

theorem predMentionsKeyword_hasType (t : CardType) :
    predMentionsKeyword (.hasType t) = false := by
  unfold predMentionsKeyword; rw [ExprFold.foldObjectPred.eq_def]; rfl

theorem predMentionsKeyword_hasSupertype (s : Supertype) :
    predMentionsKeyword (.hasSupertype s) = false := by
  unfold predMentionsKeyword; rw [ExprFold.foldObjectPred.eq_def]; rfl

theorem predMentionsKeyword_hasSubtype_literal (s : CardSubtype) :
    predMentionsKeyword (.hasSubtype (.literal s)) = false := by
  unfold predMentionsKeyword; rw [ExprFold.foldObjectPred.eq_def]; rfl

theorem predMentionsKeyword_isKind (k : ObjectCategory) :
    predMentionsKeyword (.isKind k) = false := by
  unfold predMentionsKeyword; rw [ExprFold.foldObjectPred.eq_def]; rfl

def playerPredMentionsKeyword (p : PlayerPred) : Bool :=
  mentionsKeywordFold.foldPlayerPred false p

def playerExprMentionsKeyword (p : PlayerExpr) : Bool :=
  mentionsKeywordFold.foldPlayerExpr false p

def objFilterMentionsKeyword (f : ObjectFilter) : Bool :=
  mentionsKeywordFold.foldObjectFilter false f

def condMentionsKeyword (c : Condition) : Bool :=
  mentionsKeywordFold.foldCondition false c

private def readsPTFold : ExprFold Bool := {
  shortCircuit := id
  onObjectPred := fun p acc => acc ||
    match p with
    | .stat .power _ _ | .stat .toughness _ _
    | .statParity .power _ | .statParity .toughness _
    | .greatestStatAmongControllers .power | .greatestStatAmongControllers .toughness => true
    | _ => false
  onObjectExpr := fun o acc => acc ||
    match o with
    | .extremum _ .power _ | .extremum _ .toughness _ => true
    | _ => false
  onValueExpr := fun v acc => acc ||
    match v with
    | .objectStat .power _ | .objectStat .toughness _
    | .aggregate _ (.stat .power) _ | .aggregate _ (.stat .toughness) _ => true
    | _ => false
}

def objFilterReadsPT (f : ObjectFilter) : Bool :=
  readsPTFold.foldObjectFilter false f

def valExprReadsPT (v : ValueExpr) : Bool :=
  readsPTFold.foldValueExpr false v

def condReadsPT (c : Condition) : Bool :=
  readsPTFold.foldCondition false c

private def departedLinkedExilesAux (g : Game) (sid : ObjectId) : Nat → Array ObjectId × Array ObjectId
  | 0 => (#[], #[])
  | fuel + 1 =>
    g.events.foldl (fun (lte, le) ev =>
      match ev.change with
      | .rules (.zone (.moved before after fromZone toZone ..)) =>
        if after.id == some sid then
          -- Mirror `ZoneReducers.materializeMovedObject`: a spell's `leaveTriggerExile`
          -- (e.g. behold-and-exile cast costs on the ECL Champion cycle, CR 607.2a)
          -- transfers from `.stack` onto the permanent entering `.battlefield`.
          if fromZone == .stack && toZone == .battlefield then
            match before.id with
            | some bid => ((departedLinkedExilesAux g bid fuel).1, #[])
            | none => (#[], #[])
          else (#[], #[])
        else (lte, le)
      | .rules (.zone (.created after _)) =>
        if after.id == some sid then (#[], #[]) else (lte, le)
      | .engine (.materializeObject obj _ _) =>
        if obj.id == sid then (obj.leaveTriggerExile, obj.linkedExile) else (lte, le)
      | .engine (.object id oc) =>
        if id != sid then (lte, le)
        else
          match oc with
          | .leaveTriggerExile v => (v, le)
          | .pushLeaveTriggerExile x => (lte.push x, le)
          | .linkedExile v => (lte, v)
          | .pushLinkedExile x => (lte, le.push x)
          | _ => (lte, le)
      | _ => (lte, le)) (#[], #[])

/-- Reconstruct `(leaveTriggerExile, linkedExile)` recorded on departed source
`sid` from `g.events` (CR 607.2a). -/
def departedLinkedExiles (g : Game) (sid : ObjectId) : Array ObjectId × Array ObjectId :=
  departedLinkedExilesAux g sid 2

/-- Linked-exile object ids (`leaveTriggerExile ++ linkedExile`) of `sid`,
consulting `g.events` LKI when `sid` has already left its zone (CR 607.2a). -/
def allLinkedExilesOf (g : Game) (sid : ObjectId) : Array ObjectId :=
  match g.findObject? sid with
  | some src => src.leaveTriggerExile ++ src.linkedExile
  | none =>
    let (lte, le) := g.departedLinkedExiles sid
    lte ++ le

/-- Reconstruct `linkedObjects` recorded on departed source `sid` from `g.events` (CR 607). -/
def departedLinkedObjects (g : Game) (sid : ObjectId) : Array ObjectId :=
  g.events.foldl (fun acc ev =>
    match ev.change with
    | .rules (.zone (.moved _ after ..)) =>
      if after.id == some sid then #[] else acc
    | .rules (.zone (.created after _)) =>
      if after.id == some sid then #[] else acc
    | .engine (.materializeObject obj _ _) =>
      if obj.id == sid then obj.linkedObjects else acc
    | .engine (.object id oc) =>
      if id != sid then acc
      else
        match oc with
        | .linkedObjects v => v
        | .pushLinkedObject x => if acc.contains x then acc else acc.push x
        | _ => acc
    | _ => acc) #[]

/-- Linked object ids (`linkedObjects`) of `sid`, consulting `g.events` LKI when
`sid` has already left its zone (CR 607). -/
def allLinkedObjectsOf (g : Game) (sid : ObjectId) : Array ObjectId :=
  match g.findObject? sid with
  | some src => src.linkedObjects
  | none => g.departedLinkedObjects sid

/-- Reconstruct `notedCreatureTypes` recorded on source `sid` from `g.events`
(CR 400.7 / 607), including types noted by resolving chapter abilities after the
Saga has already left the battlefield (e.g. *Long List of the Ents*). -/
def departedNotedCreatureTypes (g : Game) (sid : ObjectId) : Array CardSubtype :=
  g.events.foldl (fun acc ev =>
    match ev.change with
    | .rules (.zone (.moved _ after ..)) =>
      if after.id == some sid then #[] else acc
    | .rules (.zone (.created after _)) =>
      if after.id == some sid then #[] else acc
    | .engine (.materializeObject obj _ _) =>
      if obj.id == sid then obj.status.notedCreatureTypes else acc
    | .engine (.object id (.addNotedCreatureType sub)) =>
      if id == sid && !acc.contains sub then acc.push sub else acc
    | _ => acc) #[]

/-- Distinct opponents (including ones who later left the game) that `p` declared
at least one attacker directly against this turn (Battlefront / CR 508.1 / 800.4i).
Does not count opponents whose planeswalkers or battles were attacked instead of the player. -/
def opponentsAttackedThisTurn (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  let seen : Array PlayerId :=
    GameEvent.foldTurnRange g.events g.turnNumber #[] (fun acc e =>
      match e.change with
      | .rules (.combat (.attackersDeclared attackerP decls)) =>
        if attackerP != p then acc
        else
          decls.foldl (fun a (_, tgt) =>
            match tgt with
            | .player d =>
              if d != p && !g.areTeammates p d && !a.contains d then a.push d else a
            | _ => a) acc
      | _ => acc) lo hi
  seen.size

/-- Distinct opponents of `p` (including ones who later left the game, CR 800.4i)
who were dealt combat damage this turn (Tymna the Weaver). -/
def opponentsDealtCombatDamageThisTurn (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  let seen : Array PlayerId :=
    GameEvent.foldTurnRange g.events g.turnNumber #[] (fun acc e =>
      match e.change with
      | .rules (.damage (.dealt packets)) =>
        packets.foldl (fun a pkt =>
          match pkt.recipient with
          | .player d =>
            if pkt.combat && pkt.amount > 0 && d != p && !g.areTeammates p d && !a.contains d then
              a.push d
            else a
          | _ => a) acc
      | _ => acc) lo hi
  seen.size

/-- True when event `e` terminates the backward combat-phase scan used by
`opponentsAttackedThisCombat` (a turn mismatch or a combat-phase, beginning-of-combat,
or turn boundary). -/
def isMeleeCombatScanBoundary (turnNumber : Nat) (e : GameEvent) : Bool :=
  if e.turn != turnNumber then true
  else
    match e.change with
    | .rules (.turn (.phaseBegan .combat))
    | .rules (.turn (.phaseEnded .combat))
    | .rules (.turn (.stepBegan .beginningOfCombat _))
    | .rules (.turn (.turnBegan _ _)) => true
    | _ => false

/-- Accumulate distinct opponents directly attacked by `p` in one `attackersDeclared`
declaration array into `seen` (CR 702.121a Melee). Excludes self, teammates, and
non-player attack targets (planeswalkers and battles). -/
def collectDeclaredAttackedOpponents (g : Game) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (seen : Array PlayerId) : Array PlayerId :=
  decls.foldl (fun acc (_, tgt) =>
    match tgt with
    | .player d =>
      if d != p && !g.areTeammates p d && !acc.contains d then
        acc.push d
      else acc
    | _ => acc) seen

/-- Tail-recursive backward event scanner for `opponentsAttackedThisCombat` over
`g.events[0..n)`. -/
def opponentsAttackedThisCombatGo (g : Game) (p : PlayerId) :
    (n : Nat) → n ≤ g.events.size → Array PlayerId → Array PlayerId
  | 0, _, seen => seen
  | k + 1, hle, seen =>
    let hk : k < g.events.size := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hle
    let e := g.events[k]'hk
    if isMeleeCombatScanBoundary g.turnNumber e then seen
    else
      let seen' :=
        match e.change with
        | .rules (.combat (.attackersDeclared attackerP decls)) =>
          if attackerP == p then collectDeclaredAttackedOpponents g p decls seen else seen
        | _ => seen
      opponentsAttackedThisCombatGo g p k (Nat.le_of_lt hk) seen'

/-- Distinct opponents (including ones who later left the game) that `p` declared
at least one attacker directly against during the current combat phase (CR 702.121a Melee).
Does not count opponents whose planeswalkers or battles were attacked instead of the player. -/
def opponentsAttackedThisCombat (g : Game) (p : PlayerId) : Nat :=
  (opponentsAttackedThisCombatGo g p g.events.size (Nat.le_refl _) #[]).size

/-- True when `attacker` (or a teammate) declared at least one attacker directly
against `victim` during `attacker`'s most recent finished turn (CR 508.1 / 805.2).
Used by `Condition.playerAttackedYouLastTurn` and `Weathered Sentinels`. -/
def playerAttackedTargetDuringLastTurn (g : Game) (attacker victim : PlayerId) : Bool :=
  if attacker == victim || g.areTeammates attacker victim then false
  else Id.run do
    let skipCurTurn := g.isOnActiveTeam attacker
    let mut sawTurn1Began := false
    let mut inP :=
      (attacker == g.startingPlayer || g.areTeammates attacker g.startingPlayer) &&
        !(g.turnNumber == 1 && skipCurTurn)
    let mut attacked := false
    for e in g.currentGameEvents do
      if skipCurTurn && e.turn == g.turnNumber then
        break
      match e.change with
      | .rules (.turn (.turnBegan q _)) =>
        if e.turn == 1 then sawTurn1Began := true
        if q == attacker || g.areTeammates q attacker then
          inP := true
          attacked := false
        else
          inP := false
      | .rules (.turn (.departedTurnSkipped q)) =>
        if q == attacker || g.areTeammates q attacker then
          inP := false
          attacked := false
      | .rules (.combat (.attackersDeclared attackerP decls)) =>
        let activeForP :=
          inP || (e.turn == 1 && !sawTurn1Began &&
            (attackerP == attacker || g.areTeammates attackerP attacker))
        if activeForP && (attackerP == attacker || g.areTeammates attackerP attacker) then
          if decls.any (fun (_, tgt) => tgt == .player victim) then
            attacked := true
      | _ => pure ()
    return attacked

/-- True when `target` cast a spell (even if countered) or put a nontoken permanent
onto the battlefield (even if it left before turn end or entered under another player's
control; determined by who actually put it onto the battlefield per Gatherer rulings
15502–15503) during `target`'s most recent finished turn (*Arboria*). Returns `false`
if `target` has not yet completed a turn. -/
def playerCastOrPutNontokenDuringLastTurn (g : Game) (target : PlayerId) : Bool := Id.run do
  let skipCurTurn := g.isOnActiveTeam target
  let mut sawTurn1Began := false
  let mut inP :=
    (target == g.startingPlayer || g.areTeammates target g.startingPlayer) &&
      !(g.turnNumber == 1 && skipCurTurn)
  let mut didAction := false
  for e in g.currentGameEvents do
    if skipCurTurn && e.turn == g.turnNumber then
      break
    match e.change with
    | .rules (.turn (.turnBegan q _)) =>
      if e.turn == 1 then sawTurn1Began := true
      if q == target || g.areTeammates q target then
        inP := true
        didAction := false
      else
        inP := false
    | .rules (.turn (.departedTurnSkipped q)) =>
      if q == target || g.areTeammates q target then
        inP := false
        didAction := false
    | .rules (.cast (.spellCast _ caster _)) =>
      let activeForP :=
        inP || (e.turn == 1 && !sawTurn1Began &&
          (target == g.startingPlayer || g.areTeammates target g.startingPlayer))
      if activeForP && caster == target then
        didAction := true
    | .rules (.zone (.moved before after fromZ .battlefield _ actor? _ _ isTok)) =>
      if !isTok && !before.token && !after.token && fromZ != .battlefield then
        let activeForP :=
          inP || (e.turn == 1 && !sawTurn1Began &&
            (target == g.startingPlayer || g.areTeammates target g.startingPlayer))
        if activeForP then
          let putter? : Option PlayerId :=
            actor?.orElse fun _ =>
              (e.cause?.bind EventCause.actor?).orElse fun _ =>
                after.controller.orElse fun _ => before.controller.orElse fun _ => some before.owner
          if putter? == some target then
            didAction := true
    | _ => pure ()
  return didAction

/-- Living players in turn order from `start` who satisfy `eligible`
(respecting `g.turnOrderReversed`, CR 101.4 / 800.4 / Temple of Atropos). -/
def playersInOrderFrom (g : Game) (start : PlayerId) (eligible : Player → Bool) :
    Array PlayerId :=
  let n := g.players.size
  Id.run do
    let mut acc : Array PlayerId := #[]
    for h : k in [0:n] do
      have hk : k < n := h.upper
      let idx := if g.turnOrderReversed then (start.idx + n - k) % n else (start.idx + k) % n
      have hq : idx < g.players.size := by
        dsimp only [idx]
        split <;> exact Nat.mod_lt _ (by omega)
      let q : PlayerId := ⟨idx⟩
      if eligible (g.playerOf q hq) then
        acc := acc.push q
    return acc

/-- Value of X for `id`: its stack `chosenX` if on the stack, or else the announced X from `g.events` (CR 107.3a / 400.7d / 707.10). -/
def chosenXOf? (g : Game) (id : ObjectId) : Option Nat :=
  ((g.findObject? id).bind (·.chosenX)).orElse fun _ =>
    if g.events.isEmpty then none
    else
      let ix := g.stateIndex
      if ix.indexedEventsSize == g.events.size && !ix.hasChosenXEvent then none
      else GameEvent.chosenXOf? g.events id

/-- Last-known `before` snapshot for `id` from `ZoneEvent.moved`,
`ZoneEvent.ceasedToExist`, or `PermanentEvent.phasedOut` (CR 113.7a / 608.2h /
702.26b). -/
def lastKnownBefore? (g : Game) (id : ObjectId) : Option EventObject :=
  GameEvent.lastKnownBefore? g.events id

/-- Value of `X` as permanent `id` became monstrous via `"monstrosity X"` (CR 701.37c),
falling back to LKI when the permanent has since left the battlefield (CR 608.2h). -/
def monstrosityXOf? (g : Game) (id : ObjectId) : Option Nat :=
  let lkiMonstrosity := fun () =>
    let ix := g.stateIndex
    if ix.indexedEventsSize == g.events.size && !ix.hasMonstrosityLkiEvent then none
    else (g.lastKnownBefore? id).bind (·.monstrosityX)
  match g.findObject? id with
  | some o =>
    if o.zone == .battlefield then o.status.monstrosityX
    else lkiMonstrosity ()
  | none => lkiMonstrosity ()

/-- Last-known `EventObject` snapshots of attachments that were attached to `hostId`
when `hostId` left the battlefield (`ZoneEvent.moved` / `ZoneEvent.ceasedToExist` +
`PermanentEvent.unattached` with `.unattachOnHostLeave`) or phased out
(`PermanentEvent.phasedOut` batch with co-phased attachments whose
`attachedTo == some hostId`, CR 608.2h / 702.26b,g). Returns `none` when no
departure or phase-out event for `hostId` exists since its latest `.phasedIn`. -/
def departedOrPhasedOutAttachments? (g : Game) (hostId : ObjectId) : Option (Array EventObject) := Id.run do
  let collectUnattached (batch : Option BatchId) : Array EventObject :=
    g.events.foldl (fun acc ev =>
      if ev.batch == batch && ev.cause? == some (.gameRule .unattachOnHostLeave) then
        match ev.change with
        | .rules (.permanent (.unattached att fromHost)) =>
          if fromHost == hostId then acc.push att else acc
        | _ => acc
      else acc) #[]
  let collectPhasedOut (poIdx : Nat) (batch : Option BatchId) : Array EventObject :=
    match batch with
    | some b =>
      g.events.foldl (fun acc ev =>
        if ev.batch == some b then
          match ev.change with
          | .rules (.permanent (.phasedOut att _)) =>
            if att.id != some hostId && att.attachedTo == some hostId then acc.push att else acc
          | _ => acc
        else acc) #[]
    | none => Id.run do
      let mut acc : Array EventObject := #[]
      for h : j in [poIdx + 1 : g.events.size] do
        match (g.events[j]'h.upper).change with
        | .rules (.permanent (.phasedOut att true)) =>
          if att.id != some hostId && att.attachedTo == some hostId then
            acc := acc.push att
        | .engine (.logMsg _) | .rules (.combat _) => pure ()
        | _ => break
      return acc
  let mut phasedOutFallback? : Option (Array EventObject) := none
  for h : rev in [0:g.events.size] do
    have hrev : rev < g.events.size := h.upper
    let i := g.events.size - 1 - rev
    let ev := g.events[i]'(by omega)
    match ev.change with
    | .rules (.permanent (.phasedIn eo _)) =>
      if eo.id == some hostId then
        return phasedOutFallback?
    | .rules (.zone (.moved before _ .battlefield toZ ..)) =>
      if toZ != .battlefield && before.id == some hostId then
        if before.phasedOut then
          phasedOutFallback? := phasedOutFallback?.orElse (fun _ => some (collectUnattached ev.batch))
        else
          return some (collectUnattached ev.batch)
    | .rules (.zone (.ceasedToExist before)) =>
      if before.zone == .battlefield && before.id == some hostId then
        if before.phasedOut then
          phasedOutFallback? := phasedOutFallback?.orElse (fun _ => some (collectUnattached ev.batch))
        else
          return some (collectUnattached ev.batch)
    | .rules (.permanent (.phasedOut before _)) =>
      if before.id == some hostId && !before.phasedOut then
        return some (collectPhasedOut i ev.batch)
    | _ => pure ()
  return phasedOutFallback?

/-- Mana value of `o` (CR 202.3 / 202.3b / 613.1a / 707.8a / 708.2a / 712.6d). `{X}` is
the chosen value while the object is on the stack (or when `includeLkiX` requests LKI spell
MV) and 0 otherwise (rulings 178 / 185 / 186). A transforming (nonmodal) double-faced
permanent with its back face up — or a CR 707.8a double-faced token with both faces — uses
the mana cost of its front face (CR 202.3b / 712.6d, ECL rulings 4180 / 4187), whereas a
permanent or spell that is a copy of a back face has mana value 0 even if the copying
object is itself double-faced (CR 202.3b / 712.6d). -/
def objectManaValue (g : Game) (o : GameObject) (includeLkiX : Bool := false) : Nat :=
  if o.zone != .stack && !includeLkiX then
    g.nonStackManaValue o
  else if isFaceDownMasked o || isFaceDownExiled o then 0
  else if o.zone == .battlefield && o.meldCards.isSome && !g.isCopyObject o then
    -- CR 713.5c / 202.3c: The mana value of a melded permanent is the sum of the
    -- mana values of its front faces; a copy of a melded permanent has mana value 0.
    match o.meldCards with
    | some (cardA, cardB) => cardA.manaCost.manaValue + cardB.manaCost.manaValue
    | none => 0
  else
    let cv := g.copiableValues o
    if o.zone == .battlefield && cv.isRoomCard then
      -- CR 709.5 / 202.3a: On the battlefield, the CR 709.5 static abilities remove each
      -- locked half's mana cost, and an object with no mana cost has mana value 0 (CR 202.3a).
      let leftMv := if o.status.leftDoorUnlocked then cv.manaCost.manaValue else 0
      let rightMv :=
        if o.status.rightDoorUnlocked then (cv.splitFace.map (·.manaCost.manaValue)).getD 0
        else 0
      leftMv + rightMv
    else
      let mc :=
        if !g.isCopyObject o && cv.manaCost.symbols.isEmpty && !cv.isLand && !cv.isModalDfc &&
            (o.status.transformed ||
              (o.printed.isToken && cv.otherFace.any (fun f => !f.manaCost.symbols.isEmpty))) then
          (cv.otherFace.map (·.manaCost)).getD cv.manaCost
        else cv.manaCost
      let splitExtra :=
        if o.zone != .stack && !o.isLkiSnapshot then
          (cv.splitFace.map (·.manaCost.manaValue)).getD 0
        else 0
      if o.isLkiSnapshot then
        match o.chosenX with
        | some x => (mc.substituteX x).manaValue + splitExtra
        | none => mc.manaValue + splitExtra
      else if !mc.symbols.contains .x then
        mc.manaValue + splitExtra
      else
        let x := (o.chosenX.orElse (fun _ => g.chosenXOf? o.id)).getD 0
        (mc.substituteX x).manaValue + splitExtra

/-- Convert an `EventObject` snapshot from `g.events` into a lightweight LKI `GameObject`
with masked face-down copiable values (CR 708.2a), preserved stack `{X}` mana cost
(CR 107.3a / 202.3e), and frozen Layer-6 snapshot abilities without re-entering
Layers 6–7 (CR 113.7a / 608.2h). -/
def lkiEventObjectAsGameObject (eo : EventObject) (prepared : Option Bool := none) : GameObject :=
  let isFaceDownMasked := eo.faceDown && (eo.zone == .battlefield || eo.zone == .stack)
  let isFaceDownExiled := eo.faceDown && eo.zone == .exile
  let basePrinted : CardDef :=
    if isFaceDownMasked then
      adjustTokenCardDef eo.token
        { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) }
    else if isFaceDownExiled then
      adjustTokenCardDef eo.token { name := "" }
    else
      let rawCard := (if !isFaceDownMasked then eo.copiable else none).getD eo.toCardDef
      adjustTokenCardDef eo.token rawCard
  let kws := if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling] else eo.keywords
  let kws := if eo.toxic > 0 && KeywordAbility.toxicTotal kws == 0 then kws.push (.toxic eo.toxic) else kws
  let (lkiName, lkiSubFaces) : String × Array SubFace :=
    if isFaceDownMasked || isFaceDownExiled then ("", #[])
    else if eo.zone == .battlefield && basePrinted.isRoomCard then
      let activeDisplay := (basePrinted.roomActiveCardDef eo.leftDoorUnlocked eo.rightDoorUnlocked).name
      let hasSetNameOverride := !eo.name.isEmpty && eo.name != activeDisplay
      if !hasSetNameOverride && eo.subtypes.contains .room then
        -- CR 201.2a / 709.4a / 709.5: retain the unmasked left-half name and `subFaces`
        -- so `objectNames` / `roomUnlockedNames` recover every unlocked half name on LKI.
        (basePrinted.name, basePrinted.subFaces)
      else
        -- Either Layer 3 `setName` overrode the Room's name or Layer 4 removed `.room`:
        -- mirror `eo.effectiveNames` exactly so `objectNames` agrees on every half count.
        let eff := eo.effectiveNames
        if eff.size >= 2 then (basePrinted.name, basePrinted.subFaces)
        else if h : 0 < eff.size then (eff[0], #[])
        else ("", #[])
    else if eo.zone != .stack && basePrinted.splitFace.isSome then
      if !eo.name.isEmpty && eo.name != basePrinted.name && eo.name != basePrinted.combinedName then
        (eo.name, #[])
      else
        (basePrinted.name, basePrinted.subFaces)
    else (eo.name, basePrinted.subFaces)
  let lkiIsRoom :=
    eo.zone == .battlefield && eo.subtypes.contains .room && lkiSubFaces.any (·.kind == .split)
  let manaCost : ManaCost :=
    if isFaceDownMasked then ManaCost.empty
    else
      let bcMc := basePrinted.manaCost
      let bcMv :=
        if eo.zone == .stack then (bcMc.substituteX (eo.chosenX.getD 0)).manaValue
        else if lkiIsRoom then
          (if eo.leftDoorUnlocked then bcMc.manaValue else 0) +
          (if eo.rightDoorUnlocked then (basePrinted.splitFace.map (·.manaCost.manaValue)).getD 0 else 0)
        else bcMc.manaValue
      if bcMv == eo.manaValue then bcMc
      else ManaCost.ofGeneric eo.manaValue
  let retains := eo.retainsPrintedAbilities.getD (!isFaceDownMasked)
  let activated : Array ActivatedAbility :=
    match eo.activatedAbilities with
    | some abs => abs
    | none => if isFaceDownMasked || !retains then #[] else basePrinted.allActivatedAbilities
  let printed : CardDef :=
    { basePrinted with
      name := lkiName
      subFaces := lkiSubFaces
      manaCost := manaCost
      colorIndicator := some eo.colors
      lkiColors? := some eo.colors
      types := eo.types
      subtypes := eo.subtypes
      supertypes := eo.supertypes
      power := eo.power.map .fixed
      toughness := eo.toughness.map .fixed
      loyalty := if isFaceDownMasked then none else eo.loyalty.map Int.ofNat
      keywords := kws
      staticAbilities := eo.staticAbilities
      triggeredAbilities := eo.triggeredAbilities
      activatedAbilities := activated
      isToken := eo.token }
  let st := ({} : Status).withCounterBag eo.counters
  { id := eo.id.getD noSourceSentinelId
    printed := printed
    owner := eo.owner
    controller := eo.controller
    defaultController := eo.defaultController.orElse (fun _ => eo.controller)
    zone := eo.zone
    status := {
      st with
      tapped := eo.tapped
      summoningSick := eo.summoningSick
      attackingTarget := eo.attackingTarget
      blocked := eo.blocked
      blocking := eo.blockingIds
      phasedOut := eo.phasedOut
      faceDown := eo.faceDown
      manifested := eo.manifested
      faceDownForest := eo.faceDownForest
      faceDownCyberman := eo.faceDownCyberman
      faceDownWard := eo.faceDownWard
      transformed := eo.transformed
      prepared := prepared.getD eo.prepared
      harnessed := eo.harnessed
      saddled := eo.saddled
      solved := eo.solved
      suspected := eo.suspected
      monstrous := eo.monstrous
      monstrosityX := eo.monstrosityX
      renowned := eo.renowned
      classLevel := eo.classLevel
      echoUnpaid := eo.echoUnpaid
      bestowed := eo.bestowed
      warpedTurn := eo.warpedTurn
      goadedBy := eo.goadedBy
      goadedUntilNextTurnOf := eo.goadedUntilNextTurnOf
      chosenOdd := eo.chosenOdd
      chosenCreatureType := eo.chosenCreatureType
      chosenPlaneswalkerType := eo.chosenPlaneswalkerType
      notedCreatureTypes := eo.notedCreatureTypes
      chosenColor := eo.chosenColor
      chosenName := eo.chosenName
      chosenCardType := eo.chosenCardType
      chosenBasicLandType := eo.chosenBasicLandType
      chosenAnchor := eo.chosenAnchor
      chosenNumber := eo.chosenNumber
      etbLifePaid := eo.etbLifePaid
      chosenPlayer := eo.chosenPlayer
      secondChosenPlayer := eo.secondChosenPlayer
      pairedWith := eo.pairedWith
      protector := eo.protector
      leftDoorUnlocked := eo.leftDoorUnlocked
      rightDoorUnlocked := eo.rightDoorUnlocked
    }
    attachedTo := eo.attachedTo
    adventurerCard := eo.adventurerCard
    chosenX := eo.chosenX
    isCopy := eo.isCopy
    isCommander := eo.isCommander
    isLkiSnapshot := true
    lkiLayer6 := some {
      retainsPrintedAbilities := retains
      prowessCount := eo.prowessCount
      ironFistTapGrants := eo.ironFistTapGrants
      wardCosts := eo.wardCosts
      activatedAbilities := activated
      ringBearer := eo.ringBearer
      attackingAlone := eo.attackingAlone
      attacking := eo.attacking
      goaded := eo.goaded || !eo.goadedBy.isEmpty
    } }

/-- Whether `sid` last held `.prepared` designation according to the event log
(`none` when no battlefield entry, materialization, or designation event exists
for `sid`, preserving pre-log snapshot `eo.prepared`). -/
def wasPreparedAtDeparture? (g : Game) (sid : ObjectId) : Option Bool :=
  g.events.foldl (fun acc ev =>
    match ev.change with
    | .rules (.zone (.moved before after _ .battlefield _ _ _ _)) =>
      if after.id == some sid then
        some (!after.faceDown &&
          if after.copiable.isSome then after.prepared
          else after.prepared ||
            (after.printed.orElse (fun _ => before.printed) |>.getD after.toCardDef).entersPrepared)
      else acc
    | .rules (.zone (.created obj _)) =>
      if obj.id == some sid && obj.zone == .battlefield then
        some (!obj.faceDown &&
          if obj.copiable.isSome then obj.prepared
          else obj.prepared || (obj.printed.getD obj.toCardDef).entersPrepared)
      else acc
    | .engine (.materializeObject obj _ _) =>
      if obj.id == sid then
        some (obj.zone == .battlefield && obj.status.prepared)
      else acc
    | .rules (.permanent (.designation eo .prepared gained)) =>
      if eo.id == some sid then some gained else acc
    | _ => acc) none

/-- Whether `sid` last held `.prepared` designation before leaving the battlefield. -/
def wasPreparedAtDeparture (g : Game) (sid : ObjectId) : Bool :=
  (g.wasPreparedAtDeparture? sid).getD false

/-- Reconstruct an LKI `GameObject` from an `EventObject` snapshot so damage
replacement, protection, targeting, and lifelink queries on a departed source
use its last known characteristics and controller (CR 113.7a / 608.2h). -/
def damageSourceObjectFromLki (eo : EventObject) (prepared : Option Bool := none) : GameObject :=
  lkiEventObjectAsGameObject eo (prepared := prepared)

/-- Look up a damage or ability source by `id`: live `GameObject` if still
present (and not phased out), otherwise its `lastKnownBefore?` LKI snapshot
(CR 113.7a / 608.2h / 702.26b). -/
def damageSourceById? (g : Game) (sid : ObjectId) : Option GameObject :=
  (g.findLiveSourceObject? sid).orElse (fun _ =>
    (g.lastKnownBefore? sid).map (fun eo =>
      damageSourceObjectFromLki eo
        (prepared := if eo.copiable.isSome then none else g.wasPreparedAtDeparture? sid)))

/-- Keyword check for an `isLkiSnapshot` `GameObject` covering frozen keywords,
ward costs, and Equip abilities (CR 608.2h / 702.6a / 702.21). -/
def staticLkiHasKeyword (target : GameObject) (kw : KeywordTag) : Bool :=
  if KeywordAbility.hasTag target.printed.keywords kw then true
  else
    match kw with
    | .param .ward =>
      !(target.lkiLayer6.map (·.wardCosts) |>.getD #[]).isEmpty
    | .param .equip =>
      let retains := (target.lkiLayer6.map (·.retainsPrintedAbilities)).getD (!isFaceDownMasked target)
      let acts := (target.lkiLayer6.map (·.activatedAbilities)).getD #[]
      (retains && !isFaceDownMasked target && target.printed.allActivatedAbilities.any (·.isEquip)) ||
        acts.any (·.isEquip)
    | _ => false

/-- Shared Layer-3 text-changed and Layer-4 CDA characteristics of a card face
(`face`, which may be an Adventure, MDFC back face, or prepare face) used by
both `Game.faceCdaCharacteristics` and `EvalExpr.spellFaceView`
(CR 601.2a,f / 604.3 / 613.1c–d / 613.3 / 708.2a). -/
structure FaceCdaBase where
  spellObj : GameObject
  isFaceDown : Bool
  textChangedStatics : Array StaticAbility
  types : Array CardType
  subtypes : Array CardSubtype
  supertypes : Array Supertype
  isChangeling : Bool

def faceCdaBase (g : Game) (card : GameObject) (face : CardDef)
    (caster? : Option PlayerId := none) : FaceCdaBase :=
  let isFaceDown := face.name == "" || (card.zone != .exile && card.status.faceDown)
  let spellObj : GameObject :=
    { card with
      printed := face
      zone := .stack
      controller := caster?.orElse (fun _ => card.controller)
      status := { card.status with faceDown := isFaceDown } }
  if isFaceDown then
    { spellObj, isFaceDown := true, textChangedStatics := #[],
      types := #[.creature], subtypes := #[], supertypes := #[], isChangeling := false }
  else
    let tcs := g.evalLayer3 spellObj
    let rawSubs :=
      face.subtypes.map fun s =>
        if tcs.isEmpty then s else HasTextChange.applyTextChanges tcs s
    let sas :=
      if tcs.isEmpty then face.staticAbilities
      else HasTextChange.applyTextChanges tcs face.staticAbilities
    let (cdaTypes, cdaSubs0, cdaSups) :=
      sas.foldl (fun (ts, subs, sups) ab =>
        match ab with
        | .characteristicDefining (.setTypes tm) => tm.apply ts subs sups
        | _ => (ts, subs, sups)) (face.types, rawSubs, face.supertypes)
    let isChangeling := face.hasSimpleKeyword .changeling ||
      sas.any fun | .characteristicDefining .allCreatureTypes => true | _ => false
    let subs0 :=
      if isChangeling && (cdaTypes.contains .creature || cdaTypes.contains .kindred) then
        CardSubtype.allCreatureSubtypes.foldl
          (fun acc s => if acc.contains s then acc else acc.push s) cdaSubs0
      else cdaSubs0
    let subs :=
      if cdaTypes.contains .creature || cdaTypes.contains .kindred then subs0
      else subs0.filter CardSubtype.isNoncreature
    { spellObj, isFaceDown := false, textChangedStatics := sas,
      types := cdaTypes, subtypes := subs, supertypes := cdaSups, isChangeling }

/-- Apply a unified `GrantedAbility` onto a `CardDef` (CR 111.3 / 707.9). -/
def applyGrantedAbility (c : CardDef) (ab : GrantedAbility) : CardDef :=
  match ab with
  | .keyword kw => { c with keywords := KeywordAbility.add c.keywords kw }
  | .static s => { c with staticAbilities := c.staticAbilities.push s }
  | .activated a => { c with activatedAbilities := c.activatedAbilities.push a }
  | .triggered t => { c with triggeredAbilities := c.triggeredAbilities.push t }

/-- Apply a CR 707.9 copy exception to a copied `CardDef`. -/
def applyCopyModification (c : CardDef) (m : CopyModification)
    (selfAbility? : Option GrantedAbility := none)
    (origPT? : Option (Int × Int) := none)
    (selfCard? : Option CardDef := none) : CardDef :=
  match m with
  | .setName name => { c with name }
  | .setBasePT power toughness =>
    { c with
      power := some (.fixed power)
      toughness := some (.fixed toughness)
      staticAbilities := c.staticAbilities.filter (!StaticAbility.isPTDefiningCDA ·) }
  | .setHalfOriginalPT roundUp =>
    let (p0, t0) := origPT?.getD (c.powerValue.getD 0, c.toughnessValue.getD 0)
    let half (x : Int) : Int := if roundUp then Int.fdiv (x + 1) 2 else Int.fdiv x 2
    { c with
      power := some (.fixed (half p0))
      toughness := some (.fixed (half t0))
      staticAbilities := c.staticAbilities.filter (!StaticAbility.isPTDefiningCDA ·) }
  | .addSupertypes sups =>
    let merged := sups.foldl (fun acc s => if acc.contains s then acc else acc.push s) c.supertypes
    { c with supertypes := merged }
  | .addTypes types =>
    let merged := types.foldl (fun acc t => if acc.contains t then acc else acc.push t) c.types
    { c with types := merged }
  | .setTypes types =>
    let keepsSubtype (s : CardSubtype) : Bool :=
      match s.kind with
      | .artifact => types.contains .artifact
      | .enchantment => types.contains .enchantment
      | .land | .basicLand => types.contains .land
      | .planeswalker => types.contains .planeswalker
      | .spell => types.contains .instant || types.contains .sorcery
      | .creature => types.contains .creature || types.contains .kindred
      | .planar => types.contains .plane
      | .dungeon => types.contains .dungeon
      | .battle => types.contains .battle
      | .conspiracy => types.contains .conspiracy
      | .any => true
    let keptSubs := c.subtypes.filter keepsSubtype
    let loyalty := if types.contains .planeswalker then c.loyalty else none
    if types.contains .creature then
      { c with types, subtypes := keptSubs, loyalty }
    else
      { c with
        types
        subtypes := keptSubs
        loyalty
        power := none
        toughness := none
        staticAbilities := c.staticAbilities.filter (!StaticAbility.isPTDefiningCDA ·) }
  | .addSubtypes subtypes =>
    -- CR 205.3d: An object can't gain a subtype that doesn't correspond to one of its card types
    -- (e.g. Pirated Copy copying an animated land/artifact doesn't become a Pirate).
    let subtypeAllowed (s : CardSubtype) : Bool :=
      match s.kind with
      | .artifact => c.types.contains .artifact
      | .enchantment => c.types.contains .enchantment
      | .land | .basicLand => c.types.contains .land
      | .planeswalker => c.types.contains .planeswalker
      | .spell => c.types.contains .instant || c.types.contains .sorcery
      | .creature => c.types.contains .creature || c.types.contains .kindred
      | .planar => c.types.contains .plane
      | .dungeon => c.types.contains .dungeon
      | .battle => c.types.contains .battle
      | .conspiracy => c.types.contains .conspiracy
      | .any => true
    let merged := subtypes.foldl (fun acc s =>
      if !subtypeAllowed s || acc.contains s then acc else acc.push s) c.subtypes
    { c with subtypes := merged }
  | .setSubtypes subtypes =>
    { c with subtypes }
  | .replaceCreatureSubtypes subtypes =>
    let kept := c.subtypes.filter (!·.isCreatureType)
    let allowCreature := c.types.contains .creature || c.types.contains .kindred
    let merged :=
      if !allowCreature then kept
      else subtypes.foldl (fun acc s => if acc.contains s then acc else acc.push s) kept
    { c with subtypes := merged }
  | .addColors colors =>
    if colors.isColorless then c
    else
      match c.copyColors? with
      | some cols0 => { c with copyColors? := some (cols0.union colors), lkiColors? := none }
      | none => { c with colorIndicator := some (c.colors.union colors), lkiColors? := none }
  | .setColors colors =>
    { c with
      colorIndicator := none
      copyColors? := some colors
      lkiColors? := none
      keywords := c.keywords.filter (· != Keyword.devoid)
      staticAbilities := c.staticAbilities.filter (!StaticAbility.isColorDefiningCDA ·) }
  | .removeSupertype sup =>
    { c with supertypes := c.supertypes.filter (· != sup) }
  | .removeManaCost =>
    { c with manaCost := ManaCost.empty }
  | .addKeywords kw =>
    { c with keywords := KeywordAbility.merge c.keywords kw }
  | .addKeywordIfMissing tag kw =>
    if c.keywords.any (·.matchesTag tag) then c
    else { c with keywords := KeywordAbility.add c.keywords kw }
  | .addAbilities abs =>
    abs.foldl applyGrantedAbility c
  | .keepSelfAbility =>
    match selfAbility? with
    | some ga => applyGrantedAbility c ga
    | none => c
  | .keepOtherAbilities =>
    match selfCard? with
    | none => c
    | some self =>
      let isCopyRepl : StaticAbility → Bool
        | .replacement _ (.asEntersMayCopy ..) => true
        | _ => false
      let keptStatics := self.staticAbilities.filter (!isCopyRepl ·)
      { c with
        keywords := KeywordAbility.merge c.keywords self.keywords
        activatedAbilities := c.activatedAbilities ++ self.activatedAbilities
        triggeredAbilities := c.triggeredAbilities ++ self.triggeredAbilities
        staticAbilities := c.staticAbilities ++ keptStatics }
  | .keepSelfPT =>
    match selfCard? with
    | none => c
    | some self =>
      { c with
        power := self.power
        toughness := self.toughness
        staticAbilities := c.staticAbilities.filter (!StaticAbility.isPTDefiningCDA ·) }
  | .setStartingLoyalty n =>
    { c with loyalty := some (Int.ofNat n) }

end Game
end Mtg.Engine
