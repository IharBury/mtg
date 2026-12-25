import Mtg.Engine.Agent

/-!
# Mtg.Demo.Commands

Interactive command parsers, `apply*` handlers, unified scry/surveil pile-look
parsing, and one-shot `ManaSolver.planManaPayment` `autopay` execution.
-/

open Mtg.Engine
open Mtg.Engine.Game

/-- Drop empty tokens from a command line. -/
def commandTokens (tokens : List String) : List String :=
  tokens.filter (fun t => !t.isEmpty)

/-- Object ids print as `#12`; accept that form or a bare decimal. -/
def parseObjectId? (token : String) : Option ObjectId :=
  let digits :=
    match token.toList with
    | '#' :: rest => String.ofList rest
    | cs => String.ofList cs
  digits.toNat?.map (fun n => ⟨n⟩)

/-- Parse a mana type from a letter (`G`) or English name (`green`). -/
def parseManaType? (token : String) : Option ManaType :=
  match token.map Char.toLower with
  | "w" | "white" => some (.colored .white)
  | "u" | "blue" => some (.colored .blue)
  | "b" | "black" => some (.colored .black)
  | "r" | "red" => some (.colored .red)
  | "g" | "green" => some (.colored .green)
  | "c" | "colorless" => some .colorless
  | _ => none

/-- Parse one or more object identifiers from command tokens. -/
def parseObjectIds (tokens : List String) (usage : String) : Except String (Array ObjectId) :=
  go (commandTokens tokens) #[]
where
  go : List String → Array ObjectId → Except String (Array ObjectId)
    | [], acc => if acc.isEmpty then .error usage else .ok acc
    | t :: rest, acc =>
      match parseObjectId? t with
      | none => .error usage
      | some id => go rest (acc.push id)

/-- Parse a single object id, or `usage` if the tokens are not exactly one id. -/
def parseRequiredObjectId (tokens : List String) (usage : String) : Except String ObjectId :=
  match commandTokens tokens with
  | [arg] =>
    match parseObjectId? arg with
    | none => throw usage
    | some id => return id
  | _ => throw usage

/-- Parse a single natural number, or `usage` if the tokens are not exactly one. -/
def parseNatArg (tokens : List String) (usage : String) : Except String Nat :=
  match commandTokens tokens with
  | [arg] =>
    match arg.toNat? with
    | none => throw usage
    | some n => return n
  | _ => throw usage

/-- The object `id`, or `"no such object"`. -/
def requireObject (g : Game) (id : ObjectId) : Except String GameObject :=
  match g.findObject? id with
  | none => throw "no such object"
  | some o => return o

/-- Throw `"no such object"` unless every listed object exists. -/
def requireObjects (g : Game) (ids : Array ObjectId) : Except String Unit :=
  ids.forM (fun id => discard (requireObject g id))

/-- Parse a single existing object id and apply `action`. -/
def applyObjectCommand (g : Game) (p : PlayerId) (tokens : List String)
    (usage : String) (action : ObjectId → Action) : Except String Game := do
  let id ← parseRequiredObjectId tokens usage
  let _ ← requireObject g id
  g.apply p (action id)

/-- Split `tokens` at the first `kw`. `none` means the keyword was absent. -/
def splitAtKeyword (kw : String) (tokens : List String) : List String × Option (List String) :=
  go [] tokens
where
  go (acc : List String) : List String → List String × Option (List String)
    | [] => (acc.reverse, none)
    | t :: rest =>
      if t == kw then (acc.reverse, some rest)
      else go (t :: acc) rest

def attackUsage : String := "usage: attack [id ...] [at] <name|opponent|planeswalker/battle id> ... [exert [id ...]]"

/-- True when `token` names a player or `opponent`. -/
def isAttackDefenderToken (g : Game) (token : String) : Bool :=
  let lower := token.map Char.toLower
  lower == "opponent" || g.players.any (fun pl => pl.name.map Char.toLower == lower)

/-- Parse who is being attacked: a player name or `opponent`. -/
def parseAttackDefender (g : Game) (p : PlayerId) (token : String) : Except String PlayerId :=
  let lower := token.map Char.toLower
  if lower == "opponent" then
    g.resolveAttackDestination p none
  else
    match g.players.find? (fun pl => pl.name.map Char.toLower == lower) with
    | none => throw attackUsage
    | some pl => g.resolveAttackDestination p (some pl.id)

/-- Where an `attack` command sends a creature: a player, or a planeswalker
that player controls (CR 506.3). -/
abbrev AttackDest := PlayerId × Option ObjectId

/-- Parse an `at` destination: a player, `opponent`, or a planeswalker or battle id. -/
def parseAttackDest (g : Game) (p : PlayerId) (token : String) : Except String AttackDest :=
  match parseObjectId? token with
  | some id =>
    match g.findObject? id with
    | some pw =>
      if pw.isOnBattlefield && g.isPlaneswalker pw then
        .ok ((g.controllerOf pw).getD pw.owner, some id)
      else if pw.isOnBattlefield && g.isBattle pw then
        .ok ((pw.status.protector.orElse (fun _ => g.controllerOf pw)).getD pw.owner, some id)
      else .error s!"{g.nameWithToken pw} is not a planeswalker or battle on the battlefield"
    | none => .error attackUsage
  | none => (parseAttackDefender g p token).map (·, none)

/-- Attackers for an interactive `attack` command. Omitted ids mean every
creature that currently can attack. -/
def attackerIdsForCommand (g : Game) (tokens : List String) : Except String (Array ObjectId) :=
  let tokens := commandTokens tokens
  if tokens.isEmpty then
    .ok (g.battlefield.filter (g.canAttack) |>.map (·.id))
  else
    parseObjectIds tokens attackUsage

/-- Split `attack` tokens into per-creature destinations. A player name or
`at <name|opponent|planeswalker id>` applies to the preceding ids (or to
every creature that can attack if none were listed). Later pairs may name a
different player or planeswalker (CR 508.1). -/
def parseAttackCommand (g : Game) (p : PlayerId) (tokens : List String) :
    Except String (Array (ObjectId × Option AttackDest)) :=
  let tokens := commandTokens tokens
  go tokens #[] #[] none
where
  flush (ids : Array ObjectId) (dest : Option AttackDest)
      (acc : Array (ObjectId × Option AttackDest)) :
      Array (ObjectId × Option AttackDest) :=
    ids.foldl (fun a id => a.push (id, dest)) acc
  go : List String → Array ObjectId → Array (ObjectId × Option AttackDest) →
      Option AttackDest → Except String (Array (ObjectId × Option AttackDest))
    | [], pending, acc, defaultDest =>
      if pending.isEmpty && acc.isEmpty then
        .ok ((g.battlefield.filter (g.canAttack) |>.map (·.id)).map (fun id =>
          (id, defaultDest)))
      else if pending.isEmpty then
        .ok acc
      else
        .ok (flush pending defaultDest acc)
    | "at" :: rest, pending, acc, defaultDest =>
      match rest with
      | [] => .error attackUsage
      | name :: rest' =>
        match parseAttackDest g p name with
        | .error e => .error e
        | .ok dest =>
          if pending.isEmpty then
            if acc.isEmpty then go rest' #[] acc (some dest)
            else .error attackUsage
          else
            go rest' #[] (flush pending (some dest) acc) defaultDest
    | t :: rest, pending, acc, defaultDest =>
      if isAttackDefenderToken g t then
        match parseAttackDefender g p t with
        | .error e => .error e
        | .ok dest =>
          if pending.isEmpty then go rest #[] acc (some (dest, none))
          else go rest #[] (flush pending (some (dest, none)) acc) defaultDest
      else
        match parseObjectId? t with
        | none => .error attackUsage
        | some id => go rest (pending.push id) acc defaultDest

def applyAttack (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  let (atkTokens, exertPart?) := splitAtKeyword "exert" (commandTokens tokens)
  let attacks ← parseAttackCommand g p atkTokens
  let ids := attacks.map (·.1)
  let each := attacks.map (fun a => a.2.map (·.1))
  let pws := attacks.map (fun a => a.2.bind (·.2))
  requireObjects g ids
  let exertIds ←
    match exertPart? with
    | none => pure #[]
    | some [] =>
      if atkTokens.isEmpty then
        let exertable := ids.filter fun id =>
          (g.findObject? id).any g.canExertAsItAttacks
        pure (if exertable.isEmpty then ids else exertable)
      else pure ids
    | some exToks =>
      let exIds ← parseObjectIds exToks attackUsage
      requireObjects g exIds
      pure exIds
  g.apply p (.declareAttackers ids none each pws exertIds)

/-- Pair unused legal blockers with attackers. A creature with menace is
covered only when two blockers can be assigned (CR 702.111b); leftover
blockers then cover attackers that do not have menace. A bare `block`
covers as many attacks as possible. -/
def greedyBlockAssignments (g : Game) : Array (ObjectId × ObjectId) :=
  Id.run do
    let defender := g.currentBlockersPlayer
    let attackers := g.battlefield.filter (fun a =>
      a.status.attacking && g.defendingPlayerOf a == defender)
    let mut unused := g.battlefield.filter (fun b =>
      g.isCreature b && g.controlledBy b defender && !b.status.tapped)
    let mut blocked : Array ObjectId := #[]
    let mut asgn : Array (ObjectId × ObjectId) := #[]
    for a in attackers do
      if g.hasMenace a then
        let able := unused.filter (fun b => g.canBlock b a)
        if h : able.size >= 2 then
          let b1 := able[0]'(by omega)
          let b2 := able[1]'(by omega)
          unused := unused.filter (fun b => b.id != b1.id && b.id != b2.id)
          asgn := asgn.push (b1.id, a.id) |>.push (b2.id, a.id)
          blocked := blocked.push a.id
    for b in unused do
      match attackers.find? (fun a =>
        !blocked.contains a.id && !g.hasMenace a && g.canBlock b a) with
      | some a =>
        blocked := blocked.push a.id
        asgn := asgn.push (b.id, a.id)
      | none => pure ()
    return asgn

def blockUsage : String := "usage: block [blocker attacker ...]"

/-- Pair adjacent elements of `ids` starting at `idx`. -/
def pairObjectIdsLoop (ids : Array ObjectId) (idx : Nat)
    (acc : Array (ObjectId × ObjectId)) : Array (ObjectId × ObjectId) :=
  if h : idx + 1 < ids.size then
    pairObjectIdsLoop ids (idx + 2) (acc.push (ids[idx]'(by omega), ids[idx + 1]'h))
  else acc
termination_by ids.size - idx

/-- Parse blocker/attacker id pairs. An odd token count is a usage error. -/
def parseBlockAssignments (tokens : List String) : Except String (Array (ObjectId × ObjectId)) := do
  let ids ← parseObjectIds tokens blockUsage
  if ids.size % 2 != 0 then
    throw blockUsage
  return pairObjectIdsLoop ids 0 #[]

/-- Blockers for an interactive `block` command. Omitted ids mean a greedy
covering of unblocked attackers. -/
def blockAssignmentsForCommand (g : Game) (tokens : List String) :
    Except String (Array (ObjectId × ObjectId)) :=
  let tokens := commandTokens tokens
  if tokens.isEmpty then
    .ok (greedyBlockAssignments g)
  else
    parseBlockAssignments tokens

def applyBlock (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  let asgn ← blockAssignmentsForCommand g tokens
  requireObjects g (asgn.flatMap (fun (blocker, attacker) => #[blocker, attacker]))
  g.apply p (.declareBlockers asgn)

def assignUsage : String := "usage: assign [source target amount ...]"

/-- Add `amt` from `src` to creature `tgt` in an accumulating assignment list. -/
def pushCombatAmount (acc : Array CreatureCombatAssignment) (src tgt : ObjectId) (amt : Int) :
    Array CreatureCombatAssignment :=
  match hidx : acc.findIdx? (fun a => a.source == src) with
  | none => acc.push { source := src, toCreatures := #[(tgt, amt)] }
  | some i =>
    have hlt : i < acc.size := (Array.findIdx?_eq_some_iff_getElem.mp hidx).1
    let a := acc[i]'hlt
    acc.set i {
      source := a.source
      toCreatures := a.toCreatures.push (tgt, amt)
      toPlayer := a.toPlayer } hlt

/-- Add `amt` from `src` to the defending player. -/
def pushCombatPlayerAmount (acc : Array CreatureCombatAssignment) (src : ObjectId) (amt : Int) :
    Array CreatureCombatAssignment :=
  match hidx : acc.findIdx? (fun a => a.source == src) with
  | none => acc.push { source := src, toPlayer := amt }
  | some i =>
    have hlt : i < acc.size := (Array.findIdx?_eq_some_iff_getElem.mp hidx).1
    let a := acc[i]'hlt
    acc.set i {
      source := a.source
      toCreatures := a.toCreatures
      toPlayer := a.toPlayer + amt } hlt

/-- True when `token` names the defending player, or `opponent` while the
attacking player is assigning (CR 510.1a / 702.19). -/
def isDefendingPlayerToken (g : Game) (p : PlayerId) (token : String) : Bool :=
  let lower := token.map Char.toLower
  let dests :=
    let ps := g.defendingPlayers
    if ps.isEmpty then #[g.defendingPlayer] else ps
  dests.any (fun d => lower == (g.playerName d).map Char.toLower) ||
    (p == g.activePlayer && lower == "opponent")

/-- Parse source/target/amount triples. An empty list means the default legal
assignment (CR 510.1c–d). `target` may be a creature id or the defending
player. -/
def parseCombatAssignments (g : Game) (p : PlayerId) (tokens : List String) :
    Except String (Array CreatureCombatAssignment) :=
  go (commandTokens tokens) #[]
where
  go : List String → Array CreatureCombatAssignment →
      Except String (Array CreatureCombatAssignment)
    | [], acc => .ok acc
    | srcTok :: tgtTok :: amtTok :: rest, acc =>
      match parseObjectId? srcTok, amtTok.toInt? with
      | some src, some amt =>
        match parseObjectId? tgtTok with
        | some tgt =>
          let attacksThisPerm : Bool :=
            (g.findObject? src).any fun o =>
              o.status.attackingTarget == some (.planeswalker tgt) ||
                o.status.attackingTarget == some (.battle tgt)
          if attacksThisPerm then
            go rest (pushCombatPlayerAmount acc src amt)
          else
            go rest (pushCombatAmount acc src tgt amt)
        | none =>
          if isDefendingPlayerToken g p tgtTok then
            go rest (pushCombatPlayerAmount acc src amt)
          else .error assignUsage
      | _, _ => .error assignUsage
    | _, _ => .error assignUsage

def applyAssign (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  let asgns ← parseCombatAssignments g p tokens
  requireObjects g
    (asgns.flatMap (fun a => #[a.source] ++ a.toCreatures.map (·.1)))
  g.apply p (.assignCombatDamage asgns)

def stackUsage : String := "usage: stack <id> [id...]"

/-- Put waiting triggered abilities on the stack in the listed order
(CR 603.3b), accepting 0-based trigger indices or `#<id>` source ids. -/
def applyStack (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  let toks := commandTokens tokens
  let ids ← parseObjectIds toks stackUsage
  let mine := g.waitingTriggersOf p
  let allPlainIndices :=
    !toks.any (·.startsWith "#") && ids.all (·.raw < mine.size)
  let order : Array Nat :=
    if allPlainIndices then ids.map (·.raw)
    else Id.run do
      let mut used : Array Nat := #[]
      let mut out : Array Nat := #[]
      for id in ids do
        let mut found : Option Nat := none
        let mut idx : Nat := 0
        for wt in mine do
          if found.isNone && !used.contains idx && wt.source.id == id then
            found := some idx
          idx := idx + 1
        match found with
        | some i =>
          used := used.push i
          out := out.push i
        | none =>
          out := out.push mine.size
      return out
  g.apply p (.stackTriggers order)

def bottomUsage : String := "usage: bottom <id> [id ...]"
def topUsage : String := "usage: top"

/-- Put the pending card on top of its owner's library (or leave it on top during
clash placement, where `.decline` leaves on top and `.accept` puts on bottom). -/
def applyTop (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  match commandTokens tokens with
  | [] =>
    match g.pending with
    | .resolutionChoice _ (.chooseOption (.clashPlacement ..)) => g.apply p .decline
    | _ => g.apply p .chooseTop
  | _ => throw topUsage

/-- Cards to put on the bottom for an interactive `bottom` command, or with no
arguments choose the bottom option of a library-placement or clash-placement prompt. -/
def applyBottom (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  match commandTokens tokens, g.pending with
  | [], .resolutionChoice _ (.chooseOption (.mode (.interp true ..) ..)) =>
    g.apply p .chooseBottom
  | [], .resolutionChoice _ (.chooseOption (.clashPlacement ..)) =>
    g.apply p .accept
  | _, _ =>
    let ids ← parseObjectIds tokens bottomUsage
    requireObjects g ids
    g.apply p (.putOnBottom ids)

def visibleUsage : String := "usage: visible [on|off]"

/-- `none` prints the first listed player's view once; `some true/false` turns
follow mode on or off. -/
def applyVisible (tokens : List String) : Except String (Option Bool) :=
  match commandTokens tokens with
  | [] => .ok none
  | ["on"] => .ok (some true)
  | ["off"] => .ok (some false)
  | _ => .error visibleUsage

/-- The first listed player's viewpoint when follow mode is on; omniscient
otherwise. -/
def humanView (playerView : Bool) : Option PlayerId :=
  if playerView then some ⟨0⟩ else none

/-- Hidden-information view. Interactive mode always follows the first listed
player; multiplayer follows the player who must act. -/
def currentView (g : Game) (playerView : Bool) (controlAll : Bool) : Option PlayerId :=
  if !playerView then none
  else if controlAll then g.actor
  else some ⟨0⟩

/-- Acting player for auto-step error messages. -/
def actorDisplayName (g : Game) (fallback := "Player") : String :=
  match g.actor with
  | some p => g.playerName p
  | none => fallback

/-- Who the console should issue the next action as. -/
def actingPlayer (g : Game) : Except String PlayerId :=
  match g.actor with
  | some p => .ok p
  | none => .error "No player has an action"

def tapUsage : String := "usage: tap <id> [id ...] [color]"

/-- Color to tap `o` for when the player did not name one. -/
def defaultTapMana (g : Game) (p : PlayerId) (o : GameObject) : Option ManaType :=
  match (g.manaAbilitiesOf o)[0]? with
  | none => none
  | some first =>
    let hasPowerScaledAnyColor :=
      (g.activatedAbilitiesOf o).any fun ab =>
        ab.manaProduction?.any fun mp =>
          match mp.spec with
          | .oneOf .anyColor (.objectStat .power .this) => true
          | _ => false
    if hasPowerScaledAnyColor then
      match g.proposedSpell with
      | some prop =>
        some ((g.preferredManaType p o (g.manaAbilitiesOf o) prop.cost
          (spend := g.proposedManaSpend prop)).getD (.colored .green))
      | none => some (.colored .green)
    else some first

/-- Tap each listed permanent for mana. A trailing color letter applies to all. -/
def applyTap (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  let tokens := commandTokens tokens
  let (idTokens, chosen) :=
    match tokens.reverse with
    | t :: rest =>
      match parseManaType? t with
      | some m => (rest.reverse, some m)
      | none => (tokens, none)
    | [] => (tokens, none)
  let ids ← parseObjectIds idTokens tapUsage
  let mut jobs : Array (ObjectId × ManaType) := #[]
  for id in ids do
    match g.findObject? id with
    | none => throw "no such object"
    | some o =>
      match chosen with
      | some m =>
        if !(g.manaAbilitiesOf o).contains m then
          throw s!"{g.nameWithToken o} cannot produce {m}"
        jobs := jobs.push (id, m)
      | none =>
        match defaultTapMana g p o with
        | none => throw s!"{g.nameWithToken o} has no mana ability"
        | some m => jobs := jobs.push (id, m)
  let mut g := g
  for (id, m) in jobs do
    g := (← g.apply p (.tapForMana id m))
  return g

def manaUsage : String := "usage: mana <id> <ability number> [mana letters|none] [id ...]"

/-- Activate one mana ability, naming every mana it adds (CR 605.3), or omit
the mana letters (or pass `none` / `0` / `-`) for a zero-mana output. -/
def applyManaAbility (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  match commandTokens tokens with
  | [idTok, nTok] =>
    let some id := parseObjectId? idTok | throw manaUsage
    let some n := nTok.toNat? | throw manaUsage
    if n == 0 then throw manaUsage
    g.apply p (.activateManaAbility id (n - 1) #[] #[])
  | idTok :: nTok :: manaTok :: rest =>
    let some id := parseObjectId? idTok | throw manaUsage
    let some n := nTok.toNat? | throw manaUsage
    if n == 0 then throw manaUsage
    let lowerMana := manaTok.map Char.toLower
    let mana ←
      if lowerMana == "none" || lowerMana == "0" || lowerMana == "-" then
        pure #[]
      else
        manaTok.toList.toArray.mapM (fun c =>
          match parseManaType? (String.singleton c) with
          | some m => pure m
          | none => throw manaUsage)
    let costIds ← if rest.isEmpty then pure #[] else parseObjectIds rest manaUsage
    g.apply p (.activateManaAbility id (n - 1) mana costIds)
  | _ => throw manaUsage

def payLifeUsage : String := "usage: pay-life [<n>]"

/-- Pay `n` life (default 1) to add `n` `{C}` via a Channel-style special mana
ability (CR 605.3), or with no arguments choose the pay-life option of an
additional cost (CR 601.2b). -/
def applyPayLife (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  match commandTokens tokens with
  | [] =>
    match g.pending, g.proposedSpell.bind (fun prop => g.findObject? prop.spellId) with
    | .chooseAdditionalCost _, some spell =>
      let branches := (g.additionalChoiceCostFor? spell (g.baseCard spell)).getD #[]
      match branches.findIdx? (fun cs => cs.items.any fun | .payLife .. => true | _ => false) with
      | some idx => g.apply p (.chooseMode idx)
      | none => g.apply p (.payLifeForColorless 1)
    | _, _ => g.apply p (.payLifeForColorless 1)
  | [arg] =>
    match arg.toNat? with
    | some n => g.apply p (.payLifeForColorless n)
    | none => throw payLifeUsage
  | _ => throw payLifeUsage

def playUsage : String := "usage: play <id> [back]"

/-- Play the named land (or modal back-face land with `back`, CR 712.8b) from a
zone the player is allowed to play from. -/
def applyPlay (g : Game) (p : PlayerId) (tokens : List String) : Except String Game :=
  match commandTokens tokens with
  | [_] => applyObjectCommand g p tokens playUsage .playLand
  | [arg, "back"] => applyObjectCommand g p [arg] playUsage .playBackFaceLand
  | _ => .error playUsage

def unlockUsage : String := "usage: unlock <id> [left|right]"

/-- Unlock a locked door of a Room permanent you control as a special action
(CR 116.2m / 709.5). Specify `left` or `right`, or omit it when only one door
of that Room is locked. -/
def applyUnlock (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  match commandTokens tokens with
  | [arg, side] =>
    let some id := parseObjectId? arg | throw unlockUsage
    let _ ← requireObject g id
    match side.map Char.toLower with
    | "left" => g.apply p (.unlockDoor id false)
    | "right" => g.apply p (.unlockDoor id true)
    | _ => throw unlockUsage
  | [arg] =>
    let some id := parseObjectId? arg | throw unlockUsage
    let o ← requireObject g id
    let full := g.copiableValues o
    if !full.isRoomCard then
      g.apply p (.unlockDoor id false)
    else if !o.status.leftDoorUnlocked && o.status.rightDoorUnlocked then
      g.apply p (.unlockDoor id false)
    else if o.status.leftDoorUnlocked && !o.status.rightDoorUnlocked then
      g.apply p (.unlockDoor id true)
    else if o.status.leftDoorUnlocked && o.status.rightDoorUnlocked then
      g.apply p (.unlockDoor id false)
    else
      throw "Both doors are locked; specify which to unlock: unlock <id> left|right"
  | _ => throw unlockUsage

def activateUsage : String := "usage: activate <id> [n]"

/-- Activate a non-mana activated ability of the named object (a permanent,
a card in hand, or a card in a graveyard). `n` is the 1-based index of the
printed activated ability; omit it to activate the first non-mana ability. -/
def applyActivate (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  match commandTokens tokens with
  | [arg] =>
    match parseObjectId? arg with
    | none => throw activateUsage
    | some id =>
      let o ← requireObject g id
      let abs := g.activatedAbilitiesOf o
      let idx := (abs.findIdx? (fun ab => !Game.isManaActivation ab)).getD 0
      g.apply p (.activate id idx)
  | [arg, ntok] =>
    match parseObjectId? arg, ntok.toNat? with
    | none, _ => throw activateUsage
    | _, none => throw activateUsage
    | _, some 0 => throw activateUsage
    | some id, some n =>
      let _ ← requireObject g id
      g.apply p (.activate id (n - 1))
  | _ => throw activateUsage

def sacrificeUsage : String := "usage: sacrifice <id>"

/-- After `pay`, sacrifice the named creature or artifact to finish activating
or casting. With no id, choose the sacrifice option of an additional cost
(CR 601.2b). With an id, also sacrifice a creature a resolved trigger requires. -/
def applySacrifice (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  match commandTokens tokens with
  | [] =>
    match g.pending, g.proposedSpell.bind (fun prop => g.findObject? prop.spellId) with
    | .chooseAdditionalCost _, some spell =>
      let branches := (g.additionalChoiceCostFor? spell (g.baseCard spell)).getD #[]
      match branches.findIdx? (fun cs => cs.items.any fun | .sacrifice .. => true | _ => false) with
      | some idx => g.apply p (.chooseMode idx)
      | none => throw sacrificeUsage
    | _, _ => throw sacrificeUsage
  | [_] => applyObjectCommand g p tokens sacrificeUsage .sacrifice
  | _ => throw sacrificeUsage

def payExtraUsage : String := "usage: pay-extra"

/-- Pay extra generic mana rather than sacrifice or discard, as an additional
cost (CR 601.2b). -/
def applyPayExtra (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  match commandTokens tokens with
  | [] => g.apply p (.chooseAdditionalCost true)
  | _ => throw payExtraUsage

private def applyAdditionalChoiceOption (g : Game) (p : PlayerId) (tokens : List String)
    (usage : String) (matchesBranch : CostSpec → Bool) : Except String Game := do
  match commandTokens tokens with
  | [] =>
    match g.pending, g.proposedSpell.bind (fun prop => g.findObject? prop.spellId) with
    | .chooseAdditionalCost _, some spell =>
      let branches := (g.additionalChoiceCostFor? spell (g.baseCard spell)).getD #[]
      match branches.findIdx? matchesBranch with
      | some idx => g.apply p (.chooseMode idx)
      | none => throw usage
    | _, _ => throw usage
  | _ => throw usage

def forageUsage : String := "usage: forage"
def beholdUsage : String := "usage: behold"
def blightUsage : String := "usage: blight"

/-- Choose to forage as an additional cost (CR 601.2b / 701.61). -/
def applyForage (g : Game) (p : PlayerId) (tokens : List String) : Except String Game :=
  applyAdditionalChoiceOption g p tokens forageUsage fun cs => cs.items.contains .forage

/-- Choose to behold as an additional cost (CR 601.2b / 701.4), or accept a
pending optional behold cost. -/
def applyBehold (g : Game) (p : PlayerId) (tokens : List String) : Except String Game :=
  match commandTokens tokens, g.pending with
  | [], .resolutionChoice _ (.chooseOption (.optionalBehold _)) => g.apply p .accept
  | _, _ =>
    applyAdditionalChoiceOption g p tokens beholdUsage fun cs =>
      cs.items.any fun | .behold .. => true | _ => false

/-- Choose to blight as an additional cost (CR 601.2b / 701.68), or accept a
pending optional blight cost. -/
def applyBlight (g : Game) (p : PlayerId) (tokens : List String) : Except String Game :=
  match commandTokens tokens, g.pending with
  | [], .resolutionChoice _ (.chooseOption (.optionalBlight _)) => g.apply p .accept
  | _, _ =>
    applyAdditionalChoiceOption g p tokens blightUsage fun cs =>
      cs.items.any fun | .blight .. => true | _ => false

/-- True when `g.pending` expects a literal natural number `0..max` via
`ChoiceAnswer.mode n` rather than a 1-based menu index. -/
def isNumericChoicePending (g : Game) : Bool :=
  match g.pending with
  | .resolutionChoice _ (.chooseBool _ _ maxTimes ..) => maxTimes > 1
  | .resolutionChoice _ (.chooseOption (.counterModify _ _ (.moveCountersTo ..)))
  | .resolutionChoice _ (.chooseOption (.counterModify _ _ (.putUpTo ..)))
  | .resolutionChoice _ (.chooseOption (.assistPay _))
  | .resolutionChoice _ (.chooseOption (.secretBid ..))
  | .resolutionChoice _ (.chooseOption (.payLifeAmount ..))
  | .resolutionChoice _ (.chooseOption (.payPlayerCounters ..))
  | .resolutionChoice _ (.chooseOption (.payManaX ..))
  | .resolutionChoice _ (.chooseOption (.collectEvidenceX ..))
  | .resolutionChoice _ (.chooseOption (.numberRange ..))
  | .resolutionChoice _ (.chooseOption (.drawUpTo ..)) => true
  | _ => false

def modeUsage : String := "usage: mode <n>"

/-- Choose a mode of a modal spell or ability (CR 601.2b), or supply a literal
count/number when the pending prompt expects a numeric amount. Indexed modes
are 1-based. -/
def applyMode (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  let n ← parseNatArg tokens modeUsage
  if isNumericChoicePending g then
    g.apply p (.chooseMode n)
  else
    match n with
    | 0 => throw modeUsage
    | n => g.apply p (.chooseMode (n - 1))

def xUsage : String := "usage: x <n>"

/-- Choose a value for `{X}` (CR 107.3a / 601.2b), or supply a literal number
for numeric resolution prompts (such as life/counter/draw/bid/range choices). -/
def applyX (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  let n ← parseNatArg tokens xUsage
  match g.pending with
  | .resolutionChoice _ (.chooseOption (.assistPay _))
  | .resolutionChoice _ (.chooseOption (.secretBid ..))
  | .resolutionChoice _ (.chooseOption (.payManaX ..)) =>
    g.apply p (.chooseX n)
  | _ =>
    if isNumericChoicePending g then
      g.apply p (.chooseMode n)
    else
      g.apply p (.chooseX n)

def castUsage : String :=
  "usage: cast <id> [adventure|omen|back|prototype|right|fuse|sneak <attacker>|beam <creature>]"

/-- Begin casting the named spell (CR 601.2a), its Adventure (CR 716.3), Omen
(CR 721.3), modal back face (CR 712.8b), prototype (CR 702.160), split right
half (CR 709.3a), fused halves (CR 702.102a), sneak, or beam me up. Targets are
announced later with `target` (CR 601.2c). -/
def applyCast (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  match commandTokens tokens with
  | [_] => applyObjectCommand g p tokens castUsage .cast
  | [arg, "adventure"] => applyObjectCommand g p [arg] castUsage .castAdventure
  | [arg, "omen"] => applyObjectCommand g p [arg] castUsage .castOmen
  | [arg, "back"] => applyObjectCommand g p [arg] castUsage .castBackFace
  | [arg, "prototype"] => applyObjectCommand g p [arg] castUsage .castPrototyped
  | [arg, "right"] => applyObjectCommand g p [arg] castUsage .castSplitRight
  | [arg, "fuse"] => applyObjectCommand g p [arg] castUsage .castFused
  | [arg, "sneak", attacker] =>
    match parseObjectId? arg, parseObjectId? attacker with
    | some id, some a =>
      let _ ← requireObject g id
      let _ ← requireObject g a
      g.apply p (.castWithSneak id a)
    | _, _ => throw castUsage
  | [arg, "beam", creature] =>
    match parseObjectId? arg, parseObjectId? creature with
    | some id, some c =>
      let _ ← requireObject g id
      let _ ← requireObject g c
      g.apply p (.castWithBeamMeUp id c)
    | _, _ => throw castUsage
  | _ => throw castUsage

def targetUsage : String := "usage: target <id|name|opponent>"
def sequentialTargetUsage : String :=
  "Choose each instance of the word \"target\" in a separate target command (CR 601.2c)"
def divideTargetUsage : String := "usage: target <id|name|opponent> [amount] ..."

/-- Parse a CR 601.2c target: a permanent, graveyard-card, or stack-spell id,
a player name, or `opponent`. Card names match a current legal target. -/
def parseTarget (g : Game) (p : PlayerId) (token : String) : Except String Target := do
  let key := token.trimAscii.copy
  let lower := key.map Char.toLower
  if lower == "opponent" then
    return Target.player (g.opponent p)
  match g.players.find? (fun pl => pl.name.map Char.toLower == lower) with
  | some pl => return Target.player pl.id
  | none =>
    match parseObjectId? key with
    | some id =>
      match g.findObject? id with
      | none => throw "no such object"
      | some o =>
        if o.isOnBattlefield then return Target.permanent id
        else return Target.card id
    | none =>
      match g.objectAwaitingTargets with
      | none => throw targetUsage
      | some obj =>
        let named := (g.legalProposedTargets p obj).filter (fun t =>
          match t with
          | .player pid => (g.playerName pid).map Char.toLower == lower
          | .permanent oid | .card oid =>
            match g.findObject? oid with
            | some o => (g.name o).map Char.toLower == lower
            | none => false)
        match named.back? with
        | some t => return t
        | none => throw targetUsage

/-- Parse target/amount pairs for a divided-damage announcement (CR 601.2d). -/
def parseTargetAmountPairs (g : Game) (p : PlayerId) (tokens : List String) :
    Except String (Array (Target × Nat)) :=
  go tokens #[]
where
  go : List String → Array (Target × Nat) → Except String (Array (Target × Nat))
    | [], acc => if acc.isEmpty then .error divideTargetUsage else .ok acc
    | t :: n :: rest, acc =>
      match n.toNat? with
      | none => .error divideTargetUsage
      | some amt => do
        let tgt ← parseTarget g p t
        go rest (acc.push (tgt, amt))
    | _ :: [], _ => .error divideTargetUsage

/-- Announce every target of the current instance of the word “target”
(CR 601.2c), or every target of a divided-damage ability (CR 601.2d).
Further instances of the word use a later `target` command. “One or two
target creatures” uses one command with one or two names. -/
def applyTarget (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  let tokens := commandTokens tokens
  if let .resolutionChoice _ (.retargetStackObjects ..) := g.pending then
    match tokens with
    | [] => throw targetUsage
    | [arg] =>
      let t ← parseTarget g p arg
      match t with
      | .player pid => g.apply p (.chooseMode pid.idx)
      | .permanent id | .card id => g.apply p (.choosePermanents #[id])
    | args =>
      let ids ← parseObjectIds args targetUsage
      requireObjects g ids
      g.apply p (.choosePermanents ids)
  else if g.announcingDividedDamage then
    match tokens with
    | [arg] =>
      let t ← parseTarget g p arg
      g.apply p (.target t)
    | _ =>
      let pairs ← parseTargetAmountPairs g p tokens
      g.apply p (.divideDamage pairs)
  else if g.announcingSameWordMultiTargets then
    match tokens with
    | [] => throw targetUsage
    | [arg] =>
      let t ← parseTarget g p arg
      g.apply p (.target t)
    | args =>
      let ts ← args.foldlM (fun acc arg => do
        let t ← parseTarget g p arg
        pure (acc.push t)) #[]
      g.apply p (.targets ts)
  else
    match tokens with
    | [arg] =>
      let t ← parseTarget g p arg
      g.apply p (.target t)
    | _ :: _ :: _ => throw sequentialTargetUsage
    | _ => throw targetUsage

/-- Convoke (CR 702.51): `convoke <id> ...` taps those creatures to pay for
the spell being cast. -/
def applyConvoke (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  let ids ← parseObjectIds (commandTokens tokens) "usage: convoke <id> ..."
  requireObjects g ids
  g.apply p (.choosePermanents ids)

/-- Proliferate once (CR 701.34): `proliferate` chooses nothing;
`proliferate <id|player> ...` gives each another counter of each kind. -/
def applyProliferate (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  let ts ← (commandTokens tokens).foldlM (fun acc arg => do
    let t ← parseTarget g p arg
    pure (acc.push t)) #[]
  g.apply p (.targets ts)

def timeTravelUsage : String := "usage: timetravel [add <id> ...] [remove <id> ...]"

/-- Time travel once (CR 701.56a): `timetravel` chooses nothing;
`timetravel [add <id> ...] [remove <id> ...]` (or `remove ... add ...`) puts a time
counter on each `add` object and removes a time counter from each `remove` object. -/
def applyTimeTravel (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  match g.pending with
  | .chooseTimeTravel q _ =>
    if !g.decidesFor p q then
      match g.controllingPlayerOf? q with
      | some ctrl =>
        throw s!"{g.playerName ctrl} controls {g.playerName q} and makes their choices (CR 724.5)"
      | none =>
        throw s!"Only {g.playerName q} may time travel"
  | _ => throw "Not time to time travel (CR 701.56)"
  match commandTokens tokens with
  | [] => g.apply p (.timeTravel #[] #[])
  | kw :: rest =>
    if kw == "add" then
      let (addToks, remRest) := splitAtKeyword "remove" rest
      let addIds ← parseObjectIds addToks timeTravelUsage
      requireObjects g addIds
      let remIds ←
        match remRest with
        | none => pure #[]
        | some ts =>
          let ids ← parseObjectIds ts timeTravelUsage
          requireObjects g ids
          pure ids
      g.apply p (.timeTravel addIds remIds)
    else if kw == "remove" then
      let (remToks, addRest) := splitAtKeyword "add" rest
      let remIds ← parseObjectIds remToks timeTravelUsage
      requireObjects g remIds
      let addIds ←
        match addRest with
        | none => pure #[]
        | some ts =>
          let ids ← parseObjectIds ts timeTravelUsage
          requireObjects g ids
          pure ids
      g.apply p (.timeTravel addIds remIds)
    else throw timeTravelUsage

def scryUsage : String := "usage: scry [top <id> ...] [bottom <id> ...]"
def surveilUsage : String := "usage: surveil [top <id> ...] [graveyard <id> ...]"
def fatesealUsage : String := "usage: fateseal [top <id> ...] [bottom <id> ...]"

inductive LibraryPileKind where
  | scry
  | surveil
  | fateseal
deriving DecidableEq

/-- Shared pile-splitting parser for `scry` (CR 701.22, second keyword `bottom`),
`surveil` (CR 701.25, second keyword `graveyard`), and `fateseal` (CR 701.29,
second keyword `bottom`). -/
def applyLibraryPileLook (g : Game) (p : PlayerId) (tokens : List String)
    (kind : LibraryPileKind) : Except String Game := do
  let (q, libraryOwner, n) ←
    match g.pending, kind with
    | .scry q n _, .scry => pure (q, q, n)
    | .surveil q n _, .surveil => pure (q, q, n)
    | .fateseal q opp n _, .fateseal => pure (q, opp, n)
    | .surveil .., .scry => throw "You are surveilling, not scrying; use surveil (CR 701.25)"
    | .fateseal .., .scry => throw "You are fatesealing, not scrying; use fateseal (CR 701.29)"
    | .scry .., .surveil => throw "You are scrying, not surveilling; use scry (CR 701.22)"
    | .fateseal .., .surveil => throw "You are fatesealing, not surveilling; use fateseal (CR 701.29)"
    | .scry .., .fateseal => throw "You are scrying, not fatesealing; use scry (CR 701.22)"
    | .surveil .., .fateseal => throw "You are surveilling, not fatesealing; use surveil (CR 701.25)"
    | _, .scry => throw "Not time to scry (CR 701.22)"
    | _, .surveil => throw "Not time to surveil (CR 701.25)"
    | _, .fateseal => throw "Not time to fateseal (CR 701.29)"
  let verb :=
    match kind with
    | .scry => "scry"
    | .surveil => "surveil"
    | .fateseal => "fateseal"
  if !g.decidesFor p q then
    match g.controllingPlayerOf? q with
    | some ctrl =>
      throw s!"{g.playerName ctrl} controls {g.playerName q} and makes their choices (CR 724.5)"
    | none =>
      throw s!"Only {g.playerName q} may {verb}"
  let usage :=
    match kind with
    | .scry => scryUsage
    | .surveil => surveilUsage
    | .fateseal => fatesealUsage
  let secondKw :=
    match kind with
    | .surveil => "graveyard"
    | .scry | .fateseal => "bottom"
  let mkAction (top other : Array ObjectId) : Action :=
    match kind with
    | .scry => .scry top other
    | .surveil => .surveil top other
    | .fateseal => .fateseal top other
  let looked := g.scryLookedIds libraryOwner n
  match commandTokens tokens with
  | [] => g.apply p (mkAction looked #[])
  | kw :: rest =>
    if kw == secondKw then
      let (otherToks, topRest) := splitAtKeyword "top" rest
      let otherIds ← parseObjectIds otherToks usage
      requireObjects g otherIds
      let topIds ←
        match topRest with
        | none => pure (looked.filter (fun id => !otherIds.contains id))
        | some [] => pure #[]
        | some ts =>
          let ids ← parseObjectIds ts usage
          requireObjects g ids
          pure ids
      g.apply p (mkAction topIds otherIds)
    else if kw == "top" then
      let (topToks, otherRest) := splitAtKeyword secondKw rest
      let topIds ← parseObjectIds topToks usage
      requireObjects g topIds
      let otherIds ←
        match otherRest with
        | none => pure (looked.filter (fun id => !topIds.contains id))
        | some [] => pure #[]
        | some ts =>
          let ids ← parseObjectIds ts usage
          requireObjects g ids
          pure ids
      g.apply p (mkAction topIds otherIds)
    else throw usage

/-- Finish a pending scry (CR 701.22). -/
def applyScry (g : Game) (p : PlayerId) (tokens : List String) : Except String Game :=
  applyLibraryPileLook g p tokens .scry

/-- Finish a pending surveil (CR 701.25). -/
def applySurveil (g : Game) (p : PlayerId) (tokens : List String) : Except String Game :=
  applyLibraryPileLook g p tokens .surveil

/-- Finish a pending fateseal (CR 701.29). -/
def applyFateseal (g : Game) (p : PlayerId) (tokens : List String) : Except String Game :=
  applyLibraryPileLook g p tokens .fateseal

def discardUsage : String := "usage: discard <id>"

/-- Discard the named card from hand, or with no id choose the discard option
of an additional cost (CR 601.2b). -/
def applyDiscard (g : Game) (p : PlayerId) (tokens : List String) : Except String Game :=
  match commandTokens tokens with
  | [] =>
    match g.pending, g.proposedSpell.bind (fun prop => g.findObject? prop.spellId) with
    | .chooseAdditionalCost _, some spell =>
      let branches := (g.additionalChoiceCostFor? spell (g.baseCard spell)).getD #[]
      match branches.findIdx? (fun cs => cs.items.any fun | .discard .. => true | _ => false) with
      | some idx => g.apply p (.chooseMode idx)
      | none => throw discardUsage
    | _, _ => throw discardUsage
  | [_] => applyObjectCommand g p tokens discardUsage .discard
  | _ => throw discardUsage

def declineUsage : String := "usage: decline"
def conniveUsage : String := "usage: connive"
def altUsage : String := "usage: alt [none]"
def kickUsage : String := "usage: kick [<n>|none]"
def squadUsage : String := "usage: squad [<n>|none]"
def replicateUsage : String := "usage: replicate [<n>|none]"
def repeatUsage : String := "usage: repeat [<n>|none]"
def teamworkUsage : String := "usage: teamwork [none]"
def giftUsage : String := "usage: gift [name|opponent|none]"

/-- Announce whether to cast a spell using its alternative casting cost
(such as morph, impending, evoke, overload, cleave, bestow, warp, blitz, dash,
spectacle, freerunning, mutate, surge, prowl, emerge, escape, web-slinging,
mayhem, or `{0}`, CR 118.9a / 601.2b). Bare `alt` or `accept` uses the
alternative cost; `alt none` or `decline` pays the normal cost. -/
def applyAlt (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  if g.over then
    throw "The game is over"
  match g.pending with
  | .chooseAlternativeCast caster _ =>
    if !g.decidesFor p caster then
      match g.controllingPlayerOf? caster with
      | some ctrl =>
        throw s!"{g.playerName ctrl} controls {g.playerName caster} and makes their choices (CR 724.5)"
      | none =>
        throw s!"Only {g.playerName caster} may announce this alternative cost"
    match commandTokens tokens with
    | [] => g.apply p (.announceAlternativeCast true)
    | [arg] =>
      if arg.map Char.toLower == "none" then
        g.apply p (.announceAlternativeCast false)
      else throw altUsage
    | _ => throw altUsage
  | _ => throw "Not time to announce an alternative cast cost"

private def parseRepeatableCount (tokens : List String) (usage : String) : Except String Nat :=
  match commandTokens tokens with
  | [] => .ok 1
  | [arg] =>
    if arg.map Char.toLower == "none" then .ok 0
    else
      match arg.toNat? with
      | some n => .ok n
      | none => .error usage
  | _ => .error usage

private def applyRepeatableTag (g : Game) (p : PlayerId) (tokens : List String)
    (expected? : Option ParamKeywordTag) (label usage : String) : Except String Game := do
  if g.over then
    throw "The game is over"
  match g.pending with
  | .chooseRepeatableCost caster tag =>
    if expected?.any (· != tag) then
      throw s!"Not time to announce {label}"
    if !g.decidesFor p caster then
      match g.controllingPlayerOf? caster with
      | some ctrl =>
        throw s!"{g.playerName ctrl} controls {g.playerName caster} and makes their choices (CR 724.5)"
      | none =>
        throw s!"Only {g.playerName caster} may announce {label}"
    let n ← parseRepeatableCount tokens usage
    g.apply p (.announceRepeatableCost n)
  | _ => throw s!"Not time to announce {label}"

/-- Announce how many times to pay a spell's squad cost (CR 702.157a / 601.2b). -/
def applySquad (g : Game) (p : PlayerId) (tokens : List String) : Except String Game :=
  applyRepeatableTag g p tokens (some .squad) "squad" squadUsage

/-- Announce how many times to pay a spell's replicate cost (CR 702.56a / 601.2b). -/
def applyReplicate (g : Game) (p : PlayerId) (tokens : List String) : Except String Game :=
  applyRepeatableTag g p tokens (some .replicate) "replicate" replicateUsage

/-- Announce how many times to pay any repeatable optional additional cost
(multikicker, squad, replicate, etc., CR 601.2b). -/
def applyRepeat (g : Game) (p : PlayerId) (tokens : List String) : Except String Game :=
  applyRepeatableTag g p tokens none "a repeatable additional cost" repeatUsage

/-- Announce whether to pay a spell's optional teamwork cost (CR 702.194 / 601.2b).
Bare `teamwork` or `accept` announces teamwork; `teamwork none` or `decline` declines. -/
def applyTeamwork (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  if g.over then
    throw "The game is over"
  match g.pending with
  | .chooseTeamwork caster =>
    if !g.decidesFor p caster then
      match g.controllingPlayerOf? caster with
      | some ctrl =>
        throw s!"{g.playerName ctrl} controls {g.playerName caster} and makes their choices (CR 724.5)"
      | none =>
        throw s!"Only {g.playerName caster} may announce teamwork"
    match commandTokens tokens with
    | [] => g.apply p (.announceTeamwork true)
    | [arg] =>
      if arg.map Char.toLower == "none" then
        g.apply p (.announceTeamwork false)
      else throw teamworkUsage
    | _ => throw teamworkUsage
  | _ => throw "Not time to announce teamwork"

/-- Announce whether to pay a spell's kicker cost (CR 702.33a–b / 601.2b) or
how many times to pay multikicker (CR 702.33c / 601.2b). For kicker: bare
`kick` or `kick 1` kicks the spell; `kick none`, `kick 0`, or `decline` casts
without paying that kicker cost. For multikicker: bare `kick` pays once,
`kick <n>` pays `<n>` times, and `kick none`, `kick 0`, or `decline` pays 0
times. -/
def applyKick (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  if g.over then
    throw "The game is over"
  match g.pending with
  | .chooseKicker caster =>
    if !g.decidesFor p caster then
      match g.controllingPlayerOf? caster with
      | some ctrl =>
        throw s!"{g.playerName ctrl} controls {g.playerName caster} and makes their choices (CR 724.5)"
      | none =>
        throw s!"Only {g.playerName caster} may announce kicker"
    match commandTokens tokens with
    | [] => g.apply p (.announceKicker true)
    | [arg] =>
      if arg.map Char.toLower == "none" then
        g.apply p (.announceKicker false)
      else
        match arg.toNat? with
        | some 0 => g.apply p (.announceKicker false)
        | some 1 => g.apply p (.announceKicker true)
        | some _ =>
          throw "The kicker ability doesn't let you pay a kicker cost more than once (CR 702.33a)"
        | none => throw kickUsage
    | _ => throw kickUsage
  | .chooseRepeatableCost caster .multikicker =>
    if !g.decidesFor p caster then
      match g.controllingPlayerOf? caster with
      | some ctrl =>
        throw s!"{g.playerName ctrl} controls {g.playerName caster} and makes their choices (CR 724.5)"
      | none =>
        throw s!"Only {g.playerName caster} may announce multikicker"
    match commandTokens tokens with
    | [] => g.apply p (.announceRepeatableCost 1)
    | [arg] =>
      if arg.map Char.toLower == "none" then
        g.apply p (.announceRepeatableCost 0)
      else
        match arg.toNat? with
        | some n => g.apply p (.announceRepeatableCost n)
        | none => throw kickUsage
    | _ => throw kickUsage
  | _ => throw "Not time to announce kicker"

/-- Announce whether to promise a gift to an opponent while casting a spell
with gift (CR 702.174 / 601.2b). `gift <name>` promises the gift to that
opponent; bare `gift` or `gift opponent` promises it when there is a single
living opponent; `gift none` (or `decline`) declines to promise a gift. -/
def applyGift (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  if g.over then
    throw "The game is over"
  let caster ←
    match g.pending with
    | .chooseGift caster => pure caster
    | _ => throw "Not time to promise a gift"
  if !g.decidesFor p caster then
    match g.controllingPlayerOf? caster with
    | some ctrl =>
      throw s!"{g.playerName ctrl} controls {g.playerName caster} and makes their choices (CR 724.5)"
    | none =>
      throw s!"Only {g.playerName caster} may promise a gift"
  let toks := commandTokens tokens
  let opps := g.livingOpponents caster
  let promiseSoleOpponent : Except String Game :=
    match opps.toList with
    | [opp] => g.apply p (.announceGift (some opp.id))
    | [] => throw "No living opponent to promise a gift to (use decline or gift none)"
    | _ =>
      let names := String.intercalate " or " (opps.toList.map (·.name))
      throw s!"Multiple opponents in game; specify which one: gift <name> ({names})"
  match toks with
  | [] => promiseSoleOpponent
  | _ =>
    let joined := String.intercalate " " toks
    let lower := joined.map Char.toLower
    match g.players.find? (fun pl => pl.name.map Char.toLower == lower) with
    | some pl => g.apply p (.announceGift (some pl.id))
    | none =>
      match toks with
      | [arg] =>
        let argLower := arg.map Char.toLower
        if argLower == "none" then
          g.apply p (.announceGift none)
        else if argLower == "opponent" then
          promiseSoleOpponent
        else
          throw s!"No player named {arg}"
      | _ => throw giftUsage

/-- Decline an optional discard, attach, cast, put, connive, alternative cast,
kicker, repeatable cost, teamwork, gift, or choose no target for an “up to one”
instance of the word “target” (CR 115.1c / 601.2c / 702.33 / 702.174 / 702.194). -/
def applyDecline (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  match commandTokens tokens with
  | [] =>
    match g.pending with
    | .chooseAlternativeCast _ _ => g.apply p (.announceAlternativeCast false)
    | .chooseKicker _ => g.apply p (.announceKicker false)
    | .chooseGift _ => g.apply p (.announceGift none)
    | .chooseTeamwork _ => g.apply p (.announceTeamwork false)
    | _ => g.apply p .decline
  | _ => throw declineUsage

def acceptUsage : String := "usage: accept"
def chooseUsage : String := "usage: choose <id> ... | choose none"
def waterbendUsage : String := "usage: waterbend [<id> ...|none]"

/-- Agree to an optional action offered while casting or resolving an effect. -/
def applyAccept (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  match commandTokens tokens with
  | [] =>
    match g.pending with
    | .chooseAlternativeCast _ _ => g.apply p (.announceAlternativeCast true)
    | .chooseTeamwork _ => g.apply p (.announceTeamwork true)
    | _ => g.apply p .accept
  | _ => throw acceptUsage

/-- Choose cards or permanents for a choice made while an effect resolves, or
`choose none` to submit an empty selection (such as 0 taps for resolution-time
waterbend). -/
def applyChoose (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  match commandTokens tokens with
  | [arg] =>
    if arg.map Char.toLower == "none" then
      g.apply p (.choosePermanents #[])
    else
      let ids ← parseObjectIds [arg] chooseUsage
      requireObjects g ids
      g.apply p (.choosePermanents ids)
  | toks =>
    let ids ← parseObjectIds toks chooseUsage
    requireObjects g ids
    g.apply p (.choosePermanents ids)

/-- Tap untapped artifacts and/or creatures to help pay a waterbend cost
(CR 701.67a), or `waterbend` / `waterbend none` to tap zero permanents and pay
purely with mana (or accept/decline an optional waterbend additional cost). -/
def applyWaterbend (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  match commandTokens tokens with
  | [] =>
    match g.pending with
    | .payWard .. => g.apply p .payGeneric
    | .resolutionChoice _ (.chooseOption (.optionalWaterbend _)) => g.apply p .accept
    | _ => g.apply p (.choosePermanents #[])
  | [arg] =>
    if arg.map Char.toLower == "none" then
      match g.pending with
      | .payWard .. => g.apply p .payGeneric
      | .resolutionChoice _ (.chooseOption (.optionalWaterbend _)) => g.apply p .decline
      | _ => g.apply p (.choosePermanents #[])
    else
      let ids ← parseObjectIds [arg] waterbendUsage
      requireObjects g ids
      g.apply p (.choosePermanents ids)
  | toks =>
    let ids ← parseObjectIds toks waterbendUsage
    requireObjects g ids
    g.apply p (.choosePermanents ids)

/-- Have the entering Villain connive (Baron Strucker; MSH 422). -/
def applyConniveChoice (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  match commandTokens tokens with
  | [] =>
    match g.pending with
    | .resolutionChoice _ (.chooseBool prompt ..) =>
      if prompt.contains "connive" then g.apply p .accept
      else throw "Not time to have a Villain connive"
    | _ => throw "Not time to have a Villain connive"
  | _ => throw conniveUsage

def attachUsage : String := "usage: attach <id>"

/-- Attach the named Equipment you control to the creature waiting for one. -/
def applyAttach (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  if (commandTokens tokens).length != 1 then
    throw attachUsage
  match g.pending with
  | .resolutionChoice _ (.chooseObjects { action := .attachEquipment .., .. }) =>
    applyObjectCommand g p tokens attachUsage (fun id => .choosePermanents #[id])
  | _ => throw "Not time to choose permanents"

def keepUsage : String := "usage: keep [<id>]"

/-- Keep an opening hand, or choose which legendary permanent to keep
(CR 103.5 / 704.5j). -/
def applyKeep (g : Game) (p : PlayerId) (tokens : List String) : Except String Game := do
  match g.pending, commandTokens tokens with
  | .chooseLegend _ _ _, [_] =>
    applyObjectCommand g p tokens keepUsage .keepLegend
  | .chooseLegend _ _ _, _ => throw keepUsage
  | _, [] => g.apply p .keep
  | _, _ => throw keepUsage

/-- Game after `autopay`, and the `tap`/`pay` lines that produced it. -/
structure AutopayResult where
  game : Game
  commands : Array String

/-- Accepted `tap` line for one mana ability so `--output` can replay it. -/
def tapCommand (id : ObjectId) (m : ManaType) : String :=
  s!"tap {id} {m.letter}"

def autopayUsage : String := "usage: autopay"

/-- Whether the locked-in cost is payable from the current pool. -/
def canPayProposed (g : Game) (p : PlayerId) (prop : ProposedSpell) : Bool :=
  (g.findPlayer? p).any (·.manaPool.canPay prop.cost (spend := g.proposedManaSpend prop))

/-- Stable insertion sort of planned mana steps by `Game.betterManaTap` so
one-shot `autopay` emits noncreatures before creatures and colorless before
colored in deterministic order. -/
private def orderPlanSteps (g : Game) (avoidArtifacts : Bool)
    (steps : Array (GameObject × TapManaChoice)) : Array (GameObject × TapManaChoice) :=
  steps.foldl (fun out item =>
    let pos :=
      (out.findIdx? (fun cur =>
        g.betterManaTap item.1 item.2.primaryType cur.1 cur.2.primaryType
          (avoidArtifacts := avoidArtifacts))).getD out.size
    (out.extract 0 pos).push item ++ out.extract pos out.size) #[]

/-- Fallback step-by-step mana activation loop when a mana ability triggers a
mid-payment change or no single static plan covers the cost. -/
private def applyAutopayStepwise (g : Game) (p : PlayerId) (fuel : Nat) (cmds : Array String) :
    Except String AutopayResult := do
  match fuel with
  | 0 => throw "Could not finish paying the cost"
  | n + 1 =>
    match g.pending with
    | .activateManaAbilities caster =>
      if caster != p then
        throw s!"Only {g.playerName caster} may pay (CR 601.2h)"
      match Agent.chooseManaPayment g p with
      | some (.tapForMana id m) =>
        let g ← applyTap g p [toString id, m.letter]
        applyAutopayStepwise g p n (cmds.push (tapCommand id m))
      | some (.activateManaAbility id abilityIdx mana #[]) =>
        let letters := String.join (mana.toList.map ManaType.letter)
        let cmd := s!"mana {id} {abilityIdx + 1} {letters}"
        let g ← applyManaAbility g p [toString id, toString (abilityIdx + 1), letters]
        applyAutopayStepwise g p n (cmds.push cmd)
      | some .pay =>
        match g.proposedSpell with
        | some prop =>
          if !canPayProposed g p prop then
            throw s!"{g.playerName p} cannot pay {prop.cost}"
          let g ← g.apply p .pay
          return { game := g, commands := cmds.push "pay" }
        | none =>
          let g ← g.apply p .pay
          return { game := g, commands := cmds.push "pay" }
      | _ =>
        match g.proposedSpell with
        | some prop => throw s!"{g.playerName p} cannot pay {prop.cost}"
        | none => throw "No spell or ability is waiting to be paid for (CR 601.2h)"
    | .chooseMode _ => throw "Choose a mode first (CR 601.2b)"
    | .chooseX _ => throw "Choose a value for X first (CR 107.3a / 601.2b)"
    | .chooseTargets _ => throw "Choose a target first (CR 601.2c)"
    | .chooseAdditionalCost _ => throw "Choose an additional cost first (CR 601.2b)"
    | .chooseAlternativeCast _ _ => throw "Choose whether to pay the alternative cost first (CR 601.2b)"
    | .chooseKicker _ => throw "Choose whether to kick the spell first (CR 702.33 / 601.2b)"
    | .chooseRepeatableCost _ .multikicker =>
      throw "Choose how many times to pay multikicker first (CR 702.33c / 601.2b)"
    | .chooseRepeatableCost _ .squad =>
      throw "Choose how many times to pay squad first (CR 702.157a / 601.2b)"
    | .chooseRepeatableCost _ .replicate =>
      throw "Choose how many times to pay replicate first (CR 702.56a / 601.2b)"
    | .chooseRepeatableCost _ _ =>
      throw "Choose how many times to pay the repeatable additional cost first (CR 601.2b)"
    | .chooseGift _ => throw "Choose whether to promise a gift first (CR 702.174 / 601.2b)"
    | .chooseTeamwork _ => throw "Choose whether to pay teamwork first (CR 702.194 / 601.2b)"
    | _ => throw "No spell or ability is waiting to be paid for (CR 601.2h)"

/-- Activate mana abilities chosen by `ManaSolver.planManaPayment` in a single
solve, then pay (CR 601.2g–h). Falls back cleanly to `applyAutopayStepwise` if a
mana ability mutates the board/pool mid-plan or cannot be solved statically.
Fails without changing the game if the cost cannot be paid. -/
def applyAutopaySteps (g : Game) (p : PlayerId) (fuel : Nat) (cmds : Array String) :
    Except String AutopayResult := do
  match g.pending with
  | .activateManaAbilities caster =>
    if caster != p then
      throw s!"Only {g.playerName caster} may pay (CR 601.2h)"
    match g.proposedSpell with
    | some prop =>
      if canPayProposed g p prop then
        if fuel == 0 then throw "Could not finish paying the cost"
        let g' ← g.apply p .pay
        return { game := g', commands := cmds.push "pay" }
      match g.planManaPayment p prop with
      | none => applyAutopayStepwise g p fuel cmds
      | some plan =>
        let avoidArtifacts : Bool :=
          prop.kind == .activatedAbility &&
            prop.activation.any (fun ab => (costPicksOf ab).contains .tapTwoUntappedArtifacts)
        let ordered := orderPlanSteps g avoidArtifacts plan.steps
        let mut cur := g
        let mut curCmds := cmds
        let mut remFuel := fuel
        let mut diverged := false
        for (src, ch) in ordered do
          if remFuel == 0 then
            throw "Could not finish paying the cost"
          match cur.pending, cur.proposedSpell with
          | .activateManaAbilities c, some curProp =>
            if c != p then
              diverged := true
              break
            if canPayProposed cur p curProp then
              break
          | _, _ =>
            diverged := true
            break
          let stepRes : Except String (Game × String) :=
            match ch.singleTapType? with
            | some m =>
              (applyTap cur p [toString src.id, m.letter]).map (·, tapCommand src.id m)
            | none =>
              let letters := String.join (ch.actionMana.toList.map ManaType.letter)
              let cmd := s!"mana {src.id} {ch.abilityIdx + 1} {letters}"
              (applyManaAbility cur p [toString src.id, toString (ch.abilityIdx + 1), letters]).map (·, cmd)
          match stepRes with
          | .ok (gNext, cmd) =>
            cur := gNext
            curCmds := curCmds.push cmd
            remFuel := remFuel - 1
          | .error _ =>
            diverged := true
            break
        if diverged then
          applyAutopayStepwise cur p remFuel curCmds
        else
          match cur.pending, cur.proposedSpell with
          | .activateManaAbilities c, some curProp =>
            if c == p && canPayProposed cur p curProp then
              if remFuel == 0 then throw "Could not finish paying the cost"
              let gDone ← cur.apply p .pay
              return { game := gDone, commands := curCmds.push "pay" }
            else
              applyAutopayStepwise cur p remFuel curCmds
          | _, _ =>
            applyAutopayStepwise cur p remFuel curCmds
    | none => applyAutopayStepwise g p fuel cmds
  | .chooseMode _ => throw "Choose a mode first (CR 601.2b)"
  | .chooseX _ => throw "Choose a value for X first (CR 107.3a / 601.2b)"
  | .chooseTargets _ => throw "Choose a target first (CR 601.2c)"
  | .chooseAdditionalCost _ => throw "Choose an additional cost first (CR 601.2b)"
  | .chooseAlternativeCast _ _ => throw "Choose whether to pay the alternative cost first (CR 601.2b)"
  | .chooseKicker _ => throw "Choose whether to kick the spell first (CR 702.33 / 601.2b)"
  | .chooseRepeatableCost _ .multikicker =>
    throw "Choose how many times to pay multikicker first (CR 702.33c / 601.2b)"
  | .chooseRepeatableCost _ .squad =>
    throw "Choose how many times to pay squad first (CR 702.157a / 601.2b)"
  | .chooseRepeatableCost _ .replicate =>
    throw "Choose how many times to pay replicate first (CR 702.56a / 601.2b)"
  | .chooseRepeatableCost _ _ =>
    throw "Choose how many times to pay the repeatable additional cost first (CR 601.2b)"
  | .chooseGift _ => throw "Choose whether to promise a gift first (CR 702.174 / 601.2b)"
  | .chooseTeamwork _ => throw "Choose whether to pay teamwork first (CR 702.194 / 601.2b)"
  | _ => throw "No spell or ability is waiting to be paid for (CR 601.2h)"

/-- Tap necessary mana sources (noncreatures first; colorless if usable) and
pay the current cost. Hidden Lair contributes `{U}` or `{B}` when that
ability can be activated. -/
def applyAutopay (g : Game) (p : PlayerId) (tokens : List String) :
    Except String AutopayResult :=
  match commandTokens tokens with
  | [] => applyAutopaySteps g p ((g.manaSources p).size + 1) #[]
  | _ => .error autopayUsage

/-- Issue `autopay` as the player who currently must act. -/
def applyAutopayAsActor (g : Game) (tokens : List String) : Except String AutopayResult := do
  let p ← actingPlayer g
  applyAutopay g p tokens

def shuffleUsage : String := "usage: shuffle [id ...]"
def orderUsage : String := "usage: order [id ...]"
def pickUsage : String := "usage: pick <id>"
def randomIndexUsage : String := "usage: random <n>"
def flipUsage : String := "usage: flip heads|tails"

/-- Apply a `--norandom` result as the current actor; any actor is accepted. -/
def applyAsAnyActor (g : Game) (action : Action) : Except String Game :=
  match g.actor with
  | some p => g.apply p action
  | none =>
    if g.players.isEmpty then .error "No random event is waiting for a result"
    else g.apply ⟨0⟩ action

def applySupplyOrder (g : Game) (ids : Array ObjectId) : Except String Game :=
  applyAsAnyActor g (.supplyOrder ids)

def applySupplyIndex (g : Game) (i : Nat) : Except String Game :=
  applyAsAnyActor g (.supplyIndex i)

/-- `shuffle` / `order` with no ids keep the current order. -/
def applySuppliedOrder (g : Game) (tokens : List String) (usage : String) :
    Except String Game := do
  let tokens := commandTokens tokens
  if tokens.isEmpty then
    applySupplyOrder g #[]
  else
    let ids ← parseObjectIds tokens usage
    applySupplyOrder g ids

/-- `shuffle` with no ids keeps the current library order. -/
def applyShuffle (g : Game) (tokens : List String) : Except String Game :=
  applySuppliedOrder g tokens shuffleUsage

/-- `order` with no ids keeps the current relative order. -/
def applyOrder (g : Game) (tokens : List String) : Except String Game :=
  applySuppliedOrder g tokens orderUsage

def applyPick (g : Game) (tokens : List String) : Except String Game := do
  let id ← parseRequiredObjectId tokens pickUsage
  applySupplyOrder g #[id]

def applyRandomIndex (g : Game) (tokens : List String) : Except String Game := do
  applySupplyIndex g (← parseNatArg tokens randomIndexUsage)

def applyFlip (g : Game) (tokens : List String) : Except String Game := do
  match commandTokens tokens with
  | ["heads"] | ["head"] => applySupplyIndex g 0
  | ["tails"] | ["tail"] => applySupplyIndex g 1
  | _ => throw flipUsage

/-- Whether the defending player has any legal non-empty blocker declaration.
An attacker that requires multiple blockers can be blocked only when enough
individually eligible creatures are available. -/
def hasLegalBlock (g : Game) : Bool :=
  let blockerP := g.currentBlockersPlayer
  g.battlefield.any (fun attacker =>
    attacker.status.attacking &&
      let defP := g.defendingPlayerOf attacker
      (defP == blockerP || g.areTeammates defP blockerP) &&
        let eligible := g.battlefield.filter (fun blocker => g.canBlock blocker attacker) |>.size
        eligible >= max 1 (g.minBlockersRequired attacker))
