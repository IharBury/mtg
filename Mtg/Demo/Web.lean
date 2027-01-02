import Mtg.Engine.Card.ParseOracle
import Mtg.Engine.Rules
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Demo.Render
import Mtg.Demo.Commands
import Mtg.Demo.Shortcuts
import Mtg.Demo.MatchupStrategy
import Mtg.Demo.WebJson

/-!
# Mtg.Demo.Web

Catalog-free, pure-Lean state machine and JSON protocol for the client-side
browser version of `Mtg.Demo`.

- Zero `IO`, zero `@[extern]`/`@[export]`, zero `Catalog` imports: cards for
  selected decks are parsed on demand via `Mtg.Engine.parseOracleCard` from
  canonical Oracle text (verified for 100% `BEq CardDef` round-trip by
  `lake exe oracle-roundtrip`).
- Reuses `Mtg.Engine.Game`, `Mtg.Engine.Agent`, `Mtg.Demo.Render`,
  `Mtg.Demo.Commands`, `Mtg.Demo.Shortcuts`, and `Mtg.Demo.MatchupStrategy`
  directly so browser gameplay, visibility redaction, heuristic AI, matchup
  strategies, and replayable `--output` scripts stay 100% faithful to
  `mtg-demo`.
-/

namespace Mtg.Demo.Web

open Mtg.Engine
open Mtg.Engine.Game
open Mtg.Demo
open Mtg.Demo.Render
open Mtg.Demo.WebJson
open Mtg.Demo.WebJson.Json

/-! ### Session Types -/

inductive WebMode where
  | interactive
  | multiplayer
  | auto
deriving DecidableEq, BEq, Inhabited

def WebMode.toStr : WebMode → String
  | .interactive => "interactive"
  | .multiplayer => "multiplayer"
  | .auto => "auto"

def WebMode.parse? (s : String) : Option WebMode :=
  match s.map Char.toLower with
  | "interactive" => some .interactive
  | "multiplayer" => some .multiplayer
  | "auto" => some .auto
  | _ => none

structure WebSeatSetup where
  name : String
  deckId : String
  deck : Array CardDef
  sideboard : Array CardDef
deriving Inhabited

inductive WebPhase where
  | empty
  | chooseDecider (players : Array WebSeatSetup)
  | chooseFirst (players : Array WebSeatSetup) (decider : Nat) (atRandom : Bool)
  | playing (g : Game) (rng : Rng) (hrng : rng.state ≠ 0)

instance : Inhabited WebPhase := ⟨.empty⟩

structure UndoEntry where
  phase : WebPhase
  passUntilGoals : Array PassUntilGoal
  recordedCommands : Array String
  pendingScript : List String
  autoStepCount : Nat

structure WebSession where
  mode : WebMode := .interactive
  constructed : Bool := false
  playerView : Bool := false
  norandom : Bool := false
  seed : UInt64 := 20260807
  setupPlayers : Array WebSeatSetup := #[]
  headerFlags : Array String := #[]
  phase : WebPhase := .empty
  strategy : Agent.Strategy := Agent.defaultStrategy
  passUntilGoals : Array PassUntilGoal := #[]
  recordedCommands : Array String := #[]
  pendingScript : List String := []
  autoStepCount : Nat := 0
  undoStack : Array UndoEntry := #[]

def initSession : WebSession := {}

/-! ### Help Text & Formatting Helpers -/

def webHelpText : String :=
  "Commands (identical to lake exe mtg-demo):
  help | state | visible [on|off]
  first <name> | decides <name>
  keep | keep <id> | mulligan | bottom <id> [id...] | top
  pass | main phase | attack step | your turn | my turn | ignore
  play <id> [back] | cast <id> [adventure|omen|back|prototype|right|fuse|sneak <att>|beam <cr>]
  tap <id> [id...] [W|U|B|R|G|C] | mana <id> <n> [mana|none] [id...]
  activate <id> [n] | unlock <id> [left|right] | suspend <id> | foretell <id> | plot <id> | companion
  autopay | pay | pay-extra | pay-life [<n>] | sacrifice [<id>] | discard [<id>]
  forage | behold | blight | convoke <id...> | improvise <id...> | waterbend [<id...>|none]
  target <id|name|opponent> [n] ... | mode <n> | x <n>
  alt [none] | kick [<n>|none] | squad [<n>|none] | replicate [<n>|none] | repeat [<n>|none]
  teamwork [none] | gift [name|opponent|none] | accept | decline | choose <id...> | name <text>
  attack [id...] [at <name|pw>] [exert ...] | noattack
  block [blocker attacker ...] | noblock | assign [src tgt n ...]
  stack <id...> | scry [top ...] [bottom ...] | surveil [top ...] [graveyard ...]
  fateseal [top ...] [bottom ...] | proliferate [...] | timetravel [add ...] [remove ...]
  shuffle [id...] | order [id...] | pick <id> | random <n> | flip heads|tails | concede"

private def stepKey : Step → String
  | .untap => "untap"
  | .upkeep => "upkeep"
  | .draw => "draw"
  | .precombatMain => "precombatMain"
  | .beginningOfCombat => "beginningOfCombat"
  | .declareAttackers => "declareAttackers"
  | .declareBlockers => "declareBlockers"
  | .combatDamage => "combatDamage"
  | .endOfCombat => "endOfCombat"
  | .postcombatMain => "postcombatMain"
  | .end => "end"
  | .cleanup => "cleanup"

private def manaTypeLetter : ManaType → String
  | .colored .white => "W"
  | .colored .blue => "U"
  | .colored .black => "B"
  | .colored .red => "R"
  | .colored .green => "G"
  | .colorless => "C"

private def colorLetters (cs : ColorSet) : Array String :=
  (Color.all.filter cs.contains |>.map Color.letter).toArray

private def viewerFor (st : WebSession) (g : Game) : Option PlayerId :=
  match st.mode with
  | .auto => none
  | .interactive => humanView st.playerView
  | .multiplayer => currentView g st.playerView true

private def isHumanActor (mode : WebMode) (g : Game) : Bool :=
  if g.over then false
  else if g.pendingRandom?.isSome then true
  else
    match mode, g.actor with
    | .auto, _ => false
    | .multiplayer, some _ => true
    | .interactive, some p => p == ⟨0⟩
    | _, none => false

private def isAwaitingAgent (mode : WebMode) (g : Game) : Bool :=
  if g.over || g.pendingRandom?.isSome then false
  else
    match mode, g.actor with
    | .auto, some _ => true
    | .interactive, some p => p != ⟨0⟩
    | _, _ => false

private def hasPendingAutoStep (st : WebSession) (g : Game) : Bool :=
  if g.over || g.pendingRandom?.isSome then false
  else if st.mode == .auto || !st.pendingScript.isEmpty then false
  else if !isHumanActor st.mode g then false
  else
    let goals := activePassUntilGoals g st.passUntilGoals
    (autoTargetStep? g []).isSome ||
    (autoPayStep? g []).isSome ||
    shouldAutoNoAttack g [] ||
    shouldAutoNoBlock g [] ||
    (resumablePassUntilGoal? g goals).isSome ||
    shouldAutoPass g []

private def resolveRngStep (norandom : Bool) (g : Game)
    (rng : Rng) (hrng : rng.state ≠ 0) : { r : Rng // r.state ≠ 0 } × Game :=
  if norandom then (⟨rng, hrng⟩, g)
  else
    let res := g.resolvePendingRandom rng hrng
    (⟨res.1, g.resolvePendingRandom_ne_zero rng hrng⟩, res.2)

private def pushUndo (st : WebSession) : WebSession :=
  let entry : UndoEntry := {
    phase := st.phase
    passUntilGoals := st.passUntilGoals
    recordedCommands := st.recordedCommands
    pendingScript := st.pendingScript
    autoStepCount := st.autoStepCount
  }
  let trimmed :=
    if st.undoStack.size >= 40 then st.undoStack.extract (st.undoStack.size - 39) st.undoStack.size
    else st.undoStack
  { st with undoStack := trimmed.push entry }

/-! ### Deck Parsing & Strategy Detection -/

private def parseDeckOracleCards (oracleCards : Array String) : Except String (Array CardDef) := do
  let mut cache : Array (String × CardDef) := #[]
  let mut out : Array CardDef := #[]
  for raw in oracleCards do
    match cache.find? (fun (k, _) => k == raw) with
    | some (_, c) => out := out.push c
    | none =>
      match parseOracleCard raw with
      | .error e => throw s!"Card parse error: {e}"
      | .ok c =>
        cache := cache.push (raw, c)
        out := out.push c
  return out

private def detectMatchupSide? (deckId : String) (cards : Array CardDef) :
    Option AzoriusMomoCtrlSide :=
  match deckId.map Char.toLower with
  | "azorius-momo" | "azorius-momo-vs-4c-control" => some .azoriusMomo
  | "4c-control" | "4c-control-vs-azorius-momo" => some .fourColorControl
  | _ =>
    let hasMomo := cards.any (·.name == "Momo, Friendly Flier")
    let hasQuantum := cards.any (·.name == "Quantum Riddler")
    let hasTablet := cards.any (·.name == "Tablet of Discovery")
    let hasDefeat := cards.any (·.name == "Inevitable Defeat")
    if cards.size == 60 && hasMomo && hasQuantum then some .azoriusMomo
    else if cards.size == 60 && hasTablet && hasDefeat then some .fourColorControl
    else none

private def strategyForWebSeats (players : Array WebSeatSetup) : Agent.Strategy :=
  if h : players.size = 2 then
    match detectMatchupSide? (players[0]'(by omega)).deckId (players[0]'(by omega)).deck,
          detectMatchupSide? (players[1]'(by omega)).deckId (players[1]'(by omega)).deck with
    | some .azoriusMomo, some .fourColorControl => azoriusMomoVs4cControlStrategy ⟨0⟩ ⟨1⟩
    | some .fourColorControl, some .azoriusMomo => azoriusMomoVs4cControlStrategy ⟨1⟩ ⟨0⟩
    | _, _ => Agent.defaultStrategy
  else Agent.defaultStrategy

private def assignWebDecider (players : Array WebSeatSetup) (seed : UInt64)
    (specified : Option Nat) : Nat :=
  match specified with
  | some i => if i < players.size then i else 0
  | none =>
    match players.size with
    | 0 => 0
    | n =>
      let (_, r) := (Rng.ofSeed seed).next (Rng.ofSeed_ne_zero seed)
      r.toNat % n

private def duplicateName? (players : Array WebSeatSetup) : Option String :=
  let rec scan (lower orig : String) (j : Nat) : Option String :=
    if hj : j < players.size then
      if (players[j]'hj).name.map Char.toLower == lower then some orig
      else scan lower orig (j + 1)
    else none
  termination_by players.size - j
  let rec go (i : Nat) : Option String :=
    if hi : i < players.size then
      let orig := (players[i]'hi).name
      match scan (orig.map Char.toLower) orig (i + 1) with
      | some dup => some dup
      | none => go (i + 1)
    else none
  termination_by players.size - i
  go 0

private def parseSeatName? (players : Array WebSeatSetup) (name : String) : Option Nat :=
  let lower := name.map Char.toLower
  players.findIdx? (fun s => s.name.map Char.toLower == lower)

private def buildHeaderFlags (mode : WebMode) (constructed playerView norandom : Bool)
    (seed : UInt64) (deciderName? : Option String) (players : Array WebSeatSetup) :
    Array String :=
  Id.run do
    let mut parts : Array String := #[]
    if constructed then parts := parts.push "--constructed"
    for p in players do
      parts := parts.push s!"--name {p.name} --deck {p.deckId}"
    match mode with
    | .interactive => parts := parts.push "--interactive"
    | .multiplayer => parts := parts.push "--multiplayer"
    | .auto => parts := parts.push "--auto"
    if playerView then parts := parts.push "--visible"
    if norandom then parts := parts.push "--norandom"
    else parts := parts.push s!"--seed {seed}"
    match deciderName? with
    | some nm => parts := parts.push s!"--decides {nm}"
    | none => pure ()
    return #[String.intercalate " " parts.toList]

/-! ### Per-Object Legal Action Discovery -/

private def mkActionJson (label command kind : String) (style : String := "default") : String :=
  rawObj #[
    ("label", rawStr label),
    ("command", rawStr command),
    ("kind", rawStr kind),
    ("style", rawStr style)
  ]

private def shortenLabel (s : String) (maxLen : Nat := 44) : String :=
  if s.length <= maxLen then s
  else (s.take (maxLen - 1)).copy ++ "…"

private def legalPlayCardActions (g : Game) (p : PlayerId) (o : GameObject) : Array String :=
  Id.run do
    let mut acts : Array String := #[]
    if (g.apply p (.playLand o.id)).isOk then
      acts := acts.push (mkActionJson "Play Land" s!"play {o.id}" "play" "primary")
    if (g.apply p (.playBackFaceLand o.id)).isOk then
      acts := acts.push (mkActionJson "Play Back Land" s!"play {o.id} back" "play" "primary")
    if (g.apply p (.cast o.id)).isOk then
      let castLabel :=
        if o.zone == .graveyard o.owner then
          let face := g.baseCard o
          let fbCosts := g.playableFlashbackCosts o face (g.flashbackUntilEot o)
          if let some cs := fbCosts[0]? then
            let mc := cs.manaCost
            if mc.symbols.isEmpty then "Flashback" else s!"Flashback {mc}"
          else if !(g.playableEscapeCosts p o face).isEmpty then "Escape"
          else if !(g.playableHarmonizeCosts o face (g.harmonizeUntilEot o)).isEmpty then "Harmonize"
          else if g.hasJumpStartInGraveyardForFace p o face then "Jump-Start"
          else "Cast from GY"
        else if o.zone == .exile then
          "Cast from Exile"
        else
          "Cast"
      acts := acts.push (mkActionJson castLabel s!"cast {o.id}" "cast" "primary")
    if (g.apply p (.castAdventure o.id)).isOk then
      let advName := (o.printed.adventure.map (·.name)).getD "Adventure"
      acts := acts.push (mkActionJson s!"Cast {shortenLabel advName 24}" s!"cast {o.id} adventure" "cast" "accent")
    if (g.apply p (.castOmen o.id)).isOk then
      acts := acts.push (mkActionJson "Cast Omen" s!"cast {o.id} omen" "cast" "accent")
    if (g.apply p (.castBackFace o.id)).isOk then
      let backName := (o.printed.otherFace.map (·.name)).getD "Back"
      acts := acts.push (mkActionJson s!"Cast {shortenLabel backName 24}" s!"cast {o.id} back" "cast" "accent")
    if (g.apply p (.castPrototyped o.id)).isOk then
      acts := acts.push (mkActionJson "Cast Prototype" s!"cast {o.id} prototype" "cast" "accent")
    if (g.apply p (.castSplitRight o.id)).isOk then
      acts := acts.push (mkActionJson "Cast Right" s!"cast {o.id} right" "cast" "accent")
    if (g.apply p (.castFused o.id)).isOk then
      acts := acts.push (mkActionJson "Cast Fused" s!"cast {o.id} fuse" "cast" "accent")
    if (g.apply p (.suspend o.id)).isOk then
      acts := acts.push (mkActionJson "Suspend" s!"suspend {o.id}" "special")
    if (g.apply p (.foretell o.id)).isOk then
      acts := acts.push (mkActionJson "Foretell" s!"foretell {o.id}" "special")
    if (g.apply p (.plot o.id none)).isOk then
      acts := acts.push (mkActionJson "Plot" s!"plot {o.id}" "special")
    -- Non-battlefield activated abilities (e.g. Cycling, Channel, Unearth)
    let abs := g.activatedAbilitiesOf o
    for i in List.finRange abs.size do
      if (g.apply p (.activate o.id i.val)).isOk then
        let ab := abs[i.val]
        let lbl := shortenLabel (ActivatedAbility.toOracle {} ab) 40
        acts := acts.push (mkActionJson lbl s!"activate {o.id} {i.val + 1}" "activate")
    return acts

private def legalBattlefieldActions (g : Game) (p : PlayerId) (o : GameObject) : Array String :=
  Id.run do
    let mut acts : Array String := #[]
    -- Plain mana tap abilities (available during priority and activateManaAbilities)
    if g.pending == .none || g.pending == .activateManaAbilities p then
      let manaTypes := g.manaAbilitiesOf o
      let mut seen : Array ManaType := #[]
      for m in manaTypes do
        if !seen.contains m then
          seen := seen.push m
          if (g.apply p (.tapForMana o.id m)).isOk then
            let letter := manaTypeLetter m
            let cmd := if manaTypes.size == 1 then s!"tap {o.id}" else s!"tap {o.id} {letter}"
            acts := acts.push (mkActionJson s!"Tap → \{{letter}}" cmd "mana" "mana")
    -- Non-mana activated abilities (and turning face-down permanents face up)
    if g.pending == .none then
      let abs := g.activatedAbilitiesOf o
      for i in List.finRange abs.size do
        let ab := abs[i.val]
        if ab.manaProduction?.isNone then
          if (g.apply p (.activate o.id i.val)).isOk then
            let lbl := shortenLabel (ActivatedAbility.toOracle {} ab) 42
            acts := acts.push (mkActionJson lbl s!"activate {o.id} {i.val + 1}" "activate")
      if o.status.faceDown && (g.apply p (.activate o.id 0)).isOk then
        acts := acts.push (mkActionJson "Turn Face Up" s!"activate {o.id}" "special")
      -- Room door unlocking
      if (applyUnlock g p [toString o.id, "left"]).isOk then
        acts := acts.push (mkActionJson "Unlock Left Door" s!"unlock {o.id} left" "special")
      if (applyUnlock g p [toString o.id, "right"]).isOk then
        acts := acts.push (mkActionJson "Unlock Right Door" s!"unlock {o.id} right" "special")
    -- Resolution/cost choices that directly accept an object command
    match g.pending with
    | .chooseLegend q _ ids =>
      if q == p && ids.contains o.id then
        acts := acts.push (mkActionJson "Keep Legend" s!"keep {o.id}" "choice" "primary")
    | .resolutionChoice q (.payProposalCost _ .sacrificeArtifactOrCreature) =>
      if q == p && (g.apply p (.sacrifice o.id)).isOk then
        acts := acts.push (mkActionJson "Sacrifice" s!"sacrifice {o.id}" "choice" "danger")
    | .payWard q _ _ _ =>
      if q == p && (g.apply p (.sacrifice o.id)).isOk then
        acts := acts.push (mkActionJson "Sacrifice (Ward)" s!"sacrifice {o.id}" "choice" "danger")
    | _ => pure ()
    return acts

/-! ### Game Object & Zone Serialization -/

private def serializeCounters (o : GameObject) : String :=
  rawArr <| o.status.toCounterBag.map fun (k, n) =>
    rawObj #[("kind", rawStr k.oracleName), ("count", rawNat n)]

private def serializePlayerCounters (pl : Player) : String :=
  rawArr <| pl.counters.map fun (k, n) =>
    rawObj #[("kind", rawStr k.oracleName), ("count", rawNat n)]

private def serializeManaPool (mp : ManaPool) : String :=
  rawObj #[
    ("W", rawNat mp.white),
    ("U", rawNat mp.blue),
    ("B", rawNat mp.black),
    ("R", rawNat mp.red),
    ("G", rawNat mp.green),
    ("C", rawNat mp.colorless),
    ("total", rawNat mp.total),
    ("text", rawStr (toString mp))
  ]

private def visibleCardFace (g : Game) (o : GameObject) (viewer : Option PlayerId) : CardDef :=
  if o.zone == .exile && o.status.faceDown && canSeeExiledObject g o viewer then
    g.playBaseCard o
  else g.baseCard o

private def visibleCardName (g : Game) (o : GameObject) (viewer : Option PlayerId) : String :=
  if o.zone == .exile && o.status.faceDown && canSeeExiledObject g o viewer then
    let face := g.playBaseCard o
    if o.printed.isToken then s!"{face.name} (token)" else face.name
  else g.nameWithToken o

private def visibleObjectRef (g : Game) (o : GameObject) (viewer : Option PlayerId) : String :=
  s!"{o.id} {visibleCardName g o viewer}"

private def serializeCardObject (g : Game) (o : GameObject) (actor? : Option PlayerId)
    (zoneKind : String) (viewer : Option PlayerId) : String :=
  let face := visibleCardFace g o viewer
  let isBf := o.isOnBattlefield
  let isCr := if isBf then g.isCreature o else face.isCreature
  let isLnd := if isBf then g.isLand o else face.isLand
  let isArt := if isBf then g.isArtifact o else face.isArtifact
  let isEnch := if isBf then g.isEnchantment o else face.isEnchantment
  let isPw := if isBf then g.isPlaneswalker o else face.isPlaneswalker
  let isBat := if isBf then g.isBattle o else face.isBattle
  let (pwOpt, tghOpt) : Option Int × Option Int :=
    if isCr then
      if isBf then
        let (pw, tgh) := g.snapshotPT o
        (some pw, some tgh)
      else
        match face.power, face.toughness with
        | some (.fixed p), some (.fixed t) => (some p, some t)
        | _, _ => (none, none)
    else (none, none)
  let ptText :=
    if isCr then
      if isBf then
        let (pw, tgh) := g.snapshotPT o
        s!"{pw}/{tgh}"
      else face.ptString
    else ""
  let typeLineStr := if isBf then g.typeLine o else face.typeLine
  let colors := colorLetters (if isBf then g.colors o else face.colors)
  let manaCostStr :=
    if face.manaCost.symbols.isEmpty then "" else toString face.manaCost
  let kws :=
    if isBf then KeywordAbility.toOracleList (g.effectiveKeywords o)
    else KeywordAbility.toOracleList face.keywords
  let actions : Array String :=
    match actor? with
    | none => #[]
    | some p =>
      if isBf then legalBattlefieldActions g p o
      else if g.pending == .none || (match g.pending with | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) then
        legalPlayCardActions g p o
      else
        match g.pending with
        | .resolutionChoice q (.payProposalCost _ (.discardCard _)) =>
          if q == p && (g.apply p (.discard o.id)).isOk then
            #[mkActionJson "Discard" s!"discard {o.id}" "choice" "danger"]
          else #[]
        | _ =>
          if g.pending == .none then #[]
          else if (g.apply p (.discard o.id)).isOk then
            #[mkActionJson "Discard" s!"discard {o.id}" "choice" "danger"]
          else #[]
  let attackDest? : Option String :=
    if o.status.attacking then
      match o.status.attackingTarget with
      | some (.planeswalker tid) | some (.battle tid) => some (objectRef g tid)
      | _ => some (g.playerName (g.defendingPlayerOf o))
    else none
  let linkedIds := (linkedExiledCards g o).map (fun e => rawNat e.id.raw)
  let attachedIds := (attachmentsOf g o.id).map (fun a => rawNat a.id.raw)
  let summaryLine :=
    if isBf then objectLine g o
    else if zoneKind == "exile" then exileLine g o
    else handLine g o.id
  let oracleText :=
    if o.status.faceDown && !canSeeExiledObject g o viewer && zoneKind == "exile" then ""
    else if o.status.faceDown && isBf then
      s!"Face-down {typeLineStr} {ptText}"
    else face.renderFullOracle
  let loyaltyVal? : Option Int :=
    if isPw then
      if isBf then some (Int.ofNat (o.status.counterCount .loyalty))
      else face.loyalty
    else none
  let defenseVal? : Option Nat :=
    if isBat then
      if isBf then some (o.status.counterCount .defense)
      else face.defense
    else none
  let cannotCastReason? : Option String :=
    match actor? with
    | some p =>
      if actions.isEmpty && g.pending == .none && (zoneKind == "graveyard" || zoneKind == "exile") then
        let hasAltZonePlay :=
          if zoneKind == "graveyard" then
            o.owner == p && (
              !(g.playableFlashbackCosts o face (g.flashbackUntilEot o)).isEmpty ||
              !(g.playableEscapeCosts p o face).isEmpty ||
              !(g.playableHarmonizeCosts o face (g.harmonizeUntilEot o)).isEmpty ||
              g.hasJumpStartInGraveyardForFace p o face ||
              !(g.legalGraveyardCastOptions p o face).isEmpty
            )
          else
            !(g.allPlayPermissionsFor p o).isEmpty || g.mayCastExiledBySource p o ||
              g.hasSelfStaticPlayFromZone p o face .exile
        if hasAltZonePlay then
          let checkRes :=
            if zoneKind == "exile" && face.isLand then
              if (g.allPlayPermissionsFor p o).any (·.landsAllowed) then
                g.apply p (.playLand o.id)
              else .ok g
            else
              g.apply p (.cast o.id)
          match checkRes with
          | .error e => some e
          | .ok _ => none
        else none
      else none
    | none => none
  rawObj #[
    ("id", rawNat o.id.raw),
    ("ref", rawStr (toString o.id)),
    ("name", rawStr (visibleCardName g o viewer)),
    ("owner", rawNat o.owner.idx),
    ("controller", rawOptNat ((g.controllerOf o).map (·.idx))),
    ("zone", rawStr zoneKind),
    ("manaCost", rawStr manaCostStr),
    ("typeLine", rawStr typeLineStr),
    ("colors", rawArr (colors.map rawStr)),
    ("isCreature", rawBool isCr),
    ("isLand", rawBool isLnd),
    ("isArtifact", rawBool isArt),
    ("isEnchantment", rawBool isEnch),
    ("isPlaneswalker", rawBool isPw),
    ("isBattle", rawBool isBat),
    ("isToken", rawBool o.printed.isToken),
    ("faceDown", rawBool o.status.faceDown),
    ("hidden", rawBool false),
    ("pt", rawStr ptText),
    ("power", rawOptInt pwOpt),
    ("toughness", rawOptInt tghOpt),
    ("loyalty", rawOptInt loyaltyVal?),
    ("defense", rawOptNat defenseVal?),
    ("damage", rawInt o.status.damage),
    ("tapped", rawBool o.status.tapped),
    ("summoningSickness", rawBool (isBf && g.hasSummoningSickness o)),
    ("attacking", rawBool o.status.attacking),
    ("attackTarget", rawOptStr attackDest?),
    ("blocked", rawBool o.status.blocked),
    ("blocking", rawArr (o.status.blocking.map fun b => rawNat b.raw)),
    ("attachedTo", rawOptNat (o.attachedTo.map (·.raw))),
    ("attachments", rawArr attachedIds),
    ("linkedExile", rawArr linkedIds),
    ("counters", serializeCounters o),
    ("keywords", rawArr (kws.toArray.map rawStr)),
    ("revealedInHand", rawBool (g.isIndividuallyRevealedInHand o.id)),
    ("exilePlayClause", rawStr (if zoneKind == "exile" then exilePlayPermissionClause g o else "")),
    ("exileUntilLeaves", rawStr (if zoneKind == "exile" then exileUntilLeavesClause g o else "")),
    ("summaryLine", rawStr summaryLine),
    ("oracleText", rawStr oracleText),
    ("cannotCastReason", rawOptStr cannotCastReason?),
    ("actions", rawArr actions)
  ]

private def serializeHiddenHandCard (owner : PlayerId) (idx : Nat) : String :=
  rawObj #[
    ("id", rawInt (-1 - Int.ofNat idx)),
    ("ref", rawStr ""),
    ("name", rawStr "Hidden Card"),
    ("owner", rawNat owner.idx),
    ("zone", rawStr "hand"),
    ("hidden", rawBool true),
    ("actions", rawArr #[])
  ]

private def serializeStackEntry (g : Game) (e : StackEntry) : String :=
  match g.findObject? e.objectId with
  | none =>
    rawObj #[
      ("id", rawNat e.objectId.raw),
      ("name", rawStr "(missing)"),
      ("controller", rawNat e.controller.idx),
      ("controllerName", rawStr (g.playerName e.controller)),
      ("summaryLine", rawStr (stackObjectLine g e true))
    ]
  | some o =>
    let face := g.baseCard o
    let isAb := o.triggeredAbility.isSome || o.abilityEffect.isSome
    let pt :=
      if !isAb && g.isCreature o then
        let (pw, tgh) := g.snapshotPT o
        s!"{pw}/{tgh}"
      else ""
    let targets := (List.finRange e.targets.size).toArray.map fun i =>
      rawStr (describeStackTarget g e i.val i.isLt)
    let srcRef? := o.sourceId.map (objectRef g)
    let oracleText := if isAb then (stackFaceExtras g o).trimAscii.copy else face.renderFullOracle
    rawObj #[
      ("id", rawNat o.id.raw),
      ("ref", rawStr (toString o.id)),
      ("name", rawStr (g.nameWithToken o)),
      ("controller", rawNat e.controller.idx),
      ("controllerName", rawStr (g.playerName e.controller)),
      ("isAbility", rawBool isAb),
      ("typeLine", rawStr (if isAb then "Ability" else g.typeLine o)),
      ("manaCost", rawStr (if isAb || face.manaCost.symbols.isEmpty then "" else toString face.manaCost)),
      ("colors", rawArr ((colorLetters (g.colors o)).map rawStr)),
      ("pt", rawStr pt),
      ("targets", rawArr targets),
      ("sourceRef", rawOptStr srcRef?),
      ("summaryLine", rawStr (stackObjectLine g e true)),
      ("oracleText", rawStr oracleText)
    ]

/-! ### Structured Prompt Serialization -/

private def pendingBlocksText (g : Game) (viewer : Option PlayerId) : String :=
  let blocks : List (Option String) := [
    pendingCostLine g,
    combatDamageAssignmentBlock g,
    legendRuleBlock g,
    triggerOrderBlock g,
    librarySearchBlock g viewer,
    libraryPlacementBlock g,
    objectChoiceBlock g viewer,
    playerChoiceBlock g,
    additionalCostChoiceBlock g,
    alternativeCastChoiceBlock g,
    kickerChoiceBlock g,
    repeatableCostChoiceBlock g,
    teamworkChoiceBlock g,
    giftChoiceBlock g,
    replacementChoiceBlock g,
    scryLookBlock g viewer
  ]
  String.intercalate "\n\n" (blocks.filterMap id)

private def serializeCandidate (label command : String) (id? : Option ObjectId := none)
    (detail : String := "") (targetArg? : Option String := none) : String :=
  rawObj #[
    ("id", rawOptNat (id?.map (·.raw))),
    ("label", rawStr label),
    ("command", rawStr command),
    ("detail", rawStr detail),
    ("targetArg", rawOptStr targetArg?)
  ]

private def serializeTargetCandidates (g : Game) (p : PlayerId) (obj : GameObject) : Array String :=
  (g.legalProposedTargets p obj).map fun t =>
    let arg := targetCommandArg g p t
    match t with
    | .player pid =>
      serializeCandidate (g.playerName pid) s!"target {arg}" none "Player" (some arg)
    | .permanent oid | .card oid =>
      let lbl := objectRef g oid
      let det :=
        match g.findObject? oid with
        | some o =>
          if o.isOnBattlefield then s!"{g.typeLine o}" ++ (if g.isCreature o then let (pw, tgh) := g.snapshotPT o; s!" {pw}/{tgh}" else "")
          else zoneLabel g o.zone
        | none => ""
      serializeCandidate lbl s!"target {arg}" (some oid) det (some arg)

private def attackDestinationOptions (g : Game) (p : PlayerId) : Array String :=
  Id.run do
    let mut out : Array String := #[]
    for pl in g.players do
      if pl.id != p && g.stillInGame pl.id then
        out := out.push (rawObj #[
          ("label", rawStr pl.name),
          ("arg", rawStr s!"at {pl.name}"),
          ("kind", rawStr "player"),
          ("id", rawNat pl.id.idx)
        ])
    for o in g.battlefield do
      if g.isPlaneswalker o && (g.controllerOf o) != some p then
        out := out.push (rawObj #[
          ("label", rawStr (objectRef g o.id)),
          ("arg", rawStr s!"at {o.id}"),
          ("kind", rawStr "planeswalker"),
          ("id", rawNat o.id.raw)
        ])
      else if g.isBattle o then
        out := out.push (rawObj #[
          ("label", rawStr (objectRef g o.id)),
          ("arg", rawStr s!"at {o.id}"),
          ("kind", rawStr "battle"),
          ("id", rawNat o.id.raw)
        ])
    return out

private def visibleCardNameSuggestions (g : Game) (viewer : Option PlayerId)
    (nonlandOnly : Bool := false) : Array String :=
  Id.run do
    let mut names : Array String := #[]
    let addCard (o : GameObject) (acc : Array String) : Array String :=
      let canSeeFaceDownExile := o.zone == .exile && o.status.faceDown && canSeeExiledObject g o viewer
      let face := if canSeeFaceDownExile then g.playBaseCard o else g.baseCard o
      if o.printed.isToken || (o.status.faceDown && !canSeeFaceDownExile) then acc
      else if nonlandOnly && face.isLand then acc
      else if face.name.isEmpty || acc.contains face.name then acc
      else acc.push face.name
    for o in g.battlefield do
      names := addCard o names
    for e in g.stack do
      if let some o := g.findObject? e.objectId then
        names := addCard o names
    for pl in g.players do
      for id in pl.graveyard do
        if let some o := g.findObject? id then
          names := addCard o names
      if canSeeZoneFaces viewer (.hand pl.id) || g.handRevealedThisTurn pl.id then
        for id in pl.hand do
          if let some o := g.findObject? id then
            names := addCard o names
      else
        for id in pl.hand do
          if g.isIndividuallyRevealedInHand id then
            if let some o := g.findObject? id then
              names := addCard o names
    for o in g.zoneObjects .exile do
      if !o.status.faceDown || canSeeExiledObject g o viewer then
        names := addCard o names
    return names

private def visibleCreatureTypeSuggestions (g : Game) : Array String :=
  Id.run do
    let mut out : Array String := #[]
    for o in g.battlefield do
      for st in g.subtypes o do
        if st.isCreatureType then
          let nm := st.englishName
          if !out.contains nm then
            out := out.push nm
    return out

private def objectCounterSummary (o : GameObject) : String :=
  let parts := o.status.toCounterBag.toList.map fun (k, n) => s!"{k.oracleName} ×{n}"
  String.intercalate ", " parts

private def playerCounterSummary (g : Game) (pl : Player) : String :=
  Id.run do
    let mut parts : List String := []
    let pois := g.teamPoison pl.id
    if pois > 0 then
      parts := parts ++ [s!"poison ×{pois}"]
    for (k, n) in pl.counters do
      if n > 0 && k != .poison then
        parts := parts ++ [s!"{k.oracleName} ×{n}"]
    return String.intercalate ", " parts

private def serializePrompt (st : WebSession) (g : Game) (viewer : Option PlayerId) : String :=
  Id.run do
  let actor? := g.actor
  let humanTurn := isHumanActor st.mode g
  let detailText := pendingBlocksText g viewer
  let hdr := header g viewer
  if g.over then
    let resText :=
      match g.result with
      | some (.won p) => s!"{g.playerName p} wins the game!"
      | some .draw => "The game ended in a draw."
      | none => "Game over."
    return rawObj #[
      ("kind", rawStr "over"),
      ("title", rawStr resText),
      ("text", rawStr hdr),
      ("humanTurn", rawBool false),
      ("quickActions", rawArr #[]),
      ("candidates", rawArr #[])
    ]
  else
    match g.pending with
    | .none =>
      let mut qacts : Array String := #[]
      if humanTurn then
        qacts := qacts.push (mkActionJson "Pass Priority" "pass" "pass" "primary")
        if let some p := actor? then
          if (g.apply p .companionToHand).isOk then
            qacts := qacts.push (mkActionJson "Put Companion in Hand ({3})" "companion" "special")
        qacts := qacts.push (mkActionJson "Main Phase" "main phase" "shortcut")
        qacts := qacts.push (mkActionJson "Attack Step" "attack step" "shortcut")
        if let some p := actor? then
          if nextTurnPlayer g != p then
            qacts := qacts.push (mkActionJson "Your Turn" "your turn" "shortcut")
          else
            qacts := qacts.push (mkActionJson "My Turn" "my turn" "shortcut")
        qacts := qacts.push (mkActionJson "Ignore Until My Main" "ignore" "shortcut")
      rawObj #[
        ("kind", rawStr "priority"),
        ("title", rawStr (s!"{g.playerName g.priority} has priority — {g.step.englishName}")),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr #[])
      ]
    | .declareMulligan p =>
      let qacts :=
        if humanTurn then #[
          mkActionJson "Keep Hand" "keep" "choice" "primary",
          mkActionJson "Mulligan" "mulligan" "choice" "secondary"
        ] else #[]
      rawObj #[
        ("kind", rawStr "mulligan"),
        ("title", rawStr s!"{g.playerName p}: Keep opening hand or take a mulligan? (CR 103.5)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr #[])
      ]
    | .putOnBottom p count =>
      let cands :=
        if humanTurn then
          let handIds := ((g.findPlayer? p).map (·.hand)).getD #[]
          handIds.filterMap fun id =>
            (g.findObject? id).map fun o =>
              serializeCandidate (objectRef g o.id) s!"bottom {o.id}" (some o.id) (g.baseCard o).typeLine
        else #[]
      rawObj #[
        ("kind", rawStr "put_on_bottom"),
        ("title", rawStr s!"{g.playerName p}: Put {count} card(s) on the bottom of your library (CR 103.5)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("minSelect", rawNat count),
        ("maxSelect", rawNat count),
        ("commandPrefix", rawStr "bottom"),
        ("quickActions", rawArr #[]),
        ("candidates", rawArr cands)
      ]
    | .activateManaAbilities p =>
      let canAutopay := (applyAutopayAsActor g []).isOk
      let canPayNow :=
        match g.proposedSpell, g.findPlayer? p with
        | some prop, some pl => pl.manaPool.canPay prop.cost (g.proposedManaSpend prop)
        | _, _ => false
      let mut qacts : Array String := #[]
      if humanTurn then
        if canAutopay then
          qacts := qacts.push (mkActionJson "Autopay & Complete" "autopay" "pay" "primary")
        if canPayNow then
          qacts := qacts.push (mkActionJson "Pay Cost" "pay" "pay" (if canAutopay then "secondary" else "primary"))
        else
          qacts := qacts.push (mkActionJson "Cancel / Reverse Proposal" "pay" "pay" "danger")
        if (g.apply p (.payLifeForColorless 1)).isOk then
          qacts := qacts.push (mkActionJson "Pay 1 Life → {C}" "pay-life 1" "mana")
      rawObj #[
        ("kind", rawStr "activate_mana"),
        ("title", rawStr s!"{g.playerName p}: Activate mana abilities and pay cost (CR 601.2g–h)"),
        ("text", rawStr detailText),
        ("pendingCost", rawOptStr (pendingCostNotation g)),
        ("canAutoPay", rawBool canAutopay),
        ("canPayNow", rawBool canPayNow),
        ("humanTurn", rawBool humanTurn),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr #[])
      ]
    | .declareAttackers =>
      let p := g.activePlayer
      let attackers := g.battlefield.filter (g.canAttack)
      let attackerJson := attackers.map fun o =>
        let (pw, tgh) := g.snapshotPT o
        rawObj #[
          ("id", rawNat o.id.raw),
          ("ref", rawStr (toString o.id)),
          ("name", rawStr (g.nameWithToken o)),
          ("pt", rawStr s!"{pw}/{tgh}"),
          ("mustAttack", rawBool (g.mustAttackIfAble o)),
          ("canExert", rawBool (g.canExertAsItAttacks o)),
          ("keywords", rawArr ((KeywordAbility.toOracleList (g.effectiveKeywords o)).toArray.map rawStr))
        ]
      let dests := attackDestinationOptions g p
      let mut qacts : Array String := #[]
      if humanTurn then
        if !attackers.isEmpty then
          qacts := qacts.push (mkActionJson s!"Attack with All ({attackers.size})" "attack" "combat" "primary")
        if (g.apply p (.declareAttackers #[])).isOk then
          qacts := qacts.push (mkActionJson "No Attackers" "noattack" "combat" "secondary")
      rawObj #[
        ("kind", rawStr "declare_attackers"),
        ("title", rawStr s!"{g.playerName p}: Declare attackers (CR 508.1)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("attackers", rawArr attackerJson),
        ("destinations", rawArr dests),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr #[])
      ]
    | .declareBlockers =>
      let defender := g.currentBlockersPlayer
      let attackers := g.battlefield.filter fun a =>
        a.status.attacking && g.defendingPlayerOf a == defender
      let blockers := g.battlefield.filter fun b =>
        g.isCreature b && g.controlledBy b defender && !b.status.tapped
      let attackersJson := attackers.map fun a =>
        let (pw, tgh) := g.snapshotPT a
        rawObj #[
          ("id", rawNat a.id.raw),
          ("ref", rawStr (toString a.id)),
          ("name", rawStr (g.nameWithToken a)),
          ("pt", rawStr s!"{pw}/{tgh}"),
          ("hasMenace", rawBool (g.hasMenace a)),
          ("keywords", rawArr ((KeywordAbility.toOracleList (g.effectiveKeywords a)).toArray.map rawStr))
        ]
      let blockersJson := blockers.filterMap fun b =>
        let legalAtts := attackers.filter (fun a => g.canBlock b a) |>.map (fun a => rawNat a.id.raw)
        if legalAtts.isEmpty then none
        else
          let (pw, tgh) := g.snapshotPT b
          some <| rawObj #[
            ("id", rawNat b.id.raw),
            ("ref", rawStr (toString b.id)),
            ("name", rawStr (g.nameWithToken b)),
            ("pt", rawStr s!"{pw}/{tgh}"),
            ("legalAttackers", rawArr legalAtts)
          ]
      let mut qacts : Array String := #[]
      if humanTurn then
        if hasLegalBlock g then
          qacts := qacts.push (mkActionJson "Auto-Block" "block" "combat" "primary")
        if (g.apply defender (.declareBlockers #[])).isOk then
          qacts := qacts.push (mkActionJson "No Blockers" "noblock" "combat" "secondary")
      rawObj #[
        ("kind", rawStr "declare_blockers"),
        ("title", rawStr s!"{g.playerName defender}: Declare blockers (CR 509.1)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("attackersToBlock", rawArr attackersJson),
        ("blockers", rawArr blockersJson),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr #[])
      ]
    | .assignCombatDamage p forAttackers =>
      let qacts :=
        if humanTurn then #[mkActionJson "Assign Default Damage" "assign" "combat" "primary"]
        else #[]
      rawObj #[
        ("kind", rawStr "assign_combat_damage"),
        ("title", rawStr s!"{g.playerName p}: Assign combat damage ({if forAttackers then "attackers" else "blockers"}, CR 510.1)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr #[])
      ]
    | .chooseTargets p =>
      let (cands, minN, maxN, canSkip, isDivided) :=
        match g.objectAwaitingTargets with
        | none => (#[], 1, 1, false, false)
        | some targetObj =>
          let spec := g.targetSpecOf targetObj
          let (lo, hi) := g.announcedTargetBounds targetObj
          let skip := g.canSkipCurrentOptionalSlot targetObj || g.canFinishOptionalTargets targetObj || spec.allowsZero
          (serializeTargetCandidates g p targetObj, lo, hi, skip, spec.dividedDamage?.isSome)
      let mut qacts : Array String := #[]
      if humanTurn && canSkip then
        qacts := qacts.push (mkActionJson "No Target / Done" "decline" "choice" "secondary")
      rawObj #[
        ("kind", rawStr "choose_targets"),
        ("title", rawStr (chooseTargetsPending g p).trimAscii.copy),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("minSelect", rawNat minN),
        ("maxSelect", rawNat maxN),
        ("canDecline", rawBool canSkip),
        ("isDivided", rawBool isDivided),
        ("commandPrefix", rawStr "target"),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr cands)
      ]
    | .chooseMode p =>
      let modeActs : Array String :=
        match g.proposedSpell.bind (fun prop => g.findObject? prop.spellId) with
        | none => #[]
        | some modeObj =>
          let legal := g.legalModes p modeObj
          let modeTexts : Array String :=
            match (g.baseCard modeObj).spellEffect.bind (·.modalSpec?) with
            | some ms => ms.modes.map (fun m => m.toOracle { capitalize := true })
            | none => #[]
          legal.map fun idx =>
            let desc := (modeTexts[idx]?).getD s!"Mode {idx + 1}"
            mkActionJson s!"{idx + 1}. {shortenLabel desc 56}" s!"mode {idx + 1}" "choice" "primary"
      rawObj #[
        ("kind", rawStr "choose_mode"),
        ("title", rawStr s!"{g.playerName p}: Choose a mode (CR 601.2b)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("quickActions", rawArr modeActs),
        ("candidates", rawArr #[])
      ]
    | .chooseX p =>
      let qacts :=
        if humanTurn then
          #[0, 1, 2, 3, 4, 5].map fun n =>
            mkActionJson s!"X = {n}" s!"x {n}" "choice" (if n == 1 then "primary" else "secondary")
        else #[]
      rawObj #[
        ("kind", rawStr "choose_x"),
        ("title", rawStr s!"{g.playerName p}: Choose a value for X (CR 107.3a)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("needsNumber", rawBool true),
        ("numberCommandPrefix", rawStr "x"),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr #[])
      ]
    | .scry p _ _ | .surveil p _ _ | .fateseal p _ _ _ =>
      let (kindStr, cmdStr, secondPile) :=
        match g.pending with
        | .scry .. => ("scry", "scry", "bottom")
        | .surveil .. => ("surveil", "surveil", "graveyard")
        | _ => ("fateseal", "fateseal", "bottom")
      let lookCards :=
        match libraryLook? g with
        | none => #[]
        | some look =>
          if !canSeeScry g viewer look.player then #[]
          else
            look.ids.filterMap fun id =>
              (g.findObject? id).map fun o =>
                serializeCardObject g o none "library" viewer
      let qacts :=
        if humanTurn then #[mkActionJson "Keep All on Top" cmdStr "choice" "primary"]
        else #[]
      rawObj #[
        ("kind", rawStr kindStr),
        ("title", rawStr s!"{g.playerName p}: {kindStr.capitalize} (CR 701)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("pileCommand", rawStr cmdStr),
        ("secondPile", rawStr secondPile),
        ("lookCards", rawArr lookCards),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr #[])
      ]
    | .chooseLegend p name ids =>
      let cands := ids.filterMap fun id =>
        (g.findObject? id).map fun o =>
          serializeCandidate (objectRef g o.id) s!"keep {o.id}" (some o.id) (objectLine g o)
      rawObj #[
        ("kind", rawStr "choose_legend"),
        ("title", rawStr s!"{g.playerName p}: Legend rule — choose one {name} to keep (CR 704.5j)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("quickActions", rawArr #[]),
        ("candidates", rawArr cands)
      ]
    | .chooseTriggerToStack p =>
      let wts := g.waitingTriggersOf p
      let cands := (List.finRange wts.size).toArray.map fun i =>
        let wt := wts[i.val]
        serializeCandidate (waitingTriggerLine g wt) s!"stack {wt.source.id}" (some wt.source.id) s!"Index {i.val}"
      rawObj #[
        ("kind", rawStr "trigger_order"),
        ("title", rawStr s!"{g.playerName p}: Order triggered abilities on the stack (CR 603.3b)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("minSelect", rawNat 1),
        ("maxSelect", rawNat wts.size),
        ("commandPrefix", rawStr "stack"),
        ("quickActions", rawArr #[]),
        ("candidates", rawArr cands)
      ]
    | .chooseKicker p =>
      let qacts :=
        if humanTurn then #[
          mkActionJson "Pay Kicker" "kick" "choice" "primary",
          mkActionJson "Decline Kicker" "decline" "choice" "secondary"
        ] else #[]
      rawObj #[
        ("kind", rawStr "kicker"),
        ("title", rawStr s!"{g.playerName p}: Pay kicker cost? (CR 702.33)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr #[])
      ]
    | .chooseRepeatableCost p tag =>
      let verb :=
        match tag with
        | .multikicker => "kick"
        | .squad => "squad"
        | .replicate => "replicate"
        | _ => "repeat"
      let qacts :=
        if humanTurn then #[
          mkActionJson "Decline (0)" "decline" "choice" "secondary",
          mkActionJson "Pay 1×" s!"{verb} 1" "choice" "primary",
          mkActionJson "Pay 2×" s!"{verb} 2" "choice" "secondary"
        ] else #[]
      rawObj #[
        ("kind", rawStr "repeatable_cost"),
        ("title", rawStr s!"{g.playerName p}: Choose repeatable cost count (CR 601.2b)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("needsNumber", rawBool true),
        ("numberCommandPrefix", rawStr verb),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr #[])
      ]
    | .chooseAlternativeCast p _ =>
      let qacts :=
        if humanTurn then #[
          mkActionJson "Use Alternative Cost" "alt" "choice" "primary",
          mkActionJson "Pay Normal Cost" "decline" "choice" "secondary"
        ] else #[]
      rawObj #[
        ("kind", rawStr "alternative_cast"),
        ("title", rawStr s!"{g.playerName p}: Alternative casting cost (CR 118.9a)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr #[])
      ]
    | .chooseTeamwork p =>
      let qacts :=
        if humanTurn then #[
          mkActionJson "Announce Teamwork" "teamwork" "choice" "primary",
          mkActionJson "Decline" "decline" "choice" "secondary"
        ] else #[]
      rawObj #[
        ("kind", rawStr "teamwork"),
        ("title", rawStr s!"{g.playerName p}: Announce teamwork? (CR 702.194)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr #[])
      ]
    | .chooseGift p =>
      let mut qacts : Array String := #[]
      if humanTurn then
        for pl in g.players do
          if pl.id != p && g.stillInGame pl.id then
            qacts := qacts.push (mkActionJson s!"Promise Gift to {pl.name}" s!"gift {pl.name}" "choice" "primary")
        qacts := qacts.push (mkActionJson "Decline Gift" "decline" "choice" "secondary")
      rawObj #[
        ("kind", rawStr "gift"),
        ("title", rawStr s!"{g.playerName p}: Promise a gift? (CR 702.174)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr #[])
      ]
    | .chooseAdditionalCost p =>
      let mut qacts : Array String := #[]
      if humanTurn then
        for (lbl, cmd) in #[
          ("Pay Extra Mana", "pay-extra"),
          ("Sacrifice", "sacrifice"),
          ("Discard", "discard"),
          ("Pay Life", "pay-life"),
          ("Forage", "forage"),
          ("Behold", "behold"),
          ("Blight", "blight")
        ] do
          let parts := cmd.splitOn " "
          if (applyInteractiveAction g p (parts.headD "") (parts.drop 1)).isOk then
            qacts := qacts.push (mkActionJson lbl cmd "choice" "primary")
        if qacts.isEmpty then
          for i in [1:6] do
            if (g.apply p (.chooseMode (i - 1))).isOk then
              qacts := qacts.push (mkActionJson s!"Option {i}" s!"mode {i}" "choice" "primary")
      rawObj #[
        ("kind", rawStr "additional_cost"),
        ("title", rawStr s!"{g.playerName p}: Choose additional cost (CR 601.2b)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr #[])
      ]
    | .chooseReplacement p choices =>
      let mut qacts : Array String := #[]
      let mut title := s!"{g.playerName p}: Replacement effect choice (CR 616.1)"
      let mut needsText := false
      let mut textPrefix := "name"
      let mut textPlaceholder := ""
      let mut textKind := ""
      let mut textSuggestions : Array String := #[]
      let mut needsNumber := false
      let mut numPrefix := "x"
      if choices.any (fun c => c.kind == .asEntersChooseAnyCardNamePrompt) then
        title := s!"{g.playerName p}: Name a card as it enters"
        needsText := true
        textPlaceholder := "Enter any card name (e.g. Swamp, Lightning Bolt)…"
        textKind := "card_name"
        textSuggestions := visibleCardNameSuggestions g viewer false
      else if choices.any (fun c => c.kind == .asEntersChooseCardNamePrompt) then
        title := s!"{g.playerName p}: Name a nonland card as it enters"
        needsText := true
        textPlaceholder := "Enter a nonland card name…"
        textKind := "card_name"
        textSuggestions := visibleCardNameSuggestions g viewer true
      else if choices.any (fun c => c.kind == .asEntersChooseCreatureTypePrompt) then
        title := s!"{g.playerName p}: Choose a creature type as it enters"
        needsText := true
        textPlaceholder := "Enter a creature type (e.g. Elf, Goblin, Human)…"
        textKind := "creature_type"
        textSuggestions := visibleCreatureTypeSuggestions g
      else if choices.any (fun c => c.kind == .asEntersChoosePlaneswalkerTypePrompt) then
        title := s!"{g.playerName p}: Choose a planeswalker type as it enters"
        needsText := true
        textPlaceholder := "Enter a planeswalker type (e.g. Jace, Chandra)…"
        textKind := "planeswalker_type"
      else if choices.any (fun c => c.kind == .asEntersPayLifePrompt) then
        title := s!"{g.playerName p}: Choose life to pay as it enters"
        needsNumber := true
        numPrefix := "x"
        if humanTurn then
          for n in #[0, 1, 2, 3, 4] do
            qacts := qacts.push (mkActionJson s!"Pay {n} life" s!"x {n}" "choice" (if n == 0 then "secondary" else "primary"))
      if humanTurn && !needsText && !needsNumber then
        if (g.apply p .accept).isOk then
          qacts := qacts.push (mkActionJson "Accept" "accept" "choice" "primary")
        if (g.apply p .decline).isOk then
          qacts := qacts.push (mkActionJson "Decline" "decline" "choice" "secondary")
        if qacts.isEmpty then
          for i in [0:choices.size] do
            if (g.apply p (.chooseMode i)).isOk then
              qacts := qacts.push (mkActionJson s!"Mode {i + 1}" s!"mode {i + 1}" "choice" "primary")
      rawObj #[
        ("kind", rawStr "replacement"),
        ("title", rawStr title),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("needsText", rawBool needsText),
        ("textCommandPrefix", rawStr textPrefix),
        ("textPlaceholder", rawStr textPlaceholder),
        ("textKind", rawStr textKind),
        ("textSuggestions", rawArr (textSuggestions.map rawStr)),
        ("needsNumber", rawBool needsNumber),
        ("numberCommandPrefix", rawStr numPrefix),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr #[])
      ]
    | .payWard p _ _ _ =>
      let mut qacts : Array String := #[]
      if humanTurn then
        if (applyAutopayAsActor g []).isOk then
          qacts := qacts.push (mkActionJson "Autopay Ward" "autopay" "pay" "primary")
        if (applyInteractiveAction g p "pay" []).isOk then
          qacts := qacts.push (mkActionJson "Pay Ward" "pay" "pay" "primary")
        if (g.apply p .decline).isOk then
          qacts := qacts.push (mkActionJson "Decline (Counter Spell)" "decline" "choice" "danger")
      rawObj #[
        ("kind", rawStr "pay_ward"),
        ("title", rawStr s!"{g.playerName p}: Pay ward cost or let spell be countered (CR 702.21)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr #[])
      ]
    | .chooseProliferate p rem =>
      let mut cands : Array String := #[]
      if humanTurn then
        for o in g.battlefield do
          if o.status.hasCounters then
            let arg := toString o.id
            cands := cands.push (serializeCandidate (objectRef g o.id) s!"proliferate {arg}"
              (some o.id) (objectCounterSummary o) (some arg))
        for pl in g.players do
          if g.stillInGame pl.id && (g.teamPoison pl.id > 0 || pl.counters.any (fun (_, c) => c > 0)) then
            cands := cands.push (serializeCandidate pl.name s!"proliferate {pl.name}"
              none (playerCounterSummary g pl) (some pl.name))
      let qacts := if humanTurn then #[mkActionJson "Done / None" "proliferate" "choice" (if cands.isEmpty then "primary" else "secondary")] else #[]
      rawObj #[
        ("kind", rawStr "proliferate"),
        ("title", rawStr s!"{g.playerName p}: Proliferate ({rem} remaining, CR 701.34)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("minSelect", rawNat 0),
        ("maxSelect", rawNat cands.size),
        ("commandPrefix", rawStr "proliferate"),
        ("emptyCommand", rawStr "proliferate"),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr cands)
      ]
    | .chooseTimeTravel p rem =>
      let mut cands : Array String := #[]
      if humanTurn then
        for id in g.timeTravelActionableIds p do
          if let some o := g.findObject? id then
            cands := cands.push (rawObj #[
              ("id", rawNat o.id.raw),
              ("ref", rawStr (toString o.id)),
              ("name", rawStr (g.nameWithToken o)),
              ("label", rawStr (objectRef g o.id)),
              ("zone", rawStr (zoneLabel g o.zone)),
              ("timeCounters", rawNat (o.status.counterCount .time)),
              ("canAdd", rawBool (g.canTimeTravelAdd p o)),
              ("canRemove", rawBool (g.canTimeTravelRemove p o))
            ])
      let qacts := if humanTurn then #[mkActionJson "Done / None" "timetravel" "choice" (if cands.isEmpty then "primary" else "secondary")] else #[]
      rawObj #[
        ("kind", rawStr "time_travel"),
        ("title", rawStr s!"{g.playerName p}: Time travel ({rem} remaining, CR 701.56)"),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr cands)
      ]
    | .resolveRandom req =>
      let mut qacts : Array String := #[]
      let mut title := "Supply random result (--norandom)"
      match req with
      | .shuffleLibrary p =>
        title := s!"{g.playerName p} shuffles their library (--norandom)"
        qacts := #[mkActionJson "Keep Current Order" "shuffle" "choice" "primary"]
      | .orderInto _ dest _ _ =>
        title := s!"Supply random order into {zoneLabel g dest} (--norandom)"
        qacts := #[mkActionJson "Keep Current Order" "order" "choice" "primary"]
      | .chooseObject ids =>
        title := "Pick randomly chosen object (--norandom)"
        qacts := ids.filterMap fun id =>
          (g.findObject? id).map fun o =>
            mkActionJson (objectRef g o.id) s!"pick {o.id}" "choice" "primary"
      | .chooseIndex n =>
        if n == 2 then
          title := "Coin flip (--norandom)"
          qacts := #[
            mkActionJson "Heads" "flip heads" "choice" "primary",
            mkActionJson "Tails" "flip tails" "choice" "secondary"
          ]
        else
          title := s!"Random index 0..{n - 1} (--norandom)"
          qacts := (List.range (min n 10)).toArray.map fun i =>
            mkActionJson s!"{i}" s!"random {i}" "choice" "secondary"
      rawObj #[
        ("kind", rawStr "random"),
        ("title", rawStr title),
        ("text", rawStr detailText),
        ("humanTurn", rawBool true),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr #[])
      ]
    | .resolutionChoice p choice =>
      let mut qacts : Array String := #[]
      let mut cands : Array String := #[]
      let mut kindStr := "resolution_choice"
      let mut title := s!"{g.playerName p}: Make a choice"
      let mut cmdPrefix := "choose"
      let mut minSel : Nat := 0
      let mut maxSel : Nat := 1
      let mut needsText := false
      let mut textPrefix := "name"
      let mut textPlaceholder := ""
      let mut textKind := ""
      let mut textSuggestions : Array String := #[]
      match choice with
      | .chooseBool prompt cost? _ _ _ _ _ =>
        title := s!"{g.playerName p}: {prompt}"
        if humanTurn then
          if cost?.isSome && (applyAutopayAsActor g []).isOk then
            qacts := qacts.push (mkActionJson "Autopay & Accept" "autopay" "pay" "primary")
          if (applyInteractiveAction g p "accept" []).isOk then
            qacts := qacts.push (mkActionJson "Accept" "accept" "choice" "primary")
          else if (applyInteractiveAction g p "pay" []).isOk then
            qacts := qacts.push (mkActionJson "Pay" "pay" "pay" "primary")
          if (applyInteractiveAction g p "decline" []).isOk then
            qacts := qacts.push (mkActionJson "Decline" "decline" "choice" "secondary")
      | .chooseObjects spec =>
        kindStr := if spec.searchDisplay?.isSome then "library_search" else "object_choice"
        title := s!"{g.playerName p}: {spec.prompt}"
        let live := g.liveObjectCandidates p spec
        if humanTurn then
          cands := live.filterMap fun id =>
            (g.findObject? id).map fun o =>
              serializeCandidate (visibleObjectRef g o viewer) s!"choose {o.id}" (some o.id) (visibleCardFace g o viewer).typeLine
          maxSel := live.size
          if objectChoiceCanDecline spec then
            qacts := qacts.push (mkActionJson "Decline / None" "decline" "choice" "secondary")
      | .orderObjects ids _ prompt _ _ =>
        kindStr := "object_choice"
        title := s!"{g.playerName p}: {prompt}"
        if humanTurn then
          cands := ids.filterMap fun id =>
            (g.findObject? id).map fun o =>
              serializeCandidate (visibleObjectRef g o viewer) s!"choose {o.id}" (some o.id) (visibleCardFace g o viewer).typeLine
          minSel := cands.size
          maxSel := cands.size
      | .castDuringResolution spec =>
        title := s!"{g.playerName p}: {spec.prompt}"
        if humanTurn then
          cands := spec.eligible.filterMap fun id =>
            (g.findObject? id).map fun o =>
              let cmd := if (g.apply p (.cast o.id)).isOk then s!"cast {o.id}" else s!"choose {o.id}"
              serializeCandidate (visibleObjectRef g o viewer) cmd (some o.id) (visibleCardFace g o viewer).typeLine
          if (g.apply p .decline).isOk then
            qacts := qacts.push (mkActionJson "Decline" "decline" "choice" "secondary")
      | .chooseOption optKind =>
        match optKind with
        | .mode (.interp true topLabel ..) .. =>
          kindStr := "library_placement"
          title := s!"{g.playerName p}: Put card on {topLabel} or bottom of library"
          if humanTurn then
            qacts := #[
              mkActionJson s!"Put on {topLabel}" "mode 1" "choice" "primary",
              mkActionJson "Put on Bottom" "mode 2" "choice" "secondary"
            ]
        | .player players _ prompt =>
          kindStr := "player_choice"
          title := s!"{g.playerName p}: {prompt}"
          if humanTurn then
            qacts := (List.finRange players.size).toArray.map fun i =>
              mkActionJson (g.playerName players[i.val]) s!"mode {i.val + 1}" "choice" "primary"
        | .cardName _ prompt _ _ _ _ =>
          kindStr := "name_card"
          title := s!"{g.playerName p}: {prompt}"
          needsText := true
          textPlaceholder := "Enter a card name…"
          textKind := "card_name"
          textSuggestions := visibleCardNameSuggestions g viewer false
        | .optionalChooseTypeBehold count =>
          kindStr := "name_type"
          title := s!"{g.playerName p}: Choose a creature type to behold {count} creature(s), or decline"
          needsText := true
          textPlaceholder := "Enter a creature type (e.g. Dragon, Elf)…"
          textKind := "creature_type"
          textSuggestions := visibleCreatureTypeSuggestions g
          if humanTurn then
            qacts := #[mkActionJson "Decline" "decline" "choice" "secondary"]
        | .chooseNamedCopyCard _ options =>
          title := s!"{g.playerName p}: Choose a card name to copy"
          if humanTurn then
            qacts := (List.finRange options.size).toArray.map fun i =>
              mkActionJson options[i.val].toCardDef.name s!"mode {i.val + 1}" "choice" "primary"
        | .chooseNamedAnchor options .. =>
          title := s!"{g.playerName p}: Choose an option"
          if humanTurn then
            qacts := (List.finRange options.size).toArray.map fun i =>
              mkActionJson options[i.val] s!"name {options[i.val]}" "choice" "primary"
        | .subtype types _ prompt =>
          title := s!"{g.playerName p}: {prompt}"
          if humanTurn then
            qacts := (List.finRange types.size).toArray.map fun i =>
              mkActionJson types[i.val].englishName s!"mode {i.val + 1}" "choice" "primary"
        | _ =>
          title := s!"{g.playerName p}: Choose an option"
          if humanTurn then
            if (g.apply p .accept).isOk then
              qacts := qacts.push (mkActionJson "Accept" "accept" "choice" "primary")
            if (g.apply p .decline).isOk then
              qacts := qacts.push (mkActionJson "Decline" "decline" "choice" "secondary")
            for i in [1:9] do
              if (applyMode g p [toString i]).isOk then
                qacts := qacts.push (mkActionJson s!"Option {i}" s!"mode {i}" "choice" "secondary")
      | .payProposalCost _ pk =>
        title := s!"{g.playerName p}: Pay non-mana cost"
        cmdPrefix :=
          match pk with
          | .sacrificeArtifactOrCreature => "sacrifice"
          | .discardCard _ => "discard"
          | .waterbend _ => "waterbend"
          | _ => "choose"
        if humanTurn then
          if (applyInteractiveAction g p "decline" []).isOk then
            qacts := qacts.push (mkActionJson "Done / Decline" "decline" "choice" "secondary")
      | .retargetStackObjects .. =>
        title := s!"{g.playerName p}: Choose new target(s)"
        cmdPrefix := "target"
      | .chooseEnteringAttackTarget .. =>
        title := s!"{g.playerName p}: Choose what the entering creature attacks"
        if humanTurn then
          for pl in g.players do
            if pl.id != p && g.stillInGame pl.id then
              qacts := qacts.push (mkActionJson s!"Attack {pl.name}" s!"mode {pl.id.idx + 1}" "combat" "primary")
      return rawObj #[
        ("kind", rawStr kindStr),
        ("title", rawStr title),
        ("text", rawStr detailText),
        ("humanTurn", rawBool humanTurn),
        ("minSelect", rawNat minSel),
        ("maxSelect", rawNat maxSel),
        ("commandPrefix", rawStr cmdPrefix),
        ("needsText", rawBool needsText),
        ("textCommandPrefix", rawStr textPrefix),
        ("textPlaceholder", rawStr textPlaceholder),
        ("textKind", rawStr textKind),
        ("textSuggestions", rawArr (textSuggestions.map rawStr)),
        ("quickActions", rawArr qacts),
        ("candidates", rawArr cands)
      ]

/-! ### Full State Response Serialization -/

private def serializePlayer (st : WebSession) (g : Game) (pl : Player)
    (viewer : Option PlayerId) (humanActor? : Option PlayerId) : String :=
  let canSeeHand := canSeeZoneFaces viewer (.hand pl.id) || g.handRevealedThisTurn pl.id
  let handJson : Array String :=
    if canSeeHand then
      pl.hand.filterMap fun id =>
        (g.findObject? id).map fun o => serializeCardObject g o humanActor? "hand" viewer
    else
      Id.run do
        let mut out : Array String := #[]
        let mut hiddenIdx : Nat := 0
        for id in pl.hand do
          if g.isIndividuallyRevealedInHand id then
            if let some o := g.findObject? id then
              out := out.push (serializeCardObject g o humanActor? "hand" viewer)
          else
            out := out.push (serializeHiddenHandCard pl.id hiddenIdx)
            hiddenIdx := hiddenIdx + 1
        return out
  let gyJson := pl.graveyard.filterMap fun id =>
    (g.findObject? id).map fun o => serializeCardObject g o humanActor? "graveyard" viewer
  let bfJson := (g.battlefield.filter fun o => g.controllerOf o == some pl.id).map fun o =>
    serializeCardObject g o humanActor? "battlefield" viewer
  let deckId := (st.setupPlayers[pl.id.idx]?.map (·.deckId)).getD ""
  rawObj #[
    ("id", rawNat pl.id.idx),
    ("name", rawStr pl.name),
    ("deckId", rawStr deckId),
    ("life", rawInt pl.life),
    ("startingLife", rawInt pl.startingLife),
    ("lost", rawBool pl.lost),
    ("leftTheGame", rawBool pl.leftTheGame),
    ("isActive", rawBool (g.activePlayer == pl.id)),
    ("hasPriority", rawBool (g.priority == pl.id && g.pending == .none && !g.over)),
    ("isActor", rawBool (g.actor == some pl.id && !g.over)),
    ("isMonarch", rawBool pl.isMonarch),
    ("hasInitiative", rawBool pl.hasInitiative),
    ("citysBlessing", rawBool pl.citysBlessing),
    ("speed", rawOptNat pl.speed),
    ("poison", rawNat pl.poison),
    ("counters", serializePlayerCounters pl),
    ("manaPool", serializeManaPool pl.manaPool),
    ("libraryCount", rawNat pl.library.size),
    ("handCount", rawNat pl.hand.size),
    ("graveyardCount", rawNat pl.graveyard.size),
    ("sideboardCount", rawNat pl.sideboard.size),
    ("hand", rawArr handJson),
    ("graveyard", rawArr gyJson),
    ("battlefield", rawArr bfJson)
  ]

private def serializeSession (st : WebSession) (ok : Bool := true)
    (err? : Option String := none) (msg? : Option String := none)
    (consoleOut? : Option String := none) (includeSnapshot : Bool := false) : String :=
  let setupPlayersJson := rawArr <| st.setupPlayers.map fun p =>
    rawObj #[("name", rawStr p.name), ("deckId", rawStr p.deckId)]
  let recordedJson := rawArr (st.recordedCommands.map rawStr)
  let headerFlagsJson := rawArr (st.headerFlags.map rawStr)
  match st.phase with
  | .empty =>
    rawObj #[
      ("ok", rawBool ok),
      ("error", rawOptStr err?),
      ("message", rawOptStr msg?),
      ("consoleOutput", rawOptStr consoleOut?),
      ("phase", rawStr "empty"),
      ("mode", rawStr st.mode.toStr),
      ("constructed", rawBool st.constructed),
      ("playerView", rawBool st.playerView),
      ("norandom", rawBool st.norandom),
      ("seed", rawStr (toString st.seed)),
      ("rulesIdentification", rawStr Rules.identification),
      ("rulesSourceUrl", rawStr Rules.sourceUrl),
      ("setupPlayers", setupPlayersJson),
      ("headerFlags", headerFlagsJson),
      ("recordedCommands", recordedJson),
      ("canUndo", rawBool false)
    ]
  | .chooseDecider players =>
    let qacts := players.map fun p =>
      mkActionJson s!"{p.name} decides" s!"decides {p.name}" "choice" "primary"
    let prompt := rawObj #[
      ("kind", rawStr "choose_decider"),
      ("title", rawStr "Who is chosen at random to decide who takes the first turn? (CR 103.1)"),
      ("text", rawStr ""),
      ("humanTurn", rawBool true),
      ("quickActions", rawArr qacts),
      ("candidates", rawArr #[])
    ]
    rawObj #[
      ("ok", rawBool ok),
      ("error", rawOptStr err?),
      ("message", rawOptStr msg?),
      ("consoleOutput", rawOptStr consoleOut?),
      ("phase", rawStr "choose_decider"),
      ("mode", rawStr st.mode.toStr),
      ("constructed", rawBool st.constructed),
      ("playerView", rawBool st.playerView),
      ("norandom", rawBool st.norandom),
      ("seed", rawStr (toString st.seed)),
      ("setupPlayers", setupPlayersJson),
      ("headerFlags", headerFlagsJson),
      ("recordedCommands", recordedJson),
      ("pendingScriptCount", rawNat st.pendingScript.length),
      ("canUndo", rawBool (!st.undoStack.isEmpty)),
      ("prompt", prompt)
    ]
  | .chooseFirst players decider atRandom =>
    let decName := (players[decider]?.map (·.name)).getD "Player"
    let lead :=
      if atRandom then s!"{decName} was chosen at random to decide who takes the first turn (CR 103.1)."
      else s!"{decName} chooses who takes the first turn (CR 103.1)."
    let qacts := players.map fun p =>
      mkActionJson s!"{p.name} plays first" s!"first {p.name}" "choice" "primary"
    let prompt := rawObj #[
      ("kind", rawStr "choose_first"),
      ("title", rawStr lead),
      ("text", rawStr ""),
      ("humanTurn", rawBool true),
      ("quickActions", rawArr qacts),
      ("candidates", rawArr #[])
    ]
    rawObj #[
      ("ok", rawBool ok),
      ("error", rawOptStr err?),
      ("message", rawOptStr msg?),
      ("consoleOutput", rawOptStr consoleOut?),
      ("phase", rawStr "choose_first"),
      ("mode", rawStr st.mode.toStr),
      ("constructed", rawBool st.constructed),
      ("playerView", rawBool st.playerView),
      ("norandom", rawBool st.norandom),
      ("seed", rawStr (toString st.seed)),
      ("decider", rawNat decider),
      ("setupPlayers", setupPlayersJson),
      ("headerFlags", headerFlagsJson),
      ("recordedCommands", recordedJson),
      ("pendingScriptCount", rawNat st.pendingScript.length),
      ("canUndo", rawBool (!st.undoStack.isEmpty)),
      ("prompt", prompt)
    ]
  | .playing g _ _ =>
    let viewer := viewerFor st g
    let humanActor? := if isHumanActor st.mode g then g.actor else none
    let playersJson := g.players.map fun pl => serializePlayer st g pl viewer humanActor?
    let stackJson := g.stack.reverse.map (serializeStackEntry g)
    let exileObjs := g.zoneObjects .exile
    let exileJson := exileObjs.map fun o =>
      if !canSeeExiledObject g o viewer then
        rawObj #[
          ("id", rawNat o.id.raw),
          ("ref", rawStr (toString o.id)),
          ("name", rawStr "Face-down Exiled Card"),
          ("owner", rawNat o.owner.idx),
          ("zone", rawStr "exile"),
          ("faceDown", rawBool true),
          ("hidden", rawBool true),
          ("summaryLine", rawStr s!"{o.id} (face-down exiled card owned by {g.playerName o.owner})"),
          ("actions", rawArr #[])
        ]
      else serializeCardObject g o humanActor? "exile" viewer
    let cmdJson := (g.zoneObjects .command).map fun o =>
      serializeCardObject g o humanActor? "command" viewer
    let logStart := if g.log.size > 160 then g.log.size - 160 else 0
    let logSlice := newLog g logStart viewer
    let resJson :=
      match g.result with
      | none => rawNull
      | some (.won p) =>
        rawObj #[("kind", rawStr "won"), ("player", rawNat p.idx), ("playerName", rawStr (g.playerName p))]
      | some .draw =>
        rawObj #[("kind", rawStr "draw")]
    rawObj #[
      ("ok", rawBool ok),
      ("error", rawOptStr err?),
      ("message", rawOptStr msg?),
      ("consoleOutput", rawOptStr consoleOut?),
      ("phase", rawStr "playing"),
      ("mode", rawStr st.mode.toStr),
      ("constructed", rawBool st.constructed),
      ("playerView", rawBool st.playerView),
      ("norandom", rawBool st.norandom),
      ("seed", rawStr (toString st.seed)),
      ("viewer", rawOptNat (viewer.map (·.idx))),
      ("header", rawStr (header g viewer)),
      ("turnNumber", rawNat g.turnNumber),
      ("step", rawStr (stepKey g.step)),
      ("stepLabel", rawStr g.step.englishName),
      ("openingHandsPending", rawBool g.openingHandsPending),
      ("activePlayer", rawNat g.activePlayer.idx),
      ("priorityPlayer", rawNat g.priority.idx),
      ("actor", rawOptNat (g.actor.map (·.idx))),
      ("actorName", rawOptStr (g.actor.map g.playerName)),
      ("actorIsHuman", rawBool (isHumanActor st.mode g)),
      ("awaitingAgent", rawBool (isAwaitingAgent st.mode g)),
      ("hasAutoStep", rawBool (hasPendingAutoStep st g)),
      ("over", rawBool g.over),
      ("result", resJson),
      ("isNight", rawBool g.isNight),
      ("autoStepCount", rawNat st.autoStepCount),
      ("pendingScriptCount", rawNat st.pendingScript.length),
      ("canUndo", rawBool (!st.undoStack.isEmpty)),
      ("players", rawArr playersJson),
      ("stack", rawArr stackJson),
      ("exile", rawArr exileJson),
      ("command", rawArr cmdJson),
      ("prompt", serializePrompt st g viewer),
      ("log", rawArr (logSlice.map rawStr)),
      ("logTotal", rawNat g.log.size),
      ("headerFlags", headerFlagsJson),
      ("recordedCommands", recordedJson),
      ("textSnapshot", if includeSnapshot then rawStr (snapshot g viewer) else rawNull)
    ]

/-! ### Game Start, Auto-Steps, Agent Steps, Commands, and Script Replay -/

private def startPlayingFrom (st : WebSession) (players : Array WebSeatSetup) (startIdx : Nat) :
    Except String WebSession := do
  let seats : Array Seat := players.map fun p => { name := p.name, deck := p.deck, sideboard := p.sideboard }
  let cfg : StartConfig := {
    seats
    format := if st.constructed then .constructed else .limited
    seed := st.seed
    startingPlayer := some startIdx
    norandom := st.norandom
  }
  match h : Start.startWithRng cfg with
  | .error e => throw e
  | .ok (g, rng) =>
    let hrng := Start.startWithRng_ok_rng_ne_zero cfg g rng h
    let (rng', g') := resolveRngStep st.norandom g rng hrng
    return { st with phase := .playing g' rng'.1 rng'.2, passUntilGoals := #[], autoStepCount := 0 }

private def beginWithDecider (st : WebSession) (players : Array WebSeatSetup) (decider : Nat)
    (atRandom : Bool) : Except String WebSession := do
  let humanChooses :=
    match st.mode with
    | .multiplayer => true
    | .interactive => decider == 0
    | .auto => false
  if humanChooses then
    return { st with phase := .chooseFirst players decider atRandom }
  else
    startPlayingFrom st players decider

private def handleStart (req : Json) : WebSession × String :=
  let mode := (req.getStr? "mode").bind WebMode.parse? |>.getD .interactive
  let constructed := (req.getBool? "constructed").getD false
  let playerView := (req.getBool? "visible").getD false
  let norandom := (req.getBool? "norandom").getD false
  let seed : UInt64 :=
    match req.getNat? "seed" with
    | some n => UInt64.ofNat n
    | none =>
      match (req.getStr? "seed").bind String.toNat? with
      | some n => UInt64.ofNat n
      | none => 20260807
  let decidesOpt := req.getNat? "decides"
  let scriptLines := (req.getStrArray "script").toList.map (fun s => s.trimAscii.copy)
    |>.filter (fun s => !s.isEmpty && !s.startsWith "--")
  let playersArr := (req.getArr? "players").getD #[]
  let buildSeats : Except String (Array WebSeatSetup) := do
    if playersArr.size < 2 then
      throw "A game needs at least two players (CR 100.1)."
    let mut out : Array WebSeatSetup := #[]
    for pj in playersArr do
      let name := ((pj.getStr? "name").getD "Player").trimAscii.copy
      if name.isEmpty then throw "Player name cannot be empty."
      let deckId := (pj.getStr? "deckId").getD "custom"
      let mainOracle := pj.getStrArray "oracleCards"
      let sbOracle := pj.getStrArray "sideboardOracleCards"
      let deck ← parseDeckOracleCards mainOracle
      let sb ← parseDeckOracleCards sbOracle
      if deck.isEmpty then throw s!"Deck for {name} is empty."
      out := out.push { name, deckId, deck, sideboard := sb }
    match duplicateName? out with
    | some dup => throw s!"Duplicate player name: {dup}"
    | none => return out
  match buildSeats with
  | .error e =>
    let empty := initSession
    (empty, serializeSession empty false (some e))
  | .ok players =>
    let decName? :=
      if norandom && decidesOpt.isNone then none
      else
        let dec := assignWebDecider players seed decidesOpt
        players[dec]?.map (·.name)
    let flags := buildHeaderFlags mode constructed playerView norandom seed decName? players
    let base : WebSession := {
      mode
      constructed
      playerView
      norandom
      seed
      setupPlayers := players
      headerFlags := flags
      strategy := strategyForWebSeats players
      pendingScript := scriptLines
      recordedCommands := #[]
      passUntilGoals := #[]
      autoStepCount := 0
      undoStack := #[]
    }
    if norandom && decidesOpt.isNone then
      let st := { base with phase := .chooseDecider players }
      (st, serializeSession st true none (some "Choose who was randomly selected to decide who plays first."))
    else
      let decider := assignWebDecider players seed decidesOpt
      let atRandom := decidesOpt.isNone
      match beginWithDecider base players decider atRandom with
      | .error e => (base, serializeSession base false (some e))
      | .ok st =>
        let msg :=
          match st.phase with
          | .chooseFirst _ _ _ => s!"{(players[decider]?.map (·.name)).getD "Player"} chooses who takes the first turn (CR 103.1)."
          | .playing .. => "Game started."
          | _ => "Ready."
        (st, serializeSession st true none (some msg))

/-- Run a single automatic unique step (target, pay, noattack, noblock, pass-until, autopass). -/
private def runOneAutoStep (st : WebSession) : WebSession × Bool × Option String :=
  match st.phase with
  | .playing g rng hrng =>
    if g.over || g.pendingRandom?.isSome || st.mode == .auto || !st.pendingScript.isEmpty then
      (st, false, none)
    else if !isHumanActor st.mode g then
      (st, false, none)
    else
      if let some step := autoTargetStep? g [] then
        match step with
        | .error e => (st, false, some e)
        | .ok (g', line) =>
          let (rng', g') := resolveRngStep st.norandom g' rng hrng
          ({ st with
              phase := .playing g' rng'.1 rng'.2
              recordedCommands := st.recordedCommands.push line }, true, some s!"Auto: {line}")
      else if let some step := autoPayStep? g [] then
        match step with
        | .error e => (st, false, some e)
        | .ok (g', cmds) =>
          let (rng', g') := resolveRngStep st.norandom g' rng hrng
          ({ st with
              phase := .playing g' rng'.1 rng'.2
              recordedCommands := st.recordedCommands ++ cmds }, true, some "Auto-paid unique cost")
      else if shouldAutoNoAttack g [] then
        match g.actor with
        | none => (st, false, none)
        | some p =>
          match g.apply p (.declareAttackers #[]) with
          | .error e => (st, false, some e)
          | .ok g' =>
            let (rng', g') := resolveRngStep st.norandom g' rng hrng
            ({ st with
                phase := .playing g' rng'.1 rng'.2
                recordedCommands := st.recordedCommands.push "noattack" }, true, some "Auto: noattack")
      else if shouldAutoNoBlock g [] then
        match g.actor with
        | none => (st, false, none)
        | some p =>
          match g.apply p (.declareBlockers #[]) with
          | .error e => (st, false, some e)
          | .ok g' =>
            let (rng', g') := resolveRngStep st.norandom g' rng hrng
            ({ st with
                phase := .playing g' rng'.1 rng'.2
                recordedCommands := st.recordedCommands.push "noblock" }, true, some "Auto: noblock")
      else
        let goals := activePassUntilGoals g st.passUntilGoals
        let st := { st with passUntilGoals := goals }
        match resumablePassUntilGoal? g goals with
        | some goal =>
          match resumePassUntilGoal g goal with
          | .error e =>
            ({ st with passUntilGoals := goals.filter (· != goal) }, false, some e)
          | .ok r =>
            if r.commands.isEmpty then (st, false, none)
            else
              let (rng', g') := resolveRngStep st.norandom r.game rng hrng
              ({ st with
                  phase := .playing g' rng'.1 rng'.2
                  recordedCommands := st.recordedCommands ++ r.commands }, true, some "Resumed pass-until shortcut")
        | none =>
          if shouldAutoPass g [] then
            match g.actor with
            | none => (st, false, none)
            | some p =>
              match g.apply p .pass with
              | .error e => (st, false, some e)
              | .ok g' =>
                let (rng', g') := resolveRngStep st.norandom g' rng hrng
                ({ st with
                    phase := .playing g' rng'.1 rng'.2
                    recordedCommands := st.recordedCommands.push "pass" }, true, some "Auto: pass")
          else (st, false, none)
  | _ => (st, false, none)

private def drainAutoSteps (st : WebSession) (fuel : Nat := 32) : WebSession :=
  match fuel with
  | 0 => st
  | n + 1 =>
    let (st', did, _) := runOneAutoStep st
    if did then drainAutoSteps st' n else st'

/-- Execute one heuristic/matchup-strategy AI step (used by `--interactive` opponent turns and `--auto`). -/
private def handleAgentStep (st : WebSession) (count : Nat := 1) : WebSession × String :=
  let rec go (cur : WebSession) (rem : Nat) (lastMsg : Option String) : WebSession × Option String × Option String :=
    match rem with
    | 0 => (cur, none, lastMsg)
    | k + 1 =>
      match cur.phase with
      | .playing g rng hrng =>
        if g.over then (cur, none, some "Game finished.")
        else if !cur.norandom && g.pendingRandom?.isSome then
          let (rng', g') := resolveRngStep false g rng hrng
          go { cur with phase := .playing g' rng'.1 rng'.2 } k (some "Resolved random event")
        else if !isAwaitingAgent cur.mode g then
          (cur, none, lastMsg)
        else
          let goals := activePassUntilGoals g cur.passUntilGoals
          if cur.mode == .interactive && (resumablePassUntilGoal? g goals).isSome then
            let cur' := drainAutoSteps { cur with passUntilGoals := goals }
            (cur', none, some "Resumed pass-until shortcut")
          else
            let actorId := g.actor.getD ⟨0⟩
            let actorName := g.playerName actorId
            match Agent.stepWithAction cur.strategy g with
            | .error e => (cur, some s!"{actorName} could not act: {e}", lastMsg)
            | .ok (applied, g') =>
              let goals' :=
                if !isPassSequenceAction applied then interruptPassUntilGoals goals actorId
                else goals
              let (rng', g') := resolveRngStep cur.norandom g' rng hrng
              let logNote := g'.log.back?.getD s!"{actorName} acted."
              let cur' : WebSession := {
                cur with
                phase := .playing g' rng'.1 rng'.2
                passUntilGoals := goals'
                autoStepCount := cur.autoStepCount + 1
              }
              go cur' k (some logNote)
      | _ => (cur, some "No active game for agent step.", lastMsg)
  let (st', err?, msg?) := go st (max 1 (min count 50)) none
  match err? with
  | some e => (st', serializeSession st' false (some e))
  | none => (st', serializeSession st' true none msg?)

private def executeCommandLine (st : WebSession) (rawLine : String)
    (recordUndo : Bool) (autoDrain : Bool) : WebSession × String :=
  let line := rawLine.trimAscii.copy
  if line.isEmpty then
    (st, serializeSession st true)
  else
    let parts := line.splitOn " "
    let cmd := parts.headD ""
    let args := parts.drop 1
    match cmd with
    | "help" =>
      (st, serializeSession st true none (some "Displayed command reference.") (some webHelpText))
    | "state" =>
      (st, serializeSession st true none (some "Printed current board snapshot.") none true)
    | "visible" =>
      match applyVisible args with
      | .error e => (st, serializeSession st false (some e))
      | .ok none =>
        (st, serializeSession { st with playerView := true } true none (some "Showing acting player's view.") none true)
      | .ok (some on) =>
        let msg := if on then "Player view enabled (hidden zones redacted)." else "Full view enabled (omniscient)."
        (st, serializeSession { st with playerView := on } true none (some msg))
    | _ =>
      match st.phase with
      | .empty =>
        (st, serializeSession st false (some "No active game. Start a new game first."))
      | .chooseDecider players =>
        if cmd != "decides" then
          (st, serializeSession st false (some "Choose who was randomly chosen to decide: decides <name>"))
        else
          match commandTokens args with
          | [name] =>
            match parseSeatName? players name with
            | none => (st, serializeSession st false (some s!"No player named {name}"))
            | some idx =>
              let st0 := if recordUndo then pushUndo st else st
              let st1 := { st0 with recordedCommands := st0.recordedCommands.push line }
              match beginWithDecider st1 players idx true with
              | .error e => (st, serializeSession st false (some e))
              | .ok st2 => (st2, serializeSession st2 true none (some s!"{name} decides who takes the first turn."))
          | _ => (st, serializeSession st false (some "usage: decides <name>"))
      | .chooseFirst players _ _ =>
        if cmd != "first" then
          (st, serializeSession st false (some "Choose who takes the first turn (CR 103.1): first <name>"))
        else
          match commandTokens args with
          | [name] =>
            match parseSeatName? players name with
            | none => (st, serializeSession st false (some s!"No player named {name}"))
            | some idx =>
              let st0 := if recordUndo then pushUndo st else st
              let st1 := { st0 with recordedCommands := st0.recordedCommands.push line }
              match startPlayingFrom st1 players idx with
              | .error e => (st, serializeSession st false (some e))
              | .ok st2 =>
                let st3 := if autoDrain then drainAutoSteps st2 else st2
                (st3, serializeSession st3 true none (some s!"{name} takes the first turn."))
          | _ => (st, serializeSession st false (some "usage: first <name>"))
      | .playing g rng hrng =>
        if cmd == "first" then
          (st, serializeSession st false (some "Starting player already chosen (CR 103.1)."))
        else if g.over then
          (st, serializeSession st false (some "The game is already over."))
        else
          match actingPlayer g with
          | .error e => (st, serializeSession st false (some e))
          | .ok actor =>
            let accept := otherPlayerHasPassUntilGoal st.passUntilGoals actor
            match applyLoggedAction g cmd args line accept with
            | .error e => (st, serializeSession st false (some e))
            | .ok (g', recorded) =>
              let st0 := if recordUndo then pushUndo st else st
              let (rng', g') := resolveRngStep st0.norandom g' rng hrng
              let goals' := goalsAfterCommand g g' actor cmd args st0.passUntilGoals
              let st1 : WebSession := {
                st0 with
                phase := .playing g' rng'.1 rng'.2
                passUntilGoals := goals'
                recordedCommands := st0.recordedCommands ++ recorded
              }
              let st2 := if autoDrain then drainAutoSteps st1 else st1
              (st2, serializeSession st2 true none none)

private def isWebCheckSkipCommand (cmd : String) : Bool :=
  cmd == "help" || cmd == "state" || cmd == "visible"

private def handleReplayStep (st : WebSession) (count : Nat := 1)
    (requireComplete : Bool := false) : WebSession × String :=
  let rec go (cur : WebSession) (rem : Nat) (stepsDone : Nat) : WebSession × Option String × Nat :=
    match rem with
    | 0 =>
      if requireComplete then
        (cur, some "Could not finish replay", stepsDone)
      else
        (cur, none, stepsDone)
    | k + 1 =>
      match cur.phase with
      | .playing g rng hrng =>
        let (rng1, g) := resolveRngStep cur.norandom g rng hrng
        let goals := activePassUntilGoals g cur.passUntilGoals
        let cur := { cur with phase := .playing g rng1.1 rng1.2, passUntilGoals := goals }
        if g.over then
          match cur.pendingScript with
          | [] => (cur, none, stepsDone)
          | line :: rest =>
            let cmd := (line.splitOn " ").headD ""
            if isWebCheckSkipCommand cmd then
              go { cur with pendingScript := rest } k (stepsDone + 1)
            else
              (cur, some s!"Unused command after the game ended: {line}", stepsDone)
        else
          match resumablePassUntilGoal? g goals with
          | some goal =>
            match resumePassUntilGoal g goal with
            | .error e => (cur, some e, stepsDone)
            | .ok r =>
              let (rng', g') := resolveRngStep cur.norandom r.game rng1.1 rng1.2
              go { cur with
                    phase := .playing g' rng'.1 rng'.2
                    recordedCommands := cur.recordedCommands ++ r.commands } k (stepsDone + 1)
          | none =>
            match cur.pendingScript with
            | [] =>
              if requireComplete then
                (cur, some "Game is not complete", stepsDone)
              else
                (cur, none, stepsDone)
            | line :: rest =>
              let curPop := { cur with pendingScript := rest }
              let parts := line.splitOn " "
              let cmd := parts.headD ""
              if isWebCheckSkipCommand cmd then
                go curPop k (stepsDone + 1)
              else if cmd == "quit" || cmd == "exit" then
                if requireComplete then
                  (cur, some "Game is not complete", stepsDone)
                else
                  (curPop, none, stepsDone)
              else
                match actingPlayer g with
                | .error e => (cur, some s!"Invalid command `{line}`: {e}", stepsDone)
                | .ok actor =>
                  let accept := otherPlayerHasPassUntilGoal cur.passUntilGoals actor
                  match applyLoggedAction g cmd (parts.drop 1) line accept with
                  | .error e => (cur, some s!"Invalid command `{line}`: {e}", stepsDone)
                  | .ok (g', recorded) =>
                    let (rng', g') := resolveRngStep cur.norandom g' rng1.1 rng1.2
                    let goals' := goalsAfterCommand g g' actor cmd (parts.drop 1) cur.passUntilGoals
                    go { curPop with
                          phase := .playing g' rng'.1 rng'.2
                          passUntilGoals := goals'
                          recordedCommands := curPop.recordedCommands ++ recorded } k (stepsDone + 1)
      | .chooseDecider _ | .chooseFirst .. =>
        match cur.pendingScript with
        | [] =>
          if requireComplete then
            (cur, some "Game is not complete", stepsDone)
          else
            (cur, none, stepsDone)
        | line :: rest =>
          let curPop := { cur with pendingScript := rest }
          let cmd := (line.splitOn " ").headD ""
          if isWebCheckSkipCommand cmd then
            go curPop k (stepsDone + 1)
          else if cmd == "quit" || cmd == "exit" then
            if requireComplete then
              (cur, some "Game is not complete", stepsDone)
            else
              (curPop, none, stepsDone)
          else
            let (next, _) := executeCommandLine curPop line false false
            match next.phase with
            | .chooseDecider _ | .chooseFirst .. =>
              if next.recordedCommands.size == curPop.recordedCommands.size then
                (cur, some s!"Failed pregame replay command: {line}", stepsDone)
              else
                go next k (stepsDone + 1)
            | _ => go next k (stepsDone + 1)
      | .empty => (cur, some "No game loaded for replay.", stepsDone)
  let st0 := pushUndo st
  let fuel :=
    if requireComplete then st.pendingScript.length * 8 + passUntilFuel + 1
    else max 1 (min count 5000)
  let (st', err?, doneCount) := go st0 fuel 0
  match err? with
  | some e =>
    if requireComplete then
      (st', serializeSession st' false (some e))
    else
      (st, serializeSession st false (some e))
  | none =>
    let msg :=
      if doneCount == 0 then "No remaining script commands."
      else s!"Replayed {doneCount} scripted step(s)."
    (st', serializeSession st' true none (some msg))

private def handleUndo (st : WebSession) : WebSession × String :=
  match st.undoStack.back? with
  | none => (st, serializeSession st false (some "Nothing to undo."))
  | some prev =>
    let st' : WebSession := {
      st with
      phase := prev.phase
      passUntilGoals := prev.passUntilGoals
      recordedCommands := prev.recordedCommands
      pendingScript := prev.pendingScript
      autoStepCount := prev.autoStepCount
      undoStack := st.undoStack.pop
    }
    (st', serializeSession st' true none (some "Undid last action."))

private def handleParseCard (req : Json) : String :=
  let oracle := (req.getStr? "oracle").getD ""
  match parseOracleCard oracle with
  | .error e =>
    rawObj #[("ok", rawBool false), ("error", rawStr e)]
  | .ok card =>
    rawObj #[
      ("ok", rawBool true),
      ("name", rawStr card.name),
      ("manaCost", rawStr (if card.manaCost.symbols.isEmpty then "" else toString card.manaCost)),
      ("typeLine", rawStr card.typeLine),
      ("pt", rawStr card.ptString),
      ("colors", rawArr ((colorLetters card.colors).map rawStr)),
      ("canonicalOracle", rawStr card.renderFullOracle)
    ]

/-! ### Top-Level Pure Request Dispatcher -/

/-- Pure request entrypoint invoked by the WebAssembly C bridge (`web/wasm/bridge.c`). -/
def handleRequest (st : WebSession) (reqJson : String) : WebSession × String :=
  match Json.parse reqJson with
  | .error e =>
    (st, serializeSession st false (some s!"Invalid request JSON: {e}"))
  | .ok req =>
    match (req.getStr? "type").getD "" with
    | "info" =>
      (st, rawObj #[
        ("ok", rawBool true),
        ("rulesIdentification", rawStr Rules.identification),
        ("rulesSourceUrl", rawStr Rules.sourceUrl),
        ("help", rawStr webHelpText)
      ])
    | "state" =>
      let incSnap := (req.getBool? "includeSnapshot").getD false
      (st, serializeSession st true none none none incSnap)
    | "start" =>
      handleStart req
    | "command" =>
      let line := (req.getStr? "line").getD ""
      let autoDrain := (req.getBool? "autoAdvance").getD true
      executeCommandLine st line true autoDrain
    | "agent_step" =>
      let count := (req.getNat? "count").getD 1
      handleAgentStep st count
    | "auto_step" =>
      let (st', did, msg?) := runOneAutoStep st
      (st', serializeSession st' true none (if did then msg? else some "No automatic step pending."))
    | "replay_step" =>
      let count := (req.getNat? "count").getD 1
      handleReplayStep st count false
    | "replay_all" =>
      handleReplayStep st 0 true
    | "set_visible" =>
      let vis := (req.getBool? "visible").getD (!st.playerView)
      let st' := { st with playerView := vis }
      (st', serializeSession st' true none (some (if vis then "Player view enabled." else "Full view enabled.")))
    | "undo" =>
      handleUndo st
    | "parse_card" =>
      (st, handleParseCard req)
    | other =>
      (st, serializeSession st false (some s!"Unknown request type: {other}"))

end Mtg.Demo.Web
