import Std.Data.HashMap
import Mtg.Engine.Card.Expr
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer

/-!
# Stage-4 Compositional Expression Grammar (`ExprGrammar`)
(CR 107, 109.3, 603.4, 611.2)

Leaf compositional Oracle parsers for the Layer-1 expression algebra
(`Mtg.Engine.Card.Expr`):

- `parseNounPhrase` — decomposed into compound-or handling, `LowerSlice`-backed
  trailing clause/zone/controller peeling, quantifier parsing, `Std.HashMap`-dispatched
  modifier/head-noun scanning, and canonical predicate ranking.
- `parseValueExpr` — constants, `X`, arithmetic combinators, object stats,
  counters, aggregates, Domain/Delirium/subtype counts, devotion/mana symbols,
  and player metrics.
- `parseConditionWith` / `parseCondition` / `parseStaticCondition?` — ONE unified
  parameterized condition parser covering general, static-ability, and
  discourse-aware instruction conditions via `Std.HashMap` exact tables and
  `LowerSlice` combinators.
- `parseDuration` — timed, turn-anchored, battlefield-anchored, counter-anchored,
  zone-anchored, and indefinite durations.
- Shared stat/counter primitives (`parseCountVal?`, `parseSignedVal?`,
  `parsePTDeltaExpr?`, `parsePTDeltaInt?`, `parseCounterSpec?`, `parseCmpBound?`,
  `parseObjectExpr?`).
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-- Quantifier leading an Oracle noun phrase (`parseNounPhrase`). -/
inductive NounQuantifier where
  | singular
  | plural
  | each
  | exact (n : Nat)
  | upTo (n : Nat)
  | between (lo hi : Nat)
  | anyNumber
deriving DecidableEq, Repr, Inhabited, BEq

/-- Result of parsing an Oracle noun phrase into its quantifier, optional
`"target"` marker, and compositional `ObjectFilter`. -/
structure ParsedNounPhrase where
  quantifier : NounQuantifier := .singular
  isTarget : Bool := false
  filter : ObjectFilter
deriving Repr, Inhabited, BEq

/-! ### Lexical Word & Atomic Enum Parsers -/

/-- Parse an Oracle color word (case-insensitive). -/
def parseColorWord? (raw : String) : Option Color :=
  match lower (stripTrailingComma raw) with
  | "white" => some .white
  | "blue" => some .blue
  | "black" => some .black
  | "red" => some .red
  | "green" => some .green
  | _ => none

/-- Parse a negated Oracle color word (`nonwhite`, `nonblack`, `non-red`, etc.). -/
def parseNonColorWord? (raw : String) : Option Color :=
  let s := lower (stripTrailingComma raw)
  if s.startsWith "non-" then parseColorWord? (s.drop 4).copy
  else if s.startsWith "non" then parseColorWord? (s.drop 3).copy
  else none

/-- Parse a negated card type (`nonland`, `noncreature`, `nonartifact`, etc.). -/
def parseNonCardType? (raw : String) : Option CardType :=
  let s := lower (stripTrailingComma raw)
  if s.startsWith "non-" then CardType.ofOracle? (s.drop 4).copy
  else if s.startsWith "non" then CardType.ofOracle? (s.drop 3).copy
  else none

/-- Parse a negated supertype (`nonbasic`, `nonlegendary`, etc.). -/
def parseNonSupertype? (raw : String) : Option Supertype :=
  let s := lower (stripTrailingComma raw)
  if s.startsWith "non-" then Supertype.ofOracle? (s.drop 4).copy
  else if s.startsWith "non" then Supertype.ofOracle? (s.drop 3).copy
  else none

/-- Parse a negated subtype (`non-Human`, `non-Aura`, `non-Elf`, etc.). -/
def parseNonSubtype? (raw : String) : Option CardSubtype :=
  let s := stripTrailingComma raw
  let low := lower s
  if low.startsWith "non-" then CardSubtype.ofOracle? (s.drop 4).copy
  else none

/-- Parse a `ZoneKind` name from an Oracle zone phrase. -/
def parseZoneKind? (raw : String) : Option ZoneKind :=
  match lower (cleanClause raw) with
  | "battlefield" | "the battlefield" => some .battlefield
  | "graveyard" | "a graveyard" | "graveyards" | "any graveyard" | "your graveyard" => some .graveyard
  | "hand" | "a hand" | "hands" | "your hand" => some .hand
  | "library" | "a library" | "libraries" | "your library" => some .library
  | "stack" | "the stack" => some .stack
  | "exile" | "exiled" => some .exile
  | "command" | "command zone" | "the command zone" => some .command
  | "ante" | "the ante zone" => some .ante
  | "outside the game" => some .outside
  | _ => none

/-- Parse a `StatKind` phrase (singular or plural). -/
def parseStatKind? (raw : String) : Option StatKind :=
  match lower (cleanClause raw) with
  | "power" | "powers" => some .power
  | "toughness" | "toughnesses" => some .toughness
  | "mana value" | "mana values" => some .manaValue
  | "loyalty" | "loyalties" => some .loyalty
  | "defense" | "defenses" => some .defense
  | _ => none

/-- Parse a `Step` from an Oracle step/main-phase name. -/
def parseStep? (raw : String) : Option Step :=
  match lower (cleanClause raw) with
  | "untap" | "untap step" => some .untap
  | "upkeep" | "upkeep step" => some .upkeep
  | "draw" | "draw step" => some .draw
  | "precombat main" | "precombat main phase" | "first main phase" => some .precombatMain
  | "beginning of combat" | "beginning of combat step" => some .beginningOfCombat
  | "declare attackers" | "declare attackers step" => some .declareAttackers
  | "declare blockers" | "declare blockers step" => some .declareBlockers
  | "combat damage" | "combat damage step" => some .combatDamage
  | "end of combat" | "end of combat step" => some .endOfCombat
  | "postcombat main" | "postcombat main phase" | "second main phase" => some .postcombatMain
  | "end" | "end step" => some .end
  | "cleanup" | "cleanup step" => some .cleanup
  | _ => none

/-- Parse a `Phase` from an Oracle phase name. -/
def parsePhase? (raw : String) : Option Phase :=
  match lower (cleanClause raw) with
  | "beginning" | "beginning phase" => some .beginning
  | "precombat main" | "precombat main phase" => some .precombatMain
  | "combat" | "combat phase" => some .combat
  | "postcombat main" | "postcombat main phase" => some .postcombatMain
  | "ending" | "ending phase" => some .ending
  | _ => none

/-- Parse a `StepOrPhase` anchor from an Oracle step or phase name. -/
def parseStepOrPhase? (raw : String) : Option StepOrPhase :=
  let s := lower (cleanClause raw)
  let s := if s.startsWith "the " then (s.drop 4).copy else s
  match s with
  | "beginning phase" => some (.phase .beginning)
  | "combat phase" => some (.phase .combat)
  | "ending phase" => some (.phase .ending)
  | _ =>
    match parseStep? s with
    | some st => some (.step st)
    | none => (parsePhase? s).map StepOrPhase.phase

/-- Parse a `PlayerRelation` / simple `PlayerExpr` from a short Oracle phrase. -/
def parsePlayerExpr? (raw : String) : Option PlayerExpr :=
  let s := lower (cleanClause raw)
  match s with
  | "you" | "your" => some .you
  | "the active player" | "active player" => some .activePlayer
  | "the defending player" | "defending player" => some .defendingPlayer
  | "the monarch" | "monarch" => some .monarch
  | "target player" => some (.target 0)
  | "target opponent" => some (.target 0)
  | "that player" | "they" | "their" => some (.triggerPlayer .actor)
  | "its controller" => some (.triggerPlayer .controllerOfSubject)
  | "its owner" => some (.triggerPlayer .ownerOfSubject)
  | "each opponent" | "opponents" => some (.matching .opponent .any)
  | "each player" | "players" => some (.matching .anyPlayer .any)
  | "each teammate" | "teammates" => some (.matching .teammate .any)
  | "a random opponent" | "random opponent" => some (.randomPlayer .opponent)
  | "a random player" | "random player" => some (.randomPlayer .any)
  | _ =>
    if let some pre := dropSuffixCI? s "'s controller" then
      if pre == "target" || pre == "target creature" || pre == "target permanent" then
        some (.controllerOf (.target 0))
      else if pre == "this permanent" || pre == "this creature" || pre == "it" then
        some (.controllerOf .this)
      else if pre == "that object" || pre == "that creature" || pre == "that permanent" then
        some (.controllerOf .triggerSubject)
      else none
    else if let some pre := dropSuffixCI? s "'s owner" then
      if pre == "target" || pre == "target creature" || pre == "target permanent" then
        some (.ownerOf (.target 0))
      else if pre == "this permanent" || pre == "this creature" || pre == "it" then
        some (.ownerOf .this)
      else if pre == "that object" || pre == "that creature" || pre == "that permanent" then
        some (.ownerOf .triggerSubject)
      else none
    else none

/-- Parse a `PlayerFilter` from a short Oracle phrase. -/
def parsePlayerFilter? (raw : String) : Option PlayerFilter :=
  match lower (cleanClause raw) with
  | "you" | "your" => some .you
  | "an opponent" | "opponent" | "opponents" | "each opponent" | "any opponent" => some .opponent
  | "a teammate" | "teammate" | "teammates" | "each teammate" => some .teammate
  | "a player" | "player" | "players" | "each player" | "any player" => some .any
  | _ => none

/-- Parse a simple object reference phrase into an `ObjectExpr`. -/
def parseSimpleObjectExpr? (raw : String) : Option ObjectExpr :=
  let s := lower (cleanClause raw)
  match s with
  | "this" | "this permanent" | "this creature" | "this artifact" | "this enchantment"
  | "this land" | "this planeswalker" | "this spell" | "this card" | "this token"
  | "this saga" | "this spacecraft" | "this equipment" | "this aura" | "this vehicle"
  | "it" | "~" => some .this
  | "target" | "target permanent" | "target creature" | "target spell" | "target card" =>
    some (.target 0)
  | "enchanted creature" | "equipped creature" | "enchanted permanent"
  | "enchanted or equipped permanent" | "fortified land" => some .attachedHost
  | "that object" | "that creature" | "that permanent" | "that spell" | "that card" =>
    some .triggerSubject
  | "those objects" | "those creatures" | "those cards" | "those permanents" =>
    some (.stepObjects ⟨0⟩)
  | _ => none

/-- Parse a `SubtypeCategory` from phrases like `"planeswalker types"`, `"creature types"`, etc. -/
def parseSubtypeCategory? (raw : String) : Option SubtypeCategory :=
  match lower (cleanClause raw) with
  | "subtype" | "subtypes" => some .any
  | "artifact type" | "artifact types" | "artifact subtype" | "artifact subtypes" => some .artifact
  | "enchantment type" | "enchantment types" | "enchantment subtype" | "enchantment subtypes" => some .enchantment
  | "land type" | "land types" | "land subtype" | "land subtypes" => some .land
  | "basic land type" | "basic land types" => some .basicLand
  | "planeswalker type" | "planeswalker types" | "planeswalker subtype" | "planeswalker subtypes" => some .planeswalker
  | "spell type" | "spell types" | "spell subtype" | "spell subtypes" => some .spell
  | "creature type" | "creature types" | "creature subtype" | "creature subtypes" => some .creature
  | "planar type" | "planar types" => some .planar
  | "dungeon type" | "dungeon types" => some .dungeon
  | "battle type" | "battle types" => some .battle
  | _ => none

/-- Parse `"a <sub1> or a <sub2>..."` subtype list (for check-lands / unless-control clauses). -/
def parseOrSubtypes? (raw : String) : Option (Array CardSubtype) := Id.run do
  let s := cleanClause raw
  let pieces := ((s.replace ", or " " or ").splitOn " or ").map (·.trimAscii.copy) |>.filter (!·.isEmpty)
  if pieces.isEmpty then return none
  let mut out : Array CardSubtype := #[]
  for p in pieces do
    let w := (dropPrefixCI? p "an ").orElse (fun _ => dropPrefixCI? p "a ") |>.getD p
    match CardSubtype.ofOracle? w with
    | some sub => out := out.push sub
    | none => return none
  return some out

/-! ### Lookup Tables & Helpers for Noun-Phrase Decomposition -/

/-- Pre-lowercased zone suffix table for `LowerSlice`-backed peeling in `parseNounPhrase`. -/
private def nounZoneSuffixes : Array (String × ZoneSetSpec) := #[
  (" on the battlefield", .battlefield),
  (" on the stack", .stack),
  (" in exile", .exile),
  (" in the command zone", .command),
  (" in your hand or graveyard", { zones := #[.hand, .graveyard], owner := .matching .you }),
  (" from your hand or graveyard", { zones := #[.hand, .graveyard], owner := .matching .you }),
  (" in that player's hand or graveyard", { zones := #[.hand, .graveyard], owner := .ofPlayer (.triggerPlayer .actor) }),
  (" from that player's hand or graveyard", { zones := #[.hand, .graveyard], owner := .ofPlayer (.triggerPlayer .actor) }),
  (" in your graveyard", .yourGraveyard),
  (" from your graveyard", .yourGraveyard),
  (" in an opponent's graveyard", .opponentGraveyard),
  (" from an opponent's graveyard", .opponentGraveyard),
  (" in an opponents graveyard", .opponentGraveyard),
  (" from an opponents graveyard", .opponentGraveyard),
  (" in your opponents' graveyards", .opponentGraveyard),
  (" from your opponents' graveyards", .opponentGraveyard),
  (" in opponents' graveyards", .opponentGraveyard),
  (" from opponents' graveyards", .opponentGraveyard),
  (" in opponents graveyards", .opponentGraveyard),
  (" from opponents graveyards", .opponentGraveyard),
  (" in that player's graveyard", { zones := #[.graveyard], owner := .matching .thatPlayer }),
  (" from that player's graveyard", { zones := #[.graveyard], owner := .matching .thatPlayer }),
  (" in a graveyard", .anyGraveyard),
  (" from a graveyard", .anyGraveyard),
  (" in any graveyard", .anyGraveyard),
  (" from any graveyard", .anyGraveyard),
  (" in graveyards", .anyGraveyard),
  (" from graveyards", .anyGraveyard),
  (" in your hand", .yourHand),
  (" from your hand", .yourHand),
  (" in an opponent's hand", { zones := #[.hand], owner := .matching .opponent }),
  (" from an opponent's hand", { zones := #[.hand], owner := .matching .opponent }),
  (" in their hand", { zones := #[.hand], owner := .matching .thatPlayer }),
  (" from their hand", { zones := #[.hand], owner := .matching .thatPlayer }),
  (" in your library", .yourLibrary),
  (" from your library", .yourLibrary)
]

/-- Pre-lowercased controller/owner suffix table for `LowerSlice`-backed peeling. -/
private def nounCtrlSuffixes : Array (String × Array ObjectPred) := #[
  (" you own and control", #[.ownedBy .you, .controlledBy .you]),
  (" you already control", #[.controlledBy .you]),
  (" you don't control", #[.not (.controlledBy .you)]),
  (" you control", #[.controlledBy .you]),
  (" an opponent controls", #[.controlledBy .opponent]),
  (" your opponents control", #[.controlledBy .opponent]),
  (" opponents control", #[.controlledBy .opponent]),
  (" the defending player controls", #[.controlledBy .defendingPlayer]),
  (" defending player controls", #[.controlledBy .defendingPlayer]),
  (" the active player controls", #[.controlledBy { relation := .anyPlayer, pred := .matchesExpr .activePlayer }]),
  (" active player controls", #[.controlledBy { relation := .anyPlayer, pred := .matchesExpr .activePlayer }]),
  (" target player controls", #[.controlledBy { relation := .anyPlayer, pred := .matchesExpr (.target 0) }]),
  (" target opponent controls", #[.controlledBy { relation := .opponent, pred := .matchesExpr (.target 0) }]),
  (" that player controls", #[.controlledBy .thatPlayer]),
  (" they control", #[.controlledBy .thatPlayer]),
  (" a teammate controls", #[.controlledBy .teammate]),
  (" a player controls", #[.controlledBy .any]),
  (" you own", #[.ownedBy .you]),
  (" an opponent owns", #[.ownedBy .opponent]),
  (" opponents own", #[.ownedBy .opponent]),
  (" that player owns", #[.ownedBy .thatPlayer])
]

/-- `O(1)` exact-token modifier lookup table for `parseNounPhrase`.
Values are `(pred, impliesPlural)`. -/
private def nounModifierMap : Std.HashMap String (ObjectPred × Bool) :=
  Std.HashMap.ofList [
    ("another", (.otherThan .this, false)),
    ("other", (.otherThan .this, true)),
    ("tapped", (.tapped true, false)),
    ("untapped", (.tapped false, false)),
    ("attacking", (.combatRole .attacking, false)),
    ("nonattacking", (.not (.combatRole .attacking), false)),
    ("equipped", (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }, false)),
    ("enchanted", (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .aura) }, false)),
    ("blocking", (.combatRole .blocking, false)),
    ("blocked", (.combatRole .blocked, false)),
    ("unblocked", (.combatRole .unblocked, false)),
    ("face-down", (.isFaceDown true, false)),
    ("face-up", (.isFaceDown false, false)),
    ("token", (.isToken true, false)),
    ("tokens", (.isToken true, true)),
    ("nontoken", (.isToken false, false)),
    ("commander", (.isCommander, false)),
    ("commanders", (.isCommander, true)),
    ("goaded", (.hasDesignation .goaded, false)),
    ("prepared", (.hasDesignation .prepared, false)),
    ("harnessed", (.hasDesignation .harnessed, false)),
    ("colorless", (.colorCount .eq 0, false)),
    ("monocolored", (.colorCount .eq 1, false)),
    ("multicolored", (.colorCount .ge 2, false)),
    ("historic", (ObjectPred.historic, false)),
    ("storied", (ObjectPred.storied, false))
  ]

/-- Canonical MTG Oracle predicate ordering rank used by `parseNounPhrase` so
parsed `ObjectPred.all` matches `ToOracle` output order identically. -/
private def predRank (p : ObjectPred) : Nat :=
  if p == ObjectPred.worthy then 8
  else if p == ObjectPred.historic then 7
  else
    match p with
    | .otherThan .this => 1
    | .tapped _ | .combatRole .attacking | .combatRole .blocking
    | .combatRole .blocked | .combatRole .unblocked
    | .isFaceDown _ | .isCommander
    | .hasDesignation .goaded | .hasDesignation .prepared | .hasDesignation .harnessed => 2
    | .any #[.combatRole .attacking, .combatRole .blocking] => 2
    | .colorCount .eq 0 | .colorCount .eq 1 | .colorCount .ge 2 => 3
    | .not (.hasType _) => 4
    | .isToken false => 5
    | .hasColor (.literal _) | .not (.hasColor (.literal _)) => 6
    | .any xs =>
      if !xs.isEmpty && xs.all (fun | .hasColor (.literal _) => true | _ => false) then 6
      else if !xs.isEmpty && xs.all (fun | .hasSubtype (.literal _) => true | _ => false) then 8
      else if xs.size == 2 &&
          (match xs[0]!, xs[1]! with
           | .stat .power _ _, .stat .toughness _ _ => true
           | _, _ => false) then 12
      else 9
    | .hasSupertype _ | .not (.hasSupertype _) => 7
    | .hasSubtype (.literal _) | .not (.hasSubtype (.literal _)) => 8
    | .hasType _ => 9
    | .isKind _ | .isToken true => 10
    | .controlledBy _ | .ownedBy _ => 11
    | .hasKeyword _ | .stat _ _ _ | .statParity _ _
    | .counterCount _ _ _ | .hasAttachment _ => 12
    | .not (.hasKeyword _) => 13
    | _ => 14

private def rankObjectPreds (rawAllPreds : Array ObjectPred) : Array ObjectPred := Id.run do
  let mut out : Array ObjectPred := #[]
  for item in rawAllPreds do
    let r := predRank item
    let mut pos := out.size
    while pos > 0 && predRank out[pos - 1]! > r do
      pos := pos - 1
    out := out.insertIdx! pos item
  return out

/-- Parse leading quantifier, optional `another`/`other` before `target`, and `"target"`.
Returns `(idxAfter, quantifier, hasExplicitQuant, otherBeforeTarget, sawPluralHead, isTarget)`. -/
private def parseNounLeadingQuant (toks : Array String) :
    Nat × NounQuantifier × Bool × Bool × Bool × Bool := Id.run do
  let mut idx : Nat := 0
  let mut quant : NounQuantifier := .singular
  let mut hasExplicitQuant := false
  let w0 := lower toks[0]!
  if w0 == "any" && toks.size ≥ 3 && lower toks[1]! == "number" && lower toks[2]! == "of" then
    quant := .anyNumber; hasExplicitQuant := true; idx := 3
  else if w0 == "up" && toks.size ≥ 4 && lower toks[1]! == "to" && lower toks[2]! == "that" && lower toks[3]! == "many" then
    quant := .anyNumber; hasExplicitQuant := true; idx := 4
  else if w0 == "up" && toks.size ≥ 3 && lower toks[1]! == "to" then
    match parseNatWord? toks[2]! with
    | some n => quant := .upTo n; hasExplicitQuant := true; idx := 3
    | none => pure ()
  else if (w0 == "one" || w0 == "1") && toks.size ≥ 3 && lower toks[1]! == "or" && lower toks[2]! == "more" then
    quant := .plural; hasExplicitQuant := true; idx := 3
  else if toks.size ≥ 3 && (lower toks[1]! == "or" || lower toks[1]! == "to") &&
      (parseNatWord? toks[0]!).isSome && (parseNatWord? toks[2]!).isSome then
    let lo := (parseNatWord? toks[0]!).get!
    let hi := (parseNatWord? toks[2]!).get!
    if lo ≥ 1 && hi > lo then
      quant := .between lo hi; hasExplicitQuant := true; idx := 3
  else if w0 == "each" then
    quant := .each; hasExplicitQuant := true; idx := 1
  else if w0 == "all" then
    quant := .plural; hasExplicitQuant := true; idx := 1
  else if w0 == "a" || w0 == "an" || w0 == "the" then
    quant := .singular; hasExplicitQuant := true; idx := 1
  else if let some n := parseNatWord? toks[0]! then
    if n ≥ 1 then
      quant := .exact n; hasExplicitQuant := true; idx := 1

  let mut otherBeforeTarget := false
  let mut sawPluralHead := false
  if idx < toks.size && (lower toks[idx]! == "another" || lower toks[idx]! == "other") then
    if idx + 1 < toks.size && lower toks[idx + 1]! == "target" then
      otherBeforeTarget := true
      if lower toks[idx]! == "other" && !hasExplicitQuant then sawPluralHead := true
      idx := idx + 1

  let mut isTarget := false
  if idx < toks.size && lower toks[idx]! == "target" then
    isTarget := true
    idx := idx + 1

  return (idx, quant, hasExplicitQuant, otherBeforeTarget, sawPluralHead, isTarget)

/-- Scan modifiers and head noun(s) over `toks[idx0..]`.
Returns `(preds, sawPluralHead, sawSpellHead, sawCardHead)` or `none` if any token fails. -/
private def scanNounTokens (toks : Array String) (idx0 : Nat) (otherBeforeTarget : Bool) :
    Option (Array ObjectPred × Bool × Bool × Bool) := Id.run do
  let mut idx := idx0
  let mut preds : Array ObjectPred := if otherBeforeTarget then #[.otherThan .this] else #[]
  let mut colorChoices : Array Color := #[]
  let mut headChoices : Array ObjectPred := #[]
  let mut inOrChain := false
  let mut sawAnyNounOrMod := otherBeforeTarget
  let mut sawPluralHead := false
  let mut sawSpellHead := false
  let mut sawCardHead := false

  let flushColors (ps : Array ObjectPred) (cs : Array Color) : Array ObjectPred × Array Color :=
    if cs.isEmpty then (ps, cs)
    else (ps.push (ObjectPred.orAny (cs.map fun c => .hasColor (.literal c))), #[])
  let flushHeads (ps : Array ObjectPred) (hs : Array ObjectPred) : Array ObjectPred × Array ObjectPred :=
    if hs.isEmpty then (ps, hs)
    else (ps.push (ObjectPred.orAny hs), #[])

  let nextIsOr (i : Nat) : Bool :=
    i < toks.size &&
      (toks[i]!.endsWith "," ||
        (i + 1 < toks.size && (lower toks[i + 1]! == "or" || lower toks[i + 1]! == "and/or" ||
          (lower toks[i + 1]! == "and" && i + 2 < toks.size &&
            ((CardType.ofOracle? (stripTrailingComma toks[i + 2]!)).isSome ||
             (CardSubtype.ofOracle? (stripTrailingComma toks[i + 2]!)).isSome)))))

  let colorContinuesOr (i : Nat) : Bool := Id.run do
    if nextIsOr i then return true
    let mut k := i + 1
    while k < toks.size do
      let w := stripTrailingComma toks[k]!
      let wl := lower w
      if wl == "or" || wl == "and/or" then
        return k + 1 < toks.size && (parseColorWord? (stripTrailingComma toks[k + 1]!)).isSome
      else if (parseColorWord? w).isSome then
        k := k + 1
      else
        return false
    return false

  let isHeadListWord (k : Nat) : Nat :=
    if k >= toks.size then 0
    else
      let w := stripTrailingComma toks[k]!
      if (CardType.ofOracle? w).isSome then 1
      else if k + 1 < toks.size &&
          (CardSubtype.ofOracle? s!"{w} {stripTrailingComma toks[k + 1]!}").isSome then 2
      else if (CardSubtype.ofOracle? w).isSome then 1
      else if (Supertype.ofOracle? w).isSome then 1
      else 0

  let headContinuesOr (i : Nat) : Bool := Id.run do
    if nextIsOr i then return true
    let mut k := i + 1
    while k < toks.size do
      let w := stripTrailingComma toks[k]!
      let wl := lower w
      if wl == "or" || wl == "and/or" || wl == "and" then
        if k + 1 >= toks.size then return false
        let nxt := stripTrailingComma toks[k + 1]!
        return isHeadListWord (k + 1) > 0 ||
          ((parseNonSubtype? nxt).isSome && k + 2 < toks.size &&
            (CardType.ofOracle? (stripTrailingComma toks[k + 2]!)).isSome) ||
          ((parseNonCardType? nxt).isSome && k + 2 < toks.size &&
            (CardType.ofOracle? (stripTrailingComma toks[k + 2]!)).isSome)
      else
        let step := isHeadListWord k
        if step > 0 then k := k + step
        else if ((parseNonSubtype? w).isSome || (parseNonCardType? w).isSome) &&
            k + 1 < toks.size && (CardType.ofOracle? (stripTrailingComma toks[k + 1]!)).isSome then
          k := k + 2
        else return false
    return false

  while idx < toks.size do
    let rawTok := stripTrailingComma toks[idx]!
    let tok := lower rawTok
    if tok == "or" || tok == "and/or" ||
        (tok == "and" && !headChoices.isEmpty && isHeadListWord (idx + 1) > 0) then
      inOrChain := true
      idx := idx + 1
    else if let some c := parseColorWord? rawTok then
      (preds, headChoices) := flushHeads preds headChoices
      let continues := inOrChain || !colorChoices.isEmpty || colorContinuesOr idx
      if continues then
        colorChoices := colorChoices.push c
        if !colorContinuesOr idx then
          (preds, colorChoices) := flushColors preds colorChoices
      else
        preds := preds.push (.hasColor (.literal c))
      inOrChain := false
      sawAnyNounOrMod := true
      idx := idx + 1
    else if tok == "attacking" && idx + 2 < toks.size &&
        lower toks[idx + 1]! == "or" && lower (stripTrailingComma toks[idx + 2]!) == "blocking" then
      (preds, colorChoices) := flushColors preds colorChoices
      (preds, headChoices) := flushHeads preds headChoices
      preds := preds.push (.any #[.combatRole .attacking, .combatRole .blocking])
      inOrChain := false; sawAnyNounOrMod := true; idx := idx + 3
    else if (inOrChain || !headChoices.isEmpty) && (parseNonSubtype? rawTok).isSome &&
        idx + 1 < toks.size && (CardType.ofOracle? (stripTrailingComma toks[idx + 1]!)).isSome then
      (preds, colorChoices) := flushColors preds colorChoices
      let sub := (parseNonSubtype? rawTok).get!
      let ty := (CardType.ofOracle? (stripTrailingComma toks[idx + 1]!)).get!
      if lower (stripTrailingComma toks[idx + 1]!) == lower ty.pluralName then sawPluralHead := true
      headChoices := headChoices.push (.all #[.not (.hasSubtype (.literal sub)), .hasType ty])
      if !headContinuesOr (idx + 1) then
        (preds, headChoices) := flushHeads preds headChoices
      inOrChain := false; sawAnyNounOrMod := true; idx := idx + 2
    else if (parseNonCardType? rawTok).isSome &&
        idx + 1 < toks.size && (CardType.ofOracle? (stripTrailingComma toks[idx + 1]!)).isSome &&
        (inOrChain || !headChoices.isEmpty ||
          (idx + 3 < toks.size &&
            (lower toks[idx + 2]! == "or" || lower toks[idx + 2]! == "and/or") &&
            (parseNonCardType? (stripTrailingComma toks[idx + 3]!)).isSome)) then
      (preds, colorChoices) := flushColors preds colorChoices
      let neg := (parseNonCardType? rawTok).get!
      let ty := (CardType.ofOracle? (stripTrailingComma toks[idx + 1]!)).get!
      if lower (stripTrailingComma toks[idx + 1]!) == lower ty.pluralName then sawPluralHead := true
      headChoices := headChoices.push (.all #[.not (.hasType neg), .hasType ty])
      if !headContinuesOr (idx + 1) then
        (preds, headChoices) := flushHeads preds headChoices
      inOrChain := false; sawAnyNounOrMod := true; idx := idx + 2
    else if let some ty := CardType.ofOracle? rawTok then
      (preds, colorChoices) := flushColors preds colorChoices
      if tok == lower ty.pluralName then sawPluralHead := true
      let continues := inOrChain || !headChoices.isEmpty || headContinuesOr idx
      if continues then
        headChoices := headChoices.push (.hasType ty)
        if !headContinuesOr idx then
          (preds, headChoices) := flushHeads preds headChoices
      else
        preds := preds.push (.hasType ty)
      inOrChain := false
      sawAnyNounOrMod := true
      idx := idx + 1
    else if (inOrChain || !headChoices.isEmpty) && (Supertype.ofOracle? rawTok).isSome then
      (preds, colorChoices) := flushColors preds colorChoices
      let sup := (Supertype.ofOracle? rawTok).get!
      headChoices := headChoices.push (.hasSupertype sup)
      if !headContinuesOr idx then
        (preds, headChoices) := flushHeads preds headChoices
      inOrChain := false; sawAnyNounOrMod := true; idx := idx + 1
    else
      (preds, colorChoices) := flushColors preds colorChoices
      let isSubtypeHere : Bool :=
        (CardSubtype.ofOracle? rawTok).isSome ||
        (idx + 1 < toks.size &&
          (CardSubtype.ofOracle? s!"{rawTok} {stripTrailingComma toks[idx + 1]!}").isSome)
      let isOrChainMod :=
        (inOrChain || headContinuesOr idx) &&
          ((parseNonSubtype? rawTok).isSome || (parseNonCardType? rawTok).isSome)
      if !isSubtypeHere && !isOrChainMod then
        (preds, headChoices) := flushHeads preds headChoices
      if let some (modPred, isPl) := nounModifierMap.get? tok then
        if isPl then sawPluralHead := true
        preds := preds.push modPred; sawAnyNounOrMod := true; idx := idx + 1
      else if tok == "worthy" then
        preds := preds.push ObjectPred.worthy; sawAnyNounOrMod := true
        if idx + 1 < toks.size &&
            (lower (stripTrailingComma toks[idx + 1]!) == "creature" ||
             lower (stripTrailingComma toks[idx + 1]!) == "creatures") then
          if lower (stripTrailingComma toks[idx + 1]!) == "creatures" then sawPluralHead := true
          idx := idx + 2
        else
          idx := idx + 1
      else if tok == "permanent" && idx + 1 < toks.size &&
          (lower (stripTrailingComma toks[idx + 1]!) == "card" ||
           lower (stripTrailingComma toks[idx + 1]!) == "cards") then
        let nextW := lower (stripTrailingComma toks[idx + 1]!)
        if nextW == "cards" then sawPluralHead := true
        preds := preds.push (.isKind .permanentCard)
        sawCardHead := true; sawAnyNounOrMod := true; idx := idx + 2
      else if tok == "permanent" || tok == "permanents" || tok == "source" || tok == "sources" then
        if tok == "permanents" || tok == "sources" then sawPluralHead := true
        sawAnyNounOrMod := true; idx := idx + 1
      else if tok == "spell" || tok == "spells" then
        if tok == "spells" then sawPluralHead := true
        preds := preds.push (.isKind .spell)
        sawSpellHead := true; sawAnyNounOrMod := true; idx := idx + 1
      else if tok == "card" || tok == "cards" then
        if tok == "cards" then sawPluralHead := true
        preds := preds.push (.isKind .card)
        sawCardHead := true; sawAnyNounOrMod := true; idx := idx + 1
      else if let some c := parseNonColorWord? rawTok then
        preds := preds.push (.not (.hasColor (.literal c))); sawAnyNounOrMod := true; idx := idx + 1
      else if let some sup := Supertype.ofOracle? rawTok then
        preds := preds.push (.hasSupertype sup); sawAnyNounOrMod := true; idx := idx + 1
      else if let some sup := parseNonSupertype? rawTok then
        preds := preds.push (.not (.hasSupertype sup)); sawAnyNounOrMod := true; idx := idx + 1
      else if let some ty := parseNonCardType? rawTok then
        preds := preds.push (.not (.hasType ty)); sawAnyNounOrMod := true; idx := idx + 1
      else if tok.startsWith "non-" && idx + 1 < toks.size &&
          (CardSubtype.ofOracle? s!"{(rawTok.drop 4).copy} {stripTrailingComma toks[idx + 1]!}").isSome then
        let sub := (CardSubtype.ofOracle? s!"{(rawTok.drop 4).copy} {stripTrailingComma toks[idx + 1]!}").get!
        preds := preds.push (.not (.hasSubtype (.literal sub))); sawAnyNounOrMod := true; idx := idx + 2
      else if let some sub := parseNonSubtype? rawTok then
        preds := preds.push (.not (.hasSubtype (.literal sub))); sawAnyNounOrMod := true; idx := idx + 1
      else
        let threeWord? : Option CardSubtype :=
          if idx + 2 < toks.size then
            CardSubtype.ofOracle? s!"{rawTok} {toks[idx + 1]!} {stripTrailingComma toks[idx + 2]!}"
          else none
        match threeWord? with
        | some sub =>
          let threeRaw := lower s!"{rawTok} {toks[idx + 1]!} {stripTrailingComma toks[idx + 2]!}"
          if threeRaw == lower sub.pluralName && threeRaw != lower sub.englishName then
            sawPluralHead := true
          let hasMore := headContinuesOr (idx + 2)
          if inOrChain || hasMore || !headChoices.isEmpty then
            headChoices := headChoices.push (.hasSubtype (.literal sub))
            if !hasMore then
              (preds, headChoices) := flushHeads preds headChoices
          else
            preds := preds.push (.hasSubtype (.literal sub))
          inOrChain := false; sawAnyNounOrMod := true; idx := idx + 3
        | none =>
        let twoWord? : Option CardSubtype :=
          if idx + 1 < toks.size then
            CardSubtype.ofOracle? s!"{rawTok} {stripTrailingComma toks[idx + 1]!}"
          else none
        match twoWord? with
        | some sub =>
          let twoRaw := lower s!"{rawTok} {stripTrailingComma toks[idx + 1]!}"
          if twoRaw == lower sub.pluralName && twoRaw != lower sub.englishName then
            sawPluralHead := true
          let hasMore := headContinuesOr (idx + 1)
          if inOrChain || hasMore || !headChoices.isEmpty then
            headChoices := headChoices.push (.hasSubtype (.literal sub))
            if !hasMore then
              (preds, headChoices) := flushHeads preds headChoices
          else
            preds := preds.push (.hasSubtype (.literal sub))
          inOrChain := false; sawAnyNounOrMod := true; idx := idx + 2
        | none =>
          match CardSubtype.ofOracle? rawTok with
          | some sub =>
            if tok == lower sub.pluralName && tok != lower sub.englishName then
              sawPluralHead := true
            let hasMore := headContinuesOr idx
            if inOrChain || hasMore || !headChoices.isEmpty then
              headChoices := headChoices.push (.hasSubtype (.literal sub))
              if !hasMore then
                (preds, headChoices) := flushHeads preds headChoices
            else
              preds := preds.push (.hasSubtype (.literal sub))
            inOrChain := false; sawAnyNounOrMod := true; idx := idx + 1
          | none =>
            return none

  if !sawAnyNounOrMod then return none
  (preds, colorChoices) := flushColors preds colorChoices
  (preds, headChoices) := flushHeads preds headChoices
  return some (preds, sawPluralHead, sawSpellHead, sawCardHead)

/-! ### Exact-String Lookup Tables for `parseValueExpr` & `parseConditionWith` -/

private def exactValueMap : Std.HashMap String ValueExpr :=
  Std.HashMap.ofList [
    ("x", .chosenX),
    ("the number of cards moved this way", .stepMetric .movedCount ⟨0⟩),
    ("the number of cards drawn this way", .stepMetric .movedCount ⟨0⟩),
    ("the number of creatures returned to your hand this way", .stepMetric .movedCount ⟨0⟩),
    ("the number of cards exiled this way", .stepMetric .movedCount ⟨0⟩),
    ("the number of tokens created this way", .stepMetric .createdCount ⟨0⟩),
    ("the amount of damage dealt this way", .stepMetric .damageDealt ⟨0⟩),
    ("the excess damage dealt this way", .stepMetric .excessDamage ⟨0⟩),
    ("that excess damage", .stepMetric .excessDamage ⟨0⟩),
    ("that much life", .stepMetric .lifeChanged ⟨0⟩),
    ("the number of counters modified this way", .stepMetric .countersChanged ⟨0⟩),
    ("the total power of creatures affected this way", .stepMetric .sumPower ⟨0⟩),
    ("the chosen number", .chosenNumberOnSource),
    ("the number of lands you've played this turn", .playerMetric .landsPlayedThisTurn .you),
    ("the number of spells you've cast this turn", .playerMetric .spellsCastThisTurn .you),
    ("the number of spells you've cast this game", .playerMetric .spellsCastThisGame .you),
    ("the number of extra turns you've begun this game", .playerMetric .extraTurnsBegunThisGame .you),
    ("the number of dilemmas you've faced this turn", .playerMetric .dilemmasFacedThisTurn .you),
    ("for each dilemma you've faced this turn", .playerMetric .dilemmasFacedThisTurn .you),
    ("the number of cards you've drawn this turn", .playerMetric .cardsDrawnThisTurn .you),
    ("the amount of life you gained this turn", .playerMetric .lifeGainedThisTurn .you),
    ("the amount of life you lost this turn", .playerMetric .lifeLostThisTurn .you),
    ("the amount of unspent mana you have", .playerMetric .unspentMana .you),
    ("the number of poison counters you have", .playerMetric .poisonCounters .you),
    ("the number of opponents you have", .playerMetric .opponentsCount .you),
    ("for each opponent you have", .playerMetric .opponentsCount .you),
    ("the number of opponents you attacked this turn", .playerMetric .opponentsAttackedThisTurn .you),
    ("for each opponent you attacked this turn", .playerMetric .opponentsAttackedThisTurn .you),
    ("the number of opponents you attacked this combat", .playerMetric .opponentsAttackedThisCombat .you),
    ("for each opponent you attacked this combat", .playerMetric .opponentsAttackedThisCombat .you),
    ("the number of colors of mana spent to cast this spell", .manaSpent .this true),
    ("the number of colors of mana spent to cast this permanent", .manaSpent .this true),
    ("the number of colors of mana spent to cast it", .manaSpent .this true),
    ("the number of times this permanent was kicked", .castCount .kicked .this),
    ("the number of times this spell was kicked", .castCount .kicked .this),
    ("the number of times it was kicked", .castCount .kicked .this),
    ("for each time it was kicked", .castCount .kicked .this),
    ("for each time this permanent was kicked", .castCount .kicked .this),
    ("the number of times this permanent's squad cost was paid", .castCount .squad .this),
    ("the number of times its squad cost was paid", .castCount .squad .this),
    ("the number of times this spell's replicate cost was paid", .castCount .replicate .this),
    ("the number of times this permanent's replicate cost was paid", .castCount .replicate .this),
    ("the number of times its replicate cost was paid", .castCount .replicate .this)
  ]

/-- Mode selector for the unified `parseConditionWith` parser. -/
inductive ConditionMode where
  | general
  | static
  | instr
deriving DecidableEq, Repr, Inhabited, BEq

/-- Parameter record for the unified `parseConditionWith` parser, consolidating
general, static-ability, and discourse-aware instruction condition parsing into
a single parameterized grammar. -/
structure CondParseOpts where
  mode : ConditionMode := .general
  cardName : String := ""
  lastActionVar? : Option VarId := none
  lastSubject? : Option ObjectExpr := none
  lastPlayer? : Option PlayerExpr := none
  triggerPlayerRole? : Option PlayerExpr := none
  isTrigger : Bool := false
  isSelfTrigger : Bool := false
  parseObj? : String → Option ObjectExpr := fun _ => none
  parsePlayer? : String → Option PlayerExpr := fun _ => none
  parsePossessivePlayer? : String → Option PlayerExpr := fun _ => none
  resolveStepMetric? : String → Option ValueExpr := fun _ => none

private def condScriedOrSurveilled : Condition :=
  .any #[.turnHistory (.scriedThisTurn .you), .turnHistory (.surveilledThisTurn .you)]

private def condSelfAttackedThisTurn : Condition :=
  .all #[.exists .this, .forAll .this (.history .attackedThisTurn)]

private def condTargetsCreaturePred (pred : ObjectPred) : Condition :=
  .all #[.exists (.target 0), .forAll (.target 0) (.all #[.hasType .creature, pred])]

private def staticExactCondMap : Std.HashMap String Condition :=
  Std.HashMap.ofList [
    ("you control a legendary creature", .exists (.inZones .battlefield (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you]))),
    ("you control a legendary", .exists (.inZones .battlefield (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you]))),
    ("you control an equipment", .exists (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .controlledBy .you]))),
    ("you control a planeswalker", .exists (.inZones .battlefield (.all #[.hasType .planeswalker, .controlledBy .you]))),
    ("you control a commander", .exists (.inZones .battlefield (.all #[.isCommander, .controlledBy .you]))),
    ("you control two or more other lands", .cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.otherThan .this, .hasType .land, .controlledBy .you]))) (.const 2)),
    ("a creature died this turn", .turnHistory (.eventOccurredThisTurn .any (.permanentDied (.hasType .creature)))),
    ("you've cast a noncreature spell this turn", .turnHistory (.eventOccurredThisTurn .you (.castSpell (.not (.hasType .creature))))),
    ("an opponent has cast a spell this turn", .turnHistory (.eventOccurredThisTurn .opponent (.castSpell .anyObject))),
    ("an opponent was dealt noncombat damage this turn", .turnHistory (.eventOccurredThisTurn .opponent (.dealtDamage false true))),
    ("you have an enduring story", .playerPred .you (.hasDesignation .enduringStory)),
    ("it targets a creature that was dealt damage this turn", condTargetsCreaturePred (.history .wasDealtDamageThisTurn)),
    ("it targets a tapped creature", condTargetsCreaturePred (.tapped true)),
    ("it targets an attacking nontoken creature", condTargetsCreaturePred (.all #[.combatRole .attacking, .isToken false])),
    ("it targets an attacking creature", condTargetsCreaturePred (.combatRole .attacking)),
    ("there is a creature card in your graveyard", .cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.all #[.isKind .card, .hasType .creature]))) (.const 1)),
    ("you've scried or surveilled this turn", condScriedOrSurveilled),
    ("you've scried this turn or you've surveilled this turn", condScriedOrSurveilled),
    ("they haven't dealt combat damage yet", .not (.exists (.filter .this (.history (.dealtDamageThisTurn true none false))))),
    ("it hasn't dealt combat damage yet", .not (.exists (.filter .this (.history (.dealtDamageThisTurn true none false))))),
    ("this has a shield counter on it", .exists (.filter .this (.counterCount (some .shield) .ge (.const 1)))),
    ("this permanent has a shield counter on it", .exists (.filter .this (.counterCount (some .shield) .ge (.const 1)))),
    ("its power is 1 or less", .forAll .this (.stat .power .le (.const 1))),
    ("this permanent's power is 1 or less", .forAll .this (.stat .power .le (.const 1)))
  ]

private def generalExactCondMap : Std.HashMap String Condition :=
  Std.HashMap.ofList [
    ("this land entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("this permanent entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("this creature entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("this entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("~ entered this turn", .all #[.exists .this, .forAll .this (.history .enteredThisTurn)]),
    ("this creature attacked this turn", condSelfAttackedThisTurn),
    ("it attacked this turn", condSelfAttackedThisTurn),
    ("~ attacked this turn", condSelfAttackedThisTurn),
    ("this creature isn't prepared", .not (.exists (.filter .this (.hasDesignation .prepared)))),
    ("this permanent isn't prepared", .not (.exists (.filter .this (.hasDesignation .prepared)))),
    ("it isn't prepared", .not (.exists (.filter .this (.hasDesignation .prepared)))),
    ("it isn't a token", .not (.exists (.filter .this .isToken))),
    ("they're not a token", .not (.exists (.filter .this .isToken))),
    ("this creature isn't a token", .not (.exists (.filter .this .isToken))),
    ("this permanent isn't a token", .not (.exists (.filter .this .isToken))),
    ("this spacecraft isn't a creature", .not (.exists (.filter .this (.hasType .creature)))),
    ("this permanent isn't a creature", .not (.exists (.filter .this (.hasType .creature)))),
    ("this artifact isn't a creature", .not (.exists (.filter .this (.hasType .creature)))),
    ("it isn't a creature", .not (.exists (.filter .this (.hasType .creature)))),
    ("it's equipped", .exists (.filter .this (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }))),
    ("this creature is equipped", .exists (.filter .this (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }))),
    ("this permanent is equipped", .exists (.filter .this (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }))),
    ("it's attacking", .exists (.filter .this (.combatRole .attacking))),
    ("this creature is attacking", .exists (.filter .this (.combatRole .attacking))),
    ("this permanent is attacking", .exists (.filter .this (.combatRole .attacking))),
    ("a creature is attacking you", .exists (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.attackingPlayer .you)]))),
    ("this spell is the first spell you've cast this game", .cmp .eq (.playerMetric .spellsCastThisGame .you) (.const 1)),
    ("it is the first spell you've cast this game", .cmp .eq (.playerMetric .spellsCastThisGame .you) (.const 1)),
    ("you haven't begun an extra turn this game", .cmp .eq (.playerMetric .extraTurnsBegunThisGame .you) (.const 0)),
    ("you have not begun an extra turn this game", .cmp .eq (.playerMetric .extraTurnsBegunThisGame .you) (.const 0)),
    ("haven't begun an extra turn this game", .cmp .eq (.playerMetric .extraTurnsBegunThisGame .you) (.const 0)),
    ("have not begun an extra turn this game", .cmp .eq (.playerMetric .extraTurnsBegunThisGame .you) (.const 0)),
    ("it had counters on it", Condition.triggerSubjectMatches (.counterCount none .ge (.const 1))),
    ("this permanent has counters on it", Condition.thisMatches (.counterCount none .ge (.const 1))),
    ("this artifact has counters on it", Condition.thisMatches (.counterCount none .ge (.const 1))),
    ("this creature has counters on it", Condition.thisMatches (.counterCount none .ge (.const 1))),
    ("your library has no cards in it", .cmp .eq (.playerMetric .librarySize .you) (.const 0)),
    ("you didn't cast a spell this turn", .not (.turnHistory (.eventOccurredThisTurn .you (.castSpell .anyObject)))),
    ("this artifact is untapped", .exists (.filter .this (.tapped false))),
    ("this permanent is untapped", .exists (.filter .this (.tapped false))),
    ("this creature is untapped", .exists (.filter .this (.tapped false))),
    ("it is untapped", .exists (.filter .this (.tapped false))),
    ("it's untapped", .exists (.filter .this (.tapped false))),
    ("it has greater power than this permanent", .all #[.exists .triggerSubject, .cmp .gt (.objectStat .power .triggerSubject) (.objectStat .power .this)]),
    ("it has greater power than this creature", .all #[.exists .triggerSubject, .cmp .gt (.objectStat .power .triggerSubject) (.objectStat .power .this)]),
    ("it has greater power or toughness than this permanent", .all #[.exists .triggerSubject, .any #[.cmp .gt (.objectStat .power .triggerSubject) (.objectStat .power .this), .cmp .gt (.objectStat .toughness .triggerSubject) (.objectStat .toughness .this)]]),
    ("it has greater power or toughness than this creature", .all #[.exists .triggerSubject, .any #[.cmp .gt (.objectStat .power .triggerSubject) (.objectStat .power .this), .cmp .gt (.objectStat .toughness .triggerSubject) (.objectStat .toughness .this)]]),
    ("it doesn't have the same name as another creature you control or a creature card in your graveyard", .not (.any #[.exists (.inZones .battlefield (.all #[.otherThan .triggerSubject, .hasType .creature, .controlledBy .you, .shares .name .triggerSubject])), .exists (.inZones .yourGraveyard (.all #[.hasType .creature, .isKind .card, .shares .name .triggerSubject]))])),
    ("it's your turn", .isYourTurn),
    ("it is your turn", .isYourTurn),
    ("it's not your turn", .not .isYourTurn),
    ("it is not your turn", .not .isYourTurn),
    ("it's night", .isNight),
    ("it is night", .isNight),
    ("it's day", .not .isNight),
    ("it is day", .not .isNight),
    ("you do", .stepSucceeded ⟨0⟩),
    ("it's a combat phase", .duringPhase .combat),
    ("it is a combat phase", .duringPhase .combat),
    ("it's the combat phase", .duringPhase .combat),
    ("it is the combat phase", .duringPhase .combat),
    ("during the combat phase", .duringPhase .combat),
    ("it's during the combat phase", .duringPhase .combat),
    ("you have the city's blessing", .playerPred .you (.hasDesignation .citysBlessing)),
    ("you have an enduring story", .playerPred .you (.hasDesignation .enduringStory)),
    ("you're the monarch", .playerPred .you .isMonarch),
    ("you are the monarch", .playerPred .you .isMonarch),
    ("you cast this spell during your main phase", .castPred (.castDuringYourMainPhase .this)),
    ("this spell was cast during your main phase", .castPred (.castDuringYourMainPhase .this)),
    ("you cast it during your main phase", .castPred (.castDuringYourMainPhase .this)),
    ("you cast it", .all #[.exists .this, .forAll .this .wasCast]),
    ("you cast this spell", .all #[.exists .this, .forAll .this .wasCast]),
    ("you cast this permanent", .all #[.exists .this, .forAll .this .wasCast]),
    ("you cast this creature", .all #[.exists .this, .forAll .this .wasCast]),
    ("they were a creature", .exists (.filter .this (.hasType .creature))),
    ("it was a creature", .exists (.filter .this (.hasType .creature))),
    ("this permanent was a creature", .exists (.filter .this (.hasType .creature))),
    ("this creature was a creature", .exists (.filter .this (.hasType .creature))),
    ("this spell was kicked", .castPred (.wasKicked .this)),
    ("it was kicked", .castPred (.wasKicked .this)),
    ("the gift was promised", .castPred (.giftPromised .this)),
    ("its gift was promised", .castPred (.giftPromised .this)),
    ("its impending cost was paid", .castPred (.impendingPaid .this)),
    ("this permanent's impending cost was paid", .castPred (.impendingPaid .this)),
    ("its teamwork cost was paid", .castPred (.teamworkPaid .this)),
    ("this spell's teamwork cost was paid", .castPred (.teamworkPaid .this)),
    ("teamwork was paid", .castPred (.teamworkPaid .this)),
    ("this spell was cast using teamwork", .castPred (.teamworkPaid .this)),
    ("it was cast using teamwork", .castPred (.teamworkPaid .this)),
    ("its sneak cost was paid", .castPred (.sneakPaid .this)),
    ("sneak was paid", .castPred (.sneakPaid .this)),
    ("its beam me up cost was paid", .castPred (.beamMeUpPaid .this)),
    ("beam me up was paid", .castPred (.beamMeUpPaid .this)),
    ("this spell was cast using beam me up", .castPred (.beamMeUpPaid .this)),
    ("it was cast using beam me up", .castPred (.beamMeUpPaid .this)),
    ("mana from a treasure was spent to cast this spell", .castPred (.manaSpentMatches .fromTreasure .this)),
    ("mana from a treasure was spent to cast it", .castPred (.manaSpentMatches .fromTreasure .this)),
    ("uncounterable mana was spent to cast this spell", .castPred (.manaSpentMatches (.withRider .cantBeCountered) .this)),
    ("this spell wasn't cast from your hand", .not (.castPred (.castFrom .hand .this))),
    ("it wasn't cast from your hand", .not (.castPred (.castFrom .hand .this))),
    ("this spell was cast from a graveyard", .castPred (.castFrom .graveyard .this)),
    ("it was cast from a graveyard", .castPred (.castFrom .graveyard .this)),
    ("this spell was cast from exile", .castPred (.castFrom .exile .this)),
    ("it was cast from exile", .castPred (.castFrom .exile .this)),
    ("this optional effect hasn't been used this turn", .not (.turnHistory (.nthResolutionThisTurn 1))),
    ("this is the first time this ability has resolved this turn", .turnHistory (.nthResolutionThisTurn 1)),
    ("this is the second time this ability has resolved this turn", .turnHistory (.nthResolutionThisTurn 2)),
    ("it's the second time", .turnHistory (.nthResolutionThisTurn 2)),
    ("this is the third time this ability has resolved this turn", .turnHistory (.nthResolutionThisTurn 3)),
    ("it's the third time", .turnHistory (.nthResolutionThisTurn 3))
  ]

/-! ### Mutual Stage-4 Expression Sub-Grammars (`parseNounPhrase`, `parseValueExpr`, `parseConditionWith`, `parseDuration`) -/

mutual

/-- Parse a comparison bound right-hand side (`"4 or greater"`, `"3 or less"`,
`"less than 3"`, `"greater than X"`, `"not equal to 0"`, `"2"`). -/
partial def parseCmpBound? (raw : String) : Option (CmpOp × ValueExpr) :=
  let sl := LowerSlice.ofClean raw
  if let some pre := sl.dropSuffixLow? " or greater" then
    (parseValueExpr pre).map (.ge, ·)
  else if let some pre := sl.dropSuffixLow? " or more" then
    (parseValueExpr pre).map (.ge, ·)
  else if let some pre := sl.dropSuffixLow? " or less" then
    (parseValueExpr pre).map (.le, ·)
  else if let some pre := sl.dropSuffixLow? " or fewer" then
    (parseValueExpr pre).map (.le, ·)
  else if let some rest := sl.dropPrefixLow? "greater than or equal to " then
    (parseValueExpr rest).map (.ge, ·)
  else if let some rest := sl.dropPrefixLow? "less than or equal to " then
    (parseValueExpr rest).map (.le, ·)
  else if let some rest := sl.dropPrefixLow? "greater than " then
    (parseValueExpr rest).map (.gt, ·)
  else if let some rest := sl.dropPrefixLow? "more than " then
    (parseValueExpr rest).map (.gt, ·)
  else if let some rest := sl.dropPrefixLow? "less than " then
    (parseValueExpr rest).map (.lt, ·)
  else if let some rest := sl.dropPrefixLow? "fewer than " then
    (parseValueExpr rest).map (.lt, ·)
  else if let some rest := sl.dropPrefixLow? "not equal to " then
    (parseValueExpr rest).map (.ne, ·)
  else if let some rest := sl.dropPrefixLow? "at least " then
    (parseValueExpr rest).map (.ge, ·)
  else if let some rest := sl.dropPrefixLow? "at most " then
    (parseValueExpr rest).map (.le, ·)
  else if let some rest := sl.dropPrefixLow? "equal to " then
    (parseValueExpr rest).map (.eq, ·)
  else
    (parseValueExpr sl.orig).map (.eq, ·)

/-- Parse a single `"with ..."` predicate atom inside a noun phrase. -/
private partial def parseWithClauseAtom? (raw : String) : Option ObjectPred :=
  let sl := LowerSlice.ofClean raw
  let s := sl.orig
  let low := sl.low
  if let some kw := KeywordTag.ofOracle? s then
    some (.hasKeyword kw)
  else if let some rest := sl.dropPrefixLow? "odd " then
    (parseStatKind? rest).map (.statParity · .odd)
  else if let some rest := sl.dropPrefixLow? "even " then
    (parseStatKind? rest).map (.statParity · .even)
  else if let some pre := sl.dropSuffixLow? " of the chosen quality" then
    (parseStatKind? pre).map (.statParity · .chosenOnSource)
  else if low == "the chosen name" then
    some (.named .chosenOnSource)
  else if let some objStr := sl.dropPrefixLow? "the same name as " then
    (parseSimpleObjectExpr? objStr).map (.shares .name ·)
  else if let some rest := sl.dropPrefixLow? "power or toughness " then
    (parseCmpBound? rest).map fun (op, v) =>
      .any #[.stat .power op v, .stat .toughness op v]
  else if low == "equal or lesser mana value than that spell" || low == "mana value less than or equal to that spell's mana value" then
    some (.stat .manaValue .le (.objectStat .manaValue .triggerSubject))
  else if let some rest := sl.dropPrefixLow? "mana value " then
    (parseCmpBound? rest).map fun (op, v) => .stat .manaValue op v
  else if let some rest := sl.dropPrefixLow? "power " then
    (parseCmpBound? rest).map fun (op, v) => .stat .power op v
  else if let some rest := sl.dropPrefixLow? "toughness " then
    (parseCmpBound? rest).map fun (op, v) => .stat .toughness op v
  else if let some rest := sl.dropPrefixLow? "loyalty " then
    (parseCmpBound? rest).map fun (op, v) => .stat .loyalty op v
  else if let some rest := sl.dropPrefixLow? "defense " then
    (parseCmpBound? rest).map fun (op, v) => .stat .defense op v
  else
    let core := (sl.dropSuffixLow? " on it").getD ((sl.dropSuffixLow? " on them").getD s)
    let coreSl := LowerSlice.of core
    let coreLow := coreSl.low
    if coreLow == "a counter" || coreLow == "one or more counters" || coreLow == "counters" then
      some (.counterCount none .ge (.const 1))
    else if coreLow == "no counters" then
      some (.counterCount none .eq (.const 0))
    else if let some pre := coreSl.dropSuffixLow? " counters" then
      if let some rest := dropPrefixCI? pre "no " then
        match CounterKind.ofPrefix (splitWords rest).toList with
        | some (k, n) =>
          if n == (splitWords rest).size then some (.counterCount (some k) .eq (.const 0))
          else none
        | none => none
      else
        let ws := splitWords pre
        let matchedKind? : Option (CounterKind × Nat) :=
          if ws.size ≥ 2 then
            match CounterKind.ofPrefix [lower ws[ws.size - 2]!, lower ws[ws.size - 1]!] with
            | some (k, 2) => some (k, 2)
            | _ =>
              match CounterKind.ofPrefix [lower ws[ws.size - 1]!] with
              | some (k, 1) => some (k, 1)
              | _ => none
          else if ws.size == 1 then
            match CounterKind.ofPrefix [lower ws[0]!] with
            | some (k, 1) => some (k, 1)
            | _ => none
          else none
        match matchedKind? with
        | some (k, kLen) =>
          let boundStr := String.intercalate " " (ws.extract 0 (ws.size - kLen)).toList
          if boundStr.isEmpty then some (.counterCount (some k) .ge (.const 1))
          else (parseCmpBound? boundStr).map fun (op, v) => .counterCount (some k) op v
        | none =>
          (parseCmpBound? pre).map fun (op, v) => .counterCount none op v
    else
      match CounterKind.matchPhrase ((splitWords core).toList.map lower) with
      | some (n, k, consumed) =>
        if consumed == (splitWords core).size then
          some (.counterCount (some k) .ge (.const (Int.ofNat n)))
        else none
      | none =>
        if let some attStr := ((sl.dropSuffixLow? " attached to it").orElse fun _ =>
            sl.dropSuffixLow? " attached to them") then
          (parseNounPhrase attStr).map fun np => .hasAttachment np.filter
        else none

/-- Parse a `"that ..."` or trailing participial clause on a noun phrase. -/
private partial def parseThatClause? (raw : String) : Option ObjectPred :=
  let sl := LowerSlice.ofClean raw
  let low := sl.low
  if low == "was cast" || low == "were cast" then some .wasCast
  else if low == "is this permanent" || low == "is this creature" || low == "is this" then
    some (.sameAs .this)
  else if low == "is that object" || low == "is that creature" || low == "is that permanent" then
    some (.sameAs .triggerSubject)
  else if low == "is one of those objects" then
    some (.sameAs (.stepVar ⟨0⟩))
  else if low == "isn't permanent you control" || low == "isn't a permanent you control" then
    some (.not (.controlledBy .you))
  else if low == "you've put a counter on this turn" ||
      low == "you've put one or more counters on this turn" ||
      low == "you put a counter on this turn" ||
      low == "you put one or more counters on this turn" then
    some (.history (.receivedCounterThisTurn none (some .you)))
  else if low == "you've put one or more +1/+1 counters on this turn" ||
      low == "you've put a +1/+1 counter on this turn" then
    some (.history (.receivedCounterThisTurn (some .plusOnePlusOne) (some .you)))
  else if low == "was put there from the battlefield this turn" ||
      low == "were put there from the battlefield this turn" then
    some (.history .putIntoGraveyardFromBattlefieldThisTurn)
  else if low == "was put there from anywhere this turn" ||
      low == "were put there from anywhere this turn" then
    some (.history .putIntoGraveyardFromAnywhereThisTurn)
  else if let some zStr := (sl.dropPrefixLow? "was cast from ").orElse (fun _ => sl.dropPrefixLow? "were cast from ") then
    (parseZoneKind? zStr).map ObjectPred.castFrom
  else if low == "entered this turn" || low == "entered the battlefield this turn" then
    some (.history .enteredThisTurn)
  else if low == "attacked this turn" then
    some (.history .attackedThisTurn)
  else if low == "'s attacking alone" || low == "is attacking alone" then
    some (.combatRole .attackingAlone)
  else if low == "dealt damage this turn" then
    some (.history (.dealtDamageThisTurn false none true))
  else if low == "dealt damage" then
    some (.history (.dealtDamageThisTurn false none false))
  else if low == "dealt combat damage this turn" then
    some (.history (.dealtDamageThisTurn true none true))
  else if low == "dealt combat damage" then
    some (.history (.dealtDamageThisTurn true none false))
  else if let some recStr := sl.dropPrefixLow? "dealt combat damage to " then
    if let some recCore := dropSuffixCI? recStr " this turn" then
      match parsePlayerFilter? recCore with
      | some pf => some (.history (.dealtDamageThisTurn true (some (.player pf))))
      | none =>
        (parseNounPhrase recCore).map fun np => .history (.dealtDamageThisTurn true (some (.object np.filter)))
    else none
  else if let some recStr := sl.dropPrefixLow? "dealt damage to " then
    if let some recCore := dropSuffixCI? recStr " this turn" then
      match parsePlayerFilter? recCore with
      | some pf => some (.history (.dealtDamageThisTurn false (some (.player pf))))
      | none =>
        (parseNounPhrase recCore).map fun np => .history (.dealtDamageThisTurn false (some (.object np.filter)))
    else none
  else if low == "'s a copy" || low == "is a copy" || low == "are copies" then some (.isCopy true)
  else if low == "isn't a copy" || low == "is not a copy" || low == "aren't copies" || low == "isnt a copy" then some (.isCopy false)
  else if low == "'s a ring-bearer" || low == "is a ring-bearer" then
    some (.hasDesignation .ringBearer)
  else if low == "'s phased out" || low == "is phased out" || low == "are phased out" then
    some (.phasedOut true)
  else if let some colStr := (sl.dropPrefixLow? "'s ").orElse (fun _ => sl.dropPrefixLow? "is ") then
    let parts := colStr.splitOn " or " |>.map cleanClause |>.filter (!·.isEmpty)
    let cols := parts.filterMap parseColorWord?
    if !cols.isEmpty && cols.length == parts.length then
      some (ObjectPred.orAny (cols.toArray.map fun c => .hasColor (.literal c)))
    else none
  else if let some objStr := (sl.dropPrefixLow? "shares a color with ").orElse (fun _ => sl.dropPrefixLow? "share a color with ") then
    (parseObjectExpr? objStr).map (.shares .color)
  else if let some objStr := (sl.dropPrefixLow? "shares a card type with ").orElse (fun _ => sl.dropPrefixLow? "share a card type with ") then
    (parseObjectExpr? objStr).map (.shares .cardType)
  else if let some objStr := (sl.dropPrefixLow? "shares a creature type with ").orElse (fun _ => sl.dropPrefixLow? "share a creature type with ") then
    (parseObjectExpr? objStr).map (.shares .creatureType)
  else if let some objStr := (sl.dropPrefixLow? "shares a subtype with ").orElse (fun _ => sl.dropPrefixLow? "share a subtype with ") then
    (parseObjectExpr? objStr).map (.shares .subtype)
  else if let some tgtStr := (sl.dropPrefixLow? "targets ").orElse (fun _ => sl.dropPrefixLow? "target ") then
    match parsePlayerExpr? tgtStr with
    | some p => some (.targets (.player p))
    | none => (parseObjectExpr? tgtStr).map fun o => .targets (.object o)
  else if let some hostStr := (sl.dropPrefixLow? "is attached to ").orElse (fun _ => sl.dropPrefixLow? "are attached to ") then
    (parseObjectExpr? hostStr).map ObjectPred.attachedTo
  else if let some innerStr := (sl.dropPrefixLow? "isn't ").orElse (fun _ => (sl.dropPrefixLow? "is not ").orElse (fun _ => sl.dropPrefixLow? "isnt ")) then
    (parseNounPhrase innerStr).map fun np => .not np.filter.pred
  else none

/-- Parse a general `ObjectExpr` (either a simple object reference or a noun phrase). -/
partial def parseObjectExpr? (raw : String) : Option ObjectExpr :=
  let sl := LowerSlice.ofClean raw
  let s := sl.orig
  if let some obj := parseSimpleObjectExpr? s then
    some obj
  else if let some (baseStr, predStr) := sl.splitFirstLow? " matching " false then
    match parseObjectExpr? baseStr, parseNounPhrase predStr with
    | some b, some np => some (.filter b np.filter.pred)
    | _, _ => none
  else if let some (lhsStr, srcStr) := ((sl.splitFirstLow? " linked with " false).orElse fun _ =>
      sl.splitFirstLow? " assimilated with " false) then
    match parseObjectExpr? srcStr with
    | some src =>
      let ll := lower lhsStr
      if ll == "objects" || ll == "the objects" || ll == "permanents" || ll == "the permanents" ||
          ll == "the borg" || ll == "borg" then
        some (.linkedObjects src)
      else
        match parseNounPhrase lhsStr with
        | some np => some (.filter (.linkedObjects src) np.filter.pred)
        | none => some (.linkedObjects src)
    | none => none
  else if let some (lhsStr, srcStr) := sl.splitFirstLow? " exiled with " false then
    match parseObjectExpr? srcStr with
    | some src =>
      let ll := lower lhsStr
      if ll == "cards" || ll == "the cards" || ll == "a card" || ll == "card" then
        some (.linkedExile src)
      else
        match parseNounPhrase lhsStr with
        | some np =>
          let cleanPred := match np.filter.pred with
            | .isKind .card => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
            | other => other
          if cleanPred == .anyObject then some (.linkedExile src)
          else some (.filter (.linkedExile src) cleanPred)
        | none => none
    | none => none
  else if let some preThisWay := ((sl.dropSuffixLow? " revealed this way").orElse fun _ =>
      (sl.dropSuffixLow? " destroyed this way").orElse fun _ =>
      (sl.dropSuffixLow? " exiled this way").orElse fun _ =>
      (sl.dropSuffixLow? " discarded this way").orElse fun _ =>
      sl.dropSuffixLow? " milled this way") then
    let pl := lower preThisWay
    if pl == "cards" || pl == "the cards" || pl == "permanents" || pl == "the permanents" ||
        pl == "objects" || pl == "the objects" then
      some (.stepObjects ⟨0⟩)
    else
      match parseNounPhrase preThisWay with
      | some np =>
        let cleanPred := match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
        if cleanPred == .anyObject then some (.stepObjects ⟨0⟩)
        else some (.filter (.stepObjects ⟨0⟩) cleanPred)
      | none => some (.stepObjects ⟨0⟩)
  else if let some rest := sl.dropPrefixLow? "the top card of " then
    if let some whoStr := dropSuffixCI? rest " library" then
      let whoStr := (dropSuffixCI? whoStr "'s").getD whoStr
      (parsePlayerExpr? whoStr).map fun p => .topOfLibrary p (.const 1)
    else none
  else if let some rest := sl.dropPrefixLow? "the top " then
    if let some (cntStr, tail) := splitFirstCI? rest " cards of " then
      if let some whoStr := dropSuffixCI? tail " library" then
        let whoStr := (dropSuffixCI? whoStr "'s").getD whoStr
        match parseValueExpr cntStr, parsePlayerExpr? whoStr with
        | some v, some p => some (.topOfLibrary p v)
        | _, _ => none
      else none
    else none
  else if let some (lhs, rhs) := sl.splitFirstLow? " other than " false then
    match parseObjectExpr? lhs, parseObjectExpr? rhs with
    | some a, some b => some (.diff a b)
    | _, _ => none
  else
    (parseNounPhrase s).map fun np => np.filter.toExpr

/-- Peel trailing `that`/`with`/`without`/zone/controller suffixes right-to-left using
`LowerSlice` (one lowercase pass per peeled clause). -/
private partial def peelNounTrailingClauses (s0 : String) :
    String × ZoneSetSpec × Bool × Array ObjectPred × Array ObjectPred := Id.run do
  let mut s := s0
  let mut extraPreds : Array ObjectPred := #[]
  let mut ctrlPreds : Array ObjectPred := #[]
  let mut zones : ZoneSetSpec := .battlefield
  let mut explicitZone := false
  let mut progress := true
  while progress do
    progress := false
    let sl := LowerSlice.of s
    if let some (lhs, rhs) := sl.splitLastLow? " that's " false then
      if let some p := parseThatClause? s!"'s {rhs}" then
        extraPreds := #[p] ++ extraPreds; s := lhs; progress := true
    if !progress then
      if let some (lhs, rhs) := sl.splitLastLow? " thats " false then
        if let some p := parseThatClause? s!"'s {rhs}" then
          extraPreds := #[p] ++ extraPreds; s := lhs; progress := true
    if !progress then
      if let some (lhs, rhs) := sl.splitLastLow? " that " false then
        if let some p := parseThatClause? rhs then
          extraPreds := #[p] ++ extraPreds; s := lhs; progress := true
    if !progress then
      if let some (lhs, rhs) := sl.splitFirstLow? " that " false then
        if let some p := parseThatClause? rhs then
          extraPreds := #[p] ++ extraPreds; s := lhs; progress := true
    if !progress then
      if let some (lhs, rhs) := sl.splitLastLow? " attached to " false then
        if !(lower rhs == "it" && (lower lhs).contains " with ") then
          if let some host := parseObjectExpr? rhs then
            extraPreds := #[.attachedTo host] ++ extraPreds; s := lhs; progress := true
    if !progress then
      if let some (lhs, rhs) := sl.splitLastLow? " named " false then
        if !rhs.isEmpty then
          extraPreds := #[.named (.literal rhs)] ++ extraPreds; s := lhs; progress := true
    if !progress then
      if let some pre := sl.dropSuffixLow? " other than enchanted creature" then
        extraPreds := #[.otherThan .attachedHost] ++ extraPreds; s := pre; progress := true
    if !progress then
      if let some pre := sl.dropSuffixLow? " of the chosen type" then
        extraPreds := #[.hasSubtype .chosenOnSource] ++ extraPreds; s := pre; progress := true
    if !progress then
      if let some pre := sl.dropSuffixLow? " of the chosen color" then
        extraPreds := #[.hasColor .chosenOnSource] ++ extraPreds; s := pre; progress := true
    if !progress then
      if let some pre := (sl.dropSuffixLow? " in your commander's color identity").orElse
          (fun _ => sl.dropSuffixLow? " in your commanders color identity") then
        extraPreds := #[.hasColor .commanderIdentity] ++ extraPreds; s := pre; progress := true
    if !progress then
      if let some pre := sl.dropSuffixLow? " attacking alone" then
        extraPreds := #[.combatRole .attackingAlone] ++ extraPreds; s := pre; progress := true
    if !progress then
      if let some (lhs, rhs) := sl.splitLastLow? " attacking " false then
        let ll := lower lhs
        if !ll.endsWith " or" && !ll.endsWith "target" && ll != "a" && ll != "an" && ll != "each" then
          if let some who := parsePlayerExpr? rhs then
            extraPreds := #[.combatRole (.attackingPlayer who)] ++ extraPreds; s := lhs; progress := true
    if !progress then
      if let some (lhs, rhs) := sl.splitLastLow? " blocking " false then
        let ll := lower lhs
        if !ll.endsWith " or" && !ll.endsWith "target" && ll != "a" && ll != "an" && ll != "each" then
          if let some atk := parseObjectExpr? rhs then
            extraPreds := #[.combatRole (.blockingObject atk)] ++ extraPreds; s := lhs; progress := true
    if !progress then
      if let some (lhs, rhs) := sl.splitLastLow? " without " false then
        let items := rhs.splitOn " and " |>.map cleanClause |>.filter (!·.isEmpty)
        let mut parsed : Array ObjectPred := #[]
        let mut ok := !items.isEmpty
        for item in items do
          match parseWithClauseAtom? item with
          | some p => parsed := parsed.push (.not p)
          | none => ok := false
        if ok then
          extraPreds := parsed ++ extraPreds; s := lhs; progress := true
    if !progress then
      if let some (lhs, rhs) := sl.splitLastLow? " with " false then
        match parseWithClauseAtom? rhs with
        | some p =>
          extraPreds := #[p] ++ extraPreds; s := lhs; progress := true
        | none =>
          let items := rhs.splitOn " and " |>.map cleanClause |>.filter (!·.isEmpty)
          let mut parsed : Array ObjectPred := #[]
          let mut ok := !items.isEmpty
          for item in items do
            match parseWithClauseAtom? item with
            | some p => parsed := parsed.push p
            | none => ok := false
          if ok then
            extraPreds := parsed ++ extraPreds; s := lhs; progress := true
    if !progress && !explicitZone then
      for (sfx, zSpec) in nounZoneSuffixes do
        if let some pre := sl.dropSuffixLow? sfx then
          zones := zSpec; explicitZone := true; s := pre; progress := true; break
      if !progress then
        if let some (lhs, rhs) := (sl.splitLastLow? " in " false).orElse (fun _ => sl.splitLastLow? " from " false) then
          if let some (ownerStr, zoneStr) := splitFirstCI? rhs "'s " then
            if let some zk := parseZoneKind? zoneStr then
              if let some pf := parsePlayerFilter? ownerStr then
                zones := { zones := #[zk], owner := .matching pf }
                explicitZone := true; s := lhs; progress := true
              else if let some pe := parsePlayerExpr? ownerStr then
                zones := { zones := #[zk], owner := .ofPlayer pe }
                explicitZone := true; s := lhs; progress := true
    if !progress then
      if let some (lhs, anchor) := sl.splitLastLow? " whose chosen option is " false then
        extraPreds := extraPreds.push (.chosenAnchorIs (cleanClause anchor)); s := lhs; progress := true
      else if let some pre := sl.dropSuffixLow? " of their choice" then
        s := pre; progress := true
    if !progress && ctrlPreds.isEmpty then
      for (sfx, ps) in nounCtrlSuffixes do
        if let some pre := sl.dropSuffixLow? sfx then
          ctrlPreds := ctrlPreds ++ ps; s := pre; progress := true; break
  return (s, zones, explicitZone, ctrlPreds, extraPreds)

/-- Stage-4 compositional Oracle noun-phrase parser:
`[quantifier] [another/other] [target] [modifiers] <type/subtype/noun> [controller] [zone] [with/without ...] [that ...]`. -/
partial def parseNounPhrase (raw : String) : Option ParsedNounPhrase := Id.run do
  let s0 := cleanClause raw
  if s0.isEmpty then return none

  -- 0. Compound `"<A> card or <B>"` / `"<A> or <B>"` disjunctions with per-branch modifiers.
  let stripPlainCard (p : ObjectPred) : ObjectPred :=
    match p with
    | .isKind .card => .anyObject
    | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
    | other => other
  let sl0 := LowerSlice.of s0
  if let some (lhs, rhs) := sl0.splitFirstLow? " card or " false then
    match parseNounPhrase (lhs ++ " card"), parseNounPhrase rhs with
    | some np1, some np2 =>
      if np1.filter.zones == np2.filter.zones then
        let p1 := stripPlainCard np1.filter.pred
        let p2 := stripPlainCard np2.filter.pred
        return some {
          quantifier := np1.quantifier
          isTarget := np1.isTarget
          filter := { zones := np1.filter.zones, pred := .all #[.any #[p1, p2], .isKind .card] }
        }
    | _, _ => pure ()
  if let some (lhs, rhs) := (sl0.splitFirstLow? "basic land or " false).map (fun (pre, r) => (pre ++ "basic land", r)) |>.orElse
      (fun _ => (sl0.splitFirstLow? "plains or nonland " false).map (fun (pre, r) => (pre ++ "Plains", "nonland " ++ r))) then
    match parseNounPhrase lhs, parseNounPhrase rhs with
    | some np1, some np2 =>
      let p1 := stripPlainCard np1.filter.pred
      let p2 := stripPlainCard np2.filter.pred
      let hasCard := (lower rhs).contains " card"
      let pred := if hasCard then ObjectPred.all #[.any #[p1, p2], .isKind .card] else .any #[p1, p2]
      return some {
        quantifier := np1.quantifier
        isTarget := np1.isTarget
        filter := { zones := np2.filter.zones, pred }
      }
    | _, _ => pure ()

  -- 1. Peel trailing clauses right-to-left.
  let (s1, zones0, explicitZone, ctrlPreds, extraPreds) := peelNounTrailingClauses s0

  -- 2. Parse leading quantifier, optional `another`/`other`, and optional `target`.
  let s2 := (dropPrefixCI? s1 "each of ").getD s1
  let toks := (splitWords s2).map fun w => if w.endsWith "," then (w.dropEnd 1).copy else w
  if toks.isEmpty then return none
  let (idx, quant, hasExplicitQuant, otherBeforeTarget, sawPluralLead, isTarget) := parseNounLeadingQuant toks

  -- 3. Scan modifiers and head noun(s).
  let some (preds, sawPluralBody, sawSpellHead, sawCardHead) := scanNounTokens toks idx otherBeforeTarget | return none
  let sawPluralHead := sawPluralLead || sawPluralBody

  -- 4. Infer default zone & sort predicates into canonical MTG Oracle order.
  let zones :=
    if !explicitZone && sawSpellHead then ZoneSetSpec.stack
    else if !explicitZone && sawCardHead && ctrlPreds.isEmpty then ZoneSetSpec.battlefield
    else zones0
  let allPreds := rankObjectPreds (preds ++ ctrlPreds ++ extraPreds)
  let finalQuant :=
    if !hasExplicitQuant && sawPluralHead then .plural else quant
  return some {
    quantifier := finalQuant
    isTarget
    filter := { zones, pred := ObjectPred.andAll allPreds }
  }

/-- Stage-4 compositional Oracle value-expression parser (`ValueExpr`). -/
partial def parseValueExpr (raw : String) : Option ValueExpr := Id.run do
  let mut s := cleanClause raw
  if s.isEmpty then return none

  if let some rest := dropPrefixCI? s "where x is " then s := rest
  else if let some rest := dropPrefixCI? s "equal to " then s := rest

  let sl := LowerSlice.of s
  let low := sl.low
  -- `O(1)` exact-string value expressions (`"x"`, step outcomes, player metrics, cast counts).
  if let some v := exactValueMap.get? low then return some v
  if let some n := parseIntWord? s then return some (.const n)

  -- Prefix unary / binary combinators.
  if let some rest := sl.dropPrefixLow? "twice " then
    return (parseValueExpr rest).map fun v => .binary .mul (.const 2) v
  if let some rest := sl.dropPrefixLow? "half " then
    if let some inner := (dropSuffixCI? rest ", rounded up").orElse (fun _ => dropSuffixCI? rest " rounded up") then
      return (parseValueExpr inner).map fun v => .binary .divFloor (.binary .add v (.const 1)) (.const 2)
    let inner := (dropSuffixCI? rest ", rounded down").getD
      ((dropSuffixCI? rest " rounded down").getD rest)
    return (parseValueExpr inner).map fun v => .binary .divFloor v (.const 2)
  if let some rest := sl.dropPrefixLow? "the greater of " then
    if let some (a, b) := splitFirstCI? rest " and " then
      match parseValueExpr a, parseValueExpr b with
      | some va, some vb => return some (.binary .max va vb)
      | _, _ => pure ()
  if let some rest := sl.dropPrefixLow? "the lesser of " then
    if let some (a, b) := splitFirstCI? rest " and " then
      match parseValueExpr a, parseValueExpr b with
      | some va, some vb => return some (.binary .min va vb)
      | _, _ => pure ()

  -- Infix arithmetic (`plus`, `minus`, `times`, `divided by`).
  if let some (a, b) := sl.splitLastLow? " plus " false then
    match parseValueExpr a, parseValueExpr b with
    | some va, some vb => return some (.binary .add va vb)
    | _, _ => pure ()
  if let some (a, b) := sl.splitLastLow? " minus " false then
    match parseValueExpr a, parseValueExpr b with
    | some va, some vb => return some (.binary .sub va vb)
    | _, _ => pure ()
  if let some (a, b) := sl.splitLastLow? " times " false then
    match parseValueExpr a, parseValueExpr b with
    | some va, some vb => return some (.binary .mul va vb)
    | _, _ => pure ()
  if let some (a, b) := sl.splitLastLow? " divided by " false then
    let b' := (dropSuffixCI? b ", rounded down").getD
      ((dropSuffixCI? b " rounded down").getD b)
    match parseValueExpr a, parseValueExpr b' with
    | some va, some vb => return some (.binary .divFloor va vb)
    | _, _ => pure ()

  -- Devotion shorthand (`your devotion to <color>`).
  if let some colStr := sl.dropPrefixLow? "your devotion to " then
    if let some c := parseColorWord? colStr then
      return some (.manaSymbols (some c) (.inZones .battlefield (.controlledBy .you)))

  -- Player metrics (`<who>'s life total`, `the number of cards in <who> hand/library/graveyard`, etc.).
  if let some pre := sl.dropSuffixLow? " life total" then
    let whoStr := (dropSuffixCI? pre "'s").getD pre
    if let some who := parsePlayerExpr? whoStr then
      return some (.playerMetric .life who)
  if let some rest := (sl.dropPrefixLow? "the number of cards that were put into ").orElse
      (fun _ => sl.dropPrefixLow? "the number of cards put into ") then
    if let some (whoPre, _) := splitFirstCI? rest "'s graveyard from " then
      if let some who := parsePlayerExpr? whoPre then
        return some (.playerMetric .cardsMilledThisTurn who)
  if let some rest := sl.dropPrefixLow? "the number of cards in " then
    if let some whoPre := dropSuffixCI? rest " hand" then
      let whoStr := (dropSuffixCI? whoPre "'s").getD whoPre
      if let some who := parsePlayerExpr? whoStr then
        return some (.playerMetric .handSize who)
    if let some whoPre := dropSuffixCI? rest " library" then
      let whoStr := (dropSuffixCI? whoPre "'s").getD whoPre
      if let some who := parsePlayerExpr? whoStr then
        return some (.playerMetric .librarySize who)
    if let some whoPre := dropSuffixCI? rest " graveyard" then
      let whoStr := (dropSuffixCI? whoPre "'s").getD whoPre
      if let some who := parsePlayerExpr? whoStr then
        return some (.playerMetric .graveyardSize who)
  if let some rest := (sl.dropPrefixLow? "the amount of life ").orElse
      (fun _ => sl.dropPrefixLow? "the life ") then
    if let some whoStr := dropSuffixCI? rest " gained this turn" then
      if let some who := parsePlayerExpr? whoStr then
        return some (.playerMetric .lifeGainedThisTurn who)
    if let some whoStr := dropSuffixCI? rest " lost this turn" then
      if let some who := parsePlayerExpr? whoStr then
        return some (.playerMetric .lifeLostThisTurn who)

  -- Mana symbols (`the number of [<color>] mana symbols in the mana costs of <objs>`).
  if let some rest := sl.dropPrefixLow? "the number of " then
    if let some (pre, objStr) := splitFirstCI? rest "mana symbols in the mana costs of " then
      if let some objs := parseObjectExpr? objStr then
        if pre.isEmpty then return some (.manaSymbols none objs)
        else if let some c := parseColorWord? pre then return some (.manaSymbols (some c) objs)

  -- Domain / Delirium / subtype counts.
  if let some rest := sl.dropPrefixLow? "the number of basic land types among " then
    return (parseObjectExpr? rest).map ValueExpr.basicLandTypeCount
  if let some rest := sl.dropPrefixLow? "the number of card types among " then
    return (parseObjectExpr? rest).map ValueExpr.cardTypeCount
  if let some rest := sl.dropPrefixLow? "the number of differently named " then
    return (parseObjectExpr? rest).map fun objs => .aggregate .countDistinct .name objs
  if let some rest := sl.dropPrefixLow? "the number of different " then
    if let some (statStr, objStr) := splitFirstCI? rest " among " then
      match parseStatKind? statStr, parseObjectExpr? objStr with
      | some sk, some objs => return some (.aggregate .countDistinct (.stat sk) objs)
      | _, _ => pure ()
  if let some rest := (sl.dropPrefixLow? "the number of ").orElse (fun _ => sl.dropPrefixLow? "for each ") then
    if let some (catStr, objStr) := splitFirstCI? rest " among " then
      if let some cat := parseSubtypeCategory? catStr then
        if let some objs := parseObjectExpr? objStr then
          return some (.subtypeCount cat objs)
  if let some rest := sl.dropPrefixLow? "for every " then
    let ws := splitWords rest
    if ws.size >= 3 then
      if let some n := parseNatWord? ws[0]! then
        if n > 0 then
          let tail := String.intercalate " " (ws.extract 1 ws.size).toList
          if let some (catStr, objStr) := splitFirstCI? tail " among " then
            if let some cat := parseSubtypeCategory? catStr then
              if let some objs := parseObjectExpr? objStr then
                return some (.binary .divFloor (.subtypeCount cat objs) (.const (Int.ofNat n)))
          if let some objs := parseObjectExpr? tail then
            return some (.binary .divFloor (.aggregate .count .one objs) (.const (Int.ofNat n)))

  -- Counters (`the number of [<kind>] counter(s) on <obj>`).
  if let some rest := (sl.dropPrefixLow? "the number of counters on ").orElse
      (fun _ => sl.dropPrefixLow? "the number of counter on ") then
    return (parseObjectExpr? rest).map (.counterCount none)
  if let some rest := (sl.dropPrefixLow? "the number of ").orElse (fun _ => sl.dropPrefixLow? "for each ") then
    if let some (kindStr, objStr) := (splitFirstCI? rest " counters on ").orElse
        (fun _ => splitFirstCI? rest " counter on ") then
      let ws := (splitWords kindStr).toList.map lower
      match CounterKind.ofPrefix ws, parseObjectExpr? objStr with
      | some (k, n), some obj =>
        if n == ws.length then return some (.counterCount (some k) obj)
      | _, _ => pure ()

  -- Aggregates (`the total <stat> of`, `the greatest/least <stat> among`, `the number of`, `for each`).
  if let some rest := sl.dropPrefixLow? "the total " then
    if let some (statStr, objStr) := splitFirstCI? rest " of " then
      match parseStatKind? statStr, parseObjectExpr? objStr with
      | some sk, some objs => return some (.aggregate .sum (.stat sk) objs)
      | _, _ => pure ()
  if let some rest := sl.dropPrefixLow? "the greatest " then
    if let some (statStr, objStr) := splitFirstCI? rest " among " then
      match parseStatKind? statStr, parseObjectExpr? objStr with
      | some sk, some objs => return some (.aggregate .max (.stat sk) objs)
      | _, _ => pure ()
  if let some rest := sl.dropPrefixLow? "the least " then
    if let some (statStr, objStr) := splitFirstCI? rest " among " then
      match parseStatKind? statStr, parseObjectExpr? objStr with
      | some sk, some objs => return some (.aggregate .min (.stat sk) objs)
      | _, _ => pure ()
  if let some rest := sl.dropPrefixLow? "the number of " then
    return (parseObjectExpr? rest).map fun objs => .aggregate .count .one objs
  if let some rest := sl.dropPrefixLow? "for each " then
    return (parseObjectExpr? rest).map fun objs => .aggregate .count .one objs

  -- Object stats (`<obj>'s <stat>` or `its <stat>`).
  if let some rest := sl.dropPrefixLow? "its " then
    if let some sk := parseStatKind? rest then
      return some (.objectStat sk .this)
  if let some (objStr, statStr) := sl.splitLastLow? "'s " false then
    match parseObjectExpr? objStr, parseStatKind? statStr with
    | some obj, some sk => return some (.objectStat sk obj)
    | _, _ => pure ()

  return none

/-- Parse a turn-history condition clause ending in `"this turn"` or `"last turn"`. -/
private partial def parseTurnHistory? (raw : String) : Option EventHistoryPred := Id.run do
  let sl := LowerSlice.ofClean raw
  let low := sl.low
  if low == "you've scried this turn" || low == "you scried this turn" then
    return some (.scriedThisTurn .you)
  if low == "you've surveilled this turn" || low == "you surveilled this turn" then
    return some (.surveilledThisTurn .you)
  if let some pre := sl.dropSuffixLow? " scried this turn" then
    if let some pf := parsePlayerFilter? pre then return some (.scriedThisTurn pf)
  if let some pre := sl.dropSuffixLow? " surveilled this turn" then
    if let some pf := parsePlayerFilter? pre then return some (.surveilledThisTurn pf)

  let (body0, isLastTurn) ←
    match sl.dropSuffixLow? " last turn" with
    | some b => (b, true)
    | none =>
      match sl.dropSuffixLow? " this turn" with
      | some b => (b, false)
      | none => return none
  let body :=
    let b1 :=
      match dropPrefixCI? body0 "you've " with
      | some r => "you " ++ r
      | none =>
        match dropPrefixCI? body0 "you have " with
        | some r => "you " ++ r
        | none => body0
    b1.replace " drawn " " drew "
  let bSl := LowerSlice.of body
  let wrap (who : PlayerFilter) (pat : EventPattern) : EventHistoryPred :=
    if isLastTurn then .eventOccurredLastTurn who pat else .eventOccurredThisTurn who pat

  if let some npStr := bSl.dropSuffixLow? " died" then
    if let some (cntStr, restNp) := splitFirstCI? npStr " or more " then
      match parseNatWord? cntStr, parseNounPhrase restNp with
      | some n, some np => return some (wrap .any (.permanentDied np.filter.pred n))
      | _, _ => pure ()
    return (parseNounPhrase npStr).map fun np => wrap .any (.permanentDied np.filter.pred 1)
  if let some npStr := bSl.dropSuffixLow? " left the battlefield" then
    return (parseNounPhrase npStr).map fun np => wrap .any (.permanentLeftBattlefield np.filter.pred)
  if let some (npStr, underStr) := bSl.splitFirstLow? " entered under " false then
    let whoStr := (dropSuffixCI? underStr "'s control").getD
      ((dropSuffixCI? underStr " control").getD underStr)
    match parseNounPhrase npStr, parsePlayerFilter? whoStr with
    | some np, some pf => return some (wrap pf (.permanentEntered np.filter.pred))
    | _, _ => pure ()
  if let some (npStr, underStr) := bSl.splitFirstLow? " entered the battlefield under " false then
    let whoStr := (dropSuffixCI? underStr "'s control").getD
      ((dropSuffixCI? underStr " control").getD underStr)
    match parseNounPhrase npStr, parsePlayerFilter? whoStr with
    | some np, some pf => return some (wrap pf (.permanentEntered np.filter.pred))
    | _, _ => pure ()
  if let some npStr := bSl.dropSuffixLow? " entered the battlefield" then
    return (parseNounPhrase npStr).map fun np => wrap .any (.permanentEntered np.filter.pred)
  if let some npStr := bSl.dropSuffixLow? " entered" then
    return (parseNounPhrase npStr).map fun np => wrap .any (.permanentEntered np.filter.pred)

  if let some (whoStr, npStr) := bSl.splitFirstLow? " attacked with " false then
    if let some pf := parsePlayerFilter? whoStr then
      if let some (cntStr, restNp) := splitFirstCI? npStr " or more " then
        match parseNatWord? cntStr, parseNounPhrase restNp with
        | some n, some np => return some (wrap pf (.attackedWith np.filter.pred n))
        | _, _ => pure ()
      if let some np := parseNounPhrase npStr then
        return some (wrap pf (.attackedWith np.filter.pred 1))
  if let some whoStr := bSl.dropSuffixLow? " attacked" then
    if let some pf := parsePlayerFilter? whoStr then
      return some (wrap pf (.attackedWith .anyObject 1))

  if let some (whoStr, npStr) := bSl.splitFirstLow? " cast " false then
    match parsePlayerFilter? whoStr, parseNounPhrase npStr with
    | some pf, some np =>
      let sp := match np.filter.pred with
        | .isKind .spell => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
        | other => other
      return some (wrap pf (.castSpell sp))
    | _, _ => pure ()

  if let some (whoStr, rest) := bSl.splitFirstLow? " drew " false then
    if let some pf := parsePlayerFilter? whoStr then
      let rl := lower rest
      if rl == "a card" then return some (wrap pf (.drewCard 1))
      if let some cntStr := dropSuffixCI? rest " or more cards" then
        if let some n := parseNatWord? cntStr then return some (wrap pf (.drewCard n))

  if let some (whoStr, npStr) := bSl.splitFirstLow? " discarded " false then
    if let some pf := parsePlayerFilter? whoStr then
      if lower npStr == "a card" then return some (wrap pf (.discardedCard .anyObject))
      if let some np := parseNounPhrase npStr then
        return some (wrap pf (.discardedCard np.filter.pred))

  if let some (whoStr, rest) := bSl.splitFirstLow? " milled " false then
    if let some pf := parsePlayerFilter? whoStr then
      let rl := lower rest
      if rl == "a card" then return some (wrap pf (.milledCard 1))
      if let some cntStr := dropSuffixCI? rest " or more cards" then
        if let some n := parseNatWord? cntStr then return some (wrap pf (.milledCard n))

  if let some (whoStr, rest) := bSl.splitFirstLow? " gained " false then
    if let some pf := parsePlayerFilter? whoStr then
      if lower rest == "life" then return some (wrap pf (.gainedLife 1))
      if let some cntStr := dropSuffixCI? rest " or more life" then
        if let some n := parseNatWord? cntStr then return some (wrap pf (.gainedLife n))

  if let some (whoStr, rest) := bSl.splitFirstLow? " lost " false then
    if let some pf := parsePlayerFilter? whoStr then
      if lower rest == "life" then return some (wrap pf (.lostLife 1))
      if let some cntStr := dropSuffixCI? rest " or more life" then
        if let some n := parseNatWord? cntStr then return some (wrap pf (.lostLife n))

  for (sfx, combatOnly, noncombatOnly) in
      [(" were dealt combat damage", true, false),
       (" was dealt combat damage", true, false),
       (" has been dealt combat damage", true, false),
       (" have been dealt combat damage", true, false),
       (" were dealt noncombat damage", false, true),
       (" was dealt noncombat damage", false, true),
       (" has been dealt noncombat damage", false, true),
       (" have been dealt noncombat damage", false, true),
       (" were dealt damage", false, false),
       (" was dealt damage", false, false),
       (" has been dealt damage", false, false),
       (" have been dealt damage", false, false)] do
    if let some whoStr := bSl.dropSuffixLow? sfx then
      if let some pf := parsePlayerFilter? whoStr then
        return some (wrap pf (.dealtDamage combatOnly noncombatOnly))

  if let some whoStr := bSl.dropSuffixLow? " activated a loyalty ability" then
    if let some pf := parsePlayerFilter? whoStr then
      return some (wrap pf .activatedLoyalty)
  if let some whoStr := bSl.dropSuffixLow? " proliferated" then
    if let some pf := parsePlayerFilter? whoStr then
      return some (wrap pf .proliferated)
  if let some whoStr := bSl.dropSuffixLow? " faced a dilemma" then
    if let some pf := parsePlayerFilter? whoStr then
      return some (wrap pf (.facedDilemma 1))
  if let some (whoStr, rest) := bSl.splitFirstLow? " faced " false then
    if let some pf := parsePlayerFilter? whoStr then
      if let some nStr := dropSuffixCI? rest " or more dilemmas" then
        if let some n := parseNatWord? nStr then
          return some (wrap pf (.facedDilemma n))
  if let some (npStr, handRest) := (bSl.splitFirstLow? " was returned to " false).orElse
      (fun _ => bSl.splitFirstLow? " were returned to " false) then
    if let some whoPre := (dropSuffixCI? handRest " hand from the battlefield").orElse
        (fun _ => dropSuffixCI? handRest " hand") then
      let whoStr := (dropSuffixCI? whoPre "'s").getD whoPre
      match parseNounPhrase npStr, parsePlayerFilter? whoStr with
      | some np, some pf => return some (wrap pf (.permanentReturnedToHand np.filter.pred))
      | _, _ => pure ()
  if let some (whoStr, subStr) := bSl.splitFirstLow? " beheld " false then
    if let some pf := parsePlayerFilter? whoStr then
      let subStr := (dropPrefixCI? subStr "an ").getD ((dropPrefixCI? subStr "a ").getD subStr)
      if let some sub := CardSubtype.ofOracle? subStr then
        return some (wrap pf (.beheld sub))

  return none

/-- Unified compositional Oracle condition parser (`Condition`), consolidating
general (`mode := .general`), static-ability (`mode := .static`), and
discourse-aware instruction (`mode := .instr`) condition grammars. -/
partial def parseConditionWith (opts : CondParseOpts) (raw : String) : Option Condition := Id.run do
  let s0 :=
    if opts.cardName.isEmpty then cleanClause raw
    else cleanClause (replaceCardNameOutsideQuotes raw opts.cardName "this permanent")
  if s0.isEmpty then return none

  -- Static-mode canonical shortcuts (preserving `StaticAbility.cond*` canonical shapes).
  if opts.mode == .static then
    let slS := LowerSlice.of s0
    if let some c := staticExactCondMap.get? slS.low then
      return some c
    if let some rest := (slS.dropPrefixLow? "its power is ").orElse
        (fun _ => slS.dropPrefixLow? "this permanent's power is ") then
      if let some nStr := dropSuffixCI? rest " or less" then
        if let some n := parseNatWord? nStr then
          return some (.forAll .this (.stat .power .le (.const (Int.ofNat n))))
      if let some nStr := dropSuffixCI? rest " or greater" then
        if let some n := parseNatWord? nStr then
          return some (.forAll .this (.stat .power .ge (.const (Int.ofNat n))))
    if let some rest := slS.dropPrefixLow? "you control " then
      let rSl := LowerSlice.of rest
      if let some nStr := rSl.dropSuffixLow? " or more basic lands" then
        if let some n := parseNatWord? nStr then
          return some (.cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.hasSupertype .basic, .hasType .land, .controlledBy .you]))) (.const n))
      if let some nStr := rSl.dropSuffixLow? " or more other lands" then
        if let some n := parseNatWord? nStr then
          return some (.cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.otherThan .this, .hasType .land, .controlledBy .you]))) (.const n))
      if let some subStr := rSl.dropPrefixLow? "another " then
        if let some sub := CardSubtype.ofOracle? subStr then
          return some (.exists (.inZones .battlefield (.all #[.otherThan .this, .hasSubtype (.literal sub), .controlledBy .you])))
      if rSl.low.contains " or " then
        if let some subs := parseOrSubtypes? rest then
          if subs.size ≥ 2 && subs.all (·.kind == .land) then
            let subPred : ObjectPred := if subs.size == 1 then .hasSubtype (.literal subs[0]!) else .any (subs.map fun st => .hasSubtype (.literal st))
            return some (.exists (.inZones .battlefield (.all #[.hasType .land, subPred, .controlledBy .you])))
      let afterArt := (rSl.dropPrefixLow? "an ").orElse (fun _ => rSl.dropPrefixLow? "a ") |>.getD rest
      if let some sub := CardSubtype.ofOracle? afterArt then
        return some (.exists (.inZones .battlefield (.all #[.hasSubtype (.literal sub), .controlledBy .you])))
      if let some np := parseNounPhrase (rest ++ " you control") then
        return some (.exists np.filter.toExpr)
      if let some (a, b) := rSl.splitFirstLow? " or " then
        match parseConditionWith opts ("you control " ++ a), parseConditionWith opts ("you control " ++ b) with
        | some c1, some c2 => return some (.any #[c1, c2])
        | _, _ => pure ()
    if let some rest := slS.dropPrefixLow? "your opponents control " then
      if let some nStr := dropSuffixCI? rest " or more lands" then
        if let some n := parseNatWord? nStr then
          return some (.cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .land, .controlledBy .opponent]))) (.const n))
    if let some rest := slS.dropPrefixLow? "there are " then
      let rSl := LowerSlice.of rest
      if let some nStr := rSl.dropSuffixLow? " or more creature cards in your graveyard" then
        if let some n := parseNatWord? nStr then
          return some (.cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.all #[.isKind .card, .hasType .creature]))) (.const n))
      if let some nStr := rSl.dropSuffixLow? " or more other cards in your graveyard" then
        if let some n := parseNatWord? nStr then
          return some (.cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.otherThan .this))) (.const n))
      if let some nStr := rSl.dropSuffixLow? " or more cards in your graveyard" then
        if let some n := parseNatWord? nStr then
          return some (.cmp .ge (.playerMetric .graveyardSize .you) (.const n))
      if let some nStr := rSl.dropSuffixLow? " or more lore counters among sagas you control" then
        if let some n := parseNatWord? nStr then
          return some (.cmp .ge (.aggregate .sum (.counterCount (some .lore)) (.inZones .battlefield (.all #[.hasSubtype (.literal .saga), .controlledBy .you]))) (.const n))
    if let some rest := slS.dropPrefixLow? "an opponent has " then
      if let some nStr := dropSuffixCI? rest " or more poison counters" then
        if let some n := parseNatWord? nStr then
          return some (.playerPred (.matching .opponent (.metric .poisonCounters .ge (.const n))) .any)

  -- Instruction-mode discourse-aware conditions (checked before general fallback so
  -- discourse bindings `lastActionVar?`, `lastSubject?`, `lastPlayer?`, `parseObj?` win).
  if opts.mode == .instr then
    let slI := LowerSlice.of s0
    let l := slI.low
    let stepVar : VarId := opts.lastActionVar?.getD ⟨0⟩
    let actorP : PlayerExpr := opts.lastPlayer?.getD (opts.triggerPlayerRole?.getD (.triggerPlayer .actor))
    if l == "not" || l == "not " || l == "not (you do)" || l == "you don't" then
      return some (.not (.stepSucceeded stepVar))
    if let some inner := slI.dropPrefixLow? "not (" then
      if let some core := dropSuffixCI? inner ")" then
        if let some c := parseConditionWith opts core then
          return some (.not c)
    if l == "that card is still on top of your library" || l == "it is still on top of your library" ||
        l == "it's still on top of your library" then
      return some (.exists (.filter (.topOfLibrary .you (.const 1)) (.sameAs (.stepVar stepVar))))
    if let some restOpp := (slI.dropPrefixLow? "the player is your opponent and has ").orElse
        (fun _ => slI.dropPrefixLow? "that player is your opponent and has ") then
      if let some nStr := dropSuffixCI? restOpp " or more cards in hand" then
        if let some n := parseNatWord? nStr then
          return some (.all #[
            .playerPred actorP (.matchesExpr .opponents),
            .cmp .ge (.playerMetric .handSize actorP) (.const (Int.ofNat n))
          ])
    if l == "the player is your opponent" || l == "that player is your opponent" ||
        l == "that player is each opponent" || l == "that player is an opponent" then
      return some (.playerPred actorP (.matchesExpr .opponents))
    if let some putCtrRest := slI.dropPrefixLow? "you put " then
      if let some (nPart, tailCtr) := splitFirstUnquotedCI? putCtrRest " or more " then
        let tLow := lower tailCtr
        if tLow.contains "counter" && tLow.endsWith " this way" then
          if let some n := parseNatWord? nPart then
            return some (.cmp .ge (.stepMetric .countersChanged stepVar) (.const (Int.ofNat n)))
    if l == "it's attacking" || l == "this permanent is attacking" || l == "this creature is attacking" then
      let subj := opts.lastSubject?.getD (if opts.isTrigger && !opts.isSelfTrigger then .triggerSubject else .this)
      return some (.exists (.filter subj (.combatRole .attacking)))
    if l == "it wasn't attacking" || l == "it isn't attacking" then
      let subj := opts.lastSubject?.getD (if opts.isTrigger then .triggerSubject else .this)
      return some (.not (.exists (.filter subj (.combatRole .attacking))))
    if l == "it isn't a token" || l == "they're not a token" then
      let subj := opts.lastSubject?.getD (if opts.isSelfTrigger then .this else .triggerSubject)
      return some (.not (.exists (.filter subj .isToken)))
    if l == "it isn't a creature" || l == "the token isn't a creature" then
      let subj := opts.lastActionVar?.map .stepObjects |>.getD (opts.lastSubject?.getD .this)
      return some (.not (.exists (.filter subj (.hasType .creature))))
    if l == "this permanent isn't a creature" || l == "this equipment isn't a creature" then
      return some (.not (.exists (.filter .this (.hasType .creature))))
    if l.contains "excess damage was dealt" && l.contains "this way" then
      return some (.cmp .gt (.stepMetric .excessDamage stepVar) (.const 0))
    if l == "you do" || l == "they do" || l == "that player does" || l == "that opponent does" then
      return some (.stepSucceeded stepVar)
    if let some drawRest := slI.dropPrefixLow? "you draw " then
      if let some nStr := dropSuffixCI? drawRest " or more cards this way" then
        if let some n := parseNatWord? nStr then
          return some (.cmp .ge (.stepMetric .movedCount stepVar) (.const (Int.ofNat n)))
    if let some movedRest := slI.dropPrefixLow? "the number of cards moved this way is " then
      if let some nStr := (dropSuffixCI? movedRest " or greater").orElse (fun _ => dropSuffixCI? movedRest " or more") then
        if let some n := parseNatWord? nStr then
          return some (.cmp .ge (.stepMetric .movedCount stepVar) (.const (Int.ofNat n)))
    if let some sacRest := slI.dropPrefixLow? "you sacrificed " then
      if let some whatStr := dropSuffixCI? sacRest " this way" then
        if let some np := parseNounPhrase whatStr then
          let obj := match opts.lastActionVar? with | some v => ObjectExpr.stepObjects v | none => .costPaidObjects
          return some (.exists (.filter obj np.filter.pred))
    if let some putRest := slI.dropPrefixLow? "you put " then
      if let some whatStr := dropSuffixCI? putRest " into your graveyard this way" then
        if let some np := parseNounPhrase whatStr then
          return some (.exists (.filter (.stepObjects stepVar) np.filter.pred))
    if let some discRest := slI.dropPrefixLow? "you discard " then
      if let some whatStr := dropSuffixCI? discRest " this way" then
        if let some np := parseNounPhrase whatStr then
          return some (.exists (.filter (.stepObjects stepVar) np.filter.pred))
    if let some whatStr := slI.dropSuffixLow? " is dealt damage this way" then
      if let some np := parseNounPhrase whatStr then
        return some (.exists (.filter (.stepObjects stepVar) np.filter.pred))
    if let some (oStr, pStr) := slI.splitFirstLow? " was " then
      if !(lower oStr).contains "mana value" then
        match opts.parseObj? oStr, parseNounPhrase pStr with
        | some obj, some np => return some (.exists (.filter obj np.filter.pred))
        | _, _ => pure ()
    if let some (oStr, tail) := slI.splitFirstLow? "'s mana value was " then
      if let some nStr := dropSuffixCI? tail " or less" then
        match opts.parseObj? oStr, parseNatWord? nStr with
        | some obj, some n => return some (.cmp .le (.objectStat .manaValue obj) (.const (Int.ofNat n)))
        | _, _ => pure ()
      if let some nStr := dropSuffixCI? tail " or greater" then
        match opts.parseObj? oStr, parseNatWord? nStr with
        | some obj, some n => return some (.cmp .ge (.objectStat .manaValue obj) (.const (Int.ofNat n)))
        | _, _ => pure ()
    if let some ctrlObjStr := slI.dropPrefixLow? "you controlled " then
      if let some obj := opts.parseObj? ctrlObjStr then
        return some (.exists (.filter obj (.controlledBy .you)))
    if let some ctrlRest := slI.dropPrefixLow? "you control " then
      if let some (predStr, thanStr) := splitFirstUnquotedCI? ctrlRest " with greater mana value than " then
        match parseNounPhrase predStr, opts.parseObj? thanStr with
        | some np, some thanObj =>
          return some (.exists (.inZones .battlefield (.all #[np.filter.pred, .controlledBy .you, .stat .manaValue .gt (.objectStat .manaValue thanObj)])))
        | _, _ => pure ()
    if let some (a, b) := slI.splitFirstLow? " and " then
      if !(lower a).contains "between " then
        match parseConditionWith opts a, parseConditionWith opts b with
        | some c1, some c2 => return some (.all #[c1, c2])
        | _, _ => pure ()
    if let some (a, b) := slI.splitFirstLow? " or " then
      if l != "you've scried or surveilled this turn" && l != "you have scried or surveilled this turn" then
        match parseConditionWith opts a, parseConditionWith opts b with
        | some c1, some c2 => return some (.any #[c1, c2])
        | _, _ => pure ()
    if let some rest0 := slI.dropPrefixLow? "there is " then
      let rest := (dropPrefixCI? rest0 "an another ").map ("another " ++ ·) |>.getD rest0
      if let some obj := opts.parseObj? rest then
        return some (.exists obj)
    if let some rest := slI.dropPrefixLow? "every " then
      if let some (oStr, pStr) := splitFirstUnquotedCI? rest " is " then
        match opts.parseObj? oStr, parseNounPhrase pStr with
        | some obj, some np => return some (.forAll obj np.filter.pred)
        | _, _ => pure ()
    if let some oStr := slI.dropSuffixLow? "'s controller is you" then
      if let some obj := opts.parseObj? oStr then
        return some (.playerPred (.controllerOf obj) (.matchesExpr .you))

    let parseCondVal (vRaw : String) : Option ValueExpr :=
      let vl := lower (cleanClause vRaw)
      if vl == "x" then some .chosenX
      else if let some sm := opts.resolveStepMetric? vRaw then some sm
      else if vl == "its mana value" || vl == "that card's mana value" then
        let o := match opts.lastActionVar? with | some v => .stepObjects v | none => opts.lastSubject?.getD .triggerSubject
        some (.objectStat .manaValue o)
      else if vl == "that player's number of cards in hand" then
        some (.playerMetric .handSize actorP)
      else if let some ofRest := dropPrefixCI? vRaw "the number of " then
        if let some handStr := dropPrefixCI? ofRest "cards in " then
          let byPoss? : Option ValueExpr :=
            match dropSuffixCI? handStr " hand" with
            | some wRaw => (opts.parsePossessivePlayer? wRaw).map fun p => ValueExpr.playerMetric .handSize p
            | none => none
          byPoss?.orElse fun _ =>
            (parseValueExpr vRaw).orElse (fun _ => (opts.parseObj? ofRest).map fun o => .aggregate .count .one o)
        else
          (opts.parseObj? ofRest).map (fun o => .aggregate .count .one o)
            |>.orElse (fun _ => parseValueExpr vRaw)
      else
        if vl == "a" || vl == "an" then some (.const 1)
        else if vl == "that many" || vl == "that much" then some .eventAmount
        else match parseNatWord? vRaw with
          | some n => some (.const (Int.ofNat n))
          | none => parseValueExpr vRaw

    if let some (lhsStr, rhsStr) := slI.splitFirstLow? " is less than or equal to " then
      match parseCondVal lhsStr, parseCondVal rhsStr with
      | some v1, some v2 => return some (.cmp .le v1 v2)
      | _, _ => pure ()
    if let some (lhsStr, rhsStr) := slI.splitFirstLow? " is less than " then
      match parseCondVal lhsStr, parseCondVal rhsStr with
      | some v1, some v2 => return some (.cmp .lt v1 v2)
      | _, _ => pure ()
    if let some (lhsStr, rhsStr) := slI.splitFirstLow? " is greater than or equal to " then
      match parseCondVal lhsStr, parseCondVal rhsStr with
      | some v1, some v2 => return some (.cmp .ge v1 v2)
      | _, _ => pure ()
    if let some (lhsStr, rhsStr) := slI.splitFirstLow? " is greater than " then
      match parseCondVal lhsStr, parseCondVal rhsStr with
      | some v1, some v2 => return some (.cmp .gt v1 v2)
      | _, _ => pure ()
    if let some (lhsStr, rhsStr) := slI.splitFirstLow? " is " then
      if let some nStr := dropSuffixCI? rhsStr " or greater" then
        match parseCondVal lhsStr, parseCondVal nStr with
        | some v1, some v2 => return some (.cmp .ge v1 v2)
        | _, _ => pure ()
      if let some nStr := dropSuffixCI? rhsStr " or less" then
        match parseCondVal lhsStr, parseCondVal nStr with
        | some v1, some v2 => return some (.cmp .le v1 v2)
        | _, _ => pure ()
      if let some n := parseNatWord? rhsStr then
        if let some v1 := parseCondVal lhsStr then
          return some (.cmp .eq v1 (.const (Int.ofNat n)))
      match opts.parsePlayer? lhsStr, opts.parsePlayer? rhsStr with
      | some p1, some p2 => return some (.playerPred p1 (.matchesExpr p2))
      | _, _ => pure ()
      match opts.parseObj? lhsStr, parseNounPhrase rhsStr with
      | some obj, some np => return some (.exists (.filter obj np.filter.pred))
      | _, _ => pure ()
    if let some predStr := (slI.dropPrefixLow? "it's ").orElse (fun _ => slI.dropPrefixLow? "that creature's ") then
      if let some np := parseNounPhrase predStr then
        let subj := opts.lastSubject?.getD (opts.lastActionVar?.map .stepObjects |>.getD .triggerSubject)
        return some (.exists (.filter subj np.filter.pred))
    if (slI.dropPrefixLow? "excess damage was dealt").isSome then
      return some (.cmp .ge (.stepMetric .excessDamage stepVar) (.const 1))

  -- General condition grammar (shared fallback across all modes).
  let mut s := s0
  if let some rest := dropPrefixCI? s "unless " then
    return (parseConditionWith { mode := .general } rest).map Condition.not
  if let some rest := dropPrefixCI? s "if " then s := rest
  else if let some rest := dropPrefixCI? s "as long as " then s := rest

  let sl := LowerSlice.of s
  if let some rest := sl.dropPrefixLow? "not (" then
    if rest.endsWith ")" then
      let inner := (rest.take (rest.length - 1)).trimAscii.copy
      return (parseConditionWith { mode := .general } inner).map Condition.not

  let low := sl.low
  if low == "you've scried or surveilled this turn" ||
      low == "you have scried or surveilled this turn" then
    return some condScriedOrSurveilled

  -- Top-level `" and "` / `" or "` splitting at paren depth 0.
  if let some (lhs, rhs) := sl.splitTopLevelParenLow? " and " then
    match parseConditionWith { mode := .general } lhs, parseConditionWith { mode := .general } rhs with
    | some c1, some c2 =>
      let flat :=
        match c1, c2 with
        | .all a, .all b => a ++ b
        | .all a, b => a.push b
        | a, .all b => #[a] ++ b
        | a, b => #[a, b]
      return some (.all flat)
    | _, _ => pure ()
  if let some (lhs, rhs) := sl.splitTopLevelParenLow? " or " then
    match parseConditionWith { mode := .general } lhs, parseConditionWith { mode := .general } rhs with
    | some c1, some c2 =>
      let flat :=
        match c1, c2 with
        | .any a, .any b => a ++ b
        | .any a, b => a.push b
        | a, .any b => #[a] ++ b
        | a, b => #[a, b]
      return some (.any flat)
    | _, _ => pure ()

  -- `O(1)` exact-string condition table (covers ~90 general idioms).
  if let some c := generalExactCondMap.get? low then
    return some c

  if let some (subjStr, hasRest) := sl.splitFirstLow? " has " false then
    if parseSimpleObjectExpr? subjStr == some .this then
      if let some (cntStr, ctrTail) := splitFirstCI? hasRest " or more " then
        if let some ctrStr := (dropSuffixCI? ctrTail " counters on it").orElse
            (fun _ => dropSuffixCI? ctrTail " counters") then
          let ctrWords := (splitWords ctrStr).toList.map lower
          match parseValueExpr cntStr, CounterKind.ofPrefix ctrWords with
          | some v, some (k, consumed) =>
            if consumed == ctrWords.length then
              return some (.cmp .ge (.counterCount (some k) .this) v)
          | _, _ => pure ()
  if let some rest := sl.dropPrefixLow? "all " then
    for (sfx, ch) in [
        (" share a card type", SharedCharacteristic.cardType),
        (" share a color", SharedCharacteristic.color),
        (" share a creature type", SharedCharacteristic.creatureType),
        (" share a subtype", SharedCharacteristic.subtype),
        (" share a name", SharedCharacteristic.name)
      ] do
      if let some objStr := dropSuffixCI? rest sfx then
        if let some objs := parseObjectExpr? objStr then
          return some (.allShare objs ch)
  if let some (objStr, powRest) := sl.splitFirstLow? " have total power " false then
    if let some objs := parseObjectExpr? objStr then
      if let some (op, v) := parseCmpBound? powRest then
        return some (.cmp op (.aggregate .sum (.stat .power) objs) v)
  if let some rest := sl.dropPrefixLow? "you have fewer than " then
    if let some nStr := (dropSuffixCI? rest " cards in hand").orElse (fun _ => dropSuffixCI? rest " cards in your hand") then
      if let some n := parseNatWord? nStr then
        return some (.cmp .lt (.playerMetric .handSize .you) (.const (Int.ofNat n)))

  -- Step / phase checks.
  for pfx in #["it's the ", "during the ", "during "] do
    if let some rest := sl.dropPrefixLow? pfx then
      match parseStepOrPhase? rest with
      | some (.step st) => return some (.duringStep st)
      | some (.phase ph) => return some (.duringPhase ph)
      | none => pure ()

  -- Cast context (`<color> mana was spent to cast this spell`, `cast from <zone>`).
  if let some pre := sl.dropSuffixLow? " mana was spent to cast this spell" then
    if let some c := parseColorWord? pre then
      return some (.castPred (.manaSpentMatches (.ofColor c) .this))
  if let some zStr0 := (sl.dropPrefixLow? "this spell was cast from ").orElse
      (fun _ => sl.dropPrefixLow? "it was cast from ") then
    let zStr :=
      (dropPrefixCI? zStr0 "a ").orElse (fun _ =>
      (dropPrefixCI? zStr0 "an ").orElse (fun _ =>
      (dropPrefixCI? zStr0 "your ").orElse (fun _ =>
      dropPrefixCI? zStr0 "the "))) |>.getD zStr0
    if let some z := parseZoneKind? zStr then
      return some (.castPred (.castFrom z .this))

  -- Turn history (`... this turn` / `... last turn`).
  if let some hp := parseTurnHistory? s then
    return some (.turnHistory hp)

  -- Player control / existence checks (`you control ...`, `there is ...`, `every ... is ...`).
  if let some rest := sl.dropPrefixLow? "you don't control " then
    if let some np := parseNounPhrase s!"{rest} you control" then
      return some (.not (.exists np.filter.toExpr))
  if let some rest := sl.dropPrefixLow? "you control no " then
    if let some np := parseNounPhrase s!"{rest} you control" then
      return some (.not (.exists np.filter.toExpr))
  if let some rest := sl.dropPrefixLow? "you control " then
    if let some atLeastRest := dropPrefixCI? rest "at least " then
      let aws := splitWords atLeastRest
      if aws.size >= 2 then
        if let some v := parseValueExpr aws[0]! then
          let npStr := String.intercalate " " (aws.extract 1 aws.size).toList
          if let some np := parseNounPhrase s!"{npStr} you control" then
            return some (.cmp .ge (.aggregate .count .one np.filter.toExpr) v)
    if let some (cntStr, tailPow) := splitFirstCI? rest " or more " then
      if let some npStr := dropSuffixCI? tailPow " with different powers" then
        match parseValueExpr cntStr, parseNounPhrase s!"{npStr} you control" with
        | some v, some np => return some (.cmp .ge (.aggregate .countDistinct (.stat .power) np.filter.toExpr) v)
        | _, _ => pure ()
    if let some (cntStr, npStr) := splitFirstCI? rest " or more differently named " then
      match parseValueExpr cntStr, parseNounPhrase s!"{npStr} you control" with
      | some v, some np => return some (.cmp .ge (.aggregate .countDistinct .name np.filter.toExpr) v)
      | _, _ => pure ()
    if let some (cntStr, npStr) := splitFirstCI? rest " or more " then
      match parseValueExpr cntStr, parseNounPhrase s!"{npStr} you control" with
      | some v, some np => return some (.cmp .ge (.aggregate .count .one np.filter.toExpr) v)
      | _, _ => pure ()
    if let some np := parseNounPhrase s!"{rest} you control" then
      return some (.exists np.filter.toExpr)
  if let some rest := sl.dropPrefixLow? "there are no " then
    if let some np := parseNounPhrase rest then
      return some (.not (.exists np.filter.toExpr))
  if let some rest := sl.dropPrefixLow? "there are " then
    if let some (cntStr, tail) := splitFirstCI? rest " or more " then
      if let some (ctrStr, objStr) := splitFirstCI? tail " counters on " then
        let ctrWords := (splitWords ctrStr).toList.map lower
        let ol := lower objStr
        let obj? := if ol == "it" || ol == "this" || ol.startsWith "this " then some ObjectExpr.this else parseObjectExpr? objStr
        match parseValueExpr cntStr, CounterKind.ofPrefix ctrWords, obj? with
        | some v, some (k, consumed), some obj =>
          if consumed == ctrWords.length then
            return some (.cmp .ge (.counterCount (some k) obj) v)
        | _, _, _ => pure ()
      if let some (ctrStr, objsStr) := splitFirstCI? tail " counters among " then
        let ctrWords := (splitWords ctrStr).toList.map lower
        match parseValueExpr cntStr, CounterKind.ofPrefix ctrWords, parseObjectExpr? objsStr with
        | some v, some (k, consumed), some objs =>
          if consumed == ctrWords.length then
            return some (.cmp .ge (.aggregate .sum (.counterCount (some k)) objs) v)
        | _, _, _ => pure ()
      match parseValueExpr cntStr, parseNounPhrase tail with
      | some v, some np =>
        if np.filter.zones == .yourGraveyard &&
            (np.filter.pred == .isKind .card || np.filter.pred == .anyObject) then
          return some (.cmp .ge (.playerMetric .graveyardSize .you) v)
        return some (.cmp .ge (.aggregate .count .one np.filter.toExpr) v)
      | _, _ => pure ()
    if let some np := parseNounPhrase rest then
      return some (.exists np.filter.toExpr)
  if let some rest := sl.dropPrefixLow? "there is " then
    let restNorm := (dropPrefixCI? rest "an another ").map ("another " ++ ·) |>.getD rest
    if let some oe := parseObjectExpr? restNorm then
      return some (.exists oe)
    if let some np := parseNounPhrase restNorm then
      return some (.exists np.filter.toExpr)
  if let some rest := sl.dropPrefixLow? "every " then
    if let some (objStr, predStr) := splitFirstCI? rest " is " then
      match parseObjectExpr? objStr, parseNounPhrase predStr with
      | some objs, some np => return some (.forAll objs np.filter.pred)
      | _, _ => pure ()
  if let some (objStr, ctrRest) := sl.splitFirstLow? " has " false then
    if let some core := (dropSuffixCI? ctrRest " on it").orElse (fun _ => some ctrRest) then
      let ol := lower objStr
      let isSelfOrIt := ol == "this" || ol == "it" || ol.startsWith "this "
      if let some noRest := dropPrefixCI? core "no " then
        let cWords := (splitWords ((dropSuffixCI? noRest " counters").orElse (fun _ => dropSuffixCI? noRest " counter") |>.getD noRest)).toList.map lower
        let kind? := (CounterKind.ofPrefix cWords).map Prod.fst
        let obj? := if isSelfOrIt then some ObjectExpr.this else parseObjectExpr? objStr
        if let some obj := obj? then
          if obj == .this && kind?.isSome then
            return some (.all #[.exists .this, .cmp .eq (.counterCount kind? .this) (.const 0)])
          return some (.cmp .eq (.counterCount kind? obj) (.const 0))
      if let some (nStr, kRest) := splitFirstCI? core " or more " then
        if let some n := parseNatWord? nStr then
          let cWords := (splitWords ((dropSuffixCI? kRest " counters").orElse (fun _ => dropSuffixCI? kRest " counter") |>.getD kRest)).toList.map lower
          let kind? := (CounterKind.ofPrefix cWords).map Prod.fst
          let obj? := if isSelfOrIt then some ObjectExpr.this else parseObjectExpr? objStr
          if let some obj := obj? then
            return some (.cmp .ge (.counterCount kind? obj) (.const (Int.ofNat n)))

  -- Player shortcuts (`you have N or less life`, `you have N or more opponents`, etc.).
  if let some rest := sl.dropPrefixLow? "you have " then
    let rSl := LowerSlice.of rest
    if rSl.low == "no cards in hand" || rSl.low == "no cards in your hand" then
      return some (.cmp .eq (.playerMetric .handSize .you) (.const 0))
    if let some boundStr := rSl.dropSuffixLow? " opponents" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .opponentsCount .you) v)
    if let some boundStr := rSl.dropSuffixLow? " life" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .life .you) v)
    if let some boundStr := rSl.dropSuffixLow? " cards in your graveyard" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .graveyardSize .you) v)
    if let some boundStr := rSl.dropSuffixLow? " cards in your hand" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .handSize .you) v)
    if let some boundStr := rSl.dropSuffixLow? " cards in hand" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .handSize .you) v)

  -- General numeric comparison (`<lhs> is <cmpBound>`).
  if let some (lhs, rhs) := sl.splitFirstLow? " is " false then
    match parseValueExpr lhs, parseCmpBound? rhs with
    | some vl, some (op, vr) => return some (.cmp op vl vr)
    | _, _ => pure ()

  return none

/-- Stage-4 compositional Oracle duration parser (`DurationExpr`, CR 611.2a–b). -/
partial def parseDuration (raw : String) : Option DurationExpr := Id.run do
  let sl := LowerSlice.ofClean raw
  let low := sl.low
  if low == "until end of turn" then return some .untilEndOfTurn
  if low == "until end of combat" then return some .untilEndOfCombat
  if low == "for the rest of the game" then return some .indefinite
  if low == "until your next turn" then return some (.untilNextTurnOf .you)
  if low == "until the end of your next turn" || low == "until end of your next turn" then
    return some (.untilEndOfNextTurnOf .you)

  if let some rest := (sl.dropPrefixLow? "until the end of ").orElse (fun _ => sl.dropPrefixLow? "until end of ") then
    if let some whoStr := dropSuffixCI? rest "'s next turn" then
      return (parsePlayerExpr? whoStr).map DurationExpr.untilEndOfNextTurnOf
    if let some sp := parseStepOrPhase? rest then
      return some (.untilEndOfStepOrPhase sp)

  if let some rest := sl.dropPrefixLow? "until " then
    if let some whoStr := dropSuffixCI? rest "'s next turn" then
      return (parsePlayerExpr? whoStr).map DurationExpr.untilNextTurnOf
    if let some objStr := dropSuffixCI? rest " leaves the battlefield" then
      return (parseObjectExpr? objStr).map DurationExpr.untilLeavesBattlefield
    if let some sp := parseStepOrPhase? rest then
      return some (.untilStepOrPhase sp)

  let asLong? := (sl.dropPrefixLow? "for as long as ").orElse fun _ =>
    (sl.dropPrefixLow? "as long as ").orElse fun _ => sl.dropPrefixLow? "while "
  if let some rest := asLong? then
    let rSl := LowerSlice.of rest
    if let some objStr := rSl.dropSuffixLow? " remains on the battlefield" then
      return (parseObjectExpr? objStr).map (DurationExpr.whileInZone · .battlefield)
    if let some objStr := rSl.dropSuffixLow? " remains tapped" then
      return (parseObjectExpr? objStr).map DurationExpr.whileTapped
    if let some objStr := rSl.dropSuffixLow? " remains exiled" then
      return (parseObjectExpr? objStr).map (DurationExpr.whileInZone · .exile)
    if let some (objStr, zStr) := rSl.splitLastLow? " remains in " false then
      match parseObjectExpr? objStr, parseZoneKind? zStr with
      | some obj, some z => return some (.whileInZone obj z)
      | _, _ => pure ()
    if let some (whoStr, objStr) := (rSl.splitFirstLow? " control " false).orElse
        (fun _ => rSl.splitFirstLow? " controls " false) then
      match parsePlayerExpr? whoStr, parseObjectExpr? objStr with
      | some who, some obj => return some (.whileControlledBy obj who)
      | _, _ => pure ()
    if let some (objStr, cntStr) := rSl.splitFirstLow? " has " false then
      let cntCore := (dropSuffixCI? cntStr " on it").getD cntStr
      match parseObjectExpr? objStr, CounterKind.matchPhrase ((splitWords cntCore).toList.map lower) with
      | some obj, some (_, k, _) => return some (.whileHasCounter obj k)
      | _, _ => pure ()

  return none

end

/-! ### Convenience Wrappers & Value/Counter/Stat Primitives -/

/-- General Stage-4 Oracle condition parser (`Condition`). -/
def parseCondition (raw : String) : Option Condition :=
  parseConditionWith { mode := .general } raw

/-- Static-ability condition parser (`Condition`), preserving canonical `StaticAbility.cond*` shapes. -/
def parseStaticCondition? (raw : String) (cardName : String := "") : Option Condition :=
  parseConditionWith { mode := .static, cardName } raw

/-- Parse a count phrase (`"a"`/`"an"`/`"one"`/`"two"`/`"3"`/`"X"`/`ValueExpr`). -/
def parseCountVal? (raw : String) : Option ValueExpr :=
  let s := cleanClause raw
  let l := lower s
  if l == "a" || l == "an" then some (.const 1)
  else if l == "x" then some .chosenX
  else if l == "that many" || l == "that much" then some .eventAmount
  else
    match parseNatWord? s with
    | some n => some (.const (Int.ofNat n))
    | none => parseValueExpr s

/-- Parse a signed stat delta (`+P`, `−P`, `+X`, `−X`) into `ValueExpr`. -/
def parseSignedVal? (raw : String) : Option ValueExpr :=
  let s := raw.trimAscii.copy
  if s.isEmpty then none
  else if s == "+X" || s == "+x" || s == "X" || s == "x" then some .chosenX
  else if s == "-X" || s == "-x" || s == "−X" || s == "−x" then
    some (.binary .sub (.const 0) .chosenX)
  else if s.startsWith "+" then
    let rest := (s.drop 1).trimAscii.copy
    match parseNatWord? rest with
    | some n => some (.const (Int.ofNat n))
    | none => parseValueExpr rest
  else if s.startsWith "-" || s.startsWith "−" then
    let rest := (s.drop 1).trimAscii.copy
    match parseNatWord? rest with
    | some n => some (.const (-(Int.ofNat n)))
    | none => (parseValueExpr rest).map fun v => .binary .sub (.const 0) v
  else
    match parseNatWord? s with
    | some n => some (.const (Int.ofNat n))
    | none => parseValueExpr s

/-- Parse `"+2/+1"`, `"−1/−1"`, `"+X/+0"`, `"+0/+8"` into `(powerVal, toughnessVal)`. -/
def parsePTDeltaExpr? (raw : String) : Option (ValueExpr × ValueExpr) :=
  let s := (cleanClause raw).replace "−" "-"
  match s.splitOn "/" with
  | [p, t] =>
    if (p.startsWith "+" || p.startsWith "-") && (t.startsWith "+" || t.startsWith "-") then
      match parseSignedVal? p, parseSignedVal? t with
      | some pv, some tv => some (pv, tv)
      | _, _ => none
    else none
  | _ => none

/-- Parse fixed `"+2/+1"` or `"−1/−1"` into `Int × Int`. -/
def parsePTDeltaInt? (raw : String) : Option (Int × Int) :=
  match parsePTDeltaExpr? raw with
  | some (.const p, .const t) => some (p, t)
  | _ => none

/-- Parse a counter phrase (`"a +1/+1 counter"`, `"two shield counters"`, `"X loyalty counters"`,
`"a number of +1/+1 counters equal to ..."`). -/
def parseCounterSpec? (raw : String) : Option (CounterKind × ValueExpr) := Id.run do
  let s := cleanClause raw
  let ws := (splitWordsRaw s).toList.map lower
  if let some (n, kind, consumed) := CounterKind.matchPhrase ws then
    if consumed == ws.length then
      return some (kind, .const (Int.ofNat n))
  let core? :=
    (dropSuffixCI? s " counters").orElse (fun _ => dropSuffixCI? s " counter")
  let some core := core? | return none
  let cws := splitWordsRaw core
  if cws.size < 2 then return none
  if cws.size >= 3 then
    if let some (kind, kLen) := CounterKind.ofPrefix [lower cws[cws.size - 2]!, lower cws[cws.size - 1]!] then
      if kLen == 2 then
        let cntStr := String.intercalate " " (cws.extract 0 (cws.size - 2)).toList
        if let some v := parseCountVal? cntStr then
          return some (kind, v)
  if let some (kind, kLen) := CounterKind.ofPrefix [lower cws[cws.size - 1]!] then
    if kLen == 1 then
      let cntStr := String.intercalate " " (cws.extract 0 (cws.size - 1)).toList
      if let some v := parseCountVal? cntStr then
        return some (kind, v)
  return none

end Mtg.Engine.Parser
