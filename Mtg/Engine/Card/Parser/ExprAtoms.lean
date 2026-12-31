import Std.Data.HashMap
import Mtg.Engine.Card.Expr
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer

/-!
# Stage-4 Expression Lexical Atoms & Noun-Phrase Scanner (`ExprAtoms`)

Lexical word/enum parsers (`parseColorWord?` .. `parseOrSubtypes?`), noun-phrase
suffix/modifier lookup tables, predicate ranking, quantifier parsing, and token
scanning for `Mtg.Engine.Parser.ExprNounValue`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

inductive NounQuantifier where
  | singular
  | plural
  | each
  | exact (n : Nat)
  | upTo (n : Nat)
  | between (lo hi : Nat)
  | anyNumber
deriving DecidableEq, Inhabited, BEq

/-- Result of parsing an Oracle noun phrase into its quantifier, optional
`"target"` marker, and compositional `ObjectFilter`. -/
structure ParsedNounPhrase where
  quantifier : NounQuantifier := .singular
  isTarget : Bool := false
  filter : ObjectFilter
deriving Inhabited, BEq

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

/-- Subtype lookup inside object-predicate noun phrases, excluding the MB2 playtest
planeswalker subtype `You` so sentence-initial or lowercase pronoun `"You"` / `"you"`
is never misparsed as a permanent subtype in rules text. -/
private def nounSubtype? (raw : String) : Option CardSubtype :=
  match CardSubtype.ofOracle? raw with
  | some sub =>
    if sub == CardSubtype.pwYou then none
    else some sub
  | none => none

/-- Parse a negated subtype (`non-Human`, `non-Aura`, `non-Elf`, etc.). -/
def parseNonSubtype? (raw : String) : Option CardSubtype :=
  let s := stripTrailingComma raw
  let low := lower s
  if low.startsWith "non-" then nounSubtype? (s.drop 4).copy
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

/-- Base non-recursive parser for a `PlayerRelation` / simple `PlayerExpr`. -/
private def parseBasePlayerExpr? (s : String) : Option PlayerExpr :=
  match s with
  | "you" | "your" => some .you
  | "the active player" | "active player" => some .activePlayer
  | "the attacking player" | "attacking player" => some .attackingPlayer
  | "the defending player" | "defending player" => some .defendingPlayer
  | "the monarch" | "monarch" => some .monarch
  | "the player to your right" => some (.playerToRight .you)
  | "the player to your left" => some (.playerToLeft .you)
  | "the player to their left" => some (.playerToLeft (.triggerPlayer .actor))
  | "the chosen player" => some (.matching .anyPlayer .isChosenPlayer)
  | "the player with the most life" | "the player with the most life or tied for most life" =>
    some (.matching .anyPlayer .mostLife)
  | "the other chosen player" => some .otherChosenPlayer
  | "enchanted player" => some .enchantedPlayer
  | "an opponent of your choice" | "a player of your choice" =>
    if s.contains "opponent" then some (.chosenBy .you (.exact 1) .opponent)
    else some (.chosenBy .you (.exact 1) .any)
  | "target player" => some (.target 0)
  | "target opponent" => some (.target 0)
  | "that player" | "that opponent" | "they" | "their" => some (.triggerPlayer .actor)
  | "its controller" => some (.triggerPlayer .controllerOfSubject)
  | "each of its controller's opponents" | "each opponent of its controller"
  | "each player who is an opponent of that object's controller" =>
    some (.matching .anyPlayer (.isOpponentOf (.controllerOf .triggerSubject)))
  | "its owner" => some (.triggerPlayer .ownerOfSubject)
  | "each opponent" | "opponents" | "your opponents" => some (.matching .opponent .any)
  | "each player" | "players" => some (.matching .anyPlayer .any)
  | "each teammate" | "teammates" => some (.matching .teammate .any)
  | "your team" => some (.matching .yourTeam .any)
  | "that player or that permanent's controller"
  | "that player or that planeswalker's controller" => some (.targetOrController 0)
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
      else if pre == "enchanted or equipped permanent" || pre == "enchanted permanent" ||
          pre == "enchanted creature" || pre == "equipped creature" then
        some (.controllerOf .attachedHost)
      else none
    else if let some pre := dropSuffixCI? s "'s owner" then
      if pre == "target" || pre == "target creature" || pre == "target permanent" then
        some (.ownerOf (.target 0))
      else if pre == "this permanent" || pre == "this creature" || pre == "it" then
        some (.ownerOf .this)
      else if pre == "that object" || pre == "that creature" || pre == "that permanent" || pre == "that card" then
        some (.ownerOf .triggerSubject)
      else if pre == "the exiled card" || pre == "exiled card" then
        some (.ownerOf (.linkedExile .this))
      else none
    else none

/-- Parse a `PlayerRelation` / simple `PlayerExpr` from a short Oracle phrase. -/
def parsePlayerExpr? (raw : String) : Option PlayerExpr :=
  let s := lower (cleanClause raw)
  if let some whoStr := dropPrefixCI? s "the player to the left of " then
    (parseBasePlayerExpr? (lower (cleanClause whoStr))).map PlayerExpr.playerToLeft
  else if let some whoStr := dropPrefixCI? s "the player to the right of " then
    (parseBasePlayerExpr? (lower (cleanClause whoStr))).map PlayerExpr.playerToRight
  else
    parseBasePlayerExpr? s

/-- Parse a `PlayerFilter` from a short Oracle phrase. -/
def parsePlayerFilter? (raw : String) : Option PlayerFilter :=
  let low := lower (cleanClause raw)
  match low with
  | "you" | "your" => some .you
  | "enchanted player" => some (.ofExpr .enchantedPlayer)
  | "an opponent" | "opponent" | "opponents" | "each opponent" | "any opponent"
  | "one of your opponents" | "your opponents" => some .opponent
  | "a teammate" | "teammate" | "teammates" | "each teammate" => some .teammate
  | "other player" | "other players" | "each other player" =>
    some { relation := .anyPlayer, pred := .not (.matchesExpr .you) }
  | "a player" | "player" | "players" | "each player" | "any player" => some .any
  | "the monarch" | "monarch" => some { relation := .anyPlayer, pred := .isMonarch }
  | "the chosen player" => some { relation := .anyPlayer, pred := .isChosenPlayer }
  | "a player who has more life than you" => some { relation := .anyPlayer, pred := .metric .life .gt (.playerMetric .life .you) }
  | "the player with the most life or tied for most life"
  | "a player with the most life or tied for most life"
  | "the player with the most life"
  | "a player with the most life" =>
    some { relation := .anyPlayer, pred := .mostLife }
  | "an opponent with the most life among your opponents"
  | "an opponent who has the most life or is tied for most life among your opponents" =>
    some { relation := .opponent, pred := .mostLifeAmongOpponents }
  | _ =>
    match splitFirstCI? low " whose " with
    | some (head, predStr) =>
      let rel? : Option PlayerRelation :=
        match head.trimAscii.copy with
        | "a player" | "the player" | "player" | "players" | "any player" | "each player" => some .anyPlayer
        | "an opponent" | "opponent" | "opponents" | "your opponents" | "any opponent" | "each opponent" => some .opponent
        | "a teammate" | "teammate" | "teammates" | "each teammate" => some .teammate
        | _ => none
      match rel? with
      | some rel =>
        if predStr == "life total is less than half their starting life total" then
          some { relation := rel, pred := .lifeLeHalfStarting true }
        else if predStr == "life total is less than or equal to half their starting life total" then
          some { relation := rel, pred := .lifeLeHalfStarting false }
        else none
      | none => none
    | none =>
    match splitFirstCI? low " who " with
    | some (head, predStr) =>
      let rel? : Option PlayerRelation :=
        match head.trimAscii.copy with
        | "a player" | "the player" | "player" | "players" | "any player" | "each player" => some .anyPlayer
        | "an opponent" | "opponent" | "opponents" | "your opponents" | "any opponent" | "each opponent" => some .opponent
        | "a teammate" | "teammate" | "teammates" | "each teammate" => some .teammate
        | _ => none
      match rel? with
      | some rel =>
        if predStr == "is the monarch" then
          some { relation := rel, pred := .isMonarch }
        else if predStr == "has life total less than half their starting life total" then
          some { relation := rel, pred := .lifeLeHalfStarting true }
        else if predStr == "has life total less than or equal to half their starting life total" then
          some { relation := rel, pred := .lifeLeHalfStarting false }
        else if let some drawnTail := dropPrefixCI? predStr "drew " then
          if let some nStr := dropSuffixCI? drawnTail " or more cards this turn" then
            (parseNatWord? nStr).map fun n => { relation := rel, pred := .metric .cardsDrawnThisTurn .ge (.const (Int.ofNat n)) }
          else none
        else if let some drawnTail := dropPrefixCI? predStr "has number of cards drawn this turn " then
          if let some nStr := dropSuffixCI? drawnTail " or greater" then
            (parseNatWord? nStr).map fun n => { relation := rel, pred := .metric .cardsDrawnThisTurn .ge (.const (Int.ofNat n)) }
          else none
        else if let some landTail := dropPrefixCI? predStr "had " then
          if let some nStr := (dropSuffixCI? landTail " or more lands enter the battlefield under their control this turn").orElse
              (fun _ => dropSuffixCI? landTail " or more lands enter under their control this turn") then
            (parseNatWord? nStr).map fun n => { relation := rel, pred := .metric .landsEnteredThisTurn .ge (.const (Int.ofNat n)) }
          else none
        else if let some landTail := dropPrefixCI? predStr "has number of lands that entered the battlefield under their control this turn " then
          if let some nStr := dropSuffixCI? landTail " or greater" then
            (parseNatWord? nStr).map fun n => { relation := rel, pred := .metric .landsEnteredThisTurn .ge (.const (Int.ofNat n)) }
          else none
        else if predStr == "has a full party" || predStr == "have a full party" then
          some { relation := rel, pred := .hasFullParty }
        else if predStr == "doesn't have a full party" || predStr == "don't have a full party" then
          some { relation := rel, pred := .not .hasFullParty }
        else if predStr == "lost life this turn" || predStr == "has life lost this turn 1 or greater" then
          some { relation := rel, pred := .metric .lifeLostThisTurn .ge (.const 1) }
        else if let some lifeTail := dropPrefixCI? predStr "lost " then
          if let some nStr := dropSuffixCI? lifeTail " or more life this turn" then
            (parseNatWord? nStr).map fun n => { relation := rel, pred := .metric .lifeLostThisTurn .ge (.const (Int.ofNat n)) }
          else none
        else if let some lifeTail := dropPrefixCI? predStr "has life lost this turn " then
          if let some nStr := dropSuffixCI? lifeTail " or greater" then
            (parseNatWord? nStr).map fun n => { relation := rel, pred := .metric .lifeLostThisTurn .ge (.const (Int.ofNat n)) }
          else none
        else if let some anc := dropPrefixCI? predStr "last chose " then
          some { relation := rel, pred := .lastChoseAnchor (cleanClause anc) }
        else if predStr == "gained life this turn" || predStr == "has life gained this turn 1 or greater" then
          some { relation := rel, pred := .metric .lifeGainedThisTurn .ge (.const 1) }
        else if predStr == "descended this turn" || predStr == "has descended this turn" ||
            predStr == "have descended this turn" ||
            predStr == "has number of times descended this turn 1 or greater" then
          some { relation := rel, pred := .metric .timesDescendedThisTurn .ge (.const 1) }
        else if predStr == "didn't descend this turn" || predStr == "hasn't descended this turn" ||
            predStr == "haven't descended this turn" then
          some { relation := rel, pred := .not (.metric .timesDescendedThisTurn .ge (.const 1)) }
        else if predStr == "has more life than you" || predStr == "has life total greater than your life total" then
          some { relation := rel, pred := .metric .life .gt (.playerMetric .life .you) }
        else if predStr == "has more cards in hand than you" || predStr == "have more cards in hand than you" ||
            predStr == "has cards in hand greater than the number of cards in your hand" then
          some { relation := rel, pred := .metric .handSize .gt (.playerMetric .handSize .you) }
        else if predStr == "has one or fewer cards in hand" || predStr == "have one or fewer cards in hand" ||
            predStr == "has number of cards in hand 1 or less" then
          some { relation := rel, pred := .metric .handSize .le (.const 1) }
        else if predStr == "has the most life or is tied for most life" ||
            predStr == "has the most life" then
          some { relation := rel, pred := .mostLife }
        else if predStr == "has the most life or is tied for most life among your opponents" ||
            predStr == "has the most life among your opponents" then
          some { relation := rel, pred := .mostLifeAmongOpponents }
        else if predStr == "doesn't have max speed" || predStr == "don't have max speed" then
          some { relation := rel, pred := .not (.metric .speed .ge (.const 4)) }
        else if predStr == "has max speed" || predStr == "have max speed" then
          some { relation := rel, pred := .metric .speed .ge (.const 4) }
        else if predStr == "is afraid of you" || predStr == "are afraid of you" then
          some { relation := rel, pred := .isAfraidOfYou }
        else if predStr == "is the starting player" then
          some { relation := rel, pred := .isStartingPlayer }
        else if predStr == "is way behind" then
          some { relation := rel, pred := .isWayBehind }
        else if predStr == "has the initiative" || predStr == "have the initiative" then
          some { relation := rel, pred := .hasDesignation .initiative }
        else if predStr == "attacked you or a planeswalker you control this turn" ||
            predStr == "attacked you or planeswalkers you control this turn" then
          some { relation := rel, pred := .attackedYouOrPlaneswalkerThisTurn }
        else if predStr == "voted for a choice you voted for" then
          some { relation := rel, pred := .votedForYourChoice }
        else if predStr == "voted for a choice you didn't vote for" then
          some { relation := rel, pred := .votedAgainstYourChoice }
        else if predStr == "controls more creatures than they do and is their opponent" ||
            predStr == "controls more creatures than that player and is an opponent of that player" then
          some { relation := rel, pred := .all #[.controlsMoreThan (.triggerPlayer .actor) (.hasType .creature), .isOpponentOf (.triggerPlayer .actor)] }
        else if let some moreRest := (dropPrefixCI? predStr "controls more ").orElse (fun _ => dropPrefixCI? predStr "control more ") then
          if let some objStr := dropSuffixCI? moreRest " than you" then
            let ol := lower (cleanClause objStr)
            let pred? : Option ObjectPred :=
              if ol == "permanents" || ol == "permanent" then some .anyObject
              else match CardType.ofOracle? ol with
                | some ty => some (.hasType ty)
                | none => (CardSubtype.ofOracle? ol).map fun sub => .hasSubtype (.literal sub)
            pred?.map fun p => { relation := rel, pred := .controlsMoreThan .you p }
          else none
        else if let some mostRest := (dropPrefixCI? predStr "controls the most ").orElse (fun _ => dropPrefixCI? predStr "control the most ") then
          let ml := lower (cleanClause mostRest)
          if ml == "permanents" || ml == "permanent" then
            some { relation := rel, pred := .controlsMost .anyObject }
          else
            match CardType.ofOracle? ml with
            | some ty => some { relation := rel, pred := .controlsMost (.hasType ty) }
            | none => (CardSubtype.ofOracle? ml).map fun sub => { relation := rel, pred := .controlsMost (.hasSubtype (.literal sub)) }
        else if let some oppOfStr := dropPrefixCI? predStr "is an opponent of " then
          (parsePlayerExpr? oppOfStr).map fun pe => { relation := rel, pred := .isOpponentOf pe }
        else if let some ctrlRest := (dropPrefixCI? predStr "doesn't control ").orElse
            (fun _ => dropPrefixCI? predStr "don't control ") then
          let cl := lower (cleanClause ctrlRest)
          if cl == "a legendary creature or planeswalker" || cl == "a legendary creature or a planeswalker" ||
              cl == "a legendary creature or planeswalker permanent" then
            some { relation := rel, pred := .not (.controls { zones := .battlefield, pred := .any #[.all #[.hasSupertype .legendary, .hasType .creature], .hasType .planeswalker] } (.const 1)) }
          else none
        else if let some rest := (dropPrefixCI? predStr "doesn't have ").orElse (fun _ => dropPrefixCI? predStr "don't have ") then
          let ws := (splitWords rest).toList.map lower
          match CounterKind.matchPhrase ws with
          | some (_, k, consumed) =>
            if consumed == ws.length then
              some { relation := rel, pred := .metric (.counterCount k) .eq (.const 0) }
            else none
          | none => none
        else if let some pTail := dropPrefixCI? predStr "has poison counters " then
          if let some nStr := dropSuffixCI? pTail " or greater" then
            (parseNatWord? nStr).map fun n => { relation := rel, pred := .metric .poisonCounters .ge (.const (Int.ofNat n)) }
          else if let some nStr := dropSuffixCI? pTail " or less" then
            (parseNatWord? nStr).map fun n => { relation := rel, pred := .metric .poisonCounters .le (.const (Int.ofNat n)) }
          else none
        else if let some rest := (dropPrefixCI? predStr "has ").orElse (fun _ => dropPrefixCI? predStr "have ") then
          if let some nStr := dropSuffixCI? rest " or more poison counters" then
            (parseNatWord? nStr).map fun n => { relation := rel, pred := .metric .poisonCounters .ge (.const (Int.ofNat n)) }
          else
          let ws := (splitWords rest).toList.map lower
          match CounterKind.matchPhrase ws with
          | some (n, k, consumed) =>
            if consumed == ws.length then
              some { relation := rel, pred := .metric (.counterCount k) .ge (.const (Int.ofNat n)) }
            else none
          | none => none
        else none
      | none => none
    | none => none

/-- Parse a simple object reference phrase into an `ObjectExpr`. -/
def parseSimpleObjectExpr? (raw : String) : Option ObjectExpr :=
  let s := lower (cleanClause raw)
  match s with
  | "this" | "this permanent" | "this creature" | "this artifact" | "this enchantment"
  | "this land" | "this planeswalker" | "this spell" | "this card" | "this token"
  | "this saga" | "this case" | "this class" | "this room" | "this spacecraft" | "this equipment" | "this fortification" | "this aura" | "this vehicle"
  | "it" | "~" => some .this
  | "a card you put into your graveyard this way" | "the card you put into your graveyard this way"
  | "a card put into your graveyard this way" => some .manifestDreadGraveyard
  | "those exiled cards" => some .costPaidObjects
  | "the permanent that granted this ability" | "the source that granted this ability" => some .grantor
  | "the permanent that created it" | "the permanent that created this token" => some (.tokenCreator none)
  | "target" | "target permanent" | "target creature" | "target spell" | "target card" =>
    some (.target 0)
  | "enchanted creature" | "equipped creature" | "enchanted permanent"
  | "enchanted planeswalker"
  | "enchanted artifact" | "enchanted land"
  | "enchanted forest" | "enchanted island" | "enchanted swamp" | "enchanted mountain" | "enchanted plains"
  | "enchanted or equipped permanent" | "fortified land" => some .attachedHost
  | "that object" | "that creature" | "that permanent" | "that spell" | "that card" =>
    some .triggerSubject
  | "those objects" | "those creatures" | "those cards" | "those permanents" =>
    some (.stepObjects ⟨0⟩)
  | "the other creatures in that band" | "each creature in that band" | "creatures in that band" =>
    some .triggerBand
  | "your ring-bearer" =>
    some (.inZones .battlefield (.all #[.controlledBy .you, .hasDesignation .ringBearer]))
  | _ =>
    if let some nStr := dropPrefixCI? s "the objects from step " then
      if !nStr.isEmpty && nStr.all Char.isDigit then
        nStr.toNat?.map fun n => .stepObjects ⟨n⟩
      else none
    else if s == "the sacrificed artifact" || s == "sacrificed artifact" then
      some (.stepObjects ⟨0⟩)
    else if s == "the exiled card" || s == "the exiled creature card" || s == "the exiled cards" ||
        s == "a card exiled with this permanent" || s == "a card exiled with this creature" ||
        s == "a card exiled with this artifact" || s == "a card exiled with this" ||
        s == "cards exiled with this permanent" || s == "the cards exiled with this permanent" then
      some (.linkedExile .this)
    else none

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
    match nounSubtype? w with
    | some sub => out := out.push sub
    | none => return none
  return some out

/-! ### Lookup Tables & Helpers for Noun-Phrase Decomposition -/

/-- Pre-lowercased zone suffix table for `LowerSlice`-backed peeling in `parseNounPhrase`. -/
def nounZoneSuffixes : Array (String × ZoneSetSpec) := #[
  (" on the battlefield", .battlefield),
  (" on the stack", .stack),
  (" in exile", .exile),
  (" in the command zone", .command),
  (" in any zone other than the battlefield or the stack",
    { zones := #[.library, .hand, .graveyard, .exile, .command], owner := .any }),
  (" in your hand or graveyard", { zones := #[.hand, .graveyard], owner := .matching .you }),
  (" from your hand or graveyard", { zones := #[.hand, .graveyard], owner := .matching .you }),
  (" in exile and in your graveyard", { zones := #[.exile, .graveyard], owner := .matching .you }),
  (" in exile or in your graveyard", { zones := #[.exile, .graveyard], owner := .matching .you }),
  (" in exile or your graveyard", { zones := #[.exile, .graveyard], owner := .matching .you }),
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
  (" in their graveyard", { zones := #[.graveyard], owner := .matching .thatPlayer }),
  (" from their graveyard", { zones := #[.graveyard], owner := .matching .thatPlayer }),
  (" in a graveyard", .anyGraveyard),
  (" from a graveyard", .anyGraveyard),
  (" in any graveyard", .anyGraveyard),
  (" from any graveyard", .anyGraveyard),
  (" in all graveyards", .anyGraveyard),
  (" from all graveyards", .anyGraveyard),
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
def nounCtrlSuffixes : Array (String × Array ObjectPred) := #[
  (" you own that your opponents control", #[.ownedBy .you, .controlledBy .opponent]),
  (" you own that an opponent controls", #[.ownedBy .you, .controlledBy .opponent]),
  (" an opponent controls you own", #[.controlledBy .opponent, .ownedBy .you]),
  (" you own an opponent controls", #[.ownedBy .you, .controlledBy .opponent]),
  (" you own and control", #[.ownedBy .you, .controlledBy .you]),
  (" you own but don't control", #[.ownedBy .you, .not (.controlledBy .you)]),
  (" you own and don't control", #[.ownedBy .you, .not (.controlledBy .you)]),
  (" you control but don't own", #[.controlledBy .you, .not (.ownedBy .you)]),
  (" you don't own you control", #[.controlledBy .you, .not (.ownedBy .you)]),
  (" you already control", #[.controlledBy .you]),
  (" you don't control", #[.not (.controlledBy .you)]),
  (" you controlled", #[.controlledBy .you]),
  (" you control", #[.controlledBy .you]),
  (" an opponent controls", #[.controlledBy .opponent]),
  (" that one of your opponents controls", #[.controlledBy .opponent]),
  (" your opponents control", #[.controlledBy .opponent]),
  (" opponents control", #[.controlledBy .opponent]),
  (" the defending player controls", #[.controlledBy .defendingPlayer]),
  (" defending player controls", #[.controlledBy .defendingPlayer]),
  (" the active player controls", #[.controlledBy { relation := .anyPlayer, pred := .matchesExpr .activePlayer }]),
  (" active player controls", #[.controlledBy { relation := .anyPlayer, pred := .matchesExpr .activePlayer }]),
  (" the chosen player controls", #[.controlledBy { relation := .anyPlayer, pred := .isChosenPlayer }]),
  (" the monarch controls", #[.controlledBy { relation := .anyPlayer, pred := .isMonarch }]),
  (" target player controls", #[.controlledBy { relation := .anyPlayer, pred := .matchesExpr (.target 0) }]),
  (" target opponent controls", #[.controlledBy { relation := .opponent, pred := .matchesExpr (.target 0) }]),
  (" those players control", #[.controlledBy { relation := .anyPlayer, pred := .matchesExpr .allTargets }]),
  (" that player controls", #[.controlledBy .thatPlayer]),
  (" that opponent controls", #[.controlledBy .thatPlayer]),
  (" they control", #[.controlledBy .thatPlayer]),
  (" they controlled", #[.controlledBy .thatPlayer]),
  (" a teammate controls", #[.controlledBy .teammate]),
  (" your team controls", #[.controlledBy { relation := .yourTeam, pred := .any }]),
  (" controlled by the player to your left", #[.controlledBy (.ofExpr (.playerToLeft .you))]),
  (" controlled by the player to their left", #[.controlledBy (.ofExpr (.playerToLeft (.triggerPlayer .actor)))]),
  (" controlled by the player to the left of that player", #[.controlledBy (.ofExpr (.playerToLeft (.triggerPlayer .actor)))]),
  (" the player to your left controls", #[.controlledBy (.ofExpr (.playerToLeft .you))]),
  (" the player to their left controls", #[.controlledBy (.ofExpr (.playerToLeft (.triggerPlayer .actor)))]),
  (" the player to the left of that player controls", #[.controlledBy (.ofExpr (.playerToLeft (.triggerPlayer .actor)))]),
  (" its controller controls", #[.controlledBy (.ofExpr (.triggerPlayer .controllerOfSubject))]),
  (" a player controls", #[.controlledBy .any]),
  (" you don't own", #[.not (.ownedBy .you)]),
  (" you own", #[.ownedBy .you]),
  (" an opponent owns", #[.ownedBy .opponent]),
  (" opponents own", #[.ownedBy .opponent]),
  (" the chosen player owns", #[.ownedBy { relation := .anyPlayer, pred := .isChosenPlayer }]),
  (" that player owns", #[.ownedBy .thatPlayer]),
  (" that opponent owns", #[.ownedBy .thatPlayer]),
  (" they own", #[.ownedBy .thatPlayer]),
  (" you protect", #[.protectedBy .you]),
  (" an opponent protects", #[.protectedBy .opponent]),
  (" opponents protect", #[.protectedBy .opponent]),
  (" your opponents protect", #[.protectedBy .opponent]),
  (" that player protects", #[.protectedBy .thatPlayer]),
  (" that opponent protects", #[.protectedBy .thatPlayer]),
  (" they protect", #[.protectedBy .thatPlayer])
]

/-- `O(1)` exact-token modifier lookup table for `parseNounPhrase`.
Values are `(pred, impliesPlural)`. -/
def nounModifierMap : Std.HashMap String (ObjectPred × Bool) :=
  Std.HashMap.ofList [
    ("another", (.otherThan .this, false)),
    ("other", (.otherThan .this, true)),
    ("tapped", (.tapped true, false)),
    ("untapped", (.tapped false, false)),
    ("attacking", (.combatRole .attacking, false)),
    ("nonattacking", (.not (.combatRole .attacking), false)),
    ("equipped", (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }, false)),
    ("fortified", (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .fortification) }, false)),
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
    ("noncommander", (.not .isCommander, false)),
    ("non-commander", (.not .isCommander, false)),
    ("modified", (.isModified, false)),
    ("goaded", (.hasDesignation .goaded, false)),
    ("prepared", (.hasDesignation .prepared, false)),
    ("harnessed", (.hasDesignation .harnessed, false)),
    ("saddled", (.hasDesignation .saddled, false)),
    ("solved", (.hasDesignation .solved, false)),
    ("suspected", (.hasDesignation .suspected, false)),
    ("monstrous", (.hasDesignation .monstrous, false)),
    ("non-monstrous", (.not (.hasDesignation .monstrous), false)),
    ("nonmonstrous", (.not (.hasDesignation .monstrous), false)),
    ("renowned", (.hasDesignation .renowned, false)),
    ("non-renowned", (.not (.hasDesignation .renowned), false)),
    ("nonrenowned", (.not (.hasDesignation .renowned), false)),
    ("colorless", (.colorCount .eq 0, false)),
    ("monocolored", (.colorCount .eq 1, false)),
    ("multicolored", (.colorCount .ge 2, false)),
    ("historic", (ObjectPred.historic, false)),
    ("storied", (ObjectPred.storied, false)),
    ("warped", (.isKind .warpedInExile, false)),
    ("transformed", (.isKind .transformed, false)),
    ("double-faced", (.isKind .doubleFaced, false)),
    ("suspended", (.isKind .suspended, false)),
    ("foretold", (.isKind .foretold, false)),
    ("hosted", (.hostedAt .this, false)),
    ("familiar", (.isKind .familiar, false)),
    ("familiars", (.isKind .familiar, true)),
    ("outlaw", (.isKind .outlaw, false)),
    ("outlaws", (.isKind .outlaw, true)),
    ("non-outlaw", (.not (.isKind .outlaw), false)),
    ("non-outlaws", (.not (.isKind .outlaw), true))
  ]

/-- Canonical MTG Oracle predicate ordering rank used by `parseNounPhrase` so
parsed `ObjectPred.all` matches `ToOracle` output order identically. -/
private def predRank (p : ObjectPred) : Nat :=
  if p == ObjectPred.worthy then 8
  else if p == ObjectPred.historic then 7
  else
    match p with
    | .otherThan .this | .otherThan (.target _) => 1
    | .tapped _ | .combatRole .attacking | .combatRole .blocking
    | .combatRole .blocked | .combatRole .unblocked
    | .isFaceDown _ | .isCommander | .not .isCommander | .isModified
    | .hasDesignation .goaded | .hasDesignation .prepared | .hasDesignation .harnessed
    | .hasDesignation .saddled | .hasDesignation .solved | .hasDesignation .suspected
    | .hasDesignation .monstrous | .not (.hasDesignation .monstrous)
    | .hasDesignation .renowned | .not (.hasDesignation .renowned)
    | .not (.isKind .outlaw)
    | .isKind .warpedInExile
    | .isKind .transformed
    | .isKind .doubleFaced
    | .isKind .suspended
    | .isKind .foretold => 2
    | .any #[.combatRole .attacking, .combatRole .blocking] => 2
    | .any #[.hasDesignation .goaded, .hasDesignation .suspected]
    | .any #[.hasDesignation .suspected, .hasDesignation .goaded] => 2
    | .colorCount .eq 0 | .colorCount .eq 1 | .colorCount .ge 2 => 3
    | .not (.hasType _) => 4
    | .isToken false => 5
    | .hasColor (.literal _) | .not (.hasColor (.literal _)) => 6
    | .any xs =>
      if !xs.isEmpty && xs.all (fun | .hasColor (.literal _) => true | _ => false) then 6
      else if !xs.isEmpty && xs.all (fun | .hasSubtype (.literal _) => true | _ => false) then 8
      else if !xs.isEmpty && xs.all (fun | .hasKeyword _ => true | _ => false) then 12
      else if hxs : xs.size = 2 then
        match xs[0], xs[1] with
        | .stat .power _ _, .stat .toughness _ _ => 12
        | _, _ => 9
      else 9
    | .hasSupertype _ | .not (.hasSupertype _) => 7
    | .hasSubtype (.literal _) | .not (.hasSubtype (.literal _)) | .isKind .outlaw => 8
    | .hasType _ => 9
    | .isKind .exiledWithSource => 14
    | .isKind _ | .isToken true => 10
    | .controlledBy _ | .ownedBy _ | .not (.ownedBy _) => 11
    | .hasKeyword _ | .stat _ _ _ | .statParity _ _
    | .counterCount _ _ _ | .hasAttachment _ => 12
    | .not (.hasKeyword _) => 13
    | _ => 14

private def findInsertPos (out : Array ObjectPred) (r : Nat) (pos : Nat) (hle : pos ≤ out.size) :
    { p : Nat // p ≤ out.size } :=
  match pos, hle with
  | 0, h => ⟨0, h⟩
  | p + 1, h =>
    if predRank out[p] > r then
      findInsertPos out r p (by omega)
    else
      ⟨p + 1, h⟩

def rankObjectPreds (rawAllPreds : Array ObjectPred) : Array ObjectPred := Id.run do
  let mut out : Array ObjectPred := #[]
  for item in rawAllPreds do
    let ⟨pos, hle⟩ := findInsertPos out (predRank item) out.size (Nat.le_refl _)
    out := out.insertIdx pos item hle
  return out

/-- Parse leading quantifier, optional `another`/`other` before `target`, and `"target"`.
Returns `(idxAfter, quantifier, hasExplicitQuant, otherBeforeTarget, sawPluralHead, isTarget)`. -/
def parseNounLeadingQuant (toks : Array String) :
    Nat × NounQuantifier × Bool × Bool × Bool × Bool := Id.run do
  let some t0 := toks[0]? | return (0, .singular, false, false, false, false)
  let w0 := lower t0
  let singleWordFallback : Nat × NounQuantifier × Bool :=
    if w0 == "each" then (1, .each, true)
    else if w0 == "all" then (1, .plural, true)
    else if w0 == "a" || w0 == "an" || w0 == "the" then (1, .singular, true)
    else match parseNatWord? t0 with
      | some n => if n ≥ 1 then (1, .exact n, true) else (0, .singular, false)
      | none => (0, .singular, false)
  let (idx0, quant, hasExplicitQuant) : Nat × NounQuantifier × Bool :=
    match toks[1]?, toks[2]? with
    | some t1, some t2 =>
      let w1 := lower t1
      let w2 := lower t2
      if w0 == "any" && w1 == "number" && w2 == "of" then (3, .anyNumber, true)
      else if w0 == "up" && w1 == "to" && w2 == "that" && toks[3]?.map lower == some "many" then (4, .anyNumber, true)
      else if w0 == "up" && w1 == "to" && w2 == "one" && toks[3]?.map lower == some "hundred" then (4, .upTo 100, true)
      else if w0 == "up" && w1 == "to" then
        match parseNatWord? t2 with
        | some n => (3, .upTo n, true)
        | none => (0, .singular, false)
      else if (w0 == "one" || w0 == "1") && w1 == "or" && w2 == "more" then (3, .plural, true)
      else if w1 == "or" || w1 == "to" then
        match parseNatWord? t0, parseNatWord? t2 with
        | some lo, some hi =>
          if lo ≥ 1 && hi > lo then (3, .between lo hi, true)
          else (0, .singular, false)
        | _, _ => singleWordFallback
      else singleWordFallback
    | _, _ => singleWordFallback
  let mut idx := idx0

  let mut otherBeforeTarget := false
  let mut sawPluralHead := false
  if hidx : idx < toks.size then
    let wIdx := lower toks[idx]
    if wIdx == "another" || wIdx == "other" then
      if hidx1 : idx + 1 < toks.size then
        if lower toks[idx + 1] == "target" then
          otherBeforeTarget := true
          if wIdx == "other" && !hasExplicitQuant then sawPluralHead := true
          idx := idx + 1

  let mut isTarget := false
  if hidx : idx < toks.size then
    if lower toks[idx] == "target" then
      isTarget := true
      idx := idx + 1

  return (idx, quant, hasExplicitQuant, otherBeforeTarget, sawPluralHead, isTarget)

/-- Scan modifiers and head noun(s) over `toks[idx0..]`.
Returns `(preds, sawPluralHead, sawSpellHead, sawCardHead)` or `none` if any token fails. -/
def scanNounTokens (toks : Array String) (idx0 : Nat) (otherBeforeTarget : Bool)
    (tokHasComma : Array Bool := #[]) :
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
  let mut bracketIdx : Nat := 0

  let flushColors (ps : Array ObjectPred) (cs : Array Color) : Array ObjectPred × Array Color :=
    if cs.isEmpty then (ps, cs)
    else (ps.push (ObjectPred.orAny (cs.map fun c => .hasColor (.literal c))), #[])
  let flushHeads (ps : Array ObjectPred) (hs : Array ObjectPred) : Array ObjectPred × Array ObjectPred :=
    if hs.isEmpty then (ps, hs)
    else (ps.push (ObjectPred.orAny hs), #[])

  let nextIsOr (i : Nat) : Bool :=
    if hi : i < toks.size then
      toks[i].endsWith "," ||
        (if hi1 : i + 1 < toks.size then
          let w1 := lower toks[i + 1]
          w1 == "or" || w1 == "and/or" ||
            (w1 == "and" &&
              (match toks[i + 2]? with
               | some t2 =>
                 let s2 := stripTrailingComma t2
                 (CardType.ofOracle? s2).isSome || (nounSubtype? s2).isSome
               | none => false))
        else false)
    else false

  let colorContinuesOr (i : Nat) : Bool := Id.run do
    if nextIsOr i then return true
    let mut k := i + 1
    while k < toks.size do
      let some tk := toks[k]? | break
      let w := stripTrailingComma tk
      let wl := lower w
      if wl == "or" || wl == "and/or" then
        return (toks[k + 1]?.map (fun t => (parseColorWord? (stripTrailingComma t)).isSome)).getD false
      else if (parseColorWord? w).isSome then
        k := k + 1
      else
        return false
    return false

  let isHeadListWord (k : Nat) : Nat :=
    if hk : k < toks.size then
      let w := stripTrailingComma toks[k]
      let wl := lower w
      if (CardType.ofOracle? w).isSome then
        if !toks[k].endsWith "," && !(tokHasComma[k]?.getD false) &&
            (toks[k + 1]?.map (fun t1 => (CardType.ofOracle? (stripTrailingComma t1)).isSome)).getD false then 2
        else 1
      else if wl == "token" || wl == "tokens" then 1
      else if (toks[k + 1]?.map (fun t1 => (nounSubtype? s!"{w} {stripTrailingComma t1}").isSome)).getD false then 2
      else if (nounSubtype? w).isSome then 1
      else if (Supertype.ofOracle? w).isSome then 1
      else 0
    else 0

  let headContinuesOr (i : Nat) : Bool := Id.run do
    if nextIsOr i then return true
    let mut k := i + 1
    while k < toks.size do
      let some tk := toks[k]? | break
      let w := stripTrailingComma tk
      let wl := lower w
      if wl == "or" || wl == "and/or" || wl == "and" then
        let hasArt :=
          match toks[k + 1]?.map (fun t => lower (stripTrailingComma t)) with
          | some "a" | some "an" => true
          | _ => false
        let allowArt :=
          hasArt && k == i + 1 &&
            let prevTok := (toks[i]?.map (fun t => lower (stripTrailingComma t))).getD ""
            let afterArt := (toks[k + 2]?.map (fun t => lower (stripTrailingComma t))).getD ""
            prevTok == "token" || prevTok == "tokens" || afterArt == "token" || afterArt == "tokens"
        let nxtIdx := if allowArt then k + 2 else k + 1
        let some tk1 := toks[nxtIdx]? | return false
        let nxt := stripTrailingComma tk1
        let nextIsCardType2 :=
          (toks[nxtIdx + 1]?.map (fun t2 => (CardType.ofOracle? (stripTrailingComma t2)).isSome)).getD false
        return isHeadListWord nxtIdx > 0 ||
          ((parseNonSubtype? nxt).isSome && nextIsCardType2) ||
          (parseNonCardType? nxt).isSome ||
          (lower nxt == "modified" && nextIsCardType2)
      else
        let step := isHeadListWord k
        if step > 0 then k := k + step
        else if ((parseNonSubtype? w).isSome || (parseNonCardType? w).isSome) &&
            (toks[k + 1]?.map (fun t1 => (CardType.ofOracle? (stripTrailingComma t1)).isSome)).getD false then
          k := k + 2
        else return false
    return false

  while idx < toks.size do
    let some rawTok0 := toks[idx]? | break
    let rawTok := stripTrailingComma rawTok0
    let tok := lower rawTok
    if tok == "or" || tok == "and/or" ||
        (tok == "and" && !headChoices.isEmpty &&
          (isHeadListWord (idx + 1) > 0 ||
            ((toks[idx + 1]?.map (fun t => lower (stripTrailingComma t)) == some "modified") &&
             (toks[idx + 2]?.map (fun t => (CardType.ofOracle? (stripTrailingComma t)).isSome)).getD false))) then
      inOrChain := true
      idx := idx + 1
    else if inOrChain && (tok == "a" || tok == "an") && isHeadListWord (idx + 1) > 0 &&
        (headChoices.contains (.isToken true) ||
          (toks[idx + 1]?.map (fun t => let w := lower (stripTrailingComma t); w == "token" || w == "tokens")).getD false) then
      idx := idx + 1
    else if (tok == "token" || tok == "tokens") &&
        (inOrChain || !headChoices.isEmpty || headContinuesOr idx) then
      (preds, colorChoices) := flushColors preds colorChoices
      if tok == "tokens" then sawPluralHead := true
      headChoices := headChoices.push (.isToken true)
      if !headContinuesOr idx then
        (preds, headChoices) := flushHeads preds headChoices
      inOrChain := false
      sawAnyNounOrMod := true
      idx := idx + 1
    else if let some (ty, nextClean) :=
        (if (inOrChain || !headChoices.isEmpty) && tok == "modified" then
          toks[idx + 1]?.bind fun t1 =>
            let nc := stripTrailingComma t1
            (CardType.ofOracle? nc).map fun ty => (ty, nc)
        else none) then
      (preds, colorChoices) := flushColors preds colorChoices
      if lower nextClean == lower ty.pluralName then sawPluralHead := true
      headChoices := headChoices.push (.all #[.isModified, .hasType ty])
      if !headContinuesOr (idx + 1) then
        (preds, headChoices) := flushHeads preds headChoices
      inOrChain := false; sawAnyNounOrMod := true; idx := idx + 2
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
    else if tok == "attacking" &&
        toks[idx + 1]?.map (fun t => lower (stripTrailingComma t)) == some "blocking" &&
        toks[idx + 2]?.map lower == some "or" &&
        toks[idx + 3]?.map (fun t => lower (stripTrailingComma t)) == some "tapped" then
      (preds, colorChoices) := flushColors preds colorChoices
      (preds, headChoices) := flushHeads preds headChoices
      preds := preds.push (.any #[.combatRole .attacking, .combatRole .blocking, .tapped true])
      inOrChain := false; sawAnyNounOrMod := true; idx := idx + 4
    else if tok == "attacking" &&
        toks[idx + 1]?.map lower == some "or" &&
        toks[idx + 2]?.map (fun t => lower (stripTrailingComma t)) == some "tapped" then
      (preds, colorChoices) := flushColors preds colorChoices
      (preds, headChoices) := flushHeads preds headChoices
      preds := preds.push (.any #[.combatRole .attacking, .tapped true])
      inOrChain := false; sawAnyNounOrMod := true; idx := idx + 3
    else if tok == "attacking" &&
        toks[idx + 1]?.map lower == some "or" &&
        toks[idx + 2]?.map (fun t => lower (stripTrailingComma t)) == some "blocking" then
      (preds, colorChoices) := flushColors preds colorChoices
      (preds, headChoices) := flushHeads preds headChoices
      preds := preds.push (.any #[.combatRole .attacking, .combatRole .blocking])
      inOrChain := false; sawAnyNounOrMod := true; idx := idx + 3
    else if (tok == "goaded" &&
        toks[idx + 1]?.map lower == some "or" &&
        toks[idx + 2]?.map (fun t => lower (stripTrailingComma t)) == some "suspected") ||
        (tok == "suspected" &&
        toks[idx + 1]?.map lower == some "or" &&
        toks[idx + 2]?.map (fun t => lower (stripTrailingComma t)) == some "goaded") then
      (preds, colorChoices) := flushColors preds colorChoices
      (preds, headChoices) := flushHeads preds headChoices
      preds := preds.push (.any #[.hasDesignation .goaded, .hasDesignation .suspected])
      inOrChain := false; sawAnyNounOrMod := true; idx := idx + 3
    else if let some (sub, ty, nextClean) :=
        (if inOrChain || !headChoices.isEmpty then
          match parseNonSubtype? rawTok, toks[idx + 1]? with
          | some sub, some t1 =>
            let nc := stripTrailingComma t1
            (CardType.ofOracle? nc).map fun ty => (sub, ty, nc)
          | _, _ => none
        else none) then
      (preds, colorChoices) := flushColors preds colorChoices
      if lower nextClean == lower ty.pluralName then sawPluralHead := true
      headChoices := headChoices.push (.all #[.not (.hasSubtype (.literal sub)), .hasType ty])
      if !headContinuesOr (idx + 1) then
        (preds, headChoices) := flushHeads preds headChoices
      inOrChain := false; sawAnyNounOrMod := true; idx := idx + 2
    else if let some (neg, ty, nextClean) :=
        (match parseNonCardType? rawTok, toks[idx + 1]? with
        | some neg, some t1 =>
          let nc := stripTrailingComma t1
          match CardType.ofOracle? nc with
          | some ty =>
            let hasOrNext :=
              match toks[idx + 2]?, toks[idx + 3]? with
              | some t2, some t3 =>
                (lower t2 == "or" || lower t2 == "and/or") &&
                (parseNonCardType? (stripTrailingComma t3)).isSome
              | _, _ => false
            if inOrChain || !headChoices.isEmpty || hasOrNext then some (neg, ty, nc)
            else none
          | none => none
        | _, _ => none) then
      (preds, colorChoices) := flushColors preds colorChoices
      if lower nextClean == lower ty.pluralName then sawPluralHead := true
      headChoices := headChoices.push (.all #[.not (.hasType neg), .hasType ty])
      if !headContinuesOr (idx + 1) then
        (preds, headChoices) := flushHeads preds headChoices
      inOrChain := false; sawAnyNounOrMod := true; idx := idx + 2
    else if let some (sub, ty2, nextClean) :=
        (if rawTok0.endsWith "," || (tokHasComma[idx]?.getD false) then none
        else match nounSubtype? rawTok, toks[idx + 1]? with
        | some sub, some t1 =>
          let nc := stripTrailingComma t1
          match CardType.ofOracle? nc with
          | some ty2 =>
            if !inOrChain && headChoices.isEmpty && headContinuesOr (idx + 1) then
              some (sub, ty2, nc)
            else none
          | none => none
        | _, _ => none) then
      (preds, colorChoices) := flushColors preds colorChoices
      if lower nextClean == lower ty2.pluralName then sawPluralHead := true
      headChoices := headChoices.push (.all #[.hasSubtype (.literal sub), .hasType ty2])
      if !headContinuesOr (idx + 1) then
        (preds, headChoices) := flushHeads preds headChoices
      inOrChain := false; sawAnyNounOrMod := true; idx := idx + 2
    else if let some (ty1, ty2, nextClean) :=
        (if rawTok0.endsWith "," || (tokHasComma[idx]?.getD false) then none
        else match CardType.ofOracle? rawTok, toks[idx + 1]? with
        | some ty1, some t1 =>
          let nc := stripTrailingComma t1
          match CardType.ofOracle? nc with
          | some ty2 =>
            if inOrChain || !headChoices.isEmpty || headContinuesOr (idx + 1) then some (ty1, ty2, nc)
            else none
          | none => none
        | _, _ => none) then
      (preds, colorChoices) := flushColors preds colorChoices
      if lower nextClean == lower ty2.pluralName then sawPluralHead := true
      headChoices := headChoices.push (.all #[.hasType ty1, .hasType ty2])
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
    else if let some sup := (if inOrChain || !headChoices.isEmpty then Supertype.ofOracle? rawTok else none) then
      (preds, colorChoices) := flushColors preds colorChoices
      headChoices := headChoices.push (.hasSupertype sup)
      if !headContinuesOr idx then
        (preds, headChoices) := flushHeads preds headChoices
      inOrChain := false; sawAnyNounOrMod := true; idx := idx + 1
    else
      (preds, colorChoices) := flushColors preds colorChoices
      let isSubtypeHere : Bool :=
        (nounSubtype? rawTok).isSome ||
        (toks[idx + 1]?.map (fun t1 => (nounSubtype? s!"{rawTok} {stripTrailingComma t1}").isSome)).getD false
      let isOrChainMod :=
        (inOrChain || headContinuesOr idx) &&
          ((parseNonSubtype? rawTok).isSome || (parseNonCardType? rawTok).isSome)
      if !isSubtypeHere && !isOrChainMod then
        (preds, headChoices) := flushHeads preds headChoices
      if tok.startsWith "[" && tok.endsWith "]" && tok.length > 2 then
        let innerTok := ((tok.drop 1).dropEnd 1).copy
        if let some (modPred, isPl) := nounModifierMap.get? innerTok then
          if isPl then sawPluralHead := true
          preds := preds.push (.unlessBracketRemoved bracketIdx modPred)
          bracketIdx := bracketIdx + 1
          sawAnyNounOrMod := true; idx := idx + 1
        else return none
      else if let some (modPred, isPl) := nounModifierMap.get? tok then
        if isPl then sawPluralHead := true
        preds := preds.push modPred; sawAnyNounOrMod := true; idx := idx + 1
      else if let [pStr, tStr] := rawTok.splitOn "/" then
        match pStr.toNat?, tStr.toNat? with
        | some pv, some tv =>
          preds := preds.push (.stat .power .eq (.const (Int.ofNat pv)))
          preds := preds.push (.stat .toughness .eq (.const (Int.ofNat tv)))
          sawAnyNounOrMod := true; idx := idx + 1
        | _, _ => return none
      else if tok == "worthy" then
        preds := preds.push ObjectPred.worthy; sawAnyNounOrMod := true
        match toks[idx + 1]?.map (fun t => lower (stripTrailingComma t)) with
        | some "creature" => idx := idx + 2
        | some "creatures" => sawPluralHead := true; idx := idx + 2
        | _ => idx := idx + 1
      else if let some nextW :=
          (if tok == "permanent" then
            match toks[idx + 1]?.map (fun t => lower (stripTrailingComma t)) with
            | some "card" => some "card"
            | some "cards" => some "cards"
            | some "spell" => some "spell"
            | some "spells" => some "spells"
            | _ => none
          else none) then
        if nextW == "cards" || nextW == "spells" then sawPluralHead := true
        preds := preds.push (.isKind .permanentCard)
        if nextW == "spell" || nextW == "spells" then
          preds := preds.push (.isKind .spell)
          sawSpellHead := true
        else
          sawCardHead := true
        sawAnyNounOrMod := true; idx := idx + 2
      else if tok == "permanent" || tok == "permanents" || tok == "source" || tok == "sources" then
        if tok == "permanents" || tok == "sources" then sawPluralHead := true
        sawAnyNounOrMod := true; idx := idx + 1
      else if let some nextW :=
          (if tok == "modal" then
            match toks[idx + 1]?.map (fun t => lower (stripTrailingComma t)) with
            | some "spell" => some "spell"
            | some "spells" => some "spells"
            | _ => none
          else none) then
        if nextW == "spells" then sawPluralHead := true
        preds := preds.push (.isKind .modalSpell)
        sawSpellHead := true; sawAnyNounOrMod := true; idx := idx + 2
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
        let hasMore := headContinuesOr idx
        if inOrChain || hasMore || !headChoices.isEmpty then
          headChoices := headChoices.push (.not (.hasType ty))
          if !hasMore then
            (preds, headChoices) := flushHeads preds headChoices
        else
          preds := preds.push (.not (.hasType ty))
        inOrChain := false; sawAnyNounOrMod := true; idx := idx + 1
      else if let some sub :=
          (if tok.startsWith "non-" then
            toks[idx + 1]?.bind fun t1 =>
              CardSubtype.ofOracle? s!"{(rawTok.drop 4).copy} {stripTrailingComma t1}"
          else none) then
        preds := preds.push (.not (.hasSubtype (.literal sub))); sawAnyNounOrMod := true; idx := idx + 2
      else if let some sub := parseNonSubtype? rawTok then
        preds := preds.push (.not (.hasSubtype (.literal sub))); sawAnyNounOrMod := true; idx := idx + 1
      else
        let threeWord? : Option (CardSubtype × String) :=
          match toks[idx + 1]?, toks[idx + 2]? with
          | some t1, some t2 =>
            let s3 := s!"{rawTok} {t1} {stripTrailingComma t2}"
            (CardSubtype.ofOracle? s3).map fun sub => (sub, lower s3)
          | _, _ => none
        match threeWord? with
        | some (sub, threeRaw) =>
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
        let twoWord? : Option (CardSubtype × String) :=
          match toks[idx + 1]? with
          | some t1 =>
            let s2 := s!"{rawTok} {stripTrailingComma t1}"
            (CardSubtype.ofOracle? s2).map fun sub => (sub, lower s2)
          | none => none
        match twoWord? with
        | some (sub, twoRaw) =>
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
          match nounSubtype? rawTok with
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

end Mtg.Engine.Parser
