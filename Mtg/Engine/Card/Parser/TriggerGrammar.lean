import Std.Data.HashMap
import Mtg.Engine.Card.ExprTraverse
import Mtg.Engine.Card.TriggerPattern
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprCondition

/-!
# Stage-4 Compositional Trigger Clause Grammar (`TriggerGrammar`, CR 603)

Compositional lowering of CR 603.1 / 603.2 / 603.4 trigger headers
(`"When/Whenever/At <event> [while <cond>], [if <intervening-if>,] <effect> [limit]"`)
into `ParsedTriggerHeader`s.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine

/-- Structured header of a triggered ability parsed by `parseTriggerClause` (CR 603.1 / 603.4). -/
structure ParsedTriggerHeader where
  word : TriggerWord
  pattern : TriggerPattern
  grouping : BatchGrouping := .perOccurrence
  interveningIf? : Option Condition := none
  activeZones : Array ZoneKind := #[.battlefield]
  limit : TriggerLimit := .unlimited
  effectText : String
deriving Inhabited, BEq

/-- Lightweight single-symbol mana type check (`{W}`/`{U}`/`{B}`/`{R}`/`{G}`/`{C}`) so
`TriggerGrammar` compiles in parallel with `CostKeywordGrammar` and `ManaGrammar`. -/
private def parseSingleManaType? (raw : String) : Option ManaType :=
  match raw.trimAscii.copy.map Char.toUpper with
  | "{W}" => some (.colored .white)
  | "{U}" => some (.colored .blue)
  | "{B}" => some (.colored .black)
  | "{R}" => some (.colored .red)
  | "{G}" => some (.colored .green)
  | "{C}" => some .colorless
  | _ => none

private def parseTriggerSubjectPred? (raw : String) (cardName : String) :
    Option (ObjectPred × Bool) := Id.run do
  let s0 := cleanClause (replaceCardNameOutsideQuotes raw cardName "this permanent")
  let s :=
    if let some r := dropPrefixCI? s0 "a permanent permanent that is this permanent or " then
      "this or " ++ r
    else if let some r := dropPrefixCI? s0 "a permanent that is this permanent or " then
      "this or " ++ r
    else s0
  let (rest, isBatch) : String × Bool :=
    match dropPrefixCI? s "one or more " with
    | some r => (r, true)
    | none => (s, false)
  let rLow := lower rest
  if isSelfObjectPhrase rLow then
    return some (.sameAs .this, isBatch)
  if rLow == "enchanted creature" || rLow == "enchanted permanent" || rLow == "enchanted land" || rLow == "equipped creature" then
    return some (.sameAs .attachedHost, isBatch)
  if let some rhs := (dropPrefixCI? rest "this or another ").orElse
      (fun _ => (dropPrefixCI? rest "this permanent or another ").orElse
        (fun _ => (dropPrefixCI? rest "this creature or another ").orElse
          (fun _ => (dropPrefixCI? rest "this land or another ").orElse
            (fun _ => (dropPrefixCI? rest "this artifact or another ").orElse
              (fun _ => (dropPrefixCI? rest "this enchantment or another ").orElse
                (fun _ => dropPrefixCI? rest "this or ")))))) then
    if let some np := parseNounPhrase rhs then
      return some (.any #[.sameAs .this, np.filter.pred], isBatch)
  if let some np := parseNounPhrase rest then
    return some (np.filter.pred, isBatch)
  return none

private def stepClauseMap : Std.HashMap String TriggerPattern :=
  Std.HashMap.ofList [
    ("your upkeep", .stepYourUpkeep),
    ("your next upkeep", .stepYourUpkeep),
    ("each upkeep", .stepEachUpkeep),
    ("each player's upkeep", .stepEachUpkeep),
    ("the next upkeep", .stepEachUpkeep),
    ("each opponent's upkeep", .stepBegins .upkeep (.player .opponent)),
    ("an opponent's upkeep", .stepBegins .upkeep (.player .opponent)),
    ("the upkeep of enchanted creature's controller", .stepEnchantedControllerUpkeep),
    ("enchanted player's first upkeep each turn", .stepBegins .upkeep .enchantedPlayer true),
    ("enchanted player's upkeep", .stepBegins .upkeep .enchantedPlayer),
    ("your draw step", .stepBegins .draw (.player .you)),
    ("each opponent's draw step", .stepEachOpponentDrawStep),
    ("each player's draw step", .stepBegins .draw (.player .any)),
    ("each draw step", .stepBegins .draw (.player .any)),
    ("your first main phase", .stepYourFirstMain),
    ("your precombat main phase", .stepYourFirstMain),
    ("your second main phase", .stepBegins .postcombatMain (.player .you)),
    ("your postcombat main phase", .stepBegins .postcombatMain (.player .you)),
    ("each second main phase", .stepBegins .postcombatMain (.player .any)),
    ("combat on your turn", .stepYourBeginCombat),
    ("your combat phase", .stepYourBeginCombat),
    ("combat on each opponent's turn", .stepOpponentBeginCombat),
    ("each combat", .stepEachBeginCombat),
    ("combat on each player's turn", .stepEachBeginCombat),
    ("the next combat this turn", .stepEachBeginCombat),
    ("the next combat", .stepEachBeginCombat),
    ("your end step", .stepYourEndStep),
    ("your next end step", .stepYourEndStep),
    ("each end step", .stepEachEndStep),
    ("each player's end step", .stepEachEndStep),
    ("the end step", .stepEachEndStep),
    ("the next end step", .stepEachEndStep),
    ("each opponent's end step", .stepBegins .end (.player .opponent))
  ]

private def parseStepClause? (clause : String) : Option TriggerPattern :=
  match dropPrefixCI? (lower (cleanClause clause)) "the beginning of " with
  | some rest => stepClauseMap.get? rest
  | none => none

private abbrev AtomicTriggerResult :=
  TriggerPattern × BatchGrouping × TriggerLimit × Array ZoneKind

@[noinline] private def parseOrdinalCounterPutTrigger? (sl : LowerSlice) (cardName : String) :
    Option AtomicTriggerResult := do
  let restThe ← sl.dropPrefixLow? "the "
  let (ordCtr, onSubj) ← splitFirstCI? restThe " counter is put on "
  let ws := splitWords ordCtr
  if hws : ws.size >= 2 then
    let ord ← parseOrdinalWord? ws[0]
    let kWords := (ws.extract 1 ws.size).toList.map lower
    let (k, consumed) ← CounterKind.ofPrefix kWords
    guard (consumed == kWords.length)
    let (pred, _) ← parseTriggerSubjectPred? onSubj cardName
    return (.putCounters none (some k) pred, .counterThreshold k #[ord], .unlimited, #[.battlefield])
  else none

@[noinline] private def parsePlayerLedCastTrigger?
    (recParse : String → String → Option AtomicTriggerResult)
    (pfx : String) (who : PlayerFilter) (castBody0 cardName : String) :
    Option AtomicTriggerResult := Id.run do
  if let some (cLhs, cRhs) := splitFirstCI? castBody0 " or a spell that targets " then
    let pfxVerb := pfx ++ "cast "
    match recParse (pfxVerb ++ cLhs) cardName,
          recParse (pfxVerb ++ "a spell that targets " ++ cRhs) cardName with
    | some (p1, g1, l1, z1), some (p2, _, _, _) =>
      return some (.or p1 p2, g1, l1, z1)
    | _, _ => pure ()
  let (castBody, manaSymColor?) : String × Option Color :=
    match splitFirstCI? castBody0 " with one or more " with
    | some (preSym, symTail) =>
      if (lower symTail).contains "mana symbol" then
        let col? := (splitWords symTail)[0]?.bind parseColorWord?
        (preSym, col?)
      else (castBody0, none)
    | none => (castBody0, none)
  let (castBody, hasXCost) : String × Bool :=
    match dropSuffixCI? castBody " with {x} in its mana cost" with
    | some pre => (pre, true)
    | none => (castBody, false)
  let cSl := LowerSlice.of castBody
  let cLow := cSl.low
  if cLow == "this spell" || cLow == "this card" || cLow == "this permanent" then
    return some (.castSpell who (.sameAs .this) (hasXInManaCost := hasXCost), .perOccurrence, .unlimited, #[.stack])
  if let some (spellPart, tgtPart0) := cSl.splitFirstLow? " that targets " false then
    let (tgtPart, onlySingle) : String × Bool :=
      match dropPrefixCI? tgtPart0 "only " with
      | some r => (r, true)
      | none => (tgtPart0, false)
    let tgtPartClean :=
      if let some r := dropPrefixCI? tgtPart "a single " then "a " ++ r else tgtPart
    let tLow := lower tgtPartClean
    let recip? : Option RecipientFilter :=
      if tLow == "an opponent or a creature an opponent controls" then
        some (.playerOrObject .opponent { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .opponent] })
      else if let some pf := parsePlayerFilter? tgtPartClean then
        some (.player pf)
      else if let some np := parseNounPhrase tgtPartClean then
        some (.object np.filter)
      else none
    let spellPred? : Option ObjectPred :=
      let spLow := lower spellPart
      if spLow == "a spell" || spLow == "spell" then some .anyObject
      else
        let spCore := (dropSuffixCI? spellPart " spell").getD spellPart
        (parseNounPhrase spCore).map fun np =>
          match np.filter.pred with
          | .isKind .spell => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
          | other => other
    if let (some sp, some recip) := (spellPred?, recip?) then
      return some (.castSpell who sp (targets? := some recip) (manaSymbolColor? := manaSymColor?) (hasXInManaCost := hasXCost) (onlySingleTarget := onlySingle),
        .perOccurrence, .unlimited, #[.battlefield])
  -- `"your/their <ordinal> [<pred>] spell [each turn | during each of your turns | during each opponent's turn]"`
  let turnSplit? : Option (String × Option PlayerFilter) :=
    (cSl.dropSuffixLow? " during each of your turns").map (·, some .you)
    |>.orElse (fun _ => (cSl.dropSuffixLow? " during each opponent's turn").map (·, some .opponent))
    |>.orElse (fun _ => (cSl.dropSuffixLow? " each turn").map (·, none))
    |>.orElse (fun _ => (cSl.dropSuffixLow? " in a turn").map (·, none))
  if let some (coreTurn, duringTurn?) := turnSplit? then
    let afterPoss? := (dropPrefixCI? coreTurn "your ").orElse (fun _ => dropPrefixCI? coreTurn "their ")
    if let some afterPoss := afterPoss? then
      let cws := splitWords afterPoss
      if hcws : cws.size >= 2 then
        if let some ord := parseOrdinalWord? cws[0] then
          let tailW := String.intercalate " " (cws.extract 1 cws.size).toList
          let tailCore := (dropSuffixCI? tailW " spell").getD tailW
          let pred : ObjectPred :=
            if lower tailCore == "spell" || tailCore.isEmpty then .anyObject
            else if lower tailCore == "noncreature" then .not (.hasType .creature)
            else (parseNounPhrase ("a " ++ tailCore)).map (·.filter.pred) |>.getD .anyObject
          return some (.castSpell who pred (nthOfFilter? := some ord) (manaSymbolColor? := manaSymColor?)
            (duringTurnOf? := duringTurn?) (hasXInManaCost := hasXCost),
            .perOccurrence, .unlimited, #[.battlefield])
  if cLow == "a spell using teamwork" then
    return some (.whenCond (.castSpell who .anyObject (manaSymbolColor? := manaSymColor?) (hasXInManaCost := hasXCost))
      (.castPred (.teamworkPaid .triggerSubject)), .perOccurrence, .unlimited, #[.battlefield])
  if cLow == "a spell" then
    return some (.castSpell who .anyObject (manaSymbolColor? := manaSymColor?) (hasXInManaCost := hasXCost), .perOccurrence, .unlimited, #[.battlefield])
  if cLow == "a prepare spell" || cLow == "a prepared spell" then
    return some (.castSpell who .anyObject (mustBePrepared := true) (manaSymbolColor? := manaSymColor?) (hasXInManaCost := hasXCost), .perOccurrence, .unlimited, #[.battlefield])
  let (spellCore0, fromZ?, notFromZ?) : String × Option ZoneKind × Option ZoneKind :=
    match (cSl.dropSuffixLow? " from anywhere other than your hand").orElse
        (fun _ => cSl.dropSuffixLow? " from anywhere other than their hand") with
    | some pre => (pre, none, some .hand)
    | none =>
      match cSl.dropSuffixLow? " from your hand" with
      | some pre => (pre, some .hand, none)
      | none =>
        match cSl.dropSuffixLow? " from a graveyard" with
        | some pre => (pre, some .graveyard, none)
        | none =>
          match cSl.dropSuffixLow? " from exile" with
          | some pre => (pre, some .exile, none)
          | none => (castBody, none, none)
  if lower spellCore0 == "a modal spell" || lower spellCore0 == "modal spell" then
    return some (.castSpell who (.isKind .modalSpell) (fromZone? := fromZ?) (manaSymbolColor? := manaSymColor?) (hasXInManaCost := hasXCost) (notFromZone? := notFromZ?),
      .perOccurrence, .unlimited, #[.battlefield])
  if lower spellCore0 == "a spell" then
    return some (.castSpell who .anyObject (fromZone? := fromZ?) (manaSymbolColor? := manaSymColor?) (hasXInManaCost := hasXCost) (notFromZone? := notFromZ?),
      .perOccurrence, .unlimited, #[.battlefield])
  let spellCore := (dropSuffixCI? spellCore0 " spell").getD spellCore0
  if lower spellCore == "a noncreature" then
    return some (.castSpell who (.not (.hasType .creature)) (fromZone? := fromZ?) (manaSymbolColor? := manaSymColor?) (hasXInManaCost := hasXCost) (notFromZone? := notFromZ?),
      .perOccurrence, .unlimited, #[.battlefield])
  if lower spellCore == "a permanent" || lower spellCore == "permanent" then
    return some (.castSpell who (.isKind .permanentCard) (fromZone? := fromZ?) (manaSymbolColor? := manaSymColor?) (hasXInManaCost := hasXCost) (notFromZone? := notFromZ?),
      .perOccurrence, .unlimited, #[.battlefield])
  if lower spellCore == "an artifact creature or equipment" || lower spellCore == "artifact creature or equipment" then
    let evPred : ObjectPred := .any #[.all #[.hasType .artifact, .hasType .creature], .hasSubtype (.literal .equipment)]
    return some (.castSpell who evPred (fromZone? := fromZ?) (manaSymbolColor? := manaSymColor?) (hasXInManaCost := hasXCost) (notFromZone? := notFromZ?),
      .perOccurrence, .unlimited, #[.battlefield])
  if let some np := parseNounPhrase spellCore then
    let sp := match np.filter.pred with
      | .isKind .spell => .anyObject
      | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
      | other => other
    return some (.castSpell who sp (fromZone? := fromZ?) (manaSymbolColor? := manaSymColor?) (hasXInManaCost := hasXCost) (notFromZone? := notFromZ?),
      .perOccurrence, .unlimited, #[.battlefield])
  return none

@[noinline] private def parsePlayerLedExactTrigger? (who : PlayerFilter) (rLow : String) :
    Option AtomicTriggerResult :=
  match rLow with
  | "draw a card" | "draws a card" =>
    some (.drawCard who, .perOccurrence, .unlimited, #[.battlefield])
  | "draw a card during your turn" | "draws a card during your turn" =>
    some (.whenCond (.drawCard who) .isYourTurn, .perOccurrence, .unlimited, #[.battlefield])
  | "draw a card during their turn" | "draws a card during their turn" =>
    some (.whenCond (.drawCard who) (.playerPred (.triggerPlayer .actor) .isActivePlayer),
      .perOccurrence, .unlimited, #[.battlefield])
  | "draw a card except the first one they draw in each of their draw steps"
  | "draws a card except the first one they draw in each of their draw steps" =>
    some (.drawCard who (exceptFirstDrawStep := true), .perOccurrence, .unlimited, #[.battlefield])
  | "draw your second card each turn" | "draws their second card each turn" =>
    some (.drawCard who, .perOccurrence, .nthEachTurn 2, #[.battlefield])
  | "gain life" | "gains life" =>
    some (.gainLife who, .perOccurrence, .unlimited, #[.battlefield])
  | "gain life for the first time each turn" | "gains life for the first time each turn" =>
    some (.gainLife who, .perOccurrence, .nthEachTurn 1, #[.battlefield])
  | "gain life during their turn" | "gains life during their turn" =>
    some (.whenCond (.gainLife who) (.playerPred (.triggerPlayer .actor) .isActivePlayer),
      .perOccurrence, .unlimited, #[.battlefield])
  | "lose life" | "loses life" =>
    some (.loseLife who, .perOccurrence, .unlimited, #[.battlefield])
  | "discard this card" | "discard this permanent" =>
    some (.discard who (.sameAs .this), .perOccurrence, .unlimited, #[.hand])
  | "cycle this card" | "cycle this permanent" =>
    some (.discard who (.sameAs .this) (mustBeCycle := true), .perOccurrence, .unlimited, #[.hand])
  | "discard a card" | "discards a card" =>
    some (.discard who .anyObject, .perOccurrence, .unlimited, #[.battlefield])
  | "discard one or more cards" | "discards one or more cards" =>
    some (.discard who .anyObject, .oncePerBatch, .unlimited, #[.battlefield])
  | "discard one or more cards at random, select one or more targets at random, choose one or more modes at random, flip one or more coins, or roll one or more dice"
  | "discards one or more cards at random, selects one or more targets at random, chooses one or more modes at random, flips one or more coins, or rolls one or more dice" =>
    some (.playerAction who .randomAction, .perOccurrence, .unlimited, #[.battlefield])
  | "scry" | "scries" =>
    some (.playerAction who .scry, .perOccurrence, .unlimited, #[.battlefield])
  | "surveil" | "surveils" =>
    some (.playerAction who .surveil, .perOccurrence, .unlimited, #[.battlefield])
  | "scry or surveil" | "scries or surveils" =>
    some (.or (.playerAction who .scry) (.playerAction who .surveil),
      .perOccurrence, .unlimited, #[.battlefield])
  | "proliferate" | "proliferates" =>
    some (.playerAction who .proliferate, .perOccurrence, .unlimited, #[.battlefield])
  | "face a dilemma" | "faces a dilemma" =>
    some (.playerAction who .faceDilemma, .perOccurrence, .unlimited, #[.battlefield])
  | "lose the game" | "loses the game" =>
    some (.playerAction who .losesGame, .perOccurrence, .unlimited, #[.battlefield])
  | "activate a loyalty ability" | "activates a loyalty ability" =>
    some (.activateAbility who .anyObject (.loyalty 0), .perOccurrence, .unlimited, #[.battlefield])
  | "activate a power-up ability" | "activates a power-up ability" =>
    some (.activateAbility who .anyObject .powerUp, .perOccurrence, .unlimited, #[.battlefield])
  | "activate an ability with {x} in its activation cost that isn't a mana ability"
  | "activates an ability with {x} in its activation cost that isn't a mana ability" =>
    some (.activateAbility who .anyObject .nonMana true, .perOccurrence, .unlimited, #[.battlefield])
  | "tap a permanent for mana" | "taps a permanent for mana" =>
    some (.activateAbility who .anyObject .manaAbility, .perOccurrence, .unlimited, #[.battlefield])
  | "attack" | "attacks" =>
    some (.attacks (.all #[.hasType .creature, .controlledBy who]),
      .oncePerBatch, .unlimited, #[.battlefield])
  | "play a land" | "plays a land" =>
    some (.playLand who, .perOccurrence, .unlimited, #[.battlefield])
  | _ => none

@[noinline] private def parsePlayerLedDrawDiscardCopyPlayTrigger? (who : PlayerFilter)
    (rSl : LowerSlice) : Option AtomicTriggerResult := Id.run do
  if let some drawStr := (rSl.dropPrefixLow? "draw ").orElse (fun _ => rSl.dropPrefixLow? "draws ") then
    if let some coreTurn := (dropSuffixCI? drawStr " in a turn").orElse (fun _ => dropSuffixCI? drawStr " each turn") then
      if let some afterPoss := (dropPrefixCI? coreTurn "your ").orElse (fun _ => dropPrefixCI? coreTurn "their ") then
        if let some ordStr := dropSuffixCI? afterPoss " card" then
          if let some ord := parseOrdinalWord? ordStr then
            return some (.drawCard who false (some ord), .perOccurrence, .unlimited, #[.battlefield])
  if let some discStr := (rSl.dropPrefixLow? "discard ").orElse (fun _ => rSl.dropPrefixLow? "discards ") then
    let dClean := (dropSuffixCI? discStr " cards").orElse (fun _ => dropSuffixCI? discStr " card") |>.getD discStr
    let (dBody, isBatch) :=
      match dropPrefixCI? dClean "one or more " with
      | some r => (r, true)
      | none => (dClean, false)
    if let some np := parseNounPhrase (dBody ++ " card") then
      let pred := match np.filter.pred with
        | .isKind .card => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
        | other => other
      return some (.discard who pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
  if let some copyBody := (rSl.dropPrefixLow? "copy ").orElse (fun _ => rSl.dropPrefixLow? "copies ") then
    let cCore := (dropSuffixCI? copyBody " spell").getD copyBody
    if lower cCore == "a" || lower copyBody == "a spell" then
      return some (.copySpell who .anyObject, .perOccurrence, .unlimited, #[.battlefield])
    if let some np := parseNounPhrase cCore then
      let sp := match np.filter.pred with
        | .isKind .spell => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
        | other => other
      return some (.copySpell who sp, .perOccurrence, .unlimited, #[.battlefield])
  if let some playStr := (rSl.dropPrefixLow? "play a card from ").orElse
      (fun _ => rSl.dropPrefixLow? "plays a card from ") then
    if let some z := parseZoneKind? playStr then
      let pat := TriggerPattern.or
        (.castSpell who .anyObject (fromZone? := some z))
        (.zoneChange (.hasType .land) (.ofZone z) (.ofZone .battlefield) (some .playLand) (some who))
      return some (pat, .perOccurrence, .unlimited, #[.battlefield])
  return none

@[noinline] private def parsePlayerLedBoardManaTrigger? (who : PlayerFilter)
    (rSl : LowerSlice) (cardName : String) : Option AtomicTriggerResult := Id.run do
  if let some exStr := (rSl.dropPrefixLow? "exert ").orElse (fun _ => rSl.dropPrefixLow? "exerts ") then
    if let some (pred, isBatch) := parseTriggerSubjectPred? exStr cardName then
      return some (.exerts pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
  if let some sacStr := (rSl.dropPrefixLow? "sacrifice ").orElse (fun _ => rSl.dropPrefixLow? "sacrifices ") then
    if let some (pred, isBatch) := parseTriggerSubjectPred? sacStr cardName then
      return some (.sacrifice who pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
  if let some tokStr := (rSl.dropPrefixLow? "create ").orElse (fun _ => rSl.dropPrefixLow? "creates ") then
    let tokCore := ((dropSuffixCI? tokStr " tokens").orElse fun _ => dropSuffixCI? tokStr " token") |>.getD tokStr
    if let some (pred, isBatch) := parseTriggerSubjectPred? tokCore cardName then
      return some (.createTokens who pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
  if let some tapBody := (rSl.dropPrefixLow? "tap ").orElse (fun _ => rSl.dropPrefixLow? "taps ") then
    if let some permStr := dropSuffixCI? tapBody " for mana" then
      if let some (pred, _) := parseTriggerSubjectPred? permStr cardName then
        let fullPred :=
          if (lower permStr).contains "control" || who == .any || pred == .sameAs .attachedHost then pred
          else ObjectPred.andAll #[pred, .controlledBy who]
        return some (.activateAbility who fullPred (.tappedForMana none), .perOccurrence, .unlimited, #[.battlefield])
    if let some (permStr, symStr) := splitFirstCI? tapBody " for " then
      if let some mt := parseSingleManaType? symStr then
        let permLow := lower permStr
        if permLow == "a permanent" || permLow == "any permanent" then
          return some (.activateAbility who .anyObject (.tappedForMana (some mt)),
            .perOccurrence, .unlimited, #[.battlefield])
        if let some (pred, _) := parseTriggerSubjectPred? permStr cardName then
          let fullPred :=
            if permLow.contains "control" || who == .any || pred == .sameAs .attachedHost then pred
            else ObjectPred.andAll #[pred, .controlledBy who]
          return some (.activateAbility who fullPred (.tappedForMana (some mt)),
            .perOccurrence, .unlimited, #[.battlefield])
  if let some srcStr := (rSl.dropPrefixLow? "activate a mana ability of ").orElse
      (fun _ => rSl.dropPrefixLow? "activates a mana ability of ") then
    if let some (pred, _) := parseTriggerSubjectPred? srcStr cardName then
      return some (.activateAbility who pred .manaAbility, .perOccurrence, .unlimited, #[.battlefield])
  if let some srcStr := (rSl.dropPrefixLow? "activate an ability of ").orElse
      (fun _ => rSl.dropPrefixLow? "activates an ability of ") then
    if let some (pred, _) := parseTriggerSubjectPred? srcStr cardName then
      return some (.activateAbility who pred .any, .perOccurrence, .unlimited, #[.battlefield])
  return none

@[noinline] private def parsePlayerLedAttackCounterTrigger? (who : PlayerFilter)
    (rSl : LowerSlice) (cardName : String) : Option AtomicTriggerResult := Id.run do
  if let some atkRest0 := (rSl.dropPrefixLow? "attack with ").orElse (fun _ => rSl.dropPrefixLow? "attacks with ") then
    let (atkRest, firstTimeLimit) : String × TriggerLimit :=
      match dropSuffixCI? atkRest0 " for the first time each turn" with
      | some pre => (pre, .onceEachTurn)
      | none => (atkRest0, .unlimited)
    if let some exactRest := dropPrefixCI? atkRest "exactly " then
      let ws := splitWords exactRest
      if hws : ws.size >= 2 then
        if let some k := parseNatWord? ws[0] then
          let nounRest := String.intercalate " " (ws.extract 1 ws.size).toList
          if lower nounRest == "creature" || lower nounRest == "creatures" then
            return some (.attacks (.all #[.hasType .creature, .controlledBy who]) .any false 1 none false (some k),
              .oncePerBatch, firstTimeLimit, #[.battlefield])
    if let some (_, powPart) := splitFirstCI? atkRest " with total power " then
      if let some nStr := dropSuffixCI? powPart " or greater" then
        if let some n := parseNatWord? nStr then
          return some (.attacks (.all #[.hasType .creature, .controlledBy who]) .any false 1 (some (Int.ofNat n)),
            .oncePerBatch, firstTimeLimit, #[.battlefield])
    let (atkRest1, minN) : String × Nat :=
      match splitFirstCI? atkRest " or more " with
      | some (nStr, restS) =>
        match parseNatWord? nStr with
        | some n => (restS, n)
        | none => (atkRest, 1)
      | none => (atkRest, 1)
    if let some (pred, _) := parseTriggerSubjectPred? atkRest1 cardName then
      let fullPred :=
        if pred == .all #[.isCommander, .ownedBy .you] then pred
        else
          match pred with
          | .all ps => .all (ps.push (.controlledBy who))
          | p => .all #[p, .controlledBy who]
      return some (.attacks fullPred .any false minN, .oncePerBatch, firstTimeLimit, #[.battlefield])
  if let some atkTgtRest := (rSl.dropPrefixLow? "attack ").orElse (fun _ => rSl.dropPrefixLow? "attacks ") then
    if let some (tgtStr, withRest) := splitFirstCI? atkTgtRest " with " then
      if let some tgtPf := parsePlayerFilter? tgtStr then
        let (restS, minN) : String × Nat :=
          match splitFirstCI? withRest " or more " with
          | some (nStr, rs) =>
            match parseNatWord? nStr with
            | some n => (rs, n)
            | none => (withRest, 1)
          | none => (withRest, 1)
        if let some (pred, _) := parseTriggerSubjectPred? restS cardName then
          let fullPred := match pred with
            | .all ps => .all (ps.push (.controlledBy who))
            | p => .all #[p, .controlledBy who]
          return some (.attacks fullPred (.player tgtPf) false minN, .perPlayerInBatch, .unlimited, #[.battlefield])
    if let some tgtPf := parsePlayerFilter? atkTgtRest then
      return some (.attacks (.all #[.hasType .creature, .controlledBy who]) (.player tgtPf),
        .perPlayerInBatch, .unlimited, #[.battlefield])
  if let some putRest := (rSl.dropPrefixLow? "put ").orElse (fun _ => rSl.dropPrefixLow? "puts ") then
    if let some (ctrPart, subjPart) := splitFirstCI? putRest " on " then
      let ctrLow := lower ctrPart
      let isBatch := ctrLow.startsWith "one or more "
      let ctrWords := (splitWords ctrLow).toList
      let strippedWords :=
        match ctrWords with
        | "one" :: "or" :: "more" :: ws => ws
        | "a" :: ws | "an" :: ws => ws
        | ws => ws
      let kind? : Option CounterKind := (CounterKind.ofPrefix strippedWords).map (·.1)
      if let some (pred, subjBatch) := parseTriggerSubjectPred? subjPart cardName then
        return some (.putCounters (some who) kind? pred, if isBatch || subjBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
  return none

@[noinline] private def parsePlayerLedVerbTrigger? (who : PlayerFilter)
    (rSl : LowerSlice) (cardName : String) : Option AtomicTriggerResult :=
  (parsePlayerLedDrawDiscardCopyPlayTrigger? who rSl).orElse fun _ =>
  (parsePlayerLedBoardManaTrigger? who rSl cardName).orElse fun _ =>
  parsePlayerLedAttackCounterTrigger? who rSl cardName

@[noinline] private def parsePlayerLedTrigger?
    (recParse : String → String → Option AtomicTriggerResult)
    (sl : LowerSlice) (cardName : String) : Option AtomicTriggerResult := Id.run do
  let playerPrefixes : List (String × PlayerFilter) := [
    ("you ", .you),
    ("an opponent ", .opponent),
    ("any opponent ", .opponent),
    ("a player ", .any),
    ("any player ", .any),
    ("enchanted player ", .ofExpr .enchantedPlayer)
  ]
  for (pfx, who) in playerPrefixes do
    if let some rest := sl.dropPrefixLow? pfx then
      let rSl := LowerSlice.of rest
      if let some (lhsV, rhsV) := (rSl.splitFirstLow? " or activates " false).orElse
          (fun _ => rSl.splitFirstLow? " or activate " false) then
        match recParse (pfx ++ lhsV) cardName,
              recParse (pfx ++ "activates " ++ rhsV) cardName with
        | some (p1, g1, l1, z1), some (p2, g2, l2, z2) =>
          if g1 == g2 && l1 == l2 && z1 == z2 then
            return some (.or p1 p2, g1, l1, z1)
        | _, _ => pure ()
      if let some ccBody := (rSl.dropPrefixLow? "cast or copy ").orElse
          (fun _ => rSl.dropPrefixLow? "casts or copies ") then
        match parsePlayerLedCastTrigger? recParse pfx who ccBody cardName,
              parsePlayerLedVerbTrigger? who (LowerSlice.of ("copy " ++ ccBody)) cardName with
        | some (p1, g1, l1, z1), some (p2, _, _, _) =>
          return some (.or p1 p2, g1, l1, z1)
        | _, _ => pure ()
      if let some castBody0 := (rSl.dropPrefixLow? "cast ").orElse (fun _ => rSl.dropPrefixLow? "casts ") then
        if let some res := parsePlayerLedCastTrigger? recParse pfx who castBody0 cardName then
          return some res
      if let some res := parsePlayerLedExactTrigger? who rSl.low then
        return some res
      if let some res := parsePlayerLedVerbTrigger? who rSl cardName then
        return some res
  -- Filtered player-led triggers (`"an opponent who controls <np> draws a card / gains life ..."`)
  let filteredPrefixes : List (String × PlayerRelation) := [
    ("an opponent who controls ", .opponent),
    ("any opponent who controls ", .opponent),
    ("a player who controls ", .anyPlayer),
    ("any player who controls ", .anyPlayer)
  ]
  for (fpfx, rel) in filteredPrefixes do
    if let some rest := sl.dropPrefixLow? fpfx then
      let rSl := LowerSlice.of rest
      for verbSep in #[" draws ", " draw ", " gains ", " gain ", " loses ", " lose ", " casts ", " cast "] do
        if let some (ctrlPart, afterVerb) := rSl.splitFirstLow? verbSep false then
          if let some np := parseNounPhrase ctrlPart then
            let who : PlayerFilter := { relation := rel, pred := .controls np.filter (.const 1) }
            let verbClause := (verbSep.trimAscii.copy ++ " " ++ afterVerb).trimAscii.copy
            let vSl := LowerSlice.of verbClause
            if let some res := parsePlayerLedExactTrigger? who vSl.low then
              return some res
            if let some res := parsePlayerLedVerbTrigger? who vSl cardName then
              return some res
  return none

@[noinline] private def parsePassiveCounterAndDamageTrigger?
    (s : String) (sl : LowerSlice) (cardName : String) : Option AtomicTriggerResult := Id.run do
  -- Passive counter placement (`"one or more <kind> counters are put on <subj>"`)
  if let some (ctrPart, subjRest0) := (sl.splitFirstLow? " are put on " false).orElse
      (fun _ => sl.splitFirstLow? " is put on " false) then
    let (subjPart, patLim) : String × TriggerLimit :=
      match dropSuffixCI? subjRest0 " for the first time each turn" with
      | some pre => (pre, .onceEachTurn)
      | none => (subjRest0, .unlimited)
    let ctrLow := lower ctrPart
    let isBatch := ctrLow.startsWith "one or more "
    let ctrWords := (splitWords ctrLow).toList
    let strippedWords :=
      match ctrWords with
      | "one" :: "or" :: "more" :: ws => ws
      | "a" :: ws | "an" :: ws => ws
      | ws => ws
    let kind? : Option CounterKind := (CounterKind.ofPrefix strippedWords).map (·.1)
    if ctrLow.contains "counter" then
      if let some (pred, subjBatch) := parseTriggerSubjectPred? subjPart cardName then
        return some (.putCounters none kind? pred, if isBatch || subjBatch then .oncePerBatch else .perOccurrence, patLim, #[.battlefield])

  -- Player/permanent dealt damage
  let (sNoFirst, dmgLim) : String × TriggerLimit :=
    match sl.dropSuffixLow? " for the first time each turn" with
    | some pre => (pre, .onceEachTurn)
    | none => (s, .unlimited)
  let sNoFirstSl := LowerSlice.of sNoFirst
  let (sNoTurn, duringYourTurn) : String × Bool :=
    match sNoFirstSl.dropSuffixLow? " during your turn" with
    | some pre => (pre, true)
    | none => (sNoFirst, false)
  let sNoTurnSl := LowerSlice.of sNoTurn
  for (dmgSfx, combatOnly, noncombatOnly) in [
      (" is dealt combat damage", true, false),
      (" are dealt combat damage", true, false),
      (" is dealt noncombat damage", false, true),
      (" are dealt noncombat damage", false, true),
      (" is dealt damage", false, false),
      (" are dealt damage", false, false)
    ] do
    if let some whoStr := sNoTurnSl.dropSuffixLow? dmgSfx then
      let wLow := lower whoStr
      if wLow == "one or more opponents" || wLow == "one or more of your opponents" then
        return some (.damageDealt .anyObject (.player .opponent) combatOnly noncombatOnly duringYourTurn,
          .oncePerBatch, dmgLim, #[.battlefield])
      if let some pf := parsePlayerFilter? whoStr then
        return some (.damageDealt .anyObject (.player pf) combatOnly noncombatOnly duringYourTurn,
          .perOccurrence, dmgLim, #[.battlefield])
      if let some (pred, isBatch) := parseTriggerSubjectPred? whoStr cardName then
        let grp :=
          if isBatch || pred == .sameAs .this then BatchGrouping.oncePerBatch
          else if !combatOnly && !noncombatOnly then .perSourceInBatch
          else .perOccurrence
        return some (.damageDealt .anyObject (.object { zones := .battlefield, pred }) combatOnly noncombatOnly duringYourTurn,
          grp, dmgLim, #[.battlefield])

  -- Subject deals damage
  for (sfx, recip, combatOnly, noncombatOnly, forceOnceBatch) in [
      (" deals combat damage to a player or planeswalker",
        RecipientFilter.playerOrObject .any { zones := .battlefield, pred := .hasType .planeswalker }, true, false, false),
      (" deal combat damage to a player or planeswalker",
        RecipientFilter.playerOrObject .any { zones := .battlefield, pred := .hasType .planeswalker }, true, false, false),
      (" deals combat damage to a player or battle",
        RecipientFilter.playerOrObject .any { zones := .battlefield, pred := .hasType .battle }, true, false, false),
      (" deal combat damage to a player or battle",
        RecipientFilter.playerOrObject .any { zones := .battlefield, pred := .hasType .battle }, true, false, false),
      (" deals noncombat damage to one or more of your opponents", RecipientFilter.player .opponent, false, true, true),
      (" deal noncombat damage to one or more of your opponents", RecipientFilter.player .opponent, false, true, true),
      (" deals noncombat damage to your opponents", RecipientFilter.player .opponent, false, true, true),
      (" deal noncombat damage to your opponents", RecipientFilter.player .opponent, false, true, true),
      (" deals noncombat damage to an opponent", RecipientFilter.player .opponent, false, true, false),
      (" deal noncombat damage to an opponent", RecipientFilter.player .opponent, false, true, false),
      (" deals noncombat damage to a player", RecipientFilter.player .any, false, true, false),
      (" deal noncombat damage to a player", RecipientFilter.player .any, false, true, false),
      (" deals noncombat damage to you", RecipientFilter.player .you, false, true, false),
      (" deal noncombat damage to you", RecipientFilter.player .you, false, true, false),
      (" deals combat damage to one of your opponents", RecipientFilter.player .opponent, true, false, false),
      (" deal combat damage to one of your opponents", RecipientFilter.player .opponent, true, false, false),
      (" deals combat damage to your opponents", RecipientFilter.player .opponent, true, false, true),
      (" deal combat damage to your opponents", RecipientFilter.player .opponent, true, false, true),
      (" deals damage to your opponents", RecipientFilter.player .opponent, false, false, true),
      (" deal damage to your opponents", RecipientFilter.player .opponent, false, false, true),
      (" deals combat damage to an opponent", RecipientFilter.player .opponent, true, false, false),
      (" deal combat damage to an opponent", RecipientFilter.player .opponent, true, false, false),
      (" deals combat damage to you", RecipientFilter.player .you, true, false, false),
      (" deal combat damage to you", RecipientFilter.player .you, true, false, false),
      (" deals combat damage to a player", RecipientFilter.player .any, true, false, false),
      (" deal combat damage to a player", RecipientFilter.player .any, true, false, false),
      (" deals damage to an opponent", RecipientFilter.player .opponent, false, false, false),
      (" deal damage to an opponent", RecipientFilter.player .opponent, false, false, false),
      (" deals damage to you", RecipientFilter.player .you, false, false, false),
      (" deal damage to you", RecipientFilter.player .you, false, false, false),
      (" deals damage to a player", RecipientFilter.player .any, false, false, false),
      (" deal damage to a player", RecipientFilter.player .any, false, false, false),
      (" deals damage to a creature",
        RecipientFilter.object { zones := .battlefield, pred := .hasType .creature }, false, false, false),
      (" deal damage to a creature",
        RecipientFilter.object { zones := .battlefield, pred := .hasType .creature }, false, false, false)
    ] do
    if let some subjStr := sNoTurnSl.dropSuffixLow? sfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        let grp :=
          if forceOnceBatch then BatchGrouping.oncePerBatch
          else if isBatch then (if recip == .player .you then BatchGrouping.oncePerBatch else .perPlayerInBatch)
          else .perOccurrence
        return some (.damageDealt pred recip combatOnly noncombatOnly duringYourTurn, grp, dmgLim, #[.battlefield])

  -- Sahir: `"<subj> deals exactly <N> damage to <pf>"`
  for (mid, combatOnly) in [
      (" deals exactly ", false), (" deal exactly ", false)
    ] do
    if let some (subjStr, rest) := sl.splitFirstLow? mid false then
      let (amtPart?, recipStr?) :=
        match splitFirstCI? rest " combat damage to " with
        | some (a, r) => (some (a, true), some r)
        | none =>
          match splitFirstCI? rest " damage to " with
          | some (a, r) => (some (a, combatOnly), some r)
          | none => (none, none)
      if let (some (nStr, isCombat), some recipStr) := (amtPart?, recipStr?) then
        if let some n := parseNatWord? nStr then
          if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
            if let some pf := parsePlayerFilter? recipStr then
              let grp := if isBatch then BatchGrouping.oncePerBatch else .perOccurrence
              return some (.damageDealt pred (.player pf) isCombat false duringYourTurn (some n),
                grp, .unlimited, #[.battlefield])

  -- Sahir: `"a spell or ability <ctrl> causes <who> to lose [exactly <N>] life"`
  if let some rest := sl.dropPrefixLow? "a spell or ability " then
    if let some (ctrlStr, afterCauses) := splitFirstCI? rest " causes " then
      let ctrl? : Option PlayerFilter :=
        match lower (cleanClause ctrlStr) with
        | "you control" => some .you
        | "an opponent controls" => some .opponent
        | "a player controls" => some .any
        | _ => none
      if let some ctrl := ctrl? then
        if let some (whoStr, loseStr) := splitFirstCI? afterCauses " to lose " then
          if let some who := parsePlayerFilter? whoStr then
            let lLow := lower (cleanClause loseStr)
            if lLow == "life" then
              return some (.loseLife who none (some ctrl), .perOccurrence, .unlimited, #[.battlefield])
            else if let some restEx := dropPrefixCI? lLow "exactly " then
              if let some nStr := dropSuffixCI? restEx " life" then
                if let some n := parseNatWord? nStr then
                  return some (.loseLife who (some n) (some ctrl), .perOccurrence, .unlimited, #[.battlefield])

  -- Miss Highwater: generalized `"<subj> deals [combat] damage to <filtered player>"`
  for (mid, combatOnly) in [
      (" deals combat damage to ", true), (" deal combat damage to ", true),
      (" deals damage to ", false), (" deal damage to ", false)
    ] do
    if let some (subjStr, recipStr) := sl.splitFirstLow? mid false then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        if let some pf := parsePlayerFilter? recipStr then
          let grp := if isBatch then (if pf == .you then BatchGrouping.oncePerBatch else .perPlayerInBatch) else .perOccurrence
          return some (.damageDealt pred (.player pf) combatOnly false duringYourTurn, grp, .unlimited, #[.battlefield])

  -- Matoc: `"<subj> deals damage"` (combined with `"if at least one permanent or player was dealt exactly N of that damage"`)
  for (sfx, combatOnly) in [
      (" deals combat damage", true), (" deal combat damage", true),
      (" deals damage", false), (" deal damage", false)
    ] do
    if let some subjStr := sl.dropSuffixLow? sfx then
      if let some (pred, _) := parseTriggerSubjectPred? subjStr cardName then
        return some (.damageDealt pred .any combatOnly false duringYourTurn none, .perSourceInBatch, .unlimited, #[.battlefield])
  return none

@[noinline] private def parseCombatAndTargetTrigger?
    (sl : LowerSlice) (cardName : String) : Option AtomicTriggerResult := Id.run do
  -- `"<subj> blocks <blockedObj>"`
  if let some (blkStr, tgtStr) := (sl.splitFirstLow? " blocks " false).orElse
      (fun _ => sl.splitFirstLow? " block " false) then
    match parseTriggerSubjectPred? blkStr cardName, parseObjectExpr? tgtStr with
    | some (pred, isBatch), some blockedObj =>
      let fullPred := ObjectPred.andAll #[pred, .combatRole (.blockingObject blockedObj)]
      return some (.blocks fullPred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
    | _, _ => pure ()

  -- Battalion (`<self> and at least N other creatures attack`)
  if let some (lhsSelf, restAtLeast) := sl.splitFirstLow? " and at least " false then
    if isSelfObjectPhrase lhsSelf then
      if let some nStr := (dropSuffixCI? restAtLeast " other creatures attack").orElse
          (fun _ => dropSuffixCI? restAtLeast " other creature attack") then
        if let some n := parseNatWord? nStr then
          return some (.attacks (.all #[.hasType .creature, .controlledBy .you]) .any false (n + 1) none true none,
            .oncePerBatch, .unlimited, #[.battlefield])

  -- Unblocked attackers (`<subj> attack[s] [<tgt>] and aren't/isn't blocked`)
  for (unbSfx, mkUnb) in [
      (" attack you and aren't blocked", fun p => TriggerPattern.attackersUnblocked p (.player .you)),
      (" attacks you and isn't blocked", fun p => TriggerPattern.attackersUnblocked p (.player .you)),
      (" attack a player and aren't blocked", fun p => TriggerPattern.attackersUnblocked p (.player .any)),
      (" attacks a player and isn't blocked", fun p => TriggerPattern.attackersUnblocked p (.player .any)),
      (" attack an opponent and aren't blocked", fun p => TriggerPattern.attackersUnblocked p (.player .opponent)),
      (" attacks an opponent and isn't blocked", fun p => TriggerPattern.attackersUnblocked p (.player .opponent)),
      (" attack and aren't blocked", fun p => TriggerPattern.attackersUnblocked p .any),
      (" attacks and isn't blocked", fun p => TriggerPattern.attackersUnblocked p .any)
    ] do
    if let some subjStr := sl.dropSuffixLow? unbSfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (mkUnb pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])

  -- Connive triggers (`<subj> connives`)
  for connSfx in #[" connives", " connive"] do
    if let some subjStr := sl.dropSuffixLow? connSfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (.connives pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])

  -- Combat declarations (optional trailing `"for the first time each turn"`)
  let (combatSl, atkFirstTimeLim) : LowerSlice × TriggerLimit :=
    match sl.dropSuffixLow? " for the first time each turn" with
    | some pre => (LowerSlice.of pre, .onceEachTurn)
    | none => (sl, .unlimited)
  for (sfx, mkPat) in [
      (" attacks a player alone", fun p n => TriggerPattern.attacks p (.player .any) (alone := true) (minAttackers := n)),
      (" attacks alone", fun p n => TriggerPattern.attacks p .any (alone := true) (minAttackers := n)),
      (" attacks you or a planeswalker you control", fun p n => TriggerPattern.attacks p (.playerOrPlaneswalker .you) (minAttackers := n)),
      (" attack you or a planeswalker you control", fun p n => TriggerPattern.attacks p (.playerOrPlaneswalker .you) (minAttackers := n)),
      (" attacks you", fun p n => TriggerPattern.attacks p (.player .you) (minAttackers := n)),
      (" attack you", fun p n => TriggerPattern.attacks p (.player .you) (minAttackers := n)),
      (" attacks one of your opponents", fun p n => TriggerPattern.attacks p (.player .opponent) (minAttackers := n)),
      (" attack one of your opponents", fun p n => TriggerPattern.attacks p (.player .opponent) (minAttackers := n)),
      (" attacks an opponent", fun p n => TriggerPattern.attacks p (.player .opponent) (minAttackers := n)),
      (" attack an opponent", fun p n => TriggerPattern.attacks p (.player .opponent) (minAttackers := n)),
      (" attacks a player", fun p n => TriggerPattern.attacks p (.player .any) (minAttackers := n)),
      (" attack a player", fun p n => TriggerPattern.attacks p (.player .any) (minAttackers := n)),
      (" attacks", fun p n => TriggerPattern.attacks p (minAttackers := n)),
      (" attack", fun p n => TriggerPattern.attacks p (minAttackers := n)),
      (" blocks", fun p _ => TriggerPattern.blocks p),
      (" block", fun p _ => TriggerPattern.blocks p),
      (" becomes blocked", fun p _ => TriggerPattern.becomesBlocked p)
    ] do
    if let some subjStr0 := combatSl.dropSuffixLow? sfx then
      let (subjStr, minN, forceBatch) : String × Nat × Bool :=
        match splitFirstCI? subjStr0 " or more " with
        | some (nStr, restS) =>
          match parseNatWord? nStr with
          | some n => (restS, n, true)
          | none => (subjStr0, 1, false)
        | none => (subjStr0, 1, false)
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        let pat := mkPat pred minN
        let grp :=
          if isBatch || forceBatch then
            match pat with
            | .attacks _ (.player _) .. => BatchGrouping.perPlayerInBatch
            | _ => .oncePerBatch
          else .perOccurrence
        return some (pat, grp, atkFirstTimeLim, #[.battlefield])

  -- Generalized `"<subj> attacks <filtered player>"` (Namor, Okoye)
  for mid in #[" attacks ", " attack "] do
    if let some (subjStr, tgtStr) := sl.splitFirstLow? mid false then
      match parseTriggerSubjectPred? subjStr cardName, parsePlayerFilter? tgtStr with
      | some (pred, isBatch), some tgtPf =>
        let grp := if isBatch then BatchGrouping.perPlayerInBatch else .perOccurrence
        return some (.attacks pred (.player tgtPf), grp, .unlimited, #[.battlefield])
      | _, _ => pure ()

  -- Targeting (`"<subj> becomes the target of ..."`)
  for (sfx, byCtrl, srcKind) in [
      (" becomes the target of a spell or ability an opponent controls", PlayerFilter.opponent, TargetingSourceKind.spellOrAbility),
      (" becomes the target of an ability you control", PlayerFilter.you, TargetingSourceKind.ability),
      (" becomes the target of a spell you control", PlayerFilter.you, TargetingSourceKind.spell),
      (" becomes the target of a spell or ability", PlayerFilter.any, TargetingSourceKind.spellOrAbility),
      (" becomes the target of a spell", PlayerFilter.any, TargetingSourceKind.spell)
    ] do
    if let some subjStr := sl.dropSuffixLow? sfx then
      if lower subjStr == "a player or permanent" then
        return some (.becomesTarget .playerOrPermanent byCtrl srcKind, .perOccurrence, .unlimited, #[.battlefield])
      if let some (pred, _) := parseTriggerSubjectPred? subjStr cardName then
        return some (.becomesTarget (.object pred) byCtrl srcKind, .perOccurrence, .unlimited, #[.battlefield])
  return none

@[noinline] private def parseTapAndZoneTrigger?
    (sl : LowerSlice) (cardName : String) : Option AtomicTriggerResult := Id.run do
  -- Tap / untap / phase out / unattach (CR 603.2e / 603.10b–c)
  if let some subjStr := sl.dropSuffixLow? " becomes tapped to pay a teamwork cost" then
    if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
      return some (.becomesTapped pred false false (some .teamwork), if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
  for (sfx, mkPat) in [
      (" becomes tapped during your turn", fun p => TriggerPattern.becomesTapped p true),
      (" become tapped during your turn", fun p => TriggerPattern.becomesTapped p true),
      (" becomes tapped", fun p => TriggerPattern.becomesTapped p),
      (" become tapped", fun p => TriggerPattern.becomesTapped p),
      (" becomes untapped", fun p => TriggerPattern.becomesUntapped p),
      (" become untapped", fun p => TriggerPattern.becomesUntapped p),
      (" phases out", fun p => TriggerPattern.phasesOut p),
      (" phase out", fun p => TriggerPattern.phasesOut p),
      (" becomes unattached", fun p => TriggerPattern.becomesUnattached p)
    ] do
    if let some subjStr := sl.dropSuffixLow? sfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        return some (mkPat pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])

  -- `"<subj> enters during <step/phase>"`
  if let some (subjStr, duringRest) := (sl.splitFirstLow? " enters during " false).orElse
      (fun _ => (sl.splitFirstLow? " enters the battlefield during " false).orElse
        (fun _ => (sl.splitFirstLow? " enter during " false).orElse
          (fun _ => sl.splitFirstLow? " enter the battlefield during " false))) then
    let spStr := (dropPrefixCI? duringRest "the ").getD duringRest
    match parseTriggerSubjectPred? subjStr cardName, parseStepOrPhase? spStr with
    | some (pred, isBatch), some (.step st) =>
      return some (.whenCond (.permanentEnters pred) (.duringStep st), if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
    | some (pred, isBatch), some (.phase ph) =>
      return some (.whenCond (.permanentEnters pred) (.duringPhase ph), if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])
    | _, _ => pure ()

  -- Zone changes (CR 603.6a, 603.6c, 603.10a, 700.4)
  for (sfx, mkPat) in [
      (" enters untapped", fun p => TriggerPattern.whenCond (.permanentEnters p) (.forAll .this (.tapped false))),
      (" enters the battlefield untapped", fun p => TriggerPattern.whenCond (.permanentEnters p) (.forAll .this (.tapped false))),
      (" enters the battlefield", fun p => TriggerPattern.permanentEnters p),
      (" enter the battlefield", fun p => TriggerPattern.permanentEnters p),
      (" enters", fun p => TriggerPattern.permanentEnters p),
      (" enter", fun p => TriggerPattern.permanentEnters p),
      (" dies during your turn", fun p => TriggerPattern.whenCond (.permanentDies p) .isYourTurn),
      (" die during your turn", fun p => TriggerPattern.whenCond (.permanentDies p) .isYourTurn),
      (" dies", fun p => TriggerPattern.permanentDies p),
      (" die", fun p => TriggerPattern.permanentDies p),
      (" leaves the battlefield without dying", fun p => TriggerPattern.zoneChange p .battlefield (.notIn .graveyard)),
      (" leave the battlefield without dying", fun p => TriggerPattern.zoneChange p .battlefield (.notIn .graveyard)),
      (" is exiled from the battlefield", fun p => TriggerPattern.zoneChange p .battlefield .exile),
      (" are exiled from the battlefield", fun p => TriggerPattern.zoneChange p .battlefield .exile),
      (" leaves the battlefield", fun p => TriggerPattern.permanentLeaves p),
      (" leave the battlefield", fun p => TriggerPattern.permanentLeaves p),
      (" leaves your graveyard", fun p => TriggerPattern.zoneChange p (.inZones .yourGraveyard) (.notIn .graveyard)),
      (" leave your graveyard", fun p => TriggerPattern.zoneChange p (.inZones .yourGraveyard) (.notIn .graveyard)),
      (" leaves a graveyard", fun p => TriggerPattern.zoneChange p (.inZones .anyGraveyard) (.notIn .graveyard)),
      (" leave a graveyard", fun p => TriggerPattern.zoneChange p (.inZones .anyGraveyard) (.notIn .graveyard)),
      (" is put into your graveyard from the battlefield",
        fun p => TriggerPattern.zoneChange p (.inZones .battlefield) (.inZones .yourGraveyard)),
      (" are put into your graveyard from the battlefield",
        fun p => TriggerPattern.zoneChange p (.inZones .battlefield) (.inZones .yourGraveyard)),
      (" is put into your graveyard from anywhere other than the battlefield",
        fun p => TriggerPattern.zoneChange p (.notIn .battlefield) (.inZones .yourGraveyard)),
      (" are put into your graveyard from anywhere other than the battlefield",
        fun p => TriggerPattern.zoneChange p (.notIn .battlefield) (.inZones .yourGraveyard)),
      (" is put into an opponent's graveyard from the battlefield",
        fun p => TriggerPattern.zoneChange p (.inZones .battlefield) (.inZones { zones := #[.graveyard], owner := .matching .opponent })),
      (" are put into an opponent's graveyard from the battlefield",
        fun p => TriggerPattern.zoneChange p (.inZones .battlefield) (.inZones { zones := #[.graveyard], owner := .matching .opponent })),
      (" is put into a graveyard from the battlefield", fun p => TriggerPattern.permanentDies p),
      (" are put into a graveyard from the battlefield", fun p => TriggerPattern.permanentDies p),
      (" is put into your graveyard from your library",
        fun p => TriggerPattern.zoneChange p (.inZones .yourLibrary) (.inZones .yourGraveyard)),
      (" are put into your graveyard from your library",
        fun p => TriggerPattern.zoneChange p (.inZones .yourLibrary) (.inZones .yourGraveyard)),
      (" is put into your graveyard from anywhere",
        fun p => TriggerPattern.zoneChange p .any (.inZones .yourGraveyard)),
      (" are put into your graveyard from anywhere",
        fun p => TriggerPattern.zoneChange p .any (.inZones .yourGraveyard)),
      (" is put into a graveyard from anywhere",
        fun p => TriggerPattern.zoneChange p .any (.inZones .anyGraveyard)),
      (" are put into a graveyard from anywhere",
        fun p => TriggerPattern.zoneChange p .any (.inZones .anyGraveyard)),
      (" is returned to its owner's hand",
        fun p => TriggerPattern.zoneChange p (.inZones .battlefield)
          (.inZones { zones := #[.hand], owner := .any }))
    ] do
    if let some subjStr := sl.dropSuffixLow? sfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        let zones : Array ZoneKind :=
          if (sfx.contains "from your library" || sfx.contains "from anywhere") && pred == .sameAs .this then
            #[.graveyard]
          else #[.battlefield]
        return some (mkPat pred, if isBatch then .oncePerBatch else .perOccurrence, .unlimited, zones)

  -- Passive tap-for-mana trigger (`"enchanted land is tapped for mana"`, Wild Growth)
  if let some subjStr := sl.dropSuffixLow? " is tapped for mana" then
    if let some (pred, _) := parseTriggerSubjectPred? subjStr cardName then
      return some (.activateAbility .any pred (.tappedForMana none), .perOccurrence, .unlimited, #[.battlefield])

  -- Champion trigger (`"a <pred> is championed with this creature"`, CR 702.72c)
  if let some (subjStr, withPart) := sl.splitFirstLow? " is championed with " false then
    if isSelfObjectPhrase withPart then
      if let some (pred, _) := parseTriggerSubjectPred? subjStr cardName then
        return some (.championed pred, .perOccurrence, .unlimited, #[.battlefield])

  -- Vanishing last-counter-removed trigger (`"the last <kind> counter is removed from this permanent"`, CR 702.63a)
  if let some restLast := sl.dropPrefixLow? "the last " then
    if let some (kindStr, fromPart) := splitFirstCI? restLast " counter is removed from " then
      let kWords := (splitWords kindStr).toList.map lower
      if let some (k, consumed) := CounterKind.ofPrefix kWords then
        if consumed == kWords.length && isSelfObjectPhrase fromPart then
          return some (.lastCounterRemoved k (.sameAs .this), .perOccurrence, .unlimited, #[.battlefield])

  -- Countered spell (CR 603.10e / 113.6)
  if let some spellStr := sl.dropSuffixLow? " is countered" then
    if let some (pred, _) := parseTriggerSubjectPred? spellStr cardName then
      let isSelf : Bool :=
        pred == .sameAs .this ||
          match pred with
          | .all ps => ps.contains (.sameAs .this)
          | _ => false
      let zones : Array ZoneKind := if isSelf then #[.stack] else #[.battlefield]
      return some (.spellCountered pred, .perOccurrence, .unlimited, zones)
  return none

private partial def parseAtomicTriggerEvent? (clause : String) (cardName : String) :
    Option AtomicTriggerResult := Id.run do
  let s := cleanClause (replaceCardNameOutsideQuotes clause cardName "this permanent")
  let sl := LowerSlice.of s
  let l := sl.low

  if let some sp := parseStepClause? s then
    return some (sp, .perOccurrence, .unlimited, #[.battlefield])

  if l == "the ring tempts you" then
    return some (.playerAction .you .ringTempts, .perOccurrence, .unlimited, #[.battlefield])
  if l == "you choose a creature as your ring-bearer" then
    return some (.playerAction .you .chooseRingBearer, .perOccurrence, .unlimited, #[.battlefield])
  if l == "the final chapter ability of a saga you control resolves" then
    return some (.stackObjectResolves (.all #[.hasSubtype (.literal .saga), .controlledBy .you]),
      .perOccurrence, .unlimited, #[.battlefield])

  if let some castRest := (sl.dropPrefixLow? "that mana is spent to cast ").orElse
      (fun _ => sl.dropPrefixLow? "you spend this mana to cast ") then
    if (lower castRest).contains "shares a creature type with your commander" then
      let allZones : ZoneSetSpec :=
        { zones := #[.library, .hand, .battlefield, .graveyard, .stack, .exile, .command], owner := .any }
      let pred : ObjectPred := .all #[.hasType .creature, .shares .creatureType (.inZones allZones (.all #[.isCommander, .ownedBy .you]))]
      return some (.castSpell .you pred (manaSpent? := some .fromSource), .perOccurrence, .unlimited, #[.battlefield])
    let castCore := (dropSuffixCI? castRest " this turn").getD castRest
    let castCore := (dropSuffixCI? castCore " spell").getD castCore
    if let some np := parseNounPhrase castCore then
      let sp := match np.filter.pred with
        | .isKind .spell => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
        | other => other
      return some (.castSpell .you sp (manaSpent? := some .fromSource), .perOccurrence, .unlimited, #[.battlefield])

  -- Madcap Jester: `"a spell or ability <ctrl> causes one or more cards to be exiled from <owner>'s library"`
  if let some rest := sl.dropPrefixLow? "a spell or ability " then
    if let some (ctrlStr, afterCauses) := splitFirstCI? rest " causes " then
      let ctrl? : Option PlayerFilter :=
        match lower (cleanClause ctrlStr) with
        | "you control" => some .you
        | "an opponent controls" => some .opponent
        | "a player controls" => some .any
        | _ => none
      if let some ctrl := ctrl? then
        let (isBatch?, fromStr?) : Option Bool × Option String :=
          match dropPrefixCI? afterCauses "one or more cards to be exiled from " with
          | some f => (some true, some f)
          | none =>
            match dropPrefixCI? afterCauses "a card to be exiled from " with
            | some f => (some false, some f)
            | none => (none, none)
        if let (some isBatch, some fromStr) := (isBatch?, fromStr?) then
          let subj? : Option ObjectPred :=
            match lower (cleanClause fromStr) with
            | "an opponent's library" => some (.ownedBy .opponent)
            | "your library" => some (.ownedBy .you)
            | "a library" => some .anyObject
            | _ => none
          if let some subj := subj? then
            return some (.zoneChange subj .library .exile none none (some ctrl),
              if isBatch then .oncePerBatch else .perOccurrence, .unlimited, #[.battlefield])

  -- `"the <ordinal> <counter> counter is put on <subj>"` (Plan / counter-threshold triggers, CR 715.2b)
  if let some res := parseOrdinalCounterPutTrigger? sl cardName then
    return some res

  if let some (lhs, rhs) := (sl.splitFirstLow? " and whenever " false).orElse
      (fun _ => (sl.splitFirstLow? " and when " false).orElse
        (fun _ => sl.splitFirstLow? " and at " false)) then
    if let (some (p1, g1, l1, z1), some (p2, g2, l2, z2)) :=
        (parseAtomicTriggerEvent? lhs cardName, parseAtomicTriggerEvent? rhs cardName) then
      if g1 == g2 && l1 == l2 && z1 == z2 then
        return some (.or p1 p2, g1, l1, z1)

  for sep in #[" or an opponent ", " or you ", " or your ", " or a player ", " or this permanent ", " or this creature ", " or this artifact ", " or this spacecraft ", " or a ", " or an "] do
    if let some (lhs, rhsTail) := sl.splitFirstLow? sep false then
      let rhs := ((dropPrefixCI? sep " or ").getD "") ++ " " ++ rhsTail
      if let (some (p1, g1, l1, z1), some (p2, g2, l2, z2)) :=
          (parseAtomicTriggerEvent? lhs cardName, parseAtomicTriggerEvent? rhs cardName) then
        if g1 == g2 && l1 == l2 && z1 == z2 then
          return some (.or p1 p2, g1, l1, z1)

  for (sfx, mkPat) in [
      (" enters or deals combat damage to a player",
        fun p => TriggerPattern.or (.permanentEnters p) (.damageDealt p (.player .any) true)),
      (" enter or deal combat damage to a player",
        fun p => TriggerPattern.or (.permanentEnters p) (.damageDealt p (.player .any) true)),
      (" enters or attacks", fun p => TriggerPattern.or (.permanentEnters p) (.attacks p)),
      (" enter or attack", fun p => TriggerPattern.or (.permanentEnters p) (.attacks p)),
      (" enters or dies", fun p => TriggerPattern.or (.permanentEnters p) (.permanentDies p)),
      (" enter or die", fun p => TriggerPattern.or (.permanentEnters p) (.permanentDies p)),
      (" attacks or blocks", fun p => TriggerPattern.or (.attacks p) (.blocks p)),
      (" attack or block", fun p => TriggerPattern.or (.attacks p) (.blocks p))
    ] do
    if let some subjStr := sl.dropSuffixLow? sfx then
      if let some (pred, isBatch) := parseTriggerSubjectPred? subjStr cardName then
        let grp := if isBatch then BatchGrouping.oncePerBatch else .perOccurrence
        return some (mkPat pred, grp, .unlimited, #[.battlefield])

  if let some res := parsePlayerLedTrigger? parseAtomicTriggerEvent? sl cardName then
    return some res
  if let some res := parsePassiveCounterAndDamageTrigger? s sl cardName then
    return some res
  if let some res := parseCombatAndTargetTrigger? sl cardName then
    return some res
  if let some res := parseTapAndZoneTrigger? sl cardName then
    return some res
  -- CR 603.8 state-triggered abilities (`"When there are nine or more incarnation counters on this enchantment, ..."`)
  if sl.startsWithLow "there are " || sl.startsWithLow "there is " ||
      sl.startsWithLow "the number of " || sl.startsWithLow "you control " ||
      sl.startsWithLow "you have " then
    if let some cond := parseCondition s then
      return some (.stateCondition cond, .perOccurrence, .unlimited, #[.battlefield])
  return none

private partial def splitTriggerDisjunctClauses (word : TriggerWord) (s : String) :
    Array (TriggerWord × String) :=
  match splitFirstCI? s " and whenever " with
  | some (lhs, rhs) =>
    #[(word, lhs)] ++ splitTriggerDisjunctClauses .whenever rhs
  | none =>
    match splitFirstCI? s " and when " with
    | some (lhs, rhs) =>
      #[(word, lhs)] ++ splitTriggerDisjunctClauses .when rhs
    | none =>
      match splitFirstCI? s " and at " with
      | some (lhs, rhs) =>
        #[(word, lhs)] ++ splitTriggerDisjunctClauses .at rhs
      | none => #[(word, s)]

/-- Stage-4 compositional trigger-clause parser (CR 603.1 / 603.2 / 603.4).
Splits `"When/Whenever/At <event> [while <cond>], [if <intervening-if>,] <effect> [limit]"`
into one or more `ParsedTriggerHeader`s. -/
def parseTriggerClauses (raw : String) (cardName : String := "") : Array ParsedTriggerHeader := Id.run do
  let cleaned0 := cleanClause (stripReminderText raw)
  if cleaned0.isEmpty then return #[]
  let cleaned := if cardName.contains ',' then replaceCardNameOutsideQuotes cleaned0 cardName "this permanent" else cleaned0

  -- Strip trailing Eminence zone clause (`"This ability triggers only if <self> is in the command zone or on the battlefield."`)
  let (cleaned, eminenceZoneSuffix) : String × Bool :=
    match splitLastCI? cleaned " this ability triggers only if " with
    | some (pre, tail) =>
      let tLow := lower (cleanClause tail)
      if tLow.endsWith " is in the command zone or on the battlefield" then
        (cleanClause pre, true)
      else (cleaned, false)
    | none => (cleaned, false)

  let slC := LowerSlice.of cleaned
  let (withoutLimit, trailingLimit) : String × TriggerLimit :=
    if let some pre := slC.dropSuffixLow? " this ability triggers only once each turn." then
      (cleanClause pre, .onceEachTurn)
    else if let some pre := slC.dropSuffixLow? " this ability triggers only once each turn" then
      (cleanClause pre, .onceEachTurn)
    else if let some pre := slC.dropSuffixLow? " this ability triggers only once." then
      (cleanClause pre, .once)
    else if let some pre := slC.dropSuffixLow? " this ability triggers only once" then
      (cleanClause pre, .once)
    else if let some pre := slC.dropSuffixLow? " do this only once each turn." then
      (cleanClause pre, .optionalOnceEachTurn)
    else if let some pre := slC.dropSuffixLow? " do this only once each turn" then
      (cleanClause pre, .optionalOnceEachTurn)
    else
      (cleaned, .unlimited)

  let slW := LowerSlice.of withoutLimit
  let (word, afterWord) : TriggerWord × String ←
    if let some r := slW.dropPrefixLow? "when " then (.when, r)
    else if let some r := slW.dropPrefixLow? "whenever " then (.whenever, r)
    else if let some r := slW.dropPrefixLow? "at " then (.at, r)
    else return #[]

  let commaSplits := splitAllCI afterWord ", "
  if commaSplits.isEmpty then return #[]

  for (eventRaw, afterComma) in commaSplits.reverse do
    let mut firstTimeTap := false
    let mut loyaltyMin? : Option Nat := none
    let mut exactDmgAny? : Option Nat := none
    let mut afterComma1 := afterComma
    if let some rest1 := dropPrefixCI? afterComma1 "if it's the first time that creature has become tapped this turn, " then
      firstTimeTap := true
      afterComma1 := rest1
    else if let some rest1 := dropPrefixCI? afterComma1 "if at least one permanent or player was dealt exactly " then
      if let some (nStr, rest2) := splitFirstCI? rest1 " of that damage, " then
        if let some n := parseNatWord? nStr then
          exactDmgAny? := some n
          afterComma1 := rest2
    else if let some rest1 := dropPrefixCI? afterComma1 "if that amount is " then
      if let some (nStr, rest2) := splitFirstCI? rest1 " or greater, " then
        if let some n := parseNatWord? nStr then
          loyaltyMin? := some n
          afterComma1 := rest2
    else if let some rest1 := dropPrefixCI? afterComma1 "if you removed " then
      if let some (nStr, rest2) := splitFirstCI? rest1 " or more loyalty counters to activate it, " then
        if let some n := parseNatWord? nStr then
          loyaltyMin? := some n
          afterComma1 := rest2

    let (interveningIf?, effectText) : Option Condition × String :=
      if let some ifRest := dropPrefixCI? afterComma1 "if " then
        if (lower ifRest).contains ". otherwise," then
          (none, afterComma1.trimAscii.copy)
        else
          match splitFirstCI? ifRest ", " with
          | some (condStr, restEff) =>
            match parseStaticCondition? condStr cardName with
            | some (.turnHistory (.nthResolutionThisTurn _))
            | some (.turnHistory .optionalOnceUnusedThisTurn)
            | some (.not (.turnHistory (.nthResolutionThisTurn _))) =>
              (none, afterComma1.trimAscii.copy)
            | some c => (some c, restEff.trimAscii.copy)
            | none => (none, afterComma1.trimAscii.copy)
          | none => (none, afterComma1.trimAscii.copy)
      else (none, afterComma1.trimAscii.copy)

    if effectText.isEmpty then continue

    let effLow := lower effectText
    let refinePat (p : TriggerPattern) : TriggerPattern :=
      let p1 :=
        if firstTimeTap then
          match p with
          | .becomesTapped subj d _ ck => .becomesTapped subj d true ck
          | other => other
        else p
      let p2 :=
        match exactDmgAny? with
        | some n =>
          match p1 with
          | .damageDealt src rec c nc d none => .damageDealt src rec c nc d (some n)
          | other => other
        | none => p1
      match loyaltyMin? with
      | some n =>
        match p2 with
        | .activateAbility act src (.loyalty _) hx => .activateAbility act src (.loyalty n) hx
        | other => other
      | none => p2
    let inferZones (baseZones : Array ZoneKind) : Array ZoneKind :=
      let zs :=
        if baseZones == #[.battlefield] &&
            (interveningIf? == some (.exists (.inZones .yourGraveyard (.sameAs .this))) ||
              (effLow.contains "from your graveyard" &&
                (effLow.contains "return this card" || effLow.contains s!"return {lower cardName}"))) then
          #[.graveyard]
        else baseZones
      if eminenceZoneSuffix && !zs.contains .command then zs.push .command else zs

    let peelWhile (ev : String) : String × Option Condition :=
      match splitFirstCI? ev " while " with
      | some (evPart, condStr) =>
        match parseStaticCondition? condStr cardName with
        | some c => (evPart, some c)
        | none => (ev, none)
      | none => (ev, none)

    let predHasThisFold : ExprFold Bool := {
      shortCircuit := id
      onObjectPred := fun p acc => acc || match p with | .sameAs .this => true | _ => false
    }
    let replaceOtherThisTr : ExprTransform := {
      onObjectPred := fun | .otherThan .this => .otherThan .triggerSubject | p => p
    }
    let refineInterv (pat : TriggerPattern) (cond? : Option Condition) : Option Condition :=
      match pat, cond? with
      | .zoneChange subjPred _ _ _ _ _, some c =>
        if !predHasThisFold.foldObjectPred false subjPred then
          some (replaceOtherThisTr.mapCondition c)
        else cond?
      | _, _ => cond?

    let canPrintManaSpent : ManaSpentPred → Bool
      | .fromTreasure | .fromSource | .ofColor _ | .byAnotherPlayer => true
      | _ => false
    let foldManaSpent (pat : TriggerPattern) (cond? : Option Condition) : TriggerPattern × Option Condition :=
      match pat, cond? with
      | .castSpell caster sp fromZ? none prep nth? tgt? msc? dt? hx nfz ost, some (.castPred (.manaSpentMatches ms .this)) =>
        if canPrintManaSpent ms then
          (.castSpell caster sp fromZ? (some ms) prep nth? tgt? msc? dt? hx nfz ost, none)
        else (pat, cond?)
      | _, _ => (pat, cond?)

    let (eventCore, whileCond?) := peelWhile eventRaw
    if let some (basePat0, grouping, patLimit, baseZones) := parseAtomicTriggerEvent? eventCore cardName then
      let (basePat, interv?) := foldManaSpent (refinePat basePat0) (refineInterv basePat0 interveningIf?)
      let pattern := match whileCond? with | some c => .whenCond basePat c | none => basePat
      let limit := if trailingLimit != .unlimited then trailingLimit else patLimit
      return #[{ word, pattern, grouping, interveningIf? := interv?, activeZones := inferZones baseZones, limit, effectText }]

    if trailingLimit == .unlimited then
      let parts := splitTriggerDisjunctClauses word eventCore
      if parts.size >= 2 then
        let mut out : Array ParsedTriggerHeader := #[]
        let mut allOk := true
        for (wPart, rawPart) in parts do
          let (corePart, partWhile?) := peelWhile rawPart
          match parseAtomicTriggerEvent? corePart cardName with
          | none => allOk := false; break
          | some (basePat0, grouping, patLimit, baseZones) =>
            let (basePat, interv?) := foldManaSpent (refinePat basePat0) (refineInterv basePat0 interveningIf?)
            let pat1 := match partWhile? with | some c => .whenCond basePat c | none => basePat
            let pattern := match whileCond? with | some c => .whenCond pat1 c | none => pat1
            out := out.push {
              word := wPart
              pattern
              grouping
              interveningIf? := interv?
              activeZones := inferZones baseZones
              limit := patLimit
              effectText
            }
        if allOk && !out.isEmpty then
          return out
  return #[]

/-- Single-header convenience wrapper around `parseTriggerClauses`. Returns `none`
when the line splits into multiple heterogeneous triggers. -/
def parseTriggerClause (raw : String) (cardName : String := "") : Option ParsedTriggerHeader :=
  match parseTriggerClauses raw cardName with
  | #[hdr] => some hdr
  | _ => none

end Mtg.Engine.Parser
