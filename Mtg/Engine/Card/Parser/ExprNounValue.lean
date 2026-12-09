import Std.Data.HashMap
import Mtg.Engine.Card.Parser.ExprAtoms

/-!
# Stage-4 Noun-Phrase, Object-Expression & Value-Expression Grammar (`ExprNounValue`)

Compositional Oracle parsers for `ParsedNounPhrase`, `ObjectExpr`, `ValueExpr`,
comparison bounds, and counter/P/T/stat primitives.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### Exact-String Lookup Tables for `parseValueExpr` & `parseConditionWith` -/

private def exactValueMap : Std.HashMap String ValueExpr :=
  Std.HashMap.ofList [
    ("x", .chosenX),
    ("that amount", .eventAmount),
    ("the number of cards moved this way", .stepMetric .movedCount ⟨0⟩),
    ("the number of cards drawn this way", .stepMetric .movedCount ⟨0⟩),
    ("the number of creatures returned to your hand this way", .stepMetric .movedCount ⟨0⟩),
    ("the number of cards exiled this way", .stepMetric .movedCount ⟨0⟩),
    ("the number of players affected this way", .stepMetric .distinctPlayersAffected ⟨0⟩),
    ("for each opponent who drew a card this way", .stepMetric .distinctPlayersAffected ⟨0⟩),
    ("the number of tokens created this way", .stepMetric .createdCount ⟨0⟩),
    ("the amount of damage dealt this way", .stepMetric .damageDealt ⟨0⟩),
    ("the excess damage dealt this way", .stepMetric .excessDamage ⟨0⟩),
    ("that excess damage", .stepMetric .excessDamage ⟨0⟩),
    ("that much life", .stepMetric .lifeChanged ⟨0⟩),
    ("the number of counters modified this way", .stepMetric .countersChanged ⟨0⟩),
    ("the total power of creatures affected this way", .stepMetric .sumPower ⟨0⟩),
    ("the result", .stepMetric .dieResult ⟨0⟩),
    ("the sacrificed creature's mana value", .objectStat .manaValue .costPaidObjects),
    ("sacrificed creature's mana value", .objectStat .manaValue .costPaidObjects),
    ("those exiled cards's mana value", .objectStat .manaValue .costPaidObjects),
    ("the number of those exiled cards", .aggregate .count .one .costPaidObjects),
    ("the chosen number", .chosenNumberOnSource),
    ("the number of lands you've played this turn", .playerMetric .landsPlayedThisTurn .you),
    ("the number of spells you've cast this turn", .playerMetric .spellsCastThisTurn .you),
    ("the number of spells you've cast this game", .playerMetric .spellsCastThisGame .you),
    ("the number of extra turns you've begun this game", .playerMetric .extraTurnsBegunThisGame .you),
    ("the number of dilemmas you've faced this turn", .playerMetric .dilemmasFacedThisTurn .you),
    ("for each dilemma you've faced this turn", .playerMetric .dilemmasFacedThisTurn .you),
    ("the number of cards you've drawn this turn", .playerMetric .cardsDrawnThisTurn .you),
    ("for each card you've drawn this turn", .playerMetric .cardsDrawnThisTurn .you),
    ("the number of cards you've discarded this turn", .playerMetric .cardsDiscardedThisTurn .you),
    ("for each card you've discarded this turn", .playerMetric .cardsDiscardedThisTurn .you),
    ("your starting life total", .playerMetric .startingLife .you),
    ("the number of times you've cast your commander from the command zone this game", .playerMetric .commanderCastCount .you),
    ("for each time you've cast your commander from the command zone this game", .playerMetric .commanderCastCount .you),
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
    ("the number of colors of mana spent to cast this creature", .manaSpent .this true),
    ("the number of colors of mana spent to cast it", .manaSpent .this true),
    ("for each color of mana spent to cast this spell", .manaSpent .this true),
    ("for each color of mana spent to cast this permanent", .manaSpent .this true),
    ("for each color of mana spent to cast this creature", .manaSpent .this true),
    ("for each color of mana spent to cast it", .manaSpent .this true),
    ("the number of colors of mana spent to cast that spell", .manaSpent .triggerSubject true),
    ("the number of colors of mana spent to cast that object", .manaSpent .triggerSubject true),
    ("for each color of mana spent to cast that spell", .manaSpent .triggerSubject true),
    ("for each color of mana spent to cast that object", .manaSpent .triggerSubject true),
    ("the amount of mana spent to cast this spell", .manaSpent .this false),
    ("the amount of mana spent to cast this permanent", .manaSpent .this false),
    ("the amount of mana spent to cast it", .manaSpent .this false),
    ("the amount of mana spent to cast that spell", .manaSpent .triggerSubject false),
    ("the amount of mana spent to cast that object", .manaSpent .triggerSubject false),
    ("the amount of mana spent to cast target", .manaSpent (.target 0) false),
    ("the number of coins that came up heads", .stepMetric .headsCount ⟨0⟩),
    ("your speed", .playerMetric .speed .you),
    ("your starting deck size", .playerMetric .startingDeckSize .you),
    ("the number of cards in your starting deck", .playerMetric .startingDeckSize .you),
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

/-! ### Factored `@[noinline]` `parseValueExpr` Sub-Parsers -/

@[noinline] private def parseValueCombinator? (parseVal : String → Option ValueExpr)
    (sl : LowerSlice) : Option ValueExpr := Id.run do
  -- Infix additive arithmetic (`plus`, `minus`) binds looser than prefix `twice`.
  if !sl.startsWithLow "half " && !sl.startsWithLow "the greater of " &&
      !sl.startsWithLow "the lesser of " && !sl.startsWithLow "the difference between " then
    if let some (a, b) := sl.splitLastLow? " plus " false then
      match parseVal a, parseVal b with
      | some va, some vb => return some (.binary .add va vb)
      | _, _ => pure ()
    if let some (a, b) := sl.splitLastLow? " minus " false then
      match parseVal a, parseVal b with
      | some va, some vb => return some (.binary .sub va vb)
      | _, _ => pure ()
  -- Prefix unary / binary combinators.
  if let some rest := sl.dropPrefixLow? "twice " then
    return (parseVal rest).map fun v => .binary .mul (.const 2) v
  if let some rest := sl.dropPrefixLow? "half " then
    if let some inner := (dropSuffixCI? rest ", rounded up").orElse (fun _ => dropSuffixCI? rest " rounded up") then
      return (parseVal inner).map fun v => .binary .divCeil v (.const 2)
    let inner := (dropSuffixCI? rest ", rounded down").getD
      ((dropSuffixCI? rest " rounded down").getD rest)
    return (parseVal inner).map fun v => .binary .divFloor v (.const 2)
  if let some rest := sl.dropPrefixLow? "the greater of " then
    if let some (a, b) := splitFirstCI? rest " and " then
      match parseVal a, parseVal b with
      | some va, some vb => return some (.binary .max va vb)
      | _, _ => pure ()
  if let some rest := sl.dropPrefixLow? "the lesser of " then
    if let some (a, b) := splitFirstCI? rest " and " then
      match parseVal a, parseVal b with
      | some va, some vb => return some (.binary .min va vb)
      | _, _ => pure ()
  if let some rest := sl.dropPrefixLow? "the difference between " then
    if let some (a, b) := splitFirstCI? rest " and " then
      match parseVal a, parseVal b with
      | some va, some vb => return some (.binary .absDiff va vb)
      | _, _ => pure ()
  -- Infix arithmetic (`plus`, `minus`, `times`, `divided by`).
  if let some (a, b) := sl.splitLastLow? " plus " false then
    match parseVal a, parseVal b with
    | some va, some vb => return some (.binary .add va vb)
    | _, _ => pure ()
  if let some (a, b) := sl.splitLastLow? " minus " false then
    match parseVal a, parseVal b with
    | some va, some vb => return some (.binary .sub va vb)
    | _, _ => pure ()
  if let some (a, b) := sl.splitLastLow? " times " false then
    match parseVal a, parseVal b with
    | some va, some vb => return some (.binary .mul va vb)
    | _, _ => pure ()
  if let some (a, b) := sl.splitLastLow? " divided by " false then
    if let some bUp := (dropSuffixCI? b ", rounded up").orElse (fun _ => dropSuffixCI? b " rounded up") then
      match parseVal a, parseVal bUp with
      | some va, some vb => return some (.binary .divCeil va vb)
      | _, _ => pure ()
    let b' := (dropSuffixCI? b ", rounded down").getD
      ((dropSuffixCI? b " rounded down").getD b)
    match parseVal a, parseVal b' with
    | some va, some vb => return some (.binary .divFloor va vb)
    | _, _ => pure ()
  if let some (a, b) := sl.splitFirstLow? "^" false then
    match parseVal a, parseVal b with
    | some va, some vb => return some (.binary .pow va vb)
    | _, _ => pure ()
  return none

@[noinline] private def parseValuePlayerMetric? (parseObj : String → Option ObjectExpr)
    (sl : LowerSlice) : Option ValueExpr := Id.run do
  -- Devotion shorthand (`your devotion to <color>` / `your devotion to <c1> and <c2>`).
  if let some colStr := sl.dropPrefixLow? "your devotion to " then
    let parts := ((colStr.replace ", and " " and ").splitOn " and ").map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    let cols := parts.filterMap parseColorWord?
    if !cols.isEmpty && cols.length == parts.length then
      return some (.manaSymbols (ColorSet.ofList cols) (.inZones .battlefield (.controlledBy .you)))
  -- Modal spell mode-count query (`the number of times you chose a mode for <obj>`).
  if let some objStr := sl.dropPrefixLow? "the number of times you chose a mode for " then
    if let some obj := parseObj objStr then
      return some (.castCount .modesChosen obj)
  -- Player metrics (`<who>'s life total`, `your life`, `the number of cards in <who> hand/library/graveyard`, etc.).
  if sl.low == "your life" then
    return some (.playerMetric .life .you)
  if sl.low == "their life" || sl.low == "his or her life" then
    return some (.playerMetric .life (.triggerPlayer .actor))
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
  return none

@[noinline] private def parseValueAggregateAndCounter? (parseObj : String → Option ObjectExpr)
    (sl : LowerSlice) : Option ValueExpr := Id.run do
  -- Mana symbols (`the number of [<colors>] mana symbols in the mana costs of <objs>`).
  if let some rest := sl.dropPrefixLow? "the number of " then
    if let some (pre, objStr) := splitFirstCI? rest "mana symbols in the mana costs of " then
      if let some objs := parseObj objStr then
        let preT := pre.trimAscii.copy
        if preT.isEmpty then return some (.manaSymbols ColorSet.empty objs)
        else
          let parts := ((preT.replace ", and " " and ").splitOn " and ").map (·.trimAscii.copy) |>.filter (!·.isEmpty)
          let cols := parts.filterMap parseColorWord?
          if !cols.isEmpty && cols.length == parts.length then
            return some (.manaSymbols (ColorSet.ofList cols) objs)
  -- Domain / Delirium / colors-among / subtype counts.
  if let some rest := (sl.dropPrefixLow? "the number of basic land types among ").orElse
      (fun _ => sl.dropPrefixLow? "for each basic land type among ") then
    return (parseObj rest).map ValueExpr.basicLandTypeCount
  if let some rest := sl.dropPrefixLow? "the largest number of " then
    if let some objsStr := dropSuffixCI? rest " with the same name as one another" then
      return (parseObj objsStr).map ValueExpr.maxSameNameCount
  if let some rest := sl.dropPrefixLow? "the number of card types among " then
    return (parseObj rest).map ValueExpr.cardTypeCount
  if let some rest := (sl.dropPrefixLow? "the number of colors among ").orElse
      (fun _ => (sl.dropPrefixLow? "the number of color among ").orElse
        (fun _ => sl.dropPrefixLow? "for each color among ")) then
    return (parseObj rest).map ValueExpr.colorCountAmong
  if let some rest := sl.dropPrefixLow? "the number of colors " then
    if let some objStr := (dropSuffixCI? rest " is").orElse (fun _ => dropSuffixCI? rest " are") then
      return (parseObj objStr).map ValueExpr.colorCountAmong
  if let some rest := sl.dropPrefixLow? "the number of differently named " then
    return (parseObj rest).map fun objs => .aggregate .countDistinct .name objs
  if let some rest := sl.dropPrefixLow? "the number of different " then
    if let some (statStr, objStr) := splitFirstCI? rest " among " then
      match parseStatKind? statStr, parseObj objStr with
      | some sk, some objs => return some (.aggregate .countDistinct (.stat sk) objs)
      | _, _ => pure ()
  if let some rest := (sl.dropPrefixLow? "the number of ").orElse (fun _ => sl.dropPrefixLow? "for each ") then
    if let some (catStr, objStr) := splitFirstCI? rest " among " then
      if let some cat := parseSubtypeCategory? catStr then
        if let some objs := parseObj objStr then
          return some (.subtypeCount cat objs)
  if let some rest := sl.dropPrefixLow? "for every " then
    let ws := splitWords rest
    if hws : ws.size >= 3 then
      if let some n := parseNatWord? ws[0] then
        if n > 0 then
          let tail := String.intercalate " " (ws.extract 1 ws.size).toList
          if let some (catStr, objStr) := splitFirstCI? tail " among " then
            if let some cat := parseSubtypeCategory? catStr then
              if let some objs := parseObj objStr then
                return some (.binary .divFloor (.subtypeCount cat objs) (.const (Int.ofNat n)))
          if let some objs := parseObj tail then
            return some (.binary .divFloor (.aggregate .count .one objs) (.const (Int.ofNat n)))
  -- Counters (`the number of [<kind>] counter(s) on <obj>`).
  if let some rest := (sl.dropPrefixLow? "the number of counters on ").orElse
      (fun _ => sl.dropPrefixLow? "the number of counter on ") then
    return (parseObj rest).map (.counterCount none)
  if let some rest := (sl.dropPrefixLow? "the number of ").orElse (fun _ => sl.dropPrefixLow? "for each ") then
    if let some (kindStr, objStr) := (splitFirstCI? rest " counters on ").orElse
        (fun _ => splitFirstCI? rest " counter on ") then
      let ws := (splitWords kindStr).toList.map lower
      match CounterKind.ofPrefix ws, parseObj objStr with
      | some (k, n), some obj =>
        if n == ws.length then return some (.counterCount (some k) obj)
      | _, _ => pure ()
  -- Aggregates (`the total <stat> of`, `the greatest/least <stat> among`, `the number of`, `for each`).
  if let some rest := sl.dropPrefixLow? "the total " then
    if let some (statStr, objStr) := splitFirstCI? rest " of " then
      match parseStatKind? statStr, parseObj objStr with
      | some sk, some objs => return some (.aggregate .sum (.stat sk) objs)
      | _, _ => pure ()
  if let some rest := sl.dropPrefixLow? "the greatest " then
    if let some (statStr, objStr) := splitFirstCI? rest " among " then
      match parseStatKind? statStr, parseObj objStr with
      | some sk, some objs => return some (.aggregate .max (.stat sk) objs)
      | _, _ => pure ()
  if let some rest := sl.dropPrefixLow? "the least " then
    if let some (statStr, objStr) := splitFirstCI? rest " among " then
      match parseStatKind? statStr, parseObj objStr with
      | some sk, some objs => return some (.aggregate .min (.stat sk) objs)
      | _, _ => pure ()
  if let some rest := (sl.dropPrefixLow? "the number of ").orElse (fun _ => sl.dropPrefixLow? "for each ") then
    if let some preSac := (dropSuffixCI? rest " you've sacrificed this turn").orElse
        (fun _ => dropSuffixCI? rest " you sacrificed this turn") then
      let (predRaw, exclCost) :=
        match dropPrefixCI? preSac "other " with
        | some r => (r, true)
        | none => (preSac, false)
      match parseObj predRaw with
      | some (.inZones _ pred) =>
        return some (.countSacrificedThisTurn .you pred exclCost)
      | _ => pure ()
  if let some rest := sl.dropPrefixLow? "the number of " then
    return (parseObj rest).map fun objs => .aggregate .count .one objs
  if let some rest := sl.dropPrefixLow? "for each " then
    return (parseObj rest).map fun objs => .aggregate .count .one objs
  -- Object stats (`<obj>'s [base] <stat>` or `its [base] <stat>`).
  if let some rest := sl.dropPrefixLow? "its base " then
    if let some sk := parseStatKind? rest then
      return some (.objectBaseStat sk .this)
  if let some rest := sl.dropPrefixLow? "its " then
    if let some sk := parseStatKind? rest then
      return some (.objectStat sk .this)
  if let some (objStr, statStr) := sl.splitLastLow? "'s base " false then
    match parseObj objStr, parseStatKind? statStr with
    | some obj, some sk => return some (.objectBaseStat sk obj)
    | _, _ => pure ()
  if let some (objStr, statStr) := sl.splitLastLow? "'s " false then
    match parseObj objStr, parseStatKind? statStr with
    | some obj, some sk => return some (.objectStat sk obj)
    | _, _ => pure ()
  return none

/-! ### Mutual Stage-4 Expression Sub-Grammars (`parseNounPhrase`, `parseValueExpr`) -/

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
  else if let some rest := sl.dropPrefixLow? "exactly " then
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
  else if low == "a single target" then
    some (.isKind .singleTargetSpell)
  else if low == "no abilities" then
    some (.isKind .noAbilities)
  else if low == "mana abilities" || low == "a mana ability" then
    some (.isKind .hasManaAbility)
  else if low == "{x} in its mana cost" then
    some (.isKind .hasXInManaCost)
  else if let some objStr := sl.dropPrefixLow? "the same name as " then
    (parseSimpleObjectExpr? objStr).map (.shares .name ·)
  else if let some rest := sl.dropPrefixLow? "total power and toughness " then
    (parseCmpBound? rest).map fun (op, v) => .stat .powerPlusToughness op v
  else if let some rest := sl.dropPrefixLow? "power or toughness " then
    (parseCmpBound? rest).map fun (op, v) =>
      .any #[.stat .power op v, .stat .toughness op v]
  else if let some rest := sl.dropPrefixLow? "power, toughness, or mana value " then
    (parseCmpBound? rest).map fun (op, v) =>
      .any #[.stat .power op v, .stat .toughness op v, .stat .manaValue op v]
  else if low == "greater power" || low == "power greater than this creature's power" ||
      low == "power greater than this permanent's power" then
    some (.stat .power .gt (.objectStat .power .this))
  else if low == "power greater than its base power" then
    some (.stat .power .gt (.objectBaseStat .power .candidate))
  else if low == "equal or lesser mana value than that spell" || low == "mana value less than or equal to that spell's mana value" then
    some (.stat .manaValue .le (.objectStat .manaValue .triggerSubject))
  else if low == "mana value less than or equal to its power" ||
      low == "mana value less than or equal to this permanent's power" ||
      low == "mana value less than or equal to this creature's power" then
    some (.stat .manaValue .le (.objectStat .power .this))
  else if low == "lesser mana value" || low == "lesser mana value than that spell" ||
      low == "mana value less than that spell's mana value" then
    some (.stat .manaValue .lt (.objectStat .manaValue .triggerSubject))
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
          if hws2 : ws.size ≥ 2 then
            match CounterKind.ofPrefix [lower ws[ws.size - 2], lower ws[ws.size - 1]] with
            | some (k, 2) => some (k, 2)
            | _ =>
              match CounterKind.ofPrefix [lower ws[ws.size - 1]] with
              | some (k, 1) => some (k, 1)
              | _ => none
          else if hws1 : ws.size = 1 then
            match CounterKind.ofPrefix [lower ws[0]] with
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
  else if low == "was put there from their library this turn" ||
      low == "were put there from their library this turn" ||
      low == "was put there from a library this turn" ||
      low == "was put into a graveyard from their library this turn" then
    some (.history .putIntoGraveyardFromLibraryThisTurn)
  else if low == "wasn't cast from your hand" || low == "weren't cast from your hand" then
    some (.not (.castFrom .hand))
  else if let some zStr := (sl.dropPrefixLow? "wasn't cast from ").orElse (fun _ => sl.dropPrefixLow? "weren't cast from ") then
    (parseZoneKind? zStr).map fun z => .not (.castFrom z)
  else if let some zStr := (sl.dropPrefixLow? "was cast from ").orElse (fun _ => sl.dropPrefixLow? "were cast from ") then
    (parseZoneKind? zStr).map ObjectPred.castFrom
  else if low == "isn't attacking or blocking" || low == "aren't attacking or blocking" ||
      low == "is not attacking or blocking" || low == "are not attacking or blocking" then
    some (.not (.any #[.combatRole .attacking, .combatRole .blocking]))
  else if low == "was discarded this turn" || low == "were discarded this turn" then
    some (.history .discardedThisTurn)
  else if low == "entered this turn" || low == "entered the battlefield this turn" then
    some (.history .enteredThisTurn)
  else if low == "attacked this turn" then
    some (.history .attackedThisTurn)
  else if low == "'s attacking alone" || low == "is attacking alone" then
    some (.combatRole .attackingAlone)
  else if low == "was dealt damage by this creature this turn" ||
      low == "was dealt damage by this permanent this turn" ||
      low == "dealt damage by this creature this turn" ||
      low == "dealt damage by this permanent this turn" then
    some (.history .wasDealtDamageByThisThisTurn)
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
    match parsePlayerFilter? hostStr with
    | some pf => some (.attachedToPlayer pf)
    | none => (parseObjectExpr? hostStr).map ObjectPred.attachedTo
  else if let some innerStr := (sl.dropPrefixLow? "isn't ").orElse (fun _ => (sl.dropPrefixLow? "is not ").orElse (fun _ => sl.dropPrefixLow? "isnt ")) then
    (parseNounPhrase innerStr).map fun np => .not np.filter.pred
  else none

/-- Parse a general `ObjectExpr` (either a simple object reference or a noun phrase). -/
partial def parseObjectExpr? (raw : String) : Option ObjectExpr :=
  let sl := LowerSlice.ofClean raw
  let s := sl.orig
  if let some obj := parseSimpleObjectExpr? s then
    some obj
  else if sl.low == "creatures that convoked this spell" || sl.low == "each creature that convoked this spell" ||
      sl.low == "creatures that convoked this permanent" || sl.low == "creatures that convoked it" then
    some .convokedByThis
  else if sl.low == "spells cast this turn" then
    some (.spellsCastThisTurn .any)
  else if sl.low == "spells you've cast this turn" || sl.low == "spells you cast this turn" then
    some (.spellsCastThisTurn .you)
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
    match parseNounPhrase s with
    | some np => some np.filter.toExpr
    | none =>
      match sl.splitFirstLow? " and " false with
      | some (lhs, rhs) =>
        match parseObjectExpr? lhs, parseObjectExpr? rhs with
        | some a, some b => some (.union #[a, b])
        | _, _ => none
      | none => none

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
          if let some pf := parsePlayerFilter? rhs then
            extraPreds := #[.attachedToPlayer pf] ++ extraPreds; s := lhs; progress := true
          else if let some host := parseObjectExpr? rhs then
            extraPreds := #[.attachedTo host] ++ extraPreds; s := lhs; progress := true
    if !progress then
      if let some (lhs, rhs) := sl.splitLastLow? " named " false then
        let rhsLow := lower rhs
        let hasCtrlTail := ctrlPreds.isEmpty && nounCtrlSuffixes.any fun (sfx, _) => rhsLow.endsWith sfx
        let hasZoneTail := !explicitZone && nounZoneSuffixes.any fun (sfx, _) => rhsLow.endsWith sfx
        if !rhs.isEmpty && !hasCtrlTail && !hasZoneTail then
          extraPreds := #[.named (.literal rhs)] ++ extraPreds; s := lhs; progress := true
    if !progress then
      if let some pre := sl.dropSuffixLow? " other than enchanted creature" then
        extraPreds := #[.otherThan .attachedHost] ++ extraPreds; s := pre; progress := true
      else if let some pre := (sl.dropSuffixLow? " other than this permanent").orElse
          (fun _ => (sl.dropSuffixLow? " other than this creature").orElse
            (fun _ => sl.dropSuffixLow? " other than this")) then
        extraPreds := #[.otherThan .this] ++ extraPreds; s := pre; progress := true
    if !progress then
      if let some pre := sl.dropSuffixLow? " with the chosen name" then
        extraPreds := #[.named .chosenOnSource] ++ extraPreds; s := pre; progress := true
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
      if let some pre := sl.dropSuffixLow? " drawn this turn" then
        extraPreds := #[.history .drawnThisTurn] ++ extraPreds; s := pre; progress := true
    if !progress then
      if let some pre := (sl.dropSuffixLow? " dealt damage by this creature this turn").orElse fun _ =>
          (sl.dropSuffixLow? " dealt damage by this permanent this turn").orElse fun _ =>
          (sl.dropSuffixLow? " that was dealt damage by this creature this turn").orElse fun _ =>
          sl.dropSuffixLow? " that was dealt damage by this permanent this turn" then
        extraPreds := #[.history .wasDealtDamageByThisThisTurn] ++ extraPreds; s := pre; progress := true
    if !progress then
      if let some pre := sl.dropSuffixLow? " attacking alone" then
        extraPreds := #[.combatRole .attackingAlone] ++ extraPreds; s := pre; progress := true
    if !progress then
      if let some (lhs, rhs) := sl.splitLastLow? " attacking " false then
        let ll := lower lhs
        let rl := lower rhs
        if !ll.endsWith " or" && !ll.endsWith "target" && ll != "a" && ll != "an" &&
            ll != "each" && ll != "all" && ll != "any" && ll != "other" && ll != "another" &&
            rl != "creature" && rl != "creatures" then
          if let some who := parsePlayerExpr? rhs then
            extraPreds := #[.combatRole (.attackingPlayer who)] ++ extraPreds; s := lhs; progress := true
    if !progress then
      if let some (lhs, rhs) := sl.splitLastLow? " blocking " false then
        let ll := lower lhs
        let rl := lower rhs
        if !ll.endsWith " or" && !ll.endsWith "target" && ll != "a" && ll != "an" &&
            ll != "each" && ll != "all" && ll != "any" && ll != "other" && ll != "another" &&
            rl != "creature" && rl != "creatures" then
          if let some atk := parseObjectExpr? rhs then
            extraPreds := #[.combatRole (.blockingObject atk)] ++ extraPreds; s := lhs; progress := true
    if !progress then
      if let some (lhs, rhs) := sl.splitLastLow? " without " false then
        let items := rhs.splitOn " and " |>.map cleanClause |>.filter (!·.isEmpty)
        let mut parsed : Array ObjectPred := #[]
        let mut ok := !items.isEmpty
        for item in items do
          match parseWithClauseAtom? item with
          | some (.counterCount k? .ge (.const 1)) =>
            parsed := parsed.push (.counterCount k? .eq (.const 0))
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
          else
            let orItems := rhs.splitOn " or " |>.map cleanClause |>.filter (!·.isEmpty)
            if orItems.length >= 2 then
              let mut orParsed : Array ObjectPred := #[]
              let mut orOk := true
              for item in orItems do
                match parseWithClauseAtom? item with
                | some p => orParsed := orParsed.push p
                | none => orOk := false
              if orOk then
                extraPreds := #[.any orParsed] ++ extraPreds; s := lhs; progress := true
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
  let low0 := lower s0
  if low0 == "your commander" then
    return some { quantifier := .singular, isTarget := false, filter := { zones := .battlefield, pred := .all #[.isCommander, .ownedBy .you] } }
  if low0 == "your commander you control" then
    return some { quantifier := .singular, isTarget := false, filter := { zones := .battlefield, pred := .all #[.isCommander, .controlledBy .you, .ownedBy .you] } }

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
  if let some (lhs, rhs) :=
      (sl0.splitFirstLow? "basic land or " false).map (fun (pre, r) => (pre ++ "basic land", r))
      |>.orElse (fun _ => (sl0.splitFirstLow? "plains or nonland " false).map (fun (pre, r) => (pre ++ "Plains", "nonland " ++ r)))
      |>.orElse (fun _ => (sl0.splitFirstLow? " or basic " false).map (fun (pre, r) => (pre, "basic " ++ r))) then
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
  if let some (lhsPre, rhs) := sl0.splitFirstLow? " spell or " false then
    let rLow := lower rhs
    if rLow.endsWith " spell" || rLow.endsWith " spells" then
      let stripPlainSpell : ObjectPred → ObjectPred
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .spell))
        | p => p
      match parseNounPhrase (lhsPre ++ " spell"), parseNounPhrase rhs with
      | some np1, some np2 =>
        let p1 := stripPlainSpell np1.filter.pred
        let p2 := stripPlainSpell np2.filter.pred
        return some {
          quantifier := np1.quantifier
          isTarget := np1.isTarget
          filter := { zones := .stack, pred := ObjectPred.andAll (rankObjectPreds #[.any #[p1, p2], .isKind .spell]) }
        }
      | _, _ => pure ()

  -- 1. Peel trailing clauses right-to-left.
  let (s1, zones0, explicitZone, ctrlPreds, extraPreds) := peelNounTrailingClauses s0

  -- 2. Parse leading quantifier, optional `another`/`other`, and optional `target`.
  let s2 := (dropPrefixCI? s1 "each of ").getD s1
  let toks := (splitWords s2).map fun w => if w.endsWith "," then (w.dropEnd 1).copy else w
  if toks.isEmpty then return none
  let (idx0, quant, hasExplicitQuant, otherBeforeTarget, sawPluralLead, isTarget) := parseNounLeadingQuant toks
  let (idx, zones0, explicitZone) : Nat × ZoneSetSpec × Bool :=
    if !explicitZone && toks[idx0]?.map (fun t => lower (stripTrailingComma t)) == some "exiled" then
      (idx0 + 1, .exile, true)
    else (idx0, zones0, explicitZone)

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
  if let some v := exactValueMap.get? sl.low then return some v
  if let some n := parseIntWord? s then return some (.const n)
  if let some v := parseValueCombinator? parseValueExpr sl then return some v
  if let some v := parseValuePlayerMetric? parseObjectExpr? sl then return some v
  parseValueAggregateAndCounter? parseObjectExpr? sl

end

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
  if hcws : cws.size < 2 then return none
  else
    if hcws3 : cws.size >= 3 then
      if let some (kind, kLen) := CounterKind.ofPrefix [lower cws[cws.size - 2], lower cws[cws.size - 1]] then
        if kLen == 2 then
          let cntStr := String.intercalate " " (cws.extract 0 (cws.size - 2)).toList
          if let some v := parseCountVal? cntStr then
            return some (kind, v)
    if let some (kind, kLen) := CounterKind.ofPrefix [lower cws[cws.size - 1]] then
      if kLen == 1 then
        let cntStr := String.intercalate " " (cws.extract 0 (cws.size - 1)).toList
        if let some v := parseCountVal? cntStr then
          return some (kind, v)
    return none

end Mtg.Engine.Parser
