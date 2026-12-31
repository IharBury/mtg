import Std.Data.HashMap
import Mtg.Engine.Card.Cost
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprNounValue

/-!
# Stage-4 Compositional Cost Grammar (`CostGrammar`)
(CR 118, 601.2b/f/h, 606.2–6)

Compositional lowering of mana symbols/costs, loyalty symbols, counter phrases,
atomic/choice `CostItem`s, `CostSpec`, and `AdditionalCostSpec`, decoupled from
`Card.Keywords` so `ManaGrammar` and `StaticBoardReplRules` compile in parallel
with `KeywordGrammar`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine

/-- Parse one mana symbol `{W}`, `{2}`, `{G/U}`, `{2/W}`, `{X}`, `{C}` from the
front of `s`, returning the symbol and remaining trimmed text. -/
def parseManaSymbol? (s : String) : Option (ManaSymbol × String) :=
  let s := s.trimAscii.copy
  if !s.startsWith "{" then none
  else
    match (s.drop 1).copy.splitOn "}" with
    | [] => none
    | head :: rest =>
      let sym := head.trimAscii.copy.map Char.toUpper
      let after := (String.intercalate "}" rest).trimAscii.copy
      let color? : String → Option Color
        | "W" => some .white
        | "U" => some .blue
        | "B" => some .black
        | "R" => some .red
        | "G" => some .green
        | _ => none
      if sym == "X" then some (.x, after)
      else if sym == "C" then some (.colorless, after)
      else if sym == "S" then some (.snow, after)
      else if sym == "D" then some (.landDrop, after)
      else if sym == "L" then some (.legendary, after)
      else
        match sym.splitOn "/" with
        | [a, b, "P"] =>
          match color? a, color? b with
          | some ca, some cb => some (.hybridPhyrexian ca cb, after)
          | _, _ => none
        | [a, b] =>
          if a == "C" && b == "P" then some (.phyrexianColorless, after)
          else
          match color? a, color? b with
          | some ca, some cb => some (.hybrid ca cb, after)
          | some ca, none =>
            if b == "P" then some (.phyrexian ca, after)
            else none
          | none, some cb =>
            if a == "C" then some (.colorlessHybrid cb, after)
            else if a.all Char.isDigit && !a.isEmpty then some (.twobrid cb, after)
            else none
          | _, _ => none
        | _ =>
          match color? sym with
          | some c => some (.colored c, after)
          | none =>
            if sym.all Char.isDigit && !sym.isEmpty then
              sym.toNat?.map fun n => (.generic n, after)
            else none

/-- Parse a string consisting solely of mana symbols (`{1}{G}`, `{0}`, `{X}{R}`). -/
def parseManaCost? (s : String) : Option ManaCost :=
  let s := s.trimAscii.copy
  if s.isEmpty || !s.startsWith "{" then none
  else
    let rec go (left : String) (acc : Array ManaSymbol) : Option ManaCost :=
      if left.isEmpty then some { symbols := acc }
      else
        match parseManaSymbol? left with
        | none => none
        | some (sym, rest) =>
          if rest.length < left.length then go rest (acc.push sym) else none
    termination_by left.length
    go s #[]

/-- Parse a planeswalker loyalty symbol (`[+1]`, `[-2]`, `[−2]`, `[0]`, `[+X]`, `[-X]`). -/
def parseLoyaltySymbol? (raw : String) : Option LoyaltySymbol :=
  let s := raw.trimAscii.copy.replace "\u2212" "-"
  let inner? :=
    if s.startsWith "[" && s.endsWith "]" && s.length ≥ 3 then
      some (((s.drop 1).copy.dropEnd 1).copy.trimAscii.copy)
    else none
  match inner? with
  | none => none
  | some core =>
    let up := core.map Char.toUpper
    if up == "0" then some .zero
    else if up == "+X" then some .plusX
    else if up == "-X" then some .minusX
    else if up.startsWith "+" then
      let digits := (up.drop 1).copy
      if !digits.isEmpty && digits.all Char.isDigit then digits.toNat?.map .plus else none
    else if up.startsWith "-" then
      let digits := (up.drop 1).copy
      if !digits.isEmpty && digits.all Char.isDigit then digits.toNat?.map .minus else none
    else none

/-- Parse a cost counter phrase (`"any number of +1/+1 counters"`, `"X charge counters"`, `"a counter"`). -/
def parseCounterPhrase? (raw : String) : Option (CostCountSpec × Option CounterKind) := Id.run do
  let s := lower (cleanClause raw)
  if let some rest := dropPrefixCI? s "any number of " then
    let ws := (splitWords rest).toList
    if let some (k, consumed) := CounterKind.ofPrefix ws then
      let tail := ws.drop consumed
      if tail == ["counter"] || tail == ["counters"] || tail.isEmpty then
        return some (.anyNumber, some k)
    if rest == "counters" || rest == "counter" then
      return some (.anyNumber, none)
  if let some rest := dropPrefixCI? s "one or more " then
    let ws := (splitWords rest).toList
    if let some (k, consumed) := CounterKind.ofPrefix ws then
      let tail := ws.drop consumed
      if tail == ["counter"] || tail == ["counters"] || tail.isEmpty then
        return some (.oneOrMore, some k)
    if rest == "counters" || rest == "counter" then
      return some (.oneOrMore, none)
  let ws := (splitWords s).toList
  if let some (n, k, consumed) := CounterKind.matchPhrase ws then
    if consumed == ws.length then
      return some (.exact n, some k)
  match ws with
  | ["a", "counter"] | ["one", "counter"] | ["1", "counter"] =>
    return some (.exact 1, none)
  | [nWord, "counters"] =>
    if nWord == "x" then return some (.count .chosenX, none)
    if let some n := parseNatWord? nWord then return some (.exact n, none)
  | nWord :: rest =>
    if nWord == "x" then
      if let some (k, consumed) := CounterKind.ofPrefix rest then
        let tail := rest.drop consumed
        if tail == ["counter"] || tail == ["counters"] then
          return some (.count .chosenX, some k)
    else if let some n := parseNatWord? nWord then
      if let some (k, consumed) := CounterKind.ofPrefix rest then
        let tail := rest.drop consumed
        if tail == ["counter"] || tail == ["counters"] then
          return some (.exact n, some k)
  | _ => pure ()
  return none

private def nounQuantToCostCount : NounQuantifier → Option CostCountSpec
  | .singular => some (.exact 1)
  | .exact n => some (.exact n)
  | .anyNumber => some .anyNumber
  | _ => none

private def exactSacrificeMap : Std.HashMap String (CostCountSpec × SelfOrFilter) :=
  Std.HashMap.ofList [
    ("a creature", (.exact 1, .filter (.hasType .creature))),
    ("another creature", (.exact 1, .filter (.all #[.otherThan .this, .hasType .creature]))),
    ("an artifact", (.exact 1, .filter (.hasType .artifact))),
    ("another artifact", (.exact 1, .filter (.all #[.otherThan .this, .hasType .artifact]))),
    ("a legendary artifact", (.exact 1, .filter (.all #[.hasSupertype .legendary, .hasType .artifact]))),
    ("a legendary artifact or legendary creature", (.exact 1, .filter (.all #[.hasSupertype .legendary, .any #[.hasType .artifact, .hasType .creature]]))),
    ("a legendary creature or legendary artifact", (.exact 1, .filter (.all #[.hasSupertype .legendary, .any #[.hasType .artifact, .hasType .creature]]))),
    ("an artifact or creature", (.exact 1, .filter (.any #[.hasType .artifact, .hasType .creature]))),
    ("an artifact or a creature", (.exact 1, .filter (.any #[.hasType .artifact, .hasType .creature]))),
    ("a creature or artifact", (.exact 1, .filter (.any #[.hasType .creature, .hasType .artifact]))),
    ("a creature or an artifact", (.exact 1, .filter (.any #[.hasType .creature, .hasType .artifact]))),
    ("another creature or artifact", (.exact 1, .filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))),
    ("another artifact or creature", (.exact 1, .filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))),
    ("another creature or token", (.exact 1, .filter (.all #[.otherThan .this, .any #[.hasType .creature, .isToken true]]))),
    ("another token or creature", (.exact 1, .filter (.all #[.otherThan .this, .any #[.isToken true, .hasType .creature]]))),
    ("a token or a land", (.exact 1, .filter (.any #[.isToken true, .hasType .land]))),
    ("a token or land", (.exact 1, .filter (.any #[.isToken true, .hasType .land]))),
    ("a land or a token", (.exact 1, .filter (.any #[.hasType .land, .isToken true]))),
    ("a land or token", (.exact 1, .filter (.any #[.hasType .land, .isToken true]))),
    ("a creature or planeswalker", (.exact 1, .filter (.any #[.hasType .creature, .hasType .planeswalker]))),
    ("a creature or a planeswalker", (.exact 1, .filter (.any #[.hasType .creature, .hasType .planeswalker]))),
    ("another creature or planeswalker", (.exact 1, .filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .planeswalker]]))),
    ("an artifact or land", (.exact 1, .filter (.any #[.hasType .artifact, .hasType .land]))),
    ("an artifact or a land", (.exact 1, .filter (.any #[.hasType .artifact, .hasType .land]))),
    ("an equipment attached to this creature", (.exact 1, .filter (.all #[.hasSubtype (.literal .equipment), .attachedTo .this]))),
    ("an equipment attached to ~", (.exact 1, .filter (.all #[.hasSubtype (.literal .equipment), .attachedTo .this]))),
    ("a permanent", (.exact 1, .filter .anyObject))
  ]

private def isGrantorObjectPhrase (raw : String) : Bool :=
  let l := lower (stripTrailingPeriod (cleanClause raw))
  l == "the permanent that granted this ability" || l == "the source that granted this ability"

private def parseSacrificePhraseCore? (s : String) : Option (CostCountSpec × SelfOrFilter) := Id.run do
  if isGrantorObjectPhrase s then
    return some (.exact 1, .grantor)
  if isSelfObjectPhrase s then
    return some (.exact 1, .self)
  let sl := LowerSlice.of s
  if let some hit := exactSacrificeMap.get? sl.low then
    return some hit
  if let some rest := sl.dropPrefixLow? "half the " then
    let (core, isUp) : String × Bool :=
      match (dropSuffixCI? rest ", rounded up").orElse (fun _ => dropSuffixCI? rest " rounded up") with
      | some pre => (pre, true)
      | none =>
        ((dropSuffixCI? rest ", rounded down").orElse (fun _ => dropSuffixCI? rest " rounded down") |>.getD rest, false)
    if let some np := parseNounPhrase core then
      if !np.isTarget then
        let filterPred : ObjectPred :=
          match np.filter.pred with
          | .all ps => ObjectPred.andAll (ps.filter (· != .controlledBy .you))
          | other => other
        let countExpr : ValueExpr :=
          let total := ValueExpr.aggregate .count .one np.filter.toExpr
          if isUp then .binary .divCeil total (.const 2)
          else .binary .divFloor total (.const 2)
        return some (.count countExpr, .filter filterPred)
  if let some rest := sl.dropPrefixLow? "another " then
    if let some sub := CardSubtype.ofOracle? rest then
      return some (.exact 1, .filter (.all #[.otherThan .this, .hasSubtype (.literal sub)]))
  if let [nWord, subWord] := (splitWords s).toList then
    if let some n := parseNatWord? nWord then
      if n ≥ 1 then
        let sub? := (CardSubtype.ofOracle? subWord).orElse fun _ =>
          if subWord.endsWith "s" then CardSubtype.ofOracle? (subWord.dropEnd 1).copy else none
        if let some sub := sub? then
          return some (.exact n, .filter (.hasSubtype (.literal sub)))
  if let some rest := sl.dropPrefixLow? "x " then
    if let some np := parseNounPhrase ("two " ++ rest) then
      if !np.isTarget then
        return some (.count .chosenX, .filter np.filter.pred)
  if let some rest := sl.dropPrefixLow? "one or more " then
    if let some np := parseNounPhrase ("two " ++ rest) then
      if !np.isTarget then
        return some (.oneOrMore, .filter np.filter.pred)
  if let some nWord := sl.dropSuffixLow? " permanents" then
    if let some n := parseNatWord? nWord then
      return some (.exact n, .filter .anyObject)
  if let some np := parseNounPhrase s then
    if !np.isTarget then
      if let some cnt := nounQuantToCostCount np.quantifier then
        return some (cnt, .filter np.filter.pred)
  return none

private def parseSacrificePhrase? (raw : String) : Option (CostCountSpec × SelfOrFilter) :=
  let s0 := stripTrailingPeriod (cleanClause raw)
  let s1 := (dropSuffixCI? s0 " of their choice").orElse (fun _ => dropSuffixCI? s0 " of your choice") |>.getD s0
  let (s2, distinctNames) : String × Bool :=
    match dropSuffixCI? s1 " with different names" with
    | some pre => (pre, true)
    | none => (s1, false)
  let s := (dropSuffixCI? s2 " of their choice").orElse (fun _ => dropSuffixCI? s2 " of your choice") |>.getD s2
  match parseSacrificePhraseCore? s with
  | none => none
  | some (cnt, sf) =>
    if !distinctNames then some (cnt, sf)
    else match cnt with
      | .count v => some (.countDistinctNames v, sf)
      | other => some (other, sf)

private def exactDiscardMap : Std.HashMap String (CostCountSpec × DiscardCostTarget) :=
  Std.HashMap.ofList [
    ("a card", (.exact 1, .hand)),
    ("another card", (.exact 1, .hand)),
    ("one card", (.exact 1, .hand)),
    ("1 card", (.exact 1, .hand)),
    ("your hand", (.anyNumber, .entireHand)),
    ("a nonland card", (.exact 1, .matching (.not (.hasType .land)))),
    ("a legendary card", (.exact 1, .matching (.hasSupertype .legendary))),
    ("an enchantment, instant, or sorcery card", (.exact 1, .matching (.any #[.hasType .enchantment, .hasType .instant, .hasType .sorcery]))),
    ("a legendary card that has the same name as a legendary permanent you control",
      (.exact 1, .matching (.all #[.hasSupertype .legendary, .shares .name (.inZones .battlefield (.all #[.hasSupertype .legendary, .controlledBy .you]))]))),
    ("a legendary card with the same name as a legendary permanent you control",
      (.exact 1, .matching (.all #[.hasSupertype .legendary, .shares .name (.inZones .battlefield (.all #[.hasSupertype .legendary, .controlledBy .you]))])))
  ]

private def parseDiscardPhrase? (raw : String) : Option (CostCountSpec × DiscardCostTarget) := Id.run do
  let s := stripTrailingPeriod (cleanClause raw)
  if isSelfObjectPhrase s then
    return some (.exact 1, .self)
  let sl := LowerSlice.of s
  if let some hit := exactDiscardMap.get? sl.low then
    return some hit
  if let some core := sl.dropSuffixLow? " at random" then
    let cLow := lower core
    if cLow == "a card" || cLow == "one card" || cLow == "1 card" then
      return some (.exact 1, .random)
    if let some nWord := dropSuffixCI? cLow " cards" then
      if let some n := parseNatWord? nWord then
        return some (.exact n, .random)
  if sl.low == "x cards" then
    return some (.count .chosenX, .hand)
  if let some nWord := sl.dropSuffixLow? " cards" then
    if let some n := parseNatWord? nWord then
      return some (.exact n, .hand)
  if let some rest := sl.dropPrefixLow? "one or more " then
    let rLow := lower rest
    if rLow == "cards" || rLow == "card" then
      return some (.oneOrMore, .hand)
    if let some np := parseNounPhrase ("two " ++ rest) then
      if !np.isTarget then
        let pred :=
          match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
        if pred == .anyObject then return some (.oneOrMore, .hand)
        else return some (.oneOrMore, .matching pred)
  if let some np := parseNounPhrase s then
    if !np.isTarget then
      if let some cnt := nounQuantToCostCount np.quantifier then
        return some (cnt, .matching np.filter.pred)
  return none

private def parsePutCostItem? (rest : String) : Option CostItem := Id.run do
  if let some (cntStr, tgtStr) := splitLastCI? rest " on " then
    if let some (cntSpec, some kind) := parseCounterPhrase? cntStr then
      let amt? : Option ValueExpr :=
        match cntSpec with
        | .count v => some v
        | _ => none
      if let some amt := amt? then
        if isSelfObjectPhrase tgtStr then
          return some (.putCounters amt kind .self)
        else if let some np := parseNounPhrase tgtStr then
          return some (.putCounters amt kind (.filter np.filter.pred))
  let rSl := LowerSlice.of rest
  let posAndObj? : Option (LibraryPosition × String) :=
    (rSl.dropSuffixLow? " on the bottom of your library").map (LibraryPosition.bottom, ·)
    |>.orElse fun _ => (rSl.dropSuffixLow? " on the bottom of its owner's library").map (LibraryPosition.bottom, ·)
    |>.orElse fun _ => (rSl.dropSuffixLow? " on top of your library").map (LibraryPosition.top, ·)
    |>.orElse fun _ => (rSl.dropSuffixLow? " on top of its owner's library").map (LibraryPosition.top, ·)
  if let some (pos, objPart) := posAndObj? then
    let (objStr, zones) : String × ZoneSetSpec :=
      if let some pre := dropSuffixCI? objPart " from your graveyard" then (pre, .yourGraveyard)
      else if let some pre := dropSuffixCI? objPart " from your hand" then (pre, .yourHand)
      else (objPart, .battlefield)
    if isGrantorObjectPhrase objStr then
      return some (.putOnLibrary (.exact 1) zones .grantor pos)
    else if isSelfObjectPhrase objStr then
      return some (.putOnLibrary (.exact 1) zones .self pos)
    else if let some np := parseNounPhrase objStr then
      if !np.isTarget then
        if let some cnt := nounQuantToCostCount np.quantifier then
          let z := if zones == .battlefield && np.filter.zones != .battlefield then np.filter.zones else zones
          return some (.putOnLibrary cnt z (.filter np.filter.pred) pos)
  let gyObj? : Option String :=
    (rSl.dropSuffixLow? " into that player's graveyard")
    |>.orElse fun _ => rSl.dropSuffixLow? " into its owner's graveyard"
    |>.orElse fun _ => rSl.dropSuffixLow? " into their owners' graveyards"
    |>.orElse fun _ => rSl.dropSuffixLow? " into your graveyard"
  if let some objPart := gyObj? then
    let (objStr, zones) : String × ZoneSetSpec :=
      if let some pre := dropSuffixCI? objPart " from exile" then (pre, .exile)
      else if let some pre := dropSuffixCI? objPart " from your hand" then (pre, .yourHand)
      else (objPart, .exile)
    let oLow := lower (cleanClause objStr)
    if let some countStr := (dropSuffixCI? oLow " an opponent owns").orElse fun _ =>
        dropSuffixCI? oLow " your opponents own" then
      let cLow := lower (cleanClause countStr)
      let cnt? : Option CostCountSpec :=
        if cLow == "a card" || cLow == "one card" then some (.exact 1)
        else if let some nStr := dropSuffixCI? cLow " cards" then
          (parseNatWord? nStr).map fun n => .exact n
        else none
      if let some cnt := cnt? then
        return some (.putIntoGraveyard cnt { zones := zones.zones, owner := .matching .opponent } (.filter (.isKind .card)))
    else if isSelfObjectPhrase objStr then
      return some (.putIntoGraveyard (.exact 1) zones .self)
    else if let some np := parseNounPhrase objStr then
      if !np.isTarget then
        if let some cnt := nounQuantToCostCount np.quantifier then
          let z := if zones == .exile && np.filter.zones != .battlefield then np.filter.zones else zones
          return some (.putIntoGraveyard cnt z (.filter np.filter.pred))
  return none

private def parseExileCostItem? (rest : String) : Option CostItem := Id.run do
  let rSl := LowerSlice.of rest
  if rSl.low == "this spell" then
    return some (.exile (.exact 1) .stack .self false)
  if let some preGy := rSl.dropSuffixLow? " from your graveyard" then
    if let some (headStr, nameStr) := splitFirstCI? preGy " named " then
      match (headStr.splitOn " ").filter (!·.isEmpty) with
      | [h0, h1] =>
        let nounLow := lower h1
        if nounLow == "card" || nounLow == "cards" || nounLow == "permanent" || nounLow == "permanents" then
          if let some n := parseNatWord? h0 then
            return some (.exile (.count (.const n)) .yourGraveyard (.filter (.named (.literal nameStr.trimAscii.copy))) false)
      | [h0, h1, h2] =>
        let midLow := lower h1
        let nounLow := lower h2
        if midLow == "other" && (nounLow == "card" || nounLow == "cards" || nounLow == "permanent" || nounLow == "permanents") then
          if let some n := parseNatWord? h0 then
            return some (.exile (.count (.const n)) .yourGraveyard (.filter (.all #[.otherThan .this, .named (.literal nameStr.trimAscii.copy)])) false)
      | _ => pure ()
    if isSelfObjectPhrase preGy then
      return some (.exile (.exact 1) .yourGraveyard .self false)
    if lower preGy == "another creature card" then
      return some (.exile (.exact 1) .yourGraveyard
        (.filter (.all #[.otherThan .this, .hasType .creature, .isKind .card])) false)
  if let some obj := rSl.dropSuffixLow? " from your hand" then
    if isSelfObjectPhrase obj then
      return some (.exile (.exact 1) .yourHand .self false)
  if let some (lhs0, rhs0) := rSl.splitFirstLow? " with " false then
    let rhs :=
      ((dropSuffixCI? rhs0 " from your graveyard").orElse fun _ =>
        (dropSuffixCI? rhs0 " from your hand").orElse fun _ => some rhs0) |>.getD rhs0
    -- `"Exile any number of other cards from your graveyard with four or more card types among them"` (Nethergoyf)
    if let some ctPart := dropSuffixCI? rhs " or more card types among them" then
      if let some n := parseNatWord? ctPart then
        let zones : ZoneSetSpec :=
          if rSl.low.contains "graveyard" then .yourGraveyard
          else if rSl.low.contains "hand" then .yourHand
          else .battlefield
        let lhsStrip := ((dropSuffixCI? lhs0 " from your graveyard").orElse fun _ =>
          (dropSuffixCI? lhs0 " from your hand").orElse fun _ => some lhs0) |>.getD lhs0
        let pred :=
          match parseNounPhrase lhsStrip with
          | some np => np.filter.pred
          | none => .isKind .card
        return some (.exile (.distinctCardTypesAtLeast n) zones (.filter pred) false)
    -- `"Exile any number of <cards> from your graveyard with total mana value N or greater"` (The Capitoline Triad)
    -- and `"Exile one or more <objs> with total mana value X"` (Fabrication Foundry)
    if let some mvPart := dropPrefixCI? rhs "total mana value " then
      let zones : ZoneSetSpec :=
        if rSl.low.contains "graveyard" then .yourGraveyard
        else if rSl.low.contains "hand" then .yourHand
        else .battlefield
      let lhsStrip := ((dropSuffixCI? lhs0 " from your graveyard").orElse fun _ =>
        (dropSuffixCI? lhs0 " from your hand").orElse fun _ => some lhs0) |>.getD lhs0
      let pred :=
        match parseNounPhrase lhsStrip with
        | some np => np.filter.pred
        | none => .isKind .card
      if let some nStr := (dropSuffixCI? mvPart " or greater").orElse fun _ => dropSuffixCI? mvPart " or more" then
        if let some n := parseNatWord? nStr then
          return some (.exile (.totalManaValueAtLeast (.const n)) zones (.filter pred) false)
      else if let some v := parseCountVal? mvPart then
        let nonEmpty := (lower lhsStrip).startsWith "one or more "
        return some (.exile (.totalManaValueExact v nonEmpty) zones (.filter pred) false)
    if let some symPart := dropSuffixCI? rhs " mana symbols among their mana costs" then
      if let some (nStr, colStr) := splitFirstCI? symPart " or more " then
        if let some n := parseNatWord? nStr then
          let col? := parseColorWord? colStr
          let pred :=
            match col? with
            | some col => ObjectPred.all #[.hasColor (.literal col), .isKind .card]
            | none => .isKind .card
          let zones : ZoneSetSpec :=
            if rSl.low.contains "graveyard" then .yourGraveyard
            else if rSl.low.contains "hand" then .yourHand
            else .battlefield
          return some (.exile (.totalManaSymbolsAtLeast col? (.const n)) zones (.filter pred) false)
  if isGrantorObjectPhrase rest then
    return some (.exile (.exact 1) .battlefield .grantor false)
  if isSelfObjectPhrase rest then
    return some (.exile (.exact 1) .battlefield .self false)
  if let some xRest := rSl.dropPrefixLow? "x " then
    if let some np := parseNounPhrase ("two " ++ xRest) then
      if !np.isTarget then
        return some (.exile (.count .chosenX) np.filter.zones (.filter np.filter.pred) false)
  if let some oneRest0 := rSl.dropPrefixLow? "one or more " then
    let (oneRest, explicitZone?) : String × Option ZoneSetSpec :=
      match dropSuffixCI? oneRest0 " from your graveyard" with
      | some pre => (pre, some .yourGraveyard)
      | none =>
        match dropSuffixCI? oneRest0 " from your hand" with
        | some pre => (pre, some .yourHand)
        | none => (oneRest0, none)
    if let some np := parseNounPhrase ("two " ++ oneRest) then
      if !np.isTarget then
        return some (.exile .oneOrMore (explicitZone?.getD np.filter.zones) (.filter np.filter.pred) false)
  let restClean := (rSl.dropSuffixLow? " face up").getD rest
  if let some np := parseNounPhrase restClean then
    if !np.isTarget then
      if let some cnt := nounQuantToCostCount np.quantifier then
        return some (.exile cnt np.filter.zones (.filter np.filter.pred) false)
  return none

private def parseTapCostItem? (rest : String) : Option CostItem := Id.run do
  let rSl := LowerSlice.of rest
  if isGrantorObjectPhrase rest then
    return some .tapGrantor
  if let some (objStr, powStr) := rSl.splitFirstLow? " with total power " false then
    if let some nStr := dropSuffixCI? powStr " or more" then
      if let some n := parseNatWord? nStr then
        let isOther := (lower objStr).contains "other "
        let basePred : ObjectPred :=
          if isOther then
            .all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you]
          else
            .all #[.hasType .creature, .tapped false, .controlledBy .you]
        return some (.tapObjects (.totalPowerAtLeast (.const n)) basePred)
  if rSl.low == "an untapped creature you control" then
    return some (.tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you]))
  if rSl.low == "two untapped artifacts you control" then
    return some (.tapObjects (.exact 2) (.all #[.hasType .artifact, .tapped false, .controlledBy .you]))
  if let some preShare := rSl.dropSuffixLow? " that share a creature type" then
    if let some np := parseNounPhrase preShare then
      if !np.isTarget then
        match nounQuantToCostCount np.quantifier with
        | some (.count (.const n)) =>
          return some (.tapObjects (.countSharingCreatureType n.toNat) np.filter.pred)
        | _ => pure ()
  if let some xRest := rSl.dropPrefixLow? "x " then
    if let some np := parseNounPhrase ("two " ++ xRest) then
      if !np.isTarget then
        return some (.tapObjects (.count .chosenX) np.filter.pred)
  if let some np := parseNounPhrase rest then
    if !np.isTarget then
      if let some cnt := nounQuantToCostCount np.quantifier then
        return some (.tapObjects cnt np.filter.pred)
  return none

private def parseUntapCostItem? (rest : String) : Option CostItem := Id.run do
  let rSl := LowerSlice.of rest
  if let some xRest := rSl.dropPrefixLow? "x " then
    if let some np := parseNounPhrase ("two " ++ xRest) then
      if !np.isTarget then
        return some (.untapObjects (.count .chosenX) np.filter.pred)
  if let some np := parseNounPhrase rest then
    if !np.isTarget then
      if let some cnt := nounQuantToCostCount np.quantifier then
        return some (.untapObjects cnt np.filter.pred)
  return none

private def parseReturnCostItem? (rest : String) : Option CostItem := Id.run do
  let rSl := LowerSlice.of rest
  let objStr? :=
    (rSl.dropSuffixLow? " to its owner's hand").orElse fun _ =>
    (rSl.dropSuffixLow? " to their owners' hands").orElse fun _ =>
    (rSl.dropSuffixLow? " to their owner's hand").orElse fun _ =>
    rSl.dropSuffixLow? " to your hand"
  if let some objStr := objStr? then
    if isGrantorObjectPhrase objStr then
      return some (.returnToHand (.exact 1) .grantor)
    if isSelfObjectPhrase objStr then
      return some (.returnToHand (.exact 1) .self)
    if lower objStr == "an unblocked attacking creature you control" then
      return some (.returnToHand (.exact 1) (.filter (.all #[
        .hasType .creature, .combatRole .unblocked, .controlledBy .you
      ])))
    if let some np := parseNounPhrase objStr then
      if !np.isTarget then
        if let some cnt := nounQuantToCostCount np.quantifier then
          return some (.returnToHand cnt (.filter np.filter.pred))
  return none

private def parseRevealCostItem? (rest0 : String) : Option CostItem := do
  let rLow := lower (cleanClause rest0)
  if rLow == "the creature type you chose" || rLow == "the chosen creature type" then
    return .revealSecretChoice
  if rLow == "the player you chose" || rLow == "the chosen player" then
    return .revealSecretPlayer
  if rLow == "this card from your hand" || rLow == "this card" ||
      rLow == "this permanent from your hand" || rLow == "this permanent" then
    return .revealSelf
  let rest := (dropSuffixCI? rest0 " from your hand").getD rest0
  let np ← parseNounPhrase rest
  guard (!np.isTarget)
  let cnt ← nounQuantToCostCount np.quantifier
  let pred :=
    match np.filter.pred with
    | .isKind .card => .anyObject
    | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
    | other => other
  return .reveal cnt pred

/-- Parse one atomic or choice-combinator `CostItem` from normalized Oracle text
(CR 118, 606.2–6, 701.4, 701.9, 701.21, 701.26, 701.59, 701.67, 702.122, 702.190, 702.194). -/
def parseCostItem (raw : String) : Option CostItem := Id.run do
  let s := stripTrailingPeriod (stripReminderText raw)
  if s.isEmpty then return none
  let sl := LowerSlice.of s
  let lowS := sl.low

  if lowS == "{t}" then return some .tapSelf
  if lowS == "{q}" then return some .untapSelf
  if lowS == "forage" then return some .forage
  if let some sym := parseLoyaltySymbol? s then return some (.loyalty sym)
  if let some mc := parseManaCost? s then return some (.mana mc)
  if let some (baseStr, eachPart) := sl.splitFirstLow? " plus an additional {1} for each " then
    if let some { symbols := #[.generic n] } := parseManaCost? (cleanClause baseStr) then
      if let some v := (parseValueExpr ("for each " ++ eachPart)).orElse (fun _ => parseValueExpr eachPart) then
        return some (.payGenericValue (.binary .add (.const (Int.ofNat n)) v))
  if let some eachPart := sl.dropPrefixLow? "{1} for each " then
    let eLow := lower eachPart
    if eLow == "{e} paid this way" || eLow == "that amount" then
      return some (.payGenericValue .eventAmount)
    if eLow == "card in your graveyard" then
      return some (.payGenericValue (.playerMetric .graveyardSize .you))
    if let some v := (parseValueExpr ("for each " ++ eachPart)).orElse (fun _ => parseValueExpr eachPart) then
      return some (.payGenericValue v)
  if let some rest := sl.dropPrefixLow? "pay " then
    if let some (mcStr, boundStr) := splitFirstCI? rest ", where x is less than or equal to " then
      if let some mc := parseManaCost? mcStr then
        if let some v := parseValueExpr boundStr then
          return some (.manaBoundedX mc v)
    if let some mc := parseManaCost? rest then
      return some (.mana mc)
    -- Written-out repeated single mana symbol (`"Pay six {C}"`, e.g. Emrakul, the World Anew).
    if let [nWord, symStr] := (splitWords rest).toList then
      if let some n := parseNatWord? nWord then
        if n ≥ 1 then
          if let some (sym, tail) := parseManaSymbol? symStr then
            if tail.isEmpty then
              return some (.mana { symbols := Array.replicate n sym })
    -- Energy counter payment (`{E}`, `{E}{E}`, `six {E}`, `one or more {E}`, `any amount of {E}`, `an amount of {E} equal to <val>`)
    let rLow := lower (rest.trimAscii.copy)
    if rLow.contains "{e}" then
      if rLow == "one or more {e}" then
        return some (.payPlayerCounters .oneOrMore .energy)
      if rLow == "any amount of {e}" then
        return some (.payPlayerCounters .anyNumber .energy)
      if let some valStr := dropPrefixCI? (rest.trimAscii.copy) "an amount of {e} equal to " then
        if let some v := parseValueExpr valStr then
          return some (.payPlayerCounters (.count v) .energy)
      if rLow.startsWith "{e}" && rLow.endsWith "{e}" && rLow.length % 3 == 0 then
        let cnt := rLow.length / 3
        if cnt ≥ 1 && String.join (List.replicate cnt "{e}") == rLow then
          return some (.payPlayerCounters (.exact cnt) .energy)
      if let some preE := dropSuffixCI? (rest.trimAscii.copy) " {e}" then
        if let some n := parseNatWord? preE then
          return some (.payPlayerCounters (.exact n) .energy)
        if let some v := parseValueExpr preE then
          return some (.payPlayerCounters (.count v) .energy)
    if let some (baseStr, eachPart) := splitFirstCI? rest " plus an additional {1} for each " then
      if let some { symbols := #[.generic n] } := parseManaCost? (cleanClause baseStr) then
        if let some v := (parseValueExpr ("for each " ++ eachPart)).orElse (fun _ => parseValueExpr eachPart) then
          return some (.payGenericValue (.binary .add (.const (Int.ofNat n)) v))
    if let some eachPart := dropPrefixCI? rest "{1} for each " then
      let eLow := lower eachPart
      if eLow == "{e} paid this way" || eLow == "that amount" then
        return some (.payGenericValue .eventAmount)
      if eLow == "card in your graveyard" then
        return some (.payGenericValue (.playerMetric .graveyardSize .you))
      if let some v := (parseValueExpr ("for each " ++ eachPart)).orElse (fun _ => parseValueExpr eachPart) then
        return some (.payGenericValue v)
    if rLow == "half your life, rounded up" || rLow == "half your life total, rounded up" then
      return some (.payLife (.binary .divCeil (.playerMetric .life .you) (.const 2)))
    if rLow == "half your life, rounded down" || rLow == "half your life total, rounded down" then
      return some (.payLife (.binary .divFloor (.playerMetric .life .you) (.const 2)))
    if let some valStr := dropPrefixCI? rest "life equal to " then
      if let some v := parseValueExpr valStr then
        return some (.payLife v)
    if let some amtStr := dropSuffixCI? rest " life" then
      let aLow := lower amtStr
      if aLow == "any amount of" then
        return some .payAnyLife
      if aLow == "that amount" || aLow == "that much" then
        return some (.payLife .eventAmount)
      if let some v := parseValueExpr amtStr then
        return some (.payLife v)
    if let some manaStr := dropPrefixCI? rest "any amount of " then
      match lower (manaStr.trimAscii.copy) with
      | "{w}" => return some (.payAnyMana .white)
      | "{u}" => return some (.payAnyMana .blue)
      | "{b}" => return some (.payAnyMana .black)
      | "{r}" => return some (.payAnyMana .red)
      | "{g}" => return some (.payAnyMana .green)
      | _ => pure ()

  if let some rest := sl.dropPrefixLow? "waterbend " then
    let cleanRest := rest.trimAscii.copy
    if cleanRest.startsWith "{" && cleanRest.endsWith "}" then
      let inner := ((cleanRest.drop 1).copy.dropEnd 1).copy
      if let some v := parseValueExpr inner then
        return some (.waterbend v)
    if let some v := parseValueExpr cleanRest then
      return some (.waterbend v)

  if let some rest := sl.dropPrefixLow? "blight " then
    if let some v := parseCountVal? rest then
      return some (.blight v)
    if let some v := parseValueExpr rest then
      return some (.blight v)

  if let some rest := sl.dropPrefixLow? "choose a creature type and behold " then
    let tail? : Option (String × Bool) :=
      ((dropSuffixCI? rest " creatures of that type").orElse fun _ => dropSuffixCI? rest " creature of that type").map (·, true)
      |>.orElse fun _ => (dropSuffixCI? rest " of that type").map (·, false)
    if let some (cntStr, creaturesOnly) := tail? then
      let cnt? : Option Nat :=
        if lower cntStr == "a" || lower cntStr == "an" then some 1
        else parseNatWord? cntStr
      if let some n := cnt? then
        return some (.chooseTypeAndBehold n creaturesOnly)

  if let some rest := sl.dropPrefixLow? "behold " then
    let (core, exileBeheld) :=
      match dropSuffixCI? rest " and exile it" with
      | some c => (c, true)
      | none => (rest, false)
    let (cnt, subStr0) : Nat × String :=
      if let some r := dropPrefixCI? core "an " then (1, r)
      else if let some r := dropPrefixCI? core "a " then (1, r)
      else
        match (splitWords core).toList with
        | nWord :: restWs =>
          match parseNatWord? nWord with
          | some n => if !restWs.isEmpty then (n, String.intercalate " " restWs) else (1, core)
          | none => (1, core)
        | _ => (1, core)
    let subStr :=
      ((dropSuffixCI? subStr0 " creatures").orElse fun _ => dropSuffixCI? subStr0 " creature").getD subStr0
    if let some sub := CardSubtype.ofOracle? subStr then
      return some (.behold sub cnt exileBeheld)

  if let some rest := sl.dropPrefixLow? "get " then
    let rLow := lower rest
    if rLow == "a poison counter" || rLow == "one poison counter" || rLow == "1 poison counter" then
      return some (.putCounters (.const 1) .poison .payer)
    if let some nWord := dropSuffixCI? rLow " poison counters" then
      if let some n := parseNatWord? nWord then
        return some (.putCounters (.const n) .poison .payer)

  if let some rest := sl.dropPrefixLow? "put " then
    if let some item := parsePutCostItem? rest then return some item

  if let some rest := sl.dropPrefixLow? "remove " then
    if let some (cntStr, fromStr) := (splitLastCI? rest " from among ").orElse
        (fun _ => splitLastCI? rest " from ") then
      let resolveFrom (cntSpec : CostCountSpec) (kind? : Option CounterKind)
          (allowedKinds : Array CounterKind := #[]) : Option CostItem :=
        if isGrantorObjectPhrase fromStr then
          some (.removeCounters cntSpec kind? .grantor .battlefield allowedKinds)
        else if isSelfObjectPhrase fromStr then
          some (.removeCounters cntSpec kind? .self .battlefield allowedKinds)
        else if let some np := parseNounPhrase fromStr then
          some (.removeCounters cntSpec kind? (.filter np.filter.pred) np.filter.zones allowedKinds)
        else none
      if let some (cntSpec, kind?) := parseCounterPhrase? cntStr then
        if let some item := resolveFrom cntSpec kind? then return some item
      -- Disjunctive counter kinds (`Ion Storm`: `"a +1/+1 counter or a charge counter"`)
      let orParts := (cntStr.splitOn " or ").map (·.trimAscii.copy) |>.filter (!·.isEmpty)
      if orParts.length ≥ 2 then
        let mut sharedCnt? : Option CostCountSpec := none
        let mut kinds : Array CounterKind := #[]
        let mut ok := true
        for p in orParts do
          match parseCounterPhrase? p with
          | some (c, some k) =>
            match sharedCnt? with
            | none => sharedCnt? := some c; kinds := kinds.push k
            | some c0 => if c == c0 then kinds := kinds.push k else ok := false
          | _ => ok := false
        if ok && kinds.size ≥ 2 then
          if let some c0 := sharedCnt? then
            if let some item := resolveFrom c0 none kinds then return some item

  if let some rest := sl.dropPrefixLow? "collect evidence " then
    if let some n := parseNatWord? rest then
      return some (.exile (.totalManaValueAtLeast (.const n)) .yourGraveyard (.filter (.isKind .card)) true)
    if let some valStr := (dropPrefixCI? rest "x, where x is ").orElse (fun _ => dropPrefixCI? rest "x where x is ") then
      if let some v := parseValueExpr valStr then
        return some (.exile (.totalManaValueAtLeast v) .yourGraveyard (.filter (.isKind .card)) true)
    if let some v := parseValueExpr rest then
      return some (.exile (.totalManaValueAtLeast v) .yourGraveyard (.filter (.isKind .card)) true)

  if let some rest := sl.dropPrefixLow? "sacrifice " then
    if let some (cnt, what) := parseSacrificePhrase? rest then
      return some (.sacrifice cnt what)

  if let some rest := sl.dropPrefixLow? "discard " then
    if let some (cnt, what) := parseDiscardPhrase? rest then
      return some (.discard cnt what)

  if let some rest := sl.dropPrefixLow? "exert " then
    if isSelfObjectPhrase rest then
      return some .exertSelf

  if let some rest := sl.dropPrefixLow? "exile " then
    if let some item := parseExileCostItem? rest then return some item

  if let some rest := sl.dropPrefixLow? "tap " then
    if let some item := parseTapCostItem? rest then return some item

  if let some rest := sl.dropPrefixLow? "untap " then
    if let some item := parseUntapCostItem? rest then return some item

  if let some rest := sl.dropPrefixLow? "return " then
    if let some item := parseReturnCostItem? rest then return some item

  if let some rest0 := sl.dropPrefixLow? "reveal " then
    if let some item := parseRevealCostItem? rest0 then return some item

  if let some rest := sl.dropPrefixLow? "unattach " then
    if let some (whatStr, fromStr) := splitLastCI? rest " from " then
      let fromObj? : Option SelfOrFilter :=
        if isGrantorObjectPhrase fromStr then some .grantor
        else if isSelfObjectPhrase fromStr then some .self
        else (parseNounPhrase fromStr).map fun np => .filter np.filter.pred
      if let some fromObj := fromObj? then
        if let some np := parseNounPhrase whatStr then
          if !np.isTarget then
            if let some cnt := nounQuantToCostCount np.quantifier then
              return some (.unattach cnt np.filter.pred fromObj)

  if let some rest := (sl.dropPrefixLow? "have ").orElse (fun _ => sl.dropPrefixLow? "has ") then
    if let some (_, dmgTail) := splitFirstCI? rest " deal " then
      if let some amtStr := (dropSuffixCI? dmgTail " damage to them").orElse
          (fun _ => (dropSuffixCI? dmgTail " damage to you").orElse
            (fun _ => dropSuffixCI? dmgTail " damage to that player")) then
        if let some amt := parseValueExpr amtStr then
          return some (.haveSourceDealDamage amt)
      if let some eqStr := (dropPrefixCI? dmgTail "damage to them equal to ").orElse
          (fun _ => (dropPrefixCI? dmgTail "damage to you equal to ").orElse
            (fun _ => (dropPrefixCI? dmgTail "damage to that player equal to ").orElse
              (fun _ => (dropPrefixCI? dmgTail "damage equal to ").bind fun r =>
                (dropSuffixCI? r " to them").orElse fun _ =>
                (dropSuffixCI? r " to you").orElse fun _ =>
                dropSuffixCI? r " to that player"))) then
        let eqLow := lower (cleanClause eqStr)
        let eqNorm :=
          if eqLow == "its power" || eqLow == "his power" || eqLow == "her power" then "this permanent's power"
          else eqStr
        if let some amt := parseValueExpr eqNorm then
          return some (.haveSourceDealDamage amt)
    if let some (whoStr, drawTail) := splitFirstCI? rest " draw " then
      if let some nStr := (dropSuffixCI? drawTail " cards").orElse (fun _ => dropSuffixCI? drawTail " card") then
        if let some who := parsePlayerExpr? whoStr then
          if let some amt := parseCountVal? nStr then
            return some (.havePlayerDraw who amt)
    if let some (whoStr, gainTail) := splitFirstCI? rest " gain " then
      if let some nStr := dropSuffixCI? gainTail " life" then
        let who? :=
          if lower whoStr == "an opponent" || lower whoStr == "opponent" then
            some (.chosenBy .you (.exact 1) { relation := .opponent, pred := .any })
          else parsePlayerExpr? whoStr
        if let some who := who? then
          if let some amt := parseCountVal? nStr then
            return some (.havePlayerGainLife who amt)

  if let some rest := sl.dropPrefixLow? "mill " then
    if let some nStr := (dropSuffixCI? rest " cards").orElse (fun _ => dropSuffixCI? rest " card") then
      if let some v := parseCountVal? nStr then
        return some (.mill v)

  if let some rest := sl.dropPrefixLow? "choose " then
    let orParts := rest.splitOn " or " |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    if orParts.length ≥ 2 then
      let mut flts : Array ObjectFilter := #[]
      let mut ok := true
      for p in orParts do
        match parseNounPhrase p with
        | some np =>
          if np.isTarget then ok := false; break
          flts := flts.push np.filter
        | none => ok := false; break
      if ok && !flts.isEmpty then
        return some (.chooseObject (.exact 1) flts)
    else if let some np := parseNounPhrase rest then
      if !np.isTarget then
        if let some cnt := nounQuantToCostCount np.quantifier then
          return some (.chooseObject cnt #[np.filter])

  return none

/-- Parse a compositional `CostSpec` (comma-separated items, `"sacrifice this and ..."`,
and top-level `"<costA> or <costB>"` choice combinators; CR 118). -/
partial def parseCostSpec (raw : String) : Option CostSpec := Id.run do
  let s := stripTrailingPeriod (stripReminderText raw)
  if s.isEmpty then return none

  if let some item := parseCostItem s then
    return some (CostSpec.ofItem item)

  let orSplits := splitAllCI s " or "
  for idx in [0 : orSplits.size] do
    let some (lhs, rhs) := orSplits[orSplits.size - 1 - idx]? | continue
    -- Oxford-comma list of 3+ disjunctive choices (e.g.
    -- `"sacrifice a creature, discard a card, or pay 4 life"`): split the
    -- comma-delimited prefix into separate `.or` branches rather than merging
    -- the earlier alternatives into one conjunctive branch.
    if let some prefixStr := dropSuffixCI? lhs.trimAscii.copy "," then
      if let some cLast := parseCostSpec rhs then
        let parts := (prefixStr.splitOn ",").map (fun p => p.trimAscii.copy) |>.filter (!·.isEmpty)
        if parts.length ≥ 2 then
          let mut choices : Array CostSpec := #[]
          let mut ok := true
          for part in parts do
            match parseCostSpec part with
            | some c => choices := choices.push c
            | none => ok := false; break
          if ok then
            return some (CostSpec.ofItem (.or (choices.push cLast)))
    if let some c1 := parseCostSpec lhs then
      if let some c2 := parseCostSpec rhs then
        let choices :=
          match c1.items.toList with
          | [.or xs] => xs.push c2
          | _ => #[c1, c2]
        return some (CostSpec.ofItem (.or choices))

  if let some rest := dropPrefixCI? s "sacrifice " then
    if let some (lhs, rhs) := splitFirstCI? rest " and " then
      if let some (cnt1, w1) := parseSacrificePhrase? lhs then
        if let some (cnt2, w2) := parseSacrificePhrase? rhs then
          return some (CostSpec.ofItems #[.sacrifice cnt1 w1, .sacrifice cnt2 w2])

  if let some rest := dropPrefixCI? s "exile " then
    if let some (lhs0, rhs) := splitFirstCI? rest " and " then
      let lhsLow := lower (cleanClause lhs0)
      let lhs :=
        if lhsLow != "this spell" && (lower rhs).endsWith " from your graveyard" && !lhsLow.contains " from " then
          lhs0 ++ " from your graveyard"
        else if lhsLow != "this spell" && (lower rhs).endsWith " from your hand" && !lhsLow.contains " from " then
          lhs0 ++ " from your hand"
        else lhs0
      if let some c1 := parseCostItem ("exile " ++ lhs) then
        if let some c2 := parseCostItem ("exile " ++ rhs) then
          return some (CostSpec.ofItems #[c1, c2])

  if let some rest := dropPrefixCI? s "discard " then
    if let some (lhs, rhs) := splitFirstCI? rest " and " then
      if let some (cnt1, w1) := parseDiscardPhrase? lhs then
        if let some (cnt2, w2) := parseDiscardPhrase? rhs then
          return some (CostSpec.ofItems #[.discard cnt1 w1, .discard cnt2 w2])

  if let some rest := dropPrefixCI? s "pay " then
    if let some (lhs, rhs) := splitFirstCI? rest " or " then
      if let some c1 := parseCostItem ("pay " ++ lhs) then
        if let some c2 := parseCostItem ("pay " ++ rhs) then
          return some (CostSpec.ofItem (.or #[CostSpec.ofItem c1, CostSpec.ofItem c2]))
    if let some (lhs, rhs) := splitFirstCI? rest " and " then
      if let some c1 := parseCostItem ("pay " ++ lhs) then
        if let some c2 := parseCostItem ("pay " ++ rhs) then
          return some (CostSpec.ofItems #[c1, c2])

  let parts := (s.splitOn ",").map (fun p => p.trimAscii.copy) |>.filter (!·.isEmpty)
  if parts.length ≥ 2 then
    let mut items : Array CostItem := #[]
    let mut ok := true
    for part0 in parts do
      let part := (dropPrefixCI? part0 "and ").getD part0
      match parseCostSpec part with
      | some sub => items := items ++ sub.items
      | none =>
        ok := false
        break
    if ok && !items.isEmpty then
      return some { items }
    -- Preserve internal Oxford commas (e.g. `"other artifacts, creatures, and planeswalkers you control"`).
    for (lhs, rhs) in splitAllCI s ", " do
      if let some item := parseCostItem lhs then
        if let some rest := parseCostSpec rhs then
          return some { items := #[item] ++ rest.items }

  let andSplits := splitAllCI s " and "
  for (lhs, rhs) in andSplits do
    if let some c1 := parseCostSpec lhs then
      if let some c2 := parseCostSpec rhs then
        return some { items := c1.items ++ c2.items }

  return none

/-- Parse an Oracle `"As an additional cost to cast this spell, [you may] <cost>."`
line into an `AdditionalCostSpec` (CR 118.8 / 601.2b,f,h). -/
def parseAdditionalCostSpec (raw : String) : Option AdditionalCostSpec := Id.run do
  let s := stripTrailingPeriod (stripReminderText raw)
  let some body := dropPrefixCI? s "as an additional cost to cast this spell, " | return none
  if let some optBody := dropPrefixCI? body "you may " then
    if let some cost := parseCostSpec optBody then
      return some (AdditionalCostSpec.opt cost)
  if let some cost := parseCostSpec body then
    return some (AdditionalCostSpec.mandatory cost)
  return none

end Mtg.Engine.Parser
