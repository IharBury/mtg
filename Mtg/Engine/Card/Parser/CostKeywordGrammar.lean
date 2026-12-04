import Std.Data.HashMap
import Mtg.Engine.Card.Cost
import Mtg.Engine.Card.Keywords
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprNounValue

/-!
# Stage-4 Compositional Cost & Keyword Grammar (`CostKeywordGrammar`)
(CR 118, 601.2b/f/h, 606.2–6, 702)

Compositional lowering of mana symbols/costs, loyalty symbols, atomic/choice
`CostItem`s, `CostSpec`, `AdditionalCostSpec`, `QualityFilter`, `ProtectionQuality`,
and all `KeywordAbility` forms (retaining multiplicity for cumulative keywords
and keeping `"can't be blocked"` out of `KeywordAbility`).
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
      else
        match sym.splitOn "/" with
        | [a, b] =>
          match color? a, color? b with
          | some ca, some cb => some (.hybrid ca cb, after)
          | none, some cb =>
            if a.all Char.isDigit && !a.isEmpty then some (.twobrid cb, after)
            else none
          | _, _ => none
        | _ =>
          match color? sym with
          | some c => some (.colored c, after)
          | none =>
            if sym.all Char.isDigit && !sym.isEmpty then
              some (.generic sym.toNat!, after)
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
      if !digits.isEmpty && digits.all Char.isDigit then some (.plus digits.toNat!) else none
    else if up.startsWith "-" then
      let digits := (up.drop 1).copy
      if !digits.isEmpty && digits.all Char.isDigit then some (.minus digits.toNat!) else none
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
    ("a creature or planeswalker", (.exact 1, .filter (.any #[.hasType .creature, .hasType .planeswalker]))),
    ("a creature or a planeswalker", (.exact 1, .filter (.any #[.hasType .creature, .hasType .planeswalker]))),
    ("another creature or planeswalker", (.exact 1, .filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .planeswalker]]))),
    ("an artifact or land", (.exact 1, .filter (.any #[.hasType .artifact, .hasType .land]))),
    ("an artifact or a land", (.exact 1, .filter (.any #[.hasType .artifact, .hasType .land]))),
    ("an equipment attached to this creature", (.exact 1, .filter (.all #[.hasSubtype (.literal .equipment), .attachedTo .this]))),
    ("an equipment attached to ~", (.exact 1, .filter (.all #[.hasSubtype (.literal .equipment), .attachedTo .this]))),
    ("a permanent", (.exact 1, .filter .anyObject))
  ]

private def parseSacrificePhrase? (raw : String) : Option (CostCountSpec × SelfOrFilter) := Id.run do
  let s0 := stripTrailingPeriod (cleanClause raw)
  let s := (dropSuffixCI? s0 " of their choice").orElse (fun _ => dropSuffixCI? s0 " of your choice") |>.getD s0
  if isSelfObjectPhrase s then
    return some (.exact 1, .self)
  let sl := LowerSlice.of s
  if let some hit := exactSacrificeMap.get? sl.low then
    return some hit
  if let some rest := sl.dropPrefixLow? "another " then
    if let some sub := CardSubtype.ofOracle? rest then
      return some (.exact 1, .filter (.all #[.otherThan .this, .hasSubtype (.literal sub)]))
  if let some nWord := sl.dropSuffixLow? " permanents" then
    if let some n := parseNatWord? nWord then
      return some (.exact n, .filter .anyObject)
  if let some np := parseNounPhrase s then
    if !np.isTarget then
      if let some cnt := nounQuantToCostCount np.quantifier then
        return some (cnt, .filter np.filter.pred)
  return none

private def exactDiscardMap : Std.HashMap String (CostCountSpec × DiscardCostTarget) :=
  Std.HashMap.ofList [
    ("a card", (.exact 1, .hand)),
    ("one card", (.exact 1, .hand)),
    ("1 card", (.exact 1, .hand)),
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
  if let some nWord := sl.dropSuffixLow? " cards" then
    if let some n := parseNatWord? nWord then
      return some (.exact n, .hand)
  if let some np := parseNounPhrase s then
    if !np.isTarget then
      if let some cnt := nounQuantToCostCount np.quantifier then
        return some (cnt, .matching np.filter.pred)
  return none

mutual

/-- Parse one atomic or choice-combinator `CostItem` from normalized Oracle text
(CR 118, 606.2–6, 701.4, 701.9, 701.21, 701.26, 701.59, 701.67, 702.122, 702.190, 702.194). -/
partial def parseCostItem (raw : String) : Option CostItem := Id.run do
  let s := stripTrailingPeriod (stripReminderText raw)
  if s.isEmpty then return none
  let sl := LowerSlice.of s
  let lowS := sl.low

  if lowS == "{t}" then return some .tapSelf
  if lowS == "{q}" then return some .untapSelf
  if let some sym := parseLoyaltySymbol? s then return some (.loyalty sym)
  if let some mc := parseManaCost? s then return some (.mana mc)
  if let some rest := sl.dropPrefixLow? "pay " then
    if let some mc := parseManaCost? rest then
      return some (.mana mc)
    if let some amtStr := dropSuffixCI? rest " life" then
      let aLow := lower amtStr
      if aLow == "that amount" || aLow == "that much" then
        return some (.payLife .eventAmount)
      if let some v := parseValueExpr amtStr then
        return some (.payLife v)

  if let some rest := sl.dropPrefixLow? "waterbend " then
    let cleanRest := rest.trimAscii.copy
    if cleanRest.startsWith "{" && cleanRest.endsWith "}" then
      let inner := ((cleanRest.drop 1).copy.dropEnd 1).copy
      if let some v := parseValueExpr inner then
        return some (.waterbend v)
    if let some v := parseValueExpr cleanRest then
      return some (.waterbend v)

  if let some rest := sl.dropPrefixLow? "behold " then
    let subStr :=
      if let some r := dropPrefixCI? rest "an " then r
      else if let some r := dropPrefixCI? rest "a " then r
      else rest
    if let some sub := CardSubtype.ofOracle? subStr then
      return some (.behold sub)

  if let some rest := sl.dropPrefixLow? "get " then
    let rLow := lower rest
    if rLow == "a poison counter" || rLow == "one poison counter" || rLow == "1 poison counter" then
      return some (.putCounters (.const 1) .poison .payer)
    if let some nWord := dropSuffixCI? rLow " poison counters" then
      if let some n := parseNatWord? nWord then
        return some (.putCounters (.const n) .poison .payer)

  if let some rest := sl.dropPrefixLow? "put " then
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
      if isSelfObjectPhrase objStr then
        return some (.putOnLibrary (.exact 1) zones .self pos)
      else if let some np := parseNounPhrase objStr then
        if !np.isTarget then
          if let some cnt := nounQuantToCostCount np.quantifier then
            let z := if zones == .battlefield && np.filter.zones != .battlefield then np.filter.zones else zones
            return some (.putOnLibrary cnt z (.filter np.filter.pred) pos)

  if let some rest := sl.dropPrefixLow? "remove " then
    if let some (cntStr, fromStr) := (splitLastCI? rest " from among ").orElse
        (fun _ => splitLastCI? rest " from ") then
      if let some (cntSpec, kind?) := parseCounterPhrase? cntStr then
        if isSelfObjectPhrase fromStr then
          return some (.removeCounters cntSpec kind? .self)
        else if let some np := parseNounPhrase fromStr then
          return some (.removeCounters cntSpec kind? (.filter np.filter.pred))

  if let some rest := sl.dropPrefixLow? "collect evidence " then
    if let some n := parseNatWord? rest then
      return some (.exile (.totalManaValueAtLeast (.const n)) .yourGraveyard (.filter (.isKind .card)) true)

  if let some rest := sl.dropPrefixLow? "sacrifice " then
    if let some (cnt, what) := parseSacrificePhrase? rest then
      return some (.sacrifice cnt what)

  if let some rest := sl.dropPrefixLow? "discard " then
    if let some (cnt, what) := parseDiscardPhrase? rest then
      return some (.discard cnt what)

  if let some rest := sl.dropPrefixLow? "exile " then
    let rSl := LowerSlice.of rest
    if rSl.low == "this spell" then
      return some (.exile (.exact 1) .stack .self false)
    if let some preGy := rSl.dropSuffixLow? " from your graveyard" then
      if let some (headStr, nameStr) := splitFirstCI? preGy " named " then
        let hws := (headStr.splitOn " ").filter (!·.isEmpty)
        if hws.length == 2 then
          let nounLow := lower hws[1]!
          if nounLow == "card" || nounLow == "cards" || nounLow == "permanent" || nounLow == "permanents" then
            if let some n := parseNatWord? hws[0]! then
              return some (.exile (.count (.const n)) .yourGraveyard (.filter (.named (.literal nameStr.trimAscii.copy))) false)
      if isSelfObjectPhrase preGy then
        return some (.exile (.exact 1) .yourGraveyard .self false)
      if lower preGy == "another creature card" then
        return some (.exile (.exact 1) .yourGraveyard
          (.filter (.all #[.otherThan .this, .hasType .creature, .isKind .card])) false)
    if let some obj := rSl.dropSuffixLow? " from your hand" then
      if isSelfObjectPhrase obj then
        return some (.exile (.exact 1) .yourHand .self false)
    if let some (_, rhs0) := rSl.splitFirstLow? " with " false then
      let rhs :=
        ((dropSuffixCI? rhs0 " from your graveyard").orElse fun _ =>
          (dropSuffixCI? rhs0 " from your hand").orElse fun _ => some rhs0) |>.getD rhs0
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
    if isSelfObjectPhrase rest then
      return some (.exile (.exact 1) .battlefield .self false)
    if let some np := parseNounPhrase rest then
      if !np.isTarget then
        if let some cnt := nounQuantToCostCount np.quantifier then
          return some (.exile cnt np.filter.zones (.filter np.filter.pred) false)

  if let some rest := sl.dropPrefixLow? "tap " then
    let rSl := LowerSlice.of rest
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
    if let some np := parseNounPhrase rest then
      if !np.isTarget then
        if let some cnt := nounQuantToCostCount np.quantifier then
          return some (.tapObjects cnt np.filter.pred)

  if let some rest := sl.dropPrefixLow? "return " then
    let rSl := LowerSlice.of rest
    let objStr? :=
      (rSl.dropSuffixLow? " to its owner's hand").orElse fun _ =>
      (rSl.dropSuffixLow? " to their owners' hands").orElse fun _ =>
      rSl.dropSuffixLow? " to your hand"
    if let some objStr := objStr? then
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

  if let some rest0 := sl.dropPrefixLow? "reveal " then
    let rest := (dropSuffixCI? rest0 " from your hand").getD rest0
    if let some np := parseNounPhrase rest then
      if !np.isTarget then
        if let some cnt := nounQuantToCostCount np.quantifier then
          let pred :=
            match np.filter.pred with
            | .isKind .card => .anyObject
            | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
            | other => other
          return some (.reveal cnt pred)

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
    let (lhs, rhs) := orSplits[orSplits.size - 1 - idx]!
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
    if let some (lhs, rhs) := splitFirstCI? rest " and " then
      if let some c1 := parseCostItem ("exile " ++ lhs) then
        if let some c2 := parseCostItem ("exile " ++ rhs) then
          return some (CostSpec.ofItems #[c1, c2])

  let parts := (s.splitOn ",").map (fun p => p.trimAscii.copy) |>.filter (!·.isEmpty)
  if parts.length ≥ 2 then
    let mut items : Array CostItem := #[]
    let mut ok := true
    for part in parts do
      match parseCostSpec part with
      | some sub => items := items ++ sub.items
      | none =>
        ok := false
        break
    if ok && !items.isEmpty then
      return some { items }

  let andSplits := splitAllCI s " and "
  for (lhs, rhs) in andSplits do
    if let some c1 := parseCostSpec lhs then
      if let some c2 := parseCostSpec rhs then
        return some { items := c1.items ++ c2.items }

  return none

end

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

/-- Parse `"hexproof from <quality>"` quality filter (CR 702.11d). -/
def parseQualityFilter? (raw : String) : Option QualityFilter := Id.run do
  let s := stripTrailingPeriod (cleanClause raw)
  let lowS := lower s
  if lowS == "multicolored" then return some .multicolored
  if lowS == "the chosen color" then return some (.color .chosenOnSource)
  if let some col := parseColorWord? lowS then return some (.color (.literal col))
  if let some ct := CardType.ofOracle? lowS then return some (.cardType ct)
  if let some sub := CardSubtype.ofOracle? s then return some (.subtype (.literal sub))
  if let some np := parseNounPhrase s then
    return some (.objectPred np.filter.pred)
  return none

/-- Parse one `"protection from <quality>"` quality (CR 702.16). -/
def parseProtectionQuality? (raw : String) : Option ProtectionQuality := Id.run do
  let s := stripTrailingPeriod (cleanClause raw)
  let lowS := lower s
  if lowS == "everything" then return some .everything
  if lowS == "all colors" then return some .allColors
  if lowS == "colorless" then return some .colorless
  if lowS == "the chosen card type" then return some .chosenCardType
  if lowS == "the chosen color" then return some (.color .chosenOnSource)
  if lowS == "the chosen type" then return some (.subtype .chosenOnSource)
  if let some col := parseColorWord? lowS then return some (.color (.literal col))
  if let some ct := CardType.ofOracle? lowS then return some (.cardType ct)
  if let some sub := CardSubtype.ofOracle? s then return some (.subtype (.literal sub))
  if let some np := parseNounPhrase s then
    return some (.quality np.filter.pred)
  return none

/-- Helper for `<kw>—<cost>` / `<kw> - <cost>` / `<kw> <cost>` parameterized keywords. -/
private def dropKeywordCostPrefix? (sl : LowerSlice) (kw : String) : Option String :=
  (sl.dropPrefixLow? (kw ++ "—")).orElse fun _ =>
  (sl.dropPrefixLow? (kw ++ " - ")).orElse fun _ =>
  sl.dropPrefixLow? (kw ++ " ")

/-- Parse a single keyword ability phrase into `KeywordAbility` (CR 702).
Never accepts `"can't be blocked"` (CR 509.1b — a static ability, not a keyword). -/
def parseKeywordAbility (raw : String) : Option KeywordAbility := Id.run do
  let s := stripTrailingPeriod (stripReminderText raw)
  if s.isEmpty then return none

  if let some kw := KeywordAbility.ofSimpleName? s then
    return some kw

  let sl := LowerSlice.of s

  if let some qStr := sl.dropPrefixLow? "hexproof from " then
    if let some q := parseQualityFilter? qStr then
      return some (.hexproof (some q))

  if let some rest := dropKeywordCostPrefix? sl "ward" then
    if let some cost := parseCostSpec rest then
      return some (.ward cost)

  if let some qStr := sl.dropPrefixLow? "protection from " then
    if !((lower qStr).contains " and ") then
      if let some q := parseProtectionQuality? qStr then
        return some (.protection q)

  -- Parameterized numeric keywords (`toxic N`, `crew N`, `teamwork N`, `hideaway N`).
  if let some nStr := sl.dropPrefixLow? "toxic " then
    if let some n := parseNatWord? nStr then return some (.toxic n)
  if let some nStr := sl.dropPrefixLow? "crew " then
    if let some n := parseNatWord? nStr then return some (.crew n)
  if let some nStr := sl.dropPrefixLow? "teamwork " then
    if let some n := parseNatWord? nStr then return some (.teamwork n)
  if let some nStr := sl.dropPrefixLow? "hideaway " then
    if let some n := parseNatWord? nStr then return some (.hideaway n)

  if let some forStr := sl.dropPrefixLow? "affinity for " then
    let cleanFor := stripTrailingPeriod forStr
    let lowFor := lower cleanFor
    if let some ct := CardType.ofOracle? lowFor then
      return some (.affinity { zones := .battlefield, pred := .all #[.hasType ct, .controlledBy .you] })
    if let some sub := CardSubtype.ofOracle? cleanFor then
      return some (.affinity { zones := .battlefield, pred := .all #[.hasSubtype (.literal sub), .controlledBy .you] })
    if let some np := parseNounPhrase cleanFor then
      let pred :=
        match np.filter.pred with
        | .all ps =>
          if ps.any (fun | .controlledBy _ => true | _ => false) then np.filter.pred
          else .all (ps.push (.controlledBy .you))
        | other => .all #[other, .controlledBy .you]
      return some (.affinity { zones := .battlefield, pred })

  if let some giftStr := sl.dropPrefixLow? "gift " then
    if let some kind := GiftKind.ofOracle? giftStr then
      return some (.gift kind)

  -- Parameterized cost keywords (`kicker`, `flashback`, `morph`, `sneak`, `beam me up`, `squad`, `multikicker`, `replicate`).
  for (kwName, ctor) in #[
      ("kicker", KeywordAbility.kicker),
      ("flashback", KeywordAbility.flashback),
      ("morph", KeywordAbility.morph),
      ("sneak", KeywordAbility.sneak),
      ("beam me up", KeywordAbility.beamMeUp),
      ("squad", KeywordAbility.squad),
      ("multikicker", KeywordAbility.multikicker),
      ("replicate", KeywordAbility.replicate)
    ] do
    if let some rest := dropKeywordCostPrefix? sl kwName then
      if let some cost := parseCostSpec rest then
        return some (ctor cost)

  -- `Impending N—[cost]` and `Suspend N—[cost]`.
  for (kwName, ctor) in #[("impending ", KeywordAbility.impending), ("suspend ", KeywordAbility.suspend)] do
    if let some rest := sl.dropPrefixLow? kwName then
      let split? := (splitFirstCI? rest "—").orElse fun _ => splitFirstCI? rest " - "
      if let some (nStr, costStr) := split? then
        if let some n := parseNatWord? nStr then
          if let some cost := parseCostSpec costStr then
            return some (ctor n cost)

  -- Cycling / [Type]cycling [cost] (CR 702.29).
  if let some rest := dropKeywordCostPrefix? sl "cycling" then
    if let some cost := parseCostSpec rest then
      return some (.cycling none cost)
  if let some (lhs, rhs) := sl.splitFirstLow? "cycling " false then
    let qual := lhs.trimAscii.copy
    if !qual.isEmpty then
      if let some cost := parseCostSpec rhs then
        let filter? : Option ObjectPred :=
          if lower qual == "basic land" then
            some (.all #[.hasSupertype .basic, .hasType .land])
          else if let some sub := CardSubtype.ofOracle? qual then
            some (.hasSubtype (.literal sub))
          else if let some sup := Supertype.ofOracle? (lower qual) then
            some (.hasSupertype sup)
          else if let some ct := CardType.ofOracle? (lower qual) then
            some (.hasType ct)
          else none
        if let some f := filter? then
          return some (.cycling (some f) cost)

  -- Equip [quality] [cost] (CR 702.6).
  if let some rest := (sl.dropPrefixLow? "equip—").orElse (fun _ => sl.dropPrefixLow? "equip - ") then
    if let some cost := parseCostSpec rest then
      return some (.equip (.all #[.hasType .creature, .controlledBy .you]) cost)
  if let some rest := sl.dropPrefixLow? "equip " then
    if let some cost := parseCostSpec rest then
      return some (.equip (.all #[.hasType .creature, .controlledBy .you]) cost)
    let qualAndCost? : Option (String × String) :=
      match (splitFirstCI? rest "—").orElse (fun _ => splitFirstCI? rest " - ") with
      | some (q, c) => some (q, c)
      | none =>
        let ws := splitWords rest
        if ws.size ≥ 2 then Id.run do
          let mut splitAt? : Option Nat := none
          for i in [1 : ws.size] do
            if ws[i]!.startsWith "{" then
              splitAt? := some i
              break
          match splitAt? with
          | some idx =>
            let q := String.intercalate " " (ws.extract 0 idx).toList
            let c := String.intercalate " " (ws.extract idx ws.size).toList
            return some (q, c)
          | none => return none
        else none
    if let some (qualStr, costStr) := qualAndCost? then
      if let some cost := parseCostSpec costStr then
        if lower qualStr == "worthy" then
          return some (.equip ObjectPred.worthy cost)
        if let some sub := CardSubtype.ofOracle? qualStr then
          return some (.equip (.all #[.hasType .creature, .hasSubtype (.literal sub), .controlledBy .you]) cost)
        if let some np := parseNounPhrase qualStr then
          let pred :=
            match np.filter.pred with
            | .all ps =>
              if ps.any (fun | .controlledBy _ => true | _ => false) then np.filter.pred
              else .all (ps.push (.controlledBy .you))
            | other => .all #[other, .controlledBy .you]
          return some (.equip pred cost)

  return none

/-- Parse a single keyword line (e.g., `"Flying, vigilance"`, `"Prowess, prowess"`,
`"Flying, protection from white and from black"`, `"Ward—Discard a card or pay {2}."`)
into an array of `KeywordAbility`s, retaining multiplicity for cumulative keywords.
Returns `none` if any clause on the line is not a keyword ability. -/
def parseKeywordLine (raw : String) : Option (Array KeywordAbility) := Id.run do
  let s := stripTrailingPeriod (stripReminderText raw)
  if s.isEmpty then return none

  if let some kw := parseKeywordAbility s then
    return some #[kw]

  let semiParts := (s.splitOn ";").map (fun p => p.trimAscii.copy) |>.filter (!·.isEmpty)
  let mut out : Array KeywordAbility := #[]
  for semi in semiParts do
    if let some kw := parseKeywordAbility semi then
      out := out.push kw
    else
      let commaParts := (semi.splitOn ",").map (fun p => p.trimAscii.copy) |>.filter (!·.isEmpty)
      for part in commaParts do
        if let some kw := parseKeywordAbility part then
          out := out.push kw
        else if let some qRest := dropPrefixCI? part "protection from " then
          let pieces := (qRest.replace " and from " " and ").splitOn " and "
          let mut parsedAny := false
          for piece in pieces do
            match parseProtectionQuality? piece with
            | some q =>
              out := out.push (.protection q)
              parsedAny := true
            | none => return none
          if !parsedAny then return none
        else
          return none
  if out.isEmpty then return none else return some out

/-- Parse a comma/`and`-separated list of inline granted keywords (`"flying, trample, and haste"`),
sorted by canonical `KeywordAbility.displayOrder`. -/
def parseKeywordList? (raw : String) : Option (Array KeywordAbility) := Id.run do
  let parts := splitTopLevelList ((cleanClause raw).replace " and from " ", protection from ")
  if parts.isEmpty then return none
  let mut out : Array KeywordAbility := #[]
  for p in parts do
    match parseKeywordAbility p with
    | some k => out := out.push k
    | none => return none
  return some (out.qsort (fun a b => a.displayOrder < b.displayOrder))

end Mtg.Engine.Parser
