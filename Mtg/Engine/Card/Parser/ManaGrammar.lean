import Std.Data.HashMap
import Mtg.Engine.Card.ManaSpec
import Mtg.Engine.Card.ActivatedAbility
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprCondition
import Mtg.Engine.Card.Parser.CostGrammar

/-!
# Stage-4 Compositional Mana-Production & Spending-Restriction Grammar (`ManaGrammar`)
(CR 106, 605)

Consolidates all mana Oracle parsing out of `Card/ManaTypes.lean` and `SubGrammars`:
- `ManaSpendRestriction.parseOracle?` (CR 106.6 spending restrictions & riders),
- `parseManaTypeSymbol?` / `parseManaTypeSeq?`,
- `parseManaSpecWithFormat` / `parseManaSpec`,
- `parseManaProductionSpec` / `parseManaAbilityLine`.
-/

namespace Mtg.Engine.ManaSpendRestriction

open Mtg.Engine
open Mtg.Engine.Parser

private def parsePredAtom? (raw : String) : Option ManaObjectPred :=
  let s := raw.trimAscii.copy
  match lower s with
  | "noncreature" => some (.not (.hasType .creature))
  | "nonartifact" => some (.not (.hasType .artifact))
  | "nonland" => some (.not (.hasType .land))
  | "nonlegendary" => some (.not (.hasSupertype .legendary))
  | "legendary" => some (.hasSupertype .legendary)
  | "basic" => some (.hasSupertype .basic)
  | "snow" => some (.hasSupertype .snow)
  | "colorless" => some .isColorless
  | "multicolored" => some .isMulticolored
  | "artifact" | "artifacts" => some (.hasType .artifact)
  | "battle" | "battles" => some (.hasType .battle)
  | "creature" | "creatures" => some (.hasType .creature)
  | "enchantment" | "enchantments" => some (.hasType .enchantment)
  | "instant" | "instants" => some (.hasType .instant)
  | "kindred" => some (.hasType .kindred)
  | "land" | "lands" => some (.hasType .land)
  | "planeswalker" | "planeswalkers" => some (.hasType .planeswalker)
  | "sorcery" | "sorceries" => some (.hasType .sorcery)
  | "commander" => some .isCommander
  | "outlaw" | "outlaws" => some .isOutlaw
  | "face-down" => some .faceDown
  | _ =>
    match dropPrefixCI? s "non-" with
    | some subStr => (CardSubtype.ofOracle? subStr).map fun sub => .not (.hasSubtype sub)
    | none => (CardSubtype.ofOracle? s).map ManaObjectPred.hasSubtype

private def stripArticle (s : String) : String :=
  let sl := LowerSlice.of s.trimAscii.copy
  if let some r := sl.dropPrefixLow? "an " then r
  else if let some r := sl.dropPrefixLow? "a " then r
  else sl.orig

private def parseSpellPredList? (raw : String) : Option ManaObjectPred :=
  let s := stripArticle raw
  let splitComma := s.splitOn ","
  let parts := splitComma.foldl (fun acc seg =>
    let seg := seg.trimAscii.copy
    if seg.isEmpty then acc
    else
      let segSl := LowerSlice.of seg
      let seg :=
        if let some r := segSl.dropPrefixLow? "and/or " then r
        else if let some r := segSl.dropPrefixLow? "and " then r
        else if let some r := segSl.dropPrefixLow? "or " then r
        else seg
      let segLow := lower seg
      let subParts :=
        if segLow.contains " and/or " then seg.splitOn " and/or "
        else if segLow.contains " or " then seg.splitOn " or "
        else if segLow.contains " and " then seg.splitOn " and "
        else [seg]
      acc ++ (subParts.map (fun x => x.trimAscii.copy) |>.filter (!·.isEmpty))) []
  if parts.isEmpty then none
  else
    let rec go : List String → Option ManaObjectPred
      | [] => none
      | [x] =>
        match parsePredAtom? x with
        | some p => some p
        | none =>
          let words := (x.splitOn " ").filter (!·.isEmpty)
          if words.length ≥ 2 then
            (words.mapM parsePredAtom?).map (fun ps => ManaObjectPred.allOf ps.toArray)
          else none
      | x :: rest =>
        match parsePredAtom? x, go rest with
        | some a, some b => some (.or a b)
        | _, _ => none
    go parts

private def parseSmallCount (s : String) : Option Nat :=
  match lower s.trimAscii.copy with
  | "a" | "an" | "one" => some 1
  | "two" => some 2
  | "three" => some 3
  | "four" => some 4
  | "five" => some 5
  | low => if !low.isEmpty && low.all Char.isDigit then low.toNat? else none

/-- Parse a trailing rider clause such as `", and that spell can't be countered"`,
`", and that creature gains haste"`, or
`", and that creature enters with an additional +1/+1 counter on it"`. -/
private def stripRiders (s : String) : String × Array SpellRiderSpec := Id.run do
  let mut cur := s.trimAscii.copy
  let mut rs : Array SpellRiderSpec := #[]
  let mut progress := true
  while progress do
    progress := false
    let sl := LowerSlice.of cur
    if let some pre := sl.dropSuffixLow? ", and that spell can't be countered" then
      cur := pre; rs := #[.cantBeCountered] ++ rs; progress := true
    else if let some pre := sl.dropSuffixLow? ", and that creature gains haste" then
      cur := pre; rs := #[.gainsHaste] ++ rs; progress := true
    else if let some pre := sl.dropSuffixLow? ", and it gains haste" then
      cur := pre; rs := #[.gainsHaste] ++ rs; progress := true
    else if let some (lhs, rhs) := sl.splitFirstLow? ", and that creature enters with " false then
      if (lower rhs).contains "additional +1/+1 counter" then
        let countTok := ((rhs.splitOn " additional +1/+1 counter").headD "").trimAscii.copy
        if let some n := parseSmallCount countTok then
          cur := lhs; rs := #[.entersWithPlusOneCounters n] ++ rs; progress := true
  return (cur, rs)

private def parseSingleAbilityClause? (raw : String) : Option ManaAbilityPred :=
  let sl0 := LowerSlice.of raw.trimAscii.copy
  let s :=
    if let some r := sl0.dropPrefixLow? "to activate " then r
    else if let some r := sl0.dropPrefixLow? "activate " then r
    else if let some r := sl0.dropPrefixLow? "to " then r
    else sl0.orig
  let sl := LowerSlice.of s
  if sl.low == "equip abilities" || sl.low == "an equip ability" then
    some .equip
  else if sl.low == "power-up abilities" || sl.low == "a power-up ability" then
    some .powerUp
  else if sl.low == "unlock a door" || sl.low == "unlock doors" then
    some .unlockDoor
  else if sl.low == "turn a permanent face up" || sl.low == "turn permanents face up" then
    some (.turnFaceUp false)
  else if sl.low == "turn a creature face up" || sl.low == "turn creatures face up" then
    some (.turnFaceUp true)
  else if sl.low == "an ability" || sl.low == "abilities" ||
      sl.low == "an activated ability" || sl.low == "activated abilities" then
    some (.sourceMatches .any)
  else
    let afterOf? : Option String :=
      (sl.dropPrefixLow? "abilities of ").orElse fun _ =>
      (sl.dropPrefixLow? "an ability of ").orElse fun _ =>
      sl.dropPrefixLow? "activated abilities of "
    afterOf?.bind fun tail =>
      let tSl0 := LowerSlice.of tail
      let (tailCore, chosenSub) :=
        match tSl0.dropSuffixLow? " of the chosen type" with
        | some pre => (pre, true)
        | none => (tail, false)
      let tSl := LowerSlice.of tailCore
      if chosenSub && (tSl.low == "a source" || tSl.low == "sources" || tSl.low == "source") then
        some (.sourceMatches .hasChosenSubtype)
      else
        let stem? :=
          (tSl.dropSuffixLow? " sources").orElse fun _ => tSl.dropSuffixLow? " source"
        match stem? with
        | some stem =>
          (parseSpellPredList? stem).map fun p =>
            let p' := if chosenSub then ManaObjectPred.allOf #[p, .hasChosenSubtype] else p
            ManaAbilityPred.sourceMatches p'
        | none =>
          -- Battlefield permanent subtype/type (`"an ability of an Elemental"`, `"abilities of Elementals"`, CR 109.2)
          (parseSpellPredList? tailCore).map fun p =>
            let p' := if chosenSub then ManaObjectPred.allOf #[p, .hasChosenSubtype] else p
            ManaAbilityPred.sourceMatches p' (battlefieldOnly := true)

private def parseAbilityClause? (raw : String) : Option ManaAbilityPred :=
  match parseSingleAbilityClause? raw with
  | some p => some p
  | none =>
    let sl := LowerSlice.of raw.trimAscii.copy
    #[", or ", " or ", ", and ", " and "].findSome? fun sep =>
      (sl.splitFirstLow? sep false).bind fun (lhs, rhs) =>
        match parseSingleAbilityClause? lhs, parseSingleAbilityClause? rhs with
        | some a, some b => some (.or a b)
        | _, _ => none

def parseSpellClause? (raw : String) : Option ManaObjectPred :=
  let sl0 := LowerSlice.of raw.trimAscii.copy
  let s :=
    if let some r := sl0.dropPrefixLow? "to cast " then r
    else if let some r := sl0.dropPrefixLow? "cast " then r
    else sl0.orig
  let sl1 := LowerSlice.of s
  let (sCore, chosenSub) :=
    match sl1.dropSuffixLow? " of the chosen type" with
    | some pre => (pre, true)
    | none => (s, false)
  let sl := LowerSlice.of sCore
  if chosenSub && (sl.low == "a spell" || sl.low == "spells" || sl.low == "spell") then
    some .hasChosenSubtype
  else
  let base? : Option ManaObjectPred :=
    if sl.low == "monocolored spells of that color" || sl.low == "a monocolored spell of that color" ||
        sl.low == "monocolored spells of the chosen color" || sl.low == "a monocolored spell of the chosen color" then
      some .isMonocoloredOfChosenColor
    else if let some mcRest := (sl.dropPrefixLow? "monocolored ").orElse (fun _ => sl.dropPrefixLow? "a monocolored ") then
      let colWord := ((LowerSlice.of mcRest).dropSuffixLow? " spells").orElse fun _ => (LowerSlice.of mcRest).dropSuffixLow? " spell"
      colWord.bind fun cw => (parseColorWord? cw).map ManaObjectPred.isMonocoloredOfColor
    else if sl.low == "a spell with devoid" || sl.low == "spells with devoid" ||
        sl.low == "a spell that has devoid" || sl.low == "spells that have devoid" then
      some .hasDevoid
    else if sl.low == "your commander" || sl.low == "a commander" || sl.low == "a commander spell" ||
        sl.low == "commander spells" then
      some .isCommander
    else if sl.low == "spells you don't own" || sl.low == "a spell you don't own" then
      some .notOwnedByCaster
    else if let some (lhs, rhs) := sl.splitFirstLow? " spell or " false then
      let rhsLow := lower rhs.trimAscii.copy
      if rhsLow == "a spell that has freerunning" || rhsLow == "spells that have freerunning" ||
          rhsLow == "a spell with freerunning" || rhsLow == "spells with freerunning" then
        (parseSpellPredList? lhs).map fun a => .or a .hasFreerunning
      else
        match parseSpellPredList? lhs, ((LowerSlice.of rhs).dropSuffixLow? " spells" |>.orElse fun _ => (LowerSlice.of rhs).dropSuffixLow? " spell") >>= parseSpellPredList? with
        | some a, some b => some (.or a b)
        | _, _ => none
    else
      let stem? :=
        (sl.dropSuffixLow? " spells").orElse fun _ => sl.dropSuffixLow? " spell"
      stem?.bind parseSpellPredList?
  base?.map fun p =>
    if chosenSub then ManaObjectPred.allOf #[p, .hasChosenSubtype] else p

private def parseZoneWord? (raw : String) : Option ZoneKind :=
  match lower raw.trimAscii.copy with
  | "hand" | "your hand" => some .hand
  | "graveyard" | "your graveyard" => some .graveyard
  | "exile" => some .exile
  | "library" | "your library" => some .library
  | "command zone" => some .command
  | _ => none

/-- Parse an Oracle spending-restriction sentence or clause into a structured
`ManaSpendRestriction` at card parse time (CR 106.6). Accepts both full
sentences (`"Spend this mana only to cast ..."`, `"This mana can't be spent to
cast ..."`) and clause fragments (`"Dwarf, Equipment, and Saga spells"`,
`"a legendary spell, and that spell can't be countered"`,
`"Equipment spells or activate equip abilities"`, `"not spells from hand"`). -/
def parseOracle? (raw : String) : Option ManaSpendRestriction := Id.run do
  let s := (raw.replace "." "").trimAscii.copy
  if s.isEmpty then return none
  let sl := LowerSlice.of s
  let low := sl.low

  -- 1. Negative `"This mana can't be spent to pay/cast ..."` / `"not ..."` clauses.
  if low == "this mana can't be spent to pay generic mana costs" ||
      low == "this mana can't be spent to pay generic mana" then
    return some .cantPayGeneric
  if let some rest :=
      (sl.dropPrefixLow? "this mana can't be spent to cast ").orElse fun _ =>
      (sl.dropPrefixLow? "not to cast ").orElse fun _ =>
      sl.dropPrefixLow? "not " then
    let rSl := LowerSlice.of rest
    if let some zStr := rSl.dropPrefixLow? "spells from " then
      if let some z := parseZoneWord? zStr then
        return some (.notFromZone z)
    if let some pred := parseSpellClause? rest then
      return some (.cantSpendOnSpells pred)
    if rSl.low == "nonartifact spell" || rSl.low == "a nonartifact spell" then
      return some .cantNonartifact
    return none

  if (low.contains "from your hand" || low.contains "from hand") &&
      (low.contains "not" || low.contains "can't") then
    return some .notSpellsFromHand

  -- 2. Strip optional `"Spend this mana only "` / `"Spend this mana only to "` prefix.
  let body :=
    (sl.dropPrefixLow? "spend this mana only to ").orElse
      (fun _ => sl.dropPrefixLow? "spend this mana only ") |>.getD s
  let (core, riders) := stripRiders body
  let cSl := LowerSlice.of core

  -- 2b. Costs containing `{X}` (`Elementalist's Palette`).
  if cSl.low == "on costs that contain {x}" || cSl.low == "costs that contain {x}" then
    return some .onlyForCostsWithX

  -- 2c. Spells with mana value N or greater [or spells with `{X}` in their mana costs] (`Troyan, Gutsy Explorer`),
  -- and spells from (or not from) a specific zone (`Interdimensional Web Watch`, `Mm'menon, the Right Hand`).
  let castCore := (cSl.dropPrefixLow? "cast ").getD core
  let ccSl := LowerSlice.of castCore
  if let some (spPart, zPart) := ccSl.splitFirstLow? " from anywhere other than " false then
    if let some z := parseZoneWord? zPart then
      let spLow := lower (spPart.trimAscii.copy)
      if spLow == "spells" || spLow == "a spell" || spLow == "spell" then
        return some (.onlyForSpellsNotFromZone z .any)
      else if let some pred := parseSpellClause? spPart then
        return some (.onlyForSpellsNotFromZone z pred)
  if let some (spPart, zPart) := ccSl.splitFirstLow? " from " false then
    if let some z := parseZoneWord? zPart then
      let spLow := lower (spPart.trimAscii.copy)
      if spLow == "spells" || spLow == "a spell" || spLow == "spell" then
        return some (.onlyForSpellsFromZone z .any)
      else if let some pred := parseSpellClause? spPart then
        return some (.onlyForSpellsFromZone z pred)
  if let some tail := ccSl.dropPrefixLow? "spells with mana value " then
    if let some (nStr, rhs) := splitFirstCI? tail " or greater or " then
      if let some n := parseSmallCount nStr then
        if lower rhs == "spells with {x} in their mana costs" || lower rhs == "a spell with {x} in its mana cost" then
          return some (.onlyForSpells (.or (.manaValueAtLeast n) .hasXInManaCost) riders)
    if let some nStr := dropSuffixCI? tail " or greater" then
      if let some n := parseSmallCount nStr then
        return some (.onlyForSpells (.manaValueAtLeast n) riders)
  if let some (tyStr, tail) := ccSl.splitFirstLow? " spells with mana value " false then
    if let some ty := CardType.ofOracle? tyStr then
      if let some (nStr, rhs) := splitFirstCI? tail " or greater or " then
        if let some n := parseSmallCount nStr then
          let rLow := lower rhs
          if rLow == s!"{ty.oracleWord} spells with \{x} in their mana costs" ||
              rLow == s!"a {ty.oracleWord} spell with \{x} in its mana cost" ||
              rLow == "spells with {x} in their mana costs" then
            return some (.onlyForSpells (.and (.hasType ty) (.or (.manaValueAtLeast n) .hasXInManaCost)) riders)
      if let some nStr := dropSuffixCI? tail " or greater" then
        if let some n := parseSmallCount nStr then
          return some (.onlyForSpells (.and (.hasType ty) (.manaValueAtLeast n)) riders)
  if ccSl.low == "spells with {x} in their mana costs" || ccSl.low == "a spell with {x} in its mana cost" then
    return some (.onlyForSpells .hasXInManaCost riders)
  if ccSl.low == "spells" || ccSl.low == "a spell" then
    return some (.onlyForSpells .any riders)

  -- 3. Short-hand `"<Subtype> spells and abilities"`.
  if let some stem := cSl.dropSuffixLow? " spells and abilities" then
    if let some sub := CardSubtype.ofOracle? stem then
      return some (.onlyForSpellsOrAbilities (.hasSubtype sub) (.sourceMatches (.hasSubtype sub)) riders)

  -- 4. Combined `"cast <spell> [or/and/comma] [to] activate/unlock/turn ..."`.
  let splitAct? : Option (String × String) :=
    #[ (", or to activate ", "activate "), (", and to activate ", "activate "),
       (" or to activate ", "activate "), (" and to activate ", "activate "),
       (", or activate ", "activate "), (" or activate ", "activate "), (" and activate ", "activate "),
       (", unlock ", "unlock "), (", turn ", "turn "),
       (" or to unlock ", "unlock "), (" and to unlock ", "unlock "),
       (" or unlock ", "unlock "), (" and unlock ", "unlock "),
       (" or to turn ", "turn "), (" and to turn ", "turn "),
       (" or turn ", "turn "), (" and turn ", "turn ") ].findSome? fun (m, pfx) =>
      (cSl.splitFirstLow? m false).map fun (lhs, rhs) => (lhs, pfx ++ rhs)
  if let some (spStr, abStr) := splitAct? then
    if let some sp := parseSpellClause? spStr then
      if let some ab := parseAbilityClause? abStr then
        return some (.onlyForSpellsOrAbilities sp ab riders)

  if cSl.low == "equipment spells and equip abilities" then
    return some (.onlyForSpellsOrAbilities (.hasSubtype .equipment) .equip riders)

  -- 5. Pure ability restriction.
  if let some ab := parseAbilityClause? core then
    return some (.onlyForAbilities ab)

  -- 6. Pure spell restriction.
  if let some sp := parseSpellClause? core then
    return some (.onlyForSpells sp riders)

  return none

end Mtg.Engine.ManaSpendRestriction

namespace Mtg.Engine.Parser

open Mtg.Engine

/-- Parse a single mana-type symbol `{W}`, `{U}`, `{B}`, `{R}`, `{G}`, `{C}` from
the front of `s`. Rejects generic, hybrid, or `{X}` symbols. -/
def parseManaTypeSymbol? (s : String) : Option (ManaType × String) :=
  match parseManaSymbol? s with
  | some (.colored c, rest) => some (.colored c, rest)
  | some (.colorless, rest) => some (.colorless, rest)
  | _ => none

/-- Parse a contiguous sequence of one or more concrete mana symbols (`{G}`,
`{C}{C}`, `{W}{U}`, `{C}{C}{C}`). -/
def parseManaTypeSeq? (raw : String) : Option (Array ManaType) :=
  let s := raw.trimAscii.copy
  if s.isEmpty || !s.startsWith "{" then none
  else
    let rec go (left : String) (acc : Array ManaType) : Option (Array ManaType) :=
      if left.isEmpty then if acc.isEmpty then none else some acc
      else
        match parseManaTypeSymbol? left with
        | none => none
        | some (t, rest) =>
          if rest.length < left.length then go rest (acc.push t) else none
    termination_by left.length
    go s #[]

private def parseManaTypeList? (raw : String) : Option (Array ManaType) := Id.run do
  let norm := (((cleanClause raw).replace ", and/or " "|").replace " and/or " "|")
    |>.replace ", or " "|" |>.replace " or " "|" |>.replace "," "|"
  let parts := norm.splitOn "|" |>.map (fun p => p.trimAscii.copy) |>.filter (!·.isEmpty)
  if parts.isEmpty then return none
  let mut out : Array ManaType := #[]
  for p in parts do
    match parseManaTypeSeq? p with
    | some ts =>
      if hts : ts.size = 1 then out := out.push ts[0]
      else return none
    | none => return none
  return some out

private def parseFilterPairList? (raw : String) : Option (Array ManaType) := Id.run do
  let norm := ((cleanClause raw).replace ", or " "|").replace " or " "|" |>.replace "," "|"
  let parts := norm.splitOn "|" |>.map (fun p => p.trimAscii.copy) |>.filter (!·.isEmpty)
  if parts.length != 3 then return none
  let mut uniq : Array ManaType := #[]
  for p in parts do
    match parseManaTypeSeq? p with
    | some ts =>
      if ts.size != 2 then return none
      for t in ts do
        if !uniq.contains t then uniq := uniq.push t
    | none => return none
  if uniq.size == 2 then return some uniq else return none

@[noinline] private def parseManaSpecDynamic? (s : String) (sl : LowerSlice) : Option ManaSpec := Id.run do
  if let some pair := parseFilterPairList? s then
    return some (.combination (.explicit pair) (.const 2))

  if let some (head, valStr) := sl.splitFirstLow? ", where x is " false then
    let parts := head.splitOn " or " |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
    if parts.length ≥ 2 && parts.all (fun p => (lower p).startsWith "x {") then
      let mts := parts.filterMap fun p =>
        match parseManaTypeSymbol? ((p.drop 2).copy.trimAscii.copy) with
        | some (mt, rest) => if rest.isEmpty then some mt else none
        | none => none
      if mts.length == parts.length then
        if let some v := parseValueExpr valStr then
          return some (.oneOf (.explicit mts.toArray) v)

  if let some (symStr, objsStr) := sl.splitFirstLow? " for each " false then
    if (lower symStr).contains " or " then
      if let some ts := parseManaTypeList? symStr then
        if ts.size ≥ 2 then
          if let some v := (parseValueExpr ("for each " ++ objsStr)).orElse
              (fun _ => (parseValueExpr ("the number of " ++ objsStr)).orElse
                (fun _ => (parseObjectExpr? objsStr).map ValueExpr.count)) then
            return some (.combination (.explicit ts) v)
    if let some ts := parseManaTypeSeq? symStr then
      let oLow := lower (cleanClause objsStr)
      if oLow.endsWith " counter removed this way" || oLow.endsWith " counters removed this way" ||
          oLow == "counter removed this way" || oLow == "counters removed this way" then
        return some (.sequence (ts.map fun t => (t, .eventAmount)))
      if let some hostStr := (dropPrefixCI? objsStr "counter on ").orElse
          (fun _ => dropPrefixCI? objsStr "counters on ") then
        let host? : Option ObjectExpr :=
          if lower hostStr == "it" then some .this else parseObjectExpr? hostStr
        if let some host := host? then
          return some (.sequence (ts.map fun t => (t, .counterCount none host)))
      if let some (ctrStr, hostStr) := (splitFirstCI? objsStr " counter on ").orElse
          (fun _ => splitFirstCI? objsStr " counters on ") then
        let ws := (splitWords ctrStr).toList.map lower
        match CounterKind.ofPrefix ws, parseObjectExpr? hostStr with
        | some (k, n), some host =>
          if n == ws.length then
            return some (.sequence (ts.map fun t => (t, .counterCount (some k) host)))
        | _, _ => pure ()
      let objs? : Option ObjectExpr :=
        if let some subStr := dropSuffixCI? objsStr " you control" then
          match CardSubtype.ofOracle? subStr with
          | some sub => some (.controlledOfSubtype sub)
          | none => parseObjectExpr? objsStr
        else parseObjectExpr? objsStr
      if let some objs := objs? then
        return some (.sequence (ts.map fun t => (t, ValueExpr.count objs)))
      if let some v := (parseValueExpr ("for each " ++ objsStr)).orElse (fun _ => parseValueExpr ("the number of " ++ objsStr)) then
        return some (.sequence (ts.map fun t => (t, v)))

  if let some restAmt := sl.dropPrefixLow? "an amount of " then
    if let some (symStr, valStr) := splitFirstCI? restAmt " equal to " then
      if let some ts := parseManaTypeSeq? symStr then
        if let some v := parseValueExpr valStr then
          return some (.sequence (ts.map fun t => (t, v)))

  if s.endsWith "}" then
    if let some (valStr, symTail) := sl.splitLastLow? " {" false then
      let symStr := "{" ++ symTail
      if let some ts := parseManaTypeSeq? symStr then
        let vl := lower (cleanClause valStr)
        if vl == "that much" || vl == "that many" then
          return some (.sequence (ts.map fun t => (t, .eventAmount)))
        if let some n := parseNatWord? valStr then
          return some (.fixed (Array.flatten (Array.replicate n ts)))
        if let some v := parseValueExpr valStr then
          return some (.sequence (ts.map fun t => (t, v)))
  return none

@[noinline] private def parseManaSpecAmong? (sl : LowerSlice) : Option ManaSpec := Id.run do
  let lowS := sl.low
  if let some tail := sl.dropPrefixLow? "one mana of any color that " then
    if let some landsStr := dropSuffixCI? tail " could produce" then
      let landsLow := lower landsStr
      if landsLow == "a land an opponent controls" || landsLow == "lands an opponent controls" ||
          landsLow == "lands opponents control" then
        return some (.colorAmong (.typesLandsCouldProduce .landsOpponentsControl) false)
      if landsLow == "a land you control" || landsLow == "other lands you control" ||
          landsLow == "lands you control" then
        return some (.colorAmong (.typesLandsCouldProduce .otherLandsYouControl) false)
      if let some objs := parseObjectExpr? landsStr then
        return some (.colorAmong (.typesLandsCouldProduce objs) false)
  if let some (cntStr, tail) := sl.splitFirstLow? " mana of any type that " false then
    if let some n := parseNatWord? cntStr then
      if let some landsStr := dropSuffixCI? tail " could produce" then
        let landsLow := lower landsStr
        let pal? : Option ManaPoolPalette :=
          if landsLow == "a land you control" || landsLow == "other lands you control" ||
              landsLow == "lands you control" then
            some (.typesLandsCouldProduce .otherLandsYouControl)
          else if landsLow == "a land an opponent controls" || landsLow == "lands an opponent controls" ||
              landsLow == "lands opponents control" then
            some (.typesLandsCouldProduce .landsOpponentsControl)
          else (parseObjectExpr? landsStr).map .typesLandsCouldProduce
        if let some pal := pal? then
          if n == 1 then return some (.colorAmong pal true)
          else return some (.oneOf pal (.const (Int.ofNat n)))

  if lowS == "one mana of any color in your commander's color identity" ||
      lowS == "one mana of any one color in your commander's color identity" then
    return some (.colorAmong (.commanderColorIdentity .you) false)
  if let some tail := (sl.dropPrefixLow? "one mana of any color in ").orElse
      (fun _ => sl.dropPrefixLow? "one mana of any one color in ") then
    if let some whoStr := dropSuffixCI? tail "'s commander's color identity" then
      if let some who := parsePlayerExpr? whoStr then
        return some (.colorAmong (.commanderColorIdentity who) false)

  if lowS == "one mana of any of the exiled card's colors" ||
      lowS == "one mana of any of the exiled cards' colors" then
    return some (.colorAmong (.colorsAmong (.linkedExile .this)) false)
  if lowS == "one mana of any of this creature's colors" ||
      lowS == "one mana of any of this permanent's colors" then
    return some (.colorAmong (.colorsAmong .this) false)
  if let some objsStr := sl.dropPrefixLow? "one mana of any color among " then
    if lower objsStr == "legendary creatures and planeswalkers you control" then
      return some (.colorAmong (.colorsAmong .legendaryCreaturesAndPlaneswalkersYouControl) false)
    if lower objsStr == "a card exiled with this permanent" || lower objsStr == "cards exiled with this permanent" then
      return some (.colorAmong (.colorsAmong (.linkedExile .this)) false)
    if let some objs := parseObjectExpr? objsStr then
      return some (.colorAmong (.colorsAmong objs) false)
  return none

@[noinline] private def parseManaSpecPaletteAndFixed? (s : String) (sl : LowerSlice) : Option ManaSpec := Id.run do
  let lowS := sl.low
  if lowS == "one mana of the chosen color" || lowS == "one mana of that color" then
    return some (.oneOf .chosenColorOnSource (.const 1))
  if lowS == "one mana of this artifact's last noted type" ||
      lowS == "one mana of this permanent's last noted type" ||
      lowS == "one mana of this creature's last noted type" then
    return some (.oneOf .lastNotedManaType (.const 1))
  if let some cntStr := sl.dropSuffixLow? " mana of the chosen color" then
    if let some n := parseNatWord? cntStr then
      return some (.oneOf .chosenColorOnSource (.const (Int.ofNat n)))

  if let some (cntStr, palStr) := sl.splitFirstLow? " mana in any combination of " false then
    let (palPart, whereVal?) : String × Option ValueExpr :=
      match splitFirstCI? palStr ", where x is " with
      | some (p, vStr) => (p, parseValueExpr vStr)
      | none => (palStr, none)
    let amt? : Option ValueExpr :=
      if lower cntStr == "x" then some (whereVal?.getD .chosenX)
      else (parseNatWord? cntStr).map (fun n => ValueExpr.const (Int.ofNat n)) |>.orElse fun _ => parseValueExpr cntStr
    if let some amt := amt? then
      let palLow := lower (cleanClause palPart)
      if palLow == "colors" || palLow == "any color" then
        return some (.combination .anyColor amt)
      if let some ts := parseManaTypeList? palPart then
        if ts.size ≥ 2 then
          return some (.combination (.explicit ts) amt)

  if let some preChosen := sl.dropSuffixLow? " or one mana of the chosen color" then
    if let some ts := parseManaTypeList? preChosen then
      if !ts.isEmpty then
        return some (.oneOf (.explicitPlusChosenColor ts) (.const 1))

  if lowS == "one mana of any color" || lowS == "one mana of any one color" then
    return some (.oneOf .anyColor (.const 1))
  if lowS == "one mana of any type that land produced" || lowS == "one mana of any type that permanent produced" ||
      lowS == "one mana of any type that artifact token produced" || lowS == "one mana of any type that token produced" ||
      lowS == "one mana of any type that creature produced" then
    return some (.oneOf .typesProducedByTrigger (.const 1))
  if lowS == "that much mana of any one color" || lowS == "that much mana of any color" then
    return some (.oneOf .anyColor .eventAmount)
  if let some (head, valStr) := sl.splitFirstLow? ", where x is " false then
    let hl := lower head
    if hl == "x mana of any one color" || hl == "x mana of any color" then
      if let some v := parseValueExpr valStr then
        return some (.oneOf .anyColor v)
  if let some cntStr := sl.dropSuffixLow? " mana of different colors" then
    if let some n := parseNatWord? cntStr then
      return some (.distinctColors .anyColor (.const (Int.ofNat n)))
  if let some cntStr := (sl.dropSuffixLow? " mana of any one color").orElse
      (fun _ => sl.dropSuffixLow? " mana of any color") then
    if let some n := parseNatWord? cntStr then
      return some (.oneOf .anyColor (.const (Int.ofNat n)))

  if lowS.contains " or " then
    if let some ts := parseManaTypeList? s then
      if ts.size ≥ 2 then
        return some (.oneOf (.explicit ts) (.const 1))

  if s.contains ',' && s.contains '{' then
    let parts := (s.splitOn ",").map (fun p =>
      let p1 := p.trimAscii.copy
      ((dropPrefixCI? p1 "and ").getD p1).trimAscii.copy) |>.filter (!·.isEmpty)
    if parts.length >= 2 then
      let mut allMts : Array ManaType := #[]
      let mut allOk := true
      for p in parts do
        match parseManaTypeSeq? p with
        | some ts => allMts := allMts ++ ts
        | none => allOk := false; break
      if allOk && !allMts.isEmpty then
        return some (.fixed allMts)

  if let some ts := parseManaTypeSeq? s then
    return some (.fixed ts)

  return none

/-- Parse the object phrase following `"Add "` into a declarative `ManaSpec`
(CR 106.1 / 106.7 / 605). -/
def parseManaSpec (raw : String) (cardName : String := "") : Option ManaSpec :=
  let raw := replaceCardNameOutsideQuotes raw cardName "this creature"
  let s := stripTrailingPeriod (cleanClause raw)
  if s.isEmpty then none
  else
    let sl := LowerSlice.of s
    (parseManaSpecDynamic? s sl).orElse fun _ =>
    (parseManaSpecAmong? sl).orElse fun _ =>
      parseManaSpecPaletteAndFixed? s sl

private def splitManaSentences (raw : String) : Array String :=
  ((stripReminderText raw).splitOn ".").map (fun p => p.trimAscii.copy)
    |>.filter (!·.isEmpty) |>.toArray

private def parseSelfDamageSentence? (raw : String) (cardName : String := "") : Option Nat := Id.run do
  let raw := replaceCardNameOutsideQuotes raw cardName "this permanent"
  let s := cleanClause raw
  let some (subj, rest) := splitFirstCI? s " deals " | return none
  if !isSelfObjectPhrase subj then return none
  let some amtStr := dropSuffixCI? rest " damage to you" | return none
  parseNatWord? amtStr

private def standaloneRiderMap : Std.HashMap String SpellRiderSpec :=
  Std.HashMap.ofList [
    ("that spell can't be countered", .cantBeCountered),
    ("if that mana is spent on a spell, that spell can't be countered", .cantBeCountered),
    ("if that mana is spent on a creature spell, it can't be countered", .cantBeCountered),
    ("if that mana is spent to cast a creature spell, that spell can't be countered", .cantBeCountered),
    ("that creature gains haste", .gainsHaste),
    ("that creature gains haste until end of turn", .gainsHaste),
    ("if that mana is spent on a creature spell, it gains haste", .gainsHaste),
    ("if that mana is spent on a creature spell, it gains haste until end of turn", .gainsHaste),
    ("if any of that mana is spent on a creature spell, it gains haste", .gainsHaste),
    ("if any of that mana is spent on a creature spell, it gains haste until end of turn", .gainsHaste),
    ("if that mana is spent to cast a creature spell, that creature gains haste", .gainsHaste),
    ("if that mana is spent to cast a creature spell, that creature gains haste until end of turn", .gainsHaste),
    ("that creature enters with an additional +1/+1 counter on it", .entersWithPlusOneCounters 1),
    ("that creature enters with a +1/+1 counter on it", .entersWithPlusOneCounters 1),
    ("if that mana is spent on a creature spell, that creature enters with a +1/+1 counter on it", .entersWithPlusOneCounters 1),
    ("if that mana is spent on a creature spell, that creature enters with an additional +1/+1 counter on it", .entersWithPlusOneCounters 1),
    ("if that mana is spent to cast a creature spell, that creature enters with a +1/+1 counter on it", .entersWithPlusOneCounters 1),
    ("if that mana is spent to cast a creature spell, that creature enters with an additional +1/+1 counter on it", .entersWithPlusOneCounters 1),
    ("if you spend this mana to cast your commander, it enters with a number of additional +1/+1 counters on it equal to the number of times it's been cast from the command zone this game", .commanderCastCountPlusOneCounters),
    ("when you spend this mana to cast your commander, scry x, where x is the number of times it's been cast from the command zone this game", .onCommanderCastScryCount),
    ("when you spend this mana to cast a spell or activate an ability, copy that spell or ability", .copySpellOrAbility),
    ("when you spend this mana to cast an instant or sorcery spell with mana value 3 or less, you may exile that spell instead of putting it into its owner's graveyard as it resolves",
      .onCastMayExileLinkedToSource (.and (.or (.hasType .instant) (.hasType .sorcery)) (.manaValueAtMost 3)))
  ]

private def parseStandaloneRiderSentence? (raw : String) : Option SpellRiderSpec := Id.run do
  let sl := LowerSlice.ofClean raw
  if let some r := standaloneRiderMap.get? sl.low then return some r
  if let some rest := (sl.dropPrefixLow? "that creature enters with ").orElse
      (fun _ => (sl.dropPrefixLow? "if that mana is spent on a creature spell, that creature enters with ").orElse
        (fun _ => sl.dropPrefixLow? "if that mana is spent to cast a creature spell, that creature enters with ")) then
    let rest := (dropPrefixCI? rest "an additional ").getD rest
    let rest := (dropSuffixCI? rest " on it").getD rest
    if let some nStr0 := (dropSuffixCI? rest " +1/+1 counters").orElse
        (fun _ => dropSuffixCI? rest " +1/+1 counter") then
      let nStr := (dropSuffixCI? nStr0 " additional").getD nStr0
      if let some n := parseNatWord? nStr then
        return some (.entersWithPlusOneCounters n)
  if let some afterSpent := (sl.dropPrefixLow? "if that mana is spent to cast ").orElse
      (fun _ => sl.dropPrefixLow? "if that mana is spent on ") then
    if let some spellPart := (dropSuffixCI? afterSpent ", that spell can't be countered").orElse
        (fun _ => dropSuffixCI? afterSpent ", it can't be countered") then
      if let some pred := ManaSpendRestriction.parseSpellClause? spellPart then
        if pred == .any then
          return some .cantBeCountered
        else
          return some (.cantBeCounteredIf pred)
    if let some spellPart := (dropSuffixCI? afterSpent ", it gains haste until end of turn").orElse
        (fun _ => (dropSuffixCI? afterSpent ", it gains haste").orElse
        (fun _ => (dropSuffixCI? afterSpent ", that creature gains haste until end of turn").orElse
        (fun _ => dropSuffixCI? afterSpent ", that creature gains haste"))) then
      if let some pred := ManaSpendRestriction.parseSpellClause? spellPart then
        if pred == .hasType .creature then
          return some .gainsHaste
        else
          return some (.gainsHasteIf pred)
    if let some (spellPart, afterEnters) := (splitFirstCI? afterSpent ", that creature enters with ").orElse
        (fun _ => splitFirstCI? afterSpent ", it enters with ") then
      if let some pred := ManaSpendRestriction.parseSpellClause? spellPart then
        let rest := (dropSuffixCI? afterEnters " on it").getD afterEnters
        let rest := (dropPrefixCI? rest "an additional ").map ("1 " ++ ·) |>.getD rest
        if let some nStr0 := (dropSuffixCI? rest " +1/+1 counters").orElse
            (fun _ => dropSuffixCI? rest " +1/+1 counter") then
          let nStr := (dropSuffixCI? nStr0 " additional").getD nStr0
          if let some n := parseNatWord? nStr then
            if pred == .hasType .creature then
              return some (.entersWithPlusOneCounters n)
            else
              return some (.entersWithPlusOneCountersIf pred n)
  return none

/-- Parse the effect sentences of a mana ability (everything after `":"` with any
`"Activate ..."` restriction sentences already stripped) into a `ManaProductionSpec`. -/
def parseManaProductionSpec (sentences : Array String) (cardName : String := "") :
    Option ManaProductionSpec := Id.run do
  let some s0 := sentences[0]? | return none
  let mut idx : Nat := 0
  let mut spec? : Option ManaSpec := none
  let mut dontLoseUntilEot : Bool := false

  if lower s0 == "choose a color" && sentences.size ≥ 2 then
    let some s1Raw := sentences[1]? | return none
    let s1 := replaceCardNameOutsideQuotes s1Raw cardName "this permanent"
    if let some rest := dropPrefixCI? s1 "add one mana of that color for each " then
      let rLow := lower rest
      if rLow == "different power among creatures you control" then
        spec? := some (.oneOf .anyColor (.aggregate .countDistinct (.stat .power) .creaturesYouControl))
        idx := 2
      else if let some (ctrStr, hostStr) := (splitFirstCI? rest " counter on ").orElse
          (fun _ => splitFirstCI? rest " counters on ") then
        let ws := (splitWords ctrStr).toList.map lower
        match CounterKind.ofPrefix ws, parseObjectExpr? hostStr with
        | some (k, n), some host =>
          if n == ws.length then
            spec? := some (.oneOf .anyColor (.counterCount (some k) host))
            idx := 2
          else return none
        | _, _ => return none
      else if let some subStr := dropSuffixCI? rest " you control" then
        match CardSubtype.ofOracle? subStr with
        | some sub =>
          spec? := some (.oneOf .anyColor (ValueExpr.count (.controlledOfSubtype sub)))
          idx := 2
        | none =>
          match parseValueExpr s!"the number of {rest}" with
          | some v => spec? := some (.oneOf .anyColor v); idx := 2
          | none => return none
      else if let some v := parseValueExpr s!"the number of {rest}" then
        spec? := some (.oneOf .anyColor v); idx := 2
      else return none
    else if let some rest := dropPrefixCI? s1 "add an amount of mana of that color equal to " then
      match parseValueExpr rest with
      | some v => spec? := some (.oneOf .anyColor v); idx := 2
      | none => return none
    else return none
  else if let some objsStr := dropPrefixCI? s0 "choose a color of " then
    if sentences.size ≥ 2 then
      let some s1Raw := sentences[1]? | return none
      if lower s1Raw == "add one mana of that color" then
        let some objs := parseObjectExpr? objsStr | return none
        spec? := some (.colorAmong (.colorsAmong objs) false)
        idx := 2
      else return none
    else return none
  else if let some restFor := dropPrefixCI? s0 "for each color among " then
    if let some objsStr := dropSuffixCI? restFor ", add one mana of that color" then
      let some objs := parseObjectExpr? objsStr | return none
      spec? := some (.oneOfEachColor objs)
      idx := 1
    else return none
  else if let some restEach := dropPrefixCI? s0 "add one mana of each color among " then
    let some objs := parseObjectExpr? restEach | return none
    spec? := some (.oneOfEachColor objs)
    idx := 1
  else
    let some rest := dropPrefixCI? s0 "add " | return none
    let some sp := parseManaSpec rest cardName | return none
    spec? := some sp
    idx := 1

  let some spec := spec? | return none
  let mut restriction : Option ManaSpendRestriction := none
  let mut riders : Array SpellRiderSpec := #[]
  let mut damageYou : Nat := 0
  let mut dontLoseUntilEndOfCombat : Bool := false

  while idx < sentences.size do
    let some sent := sentences[idx]? | break
    let sLow := lower sent
    if let some dmg := parseSelfDamageSentence? sent cardName then
      damageYou := damageYou + dmg
    else if sLow == "until end of turn, you don't lose this mana as steps and phases end" ||
        sLow == "you don't lose this mana as steps and phases end until end of turn" then
      dontLoseUntilEot := true
    else if sLow == "until end of combat, you don't lose this mana as steps and phases end" ||
        sLow == "until end of combat, you don't lose this mana as steps end" ||
        sLow == "you don't lose this mana as steps and phases end until end of combat" ||
        sLow == "you don't lose this mana as steps end until end of combat" then
      dontLoseUntilEndOfCombat := true
    else if sLow.startsWith "spend this mana " || sLow.startsWith "this mana can't be spent " ||
        sLow.startsWith "this mana cannot be spent " then
      match ManaSpendRestriction.parseOracle? sent with
      | some r =>
        restriction := some r
        for rd in r.riders do
          if !riders.contains rd then riders := riders.push rd
      | none => return none
    else if let some rd := parseStandaloneRiderSentence? sent then
      if !riders.contains rd then riders := riders.push rd
    else if sLow == "you may choose new targets for the copy" && riders.contains .copySpellOrAbility then
      pure ()
    else if sLow.startsWith "when that mana is spent to cast a creature spell that shares a creature type with your commander, scry " then
      pure ()
    else
      return none
    idx := idx + 1

  return some { spec, restriction, riders, damageYou, dontLoseUntilEot, dontLoseUntilEndOfCombat }

/-- Parse a complete Oracle mana-producing activated ability line
(`"<cost>: Add ... [self-damage.] [Spend this mana ...] [Activate only ...]"`)
into a unified `ActivatedAbility` with `PlayerOp.addMana` in `effect.body` (CR 605.1a). -/
def parseManaAbilityLine (raw : String) (cardName : String := "") : Option ActivatedAbility := Id.run do
  let cleaned := stripReminderText raw
  let lowClean := lower cleaned
  if lowClean.startsWith "whenever " || lowClean.startsWith "when " ||
      lowClean.startsWith "at the beginning" then
    return none
  let some (costRaw, bodyRaw) := splitFirstCI? cleaned ":" | return none
  if !(lower bodyRaw).contains "add " then return none

  let mut costStr := costRaw.trimAscii.copy
  let mut tag? : Option ActivationMechanicTag := none
  let mut lifetimeLimit? : Option Nat := none
  let mut turnLimit? : Option Nat := none
  let mut condition? : Option Condition := none

  let conjoinManaCond (prev? : Option Condition) (next : Condition) : Option Condition :=
    match prev? with
    | none => some next
    | some prev =>
      if prev == next then some prev
      else
        let flat (c : Condition) : Array Condition :=
          match c with
          | .all #[.exists .this, .forAll .this (.hasDesignation .solved)] => #[c]
          | .all cs => cs
          | other => #[other]
        let merged := (flat prev).foldl (fun acc c => if acc.contains c then acc else acc.push c) #[]
        let merged := (flat next).foldl (fun acc c => if acc.contains c then acc else acc.push c) merged
        if h0 : merged.size = 0 then none
        else if h1 : merged.size = 1 then some (merged[0]'(by omega))
        else some (.all merged)

  let mut isSolved := false
  if let some rest := (dropPrefixCI? costStr "exhaust — ").orElse
      (fun _ => dropPrefixCI? costStr "exhaust—") then
    costStr := rest; tag? := some .exhaust; lifetimeLimit? := some 1
  else if let some rest := (dropPrefixCI? costStr "boast — ").orElse
      (fun _ => dropPrefixCI? costStr "boast—") then
    costStr := rest; tag? := some .boast; turnLimit? := some 1
    condition? := some ActivatedAbility.condSourceAttackedThisTurn
  else if let some rest := (dropPrefixCI? costStr "solved — ").orElse
      (fun _ => dropPrefixCI? costStr "solved—") then
    costStr := rest
    isSolved := true

  let costStrNorm := replaceCardNameOutsideQuotes costStr cardName "this permanent"
  let some cost := parseCostSpec costStrNorm | return none
  if cost.isLoyalty then return none

  let allSents := splitManaSentences bodyRaw
  if allSents.isEmpty then return none

  let mut manaSents : Array String := #[]
  let mut timing : ActivationTiming := .instant
  let mut activeZones : Array ZoneKind := #[.battlefield]

  for sent in allSents do
    let sSl := LowerSlice.of sent
    match sSl.low with
    | "activate only as a sorcery" => timing := .sorcery
    | "activate only during your turn" => condition? := conjoinManaCond condition? .isYourTurn
    | "activate only once each turn" => turnLimit? := some 1
    | "activate only once" => lifetimeLimit? := some 1
    | "activate only from your graveyard" => activeZones := #[.graveyard]
    | "activate only from your hand" => activeZones := #[.hand]
    | _ =>
      if let some rest := sSl.dropPrefixLow? "activate no more than " then
        if let some nStr := dropSuffixCI? rest " times each turn" then
          if let some n := parseNatWord? nStr then turnLimit? := some n
          else return none
        else if let some nStr := dropSuffixCI? rest " times" then
          if let some n := parseNatWord? nStr then lifetimeLimit? := some n
          else return none
        else return none
      else if let some condStr := sSl.dropPrefixLow? "activate only if " then
        let condStrNorm := replaceCardNameOutsideQuotes condStr cardName "this permanent"
        match parseCondition condStrNorm with
        | some c => condition? := conjoinManaCond condition? c
        | none => return none
      else
        manaSents := manaSents.push sent

  if isSolved then
    condition? := conjoinManaCond condition? (Condition.thisMatches (.hasDesignation .solved))

  -- Conditional mana replacement: `"Add <base>. If <cond>, add <alt> instead."` (Urza's Mine/Power Plant/Tower)
  if hm2 : manaSents.size = 2 then
    let s0 := manaSents[0]'(by omega)
    let s1 := manaSents[1]'(by omega)
    if let some ifRest := dropPrefixCI? s1 "if " then
      if let some (condStr, addTail) := splitFirstCI? ifRest ", add " then
        if let some altManaStr := dropSuffixCI? addTail " instead" then
          let condStrNorm := replaceCardNameOutsideQuotes condStr cardName "this permanent"
          match parseManaProductionSpec #[s0] cardName,
                parseManaProductionSpec #["Add " ++ altManaStr] cardName,
                parseCondition condStrNorm with
          | some baseMp, some altMp, some cond =>
            return some {
              cost
              effect := { body := .ifCond cond (.player (.addMana .you altMp)) (.player (.addMana .you baseMp)) }
              timing
              activeZones
              turnLimit?
              lifetimeLimit?
              condition?
              tag?
            }
          | _, _, _ => pure ()

  let some mp := parseManaProductionSpec manaSents cardName | return none
  return some {
    cost
    effect := { body := .player (.addMana .you mp) }
    timing
    activeZones
    turnLimit?
    lifetimeLimit?
    condition?
    tag?
  }

end Mtg.Engine.Parser
