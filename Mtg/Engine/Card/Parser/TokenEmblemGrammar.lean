import Mtg.Engine.Card.Ability
import Mtg.Engine.Card.Token
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprNounValue
import Mtg.Engine.Card.Parser.KeywordGrammar
import Mtg.Engine.Card.Parser.DiscourseBind

/-!
# Stage-4b-i Compositional Token, Copy-Modification & Emblem Grammar (CR 111, 114, 707.9)

Compositional parsers for:
- `GrantedAbility` (`keyword`, `activated`, `triggered`, `static`).
- `CopyModification` (`"except ..."` clauses on copy tokens & copy effects).
- `TokenSpec` + `EnterMods` (`predefined`, card-name-shorthand, `copyOf`, and
  arbitrary `custom` creature/artifact/planeswalker/enchantment tokens).
- `EmblemSpec` (`"an emblem with \"...\""`).
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### `GrantedAbility` Parser -/

/-- Promote nested single-quoted ability spans (` '...'`) inside an unwrapped double-quoted
ability to double quotes (` "..."`), preserving contractions and possessives (`don't`, `it's`, `owner's`). -/
private def promoteInnerSingleQuotes (s : String) : String := Id.run do
  if !s.contains '\'' then return s
  let cs := s.toList.toArray
  let mut out : Array Char := #[]
  let mut inSingle := false
  for i in [0 : cs.size] do
    if hi : i < cs.size then
      let c := cs[i]
      if c == '\'' then
        if !inSingle then
          let prevOk := if h0 : 0 < i then
              let p := cs[i - 1]'(by omega)
              p == ' ' || p == ',' || p == '('
            else true
          let nextOk := if h1 : i + 1 < cs.size then
              let n := cs[i + 1]
              n != 's' && n != ' ' && n != ',' && n != '.'
            else false
          if prevOk && nextOk then
            out := out.push '"'
            inSingle := true
          else
            out := out.push c
        else
          let nextOk := if h1 : i + 1 < cs.size then
              let n := cs[i + 1]
              n == ' ' || n == ',' || n == '.' || n == ')' || n == '"'
            else true
          if nextOk then
            out := out.push '"'
            inSingle := false
          else
            out := out.push c
      else
        out := out.push c
  return String.ofList out.toList

/-- Parse a single quoted or unquoted ability granted to a token or copy exception
into `GrantedAbility` using `qp`. -/
private def parseGrantedAbilityCore? (qp : QuotedAbilityParsers) (raw : String)
    (tokenName : String := "") : Option GrantedAbility := Id.run do
  let s0 := (cleanClause raw).trimAscii.copy
  let unwrapped :=
    if s0.startsWith "\"" && s0.endsWith "\"" && s0.length >= 2 then
      promoteInnerSingleQuotes (((s0.drop 1).copy.dropEnd 1).copy)
    else if s0.startsWith "'" && s0.endsWith "'" && s0.length >= 2 then
      ((s0.drop 1).copy.dropEnd 1).copy
    else
      promoteInnerSingleQuotes (s0.replace "\"" "")
  let s := (cleanClause unwrapped).trimAscii.copy
  if s.isEmpty then return none
  let sl := LowerSlice.of s
  let low := sl.low
  -- Equip shortcut on tokens (`"equip {2}"` -> `GrantedAbility.equipGeneric 2` / activated)
  if let some eqRest := sl.dropPrefixLow? "equip " then
    if let some mc := parseManaCost? eqRest then
      return some (.activated {
        cost := CostSpec.ofMana mc
        effect := { targets := .creatureYouControl, body := .permanent (.attach .this (.target 0)) }
        timing := .sorcery
        tag? := some (.equip none)
      })
  -- Common token static shortcuts (`Enchant creature`, `Equipped creature gets +P/+T`, `can't block`, `attacks each combat`)
  if low == "enchant creature" then
    return some (.static (.enchantRestriction { domain := .object .battlefield (.hasType .creature), count := .exact 1 }))
  if let some ptRest := sl.dropPrefixLow? "equipped creature gets " then
    if let some (p, t) := parsePTDeltaInt? ptRest then
      return some (GrantedAbility.equippedCreatureGets p t)
  if low == "this token can't block" || low == "this tokens can't block" ||
      low == "this creature can't block" || low == "this permanent can't block" then
    return some GrantedAbility.cantBlock
  if low == "this token can't block or be blocked by non-spirit creatures" ||
      low == "this creature can't block or be blocked by non-spirit creatures" then
    let nonSpirit : ObjectPred := .all #[.hasType .creature, .not (.hasSubtype (.literal .spirit))]
    return some (.static (.ruleModifying none (.all #[
      .combat (.cantBlockMatching (.sameAs .this) nonSpirit),
      .combat (.cantBeBlockedBy .self nonSpirit)
    ])))
  if sl.endsWithLow " attacks each combat if able" then
    return some GrantedAbility.attacksEachCombatIfAble
  if let some maxRest := sl.dropPrefixLow? "this token can't be blocked by more than " then
    let w := (splitWordsRaw maxRest).getD 0 ""
    if let some n := parseNatWord? w then
      return some (GrantedAbility.cantBeBlockedByMoreThan n)
  if let some (_, maxRest) := sl.splitFirstLow? " can't be blocked by more than " then
    let w := (splitWordsRaw maxRest).getD 0 ""
    if let some n := parseNatWord? w then
      return some (GrantedAbility.cantBeBlockedByMoreThan n)
  -- Check keyword (`toxic 1`, `flying`, etc.)
  if let some kw := parseKeywordAbility s then
    return some (.keyword kw)
  -- Strip optional ability word before classifying triggered/activated/static
  let (lbl?, body) := extractLeadingLabel s
  let selfAlias := if tokenName.isEmpty then "this token" else tokenName
  if lbl? == some .infinity || lbl? == some .maxSpeed then
    let normFull :=
      let b1 :=
        if tokenName.isEmpty then s
        else replaceCardNameOutsideQuotes s tokenName "this permanent"
      b1.replace "this token" "this permanent" |>.replace "This token" "This permanent"
    if let some sa := qp.parseStatic normFull selfAlias then
      return some (.static sa)
    return none
  let normBody :=
    let b1 :=
      if tokenName.isEmpty then body
      else replaceCardNameOutsideQuotes body tokenName "this permanent"
    b1.replace "this token" "this permanent" |>.replace "This token" "This permanent"
  -- Top-level `:` -> activated ability (preserve mechanic label like `Boast —`, `Exhaust —`, `Power-up —`)
  if hasTopLevelColon normBody then
    let actInput :=
      if lbl?.isSome then
        let b1 :=
          if tokenName.isEmpty then s
          else replaceCardNameOutsideQuotes s tokenName "this permanent"
        b1.replace "this token" "this permanent" |>.replace "This token" "This permanent"
      else normBody
    if let some ab := qp.parseActivated actInput selfAlias then
      return some (.activated ab)
  -- Starts with When / Whenever / At -> triggered ability
  let bLow := lower normBody
  if bLow.startsWith "when " || bLow.startsWith "whenever " || bLow.startsWith "at " then
    if let some ab := qp.parseTriggered normBody selfAlias then
      return some (.triggered ab)
  -- Static ability fallback
  if let some sa := qp.parseStatic normBody selfAlias then
    return some (.static sa)
  return none

/-- Parse a single quoted or unquoted ability granted to a token or copy exception
into `GrantedAbility` using `qp`. When `creatorCardName` is supplied and differs
from `tokenName`, falls back to rewriting references to `creatorCardName` as
`"the permanent that created it"` (`ObjectExpr.tokenCreator`, e.g. Gutter Grime). -/
def parseGrantedAbility? (qp : QuotedAbilityParsers) (raw : String)
    (tokenName : String := "") (creatorCardName : String := "") : Option GrantedAbility :=
  match parseGrantedAbilityCore? qp raw tokenName with
  | some ga => some ga
  | none =>
    if !creatorCardName.isEmpty && lower creatorCardName != lower tokenName &&
        (lower raw).contains (lower creatorCardName) then
      let s0 := (cleanClause raw).trimAscii.copy
      let inner :=
        if s0.startsWith "\"" && s0.endsWith "\"" && s0.length >= 2 then
          ((s0.drop 1).copy.dropEnd 1).copy
        else if s0.startsWith "'" && s0.endsWith "'" && s0.length >= 2 then
          ((s0.drop 1).copy.dropEnd 1).copy
        else s0
      let replaced := replaceCardNameOutsideQuotes inner creatorCardName "the permanent that created it"
      if replaced != inner then parseGrantedAbilityCore? qp replaced tokenName
      else none
    else none

/-! ### `CopyModification` Parser (CR 707.9) -/

private def parsePTFixedSlash? (w : String) : Option (Int × Int) :=
  match w.splitOn "/" with
  | [p, t] =>
    match p.toInt?, t.toInt? with
    | some pv, some tv => some (pv, tv)
    | _, _ => none
  | _ => none

private def copyModClauseSeps : Array (String × Nat) := #[
  (", and it ", 6), (", and it's ", 6), (", and its ", 6), (", and he ", 6), (", and he's ", 6), (", and his ", 6),
  (", and she ", 6), (", and she's ", 6), (", and her ", 6), (", and they ", 6), (", and they're ", 6),
  (", it ", 2), (", it's ", 2), (", its ", 2), (", he ", 2), (", he's ", 2), (", his ", 2), (", she ", 2), (", she's ", 2), (", her ", 2),
  (" and it ", 5), (" and it's ", 5), (" and its ", 5), (" and he ", 5), (" and he's ", 5), (" and his ", 5),
  (" and she ", 5), (" and she's ", 5), (" and her ", 5), (" and they ", 5), (" and they're ", 5),
  (", and has ", 6), (" and has ", 5), (", has ", 2),
  (", and is ", 6), (" and is ", 5), (", is ", 2), (", and are ", 6), (" and are ", 5), (", are ", 2)
]

/-- Split a copy-modification exception body on top-level pronoun/verb clause boundaries
using byte-index slicing (zero `Array Char` / `String.ofList` allocations) while
preserving commas inside card names like `"Taskmaster, Mercenary Mimic"`. -/
private def splitCopyModClauses (body : String) : Array String := Id.run do
  let sl := LowerSlice.of body
  let sz := sl.low.utf8ByteSize
  let mut out : Array String := #[]
  let mut segStart : Nat := 0
  let mut inQuote := false
  let mut i : Nat := 0
  while i < sz do
    if h : i < sz then
      have hs : (⟨i⟩ : String.Pos.Raw) < sl.low.rawEndPos := by
        simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact h
      let b := sl.low.getUTF8Byte ⟨i⟩ hs
      if b == 34 then
        inQuote := !inQuote
        i := i + 1
      else if !inQuote && (b == 44 || b == 32) then
        let mut adv? : Option Nat := none
        for (sep, adv) in copyModClauseSeps do
          if bytesMatchAtLow sl.low i sep then
            adv? := some adv
            break
        match adv? with
        | some adv =>
          let piece := extractTrimmed sl.orig segStart i
          if !piece.isEmpty then out := out.push piece
          i := i + adv
          segStart := i
        | none =>
          i := i + 1
      else
        i := i + 1
    else break
  let tail := extractTrimmed sl.orig segStart sz
  if !tail.isEmpty then out := out.push tail
  return out

/-- Parse `"except <clause1>, <clause2>, and <clause3>"` into `Array CopyModification`. -/
def parseCopyModifications? (qp : QuotedAbilityParsers) (raw : String)
    (cardName : String := "") : Option (Array CopyModification) := Id.run do
  let cleaned := (cleanClause raw).trimAscii.copy
  let body := (dropPrefixCI? cleaned "except ").getD cleaned
  if body.isEmpty then return some #[]
  let bodyLow := lower body
  if (bodyLow.startsWith "their power is half " || bodyLow.startsWith "its power is half ") &&
      bodyLow.contains "toughness is half " then
    return some #[.setHalfOriginalPT (!bodyLow.contains "rounded down")]
  let rawClauses := splitCopyModClauses body
  let mut mods : Array CopyModification := #[]
  for clause0 in rawClauses do
    let sl := LowerSlice.ofClean clause0
    let low := sl.low
    -- `"it isn't legendary"` / `"it's not legendary"` / `"the tokens aren't legendary"` / `"they aren't legendary"`
    if let some supStr := (sl.dropPrefixLow? "it isn't ").orElse
        (fun _ => (sl.dropPrefixLow? "it is not ").orElse
          (fun _ => (sl.dropPrefixLow? "it's not ").orElse
            (fun _ => (sl.dropPrefixLow? "the tokens aren't ").orElse
              (fun _ => (sl.dropPrefixLow? "the token isn't ").orElse
                (fun _ => (sl.dropPrefixLow? "they aren't ").orElse
                  (fun _ => sl.dropPrefixLow? "they're not ")))))) then
      if let some sup := Supertype.ofOracle? supStr then
        mods := mods.push (.removeSupertype sup)
        continue
      return none
    -- `"its/his/her starting loyalty is <N>"` (`Jace, Mirror Mage`)
    if let some loyStr := (sl.dropPrefixLow? "its starting loyalty is ").orElse
        (fun _ => (sl.dropPrefixLow? "his starting loyalty is ").orElse
          (fun _ => sl.dropPrefixLow? "her starting loyalty is ")) then
      if let some n := parseNatWord? loyStr then
        mods := mods.push (.setStartingLoyalty n)
        continue
    -- `"its/his/her/their name is <Name>"`
    if let some nameStr := (sl.dropPrefixLow? "its name is ").orElse
        (fun _ => (sl.dropPrefixLow? "his name is ").orElse
          (fun _ => (sl.dropPrefixLow? "her name is ").orElse
            (fun _ => (sl.dropPrefixLow? "their name is ").orElse
              (fun _ => (sl.dropPrefixLow? "it's named ").orElse
                (fun _ => sl.dropPrefixLow? "they're named "))))) then
      let rawN := nameStr.trimAscii.copy
      let fixedName :=
        if !cardName.isEmpty && (lower rawN).startsWith "this permanent" then cardName
        else rawN
      mods := mods.push (.setName fixedName)
      continue
    -- `"its/their creature types are <Subtypes>"` / `"its/their subtypes are <Subtypes>"`
    if let some subStr := (sl.dropPrefixLow? "its subtypes are ").orElse
        (fun _ => sl.dropPrefixLow? "their subtypes are ") then
      let mut subs : Array CardSubtype := #[]
      for w in splitWordsRaw subStr do
        let some sub := CardSubtype.ofOracle? w | return none
        subs := subs.push sub
      if subs.isEmpty then return none
      mods := mods.push (.setSubtypes subs)
      continue
    if let some subStr := (sl.dropPrefixLow? "its creature types are ").orElse
        (fun _ => sl.dropPrefixLow? "their creature types are ") then
      let mut subs : Array CardSubtype := #[]
      for w in splitWordsRaw subStr do
        let some sub := CardSubtype.ofOracle? w | return none
        subs := subs.push sub
      if subs.isEmpty then return none
      mods := mods.push (.replaceCreatureSubtypes subs)
      continue
    -- `"its power and toughness are equal to this creature's power and toughness"` (`Hulking Metamorph`)
    if low == "its power and toughness are equal to this creature's power and toughness" ||
        low == "its power and toughness are equal to this permanent's power and toughness" ||
        low == "the token's power and toughness are equal to this permanent's power and toughness" ||
        low == "the token's power and toughness are equal to this creature's power and toughness" then
      mods := mods.push .keepSelfPT
      continue
    -- `"it has no mana cost"` / `"the token has no mana cost"` (`Vizier of Many Faces`)
    if low == "it has no mana cost" || low == "the token has no mana cost" ||
        low == "they have no mana cost" || low == "has no mana cost" then
      mods := mods.push .removeManaCost
      continue
    -- `"it has <keywords and/or quoted abilities>"` / `"he has ..."` / `"she has ..."` / `"has ..."`
    if let some hasStr := (sl.dropPrefixLow? "it has ").orElse
        (fun _ => (sl.dropPrefixLow? "he has ").orElse
          (fun _ => (sl.dropPrefixLow? "she has ").orElse
            (fun _ => (sl.dropPrefixLow? "they have ").orElse
              (fun _ => sl.dropPrefixLow? "has ")))) then
      if let some (kwStr, tagStr) := (splitFirstUnquotedCI? hasStr " if that creature doesn't have ").orElse
          (fun _ => splitFirstUnquotedCI? hasStr " if it doesn't have ") then
        match KeywordTag.ofOracle? tagStr, parseKeywordAbility kwStr with
        | some tag, some kw =>
          mods := mods.push (.addKeywordIfMissing tag kw)
          continue
        | _, _ => pure ()
      let items := splitTopLevelList hasStr
      if items.isEmpty then return none
      let mut kws : Array KeywordAbility := #[]
      let mut abs : Array GrantedAbility := #[]
      let mut keepSelf := false
      let mut keepOther := false
      for it in items do
        let itClean := it.trimAscii.copy
        let itLow := lower itClean
        if itLow == "this ability" then
          keepSelf := true
        else if itLow == "this permanent's other abilities" ||
            itLow == "this creature's other abilities" ||
            itLow == "its other abilities" then
          keepOther := true
        else if itClean.startsWith "\"" then
          let some ga := parseGrantedAbility? qp itClean cardName | return none
          abs := abs.push ga
        else if let some kw := parseKeywordAbility itClean then
          kws := kws.push kw
        else
          let some ga := parseGrantedAbility? qp itClean cardName | return none
          abs := abs.push ga
      if !kws.isEmpty then
        let sortedKws := kws.qsort (fun a b => a.displayOrder < b.displayOrder)
        mods := mods.push (.addKeywords sortedKws)
      if !abs.isEmpty then mods := mods.push (.addAbilities abs)
      if keepSelf then mods := mods.push .keepSelfAbility
      if keepOther then mods := mods.push .keepOtherAbilities
      continue
    -- `"it loses all other card types"` / `"loses all other card types"` (CR 707.9b, e.g. Espers to Magicite, Shelob)
    if low == "it loses all other card types" || low == "loses all other card types" ||
        low == "they lose all other card types" || low == "lose all other card types" then
      let mut handled := false
      for k in [0 : mods.size] do
        let j := mods.size - 1 - k
        if hj : j < mods.size then
          match mods[j] with
          | .addTypes tys =>
            mods := mods.set j (.setTypes tys) hj
            handled := true
            break
          | .setTypes _ =>
            handled := true
            break
          | _ => pure ()
      if handled then continue
      return none
    -- `"it's / he's / she's / they're / the token is ... [in addition to its/his/her other types/colors]"`
    if let some isRest := (sl.dropPrefixLow? "it's ").orElse
        (fun _ => (sl.dropPrefixLow? "the token is ").orElse
          (fun _ => (sl.dropPrefixLow? "the tokens are ").orElse
            (fun _ => (sl.dropPrefixLow? "he's ").orElse
              (fun _ => (sl.dropPrefixLow? "she's ").orElse
                (fun _ => (sl.dropPrefixLow? "they're ").orElse
                  (fun _ => (sl.dropPrefixLow? "they are ").orElse
                    (fun _ => (sl.dropPrefixLow? "it is ").orElse
                      (fun _ => (sl.dropPrefixLow? "is ").orElse
                        (fun _ => sl.dropPrefixLow? "are "))))))))) then
      let (losesOtherTypes, isRest) :=
        match (dropSuffixCI? isRest " and it loses all other card types").orElse
            (fun _ => (dropSuffixCI? isRest " and loses all other card types").orElse
              (fun _ => (dropSuffixCI? isRest ", and it loses all other card types").orElse
                (fun _ => (dropSuffixCI? isRest " and they lose all other card types").orElse
                  (fun _ => (dropSuffixCI? isRest " and lose all other card types").orElse
                    (fun _ => dropSuffixCI? isRest ", and they lose all other card types"))))) with
        | some c => (true, c)
        | none => (false, isRest)
      let (inAddBoth, core0) :=
        match (dropSuffixCI? isRest " in addition to its other colors and types").orElse
            (fun _ => (dropSuffixCI? isRest " in addition to its other types and colors").orElse
              (fun _ => (dropSuffixCI? isRest " in addition to their other colors and types").orElse
                (fun _ => dropSuffixCI? isRest " in addition to their other types and colors"))) with
        | some c => (true, c)
        | none => (false, isRest)
      let (inAddTypes, core1) :=
        if inAddBoth then (true, core0)
        else
          match (dropSuffixCI? core0 " in addition to its other creature types").orElse
              (fun _ => (dropSuffixCI? core0 " in addition to his other creature types").orElse
                (fun _ => (dropSuffixCI? core0 " in addition to her other creature types").orElse
                  (fun _ => (dropSuffixCI? core0 " in addition to their other creature types").orElse
                    (fun _ => (dropSuffixCI? core0 " in addition to its other types").orElse
                      (fun _ => (dropSuffixCI? core0 " in addition to his other types").orElse
                        (fun _ => (dropSuffixCI? core0 " in addition to her other types").orElse
                          (fun _ => dropSuffixCI? core0 " in addition to their other types"))))))) with
          | some c => (true, c)
          | none => (false, core0)
      let (inAddColors, core2) :=
        if inAddBoth then (true, core1)
        else
          match (dropSuffixCI? core1 " in addition to its other colors").orElse
              (fun _ => (dropSuffixCI? core1 " in addition to his other colors").orElse
                (fun _ => (dropSuffixCI? core1 " in addition to her other colors").orElse
                  (fun _ => dropSuffixCI? core1 " in addition to their other colors"))) with
          | some c => (true, c)
          | none => (false, core1)
      let core3 :=
        (dropPrefixCI? core2 "an ").orElse (fun _ => dropPrefixCI? core2 "a ")
          |>.getD core2
      let (core4, extraKws, extraAbs) : String × Array KeywordAbility × Array GrantedAbility :=
        match splitFirstUnquotedCI? core3 " with " with
        | some (beforeW, withStr) =>
          match parseKeywordList? withStr with
          | some kws => (beforeW, kws, #[])
          | none =>
            let trimmed := withStr.trimAscii.copy
            if trimmed.startsWith "\"" && trimmed.endsWith "\"" then
              let inner0 := ((trimmed.drop 1).dropEnd 1).trimAscii.copy
              let inner := if inner0.endsWith "," then (inner0.dropEnd 1).trimAscii.copy else inner0
              match parseGrantedAbility? qp s!"\"{inner}\"" cardName with
              | some ga => (beforeW, #[], #[ga])
              | none => (core3, #[], #[])
            else (core3, #[], #[])
        | none => (core3, #[], #[])
      let (core4, namedOpt?) : String × Option String :=
        match splitLastUnquotedCI? core4 " named " with
        | some (preN, nm) =>
          let nmClean := cleanClause nm
          if !nmClean.isEmpty && !nmClean.contains '"' then (preN, some nmClean)
          else (core4, none)
        | none => (core4, none)
      let ws := splitWordsRaw core4
      if ws.isEmpty then return none
      let mut sups : Array Supertype := #[]
      let mut tys : Array CardType := #[]
      let mut subs : Array CardSubtype := #[]
      let mut cols := ColorSet.empty
      let mut sawColorless := false
      let mut pt? : Option (Int × Int) := none
      for w in ws do
        let wl := lower w
        if wl == "and" then
          pure ()
        else if wl == "colorless" then
          sawColorless := true
        else if let some pt := parsePTFixedSlash? w then
          pt? := some pt
        else if let some sup := Supertype.ofOracle? w then
          sups := sups.push sup
        else if let some ty := CardType.ofOracle? w then
          tys := tys.push ty
        else if let some col := parseColorWord? w then
          cols := cols.insert col
        else if let some sub := CardSubtype.ofOracle? w then
          subs := subs.push sub
        else
          return none
      if !sups.isEmpty then mods := mods.push (.addSupertypes sups)
      if let some (p, t) := pt? then mods := mods.push (.setBasePT p t)
      if !cols.isColorless then mods := mods.push (if inAddColors then .addColors cols else .setColors cols)
      else if sawColorless && !inAddColors then mods := mods.push (.setColors ColorSet.empty)
      -- CR 205.1b: "except it's [an] ... artifact creature" retains prior card types even without
      -- "in addition to its other types", unless the clause explicitly removes other card types.
      let isCr205_1bArtifactCreature := tys.contains .artifact && tys.contains .creature
      if !tys.isEmpty then
        mods := mods.push (if losesOtherTypes || (!inAddTypes && !isCr205_1bArtifactCreature) then .setTypes tys else .addTypes tys)
      if !subs.isEmpty then
        if inAddTypes then mods := mods.push (.addSubtypes subs)
        else if losesOtherTypes || subs.any (fun s => s.kind != .creature) then mods := mods.push (.setSubtypes subs)
        else mods := mods.push (.replaceCreatureSubtypes subs)
      if !extraKws.isEmpty then mods := mods.push (.addKeywords extraKws)
      if !extraAbs.isEmpty then mods := mods.push (.addAbilities extraAbs)
      if let some nm := namedOpt? then mods := mods.push (.setName nm)
      if inAddColors && cols.isColorless then return none
      continue
    if low == "it has no mana cost" || low == "they have no mana cost" || low == "has no mana cost" then
      mods := mods.push .removeManaCost
      continue
    if low.isEmpty then continue
    return none
  return some mods

/-! ### `TokenSpec` + `EnterMods` Parser (CR 111 / 707.9) -/

/-- Parse a predefined token word (`Treasure`, `Food`, `Gold`, `Walker`, `Shard`,
`Clue`, `Blood`, `Powerstone`, `Incubator`, Role tokens, `Map`, `Junk`, `Lander`,
`Mutagen`, `Vibranium`, `Heartwood`). -/
def parsePredefinedTokenWord? (raw : String) : Option PredefinedToken :=
  match lower (cleanClause raw) with
  | "treasure" => some .treasure
  | "gold" => some .gold
  | "walker" => some .walker
  | "food" => some .food
  | "clue" => some .clue
  | "blood" => some .blood
  | "incubator" => some .incubator
  | "map" => some .map
  | "junk" => some .junk
  | "lander" => some .lander
  | "mutagen" => some .mutagen
  | "vibranium" => some .vibranium
  | "heartwood" => some .heartwood
  | "powerstone" => some .powerstone
  | "shard" => some .shard
  | "cursed role" => some .cursedRole
  | "monster role" => some .monsterRole
  | "royal role" => some .royalRole
  | "sorcerer role" => some .sorcererRole
  | "wicked role" => some .wickedRole
  | "young hero role" => some .youngHeroRole
  | "virtuous role" => some .virtuousRole
  | "questing role" => some .questingRole
  | _ => none

/-- Parse card-name-shorthand tokens (`Lotus`, `Gingerbrute`, and CR 111.11 named-card tokens). -/
private def parseCardShorthandToken? (raw : String) : Option TokenSpec :=
  match lower (cleanClause raw) with
  | "lotus" => some .lotus
  | "gingerbrute" => some .gingerbrute
  | _ => (NamedCardToken.ofOracle? (cleanClause raw)).map TokenSpec.namedCard

/-- Split a custom token tail `"with <kws/abilities> [named <Name>] [with <abilities>]"`
into `(keywords, abilities, name?)`. -/
private def parseTokenTailWithNamed (qp : QuotedAbilityParsers) (tail : String)
    (existingName? : Option String) (creatorCardName : String := "") :
    Option (Array KeywordAbility × Array GrantedAbility × Option String) := Id.run do
  let mut kws : Array KeywordAbility := #[]
  let mut abs : Array GrantedAbility := #[]
  let mut name? : Option String := existingName?
  let mut cur := tail.trimAscii.copy
  -- Extract `"named <Name>"` if present outside quotes (before or after `"with "`)
  if let some (beforeN, afterN) := splitFirstUnquotedCI? cur "named " then
    -- Check if `" with "` follows the name
    let (nm, afterWith) :=
      match splitFirstUnquotedCI? afterN " with " with
      | some (n, w) => (n.trimAscii.copy, "with " ++ w.trimAscii.copy)
      | none => (afterN.trimAscii.copy, "")
    if !nm.isEmpty then name? := some (cleanClause nm)
    cur := (beforeN.trimAscii.copy ++ " " ++ afterWith).trimAscii.copy
  -- Peel one or more `"with ..."` segments
  while !cur.isEmpty do
    let some rest := dropPrefixCI? cur "with " | return none
    let (seg, nextCur) :=
      match splitFirstUnquotedCI? rest " with " with
      | some (a, b) => (a.trimAscii.copy, "with " ++ b.trimAscii.copy)
      | none => (rest.trimAscii.copy, "")
    let items := splitTopLevelList seg
    if items.isEmpty then return none
    let tokNm := name?.getD ""
    for it in items do
      let itTrim := it.trimAscii.copy
      let itLow := lower itTrim
      if itTrim.startsWith "\"" || (itTrim.startsWith "'" && itTrim.endsWith "'") then
        let some ga := parseGrantedAbility? qp itTrim tokNm creatorCardName | return none
        abs := abs.push ga
      else if itLow.startsWith "equip " then
        let some ga := parseGrantedAbility? qp itTrim tokNm creatorCardName | return none
        abs := abs.push ga
      else if itLow.startsWith "toxic " then
        -- `TokenSpec.mite` stores `toxic` as `GrantedAbility.keyword (.toxic n)`
        let some kw := parseKeywordAbility itTrim | return none
        abs := abs.push (.keyword kw)
      else if let some kw := parseKeywordAbility itTrim then
        kws := kws.push kw
      else
        let some ga := parseGrantedAbility? qp itTrim tokNm creatorCardName | return none
        abs := abs.push ga
    cur := nextCur
  return some (kws, abs, name?)

@[noinline] private def peelTokenEnterMods (ctx0 : DiscourseCtx) (s : String)
    (parseRefObj : DiscourseCtx → String → Option (ObjectExpr × DiscourseCtx)) :
    String × EnterMods × DiscourseCtx := Id.run do
  let mut mods : EnterMods := {}
  let mut body := s
  let mut ctx := ctx0

  -- Peel trailing `"and name it"` / `"and name them"` (`A Girl and Her Dogs`)
  if let some beforeName := (dropSuffixCI? body " and name it").orElse
      (fun _ => dropSuffixCI? body " and name them") then
    mods := { mods with chooseName := true }
    body := beforeName

  -- Peel trailing `"attached to <player/obj>"` outside quotes (e.g. Selenia's Curse)
  if let some (beforeAtt, attTarget) := splitLastUnquotedCI? body " attached to " then
    let attLow := lower attTarget
    if attLow == "target opponent" || attLow == "target player" then
      let pf : PlayerFilter := if attLow == "target opponent" then .opponent else .any
      let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .player pf }
      mods := { mods with attachToPlayer? := some (.target slotIdx) }
      ctx := { ctx1 with lastPlayer? := some (.target slotIdx) }
      body := beforeAtt
    else if let some p := parsePlayerExpr? attTarget then
      mods := { mods with attachToPlayer? := some p }
      body := beforeAtt
    else if let some (hostObj, ctx1) := parseRefObj ctx attTarget then
      mods := { mods with attachTo? := some hostObj }
      ctx := ctx1
      body := beforeAtt

  -- Peel trailing `"with <kws> until end of turn"` (e.g. `with haste until end of turn`, `with haste and lifelink until end of turn`)
  if let some beforeEot := dropSuffixCI? body " until end of turn" then
    if let some (headB, kwPart) := splitLastUnquotedCI? beforeEot " with " then
      if let some kws := parseKeywordList? kwPart then
        mods := { mods with grantKeywordsUntilEot := mods.grantKeywordsUntilEot ++ kws }
        body := headB

  -- Peel trailing `"with <count> <counter> counter(s) on it/them"` (e.g. Incubator tokens)
  if let some (beforeW, afterW) := splitLastUnquotedCI? body " with " then
    let ctrClean? :=
      (dropSuffixCI? afterW " on it").orElse fun _ => dropSuffixCI? afterW " on them"
    if let some ctrClean := ctrClean? then
      let ctrParsed? : Option (CounterKind × ValueExpr) :=
        (parseCounterSpec? ctrClean).orElse fun _ => Id.run do
          let cNoWord := ((dropSuffixCI? ctrClean " counters").orElse fun _ => dropSuffixCI? ctrClean " counter") |>.getD ""
          if cNoWord.isEmpty then return none
          let cws := splitWordsRaw cNoWord
          if hcws : cws.size < 2 then return none
          else
            let kWord := cws[cws.size - 1]
            let cntPart := String.intercalate " " (cws.extract 0 (cws.size - 1)).toList
            let k? := (CounterKind.ofPrefix [lower kWord]).map Prod.fst
            let v? := (ctx.resolveStepMetric? cntPart).orElse fun _ =>
              (parseCountVal? cntPart).orElse fun _ => parseValueExpr cntPart
            match k?, v? with
            | some k, some v => return some (k, v)
            | _, _ => return none
      if let some (k, v) := ctrParsed? then
        mods := { mods with counters := mods.counters.push (k, v) }
        body := beforeW

  -- Peel trailing `"(linked to <obj>)"` (`Hofri Ghostforge`, `Faerie Artisans`)
  if let some (beforeLink, linkTail) := splitLastUnquotedCI? body " (linked to " then
    if let some linkStr := dropSuffixCI? linkTail ")" then
      if isSelfObjectPhrase linkStr then
        mods := { mods with linkCreatedToSource := true }
        body := beforeLink
      else if let some (linkObj, ctx1) := parseRefObj ctx linkStr then
        mods := { mods with linkObjects? := some linkObj }
        ctx := ctx1
        body := beforeLink

  -- Peel trailing `"that attack(s) <who> this turn if able"` (`Furygale Flocking`, `Encore`, `City of the Daleks`)
  if let some (beforeMa, maTail) := (splitLastUnquotedCI? body " that attack ").orElse
      (fun _ => splitLastUnquotedCI? body " that attacks ") then
    if let some whoStr := dropSuffixCI? maTail " this turn if able" then
      let who? : Option PlayerExpr :=
        if lower whoStr == "that opponent" || lower whoStr == "that player" then
          ctx.lastPlayer?.orElse fun _ => ctx.triggerPlayerRole?.orElse fun _ => some (.triggerPlayer .actor)
        else parsePlayerExpr? whoStr
      if let some who := who? then
        mods := { mods with mustAttackPlayer? := some who }
        body := beforeMa

  -- Peel trailing `"that's tapped and attacking <player>"` / `"that's attacking that opponent"` / `"attacking <player> or a planeswalker they control"` (`Combat Calligrapher`, `Endless Foot Assault`, `Shredder, Shadow Master`)
  let atkSplit? : Option (String × String × Bool) :=
    ((splitLastUnquotedCI? body " that's tapped and attacking ").map fun (a, b) => (a, b, true)).orElse fun _ =>
    ((splitLastUnquotedCI? body " that are tapped and attacking ").map fun (a, b) => (a, b, true)).orElse fun _ =>
    ((splitLastUnquotedCI? body " tapped and attacking ").map fun (a, b) => (a, b, true)).orElse fun _ =>
    ((splitLastUnquotedCI? body " that's attacking ").map fun (a, b) => (a, b, false)).orElse fun _ =>
    ((splitLastUnquotedCI? body " that are attacking ").map fun (a, b) => (a, b, false)).orElse fun _ =>
    (splitLastUnquotedCI? body " attacking ").map fun (a, b) => (a, b, false)
  if let some (beforeAp, apTail, alsoTapped) := atkSplit? then
    let (apTarget, excKeep) :=
      match splitFirstUnquotedCI? apTail ", except " with
      | some (a, ex) => (a, ", except " ++ ex)
      | none => (apTail, "")
    let (apCore, hasPw) :=
      match dropSuffixCI? apTarget " or a planeswalker they control" with
      | some c => (c, true)
      | none => (apTarget, false)
    let apLow := lower apCore
    let who? : Option PlayerExpr :=
      if apLow == "that opponent" || apLow == "that player" then
        ctx.lastPlayer?.orElse fun _ => some (.triggerPlayer .defendingPlayer)
      else if apLow == "defending player" then
        some (.triggerPlayer .defendingPlayer)
      else parsePlayerExpr? apCore
    if let some who := who? then
      mods := { mods with tapped := mods.tapped || alsoTapped, attacking := true, attackingPlayer? := some who, attackingPlayerOnly := !hasPw }
      body := beforeAp ++ excKeep

  -- Peel trailing `"that's blocking <obj>"` / `"that are blocking <obj>"` (`Brimaz, King of Oreskos`)
  let blkSplit? : Option (String × String) :=
    (splitLastUnquotedCI? body " that's blocking ").orElse fun _ =>
    (splitLastUnquotedCI? body " that are blocking ").orElse fun _ =>
    splitLastUnquotedCI? body " blocking "
  if let some (beforeBlk, blkTail) := blkSplit? then
    let blkObj? : Option (ObjectExpr × DiscourseCtx) :=
      let bl := lower (cleanClause blkTail)
      if bl == "that creature" || bl == "that permanent" || bl == "it" || bl == "that object" then
        some (ctx.lastSubject?.getD .triggerSubject, ctx)
      else parseRefObj ctx blkTail
    if let some (blkObj, ctx1) := blkObj? then
      mods := { mods with blocking? := some blkObj }
      ctx := ctx1
      body := beforeBlk

  -- Peel trailing `"and that's tapped and attacking"` / `"that's tapped and attacking"` / `"that are tapped and attacking"` / `"tapped and attacking"` / `"attacking"`
  if let some b := (dropSuffixCI? body " and that's tapped and attacking").orElse
      (fun _ => (dropSuffixCI? body " and that are tapped and attacking").orElse
        (fun _ => (dropSuffixCI? body " that's tapped and attacking").orElse
          (fun _ => (dropSuffixCI? body " that are tapped and attacking").orElse
            (fun _ => dropSuffixCI? body " tapped and attacking")))) then
    mods := { mods with tapped := true, attacking := true }
    body := b
  else if let some b := (dropSuffixCI? body " that's tapped").orElse
      (fun _ => (dropSuffixCI? body " that are tapped").orElse
        (fun _ => dropSuffixCI? body " tapped")) then
    mods := { mods with tapped := true }
    body := b
  else if let some b := (dropSuffixCI? body " that's attacking").orElse
      (fun _ => (dropSuffixCI? body " that are attacking").orElse
        (fun _ => dropSuffixCI? body " attacking")) then
    mods := { mods with attacking := true }
    body := b

  -- Peel leading `"tapped and attacking "` / `"tapped "`
  if let some b := dropPrefixCI? body "tapped and attacking " then
    mods := { mods with tapped := true, attacking := true }
    body := b
  else if let some b := dropPrefixCI? body "tapped " then
    mods := { mods with tapped := true }
    body := b

  return (body, mods, ctx)

@[noinline] private def parseCustomTokenSpec? (qp : QuotedAbilityParsers)
    (headPart0 tailPart : String) (leadingName? : Option String)
    (creatorCardName : String := "") : Option TokenSpec := Id.run do
  -- Parse custom token head: `[supertypes] [P/T or <ValueExpr>/<ValueExpr>] [colors / colorless] [subtypes] [types]`
  let mut power? : Option ValueExpr := none
  let mut toughness? : Option ValueExpr := none
  let mut headPart := headPart0
  let mut sups : Array Supertype := #[]
  if let some restLeg := dropPrefixCI? headPart "legendary " then
    sups := sups.push .legendary
    headPart := restLeg
  -- Handle multi-word dynamic P/T like `"that object's mana value/that object's mana value blue Shark creature"`
  if headPart.contains '/' then
    match headPart.splitOn "/" with
    | [lhsPT, rhsAll] =>
      let lhsWords := splitWordsRaw lhsPT
      if lhsWords.size > 1 then
        let lhsLow := lower lhsPT
        let lhsVal? : Option ValueExpr :=
          if lhsLow == "that object's mana value" || lhsLow == "that spell's mana value" then
            some (.objectStat .manaValue .triggerSubject)
          else if lhsLow == "cards exiled with this permanent's mana value" ||
              lhsLow == "a card exiled with this permanent's mana value" then
            some (.objectStat .manaValue (.linkedExile .this))
          else if lhsLow == "that amount" then
            some .eventAmount
          else parseValueExpr lhsPT
        if let some pv := lhsVal? then
          -- Match same expression prefix on RHS (or parse leading value expr words)
          if let some restAfterT := dropPrefixCI? rhsAll (lhsPT ++ " ") then
            power? := some pv
            toughness? := some pv
            headPart := restAfterT
    | _ => pure ()

  let ws := splitWordsRaw headPart
  if ws.isEmpty then return none
  let mut colors := ColorSet.empty
  let mut subtypes : Array CardSubtype := #[]
  let mut types : Array CardType := #[]
  for w in ws do
    let wl := lower w
    if wl == "and" || wl == "colorless" then
      pure ()
    else if w.contains '/' then
      match w.splitOn "/" with
      | [p0, p1] =>
        let some pv := parseCountVal? p0 | return none
        let some tv := parseCountVal? p1 | return none
        power? := some pv
        toughness? := some tv
      | _ => return none
    else if let some sup := Supertype.ofOracle? w then
      sups := sups.push sup
    else if let some col := parseColorWord? w then
      colors := colors.insert col
    else if let some ty := CardType.ofOracle? w then
      types := types.push ty
    else if let some sub := CardSubtype.ofOracle? w then
      subtypes := subtypes.push sub
    else
      return none
  if types.isEmpty then return none

  let (tailClean, isAllColors) :=
    match (dropPrefixCI? tailPart "that's all colors").orElse (fun _ => dropPrefixCI? tailPart "that are all colors") with
    | some rest => (rest.trimAscii.copy, true)
    | none =>
      match (splitFirstUnquotedCI? tailPart " that's all colors").orElse
          (fun _ => splitFirstUnquotedCI? tailPart " that are all colors") with
      | some (pre, post) => ((pre.trimAscii.copy ++ " " ++ post.trimAscii.copy).trimAscii.copy, true)
      | none => (tailPart, false)
  if isAllColors then colors := ColorSet.ofList Color.all
  let (tailClean, isAllBasicLandTypes) :=
    match (dropPrefixCI? tailClean "that is every basic land type").orElse
        (fun _ => (dropPrefixCI? tailClean "that's every basic land type").orElse
          (fun _ => dropPrefixCI? tailClean "that are every basic land type")) with
    | some rest => (rest.trimAscii.copy, true)
    | none =>
      match (splitFirstUnquotedCI? tailClean " that is every basic land type").orElse
          (fun _ => (splitFirstUnquotedCI? tailClean " that's every basic land type").orElse
            (fun _ => splitFirstUnquotedCI? tailClean " that are every basic land type")) with
      | some (pre, post) => ((pre.trimAscii.copy ++ " " ++ post.trimAscii.copy).trimAscii.copy, true)
      | none => (tailClean, false)
  if isAllBasicLandTypes then
    for st in #[CardSubtype.plains, .island, .swamp, .mountain, .forest] do
      if !subtypes.contains st then subtypes := subtypes.push st
  -- Parse trailing `"named ..."` / `"with ..."` (plus `"with power equal to <P> and toughness equal to <T>"`, `Soul Separator`,
  -- and `"with base power and toughness each equal to <V>"`, `The Skullspore Nexus`)
  let mut tailClean := tailClean
  if let some eqRest := (dropPrefixCI? tailClean "with base power and toughness each equal to ").orElse
      (fun _ => dropPrefixCI? tailClean "with power and toughness each equal to ") then
    let eqLow := lower (cleanClause eqRest)
    let val? : Option ValueExpr :=
      if eqLow == "the total power of those creatures" || eqLow == "the total power of those objects" then
        some (.aggregate .sum (.stat .power) .triggerSubject)
      else parseValueExpr eqRest
    if let some v := val? then
      power? := some v
      toughness? := some v
      tailClean := ""
  if let some powRest := dropPrefixCI? tailClean "with power equal to " then
    if let some (pStr, tStr0) := splitFirstUnquotedCI? powRest " and toughness equal to " then
      let (tStr, afterTail) :=
        match splitFirstUnquotedCI? tStr0 " with " with
        | some (tPre, kwRest) => (tPre, "with " ++ kwRest)
        | none => (tStr0, "")
      let pNorm := (pStr.replace "that card's power" "that permanent's power").trimAscii.copy
      let tNorm := (tStr.replace "that card's toughness" "that permanent's toughness").trimAscii.copy
      let parseTokStat (s : String) (k : StatKind) : Option ValueExpr :=
        let sl := lower (cleanClause s)
        if sl == "that card's power" || sl == "that permanent's power" || sl == "that creature's power" then
          some (.objectStat .power (.target 0))
        else if sl == "that card's toughness" || sl == "that permanent's toughness" || sl == "that creature's toughness" then
          some (.objectStat .toughness (.target 0))
        else
          let _ := k
          parseValueExpr s
      match parseTokStat pNorm .power, parseTokStat tNorm .toughness with
      | some pv, some tv =>
        power? := some pv
        toughness? := some tv
        tailClean := afterTail
      | _, _ => pure ()
  let some (kws, abs, finalName?) := parseTokenTailWithNamed qp tailClean leadingName? creatorCardName
    | return none
  return some (.custom {
    name? := finalName?
    supertypes := sups
    types
    subtypes
    colors
    power?
    toughness?
    keywords := kws
    abilities := abs
  })

/-- Canonical inline-printer rank for CR 111.10 predefined-token modifications,
matching the monotonic stage order in `PrintOracle.collectPredefinedInline`. -/
private def predefinedModRank : CopyModification → Option Nat
  | .addSupertypes _ => some 0
  | .setBasePT _ _ => some 1
  | .setColors _ => some 2
  | .setName _ => some 3
  | .addKeywords _ => some 4
  | .addAbilities _ => some 5
  | .addColors _ => some 6
  | .addTypes _ | .setTypes _ => some 7
  | .addSubtypes _ | .setSubtypes _ | .replaceCreatureSubtypes _ => some 8
  | _ => none

/-- Sort independent CR 111.10 predefined-token modifications into canonical
inline-printer order when every pair commutes semantically (no duplicate ranks,
no `.setColors`+`.addColors` mix, no `.setBasePT` with non-creature `.setTypes`,
no `.setBasePT` after `.addAbilities`, and no subtype modification before
`.setTypes`). -/
private def canonicalizePredefinedMods (mods : Array CopyModification) : Array CopyModification := Id.run do
  if mods.size ≤ 1 then return mods
  let mut seenRanks : Array Nat := #[]
  let mut hasSetColors := false
  let mut hasAddColors := false
  let mut hasSetBasePT := false
  let mut hasNonCreatureSetTypes := false
  let mut seenAddAbilities := false
  let mut ptAfterAddAbilities := false
  let mut seenSubMod := false
  let mut setTypesAfterSub := false
  for m in mods do
    let some r := predefinedModRank m | return mods
    if seenRanks.contains r then return mods
    seenRanks := seenRanks.push r
    match m with
    | .setColors _ => hasSetColors := true
    | .addColors _ => hasAddColors := true
    | .setBasePT _ _ =>
      hasSetBasePT := true
      if seenAddAbilities then ptAfterAddAbilities := true
    | .addAbilities _ => seenAddAbilities := true
    | .setTypes tys =>
      if !tys.contains .creature then hasNonCreatureSetTypes := true
      if seenSubMod then setTypesAfterSub := true
    | .addSubtypes _ | .setSubtypes _ | .replaceCreatureSubtypes _ => seenSubMod := true
    | _ => pure ()
  if (hasSetColors && hasAddColors) || (hasSetBasePT && hasNonCreatureSetTypes) ||
      ptAfterAddAbilities || setTypesAfterSub then
    return mods
  return mods.qsort fun a b =>
    (predefinedModRank a).getD 99 < (predefinedModRank b).getD 99

/-- Parse a CR 111.10 predefined token whose creating effect modifies or adds to
its predefined characteristics (e.g. `"a Walker token with menace"`,
`"a legendary Treasure token"`, `"a colorless Walker token"`,
`"Goldberry, a legendary Treasure token"`,
`"a Treasure token, except it's a 1/1 red creature in addition to its other types"`). -/
@[noinline] private def parseModifiedPredefinedToken? (qp : QuotedAbilityParsers)
    (headPart0 tailPart : String) (leadingName? : Option String) (cardName : String) :
    Option TokenSpec := Id.run do
  let preAndPrefix? : Option (PredefinedToken × Array String) :=
    match parsePredefinedTokenWord? headPart0 with
    | some p => some (p, #[])
    | none =>
      let ws := splitWordsRaw headPart0
      if h3 : ws.size >= 3 then
        let last3 := s!"{ws[ws.size - 3]} {ws[ws.size - 2]} {ws[ws.size - 1]}"
        match parsePredefinedTokenWord? last3 with
        | some p => some (p, ws.extract 0 (ws.size - 3))
        | none =>
          let last2 := s!"{ws[ws.size - 2]} {ws[ws.size - 1]}"
          match parsePredefinedTokenWord? last2 with
          | some p => some (p, ws.extract 0 (ws.size - 2))
          | none =>
            (parsePredefinedTokenWord? ws[ws.size - 1]).map (·, ws.extract 0 (ws.size - 1))
      else if h2 : ws.size >= 2 then
        let last2 := s!"{ws[ws.size - 2]} {ws[ws.size - 1]}"
        match parsePredefinedTokenWord? last2 with
        | some p => some (p, ws.extract 0 (ws.size - 2))
        | none =>
          (parsePredefinedTokenWord? ws[ws.size - 1]).map (·, ws.extract 0 (ws.size - 1))
      else none
  let some (pre, prefixWords) := preAndPrefix? | return none

  let mut sups : Array Supertype := #[]
  let mut cols := ColorSet.empty
  let mut sawColorless := false
  let mut pt? : Option (Int × Int) := none
  for w in prefixWords do
    let wl := lower w
    if wl == "and" then
      pure ()
    else if wl == "colorless" then
      sawColorless := true
    else if let some pt := parsePTFixedSlash? w then
      pt? := some pt
    else if let some sup := Supertype.ofOracle? w then
      sups := sups.push sup
    else if let some col := parseColorWord? w then
      cols := cols.insert col
    else
      return none

  let mut cmods : Array CopyModification := #[]
  if !sups.isEmpty then
    cmods := cmods.push (.addSupertypes sups)
  if let some (p, t) := pt? then
    cmods := cmods.push (.setBasePT p t)
  if !cols.isColorless then
    cmods := cmods.push (.setColors cols)
  else if sawColorless then
    cmods := cmods.push (.setColors ColorSet.empty)

  let tailTrim := tailPart.trimAscii.copy
  if tailTrim.isEmpty then
    if let some nm := leadingName? then
      cmods := cmods.push (.setName nm)
  else
    let excRest? :=
      (dropPrefixCI? tailTrim ", except ").orElse fun _ =>
      dropPrefixCI? tailTrim "except "
    if let some ex := excRest? then
      if let some nm := leadingName? then
        cmods := cmods.push (.setName nm)
      let some parsed := parseCopyModifications? qp ex (leadingName?.getD cardName) | return none
      cmods := cmods ++ parsed
    else
      let thatRest? :=
        (dropPrefixCI? tailTrim "that's ").orElse fun _ =>
        (dropPrefixCI? tailTrim "that is ").orElse fun _ =>
        dropPrefixCI? tailTrim "that are "
      if let some tr := thatRest? then
        if let some nm := leadingName? then
          cmods := cmods.push (.setName nm)
        let some parsed := parseCopyModifications? qp ("it's " ++ tr) (leadingName?.getD cardName) | return none
        cmods := cmods ++ parsed
      else
        let some (kws, abs, tailName?) := parseTokenTailWithNamed qp tailTrim leadingName? | return none
        if let some nm := tailName? then
          cmods := cmods.push (.setName nm)
        let mut allKws := kws
        let mut nonKwAbs : Array GrantedAbility := #[]
        for ga in abs do
          match ga with
          | .keyword kw => allKws := allKws.push kw
          | other => nonKwAbs := nonKwAbs.push other
        if !allKws.isEmpty then
          let sortedKws := allKws.qsort (fun a b => a.displayOrder < b.displayOrder)
          cmods := cmods.push (.addKeywords sortedKws)
        if !nonKwAbs.isEmpty then
          cmods := cmods.push (.addAbilities nonKwAbs)

  return some (.predefined pre (canonicalizePredefinedMods cmods))

/-- Parse a complete token description phrase (after the leading count word, or
starting with a legendary token name like `"Redwing, a legendary ..."`), returning
`(TokenSpec × EnterMods × DiscourseCtx)`.
Handles:
- Predefined tokens (`"Treasure token"`, `"tapped Food tokens"`, `"Clue token"`)
- Card-name-shorthand tokens (`"Lotus token"`, `"Gingerbrute token"`)
- Copy tokens (`"token that's a copy of <ref>[, except ...]"`)
- Named-first custom tokens (`"<Name>, a [legendary] P/T ... token [with ...]"`)
- Standard custom tokens (`"[tapped] [and attacking] [legendary] [P/T] [<colors>] [<subtypes>] [<types>] token(s) [named ...] [with ...]"`)
- Inline `EnterMods` (`tapped`, `attacking`, `goaded`, `with a <counter> counter on it`). -/
def parseTokenDesc? (qp : QuotedAbilityParsers) (ctx : DiscourseCtx)
    (raw : String) (parseRefObj : DiscourseCtx → String → Option (ObjectExpr × DiscourseCtx)) :
    Option (TokenSpec × EnterMods × DiscourseCtx) := Id.run do
  let s := cleanClause raw
  if s.isEmpty then return none
  let (body0, mods, ctx) := peelTokenEnterMods ctx s parseRefObj
  let mut body := body0

  -- Check copy token: `"token(s) that's/that are a copy/copies of <ref>[, except ...]"`
  let copySl := LowerSlice.of body
  let copyRest? :=
    (copySl.dropPrefixLow? "token that's a copy of ").orElse fun _ =>
    (copySl.dropPrefixLow? "tokens that's a copy of ").orElse fun _ =>
    (copySl.dropPrefixLow? "tokens that are copies of ").orElse fun _ =>
    copySl.dropPrefixLow? "token that is a copy of "
  if let some rest := copyRest? then
    let (refStr, excStr?) :=
      match (splitFirstUnquotedCI? rest ", except ").orElse (fun _ => splitFirstUnquotedCI? rest " except ") with
      | some (a, b) => (a, some b)
      | none => (rest, none)
    let (chooseOneSrc, refStrCore) :=
      match dropPrefixCI? refStr "one of " with
      | some r => (true, r)
      | none => (false, refStr)
    let some (refObj, ctx') := parseRefObj ctx refStrCore | return none
    let refLow := lower refStrCore
    let isIndefPool := !refLow.contains "target " && (refLow.startsWith "a " || refLow.startsWith "an ") &&
      (match refObj with | .inZones _ _ => true | _ => false)
    let chooseOneSrc := chooseOneSrc || isIndefPool
    let some copyMods :=
      (match excStr? with
      | none => some #[]
      | some ex => parseCopyModifications? qp ex ctx.cardName)
      | return none
    let mods' := if chooseOneSrc then { mods with chooseOneCopySource := true } else mods
    return some (.copyOf refObj copyMods, mods', ctx')
  -- Bare `"token that's a copy"` (when target/loop referent is already in `ctx`)
  if copySl.low == "token that's a copy" || copySl.low == "tokens that are copies" then
    let refObj := ctx.lastSubject?.getD (if ctx.isTrigger then .triggerSubject else .this)
    return some (.copyOf refObj #[], mods, ctx)

  -- Check named-first format: `"<Name>, a(n) [legendary] ... token [with ...]"`
  let mut leadingName? : Option String := none
  if let some (nm, rest) := copySl.splitFirstLow? ", a " then
    if !nm.contains '"' && (lower rest).contains " token" then
      leadingName? := some nm.trimAscii.copy
      body := rest
  else if let some (nm, rest) := copySl.splitFirstLow? ", an " then
    if !nm.contains '"' && (lower rest).contains " token" then
      leadingName? := some nm.trimAscii.copy
      body := rest

  -- Split around `" token"` / `" tokens"` outside quotes
  let bSl := LowerSlice.of body
  let some (headPart0, tailPart) :=
    (match bSl.splitFirstLow? " tokens" with
    | some (h, t) => some (h.trimAscii.copy, t.trimAscii.copy)
    | none =>
      match bSl.splitFirstLow? " token" with
      | some (h, t) => some (h.trimAscii.copy, t.trimAscii.copy)
      | none => none)
    | return none

  -- Predefined token (`Treasure`, `Food`, `Clue`, `Walker`, `Incubator`, etc.) when no trailing `"with"` / `"named"`
  if leadingName?.isNone && tailPart.isEmpty then
    if let some pre := parsePredefinedTokenWord? headPart0 then
      return some (.predefined pre #[], mods, ctx)
    if let some sh := parseCardShorthandToken? headPart0 then
      return some (sh, mods, ctx)
    if lower headPart0 == "blue jace planeswalker" then
      return some (.jace, mods, ctx)

  -- CR 111.10: Predefined token with modified or added characteristics
  if let some preMod := parseModifiedPredefinedToken? qp headPart0 tailPart leadingName? ctx.cardName then
    return some (preMod, mods, ctx)

  let some spec := parseCustomTokenSpec? qp headPart0 tailPart leadingName? ctx.cardName | return none
  return some (spec, mods, ctx)

/-! ### `EmblemSpec` Parser (CR 114) -/

/-- Parse `"an emblem with \"<ab1>\" [and \"<ab2>\"]"` into `EmblemSpec`, recursively
parsing each quoted ability via `qp`. -/
def parseEmblemSpec? (qp : QuotedAbilityParsers) (raw : String) : Option EmblemSpec := Id.run do
  let sl := LowerSlice.ofClean raw
  let body :=
    (sl.dropPrefixLow? "an emblem with ").orElse (fun _ => sl.dropPrefixLow? "emblem with ")
  let some rest := body | return none
  let spans := extractQuotedSpans rest
  if spans.isEmpty then return none
  let mut statics : Array StaticAbility := #[]
  let mut triggers : Array TriggeredAbility := #[]
  let mut activated : Array ActivatedAbility := #[]
  for sp in spans do
    -- Convert nested single-quoted granted sub-abilities `'{...}'` inside emblem quotes into `"{...}"` (`Arlinn, Embraced by the Moon`)
    let spSingleNorm : String :=
      let cs := sp.toList.toArray
      Id.run do
        let mut out : Array Char := #[]
        let mut inSingle := false
        for i in [0 : cs.size] do
          if hi : i < cs.size then
            let c := cs[i]
            if !inSingle && c == '\'' then
              let prevSpace := i == 0 || cs[i - 1]? == some ' '
              let nextStartsAb :=
                match cs[i + 1]? with
                | some '{' => true
                | some nc => nc.isUpper
                | none => false
              if prevSpace && nextStartsAb then
                inSingle := true
                out := out.push '"'
              else out := out.push c
            else if inSingle && c == '\'' then
              let nextEnd :=
                match cs[i + 1]? with
                | none | some ' ' | some '.' | some ',' | some ';' => true
                | _ => false
              if nextEnd then
                inSingle := false
                out := out.push '"'
              else out := out.push c
            else out := out.push c
        return String.ofList out.toList
    let spNorm := spSingleNorm.replace "this emblem" "this permanent" |>.replace "This emblem" "This permanent"
    let parseSingleEmblemAbility (abStr : String) :
        Option (Array StaticAbility × Array TriggeredAbility × Array ActivatedAbility) :=
      if hasTopLevelColon abStr then
        (qp.parseActivated abStr "this emblem").map fun ab => (#[], #[], #[ab])
      else
        let low := lower abStr
        if low.startsWith "when " || low.startsWith "whenever " || low.startsWith "at " then
          (qp.parseTriggered abStr "this emblem").map fun ab => (#[], #[ab], #[])
        else
          (qp.parseStatic abStr "this emblem").map fun sa => (#[sa], #[], #[])
    match parseSingleEmblemAbility spNorm with
    | some (stA, trA, acA) =>
      statics := statics ++ stA
      triggers := triggers ++ trA
      activated := activated ++ acA
    | none =>
      -- Multi-ability single quoted emblem span (e.g. `"At the beginning of your upkeep, .... Pay 2 life: Add ..."`).
      let subSents := splitTopLevelSentences spNorm
      if subSents.size < 2 then return none
      for sub in subSents do
        let some (stA, trA, acA) := parseSingleEmblemAbility sub | return none
        statics := statics ++ stA
        triggers := triggers ++ trA
        activated := activated ++ acA
  return some {
    staticAbilities := statics
    triggeredAbilities := triggers
    activatedAbilities := activated
  }

end Mtg.Engine.Parser
