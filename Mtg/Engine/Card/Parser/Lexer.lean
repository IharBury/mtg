import Mtg.Engine.Card.OracleNorm
import Mtg.Engine.Card.Parser.TextScan

/-!
# Stage-2 Compositional Oracle Normalizer & Quote-Aware Splitter (CR 207.2a, 207.2c, 207.4)

Linear preprocessing and quote-aware splitting helpers for printed
Oracle paragraphs:
- Strips balanced reminder text `(...)` (CR 207.2a) and leading `{CHAOS}` headers
  (CR 207.4) while preserving in-text `{CHAOS}` symbols.
- Recognizes mechanic-carrying em-dash labels (`Power-up —`, `Exhaust —`,
  `Boast —`, `Eminence —`, `Corrupted —`, `Threshold —`, `Teamwork —`,
  `Infinity —`, modal anchors) via `MechanicLabel` / `extractLeadingLabel` before
  discarding pure CR 207.2c ability words and CR 207.2d flavor words.
- Splits `"..."` quoted spans (`extractQuotedSpans`, `splitTopLevelColon`,
  `splitTopLevelSentences`) *before* splitting on `:` or `.`, so granted abilities
  (`have "{T}: Add ..."`, `Planeswalkers you control have "[-2]: ..."`, token
  abilities, and emblems) are recursively parsed by Stages 3–5.
- Aliases card self-references (`<FullCardName>`, `<LegendShortName>`) outside
  quoted sub-abilities via `replaceCardNameOutsideQuotes`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine.OracleNorm

/-- Mechanic-carrying em-dash prefix recognized by Stage 2 (distinct from
purely flavor CR 207.2c ability words). -/
inductive MechanicLabel where
  | powerUp
  | exhaust
  | boast
  | eminence
  | corrupted
  | threshold
  | teamwork
  | infinity
  | maxSpeed
  | toSolve
  | solved
  | anchor (name : String)
deriving DecidableEq, Inhabited, BEq

/-- Normalize gendered self-pronouns on named legendary creatures/planeswalkers
(`he`/`she`/`him` → `it`, `he's`/`she's` → `it's`, `his` → `its`, `her` → `its`
before possessed nouns or `it` otherwise) while preserving player phrases
(`"he or she"`, `"him or her"`, `"his or her"`). -/
def normalizeGenderedSelfPronouns (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let isW (c : Char) : Bool := c.isAlphanum || c == '\'' || c == '-'
  let nextWordAt (pos : Nat) : String := Id.run do
    let mut j := pos
    while j < cs.size && cs[j]! == ' ' do j := j + 1
    let st := j
    while j < cs.size && isW cs[j]! do j := j + 1
    return lowerAscii (String.ofList (cs.extract st j).toList)
  let possessiveAfterHer : Array String := #[
    "power", "toughness", "mana", "owner", "owner's", "controller", "controller's",
    "other", "name", "base", "color", "colors", "type", "types", "subtype", "subtypes",
    "abilities", "ability", "loyalty", "life", "hand", "library", "graveyard"
  ]
  let mut out : String := ""
  let mut i : Nat := 0
  while i < cs.size do
    if isW cs[i]! && (i == 0 || !isW cs[i - 1]!) then
      let start := i
      while i < cs.size && isW cs[i]! do i := i + 1
      let w := String.ofList (cs.extract start i).toList
      let lw := lowerAscii w
      let cap := w.front?.map Char.isUpper |>.getD false
      let preserveOrPhrase :=
        (lw == "he" || lw == "him" || lw == "his") &&
          nextWordAt i == "or"
      let rep? : Option String :=
        if preserveOrPhrase then none
        else if lw == "he's" || lw == "she's" then
          some (if cap then "It's" else "it's")
        else if lw == "his" then
          some (if cap then "Its" else "its")
        else if lw == "he" || lw == "she" || lw == "him" then
          some (if cap then "It" else "it")
        else if lw == "her" then
          let nw := nextWordAt i
          if possessiveAfterHer.contains nw then
            some (if cap then "Its" else "its")
          else
            some (if cap then "It" else "it")
        else none
      out := out ++ rep?.getD w
    else
      out := out.push cs[i]!
      i := i + 1
  return out

/-- Drop CR 207.2a parenthetical reminder text `(...)` (whose first non-space char is
uppercase, `{`, or empty) while preserving lowercase semantic annotations emitted by
`ToOracle` (e.g. `not (you do)`, `(chosen)`, `(move the rest)`, `(reveal first)`, `(s)`). -/
def dropReminderTextKeepSemantic (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array Char := #[]
  let mut i : Nat := 0
  while i < cs.size do
    if cs[i]! == '(' then
      -- Find matching ')' and inspect first non-space char inside
      let mut j := i + 1
      let mut depth : Nat := 1
      let mut firstNonSpace? : Option Char := none
      while j < cs.size && depth > 0 do
        let ch := cs[j]!
        if firstNonSpace?.isNone && ch != ' ' then
          firstNonSpace? := some ch
        if ch == '(' then depth := depth + 1
        else if ch == ')' then depth := depth - 1
        j := j + 1
      let isSemanticLower :=
        match firstNonSpace? with
        | some ch => ch.isLower
        | none => false
      if isSemanticLower then
        for k in [i : j] do
          out := out.push cs[k]!
      i := j
    else
      out := out.push cs[i]!
      i := i + 1
  (collapseWs (String.ofList out.toList)).trimAscii.copy

/-- Preprocess a raw Oracle line: normalize quotes and minus signs, drop CR 207.2a
reminder text `(...)`, strip CR 207.4 leading `{CHAOS}` symbols, and normalize
gendered self-pronouns. -/
def preprocessOracleLine (line : String) : String :=
  let s := normalizeTypography line
  let s := dropReminderTextKeepSemantic s
  let s := stripChaosSymbol s
  normalizeGenderedSelfPronouns s

/-- Classify a leading em-dash label into a mechanic-carrying `MechanicLabel`
when it carries rules meaning; returns `none` for purely flavor CR 207.2c/d
words (`Landfall`, `Alliance`, `Ferocious`, `Street Justice`, etc.). -/
def classifyMechanicLabel? (raw : String) : Option MechanicLabel :=
  match lowerAscii raw.trimAscii.copy with
  | "power-up" => some .powerUp
  | "exhaust" => some .exhaust
  | "boast" => some .boast
  | "eminence" => some .eminence
  | "corrupted" => some .corrupted
  | "threshold" => some .threshold
  | "teamwork" => some .teamwork
  | "∞" => some .infinity
  | "max speed" => some .maxSpeed
  | "to solve" => some .toSolve
  | "solved" => some .solved
  | "jeskai" => some (.anchor "Jeskai")
  | "mardu" => some (.anchor "Mardu")
  | _ => none

/-- True when `head` before `—` is a keyword em-dash introduction rather than an
ability/flavor word (`Ward—`, `Flashback—`, `Equip—`, `Cycling—`, `Kicker—`,
`Morph—`, `Sneak—`, `Impending N—`), or a Saga Roman chapter (`I, II —`). -/
private def isRulesEmDashPrefix (head : String) : Bool :=
  let h := head.trimAscii.copy
  let low := lowerAscii h
  let isRoman :=
    let bits := h.splitOn "," |>.map (·.trimAscii.copy) |>.filter (· != "")
    !bits.isEmpty && bits.all (fun b => b.all (fun c => c == 'I' || c == 'V' || c == 'X'))
  let isModalHeader :=
    low.startsWith "choose " || low.contains "choose one" || low.contains "choose two" ||
    low.contains "choose up to" || low.contains "choose both"
  let isKeywordDash :=
    low == "ward" || low == "flashback" || low == "equip" || low == "cycling" ||
    low == "kicker" || low == "multikicker" || low == "squad" || low == "replicate" ||
    low == "morph" || low == "sneak" || low == "beam me up" ||
    low == "evoke" || low == "escape" ||
    low.startsWith "equip " || low.endsWith "cycling" || low.startsWith "impending " ||
    low.startsWith "suspend "
  isRoman || isModalHeader || isKeywordDash

/-- Extract an optional leading `MechanicLabel` and strip any leading CR 207.2c
ability word or CR 207.2d flavor word (preserving keyword/modal/chapter em-dashes).
Strips inner CR 207.2c ability words inside quoted abilities as well. -/
def extractLeadingLabel (s : String) : Option MechanicLabel × String := Id.run do
  let s := (stripChaosSymbol (normalizeTypography s)).trimAscii.copy
  -- Check top-level leading `label — rest` before any quote or colon
  let cs := s.toList.toArray
  let mut dashIdx? : Option Nat := none
  let mut inQuote := false
  for i in [0 : cs.size] do
    let c := cs[i]!
    if c == '"' then
      inQuote := !inQuote
    else if !inQuote then
      if c == ':' || c == '.' || c == '•' then
        break
      if c == '—' then
        dashIdx? := some i
        break
  match dashIdx? with
  | none => return (none, stripAbilityWords s)
  | some idx =>
    let head := (String.ofList (cs.extract 0 idx).toList).trimAscii.copy
    let rest := (String.ofList (cs.extract (idx + 1) cs.size).toList).trimAscii.copy
    if head.isEmpty || rest.isEmpty || isRulesEmDashPrefix head then
      return (none, stripAbilityWords s)
    if let some lbl := classifyMechanicLabel? head then
      return (some lbl, stripAbilityWords rest)
    -- Pure CR 207.2c ability word or CR 207.2d flavor word (single-word or multi-word before em-dash)
    let stripped := stripAbilityWord s
    if stripped != s then
      return (none, stripAbilityWords stripped)
    let headLow := lowerAscii head
    let headWords := head.splitOn " " |>.filter (!·.isEmpty)
    let startsLikeRulesClause :=
      headLow.startsWith "when " || headLow.startsWith "whenever " || headLow.startsWith "at " ||
      headLow.startsWith "if " || headLow.startsWith "as " || headLow.startsWith "during " ||
      headLow.startsWith "for " || headLow.startsWith "choose " || headLow.startsWith "while " ||
      headLow.startsWith "until " || headLow.startsWith "each " || headLow.startsWith "you "
    if headWords.length <= 6 && !head.contains '{' && !startsLikeRulesClause &&
        (head.front?.map Char.isUpper |>.getD false) then
      return (none, stripAbilityWords rest)
    return (none, stripAbilityWords s)

/-- Split `s` on the first top-level `:` that sits outside `"..."` quotes.
Returns `none` when no unquoted colon exists (for example, static abilities
granting `"{T}: Add one mana of any color."`). -/
def splitTopLevelColon (s : String) : Option (String × String) := Id.run do
  let sz := s.utf8ByteSize
  let mut inQuote := false
  for i in [0 : sz] do
    if h : i < sz then
      have hs : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos := by
        simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact h
      let b := s.getUTF8Byte ⟨i⟩ hs
      if b == 34 then
        inQuote := !inQuote
      else if b == 58 && !inQuote then
        return some (extractTrimmed s 0 i, extractTrimmed s (i + 1) sz)
  return none

/-- True when `s` contains an unquoted `:` at top level. -/
def hasTopLevelColon (s : String) : Bool :=
  (splitTopLevelColon s).isSome

/-- Split `s` into top-level sentences on `.` boundaries that sit outside `"..."`
quotes, keeping quoted multi-sentence abilities intact inside their enclosing
sentence. Handles both `"Foo. Bar."` and `"Gains \"A. B.\" Bar."`. -/
def splitTopLevelSentences (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array String := #[]
  let mut cur : Array Char := #[]
  let mut inQuote := false
  let mut i : Nat := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '"' then
      -- Check if closing a quote that ended with `.` followed by whitespace + uppercase/end
      if inQuote then
        inQuote := false
        cur := cur.push c
        let prevDot := cur.size >= 2 && cur[cur.size - 2]! == '.'
        let nextSpace := i + 1 < cs.size && (cs[i + 1]! == ' ' || cs[i + 1]! == '\n')
        if prevDot && nextSpace then
          -- Peek past spaces: if next char starts a new sentence (not lowercase continuation like `"until end of turn"` or `"and"`)
          let mut j := i + 1
          while j < cs.size && (cs[j]! == ' ' || cs[j]! == '\n') do
            j := j + 1
          if j < cs.size && cs[j]!.isUpper then
            let piece := (String.ofList cur.toList).trimAscii.copy
            if !piece.isEmpty then out := out.push piece
            cur := #[]
            i := j
            continue
        i := i + 1
      else
        inQuote := true
        cur := cur.push c
        i := i + 1
    else if !inQuote && c == '.' then
      let nextIsSpaceOrEnd :=
        i + 1 >= cs.size || cs[i + 1]! == ' ' || cs[i + 1]! == '\n'
      -- Keep honorifics (`Ms.`, `Mr.`, `Dr.`) and acronyms followed by lowercase continuations (`M.O.D.O.K. connives`) intact.
      let curStr := String.ofList cur.toList
      let isHonorific :=
        curStr == "Ms" || curStr == "Mr" || curStr == "Dr" ||
        curStr == "Lt" || curStr == "Cmdr" || curStr == "U.S.S" || curStr == "H.M.S" ||
        curStr.endsWith " Ms" || curStr.endsWith " Mr" || curStr.endsWith " Dr" ||
        curStr.endsWith " Lt" || curStr.endsWith " Cmdr" ||
        curStr.endsWith " U.S.S" || curStr.endsWith " H.M.S"
      let isAcronymMidSentence :=
        if cur.size >= 2 && cur[cur.size - 1]!.isUpper && cur[cur.size - 2]! == '.' then
          let j := Id.run do
            let mut k := i + 1
            while k < cs.size && (cs[k]! == ' ' || cs[k]! == '\n') do k := k + 1
            return k
          j < cs.size && cs[j]!.isLower
        else false
      if nextIsSpaceOrEnd && !isHonorific && !isAcronymMidSentence then
        let piece := curStr.trimAscii.copy
        if !piece.isEmpty then out := out.push piece
        cur := #[]
        i := i + 1
        while i < cs.size && (cs[i]! == ' ' || cs[i]! == '\n') do
          i := i + 1
      else
        cur := cur.push c
        i := i + 1
    else
      cur := cur.push c
      i := i + 1
  let tail := (String.ofList cur.toList).trimAscii.copy
  if !tail.isEmpty then out := out.push tail
  return out

/-- Extract every top-level `"..."` span from `s` in left-to-right order. -/
def extractQuotedSpans (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array String := #[]
  let mut inQuote := false
  let mut cur : Array Char := #[]
  for i in [0 : cs.size] do
    let c := cs[i]!
    if c == '"' then
      if inQuote then
        out := out.push (String.ofList cur.toList).trimAscii.copy
        cur := #[]
        inQuote := false
      else
        inQuote := true
    else if inQuote then
      cur := cur.push c
  return out

/-- CR 201.5c shortened card-name aliases: always includes full `cardName`, and
only includes a shortened prefix before `", "` (e.g. `"Gandalf, Friend of the Shire"`
→ `"Gandalf"`), `" of "` (e.g. `"Bolg of the North"` → `"Bolg"`), `" the "`
(e.g. `"Smaug the Magnificent"` → `"Smaug"`), or `<Title> <Surname>` (e.g.
`"Captain James T. Kirk"` → `"Captain Kirk"`, `"Dr. Leonard \"Bones\" McCoy"` →
`"Dr. McCoy"`). Never splits plain multi-word titles like `"Treasure Vault"`,
`"Shark Typhoon"`, `"Hero in Training"`, or `"Robot Domination"`. -/
private def safeShortAlias? (cardName : String) : Option String :=
  let cn := cardName.trimAscii.copy
  if cn.isEmpty then none
  else
    let short? :=
      match cn.splitOn ", " with
      | a :: _ :: _ => some a.trimAscii.copy
      | _ =>
        match cn.splitOn " of " with
        | a :: _ :: _ => some a.trimAscii.copy
        | _ =>
          match cn.splitOn " the " with
          | a :: _ :: _ => some a.trimAscii.copy
          | _ =>
            match cn.splitOn " " with
            | [a, _] =>
              let al := lowerAscii a
              if a.length >= 3 && (a.front?.map Char.isUpper |>.getD false) &&
                  al != "enchanted" && al != "equipped" && al != "the" && al != "a" && al != "an" then
                some a.trimAscii.copy
              else none
            | title :: _ :: rest =>
              let titles : Array String := #[
                "Captain", "Commander", "Dr.", "Ensign", "Lieutenant",
                "Admiral", "General", "Mr.", "Ms."
              ]
              if titles.contains title then
                match rest.getLast? with
                | some last =>
                  let lastClean := last.trimAscii.copy
                  if !lastClean.isEmpty && (lastClean.front?.map Char.isUpper |>.getD false) then
                    some s!"{title} {lastClean}"
                  else none
                | none => none
              else none
            | _ => none
    match short? with
    | none => none
    | some s =>
      let sl := lowerAscii s
      if s.isEmpty || s == cn || sl == "the" || sl == "a" || sl == "an" || sl == "this" ||
          sl == "way" || sl == "eye" || sl == "call" || sl == "dawn" || sl == "path" ||
          sl == "staff" || sl == "part" || sl == "last" || sl == "mount" || sl == "clash" ||
          sl == "case" || sl == "enchanted" || sl == "equipped" then
        none
      else some s

/-- Replace `alias` as a whole word in `seg` with `replacement`, skipping occurrences
that sit in a non-self-reference syntactic context (preceded by `named`, `empower`,
`this`, `a`, `an`, `another`, `other`, `each`, or a color word; inside a multi-word
`named <Card Name>` phrase; or followed by `token(s)`, `planeswalker(s)`, `creature`,
`artifact`, `enchantment`). -/
private def replaceSafeShortAlias (seg alias replacement : String) : String := Id.run do
  if alias.isEmpty || !seg.contains alias then return seg
  let cs := seg.toList.toArray
  let al := alias.toList.toArray
  if al.isEmpty || cs.size < al.size then return seg
  let isWordChar (c : Char) : Bool := c.isAlphanum || c == '\'' || c == '-'
  let prevWordSpan (startIdx : Nat) : Nat × String := Id.run do
    if startIdx == 0 then return (0, "")
    let mut j := startIdx
    while j > 0 && cs[j - 1]! == ' ' do j := j - 1
    let endW := j
    while j > 0 && isWordChar cs[j - 1]! do j := j - 1
    return (j, String.ofList (cs.extract j endW).toList)
  let prevWord (startIdx : Nat) : String :=
    lowerAscii (prevWordSpan startIdx).2
  let inNamedPhrase (startIdx : Nat) : Bool := Id.run do
    let mut pos := startIdx
    for _ in [0 : 6] do
      let (wStart, wRaw) := prevWordSpan pos
      if wRaw.isEmpty then return false
      let wLow := lowerAscii wRaw
      if wLow == "named" then return true
      let isNameConnector :=
        wLow == "of" || wLow == "the" || wLow == "and" || wLow == "in" ||
        wLow == "on" || wLow == "to" || wLow == "a" || wLow == "an"
      let isCap := wRaw.front?.map Char.isUpper |>.getD false
      if !isCap && !isNameConnector then return false
      if wStart == 0 then return false
      pos := wStart
    return false
  let nextWord (afterIdx : Nat) : String := Id.run do
    let mut j := afterIdx
    while j < cs.size && cs[j]! == ' ' do j := j + 1
    let st := j
    while j < cs.size && isWordChar cs[j]! do j := j + 1
    return lowerAscii (String.ofList (cs.extract st j).toList)
  let badPrev : Array String := #[
    "named", "empower", "this", "the", "a", "an", "another", "other", "each", "your", "target",
    "white", "blue", "black", "red", "green", "colorless", "legendary"
  ]
  let badNext : Array String := #[
    "token", "tokens", "planeswalker", "planeswalkers", "creature", "creatures",
    "artifact", "artifacts", "enchantment", "enchantments", "card", "cards", "spell", "spells",
    "you"
  ]
  let mut out : String := ""
  let mut i : Nat := 0
  while i < cs.size do
    let mut matched := false
    if i + al.size <= cs.size then
      let leftOk := i == 0 || !isWordChar cs[i - 1]!
      let mut eq := leftOk
      if eq then
        for k in [0 : al.size] do
          if cs[i + k]! != al[k]! then
            eq := false
            break
      if eq then
        -- Check `'s` possessive or whole-word end
        let afterA := i + al.size
        let isPoss := afterA + 1 < cs.size && cs[afterA]! == '\'' && cs[afterA + 1]! == 's' &&
          (afterA + 2 >= cs.size || !isWordChar cs[afterA + 2]!)
        let rightOk := isPoss || afterA >= cs.size || !isWordChar cs[afterA]!
        if rightOk then
          let pw := prevWord i
          let nw := nextWord (if isPoss then afterA + 2 else afterA)
          if !badPrev.contains pw && !badNext.contains nw && !inNamedPhrase i then
            if isPoss then
              out := out ++ replacement ++ "'s"
              i := afterA + 2
            else
              out := out ++ replacement
              i := afterA
            matched := true
    if !matched then
      out := out.push cs[i]!
      i := i + 1
  return out

/-- Replace exact `cn` (and `cn's`) outside `"named <cn>"` / `"name is <cn>"` contexts. -/
private def replaceFullCardName (seg cn replacement : String) : String := Id.run do
  if cn.isEmpty || !seg.contains cn then return seg
  let cs := seg.toList.toArray
  let al := cn.toList.toArray
  if al.isEmpty || cs.size < al.size then return seg
  let isWordChar (c : Char) : Bool := c.isAlphanum || c == '\'' || c == '-'
  let mut out : String := ""
  let mut i : Nat := 0
  while i < cs.size do
    let mut matched := false
    if i + al.size <= cs.size then
      let leftOk := i == 0 || !isWordChar cs[i - 1]!
      let mut eq := leftOk
      if eq then
        for k in [0 : al.size] do
          if cs[i + k]! != al[k]! then
            eq := false
            break
      if eq then
        let afterA := i + al.size
        let isPoss := afterA + 1 < cs.size && cs[afterA]! == '\'' && cs[afterA + 1]! == 's' &&
          (afterA + 2 >= cs.size || !isWordChar cs[afterA + 2]!)
        let rightOk := isPoss || afterA >= cs.size || !isWordChar cs[afterA]!
        if rightOk then
          let preLow := lowerAscii (String.ofList (cs.extract (if i >= 12 then i - 12 else 0) i).toList)
          let isLiteralName :=
            preLow.endsWith "named " || preLow.endsWith "name is " ||
            preLow.endsWith "this " || preLow.endsWith "a " || preLow.endsWith "an " ||
            preLow.endsWith "another " || preLow.endsWith "target " || preLow.endsWith "each "
          if !isLiteralName then
            if isPoss then
              out := out ++ replacement ++ "'s"
              i := afterA + 2
            else
              out := out ++ replacement
              i := afterA
            matched := true
    if !matched then
      out := out.push cs[i]!
      i := i + 1
  return out

/-- Replace card-name aliases with `replacement` strictly outside `"..."` quoted spans
(so quoted token/emblem abilities preserve their own names such as `Galactus` or `The Void`). -/
private def titleSurnameAlias? (cardName : String) : Option String :=
  let cn := (cardName.trimAscii.copy.splitOn ", ").headD cardName |>.trimAscii.copy
  match cn.splitOn " " with
  | title :: _ :: rest =>
    let titles : Array String := #[
      "Captain", "Commander", "Cmdr.", "Dr.", "Ensign", "Lieutenant", "Lt.",
      "Chief", "Admiral", "General", "Ambassador", "Gul", "Chancellor", "Mr.", "Ms."
    ]
    if titles.contains title then
      match rest.getLast? with
      | some last =>
        let lastClean := last.trimAscii.copy
        if !lastClean.isEmpty && (lastClean.front?.map Char.isUpper |>.getD false) then
          some s!"{title} {lastClean}"
        else none
      | none => none
    else none
  | _ => none

def replaceCardNameOutsideQuotes (s cardName : String) (replacement : String := "this permanent") : String := Id.run do
  let cn := cardName.trimAscii.copy
  if cn.isEmpty then return s
  let short? := safeShortAlias? cn
  let titleSur? := titleSurnameAlias? cn
  let replaceSegment (seg : String) : String :=
    let s1 := replaceFullCardName seg cn replacement
    let s2 :=
      match short? with
      | some sh => replaceSafeShortAlias s1 sh replacement
      | none => s1
    match titleSur? with
    | some ts => if some ts == short? then s2 else replaceSafeShortAlias s2 ts replacement
    | none => s2
  if !s.contains '"' then
    return replaceSegment s
  let cs := s.toList.toArray
  let mut out := ""
  let mut cur : Array Char := #[]
  let mut inQuote := false
  for i in [0 : cs.size] do
    let c := cs[i]!
    if c == '"' then
      if inQuote then
        out := out ++ "\"" ++ String.ofList cur.toList ++ "\""
        cur := #[]
        inQuote := false
      else
        out := out ++ replaceSegment (String.ofList cur.toList)
        cur := #[]
        inQuote := true
    else
      cur := cur.push c
  if !cur.isEmpty then
    if inQuote then
      out := out ++ "\"" ++ String.ofList cur.toList
    else
      out := out ++ replaceSegment (String.ofList cur.toList)
  return out

end Mtg.Engine.Parser
