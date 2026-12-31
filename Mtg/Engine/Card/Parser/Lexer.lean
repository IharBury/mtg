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
  | forecast
  | classLevel (n : Nat)
  | anchor (name : String)
deriving DecidableEq, Inhabited, BEq

private def isLexWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '\'' || c == '-'

private def skipCharPred (cs : Array Char) (p : Char → Bool) (j : Nat) : Nat :=
  if h : j < cs.size then
    if p cs[j] then skipCharPred cs p (j + 1) else j
  else j
termination_by cs.size - j

private def skipCharPredBack (cs : Array Char) (p : Char → Bool) (j : Nat) (hj : j ≤ cs.size) :
    { k : Nat // k ≤ cs.size } :=
  if hpos : 0 < j then
    if p (cs[j - 1]'(by omega)) then skipCharPredBack cs p (j - 1) (by omega)
    else ⟨j, hj⟩
  else ⟨j, hj⟩

private def charsMatchAt (cs al : Array Char) (i : Nat) : Bool :=
  if hfit : i + al.size ≤ cs.size then
    let rec go (k : Nat) : Bool :=
      if hk : k < al.size then
        if cs[i + k]'(by omega) == al[k] then go (k + 1) else false
      else true
    termination_by al.size - k
    go 0
  else false

/-- Normalize gendered self-pronouns on named legendary creatures/planeswalkers
(`he`/`she`/`him` → `it`, `he's`/`she's` → `it's`, `his` → `its`, `her` → `its`
before possessed nouns or `it` otherwise) while preserving player phrases
(`"he or she"`, `"him or her"`, `"his or her"`). -/
def normalizeGenderedSelfPronouns (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let nextWordAt (pos : Nat) : String :=
    let st := skipCharPred cs (· == ' ') pos
    let ed := skipCharPred cs isLexWordChar st
    lowerAscii (String.ofList (cs.extract st ed).toList)
  let possessiveAfterHer : Array String := #[
    "power", "toughness", "mana", "owner", "owner's", "controller", "controller's",
    "other", "name", "base", "color", "colors", "type", "types", "subtype", "subtypes",
    "abilities", "ability", "loyalty", "life", "hand", "library", "graveyard", "sneak",
    "additional"
  ]
  let mut out : String := ""
  let mut i : Nat := 0
  while i < cs.size do
    if hi : i < cs.size then
      let prevOk := if hpos : 0 < i then !isLexWordChar (cs[i - 1]'(by omega)) else true
      if isLexWordChar cs[i] && prevOk then
        let start := i
        i := skipCharPred cs isLexWordChar i
        let w := String.ofList (cs.extract start i).toList
        let lw := lowerAscii w
        let cap := w.front?.map Char.isUpper |>.getD false
        -- Preserve Title-Case pronouns inside proper card names (e.g. "A Girl and Her Dogs",
        -- "Avacyn's Collar, the Symbol of Her Church"): only normalize capitalized pronouns at
        -- the start of a sentence (or start of the line / after a quote or dash).
        let atSentenceStart : Bool := Id.run do
          let mut k := start
          while k > 0 do
            k := k - 1
            if hk : k < cs.size then
              let ch := cs[k]'hk
              if ch == ' ' || ch == '\t' then continue
              return ch == '.' || ch == '!' || ch == '?' || ch == '"' || ch == '—' || ch == ':' || ch == '•'
          return true
        let preserveOrPhrase :=
          (lw == "he" || lw == "him" || lw == "his") &&
            nextWordAt i == "or"
        let rep? : Option String :=
          if preserveOrPhrase || (cap && !atSentenceStart) then none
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
        out := out.push cs[i]
        i := i + 1
    else break
  return out

/-- Drop CR 207.2a parenthetical reminder text `(...)` (whose first non-space char is
uppercase, `{`, or empty) while preserving lowercase semantic annotations emitted by
`ToOracle` (e.g. `not (you do)`, `(chosen)`, `(move the rest)`, `(reveal first)`, `(s)`). -/
def dropReminderTextKeepSemantic (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array Char := #[]
  let mut i : Nat := 0
  while i < cs.size do
    if hi : i < cs.size then
      if cs[i] == '(' then
        -- Find matching ')' and inspect first non-space char inside
        let mut j := i + 1
        let mut depth : Nat := 1
        let mut firstNonSpace? : Option Char := none
        while j < cs.size && depth > 0 do
          if hj : j < cs.size then
            let ch := cs[j]
            if firstNonSpace?.isNone && ch != ' ' then
              firstNonSpace? := some ch
            if ch == '(' then depth := depth + 1
            else if ch == ')' then depth := depth - 1
            j := j + 1
          else break
        let isSemanticLower :=
          match firstNonSpace? with
          | some ch =>
            if ch.isLower then
              let inner := String.ofList ((cs.extract (i + 1) (j - 1)).toList.map Char.toLower)
              !(inner.contains "energy counter")
            else false
          | none => false
        if isSemanticLower then
          for k in [i : j] do
            if hk : k < cs.size then
              out := out.push cs[k]
        else if out.back? == some ' ' then
          match cs[j]? with
          | some '.' | some ',' | some ';' | some ':' => out := out.pop
          | _ => pure ()
        i := j
      else
        out := out.push cs[i]
        i := i + 1
    else break
  (collapseWs (String.ofList out.toList)).trimAscii.copy

/-- Preprocess a raw Oracle line: normalize quotes and minus signs, drop CR 207.2a
reminder text `(...)`, strip CR 207.4 leading `{CHAOS}` symbols, and normalize
gendered self-pronouns. -/
def preprocessOracleLine (line : String) : String :=
  let s := normalizeTypography line
  let s := dropReminderTextKeepSemantic s
  let s := stripChaosSymbol s
  let s := (s.replace "enters the battlefield" "enters").replace "Enters the battlefield" "Enters"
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
  | "∞" | "origin" => some .infinity
  | "max speed" => some .maxSpeed
  | "to solve" => some .toSolve
  | "solved" => some .solved
  | "forecast" => some .forecast
  | "abzan" => some (.anchor "Abzan")
  | "jeskai" => some (.anchor "Jeskai")
  | "mardu" => some (.anchor "Mardu")
  | "sultai" => some (.anchor "Sultai")
  | "temur" => some (.anchor "Temur")
  | "khans" => some (.anchor "Khans")
  | "dragons" => some (.anchor "Dragons")
  | "believe" => some (.anchor "Believe")
  | "doubt" => some (.anchor "Doubt")
  | "ncr" => some (.anchor "NCR")
  | "legion" => some (.anchor "Legion")
  | "brotherhood" => some (.anchor "Brotherhood")
  | "enclave" => some (.anchor "Enclave")
  | other =>
    if let some nStr := other.dropPrefix? "level " then
      let s := nStr.copy.trimAscii.copy
      if !s.isEmpty && s.all Char.isDigit then s.toNat?.map .classLevel else none
    else none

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
    low.contains "choose three" || low.contains "choose up to" || low.contains "choose both" ||
    low.contains "villainous choice" || h.startsWith "+" || h.startsWith "{P}"
  let isKeywordDash :=
    low == "ward" || low == "flashback" || low == "harmonize" || low == "equip" || low == "cycling" ||
    low == "kicker" || low == "multikicker" || low == "squad" || low == "replicate" ||
    low == "morph" || low == "megamorph" || low == "disguise" || low == "sneak" || low == "beam me up" ||
    low == "evoke" || low == "escape" || low == "overload" || low == "cleave" || low == "web-slinging" || low == "enweb" ||
    low == "mayhem" || low == "unearth" || low == "miracle" || low == "escalate" ||
    low == "entwine" || low == "buyback" || low == "echo" || low == "cumulative upkeep" || low == "encore" || low == "eternalize" || low == "embalm" || low == "bestow" ||
    low == "partner" || low == "outlast" || low == "warp" ||
    low == "ninjutsu" || low == "blitz" || low == "dash" || low == "spectacle" ||
    low == "transfigure" || low == "transmute" ||
    low == "scavenge" || low == "freerunning" || low == "surge" || low == "offspring" || low == "prowl" ||
    low == "madness" || low == "emerge" || low == "disturb" || low == "more than meets the eye" || low == "level up" || low == "reconfigure" || low == "recover" || low == "fortify" || low == "aura swap" ||
    low == "equipment swap" || low == "shackle" || low == "library ninjutsu" ||
    low == "multicleave" || low == "assist kicker" || low == "flashforward" ||
    low == "host" || low == "teach" || low == "negamorph" ||
    low == "secret mission" || low == "quest checklist" ||
    low.startsWith "splice onto " ||
    low.startsWith "equip " || low.endsWith "cycling" || low.startsWith "impending " ||
    low.startsWith "suspend " || low.startsWith "reinforce "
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
    if hi : i < cs.size then
      let c := cs[i]
      if c == '"' then
        inQuote := !inQuote
      else if !inQuote then
        let isEllipsisDot :=
          c == '.' &&
            ((cs[i + 1]? == some '.') ||
             (cs[i + 1]? == some ' ' && cs[i + 2]? == some '.') ||
             (i >= 1 && cs[i - 1]? == some '.') ||
             (i >= 2 && cs[i - 1]? == some ' ' && cs[i - 2]? == some '.'))
        if c == ':' || (c == '.' && !isEllipsisDot) || c == '•' then
          break
        if c == '—' then
          dashIdx? := some i
          break
  match dashIdx? with
  | none =>
    -- Also strip short flavor words containing periods (e.g. `"I. AM. TALKING! — Whenever ..."`)
    match s.splitOn " — " with
    | headRaw :: restHead :: restTail =>
      let head := headRaw.trimAscii.copy
      let rest := (String.intercalate " — " (restHead :: restTail)).trimAscii.copy
      let headLow := lowerAscii head
      let restLow := lowerAscii rest
      let headWords := head.splitOn " " |>.filter (!·.isEmpty)
      let startsLikeRules :=
        headLow.startsWith "when " || headLow.startsWith "whenever " || headLow.startsWith "at " ||
        headLow.startsWith "if " || headLow.startsWith "as " || headLow.startsWith "during " ||
        headLow.startsWith "for each " || headLow.startsWith "choose " || headLow.startsWith "while " ||
        headLow.startsWith "until " || headLow.startsWith "each " || headLow.startsWith "you "
      let restStartsAbility :=
        restLow.startsWith "when " || restLow.startsWith "whenever " || restLow.startsWith "at " ||
        rest.startsWith "{"
      let firstAlphaUpper := (head.toList.find? Char.isAlpha).map Char.isUpper |>.getD false
      if !head.isEmpty && !rest.isEmpty && !isRulesEmDashPrefix head &&
          !head.contains ':' && !head.contains '"' && !head.contains '{' && !head.contains '•' &&
          headWords.length <= 6 && !startsLikeRules && firstAlphaUpper && restStartsAbility then
        return (none, stripAbilityWords rest)
      else
        return (none, stripAbilityWords s)
    | _ => return (none, stripAbilityWords s)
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
      headLow.startsWith "for each " || headLow.startsWith "for any " || headLow.startsWith "choose " || headLow.startsWith "while " ||
      headLow.startsWith "until " || headLow.startsWith "each " || headLow.startsWith "you "
    let hasSpacedEmDash :=
      (idx > 0 && cs[idx - 1]? == some ' ') && cs[idx + 1]? == some ' '
    let firstAlphaUpper := (head.toList.find? Char.isAlpha).map Char.isUpper |>.getD false
    if hasSpacedEmDash && headWords.length <= 8 && !head.contains '{' && !startsLikeRulesClause &&
        firstAlphaUpper then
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
  let isSpaceOrNl (c : Char) : Bool := c == ' ' || c == '\n'
  let mut out : Array String := #[]
  let mut cur : Array Char := #[]
  let mut inQuote := false
  let mut i : Nat := 0
  while i < cs.size do
    if hi : i < cs.size then
      let c := cs[i]
      if c == '"' then
        -- Check if closing a quote that ended with `.` followed by whitespace + uppercase/end
        if inQuote then
          inQuote := false
          cur := cur.push c
          let prevDot := if hcur : cur.size >= 2 then cur[cur.size - 2]'(by omega) == '.' else false
          let nextSpace := if hnx : i + 1 < cs.size then isSpaceOrNl cs[i + 1] else false
          if prevDot && nextSpace then
            -- Peek past spaces: if next char starts a new sentence (not lowercase continuation like `"until end of turn"` or `"and"`)
            let j := skipCharPred cs isSpaceOrNl (i + 1)
            if hj : j < cs.size then
              if cs[j].isUpper then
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
          if hnx : i + 1 < cs.size then isSpaceOrNl cs[i + 1] else true
        -- Keep honorifics (`Ms.`, `Mr.`, `Dr.`) and acronyms followed by lowercase continuations (`M.O.D.O.K. connives`) intact.
        let curStr := String.ofList cur.toList
        let isHonorific :=
          curStr == "Ms" || curStr == "Mr" || curStr == "Dr" || curStr == "No" ||
          curStr == "Lt" || curStr == "Cmdr" || curStr == "U.S.S" || curStr == "H.M.S" ||
          curStr.endsWith " Ms" || curStr.endsWith " Mr" || curStr.endsWith " Dr" || curStr.endsWith " No" ||
          curStr.endsWith " Lt" || curStr.endsWith " Cmdr" ||
          curStr.endsWith " U.S.S" || curStr.endsWith " H.M.S"
        let isAcronymMidSentence :=
          if hcur : cur.size >= 2 then
            if (cur[cur.size - 1]'(by omega)).isUpper && cur[cur.size - 2]'(by omega) == '.' then
              let j := skipCharPred cs isSpaceOrNl (i + 1)
              if hj : j < cs.size then cs[j].isLower else false
            else false
          else false
        if nextIsSpaceOrEnd && !isHonorific && !isAcronymMidSentence then
          let piece := curStr.trimAscii.copy
          if !piece.isEmpty then out := out.push piece
          cur := #[]
          i := skipCharPred cs isSpaceOrNl (i + 1)
        else
          cur := cur.push c
          i := i + 1
      else
        cur := cur.push c
        i := i + 1
    else break
  let tail := (String.ofList cur.toList).trimAscii.copy
  if !tail.isEmpty then out := out.push tail
  return out

/-- Extract every top-level `"..."` span from `s` in left-to-right order. -/
def extractQuotedSpans (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array String := #[]
  let mut inQuote := false
  let mut cur : Array Char := #[]
  for c in cs do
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
          match cn.splitOn " and the " with
          | a :: _ :: _ => some a.trimAscii.copy
          | _ =>
            match cn.splitOn " the " with
            | a :: _ :: _ => some a.trimAscii.copy
            | _ =>
              match (cn.splitOn " da ").take 2 with
              | [a, _] =>
                match (a.trimAscii.copy.splitOn " ").head? with
                | some w =>
                  if w.length >= 3 && (w.front?.map Char.isUpper |>.getD false) then some w
                  else none
                | none => none
              | _ =>
              match cn.splitOn " " with
              | [a, _] =>
                let al := lowerAscii a
                let isActionVerb :=
                  al == "destroy" || al == "exile" || al == "return" || al == "counter" ||
                  al == "draw" || al == "create" || al == "sacrifice" || al == "discard" ||
                  al == "put" || al == "choose" || al == "tap" || al == "untap" ||
                  al == "search" || al == "reveal" || al == "switch" || al == "double" ||
                  al == "copy" || al == "cast" || al == "play" || al == "gain" ||
                  al == "lose" || al == "target" || al == "fight" || al == "mill" ||
                  al == "scry" || al == "surveil" || al == "fateseal" || al == "bolster" || al == "move" || al == "remove" ||
                  al == "attach" || al == "prevent" || al == "transform" || al == "convert" || al == "goad" ||
                  al == "equip" || al == "fortify" || al == "enchant" || al == "time" || al == "learn"
                if a.length >= 3 && (a.front?.map Char.isUpper |>.getD false) && !isActionVerb &&
                    al != "enchanted" && al != "equipped" && al != "fortified" && al != "the" && al != "a" && al != "an" then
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
          sl == "case" || sl == "enchanted" || sl == "equipped" || sl == "fortified" ||
          sl == "aura" ||
          sl == "turtle" || sl == "ninja" || sl == "mutant" || sl == "foot" then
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
  let prevWordSpan (startIdx : Nat) : Nat × String :=
    if startIdx == 0 then (0, "")
    else
      let ⟨endW, hendW⟩ := skipCharPredBack cs (fun c => c == ' ' || c == ',') (min startIdx cs.size) (Nat.min_le_right _ _)
      let ⟨j, _⟩ := skipCharPredBack cs isLexWordChar endW hendW
      (j, String.ofList (cs.extract j endW).toList)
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
  let nextWord (afterIdx : Nat) : String :=
    let st := skipCharPred cs (· == ' ') afterIdx
    let ed := skipCharPred cs isLexWordChar st
    lowerAscii (String.ofList (cs.extract st ed).toList)
  let badPrev : Array String := #[
    "named", "empower", "matching", "into", "this", "the", "a", "an", "another", "other", "each", "your", "target",
    "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten", "x", "more", "all",
    "white", "blue", "black", "red", "green", "colorless", "legendary",
    "attacking", "blocking", "tapped", "untapped", "blocked", "unblocked", "nontoken", "token", "modified", "nonlegendary"
  ]
  let badNext : Array String := #[
    "token", "tokens", "planeswalker", "planeswalkers", "creature", "creatures",
    "artifact", "artifacts", "enchantment", "enchantments", "card", "cards", "spell", "spells",
    "you"
  ]
  let mut out : String := ""
  let mut i : Nat := 0
  while i < cs.size do
    if hi : i < cs.size then
      let cur := cs[i]
      let mut matched := false
      let leftOk := if hpos : 0 < i then !isLexWordChar (cs[i - 1]'(by omega)) else true
      if leftOk && charsMatchAt cs al i then
        -- Check `'s` possessive or whole-word end
        let afterA := i + al.size
        let isPoss :=
          if hp : afterA + 1 < cs.size then
            cs[afterA]'(by omega) == '\'' && cs[afterA + 1] == 's' &&
              (if hp2 : afterA + 2 < cs.size then !isLexWordChar cs[afterA + 2] else true)
          else false
        let rightOk :=
          isPoss || (if ha : afterA < cs.size then !isLexWordChar cs[afterA] else true)
        if rightOk then
          let pw := prevWord i
          let nw := nextWord (if isPoss then afterA + 2 else afterA)
          let preLow := lowerAscii (String.ofList (cs.extract (if i >= 12 then i - 12 else 0) i).toList)
          let afterNameIs := preLow.endsWith " name is " || preLow == "name is "
          if !badPrev.contains pw && !badNext.contains nw && !inNamedPhrase i && !afterNameIs then
            if isPoss then
              out := out ++ replacement ++ "'s"
              i := afterA + 2
            else
              out := out ++ replacement
              i := afterA
            matched := true
      if !matched then
        out := out.push cur
        i := i + 1
    else break
  return out

/-- Replace exact `cn` (and `cn's`) outside `"named <cn>"` / `"name is <cn>"` contexts. -/
private def replaceFullCardName (seg cn replacement : String) : String := Id.run do
  if cn.isEmpty || !seg.contains cn then return seg
  let cs := seg.toList.toArray
  let al := cn.toList.toArray
  if al.isEmpty || cs.size < al.size then return seg
  let mut out : String := ""
  let mut i : Nat := 0
  while i < cs.size do
    if hi : i < cs.size then
      let cur := cs[i]
      let mut matched := false
      let leftOk := if hpos : 0 < i then !isLexWordChar (cs[i - 1]'(by omega)) else true
      if leftOk && charsMatchAt cs al i then
        let afterA := i + al.size
        let isPoss :=
          if hp : afterA + 1 < cs.size then
            cs[afterA]'(by omega) == '\'' && cs[afterA + 1] == 's' &&
              (if hp2 : afterA + 2 < cs.size then !isLexWordChar cs[afterA + 2] else true)
          else false
        let rightOk :=
          isPoss || (if ha : afterA < cs.size then !isLexWordChar cs[afterA] else true)
        if rightOk then
          let ⟨endW, hendW⟩ := skipCharPredBack cs (fun c => c == ' ' || c == ',') (min i cs.size) (Nat.min_le_right _ _)
          let ⟨jW, _⟩ := skipCharPredBack cs isLexWordChar endW hendW
          let pw := lowerAscii (String.ofList (cs.extract jW endW).toList)
          let preLow := lowerAscii (String.ofList (cs.extract (if i >= 12 then i - 12 else 0) i).toList)
          let isLiteralName :=
            pw == "named" || pw == "this" || pw == "a" || pw == "an" ||
            pw == "another" || pw == "target" || pw == "each" ||
            pw == "one" || pw == "two" || pw == "three" || pw == "four" || pw == "five" ||
            pw == "six" || pw == "seven" || pw == "eight" || pw == "nine" || pw == "ten" ||
            pw == "x" || pw == "other" || pw == "more" ||
            preLow.endsWith " name is " || preLow == "name is "
          if !isLiteralName then
            if isPoss then
              out := out ++ replacement ++ "'s"
              i := afterA + 2
            else
              out := out ++ replacement
              i := afterA
            matched := true
      if !matched then
        out := out.push cur
        i := i + 1
    else break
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
  for c in cs do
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
