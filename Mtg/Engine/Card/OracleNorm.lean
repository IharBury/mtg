/-!
# Oracle-text normalization

Stripping non-rules decorations from printed Oracle text: reminder text
(CR 207.2a), ability words (CR 207.2c), flavor labels (CR 207.2d), and the
leading chaos symbol that introduces a chaos ability (CR 207.4), along with
whitespace collapsing and ASCII lowercasing helpers used by the parser.
-/

namespace Mtg.Engine.OracleNorm

/-- Collapse runs of whitespace. -/
def collapseWs (s : String) : String :=
  let rec go (cs : List Char) (inSpace : Bool) (acc : List Char) : List Char :=
    match cs with
    | [] => acc.reverse
    | c :: rest =>
      if c == ' ' || c == '\n' || c == '\t' then
        go rest true acc
      else
        let acc := if inSpace && !acc.isEmpty then ' ' :: acc else acc
        go rest false (c :: acc)
  String.ofList (go s.toList false [])

/-- Drop balanced parentheticals, including nested reminder text.

CR 207.2a: reminder text is parenthetical text in the text box. It may sit on
the same line as an ability or on a line of its own, and it is not rules text.
Oracle plaintext has no italic markup, so a parenthetical is the reminder.
-/
def stripParentheticals (s : String) : String :=
  Id.run do
    let mut acc : Array Char := #[]
    let mut depth : Nat := 0
    for c in s.toList do
      if c == '(' then
        depth := depth + 1
      else if c == ')' then
        depth := if depth == 0 then 0 else depth - 1
      else if depth == 0 then
        acc := acc.push c
    return String.ofList acc.toList

/-- Rules text of one printed line, with reminder text removed (CR 207.2a).

A line that is only a parenthetical — a basic-land mana reminder, a Saga
reminder, or a keyword reminder printed on its own line — is empty.
-/
def dropReminderText (s : String) : String :=
  (stripParentheticals s).trimAscii.copy

/-- Ability words (CR 207.2c), in rules order.

An ability word is italicized at the start of an ability. It has no rules
meaning, so Oracle parsing ignores it. Comparison is case-insensitive.
`council's dilemma` is stored with an ASCII apostrophe. Printed Oracle
may use U+2019 instead.
-/
def abilityWords : List String := [
  "adamant", "addendum", "alliance", "battalion", "battlefront", "bloodrush",
  "celebration", "channel", "chroma", "cohort", "constellation", "converge",
  "council's dilemma", "coven", "delirium", "descend 4", "descend 8",
  "disappear", "domain", "eerie", "eminence", "enrage", "fateful hour",
  "fathomless descent", "federation", "ferocious", "flurry", "formidable",
  "grandeur", "hellbent", "heroic", "imprint", "infusion", "inspired",
  "join forces", "kinship", "landfall", "lieutenant", "magecraft", "metalcraft",
  "morbid", "opus", "pack tactics", "paradox", "parley", "radiance", "raid",
  "rally", "renew", "repartee", "revolt", "rulebreaker", "secret council",
  "seek out", "spell mastery", "strange new worlds", "strive", "survival",
  "sweep", "tempting offer", "threshold", "undergrowth", "valiant", "vivid",
  "void", "will of the council"
]

private def foldApos (c : Char) : Char :=
  if c == '\'' || c == Char.ofNat 0x2019 || c == Char.ofNat 0x2018 then '\''
  else c.toLower

private def eqFold (a b : Char) : Bool :=
  foldApos a == foldApos b

/-- A character that may sit inside an ability-word label. -/
private def isAbilityLabelChar (c : Char) : Bool :=
  c.isAlphanum || c == '\'' || c == Char.ofNat 0x2019 || c == Char.ofNat 0x2018

private def skipWs (cs : Array Char) (i : Nat) : Nat :=
  Id.run do
    let mut i := i
    while i < cs.size && (cs[i]! == ' ' || cs[i]! == '\n' || cs[i]! == '\t') do
      i := i + 1
    return i

/-- If `word` labels an ability at `i`, the index just after `word —`. -/
private def matchAbilityWordAt (cs : Array Char) (i : Nat) (word : String) : Option Nat :=
  let w := word.toList.toArray
  let n := w.size
  if n == 0 || i + n > cs.size then
    none
  else
    Id.run do
      let mut ok := true
      let mut k : Nat := 0
      while ok && k < n do
        if eqFold cs[i + k]! w[k]! then
          k := k + 1
        else
          ok := false
      if !ok then
        return none
      let j := skipWs cs (i + n)
      if j >= cs.size || cs[j]! != '—' then
        return none
      return some (skipWs cs (j + 1))

/-- An ability word labels the ability that follows (CR 207.2c). It sits at
the start of the text, or just after a quote, a mode bullet, or the em dash
that opens the ability (`I —`, `"Landfall —`). -/
private def abilityIntro (cs : Array Char) (i : Nat) : Bool :=
  Id.run do
    let mut j := i
    while j != 0 && (cs[j - 1]! == ' ' || cs[j - 1]! == '\n' || cs[j - 1]! == '\t') do
      j := j - 1
    if j == 0 then
      return true
    let c := cs[j - 1]!
    return c == '"' || c == Char.ofNat 0x201C || c == '•' || c == '—'

/-- End index after the longest CR 207.2c ability word at `i`, if one labels
the ability that follows. -/
private def abilityWordEnd (cs : Array Char) (i : Nat) : Option Nat :=
  if !abilityIntro cs i || (i != 0 && isAbilityLabelChar cs[i - 1]!) then
    none
  else
    Id.run do
      let mut best : Option Nat := none
      for w in abilityWords do
        match matchAbilityWordAt cs i w with
        | some stop =>
          if stop > i then
            best := some (match best with
              | none => stop
              | some b => max b stop)
        | none => pure ()
      return best

/-- The chaos symbol `{CHAOS}` (CR 107.12), matched without regard to case. -/
private def chaosSymbolLiteral : Array Char := "{CHAOS}".toList.toArray

private def matchChaosSymbol (cs : Array Char) (i : Nat) : Bool :=
  let lit := chaosSymbolLiteral
  let n := lit.size
  if i + n > cs.size then false
  else
    Id.run do
      let mut ok := true
      let mut k : Nat := 0
      while ok && k < n do
        if eqFold cs[i + k]! lit[k]! then
          k := k + 1
        else
          ok := false
      return ok

/-- A chaos symbol introduces the ability (CR 207.4). It sits at the start of
the text, or just after a quote, a mode bullet, an em dash, or another chaos
symbol. A `{CHAOS}` after a word names a planar-die face (CR 107.12). -/
private def chaosIntro (cs : Array Char) (i : Nat) : Bool :=
  let n := chaosSymbolLiteral.size
  Id.run do
    let mut j := i
    let mut fuel := cs.size + 1
    while fuel != 0 do
      fuel := fuel - 1
      if j != 0 && cs[j - 1]!.isAlphanum then
        return false
      if abilityIntro cs j then
        return true
      let mut k := j
      while k != 0 && (cs[k - 1]! == ' ' || cs[k - 1]! == '\n' || cs[k - 1]! == '\t') do
        k := k - 1
      if k >= n && matchChaosSymbol cs (k - n) then
        j := k - n
      else
        return false
    return false

/-- Drop a chaos symbol that introduces an ability (CR 207.4).

On a plane card the symbol is printed to the left of the ability that
triggers whenever chaos ensues. Towashi's chaos ability is read the same way
with or without a leading `{CHAOS}`. A `{CHAOS}` later in the text still
names a face of the planar die (CR 107.12) and stays.
-/
def stripChaosSymbol (s : String) : String :=
  Id.run do
    let cs := s.toList.toArray
    let mut acc : Array Char := Array.mkEmpty cs.size
    let mut i : Nat := 0
    let mut changed := false
    while i < cs.size do
      if matchChaosSymbol cs i && chaosIntro cs i then
        changed := true
        i := skipWs cs (i + chaosSymbolLiteral.size)
      else
        acc := acc.push cs[i]!
        i := i + 1
    if changed then (String.ofList acc.toList).trimAscii.copy else s

/-- Drop every CR 207.2c ability word (`Landfall —`, `Spell Mastery —`,
`Council's Dilemma —`, `Descend 4 —`), including one quoted inside a later
ability. Other em-dash labels are left alone. -/
def stripAbilityWords (s : String) : String :=
  Id.run do
    let cs := s.toList.toArray
    let mut acc : Array Char := Array.mkEmpty cs.size
    let mut i : Nat := 0
    let mut changed := false
    while i < cs.size do
      match abilityWordEnd cs i with
      | some stop =>
        changed := true
        i := stop
      | none =>
        acc := acc.push cs[i]!
        i := i + 1
    if changed then (String.ofList acc.toList).trimAscii.copy else s

/-- Drop a leading em-dash label that is not rules text.

CR 207.2c ability words are removed wherever they introduce an ability.
Flavor words (CR 207.2d) and keyword labels this engine prints the same way
(`Boast —`, `Power-up —`) are removed once from the front so the remaining
text can be matched. A one-word label is treated the same way.
-/
def stripAbilityWord (s : String) : String :=
  let s := stripAbilityWords s
  match s.splitOn "—" with
  | head :: rest =>
    if rest.isEmpty then s
    else
      let h := head.trimAscii.copy
      let known :=
        h == "Power-up" || h == "Street Justice" || h == "Legal Justice" ||
        h == "Cosmic Awareness" || h == "Unbreakable Skin" || h == "Enrage" ||
        h == "Landfall" || h == "Avian Telepathy" || h == "Seismic Takedown" ||
        h == "Embiggen Fist" || h == "Wasp's Sting" ||
        h == "No One Dies!" || h == "Sonic Attack" ||
        h == "Do You Like Squirrels?" || h == "I LOVE Squirrels!" ||
        h == "Net" || h == "Explosive" || h == "Boomerang" ||
        h == "Solar Beam" || h == "Density Control" || h == "Technopathy" ||
        h == "Trick Arrows" || h == "Radar Sense" ||
        h == "Photographic Reflexes" || h == "Cybernetic Senses" ||
        h == "Designed Only for Killing" ||
        h == "Mental Organism" || h == "Tyrannosaurus Rex" ||
        h == "Ferocious" || h == "Alliance" || h == "Boast" ||
        h == "Threshold"
      if h.isEmpty || (h.contains ' ' && !known) then s
      else (String.intercalate "—" rest).trimAscii.copy
  | [] => s

/-- Lowercase ASCII. -/
def lowerAscii (s : String) : String :=
  s.map Char.toLower

end Mtg.Engine.OracleNorm
