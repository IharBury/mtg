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
  if h : i < cs.size then
    let c := cs[i]
    if c == ' ' || c == '\n' || c == '\t' then skipWs cs (i + 1) else i
  else i
termination_by cs.size - i

private def matchCharsFold (cs w : Array Char) (i k : Nat) (hle : i + w.size ≤ cs.size) : Bool :=
  if hk : k < w.size then
    if eqFold (cs[i + k]'(by omega)) (w[k]'hk) then matchCharsFold cs w i (k + 1) hle
    else false
  else true
termination_by w.size - k

/-- If `word` labels an ability at `i`, the index just after `word —`. -/
private def matchAbilityWordAt (cs : Array Char) (i : Nat) (word : String) : Option Nat :=
  let w := word.toList.toArray
  let n := w.size
  if hfit : n == 0 || i + n > cs.size then
    none
  else
    have hle : i + w.size ≤ cs.size := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hfit
      omega
    if !matchCharsFold cs w i 0 hle then none
    else
      let j := skipWs cs (i + n)
      if hj : j < cs.size then
        if cs[j] != '—' then none
        else some (skipWs cs (j + 1))
      else none

private def skipWsBack (cs : Array Char) (j : Nat) (hj : j ≤ cs.size) : { k : Nat // k ≤ cs.size } :=
  if hpos : 0 < j then
    let c := cs[j - 1]'(by omega)
    if c == ' ' || c == '\n' || c == '\t' then skipWsBack cs (j - 1) (by omega)
    else ⟨j, hj⟩
  else ⟨j, hj⟩

/-- An ability word labels the ability that follows (CR 207.2c). It sits at
the start of the text, or just after a quote, a mode bullet, or the em dash
that opens the ability (`I —`, `"Landfall —`). -/
private def abilityIntro (cs : Array Char) (i : Nat) : Bool :=
  let ⟨j, hj⟩ := skipWsBack cs (min i cs.size) (Nat.min_le_right _ _)
  if hpos : 0 < j then
    let c := cs[j - 1]'(by omega)
    c == '"' || c == Char.ofNat 0x201C || c == '•' || c == '—'
  else true

/-- End index after the longest CR 207.2c ability word at `i`, if one labels
the ability that follows. -/
private def abilityWordEnd (cs : Array Char) (i : Nat) : Option Nat :=
  let prevIsLabel :=
    if h : 0 < i ∧ i ≤ cs.size then isAbilityLabelChar (cs[i - 1]'(by omega))
    else false
  if !abilityIntro cs i || prevIsLabel then
    none
  else
    abilityWords.foldl (fun best w =>
      match matchAbilityWordAt cs i w with
      | some stop =>
        if stop > i then
          some (match best with | none => stop | some b => max b stop)
        else best
      | none => best) none

/-- The chaos symbol `{CHAOS}` (CR 107.12), matched without regard to case. -/
private def chaosSymbolLiteral : Array Char := "{CHAOS}".toList.toArray

private def matchChaosSymbol (cs : Array Char) (i : Nat) : Bool :=
  let lit := chaosSymbolLiteral
  if hfit : i + lit.size > cs.size then false
  else matchCharsFold cs lit i 0 (by omega)

/-- A chaos symbol introduces the ability (CR 207.4). It sits at the start of
the text, or just after a quote, a mode bullet, an em dash, or another chaos
symbol. A `{CHAOS}` after a word names a planar-die face (CR 107.12). -/
private def chaosIntro (cs : Array Char) (i : Nat) : Bool :=
  let n := chaosSymbolLiteral.size
  let rec go (fuel j : Nat) (hj : j ≤ cs.size) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      if hpos : 0 < j then
        if (cs[j - 1]'(by omega)).isAlphanum then false
        else if abilityIntro cs j then true
        else
          let ⟨k, hk⟩ := skipWsBack cs j hj
          if hkn : n ≤ k then
            if matchChaosSymbol cs (k - n) then go fuel (k - n) (by omega)
            else false
          else false
      else abilityIntro cs 0
  go (cs.size + 1) (min i cs.size) (Nat.min_le_right _ _)

/-- Drop a chaos symbol that introduces an ability (CR 207.4).

On a plane card the symbol is printed to the left of the ability that
triggers whenever chaos ensues. Towashi's chaos ability is read the same way
with or without a leading `{CHAOS}`. A `{CHAOS}` later in the text still
names a face of the planar die (CR 107.12) and stays.
-/
def stripChaosSymbol (s : String) : String :=
  let cs := s.toList.toArray
  let rec go (i : Nat) (acc : Array Char) (changed : Bool) : String :=
    if h : i < cs.size then
      if matchChaosSymbol cs i && chaosIntro cs i then
        let next := skipWs cs (i + chaosSymbolLiteral.size)
        if next > i then go next acc true
        else go (i + 1) (acc.push cs[i]) changed
      else
        go (i + 1) (acc.push cs[i]) changed
    else
      if changed then (String.ofList acc.toList).trimAscii.copy else s
  termination_by cs.size - i
  go 0 (Array.mkEmpty cs.size) false

/-- Drop every CR 207.2c ability word (`Landfall —`, `Spell Mastery —`,
`Council's Dilemma —`, `Descend 4 —`), including one quoted inside a later
ability. Other em-dash labels are left alone. -/
def stripAbilityWords (s : String) : String :=
  let cs := s.toList.toArray
  let rec go (i : Nat) (acc : Array Char) (changed : Bool) : String :=
    if h : i < cs.size then
      match abilityWordEnd cs i with
      | some stop =>
        if stop > i then go stop acc true
        else go (i + 1) (acc.push cs[i]) changed
      | none =>
        go (i + 1) (acc.push cs[i]) changed
    else
      if changed then (String.ofList acc.toList).trimAscii.copy else s
  termination_by cs.size - i
  go 0 (Array.mkEmpty cs.size) false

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
      let hLow := h.map Char.toLower
      let isKeywordDash :=
        hLow == "ward" || hLow == "flashback" || hLow == "equip" || hLow == "cycling" ||
        hLow == "kicker" || hLow == "multikicker" || hLow == "squad" || hLow == "replicate" ||
        hLow == "morph" || hLow == "megamorph" || hLow == "disguise" || hLow == "sneak" || hLow == "evoke" || hLow == "escape" ||
        hLow == "overload" || hLow == "cleave" || hLow == "web-slinging" || hLow == "enweb" || hLow == "mayhem" ||
        hLow == "unearth" || hLow == "miracle" || hLow == "escalate" || hLow == "entwine" || hLow == "buyback" ||
        hLow == "echo" || hLow == "cumulative upkeep" || hLow == "encore" || hLow == "bestow" || hLow == "partner" ||
        hLow == "outlast" || hLow == "warp" || hLow == "transfigure" || hLow == "transmute" ||
        hLow == "scavenge" || hLow == "freerunning" || hLow == "surge" || hLow == "offspring" || hLow == "prowl" ||
        hLow == "reconfigure" || hLow == "recover" || hLow == "fortify" || hLow == "aura swap" ||
        hLow == "more than meets the eye" ||
        hLow == "emerge" || hLow.startsWith "emerge from " ||
        hLow.endsWith "cycling" || hLow.startsWith "reinforce "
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
      if h.isEmpty || isKeywordDash || h.contains '{' || (h.contains ' ' && !known) then s
      else (String.intercalate "—" rest).trimAscii.copy
  | [] => s

/-- Lowercase ASCII. -/
def lowerAscii (s : String) : String :=
  s.map Char.toLower

private theorem char_toLower_utf8Size (c : Char) : c.toLower.utf8Size = c.utf8Size := by
  simp only [Char.toLower, Char.utf8Size]
  split
  · rename_i h
    have ha : c.val.toNat ≥ 65 := h.1
    have hz : c.val.toNat ≤ 90 := h.2
    have hsub : 'a'.val - 'A'.val = (32 : UInt32) := by decide
    simp only [hsub]
    split
    · split
      · rfl
      · rename_i h2
        exfalso; apply h2
        change c.val.toNat ≤ 127; omega
    · rename_i h1
      exfalso; apply h1
      change (c.val + (32 : UInt32)).toNat ≤ 127
      rw [UInt32.toNat_add]
      change (c.val.toNat + 32) % 2 ^ 32 ≤ 127
      omega
  · rfl

private theorem list_utf8Encode_size_map_toLower (cs : List Char) :
    (cs.map Char.toLower).utf8Encode.size = cs.utf8Encode.size := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    rw [List.map_cons, List.utf8Encode_cons, ByteArray.size_append, ih,
        List.utf8Encode_cons (c := c) (l := rest), ByteArray.size_append]
    have hsing : ∀ x : Char, [x].utf8Encode.size = x.utf8Size := fun x => by
      have h1 : (String.ofList [x]).toByteArray.size = (String.ofList [x]).utf8ByteSize :=
        String.size_toByteArray
      rw [String.toByteArray_ofList] at h1
      have h2 : String.ofList [x] = String.singleton x := rfl
      rw [h2, String.utf8ByteSize_singleton] at h1
      exact h1
    rw [hsing, hsing, char_toLower_utf8Size]

/-- `OracleNorm.lowerAscii` preserves UTF-8 byte length on every string because
ASCII uppercase (`0x41..0x5A`) and lowercase (`0x61..0x7A`) are both 1-byte UTF-8
and every other character is left untouched. -/
theorem lowerAscii_utf8ByteSize (s : String) : (lowerAscii s).utf8ByteSize = s.utf8ByteSize := by
  rw [← String.size_toByteArray, ← String.size_toByteArray,
      ← String.utf8Encode_toList, ← String.utf8Encode_toList]
  simp only [lowerAscii, String.toList_map]
  exact list_utf8Encode_size_map_toLower s.toList

/-- `OracleNorm.lowerAscii` preserves valid UTF-8 byte boundaries in both directions. -/
theorem lowerAscii_isValid (s : String) (p : String.Pos.Raw) :
    p.IsValid (lowerAscii s) ↔ p.IsValid s := by
  constructor
  · intro hp
    rw [String.Pos.Raw.isValid_iff_exists_append] at hp ⊢
    rcases hp with ⟨t₁, t₂, heq, hp_eq⟩
    have hlists : s.toList.map Char.toLower = t₁.toList ++ t₂.toList := by
      have h := congrArg String.toList heq
      simpa [lowerAscii, String.toList_map, String.toList_append] using h
    let k := t₁.toList.length
    let l₁ := s.toList.take k
    let l₂ := s.toList.drop k
    refine ⟨String.ofList l₁, String.ofList l₂, ?_, ?_⟩
    · apply String.toList_inj.mp
      simp [l₁, l₂, String.toList_append, String.toList_ofList, List.take_append_drop]
    · have hmap₁ : l₁.map Char.toLower = t₁.toList := by
        have := congrArg (List.take k) hlists
        rw [← List.map_take, List.take_left' rfl] at this
        exact this
      have hsz : (String.ofList l₁).utf8ByteSize = t₁.utf8ByteSize := by
        rw [← String.size_toByteArray, String.toByteArray_ofList,
            ← list_utf8Encode_size_map_toLower, hmap₁, String.utf8Encode_toList,
            String.size_toByteArray]
      cases p
      simp only [String.rawEndPos, String.Pos.Raw.mk.injEq] at hp_eq ⊢
      omega
  · intro hp
    rw [String.Pos.Raw.isValid_iff_exists_append] at hp ⊢
    rcases hp with ⟨s₁, s₂, heq, hp_eq⟩
    refine ⟨lowerAscii s₁, lowerAscii s₂, ?_, ?_⟩
    · apply String.toList_inj.mp
      simp [lowerAscii, heq, String.toList_map, String.toList_append, List.map_append]
    · have hsz := lowerAscii_utf8ByteSize s₁
      cases p
      simp only [String.rawEndPos, String.Pos.Raw.mk.injEq] at hp_eq ⊢
      omega

end Mtg.Engine.OracleNorm
