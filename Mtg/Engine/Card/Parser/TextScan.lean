import Mtg.Engine.Card.OracleNorm

/-!
# Zero-Allocation Case-Insensitive Text Scanning (`LowerSlice`)

Shared byte-index (`String.Pos.Raw` / `String.getUTF8Byte`) scanning primitives
for the Stage-2/4/5 compositional Oracle parser.

`OracleNorm.lowerAscii` only transforms ASCII uppercase bytes (`0x41..0x5A` →
`0x61..0x7A`), leaving every multi-byte UTF-8 sequence untouched. Therefore
`orig.utf8ByteSize == low.utf8ByteSize`, every valid UTF-8 character boundary
coincides in `orig` and `low`, and `String.Pos.Raw.extract` slices `orig` in
`O(len)` with a single allocation and zero `toList` / `Array Char` / `String.ofList`
round-trips.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine.OracleNorm

/-- Normalize curly quotes, typographic apostrophes, and Unicode minus signs in a single linear pass. -/
def normalizeTypography (s : String) : String :=
  if s.any (fun c => c == '\u2019' || c == '\u2018' || c == '\u201C' || c == '\u201D' || c == '\u2212') then
    s.map fun c =>
      if c == '\u2019' || c == '\u2018' then '\''
      else if c == '\u201C' || c == '\u201D' then '"'
      else if c == '\u2212' then '-'
      else c
  else s

@[inline] def toLowerByte (b : UInt8) : UInt8 :=
  if 65 ≤ b && b ≤ 90 then b + 32 else b

@[inline] private def isAsciiSpaceByte (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

/-- Fast byte-level check that `hayLow` (already ASCII-lowercased) matches
`needleLow` (already ASCII-lowercased) starting at UTF-8 byte offset `pos`. -/
@[inline] def bytesMatchAtLow (hayLow : String) (pos : Nat) (needleLow : String) : Bool :=
  let nSz := needleLow.utf8ByteSize
  let hSz := hayLow.utf8ByteSize
  if hfit : pos + nSz > hSz then false
  else
    let rec go (j : Nat) : Bool :=
      if hj : j < nSz then
        have hh : (⟨pos + j⟩ : String.Pos.Raw) < hayLow.rawEndPos := by
          simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega
        have hn : (⟨j⟩ : String.Pos.Raw) < needleLow.rawEndPos := by
          simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega
        if hayLow.getUTF8Byte ⟨pos + j⟩ hh == needleLow.getUTF8Byte ⟨j⟩ hn then
          go (j + 1)
        else false
      else true
    termination_by needleLow.utf8ByteSize - j
    go 0

/-- Fast byte-level case-insensitive match of `needle` inside `hay` at UTF-8
byte offset `pos`, with zero string allocations. -/
@[inline] def bytesMatchAtCI (hay : String) (pos : Nat) (needle : String) : Bool :=
  let nSz := needle.utf8ByteSize
  let hSz := hay.utf8ByteSize
  if hfit : pos + nSz > hSz then false
  else
    let rec go (j : Nat) : Bool :=
      if hj : j < nSz then
        have hh : (⟨pos + j⟩ : String.Pos.Raw) < hay.rawEndPos := by
          simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega
        have hn : (⟨j⟩ : String.Pos.Raw) < needle.rawEndPos := by
          simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega
        if toLowerByte (hay.getUTF8Byte ⟨pos + j⟩ hh) ==
           toLowerByte (needle.getUTF8Byte ⟨j⟩ hn) then
          go (j + 1)
        else false
      else true
    termination_by needle.utf8ByteSize - j
    go 0

@[inline] private def trimAsciiLeft (s : String) (hi : Nat) (i : Nat) : Nat :=
  if h : i < min hi s.utf8ByteSize then
    have hs : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos := by
      simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega
    if isAsciiSpaceByte (s.getUTF8Byte ⟨i⟩ hs) then trimAsciiLeft s hi (i + 1) else i
  else i
termination_by min hi s.utf8ByteSize - i

@[inline] private def trimAsciiRight (s : String) (lo : Nat) (j : Nat) : Nat :=
  if h : lo < j ∧ j ≤ s.utf8ByteSize then
    have hs : (⟨j - 1⟩ : String.Pos.Raw) < s.rawEndPos := by
      simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega
    if isAsciiSpaceByte (s.getUTF8Byte ⟨j - 1⟩ hs) then trimAsciiRight s lo (j - 1) else j
  else j

@[inline] private def trimCleanRight (s : String) (lo : Nat) (j : Nat) : Nat :=
  if h : lo < j ∧ j ≤ s.utf8ByteSize then
    have hs : (⟨j - 1⟩ : String.Pos.Raw) < s.rawEndPos := by
      simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega
    let b := s.getUTF8Byte ⟨j - 1⟩ hs
    if isAsciiSpaceByte b || b == 46 || b == 44 || b == 59 then trimCleanRight s lo (j - 1) else j
  else j

/-- Trim ASCII spaces from byte range `[lo, hi)` of `s` and extract once. -/
@[inline] def extractTrimmed (s : String) (lo hi : Nat) : String :=
  let hi0 := min hi s.utf8ByteSize
  let lo' := trimAsciiLeft s hi0 lo
  let hi' := trimAsciiRight s lo' hi0
  if lo' ≥ hi' then ""
  else String.Pos.Raw.extract s ⟨lo'⟩ ⟨hi'⟩

/-- Extract `s[lo..hi)` directly if non-empty, without trimming. -/
@[inline] def extractRaw (s : String) (lo hi : Nat) : String :=
  if lo ≥ hi then ""
  else String.Pos.Raw.extract s ⟨lo⟩ ⟨hi⟩

/-- Clean leading/trailing whitespace and terminal sentence punctuation (`.`, `,`, `;`)
and normalize typography + internal whitespace runs without reversing char lists. -/
def cleanClause (s : String) : String :=
  let s0 := normalizeTypography s
  -- Fast path: avoid `collapseWs` allocation when there are no tabs, newlines, or double spaces
  let needsCollapse := Id.run do
    let sz := s0.utf8ByteSize
    let mut prevSpace := false
    for i in [0 : sz] do
      if h : i < sz then
        have hs : (⟨i⟩ : String.Pos.Raw) < s0.rawEndPos := by
          simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact h
        let b := s0.getUTF8Byte ⟨i⟩ hs
        if b == 9 || b == 10 || b == 13 then return true
        if b == 32 then
          if prevSpace then return true
          prevSpace := true
        else
          prevSpace := false
    return false
  let s1 := if needsCollapse then collapseWs s0 else s0
  let sz := s1.utf8ByteSize
  let lo := trimAsciiLeft s1 sz 0
  let hi := trimCleanRight s1 lo sz
  if lo == 0 && hi == sz then s1
  else if lo ≥ hi then ""
  else String.Pos.Raw.extract s1 ⟨lo⟩ ⟨hi⟩

/-- Split `s` into whitespace-delimited words via byte offsets (preserving punctuation). -/
def splitWordsRaw (s : String) : Array String := Id.run do
  let sz := s.utf8ByteSize
  let mut out : Array String := #[]
  let mut i : Nat := 0
  while i < sz do
    if h : i < sz then
      have hs : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos := by
        simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact h
      if isAsciiSpaceByte (s.getUTF8Byte ⟨i⟩ hs) then
        i := i + 1
      else
        let start := i
        i := i + 1
        while i < sz do
          if h2 : i < sz then
            have hs2 : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos := by
              simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact h2
            if isAsciiSpaceByte (s.getUTF8Byte ⟨i⟩ hs2) then break
            i := i + 1
          else break
        out := out.push (String.Pos.Raw.extract s ⟨start⟩ ⟨i⟩)
    else break
  return out

/-- Clean `s` and split into whitespace-delimited words. -/
def splitWords (s : String) : Array String :=
  splitWordsRaw (cleanClause s)

@[inline] def stripTrailingComma (s : String) : String :=
  let sz := s.utf8ByteSize
  if h : 0 < sz then
    have hs : (⟨sz - 1⟩ : String.Pos.Raw) < s.rawEndPos := by
      simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega
    if s.getUTF8Byte ⟨sz - 1⟩ hs == 44 then String.Pos.Raw.extract s 0 ⟨sz - 1⟩ else s
  else s

@[inline] def stripTrailingPeriod (s : String) : String :=
  let sz := s.utf8ByteSize
  let lo := trimAsciiLeft s sz 0
  let hi := trimAsciiRight s lo sz
  let hi' :=
    if h : lo < hi ∧ hi ≤ sz then
      have hs : (⟨hi - 1⟩ : String.Pos.Raw) < s.rawEndPos := by
        simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega
      if s.getUTF8Byte ⟨hi - 1⟩ hs == 46 then trimAsciiRight s lo (hi - 1) else hi
    else hi
  if lo == 0 && hi' == sz then s
  else if lo ≥ hi' then ""
  else String.Pos.Raw.extract s ⟨lo⟩ ⟨hi'⟩

/-- Pre-lowercased string pair `(orig, low)` lowercased once per clause so
prefix, suffix, exact-equality, and quote/paren-aware split checks perform
zero repeated lowercasing or `Array Char` allocations. -/
structure LowerSlice where
  orig : String
  low : String
deriving Repr, Inhabited, BEq

namespace LowerSlice

@[inline] def of (s : String) : LowerSlice :=
  { orig := s, low := lowerAscii s }

@[inline] def ofClean (s : String) : LowerSlice :=
  of (cleanClause s)

@[inline] def isEmpty (sl : LowerSlice) : Bool :=
  sl.orig.isEmpty

@[inline] def startsWithLow (sl : LowerSlice) (pfxLow : String) : Bool :=
  bytesMatchAtLow sl.low 0 pfxLow

@[inline] def endsWithLow (sl : LowerSlice) (sfxLow : String) : Bool :=
  let sSz := sl.low.utf8ByteSize
  let pSz := sfxLow.utf8ByteSize
  pSz ≤ sSz && bytesMatchAtLow sl.low (sSz - pSz) sfxLow

@[inline] def dropPrefixLow? (sl : LowerSlice) (pfxLow : String) : Option String :=
  if sl.startsWithLow pfxLow then
    some (extractTrimmed sl.orig pfxLow.utf8ByteSize sl.orig.utf8ByteSize)
  else none

@[inline] def dropSuffixLow? (sl : LowerSlice) (sfxLow : String) : Option String :=
  if sl.endsWithLow sfxLow then
    some (extractTrimmed sl.orig 0 (sl.orig.utf8ByteSize - sfxLow.utf8ByteSize))
  else none

/-- Split `sl` on the first occurrence of already-lowercased `sepLow`.
When `skipQuotes` is `true`, occurrences inside `"..."` quotes are ignored. -/
def splitFirstLow? (sl : LowerSlice) (sepLow : String) (skipQuotes : Bool := true) :
    Option (String × String) := Id.run do
  let nSz := sepLow.utf8ByteSize
  let hSz := sl.low.utf8ByteSize
  if nSz == 0 || nSz > hSz then return none
  let limit := hSz - nSz + 1
  let mut inQuote := false
  for i in [0 : limit] do
    if h : i < hSz then
      have hs : (⟨i⟩ : String.Pos.Raw) < sl.low.rawEndPos := by
        simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact h
      let b := sl.low.getUTF8Byte ⟨i⟩ hs
      if skipQuotes && b == 34 then
        inQuote := !inQuote
      else if !inQuote && bytesMatchAtLow sl.low i sepLow then
        return some (extractTrimmed sl.orig 0 i, extractTrimmed sl.orig (i + nSz) sl.orig.utf8ByteSize)
  return none

/-- Split `sl` on the last occurrence of already-lowercased `sepLow`.
When `skipQuotes` is `true`, occurrences inside `"..."` quotes are ignored. -/
def splitLastLow? (sl : LowerSlice) (sepLow : String) (skipQuotes : Bool := true) :
    Option (String × String) := Id.run do
  let nSz := sepLow.utf8ByteSize
  let hSz := sl.low.utf8ByteSize
  if nSz == 0 || nSz > hSz then return none
  let limit := hSz - nSz + 1
  let mut inQuote := false
  let mut found? : Option Nat := none
  for i in [0 : limit] do
    if h : i < hSz then
      have hs : (⟨i⟩ : String.Pos.Raw) < sl.low.rawEndPos := by
        simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact h
      let b := sl.low.getUTF8Byte ⟨i⟩ hs
      if skipQuotes && b == 34 then
        inQuote := !inQuote
      else if !inQuote && bytesMatchAtLow sl.low i sepLow then
        found? := some i
  match found? with
  | none => return none
  | some idx =>
    return some (extractTrimmed sl.orig 0 idx, extractTrimmed sl.orig (idx + nSz) sl.orig.utf8ByteSize)

/-- Split `sl` on the first occurrence of already-lowercased `sepLow` at parenthesis depth 0. -/
def splitTopLevelParenLow? (sl : LowerSlice) (sepLow : String) : Option (String × String) := Id.run do
  let nSz := sepLow.utf8ByteSize
  let hSz := sl.low.utf8ByteSize
  if nSz == 0 || nSz > hSz then return none
  let limit := hSz - nSz + 1
  let mut depth : Nat := 0
  for i in [0 : limit] do
    if h : i < hSz then
      have hs : (⟨i⟩ : String.Pos.Raw) < sl.low.rawEndPos := by
        simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact h
      let b := sl.low.getUTF8Byte ⟨i⟩ hs
      if b == 40 then depth := depth + 1
      else if b == 41 then depth := if depth == 0 then 0 else depth - 1
      if depth == 0 && bytesMatchAtLow sl.low i sepLow then
        return some (extractTrimmed sl.orig 0 i, extractTrimmed sl.orig (i + nSz) sl.orig.utf8ByteSize)
  return none

end LowerSlice

/-! ### Zero-Allocation String Convenience Wrappers -/

@[inline] def lower (s : String) : String := lowerAscii s
@[inline] def pLower (s : String) : String := lowerAscii s
@[inline] def pClean (s : String) : String := cleanClause s
@[inline] def pWords (s : String) : Array String := splitWordsRaw s

/-- Strip a case-insensitive prefix `pfx` from `s`, returning the trimmed remainder. -/
@[inline] def dropPrefixCI? (s pfx : String) : Option String :=
  if bytesMatchAtCI s 0 pfx then
    some (extractTrimmed s pfx.utf8ByteSize s.utf8ByteSize)
  else none

/-- Strip a case-insensitive suffix `sfx` from `s`, returning the trimmed prefix. -/
@[inline] def dropSuffixCI? (s sfx : String) : Option String :=
  let sSz := s.utf8ByteSize
  let pSz := sfx.utf8ByteSize
  if pSz ≤ sSz && bytesMatchAtCI s (sSz - pSz) sfx then
    some (extractTrimmed s 0 (sSz - pSz))
  else none

@[inline] def pDropPrefixCI? (s pfx : String) : Option String := dropPrefixCI? s pfx
@[inline] def pDropSuffixCI? (s sfx : String) : Option String := dropSuffixCI? s sfx

/-- Split `s` on the first occurrence of `sep` (case-insensitive, not quote-aware). -/
def splitFirstCI? (s sep : String) : Option (String × String) := Id.run do
  let nSz := sep.utf8ByteSize
  let hSz := s.utf8ByteSize
  if nSz == 0 || nSz > hSz then return none
  let limit := hSz - nSz + 1
  for i in [0 : limit] do
    if bytesMatchAtCI s i sep then
      return some (extractTrimmed s 0 i, extractTrimmed s (i + nSz) hSz)
  return none

/-- Split `s` on the last occurrence of `sep` (case-insensitive, not quote-aware). -/
def splitLastCI? (s sep : String) : Option (String × String) := Id.run do
  let nSz := sep.utf8ByteSize
  let hSz := s.utf8ByteSize
  if nSz == 0 || nSz > hSz then return none
  let mut i : Nat := hSz - nSz + 1
  while i > 0 do
    i := i - 1
    if bytesMatchAtCI s i sep then
      return some (extractTrimmed s 0 i, extractTrimmed s (i + nSz) hSz)
  return none

/-- Split `s` on the first occurrence of `sep` (case-insensitive) outside `"..."` quotes. -/
def splitFirstUnquotedCI? (s sep : String) : Option (String × String) := Id.run do
  let nSz := sep.utf8ByteSize
  let hSz := s.utf8ByteSize
  if nSz == 0 || nSz > hSz then return none
  let limit := hSz - nSz + 1
  let mut inQuote := false
  for i in [0 : limit] do
    if h : i < hSz then
      have hs : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos := by
        simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact h
      if s.getUTF8Byte ⟨i⟩ hs == 34 then
        inQuote := !inQuote
      else if !inQuote && bytesMatchAtCI s i sep then
        return some (extractTrimmed s 0 i, extractTrimmed s (i + nSz) hSz)
  return none

/-- Split `s` on the last occurrence of `sep` (case-insensitive) outside `"..."` quotes. -/
def splitLastUnquotedCI? (s sep : String) : Option (String × String) := Id.run do
  let nSz := sep.utf8ByteSize
  let hSz := s.utf8ByteSize
  if nSz == 0 || nSz > hSz then return none
  let limit := hSz - nSz + 1
  let mut inQuote := false
  let mut found? : Option Nat := none
  for i in [0 : limit] do
    if h : i < hSz then
      have hs : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos := by
        simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact h
      if s.getUTF8Byte ⟨i⟩ hs == 34 then
        inQuote := !inQuote
      else if !inQuote && bytesMatchAtCI s i sep then
        found? := some i
  match found? with
  | none => return none
  | some idx =>
    return some (extractTrimmed s 0 idx, extractTrimmed s (idx + nSz) hSz)

@[inline] def pSplitFirstCI? (s sep : String) : Option (String × String) :=
  splitFirstUnquotedCI? s sep

@[inline] def pSplitLastCI? (s sep : String) : Option (String × String) :=
  splitLastUnquotedCI? s sep

/-- Split `s` on `sep` (case-insensitive) only at parenthesis depth 0. -/
def splitTopLevelCI? (s sep : String) : Option (String × String) := Id.run do
  let nSz := sep.utf8ByteSize
  let hSz := s.utf8ByteSize
  if nSz == 0 || nSz > hSz then return none
  let limit := hSz - nSz + 1
  let mut depth : Nat := 0
  for i in [0 : limit] do
    if h : i < hSz then
      have hs : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos := by
        simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact h
      let b := s.getUTF8Byte ⟨i⟩ hs
      if b == 40 then depth := depth + 1
      else if b == 41 then depth := if depth == 0 then 0 else depth - 1
      if depth == 0 && bytesMatchAtCI s i sep then
        return some (extractTrimmed s 0 i, extractTrimmed s (i + nSz) hSz)
  return none

/-- Return all `(before, after)` splits of `haystack` on case-insensitive `needle`. -/
def splitAllCI (haystack needle : String) : Array (String × String) := Id.run do
  let nSz := needle.utf8ByteSize
  let hSz := haystack.utf8ByteSize
  if nSz == 0 || nSz > hSz then return #[]
  let limit := hSz - nSz + 1
  let mut out : Array (String × String) := #[]
  for i in [0 : limit] do
    if bytesMatchAtCI haystack i needle then
      out := out.push (extractTrimmed haystack 0 i, extractTrimmed haystack (i + nSz) hSz)
  return out

/-- Split a clause on top-level `, and `, `, `, and ` and ` outside `"..."` quotes
using byte-index slicing (zero `Array Char` / `String.ofList` allocations). -/
def splitTopLevelList (s : String) : Array String := Id.run do
  let sz := s.utf8ByteSize
  let mut parts : Array String := #[]
  let mut segStart : Nat := 0
  let mut inQuote := false
  let mut i : Nat := 0
  while i < sz do
    if h : i < sz then
      have hs : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos := by
        simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact h
      let b := s.getUTF8Byte ⟨i⟩ hs
      if b == 34 then
        inQuote := !inQuote
        i := i + 1
      else if !inQuote && b == 44 && bytesMatchAtCI s i ", and " then
        let piece := extractTrimmed s segStart i
        if !piece.isEmpty then parts := parts.push piece
        i := i + 6
        segStart := i
      else if !inQuote && b == 44 && bytesMatchAtCI s i ", " then
        let piece := extractTrimmed s segStart i
        if !piece.isEmpty then parts := parts.push piece
        i := i + 2
        segStart := i
      else if !inQuote && b == 32 && bytesMatchAtCI s i " and " then
        let piece := extractTrimmed s segStart i
        if !piece.isEmpty then parts := parts.push piece
        i := i + 5
        segStart := i
      else
        i := i + 1
    else break
  let tail := extractTrimmed s segStart sz
  if !tail.isEmpty then parts := parts.push tail
  return parts

/-- Parse an English cardinal number word or ASCII decimal numeral (CR 107.1). -/
def parseNatWord? (raw : String) : Option Nat :=
  match lower (stripTrailingComma raw) with
  | "zero" | "no" => some 0
  | "a" | "an" | "one" => some 1
  | "two" => some 2
  | "three" => some 3
  | "four" => some 4
  | "five" => some 5
  | "six" => some 6
  | "seven" => some 7
  | "eight" => some 8
  | "nine" => some 9
  | "ten" => some 10
  | "eleven" => some 11
  | "twelve" => some 12
  | "thirteen" => some 13
  | "fourteen" => some 14
  | "fifteen" => some 15
  | "sixteen" => some 16
  | "seventeen" => some 17
  | "eighteen" => some 18
  | "nineteen" => some 19
  | "twenty" => some 20
  | "thirty" => some 30
  | "forty" => some 40
  | "fifty" => some 50
  | "sixty" => some 60
  | "seventy" => some 70
  | "eighty" => some 80
  | "ninety" => some 90
  | s =>
    if !s.isEmpty && s.all Char.isDigit then s.toNat?
    else
      match s.splitOn "-" with
      | [tensStr, onesStr] =>
        let tens? : Option Nat :=
          match tensStr with
          | "twenty" => some 20 | "thirty" => some 30 | "forty" => some 40
          | "fifty" => some 50 | "sixty" => some 60 | "seventy" => some 70
          | "eighty" => some 80 | "ninety" => some 90 | _ => none
        let ones? : Option Nat :=
          match onesStr with
          | "one" => some 1 | "two" => some 2 | "three" => some 3
          | "four" => some 4 | "five" => some 5 | "six" => some 6
          | "seven" => some 7 | "eight" => some 8 | "nine" => some 9 | _ => none
        match tens?, ones? with
        | some t, some o => some (t + o)
        | _, _ => none
      | _ => none

/-- Parse a signed integer word or ASCII numeral. -/
def parseIntWord? (raw : String) : Option Int :=
  let s := lower (stripTrailingComma raw)
  if s.startsWith "-" then
    let rest := (s.drop 1).copy
    if !rest.isEmpty && rest.all Char.isDigit then
      rest.toNat?.map fun n => -(Int.ofNat n)
    else none
  else
    (parseNatWord? s).map Int.ofNat

/-- Parse an English ordinal word or numeric ordinal (`"first"`/`"1st"` .. `"tenth"`/`"10th"`). -/
def parseOrdinalWord? (w : String) : Option Nat :=
  match lower (stripTrailingComma w) with
  | "first" | "1st" => some 1
  | "second" | "2nd" => some 2
  | "third" | "3rd" => some 3
  | "fourth" | "4th" => some 4
  | "fifth" | "5th" => some 5
  | "sixth" | "6th" => some 6
  | "seventh" | "7th" => some 7
  | "eighth" | "8th" => some 8
  | "ninth" | "9th" => some 9
  | "tenth" | "10th" => some 10
  | _ => none

/-- Strip balanced parenthetical CR 207.2a reminder text `(...)` (whose first non-space
char is uppercase, `{`, or empty) while preserving lowercase semantic annotations emitted
by `ToOracle` (`not (you do)`, `(chosen)`, `(move the rest)`, `(reveal first)`, `(s)`).
Fast-paths strings without `'('` in O(N) with zero allocation. -/
def stripReminderText (s : String) : String := Id.run do
  if !s.contains '(' then return s.trimAscii.copy
  let sz := s.utf8ByteSize
  let mut parts : Array String := #[]
  let mut segStart : Nat := 0
  let mut i : Nat := 0
  while i < sz do
    if h : i < sz then
      have hs : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos := by
        simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact h
      if s.getUTF8Byte ⟨i⟩ hs == 40 then
        let mut j := i + 1
        let mut depth : Nat := 1
        let mut firstNonSpaceByte? : Option UInt8 := none
        while j < sz && depth > 0 do
          if hj : j < sz then
            have hsj : (⟨j⟩ : String.Pos.Raw) < s.rawEndPos := by
              simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact hj
            let b := s.getUTF8Byte ⟨j⟩ hsj
            if firstNonSpaceByte?.isNone && b != 32 then
              firstNonSpaceByte? := some b
            if b == 40 then depth := depth + 1
            else if b == 41 then depth := depth - 1
            j := j + 1
          else break
        let isSemanticLower : Bool :=
          match firstNonSpaceByte? with
          | some b => 97 ≤ b && b ≤ 122
          | none => false
        if !isSemanticLower then
          if segStart < i then
            parts := parts.push (String.Pos.Raw.extract s ⟨segStart⟩ ⟨i⟩)
          segStart := j
        i := j
      else
        i := i + 1
    else break
  if segStart < sz then
    parts := parts.push (String.Pos.Raw.extract s ⟨segStart⟩ ⟨sz⟩)
  let joined := String.join parts.toList
  return (collapseWs joined).trimAscii.copy

/-- True when `s` is a Roman numeral chapter token (`I`, `II`, `III`, `IV`, ...). -/
def romanToken (s : String) : Bool :=
  s.all (fun c => c == 'I' || c == 'V' || c == 'X' || c == ',')

/-- Parse a Saga chapter header (`I — Scry 2.` or `II, III — …`, CR 715.2). -/
def parseChapterHeader (line : String) : Option (String × String) :=
  let line := line.trimAscii.copy
  let parts :=
    if (line.splitOn " — ").length > 1 then line.splitOn " — "
    else if line.contains '—' then line.splitOn "—"
    else []
  match parts with
  | roman :: rest =>
    let roman := roman.trimAscii.copy
    let text := (String.intercalate " — " rest).trimAscii.copy
    let bits := roman.splitOn "," |>.map (·.trimAscii.copy) |>.filter (· != "")
    if !bits.isEmpty && bits.all romanToken && !text.isEmpty then some (roman, text)
    else none
  | _ => none

/-- True when `raw` is a self-reference to the source object (`"this"`, `"~"`,
`"this permanent"`, `"this creature"`, `"it"`, etc.). -/
def isSelfObjectPhrase (raw : String) : Bool :=
  match lower (cleanClause raw) with
  | "~" | "this" | "it" | "this permanent" | "this creature" | "this artifact"
  | "this enchantment" | "this land" | "this planeswalker" | "this equipment"
  | "this vehicle" | "this spacecraft" | "this aura" | "this card" | "this spell"
  | "this saga" | "this token" | "this tokens" | "this emblem" => true
  | _ => false

/-- Extract the first `{N}` generic mana amount in `s`, if any, via byte scanning. -/
def firstGenericBraceNat? (s : String) : Option Nat := Id.run do
  let sz := s.utf8ByteSize
  let mut i : Nat := 0
  while i < sz do
    if h : i < sz then
      have hs : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos := by
        simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact h
      if s.getUTF8Byte ⟨i⟩ hs == 123 then -- '{'
        let start := i + 1
        let mut j := start
        while j < sz do
          if hj : j < sz then
            have hsj : (⟨j⟩ : String.Pos.Raw) < s.rawEndPos := by
              simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact hj
            let b := s.getUTF8Byte ⟨j⟩ hsj
            if 48 ≤ b && b ≤ 57 then j := j + 1
            else break
          else break
        if j > start then
          if hj : j < sz then
            have hsj : (⟨j⟩ : String.Pos.Raw) < s.rawEndPos := by
              simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact hj
            if s.getUTF8Byte ⟨j⟩ hsj == 125 then -- '}'
              return (String.Pos.Raw.extract s ⟨start⟩ ⟨j⟩).toNat?
        i := i + 1
      else
        i := i + 1
    else break
  return none

/-- Parse a signed integer token like `+2`, `-1`, `+0`, `−3`. -/
def parseSignedStatToken? (raw : String) : Option Int :=
  let s := raw.trimAscii.copy
  if s.isEmpty then none
  else
    let c0 := s.front
    let isNeg := c0 == '-' || c0 == '−' || c0 == '–'
    let isPos := c0 == '+'
    if !isPos && !isNeg then none
    else
      let rest := (s.drop 1).copy
      if !rest.isEmpty && rest.all Char.isDigit then
        let n : Int := Int.ofNat rest.toNat!
        some (if isNeg then -n else n)
      else none

/-- Parse a signed P/T modifier (e.g. `+2/+2` or `−1/−1`) into `(P, T)`. -/
def parsePTBonus? (raw : String) : Option (Int × Int) :=
  let s := raw.trimAscii.copy
  match s.splitOn "/" with
  | [p, t] =>
    match parseSignedStatToken? p, parseSignedStatToken? t with
    | some pv, some tv => some (pv, tv)
    | _, _ => none
  | _ => none

end Mtg.Engine.Parser
