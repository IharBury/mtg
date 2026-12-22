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

private def bytesMatchAtLowGo (hayLow : String) (pos : Nat) (needleLow : String)
    (hfit : pos + needleLow.utf8ByteSize ≤ hayLow.utf8ByteSize) (j : Nat) : Bool :=
  if hj : j < needleLow.utf8ByteSize then
    have hh : (⟨pos + j⟩ : String.Pos.Raw) < hayLow.rawEndPos := by
      simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega
    have hn : (⟨j⟩ : String.Pos.Raw) < needleLow.rawEndPos := by
      simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega
    if hayLow.getUTF8Byte ⟨pos + j⟩ hh == needleLow.getUTF8Byte ⟨j⟩ hn then
      bytesMatchAtLowGo hayLow pos needleLow hfit (j + 1)
    else false
  else true
termination_by needleLow.utf8ByteSize - j

/-- Fast byte-level check that `hayLow` (already ASCII-lowercased) matches
`needleLow` (already ASCII-lowercased) starting at UTF-8 byte offset `pos`. -/
@[inline] def bytesMatchAtLow (hayLow : String) (pos : Nat) (needleLow : String) : Bool :=
  if hfit : pos + needleLow.utf8ByteSize > hayLow.utf8ByteSize then false
  else bytesMatchAtLowGo hayLow pos needleLow (by omega) 0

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

@[inline] def trimAsciiLeft (s : String) (hi : Nat) (i : Nat) : Nat :=
  if h : i < min hi s.utf8ByteSize then
    have hs : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos := by
      simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega
    if isAsciiSpaceByte (s.getUTF8Byte ⟨i⟩ hs) then trimAsciiLeft s hi (i + 1) else i
  else i
termination_by min hi s.utf8ByteSize - i

@[inline] def trimAsciiRight (s : String) (lo : Nat) (j : Nat) : Nat :=
  if h : lo < j ∧ j ≤ s.utf8ByteSize then
    have hs : (⟨j - 1⟩ : String.Pos.Raw) < s.rawEndPos := by
      simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega
    if isAsciiSpaceByte (s.getUTF8Byte ⟨j - 1⟩ hs) then trimAsciiRight s lo (j - 1) else j
  else j

@[inline] def trimCleanRight (s : String) (lo : Nat) (j : Nat) : Nat :=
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

/-! ### Tier-A Bounds & UTF-8 Validity Post-Conditions for Scanning Helpers -/

theorem trimAsciiLeft_bounds (s : String) (hi lo : Nat) :
    lo ≤ trimAsciiLeft s hi lo ∧
    (lo ≤ min hi s.utf8ByteSize → trimAsciiLeft s hi lo ≤ min hi s.utf8ByteSize) := by
  unfold trimAsciiLeft
  split
  · rename_i h
    dsimp only
    split
    · have ih := trimAsciiLeft_bounds s hi (lo + 1)
      exact ⟨by omega, fun _ => ih.2 (by omega)⟩
    · exact ⟨Nat.le_refl _, fun hle => hle⟩
  · exact ⟨Nat.le_refl _, fun hle => hle⟩
termination_by min hi s.utf8ByteSize - lo

theorem trimAsciiRight_bounds (s : String) (lo j : Nat) (hlo : lo ≤ j) (hj : j ≤ s.utf8ByteSize) :
    lo ≤ trimAsciiRight s lo j ∧ trimAsciiRight s lo j ≤ j := by
  unfold trimAsciiRight
  split
  · rename_i h
    dsimp only
    split
    · have ih := trimAsciiRight_bounds s lo (j - 1) (by omega) (by omega)
      exact ⟨ih.1, by omega⟩
    · exact ⟨hlo, Nat.le_refl _⟩
  · exact ⟨hlo, Nat.le_refl _⟩
termination_by j

theorem trimCleanRight_bounds (s : String) (lo j : Nat) (hlo : lo ≤ j) (hj : j ≤ s.utf8ByteSize) :
    lo ≤ trimCleanRight s lo j ∧ trimCleanRight s lo j ≤ j := by
  unfold trimCleanRight
  split
  · rename_i h
    dsimp only
    split
    · have ih := trimCleanRight_bounds s lo (j - 1) (by omega) (by omega)
      exact ⟨ih.1, by omega⟩
    · exact ⟨hlo, Nat.le_refl _⟩
  · exact ⟨hlo, Nat.le_refl _⟩
termination_by j

private theorem isAsciiSpaceByte_isValidUTF8 (s : String) (i : Nat) (hi : i < s.utf8ByteSize)
    (hs : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos)
    (hsp : isAsciiSpaceByte (s.getUTF8Byte ⟨i⟩ hs) = true) :
    (s.toByteArray.extract i (i + 1)).IsValidUTF8 := by
  have h1 : ∀ (b : UInt8) (t : String), t.toByteArray.size = 1 →
      (h0 : 0 < t.toByteArray.size) → t.toByteArray[0]'h0 = b →
      s.getUTF8Byte ⟨i⟩ hs = b → (s.toByteArray.extract i (i + 1)).IsValidUTF8 := by
    intro b t htsz h0 ht0 hget
    have hsz : (s.toByteArray.extract i (i + 1)).size = 1 := by
      rw [ByteArray.size_extract, String.size_toByteArray]; omega
    have heq : s.toByteArray.extract i (i + 1) = t.toByteArray := by
      apply ByteArray.ext
      apply Array.ext
      · change (s.toByteArray.extract i (i + 1)).size = t.toByteArray.size
        omega
      · intro k hk1 hk2
        have hk1' : k < (s.toByteArray.extract i (i + 1)).size := hk1
        have hk0 : k = 0 := by omega
        subst hk0
        change (s.toByteArray.extract i (i + 1))[0] = t.toByteArray[0]
        simp only [ByteArray.getElem_extract, Nat.add_zero]
        simpa [String.getUTF8Byte, ht0] using hget
    rw [heq]
    exact t.isValidUTF8
  simp only [isAsciiSpaceByte, Bool.or_eq_true, beq_iff_eq] at hsp
  rcases hsp with ((hb | hb) | hb) | hb
  · exact h1 32 " " (by decide) (by decide) (by decide) hb
  · exact h1 9 "\t" (by decide) (by decide) (by decide) hb
  · exact h1 10 "\n" (by decide) (by decide) (by decide) hb
  · exact h1 13 "\r" (by decide) (by decide) (by decide) hb

theorem trimAsciiLeft_isValid (s : String) (hi lo : Nat)
    (hv : (⟨lo⟩ : String.Pos.Raw).IsValid s) :
    (⟨trimAsciiLeft s hi lo⟩ : String.Pos.Raw).IsValid s := by
  unfold trimAsciiLeft
  split
  · rename_i h
    dsimp only
    split
    · rename_i hsp
      apply trimAsciiLeft_isValid s hi (lo + 1)
      rw [String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero] at hv ⊢
      refine ⟨?_, ?_⟩
      · simp [String.Pos.Raw.le_iff, String.rawEndPos]; omega
      · rw [ByteArray.extract_eq_extract_append_extract lo (Nat.zero_le lo) (Nat.le_succ lo)]
        exact ByteArray.IsValidUTF8.append hv.2 (isAsciiSpaceByte_isValidUTF8 s lo (by omega) _ hsp)
    · exact hv
  · exact hv
termination_by min hi s.utf8ByteSize - lo

theorem trimAsciiRight_isValid (s : String) (lo j : Nat)
    (hv : (⟨j⟩ : String.Pos.Raw).IsValid s) :
    (⟨trimAsciiRight s lo j⟩ : String.Pos.Raw).IsValid s := by
  unfold trimAsciiRight
  split
  · rename_i h
    dsimp only
    split
    · rename_i hsp
      apply trimAsciiRight_isValid s lo (j - 1)
      rw [String.Pos.Raw.isValid_iff_isUTF8FirstByte]
      right
      refine ⟨by simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega, ?_⟩
      simp only [isAsciiSpaceByte, Bool.or_eq_true, beq_iff_eq] at hsp
      rcases hsp with ((hb | hb) | hb) | hb <;>
        (rw [hb]; left; decide)
    · exact hv
  · exact hv
termination_by j

theorem trimCleanRight_isValid (s : String) (lo j : Nat)
    (hv : (⟨j⟩ : String.Pos.Raw).IsValid s) :
    (⟨trimCleanRight s lo j⟩ : String.Pos.Raw).IsValid s := by
  unfold trimCleanRight
  split
  · rename_i h
    dsimp only
    split
    · rename_i hsp
      apply trimCleanRight_isValid s lo (j - 1)
      rw [String.Pos.Raw.isValid_iff_isUTF8FirstByte]
      right
      refine ⟨by simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega, ?_⟩
      simp only [isAsciiSpaceByte, Bool.or_eq_true, beq_iff_eq] at hsp
      rcases hsp with (((((hb | hb) | hb) | hb) | hb) | hb) | hb <;>
        (rw [hb]; left; decide)
    · exact hv
  · exact hv
termination_by j

private theorem list_utf8Encode_cons_size (c : Char) (cs : List Char) :
    (c :: cs).utf8Encode.size = c.utf8Size + cs.utf8Encode.size := by
  rw [List.utf8Encode_cons, ByteArray.size_append]
  have h1 : (String.ofList [c]).toByteArray.size = (String.ofList [c]).utf8ByteSize :=
    String.size_toByteArray
  rw [String.toByteArray_ofList] at h1
  have h2 : String.ofList [c] = String.singleton c := rfl
  rw [h2, String.utf8ByteSize_singleton] at h1
  rw [h1]

private theorem extract_go2_size_le (cs : List Char) (i e : String.Pos.Raw) :
    (String.Pos.Raw.extract.go₂ cs i e).utf8Encode.size ≤ cs.utf8Encode.size := by
  induction cs generalizing i with
  | nil => simp [String.Pos.Raw.extract.go₂]
  | cons c rest ih =>
    rw [String.Pos.Raw.extract.go₂.eq_def]
    dsimp only
    split
    · simp [List.utf8Encode_nil]
    · rw [list_utf8Encode_cons_size, list_utf8Encode_cons_size]
      have := ih (i + c)
      omega

private theorem extract_go1_size_le (cs : List Char) (i b e : String.Pos.Raw) :
    (String.Pos.Raw.extract.go₁ cs i b e).utf8Encode.size ≤ cs.utf8Encode.size := by
  induction cs generalizing i with
  | nil => simp [String.Pos.Raw.extract.go₁]
  | cons c rest ih =>
    rw [String.Pos.Raw.extract.go₁.eq_def]
    dsimp only
    split
    · exact extract_go2_size_le (c :: rest) i e
    · rw [list_utf8Encode_cons_size]
      have := ih (i + c)
      omega

private theorem extract_go2_append (l₁ l₂ : List Char) (i : String.Pos.Raw) :
    String.Pos.Raw.extract.go₂ (l₁ ++ l₂) i ⟨i.byteIdx + l₁.utf8Encode.size⟩ = l₁ := by
  induction l₁ generalizing i with
  | nil =>
    simp only [List.nil_append, List.utf8Encode_nil, ByteArray.size_empty, Nat.add_zero]
    cases l₂ with
    | nil => rw [String.Pos.Raw.extract.go₂.eq_def]
    | cons c rest =>
      rw [String.Pos.Raw.extract.go₂.eq_def]
      simp
  | cons c rest ih =>
    rw [List.cons_append, String.Pos.Raw.extract.go₂.eq_def]
    dsimp only
    have hne : i ≠ ⟨i.byteIdx + (c :: rest).utf8Encode.size⟩ := by
      intro heq
      have hpos := Char.utf8Size_pos c
      have hidx : i.byteIdx = i.byteIdx + (c :: rest).utf8Encode.size :=
        congrArg String.Pos.Raw.byteIdx heq
      rw [list_utf8Encode_cons_size] at hidx
      omega
    simp only [hne, ↓reduceIte]
    congr 1
    have hstep : (⟨i.byteIdx + (c :: rest).utf8Encode.size⟩ : String.Pos.Raw) =
        ⟨(i + c).byteIdx + rest.utf8Encode.size⟩ := by
      rw [list_utf8Encode_cons_size]
      simp [String.Pos.Raw.byteIdx_add_char]
      omega
    rw [hstep]
    exact ih (i + c)

private theorem extract_go1_append_mid (l₁ l₂ l₃ : List Char) (i : String.Pos.Raw) :
    String.Pos.Raw.extract.go₁ (l₁ ++ l₂ ++ l₃) i
      ⟨i.byteIdx + l₁.utf8Encode.size⟩
      ⟨i.byteIdx + l₁.utf8Encode.size + l₂.utf8Encode.size⟩ = l₂ := by
  induction l₁ generalizing i with
  | nil =>
    simp only [List.nil_append, List.utf8Encode_nil, ByteArray.size_empty, Nat.add_zero]
    cases l₂ with
    | nil =>
      cases l₃ with
      | nil => simp only [List.nil_append]; rw [String.Pos.Raw.extract.go₁.eq_def]
      | cons c rest =>
        rw [List.nil_append, String.Pos.Raw.extract.go₁.eq_def]
        dsimp only
        have hi : i = ⟨i.byteIdx⟩ := by cases i; rfl
        simp only [← hi, ↓reduceIte]
        rw [String.Pos.Raw.extract.go₂.eq_def]
        simp
    | cons c rest =>
      rw [List.cons_append, String.Pos.Raw.extract.go₁.eq_def]
      dsimp only
      have hi : i = ⟨i.byteIdx⟩ := by cases i; rfl
      simp only [← hi, ↓reduceIte]
      exact extract_go2_append (c :: rest) l₃ i
  | cons c rest ih =>
    rw [List.cons_append, List.cons_append, String.Pos.Raw.extract.go₁.eq_def]
    dsimp only
    have hne : i ≠ ⟨i.byteIdx + (c :: rest).utf8Encode.size⟩ := by
      intro heq
      have hpos := Char.utf8Size_pos c
      have hidx : i.byteIdx = i.byteIdx + (c :: rest).utf8Encode.size :=
        congrArg String.Pos.Raw.byteIdx heq
      rw [list_utf8Encode_cons_size] at hidx
      omega
    simp only [hne, ↓reduceIte]
    have h1 : (⟨i.byteIdx + (c :: rest).utf8Encode.size⟩ : String.Pos.Raw) =
        ⟨(i + c).byteIdx + rest.utf8Encode.size⟩ := by
      rw [list_utf8Encode_cons_size]
      simp [String.Pos.Raw.byteIdx_add_char]
      omega
    have h2 : (⟨i.byteIdx + (c :: rest).utf8Encode.size + l₂.utf8Encode.size⟩ : String.Pos.Raw) =
        ⟨(i + c).byteIdx + rest.utf8Encode.size + l₂.utf8Encode.size⟩ := by
      rw [list_utf8Encode_cons_size]
      simp [String.Pos.Raw.byteIdx_add_char]
      omega
    rw [h1, h2]
    exact ih (i + c)

theorem extract_utf8ByteSize_le (s : String) (b e : String.Pos.Raw) :
    (String.Pos.Raw.extract s b e).utf8ByteSize ≤ s.utf8ByteSize := by
  unfold String.Pos.Raw.extract
  dsimp only
  split
  · simp
  · rw [← String.size_toByteArray, String.toByteArray_ofList,
        ← String.size_toByteArray, ← String.utf8Encode_toList]
    exact extract_go1_size_le s.toList 0 b e

theorem extract_utf8ByteSize_lt_of_pos (s : String) (b e : String.Pos.Raw)
    (hb : 0 < b.byteIdx) (hs : 0 < s.utf8ByteSize) :
    (String.Pos.Raw.extract s b e).utf8ByteSize < s.utf8ByteSize := by
  unfold String.Pos.Raw.extract
  dsimp only
  split
  · simpa using hs
  · rw [← String.size_toByteArray, String.toByteArray_ofList,
        ← String.size_toByteArray, ← String.utf8Encode_toList]
    cases hlist : s.toList with
    | nil =>
      have : s.utf8ByteSize = 0 := by
        rw [← String.size_toByteArray, ← String.utf8Encode_toList, hlist, List.utf8Encode_nil]
        rfl
      omega
    | cons c rest =>
      rw [String.Pos.Raw.extract.go₁.eq_def]
      dsimp only
      have hne : (0 : String.Pos.Raw) ≠ b := by
        intro heq
        have := congrArg String.Pos.Raw.byteIdx heq
        simp at this
        omega
      simp only [hne, ↓reduceIte]
      rw [list_utf8Encode_cons_size]
      have hle := extract_go1_size_le rest ((0 : String.Pos.Raw) + c) b e
      have hpos := Char.utf8Size_pos c
      omega

theorem extract_utf8ByteSize_eq_of_isValid (s : String) (b e : String.Pos.Raw)
    (hb : b.IsValid s) (he : e.IsValid s) (hle : b.byteIdx ≤ e.byteIdx) :
    (String.Pos.Raw.extract s b e).utf8ByteSize = e.byteIdx - b.byteIdx := by
  unfold String.Pos.Raw.extract
  dsimp only
  split
  · rename_i hge
    simp; omega
  · rename_i hge
    rw [String.Pos.Raw.isValid_iff_exists_append] at hb he
    rcases hb with ⟨s₁, s₂₃, hs_eq₁, hb_eq⟩
    rcases he with ⟨s₁₂, s₃, hs_eq₂, he_eq⟩
    have hb_sz : b.byteIdx = s₁.utf8ByteSize := by
      simpa [String.rawEndPos] using congrArg String.Pos.Raw.byteIdx hb_eq
    have he_sz : e.byteIdx = s₁₂.utf8ByteSize := by
      simpa [String.rawEndPos] using congrArg String.Pos.Raw.byteIdx he_eq
    have hsplit : ∃ s₂ : String, s₁₂ = s₁ ++ s₂ ∧ s₂₃ = s₂ ++ s₃ := by
      have hpref : s₁.toByteArray = s₁₂.toByteArray.extract 0 s₁.utf8ByteSize := by
        have hba : s₁.toByteArray ++ s₂₃.toByteArray = s₁₂.toByteArray ++ s₃.toByteArray := by
          rw [← String.toByteArray_append, ← String.toByteArray_append, ← hs_eq₁, ← hs_eq₂]
        have h1 := congrArg (fun ba => ba.extract 0 s₁.toByteArray.size) hba
        rw [ByteArray.extract_append_eq_left rfl] at h1
        have h2 : (s₁₂.toByteArray ++ s₃.toByteArray).extract 0 s₁.toByteArray.size =
            s₁₂.toByteArray.extract 0 s₁.toByteArray.size := by
          apply ByteArray.ext
          apply Array.ext
          · change ((s₁₂.toByteArray ++ s₃.toByteArray).extract 0 s₁.toByteArray.size).size =
              (s₁₂.toByteArray.extract 0 s₁.toByteArray.size).size
            simp [ByteArray.size_extract, ByteArray.size_append, String.size_toByteArray]; omega
          · intro k hk1 hk2
            change ((s₁₂.toByteArray ++ s₃.toByteArray).extract 0 s₁.toByteArray.size)[k] =
              (s₁₂.toByteArray.extract 0 s₁.toByteArray.size)[k]
            simp only [ByteArray.getElem_extract, Nat.zero_add]
            rw [ByteArray.getElem_append_left (by
              have hk1' : k < ((s₁₂.toByteArray ++ s₃.toByteArray).extract 0 s₁.toByteArray.size).size := hk1
              simp only [ByteArray.size_extract, ByteArray.size_append, String.size_toByteArray] at hk1'
              rw [String.size_toByteArray]; omega)]
        rw [h2, String.size_toByteArray] at h1
        exact h1
      have hvalid_in_s12 : (⟨s₁.utf8ByteSize⟩ : String.Pos.Raw).IsValid s₁₂ := by
        rw [String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero]
        refine ⟨by simp [String.Pos.Raw.le_iff, String.rawEndPos]; omega, ?_⟩
        rw [← hpref]
        exact s₁.isValidUTF8
      rw [String.Pos.Raw.isValid_iff_exists_append] at hvalid_in_s12
      rcases hvalid_in_s12 with ⟨s₁', s₂, hs12_eq, hs1'_sz⟩
      have hs1'_eq : s₁' = s₁ := by
        apply String.toByteArray_inj.mp
        have hsz' : s₁'.utf8ByteSize = s₁.utf8ByteSize := by
          simpa [String.rawEndPos] using (congrArg String.Pos.Raw.byteIdx hs1'_sz).symm
        rw [hpref, hs12_eq, String.toByteArray_append,
            ByteArray.extract_append_eq_left (by rw [String.size_toByteArray, hsz'])]
      rw [hs1'_eq] at hs12_eq
      refine ⟨s₂, hs12_eq, ?_⟩
      apply String.toByteArray_inj.mp
      have hba : s₁.toByteArray ++ s₂₃.toByteArray =
          s₁.toByteArray ++ (s₂.toByteArray ++ s₃.toByteArray) := by
        calc s₁.toByteArray ++ s₂₃.toByteArray
          _ = (s₁ ++ s₂₃).toByteArray := (String.toByteArray_append ..).symm
          _ = (s₁₂ ++ s₃).toByteArray := by rw [← hs_eq₁, hs_eq₂]
          _ = ((s₁ ++ s₂) ++ s₃).toByteArray := by rw [hs12_eq]
          _ = (s₁.toByteArray ++ s₂.toByteArray) ++ s₃.toByteArray := by simp [String.toByteArray_append]
          _ = s₁.toByteArray ++ (s₂.toByteArray ++ s₃.toByteArray) := ByteArray.append_assoc ..
      have hlen : s₂₃.toByteArray.size = (s₂.toByteArray ++ s₃.toByteArray).size := by
        have := congrArg ByteArray.size hba
        simp only [ByteArray.size_append] at this ⊢
        omega
      apply ByteArray.ext
      apply Array.ext
      · simpa [String.toByteArray_append] using hlen
      · intro k hk1 hk2
        have hget := congrArg (fun ba => ba.data[s₁.toByteArray.size + k]?) hba
        have hgeS : s₁.toByteArray.data.size ≤ s₁.toByteArray.size + k := Nat.le_add_right _ _
        simp only [ByteArray.data_append, Array.getElem?_append_right hgeS] at hget
        have hsub : s₁.toByteArray.size + k - s₁.toByteArray.data.size = k := Nat.add_sub_cancel_left _ _
        rw [hsub, Array.getElem?_eq_getElem hk1,
            Array.getElem?_eq_getElem (by simpa [ByteArray.data_append] using hk2)] at hget
        have helem := Option.some.inj hget
        simpa [String.toByteArray_append, ByteArray.data_append] using helem
    rcases hsplit with ⟨s₂, hs12_eq, hs23_eq⟩
    have hs_triple : s.toList = s₁.toList ++ s₂.toList ++ s₃.toList := by
      have : s = s₁ ++ s₂ ++ s₃ := by rw [hs_eq₂, hs12_eq]
      simp [this, String.toList_append, List.append_assoc]
    have hsz12 : s₁₂.utf8ByteSize = s₁.utf8ByteSize + s₂.utf8ByteSize := by
      rw [hs12_eq, String.utf8ByteSize_append]
    have hb_raw : b = ⟨(0 : String.Pos.Raw).byteIdx + s₁.toList.utf8Encode.size⟩ := by
      cases b
      simp only [String.Pos.Raw.byteIdx_zero, Nat.zero_add, String.utf8Encode_toList,
        String.size_toByteArray, String.Pos.Raw.mk.injEq]
      exact hb_sz
    have he_raw : e = ⟨(0 : String.Pos.Raw).byteIdx + s₁.toList.utf8Encode.size + s₂.toList.utf8Encode.size⟩ := by
      cases e
      simp only [String.Pos.Raw.byteIdx_zero, Nat.zero_add, String.utf8Encode_toList,
        String.size_toByteArray, String.Pos.Raw.mk.injEq]
      dsimp only at he_sz
      omega
    rw [hs_triple, hb_raw, he_raw, extract_go1_append_mid, String.ofList_toList]
    simp only [String.Pos.Raw.byteIdx_zero, Nat.zero_add, String.utf8Encode_toList,
      String.size_toByteArray]
    omega

theorem extract_utf8ByteSize_lt_of_end_valid (s : String) (b e : String.Pos.Raw)
    (hb : b.IsValid s) (he : e.IsValid s) (hlt : e.byteIdx < s.utf8ByteSize) :
    (String.Pos.Raw.extract s b e).utf8ByteSize < s.utf8ByteSize := by
  by_cases hle : b.byteIdx ≤ e.byteIdx
  · rw [extract_utf8ByteSize_eq_of_isValid s b e hb he hle]
    omega
  · unfold String.Pos.Raw.extract
    dsimp only
    have hge : b.byteIdx ≥ e.byteIdx := by omega
    simp only [hge, ↓reduceIte, String.utf8ByteSize_empty]
    omega

theorem extractTrimmed_utf8ByteSize_le (s : String) (lo hi : Nat) :
    (extractTrimmed s lo hi).utf8ByteSize ≤ s.utf8ByteSize := by
  unfold extractTrimmed
  dsimp only
  split
  · simp
  · exact extract_utf8ByteSize_le s _ _

theorem extractTrimmed_utf8ByteSize_lt_of_lo_pos (s : String) (lo hi : Nat)
    (hlo : 0 < lo) (hs : 0 < s.utf8ByteSize) :
    (extractTrimmed s lo hi).utf8ByteSize < s.utf8ByteSize := by
  unfold extractTrimmed
  dsimp only
  split
  · simpa using hs
  · have hlo' := (trimAsciiLeft_bounds s (min hi s.utf8ByteSize) lo).1
    exact extract_utf8ByteSize_lt_of_pos s _ _ (by dsimp; omega) hs

theorem extractTrimmed_utf8ByteSize_lt_of_hi_valid (s : String) (lo hi : Nat)
    (hlo : (⟨lo⟩ : String.Pos.Raw).IsValid s) (hhi : (⟨hi⟩ : String.Pos.Raw).IsValid s)
    (hlt : hi < s.utf8ByteSize) :
    (extractTrimmed s lo hi).utf8ByteSize < s.utf8ByteSize := by
  unfold extractTrimmed
  dsimp only
  have hmin : min hi s.utf8ByteSize = hi := Nat.min_eq_left (Nat.le_of_lt hlt)
  simp only [hmin]
  split
  · simp; omega
  · rename_i hge
    have hloV := trimAsciiLeft_isValid s hi lo hlo
    have hhiV := trimAsciiRight_isValid s (trimAsciiLeft s hi lo) hi hhi
    have hhiLe : trimAsciiRight s (trimAsciiLeft s hi lo) hi ≤ hi := by
      by_cases hle : trimAsciiLeft s hi lo ≤ hi
      · exact (trimAsciiRight_bounds s (trimAsciiLeft s hi lo) hi hle (Nat.le_of_lt hlt)).2
      · unfold trimAsciiRight
        have hnot : ¬ (trimAsciiLeft s hi lo < hi ∧ hi ≤ s.utf8ByteSize) := by omega
        simp [hnot]
    exact extract_utf8ByteSize_lt_of_end_valid s _ _ hloV hhiV (by dsimp; omega)

theorem extractTrimmed_utf8ByteSize_le_sub (s : String) (lo hi : Nat)
    (hlo : (⟨lo⟩ : String.Pos.Raw).IsValid s) (hhi : (⟨hi⟩ : String.Pos.Raw).IsValid s) :
    (extractTrimmed s lo hi).utf8ByteSize ≤ hi - lo := by
  unfold extractTrimmed
  dsimp only
  have hhi_le : hi ≤ s.utf8ByteSize := by
    have := hhi.le_rawEndPos
    simpa [String.Pos.Raw.le_iff, String.rawEndPos] using this
  have hmin : min hi s.utf8ByteSize = hi := Nat.min_eq_left hhi_le
  simp only [hmin]
  split
  · simp
  · rename_i hge
    have hloV := trimAsciiLeft_isValid s hi lo hlo
    have hhiV := trimAsciiRight_isValid s (trimAsciiLeft s hi lo) hi hhi
    have hloB := trimAsciiLeft_bounds s hi lo
    have hhiLe : trimAsciiRight s (trimAsciiLeft s hi lo) hi ≤ hi := by
      by_cases hle : trimAsciiLeft s hi lo ≤ hi
      · exact (trimAsciiRight_bounds s (trimAsciiLeft s hi lo) hi hle hhi_le).2
      · unfold trimAsciiRight
        have hnot : ¬ (trimAsciiLeft s hi lo < hi ∧ hi ≤ s.utf8ByteSize) := by omega
        simp [hnot]
    rw [extract_utf8ByteSize_eq_of_isValid s _ _ hloV hhiV (by dsimp; omega)]
    have hlo1 := hloB.1
    dsimp only
    omega

private theorem bytesMatchAtLowGo_spec (hayLow : String) (pos : Nat) (needleLow : String)
    (hfit : pos + needleLow.utf8ByteSize ≤ hayLow.utf8ByteSize) (j : Nat)
    (hmatch : bytesMatchAtLowGo hayLow pos needleLow hfit j = true) :
    ∀ k, j ≤ k → (hk : k < needleLow.utf8ByteSize) →
      hayLow.toByteArray[pos + k]'(by rw [String.size_toByteArray]; omega) =
      needleLow.toByteArray[k]'(by rw [String.size_toByteArray]; exact hk) := by
  unfold bytesMatchAtLowGo at hmatch
  split at hmatch
  · rename_i hj
    dsimp only at hmatch
    split at hmatch
    · rename_i heq
      intro k hjk hk
      by_cases hkj : k = j
      · subst hkj
        simpa [String.getUTF8Byte, beq_iff_eq] using heq
      · exact bytesMatchAtLowGo_spec hayLow pos needleLow hfit (j + 1) hmatch k (by omega) hk
    · cases hmatch
  · rename_i hj
    intro k hjk hk
    omega
termination_by needleLow.utf8ByteSize - j

/-- Soundness of `bytesMatchAtLow`: matching a non-empty valid UTF-8 `needleLow` at
byte offset `pos` implies `pos + needleLow.utf8ByteSize ≤ hayLow.utf8ByteSize` and
that both `pos` and `pos + needleLow.utf8ByteSize` are valid UTF-8 boundaries in `hayLow`. -/
theorem bytesMatchAtLow_sound (hayLow : String) (pos : Nat) (needleLow : String)
    (hmatch : bytesMatchAtLow hayLow pos needleLow = true) :
    pos + needleLow.utf8ByteSize ≤ hayLow.utf8ByteSize ∧
    (0 < needleLow.utf8ByteSize →
      (⟨pos⟩ : String.Pos.Raw).IsValid hayLow ∧
      (⟨pos + needleLow.utf8ByteSize⟩ : String.Pos.Raw).IsValid hayLow) := by
  unfold bytesMatchAtLow at hmatch
  split at hmatch
  · cases hmatch
  · rename_i hnotgt
    have hfit : pos + needleLow.utf8ByteSize ≤ hayLow.utf8ByteSize := by omega
    refine ⟨hfit, fun hpos => ?_⟩
    have hbytes := bytesMatchAtLowGo_spec hayLow pos needleLow hfit 0 hmatch
    have hstart : (⟨pos⟩ : String.Pos.Raw).IsValid hayLow := by
      have h0valid : (0 : String.Pos.Raw).IsValid needleLow := String.Pos.Raw.isValid_zero
      rw [String.Pos.Raw.isValid_iff_isUTF8FirstByte] at h0valid ⊢
      rcases h0valid with h0end | ⟨h0lt, h0first⟩
      · exfalso
        have := congrArg String.Pos.Raw.byteIdx h0end
        simp [String.rawEndPos] at this
        omega
      · right
        refine ⟨by simp [String.Pos.Raw.lt_iff, String.rawEndPos]; omega, ?_⟩
        have hb0 := hbytes 0 (Nat.le_refl 0) hpos
        simpa [String.getUTF8Byte, Nat.add_zero] using hb0 ▸ h0first
    refine ⟨hstart, ?_⟩
    rw [String.Pos.Raw.isValid_iff_isValidUTF8_extract_zero] at hstart ⊢
    refine ⟨by simp [String.Pos.Raw.le_iff, String.rawEndPos]; omega, ?_⟩
    rw [ByteArray.extract_eq_extract_append_extract pos (Nat.zero_le pos) (Nat.le_add_right pos _)]
    apply ByteArray.IsValidUTF8.append hstart.2
    have heq : hayLow.toByteArray.extract pos (pos + needleLow.utf8ByteSize) = needleLow.toByteArray := by
      apply ByteArray.ext
      apply Array.ext
      · change (hayLow.toByteArray.extract pos (pos + needleLow.utf8ByteSize)).size = needleLow.toByteArray.size
        rw [ByteArray.size_extract, String.size_toByteArray, String.size_toByteArray]; omega
      · intro k hk1 hk2
        have hkl : k < needleLow.utf8ByteSize := by
          simpa [String.size_toByteArray] using hk2
        change (hayLow.toByteArray.extract pos (pos + needleLow.utf8ByteSize))[k] = needleLow.toByteArray[k]
        rw [ByteArray.getElem_extract]
        exact hbytes k (Nat.zero_le k) hkl
    rw [heq]
    exact needleLow.isValidUTF8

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
deriving Inhabited, BEq

namespace LowerSlice

/-- Fundamental `LowerSlice` invariant: `low` is the ASCII-lowercased copy of `orig`. -/
def Valid (sl : LowerSlice) : Prop :=
  sl.low = OracleNorm.lowerAscii sl.orig

@[inline] def of (s : String) : LowerSlice :=
  { orig := s, low := lowerAscii s }

@[inline] def ofClean (s : String) : LowerSlice :=
  of (cleanClause s)

theorem of_valid (s : String) : (LowerSlice.of s).Valid := rfl

theorem ofClean_valid (s : String) : (LowerSlice.ofClean s).Valid := rfl

theorem Valid.utf8ByteSize_eq {sl : LowerSlice} (h : sl.Valid) :
    sl.orig.utf8ByteSize = sl.low.utf8ByteSize := by
  rw [h, OracleNorm.lowerAscii_utf8ByteSize]

theorem Valid.isValid_iff {sl : LowerSlice} (h : sl.Valid) (p : String.Pos.Raw) :
    p.IsValid sl.low ↔ p.IsValid sl.orig := by
  rw [h, OracleNorm.lowerAscii_isValid]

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

/-- Proof-carrying variant of `dropPrefixLow?` parameterized by `sl.Valid`. -/
@[inline] def dropPrefixLowValid? (sl : LowerSlice) (_h : sl.Valid) (pfxLow : String) : Option String :=
  sl.dropPrefixLow? pfxLow

@[inline] def dropSuffixLow? (sl : LowerSlice) (sfxLow : String) : Option String :=
  if sl.endsWithLow sfxLow then
    some (extractTrimmed sl.orig 0 (sl.orig.utf8ByteSize - sfxLow.utf8ByteSize))
  else none

/-- Proof-carrying variant of `dropSuffixLow?` parameterized by `sl.Valid`. -/
@[inline] def dropSuffixLowValid? (sl : LowerSlice) (_h : sl.Valid) (sfxLow : String) : Option String :=
  sl.dropSuffixLow? sfxLow

private def findFirstLowIdx (low sepLow : String) (skipQuotes : Bool) (limit i : Nat) (inQuote : Bool) :
    Option Nat :=
  if hlim : i < limit then
    if h : i < low.utf8ByteSize then
      have hs : (⟨i⟩ : String.Pos.Raw) < low.rawEndPos := by
        simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact h
      let b := low.getUTF8Byte ⟨i⟩ hs
      if skipQuotes && b == 34 then
        findFirstLowIdx low sepLow skipQuotes limit (i + 1) (!inQuote)
      else if !inQuote && bytesMatchAtLow low i sepLow then
        some i
      else
        findFirstLowIdx low sepLow skipQuotes limit (i + 1) inQuote
    else none
  else none
termination_by limit - i

/-- Split `sl` on the first occurrence of already-lowercased `sepLow`.
When `skipQuotes` is `true`, occurrences inside `"..."` quotes are ignored. -/
def splitFirstLow? (sl : LowerSlice) (sepLow : String) (skipQuotes : Bool := true) :
    Option (String × String) :=
  let nSz := sepLow.utf8ByteSize
  let hSz := sl.low.utf8ByteSize
  if nSz == 0 || nSz > hSz then none
  else
    match findFirstLowIdx sl.low sepLow skipQuotes (hSz - nSz + 1) 0 false with
    | none => none
    | some idx =>
      some (extractTrimmed sl.orig 0 idx, extractTrimmed sl.orig (idx + nSz) sl.orig.utf8ByteSize)

/-- Proof-carrying variant of `splitFirstLow?` parameterized by `sl.Valid`. -/
@[inline] def splitFirstLowValid? (sl : LowerSlice) (_h : sl.Valid) (sepLow : String)
    (skipQuotes : Bool := true) : Option (String × String) :=
  sl.splitFirstLow? sepLow skipQuotes

private def findLastLowIdx (low sepLow : String) (skipQuotes : Bool) (limit i : Nat)
    (inQuote : Bool) (found? : Option Nat) : Option Nat :=
  if hlim : i < limit then
    if h : i < low.utf8ByteSize then
      have hs : (⟨i⟩ : String.Pos.Raw) < low.rawEndPos := by
        simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact h
      let b := low.getUTF8Byte ⟨i⟩ hs
      if skipQuotes && b == 34 then
        findLastLowIdx low sepLow skipQuotes limit (i + 1) (!inQuote) found?
      else if !inQuote && bytesMatchAtLow low i sepLow then
        findLastLowIdx low sepLow skipQuotes limit (i + 1) inQuote (some i)
      else
        findLastLowIdx low sepLow skipQuotes limit (i + 1) inQuote found?
    else found?
  else found?
termination_by limit - i

/-- Split `sl` on the last occurrence of already-lowercased `sepLow`.
When `skipQuotes` is `true`, occurrences inside `"..."` quotes are ignored. -/
def splitLastLow? (sl : LowerSlice) (sepLow : String) (skipQuotes : Bool := true) :
    Option (String × String) :=
  let nSz := sepLow.utf8ByteSize
  let hSz := sl.low.utf8ByteSize
  if nSz == 0 || nSz > hSz then none
  else
    match findLastLowIdx sl.low sepLow skipQuotes (hSz - nSz + 1) 0 false none with
    | none => none
    | some idx =>
      some (extractTrimmed sl.orig 0 idx, extractTrimmed sl.orig (idx + nSz) sl.orig.utf8ByteSize)

/-- Proof-carrying variant of `splitLastLow?` parameterized by `sl.Valid`. -/
@[inline] def splitLastLowValid? (sl : LowerSlice) (_h : sl.Valid) (sepLow : String)
    (skipQuotes : Bool := true) : Option (String × String) :=
  sl.splitLastLow? sepLow skipQuotes

private def nextParenDepth (depth : Nat) (b : UInt8) : Nat :=
  if b == 40 then depth + 1
  else if b == 41 then if depth == 0 then 0 else depth - 1
  else depth

private def findTopLevelParenLowIdx (low sepLow : String) (limit i depth : Nat) : Option Nat :=
  if hlim : i < limit then
    if h : i < low.utf8ByteSize then
      have hs : (⟨i⟩ : String.Pos.Raw) < low.rawEndPos := by
        simp [String.Pos.Raw.lt_iff, String.rawEndPos]; exact h
      let depth' := nextParenDepth depth (low.getUTF8Byte ⟨i⟩ hs)
      if depth' == 0 && bytesMatchAtLow low i sepLow then
        some i
      else
        findTopLevelParenLowIdx low sepLow limit (i + 1) depth'
    else none
  else none
termination_by limit - i

/-- Split `sl` on the first occurrence of already-lowercased `sepLow` at parenthesis depth 0. -/
def splitTopLevelParenLow? (sl : LowerSlice) (sepLow : String) : Option (String × String) :=
  let nSz := sepLow.utf8ByteSize
  let hSz := sl.low.utf8ByteSize
  if nSz == 0 || nSz > hSz then none
  else
    match findTopLevelParenLowIdx sl.low sepLow (hSz - nSz + 1) 0 0 with
    | none => none
    | some idx =>
      some (extractTrimmed sl.orig 0 idx, extractTrimmed sl.orig (idx + nSz) sl.orig.utf8ByteSize)

/-- Proof-carrying variant of `splitTopLevelParenLow?` parameterized by `sl.Valid`. -/
@[inline] def splitTopLevelParenLowValid? (sl : LowerSlice) (_h : sl.Valid) (sepLow : String) :
    Option (String × String) :=
  sl.splitTopLevelParenLow? sepLow

/-! ### Tier-A Slicing Byte-Safety & Strict Size-Decrease Post-Conditions -/

private theorem findFirstLowIdx_sound (low sepLow : String) (skipQuotes : Bool)
    (limit i : Nat) (inQuote : Bool) (idx : Nat)
    (h : findFirstLowIdx low sepLow skipQuotes limit i inQuote = some idx) :
    bytesMatchAtLow low idx sepLow = true := by
  unfold findFirstLowIdx at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · exact findFirstLowIdx_sound low sepLow skipQuotes limit (i + 1) (!inQuote) idx h
      · split at h
        · rename_i hm
          simp only [Option.some.injEq] at h
          subst h
          exact (Bool.and_eq_true _ _ |>.mp hm).2
        · exact findFirstLowIdx_sound low sepLow skipQuotes limit (i + 1) inQuote idx h
    · cases h
  · cases h
termination_by limit - i

private theorem findLastLowIdx_sound (low sepLow : String) (skipQuotes : Bool)
    (limit i : Nat) (inQuote : Bool) (found? : Option Nat) (idx : Nat)
    (hinv : ∀ k, found? = some k → bytesMatchAtLow low k sepLow = true)
    (h : findLastLowIdx low sepLow skipQuotes limit i inQuote found? = some idx) :
    bytesMatchAtLow low idx sepLow = true := by
  unfold findLastLowIdx at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · exact findLastLowIdx_sound low sepLow skipQuotes limit (i + 1) (!inQuote) found? idx hinv h
      · split at h
        · rename_i hm
          exact findLastLowIdx_sound low sepLow skipQuotes limit (i + 1) inQuote (some i) idx
            (fun k hk => by simp at hk; subst hk; exact (Bool.and_eq_true _ _ |>.mp hm).2) h
        · exact findLastLowIdx_sound low sepLow skipQuotes limit (i + 1) inQuote found? idx hinv h
    · exact hinv idx h
  · exact hinv idx h
termination_by limit - i

private theorem findTopLevelParenLowIdx_sound (low sepLow : String)
    (limit i depth idx : Nat)
    (h : findTopLevelParenLowIdx low sepLow limit i depth = some idx) :
    bytesMatchAtLow low idx sepLow = true := by
  unfold findTopLevelParenLowIdx at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · rename_i hm
        simp only [Option.some.injEq] at h
        subst h
        exact (Bool.and_eq_true _ _ |>.mp hm).2
      · exact findTopLevelParenLowIdx_sound low sepLow limit (i + 1) _ idx h
    · cases h
  · cases h
termination_by limit - i

theorem dropPrefixLow?_utf8ByteSize_lt {sl : LowerSlice} (h : sl.Valid) {pfxLow rest : String}
    (hpfx : 0 < pfxLow.utf8ByteSize) (hres : sl.dropPrefixLow? pfxLow = some rest) :
    rest.utf8ByteSize < sl.orig.utf8ByteSize := by
  unfold dropPrefixLow? startsWithLow at hres
  split at hres
  · rename_i hmatch
    simp only [Option.some.injEq] at hres
    subst hres
    have ⟨hfit, _⟩ := bytesMatchAtLow_sound sl.low 0 pfxLow hmatch
    have hsz := h.utf8ByteSize_eq
    exact extractTrimmed_utf8ByteSize_lt_of_lo_pos sl.orig pfxLow.utf8ByteSize sl.orig.utf8ByteSize
      hpfx (by omega)
  · cases hres

theorem dropPrefixLowValid?_utf8ByteSize_lt {sl : LowerSlice} (h : sl.Valid) {pfxLow rest : String}
    (hpfx : 0 < pfxLow.utf8ByteSize) (hres : sl.dropPrefixLowValid? h pfxLow = some rest) :
    rest.utf8ByteSize < sl.orig.utf8ByteSize :=
  dropPrefixLow?_utf8ByteSize_lt h hpfx hres

theorem dropSuffixLow?_utf8ByteSize_lt {sl : LowerSlice} (h : sl.Valid) {sfxLow rest : String}
    (hsfx : 0 < sfxLow.utf8ByteSize) (hres : sl.dropSuffixLow? sfxLow = some rest) :
    rest.utf8ByteSize < sl.orig.utf8ByteSize := by
  unfold dropSuffixLow? endsWithLow at hres
  dsimp only at hres
  split at hres
  · rename_i hcond
    simp only [Option.some.injEq] at hres
    subst hres
    have ⟨hle, hmatch⟩ := Bool.and_eq_true _ _ |>.mp hcond
    have hle' : sfxLow.utf8ByteSize ≤ sl.low.utf8ByteSize := by simpa using hle
    have ⟨_, hv⟩ := bytesMatchAtLow_sound sl.low (sl.low.utf8ByteSize - sfxLow.utf8ByteSize) sfxLow hmatch
    have hvStart := (h.isValid_iff _).mp (hv hsfx).1
    have hsz := h.utf8ByteSize_eq
    rw [← hsz] at hvStart
    exact extractTrimmed_utf8ByteSize_lt_of_hi_valid sl.orig 0
      (sl.orig.utf8ByteSize - sfxLow.utf8ByteSize) String.Pos.Raw.isValid_zero hvStart (by omega)
  · cases hres

theorem dropSuffixLowValid?_utf8ByteSize_lt {sl : LowerSlice} (h : sl.Valid) {sfxLow rest : String}
    (hsfx : 0 < sfxLow.utf8ByteSize) (hres : sl.dropSuffixLowValid? h sfxLow = some rest) :
    rest.utf8ByteSize < sl.orig.utf8ByteSize :=
  dropSuffixLow?_utf8ByteSize_lt h hsfx hres

private theorem splitAtMatch_utf8ByteSize_lt {sl : LowerSlice} (h : sl.Valid)
    {sepLow : String} {idx : Nat}
    (hsep : 0 < sepLow.utf8ByteSize) (hmatch : bytesMatchAtLow sl.low idx sepLow = true) :
    (extractTrimmed sl.orig 0 idx).utf8ByteSize < sl.orig.utf8ByteSize ∧
    (extractTrimmed sl.orig (idx + sepLow.utf8ByteSize) sl.orig.utf8ByteSize).utf8ByteSize < sl.orig.utf8ByteSize := by
  have ⟨hfit, hv⟩ := bytesMatchAtLow_sound sl.low idx sepLow hmatch
  have hvStart := (h.isValid_iff _).mp (hv hsep).1
  have hsz := h.utf8ByteSize_eq
  refine ⟨?_, ?_⟩
  · exact extractTrimmed_utf8ByteSize_lt_of_hi_valid sl.orig 0 idx
      String.Pos.Raw.isValid_zero hvStart (by omega)
  · exact extractTrimmed_utf8ByteSize_lt_of_lo_pos sl.orig
      (idx + sepLow.utf8ByteSize) sl.orig.utf8ByteSize (by omega) (by omega)

theorem splitFirstLow?_utf8ByteSize_lt {sl : LowerSlice} (h : sl.Valid)
    {sepLow : String} {skipQuotes : Bool} {lhs rhs : String}
    (hres : sl.splitFirstLow? sepLow skipQuotes = some (lhs, rhs)) :
    lhs.utf8ByteSize < sl.orig.utf8ByteSize ∧ rhs.utf8ByteSize < sl.orig.utf8ByteSize := by
  unfold splitFirstLow? at hres
  dsimp only at hres
  split at hres
  · cases hres
  · rename_i hok
    have hsep : 0 < sepLow.utf8ByteSize := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hok
      omega
    cases hfind : findFirstLowIdx sl.low sepLow skipQuotes (sl.low.utf8ByteSize - sepLow.utf8ByteSize + 1) 0 false with
    | none => rw [hfind] at hres; cases hres
    | some idx =>
      rw [hfind] at hres
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl⟩
      exact splitAtMatch_utf8ByteSize_lt h hsep (findFirstLowIdx_sound _ _ _ _ _ _ _ hfind)

theorem splitFirstLowValid?_utf8ByteSize_lt {sl : LowerSlice} (h : sl.Valid)
    {sepLow : String} {skipQuotes : Bool} {lhs rhs : String}
    (hres : sl.splitFirstLowValid? h sepLow skipQuotes = some (lhs, rhs)) :
    lhs.utf8ByteSize < sl.orig.utf8ByteSize ∧ rhs.utf8ByteSize < sl.orig.utf8ByteSize :=
  splitFirstLow?_utf8ByteSize_lt h hres

theorem splitLastLow?_utf8ByteSize_lt {sl : LowerSlice} (h : sl.Valid)
    {sepLow : String} {skipQuotes : Bool} {lhs rhs : String}
    (hres : sl.splitLastLow? sepLow skipQuotes = some (lhs, rhs)) :
    lhs.utf8ByteSize < sl.orig.utf8ByteSize ∧ rhs.utf8ByteSize < sl.orig.utf8ByteSize := by
  unfold splitLastLow? at hres
  dsimp only at hres
  split at hres
  · cases hres
  · rename_i hok
    have hsep : 0 < sepLow.utf8ByteSize := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hok
      omega
    cases hfind : findLastLowIdx sl.low sepLow skipQuotes (sl.low.utf8ByteSize - sepLow.utf8ByteSize + 1) 0 false none with
    | none => rw [hfind] at hres; cases hres
    | some idx =>
      rw [hfind] at hres
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl⟩
      exact splitAtMatch_utf8ByteSize_lt h hsep
        (findLastLowIdx_sound _ _ _ _ _ _ _ _ (fun _ hk => by cases hk) hfind)

theorem splitLastLowValid?_utf8ByteSize_lt {sl : LowerSlice} (h : sl.Valid)
    {sepLow : String} {skipQuotes : Bool} {lhs rhs : String}
    (hres : sl.splitLastLowValid? h sepLow skipQuotes = some (lhs, rhs)) :
    lhs.utf8ByteSize < sl.orig.utf8ByteSize ∧ rhs.utf8ByteSize < sl.orig.utf8ByteSize :=
  splitLastLow?_utf8ByteSize_lt h hres

theorem splitTopLevelParenLow?_utf8ByteSize_lt {sl : LowerSlice} (h : sl.Valid)
    {sepLow lhs rhs : String}
    (hres : sl.splitTopLevelParenLow? sepLow = some (lhs, rhs)) :
    lhs.utf8ByteSize < sl.orig.utf8ByteSize ∧ rhs.utf8ByteSize < sl.orig.utf8ByteSize := by
  unfold splitTopLevelParenLow? at hres
  dsimp only at hres
  split at hres
  · cases hres
  · rename_i hok
    have hsep : 0 < sepLow.utf8ByteSize := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hok
      omega
    cases hfind : findTopLevelParenLowIdx sl.low sepLow (sl.low.utf8ByteSize - sepLow.utf8ByteSize + 1) 0 0 with
    | none => rw [hfind] at hres; cases hres
    | some idx =>
      rw [hfind] at hres
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl⟩
      exact splitAtMatch_utf8ByteSize_lt h hsep (findTopLevelParenLowIdx_sound _ _ _ _ _ _ hfind)

theorem splitTopLevelParenLowValid?_utf8ByteSize_lt {sl : LowerSlice} (h : sl.Valid)
    {sepLow lhs rhs : String}
    (hres : sl.splitTopLevelParenLowValid? h sepLow = some (lhs, rhs)) :
    lhs.utf8ByteSize < sl.orig.utf8ByteSize ∧ rhs.utf8ByteSize < sl.orig.utf8ByteSize :=
  splitTopLevelParenLow?_utf8ByteSize_lt h hres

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
  | "one hundred" | "a hundred" => some 100
  | s =>
    if !s.isEmpty && s.all Char.isDigit then s.toNat?
    else if s.contains ',' && s.all (fun c => c.isDigit || c == ',') then
      match s.splitOn "," with
      | head :: rest =>
        if !rest.isEmpty && !head.isEmpty && head.length ≤ 3 && rest.all (fun g => g.length == 3) then
          (String.join (head :: rest)).toNat?
        else none
      | [] => none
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
  | "eleventh" | "11th" => some 11
  | "twelfth" | "12th" => some 12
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
          | some b =>
            if 97 ≤ b && b ≤ 122 then
              let innerLow := (String.Pos.Raw.extract s ⟨i + 1⟩ ⟨j - 1⟩).map Char.toLower
              !(innerLow.contains "energy counter")
            else false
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
    else if (line.splitOn " - ").length > 1 then line.splitOn " - "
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
  | "this enchantment" | "this land" | "this planeswalker" | "this equipment" | "this fortification"
  | "this vehicle" | "this spacecraft" | "this aura" | "this card" | "this spell"
  | "this saga" | "this case" | "this class" | "this room" | "this token" | "this tokens" | "this emblem"
  | "this battle" | "this siege" => true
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
        rest.toNat?.map fun n => if isNeg then -(Int.ofNat n) else Int.ofNat n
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
