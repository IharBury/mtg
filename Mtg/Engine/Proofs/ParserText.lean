import Mtg.Engine.Card.ParseOracle
import Mtg.Engine.Card.CardRepr

/-!
# Oracle Parser Scanning, Frame-Splitting & Discourse-Binding Proofs (`Mtg.Engine.Proofs.ParserText`)

Non-precompiled Tier-B kernel-checked post-condition theorem suite for:
- `Mtg.Engine.Card.OracleNorm` & `Mtg.Engine.Card.Parser.TextScan` (`LowerSlice`,
  `trimAsciiLeft`/`trimAsciiRight`/`trimCleanRight`, `extractTrimmed`, and slicing
  bounds/strict-decrease contracts)
- `Mtg.Engine.Card.Parser.FrameSplit` (`parseModifier_renderModifier`,
  `readNatPrefix_shorter`, `parseManaSymbol_shorter`)
- `Mtg.Engine.Card.Parser.DiscourseBind` (`pushTargetSlot_result`, `allocVar_fresh`,
  `allocLoopVar_fresh`, `flattenInstrSeq_flatten`)
- `Mtg.Engine.Card.ParseOracle` (`parseOracleCard_ok_modellingError_none`) and
  `Mtg.Engine.Card.CardRepr` (`oracleRoundtripDiff_none_iff`)
-/

namespace Mtg.Engine

/-! ### `LowerSlice` & `TextScan` Contracts -/

namespace Parser

namespace LowerSlice

theorem of_utf8ByteSize_eq (s : String) :
    (LowerSlice.of s).orig.utf8ByteSize = (LowerSlice.of s).low.utf8ByteSize :=
  (LowerSlice.of_valid s).utf8ByteSize_eq

theorem ofClean_utf8ByteSize_eq (s : String) :
    (LowerSlice.ofClean s).orig.utf8ByteSize = (LowerSlice.ofClean s).low.utf8ByteSize :=
  (LowerSlice.ofClean_valid s).utf8ByteSize_eq

theorem dropPrefixLow?_utf8ByteSize_le {sl : LowerSlice} {pfxLow rest : String}
    (hres : sl.dropPrefixLow? pfxLow = some rest) :
    rest.utf8ByteSize ≤ sl.orig.utf8ByteSize := by
  unfold dropPrefixLow? at hres
  split at hres
  · simp only [Option.some.injEq] at hres
    subst hres
    exact extractTrimmed_utf8ByteSize_le sl.orig pfxLow.utf8ByteSize sl.orig.utf8ByteSize
  · cases hres

theorem dropSuffixLow?_utf8ByteSize_le {sl : LowerSlice} {sfxLow rest : String}
    (hres : sl.dropSuffixLow? sfxLow = some rest) :
    rest.utf8ByteSize ≤ sl.orig.utf8ByteSize := by
  unfold dropSuffixLow? at hres
  split at hres
  · simp only [Option.some.injEq] at hres
    subst hres
    exact extractTrimmed_utf8ByteSize_le sl.orig 0 (sl.orig.utf8ByteSize - sfxLow.utf8ByteSize)
  · cases hres

end LowerSlice

/-! ### `FrameSplit` Contracts -/

private theorem trimAscii_copy_length_le (s : String) :
    s.trimAscii.copy.length ≤ s.length := by
  have h1 : (s.takeWhile Char.isWhitespace).copy ++ (s.dropWhile Char.isWhitespace).copy = s :=
    String.takeWhile_append_dropWhile
  have hlen1 : (s.dropWhile Char.isWhitespace).copy.length ≤ s.length := by
    have := congrArg String.length h1
    simp only [String.length_append] at this
    omega
  have h2 : ((s.toSlice.dropWhile Char.isWhitespace).dropEndWhile Char.isWhitespace).copy ++
      ((s.toSlice.dropWhile Char.isWhitespace).takeEndWhile Char.isWhitespace).copy =
      (s.toSlice.dropWhile Char.isWhitespace).copy :=
    String.Slice.dropEndWhile_append_takeEndWhile
  have hlen2 : ((s.toSlice.dropWhile Char.isWhitespace).dropEndWhile Char.isWhitespace).copy.length ≤
      (s.toSlice.dropWhile Char.isWhitespace).copy.length := by
    have := congrArg String.length h2
    simp only [String.length_append] at this
    omega
  change ((s.toSlice.dropWhile Char.isWhitespace).dropEndWhile Char.isWhitespace).copy.length ≤ s.length
  have hdrop : (s.toSlice.dropWhile Char.isWhitespace).copy = (s.dropWhile Char.isWhitespace).copy := by
    rw [String.dropWhile_toSlice]
  rw [hdrop] at hlen2
  omega

private theorem slice_trimAscii_copy (sl : String.Slice) :
    sl.trimAscii.copy = sl.copy.trimAscii.copy := by
  unfold String.trimAscii String.Slice.trimAscii
    String.Slice.trimAsciiStart String.Slice.trimAsciiEnd
  rw [String.dropWhile_toSlice]
  exact (String.Slice.dropEndWhile_congr String.Slice.dropWhile_copy).symm

private theorem trimAscii_copy_eq_self_of_no_ws (s : String)
    (hno : ∀ c ∈ s.toList, c.isWhitespace = false) :
    s.trimAscii.copy = s := by
  have hstart : s.startsWith Char.isWhitespace = false := by
    rw [String.startsWith_bool_eq_head?]
    cases hl : s.toList with
    | nil => rfl
    | cons c rest =>
      simp [hno c (by rw [hl]; exact List.mem_cons_self)]
  have hend : s.toSlice.endsWith Char.isWhitespace = false := by
    rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]
    cases hl : s.toList.getLast? with
    | none => rfl
    | some c =>
      simp [hno c (List.mem_of_getLast? hl)]
  change (s.toSlice.trimAsciiStart.trimAsciiEnd).copy = s
  unfold String.Slice.trimAsciiStart String.Slice.trimAsciiEnd
  rw [String.dropWhile_toSlice, String.dropWhile_eq_toSlice hstart,
      String.Slice.dropEndWhile_eq_self hend, String.copy_toSlice]

private theorem digit_not_ws {c : Char} (hd : c.isDigit = true) : c.isWhitespace = false := by
  unfold Char.isDigit at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  have h1 : c.val.toNat ≥ 48 := hd.1
  have hc1 : c ≠ ' ' := fun h => by subst h; simp at h1
  have hc2 : c ≠ '\t' := fun h => by subst h; simp at h1
  have hc3 : c ≠ '\r' := fun h => by subst h; simp at h1
  have hc4 : c ≠ '\n' := fun h => by subst h; simp at h1
  simp [Char.isWhitespace, hc1, hc2, hc3, hc4]

private theorem digit_ne_underscore {c : Char} (hd : c.isDigit = true) : c ≠ '_' := by
  intro h; subst h; cases hd

private theorem isNat_list_digits (cs : List Char) (init : Bool)
    (hdig : ∀ c ∈ cs, c.isDigit = true) :
    (Id.run do
      let mut lastWasDigit := init
      for c in cs do
        if c = '_' then
          if !lastWasDigit then
            return false
          lastWasDigit := false
        else if c.isDigit then
          lastWasDigit := true
        else
          return false
      return lastWasDigit) = (if cs.isEmpty then init else true) := by
  induction cs generalizing init with
  | nil => rfl
  | cons c rest ih =>
    have hc : c.isDigit = true := hdig c List.mem_cons_self
    have hne : c ≠ '_' := digit_ne_underscore hc
    have hrest : ∀ x ∈ rest, x.isDigit = true := fun x hx => hdig x (List.mem_cons_of_mem _ hx)
    simp only [Id.run, bind, pure, List.forIn_cons, hne, ↓reduceIte, hc]
    have hrec := ih true hrest
    cases rest with
    | nil => rfl
    | cons _ _ => exact hrec

private theorem nat_repr_isNat (n : Nat) : n.repr.toSlice.isNat = true := by
  simp only [String.Slice.isNat, String.Slice.forIn_eq_forIn_toList, String.copy_toSlice]
  have hdig : ∀ c ∈ n.repr.toList, c.isDigit = true := by
    intro c hc
    rw [Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc
  have hne : n.repr.toList ≠ [] := by
    rw [Nat.toList_repr]
    exact Nat.toDigits_ne_nil
  have hres := isNat_list_digits n.repr.toList false hdig
  rw [hres]
  cases hl : n.repr.toList with
  | nil => exact False.elim (hne hl)
  | cons _ _ => rfl

private theorem foldl_digit_eq_ofDigitChars (cs : List Char) (acc : Nat)
    (hdig : ∀ c ∈ cs, c.isDigit = true) :
    cs.foldl (fun n c => if c = '_' then n else n * 10 + (c.toNat - '0'.toNat)) acc =
      Nat.ofDigitChars 10 cs acc := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c rest ih =>
    have hc : c.isDigit = true := hdig c List.mem_cons_self
    have hne : c ≠ '_' := digit_ne_underscore hc
    simp only [List.foldl_cons, hne, ↓reduceIte, Nat.ofDigitChars, Nat.mul_comm acc 10]
    exact ih _ (fun x hx => hdig x (List.mem_cons_of_mem _ hx))

private theorem nat_repr_toNat? (n : Nat) : n.repr.toNat? = some n := by
  unfold String.toNat? String.Slice.toNat?
  rw [nat_repr_isNat n]
  simp only [↓reduceIte, Option.some.injEq]
  rw [String.Slice.foldl_eq_foldl_toList, String.copy_toSlice]
  rw [foldl_digit_eq_ofDigitChars n.repr.toList 0 (fun c hc => by
    rw [Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc)]
  rw [Nat.toList_repr, Nat.ofDigitChars_ten_toDigits]

private theorem string_all_isDigit_of_toList (s : String)
    (h : ∀ c ∈ s.toList, c.isDigit = true) : s.all Char.isDigit = true := by
  rw [String.all_bool_eq]
  exact List.all_eq_true.mpr h

private theorem string_startsWith_char (pfx : Char) (rest : String) (c : Char) :
    (String.singleton pfx ++ rest).startsWith (String.singleton c) = (pfx == c) := by
  by_cases hpc : pfx = c
  · subst hpc
    simp only [beq_self_eq_true]
    rw [String.startsWith_string_iff]
    exact ⟨rest.toList, by simp⟩
  · have hf : (pfx == c) = false := beq_false_of_ne hpc
    rw [hf]
    cases hs : (String.singleton pfx ++ rest).startsWith (String.singleton c) with
    | false => rfl
    | true =>
      exfalso
      rw [String.startsWith_string_iff] at hs
      rcases hs with ⟨t, ht⟩
      simp only [String.toList_append, String.toList_singleton, List.singleton_append,
        List.cons.injEq] at ht
      exact hpc ht.1.symm

private theorem drop_one_singleton_append (c : Char) (rest : String) :
    ((String.singleton c ++ rest).drop 1).copy = rest := by
  apply String.ext
  rw [String.toList_copy_drop, String.toList_append, String.toList_singleton,
      List.singleton_append, List.drop_succ_cons, List.drop_zero]

private theorem front_singleton_append (c : Char) (rest : String) :
    (String.singleton c ++ rest).front = c := by
  rw [String.front_eq, String.front?_eq, String.toList_append, String.toList_singleton]
  rfl

private theorem nat_repr_all_isDigit (n : Nat) : ∀ c ∈ n.repr.toList, c.isDigit = true := by
  intro c hc
  rw [Nat.toList_repr] at hc
  exact Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc

private theorem nat_repr_no_ws (n : Nat) : ∀ c ∈ n.repr.toList, c.isWhitespace = false :=
  fun _ hc => digit_not_ws (nat_repr_all_isDigit n _ hc)

theorem parseModifier_renderModifier (n : Int) :
    parseModifier (renderModifier n) = some n := by
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      have h0 : renderModifier (Int.ofNat 0) = "0" := rfl
      rw [h0]
      unfold parseModifier
      have htr : "0".trimAscii.copy = "0" :=
        trimAscii_copy_eq_self_of_no_ws "0" (by decide)
      simp [htr]
    | succ m =>
      have hrend : renderModifier (Int.ofNat (m + 1)) = "+" ++ (m + 1).repr := by
        unfold renderModifier
        have hpos : Int.ofNat (m + 1) > 0 := by
          rw [Int.ofNat_eq_natCast]; omega
        simp only [hpos, ↓reduceIte, Int.toString_eq_repr, Int.repr_eq_ite]
        have hle0 : (0 : Int) ≤ Int.ofNat (m + 1) := by
          rw [Int.ofNat_eq_natCast]; omega
        simp only [hle0, ↓reduceIte]
        rfl
      rw [hrend]
      have hplus : ("+" ++ (m + 1).repr) = String.singleton '+' ++ (m + 1).repr := rfl
      have htrim : ("+" ++ (m + 1).repr).trimAscii.copy = "+" ++ (m + 1).repr := by
        apply trimAscii_copy_eq_self_of_no_ws
        intro c hc
        rw [hplus, String.toList_append, String.toList_singleton, List.singleton_append] at hc
        rcases List.mem_cons.mp hc with rfl | htail
        · rfl
        · exact nat_repr_no_ws (m + 1) c htail
      have hne0 : ("+" ++ (m + 1).repr == "0") = false := by
        apply beq_false_of_ne
        intro h
        have hl := congrArg String.toList h
        rw [hplus, String.toList_append, String.toList_singleton] at hl
        simp at hl
      have hneEmp : ("+" ++ (m + 1).repr).isEmpty = false := by
        cases he : ("+" ++ (m + 1).repr).isEmpty with
        | false => rfl
        | true =>
          exfalso
          have h := String.isEmpty_iff.mp he
          have hl := congrArg String.toList h
          rw [hplus, String.toList_append, String.toList_singleton] at hl
          simp at hl
      have hstarts : ("+" ++ (m + 1).repr).startsWith "+" = true := by
        rw [hplus]; exact string_startsWith_char '+' (m + 1).repr '+'
      have hdrop : (("+" ++ (m + 1).repr).drop 1).trimAscii.copy = (m + 1).repr := by
        rw [hplus, slice_trimAscii_copy, drop_one_singleton_append '+' (m + 1).repr]
        exact trimAscii_copy_eq_self_of_no_ws _ (nat_repr_no_ws (m + 1))
      have hreprNe : (m + 1).repr.isEmpty = false := by
        cases he : (m + 1).repr.isEmpty with
        | false => rfl
        | true =>
          exfalso
          exact Nat.repr_ne_empty (String.isEmpty_iff.mp he)
      have hdig : (m + 1).repr.all Char.isDigit = true :=
        string_all_isDigit_of_toList _ (nat_repr_all_isDigit (m + 1))
      unfold parseModifier
      simp only [htrim, hne0, Bool.false_eq_true, ↓reduceIte, hneEmp, Bool.not_false,
        hstarts, Bool.true_or, Bool.and_self, hdrop, hreprNe, hdig, nat_repr_toNat?]
      rfl
  | negSucc m =>
    have hrend : renderModifier (Int.negSucc m) = "-" ++ (m + 1).repr := by
      unfold renderModifier
      have hnotpos : ¬ (Int.negSucc m > 0) := by omega
      simp only [hnotpos, ↓reduceIte, Int.toString_eq_repr, Int.repr_eq_ite]
      have hnotle : ¬ (0 ≤ Int.negSucc m) := by omega
      simp only [hnotle, ↓reduceIte]
      have hneg : (-Int.negSucc m).toNat = m + 1 := by omega
      rw [hneg]
    rw [hrend]
    have hminus : ("-" ++ (m + 1).repr) = String.singleton '-' ++ (m + 1).repr := rfl
    have htrim : ("-" ++ (m + 1).repr).trimAscii.copy = "-" ++ (m + 1).repr := by
      apply trimAscii_copy_eq_self_of_no_ws
      intro c hc
      rw [hminus, String.toList_append, String.toList_singleton, List.singleton_append] at hc
      rcases List.mem_cons.mp hc with rfl | htail
      · rfl
      · exact nat_repr_no_ws (m + 1) c htail
    have hne0 : ("-" ++ (m + 1).repr == "0") = false := by
      apply beq_false_of_ne
      intro h
      have hl := congrArg String.toList h
      rw [hminus, String.toList_append, String.toList_singleton] at hl
      simp at hl
    have hneEmp : ("-" ++ (m + 1).repr).isEmpty = false := by
      cases he : ("-" ++ (m + 1).repr).isEmpty with
      | false => rfl
      | true =>
        exfalso
        have h := String.isEmpty_iff.mp he
        have hl := congrArg String.toList h
        rw [hminus, String.toList_append, String.toList_singleton] at hl
        simp at hl
    have hstarts : ("-" ++ (m + 1).repr).startsWith "+" = false := by
      rw [hminus]; exact string_startsWith_char '-' (m + 1).repr '+'
    have hfront : ("-" ++ (m + 1).repr).front = '-' :=
      front_singleton_append '-' (m + 1).repr
    have hdrop : (("-" ++ (m + 1).repr).drop 1).trimAscii.copy = (m + 1).repr := by
      rw [hminus, slice_trimAscii_copy, drop_one_singleton_append '-' (m + 1).repr]
      exact trimAscii_copy_eq_self_of_no_ws _ (nat_repr_no_ws (m + 1))
    have hreprNe : (m + 1).repr.isEmpty = false := by
      cases he : (m + 1).repr.isEmpty with
      | false => rfl
      | true =>
        exfalso
        exact Nat.repr_ne_empty (String.isEmpty_iff.mp he)
    have hdig : (m + 1).repr.all Char.isDigit = true :=
      string_all_isDigit_of_toList _ (nat_repr_all_isDigit (m + 1))
    unfold parseModifier
    simp only [htrim, hne0, Bool.false_eq_true, ↓reduceIte, hneEmp, Bool.not_false,
      hstarts, hfront, isMinusSign, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self,
      hdrop, hreprNe, hdig, nat_repr_toNat?]
    rfl

private theorem readNatPrefix_go_shorter (cs rest : List Char) (acc n : Nat) (any : Bool)
    (h : readNatPrefix.go cs acc any = some (n, rest)) :
    if any then rest.length ≤ cs.length else rest.length < cs.length := by
  induction cs generalizing acc any with
  | nil =>
    cases any with
    | false => unfold readNatPrefix.go at h; cases h
    | true =>
      unfold readNatPrefix.go at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      simp
  | cons c tail ih =>
    unfold readNatPrefix.go at h
    split at h
    · have hrec := ih (acc * 10 + (c.toNat - '0'.toNat)) true h
      simp only [↓reduceIte] at hrec
      cases any <;> simp <;> omega
    · split at h
      · rename_i hany
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        simp [hany]
      · cases h

theorem readNatPrefix_shorter (cs rest : List Char) (n : Nat)
    (h : readNatPrefix cs = some (n, rest)) :
    rest.length < cs.length := by
  have := readNatPrefix_go_shorter cs rest 0 n false h
  simpa using this

private theorem intercalate_rbrace_append_pair (xs : List String) (u v : String) :
    String.intercalate "}" (xs ++ [u, v]) = String.intercalate "}" (xs ++ [u ++ "}" ++ v]) := by
  induction xs with
  | nil =>
    simp [String.intercalate_cons_cons, String.intercalate_singleton]
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, String.intercalate_cons_cons,
        String.intercalate_singleton, String.append_assoc]
    | cons y ys =>
      simp only [List.cons_append, String.intercalate_cons_cons] at ih ⊢
      rw [ih]

private theorem utf8Encode_size_cons (c : Char) (rest : List Char) :
    (c :: rest).utf8Encode.size = c.utf8Size + rest.utf8Encode.size := by
  rw [List.utf8Encode_cons, ByteArray.size_append, List.utf8Encode_singleton,
    List.size_toByteArray, String.length_utf8EncodeChar]

private def HasPos : List Char → String.Pos.Raw → String.Pos.Raw → Prop
  | [], cur, p => cur = p
  | c :: cs, cur, p => cur = p ∨ HasPos cs (cur + c) p

private theorem HasPos.zero (cs : List Char) : HasPos cs 0 0 := by
  cases cs <;> simp [HasPos]

private theorem HasPos.le {cs : List Char} {cur p : String.Pos.Raw} (h : HasPos cs cur p) :
    cur.byteIdx ≤ p.byteIdx := by
  induction cs generalizing cur with
  | nil =>
    simp only [HasPos] at h
    subst h; exact Nat.le_refl _
  | cons c rest ih =>
    rcases h with rfl | hrest
    · exact Nat.le_refl _
    · have h1 := ih hrest
      simp only [String.Pos.Raw.byteIdx_add_char] at h1
      omega

private theorem HasPos.le_end {cs : List Char} {cur p : String.Pos.Raw} (h : HasPos cs cur p) :
    p.byteIdx ≤ cur.byteIdx + cs.utf8Encode.size := by
  induction cs generalizing cur with
  | nil =>
    simp only [HasPos] at h
    subst h; simp
  | cons c rest ih =>
    rcases h with rfl | hrest
    · exact Nat.le_add_right _ _
    · have h1 := ih hrest
      rw [String.Pos.Raw.byteIdx_add_char] at h1
      rw [utf8Encode_size_cons]
      omega

private theorem HasPos.next {cs : List Char} {cur p : String.Pos.Raw} (hp : HasPos cs cur p)
    (hlt : p.byteIdx < cur.byteIdx + cs.utf8Encode.size) :
    HasPos cs cur (p + String.Pos.Raw.utf8GetAux cs cur p) := by
  induction cs generalizing cur with
  | nil =>
    simp only [HasPos] at hp
    subst hp
    simp at hlt
  | cons c rest ih =>
    rcases hp with rfl | hrest
    · simp only [String.Pos.Raw.utf8GetAux, ↓reduceIte]
      right
      cases rest <;> simp [HasPos]
    · have hle := hrest.le
      have hpos : 0 < c.utf8Size := Char.utf8Size_pos c
      have hne : cur ≠ p := by
        intro heq; subst heq
        rw [String.Pos.Raw.byteIdx_add_char] at hle
        omega
      simp only [String.Pos.Raw.utf8GetAux, hne, ↓reduceIte]
      right
      apply ih hrest
      rw [utf8Encode_size_cons] at hlt
      rw [String.Pos.Raw.byteIdx_add_char]
      omega

private theorem utf8GetAux_bounds {cs : List Char} {cur p : String.Pos.Raw}
    (hne : String.Pos.Raw.utf8GetAux cs cur p ≠ default) :
    cur.byteIdx ≤ p.byteIdx ∧ p.byteIdx < cur.byteIdx + cs.utf8Encode.size := by
  induction cs generalizing cur with
  | nil => exact False.elim (hne rfl)
  | cons c rest ih =>
    simp only [String.Pos.Raw.utf8GetAux] at hne
    split at hne
    · rename_i heq
      subst heq
      have hpos : 0 < c.utf8Size := Char.utf8Size_pos c
      rw [utf8Encode_size_cons]
      exact ⟨Nat.le_refl _, by omega⟩
    · have ⟨h1, h2⟩ := ih hne
      rw [String.Pos.Raw.byteIdx_add_char] at h1 h2
      rw [utf8Encode_size_cons]
      exact ⟨by omega, by omega⟩

private theorem go2_all (cs : List Char) (cur e : String.Pos.Raw)
    (he : cur.byteIdx + cs.utf8Encode.size ≤ e.byteIdx) :
    String.Pos.Raw.extract.go₂ cs cur e = cs := by
  induction cs generalizing cur with
  | nil => rfl
  | cons c rest ih =>
    have hpos : 0 < c.utf8Size := Char.utf8Size_pos c
    rw [utf8Encode_size_cons] at he
    have hne : cur ≠ e := by
      intro h; subst h; omega
    simp only [String.Pos.Raw.extract.go₂, hne, ↓reduceIte]
    rw [ih (cur + c)]
    rw [String.Pos.Raw.byteIdx_add_char]
    omega

private theorem go1_eq_nil_of_ge (cs : List Char) (cur p e : String.Pos.Raw)
    (hge : cur.byteIdx + cs.utf8Encode.size ≤ p.byteIdx) :
    String.Pos.Raw.extract.go₁ cs cur p e = [] := by
  induction cs generalizing cur with
  | nil => rfl
  | cons c rest ih =>
    have hpos : 0 < c.utf8Size := Char.utf8Size_pos c
    rw [utf8Encode_size_cons] at hge
    have hne : cur ≠ p := by
      intro h; subst h; omega
    simp only [String.Pos.Raw.extract.go₁, hne, ↓reduceIte]
    apply ih
    rw [String.Pos.Raw.byteIdx_add_char]
    omega

private theorem go1_same (cs : List Char) (cur p : String.Pos.Raw) :
    String.Pos.Raw.extract.go₁ cs cur p p = [] := by
  induction cs generalizing cur with
  | nil => rfl
  | cons c rest ih =>
    simp only [String.Pos.Raw.extract.go₁]
    split
    · rename_i heq
      subst heq
      simp [String.Pos.Raw.extract.go₂]
    · exact ih (cur + c)

private theorem go1_at_cur (cs : List Char) (cur e : String.Pos.Raw)
    (he : cur.byteIdx + cs.utf8Encode.size ≤ e.byteIdx) :
    String.Pos.Raw.extract.go₁ cs cur cur e = cs := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    simp only [String.Pos.Raw.extract.go₁, ↓reduceIte]
    exact go2_all (c :: rest) cur e he

private theorem go2_split (cs : List Char) (cur i e : String.Pos.Raw)
    (hget : String.Pos.Raw.utf8GetAux cs cur i = '}')
    (he : cur.byteIdx + cs.utf8Encode.size ≤ e.byteIdx) :
    String.Pos.Raw.extract.go₂ cs cur i ++ ['}'] ++
      String.Pos.Raw.extract.go₁ cs cur (i + '}') e = cs := by
  induction cs generalizing cur with
  | nil => cases hget
  | cons c rest ih =>
    simp only [String.Pos.Raw.utf8GetAux] at hget
    split at hget
    · rename_i heq
      subst heq
      subst hget
      have hne : cur ≠ cur + '}' := by
        intro h
        have hb := congrArg String.Pos.Raw.byteIdx h
        rw [String.Pos.Raw.byteIdx_add_char] at hb
        have : ('}' : Char).utf8Size = 1 := rfl
        omega
      simp only [String.Pos.Raw.extract.go₂, ↓reduceIte, String.Pos.Raw.extract.go₁, hne,
        List.nil_append, List.singleton_append]
      rw [go1_at_cur rest (cur + '}') e]
      rw [utf8Encode_size_cons] at he
      rw [String.Pos.Raw.byteIdx_add_char]
      omega
    · rename_i hne_i
      have hrb_ne : ('}' : Char) ≠ default := by decide
      have ⟨h1, _⟩ := utf8GetAux_bounds (cs := rest) (cur := cur + c) (p := i) (by rw [hget]; exact hrb_ne)
      have hpos : 0 < c.utf8Size := Char.utf8Size_pos c
      have hne_i1 : cur ≠ i + '}' := by
        intro h
        have hb := congrArg String.Pos.Raw.byteIdx h
        rw [String.Pos.Raw.byteIdx_add_char] at h1 hb
        omega
      simp only [String.Pos.Raw.extract.go₂, hne_i, ↓reduceIte, String.Pos.Raw.extract.go₁,
        hne_i1, List.cons_append]
      rw [ih (cur + c) hget]
      rw [utf8Encode_size_cons] at he
      rw [String.Pos.Raw.byteIdx_add_char]
      omega

private theorem go1_split (cs : List Char) (cur b i e : String.Pos.Raw)
    (hb : HasPos cs cur b) (hbi : b.byteIdx ≤ i.byteIdx)
    (hget : String.Pos.Raw.utf8GetAux cs cur i = '}')
    (he : cur.byteIdx + cs.utf8Encode.size ≤ e.byteIdx) :
    String.Pos.Raw.extract.go₁ cs cur b i ++ ['}'] ++
      String.Pos.Raw.extract.go₁ cs cur (i + '}') e =
    String.Pos.Raw.extract.go₁ cs cur b e := by
  induction cs generalizing cur with
  | nil => cases hget
  | cons c rest ih =>
    rcases hb with rfl | hbrest
    · rw [go1_at_cur (c :: rest) cur e he]
      simp only [String.Pos.Raw.extract.go₁, ↓reduceIte]
      exact go2_split (c :: rest) cur i e hget he
    · have hle := hbrest.le
      have hpos : 0 < c.utf8Size := Char.utf8Size_pos c
      have hne_b : cur ≠ b := by
        intro h; subst h; rw [String.Pos.Raw.byteIdx_add_char] at hle; omega
      have hne_i : cur ≠ i := by
        intro h; subst h; rw [String.Pos.Raw.byteIdx_add_char] at hle; omega
      have hne_i1 : cur ≠ i + '}' := by
        intro h
        have hb' := congrArg String.Pos.Raw.byteIdx h
        rw [String.Pos.Raw.byteIdx_add_char] at hle hb'
        omega
      simp only [String.Pos.Raw.utf8GetAux, hne_i, ↓reduceIte] at hget
      simp only [String.Pos.Raw.extract.go₁, hne_b, hne_i1, ↓reduceIte]
      apply ih (cur + c) hbrest hget
      rw [utf8Encode_size_cons] at he
      rw [String.Pos.Raw.byteIdx_add_char]
      omega

private theorem extract_split_at_rbrace (s : String) (b i : String.Pos.Raw)
    (hb : HasPos s.toList 0 b) (hbi : b.byteIdx ≤ i.byteIdx)
    (hget : i.get s = '}') :
    b.extract s i ++ "}" ++ (i.next s).extract s s.rawEndPos = b.extract s s.rawEndPos := by
  have hrb_ne : ('}' : Char) ≠ default := by decide
  have hgetAux : String.Pos.Raw.utf8GetAux s.toList 0 i = '}' := hget
  have ⟨_, hi_lt⟩ := utf8GetAux_bounds (cs := s.toList) (cur := 0) (p := i) (by rw [hgetAux]; exact hrb_ne)
  have hsz : s.toList.utf8Encode.size = s.utf8ByteSize := by
    rw [String.utf8Encode_toList, String.size_toByteArray]
  have hnext : i.next s = i + '}' := by
    simp [String.Pos.Raw.next, hget]
  rw [hnext]
  have he : (0 : String.Pos.Raw).byteIdx + s.toList.utf8Encode.size ≤ s.rawEndPos.byteIdx := by
    simp only [String.Pos.Raw.byteIdx_zero, Nat.zero_add, String.rawEndPos, hsz]
    exact Nat.le_refl _
  have h1 : b.extract s i = String.ofList (String.Pos.Raw.extract.go₁ s.toList 0 b i) := by
    unfold String.Pos.Raw.extract; dsimp only
    split
    · rename_i hge
      have hbeq : b = i := by cases b; cases i; simp only [String.Pos.Raw.mk.injEq]; dsimp only at hbi hge; omega
      subst hbeq
      rw [go1_same]
    · rfl
  have h2 : (i + '}').extract s s.rawEndPos =
      String.ofList (String.Pos.Raw.extract.go₁ s.toList 0 (i + '}') s.rawEndPos) := by
    unfold String.Pos.Raw.extract; dsimp only
    split
    · rename_i hge
      rw [go1_eq_nil_of_ge s.toList 0 (i + '}') s.rawEndPos (by
        simp only [String.Pos.Raw.byteIdx_zero, Nat.zero_add, hsz]
        simpa [String.rawEndPos] using hge)]
    · rfl
  have h3 : b.extract s s.rawEndPos =
      String.ofList (String.Pos.Raw.extract.go₁ s.toList 0 b s.rawEndPos) := by
    unfold String.Pos.Raw.extract; dsimp only
    have hnotge : ¬ (b.byteIdx ≥ s.rawEndPos.byteIdx) := by
      simp only [String.rawEndPos, String.Pos.Raw.byteIdx_zero, Nat.zero_add, hsz] at hi_lt ⊢
      omega
    split
    · rename_i hge; exact False.elim (hnotge hge)
    · rfl
  rw [h1, h2, h3]
  have hrbrace : "}" = String.ofList ['}'] := rfl
  rw [hrbrace, ← String.ofList_append, ← String.ofList_append]
  exact congrArg String.ofList (go1_split s.toList 0 b i s.rawEndPos hb hbi hgetAux he)

private theorem splitOnAux_rbrace_intercalate (s : String) (b i : String.Pos.Raw) (r : List String)
    (hb : HasPos s.toList 0 b) (hi : HasPos s.toList 0 i) (hbi : b.byteIdx ≤ i.byteIdx) :
    String.intercalate "}" (String.splitOnAux s "}" b i 0 r) =
      String.intercalate "}" (r.reverse ++ [b.extract s s.rawEndPos]) := by
  have hsz : s.toList.utf8Encode.size = s.utf8ByteSize := by
    rw [String.utf8Encode_toList, String.size_toByteArray]
  unfold String.splitOnAux
  split
  · rename_i hend
    have hge : s.utf8ByteSize ≤ i.byteIdx := by
      simpa [String.Pos.Raw.atEnd, String.Pos.Raw.le_iff, String.rawEndPos] using hend
    have hle : i.byteIdx ≤ s.utf8ByteSize := by
      have := hi.le_end
      simpa [hsz] using this
    have hieq : i = s.rawEndPos := by
      cases i; simp only [String.rawEndPos, String.Pos.Raw.mk.injEq]; dsimp only at hge hle; omega
    rw [hieq, List.reverse_cons]
  · rename_i hnotEnd
    have hlt : i.byteIdx < (0 : String.Pos.Raw).byteIdx + s.toList.utf8Encode.size := by
      simp only [String.Pos.Raw.atEnd, decide_eq_true_eq] at hnotEnd
      simp only [String.Pos.Raw.byteIdx_zero, Nat.zero_add, hsz]
      omega
    have hj0 : (0 : String.Pos.Raw).get "}" = '}' := rfl
    have hj1 : ((0 : String.Pos.Raw).next "}").atEnd "}" = true := rfl
    have hjnext : (0 : String.Pos.Raw).next "}" = ⟨1⟩ := rfl
    have hiNextV : HasPos s.toList 0 (i.next s) := hi.next hlt
    split
    · rename_i hgetEq
      have hget : i.get s = '}' := by
        rw [hj0] at hgetEq; exact beq_iff_eq.mp hgetEq
      dsimp only
      simp only [hj1, ↓reduceIte]
      have hunoff : (i.next s).unoffsetBy ((0 : String.Pos.Raw).next "}") = i := by
        rw [hjnext]
        cases i
        simp [String.Pos.Raw.next, String.Pos.Raw.unoffsetBy, hget, Char.utf8Size]
      rw [hunoff]
      rw [splitOnAux_rbrace_intercalate s (i.next s) (i.next s) (b.extract s i :: r) hiNextV hiNextV (Nat.le_refl _)]
      rw [List.reverse_cons, List.append_assoc, List.singleton_append, intercalate_rbrace_append_pair]
      rw [extract_split_at_rbrace s b i hb hbi hget]
    · have hunoff0 : i.unoffsetBy 0 = i := by
        cases i; simp [String.Pos.Raw.unoffsetBy]
      rw [hunoff0]
      have hnextGt : i.byteIdx < (i.next s).byteIdx := String.Pos.Raw.lt_next s i
      exact splitOnAux_rbrace_intercalate s b (i.next s) r hb hiNextV (by omega)
termination_by s.rawEndPos.1 - i.1
decreasing_by
  · have hlt' : i.byteIdx < (i.next s).byteIdx := String.Pos.Raw.lt_next s i
    simp only [String.Pos.Raw.atEnd, decide_eq_true_eq, String.rawEndPos] at *
    omega
  · simp only [String.Pos.Raw.atEnd, decide_eq_true_eq, String.rawEndPos] at *
    omega

private theorem extract_zero_rawEndPos (t : String) :
    (0 : String.Pos.Raw).extract t t.rawEndPos = t := by
  unfold String.Pos.Raw.extract; dsimp only
  split
  · rename_i hge
    have h0 : t.utf8ByteSize = 0 := by
      simp only [String.Pos.Raw.byteIdx_zero, String.rawEndPos] at hge
      omega
    exact (String.utf8ByteSize_eq_zero_iff.mp h0).symm
  · rw [go1_at_cur t.toList 0 t.rawEndPos (by simp [String.rawEndPos]), String.ofList_toList]

private theorem intercalate_rbrace_splitOn (t : String) :
    String.intercalate "}" (t.splitOn "}") = t := by
  unfold String.splitOn
  have hne : ("}" == "") = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [splitOnAux_rbrace_intercalate t 0 0 [] (HasPos.zero _) (HasPos.zero _) (Nat.le_refl _)]
  simp only [List.reverse_nil, List.nil_append, String.intercalate_singleton]
  exact extract_zero_rawEndPos t

private theorem parseManaSymbol_extract_after (s out : String) (sym : ManaSymbol)
    (h : parseManaSymbol s = some (sym, out)) :
    let s' := s.trimAscii.copy
    s'.startsWith "{" = true ∧
    ∃ head rest, (s'.drop 1).copy.splitOn "}" = head :: rest ∧
      out = (String.intercalate "}" rest).trimAscii.copy := by
  unfold parseManaSymbol at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hnot
    have hstarts : s.trimAscii.copy.startsWith "{" = true := by
      cases hs : s.trimAscii.copy.startsWith "{" with
      | true => rfl
      | false => simp [hs] at hnot
    refine ⟨hstarts, ?_⟩
    cases hsp : (s.trimAscii.copy.drop 1).copy.splitOn "}" with
    | nil => rw [hsp] at h; cases h
    | cons head rest =>
      rw [hsp] at h
      dsimp only at h
      refine ⟨head, rest, rfl, ?_⟩
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
            · split at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
              · split at h
                · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
                · split at h
                  · split at h
                    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
                    · cases h
                  · split at h
                    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
                    · split at h
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
                      · cases h
                    · split at h
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
                      · split at h
                        · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
                        · cases h
                    · cases h
                  · split at h
                    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
                    · split at h
                      · cases hto : (head.trimAscii.copy.map Char.toUpper).toNat? with
                        | none => rw [hto] at h; cases h
                        | some n =>
                          rw [hto] at h
                          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                          exact h.2.symm
                      · cases h

theorem parseManaSymbol_shorter (s out : String) (sym : ManaSymbol)
    (h : parseManaSymbol s = some (sym, out)) :
    out.length < s.length := by
  have ⟨hstarts, head, rest, hsp, hout⟩ := parseManaSymbol_extract_after s out sym h
  let s' := s.trimAscii.copy
  let t := (s'.drop 1).copy
  have hs'_le : s'.length ≤ s.length := trimAscii_copy_length_le s
  have ht_lt : t.length < s'.length := by
    rcases String.startsWith_string_iff.mp hstarts with ⟨u, hu⟩
    have hlb : "{".toList = ['{'] := rfl
    rw [hlb, List.singleton_append] at hu
    have hlen_s' : s'.length = u.length + 1 := by
      rw [← String.length_toList, ← hu, List.length_cons]
    have ht_eq : t.toList = u := by
      change (s'.drop 1).copy.toList = u
      rw [String.toList_copy_drop, ← hu, List.drop_succ_cons, List.drop_zero]
    have ht_len : t.length = u.length := by
      rw [← String.length_toList, ht_eq]
    omega
  have hinter_le : (String.intercalate "}" rest).length ≤ t.length := by
    have hrec := intercalate_rbrace_splitOn t
    rw [hsp] at hrec
    cases rest with
    | nil =>
      rw [String.intercalate_nil]
      exact Nat.zero_le _
    | cons r0 rs =>
      rw [String.intercalate_cons_cons] at hrec
      have := congrArg String.length hrec
      simp only [String.length_append] at this
      omega
  have hout_le : out.length ≤ (String.intercalate "}" rest).length := by
    rw [hout]
    exact trimAscii_copy_length_le _
  omega

/-! ### `DiscourseBind` Contracts -/

namespace DiscourseCtx

theorem pushTargetSlot_result (ctx : DiscourseCtx) (slot : TargetSlot) :
    (ctx.pushTargetSlot slot).1 = ctx.slots.size ∧
    (ctx.pushTargetSlot slot).2.slots.size = ctx.slots.size + 1 := by
  simp [pushTargetSlot]

theorem allocVar_fresh (ctx : DiscourseCtx) :
    (ctx.allocVar).1 = ⟨ctx.nextVarIdx⟩ ∧
    (ctx.allocVar).2.nextVarIdx = ctx.nextVarIdx + 1 := by
  simp [allocVar]

theorem allocLoopVar_fresh (ctx : DiscourseCtx) :
    (ctx.allocLoopVar).1 = ⟨ctx.nextVarIdx⟩ ∧
    (ctx.allocLoopVar).2.nextVarIdx = ctx.nextVarIdx + 1 ∧
    (ctx.allocLoopVar).2.lastActionVar? = ctx.lastActionVar? := by
  simp [allocLoopVar]

end DiscourseCtx

private theorem flatten_mem_atomic (i : Instruction) :
    ∀ x ∈ i.flatten, x.flatten = #[x] := by
  match i with
  | .noop =>
    intro x hx; simp [Instruction.flatten] at hx
  | .seq steps =>
    intro x hx
    unfold Instruction.flatten at hx
    rw [← Array.foldl_toList] at hx
    have hfold : ∀ (ys : List { s : Instruction // s ∈ steps }) (acc : Array Instruction),
        (∀ y ∈ acc, y.flatten = #[y]) →
        ∀ y ∈ ys.foldl (fun a ⟨s, _⟩ => a ++ s.flatten) acc, y.flatten = #[y] := by
      intro ys
      induction ys with
      | nil => intro acc hacc; exact hacc
      | cons p rest ih =>
        intro acc hacc
        rcases p with ⟨s, hs⟩
        have hsLt : sizeOf s < sizeOf (Instruction.seq steps) := by
          have := Array.sizeOf_lt_of_mem hs
          simp only [Instruction.seq.sizeOf_spec]; omega
        have hrec := flatten_mem_atomic s
        apply ih
        intro y hy
        rcases Array.mem_append.mp hy with hyAcc | hyS
        · exact hacc y hyAcc
        · exact hrec y hyS
    exact hfold steps.attach.toList #[] (by simp) x hx
  | .moveZone .. | .create .. | .permanent .. | .damage .. | .life .. | .player ..
  | .turn .. | .stack .. | .installEffect .. | .queueReflexiveTrigger ..
  | .bind .. | .ifCond .. | .optional .. | .unlessPays .. | .chooseModes ..
  | .forEach .. | .repeatWhile .. | .councilsDilemma .. | .willOfTheCouncilChoice .. =>
    intro x hx
    simp [Instruction.flatten] at hx
    subst hx
    simp [Instruction.flatten]
termination_by sizeOf i

private theorem flattenInstrSeq_collect_eq (acc : Array Instruction) (i : Instruction) :
    flattenInstrSeq.collect acc i = acc ++ i.flatten := by
  match i with
  | .noop =>
    unfold flattenInstrSeq.collect Instruction.flatten
    simp
  | .seq steps =>
    unfold flattenInstrSeq.collect Instruction.flatten
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    have hfold : ∀ (ys : List { s : Instruction // s ∈ steps }) (a b : Array Instruction),
        ys.foldl (fun acc' ⟨s, _⟩ => flattenInstrSeq.collect acc' s) (a ++ b) =
        a ++ ys.foldl (fun acc' ⟨s, _⟩ => acc' ++ s.flatten) b := by
      intro ys
      induction ys with
      | nil => intro a b; rfl
      | cons p rest ih =>
        intro a b
        rcases p with ⟨s, hs⟩
        have hsLt : sizeOf s < sizeOf (Instruction.seq steps) := by
          have := Array.sizeOf_lt_of_mem hs
          simp only [Instruction.seq.sizeOf_spec]; omega
        simp only [List.foldl_cons]
        rw [flattenInstrSeq_collect_eq (a ++ b) s, Array.append_assoc]
        exact ih a (b ++ s.flatten)
    simpa using hfold steps.attach.toList acc #[]
  | .moveZone .. | .create .. | .permanent .. | .damage .. | .life .. | .player ..
  | .turn .. | .stack .. | .installEffect .. | .queueReflexiveTrigger ..
  | .bind .. | .ifCond .. | .optional .. | .unlessPays .. | .chooseModes ..
  | .forEach .. | .repeatWhile .. | .councilsDilemma .. | .willOfTheCouncilChoice .. =>
    unfold flattenInstrSeq.collect Instruction.flatten
    simp
termination_by sizeOf i

private theorem array_foldl_push_atomic (flat : Array Instruction)
    (hatom : ∀ y ∈ flat, y.flatten = #[y]) :
    flat.attach.foldl (fun acc ⟨y, _⟩ => acc ++ y.flatten) #[] = flat := by
  rw [← Array.foldl_toList]
  have hgen : ∀ (ys : List { y : Instruction // y ∈ flat }) (acc : Array Instruction),
      ys.foldl (fun a ⟨y, _⟩ => a ++ y.flatten) acc = acc ++ (ys.map Subtype.val).toArray := by
    intro ys
    induction ys with
    | nil => intro acc; simp
    | cons p rest ih =>
      intro acc
      rcases p with ⟨y, hy⟩
      simp only [List.foldl_cons, List.map_cons, hatom y hy]
      rw [ih (acc ++ #[y])]
      apply Array.ext'
      simp
  rw [hgen flat.attach.toList #[]]
  apply Array.ext'
  simp

/-- Semantic equivalence of `flattenInstrSeq`: flattening the combined instruction recovers
the exact concatenation of each element's flattened atomic instructions. -/
theorem flattenInstrSeq_flatten (xs : Array Instruction) :
    (flattenInstrSeq xs).flatten = xs.foldl (fun acc x => acc ++ x.flatten) #[] := by
  have hflat : xs.foldl flattenInstrSeq.collect #[] = xs.foldl (fun acc x => acc ++ x.flatten) #[] := by
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    have hgen : ∀ (l : List Instruction) (acc : Array Instruction),
        l.foldl flattenInstrSeq.collect acc = l.foldl (fun a x => a ++ x.flatten) acc := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons x rest ih =>
        intro acc
        simp only [List.foldl_cons, flattenInstrSeq_collect_eq]
        exact ih _
    exact hgen xs.toList #[]
  have hatom : ∀ y ∈ xs.foldl (fun acc x => acc ++ x.flatten) #[], y.flatten = #[y] := by
    rw [← Array.foldl_toList]
    have hgen : ∀ (l : List Instruction) (acc : Array Instruction),
        (∀ y ∈ acc, y.flatten = #[y]) →
        ∀ y ∈ l.foldl (fun a x => a ++ x.flatten) acc, y.flatten = #[y] := by
      intro l
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons x rest ih =>
        intro acc hacc
        apply ih
        intro y hy
        rcases Array.mem_append.mp hy with hyAcc | hyX
        · exact hacc y hyAcc
        · exact flatten_mem_atomic x y hyX
    exact hgen xs.toList #[] (by simp)
  unfold flattenInstrSeq
  dsimp only
  rw [hflat]
  generalize hflatEq : xs.foldl (fun acc x => acc ++ x.flatten) #[] = flat at hatom ⊢
  cases hlist : flat.toList with
  | nil =>
    have hempty : flat = #[] := Array.ext' (by simpa using hlist)
    rw [hempty]; simp [Instruction.flatten]
  | cons x rest =>
    cases rest with
    | nil =>
      have hsingle : flat = #[x] := Array.ext' (by simpa using hlist)
      rw [hsingle]
      exact hatom x (by rw [hsingle]; simp)
    | cons y ys =>
      unfold Instruction.flatten
      exact array_foldl_push_atomic flat hatom

end Parser

/-! ### `ParseOracle` & `CardRepr` Contracts -/

/-- Any `CardDef` accepted by `parseOracleCard` has zero modelling errors
(`c.modellingError? = none`), proved via local `unfold parseOracleCard` while
preserving `@[irreducible, noinline]` on `parseOracleCard`. -/
theorem parseOracleCard_ok_modellingError_none (text : String) (c : CardDef)
    (h : parseOracleCard text = .ok c) :
    c.modellingError? = none := by
  unfold parseOracleCard at h
  cases hcomp : Parser.parseOracleCardCompositional text with
  | error e =>
    simp [hcomp, bind, Except.bind] at h
  | ok full =>
    simp only [hcomp, bind, Except.bind] at h
    cases herr : full.modellingError? with
    | some e =>
      simp [herr] at h
    | none =>
      simp only [herr, Except.ok.injEq] at h
      subst h
      exact herr

/-- `oracleRoundtripDiff` reports `none` if and only if structural `BEq CardDef` holds. -/
theorem oracleRoundtripDiff_none_iff (source parsed : CardDef) :
    oracleRoundtripDiff source parsed = none ↔ (source == parsed) = true := by
  unfold oracleRoundtripDiff
  cases heq : (source == parsed) <;> simp

end Mtg.Engine
