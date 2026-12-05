import Mtg.Engine.TypeLine
import Mtg.Engine.Deck

/-!
# TypeLine & Deck Contract Proofs (`Mtg.Engine.Proofs.TypeLineDeck`)

Non-precompiled Tier-B kernel-checked post-condition theorem suites for
`Mtg.Engine.TypeLine` and `Mtg.Engine.Deck`.
-/

namespace Mtg.Engine

/-! ### `TypeLine` (`CardSubtype`) -/

namespace CardSubtype

theorem isNoncreature_eq_not_isCreatureType (s : CardSubtype) :
    s.isNoncreature = !s.isCreatureType := by
  unfold isNoncreature isCreatureType
  simp [bne]

theorem all_nodup : CardSubtype.all.Nodup := by
  unfold CardSubtype.all
  rw [Array.toList_map, List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hlt heq
  simp only [List.length_map, Array.length_toList] at hi hj
  simp only [List.getElem_map, Array.getElem_toList] at heq
  have hid : subtypeEntries[i].subtype.id.toNat = subtypeEntries[j].subtype.id.toNat :=
    congrArg (fun s => s.id.toNat) heq
  rw [subtypeEntries_id_eq i hi, subtypeEntries_id_eq j hj] at hid
  omega

/-! #### Canonical-name round-trip through `CardSubtype.ofOracle?` and `CardSubtype.ofName?` -/

private def lowerByte (b : UInt8) : Nat :=
  let n := b.toNat
  if 65 ≤ n && n ≤ 90 then n + 32 else n

private theorem lowerByte_lt_128 (b : UInt8) (hb : b.toNat < 128) : lowerByte b < 128 := by
  unfold lowerByte
  dsimp only
  split
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    omega
  · exact hb

private theorem char_ofNat_val_toNat (n : Nat) (hn : n < 128) :
    (Char.ofNat n).val.toNat = n := by
  have hvalid : Nat.isValidChar n := Or.inl (by omega)
  unfold Char.ofNat
  simp only [hvalid, ↓reduceDIte]
  rfl

private def rawKeyNat (s : String) : Nat :=
  s.toByteArray.data.toList.foldr (fun b acc => acc * 128 + b.toNat) 1

private def lowerKeyNat (s : String) : Nat :=
  s.toByteArray.data.toList.foldr (fun b acc => acc * 128 + lowerByte b) 1

private def isCleanAsciiBytes : List UInt8 → Bool → Bool
  | [], _ => true
  | b :: rest, prevSp =>
    let n := b.toNat
    if n == 32 then !prevSp && isCleanAsciiBytes rest true
    else (33 ≤ n && n ≤ 126) && isCleanAsciiBytes rest false

private def isCleanAscii (s : String) : Bool :=
  isCleanAsciiBytes s.toByteArray.data.toList true

private theorem utf8Encode_of_asciiBytes (bs : List UInt8) (h : ∀ b ∈ bs, b.toNat < 128) :
    (bs.map (fun b => Char.ofNat b.toNat)).utf8Encode = ByteArray.mk bs.toArray := by
  have hgo : ∀ (xs : List UInt8), (∀ b ∈ xs, b.toNat < 128) →
      (xs.map (fun b => Char.ofNat b.toNat)).flatMap String.utf8EncodeChar = xs := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons b rest ih =>
      have hb : b.toNat < 128 := hxs b List.mem_cons_self
      have hval : (Char.ofNat b.toNat).val.toNat = b.toNat := char_ofNat_val_toNat b.toNat hb
      have hutf8Size : (Char.ofNat b.toNat).utf8Size = 1 := by
        unfold Char.utf8Size
        dsimp only
        split
        · rfl
        · next hgt =>
          exfalso
          apply hgt
          rw [UInt32.le_iff_toNat_le, hval]
          change b.toNat ≤ 127
          omega
      have hchar : String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
        rw [String.utf8EncodeChar_eq_singleton hutf8Size]
        congr 1
        apply UInt8.eq_of_toBitVec_eq
        apply BitVec.eq_of_toNat_eq
        change (Char.ofNat b.toNat).val.toUInt8.toNat = b.toNat
        rw [UInt32.toNat_toUInt8, hval, Nat.mod_eq_of_lt (by omega)]
      simp only [List.map_cons, List.flatMap_cons, hchar, List.singleton_append]
      congr 1
      exact ih (fun b' hb' => hxs b' (List.mem_cons_of_mem b hb'))
  have hloop : ∀ (xs : List UInt8) (acc : ByteArray),
      List.toByteArray.loop xs acc = ByteArray.mk (acc.data ++ xs.toArray) := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      cases acc with
      | mk d => simp [List.toByteArray.loop]
    | cons b rest ih =>
      intro acc
      simp only [List.toByteArray.loop, ih]
      apply ByteArray.ext
      apply Array.ext'
      simp [ByteArray.push]
  rw [List.utf8Encode, hgo bs h, List.toByteArray, hloop]
  simp [ByteArray.empty, ByteArray.emptyWithCapacity]
  rfl

private theorem isCleanAsciiBytes_lt_128 {bs : List UInt8} {prevSp : Bool}
    (h : isCleanAsciiBytes bs prevSp = true) : ∀ b ∈ bs, b.toNat < 128 := by
  induction bs generalizing prevSp with
  | nil => intro _ hb; cases hb
  | cons b rest ih =>
    intro b' hb'
    unfold isCleanAsciiBytes at h
    dsimp only at h
    by_cases hsp : b.toNat = 32
    · have hbeq : (b.toNat == 32) = true := beq_iff_eq.mpr hsp
      simp only [hbeq, ↓reduceIte, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb' with rfl | hrest
      · omega
      · exact ih h.2 b' hrest
    · have hbeq : (b.toNat == 32) = false := beq_false_of_ne hsp
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hb' with rfl | hrest
      · omega
      · exact ih h.2 b' hrest

private theorem toList_of_asciiBytes (s : String)
    (h : ∀ b ∈ s.toByteArray.data.toList, b.toNat < 128) :
    s.toList = s.toByteArray.data.toList.map (fun b => Char.ofNat b.toNat) := by
  have heq : String.ofList (s.toByteArray.data.toList.map (fun b => Char.ofNat b.toNat)) = s := by
    rw [← String.toByteArray_inj, String.toByteArray_ofList, utf8Encode_of_asciiBytes _ h]
  conv => lhs; rw [← heq]
  exact String.toList_ofList

private theorem char_toLower_ascii (b : UInt8) (hb : b.toNat < 128) :
    (Char.ofNat b.toNat).toLower = Char.ofNat (lowerByte b) := by
  have hval : (Char.ofNat b.toNat).val.toNat = b.toNat := char_ofNat_val_toNat b.toNat hb
  have hlo : lowerByte b < 128 := lowerByte_lt_128 b hb
  have hloVal : (Char.ofNat (lowerByte b)).val.toNat = lowerByte b :=
    char_ofNat_val_toNat (lowerByte b) hlo
  apply Char.ext
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (Char.ofNat b.toNat).toLower.val.toNat = (Char.ofNat (lowerByte b)).val.toNat
  rw [hloVal]
  unfold Char.toLower lowerByte
  dsimp only
  have hA : ('A' : Char).val.toNat = 65 := rfl
  have hZ : ('Z' : Char).val.toNat = 90 := rfl
  have hdiff : (('a' : Char).val - ('A' : Char).val).toNat = 32 := rfl
  by_cases hup : 65 ≤ b.toNat ∧ b.toNat ≤ 90
  · have hcond1 : (Char.ofNat b.toNat).val ≥ 'A'.val ∧ (Char.ofNat b.toNat).val ≤ 'Z'.val := by
      constructor
      · rw [ge_iff_le, UInt32.le_iff_toNat_le, hA, hval]; exact hup.1
      · rw [UInt32.le_iff_toNat_le, hZ, hval]; exact hup.2
    have hcond2 : (65 ≤ b.toNat && b.toNat ≤ 90) = true := by
      simp [hup.1, hup.2]
    simp only [hcond1, and_self, ↓reduceDIte, hcond2, ↓reduceIte]
    have hsz : UInt32.size = 4294967296 := rfl
    rw [UInt32.toNat_add, hval, hdiff, Nat.mod_eq_of_lt (by omega)]
  · have hcond1 : ¬ ((Char.ofNat b.toNat).val ≥ 'A'.val ∧ (Char.ofNat b.toNat).val ≤ 'Z'.val) := by
      intro ⟨h1, h2⟩
      rw [ge_iff_le, UInt32.le_iff_toNat_le, hA, hval] at h1
      rw [UInt32.le_iff_toNat_le, hZ, hval] at h2
      exact hup ⟨h1, h2⟩
    have hcond2 : (65 ≤ b.toNat && b.toNat ≤ 90) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [hcond1, ↓reduceDIte, hcond2, Bool.false_eq_true, ↓reduceIte, hval]

private theorem subtypeKey_go_cleanAscii (bs : List UInt8) (acc : List Char) (sp : Bool)
    (hclean : isCleanAsciiBytes bs sp = true)
    (hsp : sp = false → acc.isEmpty = false) :
    subtypeKey.go (bs.map (fun b => Char.ofNat b.toNat)) acc sp =
      acc.reverse ++ bs.map (fun b => Char.ofNat (lowerByte b)) := by
  induction bs generalizing acc sp with
  | nil => simp [subtypeKey.go]
  | cons b rest ih =>
    unfold isCleanAsciiBytes at hclean
    dsimp only at hclean
    simp only [List.map_cons, subtypeKey.go]
    have hb128 : b.toNat < 128 := by
      by_cases h32 : b.toNat = 32
      · omega
      · have hbeq : (b.toNat == 32) = false := beq_false_of_ne h32
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hclean
        omega
    have hval : (Char.ofNat b.toNat).val.toNat = b.toNat := char_ofNat_val_toNat b.toNat hb128
    have hnotCurly : (Char.ofNat b.toNat == '\u2019' || Char.ofNat b.toNat == '\u2018') = false := by
      have h1 : ('\u2019' : Char).val.toNat = 8217 := rfl
      have h2 : ('\u2018' : Char).val.toNat = 8216 := rfl
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      constructor <;> intro heq <;> have hv := congrArg (fun c => c.val.toNat) heq <;>
        rw [hval] at hv <;> omega
    simp only [hnotCurly, Bool.false_eq_true, ↓reduceIte]
    by_cases h32 : b.toNat = 32
    · have hbeq : (b.toNat == 32) = true := beq_iff_eq.mpr h32
      simp only [hbeq, ↓reduceIte, Bool.and_eq_true] at hclean
      have hspFalse : sp = false := by
        cases sp
        · rfl
        · simp at hclean
      have haccNe : acc.isEmpty = false := hsp hspFalse
      have hcharSp : Char.ofNat b.toNat = ' ' := by
        rw [h32]
      have hlowerSp : lowerByte b = 32 := by
        simp [lowerByte, h32]
      have hws : (Char.ofNat b.toNat == ' ' || Char.ofNat b.toNat == '\n' ||
          Char.ofNat b.toNat == '\t') = true := by
        simp [hcharSp]
      simp only [hws, ↓reduceIte, hspFalse, haccNe, Bool.or_self, Bool.false_eq_true]
      rw [ih (' ' :: acc) true hclean.2 (by intro h; cases h)]
      have hch32 : Char.ofNat 32 = ' ' := rfl
      simp [List.reverse_cons, List.append_assoc, hlowerSp, hch32]
    · have hbeq : (b.toNat == 32) = false := beq_false_of_ne h32
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hclean
      have hnotWs : (Char.ofNat b.toNat == ' ' || Char.ofNat b.toNat == '\n' ||
          Char.ofNat b.toNat == '\t') = false := by
        have h1 : (' ' : Char).val.toNat = 32 := rfl
        have h2 : ('\n' : Char).val.toNat = 10 := rfl
        have h3 : ('\t' : Char).val.toNat = 9 := rfl
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro heq <;>
          have hv := congrArg (fun c => c.val.toNat) heq <;>
          rw [hval] at hv <;> omega
      simp only [hnotWs, Bool.false_eq_true, ↓reduceIte, char_toLower_ascii b hb128]
      rw [ih (Char.ofNat (lowerByte b) :: acc) false hclean.2 (by intro _; rfl)]
      simp [List.reverse_cons, List.append_assoc]

private theorem rawKeyNat_subtypeKey_of_cleanAscii (s : String) (h : isCleanAscii s = true) :
    rawKeyNat (subtypeKey s) = lowerKeyNat s := by
  have hb128 : ∀ b ∈ s.toByteArray.data.toList, b.toNat < 128 :=
    isCleanAsciiBytes_lt_128 h
  have htoList : s.toList = s.toByteArray.data.toList.map (fun b => Char.ofNat b.toNat) :=
    toList_of_asciiBytes s hb128
  have hgo : subtypeKey.go s.toList [] true =
      s.toByteArray.data.toList.map (fun b => Char.ofNat (lowerByte b)) := by
    rw [htoList, subtypeKey_go_cleanAscii _ [] true h (by intro h'; cases h')]
    simp
  have hsk : subtypeKey s =
      String.ofList ((s.toByteArray.data.toList.map (fun b => UInt8.ofNat (lowerByte b))).map
        (fun b => Char.ofNat b.toNat)) := by
    unfold subtypeKey
    rw [hgo, List.map_map]
    congr 1
    apply List.map_congr_left
    intro b hb
    have hlt : b.toNat < 128 := hb128 b hb
    have hlo : lowerByte b < 128 := lowerByte_lt_128 b hlt
    have hmod : (UInt8.ofNat (lowerByte b)).toNat = lowerByte b :=
      Nat.mod_eq_of_lt (by omega)
    simp [Function.comp, hmod]
  have hlo128 : ∀ b ∈ s.toByteArray.data.toList.map (fun b => UInt8.ofNat (lowerByte b)),
      b.toNat < 128 := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
    have hlt : b0.toNat < 128 := hb128 b0 hb0
    have hlo : lowerByte b0 < 128 := lowerByte_lt_128 b0 hlt
    have hmod : (UInt8.ofNat (lowerByte b0)).toNat = lowerByte b0 :=
      Nat.mod_eq_of_lt (by omega)
    omega
  have hba : (subtypeKey s).toByteArray =
      ByteArray.mk (s.toByteArray.data.toList.map (fun b => UInt8.ofNat (lowerByte b))).toArray := by
    rw [hsk, String.toByteArray_ofList, utf8Encode_of_asciiBytes _ hlo128]
  unfold rawKeyNat lowerKeyNat
  rw [hba]
  have hfold : ∀ (xs : List UInt8), (∀ b ∈ xs, b.toNat < 128) →
      (xs.map (fun b => UInt8.ofNat (lowerByte b))).foldr (fun b acc => acc * 128 + b.toNat) 1 =
      xs.foldr (fun b acc => acc * 128 + lowerByte b) 1 := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons b rest ih =>
      have hlt : b.toNat < 128 := hxs b List.mem_cons_self
      have hlo : lowerByte b < 128 := lowerByte_lt_128 b hlt
      have hmod : (UInt8.ofNat (lowerByte b)).toNat = lowerByte b :=
        Nat.mod_eq_of_lt (by omega)
      simp only [List.map_cons, List.foldr_cons, hmod, ih (fun b' hb' => hxs b' (List.mem_cons_of_mem b hb'))]
  exact hfold s.toByteArray.data.toList hb128

private inductive KeyTree where
  | empty
  | node (k : Nat) (name : String) (l r : KeyTree)

private def KeyTree.lookup? (k : Nat) : KeyTree → Option String
  | .empty => none
  | .node k0 n0 l r =>
    if k < k0 then l.lookup? k
    else if k0 < k then r.lookup? k
    else some n0

private def KeyTree.insertCheck (k : Nat) (name : String) : KeyTree → Option KeyTree
  | .empty => some (.node k name .empty .empty)
  | .node k0 n0 l r =>
    if k < k0 then
      (l.insertCheck k name).map fun l' => .node k0 n0 l' r
    else if k0 < k then
      (r.insertCheck k name).map fun r' => .node k0 n0 l r'
    else
      if n0 == name then some (.node k0 n0 l r) else none

private def KeyTree.Valid (t : KeyTree) (S : String → Prop) : Prop :=
  ∀ s, S s → isCleanAscii s = true ∧ t.lookup? (lowerKeyNat s) = some s

private theorem KeyTree.insertCheck_spec (t t' : KeyTree) (k : Nat) (name : String)
    (hins : t.insertCheck k name = some t') :
    t'.lookup? k = some name ∧
    ∀ k' v, t.lookup? k' = some v → t'.lookup? k' = some v := by
  induction t generalizing t' with
  | empty =>
    simp only [insertCheck, Option.some.injEq] at hins
    subst hins
    refine ⟨by simp [lookup?], fun _ _ h => by cases h⟩
  | node k0 n0 l r ihl ihr =>
    unfold insertCheck at hins
    by_cases hlt : k < k0
    · simp only [hlt, ↓reduceIte, Option.map_eq_some_iff] at hins
      rcases hins with ⟨l', hl', rfl⟩
      have ⟨hself, hpres⟩ := ihl l' hl'
      refine ⟨?_, ?_⟩
      · simp only [lookup?, hlt, ↓reduceIte]
        exact hself
      · intro k' v hv
        unfold lookup? at hv ⊢
        by_cases h1 : k' < k0
        · simp only [h1, ↓reduceIte] at hv ⊢
          exact hpres k' v hv
        · simp only [h1, ↓reduceIte] at hv ⊢
          exact hv
    · by_cases hgt : k0 < k
      · simp only [hlt, hgt, ↓reduceIte, Option.map_eq_some_iff] at hins
        rcases hins with ⟨r', hr', rfl⟩
        have ⟨hself, hpres⟩ := ihr r' hr'
        refine ⟨?_, ?_⟩
        · simp only [lookup?, hlt, hgt, ↓reduceIte]
          exact hself
        · intro k' v hv
          unfold lookup? at hv ⊢
          by_cases h1 : k' < k0
          · simp only [h1, ↓reduceIte] at hv ⊢
            exact hv
          · by_cases h2 : k0 < k'
            · simp only [h1, h2, ↓reduceIte] at hv ⊢
              exact hpres k' v hv
            · simp only [h1, h2, ↓reduceIte] at hv ⊢
              exact hv
      · simp only [hlt, hgt, ↓reduceIte] at hins
        by_cases heq : (n0 == name) = true
        · simp only [heq, ↓reduceIte, Option.some.injEq] at hins
          subst hins
          have hname : n0 = name := eq_of_beq heq
          refine ⟨?_, fun _ _ hv => hv⟩
          simp [lookup?, hlt, hgt, hname]
        · simp [heq] at hins

private def insertChunk : List String → Option KeyTree → Option KeyTree
  | [], ot => ot
  | _ :: _, none => none
  | n :: rest, some t =>
    if !isCleanAscii n then none
    else insertChunk rest (t.insertCheck (lowerKeyNat n) n)

private def checkSubtypeChunks : List (List String) → Option KeyTree → Option KeyTree
  | [], ot => ot
  | ch :: rest, ot => checkSubtypeChunks rest (insertChunk ch ot)

private theorem insertChunk_valid (ch : List String) (t t' : KeyTree) (S : String → Prop)
    (hvalid : t.Valid S) (hres : insertChunk ch (some t) = some t') :
    t'.Valid (fun s => S s ∨ s ∈ ch) := by
  induction ch generalizing t S with
  | nil =>
    simp only [insertChunk, Option.some.injEq] at hres
    subst hres
    intro s hs
    rcases hs with hs | hs
    · exact hvalid s hs
    · cases hs
  | cons n rest ih =>
    unfold insertChunk at hres
    by_cases hcl : isCleanAscii n = true
    · simp only [hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
      cases hins : t.insertCheck (lowerKeyNat n) n with
      | none =>
        rw [hins] at hres
        cases rest <;> cases hres
      | some t1 =>
        rw [hins] at hres
        have ⟨hself, hpres⟩ := KeyTree.insertCheck_spec t t1 (lowerKeyNat n) n hins
        have ht1 : t1.Valid (fun s => S s ∨ s = n) := by
          intro s hs
          rcases hs with hs | rfl
          · have ⟨h1, h2⟩ := hvalid s hs
            exact ⟨h1, hpres _ _ h2⟩
          · exact ⟨hcl, hself⟩
        have hfinal := ih t1 (fun s => S s ∨ s = n) ht1 hres
        intro s hs
        apply hfinal s
        rcases hs with hs | hs
        · exact Or.inl (Or.inl hs)
        · rcases List.mem_cons.mp hs with rfl | hrest
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr hrest
    · have hclf : isCleanAscii n = false := Bool.eq_false_iff.mpr hcl
      simp only [hclf, Bool.not_false, ↓reduceIte] at hres
      cases hres

private theorem checkSubtypeChunks_valid (chs : List (List String)) (t t' : KeyTree)
    (S : String → Prop) (hvalid : t.Valid S)
    (hres : checkSubtypeChunks chs (some t) = some t') :
    t'.Valid (fun s => S s ∨ ∃ ch ∈ chs, s ∈ ch) := by
  induction chs generalizing t S with
  | nil =>
    simp only [checkSubtypeChunks, Option.some.injEq] at hres
    subst hres
    intro s hs
    rcases hs with hs | ⟨_, hmem, _⟩
    · exact hvalid s hs
    · cases hmem
  | cons ch rest ih =>
    unfold checkSubtypeChunks at hres
    cases hch : insertChunk ch (some t) with
    | none =>
      rw [hch] at hres
      have hnone : ∀ (rs : List (List String)), checkSubtypeChunks rs none = none := by
        intro rs
        induction rs with
        | nil => rfl
        | cons c' rs' ihr =>
          unfold checkSubtypeChunks
          cases c' <;> simpa [insertChunk] using ihr
      rw [hnone] at hres
      cases hres
    | some t1 =>
      rw [hch] at hres
      have ht1 := insertChunk_valid ch t t1 S hvalid hch
      have hfinal := ih t1 (fun s => S s ∨ s ∈ ch) ht1 hres
      intro s hs
      apply hfinal s
      rcases hs with hs | ⟨c, hc, hmem⟩
      · exact Or.inl (Or.inl hs)
      · rcases List.mem_cons.mp hc with rfl | hrest
        · exact Or.inl (Or.inr hmem)
        · exact Or.inr ⟨c, hrest, hmem⟩

private theorem subtypeNameChunks_keys_ok :
    (checkSubtypeChunks subtypeNameChunks (some .empty)).isSome = true := by
  decide

private theorem subtypeKey_inj_on_canonical :
    ∀ s₁ s₂, isCanonicalName s₁ = true → isCanonicalName s₂ = true →
      subtypeKey s₁ = subtypeKey s₂ → s₁ = s₂ := by
  cases hres : checkSubtypeChunks subtypeNameChunks (some .empty) with
  | none =>
    have hok := subtypeNameChunks_keys_ok
    rw [hres] at hok
    cases hok
  | some t =>
    have hvalid := checkSubtypeChunks_valid subtypeNameChunks .empty t (fun _ => False)
      (fun _ hf => False.elim hf) hres
    intro s₁ s₂ h1 h2 hkey
    have ⟨hc1, hl1⟩ := hvalid s₁ (Or.inr ((isCanonicalName_iff_mem_chunks s₁).mp h1))
    have ⟨hc2, hl2⟩ := hvalid s₂ (Or.inr ((isCanonicalName_iff_mem_chunks s₂).mp h2))
    have hnat : lowerKeyNat s₁ = lowerKeyNat s₂ := by
      rw [← rawKeyNat_subtypeKey_of_cleanAscii s₁ hc1,
          ← rawKeyNat_subtypeKey_of_cleanAscii s₂ hc2, hkey]
    rw [hnat] at hl1
    rw [hl1] at hl2
    exact Option.some.inj hl2

private theorem subtypeEntries_eq_of_name_eq {e₁ e₂ : SubtypeEntry}
    (h1 : e₁ ∈ subtypeEntries) (h2 : e₂ ∈ subtypeEntries) (hname : e₁.name = e₂.name) :
    e₁ = e₂ := by
  rcases Array.mem_iff_getElem.mp h1 with ⟨i, hi, rfl⟩
  rcases Array.mem_iff_getElem.mp h2 with ⟨j, hj, rfl⟩
  have hij : i = j := subtypeEntries_names_nodup i j hi hj hname
  subst hij
  rfl

private theorem foldl_insert_canonicalKey_getElem? (l : List SubtypeEntry)
    (m : Std.HashMap String SubtypeEntry) (e : SubtypeEntry)
    (hinj : ∀ x ∈ l, subtypeKey x.name = subtypeKey e.name → x = e)
    (hmem : e ∈ l ∨ m[subtypeKey e.name]? = some e) :
    (l.foldl (fun m x => m.insert (subtypeKey x.name) x) m)[subtypeKey e.name]? = some e := by
  induction l generalizing m with
  | nil =>
    rcases hmem with h | h
    · cases h
    · exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih (m.insert (subtypeKey x.name) x) (fun y hy => hinj y (List.mem_cons_of_mem x hy))
    rcases hmem with h | h
    · rcases List.mem_cons.mp h with rfl | hxs
      · right
        rw [Std.HashMap.getElem?_insert]
        simp
      · exact Or.inl hxs
    · right
      rw [Std.HashMap.getElem?_insert]
      by_cases hkx : subtypeKey x.name = subtypeKey e.name
      · have hxeq : x = e := hinj x List.mem_cons_self hkx
        subst hxeq
        simp
      · have hbeq : (subtypeKey x.name == subtypeKey e.name) = false := beq_false_of_ne hkx
        simp [hbeq, h]

private theorem subtypeByCanonicalKey_get?_entry {e : SubtypeEntry} (he : e ∈ subtypeEntries) :
    (subtypeByCanonicalKey.get).get? (subtypeKey e.name) = some e := by
  rw [Std.HashMap.get?_eq_getElem?]
  unfold subtypeByCanonicalKey Thunk.get
  dsimp only
  rw [← Array.foldl_toList]
  apply foldl_insert_canonicalKey_getElem?
  · intro x hx hkey
    have hxArr : x ∈ subtypeEntries := Array.mem_def.mpr hx
    have hcx : isCanonicalName x.name = true :=
      (mem_subtypeEntries_name_iff x.name).mp ⟨x, hxArr, rfl⟩
    have hce : isCanonicalName e.name = true :=
      (mem_subtypeEntries_name_iff e.name).mp ⟨e, he, rfl⟩
    have hname : x.name = e.name := subtypeKey_inj_on_canonical x.name e.name hcx hce hkey
    exact subtypeEntries_eq_of_name_eq hxArr he hname
  · exact Or.inl (Array.mem_def.mp he)

private theorem option_get_of_eq_some {α : Type _} {o : Option α} {ho : o.isSome} {a : α}
    (h : o = some a) : o.get ho = a := by
  subst h
  rfl

theorem ofOracle?_of_canonical_name (name : String) (h : isCanonicalName name = true) :
    ofOracle? name = some (ofName name h) := by
  cases hsome : subtypeEntries.find? (fun e => e.name == name) with
  | none =>
    have ⟨e0, he0, hn0⟩ := (mem_subtypeEntries_name_iff name).mpr h
    have hnone := Array.find?_eq_none.mp hsome e0 he0
    simp [hn0] at hnone
  | some e =>
    have hof : ofName name h = e.subtype := by
      unfold ofName
      exact congrArg SubtypeEntry.subtype (option_get_of_eq_some hsome)
    rw [hof]
    have he : e ∈ subtypeEntries := Array.mem_of_find?_eq_some hsome
    have hname : e.name = name := by
      have hp := Array.find?_some (p := fun (e : SubtypeEntry) => e.name == name) hsome
      simpa using hp
    have hget : (subtypeByCanonicalKey.get).get? (subtypeKey name) = some e := by
      rw [← hname]
      exact subtypeByCanonicalKey_get?_entry he
    unfold ofOracle?
    dsimp only
    rw [hget]

theorem ofName?_of_canonical_name (name : String) (h : isCanonicalName name = true) :
    ofName? name = some (ofName name h) := by
  cases hsome : subtypeEntries.find? (fun e => e.name == name) with
  | none =>
    have ⟨e0, he0, hn0⟩ := (mem_subtypeEntries_name_iff name).mpr h
    have hnone := Array.find?_eq_none.mp hsome e0 he0
    simp [hn0] at hnone
  | some e =>
    have hof : ofName name h = e.subtype := by
      unfold ofName
      exact congrArg SubtypeEntry.subtype (option_get_of_eq_some hsome)
    rw [hof]
    have he : e ∈ subtypeEntries := Array.mem_of_find?_eq_some hsome
    have hname : e.name = name := by
      have hp := Array.find?_some (p := fun (e : SubtypeEntry) => e.name == name) hsome
      simpa using hp
    have hget : (subtypeByCanonicalKey.get).get? (subtypeKey name) = some e := by
      rw [← hname]
      exact subtypeByCanonicalKey_get?_entry he
    unfold ofName?
    rw [hget]
    simp [hname]

theorem ofOracle?_englishName (s : CardSubtype) (h : s.Valid) :
    ofOracle? s.englishName = some s := by
  have he : subtypeEntries[s.id.toNat]'h ∈ subtypeEntries := Array.getElem_mem h
  have hname : s.englishName = (subtypeEntries[s.id.toNat]'h).name := by
    unfold englishName
    simp only [h, ↓reduceDIte, entry]
  have hsub : (subtypeEntries[s.id.toNat]'h).subtype = s := by
    cases s with
    | mk id =>
      have hid := subtypeEntries_id_eq id.toNat h
      cases hse : (subtypeEntries[id.toNat]'h).subtype with
      | mk id' =>
        rw [hse] at hid
        congr 1
        apply UInt16.eq_of_toBitVec_eq
        apply BitVec.eq_of_toNat_eq
        exact hid
  have hget := subtypeByCanonicalKey_get?_entry he
  unfold ofOracle?
  dsimp only
  rw [hname, hget]
  simp [hsub]

end CardSubtype

/-! ### `Deck` (`countNames`, `validateDeck`, `isLegalDeck`) -/

private def lookupNameCount (acc : List (String × Nat)) (name : String) : Nat :=
  match acc with
  | [] => 0
  | (k, n) :: rest => if k = name then n else lookupNameCount rest name

private theorem incName_map_fst_mem (acc : List (String × Nat)) (name x : String) :
    x ∈ (incName acc name).map Prod.fst ↔ x ∈ acc.map Prod.fst ∨ x = name := by
  induction acc with
  | nil => simp [incName]
  | cons p rest ih =>
    rcases p with ⟨k, n⟩
    unfold incName
    by_cases heq : k = name
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.mem_cons]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | rfl)
        · exact h
        · exact Or.inl rfl
    · have hbeq : (k == name) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons, ih]
      exact or_assoc.symm

private theorem incName_nodup (acc : List (String × Nat)) (name : String)
    (h : (acc.map Prod.fst).Nodup) : ((incName acc name).map Prod.fst).Nodup := by
  induction acc with
  | nil => simp [incName]
  | cons p rest ih =>
    rcases p with ⟨k, n⟩
    rw [List.map_cons, List.nodup_cons] at h
    unfold incName
    by_cases heq : k = name
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      exact h
    · have hbeq : (k == name) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      rw [incName_map_fst_mem]
      rintro (hm | rfl)
      · exact h.1 hm
      · exact heq rfl

private theorem incName_sum (acc : List (String × Nat)) (name : String) :
    ((incName acc name).map Prod.snd).sum = (acc.map Prod.snd).sum + 1 := by
  induction acc with
  | nil => simp [incName]
  | cons p rest ih =>
    rcases p with ⟨k, n⟩
    unfold incName
    by_cases heq : k = name
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      omega
    · have hbeq : (k == name) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
      omega

private theorem incName_pos (acc : List (String × Nat)) (name : String)
    (hpos : ∀ p ∈ acc, 0 < p.2) : ∀ p ∈ incName acc name, 0 < p.2 := by
  induction acc with
  | nil =>
    intro p hp
    simp only [incName, List.mem_singleton] at hp
    subst hp
    omega
  | cons q rest ih =>
    rcases q with ⟨k, n⟩
    intro p hp
    unfold incName at hp
    by_cases heq : k = name
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hrest
      · omega
      · exact hpos p (List.mem_cons_of_mem _ hrest)
    · have hbeq : (k == name) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hrest
      · exact hpos (k, n) List.mem_cons_self
      · exact ih (fun r hr => hpos r (List.mem_cons_of_mem _ hr)) p hrest

private theorem lookupNameCount_eq_zero_of_not_mem {acc : List (String × Nat)} {x : String}
    (h : x ∉ acc.map Prod.fst) : lookupNameCount acc x = 0 := by
  induction acc with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, n⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    unfold lookupNameCount
    have hne : k ≠ x := Ne.symm h.1
    simp only [hne, ↓reduceIte]
    exact ih h.2

private theorem incName_lookupNameCount (acc : List (String × Nat)) (name x : String)
    (hnodup : (acc.map Prod.fst).Nodup) :
    lookupNameCount (incName acc name) x =
      if x = name then lookupNameCount acc x + 1 else lookupNameCount acc x := by
  induction acc with
  | nil =>
    unfold incName lookupNameCount
    by_cases hx : x = name
    · subst hx
      simp
    · have hne : name ≠ x := Ne.symm hx
      simp [hx, hne, lookupNameCount]
  | cons p rest ih =>
    rcases p with ⟨k, n⟩
    rw [List.map_cons, List.nodup_cons] at hnodup
    unfold incName
    by_cases heq : k = name
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, lookupNameCount]
      by_cases hx : x = k
      · subst hx
        simp
      · have hne : k ≠ x := Ne.symm hx
        simp [hx, hne]
    · have hbeq : (k == name) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, lookupNameCount]
      by_cases hkx : k = x
      · subst hkx
        have hne : k ≠ name := heq
        simp [hne]
      · simp only [hkx, ↓reduceIte]
        exact ih hnodup.2

private theorem mem_iff_lookupNameCount {acc : List (String × Nat)}
    (hnodup : (acc.map Prod.fst).Nodup) (hpos : ∀ p ∈ acc, 0 < p.2)
    (name : String) (n : Nat) :
    (name, n) ∈ acc ↔ n = lookupNameCount acc name ∧ 0 < n := by
  induction acc with
  | nil =>
    simp [lookupNameCount]
  | cons p rest ih =>
    rcases p with ⟨k, m⟩
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hpos_rest : ∀ q ∈ rest, 0 < q.2 := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    have hpos_head : 0 < m := hpos (k, m) List.mem_cons_self
    unfold lookupNameCount
    by_cases hkn : k = name
    · subst hkn
      simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · rintro (rfl | hrest)
        · exact ⟨rfl, hpos_head⟩
        · exact False.elim (hnodup.1 (List.mem_map.mpr ⟨(k, n), hrest, rfl⟩))
      · rintro ⟨rfl, _⟩
        exact Or.inl rfl
    · simp only [hkn, ↓reduceIte, List.mem_cons, Prod.mk.injEq]
      have hne : name ≠ k := Ne.symm hkn
      simp only [hne, false_and, false_or]
      exact ih hnodup.2 hpos_rest

private theorem foldl_incName_props (cs : List CardDef) (acc : List (String × Nat))
    (hnodup : (acc.map Prod.fst).Nodup) (hpos : ∀ p ∈ acc, 0 < p.2) :
    let res := cs.foldl (fun a c => incName a c.name) acc
    (res.map Prod.fst).Nodup ∧
    (∀ p ∈ res, 0 < p.2) ∧
    (res.map Prod.snd).sum = (acc.map Prod.snd).sum + cs.length ∧
    ∀ name, lookupNameCount res name =
      lookupNameCount acc name + cs.countP (fun c => c.name == name) := by
  induction cs generalizing acc with
  | nil =>
    refine ⟨hnodup, hpos, by simp, fun _ => by simp⟩
  | cons c rest ih =>
    simp only [List.foldl_cons, List.length_cons, List.countP_cons]
    have hnodup1 := incName_nodup acc c.name hnodup
    have hpos1 := incName_pos acc c.name hpos
    have ⟨hn', hp', hsum', hcnt'⟩ := ih (incName acc c.name) hnodup1 hpos1
    refine ⟨hn', hp', ?_, ?_⟩
    · rw [hsum', incName_sum]
      omega
    · intro name
      rw [hcnt' name, incName_lookupNameCount acc c.name name hnodup]
      by_cases heq : c.name = name
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have hbeq : (c.name == name) = false := beq_false_of_ne heq
        have hne : name ≠ c.name := Ne.symm heq
        simp only [hbeq, hne, ↓reduceIte, Bool.false_eq_true]
        omega

theorem countNames_nodup (cards : Array CardDef) :
    ((countNames cards).map Prod.fst).Nodup := by
  unfold countNames
  rw [← Array.foldl_toList]
  exact (foldl_incName_props cards.toList [] List.nodup_nil (by simp)).1

theorem countNames_sum (cards : Array CardDef) :
    ((countNames cards).map Prod.snd).sum = cards.size := by
  unfold countNames
  rw [← Array.foldl_toList]
  have h := (foldl_incName_props cards.toList [] List.nodup_nil (by simp)).2.2.1
  simpa using h

private theorem countNames_mem_iff (cards : Array CardDef) (name : String) (n : Nat) :
    (name, n) ∈ countNames cards ↔
      n = cards.toList.countP (fun c => c.name == name) ∧ 0 < n := by
  unfold countNames
  rw [← Array.foldl_toList]
  have h := foldl_incName_props cards.toList [] List.nodup_nil (by simp)
  rw [mem_iff_lookupNameCount h.1 h.2.1 name n, h.2.2.2 name]
  simp [lookupNameCount]

private theorem checkConstructedCounts_ok_iff (cards : Array CardDef)
    (counts : List (String × Nat)) :
    checkConstructedCounts cards counts = .ok () ↔
      ∀ name n, (name, n) ∈ counts →
        match
          (match cards.find? (fun c => c.name == name) with
           | some c => cardDeckCopyLimit? c
           | none => some 4) with
        | some maxAllowed => n ≤ maxAllowed
        | none => True := by
  induction counts with
  | nil =>
    simp [checkConstructedCounts]
  | cons p rest ih =>
    rcases p with ⟨name, n⟩
    unfold checkConstructedCounts
    dsimp only
    cases hfind : cards.find? (fun c => c.name == name) with
    | none =>
      by_cases hgt : n > 4
      · simp only [hgt, ↓reduceIte]
        constructor
        · intro herr; cases herr
        · intro hall
          have hle := hall name n List.mem_cons_self
          simp only [hfind] at hle
          omega
      · simp only [hgt, ↓reduceIte]
        rw [ih]
        constructor
        · intro h name' n' hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead
            simp only [hfind]
            omega
          · exact h name' n' htail
        · intro h name' n' htail
          exact h name' n' (List.mem_cons_of_mem _ htail)
    | some c =>
      dsimp only
      cases hlim : cardDeckCopyLimit? c with
      | none =>
        dsimp only
        rw [ih]
        constructor
        · intro h name' n' hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead
            simp only [hfind, hlim]
          · exact h name' n' htail
        · intro h name' n' htail
          exact h name' n' (List.mem_cons_of_mem _ htail)
      | some maxAllowed =>
        dsimp only
        by_cases hgt : n > maxAllowed
        · simp only [hgt, ↓reduceIte]
          constructor
          · intro herr; cases herr
          · intro hall
            have hle := hall name n List.mem_cons_self
            simp only [hfind, hlim] at hle
            omega
        · simp only [hgt, ↓reduceIte]
          rw [ih]
          constructor
          · intro h name' n' hmem
            rcases List.mem_cons.mp hmem with hhead | htail
            · cases hhead
              simp only [hfind, hlim]
              omega
            · exact h name' n' htail
          · intro h name' n' htail
            exact h name' n' (List.mem_cons_of_mem _ htail)

private theorem countP_pos_iff_exists_find? (cards : Array CardDef) (name : String) :
    0 < cards.toList.countP (fun c => c.name == name) ↔
      ∃ c, cards.find? (fun card => card.name == name) = some c := by
  constructor
  · intro hpos
    have hex : ∃ c ∈ cards.toList, (c.name == name) = true := List.countP_pos_iff.mp hpos
    rcases hex with ⟨c0, hc0, hname0⟩
    cases hfind : cards.find? (fun card => card.name == name) with
    | some c => exact ⟨c, rfl⟩
    | none =>
      have hnone := Array.find?_eq_none.mp hfind c0 (Array.mem_def.mpr hc0)
      simp [hname0] at hnone
  · rintro ⟨c, hfind⟩
    have hc : c ∈ cards := Array.mem_of_find?_eq_some hfind
    have hname : (c.name == name) = true :=
      Array.find?_some (p := fun (card : CardDef) => card.name == name) hfind
    exact List.countP_pos_iff.mpr ⟨c, Array.mem_def.mp hc, hname⟩

theorem validateDeck_ok_iff (fmt : Format) (cards : Array CardDef) :
    validateDeck fmt cards = .ok () ↔ DeckValid fmt cards := by
  unfold validateDeck DeckValid
  by_cases hsz : cards.size < fmt.minDeckSize
  · simp only [hsz, ↓reduceIte]
    constructor
    · intro h
      cases h
    · intro h
      omega
  · have hge : fmt.minDeckSize ≤ cards.size := Nat.le_of_not_lt hsz
    simp only [hsz, ↓reduceIte]
    cases fmt with
    | limited =>
      have hne : (Format.limited == Format.constructed) = false := rfl
      simp [hne, pure, Except.pure, hge]
    | constructed =>
      have heq : (Format.constructed == Format.constructed) = true := rfl
      simp only [heq, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      have hiff := checkConstructedCounts_ok_iff cards (countNames cards)
      cases hc : checkConstructedCounts cards (countNames cards) with
      | error e =>
        simp only [hc] at hiff ⊢
        constructor
        · intro h
          cases h
        · rintro ⟨_, hvalid⟩
          have hok : Except.error e = Except.ok () := hiff.mpr (by
            intro name n hmem
            have ⟨hcnt, hpos⟩ := (countNames_mem_iff cards name n).mp hmem
            have ⟨c, hfind⟩ := (countP_pos_iff_exists_find? cards name).mp (hcnt ▸ hpos)
            cases hlim : cardDeckCopyLimit? c with
            | none => simp only [hfind, hlim]
            | some maxAllowed =>
              simp only [hfind, hlim]
              rw [hcnt]
              exact hvalid trivial name c maxAllowed hfind hlim)
          cases hok
      | ok u =>
        cases u
        simp only [hc] at hiff ⊢
        have h := hiff.mp trivial
        constructor
        · intro _
          refine ⟨hge, fun _ name c maxAllowed hfind hlim => ?_⟩
          have hpos : 0 < cards.toList.countP (fun card => card.name == name) :=
            (countP_pos_iff_exists_find? cards name).mpr ⟨c, hfind⟩
          have hmem : (name, cards.toList.countP (fun card => card.name == name)) ∈ countNames cards :=
            (countNames_mem_iff cards name _).mpr ⟨rfl, hpos⟩
          have hcheck := h name _ hmem
          simp only [hfind, hlim] at hcheck
          exact hcheck
        · intro _
          trivial

theorem isLegalDeck_eq_true_iff (fmt : Format) (cards : Array CardDef) :
    isLegalDeck fmt cards = true ↔ DeckValid fmt cards := by
  rw [← validateDeck_ok_iff]
  unfold isLegalDeck
  cases validateDeck fmt cards with
  | ok u =>
    cases u
    simp
  | error _ =>
    simp

end Mtg.Engine
