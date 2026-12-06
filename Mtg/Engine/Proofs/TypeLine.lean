import Mtg.Engine.TypeLine

/-!
# TypeLine Contract Proofs (`Mtg.Engine.Proofs.TypeLine`)

Non-precompiled Tier-B kernel-checked post-condition theorem suite for
`Mtg.Engine.TypeLine` (`CardSubtype`).
-/

namespace Mtg.Engine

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

private def lowerBytes (s : String) : List Nat :=
  s.toByteArray.data.toList.map lowerByte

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

private theorem subtypeKey_bytes_of_cleanAscii (s : String) (h : isCleanAscii s = true) :
    (subtypeKey s).toByteArray.data.toList.map UInt8.toNat = lowerBytes s := by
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
  rw [hba]
  unfold lowerBytes
  simp only [List.map_map]
  apply List.map_congr_left
  intro b hb
  have hlt : b.toNat < 128 := hb128 b hb
  have hlo : lowerByte b < 128 := lowerByte_lt_128 b hlt
  exact Nat.mod_eq_of_lt (by omega)

/-! #### Fast fused-hash 256-bucket radix table injectivity certificate -/

private def hashLowerBytes : List Nat → Nat → Nat
  | [], h => h
  | b :: rest, h => hashLowerBytes rest ((h * 131 + b) % 1000000007)

private def lowerKeyHash (s : String) : Nat :=
  hashLowerBytes (lowerBytes s) 1

/-- Single-pass ASCII validation + 30-bit polynomial hash over `s.toByteArray`,
avoiding both repeated `String.toByteArray` unpacking and big-`Nat` arithmetic. -/
private def cleanHashAux : List UInt8 → Bool → Nat → Option Nat
  | [], _, h => some h
  | b :: rest, prevSp, h =>
    let n := b.toBitVec.toFin.val
    if Nat.beq n 32 then
      if prevSp then none
      else cleanHashAux rest true ((h * 131 + 32) % 1000000007)
    else if Nat.ble 33 n && Nat.ble n 126 then
      let lo := if Nat.ble 65 n && Nat.ble n 90 then n + 32 else n
      cleanHashAux rest false ((h * 131 + lo) % 1000000007)
    else none

private theorem cleanHashAux_some_spec (bs : List UInt8) (prevSp : Bool) (h k : Nat)
    (hres : cleanHashAux bs prevSp h = some k) :
    isCleanAsciiBytes bs prevSp = true ∧ k = hashLowerBytes (bs.map lowerByte) h := by
  induction bs generalizing prevSp h with
  | nil =>
    simp only [cleanHashAux, Option.some.injEq] at hres
    exact ⟨rfl, hres.symm⟩
  | cons b rest ih =>
    unfold cleanHashAux at hres
    dsimp only at hres
    have hval : b.toBitVec.toFin.val = b.toNat := rfl
    rw [hval] at hres
    by_cases h32 : b.toNat = 32
    · have hbeqN : Nat.beq b.toNat 32 = true := by simp [h32]
      have hbeqB : (b.toNat == 32) = true := beq_iff_eq.mpr h32
      simp only [hbeqN, ↓reduceIte] at hres
      cases prevSp with
      | true => simp at hres
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hres
        have ⟨hcl, hk⟩ := ih true ((h * 131 + 32) % 1000000007) hres
        have hlo32 : lowerByte b = 32 := by simp [lowerByte, h32]
        refine ⟨?_, ?_⟩
        · unfold isCleanAsciiBytes
          simp [hbeqB, hcl]
        · simpa [List.map_cons, hashLowerBytes, hlo32] using hk
    · have hbeqN : Nat.beq b.toNat 32 = false := beq_false_of_ne h32
      have hbeqB : (b.toNat == 32) = false := beq_false_of_ne h32
      simp only [hbeqN, Bool.false_eq_true, ↓reduceIte] at hres
      by_cases hrng : (Nat.ble 33 b.toNat && Nat.ble b.toNat 126) = true
      · simp only [hrng, ↓reduceIte] at hres
        have hloEq : (if (Nat.ble 65 b.toNat && Nat.ble b.toNat 90) = true then b.toNat + 32 else b.toNat) =
            lowerByte b := by
          unfold lowerByte
          simp only [Nat.ble_eq, Bool.and_eq_true, decide_eq_true_eq]
        rw [hloEq] at hres
        have ⟨hcl, hk⟩ := ih false ((h * 131 + lowerByte b) % 1000000007) hres
        have hrng' : (decide (33 ≤ b.toNat) && decide (b.toNat ≤ 126)) = true := by
          simpa [Nat.ble_eq] using hrng
        refine ⟨?_, ?_⟩
        · unfold isCleanAsciiBytes
          simp [hbeqB, hrng', hcl]
        · simpa [List.map_cons, hashLowerBytes] using hk
      · have hrngf : (Nat.ble 33 b.toNat && Nat.ble b.toNat 126) = false :=
          Bool.eq_false_iff.mpr hrng
        simp only [hrngf, Bool.false_eq_true, ↓reduceIte] at hres
        cases hres

private structure Quad (α : Type _) where
  a : α
  b : α
  c : α
  d : α

private def Quad.empty {α : Type _} (x : α) : Quad α := ⟨x, x, x, x⟩

private def Quad.get {α : Type _} (i : Nat) (q : Quad α) : α :=
  match i with
  | 0 => q.a
  | 1 => q.b
  | 2 => q.c
  | _ => q.d

private def Quad.update {α : Type _} (i : Nat) (f : α → Option α) (q : Quad α) : Option (Quad α) :=
  match i with
  | 0 => match f q.a with | some v => some { q with a := v } | none => none
  | 1 => match f q.b with | some v => some { q with b := v } | none => none
  | 2 => match f q.c with | some v => some { q with c := v } | none => none
  | _ => match f q.d with | some v => some { q with d := v } | none => none

private theorem Quad.update_spec {α : Type _} (i : Nat) (hi : i < 4)
    (f : α → Option α) (q q' : Quad α) (h : q.update i f = some q') :
    f (q.get i) = some (q'.get i) ∧
    ∀ j, j < 4 → j ≠ i → q'.get j = q.get j := by
  have hiCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hiCases with rfl | rfl | rfl | rfl
  · unfold update at h
    cases hf : f q.a with
    | none => rw [hf] at h; cases h
    | some v =>
      rw [hf] at h; cases h
      refine ⟨hf, fun j hj hne => ?_⟩
      have hjCases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hjCases with rfl | rfl | rfl <;> rfl
  · unfold update at h
    cases hf : f q.b with
    | none => rw [hf] at h; cases h
    | some v =>
      rw [hf] at h; cases h
      refine ⟨hf, fun j hj hne => ?_⟩
      have hjCases : j = 0 ∨ j = 2 ∨ j = 3 := by omega
      rcases hjCases with rfl | rfl | rfl <;> rfl
  · unfold update at h
    cases hf : f q.c with
    | none => rw [hf] at h; cases h
    | some v =>
      rw [hf] at h; cases h
      refine ⟨hf, fun j hj hne => ?_⟩
      have hjCases : j = 0 ∨ j = 1 ∨ j = 3 := by omega
      rcases hjCases with rfl | rfl | rfl <;> rfl
  · unfold update at h
    cases hf : f q.d with
    | none => rw [hf] at h; cases h
    | some v =>
      rw [hf] at h; cases h
      refine ⟨hf, fun j hj hne => ?_⟩
      have hjCases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hjCases with rfl | rfl | rfl <;> rfl

private def lookupBucket (k : Nat) : List (Nat × String) → Option String
  | [] => none
  | (k0, n0) :: rest => if Nat.beq k k0 then some n0 else lookupBucket k rest

private def insertBucket (k : Nat) (name : String) :
    List (Nat × String) → Option (List (Nat × String))
  | [] => some [(k, name)]
  | (k0, n0) :: rest =>
    if Nat.beq k k0 then
      if n0 == name then some ((k0, n0) :: rest) else none
    else
      match insertBucket k name rest with
      | some rest' => some ((k0, n0) :: rest')
      | none => none

private theorem insertBucket_spec (k : Nat) (name : String) (b b' : List (Nat × String))
    (h : insertBucket k name b = some b') :
    lookupBucket k b' = some name ∧
    ∀ k' v, lookupBucket k' b = some v → lookupBucket k' b' = some v := by
  induction b generalizing b' with
  | nil =>
    simp only [insertBucket, Option.some.injEq] at h
    subst h
    refine ⟨?_, fun _ _ hv => by cases hv⟩
    simp [lookupBucket]
  | cons hd rest ih =>
    rcases hd with ⟨k0, n0⟩
    unfold insertBucket at h
    by_cases hk : k = k0
    · subst hk
      have hbeq : Nat.beq k k = true := by simp
      simp only [hbeq, ↓reduceIte] at h
      by_cases hn : (n0 == name) = true
      · simp only [hn, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨?_, fun _ _ hv => hv⟩
        simp [lookupBucket, eq_of_beq hn]
      · simp [hn] at h
    · have hbeq : Nat.beq k k0 = false := beq_false_of_ne hk
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      cases hrest : insertBucket k name rest with
      | none => rw [hrest] at h; cases h
      | some rest' =>
        rw [hrest] at h; cases h
        have ⟨hself, hpres⟩ := ih rest' hrest
        refine ⟨?_, ?_⟩
        · simp [lookupBucket, hbeq, hself]
        · intro k' v hv
          unfold lookupBucket at hv ⊢
          by_cases hk' : k' = k0
          · subst hk'
            have hbeq' : Nat.beq k' k' = true := by simp
            simp only [hbeq', ↓reduceIte] at hv ⊢
            exact hv
          · have hbeq' : Nat.beq k' k0 = false := beq_false_of_ne hk'
            simp only [hbeq', Bool.false_eq_true, ↓reduceIte] at hv ⊢
            exact hpres k' v hv

private abbrev HashTable := Quad (Quad (Quad (Quad (List (Nat × String)))))

private def emptyTable : HashTable :=
  Quad.empty (Quad.empty (Quad.empty (Quad.empty [])))

private def lookupTable (k : Nat) (t : HashTable) : Option String :=
  lookupBucket k
    ((((t.get (k % 4)).get ((k / 4) % 4)).get ((k / 16) % 4)).get ((k / 64) % 4))

private def insertTable (k : Nat) (name : String) (t : HashTable) : Option HashTable :=
  t.update (k % 4) fun q1 =>
    q1.update ((k / 4) % 4) fun q2 =>
      q2.update ((k / 16) % 4) fun q3 =>
        q3.update ((k / 64) % 4) (insertBucket k name)

private theorem insertTable_spec (k : Nat) (name : String) (t t' : HashTable)
    (h : insertTable k name t = some t') :
    lookupTable k t' = some name ∧
    ∀ k' v, lookupTable k' t = some v → lookupTable k' t' = some v := by
  have ⟨h1, ho1⟩ := Quad.update_spec (k % 4) (by omega) _ t t' h
  have ⟨h2, ho2⟩ := Quad.update_spec ((k / 4) % 4) (by omega) _ _ _ h1
  have ⟨h3, ho3⟩ := Quad.update_spec ((k / 16) % 4) (by omega) _ _ _ h2
  have ⟨h4, ho4⟩ := Quad.update_spec ((k / 64) % 4) (by omega) _ _ _ h3
  have ⟨hbSelf, hbPres⟩ := insertBucket_spec k name _ _ h4
  refine ⟨hbSelf, fun k' v hv => ?_⟩
  unfold lookupTable at hv ⊢
  by_cases hc1 : k' % 4 = k % 4
  · rw [hc1] at hv ⊢
    by_cases hc2 : (k' / 4) % 4 = (k / 4) % 4
    · rw [hc2] at hv ⊢
      by_cases hc3 : (k' / 16) % 4 = (k / 16) % 4
      · rw [hc3] at hv ⊢
        by_cases hc4 : (k' / 64) % 4 = (k / 64) % 4
        · rw [hc4] at hv ⊢
          exact hbPres k' v hv
        · rw [ho4 ((k' / 64) % 4) (by omega) hc4]
          exact hv
      · rw [ho3 ((k' / 16) % 4) (by omega) hc3]
        exact hv
    · rw [ho2 ((k' / 4) % 4) (by omega) hc2]
      exact hv
  · rw [ho1 (k' % 4) (by omega) hc1]
    exact hv

private def HashTable.Valid (t : HashTable) (S : String → Prop) : Prop :=
  ∀ s, S s → isCleanAscii s = true ∧ lookupTable (lowerKeyHash s) t = some s

private def insertChunk : List String → Option HashTable → Option HashTable
  | [], ot => ot
  | _ :: _, none => none
  | n :: rest, some t =>
    match cleanHashAux n.toByteArray.data.toList true 1 with
    | none => none
    | some k => insertChunk rest (insertTable k n t)

private def checkSubtypeChunks : List (List String) → Option HashTable → Option HashTable
  | [], ot => ot
  | ch :: rest, ot => checkSubtypeChunks rest (insertChunk ch ot)

private theorem insertChunk_valid (ch : List String) (t t' : HashTable) (S : String → Prop)
    (hvalid : HashTable.Valid t S) (hres : insertChunk ch (some t) = some t') :
    HashTable.Valid t' (fun s => S s ∨ s ∈ ch) := by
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
    cases hch : cleanHashAux n.toByteArray.data.toList true 1 with
    | none =>
      rw [hch] at hres
      cases hres
    | some k =>
      rw [hch] at hres
      dsimp only at hres
      have ⟨hcl, hk⟩ := cleanHashAux_some_spec n.toByteArray.data.toList true 1 k hch
      have hkEq : k = lowerKeyHash n := hk
      cases hins : insertTable k n t with
      | none =>
        rw [hins] at hres
        cases rest <;> cases hres
      | some t1 =>
        rw [hins] at hres
        have ⟨hself, hpres⟩ := insertTable_spec k n t t1 hins
        have ht1 : HashTable.Valid t1 (fun s => S s ∨ s = n) := by
          intro s hs
          rcases hs with hs | rfl
          · have ⟨h1, h2⟩ := hvalid s hs
            exact ⟨h1, hpres _ _ h2⟩
          · exact ⟨hcl, hkEq ▸ hself⟩
        have hfinal := ih t1 (fun s => S s ∨ s = n) ht1 hres
        intro s hs
        apply hfinal s
        rcases hs with hs | hs
        · exact Or.inl (Or.inl hs)
        · rcases List.mem_cons.mp hs with rfl | hrest
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr hrest

private theorem checkSubtypeChunks_valid (chs : List (List String)) (t t' : HashTable)
    (S : String → Prop) (hvalid : HashTable.Valid t S)
    (hres : checkSubtypeChunks chs (some t) = some t') :
    HashTable.Valid t' (fun s => S s ∨ ∃ ch ∈ chs, s ∈ ch) := by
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
    (checkSubtypeChunks subtypeNameChunks (some emptyTable)).isSome = true :=
  rfl

private theorem subtypeKey_inj_on_canonical :
    ∀ s₁ s₂, isCanonicalName s₁ = true → isCanonicalName s₂ = true →
      subtypeKey s₁ = subtypeKey s₂ → s₁ = s₂ := by
  cases hres : checkSubtypeChunks subtypeNameChunks (some emptyTable) with
  | none =>
    have hok := subtypeNameChunks_keys_ok
    rw [hres] at hok
    cases hok
  | some t =>
    have hvalid := checkSubtypeChunks_valid subtypeNameChunks emptyTable t (fun _ => False)
      (fun _ hf => False.elim hf) hres
    intro s₁ s₂ h1 h2 hkey
    have ⟨hc1, hl1⟩ := hvalid s₁ (Or.inr ((isCanonicalName_iff_mem_chunks s₁).mp h1))
    have ⟨hc2, hl2⟩ := hvalid s₂ (Or.inr ((isCanonicalName_iff_mem_chunks s₂).mp h2))
    have hbytes : lowerBytes s₁ = lowerBytes s₂ := by
      rw [← subtypeKey_bytes_of_cleanAscii s₁ hc1,
          ← subtypeKey_bytes_of_cleanAscii s₂ hc2, hkey]
    have hhash : lowerKeyHash s₁ = lowerKeyHash s₂ := by
      unfold lowerKeyHash
      rw [hbytes]
    rw [hhash] at hl1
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
  cases hsome : subtypeEntries.find? (fun (e : SubtypeEntry) => e.name == name) with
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
    have hname : e.name = name :=
      eq_of_beq (Array.find?_some (p := fun (e : SubtypeEntry) => e.name == name) hsome)
    have hget : (subtypeByCanonicalKey.get).get? (subtypeKey name) = some e := by
      rw [← hname]
      exact subtypeByCanonicalKey_get?_entry he
    unfold ofOracle?
    dsimp only
    rw [hget]

theorem ofName?_of_canonical_name (name : String) (h : isCanonicalName name = true) :
    ofName? name = some (ofName name h) := by
  cases hsome : subtypeEntries.find? (fun (e : SubtypeEntry) => e.name == name) with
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
    have hname : e.name = name :=
      eq_of_beq (Array.find?_some (p := fun (e : SubtypeEntry) => e.name == name) hsome)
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

end Mtg.Engine
