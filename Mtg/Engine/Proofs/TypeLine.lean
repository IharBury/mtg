import Mtg.Engine.TypeLine
import Lean.Elab.Tactic.Basic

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

private def lowerCode (n : Nat) : Nat :=
  if 65 ≤ n && n ≤ 90 then n + 32 else n

private theorem lowerCode_lt_128 (n : Nat) (hn : n < 128) : lowerCode n < 128 := by
  unfold lowerCode
  split
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    omega
  · exact hn

private theorem char_ofNat_val_toNat (n : Nat) (hn : n < 128) :
    (Char.ofNat n).val.toNat = n := by
  have hvalid : Nat.isValidChar n := Or.inl (by omega)
  unfold Char.ofNat
  simp only [hvalid, ↓reduceDIte]
  rfl

private theorem char_toLower_ofNat_ascii (n : Nat) (hn : n < 128) :
    (Char.ofNat n).toLower = Char.ofNat (lowerCode n) := by
  have hval : (Char.ofNat n).val.toNat = n := char_ofNat_val_toNat n hn
  have hlo : lowerCode n < 128 := lowerCode_lt_128 n hn
  have hloVal : (Char.ofNat (lowerCode n)).val.toNat = lowerCode n :=
    char_ofNat_val_toNat (lowerCode n) hlo
  apply Char.ext
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (Char.ofNat n).toLower.val.toNat = (Char.ofNat (lowerCode n)).val.toNat
  rw [hloVal]
  unfold Char.toLower lowerCode
  have hA : ('A' : Char).val.toNat = 65 := rfl
  have hZ : ('Z' : Char).val.toNat = 90 := rfl
  have hdiff : (('a' : Char).val - ('A' : Char).val).toNat = 32 := rfl
  by_cases hup : 65 ≤ n ∧ n ≤ 90
  · have hcond1 : (Char.ofNat n).val ≥ 'A'.val ∧ (Char.ofNat n).val ≤ 'Z'.val := by
      constructor
      · rw [ge_iff_le, UInt32.le_iff_toNat_le, hA, hval]; exact hup.1
      · rw [UInt32.le_iff_toNat_le, hZ, hval]; exact hup.2
    have hcond2 : (65 ≤ n && n ≤ 90) = true := by simp [hup.1, hup.2]
    simp only [hcond1, and_self, ↓reduceDIte, hcond2, ↓reduceIte]
    have hsz : UInt32.size = 4294967296 := rfl
    rw [UInt32.toNat_add, hval, hdiff, Nat.mod_eq_of_lt (by omega)]
  · have hcond1 : ¬ ((Char.ofNat n).val ≥ 'A'.val ∧ (Char.ofNat n).val ≤ 'Z'.val) := by
      intro ⟨h1, h2⟩
      rw [ge_iff_le, UInt32.le_iff_toNat_le, hA, hval] at h1
      rw [UInt32.le_iff_toNat_le, hZ, hval] at h2
      exact hup ⟨h1, h2⟩
    have hcond2 : (65 ≤ n && n ≤ 90) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [hcond1, ↓reduceDIte, hcond2, Bool.false_eq_true, ↓reduceIte, hval]

private def isCleanCodes : List Nat → Bool → Bool
  | [], _ => true
  | n :: rest, prevSp =>
    if n == 32 then !prevSp && isCleanCodes rest true
    else (33 ≤ n && n ≤ 126) && isCleanCodes rest false

private theorem isCleanCodes_lt_128 {ns : List Nat} {prevSp : Bool}
    (h : isCleanCodes ns prevSp = true) : ∀ n ∈ ns, n < 128 := by
  induction ns generalizing prevSp with
  | nil => intro _ hn; cases hn
  | cons n rest ih =>
    intro n' hn'
    unfold isCleanCodes at h
    by_cases h32 : n = 32
    · have hbeq : (n == 32) = true := beq_iff_eq.mpr h32
      simp only [hbeq, ↓reduceIte, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hn' with rfl | hrest
      · omega
      · exact ih h.2 n' hrest
    · have hbeq : (n == 32) = false := beq_false_of_ne h32
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hn' with rfl | hrest
      · omega
      · exact ih h.2 n' hrest

private theorem subtypeKey_go_cleanCodes (ns : List Nat) (acc : List Char) (sp : Bool)
    (hclean : isCleanCodes ns sp = true)
    (hsp : sp = false → acc.isEmpty = false) :
    subtypeKey.go (ns.map Char.ofNat) acc sp =
      acc.reverse ++ (ns.map lowerCode).map Char.ofNat := by
  induction ns generalizing acc sp with
  | nil => simp [subtypeKey.go]
  | cons n rest ih =>
    unfold isCleanCodes at hclean
    simp only [List.map_cons, subtypeKey.go]
    have hn128 : n < 128 := by
      by_cases h32 : n = 32
      · omega
      · have hbeq : (n == 32) = false := beq_false_of_ne h32
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hclean
        omega
    have hval : (Char.ofNat n).val.toNat = n := char_ofNat_val_toNat n hn128
    have hnotCurly : (Char.ofNat n == '\u2019' || Char.ofNat n == '\u2018') = false := by
      have h1 : ('\u2019' : Char).val.toNat = 8217 := rfl
      have h2 : ('\u2018' : Char).val.toNat = 8216 := rfl
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      constructor <;> intro heq <;> have hv := congrArg (fun c => c.val.toNat) heq <;>
        rw [hval] at hv <;> omega
    simp only [hnotCurly, Bool.false_eq_true, ↓reduceIte]
    by_cases h32 : n = 32
    · have hbeq : (n == 32) = true := beq_iff_eq.mpr h32
      simp only [hbeq, ↓reduceIte, Bool.and_eq_true] at hclean
      have hspFalse : sp = false := by
        cases sp
        · rfl
        · simp at hclean
      have haccNe : acc.isEmpty = false := hsp hspFalse
      have hcharSp : Char.ofNat n = ' ' := by rw [h32]
      have hlowerSp : lowerCode n = 32 := by simp [lowerCode, h32]
      have hws : (Char.ofNat n == ' ' || Char.ofNat n == '\n' || Char.ofNat n == '\t') = true := by
        simp [hcharSp]
      simp only [hws, ↓reduceIte, hspFalse, haccNe, Bool.or_self, Bool.false_eq_true]
      rw [ih (' ' :: acc) true hclean.2 (by intro h; cases h)]
      have hch32 : Char.ofNat 32 = ' ' := rfl
      simp [List.reverse_cons, List.append_assoc, hlowerSp, hch32]
    · have hbeq : (n == 32) = false := beq_false_of_ne h32
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hclean
      have hnotWs : (Char.ofNat n == ' ' || Char.ofNat n == '\n' || Char.ofNat n == '\t') = false := by
        have h1 : (' ' : Char).val.toNat = 32 := rfl
        have h2 : ('\n' : Char).val.toNat = 10 := rfl
        have h3 : ('\t' : Char).val.toNat = 9 := rfl
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro heq <;>
          have hv := congrArg (fun c => c.val.toNat) heq <;>
          rw [hval] at hv <;> omega
      simp only [hnotWs, Bool.false_eq_true, ↓reduceIte, char_toLower_ofNat_ascii n hn128]
      rw [ih (Char.ofNat (lowerCode n) :: acc) false hclean.2 (by intro _; rfl)]
      simp [List.reverse_cons, List.append_assoc]

private theorem subtypeKey_codes_of_cleanCodes (ns : List Nat) (h : isCleanCodes ns true = true) :
    (subtypeKey (String.ofList (ns.map Char.ofNat))).toList.map (fun c => c.val.toNat) =
      ns.map lowerCode := by
  unfold subtypeKey
  rw [String.toList_ofList, String.toList_ofList,
      subtypeKey_go_cleanCodes ns [] true h (by intro h'; cases h')]
  simp only [List.reverse_nil, List.nil_append, List.map_map]
  have hlt := isCleanCodes_lt_128 h
  apply List.map_congr_left
  intro n hn
  exact char_ofNat_val_toNat (lowerCode n) (lowerCode_lt_128 n (hlt n hn))

/-! #### Division-free, hash-free base-128 balanced-BST injectivity certificate -/

private def packBase128 : List Nat → Nat → Nat
  | [], acc => acc
  | n :: rest, acc => packBase128 rest (Nat.add (Nat.mul acc 128) n)

private theorem packBase128_append (xs : List Nat) (x acc : Nat) :
    packBase128 (xs ++ [x]) acc = packBase128 xs acc * 128 + x := by
  induction xs generalizing acc with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.cons_append, packBase128]
    exact ih _

private theorem packBase128_pos (xs : List Nat) (acc : Nat) (hacc : 1 ≤ acc) :
    1 ≤ packBase128 xs acc := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons n rest ih =>
    unfold packBase128
    have hnext : 1 ≤ Nat.add (Nat.mul acc 128) n := by
      change 1 ≤ acc * 128 + n
      omega
    exact ih _ hnext

private theorem packBase128_inj_rev (rxs rys : List Nat)
    (hrxs : ∀ n ∈ rxs, n < 128) (hrys : ∀ n ∈ rys, n < 128)
    (heq : packBase128 rxs.reverse 1 = packBase128 rys.reverse 1) : rxs = rys := by
  induction rxs generalizing rys with
  | nil =>
    cases rys with
    | nil => rfl
    | cons y rys' =>
      simp only [List.reverse_nil, List.reverse_cons, packBase128_append] at heq
      have hpos := packBase128_pos rys'.reverse 1 (Nat.le_refl 1)
      simp only [packBase128] at heq
      omega
  | cons x rxs' ih =>
    cases rys with
    | nil =>
      simp only [List.reverse_nil, List.reverse_cons, packBase128_append] at heq
      have hpos := packBase128_pos rxs'.reverse 1 (Nat.le_refl 1)
      simp only [packBase128] at heq
      omega
    | cons y rys' =>
      simp only [List.reverse_cons, packBase128_append] at heq
      have hx : x < 128 := hrxs x List.mem_cons_self
      have hy : y < 128 := hrys y List.mem_cons_self
      have hxy : x = y := by omega
      have hpref : packBase128 rxs'.reverse 1 = packBase128 rys'.reverse 1 := by omega
      have htl := ih rys'
        (fun n hn => hrxs n (List.mem_cons_of_mem x hn))
        (fun n hn => hrys n (List.mem_cons_of_mem y hn))
        hpref
      rw [hxy, htl]

private theorem packBase128_inj (xs ys : List Nat)
    (hxs : ∀ n ∈ xs, n < 128) (hys : ∀ n ∈ ys, n < 128)
    (heq : packBase128 xs 1 = packBase128 ys 1) : xs = ys := by
  have hrev := packBase128_inj_rev xs.reverse ys.reverse
    (fun n hn => hxs n (List.mem_reverse.mp hn))
    (fun n hn => hys n (List.mem_reverse.mp hn))
    (by simpa using heq)
  exact List.reverse_inj.mp hrev

/-- Single-pass ASCII validation + base-128 exact packing of `(lowercased, original)`
codepoints using only `Nat.beq`, `Nat.ble`, `Nat.add`, and `Nat.mul` (zero division,
modulo, hashing, or `ByteArray` construction). -/
private def cleanPackNats : List Nat → Bool → Nat → Nat → Nat × Nat
  | [], _, loAcc, rawAcc => (loAcc, rawAcc)
  | n :: rest, prevSp, loAcc, rawAcc =>
    match Nat.ble 97 n with
    | true =>
      match Nat.ble n 126 with
      | true =>
        cleanPackNats rest false
          (Nat.add (Nat.mul loAcc 128) n) (Nat.add (Nat.mul rawAcc 128) n)
      | false => (0, 0)
    | false =>
      match Nat.ble 65 n with
      | true =>
        match Nat.ble n 90 with
        | true =>
          cleanPackNats rest false
            (Nat.add (Nat.mul loAcc 128) (Nat.add n 32)) (Nat.add (Nat.mul rawAcc 128) n)
        | false =>
          cleanPackNats rest false
            (Nat.add (Nat.mul loAcc 128) n) (Nat.add (Nat.mul rawAcc 128) n)
      | false =>
        match Nat.beq n 32 with
        | true =>
          match prevSp with
          | true => (0, 0)
          | false =>
            cleanPackNats rest true
              (Nat.add (Nat.mul loAcc 128) 32) (Nat.add (Nat.mul rawAcc 128) 32)
        | false =>
          match Nat.ble 33 n with
          | true =>
            cleanPackNats rest false
              (Nat.add (Nat.mul loAcc 128) n) (Nat.add (Nat.mul rawAcc 128) n)
          | false => (0, 0)

private theorem cleanPackNats_spec (ns : List Nat) (prevSp : Bool) (loAcc rawAcc lo raw : Nat)
    (hres : cleanPackNats ns prevSp loAcc rawAcc = (lo, raw)) (hne : lo ≠ 0) :
    isCleanCodes ns prevSp = true ∧
    lo = packBase128 (ns.map lowerCode) loAcc ∧
    raw = packBase128 ns rawAcc := by
  induction ns generalizing prevSp loAcc rawAcc with
  | nil =>
    simp only [cleanPackNats, Prod.mk.injEq] at hres
    exact ⟨rfl, hres.1.symm, hres.2.symm⟩
  | cons n rest ih =>
    unfold cleanPackNats at hres
    cases h97 : Nat.ble 97 n with
    | true =>
      rw [h97] at hres
      have hge97 : 97 ≤ n := Nat.ble_eq.mp h97
      cases h126 : Nat.ble n 126 with
      | true =>
        rw [h126] at hres
        have hle126 : n ≤ 126 := Nat.ble_eq.mp h126
        have ⟨hcl, hlo, hraw⟩ := ih false _ _ hres
        have hloN : lowerCode n = n := by
          unfold lowerCode
          have hcond : (65 ≤ n && n ≤ 90) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          simp [hcond]
        have hcl' : isCleanCodes (n :: rest) prevSp = true := by
          unfold isCleanCodes
          have h32 : (n == 32) = false := beq_false_of_ne (by omega)
          have hrng : (33 ≤ n && n ≤ 126) = true := by simp; omega
          simp [h32, hrng, hcl]
        exact ⟨hcl', by simpa [packBase128, hloN] using hlo, by simpa [packBase128] using hraw⟩
      | false =>
        rw [h126] at hres
        cases hres
        exact absurd rfl hne
    | false =>
      rw [h97] at hres
      have hlt97 : n < 97 := by
        have hnot : ¬ (97 ≤ n) := fun h => by rw [Nat.ble_eq.mpr h] at h97; cases h97
        omega
      cases h65 : Nat.ble 65 n with
      | true =>
        rw [h65] at hres
        have hge65 : 65 ≤ n := Nat.ble_eq.mp h65
        cases h90 : Nat.ble n 90 with
        | true =>
          rw [h90] at hres
          have hle90 : n ≤ 90 := Nat.ble_eq.mp h90
          have ⟨hcl, hlo, hraw⟩ := ih false _ _ hres
          have hloN : lowerCode n = n + 32 := by
            unfold lowerCode
            have hcond : (65 ≤ n && n ≤ 90) = true := by simp [hge65, hle90]
            simp [hcond]
          have hcl' : isCleanCodes (n :: rest) prevSp = true := by
            unfold isCleanCodes
            have h32 : (n == 32) = false := beq_false_of_ne (by omega)
            have hrng : (33 ≤ n && n ≤ 126) = true := by simp; omega
            simp [h32, hrng, hcl]
          exact ⟨hcl', by simpa [packBase128, hloN] using hlo, by simpa [packBase128] using hraw⟩
        | false =>
          rw [h90] at hres
          have hgt90 : 90 < n := by
            have hnot : ¬ (n ≤ 90) := fun h => by rw [Nat.ble_eq.mpr h] at h90; cases h90
            omega
          have ⟨hcl, hlo, hraw⟩ := ih false _ _ hres
          have hloN : lowerCode n = n := by
            unfold lowerCode
            have hcond : (65 ≤ n && n ≤ 90) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            simp [hcond]
          have hcl' : isCleanCodes (n :: rest) prevSp = true := by
            unfold isCleanCodes
            have h32 : (n == 32) = false := beq_false_of_ne (by omega)
            have hrng : (33 ≤ n && n ≤ 126) = true := by simp; omega
            simp [h32, hrng, hcl]
          exact ⟨hcl', by simpa [packBase128, hloN] using hlo, by simpa [packBase128] using hraw⟩
      | false =>
        rw [h65] at hres
        have hlt65 : n < 65 := by
          have hnot : ¬ (65 ≤ n) := fun h => by rw [Nat.ble_eq.mpr h] at h65; cases h65
          omega
        cases h32 : Nat.beq n 32 with
        | true =>
          rw [h32] at hres
          have heq32 : n = 32 := Nat.eq_of_beq_eq_true h32
          cases prevSp with
          | true =>
            cases hres
            exact absurd rfl hne
          | false =>
            have ⟨hcl, hlo, hraw⟩ := ih true _ _ hres
            have hloN : lowerCode n = 32 := by simp [lowerCode, heq32]
            have hcl' : isCleanCodes (n :: rest) false = true := by
              unfold isCleanCodes
              simp [heq32, hcl]
            exact ⟨hcl', by simpa [packBase128, hloN] using hlo,
              by simpa [packBase128, heq32] using hraw⟩
        | false =>
          rw [h32] at hres
          have hne32 : n ≠ 32 := Nat.ne_of_beq_eq_false h32
          cases h33 : Nat.ble 33 n with
          | true =>
            rw [h33] at hres
            have hge33 : 33 ≤ n := Nat.ble_eq.mp h33
            have ⟨hcl, hlo, hraw⟩ := ih false _ _ hres
            have hloN : lowerCode n = n := by
              unfold lowerCode
              have hcond : (65 ≤ n && n ≤ 90) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
              simp [hcond]
            have hcl' : isCleanCodes (n :: rest) prevSp = true := by
              unfold isCleanCodes
              have h32b : (n == 32) = false := beq_false_of_ne hne32
              have hrng : (33 ≤ n && n ≤ 126) = true := by simp; omega
              simp [h32b, hrng, hcl]
            exact ⟨hcl', by simpa [packBase128, hloN] using hlo, by simpa [packBase128] using hraw⟩
          | false =>
            rw [h33] at hres
            cases hres
            exact absurd rfl hne

/-- Untrusted balanced BST witness mapping base-128 lowercased key -> base-128 canonical name.
Because `NatTree.lookup t` is a pure function, checking `t.lookup lo = raw` for every
canonical subtype directly certifies injectivity without requiring any BST-ordering invariant. -/
private inductive NatTree where
  | leaf
  | node (key val : Nat) (left right : NatTree)

private def NatTree.lookup : NatTree → Nat → Nat
  | .leaf, _ => 0
  | .node k v l r, x =>
    match Nat.ble x k with
    | true =>
      match Nat.beq x k with
      | true => v
      | false => l.lookup x
    | false => r.lookup x

private def checkNatList (t : NatTree) : List (List Nat) → Bool
  | [] => true
  | ns :: rest =>
    match cleanPackNats ns true 1 1 with
    | (0, _) => false
    | (lo, raw) =>
      match Nat.beq (t.lookup lo) raw with
      | true => checkNatList t rest
      | false => false

private def checkNatChunks (t : NatTree) : List (List (List Nat)) → Bool
  | [] => true
  | ch :: rest =>
    match checkNatList t ch with
    | true => checkNatChunks t rest
    | false => false

private theorem checkNatList_spec (t : NatTree) (ch : List (List Nat))
    (h : checkNatList t ch = true) :
    ∀ ns ∈ ch,
      isCleanCodes ns true = true ∧
      t.lookup (packBase128 (ns.map lowerCode) 1) = packBase128 ns 1 := by
  induction ch with
  | nil => intro _ hmem; cases hmem
  | cons ns rest ih =>
    unfold checkNatList at h
    cases hpack : cleanPackNats ns true 1 1 with
    | mk lo raw =>
      rw [hpack] at h
      cases lo with
      | zero => cases h
      | succ lo' =>
        simp only at h
        have hne : lo' + 1 ≠ 0 := Nat.succ_ne_zero lo'
        have ⟨hcl, hlo, hraw⟩ := cleanPackNats_spec ns true 1 1 (lo' + 1) raw hpack hne
        cases hbeq : Nat.beq (t.lookup (lo' + 1)) raw with
        | false => rw [hbeq] at h; cases h
        | true =>
          rw [hbeq] at h
          have hlkeq : t.lookup (lo' + 1) = raw := Nat.eq_of_beq_eq_true hbeq
          intro ns' hmem
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact ⟨hcl, by rw [← hlo, ← hraw]; exact hlkeq⟩
          · exact ih h ns' hrest

private theorem checkNatChunks_spec (t : NatTree) (chs : List (List (List Nat)))
    (h : checkNatChunks t chs = true) :
    ∀ ch ∈ chs, ∀ ns ∈ ch,
      isCleanCodes ns true = true ∧
      t.lookup (packBase128 (ns.map lowerCode) 1) = packBase128 ns 1 := by
  induction chs with
  | nil => intro _ hch; cases hch
  | cons ch rest ih =>
    unfold checkNatChunks at h
    cases hch : checkNatList t ch with
    | false => rw [hch] at h; cases h
    | true =>
      rw [hch] at h
      intro ch' hmem ns hns
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact checkNatList_spec t ch' hch ns hns
      · exact ih h ch' hrest ns hns

private def buildBalancedNatTree (arr : Array (Nat × Nat)) : Nat → Nat → Nat → NatTree
  | 0, _, _ => .leaf
  | fuel + 1, lo, hi =>
    if lo >= hi then .leaf
    else
      let mid := (lo + hi) / 2
      if h : mid < arr.size then
        let (k, v) := arr[mid]
        .node k v (buildBalancedNatTree arr fuel lo mid) (buildBalancedNatTree arr fuel (mid + 1) hi)
      else .leaf

private def natTreeToExpr : NatTree → Lean.Expr
  | .leaf => Lean.mkConst ``NatTree.leaf
  | .node k v l r =>
    Lean.mkApp4 (Lean.mkConst ``NatTree.node) (Lean.mkNatLit k) (Lean.mkNatLit v)
      (natTreeToExpr l) (natTreeToExpr r)

private def buildSubtypeWitness : List (List (List Nat)) × NatTree :=
  let natChunks := subtypeNameChunks.map (List.map (fun s => s.toList.map (·.val.toNat)))
  let pairs := (natChunks.flatten.map fun ns => cleanPackNats ns true 1 1).toArray
  let sorted := pairs.qsort (fun a b => a.1 < b.1)
  let dedup := sorted.foldl (fun (acc : Array (Nat × Nat)) p =>
    match acc.back? with
    | some prev => if prev.1 == p.1 then acc else acc.push p
    | none => acc.push p) #[]
  (natChunks, buildBalancedNatTree dedup 20 0 dedup.size)

local elab "mk_subtype_nat_chunks" : term =>
  return Lean.toExpr buildSubtypeWitness.1

local elab "mk_subtype_nat_tree" : term =>
  return natTreeToExpr buildSubtypeWitness.2

/-- Emit `Eq.refl lhs` directly for the Lean kernel to verify without repeating
the same reduction in `Meta.isDefEq` (which unfolds `String.ofList` eagerly into
quadratic `ByteArray.push` chains). Zero axioms; 100% kernel-checked. -/
local elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let target ← g.getType
  let some (α, lhs, _) := target.eq? | throwError "kernel_rfl expected an equality goal"
  let u ← Lean.Meta.getLevel α
  g.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [u]) α lhs)

private noncomputable def subtypeNatChunksWitness : List (List (List Nat)) :=
  mk_subtype_nat_chunks

private noncomputable def subtypeNatTreeWitness : NatTree :=
  mk_subtype_nat_tree

private theorem subtypeNameChunks_eq_natChunks :
    subtypeNameChunks =
      subtypeNatChunksWitness.map (List.map (fun ns => String.ofList (ns.map Char.ofNat))) := by
  kernel_rfl

private theorem subtypeNameChunks_keys_ok :
    checkNatChunks subtypeNatTreeWitness subtypeNatChunksWitness = true := by
  kernel_rfl

private theorem subtypeKey_inj_on_canonical :
    ∀ s₁ s₂, isCanonicalName s₁ = true → isCanonicalName s₂ = true →
      subtypeKey s₁ = subtypeKey s₂ → s₁ = s₂ := by
  have hspec := checkNatChunks_spec subtypeNatTreeWitness subtypeNatChunksWitness
    subtypeNameChunks_keys_ok
  intro s₁ s₂ h1 h2 hkey
  have ⟨ch1, hch1, hs1⟩ := (isCanonicalName_iff_mem_chunks s₁).mp h1
  have ⟨ch2, hch2, hs2⟩ := (isCanonicalName_iff_mem_chunks s₂).mp h2
  rw [subtypeNameChunks_eq_natChunks] at hch1 hch2
  rcases List.mem_map.mp hch1 with ⟨nch1, hnch1, rfl⟩
  rcases List.mem_map.mp hch2 with ⟨nch2, hnch2, rfl⟩
  rcases List.mem_map.mp hs1 with ⟨ns1, hns1, rfl⟩
  rcases List.mem_map.mp hs2 with ⟨ns2, hns2, rfl⟩
  have ⟨hcl1, hlk1⟩ := hspec nch1 hnch1 ns1 hns1
  have ⟨hcl2, hlk2⟩ := hspec nch2 hnch2 ns2 hns2
  have hloEq : ns1.map lowerCode = ns2.map lowerCode := by
    rw [← subtypeKey_codes_of_cleanCodes ns1 hcl1,
        ← subtypeKey_codes_of_cleanCodes ns2 hcl2, hkey]
  have hpackEq : packBase128 ns1 1 = packBase128 ns2 1 := by
    rw [← hlk1, hloEq, hlk2]
  have hnsEq : ns1 = ns2 :=
    packBase128_inj ns1 ns2 (isCleanCodes_lt_128 hcl1) (isCleanCodes_lt_128 hcl2) hpackEq
  rw [hnsEq]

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
