import Mtg.Engine.Game.ManaSolver.Flow

/-!
# Min-Cost Max-Flow Mana Solver Soundness (`Mtg.Engine.Proofs.ManaSolverFlow`)

Non-precompiled Tier-B kernel-checked soundness proof for
`Game.solveSingleUnitFlow` (`solveSingleUnitFlow_sound`):
- Paired residual edge graph (`PairedGraph`) and Kirchhoff flow conservation
  (`FlowState`) across `augmentSingleEdge`, `traceAugmentPath`,
  `applyAugmentPath`, and `augmentFlowLoop`
- Stage-by-stage structural characterization of `buildSingleUnitFlowNet`
- Bucket assignment extraction (`extractBucketRow`, `extractBucketAssignsLoop`)
- Full soundness theorem `solveSingleUnitFlow_sound` proving output shape,
  per-bucket capacity & mask-bit bounds, CR 609.4b colorless isolation,
  total supply coverage, and an explicit per-type/hybrid/generic/wildcard
  routing witness (plus the no-wildcard corollary `solveSingleUnitFlow_fixed_le_of_no_wild`).

Imports only `Mtg.Engine.Game.ManaSolver.Flow` so it elaborates in parallel
with downstream `ManaSolver` modules and other proof suites.
-/

namespace Mtg.Engine
namespace Game

/-! ### 1. Public Output-Summary Helpers & Finite-Range Sums -/

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` over `Nat`. -/
def sumRangeNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRangeNat n f + f n

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` over `Int`. -/
private def sumRangeInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRangeInt n f + f n

/-- Total flow assigned by `assigns` to mana type `t < 6` across all buckets. -/
def assignsTypeSum (assigns : Array (Array Nat)) (t : Nat) : Nat :=
  assigns.foldl (fun acc row => acc + (row[t]?.getD 0)) 0

/-- Total flow assigned by `assigns` across all buckets and mana types. -/
def assignsTotalSum (assigns : Array (Array Nat)) : Nat :=
  assigns.foldl (fun acc row => acc + row.foldl (· + ·) 0) 0

private theorem sumRangeNat_zero (n : Nat) (f : Nat → Nat) (h : ∀ i < n, f i = 0) :
    sumRangeNat n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeNat, ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumRangeNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    sumRangeNat n f = sumRangeNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeNat, ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumRangeInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i = g i) :
    sumRangeInt n f = sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeInt, ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem sumRangeNat_add (n : Nat) (f g : Nat → Nat) :
    sumRangeNat n (fun i => f i + g i) = sumRangeNat n f + sumRangeNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRangeNat, ih]; omega

private theorem sumRangeNat_le (n : Nat) (f g : Nat → Nat) (h : ∀ i < n, f i ≤ g i) :
    sumRangeNat n f ≤ sumRangeNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRangeNat]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

private theorem sumRangeNat_eq_of_le_of_sum_eq (n : Nat) (f g : Nat → Nat)
    (hle : ∀ i < n, f i ≤ g i) (hsum : sumRangeNat n f = sumRangeNat n g) :
    ∀ i < n, f i = g i := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [sumRangeNat] at hsum
    have hsubLe : sumRangeNat k f ≤ sumRangeNat k g :=
      sumRangeNat_le k f g (fun i hi => hle i (by omega))
    have hkLe : f k ≤ g k := hle k (by omega)
    have hsubEq : sumRangeNat k f = sumRangeNat k g := by omega
    have hkEq : f k = g k := by omega
    intro i hi
    by_cases hik : i = k
    · subst hik; exact hkEq
    · exact ih (fun j hj => hle j (by omega)) hsubEq i (by omega)

private theorem sumRangeNat_single (n k : Nat) (f : Nat → Nat)
    (hk : k < n) (hzero : ∀ i < n, i ≠ k → f i = 0) :
    sumRangeNat n f = f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumRangeNat]
    by_cases hkm : k = m
    · subst hkm
      have hz : sumRangeNat k f = 0 := sumRangeNat_zero k f (fun i hi => hzero i (by omega) (by omega))
      omega
    · have hfm : f m = 0 := hzero m (by omega) (Ne.symm hkm)
      have hrec := ih (by omega) (fun i hi hne => hzero i (by omega) hne)
      omega

private theorem sumRangeNat_split (a b : Nat) (hle : a ≤ b) (f : Nat → Nat) :
    sumRangeNat b f = sumRangeNat a f + sumRangeNat (b - a) (fun i => f (a + i)) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; rfl
  | succ k ih =>
    by_cases hak : a = k + 1
    · subst hak; simp [sumRangeNat]
    · have haLe : a ≤ k := by omega
      have hsub : k + 1 - a = (k - a) + 1 := by omega
      rw [hsub]
      simp only [sumRangeNat]
      have hrec := ih haLe
      have hidx : a + (k - a) = k := by omega
      rw [hidx]
      omega

private theorem sumRangeNat_comm (n m : Nat) (f : Nat → Nat → Nat) :
    sumRangeNat n (fun i => sumRangeNat m (fun j => f i j)) =
      sumRangeNat m (fun j => sumRangeNat n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumRangeNat]
    exact (sumRangeNat_zero m (fun _ => 0) (fun _ _ => rfl)).symm
  | succ k ih =>
    simp only [sumRangeNat, ih, sumRangeNat_add]

private theorem sumRangeInt_sub_ofNat (n : Nat) (f g : Nat → Nat) :
    sumRangeInt n (fun i => (f i : Int) - (g i : Int)) =
      (sumRangeNat n f : Int) - (sumRangeNat n g : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeInt, sumRangeNat, ih]
    omega

private theorem sumRangeInt_update (n k : Nat) (f f' : Nat → Int)
    (hk : k < n) (hother : ∀ i < n, i ≠ k → f' i = f i) :
    sumRangeInt n f' = sumRangeInt n f + (f' k - f k) := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumRangeInt]
    by_cases hkm : k = m
    · subst hkm
      have hsame : sumRangeInt k f' = sumRangeInt k f :=
        sumRangeInt_congr (fun i hi => hother i (by omega) (by omega))
      rw [hsame]; omega
    · have hfm : f' m = f m := hother m (by omega) (Ne.symm hkm)
      have hrec := ih (by omega) (fun i hi hne => hother i (by omega) hne)
      rw [hfm, hrec]; omega

private theorem foldl_array_add_eq_sumRangeNat {α : Type} (xs : Array α) (f : α → Nat) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init =
      init + sumRangeNat xs.size (fun i => if hi : i < xs.size then f (xs[i]'hi) else 0) := by
  suffices h : ∀ (k : Nat) (hk : k ≤ xs.size),
      (xs.toList.take k).foldl (fun acc x => acc + f x) init =
        init + sumRangeNat k (fun i => if hi : i < xs.size then f (xs[i]'hi) else 0) by
    have hfull := h xs.size (Nat.le_refl _)
    rw [List.take_of_length_le (by simp)] at hfull
    rw [← Array.foldl_toList]
    exact hfull
  intro k
  induction k with
  | zero => intro _; simp [sumRangeNat]
  | succ m ih =>
    intro hm
    have hlt : m < xs.size := by omega
    have htake : xs.toList.take (m + 1) = xs.toList.take m ++ [xs[m]'hlt] := by
      have hltL : m < xs.toList.length := by simpa using hlt
      rw [List.take_succ_eq_append_getElem hltL]
      simp [Array.getElem_toList]
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    simp only [sumRangeNat, hlt, ↓reduceDIte]
    omega

private theorem assignsTypeSum_eq_sumRangeNat (assigns : Array (Array Nat)) (t : Nat) :
    assignsTypeSum assigns t =
      sumRangeNat assigns.size (fun k => if hk : k < assigns.size then ((assigns[k]'hk)[t]?.getD 0) else 0) := by
  simpa [assignsTypeSum] using
    foldl_array_add_eq_sumRangeNat assigns (fun row => row[t]?.getD 0) 0

private theorem rowFoldl_eq_manaVecTotal (row : Array Nat) (hrow : ManaVec.Valid row) :
    row.foldl (· + ·) 0 = manaVecTotal row hrow := by
  rw [foldl_array_add_eq_sumRangeNat row (fun x => x) 0, Nat.zero_add]
  have h0 : 0 < row.size := by rw [hrow]; decide
  have h1 : 1 < row.size := by rw [hrow]; decide
  have h2 : 2 < row.size := by rw [hrow]; decide
  have h3 : 3 < row.size := by rw [hrow]; decide
  have h4 : 4 < row.size := by rw [hrow]; decide
  have h5 : 5 < row.size := by rw [hrow]; decide
  have hconv : sumRangeNat row.size (fun i => if hi : i < row.size then row[i]'hi else 0) =
      sumRangeNat 6 (fun i => if hi : i < row.size then row[i]'hi else 0) :=
    congrArg (fun n => sumRangeNat n (fun i => if hi : i < row.size then row[i]'hi else 0)) hrow
  rw [hconv]
  simp only [sumRangeNat, h0, h1, h2, h3, h4, h5, ↓reduceDIte]
  unfold manaVecTotal
  omega

private theorem assignsTotalSum_eq_sumTypes (assigns : Array (Array Nat))
    (hrows : ∀ k (hk : k < assigns.size), ManaVec.Valid (assigns[k]'hk)) :
    assignsTotalSum assigns =
      assignsTypeSum assigns 0 + assignsTypeSum assigns 1 + assignsTypeSum assigns 2 +
      assignsTypeSum assigns 3 + assignsTypeSum assigns 4 + assignsTypeSum assigns 5 := by
  have htot : assignsTotalSum assigns =
      sumRangeNat assigns.size (fun k =>
        if hk : k < assigns.size then manaVecTotal (assigns[k]'hk) (hrows k hk) else 0) := by
    rw [assignsTotalSum, foldl_array_add_eq_sumRangeNat, Nat.zero_add]
    apply sumRangeNat_congr
    intro k hk
    simp only [hk, ↓reduceDIte]
    exact rowFoldl_eq_manaVecTotal (assigns[k]'hk) (hrows k hk)
  rw [htot]
  simp only [assignsTypeSum_eq_sumRangeNat]
  have hsum : ∀ n (hn : n ≤ assigns.size),
      sumRangeNat n (fun k =>
        if hk : k < assigns.size then manaVecTotal (assigns[k]'hk) (hrows k hk) else 0) =
      sumRangeNat n (fun k => if hk : k < assigns.size then ((assigns[k]'hk)[0]?.getD 0) else 0) +
      sumRangeNat n (fun k => if hk : k < assigns.size then ((assigns[k]'hk)[1]?.getD 0) else 0) +
      sumRangeNat n (fun k => if hk : k < assigns.size then ((assigns[k]'hk)[2]?.getD 0) else 0) +
      sumRangeNat n (fun k => if hk : k < assigns.size then ((assigns[k]'hk)[3]?.getD 0) else 0) +
      sumRangeNat n (fun k => if hk : k < assigns.size then ((assigns[k]'hk)[4]?.getD 0) else 0) +
      sumRangeNat n (fun k => if hk : k < assigns.size then ((assigns[k]'hk)[5]?.getD 0) else 0) := by
    intro n
    induction n with
    | zero => intro _; simp [sumRangeNat]
    | succ m ih =>
      intro hm
      have hlt : m < assigns.size := by omega
      have hrm := hrows m hlt
      simp only [sumRangeNat, hlt, ↓reduceDIte]
      have h0 : 0 < (assigns[m]'hlt).size := by rw [hrm]; decide
      have h1 : 1 < (assigns[m]'hlt).size := by rw [hrm]; decide
      have h2 : 2 < (assigns[m]'hlt).size := by rw [hrm]; decide
      have h3 : 3 < (assigns[m]'hlt).size := by rw [hrm]; decide
      have h4 : 4 < (assigns[m]'hlt).size := by rw [hrm]; decide
      have h5 : 5 < (assigns[m]'hlt).size := by rw [hrm]; decide
      have hg0 : (assigns[m]'hlt)[0]?.getD 0 = (assigns[m]'hlt)[0]'h0 := by
        simp [Array.getElem?_eq_getElem h0]
      have hg1 : (assigns[m]'hlt)[1]?.getD 0 = (assigns[m]'hlt)[1]'h1 := by
        simp [Array.getElem?_eq_getElem h1]
      have hg2 : (assigns[m]'hlt)[2]?.getD 0 = (assigns[m]'hlt)[2]'h2 := by
        simp [Array.getElem?_eq_getElem h2]
      have hg3 : (assigns[m]'hlt)[3]?.getD 0 = (assigns[m]'hlt)[3]'h3 := by
        simp [Array.getElem?_eq_getElem h3]
      have hg4 : (assigns[m]'hlt)[4]?.getD 0 = (assigns[m]'hlt)[4]'h4 := by
        simp [Array.getElem?_eq_getElem h4]
      have hg5 : (assigns[m]'hlt)[5]?.getD 0 = (assigns[m]'hlt)[5]'h5 := by
        simp [Array.getElem?_eq_getElem h5]
      rw [hg0, hg1, hg2, hg3, hg4, hg5, ih (by omega)]
      unfold manaVecTotal
      omega
  exact hsum assigns.size (Nat.le_refl _)

/-! ### 2. Paired Residual Edge Graph & Kirchhoff Flow Conservation -/

private structure PairedGraph (edges : Array FlowEdge) : Prop where
  evenSize : edges.size % 2 = 0
  pairs : ∀ m (hm : 2 * m + 1 < edges.size),
    (edges[2 * m]'(by omega)).rev = 2 * m + 1 ∧
    (edges[2 * m + 1]'hm).rev = 2 * m ∧
    (edges[2 * m + 1]'hm).src = (edges[2 * m]'(by omega)).to ∧
    (edges[2 * m + 1]'hm).to = (edges[2 * m]'(by omega)).src

private def InitZeroFlow (edges : Array FlowEdge) : Prop :=
  ∀ m (hm : 2 * m + 1 < edges.size), (edges[2 * m + 1]'hm).cap = 0

private def pairFlow (edges : Array FlowEdge) (m : Nat) : Nat :=
  if hm : 2 * m + 1 < edges.size then (edges[2 * m + 1]'hm).cap else 0

private def pairCap (edges : Array FlowEdge) (m : Nat) : Nat :=
  if hm : 2 * m < edges.size then (edges[2 * m]'hm).cap else 0

private def pairSrc (edges : Array FlowEdge) (m : Nat) : Nat :=
  if hm : 2 * m < edges.size then (edges[2 * m]'hm).src else 0

private def pairTo (edges : Array FlowEdge) (m : Nat) : Nat :=
  if hm : 2 * m < edges.size then (edges[2 * m]'hm).to else 0

private def edgeFlow (edges : Array FlowEdge) (u v : Nat) : Nat :=
  sumRangeNat (edges.size / 2) (fun m =>
    if pairSrc edges m == u && pairTo edges m == v then pairFlow edges m else 0)

private def edgeCapSum (edges : Array FlowEdge) (u v : Nat) : Nat :=
  sumRangeNat (edges.size / 2) (fun m =>
    if pairSrc edges m == u && pairTo edges m == v then pairCap edges m else 0)

private def nodeOutFlow (edges : Array FlowEdge) (v : Nat) : Nat :=
  sumRangeNat (edges.size / 2) (fun m => if pairSrc edges m == v then pairFlow edges m else 0)

private def nodeInFlow (edges : Array FlowEdge) (v : Nat) : Nat :=
  sumRangeNat (edges.size / 2) (fun m => if pairTo edges m == v then pairFlow edges m else 0)

private def nodeDiv (edges : Array FlowEdge) (v : Nat) : Int :=
  (nodeOutFlow edges v : Int) - (nodeInFlow edges v : Int)

/-- Residual network conservation invariant relative to initial edge array `edges0`. -/
private structure FlowState (edges0 edges : Array FlowEdge) (flowVal : Nat) : Prop where
  sizeEq : edges.size = edges0.size
  topology : ∀ i (hi : i < edges0.size),
    (edges[i]'(by omega)).src = (edges0[i]'hi).src ∧
    (edges[i]'(by omega)).to = (edges0[i]'hi).to ∧
    (edges[i]'(by omega)).rev = (edges0[i]'hi).rev
  capSum : ∀ m (hm : 2 * m + 1 < edges0.size),
    (edges[2 * m]'(by omega)).cap + (edges[2 * m + 1]'(by omega)).cap =
      (edges0[2 * m]'(by omega)).cap
  divEq : ∀ v, nodeDiv edges v =
    (if v = 0 then (flowVal : Int) else 0) - (if v = 1 then (flowVal : Int) else 0)

private theorem flowState_paired (edges0 edges : Array FlowEdge) (flowVal : Nat)
    (hp : PairedGraph edges0) (hfs : FlowState edges0 edges flowVal) :
    PairedGraph edges := by
  have hsz := hfs.sizeEq
  have hev := hp.evenSize
  refine ⟨by omega, fun m hm => ?_⟩
  have hm0 : 2 * m + 1 < edges0.size := by omega
  have hp0 := hp.pairs m hm0
  have ht0 := hfs.topology (2 * m) (by omega)
  have ht1 := hfs.topology (2 * m + 1) hm0
  exact ⟨by rw [ht0.2.2]; exact hp0.1, by rw [ht1.2.2]; exact hp0.2.1,
    by rw [ht1.1, ht0.2.1]; exact hp0.2.2.1, by rw [ht1.2.1, ht0.1]; exact hp0.2.2.2⟩

private theorem flowState_pairEndpoints (edges0 edges : Array FlowEdge) (flowVal : Nat)
    (hfs : FlowState edges0 edges flowVal) (m : Nat) (hm : 2 * m < edges0.size) :
    pairSrc edges m = pairSrc edges0 m ∧ pairTo edges m = pairTo edges0 m := by
  have hsz := hfs.sizeEq
  have hm' : 2 * m < edges.size := by omega
  unfold pairSrc pairTo
  simp only [hm, hm', ↓reduceDIte]
  exact ⟨(hfs.topology (2 * m) hm).1, (hfs.topology (2 * m) hm).2.1⟩

private theorem flowState_pairFlow_le (edges0 edges : Array FlowEdge) (flowVal : Nat)
    (hfs : FlowState edges0 edges flowVal) (m : Nat) (hm : 2 * m + 1 < edges0.size) :
    pairFlow edges m ≤ pairCap edges0 m := by
  have hsz := hfs.sizeEq
  have hm' : 2 * m + 1 < edges.size := by omega
  have hm2 : 2 * m < edges0.size := by omega
  have hcap := hfs.capSum m hm
  unfold pairFlow pairCap
  simp only [hm', hm2, ↓reduceDIte]
  omega

private theorem flowState_init (edges0 : Array FlowEdge) (hzero : InitZeroFlow edges0) :
    FlowState edges0 edges0 0 := by
  refine ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun m hm => by rw [hzero m hm]; omega, fun v => ?_⟩
  have hout : nodeOutFlow edges0 v = 0 := by
    apply sumRangeNat_zero
    intro m hm
    have hm1 : 2 * m + 1 < edges0.size := by omega
    unfold pairFlow
    simp [hm1, hzero m hm1]
  have hin : nodeInFlow edges0 v = 0 := by
    apply sumRangeNat_zero
    intro m hm
    have hm1 : 2 * m + 1 < edges0.size := by omega
    unfold pairFlow
    simp [hm1, hzero m hm1]
  unfold nodeDiv
  rw [hout, hin]
  split <;> split <;> omega

private theorem augmentSingleEdge_caps (edges : Array FlowEdge) (eIdx push : Nat)
    (he : eIdx < edges.size) (hrev : (edges[eIdx]'he).rev < edges.size)
    (hp : PairedGraph edges) (hcap : push ≤ (edges[eIdx]'he).cap) :
    let edges' := augmentSingleEdge edges eIdx push he hrev
    have hsz : edges'.size = edges.size := augmentSingleEdge_size edges eIdx push he hrev
    (∀ i (hi : i < edges.size), i / 2 ≠ eIdx / 2 → (edges'[i]'(by omega)).cap = (edges[i]'hi).cap) ∧
    (∀ m (hm : 2 * m + 1 < edges.size),
      (edges'[2 * m]'(by omega)).cap + (edges'[2 * m + 1]'(by omega)).cap =
        (edges[2 * m]'(by omega)).cap + (edges[2 * m + 1]'hm).cap) ∧
    (∀ v, nodeDiv edges' v = nodeDiv edges v +
      (if (edges[eIdx]'he).src = v then (push : Int) else 0) -
      (if (edges[eIdx]'he).to = v then (push : Int) else 0)) := by
  intro edges' hsz
  generalize hm0Def : eIdx / 2 = m₀
  have hev := hp.evenSize
  have hm0Lt : 2 * m₀ + 1 < edges.size := by omega
  have hp0 := hp.pairs m₀ hm0Lt
  have hrevNe : (edges[eIdx]'he).rev ≠ eIdx := by
    by_cases heven : eIdx % 2 = 0
    · have heq : eIdx = 2 * m₀ := by omega
      subst heq
      have hr := hp0.1; omega
    · have heq : eIdx = 2 * m₀ + 1 := by omega
      subst heq
      have hr := hp0.2.1; omega
  have hrevDiv : (edges[eIdx]'he).rev / 2 = m₀ := by
    by_cases heven : eIdx % 2 = 0
    · have heq : eIdx = 2 * m₀ := by omega
      subst heq
      have hr := hp0.1; omega
    · have heq : eIdx = 2 * m₀ + 1 := by omega
      subst heq
      have hr := hp0.2.1; omega
  have hgetOther : ∀ i (hi : i < edges.size), i ≠ eIdx → i ≠ (edges[eIdx]'he).rev →
      (edges'[i]'(by omega)).cap = (edges[i]'hi).cap := by
    intro i hi h1 h2
    simp only [edges', augmentSingleEdge, Array.getElem_set, Ne.symm h2, Ne.symm h1, ↓reduceIte]
  have hgetE : (edges'[eIdx]'(by omega)).cap = (edges[eIdx]'he).cap - push := by
    simp only [edges', augmentSingleEdge, Array.getElem_set, hrevNe, ↓reduceIte]
  have hgetRev : (edges'[(edges[eIdx]'he).rev]'(by omega)).cap =
      (edges[(edges[eIdx]'he).rev]'hrev).cap + push := by
    simp only [edges', augmentSingleEdge, Array.getElem_set_self, Array.getElem_set,
      Ne.symm hrevNe, ↓reduceIte]
  have hotherPair : ∀ i (hi : i < edges.size), i / 2 ≠ m₀ →
      (edges'[i]'(by omega)).cap = (edges[i]'hi).cap := by
    intro i hi hne
    exact hgetOther i hi (by omega) (by omega)
  refine ⟨hotherPair, ?_, ?_⟩
  · intro m hm
    by_cases hmeq : m = m₀
    · subst hmeq
      by_cases heven : eIdx % 2 = 0
      · have heq : eIdx = 2 * m := by omega
        subst heq
        have h1 : (edges'[2 * m]'(by omega)).cap = (edges[2 * m]'(by omega)).cap - push := hgetE
        have h2 : (edges'[2 * m + 1]'(by omega)).cap = (edges[2 * m + 1]'hm).cap + push := by
          simpa [hp0.1] using hgetRev
        omega
      · have heq : eIdx = 2 * m + 1 := by omega
        subst heq
        have h1 : (edges'[2 * m + 1]'(by omega)).cap = (edges[2 * m + 1]'hm).cap - push := hgetE
        have h2 : (edges'[2 * m]'(by omega)).cap = (edges[2 * m]'(by omega)).cap + push := by
          simpa [hp0.2.1] using hgetRev
        omega
    · rw [hotherPair (2 * m) (by omega) (by omega), hotherPair (2 * m + 1) hm (by omega)]
  · intro v
    have hdivEq : ∀ (es : Array FlowEdge), nodeDiv es v =
        sumRangeInt (es.size / 2) (fun m =>
          ((if pairSrc es m == v then pairFlow es m else 0 : Nat) : Int) -
          ((if pairTo es m == v then pairFlow es m else 0 : Nat) : Int)) := fun es => by
      unfold nodeDiv nodeOutFlow nodeInFlow
      rw [sumRangeInt_sub_ofNat]
    rw [hdivEq edges', hdivEq edges, hsz]
    have hupd := sumRangeInt_update (edges.size / 2) m₀
      (fun m => ((if pairSrc edges m == v then pairFlow edges m else 0 : Nat) : Int) -
                ((if pairTo edges m == v then pairFlow edges m else 0 : Nat) : Int))
      (fun m => ((if pairSrc edges' m == v then pairFlow edges' m else 0 : Nat) : Int) -
                ((if pairTo edges' m == v then pairFlow edges' m else 0 : Nat) : Int))
      (by omega)
      (fun m hm hne => by
        have hm1 : 2 * m + 1 < edges.size := by omega
        have hm0 : 2 * m < edges.size := by omega
        have hm1' : 2 * m + 1 < edges'.size := by omega
        have hm0' : 2 * m < edges'.size := by omega
        have htop := augmentSingleEdge_topology edges eIdx push he hrev (2 * m) hm0
        have hsrcEq : pairSrc edges' m = pairSrc edges m := by
          unfold pairSrc; simp only [hm0, hm0', ↓reduceDIte]; exact htop.1
        have htoEq : pairTo edges' m = pairTo edges m := by
          unfold pairTo; simp only [hm0, hm0', ↓reduceDIte]; exact htop.2.1
        have hflEq : pairFlow edges' m = pairFlow edges m := by
          unfold pairFlow; simp only [hm1, hm1', ↓reduceDIte]
          exact hotherPair (2 * m + 1) hm1 (by omega)
        rw [hsrcEq, htoEq, hflEq])
    rw [hupd]
    have h2m0 : 2 * m₀ < edges.size := by omega
    have h2m0' : 2 * m₀ < edges'.size := by omega
    have hm0Lt' : 2 * m₀ + 1 < edges'.size := by omega
    have htop0 := augmentSingleEdge_topology edges eIdx push he hrev (2 * m₀) h2m0
    have hsrc0 : pairSrc edges' m₀ = (edges[2 * m₀]'h2m0).src := by
      unfold pairSrc; simp only [h2m0', ↓reduceDIte]; exact htop0.1
    have hto0 : pairTo edges' m₀ = (edges[2 * m₀]'h2m0).to := by
      unfold pairTo; simp only [h2m0', ↓reduceDIte]; exact htop0.2.1
    have hsrcOld : pairSrc edges m₀ = (edges[2 * m₀]'h2m0).src := by
      unfold pairSrc; simp only [h2m0, ↓reduceDIte]
    have htoOld : pairTo edges m₀ = (edges[2 * m₀]'h2m0).to := by
      unfold pairTo; simp only [h2m0, ↓reduceDIte]
    have hflOld : pairFlow edges m₀ = (edges[2 * m₀ + 1]'hm0Lt).cap := by
      unfold pairFlow; simp only [hm0Lt, ↓reduceDIte]
    rw [hsrc0, hto0, hsrcOld, htoOld, hflOld]
    by_cases heven : eIdx % 2 = 0
    · have heq : eIdx = 2 * m₀ := by omega
      subst heq
      have hflNew : pairFlow edges' m₀ = (edges[2 * m₀ + 1]'hm0Lt).cap + push := by
        unfold pairFlow; simp only [hm0Lt', ↓reduceDIte]
        simpa [hp0.1] using hgetRev
      rw [hflNew]
      by_cases hs : (edges[2 * m₀]'h2m0).src = v <;>
        by_cases ht : (edges[2 * m₀]'h2m0).to = v <;>
        simp [hs, ht] <;> omega
    · have heq : eIdx = 2 * m₀ + 1 := by omega
      subst heq
      have hflNew : pairFlow edges' m₀ = (edges[2 * m₀ + 1]'hm0Lt).cap - push := by
        unfold pairFlow; simp only [hm0Lt', ↓reduceDIte]
        exact hgetE
      rw [hflNew, hp0.2.2.1, hp0.2.2.2]
      by_cases hs : (edges[2 * m₀]'h2m0).src = v <;>
        by_cases ht : (edges[2 * m₀]'h2m0).to = v <;>
        simp [hs, ht] <;> omega

/-! ### 3. Augmenting Path Simplicity & Path Augmentation Conservation -/

private def PathChain (edges : Array FlowEdge) : List Nat → Nat → Nat → Prop
  | [], s, t => s = t
  | eIdx :: rest, s, t =>
    ∃ (he : eIdx < edges.size),
      (edges[eIdx]'he).src = s ∧
      PathChain edges rest (edges[eIdx]'he).to t

private def pathToNodes (edges : Array FlowEdge) : List Nat → List Nat
  | [] => []
  | eIdx :: rest =>
    (if he : eIdx < edges.size then (edges[eIdx]'he).to else 0) :: pathToNodes edges rest

private theorem traceAugmentPath_spec (net : FlowNet) (st : BfState)
    (hnet : net.Valid) (hst : st.Valid net) (dst : Nat)
    (fuel cur : Nat) (hcur : cur < net.numNodes)
    (visited : Array Bool) (hvis : visited.size = net.numNodes)
    (acc : List Nat) (minCap : Nat) (path : List Nat) (push : Nat)
    (hchain : PathChain net.edges acc cur dst)
    (hcap : ∀ e ∈ acc, ∃ he : e < net.edges.size, minCap ≤ (net.edges[e]'he).cap)
    (hvisAcc : ∀ e ∈ acc, ∃ he : e < net.edges.size,
      (net.edges[e]'he).to ≠ 0 ∧
      visited[(net.edges[e]'he).to]'(by rw [hvis]; exact (hnet.2.1 e he).2.1) = true)
    (hnodup : (pathToNodes net.edges acc).Nodup)
    (htrace : traceAugmentPath net st hnet hst fuel cur hcur visited hvis acc minCap =
      some (path, push)) :
    push ≤ minCap ∧
    PathChain net.edges path 0 dst ∧
    (∀ e ∈ path, ∃ he : e < net.edges.size,
      push ≤ (net.edges[e]'he).cap ∧ (net.edges[e]'he).to ≠ 0) ∧
    (pathToNodes net.edges path).Nodup := by
  induction fuel generalizing cur visited acc minCap with
  | zero =>
    unfold traceAugmentPath at htrace
    split at htrace
    · rename_i hzero
      have hcur0 : cur = 0 := beq_iff_eq.mp hzero
      subst hcur0
      cases htrace
      refine ⟨Nat.le_refl _, hchain, fun e he => ?_, hnodup⟩
      obtain ⟨hlt, hc⟩ := hcap e he
      obtain ⟨_, hne0, _⟩ := hvisAcc e he
      exact ⟨hlt, hc, hne0⟩
    · cases htrace
  | succ k ih =>
    unfold traceAugmentPath at htrace
    split at htrace
    · rename_i hzero
      have hcur0 : cur = 0 := beq_iff_eq.mp hzero
      subst hcur0
      cases htrace
      refine ⟨Nat.le_refl _, hchain, fun e he => ?_, hnodup⟩
      obtain ⟨hlt, hc⟩ := hcap e he
      obtain ⟨_, hne0, _⟩ := hvisAcc e he
      exact ⟨hlt, hc, hne0⟩
    · rename_i hcurNe
      have hcurNe0 : cur ≠ 0 := by simpa using hcurNe
      dsimp only at htrace
      split at htrace
      · cases htrace
      · rename_i hnotVis
        have hvisCurFalse : visited[cur]'(by rw [hvis]; exact hcur) = false := by
          cases hv : visited[cur]'(by rw [hvis]; exact hcur) with
          | false => rfl
          | true => exact absurd hv hnotVis
        split at htrace
        · rename_i hprev
          have hcurPN : cur < st.parentNode.size := by rw [hst.2.1]; exact hcur
          have hcurPE : cur < st.parentEdge.size := by rw [hst.2.2.1]; exact hcur
          have hpeSpec := hst.2.2.2 cur hcurPN hcurPE hprev
          have he : st.parentEdge[cur]'hcurPE < net.edges.size := hpeSpec.1
          have hsrc : (net.edges[st.parentEdge[cur]'hcurPE]'he).src = st.parentNode[cur]'hcurPN := hpeSpec.2.1
          have hto : (net.edges[st.parentEdge[cur]'hcurPE]'he).to = cur := hpeSpec.2.2.1
          let eIdx := st.parentEdge[cur]'hcurPE
          let visited' := visited.set cur true (by rw [hvis]; exact hcur)
          have hchain' : PathChain net.edges (eIdx :: acc) (st.parentNode[cur]'hcurPN) dst :=
            ⟨he, hsrc, by simpa [eIdx, hto] using hchain⟩
          have hcap' : ∀ e ∈ eIdx :: acc, ∃ hlt : e < net.edges.size,
              min minCap (net.edges[eIdx]'he).cap ≤ (net.edges[e]'hlt).cap := by
            intro e hm
            rcases List.mem_cons.mp hm with rfl | hrest
            · exact ⟨he, Nat.min_le_right _ _⟩
            · obtain ⟨hlt, hc⟩ := hcap e hrest
              exact ⟨hlt, Nat.le_trans (Nat.min_le_left _ _) hc⟩
          have hvisAcc' : ∀ e ∈ eIdx :: acc, ∃ hlt : e < net.edges.size,
              (net.edges[e]'hlt).to ≠ 0 ∧
              visited'[(net.edges[e]'hlt).to]'(by simp [visited', hvis]; exact (hnet.2.1 e hlt).2.1) = true := by
            intro e hm
            rcases List.mem_cons.mp hm with rfl | hrest
            · refine ⟨he, by dsimp [eIdx]; rw [hto]; exact hcurNe0, ?_⟩
              simp [visited', eIdx, hto]
            · obtain ⟨hlt, hne0, hv⟩ := hvisAcc e hrest
              refine ⟨hlt, hne0, ?_⟩
              by_cases hteq : (net.edges[e]'hlt).to = cur
              · simp [visited', hteq]
              · simp only [visited', Array.getElem_set, Ne.symm hteq, ↓reduceIte]
                exact hv
          have hcurNotIn : cur ∉ pathToNodes net.edges acc := by
            intro hmem
            have hfind : ∀ l, (∀ e ∈ l, ∃ hlt : e < net.edges.size,
                visited[(net.edges[e]'hlt).to]'(by rw [hvis]; exact (hnet.2.1 e hlt).2.1) = true) →
                cur ∈ pathToNodes net.edges l → False := by
              intro l
              induction l with
              | nil => intro _ hm; simp [pathToNodes] at hm
              | cons a rs ihl =>
                intro hall hm
                obtain ⟨ha, hva⟩ := hall a List.mem_cons_self
                simp only [pathToNodes, ha, ↓reduceDIte, List.mem_cons] at hm
                rcases hm with hEq | hIn
                · subst hEq
                  rw [hvisCurFalse] at hva; cases hva
                · exact ihl (fun x hx => hall x (List.mem_cons_of_mem a hx)) hIn
            exact hfind acc (fun e heAcc => by obtain ⟨hlt, _, hv⟩ := hvisAcc e heAcc; exact ⟨hlt, hv⟩) hmem
          have hnodup' : (pathToNodes net.edges (eIdx :: acc)).Nodup := by
            simp only [pathToNodes, eIdx, he, ↓reduceDIte, hto, List.nodup_cons]
            exact ⟨hcurNotIn, hnodup⟩
          have hres := ih (st.parentNode[cur]'hcurPN) hprev visited' (by simp [visited', hvis])
            (eIdx :: acc) (min minCap (net.edges[eIdx]'he).cap) hchain' hcap' hvisAcc' hnodup' htrace
          exact ⟨Nat.le_trans hres.1 (Nat.min_le_left _ _), hres.2⟩
        · cases htrace

private theorem pairDisjoint_of_pathSimple (edges : Array FlowEdge) (hp : PairedGraph edges) :
    ∀ (path : List Nat) (s t : Nat),
      PathChain edges path s t →
      s ∉ pathToNodes edges path →
      (pathToNodes edges path).Nodup →
      path.Pairwise (fun a b => a / 2 ≠ b / 2)
  | [], _, _, _, _, _ => List.Pairwise.nil
  | eIdx :: rest, s, t, hchain, hsNotIn, hnodup => by
    obtain ⟨he, hsrc, hchainRest⟩ := hchain
    simp only [pathToNodes, he, ↓reduceDIte, List.mem_cons, not_or] at hsNotIn
    simp only [pathToNodes, he, ↓reduceDIte, List.nodup_cons] at hnodup
    refine List.pairwise_cons.mpr ⟨?_, pairDisjoint_of_pathSimple edges hp rest
      (edges[eIdx]'he).to t hchainRest hnodup.1 hnodup.2⟩
    intro e' he' hdiv
    have hmemTo : ∀ l u v, PathChain edges l u v → e' ∈ l →
        ∃ (he'Lt : e' < edges.size), (edges[e']'he'Lt).to ∈ pathToNodes edges l := by
      intro l
      induction l with
      | nil => intro _ _ _ hm; cases hm
      | cons a rs ihl =>
        intro u v hc hm
        obtain ⟨ha, _, hc'⟩ := hc
        rcases List.mem_cons.mp hm with rfl | hIn
        · exact ⟨ha, by simp [pathToNodes, ha]⟩
        · obtain ⟨he'Lt, htoIn⟩ := ihl _ _ hc' hIn
          exact ⟨he'Lt, by simp [pathToNodes, ha, htoIn]⟩
    obtain ⟨he'Lt, htoIn⟩ := hmemTo rest _ t hchainRest he'
    generalize hm0Def : eIdx / 2 = m₀ at hdiv
    have hev := hp.evenSize
    have hmLt : 2 * m₀ + 1 < edges.size := by omega
    have hpPair := hp.pairs m₀ hmLt
    have hcases : eIdx = e' ∨ (edges[eIdx]'he).src = (edges[e']'he'Lt).to := by
      by_cases hEq : eIdx = e'
      · exact Or.inl hEq
      · right
        by_cases heven : eIdx % 2 = 0
        · have h1 : eIdx = 2 * m₀ := by omega
          have h2 : e' = 2 * m₀ + 1 := by omega
          subst h1; subst h2
          exact hpPair.2.2.2.symm
        · have h1 : eIdx = 2 * m₀ + 1 := by omega
          have h2 : e' = 2 * m₀ := by omega
          subst h1; subst h2
          exact hpPair.2.2.1
    rcases hcases with rfl | hrevTo
    · exact hnodup.1 htoIn
    · rw [hsrc] at hrevTo
      rw [← hrevTo] at htoIn
      exact hsNotIn.2 htoIn

/-- Structural flow preservation across `applyAugmentPath` (endpoints, capacities, and divergence). -/
private structure PathAugResult (edges0 edgesIn edgesOut : Array FlowEdge)
    (push s t : Nat) : Prop where
  sizeEq : edgesOut.size = edges0.size
  topology : ∀ i (hi : i < edges0.size),
    (edgesOut[i]'(by omega)).src = (edges0[i]'hi).src ∧
    (edgesOut[i]'(by omega)).to = (edges0[i]'hi).to ∧
    (edgesOut[i]'(by omega)).rev = (edges0[i]'hi).rev
  capSum : ∀ m (hm : 2 * m + 1 < edges0.size),
    (edgesOut[2 * m]'(by omega)).cap + (edgesOut[2 * m + 1]'(by omega)).cap =
      (edges0[2 * m]'(by omega)).cap
  divEq : ∀ v, nodeDiv edgesOut v = nodeDiv edgesIn v +
    (if s = v then (push : Int) else 0) - (if t = v then (push : Int) else 0)

private theorem applyAugmentPath_flowUpdate (edges0 : Array FlowEdge) (hp0 : PairedGraph edges0)
    (push : Nat) :
    ∀ (path : List Nat) (s t : Nat) (net : FlowNet) (hnet : net.Valid)
      (hsz : net.edges.size = edges0.size)
      (htop : ∀ i (hi : i < edges0.size),
        (net.edges[i]'(by omega)).src = (edges0[i]'hi).src ∧
        (net.edges[i]'(by omega)).to = (edges0[i]'hi).to ∧
        (net.edges[i]'(by omega)).rev = (edges0[i]'hi).rev)
      (hsum : ∀ m (hm : 2 * m + 1 < edges0.size),
        (net.edges[2 * m]'(by omega)).cap + (net.edges[2 * m + 1]'(by omega)).cap =
          (edges0[2 * m]'(by omega)).cap),
      PathChain net.edges path s t →
      path.Pairwise (fun a b => a / 2 ≠ b / 2) →
      (∀ e ∈ path, ∃ he : e < net.edges.size, push ≤ (net.edges[e]'he).cap) →
      PathAugResult edges0 net.edges (applyAugmentPath net hnet push path).edges push s t
  | [], s, t, net, _, hsz, htop, hsum, hchain, _, _ => by
    subst hchain
    exact ⟨hsz, htop, hsum, fun v => by simp [applyAugmentPath]⟩
  | eIdx :: rest, s, t, net, hnet, hsz, htop, hsum, hchain, hpw, hcap => by
    obtain ⟨he, hsrc, hchainRest⟩ := hchain
    obtain ⟨hdisj, hpwRest⟩ := List.pairwise_cons.mp hpw
    have hrev : (net.edges[eIdx]'he).rev < net.edges.size := (hnet.2.1 eIdx he).2.2
    have hcapE : push ≤ (net.edges[eIdx]'he).cap := by
      obtain ⟨_, hc⟩ := hcap eIdx List.mem_cons_self
      exact hc
    have hpNet : PairedGraph net.edges := by
      have hev := hp0.evenSize
      refine ⟨by omega, fun m hm => ?_⟩
      have hm0 : 2 * m + 1 < edges0.size := by omega
      have hpm := hp0.pairs m hm0
      have ht0 := htop (2 * m) (by omega)
      have ht1 := htop (2 * m + 1) hm0
      exact ⟨by rw [ht0.2.2]; exact hpm.1, by rw [ht1.2.2]; exact hpm.2.1,
        by rw [ht1.1, ht0.2.1]; exact hpm.2.2.1, by rw [ht1.2.1, ht0.1]; exact hpm.2.2.2⟩
    have haug := augmentSingleEdge_caps net.edges eIdx push he hrev hpNet hcapE
    dsimp only at haug
    let edges1 := augmentSingleEdge net.edges eIdx push he hrev
    let net1 : FlowNet := { net with edges := edges1 }
    have hsz1 : edges1.size = edges0.size := by rw [augmentSingleEdge_size, hsz]
    have htop1 : ∀ i (hi : i < edges0.size),
        (edges1[i]'(by omega)).src = (edges0[i]'hi).src ∧
        (edges1[i]'(by omega)).to = (edges0[i]'hi).to ∧
        (edges1[i]'(by omega)).rev = (edges0[i]'hi).rev := by
      intro i hi
      have hiN : i < net.edges.size := by omega
      have ha := augmentSingleEdge_topology net.edges eIdx push he hrev i hiN
      have hb := htop i hi
      exact ⟨ha.1.trans hb.1, ha.2.1.trans hb.2.1, ha.2.2.1.trans hb.2.2⟩
    have hsum1 : ∀ m (hm : 2 * m + 1 < edges0.size),
        (edges1[2 * m]'(by omega)).cap + (edges1[2 * m + 1]'(by omega)).cap =
          (edges0[2 * m]'(by omega)).cap := by
      intro m hm
      have hmN : 2 * m + 1 < net.edges.size := by omega
      rw [haug.2.1 m hmN, hsum m hm]
    have hnet1 : net1.Valid := by
      refine ⟨hnet.1, ?_, ?_⟩
      · intro i hi
        have hiN : i < net.edges.size := by simpa [net1, edges1, augmentSingleEdge_size] using hi
        have ha := augmentSingleEdge_topology net.edges eIdx push he hrev i hiN
        have hold := hnet.2.1 i hiN
        exact ⟨by dsimp [net1, edges1]; rw [ha.1]; exact hold.1,
          by dsimp [net1, edges1]; rw [ha.2.1]; exact hold.2.1,
          by dsimp [net1, edges1]; rw [ha.2.2.1, augmentSingleEdge_size]; exact hold.2.2⟩
      · intro u hu idx hmem
        obtain ⟨hidxN, hsrcN⟩ := hnet.2.2 u hu idx hmem
        have ha := augmentSingleEdge_topology net.edges eIdx push he hrev idx hidxN
        exact ⟨by simp [net1, edges1, augmentSingleEdge_size, hidxN],
          by dsimp [net1, edges1]; rw [ha.1]; exact hsrcN⟩
    have hchainRest1 : PathChain edges1 rest (net.edges[eIdx]'he).to t := by
      have hconv : ∀ l u v, PathChain net.edges l u v → PathChain edges1 l u v := by
        intro l
        induction l with
        | nil => intro _ _ h; exact h
        | cons a rs ihl =>
          intro u v ⟨ha, hsa, hcr⟩
          have ha1 : a < edges1.size := by rw [augmentSingleEdge_size]; exact ha
          have htA := augmentSingleEdge_topology net.edges eIdx push he hrev a ha
          refine ⟨ha1, by rw [htA.1]; exact hsa, ?_⟩
          rw [htA.2.1]
          exact ihl _ _ hcr
      exact hconv rest _ t hchainRest
    have hcapRest1 : ∀ e ∈ rest, ∃ he1 : e < edges1.size, push ≤ (edges1[e]'he1).cap := by
      intro e hm
      obtain ⟨heN, hcN⟩ := hcap e (List.mem_cons_of_mem eIdx hm)
      have hneDiv : e / 2 ≠ eIdx / 2 := Ne.symm (hdisj e hm)
      have he1 : e < edges1.size := by rw [augmentSingleEdge_size]; exact heN
      refine ⟨he1, ?_⟩
      rw [haug.1 e heN hneDiv]
      exact hcN
    have ih := applyAugmentPath_flowUpdate edges0 hp0 push rest (net.edges[eIdx]'he).to t
      net1 hnet1 hsz1 htop1 hsum1 hchainRest1 hpwRest hcapRest1
    unfold applyAugmentPath
    simp only [he, ↓reduceDIte]
    refine ⟨ih.sizeEq, ih.topology, ih.capSum, fun v => ?_⟩
    have hdivRest := ih.divEq v
    have hdivStep := haug.2.2 v
    rw [hsrc] at hdivStep
    dsimp only [net1, edges1] at hdivRest
    rw [hdivRest, hdivStep]
    omega

private theorem augmentFlowLoop_flowState (edges0 : Array FlowEdge) (hp0 : PairedGraph edges0)
    (totalNeed flow : Nat) (totalCost : Int)
    (net : FlowNet) (hnet : net.Valid) (h2 : 2 ≤ net.numNodes)
    (hle : flow ≤ totalNeed) (hfs : FlowState edges0 net.edges flow)
    (costOut : Int) (netFinal : FlowNet)
    (hloop : augmentFlowLoop totalNeed flow totalCost net hnet h2 = some (costOut, netFinal)) :
    FlowState edges0 netFinal.edges totalNeed := by
  unfold augmentFlowLoop at hloop
  split at hloop
  · rename_i hrem
    dsimp only at hloop
    split at hloop
    · cases hloop
    · split at hloop
      · cases hloop
      · rename_i path push htrace
        split at hloop
        · rename_i hpush
          have htr := traceAugmentPath_spec net _ hnet _ 1 net.numNodes 1 (by omega)
            (Array.replicate net.numNodes false) (by simp) [] (totalNeed - flow) path push
            rfl (fun _ hm => by cases hm) (fun _ hm => by cases hm) List.nodup_nil htrace
          have hpNet := flowState_paired edges0 net.edges flow hp0 hfs
          have h0NotIn : 0 ∉ pathToNodes net.edges path := by
            intro hmem
            have hcheck : ∀ l, (∀ e ∈ l, ∃ he : e < net.edges.size, (net.edges[e]'he).to ≠ 0) →
                0 ∈ pathToNodes net.edges l → False := by
              intro l
              induction l with
              | nil => intro _ hm; simp [pathToNodes] at hm
              | cons a rs ihl =>
                intro hall hm
                obtain ⟨ha, hne0⟩ := hall a List.mem_cons_self
                simp only [pathToNodes, ha, ↓reduceDIte, List.mem_cons] at hm
                rcases hm with hEq | hIn
                · exact hne0 hEq.symm
                · exact ihl (fun x hx => hall x (List.mem_cons_of_mem a hx)) hIn
            exact hcheck path (fun e he => by obtain ⟨hlt, _, hne0⟩ := htr.2.2.1 e he; exact ⟨hlt, hne0⟩) hmem
          have hpw := pairDisjoint_of_pathSimple net.edges hpNet path 0 1 htr.2.1 h0NotIn htr.2.2.2
          have hupd := applyAugmentPath_flowUpdate edges0 hp0 push path 0 1 net hnet
            hfs.sizeEq hfs.topology hfs.capSum htr.2.1 hpw
            (fun e he => by obtain ⟨hlt, hc, _⟩ := htr.2.2.1 e he; exact ⟨hlt, hc⟩)
          have hfs' : FlowState edges0 (applyAugmentPath net hnet push path).edges (flow + push) := by
            refine ⟨hupd.sizeEq, hupd.topology, hupd.capSum, fun v => ?_⟩
            rw [hupd.divEq v, hfs.divEq v]
            by_cases h0 : v = 0 <;> by_cases h1 : v = 1 <;> simp [h0, h1] <;> omega
          exact augmentFlowLoop_flowState edges0 hp0 totalNeed (flow + push) _ _ _ _
            (by omega) hfs' costOut netFinal hloop
        · cases hloop
  · rename_i hnotLt
    have hEq : flow = totalNeed := by omega
    cases hloop
    simpa [hEq] using hfs
termination_by totalNeed - flow

/-! ### 4. Builder Stage Characterization (`buildSingleUnitFlowNet`) -/

private structure EdgesPrefix (old new : Array FlowEdge) : Prop where
  sizeLe : old.size ≤ new.size
  getEq : ∀ i (hi : i < old.size), new[i]'(by omega) = old[i]'hi

private theorem edgesPrefix_refl (e : Array FlowEdge) : EdgesPrefix e e :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem edgesPrefix_trans {a b c : Array FlowEdge}
    (h1 : EdgesPrefix a b) (h2 : EdgesPrefix b c) : EdgesPrefix a c :=
  ⟨Nat.le_trans h1.sizeLe h2.sizeLe, fun i hi => by
    rw [h2.getEq i (Nat.lt_of_lt_of_le hi h1.sizeLe), h1.getEq i hi]⟩

private theorem edgesPrefix_pair {old new : Array FlowEdge} (hpref : EdgesPrefix old new)
    (m : Nat) (hm : 2 * m < old.size) :
    pairSrc new m = pairSrc old m ∧ pairTo new m = pairTo old m ∧ pairCap new m = pairCap old m := by
  have hm' : 2 * m < new.size := Nat.lt_of_lt_of_le hm hpref.sizeLe
  unfold pairSrc pairTo pairCap
  simp [hm, hm', hpref.getEq (2 * m) hm]

private theorem addEdge_struct (net : FlowNet) (u v cap : Nat) (cost : Int)
    (hnet : net.Valid) (hu : u < net.numNodes) (hv : v < net.numNodes)
    (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges) :
    let res := net.addEdge u v cap cost hnet hu hv
    res.1 = net.edges.size ∧
    res.2.edges.size = net.edges.size + 2 ∧
    EdgesPrefix net.edges res.2.edges ∧
    PairedGraph res.2.edges ∧
    InitZeroFlow res.2.edges ∧
    pairSrc res.2.edges (net.edges.size / 2) = u ∧
    pairTo res.2.edges (net.edges.size / 2) = v ∧
    pairCap res.2.edges (net.edges.size / 2) = cap := by
  dsimp only [FlowNet.addEdge]
  let fwd : FlowEdge := { src := u, to := v, rev := net.edges.size + 1, cap, cost }
  let rev : FlowEdge := { src := v, to := u, rev := net.edges.size, cap := 0, cost := -cost }
  let e1 := net.edges.push fwd
  let e2 := e1.push rev
  have hsz1 : e1.size = net.edges.size + 1 := Array.size_push ..
  have hsz2 : e2.size = net.edges.size + 2 := by rw [Array.size_push, hsz1]
  have hpref : EdgesPrefix net.edges e2 := ⟨by omega, fun i hi => by
    rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt hi]⟩
  have hgetFwd : e2[net.edges.size]'(by omega) = fwd := by
    rw [Array.getElem_push_lt (by omega), Array.getElem_push_eq]
  have hgetRev : e2[net.edges.size + 1]'(by omega) = rev := by
    have hEq : e2[e1.size]'(by omega) = rev := Array.getElem_push_eq
    simpa [hsz1] using hEq
  have hev := hp.evenSize
  have htwo : 2 * (net.edges.size / 2) = net.edges.size := by omega
  have hltNew : 2 * (net.edges.size / 2) < e2.size := by omega
  change net.edges.size = net.edges.size ∧
    e2.size = net.edges.size + 2 ∧
    EdgesPrefix net.edges e2 ∧
    PairedGraph e2 ∧
    InitZeroFlow e2 ∧
    pairSrc e2 (net.edges.size / 2) = u ∧
    pairTo e2 (net.edges.size / 2) = v ∧
    pairCap e2 (net.edges.size / 2) = cap
  refine ⟨rfl, hsz2, hpref, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by omega, fun m hm => ?_⟩
    by_cases hlt : 2 * m + 1 < net.edges.size
    · have h0 := hpref.getEq (2 * m) (by omega)
      have h1 := hpref.getEq (2 * m + 1) hlt
      simpa [h0, h1] using hp.pairs m hlt
    · have hmeq : 2 * m = net.edges.size := by omega
      simp [hmeq, hgetFwd, hgetRev, fwd, rev]
  · intro m hm
    by_cases hlt : 2 * m + 1 < net.edges.size
    · rw [hpref.getEq (2 * m + 1) hlt]; exact hz m hlt
    · have hmeq : 2 * m = net.edges.size := by omega
      have h1 : e2[2 * m + 1]'hm = rev := by simpa [hmeq] using hgetRev
      simp [h1, rev]
  · unfold pairSrc; simp only [hltNew, ↓reduceDIte]
    simpa [htwo] using congrArg FlowEdge.src hgetFwd
  · unfold pairTo; simp only [hltNew, ↓reduceDIte]
    simpa [htwo] using congrArg FlowEdge.to hgetFwd
  · unfold pairCap; simp only [hltNew, ↓reduceDIte]
    simpa [htwo] using congrArg FlowEdge.cap hgetFwd

/-- Stage 1 (`buildPoolEdges`): adds `0 → 2 + t` edges matching `basePoolVec[t]`. -/
private theorem buildPoolEdges_struct (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (t : Nat) (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes)
    (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges) :
    let res := buildPoolEdges basePoolVec hpool t net hnet h8
    EdgesPrefix net.edges res.edges ∧
    PairedGraph res.edges ∧
    InitZeroFlow res.edges ∧
    (∀ m, net.edges.size / 2 ≤ m → m < res.edges.size / 2 →
      pairSrc res.edges m = 0 ∧ 2 + t ≤ pairTo res.edges m ∧ pairTo res.edges m < 8) ∧
    (∀ s (hs : s < 6),
      sumRangeNat (res.edges.size / 2 - net.edges.size / 2) (fun i =>
        let m := net.edges.size / 2 + i
        if pairSrc res.edges m == 0 && pairTo res.edges m == 2 + s then pairCap res.edges m else 0) =
      if t ≤ s then basePoolVec[s]'(by rw [hpool]; exact hs) else 0) := by
  unfold buildPoolEdges
  split
  · rename_i ht
    dsimp only
    split
    · rename_i hpos
      have hadd := addEdge_struct net 0 (2 + t) (basePoolVec[t]'(by rw [hpool]; exact ht)) 0
        hnet (by omega) (by omega) hp hz
      have ih := buildPoolEdges_struct basePoolVec hpool (t + 1)
        (net.addEdge 0 (2 + t) (basePoolVec[t]'(by rw [hpool]; exact ht)) 0 hnet (by omega) (by omega)).2
        (FlowNet.addEdge_valid net 0 (2 + t) _ 0 hnet (by omega) (by omega))
        (by rw [FlowNet.addEdge_numNodes]; exact h8) hadd.2.2.2.1 hadd.2.2.2.2.1
      have hsz1Eq := hadd.2.1
      have hsz1 : (net.addEdge 0 (2 + t) (basePoolVec[t]'(by rw [hpool]; exact ht)) 0 hnet (by omega) (by omega)).2.edges.size / 2 =
          net.edges.size / 2 + 1 := by omega
      have hpref := edgesPrefix_trans hadd.2.2.1 ih.1
      have hlt1 : 2 * (net.edges.size / 2) <
          (net.addEdge 0 (2 + t) (basePoolVec[t]'(by rw [hpool]; exact ht)) 0 hnet (by omega) (by omega)).2.edges.size := by
        have := hp.evenSize; omega
      have heq0 := edgesPrefix_pair ih.1 (net.edges.size / 2) hlt1
      let res1 := buildPoolEdges basePoolVec hpool (t + 1)
        (net.addEdge 0 (2 + t) (basePoolVec[t]'(by rw [hpool]; exact ht)) 0 hnet (by omega) (by omega)).2
        (FlowNet.addEdge_valid net 0 (2 + t) _ 0 hnet (by omega) (by omega))
        (by rw [FlowNet.addEdge_numNodes]; exact h8)
      have hnewSrc : pairSrc res1.edges (net.edges.size / 2) = 0 :=
        heq0.1.trans hadd.2.2.2.2.2.1
      have hnewTo : pairTo res1.edges (net.edges.size / 2) = 2 + t :=
        heq0.2.1.trans hadd.2.2.2.2.2.2.1
      have hnewCap : pairCap res1.edges (net.edges.size / 2) =
          basePoolVec[t]'(by rw [hpool]; exact ht) :=
        heq0.2.2.trans hadd.2.2.2.2.2.2.2
      have hresGe : (net.addEdge 0 (2 + t) (basePoolVec[t]'(by rw [hpool]; exact ht)) 0 hnet (by omega) (by omega)).2.edges.size ≤
          res1.edges.size := ih.1.sizeLe
      change EdgesPrefix net.edges res1.edges ∧
        PairedGraph res1.edges ∧
        InitZeroFlow res1.edges ∧
        (∀ m, net.edges.size / 2 ≤ m → m < res1.edges.size / 2 →
          pairSrc res1.edges m = 0 ∧ 2 + t ≤ pairTo res1.edges m ∧ pairTo res1.edges m < 8) ∧
        (∀ s (hs : s < 6),
          sumRangeNat (res1.edges.size / 2 - net.edges.size / 2) (fun i =>
            let m := net.edges.size / 2 + i
            if pairSrc res1.edges m == 0 && pairTo res1.edges m == 2 + s then pairCap res1.edges m else 0) =
          if t ≤ s then basePoolVec[s]'(by rw [hpool]; exact hs) else 0)
      refine ⟨hpref, ih.2.1, ih.2.2.1, ?_, ?_⟩
      · intro m hmLo hmHi
        by_cases hmEq : m = net.edges.size / 2
        · subst hmEq; exact ⟨hnewSrc, by omega, by omega⟩
        · have hsub := ih.2.2.2.1 m (by omega) hmHi
          dsimp only [res1] at hsub ⊢
          exact ⟨hsub.1, by omega, hsub.2.2⟩
      · intro s hs
        have hsp := sumRangeNat_split 1 (res1.edges.size / 2 - net.edges.size / 2) (by omega)
          (fun i =>
            let m := net.edges.size / 2 + i
            if pairSrc res1.edges m == 0 && pairTo res1.edges m == 2 + s then pairCap res1.edges m else 0)
        rw [hsp]
        have hhead : sumRangeNat 1 (fun i =>
            let m := net.edges.size / 2 + i
            if pairSrc res1.edges m == 0 && pairTo res1.edges m == 2 + s then pairCap res1.edges m else 0) =
            if t = s then basePoolVec[s]'(by rw [hpool]; exact hs) else 0 := by
          simp only [sumRangeNat, Nat.zero_add, Nat.add_zero, hnewSrc, hnewTo, hnewCap]
          by_cases hts : t = s
          · subst hts; simp
          · have hne : (2 + t == 2 + s) = false := by simp [hts]
            simp [hne, hts]
        have hsubEq :
            res1.edges.size / 2 - net.edges.size / 2 - 1 =
            res1.edges.size / 2 -
              (net.addEdge 0 (2 + t) (basePoolVec[t]'(by rw [hpool]; exact ht)) 0 hnet (by omega) (by omega)).2.edges.size / 2 := by
          omega
        have htailEq :
            sumRangeNat (res1.edges.size / 2 - net.edges.size / 2 - 1)
              (fun i =>
                let m := net.edges.size / 2 + (1 + i)
                if pairSrc res1.edges m == 0 && pairTo res1.edges m == 2 + s then pairCap res1.edges m else 0) =
            if t + 1 ≤ s then basePoolVec[s]'(by rw [hpool]; exact hs) else 0 := by
          rw [hsubEq, ← ih.2.2.2.2 s hs]
          apply sumRangeNat_congr
          intro i _
          have hmEq : net.edges.size / 2 + (1 + i) =
              (net.addEdge 0 (2 + t) (basePoolVec[t]'(by rw [hpool]; exact ht)) 0 hnet (by omega) (by omega)).2.edges.size / 2 + i := by
            omega
          rw [hmEq]
        rw [hhead, htailEq]
        by_cases hts : t = s
        · subst hts
          have hnotLe : ¬(t + 1 ≤ t) := by omega
          simp [hnotLe]
        · by_cases hlt : t < s
          · have hle1 : t ≤ s := by omega
            have hle2 : t + 1 ≤ s := by omega
            simp [hts, hle1, hle2]
          · have hnot1 : ¬(t ≤ s) := by omega
            have hnot2 : ¬(t + 1 ≤ s) := by omega
            simp [hts, hnot1, hnot2]
    · rename_i hzero
      have hcnt0 : basePoolVec[t]'(by rw [hpool]; exact ht) = 0 := by omega
      have ih := buildPoolEdges_struct basePoolVec hpool (t + 1) net hnet h8 hp hz
      refine ⟨ih.1, ih.2.1, ih.2.2.1, fun m hmLo hmHi => ?_, fun s hs => ?_⟩
      · have hsub := ih.2.2.2.1 m hmLo hmHi
        exact ⟨hsub.1, by omega, hsub.2.2⟩
      · rw [ih.2.2.2.2 s hs]
        by_cases hts : t = s
        · subst hts
          have hnotLe : ¬(t + 1 ≤ t) := by omega
          simp [hnotLe, hcnt0]
        · by_cases hlt : t < s
          · have h1 : t ≤ s := by omega
            have h2 : t + 1 ≤ s := by omega
            simp [h1, h2]
          · have h1 : ¬(t ≤ s) := by omega
            have h2 : ¬(t + 1 ≤ s) := by omega
            simp [h1, h2]
  · rename_i hge
    refine ⟨edgesPrefix_refl _, hp, hz, fun m hmLo hmHi => by omega, fun s hs => ?_⟩
    have hnotLe : ¬(t ≤ s) := by omega
    simp [sumRangeNat, hnotLe]
termination_by 6 - t

/-- Stage 2a (`buildOneBucketTypeEdges`): adds `bNode → 2 + t` edges for enabled bits of `b.mask`. -/
private theorem buildOneBucketTypeEdges_struct (netNum bNode : Nat) (hbNode : bNode < netNum)
    (b : SingleBucket) (t : Nat) (net : FlowNet) (hnet : net.Valid) (hnum : net.numNodes = netNum)
    (h8 : 8 ≤ netNum) (row : Array (Option Nat)) (hrow : row.size = 6)
    (hrowNone : ∀ s, t ≤ s → s < 6 → row[s]? = some none)
    (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges) :
    let res := buildOneBucketTypeEdges netNum bNode hbNode b t net hnet hnum h8 row hrow
    EdgesPrefix net.edges res.1.edges ∧
    PairedGraph res.1.edges ∧
    InitZeroFlow res.1.edges ∧
    res.2.size = 6 ∧
    (∀ m, net.edges.size / 2 ≤ m → m < res.1.edges.size / 2 →
      pairSrc res.1.edges m = bNode ∧ 2 + t ≤ pairTo res.1.edges m ∧ pairTo res.1.edges m < 8 ∧
      pairCap res.1.edges m = b.cap ∧
      (((b.mask >>> (pairTo res.1.edges m - 2)) &&& 1) = 1)) ∧
    (∀ s, s < t → res.2[s]? = row[s]?) ∧
    (∀ s, t ≤ s → s < 6 →
      if ((b.mask >>> s) &&& 1) == 1 then
        ∃ eIdx, res.2[s]? = some (some eIdx) ∧ eIdx % 2 = 0 ∧
          net.edges.size / 2 ≤ eIdx / 2 ∧ eIdx / 2 < res.1.edges.size / 2 ∧
          pairSrc res.1.edges (eIdx / 2) = bNode ∧
          pairTo res.1.edges (eIdx / 2) = 2 + s ∧
          pairCap res.1.edges (eIdx / 2) = b.cap ∧
          (∀ m, net.edges.size / 2 ≤ m → m < res.1.edges.size / 2 →
            pairTo res.1.edges m = 2 + s → m = eIdx / 2)
      else
        res.2[s]? = some none ∧
        (∀ m, net.edges.size / 2 ≤ m → m < res.1.edges.size / 2 →
          pairTo res.1.edges m ≠ 2 + s)) := by
  unfold buildOneBucketTypeEdges
  split
  · rename_i ht
    split
    · rename_i hbit
      let typeCost : Int := if t == 5 then 0 else 1
      let addRes := net.addEdge bNode (2 + t) b.cap typeCost hnet (by rw [hnum]; exact hbNode) (by omega)
      have hadd := addEdge_struct net bNode (2 + t) b.cap typeCost hnet (by rw [hnum]; exact hbNode) (by omega) hp hz
      let row' := row.set t (some addRes.1) (by rw [hrow]; exact ht)
      have hrow'None : ∀ s, t + 1 ≤ s → s < 6 → row'[s]? = some none := by
        intro s hle hs
        have hne : s ≠ t := by omega
        have hs' : s < row'.size := by simp [row', hrow, hs]
        have hs0 : s < row.size := by rw [hrow]; exact hs
        rw [Array.getElem?_eq_getElem hs']
        simp only [row', Array.getElem_set, Ne.symm hne, ↓reduceIte]
        have h0 := hrowNone s (by omega) hs
        rw [Array.getElem?_eq_getElem hs0] at h0
        exact h0
      have ih := buildOneBucketTypeEdges_struct netNum bNode hbNode b (t + 1) addRes.2
        (FlowNet.addEdge_valid net bNode (2 + t) b.cap typeCost hnet (by rw [hnum]; exact hbNode) (by omega))
        (by rw [FlowNet.addEdge_numNodes]; exact hnum) h8 row' (by simp [row', hrow])
        hrow'None hadd.2.2.2.1 hadd.2.2.2.2.1
      have hsz1Eq : addRes.2.edges.size = net.edges.size + 2 := hadd.2.1
      have hsz1 : addRes.2.edges.size / 2 = net.edges.size / 2 + 1 := by omega
      have hpref := edgesPrefix_trans hadd.2.2.1 ih.1
      have hlt1 : 2 * (net.edges.size / 2) < addRes.2.edges.size := by
        have := hp.evenSize; omega
      have hnew0 := edgesPrefix_pair ih.1 (net.edges.size / 2) hlt1
      have hsrc0 : pairSrc (buildOneBucketTypeEdges netNum bNode hbNode b (t + 1) addRes.2 _ _ h8 row' _).1.edges
          (net.edges.size / 2) = bNode := hnew0.1.trans hadd.2.2.2.2.2.1
      have hto0 : pairTo (buildOneBucketTypeEdges netNum bNode hbNode b (t + 1) addRes.2 _ _ h8 row' _).1.edges
          (net.edges.size / 2) = 2 + t := hnew0.2.1.trans hadd.2.2.2.2.2.2.1
      have hcap0 : pairCap (buildOneBucketTypeEdges netNum bNode hbNode b (t + 1) addRes.2 _ _ h8 row' _).1.edges
          (net.edges.size / 2) = b.cap := hnew0.2.2.trans hadd.2.2.2.2.2.2.2
      have hresGe : addRes.2.edges.size ≤
          (buildOneBucketTypeEdges netNum bNode hbNode b (t + 1) addRes.2 _ _ h8 row' _).1.edges.size :=
        ih.1.sizeLe
      dsimp only [addRes, row', typeCost] at hsz1Eq hsz1 hpref hsrc0 hto0 hcap0 hresGe ih ⊢
      refine ⟨hpref, ih.2.1, ih.2.2.1, ih.2.2.2.1, ?_, ?_, ?_⟩
      · intro m hmLo hmHi
        by_cases hmeq : m = net.edges.size / 2
        · subst hmeq
          have hbitEq : ((b.mask >>> t) &&& 1) = 1 := beq_iff_eq.mp hbit
          refine ⟨hsrc0, by omega, by omega, hcap0, ?_⟩
          rw [hto0]; simpa using hbitEq
        · have hsub := ih.2.2.2.2.1 m (by omega) hmHi
          exact ⟨hsub.1, by omega, hsub.2.2⟩
      · intro s hlt
        have hprev := ih.2.2.2.2.2.1 s (by omega)
        rw [hprev]
        have hs0 : s < row.size := by rw [hrow]; omega
        have hs' : s < (row.set t (some (net.addEdge bNode (2 + t) b.cap (if t == 5 then 0 else 1) hnet (by rw [hnum]; exact hbNode) (by omega)).1) (by rw [hrow]; exact ht)).size := by
          simp [hrow]; omega
        have hne : s ≠ t := by omega
        rw [Array.getElem?_eq_getElem hs', Array.getElem?_eq_getElem hs0]
        simp [Array.getElem_set, Ne.symm hne]
      · intro s hle hs
        by_cases hst : s = t
        · subst hst
          simp only [hbit, ↓reduceIte]
          have hprev := ih.2.2.2.2.2.1 s (by omega)
          have hs' : s < (row.set s (some (net.addEdge bNode (2 + s) b.cap (if s == 5 then 0 else 1) hnet (by rw [hnum]; exact hbNode) (by omega)).1) (by rw [hrow]; exact ht)).size := by
            simp [hrow, hs]
          have hrowS : (row.set s (some (net.addEdge bNode (2 + s) b.cap (if s == 5 then 0 else 1) hnet (by rw [hnum]; exact hbNode) (by omega)).1) (by rw [hrow]; exact ht))[s]? = some (some net.edges.size) := by
            rw [Array.getElem?_eq_getElem hs']
            simp [FlowNet.addEdge]
          refine ⟨net.edges.size, hprev.trans hrowS, hp.evenSize, Nat.le_refl _, by omega,
            hsrc0, hto0, hcap0, ?_⟩
          intro m hmLo hmHi htoM
          by_cases hmeq : m = net.edges.size / 2
          · exact hmeq
          · have hsub := ih.2.2.2.2.1 m (by omega) hmHi
            omega
        · have hsub := ih.2.2.2.2.2.2 s (by omega) hs
          by_cases hbitS : (((b.mask >>> s) &&& 1) == 1) = true
          · simp only [hbitS, ↓reduceIte] at hsub ⊢
            obtain ⟨eIdx, hopt, heven, hlo, hhi, hsr, hto, hcp, huniq⟩ := hsub
            refine ⟨eIdx, hopt, heven, by omega, hhi, hsr, hto, hcp, ?_⟩
            intro m hmLo hmHi htoM
            by_cases hmeq : m = net.edges.size / 2
            · subst hmeq; omega
            · exact huniq m (by omega) hmHi htoM
          · simp only [hbitS] at hsub ⊢
            obtain ⟨hopt, hnone⟩ := hsub
            refine ⟨hopt, fun m hmLo hmHi htoM => ?_⟩
            by_cases hmeq : m = net.edges.size / 2
            · subst hmeq; omega
            · exact hnone m (by omega) hmHi htoM
    · rename_i hnobit
      have ih := buildOneBucketTypeEdges_struct netNum bNode hbNode b (t + 1) net hnet hnum h8 row hrow
        (fun s hle hs => hrowNone s (by omega) hs) hp hz
      refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ?_, ?_, ?_⟩
      · intro m hmLo hmHi
        have hsub := ih.2.2.2.2.1 m hmLo hmHi
        exact ⟨hsub.1, by omega, hsub.2.2⟩
      · intro s hlt
        exact ih.2.2.2.2.2.1 s (by omega)
      · intro s hle hs
        by_cases hst : s = t
        · subst hst
          have hnobit' : (((b.mask >>> s) &&& 1) == 1) = false := by
            cases hb : (((b.mask >>> s) &&& 1) == 1) with
            | false => rfl
            | true => exact absurd hb hnobit
          simp only [hnobit', Bool.false_eq_true, ↓reduceIte]
          have hprev := ih.2.2.2.2.2.1 s (by omega)
          refine ⟨hprev.trans (hrowNone s (Nat.le_refl _) hs), fun m hmLo hmHi => ?_⟩
          have hsub := ih.2.2.2.2.1 m hmLo hmHi
          omega
        · exact ih.2.2.2.2.2.2 s (by omega) hs
  · rename_i hge
    dsimp only
    refine ⟨edgesPrefix_refl _, hp, hz, hrow, fun m hmLo hmHi => by omega,
      fun _ _ => rfl, fun s hle hs => by omega⟩
termination_by 6 - t

private def sumCapWhere (edges : Array FlowEdge) (lo hi : Nat) (P : Nat → Nat → Bool) : Nat :=
  sumRangeNat (hi - lo) (fun i =>
    if P (pairSrc edges (lo + i)) (pairTo edges (lo + i)) then pairCap edges (lo + i) else 0)

private def sumFlowWhere (edges : Array FlowEdge) (lo hi : Nat) (P : Nat → Nat → Bool) : Nat :=
  sumRangeNat (hi - lo) (fun i =>
    if P (pairSrc edges (lo + i)) (pairTo edges (lo + i)) then pairFlow edges (lo + i) else 0)

private theorem sumCapWhere_prefix {old new : Array FlowEdge} (hpref : EdgesPrefix old new)
    (lo hi : Nat) (hhi : 2 * hi ≤ old.size) (P : Nat → Nat → Bool) :
    sumCapWhere new lo hi P = sumCapWhere old lo hi P := by
  unfold sumCapWhere
  apply sumRangeNat_congr
  intro i hi'
  have hm : 2 * (lo + i) < old.size := by omega
  have heq := edgesPrefix_pair hpref (lo + i) hm
  rw [heq.1, heq.2.1, heq.2.2]

private theorem sumCapWhere_split (edges : Array FlowEdge) (lo mid hi : Nat)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) (P : Nat → Nat → Bool) :
    sumCapWhere edges lo hi P = sumCapWhere edges lo mid P + sumCapWhere edges mid hi P := by
  unfold sumCapWhere
  have hsp := sumRangeNat_split (mid - lo) (hi - lo) (by omega)
    (fun i => if P (pairSrc edges (lo + i)) (pairTo edges (lo + i)) then pairCap edges (lo + i) else 0)
  rw [hsp]
  congr 1
  have hsub : hi - lo - (mid - lo) = hi - mid := by omega
  rw [hsub]
  apply sumRangeNat_congr
  intro i _
  have hm : lo + (mid - lo + i) = mid + i := by omega
  rw [hm]

private theorem sumFlowWhere_split (edges : Array FlowEdge) (lo mid hi : Nat)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) (P : Nat → Nat → Bool) :
    sumFlowWhere edges lo hi P = sumFlowWhere edges lo mid P + sumFlowWhere edges mid hi P := by
  unfold sumFlowWhere
  have hsp := sumRangeNat_split (mid - lo) (hi - lo) (by omega)
    (fun i => if P (pairSrc edges (lo + i)) (pairTo edges (lo + i)) then pairFlow edges (lo + i) else 0)
  rw [hsp]
  congr 1
  have hsub : hi - lo - (mid - lo) = hi - mid := by omega
  rw [hsub]
  apply sumRangeNat_congr
  intro i _
  have hm : lo + (mid - lo + i) = mid + i := by omega
  rw [hm]

private theorem sumCapWhere_one (edges : Array FlowEdge) (lo : Nat) (P : Nat → Nat → Bool) :
    sumCapWhere edges lo (lo + 1) P =
      if P (pairSrc edges lo) (pairTo edges lo) then pairCap edges lo else 0 := by
  unfold sumCapWhere
  have h1 : lo + 1 - lo = 1 := by omega
  rw [h1]
  simp [sumRangeNat]

private theorem sumCapWhere_zero (edges : Array FlowEdge) (lo hi : Nat) (P : Nat → Nat → Bool)
    (hz : ∀ m, lo ≤ m → m < hi → P (pairSrc edges m) (pairTo edges m) = false) :
    sumCapWhere edges lo hi P = 0 := by
  unfold sumCapWhere
  apply sumRangeNat_zero
  intro i hi'
  have hP := hz (lo + i) (by omega) (by omega)
  simp [hP]

private theorem sumFlowWhere_zero (edges : Array FlowEdge) (lo hi : Nat) (P : Nat → Nat → Bool)
    (hz : ∀ m, lo ≤ m → m < hi → P (pairSrc edges m) (pairTo edges m) = false) :
    sumFlowWhere edges lo hi P = 0 := by
  unfold sumFlowWhere
  apply sumRangeNat_zero
  intro i hi'
  have hP := hz (lo + i) (by omega) (by omega)
  simp [hP]

private theorem sumFlowWhere_single (edges : Array FlowEdge) (lo hi k : Nat) (P : Nat → Nat → Bool)
    (hlo : lo ≤ k) (hhi : k < hi)
    (hkP : P (pairSrc edges k) (pairTo edges k) = true)
    (huniq : ∀ m, lo ≤ m → m < hi → P (pairSrc edges m) (pairTo edges m) = true → m = k) :
    sumFlowWhere edges lo hi P = pairFlow edges k := by
  unfold sumFlowWhere
  have h := sumRangeNat_single (hi - lo) (k - lo)
    (fun i => if P (pairSrc edges (lo + i)) (pairTo edges (lo + i)) then pairFlow edges (lo + i) else 0)
    (by omega)
    (fun i hi' hne => by
      cases hP : P (pairSrc edges (lo + i)) (pairTo edges (lo + i)) with
      | false => simp
      | true =>
        have heq := huniq (lo + i) (by omega) (by omega) hP
        omega)
  rw [h]
  have hidx : lo + (k - lo) = k := by omega
  rw [hidx, hkP]
  simp

private theorem sumFlowWhere_congr (edges : Array FlowEdge) (lo hi : Nat) (P Q : Nat → Nat → Bool)
    (h : ∀ m, lo ≤ m → m < hi → P (pairSrc edges m) (pairTo edges m) = Q (pairSrc edges m) (pairTo edges m)) :
    sumFlowWhere edges lo hi P = sumFlowWhere edges lo hi Q := by
  unfold sumFlowWhere
  apply sumRangeNat_congr
  intro i hi'
  rw [h (lo + i) (by omega) (by omega)]

private theorem sumFlowWhere_disj_or (edges : Array FlowEdge) (lo hi : Nat) (P Q : Nat → Nat → Bool)
    (hdisj : ∀ m, lo ≤ m → m < hi →
      !(P (pairSrc edges m) (pairTo edges m) && Q (pairSrc edges m) (pairTo edges m))) :
    sumFlowWhere edges lo hi (fun u v => P u v || Q u v) =
      sumFlowWhere edges lo hi P + sumFlowWhere edges lo hi Q := by
  unfold sumFlowWhere
  rw [← sumRangeNat_add]
  apply sumRangeNat_congr
  intro i hi'
  have hd := hdisj (lo + i) (by omega) (by omega)
  cases hP : P (pairSrc edges (lo + i)) (pairTo edges (lo + i)) <;>
    cases hQ : Q (pairSrc edges (lo + i)) (pairTo edges (lo + i)) <;>
    simp_all

/-- Stage 2b (`buildBucketEdges`): adds `0 → 8 + j` and `8 + j → 2 + t` edges for `k ≤ j < buckets.size`. -/
private theorem buildBucketEdges_struct (netNum : Nat) (buckets : Array SingleBucket) (k : Nat)
    (net : FlowNet) (hnet : net.Valid) (hnum : net.numNodes = netNum)
    (hb : 8 + buckets.size ≤ netNum)
    (bte : Array (Array (Option Nat))) (hbte : bte.size = buckets.size)
    (hbteNone : ∀ j, k ≤ j → j < buckets.size →
      bte[j]? = some (Array.replicate 6 none))
    (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges) :
    let res := buildBucketEdges netNum buckets k net hnet hnum hb bte hbte
    EdgesPrefix net.edges res.1.edges ∧
    PairedGraph res.1.edges ∧
    InitZeroFlow res.1.edges ∧
    res.2.size = buckets.size ∧
    (∀ m, net.edges.size / 2 ≤ m → m < res.1.edges.size / 2 →
      ∃ (j : Nat) (hj : j < buckets.size), k ≤ j ∧
        ((pairSrc res.1.edges m = 0 ∧ pairTo res.1.edges m = 8 + j) ∨
         (pairSrc res.1.edges m = 8 + j ∧ 2 ≤ pairTo res.1.edges m ∧ pairTo res.1.edges m < 8 ∧
          pairCap res.1.edges m = (buckets[j]'hj).cap ∧
          ((((buckets[j]'hj).mask >>> (pairTo res.1.edges m - 2)) &&& 1) = 1)))) ∧
    (∀ j (hj : j < buckets.size),
      sumCapWhere res.1.edges (net.edges.size / 2) (res.1.edges.size / 2) (fun _ v => v == 8 + j) =
        if k ≤ j then (buckets[j]'hj).cap else 0) ∧
    (∀ j, j < k → res.2[j]? = bte[j]?) ∧
    (∀ j (hj : j < buckets.size), k ≤ j →
      ∃ row, res.2[j]? = some row ∧ row.size = 6 ∧
        ∀ t, t < 6 →
          if (buckets[j]'hj).cap > 0 ∧ (((buckets[j]'hj).mask >>> t) &&& 1) == 1 then
            ∃ eIdx, row[t]? = some (some eIdx) ∧ eIdx % 2 = 0 ∧
              net.edges.size / 2 ≤ eIdx / 2 ∧ eIdx / 2 < res.1.edges.size / 2 ∧
              pairSrc res.1.edges (eIdx / 2) = 8 + j ∧
              pairTo res.1.edges (eIdx / 2) = 2 + t ∧
              pairCap res.1.edges (eIdx / 2) = (buckets[j]'hj).cap ∧
              (∀ m, net.edges.size / 2 ≤ m → m < res.1.edges.size / 2 →
                pairSrc res.1.edges m = 8 + j → pairTo res.1.edges m = 2 + t → m = eIdx / 2)
          else
            row[t]? = some none ∧
            (∀ m, net.edges.size / 2 ≤ m → m < res.1.edges.size / 2 →
              pairSrc res.1.edges m = 8 + j → pairTo res.1.edges m ≠ 2 + t)) := by
  unfold buildBucketEdges
  split
  · rename_i hk
    dsimp only
    split
    · rename_i hcapPos
      let b := buckets[k]'hk
      let bNode := 8 + k
      let net1 := (net.addEdge 0 bNode b.cap b.unitCost hnet (by omega) (by omega)).2
      have hadd := addEdge_struct net 0 bNode b.cap b.unitCost hnet (by omega) (by omega) hp hz
      have hnet1 : net1.Valid := FlowNet.addEdge_valid net 0 bNode b.cap b.unitCost hnet (by omega) (by omega)
      have hnum1 : net1.numNodes = netNum := by rw [FlowNet.addEdge_numNodes]; exact hnum
      let oneRes :=
        buildOneBucketTypeEdges netNum bNode (by omega) b 0 net1 hnet1 hnum1 (by omega)
          (Array.replicate 6 none) (by simp)
      have hone := buildOneBucketTypeEdges_struct netNum bNode (by omega) b 0 net1 hnet1 hnum1
        (by omega) (Array.replicate 6 none) (by simp)
        (fun s _ hs => by simp [Array.getElem?_eq_getElem (show s < (Array.replicate 6 (none : Option Nat)).size by simp [hs])])
        hadd.2.2.2.1 hadd.2.2.2.2.1
      have hProps := buildOneBucketTypeEdges_props netNum bNode (by omega) b 0 net1 hnet1 hnum1 (by omega)
        (Array.replicate 6 none) (by simp) (fun j hj _ heq => by
          simp only [Array.getElem_replicate] at heq; cases heq)
      let bte' := bte.set k oneRes.2 (by rw [hbte]; exact hk)
      have hbte'None : ∀ j, k + 1 ≤ j → j < buckets.size → bte'[j]? = some (Array.replicate 6 none) := by
        intro j hle hj
        have hj' : j < bte'.size := by simp [bte', hbte, hj]
        have hj0 : j < bte.size := by rw [hbte]; exact hj
        have hne : j ≠ k := by omega
        rw [Array.getElem?_eq_getElem hj']
        simp only [bte', Array.getElem_set, Ne.symm hne, ↓reduceIte]
        have h0 := hbteNone j (by omega) hj
        rw [Array.getElem?_eq_getElem hj0] at h0
        exact h0
      have ih := buildBucketEdges_struct netNum buckets (k + 1) oneRes.1 hProps.2.1 hProps.1 hb bte'
        (by simp [bte', hbte]) hbte'None hone.2.1 hone.2.2.1
      let finalRes := buildBucketEdges netNum buckets (k + 1) oneRes.1 hProps.2.1 hProps.1 hb bte' (by simp [bte', hbte])
      have hpref12 : EdgesPrefix net.edges oneRes.1.edges := edgesPrefix_trans hadd.2.2.1 hone.1
      have hprefAll : EdgesPrefix net.edges finalRes.1.edges := edgesPrefix_trans hpref12 ih.1
      have hsz0 : net1.edges.size = net.edges.size + 2 := hadd.2.1
      have hsz1 : net1.edges.size / 2 = net.edges.size / 2 + 1 := by omega
      have hle1 : net1.edges.size ≤ oneRes.1.edges.size := hone.1.sizeLe
      have hle2 : oneRes.1.edges.size ≤ finalRes.1.edges.size := ih.1.sizeLe
      have hev0 := hp.evenSize
      have hev1 := hadd.2.2.2.1.evenSize
      have hev2 := hone.2.1.evenSize
      have hfirstPair : pairSrc finalRes.1.edges (net.edges.size / 2) = 0 ∧
          pairTo finalRes.1.edges (net.edges.size / 2) = 8 + k ∧
          pairCap finalRes.1.edges (net.edges.size / 2) = b.cap := by
        have hp1 := edgesPrefix_pair (edgesPrefix_trans hone.1 ih.1) (net.edges.size / 2) (by omega)
        exact ⟨hp1.1.trans hadd.2.2.2.2.2.1, hp1.2.1.trans hadd.2.2.2.2.2.2.1,
          hp1.2.2.trans hadd.2.2.2.2.2.2.2⟩
      have honePairEq : ∀ m, m < oneRes.1.edges.size / 2 →
          pairSrc finalRes.1.edges m = pairSrc oneRes.1.edges m ∧
          pairTo finalRes.1.edges m = pairTo oneRes.1.edges m ∧
          pairCap finalRes.1.edges m = pairCap oneRes.1.edges m := fun m hm =>
        edgesPrefix_pair ih.1 m (by omega)
      change EdgesPrefix net.edges finalRes.1.edges ∧
        PairedGraph finalRes.1.edges ∧
        InitZeroFlow finalRes.1.edges ∧
        finalRes.2.size = buckets.size ∧
        (∀ m, net.edges.size / 2 ≤ m → m < finalRes.1.edges.size / 2 →
          ∃ (j : Nat) (hj : j < buckets.size), k ≤ j ∧
            ((pairSrc finalRes.1.edges m = 0 ∧ pairTo finalRes.1.edges m = 8 + j) ∨
             (pairSrc finalRes.1.edges m = 8 + j ∧ 2 ≤ pairTo finalRes.1.edges m ∧ pairTo finalRes.1.edges m < 8 ∧
              pairCap finalRes.1.edges m = (buckets[j]'hj).cap ∧
              ((((buckets[j]'hj).mask >>> (pairTo finalRes.1.edges m - 2)) &&& 1) = 1)))) ∧
        (∀ j (hj : j < buckets.size),
          sumCapWhere finalRes.1.edges (net.edges.size / 2) (finalRes.1.edges.size / 2) (fun _ v => v == 8 + j) =
            if k ≤ j then (buckets[j]'hj).cap else 0) ∧
        (∀ j, j < k → finalRes.2[j]? = bte[j]?) ∧
        (∀ j (hj : j < buckets.size), k ≤ j →
          ∃ row, finalRes.2[j]? = some row ∧ row.size = 6 ∧
            ∀ t, t < 6 →
              if (buckets[j]'hj).cap > 0 ∧ (((buckets[j]'hj).mask >>> t) &&& 1) == 1 then
                ∃ eIdx, row[t]? = some (some eIdx) ∧ eIdx % 2 = 0 ∧
                  net.edges.size / 2 ≤ eIdx / 2 ∧ eIdx / 2 < finalRes.1.edges.size / 2 ∧
                  pairSrc finalRes.1.edges (eIdx / 2) = 8 + j ∧
                  pairTo finalRes.1.edges (eIdx / 2) = 2 + t ∧
                  pairCap finalRes.1.edges (eIdx / 2) = (buckets[j]'hj).cap ∧
                  (∀ m, net.edges.size / 2 ≤ m → m < finalRes.1.edges.size / 2 →
                    pairSrc finalRes.1.edges m = 8 + j → pairTo finalRes.1.edges m = 2 + t → m = eIdx / 2)
              else
                row[t]? = some none ∧
                (∀ m, net.edges.size / 2 ≤ m → m < finalRes.1.edges.size / 2 →
                  pairSrc finalRes.1.edges m = 8 + j → pairTo finalRes.1.edges m ≠ 2 + t))
      refine ⟨hprefAll, ih.2.1, ih.2.2.1, ih.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · intro m hmLo hmHi
        by_cases hm0 : m = net.edges.size / 2
        · subst hm0
          exact ⟨k, hk, Nat.le_refl _, Or.inl ⟨hfirstPair.1, hfirstPair.2.1⟩⟩
        · by_cases hm1 : m < oneRes.1.edges.size / 2
          · have hpe := honePairEq m hm1
            have hmSpec := hone.2.2.2.2.1 m (by omega) hm1
            dsimp only [oneRes] at hpe ⊢
            refine ⟨k, hk, Nat.le_refl _, Or.inr ⟨hpe.1.trans hmSpec.1, ?_, ?_, ?_, ?_⟩⟩
            · rw [hpe.2.1]; have := hmSpec.2.1; omega
            · rw [hpe.2.1]; exact hmSpec.2.2.1
            · rw [hpe.2.2]; exact hmSpec.2.2.2.1
            · rw [hpe.2.1]; exact hmSpec.2.2.2.2
          · obtain ⟨j, hj, hkj, hcase⟩ := ih.2.2.2.2.1 m (by omega) hmHi
            exact ⟨j, hj, by omega, hcase⟩
      · intro j hj
        rw [sumCapWhere_split finalRes.1.edges (net.edges.size / 2) (net1.edges.size / 2)
          (finalRes.1.edges.size / 2) (by omega) (by omega)]
        rw [sumCapWhere_split finalRes.1.edges (net1.edges.size / 2) (oneRes.1.edges.size / 2)
          (finalRes.1.edges.size / 2) (by omega) (by omega)]
        have hmid0 : sumCapWhere finalRes.1.edges (net1.edges.size / 2) (oneRes.1.edges.size / 2)
            (fun _ v => v == 8 + j) = 0 := by
          apply sumCapWhere_zero
          intro m hlo hhi
          have hpe := honePairEq m hhi
          have hmSpec := hone.2.2.2.2.1 m hlo hhi
          dsimp only [oneRes] at hpe
          have hne : pairTo finalRes.1.edges m ≠ 8 + j := by rw [hpe.2.1]; have := hmSpec.2.2.1; omega
          simp [hne]
        have hhead : sumCapWhere finalRes.1.edges (net.edges.size / 2) (net1.edges.size / 2)
            (fun _ v => v == 8 + j) = if j = k then b.cap else 0 := by
          rw [hsz1, sumCapWhere_one, hfirstPair.2.1, hfirstPair.2.2]
          by_cases hjk : j = k
          · subst hjk; simp
          · have hne : (8 + k == 8 + j) = false := by simp; omega
            simp [hne, hjk]
        have htail := ih.2.2.2.2.2.1 j hj
        rw [hmid0, hhead, htail]
        by_cases hjk : j = k
        · subst hjk
          have hnot : ¬(j + 1 ≤ j) := by omega
          simp [b, hnot]
        · by_cases hlt : k < j
          · have h1 : k ≤ j := by omega
            have h2 : k + 1 ≤ j := by omega
            simp [hjk, h1, h2]
          · have h1 : ¬(k ≤ j) := by omega
            have h2 : ¬(k + 1 ≤ j) := by omega
            simp [hjk, h1, h2]
      · intro j hlt
        have hprev := ih.2.2.2.2.2.2.1 j (by omega)
        rw [hprev]
        have hj0 : j < bte.size := by rw [hbte]; omega
        have hj' : j < bte'.size := by simp [bte', hbte]; omega
        have hne : j ≠ k := by omega
        rw [Array.getElem?_eq_getElem hj', Array.getElem?_eq_getElem hj0]
        simp [bte', Array.getElem_set, Ne.symm hne]
      · intro j hj hkj
        by_cases hjk : j = k
        · subst hjk
          have hprev := ih.2.2.2.2.2.2.1 j (by omega)
          have hj' : j < bte'.size := by simp [bte', hbte, hj]
          have hrowEq : finalRes.2[j]? = some oneRes.2 := by
            rw [hprev, Array.getElem?_eq_getElem hj']
            simp [bte']
          refine ⟨oneRes.2, hrowEq, hone.2.2.2.1, fun t ht => ?_⟩
          have honeT := hone.2.2.2.2.2.2 t (Nat.zero_le t) ht
          dsimp only [b] at honeT
          by_cases hbit : (((buckets[j]'hj).mask >>> t) &&& 1) == 1
          · simp only [hcapPos, hbit, and_self, ↓reduceIte] at honeT ⊢
            obtain ⟨eIdx, hopt, heven, hlo, hhi, hsr, hto, hcp, huniq⟩ := honeT
            have hpe := honePairEq (eIdx / 2) hhi
            have hltFin : eIdx / 2 < finalRes.1.edges.size / 2 := by
              have hhi' : eIdx / 2 < oneRes.1.edges.size / 2 := hhi
              omega
            dsimp only [oneRes, b] at hpe hrowEq hopt hsr hto hcp ⊢
            refine ⟨eIdx, hopt, heven, by omega, hltFin, hpe.1.trans hsr, hpe.2.1.trans hto,
              hpe.2.2.trans hcp, ?_⟩
            intro m hmLo hmHi hsrcM htoM
            by_cases hm0 : m = net.edges.size / 2
            · subst hm0; rw [hfirstPair.1] at hsrcM; omega
            · by_cases hm1 : m < oneRes.1.edges.size / 2
              · have hpeM := honePairEq m hm1
                exact huniq m (by omega) hm1 (hpeM.2.1.symm.trans htoM)
              · obtain ⟨j', _, hkj', hcase⟩ := ih.2.2.2.2.1 m (by omega) hmHi
                dsimp only [finalRes] at hsrcM
                rcases hcase with ⟨hs0, _⟩ | ⟨hsj', _⟩
                · omega
                · omega
          · have hbitF : ((((buckets[j]'hj).mask >>> t) &&& 1) == 1) = false := by
              cases hb' : (((buckets[j]'hj).mask >>> t) &&& 1) == 1 with
              | false => rfl
              | true => exact absurd hb' hbit
            simp only [hbitF, Bool.false_eq_true, and_false, ↓reduceIte] at honeT ⊢
            refine ⟨honeT.1, fun m hmLo hmHi hsrcM htoM => ?_⟩
            by_cases hm0 : m = net.edges.size / 2
            · subst hm0; rw [hfirstPair.1] at hsrcM; omega
            · by_cases hm1 : m < oneRes.1.edges.size / 2
              · have hpeM := honePairEq m hm1
                exact honeT.2 m (by omega) hm1 (hpeM.2.1.symm.trans htoM)
              · obtain ⟨j', _, hkj', hcase⟩ := ih.2.2.2.2.1 m (by omega) hmHi
                dsimp only [finalRes] at hsrcM
                rcases hcase with ⟨hs0, _⟩ | ⟨hsj', _⟩
                · omega
                · omega
        · obtain ⟨row, hrowEq, hrowSz, hrowT⟩ := ih.2.2.2.2.2.2.2 j hj (by omega)
          refine ⟨row, hrowEq, hrowSz, fun t ht => ?_⟩
          have htSpec := hrowT t ht
          by_cases hcond : (buckets[j]'hj).cap > 0 ∧ (((buckets[j]'hj).mask >>> t) &&& 1) == 1
          · simp only [hcond] at htSpec ⊢
            obtain ⟨eIdx, hopt, heven, hlo, hhi, hsr, hto, hcp, huniq⟩ := htSpec
            refine ⟨eIdx, hopt, heven, by omega, hhi, hsr, hto, hcp, ?_⟩
            intro m hmLo hmHi hsrcM htoM
            by_cases hm0 : m = net.edges.size / 2
            · subst hm0; rw [hfirstPair.1] at hsrcM; omega
            · by_cases hm1 : m < oneRes.1.edges.size / 2
              · have hpeM := honePairEq m hm1
                have hmSpec := hone.2.2.2.2.1 m (by omega) hm1
                have : pairSrc finalRes.1.edges m = 8 + k := hpeM.1.trans hmSpec.1
                omega
              · exact huniq m (by omega) hmHi hsrcM htoM
          · simp only [hcond] at htSpec ⊢
            refine ⟨htSpec.1, fun m hmLo hmHi hsrcM htoM => ?_⟩
            by_cases hm0 : m = net.edges.size / 2
            · subst hm0; rw [hfirstPair.1] at hsrcM; omega
            · by_cases hm1 : m < oneRes.1.edges.size / 2
              · have hpeM := honePairEq m hm1
                have hmSpec := hone.2.2.2.2.1 m (by omega) hm1
                have : pairSrc finalRes.1.edges m = 8 + k := hpeM.1.trans hmSpec.1
                omega
              · exact htSpec.2 m (by omega) hmHi hsrcM htoM
    · rename_i hcapZero
      have hcap0 : (buckets[k]'hk).cap = 0 := by omega
      have ih := buildBucketEdges_struct netNum buckets (k + 1) net hnet hnum hb bte hbte
        (fun j hle hj => hbteNone j (by omega) hj) hp hz
      refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · intro m hmLo hmHi
        obtain ⟨j, hj, hkj, hcase⟩ := ih.2.2.2.2.1 m hmLo hmHi
        exact ⟨j, hj, by omega, hcase⟩
      · intro j hj
        rw [ih.2.2.2.2.2.1 j hj]
        by_cases hjk : j = k
        · subst hjk
          have hnot : ¬(j + 1 ≤ j) := by omega
          simp [hnot, hcap0]
        · by_cases hlt : k < j
          · have h1 : k ≤ j := by omega
            have h2 : k + 1 ≤ j := by omega
            simp [h1, h2]
          · have h1 : ¬(k ≤ j) := by omega
            have h2 : ¬(k + 1 ≤ j) := by omega
            simp [h1, h2]
      · intro j hlt
        exact ih.2.2.2.2.2.2.1 j (by omega)
      · intro j hj hkj
        by_cases hjk : j = k
        · subst hjk
          have hprev := ih.2.2.2.2.2.2.1 j (by omega)
          have hrowEq : (buildBucketEdges netNum buckets (j + 1) net hnet hnum hb bte hbte).2[j]? =
              some (Array.replicate 6 none) := hprev.trans (hbteNone j (Nat.le_refl _) hj)
          refine ⟨Array.replicate 6 none, hrowEq, by simp, fun t ht => ?_⟩
          have hnotCond : ¬((buckets[j]'hj).cap > 0 ∧ (((buckets[j]'hj).mask >>> t) &&& 1) == 1) := by
            intro h; omega
          simp only [hnotCond, ↓reduceIte]
          refine ⟨by simp [Array.getElem?_eq_getElem (show t < (Array.replicate 6 (none : Option Nat)).size by simp [ht])],
            fun m hmLo hmHi hsrcM _ => ?_⟩
          obtain ⟨j', _, hkj', hcase⟩ := ih.2.2.2.2.1 m hmLo hmHi
          rcases hcase with ⟨hs0, _⟩ | ⟨hsj', _⟩ <;> omega
        · exact ih.2.2.2.2.2.2.2 j hj (by omega)
  · rename_i hge
    dsimp only
    refine ⟨edgesPrefix_refl _, hp, hz, hbte, fun m hmLo hmHi => by omega, ?_,
      fun _ _ => rfl, fun j hj hkj => by omega⟩
    intro j hj
    have hnot : ¬(k ≤ j) := by omega
    simp [sumCapWhere, sumRangeNat, hnot]
termination_by buckets.size - k

/-- Stage 3a (`buildWildEdgesFrom`): adds `2 + src → 2 + dst` edges (`dst < 5`, `dst ≠ src`). -/
private theorem buildWildEdgesFrom_struct (src totalNeed dst : Nat) (hsrc : src < 6)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes)
    (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges) :
    let res := buildWildEdgesFrom src totalNeed dst hsrc net hnet h8
    EdgesPrefix net.edges res.edges ∧
    PairedGraph res.edges ∧
    InitZeroFlow res.edges ∧
    (∀ m, net.edges.size / 2 ≤ m → m < res.edges.size / 2 →
      pairSrc res.edges m = 2 + src ∧ 2 ≤ pairTo res.edges m ∧ pairTo res.edges m < 7) := by
  unfold buildWildEdgesFrom
  split
  · rename_i hdst
    split
    · have hadd := addEdge_struct net (2 + src) (2 + dst) totalNeed 1 hnet (by omega) (by omega) hp hz
      let net1 := (net.addEdge (2 + src) (2 + dst) totalNeed 1 hnet (by omega) (by omega)).2
      have ih := buildWildEdgesFrom_struct src totalNeed (dst + 1) hsrc net1
        (FlowNet.addEdge_valid net (2 + src) (2 + dst) totalNeed 1 hnet (by omega) (by omega))
        (by rw [FlowNet.addEdge_numNodes]; exact h8) hadd.2.2.2.1 hadd.2.2.2.2.1
      have hszEq : net1.edges.size = net.edges.size + 2 := hadd.2.1
      have hsz1 : net1.edges.size / 2 = net.edges.size / 2 + 1 := by omega
      have hpref := edgesPrefix_trans hadd.2.2.1 ih.1
      have hev0 := hp.evenSize
      have hnew := edgesPrefix_pair ih.1 (net.edges.size / 2) (by omega)
      dsimp only [net1] at hszEq hsz1 hpref hnew ih ⊢
      refine ⟨hpref, ih.2.1, ih.2.2.1, fun m hmLo hmHi => ?_⟩
      by_cases hm0 : m = net.edges.size / 2
      · subst hm0
        refine ⟨hnew.1.trans hadd.2.2.2.2.2.1, ?_, ?_⟩
        · rw [hnew.2.1, hadd.2.2.2.2.2.2.1]; omega
        · rw [hnew.2.1, hadd.2.2.2.2.2.2.1]; omega
      · exact ih.2.2.2 m (by omega) hmHi
    · exact buildWildEdgesFrom_struct src totalNeed (dst + 1) hsrc net hnet h8 hp hz
  · exact ⟨edgesPrefix_refl _, hp, hz, fun _ hmLo hmHi => by omega⟩
termination_by 5 - dst

/-- Stage 3b (`buildWildEdges`): adds CR 609.4b wildcard edges (`2 ≤ src < 8`, `2 ≤ to < 7`). -/
private theorem buildWildEdges_struct (totalNeed : Nat) (anyColor : Bool) (wildMask src : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes)
    (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges) :
    let res := buildWildEdges totalNeed anyColor wildMask src net hnet h8
    EdgesPrefix net.edges res.edges ∧
    PairedGraph res.edges ∧
    InitZeroFlow res.edges ∧
    (∀ m, net.edges.size / 2 ≤ m → m < res.edges.size / 2 →
      2 ≤ pairSrc res.edges m ∧ pairSrc res.edges m < 8 ∧
      2 ≤ pairTo res.edges m ∧ pairTo res.edges m < 7 ∧
      (anyColor = true ∨ (pairSrc res.edges m - 2 < 5 ∧
        ((wildMask >>> (pairSrc res.edges m - 2)) &&& 1) = 1))) := by
  unfold buildWildEdges
  split
  · rename_i hany
    split
    · rename_i hsrc
      have h1 := buildWildEdgesFrom_struct src totalNeed 0 hsrc net hnet h8 hp hz
      have hP1 := buildWildEdgesFrom_props src totalNeed 0 hsrc net hnet h8
      let net1 := buildWildEdgesFrom src totalNeed 0 hsrc net hnet h8
      have ih := buildWildEdges_struct totalNeed anyColor wildMask (src + 1) net1 hP1.2.1
        (by rw [hP1.1]; exact h8) h1.2.1 h1.2.2.1
      have hpref := edgesPrefix_trans h1.1 ih.1
      have hev1 := h1.2.1.evenSize
      dsimp only [net1] at hpref ih ⊢
      refine ⟨hpref, ih.2.1, ih.2.2.1, fun m hmLo hmHi => ?_⟩
      by_cases hm1 : m < (buildWildEdgesFrom src totalNeed 0 hsrc net hnet h8).edges.size / 2
      · have hpe := edgesPrefix_pair ih.1 m (by omega)
        have hsub := h1.2.2.2 m hmLo hm1
        rw [hpe.1, hpe.2.1]
        exact ⟨by omega, by omega, hsub.2.1, hsub.2.2, Or.inl hany⟩
      · exact ih.2.2.2 m (by omega) hmHi
    · exact ⟨edgesPrefix_refl _, hp, hz, fun _ hmLo hmHi => by omega⟩
  · split
    · split
      · rename_i hsrc
        split
        · rename_i hbit
          have h1 := buildWildEdgesFrom_struct src totalNeed 0 (by omega) net hnet h8 hp hz
          have hP1 := buildWildEdgesFrom_props src totalNeed 0 (by omega) net hnet h8
          let net1 := buildWildEdgesFrom src totalNeed 0 (by omega) net hnet h8
          have ih := buildWildEdges_struct totalNeed anyColor wildMask (src + 1) net1 hP1.2.1
            (by rw [hP1.1]; exact h8) h1.2.1 h1.2.2.1
          have hpref := edgesPrefix_trans h1.1 ih.1
          have hev1 := h1.2.1.evenSize
          dsimp only [net1] at hpref ih ⊢
          refine ⟨hpref, ih.2.1, ih.2.2.1, fun m hmLo hmHi => ?_⟩
          by_cases hm1 : m < (buildWildEdgesFrom src totalNeed 0 (by omega) net hnet h8).edges.size / 2
          · have hpe := edgesPrefix_pair ih.1 m (by omega)
            have hsub := h1.2.2.2 m hmLo hm1
            rw [hpe.1, hpe.2.1]
            have hbitEq : ((wildMask >>> src) &&& 1) = 1 := beq_iff_eq.mp hbit
            refine ⟨by omega, by omega, hsub.2.1, hsub.2.2, Or.inr ⟨by omega, ?_⟩⟩
            rw [hsub.1]; simpa using hbitEq
          · exact ih.2.2.2 m (by omega) hmHi
        · exact buildWildEdges_struct totalNeed anyColor wildMask (src + 1) net hnet h8 hp hz
      · exact ⟨edgesPrefix_refl _, hp, hz, fun _ hmLo hmHi => by omega⟩
    · exact ⟨edgesPrefix_refl _, hp, hz, fun _ hmLo hmHi => by omega⟩
termination_by 6 - src

/-- Stage 4 (`buildFixedDemandEdges`): adds `2 + t → 1` edges matching `fixedNeed[t]`. -/
private theorem buildFixedDemandEdges_struct (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid)
    (t : Nat) (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes)
    (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges) :
    let res := buildFixedDemandEdges fixedNeed hfixed t net hnet h8
    EdgesPrefix net.edges res.edges ∧
    PairedGraph res.edges ∧
    InitZeroFlow res.edges ∧
    (∀ m, net.edges.size / 2 ≤ m → m < res.edges.size / 2 →
      2 + t ≤ pairSrc res.edges m ∧ pairSrc res.edges m < 8 ∧ pairTo res.edges m = 1) ∧
    (∀ s (hs : s < 6),
      sumCapWhere res.edges (net.edges.size / 2) (res.edges.size / 2)
        (fun u v => u == 2 + s && v == 1) =
      if t ≤ s then fixedNeed[s]'(by rw [hfixed]; exact hs) else 0) ∧
    sumCapWhere res.edges (net.edges.size / 2) (res.edges.size / 2) (fun _ v => v == 1) =
      sumRangeNat (6 - t) (fun i =>
        if hi : t + i < 6 then fixedNeed[t + i]'(by rw [hfixed]; exact hi) else 0) := by
  unfold buildFixedDemandEdges
  split
  · rename_i ht
    dsimp only
    split
    · rename_i hpos
      have hadd := addEdge_struct net (2 + t) 1 (fixedNeed[t]'(by rw [hfixed]; exact ht)) 0
        hnet (by omega) (by omega) hp hz
      let net1 := (net.addEdge (2 + t) 1 (fixedNeed[t]'(by rw [hfixed]; exact ht)) 0 hnet (by omega) (by omega)).2
      have ih := buildFixedDemandEdges_struct fixedNeed hfixed (t + 1) net1
        (FlowNet.addEdge_valid net (2 + t) 1 _ 0 hnet (by omega) (by omega))
        (by rw [FlowNet.addEdge_numNodes]; exact h8) hadd.2.2.2.1 hadd.2.2.2.2.1
      let res1 := buildFixedDemandEdges fixedNeed hfixed (t + 1) net1
        (FlowNet.addEdge_valid net (2 + t) 1 _ 0 hnet (by omega) (by omega))
        (by rw [FlowNet.addEdge_numNodes]; exact h8)
      have hpref := edgesPrefix_trans hadd.2.2.1 ih.1
      have hev0 := hp.evenSize
      have hszEq : net1.edges.size = net.edges.size + 2 := hadd.2.1
      have hsz1 : net1.edges.size / 2 = net.edges.size / 2 + 1 := by omega
      have hle1 : net1.edges.size ≤ res1.edges.size := ih.1.sizeLe
      have heq0 := edgesPrefix_pair ih.1 (net.edges.size / 2) (by omega)
      have hsrc0 : pairSrc res1.edges (net.edges.size / 2) = 2 + t := heq0.1.trans hadd.2.2.2.2.2.1
      have hto0 : pairTo res1.edges (net.edges.size / 2) = 1 := heq0.2.1.trans hadd.2.2.2.2.2.2.1
      have hcap0 : pairCap res1.edges (net.edges.size / 2) = fixedNeed[t]'(by rw [hfixed]; exact ht) :=
        heq0.2.2.trans hadd.2.2.2.2.2.2.2
      change EdgesPrefix net.edges res1.edges ∧
        PairedGraph res1.edges ∧
        InitZeroFlow res1.edges ∧
        (∀ m, net.edges.size / 2 ≤ m → m < res1.edges.size / 2 →
          2 + t ≤ pairSrc res1.edges m ∧ pairSrc res1.edges m < 8 ∧ pairTo res1.edges m = 1) ∧
        (∀ s (hs : s < 6),
          sumCapWhere res1.edges (net.edges.size / 2) (res1.edges.size / 2)
            (fun u v => u == 2 + s && v == 1) =
          if t ≤ s then fixedNeed[s]'(by rw [hfixed]; exact hs) else 0) ∧
        sumCapWhere res1.edges (net.edges.size / 2) (res1.edges.size / 2) (fun _ v => v == 1) =
          sumRangeNat (6 - t) (fun i =>
            if hi : t + i < 6 then fixedNeed[t + i]'(by rw [hfixed]; exact hi) else 0)
      refine ⟨hpref, ih.2.1, ih.2.2.1, ?_, ?_, ?_⟩
      · intro m hmLo hmHi
        by_cases hm0 : m = net.edges.size / 2
        · subst hm0; exact ⟨by omega, by omega, hto0⟩
        · have hsub := ih.2.2.2.1 m (by omega) hmHi
          dsimp only [res1] at hsub ⊢
          exact ⟨by omega, hsub.2.1, hsub.2.2⟩
      · intro s hs
        rw [sumCapWhere_split res1.edges (net.edges.size / 2) (net1.edges.size / 2) (res1.edges.size / 2)
          (by omega) (by omega), hsz1, sumCapWhere_one, hsrc0, hto0, hcap0, ← hsz1, ih.2.2.2.2.1 s hs]
        by_cases hts : t = s
        · subst hts
          have hnot : ¬(t + 1 ≤ t) := by omega
          simp [hnot]
        · have hne : (2 + t == 2 + s) = false := by simp; omega
          by_cases hlt : t < s
          · have h1 : t ≤ s := by omega
            have h2 : t + 1 ≤ s := by omega
            simp [hne, h1, h2]
          · have h1 : ¬(t ≤ s) := by omega
            have h2 : ¬(t + 1 ≤ s) := by omega
            simp [hne, h1, h2]
      · rw [sumCapWhere_split res1.edges (net.edges.size / 2) (net1.edges.size / 2) (res1.edges.size / 2)
          (by omega) (by omega), hsz1, sumCapWhere_one, hto0, hcap0, ← hsz1, ih.2.2.2.2.2]
        have hsp := sumRangeNat_split 1 (6 - t) (by omega)
          (fun i => if hi : t + i < 6 then fixedNeed[t + i]'(by rw [hfixed]; exact hi) else 0)
        rw [hsp]
        have hsub6 : 6 - t - 1 = 6 - (t + 1) := by omega
        rw [hsub6]
        have hhead : sumRangeNat 1 (fun i =>
            if hi : t + i < 6 then fixedNeed[t + i]'(by rw [hfixed]; exact hi) else 0) =
            fixedNeed[t]'(by rw [hfixed]; exact ht) := by
          simp [sumRangeNat, ht]
        have htail : sumRangeNat (6 - (t + 1)) (fun i =>
            if hi : t + (1 + i) < 6 then fixedNeed[t + (1 + i)]'(by rw [hfixed]; exact hi) else 0) =
            sumRangeNat (6 - (t + 1)) (fun i =>
              if hi : t + 1 + i < 6 then fixedNeed[t + 1 + i]'(by rw [hfixed]; exact hi) else 0) := by
          apply sumRangeNat_congr
          intro i _
          have hidx : t + (1 + i) = t + 1 + i := by omega
          simp [hidx]
        rw [hhead, htail]
        simp
    · rename_i hzero
      have hcnt0 : fixedNeed[t]'(by rw [hfixed]; exact ht) = 0 := by omega
      have ih := buildFixedDemandEdges_struct fixedNeed hfixed (t + 1) net hnet h8 hp hz
      refine ⟨ih.1, ih.2.1, ih.2.2.1, fun m hmLo hmHi => ?_, fun s hs => ?_, ?_⟩
      · have hsub := ih.2.2.2.1 m hmLo hmHi
        exact ⟨by omega, hsub.2.1, hsub.2.2⟩
      · rw [ih.2.2.2.2.1 s hs]
        by_cases hts : t = s
        · subst hts
          have hnot : ¬(t + 1 ≤ t) := by omega
          simp [hnot, hcnt0]
        · by_cases hlt : t < s
          · have h1 : t ≤ s := by omega
            have h2 : t + 1 ≤ s := by omega
            simp [h1, h2]
          · have h1 : ¬(t ≤ s) := by omega
            have h2 : ¬(t + 1 ≤ s) := by omega
            simp [h1, h2]
      · rw [ih.2.2.2.2.2]
        have hsp := sumRangeNat_split 1 (6 - t) (by omega)
          (fun i => if hi : t + i < 6 then fixedNeed[t + i]'(by rw [hfixed]; exact hi) else 0)
        rw [hsp]
        have hsub6 : 6 - t - 1 = 6 - (t + 1) := by omega
        rw [hsub6]
        have hhead : sumRangeNat 1 (fun i =>
            if hi : t + i < 6 then fixedNeed[t + i]'(by rw [hfixed]; exact hi) else 0) = 0 := by
          simp [sumRangeNat, ht, hcnt0]
        rw [hhead, Nat.zero_add]
        apply sumRangeNat_congr
        intro i _
        have hidx : t + (1 + i) = t + 1 + i := by omega
        simp [hidx]
  · rename_i hge
    have h6t : 6 - t = 0 := by omega
    refine ⟨edgesPrefix_refl _, hp, hz, fun _ hmLo hmHi => by omega, fun s hs => ?_, ?_⟩
    · have hnot : ¬(t ≤ s) := by omega
      simp [sumCapWhere, sumRangeNat, hnot]
    · simp [sumCapWhere, h6t, sumRangeNat]
termination_by 6 - t

/-- Stage 5 (`buildHybridDemandEdges`): adds `2 + a → hybBase + r`, `2 + b → hybBase + r`,
and `hybBase + r → 1` edges for `j ≤ r < hybrids.size`. -/
private theorem buildHybridDemandEdges_struct (hybBase : Nat)
    (hybrids : Array (Nat × Nat × Nat)) (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    (j : Nat) (net : FlowNet) (hnet : net.Valid)
    (h8 : 8 ≤ net.numNodes) (hbound : hybBase + hybrids.size ≤ net.numNodes)
    (hhyb8 : 8 ≤ hybBase)
    (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges) :
    let res := buildHybridDemandEdges hybBase hybrids hhyb j net hnet h8 hbound
    EdgesPrefix net.edges res.edges ∧
    PairedGraph res.edges ∧
    InitZeroFlow res.edges ∧
    (∀ m, net.edges.size / 2 ≤ m → m < res.edges.size / 2 →
      ∃ (r : Nat) (hr : r < hybrids.size), j ≤ r ∧
        ((pairSrc res.edges m = 2 + (hybrids[r]'hr).1 ∧ pairTo res.edges m = hybBase + r) ∨
         (pairSrc res.edges m = 2 + (hybrids[r]'hr).2.1 ∧ pairTo res.edges m = hybBase + r) ∨
         (pairSrc res.edges m = hybBase + r ∧ pairTo res.edges m = 1))) ∧
    (∀ r (hr : r < hybrids.size),
      sumCapWhere res.edges (net.edges.size / 2) (res.edges.size / 2)
        (fun u v => u == hybBase + r && v == 1) =
      if j ≤ r then (hybrids[r]'hr).2.2 else 0) ∧
    sumCapWhere res.edges (net.edges.size / 2) (res.edges.size / 2) (fun _ v => v == 1) =
      sumRangeNat (hybrids.size - j) (fun i =>
        if hi : j + i < hybrids.size then (hybrids[j + i]'hi).2.2 else 0) := by
  unfold buildHybridDemandEdges
  split
  · rename_i hj
    dsimp only
    let entry := hybrids[j]'hj
    have hab := hhyb entry (Array.getElem_mem hj)
    let a := entry.1
    let b := entry.2.1
    let cnt := entry.2.2
    let hNode := hybBase + j
    let net1 := (net.addEdge (2 + a) hNode cnt 0 hnet (by omega) (by omega)).2
    have hadd1 := addEdge_struct net (2 + a) hNode cnt 0 hnet (by omega) (by omega) hp hz
    have hnet1 : net1.Valid := FlowNet.addEdge_valid net (2 + a) hNode cnt 0 hnet (by omega) (by omega)
    have hnum1 : net1.numNodes = net.numNodes := FlowNet.addEdge_numNodes ..
    let net2 := (net1.addEdge (2 + b) hNode cnt 0 hnet1 (by omega) (by omega)).2
    have hadd2 := addEdge_struct net1 (2 + b) hNode cnt 0 hnet1 (by omega) (by omega)
      hadd1.2.2.2.1 hadd1.2.2.2.2.1
    have hnet2 : net2.Valid := FlowNet.addEdge_valid net1 (2 + b) hNode cnt 0 hnet1 (by omega) (by omega)
    have hnum2 : net2.numNodes = net.numNodes := by rw [FlowNet.addEdge_numNodes, hnum1]
    let net3 := (net2.addEdge hNode 1 cnt 0 hnet2 (by omega) (by omega)).2
    have hadd3 := addEdge_struct net2 hNode 1 cnt 0 hnet2 (by omega) (by omega)
      hadd2.2.2.2.1 hadd2.2.2.2.2.1
    have hnet3 : net3.Valid := FlowNet.addEdge_valid net2 hNode 1 cnt 0 hnet2 (by omega) (by omega)
    have hnum3 : net3.numNodes = net.numNodes := by rw [FlowNet.addEdge_numNodes, hnum2]
    have ih := buildHybridDemandEdges_struct hybBase hybrids hhyb (j + 1) net3 hnet3
      (by omega) (by omega) hhyb8 hadd3.2.2.2.1 hadd3.2.2.2.2.1
    let res1 := buildHybridDemandEdges hybBase hybrids hhyb (j + 1) net3 hnet3 (by omega) (by omega)
    have hpref03 := edgesPrefix_trans hadd1.2.2.1 (edgesPrefix_trans hadd2.2.2.1 hadd3.2.2.1)
    have hprefAll := edgesPrefix_trans hpref03 ih.1
    have hev0 := hp.evenSize
    have hsz1 : net1.edges.size = net.edges.size + 2 := hadd1.2.1
    have hsz2 : net2.edges.size = net1.edges.size + 2 := hadd2.2.1
    have hsz3 : net3.edges.size = net2.edges.size + 2 := hadd3.2.1
    have hp1 : net1.edges.size / 2 = net.edges.size / 2 + 1 := by omega
    have hp2 : net2.edges.size / 2 = net.edges.size / 2 + 2 := by omega
    have hp3 : net3.edges.size / 2 = net.edges.size / 2 + 3 := by omega
    have hle3 : net3.edges.size ≤ res1.edges.size := ih.1.sizeLe
    have he0 := edgesPrefix_pair (edgesPrefix_trans hadd2.2.2.1 (edgesPrefix_trans hadd3.2.2.1 ih.1))
      (net.edges.size / 2) (by omega)
    have he1 := edgesPrefix_pair (edgesPrefix_trans hadd3.2.2.1 ih.1)
      (net1.edges.size / 2) (by omega)
    have he2 := edgesPrefix_pair ih.1 (net2.edges.size / 2) (by omega)
    have h0src : pairSrc res1.edges (net.edges.size / 2) = 2 + a := he0.1.trans hadd1.2.2.2.2.2.1
    have h0to : pairTo res1.edges (net.edges.size / 2) = hNode := he0.2.1.trans hadd1.2.2.2.2.2.2.1
    have h1src : pairSrc res1.edges (net.edges.size / 2 + 1) = 2 + b := by
      rw [← hp1]; exact he1.1.trans hadd2.2.2.2.2.2.1
    have h1to : pairTo res1.edges (net.edges.size / 2 + 1) = hNode := by
      rw [← hp1]; exact he1.2.1.trans hadd2.2.2.2.2.2.2.1
    have h2src : pairSrc res1.edges (net.edges.size / 2 + 2) = hNode := by
      rw [← hp2]; exact he2.1.trans hadd3.2.2.2.2.2.1
    have h2to : pairTo res1.edges (net.edges.size / 2 + 2) = 1 := by
      rw [← hp2]; exact he2.2.1.trans hadd3.2.2.2.2.2.2.1
    have h2cap : pairCap res1.edges (net.edges.size / 2 + 2) = cnt := by
      rw [← hp2]; exact he2.2.2.trans hadd3.2.2.2.2.2.2.2
    change EdgesPrefix net.edges res1.edges ∧
      PairedGraph res1.edges ∧
      InitZeroFlow res1.edges ∧
      (∀ m, net.edges.size / 2 ≤ m → m < res1.edges.size / 2 →
        ∃ (r : Nat) (hr : r < hybrids.size), j ≤ r ∧
          ((pairSrc res1.edges m = 2 + (hybrids[r]'hr).1 ∧ pairTo res1.edges m = hybBase + r) ∨
           (pairSrc res1.edges m = 2 + (hybrids[r]'hr).2.1 ∧ pairTo res1.edges m = hybBase + r) ∨
           (pairSrc res1.edges m = hybBase + r ∧ pairTo res1.edges m = 1))) ∧
      (∀ r (hr : r < hybrids.size),
        sumCapWhere res1.edges (net.edges.size / 2) (res1.edges.size / 2)
          (fun u v => u == hybBase + r && v == 1) =
        if j ≤ r then (hybrids[r]'hr).2.2 else 0) ∧
      sumCapWhere res1.edges (net.edges.size / 2) (res1.edges.size / 2) (fun _ v => v == 1) =
        sumRangeNat (hybrids.size - j) (fun i =>
          if hi : j + i < hybrids.size then (hybrids[j + i]'hi).2.2 else 0)
    refine ⟨hprefAll, ih.2.1, ih.2.2.1, ?_, ?_, ?_⟩
    · intro m hmLo hmHi
      by_cases hm0 : m = net.edges.size / 2
      · subst hm0; exact ⟨j, hj, Nat.le_refl _, Or.inl ⟨h0src, h0to⟩⟩
      · by_cases hm1 : m = net.edges.size / 2 + 1
        · subst hm1; exact ⟨j, hj, Nat.le_refl _, Or.inr (Or.inl ⟨h1src, h1to⟩)⟩
        · by_cases hm2 : m = net.edges.size / 2 + 2
          · subst hm2; exact ⟨j, hj, Nat.le_refl _, Or.inr (Or.inr ⟨h2src, h2to⟩)⟩
          · obtain ⟨r, hr, hjr, hcase⟩ := ih.2.2.2.1 m (by omega) hmHi
            exact ⟨r, hr, by omega, hcase⟩
    · intro r hr
      rw [sumCapWhere_split res1.edges (net.edges.size / 2) (net.edges.size / 2 + 1) (res1.edges.size / 2)
        (by omega) (by omega), sumCapWhere_one, h0to]
      rw [sumCapWhere_split res1.edges (net.edges.size / 2 + 1) (net.edges.size / 2 + 2) (res1.edges.size / 2)
        (by omega) (by omega), sumCapWhere_one, h1to]
      rw [sumCapWhere_split res1.edges (net.edges.size / 2 + 2) (net.edges.size / 2 + 3) (res1.edges.size / 2)
        (by omega) (by omega), sumCapWhere_one, h2src, h2to, h2cap, ← hp3, ih.2.2.2.2.1 r hr]
      have hhNe1 : (hNode == 1) = false := by simp [hNode]; omega
      simp only [hhNe1, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      by_cases hjr : j = r
      · subst hjr
        have hnot : ¬(j + 1 ≤ j) := by omega
        simp [hNode, cnt, entry, hnot]
      · have hne : (hNode == hybBase + r) = false := by simp [hNode]; omega
        by_cases hlt : j < r
        · have h1 : j ≤ r := by omega
          have h2 : j + 1 ≤ r := by omega
          simp [hne, h1, h2]
        · have h1 : ¬(j ≤ r) := by omega
          have h2 : ¬(j + 1 ≤ r) := by omega
          simp [hne, h1, h2]
    · rw [sumCapWhere_split res1.edges (net.edges.size / 2) (net.edges.size / 2 + 1) (res1.edges.size / 2)
        (by omega) (by omega), sumCapWhere_one, h0to]
      rw [sumCapWhere_split res1.edges (net.edges.size / 2 + 1) (net.edges.size / 2 + 2) (res1.edges.size / 2)
        (by omega) (by omega), sumCapWhere_one, h1to]
      rw [sumCapWhere_split res1.edges (net.edges.size / 2 + 2) (net.edges.size / 2 + 3) (res1.edges.size / 2)
        (by omega) (by omega), sumCapWhere_one, h2to, h2cap, ← hp3, ih.2.2.2.2.2]
      have hhNe1 : (hNode == 1) = false := by simp [hNode]; omega
      simp only [hhNe1, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, beq_self_eq_true]
      have hsp := sumRangeNat_split 1 (hybrids.size - j) (by omega)
        (fun i => if hi : j + i < hybrids.size then (hybrids[j + i]'hi).2.2 else 0)
      rw [hsp]
      have hsub : hybrids.size - j - 1 = hybrids.size - (j + 1) := by omega
      rw [hsub]
      have hhead : sumRangeNat 1 (fun i =>
          if hi : j + i < hybrids.size then (hybrids[j + i]'hi).2.2 else 0) = cnt := by
        simp [sumRangeNat, hj, cnt, entry]
      have htail : sumRangeNat (hybrids.size - (j + 1)) (fun i =>
          if hi : j + (1 + i) < hybrids.size then (hybrids[j + (1 + i)]'hi).2.2 else 0) =
          sumRangeNat (hybrids.size - (j + 1)) (fun i =>
            if hi : j + 1 + i < hybrids.size then (hybrids[j + 1 + i]'hi).2.2 else 0) := by
        apply sumRangeNat_congr
        intro i _
        have hidx : j + (1 + i) = j + 1 + i := by omega
        simp [hidx]
      rw [hhead, htail]
  · rename_i hge
    have hsub0 : hybrids.size - j = 0 := by omega
    refine ⟨edgesPrefix_refl _, hp, hz, fun _ hmLo hmHi => by omega, fun r hr => ?_, ?_⟩
    · have hnot : ¬(j ≤ r) := by omega
      simp [sumCapWhere, sumRangeNat, hnot]
    · simp [sumCapWhere, hsub0, sumRangeNat]
termination_by hybrids.size - j

/-- Stage 6a (`buildGenericManaEdges`): adds `2 + t → genNode` edges for `t < 6`. -/
private theorem buildGenericManaEdges_struct (genNode genericNeed t : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) (hgen : genNode < net.numNodes)
    (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges) :
    let res := buildGenericManaEdges genNode genericNeed t net hnet h8 hgen
    EdgesPrefix net.edges res.edges ∧
    PairedGraph res.edges ∧
    InitZeroFlow res.edges ∧
    (∀ m, net.edges.size / 2 ≤ m → m < res.edges.size / 2 →
      2 ≤ pairSrc res.edges m ∧ pairSrc res.edges m < 8 ∧ pairTo res.edges m = genNode) := by
  unfold buildGenericManaEdges
  split
  · rename_i ht
    have hadd := addEdge_struct net (2 + t) genNode genericNeed 0 hnet (by omega) hgen hp hz
    let net1 := (net.addEdge (2 + t) genNode genericNeed 0 hnet (by omega) hgen).2
    have ih := buildGenericManaEdges_struct genNode genericNeed (t + 1) net1
      (FlowNet.addEdge_valid net (2 + t) genNode genericNeed 0 hnet (by omega) hgen)
      (by rw [FlowNet.addEdge_numNodes]; exact h8)
      (by rw [FlowNet.addEdge_numNodes]; exact hgen) hadd.2.2.2.1 hadd.2.2.2.2.1
    have hpref := edgesPrefix_trans hadd.2.2.1 ih.1
    have hev0 := hp.evenSize
    have hszEq : net1.edges.size = net.edges.size + 2 := hadd.2.1
    have hsz1 : net1.edges.size / 2 = net.edges.size / 2 + 1 := by omega
    have hnew := edgesPrefix_pair ih.1 (net.edges.size / 2) (by omega)
    dsimp only [net1] at hszEq hsz1 hpref hnew ih ⊢
    refine ⟨hpref, ih.2.1, ih.2.2.1, fun m hmLo hmHi => ?_⟩
    by_cases hm0 : m = net.edges.size / 2
    · subst hm0
      exact ⟨by rw [hnew.1, hadd.2.2.2.2.2.1]; omega,
        by rw [hnew.1, hadd.2.2.2.2.2.1]; omega,
        hnew.2.1.trans hadd.2.2.2.2.2.2.1⟩
    · exact ih.2.2.2 m (by omega) hmHi
  · exact ⟨edgesPrefix_refl _, hp, hz, fun _ hmLo hmHi => by omega⟩
termination_by 6 - t

/-- Stage 6b (`buildGenericDemandEdges`): adds `2 + t → genNode` and `genNode → 1` when `genericNeed > 0`. -/
private theorem buildGenericDemandEdges_struct (genNode genericNeed : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes)
    (hgen : genericNeed > 0 → genNode < net.numNodes) (hgen8 : 8 ≤ genNode)
    (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges) :
    let res := buildGenericDemandEdges genNode genericNeed net hnet h8 hgen
    EdgesPrefix net.edges res.edges ∧
    PairedGraph res.edges ∧
    InitZeroFlow res.edges ∧
    (∀ m, net.edges.size / 2 ≤ m → m < res.edges.size / 2 →
      genericNeed > 0 ∧
      ((2 ≤ pairSrc res.edges m ∧ pairSrc res.edges m < 8 ∧ pairTo res.edges m = genNode) ∨
       (pairSrc res.edges m = genNode ∧ pairTo res.edges m = 1))) ∧
    sumCapWhere res.edges (net.edges.size / 2) (res.edges.size / 2)
      (fun u v => u == genNode && v == 1) = genericNeed ∧
    sumCapWhere res.edges (net.edges.size / 2) (res.edges.size / 2) (fun _ v => v == 1) = genericNeed := by
  unfold buildGenericDemandEdges
  split
  · rename_i hpos
    dsimp only
    let net1 := buildGenericManaEdges genNode genericNeed 0 net hnet h8 (hgen hpos)
    have h1 := buildGenericManaEdges_struct genNode genericNeed 0 net hnet h8 (hgen hpos) hp hz
    have hP1 := buildGenericManaEdges_props genNode genericNeed 0 net hnet h8 (hgen hpos)
    have hadd := addEdge_struct net1 genNode 1 genericNeed 0 hP1.2.1
      (by rw [hP1.1]; exact hgen hpos) (by rw [hP1.1]; omega) h1.2.1 h1.2.2.1
    let res1 := (net1.addEdge genNode 1 genericNeed 0 hP1.2.1
      (by rw [hP1.1]; exact hgen hpos) (by rw [hP1.1]; omega)).2
    have hpref := edgesPrefix_trans h1.1 hadd.2.2.1
    have hev1 := h1.2.1.evenSize
    have hszEq : res1.edges.size = net1.edges.size + 2 := hadd.2.1
    have hsz1 : res1.edges.size / 2 = net1.edges.size / 2 + 1 := by omega
    have hle1 : net.edges.size ≤ net1.edges.size := h1.1.sizeLe
    have hzero1 : ∀ (P : Nat → Nat → Bool), (∀ u, P u genNode = false) →
        sumCapWhere res1.edges (net.edges.size / 2) (net1.edges.size / 2) P = 0 := by
      intro P hPg
      apply sumCapWhere_zero
      intro m hlo hhi
      have hpe := edgesPrefix_pair hadd.2.2.1 m (by omega)
      have hsub := h1.2.2.2 m hlo hhi
      rw [hpe.2.1, hsub.2.2]
      exact hPg _
    change EdgesPrefix net.edges res1.edges ∧
      PairedGraph res1.edges ∧
      InitZeroFlow res1.edges ∧
      (∀ m, net.edges.size / 2 ≤ m → m < res1.edges.size / 2 →
        genericNeed > 0 ∧
        ((2 ≤ pairSrc res1.edges m ∧ pairSrc res1.edges m < 8 ∧ pairTo res1.edges m = genNode) ∨
         (pairSrc res1.edges m = genNode ∧ pairTo res1.edges m = 1))) ∧
      sumCapWhere res1.edges (net.edges.size / 2) (res1.edges.size / 2)
        (fun u v => u == genNode && v == 1) = genericNeed ∧
      sumCapWhere res1.edges (net.edges.size / 2) (res1.edges.size / 2) (fun _ v => v == 1) = genericNeed
    refine ⟨hpref, hadd.2.2.2.1, hadd.2.2.2.2.1, ?_, ?_, ?_⟩
    · intro m hmLo hmHi
      refine ⟨hpos, ?_⟩
      by_cases hmLast : m = net1.edges.size / 2
      · subst hmLast
        exact Or.inr ⟨hadd.2.2.2.2.2.1, hadd.2.2.2.2.2.2.1⟩
      · have hmLt : m < net1.edges.size / 2 := by omega
        have hpe := edgesPrefix_pair hadd.2.2.1 m (by omega)
        have hsub := h1.2.2.2 m hmLo hmLt
        exact Or.inl ⟨by rw [hpe.1]; exact hsub.1, by rw [hpe.1]; exact hsub.2.1,
          hpe.2.1.trans hsub.2.2⟩
    · rw [sumCapWhere_split res1.edges (net.edges.size / 2) (net1.edges.size / 2) (res1.edges.size / 2)
        (by omega) (by omega), hsz1, sumCapWhere_one,
        hzero1 (fun u v => u == genNode && v == 1) (fun u => by simp; omega),
        hadd.2.2.2.2.2.1, hadd.2.2.2.2.2.2.1, hadd.2.2.2.2.2.2.2]
      simp
    · rw [sumCapWhere_split res1.edges (net.edges.size / 2) (net1.edges.size / 2) (res1.edges.size / 2)
        (by omega) (by omega), hsz1, sumCapWhere_one,
        hzero1 (fun _ v => v == 1) (fun _ => by simp; omega),
        hadd.2.2.2.2.2.2.1, hadd.2.2.2.2.2.2.2]
      simp
  · rename_i hzero
    have hg0 : genericNeed = 0 := by omega
    refine ⟨edgesPrefix_refl _, hp, hz, fun _ hmLo hmHi => by omega, ?_, ?_⟩
    · simp [sumCapWhere, sumRangeNat, hg0]
    · simp [sumCapWhere, sumRangeNat, hg0]

/-! ### 5. Composed Network Summary (`buildSingleUnitFlowNet_struct`) -/

private structure FlowNetSummary
    (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (buckets : Array SingleBucket)
    (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid)
    (hybrids : Array (Nat × Nat × Nat))
    (genericNeed totalNeed : Nat) (anyColor : Bool) (wildMask : Nat)
    (net : FlowNet) (bte : Array (Array (Option Nat))) : Prop where
  paired : PairedGraph net.edges
  zeroInit : InitZeroFlow net.edges
  bteSize : bte.size = buckets.size
  noSrcSinkBad : ∀ m, m < net.edges.size / 2 →
    pairTo net.edges m ≠ 0 ∧ pairSrc net.edges m ≠ 1
  sinkCapTotal :
    sumCapWhere net.edges 0 (net.edges.size / 2) (fun _ v => v == 1) = totalNeed
  poolCap : ∀ t (ht : t < 6),
    edgeCapSum net.edges 0 (2 + t) = basePoolVec[t]'(by rw [hpool]; exact ht)
  bucketInCap : ∀ k (hk : k < buckets.size),
    sumCapWhere net.edges 0 (net.edges.size / 2) (fun _ v => v == 8 + k) = (buckets[k]'hk).cap
  bucketOutEdges : ∀ k, k < buckets.size → ∀ m, m < net.edges.size / 2 →
    pairSrc net.edges m = 8 + k → 2 ≤ pairTo net.edges m ∧ pairTo net.edges m < 8
  bteSpec : ∀ k (hk : k < buckets.size),
    ∃ row, bte[k]? = some row ∧ row.size = 6 ∧
      ∀ t, t < 6 →
        if (buckets[k]'hk).cap > 0 ∧ (((buckets[k]'hk).mask >>> t) &&& 1) == 1 then
          ∃ eIdx, row[t]? = some (some eIdx) ∧ eIdx % 2 = 0 ∧
            eIdx / 2 < net.edges.size / 2 ∧
            pairSrc net.edges (eIdx / 2) = 8 + k ∧
            pairTo net.edges (eIdx / 2) = 2 + t ∧
            pairCap net.edges (eIdx / 2) = (buckets[k]'hk).cap ∧
            (∀ m, m < net.edges.size / 2 →
              pairSrc net.edges m = 8 + k → pairTo net.edges m = 2 + t → m = eIdx / 2)
        else
          row[t]? = some none ∧
          (∀ m, m < net.edges.size / 2 →
            pairSrc net.edges m = 8 + k → pairTo net.edges m ≠ 2 + t)
  wildSpec : ∀ m, m < net.edges.size / 2 →
    2 ≤ pairSrc net.edges m → pairSrc net.edges m < 8 →
    2 ≤ pairTo net.edges m → pairTo net.edges m < 8 →
    pairTo net.edges m < 7 ∧
    (anyColor = true ∨ (pairSrc net.edges m - 2 < 5 ∧
      ((wildMask >>> (pairSrc net.edges m - 2)) &&& 1) = 1))
  fixedCap : ∀ t (ht : t < 6),
    edgeCapSum net.edges (2 + t) 1 = fixedNeed[t]'(by rw [hfixed]; exact ht)
  hybOutCap : ∀ j (hj : j < hybrids.size),
    edgeCapSum net.edges (8 + buckets.size + j) 1 = (hybrids[j]'hj).2.2
  hybInEdges : ∀ j (hj : j < hybrids.size), ∀ m, m < net.edges.size / 2 →
    pairTo net.edges m = 8 + buckets.size + j →
    pairSrc net.edges m = 2 + (hybrids[j]'hj).1 ∨ pairSrc net.edges m = 2 + (hybrids[j]'hj).2.1
  hybOutEdges : ∀ j, j < hybrids.size → ∀ m, m < net.edges.size / 2 →
    pairSrc net.edges m = 8 + buckets.size + j → pairTo net.edges m = 1
  genOutCap :
    edgeCapSum net.edges (8 + buckets.size + hybrids.size) 1 = genericNeed
  genInEdges : ∀ m, m < net.edges.size / 2 →
    pairTo net.edges m = 8 + buckets.size + hybrids.size →
    genericNeed > 0 ∧ 2 ≤ pairSrc net.edges m ∧ pairSrc net.edges m < 8
  genOutEdges : ∀ m, m < net.edges.size / 2 →
    pairSrc net.edges m = 8 + buckets.size + hybrids.size →
    genericNeed > 0 ∧ pairTo net.edges m = 1
  manaInSources : ∀ m, m < net.edges.size / 2 →
    2 ≤ pairTo net.edges m → pairTo net.edges m < 8 →
    pairSrc net.edges m = 0 ∨
    (2 ≤ pairSrc net.edges m ∧ pairSrc net.edges m < 8) ∨
    (8 ≤ pairSrc net.edges m ∧ pairSrc net.edges m < 8 + buckets.size)
  manaOutTargets : ∀ m, m < net.edges.size / 2 →
    2 ≤ pairSrc net.edges m → pairSrc net.edges m < 8 →
    pairTo net.edges m = 1 ∨
    (2 ≤ pairTo net.edges m ∧ pairTo net.edges m < 8) ∨
    (8 + buckets.size ≤ pairTo net.edges m ∧ pairTo net.edges m < 8 + buckets.size + hybrids.size) ∨
    (genericNeed > 0 ∧ pairTo net.edges m = 8 + buckets.size + hybrids.size)

private theorem sumCapWhere_zero_start (edges : Array FlowEdge) (u v : Nat) :
    sumCapWhere edges 0 (edges.size / 2) (fun a b => a == u && b == v) = edgeCapSum edges u v := by
  unfold sumCapWhere edgeCapSum
  simp [Nat.sub_zero, Nat.zero_add]

private theorem sumRangeNat_six_fixedNeed (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid) :
    sumRangeNat 6 (fun i => if hi : 0 + i < 6 then fixedNeed[0 + i]'(by rw [hfixed]; exact hi) else 0) =
      manaVecTotal fixedNeed hfixed := by
  simp only [Nat.zero_add, sumRangeNat]
  have h0 : 0 < 6 := by decide
  have h1 : 1 < 6 := by decide
  have h2 : 2 < 6 := by decide
  have h3 : 3 < 6 := by decide
  have h4 : 4 < 6 := by decide
  have h5 : 5 < 6 := by decide
  simp only [h0, h1, h2, h3, h4, h5, ↓reduceDIte]
  unfold manaVecTotal
  omega

private theorem hybTotal_eq_sumRangeNat (hybrids : Array (Nat × Nat × Nat)) :
    hybrids.foldl (fun acc (_, _, c) => acc + c) 0 =
      sumRangeNat hybrids.size (fun i =>
        if hi : 0 + i < hybrids.size then (hybrids[0 + i]'hi).2.2 else 0) := by
  have h := foldl_array_add_eq_sumRangeNat hybrids (fun x => x.2.2) 0
  have hfun : (fun acc (x : Nat × Nat × Nat) => acc + x.2.2) =
      (fun acc (_, _, c) => acc + c) := by
    funext acc x; cases x; rfl
  rw [← hfun, h, Nat.zero_add]
  apply sumRangeNat_congr
  intro i _
  simp [Nat.zero_add]

private theorem buildSingleUnitFlowNet_struct
    (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (buckets : Array SingleBucket)
    (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid)
    (hybrids : Array (Nat × Nat × Nat)) (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    (genericNeed : Nat) (anyColor : Bool) (wildMask : Nat) :
    let totalNeed := manaVecTotal fixedNeed hfixed +
      hybrids.foldl (fun acc (_, _, c) => acc + c) 0 + genericNeed
    let res := buildSingleUnitFlowNet basePoolVec hpool buckets fixedNeed hfixed hybrids hhyb
      genericNeed totalNeed anyColor wildMask
    FlowNetSummary basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed totalNeed anyColor wildMask res.1 res.2 := by
  dsimp only
  let totalNeed := manaVecTotal fixedNeed hfixed +
    hybrids.foldl (fun acc (_, _, c) => acc + c) 0 + genericNeed
  let hybBase : Nat := 8 + buckets.size
  let genNode : Nat := hybBase + hybrids.size
  let numNodes : Nat := if genericNeed > 0 then genNode + 1 else genNode
  let net0 := FlowNet.empty numNodes
  have hp0 : PairedGraph net0.edges := ⟨by simp [net0, FlowNet.empty], fun _ hm => by simp [net0, FlowNet.empty] at hm⟩
  have hz0 : InitZeroFlow net0.edges := fun _ hm => by simp [net0, FlowNet.empty] at hm
  have h8_0 : 8 ≤ net0.numNodes := by dsimp [net0, FlowNet.empty, numNodes, genNode, hybBase]; split <;> omega
  let net1 := buildPoolEdges basePoolVec hpool 0 net0 (FlowNet.empty_valid numNodes) h8_0
  have h1 := buildPoolEdges_struct basePoolVec hpool 0 net0 (FlowNet.empty_valid numNodes) h8_0 hp0 hz0
  have hnum1 : net1.numNodes = numNodes := buildPoolEdges_numNodes ..
  have hnet1 : net1.Valid := buildPoolEdges_valid ..
  let bte0 : Array (Array (Option Nat)) := Array.replicate buckets.size (Array.replicate 6 none)
  have hb8 : 8 + buckets.size ≤ numNodes := by dsimp [numNodes, genNode, hybBase]; split <;> omega
  let res2 := buildBucketEdges numNodes buckets 0 net1 hnet1 hnum1 hb8 bte0 (by simp [bte0])
  have h2 := buildBucketEdges_struct numNodes buckets 0 net1 hnet1 hnum1 hb8 bte0 (by simp [bte0])
    (fun j _ hj => by simp [bte0, Array.getElem?_eq_getElem (show j < bte0.size by simp [bte0, hj])])
    h1.2.1 h1.2.2.1
  have hP2 := buildBucketEdges_props numNodes buckets 0 net1 hnet1 hnum1 hb8 bte0 (by simp [bte0])
    (fun j hj => by
      have hrep : bte0[j]'hj = Array.replicate 6 none := Array.getElem_replicate hj
      rw [hrep]
      refine ⟨by simp, fun t ht _ heq => by
        have hnone : (Array.replicate 6 (none : Option Nat))[t]'ht = none := Array.getElem_replicate ht
        rw [hnone] at heq; cases heq⟩)
  let net2 := res2.1
  let bte := res2.2
  have h8_2 : 8 ≤ net2.numNodes := by rw [hP2.1]; dsimp [numNodes, genNode, hybBase]; split <;> omega
  let net3 := buildWildEdges totalNeed anyColor wildMask 0 net2 hP2.2.1 h8_2
  have h3 := buildWildEdges_struct totalNeed anyColor wildMask 0 net2 hP2.2.1 h8_2 h2.2.1 h2.2.2.1
  have hP3 := buildWildEdges_props totalNeed anyColor wildMask 0 net2 hP2.2.1 h8_2
  have h8_3 : 8 ≤ net3.numNodes := by rw [hP3.1]; exact h8_2
  let net4 := buildFixedDemandEdges fixedNeed hfixed 0 net3 hP3.2.1 h8_3
  have h4 := buildFixedDemandEdges_struct fixedNeed hfixed 0 net3 hP3.2.1 h8_3 h3.2.1 h3.2.2.1
  have hP4 := buildFixedDemandEdges_props fixedNeed hfixed 0 net3 hP3.2.1 h8_3
  have h8_4 : 8 ≤ net4.numNodes := by rw [hP4.1]; exact h8_3
  have hbd_4 : hybBase + hybrids.size ≤ net4.numNodes := by
    rw [hP4.1, hP3.1, hP2.1]; dsimp [numNodes, genNode, hybBase]; split <;> omega
  let net5 := buildHybridDemandEdges hybBase hybrids hhyb 0 net4 hP4.2.1 h8_4 hbd_4
  have h5 := buildHybridDemandEdges_struct hybBase hybrids hhyb 0 net4 hP4.2.1 h8_4 hbd_4
    (by dsimp [hybBase]; omega) h4.2.1 h4.2.2.1
  have hP5 := buildHybridDemandEdges_props hybBase hybrids hhyb 0 net4 hP4.2.1 h8_4 hbd_4
  have h8_5 : 8 ≤ net5.numNodes := by rw [hP5.1]; exact h8_4
  have hgen_5 : genericNeed > 0 → genNode < net5.numNodes := fun hpos => by
    rw [hP5.1, hP4.1, hP3.1, hP2.1]; dsimp [numNodes]; simp [hpos]
  let net6 := buildGenericDemandEdges genNode genericNeed net5 hP5.2.1 h8_5 hgen_5
  have h6 := buildGenericDemandEdges_struct genNode genericNeed net5 hP5.2.1 h8_5 hgen_5
    (by dsimp [genNode, hybBase]; omega) h5.2.1 h5.2.2.1
  -- Edge counts at each stage boundary
  have hn0 : net0.edges.size = 0 := rfl
  have hp16 := edgesPrefix_trans h2.1 (edgesPrefix_trans h3.1 (edgesPrefix_trans h4.1 (edgesPrefix_trans h5.1 h6.1)))
  have hp26 := edgesPrefix_trans h3.1 (edgesPrefix_trans h4.1 (edgesPrefix_trans h5.1 h6.1))
  have hp36 := edgesPrefix_trans h4.1 (edgesPrefix_trans h5.1 h6.1)
  have hp46 := edgesPrefix_trans h5.1 h6.1
  have hp56 := h6.1
  have hev1 := h1.2.1.evenSize
  have hev2 := h2.2.1.evenSize
  have hev3 := h3.2.1.evenSize
  have hev4 := h4.2.1.evenSize
  have hev5 := h5.2.1.evenSize
  have hev6 := h6.2.1.evenSize
  let p1 := net1.edges.size / 2
  let p2 := net2.edges.size / 2
  let p3 := net3.edges.size / 2
  let p4 := net4.edges.size / 2
  let p5 := net5.edges.size / 2
  let p6 := net6.edges.size / 2
  have hle12 : p1 ≤ p2 := by have : net1.edges.size ≤ net2.edges.size := h2.1.sizeLe; omega
  have hle23 : p2 ≤ p3 := by have : net2.edges.size ≤ net3.edges.size := h3.1.sizeLe; omega
  have hle34 : p3 ≤ p4 := by have : net3.edges.size ≤ net4.edges.size := h4.1.sizeLe; omega
  have hle45 : p4 ≤ p5 := by have : net4.edges.size ≤ net5.edges.size := h5.1.sizeLe; omega
  have hle56 : p5 ≤ p6 := by have : net5.edges.size ≤ net6.edges.size := h6.1.sizeLe; omega
  -- Stage classification helper for any pair `m < p6` in `net6.edges`
  have hcls1 : ∀ m, m < p1 → pairSrc net6.edges m = 0 ∧ 2 ≤ pairTo net6.edges m ∧ pairTo net6.edges m < 8 := by
    intro m hm
    have hpe := edgesPrefix_pair hp16 m (by omega)
    have hs := h1.2.2.2.1 m (by simp [hn0]) hm
    dsimp only [net1] at hpe
    rw [hpe.1, hpe.2.1]; exact ⟨hs.1, by omega, hs.2.2⟩
  have hcls2 : ∀ m, p1 ≤ m → m < p2 →
      ∃ (j : Nat) (hj : j < buckets.size),
        (pairSrc net6.edges m = 0 ∧ pairTo net6.edges m = 8 + j) ∨
        (pairSrc net6.edges m = 8 + j ∧ 2 ≤ pairTo net6.edges m ∧ pairTo net6.edges m < 8) := by
    intro m hlo hhi
    have hpe := edgesPrefix_pair hp26 m (by omega)
    obtain ⟨j, hj, _, hc⟩ := h2.2.2.2.2.1 m hlo hhi
    rw [hpe.1, hpe.2.1]
    rcases hc with ⟨hs, ht⟩ | ⟨hs, ht1, ht2, _, _⟩
    · exact ⟨j, hj, Or.inl ⟨hs, ht⟩⟩
    · exact ⟨j, hj, Or.inr ⟨hs, ht1, ht2⟩⟩
  have hcls3 : ∀ m, p2 ≤ m → m < p3 →
      2 ≤ pairSrc net6.edges m ∧ pairSrc net6.edges m < 8 ∧
      2 ≤ pairTo net6.edges m ∧ pairTo net6.edges m < 7 ∧
      (anyColor = true ∨ (pairSrc net6.edges m - 2 < 5 ∧
        ((wildMask >>> (pairSrc net6.edges m - 2)) &&& 1) = 1)) := by
    intro m hlo hhi
    have hpe := edgesPrefix_pair hp36 m (by omega)
    have hs := h3.2.2.2 m hlo hhi
    rw [hpe.1, hpe.2.1]; exact hs
  have hcls4 : ∀ m, p3 ≤ m → m < p4 →
      2 ≤ pairSrc net6.edges m ∧ pairSrc net6.edges m < 8 ∧ pairTo net6.edges m = 1 := by
    intro m hlo hhi
    have hpe := edgesPrefix_pair hp46 m (by omega)
    have hs := h4.2.2.2.1 m hlo hhi
    dsimp only [net4] at hpe
    rw [hpe.1, hpe.2.1]; exact ⟨by omega, hs.2.1, hs.2.2⟩
  have hcls5 : ∀ m, p4 ≤ m → m < p5 →
      ∃ (r : Nat) (hr : r < hybrids.size),
        (pairSrc net6.edges m = 2 + (hybrids[r]'hr).1 ∧ pairTo net6.edges m = hybBase + r) ∨
        (pairSrc net6.edges m = 2 + (hybrids[r]'hr).2.1 ∧ pairTo net6.edges m = hybBase + r) ∨
        (pairSrc net6.edges m = hybBase + r ∧ pairTo net6.edges m = 1) := by
    intro m hlo hhi
    have hpe := edgesPrefix_pair hp56 m (by omega)
    obtain ⟨r, hr, _, hc⟩ := h5.2.2.2.1 m hlo hhi
    rw [hpe.1, hpe.2.1]; exact ⟨r, hr, hc⟩
  have hcls6 : ∀ m, p5 ≤ m → m < p6 →
      genericNeed > 0 ∧
      ((2 ≤ pairSrc net6.edges m ∧ pairSrc net6.edges m < 8 ∧ pairTo net6.edges m = genNode) ∨
       (pairSrc net6.edges m = genNode ∧ pairTo net6.edges m = 1)) := fun m hlo hhi =>
    h6.2.2.2.1 m hlo hhi
  -- Helper to split `sumCapWhere net6.edges 0 p6 P` into the 6 stages
  have hsplit6 : ∀ P : Nat → Nat → Bool,
      sumCapWhere net6.edges 0 p6 P =
        sumCapWhere net6.edges 0 p1 P + sumCapWhere net6.edges p1 p2 P +
        sumCapWhere net6.edges p2 p3 P + sumCapWhere net6.edges p3 p4 P +
        sumCapWhere net6.edges p4 p5 P + sumCapWhere net6.edges p5 p6 P := fun P => by
    rw [sumCapWhere_split net6.edges 0 p5 p6 (by omega) hle56,
        sumCapWhere_split net6.edges 0 p4 p5 (by omega) hle45,
        sumCapWhere_split net6.edges 0 p3 p4 (by omega) hle34,
        sumCapWhere_split net6.edges 0 p2 p3 (by omega) hle23,
        sumCapWhere_split net6.edges 0 p1 p2 (Nat.zero_le _) hle12]
  change FlowNetSummary basePoolVec hpool buckets fixedNeed hfixed hybrids
    genericNeed totalNeed anyColor wildMask net6 bte
  refine ⟨h6.2.1, h6.2.2.1, h2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- noSrcSinkBad
    intro m hm
    by_cases h_1 : m < p1
    · have := hcls1 m h_1; omega
    · by_cases h_2 : m < p2
      · obtain ⟨j, _, hc⟩ := hcls2 m (by omega) h_2
        rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
      · by_cases h_3 : m < p3
        · have := hcls3 m (by omega) h_3; omega
        · by_cases h_4 : m < p4
          · have := hcls4 m (by omega) h_4; omega
          · by_cases h_5 : m < p5
            · obtain ⟨r, hr, hc⟩ := hcls5 m (by omega) h_5
              have hab := hhyb (hybrids[r]'hr) (Array.getElem_mem hr)
              rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp [hybBase] at * <;> omega
            · obtain ⟨_, hc⟩ := hcls6 m (by omega) hm
              rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> dsimp [genNode, hybBase] at * <;> omega
  · -- sinkCapTotal
    rw [hsplit6 (fun _ v => v == 1)]
    have hs1 : sumCapWhere net6.edges 0 p1 (fun _ v => v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m _ hhi => by have := hcls1 m hhi; simp; omega)
    have hs2 : sumCapWhere net6.edges p1 p2 (fun _ v => v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
        obtain ⟨j, _, hc⟩ := hcls2 m hlo hhi
        rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> (simp; omega))
    have hs3 : sumCapWhere net6.edges p2 p3 (fun _ v => v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := hcls3 m hlo hhi; simp; omega)
    have hs4 : sumCapWhere net6.edges p3 p4 (fun _ v => v == 1) = manaVecTotal fixedNeed hfixed := by
      rw [sumCapWhere_prefix hp46 p3 p4 (by omega), h4.2.2.2.2.2, sumRangeNat_six_fixedNeed]
    have hs5 : sumCapWhere net6.edges p4 p5 (fun _ v => v == 1) =
        hybrids.foldl (fun acc (_, _, c) => acc + c) 0 := by
      rw [sumCapWhere_prefix hp56 p4 p5 (by omega), h5.2.2.2.2.2, Nat.sub_zero, hybTotal_eq_sumRangeNat]
    have hs6 : sumCapWhere net6.edges p5 p6 (fun _ v => v == 1) = genericNeed := h6.2.2.2.2.2
    rw [hs1, hs2, hs3, hs4, hs5, hs6]
    dsimp [totalNeed]; omega
  · -- poolCap
    intro t ht
    rw [← sumCapWhere_zero_start, hsplit6]
    have hs1 : sumCapWhere net6.edges 0 p1 (fun u v => u == 0 && v == 2 + t) =
        basePoolVec[t]'(by rw [hpool]; exact ht) := by
      rw [sumCapWhere_prefix hp16 0 p1 (by omega)]
      have h1t := h1.2.2.2.2 t ht
      simp only [hn0, Nat.zero_div, Nat.sub_zero, Nat.zero_add, Nat.zero_le, ↓reduceIte] at h1t
      simpa [sumCapWhere, Nat.sub_zero, Nat.zero_add] using h1t
    have hs2 : sumCapWhere net6.edges p1 p2 (fun u v => u == 0 && v == 2 + t) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
        obtain ⟨j, _, hc⟩ := hcls2 m hlo hhi
        rcases hc with ⟨hs, ht'⟩ | ⟨hs, _, _⟩
        · simp [hs, ht']; omega
        · simp [hs])
    have hs3 : sumCapWhere net6.edges p2 p3 (fun u v => u == 0 && v == 2 + t) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := hcls3 m hlo hhi; simp; omega)
    have hs4 : sumCapWhere net6.edges p3 p4 (fun u v => u == 0 && v == 2 + t) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := hcls4 m hlo hhi; simp; omega)
    have hs5 : sumCapWhere net6.edges p4 p5 (fun u v => u == 0 && v == 2 + t) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
        obtain ⟨r, hr, hc⟩ := hcls5 m hlo hhi
        rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (dsimp [hybBase] at *; simp; omega))
    have hs6 : sumCapWhere net6.edges p5 p6 (fun u v => u == 0 && v == 2 + t) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
        obtain ⟨_, hc⟩ := hcls6 m hlo hhi
        rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> (dsimp [genNode, hybBase] at *; simp; omega))
    rw [hs1, hs2, hs3, hs4, hs5, hs6]; omega
  · -- bucketInCap
    intro k hk
    rw [hsplit6]
    have hs1 : sumCapWhere net6.edges 0 p1 (fun _ v => v == 8 + k) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m _ hhi => by have := hcls1 m hhi; simp; omega)
    have hs2 : sumCapWhere net6.edges p1 p2 (fun _ v => v == 8 + k) = (buckets[k]'hk).cap := by
      rw [sumCapWhere_prefix hp26 p1 p2 (by omega)]
      simpa using h2.2.2.2.2.2.1 k hk
    have hs3 : sumCapWhere net6.edges p2 p3 (fun _ v => v == 8 + k) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := hcls3 m hlo hhi; simp; omega)
    have hs4 : sumCapWhere net6.edges p3 p4 (fun _ v => v == 8 + k) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := hcls4 m hlo hhi; simp; omega)
    have hs5 : sumCapWhere net6.edges p4 p5 (fun _ v => v == 8 + k) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
        obtain ⟨r, hr, hc⟩ := hcls5 m hlo hhi
        rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (dsimp [hybBase] at *; simp; omega))
    have hs6 : sumCapWhere net6.edges p5 p6 (fun _ v => v == 8 + k) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
        obtain ⟨_, hc⟩ := hcls6 m hlo hhi
        rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> (dsimp [genNode, hybBase] at *; simp; omega))
    rw [hs1, hs2, hs3, hs4, hs5, hs6]; omega
  · -- bucketOutEdges
    intro k hk m hm hsrc
    by_cases h_1 : m < p1
    · have := hcls1 m h_1; omega
    · by_cases h_2 : m < p2
      · obtain ⟨j, _, hc⟩ := hcls2 m (by omega) h_2
        rcases hc with ⟨_, _⟩ | ⟨_, ht1, ht2⟩
        · omega
        · exact ⟨ht1, ht2⟩
      · by_cases h_3 : m < p3
        · have := hcls3 m (by omega) h_3; omega
        · by_cases h_4 : m < p4
          · have := hcls4 m (by omega) h_4; omega
          · by_cases h_5 : m < p5
            · obtain ⟨r, hr, hc⟩ := hcls5 m (by omega) h_5
              have hab := hhyb (hybrids[r]'hr) (Array.getElem_mem hr)
              rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (dsimp [hybBase] at *; omega)
            · obtain ⟨_, hc⟩ := hcls6 m (by omega) hm
              rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> (dsimp [genNode, hybBase] at *; omega)
  · -- bteSpec
    intro k hk
    obtain ⟨row, hrowEq, hrowSz, hrowT⟩ := h2.2.2.2.2.2.2.2 k hk (Nat.zero_le k)
    refine ⟨row, hrowEq, hrowSz, fun t ht => ?_⟩
    have hnotOther : ∀ m, m < p6 → pairSrc net6.edges m = 8 + k → p1 ≤ m ∧ m < p2 := by
      intro m hm hsrc
      by_cases h_1 : m < p1
      · have := hcls1 m h_1; omega
      · by_cases h_2 : m < p2
        · exact ⟨by omega, h_2⟩
        · by_cases h_3 : m < p3
          · have := hcls3 m (by omega) h_3; omega
          · by_cases h_4 : m < p4
            · have := hcls4 m (by omega) h_4; omega
            · by_cases h_5 : m < p5
              · obtain ⟨r, hr, hc⟩ := hcls5 m (by omega) h_5
                have hab := hhyb (hybrids[r]'hr) (Array.getElem_mem hr)
                rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (dsimp [hybBase] at *; omega)
              · obtain ⟨_, hc⟩ := hcls6 m (by omega) hm
                rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> (dsimp [genNode, hybBase] at *; omega)
    have htSpec := hrowT t ht
    by_cases hcond : (buckets[k]'hk).cap > 0 ∧ (((buckets[k]'hk).mask >>> t) &&& 1) == 1
    · simp only [hcond] at htSpec ⊢
      obtain ⟨eIdx, hopt, heven, hlo, hhi, hsr, hto, hcp, huniq⟩ := htSpec
      have hlt2 : eIdx / 2 < net2.edges.size / 2 := hhi
      have hpe := edgesPrefix_pair hp26 (eIdx / 2) (by omega)
      refine ⟨eIdx, hopt, heven, by omega, hpe.1.trans hsr, hpe.2.1.trans hto, hpe.2.2.trans hcp, ?_⟩
      intro m hm hsrcM htoM
      obtain ⟨hmLo, hmHi⟩ := hnotOther m hm hsrcM
      have hpeM := edgesPrefix_pair hp26 m (by omega)
      exact huniq m hmLo hmHi (hpeM.1.symm.trans hsrcM) (hpeM.2.1.symm.trans htoM)
    · simp only [hcond] at htSpec ⊢
      refine ⟨htSpec.1, fun m hm hsrcM htoM => ?_⟩
      obtain ⟨hmLo, hmHi⟩ := hnotOther m hm hsrcM
      have hpeM := edgesPrefix_pair hp26 m (by omega)
      exact htSpec.2 m hmLo hmHi (hpeM.1.symm.trans hsrcM) (hpeM.2.1.symm.trans htoM)
  · -- wildSpec
    intro m hm hs1 hs2 ht1 ht2
    by_cases h_1 : m < p1
    · have := hcls1 m h_1; omega
    · by_cases h_2 : m < p2
      · obtain ⟨j, _, hc⟩ := hcls2 m (by omega) h_2
        rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
      · by_cases h_3 : m < p3
        · have hs := hcls3 m (by omega) h_3
          exact ⟨hs.2.2.2.1, hs.2.2.2.2⟩
        · by_cases h_4 : m < p4
          · have := hcls4 m (by omega) h_4; omega
          · by_cases h_5 : m < p5
            · obtain ⟨r, hr, hc⟩ := hcls5 m (by omega) h_5
              rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (dsimp [hybBase] at *; omega)
            · obtain ⟨_, hc⟩ := hcls6 m (by omega) hm
              rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> (dsimp [genNode, hybBase] at *; omega)
  · -- fixedCap
    intro t ht
    rw [← sumCapWhere_zero_start, hsplit6]
    have hs1 : sumCapWhere net6.edges 0 p1 (fun u v => u == 2 + t && v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m _ hhi => by have := hcls1 m hhi; simp; omega)
    have hs2 : sumCapWhere net6.edges p1 p2 (fun u v => u == 2 + t && v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
        obtain ⟨j, _, hc⟩ := hcls2 m hlo hhi
        rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> (simp; omega))
    have hs3 : sumCapWhere net6.edges p2 p3 (fun u v => u == 2 + t && v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := hcls3 m hlo hhi; simp; omega)
    have hs4 : sumCapWhere net6.edges p3 p4 (fun u v => u == 2 + t && v == 1) =
        fixedNeed[t]'(by rw [hfixed]; exact ht) := by
      rw [sumCapWhere_prefix hp46 p3 p4 (by omega)]
      simpa using h4.2.2.2.2.1 t ht
    have hs5 : sumCapWhere net6.edges p4 p5 (fun u v => u == 2 + t && v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
        obtain ⟨r, hr, hc⟩ := hcls5 m hlo hhi
        rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (dsimp [hybBase] at *; simp; omega))
    have hs6 : sumCapWhere net6.edges p5 p6 (fun u v => u == 2 + t && v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
        obtain ⟨_, hc⟩ := hcls6 m hlo hhi
        rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> (dsimp [genNode, hybBase] at *; simp; omega))
    rw [hs1, hs2, hs3, hs4, hs5, hs6]; omega
  · -- hybOutCap
    intro j hj
    rw [← sumCapWhere_zero_start, hsplit6]
    have hs1 : sumCapWhere net6.edges 0 p1 (fun u v => u == hybBase + j && v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m _ hhi => by have := hcls1 m hhi; simp; omega)
    have hs2 : sumCapWhere net6.edges p1 p2 (fun u v => u == hybBase + j && v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
        obtain ⟨k, _, hc⟩ := hcls2 m hlo hhi
        rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> (simp; omega))
    have hs3 : sumCapWhere net6.edges p2 p3 (fun u v => u == hybBase + j && v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := hcls3 m hlo hhi; simp; omega)
    have hs4 : sumCapWhere net6.edges p3 p4 (fun u v => u == hybBase + j && v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
        have := hcls4 m hlo hhi; dsimp [hybBase]; simp; omega)
    have hs5 : sumCapWhere net6.edges p4 p5 (fun u v => u == hybBase + j && v == 1) =
        (hybrids[j]'hj).2.2 := by
      rw [sumCapWhere_prefix hp56 p4 p5 (by omega)]
      simpa using h5.2.2.2.2.1 j hj
    have hs6 : sumCapWhere net6.edges p5 p6 (fun u v => u == hybBase + j && v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
        obtain ⟨_, hc⟩ := hcls6 m hlo hhi
        rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> (dsimp [genNode, hybBase] at *; simp; omega))
    change sumCapWhere net6.edges 0 p1 (fun u v => u == hybBase + j && v == 1) +
      sumCapWhere net6.edges p1 p2 (fun u v => u == hybBase + j && v == 1) +
      sumCapWhere net6.edges p2 p3 (fun u v => u == hybBase + j && v == 1) +
      sumCapWhere net6.edges p3 p4 (fun u v => u == hybBase + j && v == 1) +
      sumCapWhere net6.edges p4 p5 (fun u v => u == hybBase + j && v == 1) +
      sumCapWhere net6.edges p5 p6 (fun u v => u == hybBase + j && v == 1) = (hybrids[j]'hj).2.2
    rw [hs1, hs2, hs3, hs4, hs5, hs6]; omega
  · -- hybInEdges
    intro j hj m hm hto
    by_cases h_1 : m < p1
    · have := hcls1 m h_1; omega
    · by_cases h_2 : m < p2
      · obtain ⟨k, _, hc⟩ := hcls2 m (by omega) h_2
        rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
      · by_cases h_3 : m < p3
        · have := hcls3 m (by omega) h_3; omega
        · by_cases h_4 : m < p4
          · have := hcls4 m (by omega) h_4; omega
          · by_cases h_5 : m < p5
            · obtain ⟨r, hr, hc⟩ := hcls5 m (by omega) h_5
              rcases hc with ⟨hs, ht'⟩ | ⟨hs, ht'⟩ | ⟨hs, ht'⟩
              · have hreq : r = j := by dsimp [hybBase] at ht'; omega
                subst hreq; exact Or.inl hs
              · have hreq : r = j := by dsimp [hybBase] at ht'; omega
                subst hreq; exact Or.inr hs
              · omega
            · obtain ⟨_, hc⟩ := hcls6 m (by omega) hm
              rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> (dsimp [genNode, hybBase] at *; omega)
  · -- hybOutEdges
    intro j hj m hm hsrc
    by_cases h_1 : m < p1
    · have := hcls1 m h_1; omega
    · by_cases h_2 : m < p2
      · obtain ⟨k, _, hc⟩ := hcls2 m (by omega) h_2
        rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
      · by_cases h_3 : m < p3
        · have := hcls3 m (by omega) h_3; omega
        · by_cases h_4 : m < p4
          · have := hcls4 m (by omega) h_4; omega
          · by_cases h_5 : m < p5
            · obtain ⟨r, hr, hc⟩ := hcls5 m (by omega) h_5
              have hab := hhyb (hybrids[r]'hr) (Array.getElem_mem hr)
              rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, ht'⟩
              · omega
              · omega
              · exact ht'
            · obtain ⟨_, hc⟩ := hcls6 m (by omega) hm
              rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> (dsimp [genNode, hybBase] at *; omega)
  · -- genOutCap
    rw [← sumCapWhere_zero_start, hsplit6]
    have hs1 : sumCapWhere net6.edges 0 p1 (fun u v => u == genNode && v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m _ hhi => by have := hcls1 m hhi; simp; omega)
    have hs2 : sumCapWhere net6.edges p1 p2 (fun u v => u == genNode && v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
        obtain ⟨k, _, hc⟩ := hcls2 m hlo hhi
        rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> (simp; omega))
    have hs3 : sumCapWhere net6.edges p2 p3 (fun u v => u == genNode && v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := hcls3 m hlo hhi; simp; omega)
    have hs4 : sumCapWhere net6.edges p3 p4 (fun u v => u == genNode && v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
        have := hcls4 m hlo hhi; dsimp [genNode, hybBase]; simp; omega)
    have hs5 : sumCapWhere net6.edges p4 p5 (fun u v => u == genNode && v == 1) = 0 :=
      sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
        obtain ⟨r, hr, hc⟩ := hcls5 m hlo hhi
        rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (dsimp [genNode, hybBase] at *; simp; omega))
    have hs6 : sumCapWhere net6.edges p5 p6 (fun u v => u == genNode && v == 1) = genericNeed :=
      h6.2.2.2.2.1
    change sumCapWhere net6.edges 0 p1 (fun u v => u == genNode && v == 1) +
      sumCapWhere net6.edges p1 p2 (fun u v => u == genNode && v == 1) +
      sumCapWhere net6.edges p2 p3 (fun u v => u == genNode && v == 1) +
      sumCapWhere net6.edges p3 p4 (fun u v => u == genNode && v == 1) +
      sumCapWhere net6.edges p4 p5 (fun u v => u == genNode && v == 1) +
      sumCapWhere net6.edges p5 p6 (fun u v => u == genNode && v == 1) = genericNeed
    rw [hs1, hs2, hs3, hs4, hs5, hs6]; omega
  · -- genInEdges
    intro m hm hto
    by_cases h_1 : m < p1
    · have := hcls1 m h_1; omega
    · by_cases h_2 : m < p2
      · obtain ⟨k, _, hc⟩ := hcls2 m (by omega) h_2
        rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
      · by_cases h_3 : m < p3
        · have := hcls3 m (by omega) h_3; omega
        · by_cases h_4 : m < p4
          · have := hcls4 m (by omega) h_4; omega
          · by_cases h_5 : m < p5
            · obtain ⟨r, hr, hc⟩ := hcls5 m (by omega) h_5
              rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (dsimp [hybBase] at *; omega)
            · obtain ⟨hpos, hc⟩ := hcls6 m (by omega) hm
              rcases hc with ⟨hs1, hs2, _⟩ | ⟨_, _⟩
              · exact ⟨hpos, hs1, hs2⟩
              · omega
  · -- genOutEdges
    intro m hm hsrc
    by_cases h_1 : m < p1
    · have := hcls1 m h_1; omega
    · by_cases h_2 : m < p2
      · obtain ⟨k, _, hc⟩ := hcls2 m (by omega) h_2
        rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
      · by_cases h_3 : m < p3
        · have := hcls3 m (by omega) h_3; omega
        · by_cases h_4 : m < p4
          · have := hcls4 m (by omega) h_4; omega
          · by_cases h_5 : m < p5
            · obtain ⟨r, hr, hc⟩ := hcls5 m (by omega) h_5
              have hab := hhyb (hybrids[r]'hr) (Array.getElem_mem hr)
              rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (dsimp [hybBase] at *; omega)
            · obtain ⟨hpos, hc⟩ := hcls6 m (by omega) hm
              rcases hc with ⟨_, _, _⟩ | ⟨_, ht'⟩
              · omega
              · exact ⟨hpos, ht'⟩
  · -- manaInSources
    intro m hm ht1 ht2
    by_cases h_1 : m < p1
    · exact Or.inl (hcls1 m h_1).1
    · by_cases h_2 : m < p2
      · obtain ⟨k, hk, hc⟩ := hcls2 m (by omega) h_2
        rcases hc with ⟨_, _⟩ | ⟨hs, _, _⟩
        · omega
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · by_cases h_3 : m < p3
        · have hs := hcls3 m (by omega) h_3
          exact Or.inr (Or.inl ⟨hs.1, hs.2.1⟩)
        · by_cases h_4 : m < p4
          · have := hcls4 m (by omega) h_4; omega
          · by_cases h_5 : m < p5
            · obtain ⟨r, hr, hc⟩ := hcls5 m (by omega) h_5
              rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (dsimp [hybBase] at *; omega)
            · obtain ⟨_, hc⟩ := hcls6 m (by omega) hm
              rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> (dsimp [genNode, hybBase] at *; omega)
  · -- manaOutTargets
    intro m hm hs1 hs2
    by_cases h_1 : m < p1
    · have := hcls1 m h_1; omega
    · by_cases h_2 : m < p2
      · obtain ⟨k, _, hc⟩ := hcls2 m (by omega) h_2
        rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
      · by_cases h_3 : m < p3
        · have hs := hcls3 m (by omega) h_3
          exact Or.inr (Or.inl ⟨hs.2.2.1, by omega⟩)
        · by_cases h_4 : m < p4
          · exact Or.inl (hcls4 m (by omega) h_4).2.2
          · by_cases h_5 : m < p5
            · obtain ⟨r, hr, hc⟩ := hcls5 m (by omega) h_5
              rcases hc with ⟨_, ht'⟩ | ⟨_, ht'⟩ | ⟨_, _⟩
              · exact Or.inr (Or.inr (Or.inl ⟨by dsimp [hybBase] at ht'; omega, by dsimp [hybBase] at ht'; omega⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨by dsimp [hybBase] at ht'; omega, by dsimp [hybBase] at ht'; omega⟩))
              · dsimp [hybBase] at *; omega
            · obtain ⟨hpos, hc⟩ := hcls6 m (by omega) hm
              rcases hc with ⟨_, _, ht'⟩ | ⟨_, _⟩
              · exact Or.inr (Or.inr (Or.inr ⟨hpos, by dsimp [genNode, hybBase] at ht'; exact ht'⟩))
              · dsimp [genNode, hybBase] at *; omega

/-! ### 6. Bucket Row Extraction & Flow Decomposition Helpers -/

private structure ExtractRowGoSpec (cap : Nat) (bteRow : Array (Option Nat))
    (edges : Array FlowEdge) (hbteRow : bteRow.size = 6)
    (hidx : ∀ t (ht : t < bteRow.size), ∀ eIdx, bteRow[t]'ht = some eIdx → eIdx < edges.size)
    (t : Nat) (row : Array Nat) (hrow : row.size = 6) (out : Array Nat) : Prop where
  sizeEq : out.size = 6
  prevEq : ∀ s (hs : s < 6), s < t → out[s]'(by omega) = row[s]'(by rw [hrow]; exact hs)
  tailEq : ∀ s (hs : s < 6), t ≤ s →
    out[s]'(by omega) =
      match hopt : bteRow[s]'(by rw [hbteRow]; exact hs) with
      | none => row[s]'(by rw [hrow]; exact hs)
      | some eIdx => cap - (edges[eIdx]'(hidx s (by rw [hbteRow]; exact hs) eIdx hopt)).cap

private theorem extractBucketRow_spec (cap : Nat) (bteRow : Array (Option Nat))
    (edges : Array FlowEdge) (hbteRow : bteRow.size = 6)
    (hidx : ∀ t (ht : t < bteRow.size), ∀ eIdx, bteRow[t]'ht = some eIdx → eIdx < edges.size)
    (t : Nat) (row : Array Nat) (hrow : row.size = 6) :
    ExtractRowGoSpec cap bteRow edges hbteRow hidx t row hrow
      (extractBucketRow cap bteRow edges hbteRow hidx t row hrow) := by
  unfold extractBucketRow
  split
  · rename_i ht
    dsimp only
    split
    · rename_i hnone
      have ih := extractBucketRow_spec cap bteRow edges hbteRow hidx (t + 1) row hrow
      refine ⟨ih.sizeEq, fun s hs hlt => ih.prevEq s hs (by omega), fun s hs hle => ?_⟩
      by_cases hst : s = t
      · subst hst
        have hprev := ih.prevEq s hs (by omega)
        rw [hprev]
        split
        · rfl
        · rename_i eIdx hsome
          rw [hnone] at hsome; cases hsome
      · exact ih.tailEq s hs (by omega)
    · rename_i eIdx hsome
      have he : eIdx < edges.size := hidx t (by rw [hbteRow]; exact ht) eIdx hsome
      let row' := row.set t (cap - (edges[eIdx]'he).cap) (by rw [hrow]; exact ht)
      have ih := extractBucketRow_spec cap bteRow edges hbteRow hidx (t + 1) row' (by simp [row', hrow])
      refine ⟨ih.sizeEq, ?_, ?_⟩
      · intro s hs hlt
        have hprev := ih.prevEq s hs (by omega)
        rw [hprev]
        have hne : s ≠ t := by omega
        simp [row', Array.getElem_set, Ne.symm hne]
      · intro s hs hle
        by_cases hst : s = t
        · subst hst
          have hprev := ih.prevEq s hs (by omega)
          rw [hprev]
          split
          · rename_i hnone
            rw [hsome] at hnone; cases hnone
          · rename_i eIdx' hsome'
            have hEq : eIdx' = eIdx := Option.some.inj (hsome'.symm.trans hsome)
            subst hEq
            simp [row']
        · have hsub := ih.tailEq s hs (by omega)
          rw [hsub]
          split
          · simp [row', Array.getElem_set, Ne.symm hst]
          · rfl
  · rename_i hge
    exact ⟨hrow, fun _ _ _ => rfl, fun s hs hle => by omega⟩
termination_by 6 - t

private structure ExtractRowSpec (cap : Nat) (bteRow : Array (Option Nat))
    (edges : Array FlowEdge) (hbteRow : bteRow.size = 6)
    (hidx : ∀ t (ht : t < bteRow.size), ∀ eIdx, bteRow[t]'ht = some eIdx → eIdx < edges.size)
    (out : Array Nat) : Prop where
  sizeEq : out.size = 6
  getEq : ∀ s (hs : s < 6),
    out[s]'(by omega) =
      match hopt : bteRow[s]'(by rw [hbteRow]; exact hs) with
      | none => 0
      | some eIdx => cap - (edges[eIdx]'(hidx s (by rw [hbteRow]; exact hs) eIdx hopt)).cap

private structure ExtractAssignsSpec (buckets : Array SingleBucket)
    (bte : Array (Array (Option Nat))) (edges : Array FlowEdge)
    (hbte : bte.size = buckets.size)
    (hbteRows : ∀ j (hj : j < bte.size),
      (bte[j]'hj).size = 6 ∧
      ∀ t (ht : t < (bte[j]'hj).size), ∀ eIdx, (bte[j]'hj)[t]'ht = some eIdx → eIdx < edges.size)
    (k : Nat) (assigns out : Array (Array Nat)) : Prop where
  sizeEq : out.size = buckets.size
  prevEq : ∀ j, j < k → (hja : j < assigns.size) → (hjb : j < buckets.size) →
    out[j]'(by omega) = assigns[j]'hja
  rowSpec : ∀ j (hj : j < buckets.size), k ≤ j →
    ExtractRowSpec (buckets[j]'hj).cap (bte[j]'(by rw [hbte]; exact hj)) edges
      (hbteRows j (by rw [hbte]; exact hj)).1 (hbteRows j (by rw [hbte]; exact hj)).2
      (out[j]'(by omega))

private theorem extractBucketAssignsLoop_spec (buckets : Array SingleBucket)
    (bte : Array (Array (Option Nat))) (edges : Array FlowEdge)
    (hbte : bte.size = buckets.size)
    (hbteRows : ∀ j (hj : j < bte.size),
      (bte[j]'hj).size = 6 ∧
      ∀ t (ht : t < (bte[j]'hj).size), ∀ eIdx, (bte[j]'hj)[t]'ht = some eIdx → eIdx < edges.size)
    (k : Nat) (hkLe : k ≤ buckets.size)
    (assigns : Array (Array Nat)) (haccSz : assigns.size = k) :
    ExtractAssignsSpec buckets bte edges hbte hbteRows k assigns
      (extractBucketAssignsLoop buckets bte edges hbte hbteRows k assigns) := by
  unfold extractBucketAssignsLoop
  split
  · rename_i hk
    dsimp only
    have hkBte : k < bte.size := by rw [hbte]; exact hk
    have hrowProps := hbteRows k hkBte
    let row := extractBucketRow (buckets[k]'hk).cap (bte[k]'hkBte) edges hrowProps.1 hrowProps.2
      0 (Array.replicate 6 0) (by simp)
    have hrowSp := extractBucketRow_spec (buckets[k]'hk).cap (bte[k]'hkBte) edges hrowProps.1 hrowProps.2
      0 (Array.replicate 6 0) (by simp)
    have hrowSpec : ExtractRowSpec (buckets[k]'hk).cap (bte[k]'hkBte) edges hrowProps.1 hrowProps.2 row := by
      refine ⟨hrowSp.sizeEq, fun s hs => ?_⟩
      have hsEq := hrowSp.tailEq s hs (Nat.zero_le s)
      dsimp only [row]
      rw [hsEq]
      split
      · rename_i hnone
        split
        · simp only [Array.getElem_replicate]
        · rename_i eIdx hsome
          rw [hnone] at hsome; cases hsome
      · rename_i e1 h1
        split
        · rename_i hnone
          rw [h1] at hnone; cases hnone
        · rename_i e2 h2
          have heq : e1 = e2 := Option.some.inj (h1.symm.trans h2)
          subst heq; rfl
    have ih := extractBucketAssignsLoop_spec buckets bte edges hbte hbteRows (k + 1) (by omega)
      (assigns.push row) (by simp [haccSz])
    refine ⟨ih.sizeEq, ?_, ?_⟩
    · intro j hj hja hjb
      have hprev := ih.prevEq j (by omega) (by simp [haccSz]; omega) hjb
      rw [hprev, Array.getElem_push_lt hja]
    · intro j hj hkj
      by_cases hjk : j = k
      · subst hjk
        have hprev := ih.prevEq j (by omega) (by simp [haccSz]) hj
        have hpushEq : (assigns.push row)[j]'(by simp [haccSz]) = row := by
          simpa [haccSz] using (Array.getElem_push_eq (xs := assigns) (x := row))
        have hEq : (extractBucketAssignsLoop buckets bte edges hbte hbteRows (j + 1)
            (assigns.push row))[j]'(by rw [ih.sizeEq]; exact hj) = row :=
          hprev.trans hpushEq
        rw [hEq]
        exact hrowSpec
      · exact ih.rowSpec j hj (by omega)
  · rename_i hnotLt
    have hkEq : k = buckets.size := by omega
    refine ⟨by omega, fun j hj hja hjb => rfl, fun j hj hkj => by omega⟩
termination_by buckets.size - k

private theorem nodeInFlow_eq_sumFlowWhere (edges : Array FlowEdge) (v : Nat) :
    nodeInFlow edges v = sumFlowWhere edges 0 (edges.size / 2) (fun _ b => b == v) := by
  unfold nodeInFlow sumFlowWhere
  simp [Nat.sub_zero, Nat.zero_add]

private theorem nodeOutFlow_eq_sumFlowWhere (edges : Array FlowEdge) (v : Nat) :
    nodeOutFlow edges v = sumFlowWhere edges 0 (edges.size / 2) (fun a _ => a == v) := by
  unfold nodeOutFlow sumFlowWhere
  simp [Nat.sub_zero, Nat.zero_add]

private theorem edgeFlow_eq_sumFlowWhere (edges : Array FlowEdge) (u v : Nat) :
    edgeFlow edges u v = sumFlowWhere edges 0 (edges.size / 2) (fun a b => a == u && b == v) := by
  unfold edgeFlow sumFlowWhere
  simp [Nat.sub_zero, Nat.zero_add]

private theorem edgeFlow_le_edgeCapSum (edges0 edges : Array FlowEdge) (flowVal : Nat)
    (hp0 : PairedGraph edges0) (hfs : FlowState edges0 edges flowVal) (u v : Nat) :
    edgeFlow edges u v ≤ edgeCapSum edges0 u v := by
  unfold edgeFlow edgeCapSum
  rw [hfs.sizeEq]
  apply sumRangeNat_le
  intro m hm
  have hev := hp0.evenSize
  have hm1 : 2 * m + 1 < edges0.size := by omega
  have hep := flowState_pairEndpoints edges0 edges flowVal hfs m (by omega)
  rw [hep.1, hep.2]
  split
  · exact flowState_pairFlow_le edges0 edges flowVal hfs m hm1
  · exact Nat.le_refl 0

private theorem sink_saturated_edgeFlow (edges0 edges : Array FlowEdge) (totalNeed : Nat)
    (hp0 : PairedGraph edges0) (hfs : FlowState edges0 edges totalNeed)
    (hnoSinkOut : ∀ m, m < edges0.size / 2 → pairSrc edges0 m ≠ 1)
    (hsinkCap : sumCapWhere edges0 0 (edges0.size / 2) (fun _ v => v == 1) = totalNeed)
    (u : Nat) :
    edgeFlow edges u 1 = edgeCapSum edges0 u 1 := by
  have hev := hp0.evenSize
  have hout1 : nodeOutFlow edges 1 = 0 := by
    unfold nodeOutFlow
    apply sumRangeNat_zero
    intro m hm
    have hm0 : m < edges0.size / 2 := by rw [hfs.sizeEq] at hm; exact hm
    have hep := flowState_pairEndpoints edges0 edges totalNeed hfs m (by omega)
    have hne := hnoSinkOut m hm0
    rw [hep.1]
    have hbf : (pairSrc edges0 m == 1) = false := by simp [hne]
    simp [hbf]
  have hdiv1 := hfs.divEq 1
  unfold nodeDiv at hdiv1
  rw [hout1] at hdiv1
  have hin1 : nodeInFlow edges 1 = totalNeed := by
    simp at hdiv1; omega
  have hcapSum : sumRangeNat (edges0.size / 2)
      (fun m => if pairTo edges0 m == 1 then pairCap edges0 m else 0) = totalNeed := by
    simpa [sumCapWhere, Nat.sub_zero, Nat.zero_add] using hsinkCap
  have hflSum : sumRangeNat (edges0.size / 2)
      (fun m => if pairTo edges0 m == 1 then pairFlow edges m else 0) = totalNeed := by
    rw [← hin1]
    unfold nodeInFlow
    rw [hfs.sizeEq]
    apply sumRangeNat_congr
    intro m hm
    have hep := flowState_pairEndpoints edges0 edges totalNeed hfs m (by omega)
    rw [hep.2]
  have hsat := sumRangeNat_eq_of_le_of_sum_eq (edges0.size / 2)
    (fun m => if pairTo edges0 m == 1 then pairFlow edges m else 0)
    (fun m => if pairTo edges0 m == 1 then pairCap edges0 m else 0)
    (fun m hm => by
      split
      · exact flowState_pairFlow_le edges0 edges totalNeed hfs m (by omega)
      · exact Nat.le_refl 0)
    (hflSum.trans hcapSum.symm)
  unfold edgeFlow edgeCapSum
  rw [hfs.sizeEq]
  apply sumRangeNat_congr
  intro m hm
  have hep := flowState_pairEndpoints edges0 edges totalNeed hfs m (by omega)
  rw [hep.1, hep.2]
  cases hto : (pairTo edges0 m == 1) with
  | false => simp
  | true =>
    have hsatM := hsat m hm
    simp only [hto, ↓reduceIte] at hsatM
    cases hsrc : (pairSrc edges0 m == u) with
    | false => simp
    | true => simp [hsatM]

private theorem sumFlowWhere_in_range_src (edges : Array FlowEdge) (base n v : Nat) :
    sumFlowWhere edges 0 (edges.size / 2)
      (fun a b => decide (base ≤ a ∧ a < base + n) && (b == v)) =
      sumRangeNat n (fun i => edgeFlow edges (base + i) v) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, sumRangeNat]
    apply sumFlowWhere_zero
    intro m _ _
    have h : ¬(base ≤ pairSrc edges m ∧ pairSrc edges m < base) := by omega
    simp [h]
  | succ k ih =>
    simp only [sumRangeNat]
    rw [← ih, edgeFlow_eq_sumFlowWhere]
    rw [← sumFlowWhere_disj_or]
    · apply sumFlowWhere_congr
      intro m _ _
      by_cases h1 : base ≤ pairSrc edges m ∧ pairSrc edges m < base + k
      · have h2 : base ≤ pairSrc edges m ∧ pairSrc edges m < base + (k + 1) := by omega
        have hne : (pairSrc edges m == base + k) = false := by simp; omega
        simp [h1, h2, hne]
      · by_cases hEq : pairSrc edges m = base + k
        · simp [hEq]
        · have h2 : ¬(base ≤ pairSrc edges m ∧ pairSrc edges m < base + (k + 1)) := by omega
          have hne : (pairSrc edges m == base + k) = false := by simp [hEq]
          simp [h1, h2, hne]
    · intro m _ _
      by_cases h1 : base ≤ pairSrc edges m ∧ pairSrc edges m < base + k
      · have hne : (pairSrc edges m == base + k) = false := by simp; omega
        simp [hne]
      · simp [h1]

private theorem sumFlowWhere_in_range_to (edges : Array FlowEdge) (u base n : Nat) :
    sumFlowWhere edges 0 (edges.size / 2)
      (fun a b => (a == u) && decide (base ≤ b ∧ b < base + n)) =
      sumRangeNat n (fun i => edgeFlow edges u (base + i)) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, sumRangeNat]
    apply sumFlowWhere_zero
    intro m _ _
    have h : ¬(base ≤ pairTo edges m ∧ pairTo edges m < base) := by omega
    simp [h]
  | succ k ih =>
    simp only [sumRangeNat]
    rw [← ih, edgeFlow_eq_sumFlowWhere]
    rw [← sumFlowWhere_disj_or]
    · apply sumFlowWhere_congr
      intro m _ _
      by_cases h1 : base ≤ pairTo edges m ∧ pairTo edges m < base + k
      · have h2 : base ≤ pairTo edges m ∧ pairTo edges m < base + (k + 1) := by omega
        have hne : (pairTo edges m == base + k) = false := by simp; omega
        simp [h1, h2, hne]
      · by_cases hEq : pairTo edges m = base + k
        · simp [hEq]
        · have h2 : ¬(base ≤ pairTo edges m ∧ pairTo edges m < base + (k + 1)) := by omega
          have hne : (pairTo edges m == base + k) = false := by simp [hEq]
          simp [h1, h2, hne]
    · intro m _ _
      by_cases h1 : base ≤ pairTo edges m ∧ pairTo edges m < base + k
      · have hne : (pairTo edges m == base + k) = false := by simp; omega
        simp [hne]
      · simp [h1]

/-- Greedy 6-way allocation of `need` units across capacities `r0..r5` when `need ≤ ∑ r_i`. -/
private theorem exists_alloc6 (r0 r1 r2 r3 r4 r5 need : Nat)
    (hle : need ≤ r0 + r1 + r2 + r3 + r4 + r5) :
    ∃ gen : Fin 6 → Nat,
      gen ⟨0, by decide⟩ ≤ r0 ∧ gen ⟨1, by decide⟩ ≤ r1 ∧ gen ⟨2, by decide⟩ ≤ r2 ∧
      gen ⟨3, by decide⟩ ≤ r3 ∧ gen ⟨4, by decide⟩ ≤ r4 ∧ gen ⟨5, by decide⟩ ≤ r5 ∧
      gen ⟨0, by decide⟩ + gen ⟨1, by decide⟩ + gen ⟨2, by decide⟩ +
        gen ⟨3, by decide⟩ + gen ⟨4, by decide⟩ + gen ⟨5, by decide⟩ = need := by
  let g0 := min need r0
  let n1 := need - g0
  let g1 := min n1 r1
  let n2 := n1 - g1
  let g2 := min n2 r2
  let n3 := n2 - g2
  let g3 := min n3 r3
  let n4 := n3 - g3
  let g4 := min n4 r4
  let n5 := n4 - g4
  let g5 := min n5 r5
  refine ⟨fun t =>
    match t.val with
    | 0 => g0 | 1 => g1 | 2 => g2 | 3 => g3 | 4 => g4 | _ => g5,
    Nat.min_le_right _ _, Nat.min_le_right _ _, Nat.min_le_right _ _,
    Nat.min_le_right _ _, Nat.min_le_right _ _, Nat.min_le_right _ _, ?_⟩
  have h0 : g0 ≤ need := Nat.min_le_left _ _
  have h1 : g1 ≤ n1 := Nat.min_le_left _ _
  have h2 : g2 ≤ n2 := Nat.min_le_left _ _
  have h3 : g3 ≤ n3 := Nat.min_le_left _ _
  have h4 : g4 ≤ n4 := Nat.min_le_left _ _
  have h5 : g5 = n5 := by
    dsimp only [g5, n5, g4, n4, g3, n3, g2, n2, g1, n1, g0]
    simp only [Nat.min_def]
    split <;> split <;> split <;> split <;> split <;> split <;> omega
  change g0 + g1 + g2 + g3 + g4 + g5 = need
  dsimp only [n5, n4, n3, n2, n1] at h1 h2 h3 h4 h5 ⊢
  omega

private theorem sum6_ite_eq (x : Nat) (hx : x < 6) (v : Nat) :
    (if x = 0 then v else 0) + (if x = 1 then v else 0) + (if x = 2 then v else 0) +
    (if x = 3 then v else 0) + (if x = 4 then v else 0) + (if x = 5 then v else 0) = v := by
  have h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Helper: summing per-type Kirchhoff inequalities over `t = 0..5` yields total mana coverage. -/
private theorem total_coverage_of_routing
    (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid)
    (hybrids : Array (Nat × Nat × Nat)) (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    (genericNeed : Nat) (assigns : Array (Array Nat))
    (hrows : ∀ k (hk : k < assigns.size), ManaVec.Valid (assigns[k]'hk))
    (wild : Fin 6 → Fin 5 → Nat) (hybA hybB : Fin hybrids.size → Nat) (gen : Fin 6 → Nat)
    (hhybCov : ∀ j : Fin hybrids.size, hybA j + hybB j = (hybrids[j.val]'j.isLt).2.2)
    (hgenCov : gen ⟨0, by decide⟩ + gen ⟨1, by decide⟩ + gen ⟨2, by decide⟩ +
      gen ⟨3, by decide⟩ + gen ⟨4, by decide⟩ + gen ⟨5, by decide⟩ = genericNeed)
    (hkirch : ∀ t : Fin 6,
      fixedNeed[t.val]'(by rw [hfixed]; exact t.isLt) +
        (wild t ⟨0, by decide⟩ + wild t ⟨1, by decide⟩ + wild t ⟨2, by decide⟩ +
          wild t ⟨3, by decide⟩ + wild t ⟨4, by decide⟩) +
        sumRangeNat hybrids.size (fun j =>
          if hj : j < hybrids.size then
            (if (hybrids[j]'hj).1 = t.val then hybA ⟨j, hj⟩ else 0) +
            (if (hybrids[j]'hj).2.1 = t.val then hybB ⟨j, hj⟩ else 0)
          else 0) +
        gen t ≤
      basePoolVec[t.val]'(by rw [hpool]; exact t.isLt) + assignsTypeSum assigns t.val +
        if ht5 : t.val < 5 then
          wild ⟨0, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨1, by decide⟩ ⟨t.val, ht5⟩ +
            wild ⟨2, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨3, by decide⟩ ⟨t.val, ht5⟩ +
            wild ⟨4, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨5, by decide⟩ ⟨t.val, ht5⟩
        else 0) :
    manaVecTotal fixedNeed hfixed +
      hybrids.foldl (fun acc (_, _, c) => acc + c) 0 + genericNeed ≤
      manaVecTotal basePoolVec hpool + assignsTotalSum assigns := by
  have hk0 := hkirch ⟨0, by decide⟩
  have hk1 := hkirch ⟨1, by decide⟩
  have hk2 := hkirch ⟨2, by decide⟩
  have hk3 := hkirch ⟨3, by decide⟩
  have hk4 := hkirch ⟨4, by decide⟩
  have hk5 := hkirch ⟨5, by decide⟩
  simp only [show (0 : Nat) < 5 by decide, show (1 : Nat) < 5 by decide,
    show (2 : Nat) < 5 by decide, show (3 : Nat) < 5 by decide,
    show (4 : Nat) < 5 by decide, show ¬((5 : Nat) < 5) by decide, ↓reduceDIte] at hk0 hk1 hk2 hk3 hk4 hk5
  have hhybSum :
      sumRangeNat hybrids.size (fun j => if hj : j < hybrids.size then
        (if (hybrids[j]'hj).1 = 0 then hybA ⟨j, hj⟩ else 0) +
        (if (hybrids[j]'hj).2.1 = 0 then hybB ⟨j, hj⟩ else 0) else 0) +
      sumRangeNat hybrids.size (fun j => if hj : j < hybrids.size then
        (if (hybrids[j]'hj).1 = 1 then hybA ⟨j, hj⟩ else 0) +
        (if (hybrids[j]'hj).2.1 = 1 then hybB ⟨j, hj⟩ else 0) else 0) +
      sumRangeNat hybrids.size (fun j => if hj : j < hybrids.size then
        (if (hybrids[j]'hj).1 = 2 then hybA ⟨j, hj⟩ else 0) +
        (if (hybrids[j]'hj).2.1 = 2 then hybB ⟨j, hj⟩ else 0) else 0) +
      sumRangeNat hybrids.size (fun j => if hj : j < hybrids.size then
        (if (hybrids[j]'hj).1 = 3 then hybA ⟨j, hj⟩ else 0) +
        (if (hybrids[j]'hj).2.1 = 3 then hybB ⟨j, hj⟩ else 0) else 0) +
      sumRangeNat hybrids.size (fun j => if hj : j < hybrids.size then
        (if (hybrids[j]'hj).1 = 4 then hybA ⟨j, hj⟩ else 0) +
        (if (hybrids[j]'hj).2.1 = 4 then hybB ⟨j, hj⟩ else 0) else 0) +
      sumRangeNat hybrids.size (fun j => if hj : j < hybrids.size then
        (if (hybrids[j]'hj).1 = 5 then hybA ⟨j, hj⟩ else 0) +
        (if (hybrids[j]'hj).2.1 = 5 then hybB ⟨j, hj⟩ else 0) else 0) =
      hybrids.foldl (fun acc (_, _, c) => acc + c) 0 := by
    rw [hybTotal_eq_sumRangeNat]
    simp only [← sumRangeNat_add]
    apply sumRangeNat_congr
    intro j hj
    simp only [Nat.zero_add, hj, ↓reduceDIte]
    have hab := hhyb (hybrids[j]'hj) (Array.getElem_mem hj)
    have hA := sum6_ite_eq (hybrids[j]'hj).1 hab.1 (hybA ⟨j, hj⟩)
    have hB := sum6_ite_eq (hybrids[j]'hj).2.1 hab.2 (hybB ⟨j, hj⟩)
    have hcov := hhybCov ⟨j, hj⟩
    dsimp only at hcov
    omega
  rw [assignsTotalSum_eq_sumTypes assigns hrows]
  unfold manaVecTotal
  omega

/-! ### 7. Main Soundness Theorem (`solveSingleUnitFlow_sound`) -/

/-- Full soundness theorem for `Game.solveSingleUnitFlow`:
whenever `solveSingleUnitFlow ... = some (totalCost, assigns)`:
1. `assigns` has `buckets.size` rows, each of length 6 (`ManaVec.Valid`);
2. every bucket's total outgoing flow is `≤ b.cap`;
3. every bucket assigns nonzero flow only on enabled bits of `b.mask`;
4. total supply (`basePoolVec` + bucket assignments) covers `fixedNeed + hybrids + genericNeed`;
5. colorless demand (`fixedNeed[5]`) is covered directly without wildcard conversion (CR 609.4b);
6. there exist explicit non-negative wildcard, hybrid, and generic allocations respecting
   `anyColor`/`wildMask` and satisfying Kirchhoff coverage at every mana type `t : Fin 6`. -/
theorem solveSingleUnitFlow_sound
    (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (buckets : Array SingleBucket)
    (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid)
    (hybrids : Array (Nat × Nat × Nat)) (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    (genericNeed : Nat) (anyColor : Bool) (wildMask : Nat)
    (totalCost : Int) (assigns : Array (Array Nat))
    (hsol : solveSingleUnitFlow basePoolVec hpool buckets fixedNeed hfixed hybrids hhyb
      genericNeed anyColor wildMask = some (totalCost, assigns)) :
    assigns.size = buckets.size ∧
    (∀ k, k < buckets.size → ∀ (hkA : k < assigns.size), ManaVec.Valid (assigns[k]'hkA)) ∧
    (∀ k (hk : k < buckets.size) (hkA : k < assigns.size)
      (hrow : ManaVec.Valid (assigns[k]'hkA)),
      manaVecTotal (assigns[k]'hkA) hrow ≤ (buckets[k]'hk).cap) ∧
    (∀ k (hk : k < buckets.size) (hkA : k < assigns.size) (t : Nat) (ht : t < 6)
      (hrow : ManaVec.Valid (assigns[k]'hkA)),
      0 < (assigns[k]'hkA)[t]'(by rw [ManaVec.Valid] at hrow; rw [hrow]; exact ht) →
      (((buckets[k]'hk).mask >>> t) &&& 1) = 1) ∧
    manaVecTotal fixedNeed hfixed +
      hybrids.foldl (fun acc (_, _, c) => acc + c) 0 + genericNeed ≤
      manaVecTotal basePoolVec hpool + assignsTotalSum assigns ∧
    fixedNeed[5]'(by rw [hfixed]; decide) ≤
      basePoolVec[5]'(by rw [hpool]; decide) + assignsTypeSum assigns 5 ∧
    (∃ (wild : Fin 6 → Fin 5 → Nat) (hybA hybB : Fin hybrids.size → Nat) (gen : Fin 6 → Nat),
      (∀ (s : Fin 6) (d : Fin 5), 0 < wild s d →
        anyColor = true ∨ (s.val < 5 ∧ ((wildMask >>> s.val) &&& 1) = 1)) ∧
      (∀ j : Fin hybrids.size, hybA j + hybB j = (hybrids[j.val]'j.isLt).2.2) ∧
      (gen ⟨0, by decide⟩ + gen ⟨1, by decide⟩ + gen ⟨2, by decide⟩ +
        gen ⟨3, by decide⟩ + gen ⟨4, by decide⟩ + gen ⟨5, by decide⟩ = genericNeed) ∧
      ∀ t : Fin 6,
        fixedNeed[t.val]'(by rw [hfixed]; exact t.isLt) +
          (wild t ⟨0, by decide⟩ + wild t ⟨1, by decide⟩ + wild t ⟨2, by decide⟩ +
            wild t ⟨3, by decide⟩ + wild t ⟨4, by decide⟩) +
          sumRangeNat hybrids.size (fun j =>
            if hj : j < hybrids.size then
              (if (hybrids[j]'hj).1 = t.val then hybA ⟨j, hj⟩ else 0) +
              (if (hybrids[j]'hj).2.1 = t.val then hybB ⟨j, hj⟩ else 0)
            else 0) +
          gen t ≤
        basePoolVec[t.val]'(by rw [hpool]; exact t.isLt) + assignsTypeSum assigns t.val +
          if ht5 : t.val < 5 then
            wild ⟨0, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨1, by decide⟩ ⟨t.val, ht5⟩ +
              wild ⟨2, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨3, by decide⟩ ⟨t.val, ht5⟩ +
              wild ⟨4, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨5, by decide⟩ ⟨t.val, ht5⟩
          else 0) := by
  unfold solveSingleUnitFlow at hsol
  dsimp only at hsol
  -- Shared zero-assigns properties used by Path 1 and Path 2
  have hzeroAssigns : ∀ (n : Nat),
      let z := Array.replicate n (Array.replicate 6 0)
      z.size = n ∧
      (∀ k (hk : k < n), ManaVec.Valid (z[k]'(by simp [z, hk]))) ∧
      (∀ k (hk : k < n) (hrow : ManaVec.Valid (z[k]'(by simp [z, hk]))),
        manaVecTotal (z[k]'(by simp [z, hk])) hrow = 0) ∧
      (∀ k (hk : k < n) (t : Nat) (ht : t < 6) (hrow : ManaVec.Valid (z[k]'(by simp [z, hk]))),
        (z[k]'(by simp [z, hk]))[t]'(by rw [hrow]; exact ht) = 0) := by
    intro n
    refine ⟨by simp, fun k hk => by simp [ManaVec.Valid], fun k hk hrow => ?_, fun k hk t ht hrow => ?_⟩
    · simp only [manaVecTotal, Array.getElem_replicate]
    · simp only [Array.getElem_replicate]
  split at hsol
  · -- Path 1: totalNeed = 0
    rename_i htot0
    have htotEq : manaVecTotal fixedNeed hfixed +
        hybrids.foldl (fun acc (_, _, c) => acc + c) 0 + genericNeed = 0 := beq_iff_eq.mp htot0
    cases hsol
    have hza := hzeroAssigns buckets.size
    have hfix0 : manaVecTotal fixedNeed hfixed = 0 := by omega
    have hhyb0 : hybrids.foldl (fun acc (_, _, c) => acc + c) 0 = 0 := by omega
    have hgen0 : genericNeed = 0 := by omega
    have hfixAll0 : ∀ t (ht : t < 6), fixedNeed[t]'(by rw [hfixed]; exact ht) = 0 := by
      unfold manaVecTotal at hfix0
      intro t ht
      have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hhybAll0 : ∀ j (hj : j < hybrids.size), (hybrids[j]'hj).2.2 = 0 := by
      rw [hybTotal_eq_sumRangeNat] at hhyb0
      have hle0 := sumRangeNat_eq_of_le_of_sum_eq hybrids.size (fun _ => 0)
        (fun i => if hi : 0 + i < hybrids.size then (hybrids[0 + i]'hi).2.2 else 0)
        (fun _ _ => Nat.zero_le _)
        (by rw [sumRangeNat_zero _ _ (fun _ _ => rfl), hhyb0])
      intro j hj
      have hj0 := hle0 j hj
      simp only [Nat.zero_add, hj, ↓reduceDIte] at hj0
      exact hj0.symm
    have hrouting :
        ∃ (wild : Fin 6 → Fin 5 → Nat) (hybA hybB : Fin hybrids.size → Nat) (gen : Fin 6 → Nat),
          (∀ (s : Fin 6) (d : Fin 5), 0 < wild s d →
            anyColor = true ∨ (s.val < 5 ∧ ((wildMask >>> s.val) &&& 1) = 1)) ∧
          (∀ j : Fin hybrids.size, hybA j + hybB j = (hybrids[j.val]'j.isLt).2.2) ∧
          (gen ⟨0, by decide⟩ + gen ⟨1, by decide⟩ + gen ⟨2, by decide⟩ +
            gen ⟨3, by decide⟩ + gen ⟨4, by decide⟩ + gen ⟨5, by decide⟩ = genericNeed) ∧
          ∀ t : Fin 6,
            fixedNeed[t.val]'(by rw [hfixed]; exact t.isLt) +
              (wild t ⟨0, by decide⟩ + wild t ⟨1, by decide⟩ + wild t ⟨2, by decide⟩ +
                wild t ⟨3, by decide⟩ + wild t ⟨4, by decide⟩) +
              sumRangeNat hybrids.size (fun j =>
                if hj : j < hybrids.size then
                  (if (hybrids[j]'hj).1 = t.val then hybA ⟨j, hj⟩ else 0) +
                  (if (hybrids[j]'hj).2.1 = t.val then hybB ⟨j, hj⟩ else 0)
                else 0) +
              gen t ≤
            basePoolVec[t.val]'(by rw [hpool]; exact t.isLt) +
              assignsTypeSum (Array.replicate buckets.size (Array.replicate 6 0)) t.val +
              if ht5 : t.val < 5 then
                wild ⟨0, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨1, by decide⟩ ⟨t.val, ht5⟩ +
                  wild ⟨2, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨3, by decide⟩ ⟨t.val, ht5⟩ +
                  wild ⟨4, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨5, by decide⟩ ⟨t.val, ht5⟩
              else 0 := by
      refine ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        fun _ _ h => by dsimp only at h; omega, fun j => by simp [hhybAll0 j.val j.isLt],
        by dsimp only; omega, fun t => ?_⟩
      have hs0 : sumRangeNat hybrids.size (fun j =>
          if hj : j < hybrids.size then
            (if (hybrids[j]'hj).1 = t.val then 0 else 0) +
            (if (hybrids[j]'hj).2.1 = t.val then 0 else 0)
          else 0) = 0 :=
        sumRangeNat_zero _ _ (fun j _ => by split <;> simp)
      rw [hfixAll0 t.val t.isLt, hs0]
      exact Nat.zero_le _
    refine ⟨hza.1, fun k hk _ => hza.2.1 k hk,
      fun k hk _ hrow => by rw [hza.2.2.1 k hk hrow]; exact Nat.zero_le _,
      fun k hk _ t ht hrow hpos => by rw [hza.2.2.2 k hk t ht hrow] at hpos; omega,
      by omega, by rw [hfixAll0 5 (by decide)]; exact Nat.zero_le _, hrouting⟩
  · split at hsol
    · cases hsol
    · split at hsol
      · -- Path 2: hybrids empty, basePoolVec ≥ fixedNeed, manaVecTotal basePoolVec ≥ totalNeed
        rename_i _ _ hfast
        cases hsol
        have hza := hzeroAssigns buckets.size
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
        have hhybEmpty : hybrids.size = 0 := by
          have := hfast.1.1
          simpa [Array.isEmpty] using this
        have hhybTot0 : hybrids.foldl (fun acc (_, _, c) => acc + c) 0 = 0 := by
          rw [hybTotal_eq_sumRangeNat]
          have h0 : sumRangeNat hybrids.size (fun i =>
              if hi : 0 + i < hybrids.size then (hybrids[0 + i]'hi).2.2 else 0) =
              sumRangeNat 0 (fun i =>
                if hi : 0 + i < hybrids.size then (hybrids[0 + i]'hi).2.2 else 0) :=
            congrArg (fun n => sumRangeNat n (fun i =>
              if hi : 0 + i < hybrids.size then (hybrids[0 + i]'hi).2.2 else 0)) hhybEmpty
          rw [h0]; rfl
        have hge := hfast.1.2
        unfold manaVecGe at hge
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hge
        have htotGe : manaVecTotal fixedNeed hfixed + genericNeed ≤ manaVecTotal basePoolVec hpool := by
          have := hfast.2; omega
        have hremSum : genericNeed ≤
            (basePoolVec[0]'(by rw [hpool]; decide) - fixedNeed[0]'(by rw [hfixed]; decide)) +
            (basePoolVec[1]'(by rw [hpool]; decide) - fixedNeed[1]'(by rw [hfixed]; decide)) +
            (basePoolVec[2]'(by rw [hpool]; decide) - fixedNeed[2]'(by rw [hfixed]; decide)) +
            (basePoolVec[3]'(by rw [hpool]; decide) - fixedNeed[3]'(by rw [hfixed]; decide)) +
            (basePoolVec[4]'(by rw [hpool]; decide) - fixedNeed[4]'(by rw [hfixed]; decide)) +
            (basePoolVec[5]'(by rw [hpool]; decide) - fixedNeed[5]'(by rw [hfixed]; decide)) := by
          unfold manaVecTotal at htotGe
          omega
        obtain ⟨gen, hg0, hg1, hg2, hg3, hg4, hg5, hgenSum⟩ := exists_alloc6 _ _ _ _ _ _ genericNeed hremSum
        have hrouting :
            ∃ (wild : Fin 6 → Fin 5 → Nat) (hybA hybB : Fin hybrids.size → Nat) (gen : Fin 6 → Nat),
              (∀ (s : Fin 6) (d : Fin 5), 0 < wild s d →
                anyColor = true ∨ (s.val < 5 ∧ ((wildMask >>> s.val) &&& 1) = 1)) ∧
              (∀ j : Fin hybrids.size, hybA j + hybB j = (hybrids[j.val]'j.isLt).2.2) ∧
              (gen ⟨0, by decide⟩ + gen ⟨1, by decide⟩ + gen ⟨2, by decide⟩ +
                gen ⟨3, by decide⟩ + gen ⟨4, by decide⟩ + gen ⟨5, by decide⟩ = genericNeed) ∧
              ∀ t : Fin 6,
                fixedNeed[t.val]'(by rw [hfixed]; exact t.isLt) +
                  (wild t ⟨0, by decide⟩ + wild t ⟨1, by decide⟩ + wild t ⟨2, by decide⟩ +
                    wild t ⟨3, by decide⟩ + wild t ⟨4, by decide⟩) +
                  sumRangeNat hybrids.size (fun j =>
                    if hj : j < hybrids.size then
                      (if (hybrids[j]'hj).1 = t.val then hybA ⟨j, hj⟩ else 0) +
                      (if (hybrids[j]'hj).2.1 = t.val then hybB ⟨j, hj⟩ else 0)
                    else 0) +
                  gen t ≤
                basePoolVec[t.val]'(by rw [hpool]; exact t.isLt) +
                  assignsTypeSum (Array.replicate buckets.size (Array.replicate 6 0)) t.val +
                  if ht5 : t.val < 5 then
                    wild ⟨0, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨1, by decide⟩ ⟨t.val, ht5⟩ +
                      wild ⟨2, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨3, by decide⟩ ⟨t.val, ht5⟩ +
                      wild ⟨4, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨5, by decide⟩ ⟨t.val, ht5⟩
                  else 0 := by
          refine ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, gen,
            fun _ _ h => by dsimp only at h; omega, fun j => by have := j.isLt; omega, hgenSum, fun t => ?_⟩
          have hs0 : sumRangeNat hybrids.size (fun j =>
              if hj : j < hybrids.size then
                (if (hybrids[j]'hj).1 = t.val then 0 else 0) +
                (if (hybrids[j]'hj).2.1 = t.val then 0 else 0)
              else 0) = 0 :=
            sumRangeNat_zero _ _ (fun j hj => by omega)
          rw [hs0]
          rcases t with ⟨tv, htv⟩
          have hcases : tv = 0 ∨ tv = 1 ∨ tv = 2 ∨ tv = 3 ∨ tv = 4 ∨ tv = 5 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [show (0 : Nat) < 5 by decide, show (1 : Nat) < 5 by decide,
              show (2 : Nat) < 5 by decide, show (3 : Nat) < 5 by decide,
              show (4 : Nat) < 5 by decide, show ¬((5 : Nat) < 5) by decide, ↓reduceDIte]; omega)
        refine ⟨hza.1, fun k hk _ => hza.2.1 k hk,
          fun k hk _ hrow => by rw [hza.2.2.1 k hk hrow]; exact Nat.zero_le _,
          fun k hk _ t ht hrow hpos => by rw [hza.2.2.2 k hk t ht hrow] at hpos; omega,
          by omega, by omega, hrouting⟩
      · -- Path 3: full min-cost max-flow network augmentation
        split at hsol
        · cases hsol
        · rename_i tc netFinal hloop
          cases hsol
          let totalNeed := manaVecTotal fixedNeed hfixed +
            hybrids.foldl (fun acc (_, _, c) => acc + c) 0 + genericNeed
          let initRes := buildSingleUnitFlowNet basePoolVec hpool buckets fixedNeed hfixed hybrids hhyb
            genericNeed totalNeed anyColor wildMask
          let netInit := initRes.1
          let bte := initRes.2
          have hsum : FlowNetSummary basePoolVec hpool buckets fixedNeed hfixed hybrids
              genericNeed totalNeed anyColor wildMask netInit bte :=
            buildSingleUnitFlowNet_struct basePoolVec hpool buckets fixedNeed hfixed hybrids hhyb
              genericNeed anyColor wildMask
          have hfs : FlowState netInit.edges netFinal.edges totalNeed :=
            augmentFlowLoop_flowState netInit.edges hsum.paired totalNeed 0 0 netInit _ _
              (Nat.zero_le _) (flowState_init netInit.edges hsum.zeroInit) totalCost netFinal hloop
          have hInit := buildSingleUnitFlowNet_props basePoolVec hpool buckets fixedNeed hfixed
            hybrids hhyb genericNeed totalNeed anyColor wildMask
          have hSzEq := hfs.sizeEq
          have hev0 := hsum.paired.evenSize
          have hbteFinal : ∀ j (hj : j < bte.size),
              (bte[j]'hj).size = 6 ∧
              ∀ t (ht : t < (bte[j]'hj).size), ∀ eIdx, (bte[j]'hj)[t]'ht = some eIdx →
                eIdx < netFinal.edges.size := fun j hj =>
            ⟨(hInit.2.2.2 j hj).1, fun t ht eIdx heq => by
              rw [hSzEq]; exact (hInit.2.2.2 j hj).2 t ht eIdx heq⟩
          have hExt := extractBucketAssignsLoop_spec buckets bte netFinal.edges hInit.2.2.1 hbteFinal
            0 (Nat.zero_le _) #[] rfl
          let outAssigns := extractBucketAssignsLoop buckets bte netFinal.edges hInit.2.2.1 hbteFinal 0 #[]
          -- Step 1: Shape
          have hOutSz : outAssigns.size = buckets.size := hExt.sizeEq
          have hRowsValid : ∀ k (hk : k < buckets.size), ManaVec.Valid (outAssigns[k]'(by omega)) :=
            fun k hk => (hExt.rowSpec k hk (Nat.zero_le k)).sizeEq
          -- Step 2: Every extracted entry `outAssigns[k][t]` equals `edgeFlow netFinal.edges (8 + k) (2 + t)`
          have hEntryEq : ∀ k (hk : k < buckets.size) t (ht : t < 6)
              (hrow : ManaVec.Valid (outAssigns[k]'(by omega))),
              (outAssigns[k]'(by omega))[t]'(by rw [hrow]; exact ht) =
                edgeFlow netFinal.edges (8 + k) (2 + t) ∧
              (0 < (outAssigns[k]'(by omega))[t]'(by rw [hrow]; exact ht) →
                (((buckets[k]'hk).mask >>> t) &&& 1) = 1) := by
            intro k hk t ht hrow
            have hrowSpec := hExt.rowSpec k hk (Nat.zero_le k)
            have hget := hrowSpec.getEq t ht
            obtain ⟨bRow, hbRowEq, hbRowSz, hbRowT⟩ := hsum.bteSpec k hk
            have hkBte : k < bte.size := by rw [hInit.2.2.1]; exact hk
            have hbRowGet : bte[k]'hkBte = bRow := by
              rw [Array.getElem?_eq_getElem hkBte] at hbRowEq
              exact Option.some.inj hbRowEq
            have htSpec := hbRowT t ht
            rw [edgeFlow_eq_sumFlowWhere]
            by_cases hcond : (buckets[k]'hk).cap > 0 ∧ (((buckets[k]'hk).mask >>> t) &&& 1) == 1
            · simp only [hcond] at htSpec
              obtain ⟨eIdx, hopt, heven, hltPair, hsrc0, hto0, hcap0, huniq⟩ := htSpec
              have htRow : t < (bte[k]'hkBte).size := by rw [hbRowGet, hbRowSz]; exact ht
              have hoptGet : (bte[k]'hkBte)[t]'htRow = some eIdx := by
                apply Option.some.inj
                rw [← Array.getElem?_eq_getElem htRow, hbRowGet]
                exact hopt
              have hvalEq : (outAssigns[k]'(by omega))[t]'(by rw [hrow]; exact ht) =
                  pairFlow netFinal.edges (eIdx / 2) := by
                rw [hget]
                split
                · rename_i hnone
                  rw [hoptGet] at hnone; cases hnone
                · rename_i e' hsome
                  have heq' : eIdx = e' := Option.some.inj (hoptGet.symm.trans hsome)
                  subst e'
                  have hm1 : 2 * (eIdx / 2) + 1 < netInit.edges.size := by omega
                  have hcapSum := hfs.capSum (eIdx / 2) hm1
                  have heqE : 2 * (eIdx / 2) = eIdx := by omega
                  have hinitCap : (netInit.edges[2 * (eIdx / 2)]'(by omega)).cap = (buckets[k]'hk).cap := by
                    unfold pairCap at hcap0
                    simp only [show 2 * (eIdx / 2) < netInit.edges.size by omega, ↓reduceDIte] at hcap0
                    exact hcap0
                  unfold pairFlow
                  simp only [show 2 * (eIdx / 2) + 1 < netFinal.edges.size by omega, ↓reduceDIte]
                  have hge0 : (netFinal.edges[eIdx]'(by omega)).cap =
                      (netFinal.edges[2 * (eIdx / 2)]'(by omega)).cap := by simp [heqE]
                  rw [hge0, ← hinitCap, ← hcapSum]
                  exact Nat.add_sub_cancel_left _ _
              have hflowSingle :
                  sumFlowWhere netFinal.edges 0 (netFinal.edges.size / 2)
                    (fun a b => a == 8 + k && b == 2 + t) =
                  pairFlow netFinal.edges (eIdx / 2) := by
                apply sumFlowWhere_single _ 0 (netFinal.edges.size / 2) (eIdx / 2) _ (Nat.zero_le _) (by omega)
                · have hep := flowState_pairEndpoints netInit.edges netFinal.edges totalNeed hfs (eIdx / 2) (by omega)
                  rw [hep.1, hep.2, hsrc0, hto0]; simp
                · intro m _ hm hP
                  have hm0 : m < netInit.edges.size / 2 := by omega
                  have hep := flowState_pairEndpoints netInit.edges netFinal.edges totalNeed hfs m (by omega)
                  rw [hep.1, hep.2] at hP
                  simp only [Bool.and_eq_true, beq_iff_eq] at hP
                  exact huniq m hm0 hP.1 hP.2
              refine ⟨hvalEq.trans hflowSingle.symm, fun _ => beq_iff_eq.mp hcond.2⟩
            · simp only [hcond] at htSpec
              obtain ⟨hopt, hnone⟩ := htSpec
              have htRow : t < (bte[k]'hkBte).size := by rw [hbRowGet, hbRowSz]; exact ht
              have hoptGet : (bte[k]'hkBte)[t]'htRow = none := by
                apply Option.some.inj
                rw [← Array.getElem?_eq_getElem htRow, hbRowGet]
                exact hopt
              have hval0 : (outAssigns[k]'(by omega))[t]'(by rw [hrow]; exact ht) = 0 := by
                rw [hget]
                split
                · rfl
                · rename_i e' hsome
                  rw [hoptGet] at hsome; cases hsome
              have hflow0 : sumFlowWhere netFinal.edges 0 (netFinal.edges.size / 2)
                  (fun a b => a == 8 + k && b == 2 + t) = 0 := by
                apply sumFlowWhere_zero
                intro m _ hm
                have hm0 : m < netInit.edges.size / 2 := by omega
                have hep := flowState_pairEndpoints netInit.edges netFinal.edges totalNeed hfs m (by omega)
                rw [hep.1, hep.2]
                by_cases hsr : pairSrc netInit.edges m = 8 + k
                · have hneTo := hnone m hm0 hsr
                  have hbf : (pairTo netInit.edges m == 2 + t) = false := by simp [hneTo]
                  simp [hbf]
                · have hbf : (pairSrc netInit.edges m == 8 + k) = false := by simp [hsr]
                  simp [hbf]
              exact ⟨hval0.trans hflow0.symm, fun hpos => by omega⟩
          -- Step 3: Bucket capacity bound via Kirchhoff conservation at `8 + k`
          have hBucketCap : ∀ k (hk : k < buckets.size)
              (hrow : ManaVec.Valid (outAssigns[k]'(by omega))),
              manaVecTotal (outAssigns[k]'(by omega)) hrow ≤ (buckets[k]'hk).cap := by
            intro k hk hrow
            have hdiv := hfs.divEq (8 + k)
            unfold nodeDiv at hdiv
            simp only [show 8 + k ≠ 0 by omega, show 8 + k ≠ 1 by omega, ↓reduceIte] at hdiv
            have hbal : nodeOutFlow netFinal.edges (8 + k) = nodeInFlow netFinal.edges (8 + k) := by omega
            have hinLe : nodeInFlow netFinal.edges (8 + k) ≤ (buckets[k]'hk).cap := by
              rw [← hsum.bucketInCap k hk]
              unfold nodeInFlow sumCapWhere
              rw [hSzEq, Nat.sub_zero]
              apply sumRangeNat_le
              intro m hm
              have hep := flowState_pairEndpoints netInit.edges netFinal.edges totalNeed hfs m (by omega)
              simp only [Nat.zero_add, hep.2]
              split
              · exact flowState_pairFlow_le netInit.edges netFinal.edges totalNeed hfs m (by omega)
              · exact Nat.le_refl 0
            have houtEq : nodeOutFlow netFinal.edges (8 + k) = manaVecTotal (outAssigns[k]'(by omega)) hrow := by
              rw [nodeOutFlow_eq_sumFlowWhere]
              have hcongr : sumFlowWhere netFinal.edges 0 (netFinal.edges.size / 2) (fun a _ => a == 8 + k) =
                  sumFlowWhere netFinal.edges 0 (netFinal.edges.size / 2)
                    (fun a b => (a == 8 + k) && decide (2 ≤ b ∧ b < 2 + 6)) := by
                apply sumFlowWhere_congr
                intro m _ hm
                have hm0 : m < netInit.edges.size / 2 := by omega
                have hep := flowState_pairEndpoints netInit.edges netFinal.edges totalNeed hfs m (by omega)
                rw [hep.1, hep.2]
                by_cases hsr : pairSrc netInit.edges m = 8 + k
                · have hto := hsum.bucketOutEdges k hk m hm0 hsr
                  simp [hsr, hto.1, hto.2]
                · have hbf : (pairSrc netInit.edges m == 8 + k) = false := by simp [hsr]
                  simp [hbf]
              rw [hcongr, sumFlowWhere_in_range_to]
              simp only [sumRangeNat, Nat.zero_add]
              rw [← (hEntryEq k hk 0 (by decide) hrow).1, ← (hEntryEq k hk 1 (by decide) hrow).1,
                  ← (hEntryEq k hk 2 (by decide) hrow).1, ← (hEntryEq k hk 3 (by decide) hrow).1,
                  ← (hEntryEq k hk 4 (by decide) hrow).1, ← (hEntryEq k hk 5 (by decide) hrow).1]
              unfold manaVecTotal
              omega
            omega
          -- Step 4: `assignsTypeSum outAssigns t` equals `∑_{k < buckets.size} edgeFlow (8 + k) (2 + t)`
          have hTypeSumEq : ∀ t (ht : t < 6),
              assignsTypeSum outAssigns t =
                sumRangeNat buckets.size (fun k => edgeFlow netFinal.edges (8 + k) (2 + t)) := by
            intro t ht
            rw [assignsTypeSum_eq_sumRangeNat]
            have hconv : sumRangeNat outAssigns.size (fun k =>
                if hk : k < outAssigns.size then (outAssigns[k]'hk)[t]?.getD 0 else 0) =
                sumRangeNat buckets.size (fun k =>
                  if hk : k < outAssigns.size then (outAssigns[k]'hk)[t]?.getD 0 else 0) :=
              congrArg (fun n => sumRangeNat n (fun k =>
                if hk : k < outAssigns.size then (outAssigns[k]'hk)[t]?.getD 0 else 0)) hOutSz
            rw [hconv]
            apply sumRangeNat_congr
            intro k hk
            have hkOut : k < outAssigns.size := by omega
            simp only [hkOut, ↓reduceDIte]
            have hrow := hRowsValid k hk
            have htRow : t < (outAssigns[k]'hkOut).size := by rw [hrow]; exact ht
            rw [Array.getElem?_eq_getElem htRow]
            simp only [Option.getD_some]
            exact (hEntryEq k hk t ht hrow).1
          -- Step 5: Constructive routing witnesses from `netFinal.edges`
          let hybBase := 8 + buckets.size
          let genNode := hybBase + hybrids.size
          let wild (s : Fin 6) (d : Fin 5) : Nat :=
            edgeFlow netFinal.edges (2 + s.val) (2 + d.val)
          let hybA (j : Fin hybrids.size) : Nat :=
            edgeFlow netFinal.edges (2 + (hybrids[j.val]'j.isLt).1) (hybBase + j.val)
          let hybB (j : Fin hybrids.size) : Nat :=
            if (hybrids[j.val]'j.isLt).1 == (hybrids[j.val]'j.isLt).2.1 then 0
            else edgeFlow netFinal.edges (2 + (hybrids[j.val]'j.isLt).2.1) (hybBase + j.val)
          let gen (t : Fin 6) : Nat :=
            if genericNeed > 0 then edgeFlow netFinal.edges (2 + t.val) genNode else 0
          -- Sink saturation consequences
          have hsatAll := fun u => sink_saturated_edgeFlow netInit.edges netFinal.edges totalNeed
            hsum.paired hfs (fun m hm => (hsum.noSrcSinkBad m hm).2) hsum.sinkCapTotal u
          -- 5a: Wildcard constraint
          have hwildOk : ∀ (s : Fin 6) (d : Fin 5), 0 < wild s d →
              anyColor = true ∨ (s.val < 5 ∧ ((wildMask >>> s.val) &&& 1) = 1) := by
            intro s d hpos
            exact Classical.byContradiction fun hnot => by
              have hzero : wild s d = 0 := by
                dsimp only [wild]; rw [edgeFlow_eq_sumFlowWhere]
                apply sumFlowWhere_zero
                intro m _ hm
                have hm0 : m < netInit.edges.size / 2 := by omega
                have hep := flowState_pairEndpoints netInit.edges netFinal.edges totalNeed hfs m (by omega)
                rw [hep.1, hep.2]
                by_cases hEq : pairSrc netInit.edges m = 2 + s.val ∧ pairTo netInit.edges m = 2 + d.val
                · have hw := hsum.wildSpec m hm0 (by omega) (by omega) (by omega) (by omega)
                  rw [hEq.1] at hw
                  have hsub : 2 + s.val - 2 = s.val := by omega
                  rw [hsub] at hw
                  exact absurd hw.2 hnot
                · cases h1 : (pairSrc netInit.edges m == 2 + s.val) with
                  | false => simp
                  | true =>
                    have h1' : pairSrc netInit.edges m = 2 + s.val := beq_iff_eq.mp h1
                    have h2' : pairTo netInit.edges m ≠ 2 + d.val := fun h => hEq ⟨h1', h⟩
                    have h2 : (pairTo netInit.edges m == 2 + d.val) = false := by simp [h2']
                    simp [h2]
              omega
          -- 5b: Hybrid coverage
          have hhybCov : ∀ j : Fin hybrids.size, hybA j + hybB j = (hybrids[j.val]'j.isLt).2.2 := by
            intro j
            have hdiv := hfs.divEq (hybBase + j.val)
            unfold nodeDiv at hdiv
            simp only [show hybBase + j.val ≠ 0 by dsimp [hybBase]; omega,
              show hybBase + j.val ≠ 1 by dsimp [hybBase]; omega, ↓reduceIte] at hdiv
            have hbal : nodeOutFlow netFinal.edges (hybBase + j.val) =
                nodeInFlow netFinal.edges (hybBase + j.val) := by omega
            have houtEq : nodeOutFlow netFinal.edges (hybBase + j.val) = (hybrids[j.val]'j.isLt).2.2 := by
              rw [← hsum.hybOutCap j.val j.isLt, ← hsatAll (hybBase + j.val),
                  nodeOutFlow_eq_sumFlowWhere, edgeFlow_eq_sumFlowWhere]
              apply sumFlowWhere_congr
              intro m _ hm
              have hm0 : m < netInit.edges.size / 2 := by omega
              have hep := flowState_pairEndpoints netInit.edges netFinal.edges totalNeed hfs m (by omega)
              rw [hep.1, hep.2]
              by_cases hsr : pairSrc netInit.edges m = hybBase + j.val
              · have hto := hsum.hybOutEdges j.val j.isLt m hm0 hsr
                simp [hsr, hto]
              · have hbf : (pairSrc netInit.edges m == hybBase + j.val) = false := by simp [hsr]
                simp [hbf]
            have hinEq : nodeInFlow netFinal.edges (hybBase + j.val) = hybA j + hybB j := by
              dsimp only [hybA, hybB]
              rw [nodeInFlow_eq_sumFlowWhere]
              by_cases hab : (hybrids[j.val]'j.isLt).1 = (hybrids[j.val]'j.isLt).2.1
              · simp only [hab, beq_self_eq_true, ↓reduceIte, Nat.add_zero, edgeFlow_eq_sumFlowWhere]
                apply sumFlowWhere_congr
                intro m _ hm
                have hm0 : m < netInit.edges.size / 2 := by omega
                have hep := flowState_pairEndpoints netInit.edges netFinal.edges totalNeed hfs m (by omega)
                rw [hep.1, hep.2]
                by_cases hto : pairTo netInit.edges m = hybBase + j.val
                · rcases hsum.hybInEdges j.val j.isLt m hm0 hto with h1 | h2
                  · simp [hto, h1, hab]
                  · simp [hto, h2]
                · have hbf : (pairTo netInit.edges m == hybBase + j.val) = false := by simp [hto]
                  simp [hbf]
              · have hbf : ((hybrids[j.val]'j.isLt).1 == (hybrids[j.val]'j.isLt).2.1) = false := by
                  simp [hab]
                simp only [hbf, Bool.false_eq_true, ↓reduceIte, edgeFlow_eq_sumFlowWhere]
                rw [← sumFlowWhere_disj_or]
                · apply sumFlowWhere_congr
                  intro m _ hm
                  have hm0 : m < netInit.edges.size / 2 := by omega
                  have hep := flowState_pairEndpoints netInit.edges netFinal.edges totalNeed hfs m (by omega)
                  rw [hep.1, hep.2]
                  by_cases hto : pairTo netInit.edges m = hybBase + j.val
                  · rcases hsum.hybInEdges j.val j.isLt m hm0 hto with h1 | h2
                    · simp [hto, h1]
                    · simp [hto, h2]
                  · have hbf2 : (pairTo netInit.edges m == hybBase + j.val) = false := by simp [hto]
                    simp [hbf2]
                · intro m _ hm
                  by_cases h1 : pairSrc netFinal.edges m = 2 + (hybrids[j.val]'j.isLt).1
                  · have hne : (pairSrc netFinal.edges m == 2 + (hybrids[j.val]'j.isLt).2.1) = false := by
                      simp [h1]; omega
                    simp [hne]
                  · have hne : (pairSrc netFinal.edges m == 2 + (hybrids[j.val]'j.isLt).1) = false := by
                      simp [h1]
                    simp [hne]
            omega
          -- 5c: Generic coverage
          have hgenCov : gen ⟨0, by decide⟩ + gen ⟨1, by decide⟩ + gen ⟨2, by decide⟩ +
              gen ⟨3, by decide⟩ + gen ⟨4, by decide⟩ + gen ⟨5, by decide⟩ = genericNeed := by
            by_cases hpos : genericNeed > 0
            · simp only [gen, hpos, ↓reduceIte]
              have hdiv := hfs.divEq genNode
              unfold nodeDiv at hdiv
              simp only [show genNode ≠ 0 by dsimp [genNode, hybBase]; omega,
                show genNode ≠ 1 by dsimp [genNode, hybBase]; omega, ↓reduceIte] at hdiv
              have hbal : nodeOutFlow netFinal.edges genNode = nodeInFlow netFinal.edges genNode := by omega
              have houtEq : nodeOutFlow netFinal.edges genNode = genericNeed := by
                rw [← hsum.genOutCap, ← hsatAll genNode, nodeOutFlow_eq_sumFlowWhere, edgeFlow_eq_sumFlowWhere]
                apply sumFlowWhere_congr
                intro m _ hm
                have hm0 : m < netInit.edges.size / 2 := by omega
                have hep := flowState_pairEndpoints netInit.edges netFinal.edges totalNeed hfs m (by omega)
                rw [hep.1, hep.2]
                by_cases hsr : pairSrc netInit.edges m = genNode
                · have hto := (hsum.genOutEdges m hm0 hsr).2
                  simp [hsr, hto]
                · have hbf : (pairSrc netInit.edges m == genNode) = false := by simp [hsr]
                  simp [hbf]
              have hinEq : nodeInFlow netFinal.edges genNode =
                  sumRangeNat 6 (fun i => edgeFlow netFinal.edges (2 + i) genNode) := by
                rw [nodeInFlow_eq_sumFlowWhere, ← sumFlowWhere_in_range_src]
                apply sumFlowWhere_congr
                intro m _ hm
                have hm0 : m < netInit.edges.size / 2 := by omega
                have hep := flowState_pairEndpoints netInit.edges netFinal.edges totalNeed hfs m (by omega)
                rw [hep.1, hep.2]
                by_cases hto : pairTo netInit.edges m = genNode
                · have hs := hsum.genInEdges m hm0 hto
                  simp [hto, hs.2.1, hs.2.2]
                · have hbf : (pairTo netInit.edges m == genNode) = false := by simp [hto]
                  simp [hbf]
              simp only [sumRangeNat] at hinEq
              omega
            · have hg0 : genericNeed = 0 := by omega
              simp [gen, hg0]
          -- 5d: Per-type Kirchhoff coverage at every mana node `2 + t`
          have hkirch : ∀ t : Fin 6,
              fixedNeed[t.val]'(by rw [hfixed]; exact t.isLt) +
                (wild t ⟨0, by decide⟩ + wild t ⟨1, by decide⟩ + wild t ⟨2, by decide⟩ +
                  wild t ⟨3, by decide⟩ + wild t ⟨4, by decide⟩) +
                sumRangeNat hybrids.size (fun j =>
                  if hj : j < hybrids.size then
                    (if (hybrids[j]'hj).1 = t.val then hybA ⟨j, hj⟩ else 0) +
                    (if (hybrids[j]'hj).2.1 = t.val then hybB ⟨j, hj⟩ else 0)
                  else 0) +
                gen t ≤
              basePoolVec[t.val]'(by rw [hpool]; exact t.isLt) + assignsTypeSum outAssigns t.val +
                if ht5 : t.val < 5 then
                  wild ⟨0, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨1, by decide⟩ ⟨t.val, ht5⟩ +
                    wild ⟨2, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨3, by decide⟩ ⟨t.val, ht5⟩ +
                    wild ⟨4, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨5, by decide⟩ ⟨t.val, ht5⟩
                else 0 := by
            intro t
            have hdiv := hfs.divEq (2 + t.val)
            unfold nodeDiv at hdiv
            simp only [show 2 + t.val ≠ 0 by omega, show 2 + t.val ≠ 1 by omega, ↓reduceIte] at hdiv
            have hbal : nodeOutFlow netFinal.edges (2 + t.val) = nodeInFlow netFinal.edges (2 + t.val) := by omega
            -- Decompose `nodeInFlow (2 + t)`
            have hinDecomp : nodeInFlow netFinal.edges (2 + t.val) =
                edgeFlow netFinal.edges 0 (2 + t.val) +
                sumRangeNat 6 (fun s => edgeFlow netFinal.edges (2 + s) (2 + t.val)) +
                sumRangeNat buckets.size (fun k => edgeFlow netFinal.edges (8 + k) (2 + t.val)) := by
              rw [nodeInFlow_eq_sumFlowWhere, edgeFlow_eq_sumFlowWhere,
                  ← sumFlowWhere_in_range_src, ← sumFlowWhere_in_range_src]
              rw [← sumFlowWhere_disj_or, ← sumFlowWhere_disj_or]
              · apply sumFlowWhere_congr
                intro m _ hm
                have hm0 : m < netInit.edges.size / 2 := by omega
                have hep := flowState_pairEndpoints netInit.edges netFinal.edges totalNeed hfs m (by omega)
                rw [hep.1, hep.2]
                by_cases hto : pairTo netInit.edges m = 2 + t.val
                · rcases hsum.manaInSources m hm0 (by omega) (by omega) with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · simp [hto, h0]
                  · simp [hto, h1, h2]
                  · simp [hto, h1, h2]
                · have hbf : (pairTo netInit.edges m == 2 + t.val) = false := by simp [hto]
                  simp [hbf]
              · intro m _ _
                simp; omega
              · intro m _ _
                simp; omega
            -- Incoming wildcards to `2 + t` vanish at `t = 5`
            have hwildIn : sumRangeNat 6 (fun s => edgeFlow netFinal.edges (2 + s) (2 + t.val)) =
                if ht5 : t.val < 5 then
                  wild ⟨0, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨1, by decide⟩ ⟨t.val, ht5⟩ +
                    wild ⟨2, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨3, by decide⟩ ⟨t.val, ht5⟩ +
                    wild ⟨4, by decide⟩ ⟨t.val, ht5⟩ + wild ⟨5, by decide⟩ ⟨t.val, ht5⟩
                else 0 := by
              by_cases ht5 : t.val < 5
              · simp only [ht5, ↓reduceDIte, sumRangeNat, wild]; omega
              · simp only [ht5, ↓reduceDIte]
                apply sumRangeNat_zero
                intro s hs
                rw [edgeFlow_eq_sumFlowWhere]
                apply sumFlowWhere_zero
                intro m _ hm
                have hm0 : m < netInit.edges.size / 2 := by omega
                have hep := flowState_pairEndpoints netInit.edges netFinal.edges totalNeed hfs m (by omega)
                rw [hep.1, hep.2]
                by_cases hEq : pairSrc netInit.edges m = 2 + s ∧ pairTo netInit.edges m = 2 + t.val
                · have hw := hsum.wildSpec m hm0 (by omega) (by omega) (by omega) (by omega)
                  omega
                · cases h1 : (pairSrc netInit.edges m == 2 + s) with
                  | false => simp
                  | true =>
                    have h1' : pairSrc netInit.edges m = 2 + s := beq_iff_eq.mp h1
                    have h2' : pairTo netInit.edges m ≠ 2 + t.val := fun h => hEq ⟨h1', h⟩
                    have h2 : (pairTo netInit.edges m == 2 + t.val) = false := by simp [h2']
                    simp [h2]
            -- Decompose `nodeOutFlow (2 + t)`
            have houtDecomp : nodeOutFlow netFinal.edges (2 + t.val) =
                edgeFlow netFinal.edges (2 + t.val) 1 +
                sumRangeNat 5 (fun d => edgeFlow netFinal.edges (2 + t.val) (2 + d)) +
                sumRangeNat hybrids.size (fun j => edgeFlow netFinal.edges (2 + t.val) (hybBase + j)) +
                gen t := by
              rw [nodeOutFlow_eq_sumFlowWhere, edgeFlow_eq_sumFlowWhere,
                  ← sumFlowWhere_in_range_to, ← sumFlowWhere_in_range_to]
              have hgenTerm : gen t = sumFlowWhere netFinal.edges 0 (netFinal.edges.size / 2)
                  (fun a b => (a == 2 + t.val) && (decide (genericNeed > 0) && (b == genNode))) := by
                by_cases hpos : genericNeed > 0
                · simp [gen, hpos, edgeFlow_eq_sumFlowWhere]
                · simp only [gen, hpos, ↓reduceIte, decide_false, Bool.false_and, Bool.and_false]
                  symm; exact sumFlowWhere_zero _ _ _ _ (fun _ _ _ => rfl)
              rw [hgenTerm, ← sumFlowWhere_disj_or, ← sumFlowWhere_disj_or, ← sumFlowWhere_disj_or]
              · apply sumFlowWhere_congr
                intro m _ hm
                have hm0 : m < netInit.edges.size / 2 := by omega
                have hep := flowState_pairEndpoints netInit.edges netFinal.edges totalNeed hfs m (by omega)
                rw [hep.1, hep.2]
                by_cases hsr : pairSrc netInit.edges m = 2 + t.val
                · rcases hsum.manaOutTargets m hm0 (by omega) (by omega) with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hpos, hg⟩
                  · simp [hsr, h1]
                  · have hw := hsum.wildSpec m hm0 (by omega) (by omega) h1 h2
                    simp [hsr, h1, show pairTo netInit.edges m < 2 + 5 by omega]
                  · simp [hsr, hybBase, h1, h2]
                  · simp [hsr, genNode, hybBase, hpos, hg]
                · have hbf : (pairSrc netInit.edges m == 2 + t.val) = false := by simp [hsr]
                  simp [hbf]
              · intro m _ _
                simp; omega
              · intro m _ _
                simp; omega
              · intro m _ _
                simp; omega
            -- Hybrid outgoing term matches `(if a = t then hybA j else 0) + (if b = t then hybB j else 0)`
            have hhybOutEq :
                sumRangeNat hybrids.size (fun j => edgeFlow netFinal.edges (2 + t.val) (hybBase + j)) =
                sumRangeNat hybrids.size (fun j =>
                  if hj : j < hybrids.size then
                    (if (hybrids[j]'hj).1 = t.val then hybA ⟨j, hj⟩ else 0) +
                    (if (hybrids[j]'hj).2.1 = t.val then hybB ⟨j, hj⟩ else 0)
                  else 0) := by
              apply sumRangeNat_congr
              intro j hj
              simp only [hj, ↓reduceDIte, hybA, hybB]
              by_cases hab : (hybrids[j]'hj).1 = (hybrids[j]'hj).2.1
              · simp only [hab, beq_self_eq_true, ↓reduceIte]
                by_cases hbt : (hybrids[j]'hj).2.1 = t.val
                · simp [hbt]
                · simp only [hbt, ↓reduceIte]
                  rw [edgeFlow_eq_sumFlowWhere]
                  apply sumFlowWhere_zero
                  intro m _ hm
                  have hm0 : m < netInit.edges.size / 2 := by omega
                  have hep := flowState_pairEndpoints netInit.edges netFinal.edges totalNeed hfs m (by omega)
                  rw [hep.1, hep.2]
                  by_cases hto : pairTo netInit.edges m = hybBase + j
                  · rcases hsum.hybInEdges j hj m hm0 hto with h1 | h2
                    · have hne : (pairSrc netInit.edges m == 2 + t.val) = false := by simp [h1]; omega
                      simp [hne]
                    · have hne : (pairSrc netInit.edges m == 2 + t.val) = false := by simp [h2]; omega
                      simp [hne]
                  · have hbf : (pairTo netInit.edges m == hybBase + j) = false := by simp [hto]
                    simp [hbf]
              · have hbf : ((hybrids[j]'hj).1 == (hybrids[j]'hj).2.1) = false := by simp [hab]
                simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                by_cases hat : (hybrids[j]'hj).1 = t.val
                · have hbt : (hybrids[j]'hj).2.1 ≠ t.val := by omega
                  simp [hat, hbt]
                · by_cases hbt : (hybrids[j]'hj).2.1 = t.val
                  · simp [hat, hbt]
                  · simp only [hat, hbt, ↓reduceIte, Nat.add_zero]
                    rw [edgeFlow_eq_sumFlowWhere]
                    apply sumFlowWhere_zero
                    intro m _ hm
                    have hm0 : m < netInit.edges.size / 2 := by omega
                    have hep := flowState_pairEndpoints netInit.edges netFinal.edges totalNeed hfs m (by omega)
                    rw [hep.1, hep.2]
                    by_cases hto : pairTo netInit.edges m = hybBase + j
                    · rcases hsum.hybInEdges j hj m hm0 hto with h1 | h2
                      · have hne : (pairSrc netInit.edges m == 2 + t.val) = false := by simp [h1]; omega
                        simp [hne]
                      · have hne : (pairSrc netInit.edges m == 2 + t.val) = false := by simp [h2]; omega
                        simp [hne]
                    · have hbf2 : (pairTo netInit.edges m == hybBase + j) = false := by simp [hto]
                      simp [hbf2]
            have hpoolLe : edgeFlow netFinal.edges 0 (2 + t.val) ≤
                basePoolVec[t.val]'(by rw [hpool]; exact t.isLt) := by
              rw [← hsum.poolCap t.val t.isLt]
              exact edgeFlow_le_edgeCapSum netInit.edges netFinal.edges totalNeed hsum.paired hfs 0 (2 + t.val)
            have hfixedEq : edgeFlow netFinal.edges (2 + t.val) 1 =
                fixedNeed[t.val]'(by rw [hfixed]; exact t.isLt) := by
              rw [hsatAll (2 + t.val), hsum.fixedCap t.val t.isLt]
            have hwildOut : sumRangeNat 5 (fun d => edgeFlow netFinal.edges (2 + t.val) (2 + d)) =
                wild t ⟨0, by decide⟩ + wild t ⟨1, by decide⟩ + wild t ⟨2, by decide⟩ +
                wild t ⟨3, by decide⟩ + wild t ⟨4, by decide⟩ := by
              simp only [sumRangeNat, wild]; omega
            rw [houtDecomp, hinDecomp, hfixedEq, hwildOut, hhybOutEq, hwildIn,
                ← hTypeSumEq t.val t.isLt] at hbal
            omega
          -- Step 6: Derive total coverage and colorless isolation from `hkirch`
          have htotCov := total_coverage_of_routing basePoolVec hpool fixedNeed hfixed hybrids hhyb
            genericNeed outAssigns (fun k hk => hRowsValid k (by omega)) wild hybA hybB gen
            hhybCov hgenCov hkirch
          have hcolorless : fixedNeed[5]'(by rw [hfixed]; decide) ≤
              basePoolVec[5]'(by rw [hpool]; decide) + assignsTypeSum outAssigns 5 := by
            have hk5 := hkirch ⟨5, by decide⟩
            simp only [show ¬((5 : Nat) < 5) by decide, ↓reduceDIte] at hk5
            omega
          exact ⟨hOutSz, fun k hk _ => hRowsValid k hk, fun k hk _ hrow => hBucketCap k hk hrow,
            fun k hk _ t ht hrow hpos => (hEntryEq k hk t ht hrow).2 hpos,
            htotCov, hcolorless, ⟨wild, hybA, hybB, gen, hwildOk, hhybCov, hgenCov, hkirch⟩⟩

/-- Corollary of `solveSingleUnitFlow_sound`: when no CR 609.4b wildcard conversion
is active (`anyColor = false ∧ wildMask = 0`), every mana type's fixed demand
`fixedNeed[t]` is covered directly by `basePoolVec[t] + assignsTypeSum assigns t`. -/
theorem solveSingleUnitFlow_fixed_le_of_no_wild
    (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (buckets : Array SingleBucket)
    (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid)
    (hybrids : Array (Nat × Nat × Nat)) (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    (genericNeed : Nat)
    (totalCost : Int) (assigns : Array (Array Nat))
    (hsol : solveSingleUnitFlow basePoolVec hpool buckets fixedNeed hfixed hybrids hhyb
      genericNeed false 0 = some (totalCost, assigns)) :
    ∀ t (ht : t < 6),
      fixedNeed[t]'(by rw [hfixed]; exact ht) ≤
        basePoolVec[t]'(by rw [hpool]; exact ht) + assignsTypeSum assigns t := by
  have hs := solveSingleUnitFlow_sound basePoolVec hpool buckets fixedNeed hfixed hybrids hhyb
    genericNeed false 0 totalCost assigns hsol
  obtain ⟨wild, hybA, hybB, gen, hwildOk, _, _, hkirch⟩ := hs.2.2.2.2.2.2
  have hw0 : ∀ (s : Fin 6) (d : Fin 5), wild s d = 0 := by
    intro s d
    exact Classical.byContradiction fun hne => by
      rcases hwildOk s d (by omega) with hf | ⟨_, hbit⟩
      · cases hf
      · simp at hbit
  intro t ht
  have hk := hkirch ⟨t, ht⟩
  simp only [hw0] at hk
  by_cases ht5 : t < 5
  · simp only [ht5, ↓reduceDIte] at hk; omega
  · simp only [ht5, ↓reduceDIte] at hk; omega

end Game
end Mtg.Engine
