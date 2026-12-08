import Mtg.Engine.Game.ManaSolver.FlowNet

/-!
# Mana Solver Flow Proof Base (`Mtg.Engine.Proofs.ManaSolverFlowBase`)

Shared definitions and helper lemmas for the sharded `solveSingleUnitFlow`
soundness proof (`Mtg.Engine.Proofs.ManaSolverFlow*`):
- Finite-range sums (`sumRangeNat`, `sumRangeInt`) and output-summary helpers
  (`assignsTypeSum`, `assignsTotalSum`)
- Paired residual edge graph (`PairedGraph`), zero-initial-flow predicate
  (`InitZeroFlow`), per-edge-pair accessors (`pairFlow`, `pairCap`, `pairSrc`,
  `pairTo`), flow/capacity aggregations (`edgeFlow`, `edgeCapSum`,
  `nodeOutFlow`, `nodeInFlow`, `nodeDiv`, `sumCapWhere`, `sumFlowWhere`), and
  Kirchhoff flow conservation (`FlowState`)
- Edge-prefix monotonicity (`EdgesPrefix`) and `FlowNet.addEdge` structural
  post-conditions (`addEdge_struct`)
- Sink saturation (`sink_saturated_edgeFlow`) and range decomposition helpers

Imports only `Mtg.Engine.Game.ManaSolver.FlowNet` (`Mtg.Engine.ManaFlow`) so
this shard and its downstream proof shards elaborate completely off the
`Mtg.Engine.GameCore` → `Mtg.Engine.Game` critical path.
-/

namespace Mtg.Engine
namespace Game

/-! ### 1. Definitions & Predicates -/

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` over `Nat`. -/
def sumRangeNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRangeNat n f + f n

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` over `Int`. -/
def sumRangeInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRangeInt n f + f n

/-- Total flow assigned by `assigns` to mana type `t < 6` across all buckets. -/
def assignsTypeSum (assigns : Array (Array Nat)) (t : Nat) : Nat :=
  assigns.foldl (fun acc row => acc + (row[t]?.getD 0)) 0

/-- Total flow assigned by `assigns` across all buckets and mana types. -/
def assignsTotalSum (assigns : Array (Array Nat)) : Nat :=
  assigns.foldl (fun acc row => acc + row.foldl (· + ·) 0) 0

structure PairedGraph (edges : Array FlowEdge) : Prop where
  evenSize : edges.size % 2 = 0
  pairs : ∀ m (hm : 2 * m + 1 < edges.size),
    (edges[2 * m]'(by omega)).rev = 2 * m + 1 ∧
    (edges[2 * m + 1]'hm).rev = 2 * m ∧
    (edges[2 * m + 1]'hm).src = (edges[2 * m]'(by omega)).to ∧
    (edges[2 * m + 1]'hm).to = (edges[2 * m]'(by omega)).src

def InitZeroFlow (edges : Array FlowEdge) : Prop :=
  ∀ m (hm : 2 * m + 1 < edges.size), (edges[2 * m + 1]'hm).cap = 0

def pairFlow (edges : Array FlowEdge) (m : Nat) : Nat :=
  if hm : 2 * m + 1 < edges.size then (edges[2 * m + 1]'hm).cap else 0

def pairCap (edges : Array FlowEdge) (m : Nat) : Nat :=
  if hm : 2 * m < edges.size then (edges[2 * m]'hm).cap else 0

def pairSrc (edges : Array FlowEdge) (m : Nat) : Nat :=
  if hm : 2 * m < edges.size then (edges[2 * m]'hm).src else 0

def pairTo (edges : Array FlowEdge) (m : Nat) : Nat :=
  if hm : 2 * m < edges.size then (edges[2 * m]'hm).to else 0

def edgeFlow (edges : Array FlowEdge) (u v : Nat) : Nat :=
  sumRangeNat (edges.size / 2) (fun m =>
    if pairSrc edges m == u && pairTo edges m == v then pairFlow edges m else 0)

def edgeCapSum (edges : Array FlowEdge) (u v : Nat) : Nat :=
  sumRangeNat (edges.size / 2) (fun m =>
    if pairSrc edges m == u && pairTo edges m == v then pairCap edges m else 0)

def nodeOutFlow (edges : Array FlowEdge) (v : Nat) : Nat :=
  sumRangeNat (edges.size / 2) (fun m => if pairSrc edges m == v then pairFlow edges m else 0)

def nodeInFlow (edges : Array FlowEdge) (v : Nat) : Nat :=
  sumRangeNat (edges.size / 2) (fun m => if pairTo edges m == v then pairFlow edges m else 0)

def nodeDiv (edges : Array FlowEdge) (v : Nat) : Int :=
  (nodeOutFlow edges v : Int) - (nodeInFlow edges v : Int)

/-- Residual network conservation invariant relative to initial edge array `edges0`. -/
structure FlowState (edges0 edges : Array FlowEdge) (flowVal : Nat) : Prop where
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

structure EdgesPrefix (old new : Array FlowEdge) : Prop where
  sizeLe : old.size ≤ new.size
  getEq : ∀ i (hi : i < old.size), new[i]'(by omega) = old[i]'hi

def sumCapWhere (edges : Array FlowEdge) (lo hi : Nat) (P : Nat → Nat → Bool) : Nat :=
  sumRangeNat (hi - lo) (fun i =>
    if P (pairSrc edges (lo + i)) (pairTo edges (lo + i)) then pairCap edges (lo + i) else 0)

def sumFlowWhere (edges : Array FlowEdge) (lo hi : Nat) (P : Nat → Nat → Bool) : Nat :=
  sumRangeNat (hi - lo) (fun i =>
    if P (pairSrc edges (lo + i)) (pairTo edges (lo + i)) then pairFlow edges (lo + i) else 0)

/-! ### 2. Finite-Range Sums & Output-Summary Lemmas -/

theorem sumRangeNat_zero (n : Nat) (f : Nat → Nat) (h : ∀ i < n, f i = 0) :
    sumRangeNat n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeNat, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRangeNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    sumRangeNat n f = sumRangeNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeNat, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRangeInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i = g i) :
    sumRangeInt n f = sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeInt, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRangeNat_add (n : Nat) (f g : Nat → Nat) :
    sumRangeNat n (fun i => f i + g i) = sumRangeNat n f + sumRangeNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRangeNat, ih]; omega

theorem sumRangeNat_le (n : Nat) (f g : Nat → Nat) (h : ∀ i < n, f i ≤ g i) :
    sumRangeNat n f ≤ sumRangeNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRangeNat]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

theorem sumRangeNat_eq_of_le_of_sum_eq (n : Nat) (f g : Nat → Nat)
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

theorem sumRangeNat_single (n k : Nat) (f : Nat → Nat)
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

theorem sumRangeNat_split (a b : Nat) (hle : a ≤ b) (f : Nat → Nat) :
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

theorem sumRangeNat_comm (n m : Nat) (f : Nat → Nat → Nat) :
    sumRangeNat n (fun i => sumRangeNat m (fun j => f i j)) =
      sumRangeNat m (fun j => sumRangeNat n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumRangeNat]
    exact (sumRangeNat_zero m (fun _ => 0) (fun _ _ => rfl)).symm
  | succ k ih =>
    simp only [sumRangeNat, ih, sumRangeNat_add]

theorem sumRangeInt_sub_ofNat (n : Nat) (f g : Nat → Nat) :
    sumRangeInt n (fun i => (f i : Int) - (g i : Int)) =
      (sumRangeNat n f : Int) - (sumRangeNat n g : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeInt, sumRangeNat, ih]
    omega

theorem sumRangeInt_update (n k : Nat) (f f' : Nat → Int)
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

theorem foldl_array_add_eq_sumRangeNat {α : Type} (xs : Array α) (f : α → Nat) (init : Nat) :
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

theorem assignsTypeSum_eq_sumRangeNat (assigns : Array (Array Nat)) (t : Nat) :
    assignsTypeSum assigns t =
      sumRangeNat assigns.size (fun k => if hk : k < assigns.size then ((assigns[k]'hk)[t]?.getD 0) else 0) := by
  simpa [assignsTypeSum] using
    foldl_array_add_eq_sumRangeNat assigns (fun row => row[t]?.getD 0) 0

theorem rowFoldl_eq_manaVecTotal (row : Array Nat) (hrow : ManaVec.Valid row) :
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

theorem assignsTotalSum_eq_sumTypes (assigns : Array (Array Nat))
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

/-! ### 3. `FlowState`, `EdgesPrefix` & `addEdge_struct` -/

theorem flowState_paired (edges0 edges : Array FlowEdge) (flowVal : Nat)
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

theorem flowState_pairEndpoints (edges0 edges : Array FlowEdge) (flowVal : Nat)
    (hfs : FlowState edges0 edges flowVal) (m : Nat) (hm : 2 * m < edges0.size) :
    pairSrc edges m = pairSrc edges0 m ∧ pairTo edges m = pairTo edges0 m := by
  have hsz := hfs.sizeEq
  have hm' : 2 * m < edges.size := by omega
  unfold pairSrc pairTo
  simp only [hm, hm', ↓reduceDIte]
  exact ⟨(hfs.topology (2 * m) hm).1, (hfs.topology (2 * m) hm).2.1⟩

theorem flowState_pairFlow_le (edges0 edges : Array FlowEdge) (flowVal : Nat)
    (hfs : FlowState edges0 edges flowVal) (m : Nat) (hm : 2 * m + 1 < edges0.size) :
    pairFlow edges m ≤ pairCap edges0 m := by
  have hsz := hfs.sizeEq
  have hm' : 2 * m + 1 < edges.size := by omega
  have hm2 : 2 * m < edges0.size := by omega
  have hcap := hfs.capSum m hm
  unfold pairFlow pairCap
  simp only [hm', hm2, ↓reduceDIte]
  omega

theorem flowState_init (edges0 : Array FlowEdge) (hzero : InitZeroFlow edges0) :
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

theorem edgesPrefix_refl (e : Array FlowEdge) : EdgesPrefix e e :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem edgesPrefix_trans {a b c : Array FlowEdge}
    (h1 : EdgesPrefix a b) (h2 : EdgesPrefix b c) : EdgesPrefix a c :=
  ⟨Nat.le_trans h1.sizeLe h2.sizeLe, fun i hi => by
    rw [h2.getEq i (Nat.lt_of_lt_of_le hi h1.sizeLe), h1.getEq i hi]⟩

theorem edgesPrefix_pair {old new : Array FlowEdge} (hpref : EdgesPrefix old new)
    (m : Nat) (hm : 2 * m < old.size) :
    pairSrc new m = pairSrc old m ∧ pairTo new m = pairTo old m ∧ pairCap new m = pairCap old m := by
  have hm' : 2 * m < new.size := Nat.lt_of_lt_of_le hm hpref.sizeLe
  unfold pairSrc pairTo pairCap
  simp [hm, hm', hpref.getEq (2 * m) hm]

theorem addEdge_struct (net : FlowNet) (u v cap : Nat) (cost : Int)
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

/-! ### 4. `sumCapWhere`, `sumFlowWhere` & Sink Saturation -/

theorem sumCapWhere_prefix {old new : Array FlowEdge} (hpref : EdgesPrefix old new)
    (lo hi : Nat) (hhi : 2 * hi ≤ old.size) (P : Nat → Nat → Bool) :
    sumCapWhere new lo hi P = sumCapWhere old lo hi P := by
  unfold sumCapWhere
  apply sumRangeNat_congr
  intro i hi'
  have hm : 2 * (lo + i) < old.size := by omega
  have heq := edgesPrefix_pair hpref (lo + i) hm
  rw [heq.1, heq.2.1, heq.2.2]

theorem sumCapWhere_split (edges : Array FlowEdge) (lo mid hi : Nat)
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

theorem sumFlowWhere_split (edges : Array FlowEdge) (lo mid hi : Nat)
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

theorem sumCapWhere_one (edges : Array FlowEdge) (lo : Nat) (P : Nat → Nat → Bool) :
    sumCapWhere edges lo (lo + 1) P =
      if P (pairSrc edges lo) (pairTo edges lo) then pairCap edges lo else 0 := by
  unfold sumCapWhere
  have h1 : lo + 1 - lo = 1 := by omega
  rw [h1]
  simp [sumRangeNat]

theorem sumCapWhere_zero (edges : Array FlowEdge) (lo hi : Nat) (P : Nat → Nat → Bool)
    (hz : ∀ m, lo ≤ m → m < hi → P (pairSrc edges m) (pairTo edges m) = false) :
    sumCapWhere edges lo hi P = 0 := by
  unfold sumCapWhere
  apply sumRangeNat_zero
  intro i hi'
  have hP := hz (lo + i) (by omega) (by omega)
  simp [hP]

theorem sumFlowWhere_zero (edges : Array FlowEdge) (lo hi : Nat) (P : Nat → Nat → Bool)
    (hz : ∀ m, lo ≤ m → m < hi → P (pairSrc edges m) (pairTo edges m) = false) :
    sumFlowWhere edges lo hi P = 0 := by
  unfold sumFlowWhere
  apply sumRangeNat_zero
  intro i hi'
  have hP := hz (lo + i) (by omega) (by omega)
  simp [hP]

theorem sumFlowWhere_single (edges : Array FlowEdge) (lo hi k : Nat) (P : Nat → Nat → Bool)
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

theorem sumFlowWhere_congr (edges : Array FlowEdge) (lo hi : Nat) (P Q : Nat → Nat → Bool)
    (h : ∀ m, lo ≤ m → m < hi → P (pairSrc edges m) (pairTo edges m) = Q (pairSrc edges m) (pairTo edges m)) :
    sumFlowWhere edges lo hi P = sumFlowWhere edges lo hi Q := by
  unfold sumFlowWhere
  apply sumRangeNat_congr
  intro i hi'
  rw [h (lo + i) (by omega) (by omega)]

theorem sumFlowWhere_disj_or (edges : Array FlowEdge) (lo hi : Nat) (P Q : Nat → Nat → Bool)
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

theorem sumCapWhere_zero_start (edges : Array FlowEdge) (u v : Nat) :
    sumCapWhere edges 0 (edges.size / 2) (fun a b => a == u && b == v) = edgeCapSum edges u v := by
  unfold sumCapWhere edgeCapSum
  simp [Nat.sub_zero, Nat.zero_add]

theorem sumRangeNat_six_fixedNeed (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid) :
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

theorem hybTotal_eq_sumRangeNat (hybrids : Array (Nat × Nat × Nat)) :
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

theorem nodeInFlow_eq_sumFlowWhere (edges : Array FlowEdge) (v : Nat) :
    nodeInFlow edges v = sumFlowWhere edges 0 (edges.size / 2) (fun _ b => b == v) := by
  unfold nodeInFlow sumFlowWhere
  simp [Nat.sub_zero, Nat.zero_add]

theorem nodeOutFlow_eq_sumFlowWhere (edges : Array FlowEdge) (v : Nat) :
    nodeOutFlow edges v = sumFlowWhere edges 0 (edges.size / 2) (fun a _ => a == v) := by
  unfold nodeOutFlow sumFlowWhere
  simp [Nat.sub_zero, Nat.zero_add]

theorem edgeFlow_eq_sumFlowWhere (edges : Array FlowEdge) (u v : Nat) :
    edgeFlow edges u v = sumFlowWhere edges 0 (edges.size / 2) (fun a b => a == u && b == v) := by
  unfold edgeFlow sumFlowWhere
  simp [Nat.sub_zero, Nat.zero_add]

theorem edgeFlow_le_edgeCapSum (edges0 edges : Array FlowEdge) (flowVal : Nat)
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

theorem sink_saturated_edgeFlow (edges0 edges : Array FlowEdge) (totalNeed : Nat)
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

theorem sumFlowWhere_in_range_src (edges : Array FlowEdge) (base n v : Nat) :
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

theorem sumFlowWhere_in_range_to (edges : Array FlowEdge) (u base n : Nat) :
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

end Game
end Mtg.Engine
