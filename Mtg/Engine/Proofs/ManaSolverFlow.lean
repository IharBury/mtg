import Mtg.Engine.Proofs.ManaSolverFlowAugment
import Mtg.Engine.Proofs.ManaSolverFlowSummary

/-!
# Min-Cost Max-Flow Mana Solver Soundness (`Mtg.Engine.Proofs.ManaSolverFlow`)

Non-precompiled Tier-B kernel-checked soundness proof for
`Game.solveSingleUnitFlow` (`solveSingleUnitFlow_sound` and
`solveSingleUnitFlow_fixed_le_of_no_wild`), assembled from parallel shards rooted
on `Mtg.Engine.Game.ManaSolver.FlowNet` (`Mtg.Engine.ManaFlow`):
- `ManaSolverFlowBase`: finite-range sums, paired graph, `FlowState`, `EdgesPrefix`,
  and sink saturation
- `ManaSolverFlowAugment`: augmenting-path conservation and bucket-row extraction
- `ManaSolverFlowBuckets` & `ManaSolverFlowDemands`: stage-by-stage structural lemmas
- `ManaSolverFlowSummary`: `FlowNetSummary` composition across Stages 1–6

Elaborates completely off the `Mtg.Engine.GameCore` → `Mtg.Engine.Game` critical path.
-/

namespace Mtg.Engine
namespace Game

/-! ### 1. Allocation, Coverage & Path-3 Helpers -/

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
  have hsub : ∀ a b c : Nat, a ≤ b + c → a - min a b ≤ c := fun a b c h => by omega
  have h0 : g0 ≤ need := Nat.min_le_left _ _
  have h1 : g1 ≤ n1 := Nat.min_le_left _ _
  have h2 : g2 ≤ n2 := Nat.min_le_left _ _
  have h3 : g3 ≤ n3 := Nat.min_le_left _ _
  have h4 : g4 ≤ n4 := Nat.min_le_left _ _
  have hn1 : n1 ≤ r1 + r2 + r3 + r4 + r5 := hsub need r0 _ (by omega)
  have hn2 : n2 ≤ r2 + r3 + r4 + r5 := hsub n1 r1 _ (by omega)
  have hn3 : n3 ≤ r3 + r4 + r5 := hsub n2 r2 _ (by omega)
  have hn4 : n4 ≤ r4 + r5 := hsub n3 r3 _ (by omega)
  have hn5 : n5 ≤ r5 := hsub n4 r4 r5 hn4
  have h5 : g5 = n5 := Nat.min_eq_left hn5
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

private theorem zeroAssigns_props (n : Nat) :
    let z := Array.replicate n (Array.replicate 6 0)
    z.size = n ∧
    (∀ k (hk : k < n), ManaVec.Valid (z[k]'(by simp [z, hk]))) ∧
    (∀ k (hk : k < n) (hrow : ManaVec.Valid (z[k]'(by simp [z, hk]))),
      manaVecTotal (z[k]'(by simp [z, hk])) hrow = 0) ∧
    (∀ k (hk : k < n) (t : Nat) (ht : t < 6) (hrow : ManaVec.Valid (z[k]'(by simp [z, hk]))),
      (z[k]'(by simp [z, hk]))[t]'(by rw [hrow]; exact ht) = 0) := by
  refine ⟨by simp, fun k hk => by simp [ManaVec.Valid], fun k hk hrow => ?_, fun k hk t ht hrow => ?_⟩
  · simp only [manaVecTotal, Array.getElem_replicate]
  · simp only [Array.getElem_replicate]

private theorem path3_entry_eq
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed totalNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {netInit netFinal : FlowNet} {bte : Array (Array (Option Nat))}
    (hsum : FlowNetSummary basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed totalNeed anyColor wildMask netInit bte)
    (hfs : FlowState netInit.edges netFinal.edges totalNeed)
    {hbte : bte.size = buckets.size}
    {hbteFinal : ∀ j (hj : j < bte.size),
      (bte[j]'hj).size = 6 ∧
      ∀ t (ht : t < (bte[j]'hj).size), ∀ eIdx, (bte[j]'hj)[t]'ht = some eIdx →
        eIdx < netFinal.edges.size}
    {outAssigns : Array (Array Nat)}
    (hExt : ExtractAssignsSpec buckets bte netFinal.edges hbte hbteFinal 0 #[] outAssigns)
    (k : Nat) (hk : k < buckets.size) (t : Nat) (ht : t < 6)
    (hrow : ManaVec.Valid (outAssigns[k]'(by rw [hExt.sizeEq]; exact hk))) :
    (outAssigns[k]'(by rw [hExt.sizeEq]; exact hk))[t]'(by rw [hrow]; exact ht) =
      edgeFlow netFinal.edges (8 + k) (2 + t) ∧
    (0 < (outAssigns[k]'(by rw [hExt.sizeEq]; exact hk))[t]'(by rw [hrow]; exact ht) →
      (((buckets[k]'hk).mask >>> t) &&& 1) = 1) := by
  have hSzEq := hfs.sizeEq
  have hev0 := hsum.paired.evenSize
  have hrowSpec := hExt.rowSpec k hk (Nat.zero_le k)
  have hget := hrowSpec.getEq t ht
  obtain ⟨bRow, hbRowEq, hbRowSz, hbRowT⟩ := hsum.bteSpec k hk
  have hkBte : k < bte.size := by rw [hbte]; exact hk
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
    have hvalEq : (outAssigns[k]'(by rw [hExt.sizeEq]; exact hk))[t]'(by rw [hrow]; exact ht) =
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
    have hval0 : (outAssigns[k]'(by rw [hExt.sizeEq]; exact hk))[t]'(by rw [hrow]; exact ht) = 0 := by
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

private theorem path3_bucket_cap
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed totalNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {netInit netFinal : FlowNet} {bte : Array (Array (Option Nat))}
    (hsum : FlowNetSummary basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed totalNeed anyColor wildMask netInit bte)
    (hfs : FlowState netInit.edges netFinal.edges totalNeed)
    {outAssigns : Array (Array Nat)} (hOutSz : outAssigns.size = buckets.size)
    (hEntry : ∀ k (hk : k < buckets.size) t (ht : t < 6)
      (hrow : ManaVec.Valid (outAssigns[k]'(by omega))),
      (outAssigns[k]'(by omega))[t]'(by rw [hrow]; exact ht) =
        edgeFlow netFinal.edges (8 + k) (2 + t))
    (k : Nat) (hk : k < buckets.size) (hrow : ManaVec.Valid (outAssigns[k]'(by omega))) :
    manaVecTotal (outAssigns[k]'(by omega)) hrow ≤ (buckets[k]'hk).cap := by
  have hSzEq := hfs.sizeEq
  have hev0 := hsum.paired.evenSize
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
    rw [← hEntry k hk 0 (by decide) hrow, ← hEntry k hk 1 (by decide) hrow,
        ← hEntry k hk 2 (by decide) hrow, ← hEntry k hk 3 (by decide) hrow,
        ← hEntry k hk 4 (by decide) hrow, ← hEntry k hk 5 (by decide) hrow]
    unfold manaVecTotal
    omega
  omega

private theorem path3_typeSum_eq
    {buckets : Array SingleBucket} {netFinal : FlowNet}
    {outAssigns : Array (Array Nat)} (hOutSz : outAssigns.size = buckets.size)
    (hRowsValid : ∀ k (hk : k < buckets.size), ManaVec.Valid (outAssigns[k]'(by omega)))
    (hEntry : ∀ k (hk : k < buckets.size) t (ht : t < 6)
      (hrow : ManaVec.Valid (outAssigns[k]'(by omega))),
      (outAssigns[k]'(by omega))[t]'(by rw [hrow]; exact ht) =
        edgeFlow netFinal.edges (8 + k) (2 + t))
    (t : Nat) (ht : t < 6) :
    assignsTypeSum outAssigns t =
      sumRangeNat buckets.size (fun k => edgeFlow netFinal.edges (8 + k) (2 + t)) := by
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
  exact hEntry k hk t ht hrow

private theorem path3_wild_ok
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed totalNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {netInit netFinal : FlowNet} {bte : Array (Array (Option Nat))}
    (hsum : FlowNetSummary basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed totalNeed anyColor wildMask netInit bte)
    (hfs : FlowState netInit.edges netFinal.edges totalNeed)
    (s : Fin 6) (d : Fin 5) (hpos : 0 < edgeFlow netFinal.edges (2 + s.val) (2 + d.val)) :
    anyColor = true ∨ (s.val < 5 ∧ ((wildMask >>> s.val) &&& 1) = 1) := by
  have hSzEq := hfs.sizeEq
  have hev0 := hsum.paired.evenSize
  exact Classical.byContradiction fun hnot => by
    have hzero : edgeFlow netFinal.edges (2 + s.val) (2 + d.val) = 0 := by
      rw [edgeFlow_eq_sumFlowWhere]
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

private theorem path3_hyb_cov
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed totalNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {netInit netFinal : FlowNet} {bte : Array (Array (Option Nat))}
    (hsum : FlowNetSummary basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed totalNeed anyColor wildMask netInit bte)
    (hfs : FlowState netInit.edges netFinal.edges totalNeed)
    (hsatAll : ∀ u, edgeFlow netFinal.edges u 1 = edgeCapSum netInit.edges u 1)
    (j : Fin hybrids.size) :
    edgeFlow netFinal.edges (2 + (hybrids[j.val]'j.isLt).1) (8 + buckets.size + j.val) +
      (if (hybrids[j.val]'j.isLt).1 == (hybrids[j.val]'j.isLt).2.1 then 0
       else edgeFlow netFinal.edges (2 + (hybrids[j.val]'j.isLt).2.1) (8 + buckets.size + j.val)) =
      (hybrids[j.val]'j.isLt).2.2 := by
  have hSzEq := hfs.sizeEq
  have hev0 := hsum.paired.evenSize
  let hybBase := 8 + buckets.size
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
  have hinEq : nodeInFlow netFinal.edges (hybBase + j.val) =
      edgeFlow netFinal.edges (2 + (hybrids[j.val]'j.isLt).1) (hybBase + j.val) +
      (if (hybrids[j.val]'j.isLt).1 == (hybrids[j.val]'j.isLt).2.1 then 0
       else edgeFlow netFinal.edges (2 + (hybrids[j.val]'j.isLt).2.1) (hybBase + j.val)) := by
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
      · intro m _ _
        by_cases h1 : pairSrc netFinal.edges m = 2 + (hybrids[j.val]'j.isLt).1
        · have hne : (pairSrc netFinal.edges m == 2 + (hybrids[j.val]'j.isLt).2.1) = false := by
            simp [h1]; omega
          simp [hne]
        · have hne : (pairSrc netFinal.edges m == 2 + (hybrids[j.val]'j.isLt).1) = false := by
            simp [h1]
          simp [hne]
  dsimp only [hybBase] at hbal houtEq hinEq
  omega

private theorem path3_gen_cov
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed totalNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {netInit netFinal : FlowNet} {bte : Array (Array (Option Nat))}
    (hsum : FlowNetSummary basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed totalNeed anyColor wildMask netInit bte)
    (hfs : FlowState netInit.edges netFinal.edges totalNeed)
    (hsatAll : ∀ u, edgeFlow netFinal.edges u 1 = edgeCapSum netInit.edges u 1) :
    let genNode := 8 + buckets.size + hybrids.size
    let gen (t : Fin 6) : Nat :=
      if genericNeed > 0 then edgeFlow netFinal.edges (2 + t.val) genNode else 0
    gen ⟨0, by decide⟩ + gen ⟨1, by decide⟩ + gen ⟨2, by decide⟩ +
      gen ⟨3, by decide⟩ + gen ⟨4, by decide⟩ + gen ⟨5, by decide⟩ = genericNeed := by
  have hSzEq := hfs.sizeEq
  have hev0 := hsum.paired.evenSize
  dsimp only
  let genNode := 8 + buckets.size + hybrids.size
  by_cases hpos : genericNeed > 0
  · simp only [hpos, ↓reduceIte]
    have hdiv := hfs.divEq genNode
    unfold nodeDiv at hdiv
    simp only [show genNode ≠ 0 by dsimp [genNode]; omega,
      show genNode ≠ 1 by dsimp [genNode]; omega, ↓reduceIte] at hdiv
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
    dsimp only [genNode] at hbal houtEq hinEq
    omega
  · have hg0 : genericNeed = 0 := by omega
    simp [hg0]

private theorem path3_kirch
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed totalNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {netInit netFinal : FlowNet} {bte : Array (Array (Option Nat))}
    (hsum : FlowNetSummary basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed totalNeed anyColor wildMask netInit bte)
    (hfs : FlowState netInit.edges netFinal.edges totalNeed)
    (hsatAll : ∀ u, edgeFlow netFinal.edges u 1 = edgeCapSum netInit.edges u 1)
    {outAssigns : Array (Array Nat)}
    (hTypeSumEq : ∀ t, t < 6 →
      assignsTypeSum outAssigns t =
        sumRangeNat buckets.size (fun k => edgeFlow netFinal.edges (8 + k) (2 + t)))
    (t : Fin 6) :
    let hybBase := 8 + buckets.size
    let genNode := hybBase + hybrids.size
    let wild (s : Fin 6) (d : Fin 5) : Nat := edgeFlow netFinal.edges (2 + s.val) (2 + d.val)
    let hybA (j : Fin hybrids.size) : Nat :=
      edgeFlow netFinal.edges (2 + (hybrids[j.val]'j.isLt).1) (hybBase + j.val)
    let hybB (j : Fin hybrids.size) : Nat :=
      if (hybrids[j.val]'j.isLt).1 == (hybrids[j.val]'j.isLt).2.1 then 0
      else edgeFlow netFinal.edges (2 + (hybrids[j.val]'j.isLt).2.1) (hybBase + j.val)
    let gen (u : Fin 6) : Nat :=
      if genericNeed > 0 then edgeFlow netFinal.edges (2 + u.val) genNode else 0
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
  have hSzEq := hfs.sizeEq
  have hev0 := hsum.paired.evenSize
  dsimp only
  let hybBase := 8 + buckets.size
  let genNode := hybBase + hybrids.size
  let wild (s : Fin 6) (d : Fin 5) : Nat := edgeFlow netFinal.edges (2 + s.val) (2 + d.val)
  let hybA (j : Fin hybrids.size) : Nat :=
    edgeFlow netFinal.edges (2 + (hybrids[j.val]'j.isLt).1) (hybBase + j.val)
  let hybB (j : Fin hybrids.size) : Nat :=
    if (hybrids[j.val]'j.isLt).1 == (hybrids[j.val]'j.isLt).2.1 then 0
    else edgeFlow netFinal.edges (2 + (hybrids[j.val]'j.isLt).2.1) (hybBase + j.val)
  let gen (u : Fin 6) : Nat :=
    if genericNeed > 0 then edgeFlow netFinal.edges (2 + u.val) genNode else 0
  have hdiv := hfs.divEq (2 + t.val)
  unfold nodeDiv at hdiv
  simp only [show 2 + t.val ≠ 0 by omega, show 2 + t.val ≠ 1 by omega, ↓reduceIte] at hdiv
  have hbal : nodeOutFlow netFinal.edges (2 + t.val) = nodeInFlow netFinal.edges (2 + t.val) := by omega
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
    · intro m _ _; simp; omega
    · intro m _ _; simp; omega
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
    · intro m _ _; simp; omega
    · intro m _ _; simp; omega
    · intro m _ _; simp; omega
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
  dsimp only [wild, hybA, hybB, gen, genNode, hybBase] at hbal
  omega

/-! ### 2. Main Soundness Theorem (`solveSingleUnitFlow_sound`) & Corollary -/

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
  split at hsol
  · -- Path 1: totalNeed = 0
    rename_i htot0
    have htotEq : manaVecTotal fixedNeed hfixed +
        hybrids.foldl (fun acc (_, _, c) => acc + c) 0 + genericNeed = 0 := beq_iff_eq.mp htot0
    cases hsol
    have hza := zeroAssigns_props buckets.size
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
    refine ⟨hza.1, fun k hk _ => hza.2.1 k hk,
      fun k hk _ hrow => by rw [hza.2.2.1 k hk hrow]; exact Nat.zero_le _,
      fun k hk _ t ht hrow hpos => by rw [hza.2.2.2 k hk t ht hrow] at hpos; omega,
      by omega, by rw [hfixAll0 5 (by decide)]; exact Nat.zero_le _,
      ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        fun _ _ h => by dsimp only at h; omega, fun j => by simp [hhybAll0 j.val j.isLt],
        by dsimp only; omega, fun t => ?_⟩⟩
    have hs0 : sumRangeNat hybrids.size (fun j =>
        if hj : j < hybrids.size then
          (if (hybrids[j]'hj).1 = t.val then 0 else 0) +
          (if (hybrids[j]'hj).2.1 = t.val then 0 else 0)
        else 0) = 0 :=
      sumRangeNat_zero _ _ (fun j _ => by split <;> simp)
    rw [hfixAll0 t.val t.isLt, hs0]
    exact Nat.zero_le _
  · split at hsol
    · cases hsol
    · split at hsol
      · -- Path 2: hybrids empty, basePoolVec ≥ fixedNeed, manaVecTotal basePoolVec ≥ totalNeed
        rename_i _ _ hfast
        cases hsol
        have hza := zeroAssigns_props buckets.size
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
        obtain ⟨gen, hg0, hg1, hg2, hg3, hg4, hg5, hgenSum⟩ :=
          exists_alloc6 _ _ _ _ _ _ genericNeed hremSum
        refine ⟨hza.1, fun k hk _ => hza.2.1 k hk,
          fun k hk _ hrow => by rw [hza.2.2.1 k hk hrow]; exact Nat.zero_le _,
          fun k hk _ t ht hrow hpos => by rw [hza.2.2.2 k hk t ht hrow] at hpos; omega,
          by omega, by omega,
          ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, gen,
            fun _ _ h => by dsimp only at h; omega, fun j => by have := j.isLt; omega, hgenSum, fun t => ?_⟩⟩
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
          have hbteFinal : ∀ j (hj : j < bte.size),
              (bte[j]'hj).size = 6 ∧
              ∀ t (ht : t < (bte[j]'hj).size), ∀ eIdx, (bte[j]'hj)[t]'ht = some eIdx →
                eIdx < netFinal.edges.size := fun j hj =>
            ⟨(hInit.2.2.2 j hj).1, fun t ht eIdx heq => by
              rw [hfs.sizeEq]; exact (hInit.2.2.2 j hj).2 t ht eIdx heq⟩
          have hExt := extractBucketAssignsLoop_spec buckets bte netFinal.edges hInit.2.2.1 hbteFinal
            0 (Nat.zero_le _) #[] rfl
          let outAssigns := extractBucketAssignsLoop buckets bte netFinal.edges hInit.2.2.1 hbteFinal 0 #[]
          have hOutSz : outAssigns.size = buckets.size := hExt.sizeEq
          have hRowsValid : ∀ k (hk : k < buckets.size), ManaVec.Valid (outAssigns[k]'(by omega)) :=
            fun k hk => (hExt.rowSpec k hk (Nat.zero_le k)).sizeEq
          have hEntry := fun k hk t ht hrow => path3_entry_eq hsum hfs hExt k hk t ht hrow
          have hBucketCap := fun k hk hrow =>
            path3_bucket_cap hsum hfs hOutSz (fun k hk t ht hr => (hEntry k hk t ht hr).1) k hk hrow
          have hTypeSumEq := fun t ht =>
            path3_typeSum_eq hOutSz hRowsValid (fun k hk t ht hr => (hEntry k hk t ht hr).1) t ht
          have hsatAll := fun u => sink_saturated_edgeFlow netInit.edges netFinal.edges totalNeed
            hsum.paired hfs (fun m hm => (hsum.noSrcSinkBad m hm).2) hsum.sinkCapTotal u
          let hybBase := 8 + buckets.size
          let genNode := hybBase + hybrids.size
          let wild (s : Fin 6) (d : Fin 5) : Nat := edgeFlow netFinal.edges (2 + s.val) (2 + d.val)
          let hybA (j : Fin hybrids.size) : Nat :=
            edgeFlow netFinal.edges (2 + (hybrids[j.val]'j.isLt).1) (hybBase + j.val)
          let hybB (j : Fin hybrids.size) : Nat :=
            if (hybrids[j.val]'j.isLt).1 == (hybrids[j.val]'j.isLt).2.1 then 0
            else edgeFlow netFinal.edges (2 + (hybrids[j.val]'j.isLt).2.1) (hybBase + j.val)
          let gen (t : Fin 6) : Nat :=
            if genericNeed > 0 then edgeFlow netFinal.edges (2 + t.val) genNode else 0
          have hwildOk := fun s d hpos => path3_wild_ok hsum hfs s d hpos
          have hhybCov := fun j => path3_hyb_cov hsum hfs hsatAll j
          have hgenCov := path3_gen_cov hsum hfs hsatAll
          have hkirch := fun t => path3_kirch hsum hfs hsatAll hTypeSumEq t
          have htotCov := total_coverage_of_routing basePoolVec hpool fixedNeed hfixed hybrids hhyb
            genericNeed outAssigns (fun k hk => hRowsValid k (by omega)) wild hybA hybB gen
            hhybCov hgenCov hkirch
          have hcolorless : fixedNeed[5]'(by rw [hfixed]; decide) ≤
              basePoolVec[5]'(by rw [hpool]; decide) + assignsTypeSum outAssigns 5 := by
            have hk5 := hkirch ⟨5, by decide⟩
            simp only [show ¬((5 : Nat) < 5) by decide, ↓reduceDIte] at hk5
            omega
          exact ⟨hOutSz, fun k hk _ => hRowsValid k hk, fun k hk _ hrow => hBucketCap k hk hrow,
            fun k hk _ t ht hrow hpos => (hEntry k hk t ht hrow).2 hpos,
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
