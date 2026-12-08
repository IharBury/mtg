import Mtg.Engine.Proofs.ManaSolverFlowBuckets
import Mtg.Engine.Proofs.ManaSolverFlowDemands

/-!
# Mana Solver Flow Composed Network Summary (`Mtg.Engine.Proofs.ManaSolverFlowSummary`)

Composes Stages 1–6 of `buildSingleUnitFlowNet` into `FlowNetSummary` via an
explicit stage-decomposition record (`FlowNetStages`) and focused per-field
helper theorems so Lean elaborates the network characterization concurrently.
-/

namespace Mtg.Engine
namespace Game

/-! ### 1. Summary & Stage-Decomposition Records -/

structure FlowNetSummary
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

/-- Stage-boundary decomposition of `buildSingleUnitFlowNet` already transported to `net.edges`. -/
private structure FlowNetStages
    (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (buckets : Array SingleBucket)
    (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid)
    (hybrids : Array (Nat × Nat × Nat))
    (genericNeed : Nat) (anyColor : Bool) (wildMask : Nat)
    (p1 p2 p3 p4 p5 : Nat)
    (net : FlowNet) (bte : Array (Array (Option Nat))) : Prop where
  paired : PairedGraph net.edges
  zeroInit : InitZeroFlow net.edges
  bteSize : bte.size = buckets.size
  hle12 : p1 ≤ p2
  hle23 : p2 ≤ p3
  hle34 : p3 ≤ p4
  hle45 : p4 ≤ p5
  hle56 : p5 ≤ net.edges.size / 2
  cls1 : ∀ m, m < p1 →
    pairSrc net.edges m = 0 ∧ 2 ≤ pairTo net.edges m ∧ pairTo net.edges m < 8
  cls2 : ∀ m, p1 ≤ m → m < p2 →
    ∃ (j : Nat), j < buckets.size ∧
      ((pairSrc net.edges m = 0 ∧ pairTo net.edges m = 8 + j) ∨
       (pairSrc net.edges m = 8 + j ∧ 2 ≤ pairTo net.edges m ∧ pairTo net.edges m < 8))
  cls3 : ∀ m, p2 ≤ m → m < p3 →
    2 ≤ pairSrc net.edges m ∧ pairSrc net.edges m < 8 ∧
    2 ≤ pairTo net.edges m ∧ pairTo net.edges m < 7 ∧
    (anyColor = true ∨ (pairSrc net.edges m - 2 < 5 ∧
      ((wildMask >>> (pairSrc net.edges m - 2)) &&& 1) = 1))
  cls4 : ∀ m, p3 ≤ m → m < p4 →
    2 ≤ pairSrc net.edges m ∧ pairSrc net.edges m < 8 ∧ pairTo net.edges m = 1
  cls5 : ∀ m, p4 ≤ m → m < p5 →
    ∃ (r : Nat) (hr : r < hybrids.size),
      (pairSrc net.edges m = 2 + (hybrids[r]'hr).1 ∧ pairTo net.edges m = 8 + buckets.size + r) ∨
      (pairSrc net.edges m = 2 + (hybrids[r]'hr).2.1 ∧ pairTo net.edges m = 8 + buckets.size + r) ∨
      (pairSrc net.edges m = 8 + buckets.size + r ∧ pairTo net.edges m = 1)
  cls6 : ∀ m, p5 ≤ m → m < net.edges.size / 2 →
    genericNeed > 0 ∧
    ((2 ≤ pairSrc net.edges m ∧ pairSrc net.edges m < 8 ∧
        pairTo net.edges m = 8 + buckets.size + hybrids.size) ∨
     (pairSrc net.edges m = 8 + buckets.size + hybrids.size ∧ pairTo net.edges m = 1))
  poolCapStage1 : ∀ t (ht : t < 6),
    sumCapWhere net.edges 0 p1 (fun u v => u == 0 && v == 2 + t) =
      basePoolVec[t]'(by rw [hpool]; exact ht)
  bucketInCapStage2 : ∀ k (hk : k < buckets.size),
    sumCapWhere net.edges p1 p2 (fun _ v => v == 8 + k) = (buckets[k]'hk).cap
  bteStage2 : ∀ k (hk : k < buckets.size),
    ∃ row, bte[k]? = some row ∧ row.size = 6 ∧
      ∀ t, t < 6 →
        if (buckets[k]'hk).cap > 0 ∧ (((buckets[k]'hk).mask >>> t) &&& 1) == 1 then
          ∃ eIdx, row[t]? = some (some eIdx) ∧ eIdx % 2 = 0 ∧
            p1 ≤ eIdx / 2 ∧ eIdx / 2 < p2 ∧
            pairSrc net.edges (eIdx / 2) = 8 + k ∧
            pairTo net.edges (eIdx / 2) = 2 + t ∧
            pairCap net.edges (eIdx / 2) = (buckets[k]'hk).cap ∧
            (∀ m, p1 ≤ m → m < p2 →
              pairSrc net.edges m = 8 + k → pairTo net.edges m = 2 + t → m = eIdx / 2)
        else
          row[t]? = some none ∧
          (∀ m, p1 ≤ m → m < p2 →
            pairSrc net.edges m = 8 + k → pairTo net.edges m ≠ 2 + t)
  fixedCapStage4 : ∀ t (ht : t < 6),
    sumCapWhere net.edges p3 p4 (fun u v => u == 2 + t && v == 1) =
      fixedNeed[t]'(by rw [hfixed]; exact ht)
  fixedSinkStage4 :
    sumCapWhere net.edges p3 p4 (fun _ v => v == 1) = manaVecTotal fixedNeed hfixed
  hybOutCapStage5 : ∀ j (hj : j < hybrids.size),
    sumCapWhere net.edges p4 p5 (fun u v => u == 8 + buckets.size + j && v == 1) =
      (hybrids[j]'hj).2.2
  hybSinkStage5 :
    sumCapWhere net.edges p4 p5 (fun _ v => v == 1) =
      hybrids.foldl (fun acc (_, _, c) => acc + c) 0
  genOutCapStage6 :
    sumCapWhere net.edges p5 (net.edges.size / 2)
      (fun u v => u == 8 + buckets.size + hybrids.size && v == 1) = genericNeed
  genSinkStage6 :
    sumCapWhere net.edges p5 (net.edges.size / 2) (fun _ v => v == 1) = genericNeed

/-! ### 2. Stage-Decomposition Construction -/

private theorem buildSingleUnitFlowNet_stages
    (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (buckets : Array SingleBucket)
    (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid)
    (hybrids : Array (Nat × Nat × Nat)) (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    (genericNeed : Nat) (anyColor : Bool) (wildMask : Nat) :
    let totalNeed := manaVecTotal fixedNeed hfixed +
      hybrids.foldl (fun acc (_, _, c) => acc + c) 0 + genericNeed
    let res := buildSingleUnitFlowNet basePoolVec hpool buckets fixedNeed hfixed hybrids hhyb
      genericNeed totalNeed anyColor wildMask
    ∃ p1 p2 p3 p4 p5,
      FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
        genericNeed anyColor wildMask p1 p2 p3 p4 p5 res.1 res.2 := by
  dsimp only
  let totalNeed := manaVecTotal fixedNeed hfixed +
    hybrids.foldl (fun acc (_, _, c) => acc + c) 0 + genericNeed
  let hybBase : Nat := 8 + buckets.size
  let genNode : Nat := hybBase + hybrids.size
  let numNodes : Nat := if genericNeed > 0 then genNode + 1 else genNode
  let net0 := FlowNet.empty numNodes
  have hp0 : PairedGraph net0.edges :=
    ⟨by simp [net0, FlowNet.empty], fun _ hm => by simp [net0, FlowNet.empty] at hm⟩
  have hz0 : InitZeroFlow net0.edges := fun _ hm => by simp [net0, FlowNet.empty] at hm
  have h8_0 : 8 ≤ net0.numNodes := by
    dsimp [net0, FlowNet.empty, numNodes, genNode, hybBase]; split <;> omega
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
  let p1 := net1.edges.size / 2
  let p2 := net2.edges.size / 2
  let p3 := net3.edges.size / 2
  let p4 := net4.edges.size / 2
  let p5 := net5.edges.size / 2
  refine ⟨p1, p2, p3, p4, p5, ?_⟩
  change FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
    genericNeed anyColor wildMask p1 p2 p3 p4 p5 net6 bte
  refine ⟨h6.2.1, h6.2.2.1, h2.2.2.2.1,
    by have : net1.edges.size ≤ net2.edges.size := h2.1.sizeLe; omega,
    by have : net2.edges.size ≤ net3.edges.size := h3.1.sizeLe; omega,
    by have : net3.edges.size ≤ net4.edges.size := h4.1.sizeLe; omega,
    by have : net4.edges.size ≤ net5.edges.size := h5.1.sizeLe; omega,
    by have : net5.edges.size ≤ net6.edges.size := h6.1.sizeLe; omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    have hpe := edgesPrefix_pair hp16 m (by omega)
    have hs := h1.2.2.2.1 m (by simp [hn0]) hm
    dsimp only [net1] at hpe
    rw [hpe.1, hpe.2.1]; exact ⟨hs.1, by omega, hs.2.2⟩
  · intro m hlo hhi
    have hpe := edgesPrefix_pair hp26 m (by omega)
    obtain ⟨j, hj, _, hc⟩ := h2.2.2.2.2.1 m hlo hhi
    rw [hpe.1, hpe.2.1]
    rcases hc with ⟨hs, ht⟩ | ⟨hs, ht1, ht2, _, _⟩
    · exact ⟨j, hj, Or.inl ⟨hs, ht⟩⟩
    · exact ⟨j, hj, Or.inr ⟨hs, ht1, ht2⟩⟩
  · intro m hlo hhi
    have hpe := edgesPrefix_pair hp36 m (by omega)
    have hs := h3.2.2.2 m hlo hhi
    rw [hpe.1, hpe.2.1]; exact hs
  · intro m hlo hhi
    have hpe := edgesPrefix_pair hp46 m (by omega)
    have hs := h4.2.2.2.1 m hlo hhi
    dsimp only [net4] at hpe
    rw [hpe.1, hpe.2.1]; exact ⟨by omega, hs.2.1, hs.2.2⟩
  · intro m hlo hhi
    have hpe := edgesPrefix_pair hp56 m (by omega)
    obtain ⟨r, hr, _, hc⟩ := h5.2.2.2.1 m hlo hhi
    rw [hpe.1, hpe.2.1]; exact ⟨r, hr, hc⟩
  · exact h6.2.2.2.1
  · intro t ht
    rw [sumCapWhere_prefix hp16 0 p1 (by omega)]
    have h1t := h1.2.2.2.2 t ht
    simp only [hn0, Nat.zero_div, Nat.sub_zero, Nat.zero_add, Nat.zero_le, ↓reduceIte] at h1t
    simpa [sumCapWhere, Nat.sub_zero, Nat.zero_add] using h1t
  · intro k hk
    rw [sumCapWhere_prefix hp26 p1 p2 (by omega)]
    simpa using h2.2.2.2.2.2.1 k hk
  · intro k hk
    obtain ⟨row, hrowEq, hrowSz, hrowT⟩ := h2.2.2.2.2.2.2.2 k hk (Nat.zero_le k)
    refine ⟨row, hrowEq, hrowSz, fun t ht => ?_⟩
    have htSpec := hrowT t ht
    by_cases hcond : (buckets[k]'hk).cap > 0 ∧ (((buckets[k]'hk).mask >>> t) &&& 1) == 1
    · simp only [hcond] at htSpec ⊢
      obtain ⟨eIdx, hopt, heven, hlo, hhi, hsr, hto, hcp, huniq⟩ := htSpec
      have hlt2 : eIdx / 2 < net2.edges.size / 2 := hhi
      have hpe := edgesPrefix_pair hp26 (eIdx / 2) (by omega)
      refine ⟨eIdx, hopt, heven, hlo, hhi, hpe.1.trans hsr, hpe.2.1.trans hto, hpe.2.2.trans hcp, ?_⟩
      intro m hmLo hmHi hsrcM htoM
      have hpeM := edgesPrefix_pair hp26 m (by omega)
      exact huniq m hmLo hmHi (hpeM.1.symm.trans hsrcM) (hpeM.2.1.symm.trans htoM)
    · simp only [hcond] at htSpec ⊢
      refine ⟨htSpec.1, fun m hmLo hmHi hsrcM htoM => ?_⟩
      have hpeM := edgesPrefix_pair hp26 m (by omega)
      exact htSpec.2 m hmLo hmHi (hpeM.1.symm.trans hsrcM) (hpeM.2.1.symm.trans htoM)
  · intro t ht
    rw [sumCapWhere_prefix hp46 p3 p4 (by omega)]
    simpa using h4.2.2.2.2.1 t ht
  · rw [sumCapWhere_prefix hp46 p3 p4 (by omega), h4.2.2.2.2.2, sumRangeNat_six_fixedNeed]
  · intro j hj
    rw [sumCapWhere_prefix hp56 p4 p5 (by omega)]
    simpa using h5.2.2.2.2.1 j hj
  · rw [sumCapWhere_prefix hp56 p4 p5 (by omega), h5.2.2.2.2.2, Nat.sub_zero, hybTotal_eq_sumRangeNat]
  · exact h6.2.2.2.2.1
  · exact h6.2.2.2.2.2

/-! ### 3. Per-Field Summary Helpers (Elaborated Concurrently) -/

private theorem stages_split6
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte)
    (P : Nat → Nat → Bool) :
    sumCapWhere net.edges 0 (net.edges.size / 2) P =
      sumCapWhere net.edges 0 p1 P + sumCapWhere net.edges p1 p2 P +
      sumCapWhere net.edges p2 p3 P + sumCapWhere net.edges p3 p4 P +
      sumCapWhere net.edges p4 p5 P + sumCapWhere net.edges p5 (net.edges.size / 2) P := by
  have := S.hle12; have := S.hle23; have := S.hle34; have := S.hle45; have := S.hle56
  rw [sumCapWhere_split net.edges 0 p5 (net.edges.size / 2) (by omega) S.hle56,
      sumCapWhere_split net.edges 0 p4 p5 (by omega) S.hle45,
      sumCapWhere_split net.edges 0 p3 p4 (by omega) S.hle34,
      sumCapWhere_split net.edges 0 p2 p3 (by omega) S.hle23,
      sumCapWhere_split net.edges 0 p1 p2 (Nat.zero_le _) S.hle12]

private theorem stages_noSrcSinkBad
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)} (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte) :
    ∀ m, m < net.edges.size / 2 → pairTo net.edges m ≠ 0 ∧ pairSrc net.edges m ≠ 1 := by
  intro m hm
  by_cases h_1 : m < p1
  · have := S.cls1 m h_1; omega
  · by_cases h_2 : m < p2
    · obtain ⟨j, _, hc⟩ := S.cls2 m (by omega) h_2
      rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · by_cases h_3 : m < p3
      · have := S.cls3 m (by omega) h_3; omega
      · by_cases h_4 : m < p4
        · have := S.cls4 m (by omega) h_4; omega
        · by_cases h_5 : m < p5
          · obtain ⟨r, hr, hc⟩ := S.cls5 m (by omega) h_5
            have hab := hhyb (hybrids[r]'hr) (Array.getElem_mem hr)
            rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · obtain ⟨_, hc⟩ := S.cls6 m (by omega) hm
            rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega

private theorem stages_sinkCapTotal
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte) :
    sumCapWhere net.edges 0 (net.edges.size / 2) (fun _ v => v == 1) =
      manaVecTotal fixedNeed hfixed + hybrids.foldl (fun acc (_, _, c) => acc + c) 0 + genericNeed := by
  rw [stages_split6 S (fun _ v => v == 1)]
  have hs1 : sumCapWhere net.edges 0 p1 (fun _ v => v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m _ hhi => by have := S.cls1 m hhi; simp; omega)
  have hs2 : sumCapWhere net.edges p1 p2 (fun _ v => v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
      obtain ⟨j, _, hc⟩ := S.cls2 m hlo hhi
      rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> (simp; omega))
  have hs3 : sumCapWhere net.edges p2 p3 (fun _ v => v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := S.cls3 m hlo hhi; simp; omega)
  rw [hs1, hs2, hs3, S.fixedSinkStage4, S.hybSinkStage5, S.genSinkStage6]
  omega

private theorem stages_poolCap
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte) :
    ∀ t (ht : t < 6), edgeCapSum net.edges 0 (2 + t) = basePoolVec[t]'(by rw [hpool]; exact ht) := by
  intro t ht
  rw [← sumCapWhere_zero_start, stages_split6 S]
  have hs2 : sumCapWhere net.edges p1 p2 (fun u v => u == 0 && v == 2 + t) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
      obtain ⟨j, _, hc⟩ := S.cls2 m hlo hhi
      rcases hc with ⟨hs, ht'⟩ | ⟨hs, _, _⟩
      · simp [hs, ht']; omega
      · simp [hs])
  have hs3 : sumCapWhere net.edges p2 p3 (fun u v => u == 0 && v == 2 + t) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := S.cls3 m hlo hhi; simp; omega)
  have hs4 : sumCapWhere net.edges p3 p4 (fun u v => u == 0 && v == 2 + t) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := S.cls4 m hlo hhi; simp; omega)
  have hs5 : sumCapWhere net.edges p4 p5 (fun u v => u == 0 && v == 2 + t) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
      obtain ⟨r, _, hc⟩ := S.cls5 m hlo hhi
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (simp; omega))
  have hs6 : sumCapWhere net.edges p5 (net.edges.size / 2) (fun u v => u == 0 && v == 2 + t) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
      obtain ⟨_, hc⟩ := S.cls6 m hlo hhi
      rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> (simp; omega))
  rw [S.poolCapStage1 t ht, hs2, hs3, hs4, hs5, hs6]; omega

private theorem stages_bucketInCap
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte) :
    ∀ k (hk : k < buckets.size),
      sumCapWhere net.edges 0 (net.edges.size / 2) (fun _ v => v == 8 + k) = (buckets[k]'hk).cap := by
  intro k hk
  rw [stages_split6 S]
  have hs1 : sumCapWhere net.edges 0 p1 (fun _ v => v == 8 + k) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m _ hhi => by have := S.cls1 m hhi; simp; omega)
  have hs3 : sumCapWhere net.edges p2 p3 (fun _ v => v == 8 + k) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := S.cls3 m hlo hhi; simp; omega)
  have hs4 : sumCapWhere net.edges p3 p4 (fun _ v => v == 8 + k) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := S.cls4 m hlo hhi; simp; omega)
  have hs5 : sumCapWhere net.edges p4 p5 (fun _ v => v == 8 + k) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
      obtain ⟨r, _, hc⟩ := S.cls5 m hlo hhi
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (simp; omega))
  have hs6 : sumCapWhere net.edges p5 (net.edges.size / 2) (fun _ v => v == 8 + k) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
      obtain ⟨_, hc⟩ := S.cls6 m hlo hhi
      rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> (simp; omega))
  rw [hs1, S.bucketInCapStage2 k hk, hs3, hs4, hs5, hs6]; omega

private theorem stages_bucketSrc_in_stage2
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)} (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte)
    (k : Nat) (hk : k < buckets.size) (m : Nat) (hm : m < net.edges.size / 2)
    (hsrc : pairSrc net.edges m = 8 + k) :
    p1 ≤ m ∧ m < p2 := by
  by_cases h_1 : m < p1
  · have := S.cls1 m h_1; omega
  · by_cases h_2 : m < p2
    · exact ⟨by omega, h_2⟩
    · by_cases h_3 : m < p3
      · have := S.cls3 m (by omega) h_3; omega
      · by_cases h_4 : m < p4
        · have := S.cls4 m (by omega) h_4; omega
        · by_cases h_5 : m < p5
          · obtain ⟨r, hr, hc⟩ := S.cls5 m (by omega) h_5
            have hab := hhyb (hybrids[r]'hr) (Array.getElem_mem hr)
            rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · obtain ⟨_, hc⟩ := S.cls6 m (by omega) hm
            rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega

private theorem stages_bucketOutEdges
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)} (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte) :
    ∀ k, k < buckets.size → ∀ m, m < net.edges.size / 2 →
      pairSrc net.edges m = 8 + k → 2 ≤ pairTo net.edges m ∧ pairTo net.edges m < 8 := by
  intro k hk m hm hsrc
  obtain ⟨hlo, hhi⟩ := stages_bucketSrc_in_stage2 hhyb S k hk m hm hsrc
  obtain ⟨j, _, hc⟩ := S.cls2 m hlo hhi
  rcases hc with ⟨_, _⟩ | ⟨_, ht1, ht2⟩
  · omega
  · exact ⟨ht1, ht2⟩

private theorem stages_bteSpec
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)} (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte) :
    ∀ k (hk : k < buckets.size),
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
              pairSrc net.edges m = 8 + k → pairTo net.edges m ≠ 2 + t) := by
  have hp26 : p2 ≤ net.edges.size / 2 :=
    Nat.le_trans S.hle23 (Nat.le_trans S.hle34 (Nat.le_trans S.hle45 S.hle56))
  intro k hk
  obtain ⟨row, hrowEq, hrowSz, hrowT⟩ := S.bteStage2 k hk
  refine ⟨row, hrowEq, hrowSz, fun t ht => ?_⟩
  have htSpec := hrowT t ht
  by_cases hcond : (buckets[k]'hk).cap > 0 ∧ (((buckets[k]'hk).mask >>> t) &&& 1) == 1
  · simp only [hcond] at htSpec ⊢
    obtain ⟨eIdx, hopt, heven, _, hhi, hsr, hto, hcp, huniq⟩ := htSpec
    refine ⟨eIdx, hopt, heven, Nat.lt_of_lt_of_le hhi hp26, hsr, hto, hcp, ?_⟩
    intro m hm hsrcM htoM
    obtain ⟨hlo, hmHi⟩ := stages_bucketSrc_in_stage2 hhyb S k hk m hm hsrcM
    exact huniq m hlo hmHi hsrcM htoM
  · simp only [hcond] at htSpec ⊢
    refine ⟨htSpec.1, fun m hm hsrcM htoM => ?_⟩
    obtain ⟨hlo, hmHi⟩ := stages_bucketSrc_in_stage2 hhyb S k hk m hm hsrcM
    exact htSpec.2 m hlo hmHi hsrcM htoM

private theorem stages_wildSpec
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte) :
    ∀ m, m < net.edges.size / 2 →
      2 ≤ pairSrc net.edges m → pairSrc net.edges m < 8 →
      2 ≤ pairTo net.edges m → pairTo net.edges m < 8 →
      pairTo net.edges m < 7 ∧
      (anyColor = true ∨ (pairSrc net.edges m - 2 < 5 ∧
        ((wildMask >>> (pairSrc net.edges m - 2)) &&& 1) = 1)) := by
  intro m hm hs1 hs2 ht1 ht2
  by_cases h_1 : m < p1
  · have := S.cls1 m h_1; omega
  · by_cases h_2 : m < p2
    · obtain ⟨j, _, hc⟩ := S.cls2 m (by omega) h_2
      rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · by_cases h_3 : m < p3
      · have hs := S.cls3 m (by omega) h_3
        exact ⟨hs.2.2.2.1, hs.2.2.2.2⟩
      · by_cases h_4 : m < p4
        · have := S.cls4 m (by omega) h_4; omega
        · by_cases h_5 : m < p5
          · obtain ⟨r, _, hc⟩ := S.cls5 m (by omega) h_5
            rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · obtain ⟨_, hc⟩ := S.cls6 m (by omega) hm
            rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega

private theorem stages_fixedCap
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte) :
    ∀ t (ht : t < 6), edgeCapSum net.edges (2 + t) 1 = fixedNeed[t]'(by rw [hfixed]; exact ht) := by
  intro t ht
  rw [← sumCapWhere_zero_start, stages_split6 S]
  have hs1 : sumCapWhere net.edges 0 p1 (fun u v => u == 2 + t && v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m _ hhi => by have := S.cls1 m hhi; simp; omega)
  have hs2 : sumCapWhere net.edges p1 p2 (fun u v => u == 2 + t && v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
      obtain ⟨j, _, hc⟩ := S.cls2 m hlo hhi
      rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> (simp; omega))
  have hs3 : sumCapWhere net.edges p2 p3 (fun u v => u == 2 + t && v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := S.cls3 m hlo hhi; simp; omega)
  have hs5 : sumCapWhere net.edges p4 p5 (fun u v => u == 2 + t && v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
      obtain ⟨r, _, hc⟩ := S.cls5 m hlo hhi
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (simp; omega))
  have hs6 : sumCapWhere net.edges p5 (net.edges.size / 2) (fun u v => u == 2 + t && v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
      obtain ⟨_, hc⟩ := S.cls6 m hlo hhi
      rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> (simp; omega))
  rw [hs1, hs2, hs3, S.fixedCapStage4 t ht, hs5, hs6]; omega

private theorem stages_hybOutCap
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte) :
    ∀ j (hj : j < hybrids.size),
      edgeCapSum net.edges (8 + buckets.size + j) 1 = (hybrids[j]'hj).2.2 := by
  intro j hj
  rw [← sumCapWhere_zero_start, stages_split6 S]
  have hs1 : sumCapWhere net.edges 0 p1 (fun u v => u == 8 + buckets.size + j && v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m _ hhi => by have := S.cls1 m hhi; simp; omega)
  have hs2 : sumCapWhere net.edges p1 p2 (fun u v => u == 8 + buckets.size + j && v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
      obtain ⟨k, _, hc⟩ := S.cls2 m hlo hhi
      rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> (simp; omega))
  have hs3 : sumCapWhere net.edges p2 p3 (fun u v => u == 8 + buckets.size + j && v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := S.cls3 m hlo hhi; simp; omega)
  have hs4 : sumCapWhere net.edges p3 p4 (fun u v => u == 8 + buckets.size + j && v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := S.cls4 m hlo hhi; simp; omega)
  have hs6 : sumCapWhere net.edges p5 (net.edges.size / 2)
      (fun u v => u == 8 + buckets.size + j && v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
      obtain ⟨_, hc⟩ := S.cls6 m hlo hhi
      rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> (simp; omega))
  rw [hs1, hs2, hs3, hs4, S.hybOutCapStage5 j hj, hs6]; omega

private theorem stages_hybInEdges
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte) :
    ∀ j (hj : j < hybrids.size), ∀ m, m < net.edges.size / 2 →
      pairTo net.edges m = 8 + buckets.size + j →
      pairSrc net.edges m = 2 + (hybrids[j]'hj).1 ∨ pairSrc net.edges m = 2 + (hybrids[j]'hj).2.1 := by
  intro j hj m hm hto
  by_cases h_1 : m < p1
  · have := S.cls1 m h_1; omega
  · by_cases h_2 : m < p2
    · obtain ⟨k, _, hc⟩ := S.cls2 m (by omega) h_2
      rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · by_cases h_3 : m < p3
      · have := S.cls3 m (by omega) h_3; omega
      · by_cases h_4 : m < p4
        · have := S.cls4 m (by omega) h_4; omega
        · by_cases h_5 : m < p5
          · obtain ⟨r, hr, hc⟩ := S.cls5 m (by omega) h_5
            rcases hc with ⟨hs, ht'⟩ | ⟨hs, ht'⟩ | ⟨_, _⟩
            · have hreq : r = j := by omega
              subst hreq; exact Or.inl hs
            · have hreq : r = j := by omega
              subst hreq; exact Or.inr hs
            · omega
          · obtain ⟨_, hc⟩ := S.cls6 m (by omega) hm
            rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega

private theorem stages_hybOutEdges
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)} (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte) :
    ∀ j, j < hybrids.size → ∀ m, m < net.edges.size / 2 →
      pairSrc net.edges m = 8 + buckets.size + j → pairTo net.edges m = 1 := by
  intro j hj m hm hsrc
  by_cases h_1 : m < p1
  · have := S.cls1 m h_1; omega
  · by_cases h_2 : m < p2
    · obtain ⟨k, _, hc⟩ := S.cls2 m (by omega) h_2
      rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · by_cases h_3 : m < p3
      · have := S.cls3 m (by omega) h_3; omega
      · by_cases h_4 : m < p4
        · have := S.cls4 m (by omega) h_4; omega
        · by_cases h_5 : m < p5
          · obtain ⟨r, hr, hc⟩ := S.cls5 m (by omega) h_5
            have hab := hhyb (hybrids[r]'hr) (Array.getElem_mem hr)
            rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, ht'⟩
            · omega
            · omega
            · exact ht'
          · obtain ⟨_, hc⟩ := S.cls6 m (by omega) hm
            rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega

private theorem stages_genOutCap
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte) :
    edgeCapSum net.edges (8 + buckets.size + hybrids.size) 1 = genericNeed := by
  rw [← sumCapWhere_zero_start, stages_split6 S]
  have hs1 : sumCapWhere net.edges 0 p1
      (fun u v => u == 8 + buckets.size + hybrids.size && v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m _ hhi => by have := S.cls1 m hhi; simp; omega)
  have hs2 : sumCapWhere net.edges p1 p2
      (fun u v => u == 8 + buckets.size + hybrids.size && v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
      obtain ⟨k, _, hc⟩ := S.cls2 m hlo hhi
      rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> (simp; omega))
  have hs3 : sumCapWhere net.edges p2 p3
      (fun u v => u == 8 + buckets.size + hybrids.size && v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := S.cls3 m hlo hhi; simp; omega)
  have hs4 : sumCapWhere net.edges p3 p4
      (fun u v => u == 8 + buckets.size + hybrids.size && v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by have := S.cls4 m hlo hhi; simp; omega)
  have hs5 : sumCapWhere net.edges p4 p5
      (fun u v => u == 8 + buckets.size + hybrids.size && v == 1) = 0 :=
    sumCapWhere_zero _ _ _ _ (fun m hlo hhi => by
      obtain ⟨r, _, hc⟩ := S.cls5 m hlo hhi
      rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> (simp; omega))
  rw [hs1, hs2, hs3, hs4, hs5, S.genOutCapStage6]; omega

private theorem stages_genInEdges
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte) :
    ∀ m, m < net.edges.size / 2 →
      pairTo net.edges m = 8 + buckets.size + hybrids.size →
      genericNeed > 0 ∧ 2 ≤ pairSrc net.edges m ∧ pairSrc net.edges m < 8 := by
  intro m hm hto
  by_cases h_1 : m < p1
  · have := S.cls1 m h_1; omega
  · by_cases h_2 : m < p2
    · obtain ⟨k, _, hc⟩ := S.cls2 m (by omega) h_2
      rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · by_cases h_3 : m < p3
      · have := S.cls3 m (by omega) h_3; omega
      · by_cases h_4 : m < p4
        · have := S.cls4 m (by omega) h_4; omega
        · by_cases h_5 : m < p5
          · obtain ⟨r, _, hc⟩ := S.cls5 m (by omega) h_5
            rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · obtain ⟨hpos, hc⟩ := S.cls6 m (by omega) hm
            rcases hc with ⟨hs1, hs2, _⟩ | ⟨_, _⟩
            · exact ⟨hpos, hs1, hs2⟩
            · omega

private theorem stages_genOutEdges
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)} (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte) :
    ∀ m, m < net.edges.size / 2 →
      pairSrc net.edges m = 8 + buckets.size + hybrids.size →
      genericNeed > 0 ∧ pairTo net.edges m = 1 := by
  intro m hm hsrc
  by_cases h_1 : m < p1
  · have := S.cls1 m h_1; omega
  · by_cases h_2 : m < p2
    · obtain ⟨k, _, hc⟩ := S.cls2 m (by omega) h_2
      rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · by_cases h_3 : m < p3
      · have := S.cls3 m (by omega) h_3; omega
      · by_cases h_4 : m < p4
        · have := S.cls4 m (by omega) h_4; omega
        · by_cases h_5 : m < p5
          · obtain ⟨r, hr, hc⟩ := S.cls5 m (by omega) h_5
            have hab := hhyb (hybrids[r]'hr) (Array.getElem_mem hr)
            rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · obtain ⟨hpos, hc⟩ := S.cls6 m (by omega) hm
            rcases hc with ⟨_, _, _⟩ | ⟨_, ht'⟩
            · omega
            · exact ⟨hpos, ht'⟩

private theorem stages_manaInSources
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte) :
    ∀ m, m < net.edges.size / 2 →
      2 ≤ pairTo net.edges m → pairTo net.edges m < 8 →
      pairSrc net.edges m = 0 ∨
      (2 ≤ pairSrc net.edges m ∧ pairSrc net.edges m < 8) ∨
      (8 ≤ pairSrc net.edges m ∧ pairSrc net.edges m < 8 + buckets.size) := by
  intro m hm ht1 ht2
  by_cases h_1 : m < p1
  · exact Or.inl (S.cls1 m h_1).1
  · by_cases h_2 : m < p2
    · obtain ⟨k, hk, hc⟩ := S.cls2 m (by omega) h_2
      rcases hc with ⟨_, _⟩ | ⟨hs, _, _⟩
      · omega
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · by_cases h_3 : m < p3
      · have hs := S.cls3 m (by omega) h_3
        exact Or.inr (Or.inl ⟨hs.1, hs.2.1⟩)
      · by_cases h_4 : m < p4
        · have := S.cls4 m (by omega) h_4; omega
        · by_cases h_5 : m < p5
          · obtain ⟨r, _, hc⟩ := S.cls5 m (by omega) h_5
            rcases hc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · obtain ⟨_, hc⟩ := S.cls6 m (by omega) hm
            rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega

private theorem stages_manaOutTargets
    {basePoolVec : ManaVec} {hpool : basePoolVec.Valid}
    {buckets : Array SingleBucket}
    {fixedNeed : ManaVec} {hfixed : fixedNeed.Valid}
    {hybrids : Array (Nat × Nat × Nat)}
    {genericNeed : Nat} {anyColor : Bool} {wildMask : Nat}
    {p1 p2 p3 p4 p5 : Nat} {net : FlowNet} {bte : Array (Array (Option Nat))}
    (S : FlowNetStages basePoolVec hpool buckets fixedNeed hfixed hybrids
      genericNeed anyColor wildMask p1 p2 p3 p4 p5 net bte) :
    ∀ m, m < net.edges.size / 2 →
      2 ≤ pairSrc net.edges m → pairSrc net.edges m < 8 →
      pairTo net.edges m = 1 ∨
      (2 ≤ pairTo net.edges m ∧ pairTo net.edges m < 8) ∨
      (8 + buckets.size ≤ pairTo net.edges m ∧ pairTo net.edges m < 8 + buckets.size + hybrids.size) ∨
      (genericNeed > 0 ∧ pairTo net.edges m = 8 + buckets.size + hybrids.size) := by
  intro m hm hs1 hs2
  by_cases h_1 : m < p1
  · have := S.cls1 m h_1; omega
  · by_cases h_2 : m < p2
    · obtain ⟨k, _, hc⟩ := S.cls2 m (by omega) h_2
      rcases hc with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · by_cases h_3 : m < p3
      · have hs := S.cls3 m (by omega) h_3
        exact Or.inr (Or.inl ⟨hs.2.2.1, by omega⟩)
      · by_cases h_4 : m < p4
        · exact Or.inl (S.cls4 m (by omega) h_4).2.2
        · by_cases h_5 : m < p5
          · obtain ⟨r, hr, hc⟩ := S.cls5 m (by omega) h_5
            rcases hc with ⟨_, ht'⟩ | ⟨_, ht'⟩ | ⟨_, _⟩
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
            · omega
          · obtain ⟨hpos, hc⟩ := S.cls6 m (by omega) hm
            rcases hc with ⟨_, _, ht'⟩ | ⟨_, _⟩
            · exact Or.inr (Or.inr (Or.inr ⟨hpos, ht'⟩))
            · omega

/-! ### 4. Assembled `buildSingleUnitFlowNet_struct` -/

theorem buildSingleUnitFlowNet_struct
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
  obtain ⟨p1, p2, p3, p4, p5, S⟩ :=
    buildSingleUnitFlowNet_stages basePoolVec hpool buckets fixedNeed hfixed hybrids hhyb
      genericNeed anyColor wildMask
  exact
    { paired := S.paired
      zeroInit := S.zeroInit
      bteSize := S.bteSize
      noSrcSinkBad := stages_noSrcSinkBad hhyb S
      sinkCapTotal := stages_sinkCapTotal S
      poolCap := stages_poolCap S
      bucketInCap := stages_bucketInCap S
      bucketOutEdges := stages_bucketOutEdges hhyb S
      bteSpec := stages_bteSpec hhyb S
      wildSpec := stages_wildSpec S
      fixedCap := stages_fixedCap S
      hybOutCap := stages_hybOutCap S
      hybInEdges := stages_hybInEdges S
      hybOutEdges := stages_hybOutEdges hhyb S
      genOutCap := stages_genOutCap S
      genInEdges := stages_genInEdges S
      genOutEdges := stages_genOutEdges hhyb S
      manaInSources := stages_manaInSources S
      manaOutTargets := stages_manaOutTargets S }

end Game
end Mtg.Engine
