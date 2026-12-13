import Mtg.Engine.Proofs.ManaSolverFlowBase

/-!
# Mana Solver Flow Demand-Stage Proofs (`Mtg.Engine.Proofs.ManaSolverFlowDemands`)

Structural stage characterizations for Stages 3–6 of `buildSingleUnitFlowNet`:
- `buildWildEdgesFrom_struct` / `buildWildEdges_struct` (Stage 3: CR 609.4b wildcards)
- `buildFixedDemandEdges_struct` (Stage 4: fixed `2 + t → 1` demand edges)
- `buildHybridDemandEdges_struct` (Stage 5: hybrid `2 + a/b → hybBase + r → 1` edges)
- `buildGenericManaEdges_struct` / `buildGenericDemandEdges_struct` (Stage 6: generic `2 + t → genNode → 1` edges)

Elaborates in parallel with `ManaSolverFlowAugment` and `ManaSolverFlowBuckets`.
-/

namespace Mtg.Engine
namespace Game

/-- Stage 3a (`buildWildEdgesFrom`): adds `2 + src → 2 + dst` edges (`dst < 5`, `dst ≠ src`). -/
theorem buildWildEdgesFrom_struct (src totalNeed dst : Nat) (hsrc : src < 6)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes)
    (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges) :
    let res := buildWildEdgesFrom src totalNeed dst hsrc net hnet h8
    EdgesPrefix net.edges res.edges ∧
    PairedGraph res.edges ∧
    InitZeroFlow res.edges ∧
    (∀ m, net.edges.size / 2 ≤ m → m < res.edges.size / 2 →
      pairSrc res.edges m = 2 + src ∧ 2 ≤ pairTo res.edges m ∧ pairTo res.edges m < 7) := by
  suffices ∀ n (dst : Nat) (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes)
      (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges), 5 - dst = n →
      let res := buildWildEdgesFrom src totalNeed dst hsrc net hnet h8
      EdgesPrefix net.edges res.edges ∧
      PairedGraph res.edges ∧
      InitZeroFlow res.edges ∧
      (∀ m, net.edges.size / 2 ≤ m → m < res.edges.size / 2 →
        pairSrc res.edges m = 2 + src ∧ 2 ≤ pairTo res.edges m ∧ pairTo res.edges m < 7) by
    exact this (5 - dst) dst net hnet h8 hp hz rfl
  intro n
  induction n with
  | zero =>
    intro dst net hnet h8 hp hz hn
    unfold buildWildEdgesFrom
    split
    · omega
    · exact ⟨edgesPrefix_refl _, hp, hz, fun _ hmLo hmHi => by omega⟩
  | succ rem ihStep =>
    intro dst net hnet h8 hp hz hn
    unfold buildWildEdgesFrom
    split
    · rename_i hdst
      split
      · have hadd := addEdge_struct net (2 + src) (2 + dst) totalNeed 1 hnet (by omega) (by omega) hp hz
        let net1 := (net.addEdge (2 + src) (2 + dst) totalNeed 1 hnet (by omega) (by omega)).2
        have ih := ihStep (dst + 1) net1
          (FlowNet.addEdge_valid net (2 + src) (2 + dst) totalNeed 1 hnet (by omega) (by omega))
          (by rw [FlowNet.addEdge_numNodes]; exact h8) hadd.2.2.2.1 hadd.2.2.2.2.1 (by omega)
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
      · exact ihStep (dst + 1) net hnet h8 hp hz (by omega)
    · omega

/-- Stage 3b (`buildWildEdges`): adds CR 609.4b wildcard edges (`2 ≤ src < 8`, `2 ≤ to < 7`). -/
theorem buildWildEdges_struct (totalNeed : Nat) (anyColor : Bool) (wildMask src : Nat)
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
  suffices ∀ n (src : Nat) (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes)
      (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges), 6 - src = n →
      let res := buildWildEdges totalNeed anyColor wildMask src net hnet h8
      EdgesPrefix net.edges res.edges ∧
      PairedGraph res.edges ∧
      InitZeroFlow res.edges ∧
      (∀ m, net.edges.size / 2 ≤ m → m < res.edges.size / 2 →
        2 ≤ pairSrc res.edges m ∧ pairSrc res.edges m < 8 ∧
        2 ≤ pairTo res.edges m ∧ pairTo res.edges m < 7 ∧
        (anyColor = true ∨ (pairSrc res.edges m - 2 < 5 ∧
          ((wildMask >>> (pairSrc res.edges m - 2)) &&& 1) = 1))) by
    exact this (6 - src) src net hnet h8 hp hz rfl
  intro n
  induction n with
  | zero =>
    intro src net hnet h8 hp hz hn
    unfold buildWildEdges
    split
    · split
      · omega
      · exact ⟨edgesPrefix_refl _, hp, hz, fun _ hmLo hmHi => by omega⟩
    · split
      · split
        · omega
        · exact ⟨edgesPrefix_refl _, hp, hz, fun _ hmLo hmHi => by omega⟩
      · exact ⟨edgesPrefix_refl _, hp, hz, fun _ hmLo hmHi => by omega⟩
  | succ rem ihStep =>
    intro src net hnet h8 hp hz hn
    unfold buildWildEdges
    split
    · rename_i hany
      split
      · rename_i hsrc
        have h1 := buildWildEdgesFrom_struct src totalNeed 0 hsrc net hnet h8 hp hz
        have hP1 := buildWildEdgesFrom_props src totalNeed 0 hsrc net hnet h8
        let net1 := buildWildEdgesFrom src totalNeed 0 hsrc net hnet h8
        have ih := ihStep (src + 1) net1 hP1.2.1
          (by rw [hP1.1]; exact h8) h1.2.1 h1.2.2.1 (by omega)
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
      · omega
    · split
      · split
        · rename_i hsrc
          split
          · rename_i hbit
            have h1 := buildWildEdgesFrom_struct src totalNeed 0 (by omega) net hnet h8 hp hz
            have hP1 := buildWildEdgesFrom_props src totalNeed 0 (by omega) net hnet h8
            let net1 := buildWildEdgesFrom src totalNeed 0 (by omega) net hnet h8
            have ih := ihStep (src + 1) net1 hP1.2.1
              (by rw [hP1.1]; exact h8) h1.2.1 h1.2.2.1 (by omega)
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
          · exact ihStep (src + 1) net hnet h8 hp hz (by omega)
        · exact ⟨edgesPrefix_refl _, hp, hz, fun _ hmLo hmHi => by omega⟩
      · exact ⟨edgesPrefix_refl _, hp, hz, fun _ hmLo hmHi => by omega⟩

/-- Stage 4 (`buildFixedDemandEdges`): adds `2 + t → 1` edges matching `fixedNeed[t]`. -/
theorem buildFixedDemandEdges_struct (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid)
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
  suffices ∀ n (t : Nat) (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes)
      (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges), 6 - t = n →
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
          if hi : t + i < 6 then fixedNeed[t + i]'(by rw [hfixed]; exact hi) else 0) by
    exact this (6 - t) t net hnet h8 hp hz rfl
  intro n
  induction n with
  | zero =>
    intro t net hnet h8 hp hz hn
    unfold buildFixedDemandEdges
    split
    · omega
    · rename_i hge
      have h6t : 6 - t = 0 := by omega
      refine ⟨edgesPrefix_refl _, hp, hz, fun _ hmLo hmHi => by omega, fun s hs => ?_, ?_⟩
      · have hnot : ¬(t ≤ s) := by omega
        simp [sumCapWhere, sumRangeNat, hnot]
      · simp [sumCapWhere, h6t, sumRangeNat]
  | succ rem ihStep =>
    intro t net hnet h8 hp hz hn
    unfold buildFixedDemandEdges
    split
    · rename_i ht
      dsimp only
      split
      · rename_i hpos
        have hadd := addEdge_struct net (2 + t) 1 (fixedNeed[t]'(by rw [hfixed]; exact ht)) 0
          hnet (by omega) (by omega) hp hz
        let net1 := (net.addEdge (2 + t) 1 (fixedNeed[t]'(by rw [hfixed]; exact ht)) 0 hnet (by omega) (by omega)).2
        have ih := ihStep (t + 1) net1
          (FlowNet.addEdge_valid net (2 + t) 1 _ 0 hnet (by omega) (by omega))
          (by rw [FlowNet.addEdge_numNodes]; exact h8) hadd.2.2.2.1 hadd.2.2.2.2.1 (by omega)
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
        have ih := ihStep (t + 1) net hnet h8 hp hz (by omega)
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
    · omega

/-- Stage 5 (`buildHybridDemandEdges`): adds `2 + a → hybBase + r`, `2 + b → hybBase + r`,
and `hybBase + r → 1` edges for `j ≤ r < hybrids.size`. -/
theorem buildHybridDemandEdges_struct (hybBase : Nat)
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
  suffices ∀ n (j : Nat) (net : FlowNet) (hnet : net.Valid)
      (h8 : 8 ≤ net.numNodes) (hbound : hybBase + hybrids.size ≤ net.numNodes)
      (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges), hybrids.size - j = n →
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
          if hi : j + i < hybrids.size then (hybrids[j + i]'hi).2.2 else 0) by
    exact this (hybrids.size - j) j net hnet h8 hbound hp hz rfl
  intro n
  induction n with
  | zero =>
    intro j net hnet h8 hbound hp hz hn
    unfold buildHybridDemandEdges
    split
    · omega
    · rename_i hge
      have hsub0 : hybrids.size - j = 0 := by omega
      refine ⟨edgesPrefix_refl _, hp, hz, fun _ hmLo hmHi => by omega, fun r hr => ?_, ?_⟩
      · have hnot : ¬(j ≤ r) := by omega
        simp [sumCapWhere, sumRangeNat, hnot]
      · simp [sumCapWhere, hsub0, sumRangeNat]
  | succ rem ihStep =>
    intro j net hnet h8 hbound hp hz hn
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
      have ih := ihStep (j + 1) net3 hnet3
        (by omega) (by omega) hadd3.2.2.2.1 hadd3.2.2.2.2.1 (by omega)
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
    · omega

/-- Stage 6a (`buildGenericManaEdges`): adds `2 + t → genNode` edges for `t < 6`. -/
theorem buildGenericManaEdges_struct (genNode genericNeed t : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) (hgen : genNode < net.numNodes)
    (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges) :
    let res := buildGenericManaEdges genNode genericNeed t net hnet h8 hgen
    EdgesPrefix net.edges res.edges ∧
    PairedGraph res.edges ∧
    InitZeroFlow res.edges ∧
    (∀ m, net.edges.size / 2 ≤ m → m < res.edges.size / 2 →
      2 ≤ pairSrc res.edges m ∧ pairSrc res.edges m < 8 ∧ pairTo res.edges m = genNode) := by
  suffices ∀ n (t : Nat) (net : FlowNet) (hnet : net.Valid)
      (h8 : 8 ≤ net.numNodes) (hgen : genNode < net.numNodes)
      (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges), 6 - t = n →
      let res := buildGenericManaEdges genNode genericNeed t net hnet h8 hgen
      EdgesPrefix net.edges res.edges ∧
      PairedGraph res.edges ∧
      InitZeroFlow res.edges ∧
      (∀ m, net.edges.size / 2 ≤ m → m < res.edges.size / 2 →
        2 ≤ pairSrc res.edges m ∧ pairSrc res.edges m < 8 ∧ pairTo res.edges m = genNode) by
    exact this (6 - t) t net hnet h8 hgen hp hz rfl
  intro n
  induction n with
  | zero =>
    intro t net hnet h8 hgen hp hz hn
    unfold buildGenericManaEdges
    split
    · omega
    · exact ⟨edgesPrefix_refl _, hp, hz, fun _ hmLo hmHi => by omega⟩
  | succ rem ihStep =>
    intro t net hnet h8 hgen hp hz hn
    unfold buildGenericManaEdges
    split
    · rename_i ht
      have hadd := addEdge_struct net (2 + t) genNode genericNeed 0 hnet (by omega) hgen hp hz
      let net1 := (net.addEdge (2 + t) genNode genericNeed 0 hnet (by omega) hgen).2
      have ih := ihStep (t + 1) net1
        (FlowNet.addEdge_valid net (2 + t) genNode genericNeed 0 hnet (by omega) hgen)
        (by rw [FlowNet.addEdge_numNodes]; exact h8)
        (by rw [FlowNet.addEdge_numNodes]; exact hgen) hadd.2.2.2.1 hadd.2.2.2.2.1 (by omega)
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
    · omega

/-- Stage 6b (`buildGenericDemandEdges`): adds `2 + t → genNode` and `genNode → 1` when `genericNeed > 0`. -/
theorem buildGenericDemandEdges_struct (genNode genericNeed : Nat)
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

end Game
end Mtg.Engine
