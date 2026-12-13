import Mtg.Engine.Proofs.ManaSolverFlowBase

/-!
# Mana Solver Flow Supply-Stage Proofs (`Mtg.Engine.Proofs.ManaSolverFlowBuckets`)

Structural stage characterizations for Stages 1–2 of `buildSingleUnitFlowNet`:
- `buildPoolEdges_struct` (Stage 1: `0 → 2 + t` pool supply edges)
- `buildOneBucketTypeEdges_struct` (Stage 2a: `bNode → 2 + t` bucket-type edges)
- `buildBucketEdges_struct` (Stage 2b: `0 → 8 + j` and `8 + j → 2 + t` bucket edges)

Elaborates in parallel with `ManaSolverFlowAugment` and `ManaSolverFlowDemands`.
-/

namespace Mtg.Engine
namespace Game

/-- Stage 1 (`buildPoolEdges`): adds `0 → 2 + t` edges matching `basePoolVec[t]`. -/
theorem buildPoolEdges_struct (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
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
  suffices ∀ n (t : Nat) (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes)
      (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges), 6 - t = n →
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
        if t ≤ s then basePoolVec[s]'(by rw [hpool]; exact hs) else 0) by
    exact this (6 - t) t net hnet h8 hp hz rfl
  intro n
  induction n with
  | zero =>
    intro t net hnet h8 hp hz hn
    unfold buildPoolEdges
    split
    · omega
    · refine ⟨edgesPrefix_refl _, hp, hz, fun m hmLo hmHi => by omega, fun s hs => ?_⟩
      have hnotLe : ¬(t ≤ s) := by omega
      simp [sumRangeNat, hnotLe]
  | succ rem ihStep =>
    intro t net hnet h8 hp hz hn
    unfold buildPoolEdges
    split
    · rename_i ht
      dsimp only
      split
      · rename_i hpos
        let cap := basePoolVec[t]'(by rw [hpool]; exact ht)
        let net1 := (net.addEdge 0 (2 + t) cap 0 hnet (by omega) (by omega)).2
        have hadd := addEdge_struct net 0 (2 + t) cap 0 hnet (by omega) (by omega) hp hz
        have hnet1 : net1.Valid := FlowNet.addEdge_valid net 0 (2 + t) cap 0 hnet (by omega) (by omega)
        have h8' : 8 ≤ net1.numNodes := by rw [FlowNet.addEdge_numNodes]; exact h8
        have ih := ihStep (t + 1) net1 hnet1 h8' hadd.2.2.2.1 hadd.2.2.2.2.1 (by omega)
        have hsz1Eq : net1.edges.size = net.edges.size + 2 := hadd.2.1
        have hsz1 : net1.edges.size / 2 = net.edges.size / 2 + 1 := by omega
        have hpref := edgesPrefix_trans hadd.2.2.1 ih.1
        have hlt1 : 2 * (net.edges.size / 2) < net1.edges.size := by
          have := hp.evenSize; omega
        have heq0 := edgesPrefix_pair ih.1 (net.edges.size / 2) hlt1
        let res1 := buildPoolEdges basePoolVec hpool (t + 1) net1 hnet1 h8'
        have hnewSrc : pairSrc res1.edges (net.edges.size / 2) = 0 :=
          heq0.1.trans hadd.2.2.2.2.2.1
        have hnewTo : pairTo res1.edges (net.edges.size / 2) = 2 + t :=
          heq0.2.1.trans hadd.2.2.2.2.2.2.1
        have hnewCap : pairCap res1.edges (net.edges.size / 2) = cap :=
          heq0.2.2.trans hadd.2.2.2.2.2.2.2
        have hresGe : net1.edges.size ≤ res1.edges.size := ih.1.sizeLe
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
            simp only [sumRangeNat, Nat.zero_add, Nat.add_zero, hnewSrc, hnewTo, hnewCap, cap]
            by_cases hts : t = s
            · subst hts; simp
            · have hne : (2 + t == 2 + s) = false := by simp [hts]
              simp [hne, hts]
          have hsubEq :
              res1.edges.size / 2 - net.edges.size / 2 - 1 =
              res1.edges.size / 2 - net1.edges.size / 2 := by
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
            have hmEq : net.edges.size / 2 + (1 + i) = net1.edges.size / 2 + i := by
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
        have ih := ihStep (t + 1) net hnet h8 hp hz (by omega)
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
    · omega

/-- Stage 2a (`buildOneBucketTypeEdges`): adds `bNode → 2 + t` edges for enabled bits of `b.mask`. -/
theorem buildOneBucketTypeEdges_struct (netNum bNode : Nat) (hbNode : bNode < netNum)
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
  suffices ∀ n (t : Nat) (net : FlowNet) (hnet : net.Valid) (hnum : net.numNodes = netNum)
      (row : Array (Option Nat)) (hrow : row.size = 6)
      (hrowNone : ∀ s, t ≤ s → s < 6 → row[s]? = some none)
      (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges), 6 - t = n →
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
            pairTo res.1.edges m ≠ 2 + s)) by
    exact this (6 - t) t net hnet hnum row hrow hrowNone hp hz rfl
  intro n
  induction n with
  | zero =>
    intro t net hnet hnum row hrow hrowNone hp hz hn
    unfold buildOneBucketTypeEdges
    split
    · omega
    · dsimp only
      refine ⟨edgesPrefix_refl _, hp, hz, hrow, fun m hmLo hmHi => by omega,
        fun _ _ => rfl, fun s hle hs => by omega⟩
  | succ rem ihStep =>
    intro t net hnet hnum row hrow hrowNone hp hz hn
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
        have ih := ihStep (t + 1) addRes.2
          (FlowNet.addEdge_valid net bNode (2 + t) b.cap typeCost hnet (by rw [hnum]; exact hbNode) (by omega))
          (by rw [FlowNet.addEdge_numNodes]; exact hnum) row' (by simp [row', hrow])
          hrow'None hadd.2.2.2.1 hadd.2.2.2.2.1 (by omega)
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
        have ih := ihStep (t + 1) net hnet hnum row hrow
          (fun s hle hs => hrowNone s (by omega) hs) hp hz (by omega)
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
    · omega

/-- Stage 2b (`buildBucketEdges`): adds `0 → 8 + j` and `8 + j → 2 + t` edges for `k ≤ j < buckets.size`. -/
theorem buildBucketEdges_struct (netNum : Nat) (buckets : Array SingleBucket) (k : Nat)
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
  suffices ∀ n (k : Nat) (net : FlowNet) (hnet : net.Valid) (hnum : net.numNodes = netNum)
      (bte : Array (Array (Option Nat))) (hbte : bte.size = buckets.size)
      (hbteNone : ∀ j, k ≤ j → j < buckets.size →
        bte[j]? = some (Array.replicate 6 none))
      (hp : PairedGraph net.edges) (hz : InitZeroFlow net.edges), buckets.size - k = n →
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
                pairSrc res.1.edges m = 8 + j → pairTo res.1.edges m ≠ 2 + t)) by
    exact this (buckets.size - k) k net hnet hnum bte hbte hbteNone hp hz rfl
  intro n
  induction n with
  | zero =>
    intro k net hnet hnum bte hbte hbteNone hp hz hn
    unfold buildBucketEdges
    split
    · omega
    · dsimp only
      refine ⟨edgesPrefix_refl _, hp, hz, hbte, fun m hmLo hmHi => by omega, ?_,
        fun _ _ => rfl, fun j hj hkj => by omega⟩
      intro j hj
      have hnot : ¬(k ≤ j) := by omega
      simp [sumCapWhere, sumRangeNat, hnot]
  | succ rem ihStep =>
    intro k net hnet hnum bte hbte hbteNone hp hz hn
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
        have ih := ihStep (k + 1) oneRes.1 hProps.2.1 hProps.1 bte'
          (by simp [bte', hbte]) hbte'None hone.2.1 hone.2.2.1 (by omega)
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
        have ih := ihStep (k + 1) net hnet hnum bte hbte
          (fun j hle hj => hbteNone j (by omega) hj) hp hz (by omega)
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
    · omega

end Game
end Mtg.Engine
