import Mtg.Engine.Proofs.ManaSolverFlowBase

/-!
# Mana Solver Flow Augmentation & Extraction Proofs (`Mtg.Engine.Proofs.ManaSolverFlowAugment`)

Augmenting-path Kirchhoff conservation and bucket-assignment extraction lemmas:
- Single-edge residual update (`augmentSingleEdge_caps`)
- Simple path tracing (`traceAugmentPath_spec`, `pairDisjoint_of_pathSimple`)
- Path and loop flow conservation (`applyAugmentPath_flowUpdate`,
  `augmentFlowLoop_flowState`)
- Bucket assignment extraction (`extractBucketRow_spec`,
  `extractBucketAssignsLoop_spec`)

Elaborates in parallel with `ManaSolverFlowBuckets` and `ManaSolverFlowDemands`.
-/

namespace Mtg.Engine
namespace Game

/-! ### 1. Definitions & Spec Records -/

def PathChain (edges : Array FlowEdge) : List Nat → Nat → Nat → Prop
  | [], s, t => s = t
  | eIdx :: rest, s, t =>
    ∃ (he : eIdx < edges.size),
      (edges[eIdx]'he).src = s ∧
      PathChain edges rest (edges[eIdx]'he).to t

def pathToNodes (edges : Array FlowEdge) : List Nat → List Nat
  | [] => []
  | eIdx :: rest =>
    (if he : eIdx < edges.size then (edges[eIdx]'he).to else 0) :: pathToNodes edges rest

/-- Structural flow preservation across `applyAugmentPath` (endpoints, capacities, and divergence). -/
structure PathAugResult (edges0 edgesIn edgesOut : Array FlowEdge)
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

structure ExtractRowGoSpec (cap : Nat) (bteRow : Array (Option Nat))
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

structure ExtractRowSpec (cap : Nat) (bteRow : Array (Option Nat))
    (edges : Array FlowEdge) (hbteRow : bteRow.size = 6)
    (hidx : ∀ t (ht : t < bteRow.size), ∀ eIdx, bteRow[t]'ht = some eIdx → eIdx < edges.size)
    (out : Array Nat) : Prop where
  sizeEq : out.size = 6
  getEq : ∀ s (hs : s < 6),
    out[s]'(by omega) =
      match hopt : bteRow[s]'(by rw [hbteRow]; exact hs) with
      | none => 0
      | some eIdx => cap - (edges[eIdx]'(hidx s (by rw [hbteRow]; exact hs) eIdx hopt)).cap

structure ExtractAssignsSpec (buckets : Array SingleBucket)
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

/-! ### 2. Single-Edge & Path Augmentation Proofs -/

theorem augmentSingleEdge_caps (edges : Array FlowEdge) (eIdx push : Nat)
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

theorem traceAugmentPath_spec (net : FlowNet) (st : BfState)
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

theorem pairDisjoint_of_pathSimple (edges : Array FlowEdge) (hp : PairedGraph edges) :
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

theorem applyAugmentPath_flowUpdate (edges0 : Array FlowEdge) (hp0 : PairedGraph edges0)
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

theorem augmentFlowLoop_flowState (edges0 : Array FlowEdge) (hp0 : PairedGraph edges0)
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

/-! ### 3. Bucket Row & Assignment Extraction Proofs -/

theorem extractBucketRow_spec (cap : Nat) (bteRow : Array (Option Nat))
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

theorem extractBucketAssignsLoop_spec (buckets : Array SingleBucket)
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

end Game
end Mtg.Engine
