import Mtg.Engine.Game.ManaSolver.Flow

/-!
# Concrete Mana Payment Planning & Preferred Tap Selection (CR 601.2g–h)

Concrete plain `{T}` mana payment plans (`ManaPlan`, `planPrepared`,
`planManaPayment`, `planStandaloneManaPayment`), cost-preserving subset checks
(`hasCostPreservingPaymentSubset`), and preferred next-tap selection.
-/

namespace Mtg.Engine
namespace Game

/-! ### Concrete Payment Planning & Preferred Tap Selection -/

/-- Concrete plain `{T}` mana payment plan: ordered list of `(source, choice)`
steps whose combined mana plus the current pool pays the target cost. -/
structure ManaPlan where
  steps : Array (GameObject × TapManaChoice) := #[]
deriving Inhabited

/-- Whether activating `ch` covers more of `cost` than `pool`. -/
def choiceHelpsPay (pool : ManaPool) (ch : TapManaChoice)
    (cost : ManaCost) (spend : ManaSpend := {}) : Bool :=
  if ch.totalSize == 0 then false
  else
    let covered (pl : ManaPool) := pl.coveredMana cost spend
    covered (ch.applyToPool pool) > covered pool

/-- Whether `(src, t)` is a better next tap than `(bestSrc, bestT)`: avoid
creatures (and artifacts when `avoidArtifacts` is set) when another source
helps, then prefer colorless. Equal ranks keep the earlier source. -/
def betterManaTap (g : Game) (src : GameObject) (t : ManaType)
    (bestSrc : GameObject) (bestT : ManaType) (avoidArtifacts : Bool := false) : Bool :=
  let penalize (o : GameObject) : Bool :=
    g.isCreature o || (avoidArtifacts && g.isArtifact o)
  (!penalize src && penalize bestSrc) ||
    (penalize src == penalize bestSrc && !g.isCreature src && g.isCreature bestSrc) ||
    (penalize src == penalize bestSrc && g.isCreature src == g.isCreature bestSrc &&
      t == .colorless && bestT != .colorless)

private def sourceTapRank (g : Game) (o : GameObject) (avoidArtifacts : Bool) : Nat :=
  if g.isCreature o then 2
  else if avoidArtifacts && g.isArtifact o then 1
  else 0

private def rankUnitCost : Nat → Int
  | 0 => 100
  | 1 => 1000
  | _ => 10000

/-- Select the best `TapManaChoice` among `choices` for `pool` and `cost`:
prefer single-type `.tapForMana` choices when viable, otherwise mixed-color
`.combination` tuples that cover the most symbols / unmet colors. -/
private def pickViableTapChoice (pool : ManaPool) (cost : ManaCost)
    (spend : ManaSpend) (viable : Array TapManaChoice) : Option TapManaChoice :=
  if viable.isEmpty then none
  else
    let singleViable := viable.filter (fun (ch : TapManaChoice) => ch.singleTapType?.isSome)
    if hne : 0 < singleViable.size then
      let first := singleViable[0]'hne
      match Color.all.findSome? (fun c =>
        let req := cost.coloredCount c
        let held := pool.usable (.colored c) spend
        if held < req then
          singleViable.find? (fun (ch : TapManaChoice) => ch.singleTapType? == some (.colored c))
        else none) with
      | some ch => some ch
      | none =>
        (singleViable.find? (fun (ch : TapManaChoice) => ch.singleTapType? == some .colorless)).orElse
          (fun _ => some first)
    else
      let covered (pl : ManaPool) := pl.coveredMana cost spend
      viable.foldl (fun best? (ch : TapManaChoice) =>
        match best? with
        | none => some ch
        | some b =>
          if covered (ch.applyToPool pool) > covered (b.applyToPool pool) then some ch
          else some b) none

/-- Best `TapManaChoice` on `(src, types)` that helps pay `cost` (including
mixed-color `.combination` tuples when no single-color tap leaves `others`
payable). -/
def preferredManaChoice (g : Game) (p : PlayerId) (src : GameObject)
    (types : Array ManaType) (cost : ManaCost)
    (others : List (GameObject × Array ManaType) := []) (spend : ManaSpend := {})
    (prop? : Option ProposedSpell := none) : Option TapManaChoice :=
  let pool : ManaPool := ((g.findPlayer? p).map Player.manaPool).getD {}
  let allChoices := g.tapChoicesForSource src types cost (prop? := prop?) (spend := spend)
  let helpful := allChoices.filter (fun (ch : TapManaChoice) =>
    choiceHelpsPay pool ch cost spend)
  let payable :=
    g.canPayFromSources pool cost ((src, types) :: others) spend prop?
  let viable :=
    if payable then
      helpful.filter (fun (ch : TapManaChoice) =>
        g.canPayFromSources (ch.applyToPool pool) cost others spend prop?)
    else helpful
  pickViableTapChoice pool cost spend viable

/-- A mana type among `types` that helps pay remaining symbols of `cost`. -/
def preferredManaType (g : Game) (p : PlayerId) (src : GameObject)
    (types : Array ManaType) (cost : ManaCost)
    (others : List (GameObject × Array ManaType) := []) (spend : ManaSpend := {}) :
    Option ManaType :=
  (g.preferredManaChoice p src types cost others spend).map
    TapManaChoice.primaryType

private def pickSingleSourceChoice (s : PreparedManaSource) (hs : s.Valid) (t : Fin 6) :
    TapManaChoice :=
  have htIdx : t.val < s.singleChoiceIdx.size := by rw [hs.2.2.1]; exact t.isLt
  match hopt : s.singleChoiceIdx[t.val]'htIdx with
  | some cIdx =>
    have hc : cIdx < s.choices.size := hs.2.2.2 _ (Array.getElem_mem htIdx) cIdx hopt
    s.choices[cIdx]'hc
  | none => s.choices[0]'hs.choices_pos

private def materializeSingleBucketType (srcs : Array PreparedManaSource)
    (hsrcs : ∀ s ∈ srcs, s.Valid) (t : Fin 6) :
    Nat → Nat → Array (GameObject × TapManaChoice) → Nat × Array (GameObject × TapManaChoice)
  | 0, sIdx, steps => (sIdx, steps)
  | need + 1, sIdx, steps =>
    if h : sIdx < srcs.size then
      let s := srcs[sIdx]'h
      let ch := pickSingleSourceChoice s (hsrcs s (Array.getElem_mem h)) t
      materializeSingleBucketType srcs hsrcs t need (sIdx + 1) (steps.push (s.obj, ch))
    else (sIdx, steps)

private def materializeSingleBucket (srcs : Array PreparedManaSource)
    (hsrcs : ∀ s ∈ srcs, s.Valid) (row : Array Nat) :
    List (Fin 6) → Nat → Array (GameObject × TapManaChoice) → Array (GameObject × TapManaChoice)
  | [], _, steps => steps
  | t :: rest, sIdx, steps =>
    let need := row[t.val]?.getD 0
    let (sIdx', steps') := materializeSingleBucketType srcs hsrcs t need sIdx steps
    materializeSingleBucket srcs hsrcs row rest sIdx' steps'

/-- Build concrete single-unit `(GameObject × TapManaChoice)` steps from a
`solveFlowForParsedCost` bucket assignment. -/
private def materializeSingleSteps (bucketSources : Array (Array PreparedManaSource))
    (hsrcs : ∀ bs ∈ bucketSources, ∀ s ∈ bs, s.Valid)
    (assigns : Array (Array Nat)) : Array (GameObject × TapManaChoice) :=
  -- Colorless first (t = 5), then W..G, so earlier sources tap for colorless when tied.
  let typeOrder : List (Fin 6) :=
    [⟨5, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
  let rec go (k : Nat) (steps : Array (GameObject × TapManaChoice)) :
      Array (GameObject × TapManaChoice) :=
    if hk : k < bucketSources.size then
      let srcs := bucketSources[k]'hk
      let row := assigns[k]?.getD #[]
      let steps' := materializeSingleBucket srcs (hsrcs srcs (Array.getElem_mem hk)) row typeOrder 0 steps
      go (k + 1) steps'
    else steps
  termination_by bucketSources.size - k
  go 0 #[]

private abbrev PlanMultiEntry := PreparedManaSource × Nat × ManaVec × Int

private def PlanMultiEntry.Valid (e : PlanMultiEntry) : Prop :=
  e.1.Valid ∧ e.2.1 < e.1.choices.size ∧ e.2.2.1.Valid

private def insertPlanMultiSorted (x : PlanMultiEntry) (xs : Array PlanMultiEntry) :
    Array PlanMultiEntry :=
  let rec go (i : Nat) (out : Array PlanMultiEntry) (inserted : Bool) : Array PlanMultiEntry :=
    if hi : i < xs.size then
      let y := xs[i]'hi
      if !inserted && x.2.2.2 < y.2.2.2 then
        go (i + 1) ((out.push x).push y) true
      else
        go (i + 1) (out.push y) inserted
    else
      if inserted then out else out.push x
  termination_by xs.size - i
  go 0 #[] false

private theorem insertPlanMultiSorted_valid (x : PlanMultiEntry) (hx : x.Valid)
    (xs : Array PlanMultiEntry) (hxs : ∀ e ∈ xs, e.Valid) :
    ∀ e ∈ insertPlanMultiSorted x xs, e.Valid := by
  unfold insertPlanMultiSorted
  suffices ∀ (i : Nat) (out : Array PlanMultiEntry) (inserted : Bool),
      (∀ e ∈ out, e.Valid) →
      ∀ e ∈ insertPlanMultiSorted.go x xs i out inserted, e.Valid from
    this 0 #[] false (fun _ h => by simp at h)
  intro i out inserted hout
  unfold insertPlanMultiSorted.go
  split
  · rename_i hi
    dsimp only
    split
    · apply insertPlanMultiSorted_valid_go
      intro e he
      rcases Array.mem_push.mp he with h1 | rfl
      · rcases Array.mem_push.mp h1 with h0 | rfl
        · exact hout e h0
        · exact hx
      · exact hxs _ (Array.getElem_mem hi)
    · apply insertPlanMultiSorted_valid_go
      intro e he
      rcases Array.mem_push.mp he with h0 | rfl
      · exact hout e h0
      · exact hxs _ (Array.getElem_mem hi)
  · split
    · exact hout
    · intro e he
      rcases Array.mem_push.mp he with h0 | rfl
      · exact hout e h0
      · exact hx
where
  insertPlanMultiSorted_valid_go (i : Nat) (out : Array PlanMultiEntry) (inserted : Bool)
      (hout : ∀ e ∈ out, e.Valid) :
      ∀ e ∈ insertPlanMultiSorted.go x xs i out inserted, e.Valid := by
    unfold insertPlanMultiSorted.go
    split
    · rename_i hi
      dsimp only
      split
      · apply insertPlanMultiSorted_valid_go
        intro e he
        rcases Array.mem_push.mp he with h1 | rfl
        · rcases Array.mem_push.mp h1 with h0 | rfl
          · exact hout e h0
          · exact hx
        · exact hxs _ (Array.getElem_mem hi)
      · apply insertPlanMultiSorted_valid_go
        intro e he
        rcases Array.mem_push.mp he with h0 | rfl
        · exact hout e h0
        · exact hxs _ (Array.getElem_mem hi)
    · split
      · exact hout
      · intro e he
        rcases Array.mem_push.mp he with h0 | rfl
        · exact hout e h0
        · exact hx
  termination_by xs.size - i

private def sortPlanMulti (xs : Array PlanMultiEntry) : Array PlanMultiEntry :=
  xs.foldl (fun acc x => insertPlanMultiSorted x acc) #[]

private theorem sortPlanMulti_valid (xs : Array PlanMultiEntry) (hxs : ∀ e ∈ xs, e.Valid) :
    ∀ e ∈ sortPlanMulti xs, e.Valid := by
  unfold sortPlanMulti
  rw [← Array.foldl_toList]
  have hxs' : ∀ e ∈ xs.toList, e.Valid := fun e he => hxs e (Array.mem_def.mpr he)
  suffices ∀ (ls : List PlanMultiEntry) (acc : Array PlanMultiEntry),
      (∀ e ∈ ls, e.Valid) → (∀ e ∈ acc, e.Valid) →
      ∀ e ∈ ls.foldl (fun acc x => insertPlanMultiSorted x acc) acc, e.Valid from
    this xs.toList #[] hxs' (fun _ h => by simp at h)
  intro ls
  induction ls with
  | nil => intro acc _ hacc; exact hacc
  | cons x rest ih =>
    intro acc hls hacc
    exact ih _ (fun e he => hls e (List.mem_cons_of_mem x he))
      (insertPlanMultiSorted_valid x (hls x List.mem_cons_self) acc hacc)

private def sumPlanMultiVec (arr : Array PlanMultiEntry) (harr : ∀ e ∈ arr, e.Valid)
    (idx : Nat) (acc : ManaVec) (hacc : acc.Valid) : ManaVec :=
  if hi : idx < arr.size then
    let e := arr[idx]'hi
    have he := harr e (Array.getElem_mem hi)
    let acc' := manaVecAdd acc e.2.2.1 hacc he.2.2
    sumPlanMultiVec arr harr (idx + 1) acc' (manaVecAdd_valid acc e.2.2.1 hacc he.2.2)
  else acc
termination_by arr.size - idx

private theorem sumPlanMultiVec_valid (arr : Array PlanMultiEntry) (harr : ∀ e ∈ arr, e.Valid)
    (idx : Nat) (acc : ManaVec) (hacc : acc.Valid) :
    (sumPlanMultiVec arr harr idx acc hacc).Valid := by
  unfold sumPlanMultiVec
  split
  · exact sumPlanMultiVec_valid arr harr (idx + 1) _ _
  · exact hacc
termination_by arr.size - idx

private def classifyPlanSources (g : Game) (avoidArtifacts : Bool)
    (sources : Array PreparedManaSource) (hsrc : ∀ s ∈ sources, s.Valid) (idx : Nat)
    (bucketKeys : Array (Nat × Nat)) (bucketSources : Array (Array PreparedManaSource))
    (hbk : bucketSources.size = bucketKeys.size)
    (detMulti : Array PlanMultiEntry) (branchMulti : Array (PreparedManaSource × Int)) :
    Array (Nat × Nat) × Array (Array PreparedManaSource) ×
      Array PlanMultiEntry × Array (PreparedManaSource × Int) :=
  if hi : idx < sources.size then
    let s := sources[idx]'hi
    have hs : s.Valid := hsrc s (Array.getElem_mem hi)
    let rk := sourceTapRank g s.obj avoidArtifacts
    let uc := rankUnitCost rk
    if s.isSingleUnit then
      let key := (s.singleMask, rk)
      match hfind : bucketKeys.findIdx? (· == key) with
      | some j =>
        have hjK : j < bucketKeys.size := (Array.findIdx?_eq_some_iff_getElem.mp hfind).1
        have hjS : j < bucketSources.size := by rw [hbk]; exact hjK
        let bucketSources' := bucketSources.set j ((bucketSources[j]'hjS).push s) hjS
        classifyPlanSources g avoidArtifacts sources hsrc (idx + 1)
          bucketKeys bucketSources' (by simp [bucketSources', hbk]) detMulti branchMulti
      | none =>
        classifyPlanSources g avoidArtifacts sources hsrc (idx + 1)
          (bucketKeys.push key) (bucketSources.push #[s]) (by simp [hbk]) detMulti branchMulti
    else if s.spendableChoices.size == 1 then
      let e0 := s.spendableChoices[0]'hs.1
      let detMulti' := detMulti.push (s, e0.2.2, e0.1, uc)
      classifyPlanSources g avoidArtifacts sources hsrc (idx + 1)
        bucketKeys bucketSources hbk detMulti' branchMulti
    else
      classifyPlanSources g avoidArtifacts sources hsrc (idx + 1)
        bucketKeys bucketSources hbk detMulti (branchMulti.push (s, uc))
  else (bucketKeys, bucketSources, detMulti, branchMulti)
termination_by sources.size - idx

private theorem classifyPlanSources_valid (g : Game) (avoidArtifacts : Bool)
    (sources : Array PreparedManaSource) (hsrc : ∀ s ∈ sources, s.Valid) (idx : Nat)
    (bucketKeys : Array (Nat × Nat)) (bucketSources : Array (Array PreparedManaSource))
    (hbk : bucketSources.size = bucketKeys.size)
    (hbs : ∀ bs ∈ bucketSources, ∀ s ∈ bs, s.Valid)
    (detMulti : Array PlanMultiEntry) (hdet : ∀ e ∈ detMulti, e.Valid)
    (branchMulti : Array (PreparedManaSource × Int)) (hbr : ∀ e ∈ branchMulti, e.1.Valid) :
    let res := classifyPlanSources g avoidArtifacts sources hsrc idx bucketKeys bucketSources hbk detMulti branchMulti
    res.2.1.size = res.1.size ∧
    (∀ bs ∈ res.2.1, ∀ s ∈ bs, s.Valid) ∧
    (∀ e ∈ res.2.2.1, e.Valid) ∧
    (∀ e ∈ res.2.2.2, e.1.Valid) := by
  unfold classifyPlanSources
  split
  · rename_i hi
    have hs : (sources[idx]'hi).Valid := hsrc _ (Array.getElem_mem hi)
    dsimp only
    split
    · split
      · rename_i j hfind
        have hjK : j < bucketKeys.size := (Array.findIdx?_eq_some_iff_getElem.mp hfind).1
        have hjS : j < bucketSources.size := by rw [hbk]; exact hjK
        apply classifyPlanSources_valid
        · intro bs hbs' s hs'
          rcases Array.mem_or_eq_of_mem_set hbs' with h1 | rfl
          · exact hbs bs h1 s hs'
          · rcases Array.mem_push.mp hs' with h2 | rfl
            · exact hbs (bucketSources[j]'hjS) (Array.getElem_mem hjS) s h2
            · exact hs
        · exact hdet
        · exact hbr
      · apply classifyPlanSources_valid
        · intro bs hbs' s hs'
          rcases Array.mem_push.mp hbs' with h1 | rfl
          · exact hbs bs h1 s hs'
          · simp at hs'; subst hs'; exact hs
        · exact hdet
        · exact hbr
    · split
      · apply classifyPlanSources_valid g avoidArtifacts sources hsrc (idx + 1) bucketKeys bucketSources hbk hbs _ _ branchMulti hbr
        intro e he
        rcases Array.mem_push.mp he with h1 | rfl
        · exact hdet e h1
        · have he0 := hs.2.1 _ (Array.getElem_mem hs.1)
          exact ⟨hs, he0.2.2, he0.1⟩
      · apply classifyPlanSources_valid g avoidArtifacts sources hsrc (idx + 1) bucketKeys bucketSources hbk hbs detMulti hdet _ _
        intro e he
        rcases Array.mem_push.mp he with h1 | rfl
        · exact hbr e h1
        · exact hs
  · exact ⟨hbk, hbs, hdet, hbr⟩
termination_by sources.size - idx

private def groupBranchMulti (branchMulti : Array (PreparedManaSource × Int)) (idx : Nat)
    (groups : Array (Array ManaVec × Array (PreparedManaSource × Int))) :
    Array (Array ManaVec × Array (PreparedManaSource × Int)) :=
  if hi : idx < branchMulti.size then
    let entry := branchMulti[idx]'hi
    let s := entry.1
    let vecs := s.spendableChoices.map (·.1)
    let groups' :=
      match hfind : groups.findIdx? (fun (vs, _) => vs == vecs) with
      | some j =>
        have hj : j < groups.size := (Array.findIdx?_eq_some_iff_getElem.mp hfind).1
        let gr := groups[j]'hj
        groups.set j (gr.1, gr.2.push entry) hj
      | none => groups.push (vecs, #[entry])
    groupBranchMulti branchMulti (idx + 1) groups'
  else groups
termination_by branchMulti.size - idx

private theorem groupBranchMulti_valid (branchMulti : Array (PreparedManaSource × Int))
    (hbr : ∀ e ∈ branchMulti, e.1.Valid) (idx : Nat)
    (groups : Array (Array ManaVec × Array (PreparedManaSource × Int)))
    (hgr : ∀ gr ∈ groups,
      0 < gr.1.size ∧ (∀ v ∈ gr.1, v.Valid) ∧
      ∀ m ∈ gr.2, m.1.Valid ∧ m.1.spendableChoices.size = gr.1.size) :
    ∀ gr ∈ groupBranchMulti branchMulti idx groups,
      0 < gr.1.size ∧ (∀ v ∈ gr.1, v.Valid) ∧
      ∀ m ∈ gr.2, m.1.Valid ∧ m.1.spendableChoices.size = gr.1.size := by
  unfold groupBranchMulti
  split
  · rename_i hi
    have hs : (branchMulti[idx]'hi).1.Valid := hbr _ (Array.getElem_mem hi)
    apply groupBranchMulti_valid branchMulti hbr (idx + 1)
    intro gr hmem
    split at hmem
    · rename_i j hfind
      have hj : j < groups.size := (Array.findIdx?_eq_some_iff_getElem.mp hfind).1
      have hpred : (groups[j]'hj).1 == (branchMulti[idx]'hi).1.spendableChoices.map (·.1) :=
        (Array.findIdx?_eq_some_iff_getElem.mp hfind).2.1
      have heqVecs : (groups[j]'hj).1 = (branchMulti[idx]'hi).1.spendableChoices.map (·.1) :=
        beq_iff_eq.mp hpred
      rcases Array.mem_or_eq_of_mem_set hmem with h1 | rfl
      · exact hgr gr h1
      · have hjgr := hgr (groups[j]'hj) (Array.getElem_mem hj)
        refine ⟨hjgr.1, hjgr.2.1, fun m hm => ?_⟩
        rcases Array.mem_push.mp hm with h2 | rfl
        · exact hjgr.2.2 m h2
        · exact ⟨hs, by dsimp only; rw [heqVecs]; simp⟩
    · rcases Array.mem_push.mp hmem with h1 | rfl
      · exact hgr gr h1
      · refine ⟨by simp [hs.1], fun v hv => ?_, fun m hm => ?_⟩
        · rcases Array.mem_map.mp hv with ⟨e, he, rfl⟩
          exact (hs.2.1 e he).1
        · simp at hm; subst hm
          exact ⟨hs, by simp⟩
  · exact hgr
termination_by branchMulti.size - idx

private def materializePlanMultiSteps (active : Array PlanMultiEntry)
    (hactive : ∀ e ∈ active, e.Valid) (idx : Nat)
    (steps : Array (GameObject × TapManaChoice)) : Array (GameObject × TapManaChoice) :=
  if hi : idx < active.size then
    let e := active[idx]'hi
    have he := hactive e (Array.getElem_mem hi)
    materializePlanMultiSteps active hactive (idx + 1) (steps.push (e.1.obj, e.1.choices[e.2.1]'he.2.1))
  else steps
termination_by active.size - idx

private def prunePlanMultiLoop (poolVec : ManaVec) (hpool : poolVec.Valid)
    (singleBuckets : Array SingleBucket) (pc : ParsedManaCost) (hpc : pc.Valid) :
    Nat → (active : Array PlanMultiEntry) → (∀ e ∈ active, e.Valid) →
    Int → Array (Array Nat) → Int →
    Array PlanMultiEntry × Int × Array (Array Nat)
  | 0, active, _, _, bestAssign, bestTotalCost => (active, bestTotalCost, bestAssign)
  | k + 1, active, hactive, bestFlowCost, bestAssign, bestTotalCost =>
    if hk : k < active.size then
      let cand := active.eraseIdx k hk
      have hcand : ∀ e ∈ cand, e.Valid := fun e he => hactive e (Array.mem_of_mem_eraseIdx he)
      let candVec := sumPlanMultiVec cand hcand 0 poolVec hpool
      have hcandVec := sumPlanMultiVec_valid cand hcand 0 poolVec hpool
      let candCost := cand.foldl (fun acc (_, _, _, uc) => acc + uc) 0
      match solveFlowForParsedCost candVec hcandVec singleBuckets pc hpc (findMinCost := true) with
      | some (fc, fa) =>
        let tc := fc + candCost
        if tc ≤ bestTotalCost then
          prunePlanMultiLoop poolVec hpool singleBuckets pc hpc k cand hcand fc fa tc
        else
          prunePlanMultiLoop poolVec hpool singleBuckets pc hpc k active hactive bestFlowCost bestAssign bestTotalCost
      | none =>
        prunePlanMultiLoop poolVec hpool singleBuckets pc hpc k active hactive bestFlowCost bestAssign bestTotalCost
    else
      prunePlanMultiLoop poolVec hpool singleBuckets pc hpc k active hactive bestFlowCost bestAssign bestTotalCost

private theorem prunePlanMultiLoop_valid (poolVec : ManaVec) (hpool : poolVec.Valid)
    (singleBuckets : Array SingleBucket) (pc : ParsedManaCost) (hpc : pc.Valid)
    (n : Nat) (active : Array PlanMultiEntry) (hactive : ∀ e ∈ active, e.Valid)
    (bestFlowCost : Int) (bestAssign : Array (Array Nat)) (bestTotalCost : Int) :
    ∀ e ∈ (prunePlanMultiLoop poolVec hpool singleBuckets pc hpc n active hactive
      bestFlowCost bestAssign bestTotalCost).1, e.Valid := by
  induction n generalizing active bestFlowCost bestAssign bestTotalCost with
  | zero => exact hactive
  | succ k ih =>
    unfold prunePlanMultiLoop
    split
    · dsimp only
      split
      · split
        · exact ih _ _ _ _ _
        · exact ih active hactive _ _ _
      · exact ih active hactive _ _ _
    · exact ih active hactive _ _ _

private def expandBranchCounts (members : Array (PreparedManaSource × Int))
    (vecsLen : Nat) (hmem : ∀ m ∈ members, m.1.Valid ∧ m.1.spendableChoices.size = vecsLen)
    (counts : Array Nat) (hcnt : counts.size = vecsLen)
    (vIdx mIdx : Nat) (out : Array PlanMultiEntry) : Array PlanMultiEntry :=
  if hv : vIdx < counts.size then
    let take := counts[vIdx]'hv
    let rec takeLoop : Nat → Nat → Array PlanMultiEntry → Nat × Array PlanMultiEntry
      | 0, mi, acc => (mi, acc)
      | rem + 1, mi, acc =>
        if hm : mi < members.size then
          let m := members[mi]'hm
          have hmValid := hmem m (Array.getElem_mem hm)
          have hvCh : vIdx < m.1.spendableChoices.size := by omega
          let chEntry := m.1.spendableChoices[vIdx]'hvCh
          takeLoop rem (mi + 1) (acc.push (m.1, chEntry.2.2, chEntry.1, m.2))
        else (mi, acc)
    let (mIdx', out') := takeLoop take mIdx out
    expandBranchCounts members vecsLen hmem counts hcnt (vIdx + 1) mIdx' out'
  else out
termination_by counts.size - vIdx

private theorem expandBranchCounts_valid (members : Array (PreparedManaSource × Int))
    (vecsLen : Nat) (hmem : ∀ m ∈ members, m.1.Valid ∧ m.1.spendableChoices.size = vecsLen)
    (counts : Array Nat) (hcnt : counts.size = vecsLen)
    (vIdx mIdx : Nat) (out : Array PlanMultiEntry) (hout : ∀ e ∈ out, e.Valid) :
    ∀ e ∈ expandBranchCounts members vecsLen hmem counts hcnt vIdx mIdx out, e.Valid := by
  unfold expandBranchCounts
  split
  · rename_i hv
    have htake : ∀ (rem mi : Nat) (acc : Array PlanMultiEntry),
        (∀ e ∈ acc, e.Valid) →
        ∀ e ∈ (expandBranchCounts.takeLoop members vecsLen hmem counts hcnt vIdx hv rem mi acc).2, e.Valid := by
      intro rem
      induction rem with
      | zero => intro mi acc hacc; exact hacc
      | succ r ih =>
        intro mi acc hacc
        unfold expandBranchCounts.takeLoop
        split
        · rename_i hm
          apply ih
          intro e he
          rcases Array.mem_push.mp he with h1 | rfl
          · exact hacc e h1
          · have hmV := hmem (members[mi]'hm) (Array.getElem_mem hm)
            have hvCh : vIdx < (members[mi]'hm).1.spendableChoices.size := by omega
            have hchV := hmV.1.2.1 _ (Array.getElem_mem hvCh)
            exact ⟨hmV.1, hchV.2.2, hchV.1⟩
        · exact hacc
    exact expandBranchCounts_valid members vecsLen hmem counts hcnt (vIdx + 1) _ _
      (htake (counts[vIdx]'hv) mIdx out hout)
  · exact hout
termination_by counts.size - vIdx

private def findBestPlanStepIdx (g : Game) (avoidArtifacts : Bool)
    (rem : Array (GameObject × TapManaChoice)) (hne : 0 < rem.size)
    (i bestIdx : Nat) (hbest : bestIdx < rem.size) : { j : Nat // j < rem.size } :=
  if hi : i < rem.size then
    let (src, ch) := rem[i]'hi
    let (bSrc, bCh) := rem[bestIdx]'hbest
    if g.betterManaTap src ch.primaryType bSrc bCh.primaryType (avoidArtifacts := avoidArtifacts) then
      findBestPlanStepIdx g avoidArtifacts rem hne (i + 1) i hi
    else
      findBestPlanStepIdx g avoidArtifacts rem hne (i + 1) bestIdx hbest
  else ⟨bestIdx, hbest⟩
termination_by rem.size - i

private def orderPlanSteps (g : Game) (avoidArtifacts : Bool)
    (rem ordered : Array (GameObject × TapManaChoice)) : Array (GameObject × TapManaChoice) :=
  if hne : 0 < rem.size then
    let best := findBestPlanStepIdx g avoidArtifacts rem hne 1 0 hne
    let ordered' := ordered.push (rem[best.val]'best.property)
    let rem' := rem.eraseIdx best.val best.property
    orderPlanSteps g avoidArtifacts rem' ordered'
  else ordered
termination_by rem.size
decreasing_by
  simp [Array.size_eraseIdx]
  omega

private def planBranchSearch
    (detMulti : Array PlanMultiEntry) (hdet : ∀ e ∈ detMulti, e.Valid)
    (groups : Array (Array ManaVec × Array (PreparedManaSource × Int)))
    (hgr : ∀ gr ∈ groups,
      0 < gr.1.size ∧ (∀ v ∈ gr.1, v.Valid) ∧
      ∀ m ∈ gr.2, m.1.Valid ∧ m.1.spendableChoices.size = gr.1.size)
    (tryWithMulti : (arr : Array PlanMultiEntry) → (∀ e ∈ arr, e.Valid) →
      Option (Int × Array (GameObject × TapManaChoice)))
    (gIdx : Nat)
    (picked : Array PlanMultiEntry) (hpicked : ∀ e ∈ picked, e.Valid)
    (best? : Option (Int × Array (GameObject × TapManaChoice))) :
    Option (Int × Array (GameObject × TapManaChoice)) :=
  if hg : gIdx < groups.size then
    let gr := groups[gIdx]'hg
    have hgrEl := hgr gr (Array.getElem_mem hg)
    foldMultisetVecs gr.1 hgrEl.1 hgrEl.2.1 gr.2.size best? (fun _ => false)
      fun _ _ counts hcnt acc =>
        let nextPicked := expandBranchCounts gr.2 gr.1.size hgrEl.2.2 counts hcnt 0 0 picked
        have hnext : ∀ e ∈ nextPicked, e.Valid :=
          expandBranchCounts_valid gr.2 gr.1.size hgrEl.2.2 counts hcnt 0 0 picked hpicked
        planBranchSearch detMulti hdet groups hgr tryWithMulti (gIdx + 1) nextPicked hnext acc
  else
    have hall : ∀ e ∈ detMulti ++ picked, e.Valid := fun e he => by
      rcases Array.mem_append.mp he with h1 | h2
      · exact hdet e h1
      · exact hpicked e h2
    match tryWithMulti (detMulti ++ picked) hall with
    | none => best?
    | some sol@(tc, _) =>
      match best? with
      | none => some sol
      | some (bc, _) => if tc < bc then some sol else best?
termination_by groups.size - gIdx

/-- Compute an optimal concrete `ManaPlan` over `sources` paying a snow/legendary-free `cost`
from `pool`, minimizing creature/artifact taps and dropping redundant multi-unit sources. -/
private def planPreparedNoSnowLeg (g : Game) (pool : ManaPool) (sources : Array PreparedManaSource)
    (hsrc : ∀ s ∈ sources, s.Valid)
    (cost : ManaCost) (spend : ManaSpend := {}) (avoidArtifacts : Bool := false) :
    Option ManaPlan :=
  if pool.canPay cost spend then
    some { steps := #[] }
  else
    let pc := parseManaCost cost spend
    if costNeedsGenericGuard pc && (poolHasCantPayGeneric pool || preparedHasCantPayGeneric sources) then
      let genPool : ManaPool := { units := pool.units.filter (·.restriction != some .cantPayGeneric) }
      let cPool0 : ManaPool := { units := pool.units.filter (·.restriction == some .cantPayGeneric) }
      let cSources : Array (GameObject × TapManaChoice) :=
        sources.filterMap fun ps =>
          (ps.choices.find? (·.restriction == some .cantPayGeneric)).map (ps.obj, ·)
      let cObjIds := cSources.map (·.1.id)
      let genSources := sources.filter fun ps => !cObjIds.contains ps.obj.id
      have hgenSources : ∀ s ∈ genSources, s.Valid := by
        intro s hs; exact hsrc s (Array.mem_of_mem_filter hs)
      let genPoolVec := genPool.spendableVec spend
      have hgenPoolVec : genPoolVec.Valid := genPool.spendableVec_valid spend
      (nonGenSourceSubsets cSources).findSome? fun (extraC, chosenC) =>
        let totalC : ManaPool := { units := cPool0.units ++ extraC.units }
        (reduceCostByNonGenPool totalC cost spend).findSome? fun remCost =>
          if genPool.canPay remCost spend then
            some { steps := orderPlanSteps g avoidArtifacts chosenC #[] }
          else
            let remPc := parseManaCost remCost spend
            have hremPc : remPc.Valid := parseManaCost_valid remCost spend
            let cls := classifyPlanSources g avoidArtifacts genSources hgenSources 0 #[] #[] rfl #[] #[]
            have hCls := classifyPlanSources_valid g avoidArtifacts genSources hgenSources 0 #[] #[] rfl
              (fun _ h => by simp at h) #[] (fun _ h => by simp at h) #[] (fun _ h => by simp at h)
            let bucketKeys := cls.1
            let bucketSources := cls.2.1
            let detMulti := cls.2.2.1
            let branchMulti := cls.2.2.2
            let singleBuckets : Array SingleBucket :=
              Array.ofFn fun (k : Fin bucketKeys.size) =>
                have hkS : k.val < bucketSources.size := by rw [hCls.1]; exact k.isLt
                { mask := (bucketKeys[k.val]'k.isLt).1
                  cap := (bucketSources[k.val]'hkS).size
                  unitCost := rankUnitCost (bucketKeys[k.val]'k.isLt).2 }
            let tryWithMulti (chosenMulti : Array PlanMultiEntry) (hchosen : ∀ e ∈ chosenMulti, e.Valid) :
                Option (Int × Array (GameObject × TapManaChoice)) :=
              let active0 := sortPlanMulti chosenMulti
              have hactive0 : ∀ e ∈ active0, e.Valid := sortPlanMulti_valid chosenMulti hchosen
              let initVec := sumPlanMultiVec active0 hactive0 0 genPoolVec hgenPoolVec
              have hinitVec := sumPlanMultiVec_valid active0 hactive0 0 genPoolVec hgenPoolVec
              let initMultiCost := active0.foldl (fun acc (_, _, _, uc) => acc + uc) 0
              match solveFlowForParsedCost initVec hinitVec singleBuckets remPc hremPc (findMinCost := true) with
              | none => none
              | some (initFlowCost, initAssign) =>
                let pruned := prunePlanMultiLoop genPoolVec hgenPoolVec singleBuckets remPc hremPc active0.size
                  active0 hactive0 initFlowCost initAssign (initFlowCost + initMultiCost)
                have hpruned : ∀ e ∈ pruned.1, e.Valid :=
                  prunePlanMultiLoop_valid genPoolVec hgenPoolVec singleBuckets remPc hremPc active0.size
                    active0 hactive0 initFlowCost initAssign (initFlowCost + initMultiCost)
                let steps := materializePlanMultiSteps pruned.1 hpruned 0 #[] ++
                  materializeSingleSteps bucketSources hCls.2.1 pruned.2.2
                some (pruned.2.1, steps)
            let bestSol? : Option (Int × Array (GameObject × TapManaChoice)) :=
              if branchMulti.isEmpty then tryWithMulti detMulti hCls.2.2.1
              else
                let groups := groupBranchMulti branchMulti 0 #[]
                have hgr := groupBranchMulti_valid branchMulti hCls.2.2.2 0 #[] (fun _ h => by simp at h)
                planBranchSearch detMulti hCls.2.2.1 groups hgr tryWithMulti 0 #[] (fun _ h => by simp at h) none
            bestSol?.map fun (_, rawSteps) =>
              { steps := orderPlanSteps g avoidArtifacts (chosenC ++ rawSteps) #[] }
    else
    have hpc : pc.Valid := parseManaCost_valid cost spend
    let poolVec := pool.spendableVec spend
    have hpool : poolVec.Valid := pool.spendableVec_valid spend
    let cls := classifyPlanSources g avoidArtifacts sources hsrc 0 #[] #[] rfl #[] #[]
    have hCls := classifyPlanSources_valid g avoidArtifacts sources hsrc 0 #[] #[] rfl
      (fun _ h => by simp at h) #[] (fun _ h => by simp at h) #[] (fun _ h => by simp at h)
    let bucketKeys := cls.1
    let bucketSources := cls.2.1
    let detMulti := cls.2.2.1
    let branchMulti := cls.2.2.2
    let singleBuckets : Array SingleBucket :=
      Array.ofFn fun (k : Fin bucketKeys.size) =>
        have hkS : k.val < bucketSources.size := by rw [hCls.1]; exact k.isLt
        { mask := (bucketKeys[k.val]'k.isLt).1
          cap := (bucketSources[k.val]'hkS).size
          unitCost := rankUnitCost (bucketKeys[k.val]'k.isLt).2 }
    let tryWithMulti (chosenMulti : Array PlanMultiEntry) (hchosen : ∀ e ∈ chosenMulti, e.Valid) :
        Option (Int × Array (GameObject × TapManaChoice)) :=
      -- Sort chosen multi-unit sources by rank ascending so we prune higher-rank / later ones first.
      let active0 := sortPlanMulti chosenMulti
      have hactive0 : ∀ e ∈ active0, e.Valid := sortPlanMulti_valid chosenMulti hchosen
      let initVec := sumPlanMultiVec active0 hactive0 0 poolVec hpool
      have hinitVec := sumPlanMultiVec_valid active0 hactive0 0 poolVec hpool
      let initMultiCost := active0.foldl (fun acc (_, _, _, uc) => acc + uc) 0
      match solveFlowForParsedCost initVec hinitVec singleBuckets pc hpc (findMinCost := true) with
      | none => none
      | some (initFlowCost, initAssign) =>
        let pruned := prunePlanMultiLoop poolVec hpool singleBuckets pc hpc active0.size
          active0 hactive0 initFlowCost initAssign (initFlowCost + initMultiCost)
        have hpruned : ∀ e ∈ pruned.1, e.Valid :=
          prunePlanMultiLoop_valid poolVec hpool singleBuckets pc hpc active0.size
            active0 hactive0 initFlowCost initAssign (initFlowCost + initMultiCost)
        let steps := materializePlanMultiSteps pruned.1 hpruned 0 #[] ++
          materializeSingleSteps bucketSources hCls.2.1 pruned.2.2
        some (pruned.2.1, steps)
    let bestSol? : Option (Int × Array (GameObject × TapManaChoice)) :=
      if branchMulti.isEmpty then
        tryWithMulti detMulti hCls.2.2.1
      else
        let groups := groupBranchMulti branchMulti 0 #[]
        have hgr := groupBranchMulti_valid branchMulti hCls.2.2.2 0 #[] (fun _ h => by simp at h)
        planBranchSearch detMulti hCls.2.2.1 groups hgr tryWithMulti 0 #[] (fun _ h => by simp at h) none
    match bestSol? with
    | none => none
    | some (_, rawSteps) =>
      -- Order steps greedily by `betterManaTap` so step 0 matches preferred interactive order.
      some { steps := orderPlanSteps g avoidArtifacts rawSteps #[] }

/-- Ranked equivalence class of qualifying snow/legendary sources for planning:
sources with distinct `sourceTapRank` (land vs artifact vs creature) stay in separate groups
so branch-and-bound always preserves the planner's creature/artifact-avoidance preference. -/
private structure PlanSnowLegGroup where
  members : Array PreparedManaSource
  choices : Array QualManaChoice
  maxS : Nat
  maxL : Nat
  maxE : Nat
  rank : Nat
  unitCost : Int
deriving Inhabited

private abbrev PlanBest := Option (Int × Nat × Array (GameObject × TapManaChoice))

private def planStepsCostAndColored (g : Game) (avoidArtifacts : Bool)
    (steps : Array (GameObject × TapManaChoice)) : Int × Nat :=
  steps.foldl (fun (c, col) (o, ch) =>
    (c + rankUnitCost (sourceTapRank g o avoidArtifacts),
      if ch.primaryType == .colorless then col else col + 1)) (0, 0)

private def planPruned (curCost : Int) (curCol : Nat) (best? : PlanBest) : Bool :=
  match best? with
  | none => false
  | some (bc, bCol, _) => curCost > bc || (curCost == bc && curCol ≥ bCol)

private def recordPlanBest (c : Int) (col : Nat)
    (steps : Array (GameObject × TapManaChoice)) (best? : PlanBest) : PlanBest :=
  match best? with
  | none => some (c, col, steps)
  | some (bc, bCol, _) =>
    if c < bc || (c == bc && col < bCol) then some (c, col, steps) else best?

private def planPartitionSnowLegGroups (g : Game) (avoidArtifacts : Bool)
    (prepared : Array PreparedManaSource) (remCost : ManaCost) (spend : ManaSpend)
    (idx : Nat := 0)
    (groups : Array (PlanSnowLegGroup × Array (Array (Option ManaType × Bool × Bool × Bool)) × Array ManaVec × Nat) := #[])
    (others : Array PreparedManaSource := #[]) :
    Array PlanSnowLegGroup × Array PreparedManaSource :=
  if h : idx < prepared.size then
    let ps := prepared[idx]'h
    let (qChoices, qKeys) := extractQualChoices ps remCost spend
    if qChoices.isEmpty then
      planPartitionSnowLegGroups g avoidArtifacts prepared remCost spend (idx + 1) groups (others.push ps)
    else
      let spVecs := ps.spendableChoices.map Prod.fst
      let rnk := sourceTapRank g ps.obj avoidArtifacts
      let groups' :=
        match hf : groups.findIdx? (fun (_, ks, vs, r) => ks == qKeys && vs == spVecs && r == rnk) with
        | some j =>
          have hj : j < groups.size := (Array.findIdx?_eq_some_iff_getElem.mp hf).1
          let (gr, ks, vs, r) := groups[j]'hj
          groups.set j ({ gr with members := gr.members.push ps }, ks, vs, r) hj
        | none =>
          let maxS := qChoices.foldl (fun m q => max m q.sCnt) 0
          let maxL := qChoices.foldl (fun m q => max m q.lCnt) 0
          let maxE := qChoices.foldl (fun m q => max m q.eCnt) 0
          groups.push ({
            members := #[ps]
            choices := qChoices
            maxS, maxL, maxE
            rank := rnk
            unitCost := rankUnitCost rnk
          }, qKeys, spVecs, rnk)
      planPartitionSnowLegGroups g avoidArtifacts prepared remCost spend (idx + 1) groups' others
  else (groups.map Prod.fst, others)
termination_by prepared.size - idx

private theorem planPartitionSnowLegGroups_valid (g : Game) (avoidArtifacts : Bool)
    (prepared : Array PreparedManaSource) (hprep : ∀ s ∈ prepared, s.Valid)
    (remCost : ManaCost) (spend : ManaSpend) (idx : Nat)
    (groups : Array (PlanSnowLegGroup × Array (Array (Option ManaType × Bool × Bool × Bool)) × Array ManaVec × Nat))
    (others : Array PreparedManaSource)
    (hgroups : ∀ entry ∈ groups, ∀ s ∈ entry.1.members, s.Valid)
    (hothers : ∀ s ∈ others, s.Valid) :
    let res := planPartitionSnowLegGroups g avoidArtifacts prepared remCost spend idx groups others
    (∀ gr ∈ res.1, ∀ s ∈ gr.members, s.Valid) ∧ ∀ s ∈ res.2, s.Valid := by
  unfold planPartitionSnowLegGroups
  split
  · rename_i h
    dsimp only
    have hps : (prepared[idx]'h).Valid := hprep _ (Array.getElem_mem h)
    split
    · apply planPartitionSnowLegGroups_valid g avoidArtifacts prepared hprep remCost spend (idx + 1) groups _ hgroups
      intro s hs
      rcases Array.mem_push.mp hs with h1 | rfl
      · exact hothers s h1
      · exact hps
    · apply planPartitionSnowLegGroups_valid g avoidArtifacts prepared hprep remCost spend (idx + 1) _ others _ hothers
      intro entry hentry
      split at hentry
      · rcases Array.mem_or_eq_of_mem_set hentry with h1 | rfl
        · exact hgroups entry h1
        · rename_i j hf
          have hj : j < groups.size := (Array.findIdx?_eq_some_iff_getElem.mp hf).1
          intro s hs
          rcases Array.mem_push.mp hs with h1 | rfl
          · exact hgroups (groups[j]'hj) (Array.getElem_mem hj) s h1
          · exact hps
      · rcases Array.mem_push.mp hentry with h1 | rfl
        · exact hgroups entry h1
        · intro s hs
          simp only [Array.mem_singleton] at hs
          subst hs
          exact hps
  · refine ⟨?_, hothers⟩
    intro gr hgr
    rcases Array.mem_map.mp hgr with ⟨entry, hentry, rfl⟩
    exact hgroups entry hentry
termination_by prepared.size - idx

private def insertPlanSnowLegGroupSorted (x : PlanSnowLegGroup) (xs : Array PlanSnowLegGroup) :
    Array PlanSnowLegGroup :=
  let rec go (i : Nat) (out : Array PlanSnowLegGroup) (inserted : Bool) : Array PlanSnowLegGroup :=
    if hi : i < xs.size then
      let y := xs[i]'hi
      if !inserted && x.rank < y.rank then
        go (i + 1) ((out.push x).push y) true
      else
        go (i + 1) (out.push y) inserted
    else
      if inserted then out else out.push x
  termination_by xs.size - i
  go 0 #[] false

private theorem insertPlanSnowLegGroupSorted_valid (x : PlanSnowLegGroup)
    (hx : ∀ s ∈ x.members, s.Valid) (xs : Array PlanSnowLegGroup)
    (hxs : ∀ gr ∈ xs, ∀ s ∈ gr.members, s.Valid) :
    ∀ gr ∈ insertPlanSnowLegGroupSorted x xs, ∀ s ∈ gr.members, s.Valid := by
  unfold insertPlanSnowLegGroupSorted
  exact go_valid 0 #[] false (fun _ h => by simp at h)
where
  go_valid (i : Nat) (out : Array PlanSnowLegGroup) (inserted : Bool)
      (hout : ∀ gr ∈ out, ∀ s ∈ gr.members, s.Valid) :
      ∀ gr ∈ insertPlanSnowLegGroupSorted.go x xs i out inserted, ∀ s ∈ gr.members, s.Valid := by
    unfold insertPlanSnowLegGroupSorted.go
    split
    · rename_i hi
      dsimp only
      split
      · apply go_valid
        intro gr hgr
        rcases Array.mem_push.mp hgr with h1 | rfl
        · rcases Array.mem_push.mp h1 with h0 | rfl
          · exact hout gr h0
          · exact hx
        · exact hxs _ (Array.getElem_mem hi)
      · apply go_valid
        intro gr hgr
        rcases Array.mem_push.mp hgr with h0 | rfl
        · exact hout gr h0
        · exact hxs _ (Array.getElem_mem hi)
    · split
      · exact hout
      · intro gr hgr
        rcases Array.mem_push.mp hgr with h0 | rfl
        · exact hout gr h0
        · exact hx
  termination_by xs.size - i

private def sortPlanSnowLegGroups (xs : Array PlanSnowLegGroup) (idx : Nat := 0)
    (acc : Array PlanSnowLegGroup := #[]) : Array PlanSnowLegGroup :=
  if h : idx < xs.size then
    sortPlanSnowLegGroups xs (idx + 1) (insertPlanSnowLegGroupSorted (xs[idx]'h) acc)
  else acc
termination_by xs.size - idx

private theorem sortPlanSnowLegGroups_valid (xs : Array PlanSnowLegGroup)
    (hxs : ∀ gr ∈ xs, ∀ s ∈ gr.members, s.Valid) (idx : Nat)
    (acc : Array PlanSnowLegGroup) (hacc : ∀ gr ∈ acc, ∀ s ∈ gr.members, s.Valid) :
    ∀ gr ∈ sortPlanSnowLegGroups xs idx acc, ∀ s ∈ gr.members, s.Valid := by
  unfold sortPlanSnowLegGroups
  split
  · rename_i h
    apply sortPlanSnowLegGroups_valid xs hxs (idx + 1)
    exact insertPlanSnowLegGroupSorted_valid _ (hxs _ (Array.getElem_mem h)) acc hacc
  · exact hacc
termination_by xs.size - idx

private def planQualChoiceMultiset (choices : Array QualManaChoice)
    (members : Array PreparedManaSource) (unitCost : Int)
    (mIdx cIdx remK : Nat) (curPool : ManaPool)
    (steps : Array (GameObject × TapManaChoice)) (curCost : Int) (curCol : Nat) (best? : PlanBest)
    (k : ManaPool → Array (GameObject × TapManaChoice) → Int → Nat → PlanBest → PlanBest) :
    PlanBest :=
  if planPruned curCost curCol best? then best?
  else
    match remK with
    | 0 => k curPool steps curCost curCol best?
    | remK' + 1 =>
      if hc : cIdx < choices.size then
        if hm : mIdx < members.size then
          let ch := (choices[cIdx]'hc).ch
          let obj := (members[mIdx]'hm).obj
          let nextCost := curCost + unitCost
          let nextCol := if ch.primaryType == .colorless then curCol else curCol + 1
          let best1 :=
            planQualChoiceMultiset choices members unitCost (mIdx + 1) cIdx remK'
              (ch.applyToPool curPool) (steps.push (obj, ch)) nextCost nextCol best? k
          planQualChoiceMultiset choices members unitCost mIdx (cIdx + 1) (remK' + 1)
            curPool steps curCost curCol best1 k
        else best?
      else best?
termination_by (choices.size - cIdx, remK)

private def planQualTakeCount (maxTake take : Nat) (curCost : Int) (unitCost : Int)
    (best? : PlanBest) (k : Nat → PlanBest → PlanBest) : PlanBest :=
  if take ≤ maxTake then
    let nextMinCost := curCost + (take : Int) * unitCost
    if best?.any fun (bc, _, _) => nextMinCost > bc then best?
    else
      let best1 := k take best?
      planQualTakeCount maxTake (take + 1) curCost unitCost best1 k
  else best?
termination_by maxTake + 1 - take

private def planSnowLegGroups (g : Game) (avoidArtifacts : Bool)
    (groups : Array PlanSnowLegGroup) (hgroups : ∀ gr ∈ groups, ∀ s ∈ gr.members, s.Valid)
    (sufS sufL sufE : Array Nat)
    (hsufS : sufS.size = groups.size + 1) (hsufL : sufL.size = groups.size + 1)
    (hsufE : sufE.size = groups.size + 1)
    (cost remCost : ManaCost) (snowNeed legNeed : Nat) (spend : ManaSpend)
    (gIdx : Nat) (hgIdx : gIdx ≤ groups.size)
    (curPool : ManaPool) (steps : Array (GameObject × TapManaChoice))
    (curCost : Int) (curCol : Nat) (best? : PlanBest)
    (remPrepared : Array PreparedManaSource) (hrem : ∀ s ∈ remPrepared, s.Valid) :
    PlanBest :=
  if planPruned curCost curCol best? then best?
  else
    have hS : gIdx < sufS.size := by omega
    have hL : gIdx < sufL.size := by omega
    have hE : gIdx < sufE.size := by omega
    let sHave := curPool.countUsableWhere (·.fromSnow) spend
    let lHave := curPool.countUsableWhere (·.fromLegendary) spend
    let eHave := curPool.countUsableWhere (fun u => u.fromSnow || u.fromLegendary) spend
    if sHave + sufS[gIdx]'hS < snowNeed || lHave + sufL[gIdx]'hL < legNeed ||
        eHave + sufE[gIdx]'hE < snowNeed + legNeed then
      best?
    else
      if hg : gIdx < groups.size then
        let gr := groups[gIdx]'hg
        have hgr : ∀ s ∈ gr.members, s.Valid := hgroups gr (Array.getElem_mem hg)
        let maxTake := Nat.min gr.members.size (snowNeed + legNeed)
        planQualTakeCount maxTake 0 curCost gr.unitCost best? fun take accBest =>
          let nextRem := remPrepared ++ gr.members.extract take gr.members.size
          have hnextRem : ∀ s ∈ nextRem, s.Valid := by
            intro s hs
            rcases Array.mem_append.mp hs with h1 | h2
            · exact hrem s h1
            · have hm : s ∈ gr.members := by
                rw [Array.mem_def] at h2 ⊢
                rw [Array.toList_extract] at h2
                exact List.mem_of_mem_drop (List.mem_of_mem_take h2)
              exact hgr s hm
          planQualChoiceMultiset gr.choices gr.members gr.unitCost 0 0 take curPool steps
            curCost curCol accBest fun nextPool nextSteps nextCost nextCol acc2 =>
              planSnowLegGroups g avoidArtifacts groups hgroups sufS sufL sufE hsufS hsufL hsufE
                cost remCost snowNeed legNeed spend (gIdx + 1) (by omega)
                nextPool nextSteps nextCost nextCol acc2 nextRem hnextRem
      else
        if curPool.canPay cost spend then
          recordPlanBest curCost curCol steps best?
        else if remCost.symbols.isEmpty then
          best?
        else
          ManaPool.foldSnowLegExactPayments snowNeed legNeed remCost spend curPool #[] best?
            (fun acc => planPruned curCost curCol acc) fun poolAfterSL _ acc =>
              if planPruned curCost curCol acc then acc
              else
                match g.planPreparedNoSnowLeg poolAfterSL remPrepared hrem remCost spend
                    (avoidArtifacts := avoidArtifacts) with
                | none => acc
                | some remPl =>
                  let fullSteps := steps ++ remPl.steps
                  let (c, col) := planStepsCostAndColored g avoidArtifacts fullSteps
                  recordPlanBest c col fullSteps acc
termination_by groups.size - gIdx

/-- Compute an optimal concrete `ManaPlan` over `sources` paying `cost` from
`pool`, preserving `{S}`/`{L}` source requirements (CR 107.4h) and minimizing
creature/artifact taps while dropping redundant multi-unit sources. -/
def planPrepared (g : Game) (pool : ManaPool) (sources : Array PreparedManaSource)
    (hsrc : ∀ s ∈ sources, s.Valid)
    (cost : ManaCost) (spend : ManaSpend := {}) (avoidArtifacts : Bool := false) :
    Option ManaPlan :=
  if pool.canPay cost spend then
    some { steps := #[] }
  else if costHasSnowOrLegendary cost then
    let (snowNeed, legNeed) := ManaPool.snowAndLegendaryCounts cost.symbols
    let remCost := cost.withoutSnowAndLegendary
    let part := planPartitionSnowLegGroups g avoidArtifacts sources remCost spend
    have hPart := planPartitionSnowLegGroups_valid g avoidArtifacts sources hsrc remCost spend 0 #[] #[]
      (fun _ h => by simp at h) (fun _ h => by simp at h)
    let groups := sortPlanSnowLegGroups part.1
    have hGroups : ∀ gr ∈ groups, ∀ s ∈ gr.members, s.Valid :=
      sortPlanSnowLegGroups_valid part.1 hPart.1 0 #[] (fun _ h => by simp at h)
    let others := part.2
    let sufS := buildSuffixSums groups.size fun i hi => (groups[i]'hi).members.size * (groups[i]'hi).maxS
    let sufL := buildSuffixSums groups.size fun i hi => (groups[i]'hi).members.size * (groups[i]'hi).maxL
    let sufE := buildSuffixSums groups.size fun i hi => (groups[i]'hi).members.size * (groups[i]'hi).maxE
    (planSnowLegGroups g avoidArtifacts groups hGroups sufS sufL sufE
      (buildSuffixSums_size _ _) (buildSuffixSums_size _ _) (buildSuffixSums_size _ _)
      cost remCost snowNeed legNeed spend 0 (Nat.zero_le _) pool #[] 0 0 none others hPart.2).map
      fun (_, _, rawSteps) => { steps := orderPlanSteps g avoidArtifacts rawSteps #[] }
  else
    g.planPreparedNoSnowLeg pool sources hsrc cost spend (avoidArtifacts := avoidArtifacts)

/-- Equivalence-class signature for critical mana sources when checking/planning
post-mana cost preservation (uses `effectiveCrewPowerInt`, CR 601.2g–h / 702.122a). -/
abbrev PostManaSourceKey :=
  Bool × Bool × Bool × Bool × Bool × Int × Array Bool ×
    Array (Array ManaType × Array ManaUnit × Option ManaSpendRestriction × Array SpellRiderSpec)

def postManaSourceKey (g : Game) (p : PlayerId) (prop : ProposedSpell)
    (allPicks : Array CostPick) (sacSrc discSrc : Bool)
    (o : GameObject) (choices : Array TapManaChoice) : PostManaSourceKey :=
  let pickMask :=
    allPicks.map fun pk =>
      g.costPickAllows p prop.sourceId pk o
        (tapSource := prop.tapSource)
        (sacrificeOrExileSource := sacSrc)
        (discardOrExileHandSource := discSrc)
        (untapSource := prop.untapSource && !prop.untapSourcePaid)
  let effPow : Int :=
    match prop.sourceId with
    | some sid => g.effectiveCrewPowerInt o sid
    | none => g.power o
  (some o.id == prop.sourceId, o.attachedTo == prop.sourceId,
    prop.teamworkCreatures.contains o.id,
    g.isCreature o, g.isArtifact o, effPow, pickMask,
    choices.map (fun (ch : TapManaChoice) => (ch.baseAdded, ch.extraRed, ch.restriction, ch.riders)))

def proposalPostManaCritInfo (prop : ProposedSpell) :
    Array CostPick × Bool × Bool :=
  let allPicks : Array CostPick :=
    if prop.kind != .activatedAbility then #[]
    else
      match prop.activation with
      | some ab =>
        costPicksWithSacrificeOther (costPicksOf ab)
          (prop.needsSacrificeOther || ab.cost.sacrificeAnotherCreatureOrArtifact)
      | none => #[]
  let sacSrc :=
    prop.sacrificeSource ||
      prop.activation.any (fun ab => ab.cost.sacrificeSource || ab.cost.exileSourceFromBattlefield)
  let discSrc :=
    prop.discardSource ||
      prop.activation.any (fun ab => ab.cost.discardSource || ab.cost.exileSourceFromHand)
  (allPicks, sacSrc, discSrc)

def isCriticalPostManaSource (g : Game) (p : PlayerId) (prop : ProposedSpell)
    (allPicks : Array CostPick) (sacSrc discSrc : Bool) (o : GameObject) : Bool :=
  g.isCreature o || g.isArtifact o ||
    (prop.tapSource && prop.sourceId == some o.id) ||
    prop.teamworkCreatures.contains o.id ||
    allPicks.any fun pk =>
      match pk with
      | .custom (.tapObjects ..) | .custom (.or _) =>
        g.costPickAllows p prop.sourceId pk o
          (tapSource := prop.tapSource)
          (sacrificeOrExileSource := sacSrc)
          (discardOrExileHandSource := discSrc)
          (untapSource := prop.untapSource && !prop.untapSourcePaid)
      | _ => false

def partitionPrepared (pred : PreparedManaSource → Bool)
    (arr : Array PreparedManaSource) (idx : Nat)
    (yesAcc noAcc : Array PreparedManaSource) :
    Array PreparedManaSource × Array PreparedManaSource :=
  if hi : idx < arr.size then
    let s := arr[idx]'hi
    if pred s then partitionPrepared pred arr (idx + 1) (yesAcc.push s) noAcc
    else partitionPrepared pred arr (idx + 1) yesAcc (noAcc.push s)
  else (yesAcc, noAcc)
termination_by arr.size - idx

theorem partitionPrepared_valid (pred : PreparedManaSource → Bool)
    (arr : Array PreparedManaSource) (harr : ∀ s ∈ arr, s.Valid) (idx : Nat)
    (yesAcc noAcc : Array PreparedManaSource)
    (hyes : ∀ s ∈ yesAcc, s.Valid) (hno : ∀ s ∈ noAcc, s.Valid) :
    let res := partitionPrepared pred arr idx yesAcc noAcc
    (∀ s ∈ res.1, s.Valid) ∧ (∀ s ∈ res.2, s.Valid) := by
  unfold partitionPrepared
  split
  · rename_i hi
    dsimp only
    split
    · apply partitionPrepared_valid pred arr harr (idx + 1) _ noAcc _ hno
      intro s hs
      rcases Array.mem_push.mp hs with h1 | rfl
      · exact hyes s h1
      · exact harr _ (Array.getElem_mem hi)
    · apply partitionPrepared_valid pred arr harr (idx + 1) yesAcc _ hyes _
      intro s hs
      rcases Array.mem_push.mp hs with h1 | rfl
      · exact hno s h1
      · exact harr _ (Array.getElem_mem hi)
  · exact ⟨hyes, hno⟩
termination_by arr.size - idx

private def findChoiceTapPlan (s : PreparedManaSource) (hs : s.Valid)
    (curPool : ManaPool) (curVec : ManaVec) (hcur : curVec.Valid)
    (chosenIds : Array ObjectId) (chosenSteps : Array (GameObject × TapManaChoice))
    (needPlan : Bool)
    (cont : ManaPool → (v : ManaVec) → v.Valid → Array ObjectId →
      Array (GameObject × TapManaChoice) → Option ManaPlan)
    (j : Nat) : Option ManaPlan :=
  if hj : j < s.spendableChoices.size then
    let entry := s.spendableChoices[j]'hj
    have hentry := hs.2.1 entry (Array.getElem_mem hj)
    let ch := s.choices[entry.2.2]'hentry.2.2
    let nextPool := ch.applyToPool curPool
    let nextSteps := if needPlan then chosenSteps.push (s.obj, ch) else chosenSteps
    match cont nextPool (manaVecAdd curVec entry.1 hcur hentry.1)
        (manaVecAdd_valid curVec entry.1 hcur hentry.1) (chosenIds.push s.obj.id) nextSteps with
    | some pl => some pl
    | none => findChoiceTapPlan s hs curPool curVec hcur chosenIds chosenSteps needPlan cont (j + 1)
  else none
termination_by s.spendableChoices.size - j

private def findCostPreservingGo (g : Game) (p : PlayerId) (prop : ProposedSpell)
    (cost : ManaCost) (spend : ManaSpend) (pc : ParsedManaCost) (hpc : pc.Valid)
    (freeArr : Array PreparedManaSource) (hfree : ∀ s ∈ freeArr, s.Valid)
    (keyedCrit : Array (PreparedManaSource × PostManaSourceKey))
    (hcrit : ∀ entry ∈ keyedCrit, entry.1.Valid)
    (avoidArtifacts needPlan : Bool)
    (curPool : ManaPool) (curVec : ManaVec) (hcur : curVec.Valid)
    (chosenIds : Array ObjectId) (chosenSteps : Array (GameObject × TapManaChoice))
    (skippedKeys : Array PostManaSourceKey) (idx : Nat) : Option ManaPlan :=
  if !g.tapPreservesPostManaCosts p prop chosenIds then none
  else if canPayPreparedExact curPool freeArr hfree cost spend then
    if !needPlan then some { steps := #[] }
    else
      match g.planPrepared curPool freeArr hfree cost spend (avoidArtifacts := avoidArtifacts) with
      | some freePlan => some { steps := chosenSteps ++ freePlan.steps }
      | none => none
  else
    let remPrepared := (keyedCrit.extract idx keyedCrit.size).map (·.1)
    have hrem : ∀ s ∈ remPrepared ++ freeArr, s.Valid := by
      intro s hs
      rcases Array.mem_append.mp hs with h1 | h2
      · rcases Array.mem_map.mp h1 with ⟨entry, hentry, rfl⟩
        have hmem : entry ∈ keyedCrit := by
          rw [Array.mem_def] at hentry ⊢
          rw [Array.toList_extract] at hentry
          exact List.mem_of_mem_drop (List.mem_of_mem_take hentry)
        exact hcrit entry hmem
      · exact hfree s h2
    if !canPayPreparedExact curPool (remPrepared ++ freeArr) hrem cost spend then none
    else if hidx : idx < keyedCrit.size then
      let entry := keyedCrit[idx]'hidx
      let s := entry.1
      let k := entry.2
      have hs : s.Valid := hcrit entry (Array.getElem_mem hidx)
      let tryTap : Option ManaPlan :=
        if skippedKeys.contains k then none
        else
          findChoiceTapPlan s hs curPool curVec hcur chosenIds chosenSteps needPlan
            (fun nextPool nextVec hnextVec nextIds nextSteps =>
              findCostPreservingGo g p prop cost spend pc hpc freeArr hfree keyedCrit hcrit
                avoidArtifacts needPlan nextPool nextVec hnextVec nextIds nextSteps skippedKeys (idx + 1))
            0
      match tryTap with
      | some pl => some pl
      | none =>
        let nextSkip := if skippedKeys.contains k then skippedKeys else skippedKeys.push k
        findCostPreservingGo g p prop cost spend pc hpc freeArr hfree keyedCrit hcrit
          avoidArtifacts needPlan curPool curVec hcur chosenIds chosenSteps nextSkip (idx + 1)
    else none
termination_by keyedCrit.size - idx

/-- Core cost-preserving subset / plan solver shared by
`hasCostPreservingPaymentSubset` and `planManaPayment` (CR 601.2g–h).
Prepares each source once, solves non-critical sources via compact flow, and
collapses skipped identical critical sources using `effectiveCrewPowerInt`. -/
def findCostPreservingPrepared? (g : Game) (pool : ManaPool) (cost : ManaCost)
    (prepared : Array PreparedManaSource) (hprep : ∀ s ∈ prepared, s.Valid)
    (spend : ManaSpend) (prop? : Option (PlayerId × ProposedSpell))
    (preTappedIds : Array ObjectId := #[])
    (avoidArtifacts : Bool := false)
    (needPlan : Bool := false) : Option ManaPlan :=
  let pc := parseManaCost cost spend
  have hpc : pc.Valid := parseManaCost_valid cost spend
  let poolVec := pool.spendableVec spend
  have hpool : poolVec.Valid := pool.spendableVec_valid spend
  match prop? with
  | none =>
    if needPlan then g.planPrepared pool prepared hprep cost spend (avoidArtifacts := avoidArtifacts)
    else if canPayPreparedExact pool prepared hprep cost spend then some { steps := #[] }
    else none
  | some (p, prop) =>
    if !g.tapPreservesPostManaCosts p prop preTappedIds then none
    else if g.tapPreservesPostManaCosts p prop (preTappedIds ++ prepared.map (·.obj.id)) then
      if needPlan then g.planPrepared pool prepared hprep cost spend (avoidArtifacts := avoidArtifacts)
      else if canPayPreparedExact pool prepared hprep cost spend then some { steps := #[] }
      else none
    else
      let (allPicks, sacSrc, discSrc) := proposalPostManaCritInfo prop
      let pred (s : PreparedManaSource) : Bool :=
        isCriticalPostManaSource g p prop allPicks sacSrc discSrc s.obj
      let part := partitionPrepared pred prepared 0 #[] #[]
      have hPart := partitionPrepared_valid pred prepared hprep 0 #[] #[]
        (fun _ h => by simp at h) (fun _ h => by simp at h)
      let critArr := part.1
      let freeArr := part.2
      let keyedCrit : Array (PreparedManaSource × PostManaSourceKey) :=
        critArr.map fun s => (s, postManaSourceKey g p prop allPicks sacSrc discSrc s.obj s.choices)
      have hcrit : ∀ entry ∈ keyedCrit, entry.1.Valid := by
        intro entry hentry
        rcases Array.mem_map.mp hentry with ⟨s, hs, rfl⟩
        exact hPart.1 s hs
      findCostPreservingGo g p prop cost spend pc hpc freeArr hPart.2 keyedCrit hcrit
        avoidArtifacts needPlan pool poolVec hpool preTappedIds #[] #[] 0

/-- Whether some subset of `sources` (combined with `preTappedIds` and `pool`)
pays `cost` while preserving `prop?`'s unpaid post-mana `.crew` and tap
`CostPick` costs (CR 601.2g–h). Collapses skipped identical sources so 20+
homogeneous dorks/artifacts never branch exponentially. -/
def hasCostPreservingPaymentSubset (g : Game) (pool : ManaPool) (cost : ManaCost)
    (sources : Array (GameObject × Array ManaType))
    (spend : ManaSpend := {})
    (prop? : Option (PlayerId × ProposedSpell) := none)
    (preTappedIds : Array ObjectId := #[]) : Bool :=
  let activeProp? := prop?.map (·.2)
  let prepared := prepareSourcesValid g sources cost spend activeProp? false
  (findCostPreservingPrepared? g pool cost prepared
    (prepareSourcesValid_valid g sources cost spend activeProp? false)
    spend prop? preTappedIds (needPlan := false)).isSome

/-- Plan a complete sequence of plain `{T}` mana activations to pay `prop` while
preserving `prop`'s unpaid post-mana costs (CR 601.2g–h). Returns `some plan`
with `plan.steps` empty if the pool already pays `prop.cost`, or `none` if plain
sources cannot pay `prop.cost`. -/
def planManaPayment (g : Game) (p : PlayerId) (prop : ProposedSpell) : Option ManaPlan :=
  let spend := g.proposedManaSpend prop
  let pool : ManaPool := ((g.findPlayer? p).map Player.manaPool).getD {}
  if pool.canPay prop.cost spend then some { steps := #[] }
  else
    let sources := g.manaSourcesForProposed p prop
    let avoidArtifacts : Bool :=
      prop.kind == .activatedAbility &&
        prop.activation.any (fun ab => (costPicksOf ab).contains .tapTwoUntappedArtifacts)
    let prepared := prepareSourcesValid g sources prop.cost spend (some prop) true
    findCostPreservingPrepared? g pool prop.cost prepared
      (prepareSourcesValid_valid g sources prop.cost spend (some prop) true)
      spend (some (p, prop)) #[] (avoidArtifacts := avoidArtifacts) (needPlan := true)

/-- Plan a complete sequence of plain `{T}` mana activations to pay a standalone
`cost` (e.g. ward or resolution mana payment, CR 605.3a / 702.21a). -/
def planStandaloneManaPayment (g : Game) (p : PlayerId) (cost : ManaCost)
    (spend : ManaSpend := {}) : Option ManaPlan :=
  let effSpend := g.withSpendAsAnyColor p spend none
  let pool : ManaPool := ((g.findPlayer? p).map Player.manaPool).getD {}
  if pool.canPay cost effSpend then some { steps := #[] }
  else
    let rawSources := g.manaSources p
    let prepared := prepareSourcesValid g rawSources cost effSpend none true
    g.planPrepared pool prepared (prepareSourcesValid_valid g rawSources cost effSpend none true)
      cost effSpend (avoidArtifacts := false)

/-- Next plain `{T}` mana choice to activate for `prop` (supporting both
`.tapForMana` single-type taps and mixed-color `.combination` tuples via
`.activateManaAbility`). -/
def preferredManaTapChoice (g : Game) (p : PlayerId) (prop : ProposedSpell) :
    Option (GameObject × TapManaChoice) :=
  let spend := g.proposedManaSpend prop
  let pool : ManaPool := ((g.findPlayer? p).map Player.manaPool).getD {}
  let avoidArtifacts : Bool :=
    prop.kind == .activatedAbility &&
      prop.activation.any (fun ab => (costPicksOf ab).contains .tapTwoUntappedArtifacts)
  let planned? : Option (GameObject × TapManaChoice) :=
    match g.planManaPayment p prop with
    | some plan =>
      if plan.steps.isEmpty then none
      else
        let helpful := plan.steps.filter (fun (_, ch) => choiceHelpsPay pool ch prop.cost spend)
        let cands := if helpful.isEmpty then plan.steps else helpful
        let pc := parseManaCost prop.cost spend
        have hpc : pc.Valid := parseManaCost_valid prop.cost spend
        let poolVec := pool.spendableVec spend
        have hpool : poolVec.Valid := pool.spendableVec_valid spend
        let anyColorNeed : Bool :=
          (List.finRange 5).any (fun ci =>
            pc.fixedNeed[ci.val]'(by have := hpc.1; unfold ManaVec.Valid at this; omega) >
              poolVec[ci.val]'(by unfold ManaVec.Valid at hpool; omega)) ||
            !pc.hybrids.isEmpty || !pc.twobrids.isEmpty
        let meetsRequiredColor (ch : TapManaChoice) : Bool :=
          match ch.primaryType with
          | .colorless => (spend.spendAsAnyType || spend.spendAsAnyColor) && anyColorNeed
          | .colored c =>
            let i := manaTypeIdx (.colored c)
            have hi : i < 6 := manaTypeIdx_lt_six _
            pc.fixedNeed[i]'(by have := hpc.1; unfold ManaVec.Valid at this; omega) >
                poolVec[i]'(by unfold ManaVec.Valid at hpool; omega) ||
              pc.hybrids.any (fun (a, b, _) => a == i || b == i) ||
              pc.twobrids.any (fun (ci, _) => ci == i) ||
              ((spend.spendAsAnyType || spend.spendAsAnyColor || spend.spendColorAsAny.contains c) && anyColorNeed)
        cands.foldl (fun acc (src, ch) =>
          match acc with
          | none => some (src, ch)
          | some (bestSrc, bestCh) =>
            if g.betterManaTap src ch.primaryType bestSrc bestCh.primaryType (avoidArtifacts := avoidArtifacts) then
              some (src, ch)
            else if g.betterManaTap bestSrc bestCh.primaryType src ch.primaryType (avoidArtifacts := avoidArtifacts) then
              acc
            else if meetsRequiredColor ch && !meetsRequiredColor bestCh then
              some (src, ch)
            else acc) none
    | none => none
  planned?.orElse fun _ =>
    let sources := g.manaSourcesForProposed p prop
    let safeSources := sources.filter (fun (src, _) => g.tapPreservesPostManaCosts p prop #[src.id])
    let pickFrom (candSources : Array (GameObject × Array ManaType))
        (poolSources : Array (GameObject × Array ManaType)) : Option (GameObject × TapManaChoice) :=
      candSources.foldl (fun acc (src, types) =>
        let others := poolSources.filter (fun (o, _) => o.id != src.id) |>.toList
        match g.preferredManaChoice p src types prop.cost others spend (some prop) with
        | none => acc
        | some ch =>
          match acc with
          | none => some (src, ch)
          | some (bestSrc, bestCh) =>
            if g.betterManaTap src ch.primaryType bestSrc bestCh.primaryType (avoidArtifacts := avoidArtifacts) then
              some (src, ch)
            else acc) none
    (if safeSources.isEmpty then none else pickFrom safeSources safeSources).orElse
      (fun _ => pickFrom sources sources)

/-- Next source to tap for `prop` (CR 601.2g–h). -/
def preferredManaTap (g : Game) (p : PlayerId) (prop : ProposedSpell) :
    Option (GameObject × ManaType) :=
  (g.preferredManaTapChoice p prop).map (fun (src, ch) => (src, ch.primaryType))

end Game
end Mtg.Engine
