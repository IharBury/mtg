import Mtg.Engine.Game.Casting
import Mtg.Engine.Game.LandsAndMana
import Mtg.Engine.Game.ManaSolver.FlowNet

/-!
# Mana Solver Core: Prepared Sources, Feasibility & `maxAffordableX` (CR 106 / 107.3a)

Game-level `PreparedManaSource` preparation, `canPayPrepared` / `canPayFromSources`
and spell/ability/Morph/Impending wrappers, and `maxAffordableX` built on the
pure `Mtg.Engine.Mana`-only min-cost max-flow core in `Game.ManaSolver.FlowNet`.
-/

namespace Mtg.Engine
namespace Game

/-! ### Tap-Choice Spendable Vectors -/

/-- Spendable mana count vector produced by activating `ch` under `spend`. -/
def TapManaChoice.spendableVec (ch : TapManaChoice) (spend : ManaSpend) : ManaVec :=
  let v0 :=
    if ch.restriction.all (·.allows spend) then
      addManaTypesToVec (ch.baseAdded.filter spend.allowsManaType) 0 manaVecZero manaVecZero_valid
    else manaVecZero
  have hv0 : v0.Valid := by
    dsimp only [v0]
    split
    · exact addManaTypesToVec_valid _ _ _ _
    · exact manaVecZero_valid
  addSpendableUnitsToVec ch.extraRed spend 0 v0 hv0

theorem TapManaChoice.spendableVec_valid (ch : TapManaChoice) (spend : ManaSpend) :
    (ch.spendableVec spend).Valid :=
  addSpendableUnitsToVec_valid _ _ _ _ _

/-! ### Prepared Mana Sources -/

/-- Precomputed plain `{T}` mana source for a solver call (`tapChoicesForSource`
evaluated once per source). -/
structure PreparedManaSource where
  obj : GameObject
  rawTypes : Array ManaType
  choices : Array TapManaChoice
  /-- Non-dominated spendable choices `(vec, total, choiceIdx)` with `total > 0`. -/
  spendableChoices : Array (ManaVec × Nat × Nat)
  isSingleUnit : Bool
  singleMask : Nat
  /-- Preferred `choices` index for each mana type `0..5` when `isSingleUnit`. -/
  singleChoiceIdx : Array (Option Nat)
  maxSpendable : Nat
deriving Inhabited

/-- Structural validity invariant for a `PreparedManaSource`. -/
def PreparedManaSource.Valid (ps : PreparedManaSource) : Prop :=
  0 < ps.spendableChoices.size ∧
  (∀ entry ∈ ps.spendableChoices, entry.1.Valid ∧ entry.2.1 > 0 ∧ entry.2.2 < ps.choices.size) ∧
  ps.singleChoiceIdx.size = 6 ∧
  (∀ opt ∈ ps.singleChoiceIdx, ∀ cIdx, opt = some cIdx → cIdx < ps.choices.size)

theorem PreparedManaSource.Valid.choices_pos {ps : PreparedManaSource} (h : ps.Valid) :
    0 < ps.choices.size := by
  have hmem : ps.spendableChoices[0]'h.1 ∈ ps.spendableChoices := Array.getElem_mem h.1
  have hlt := (h.2.1 _ hmem).2.2
  omega

private def collectRawSpendable (choices : Array TapManaChoice) (spend : ManaSpend)
    (idx : Nat) (raw : Array (ManaVec × Nat × Nat)) (maxSp : Nat) :
    Array (ManaVec × Nat × Nat) × Nat :=
  if h : idx < choices.size then
    let ch := choices[idx]'h
    let v := ch.spendableVec spend
    let hv := ch.spendableVec_valid spend
    let tot := manaVecTotal v hv
    if tot > 0 then
      collectRawSpendable choices spend (idx + 1) (raw.push (v, tot, idx)) (max maxSp tot)
    else
      collectRawSpendable choices spend (idx + 1) raw maxSp
  else (raw, maxSp)
termination_by choices.size - idx

private theorem collectRawSpendable_entries (choices : Array TapManaChoice) (spend : ManaSpend)
    (idx : Nat) (raw : Array (ManaVec × Nat × Nat)) (maxSp : Nat)
    (hraw : ∀ e ∈ raw, e.1.Valid ∧ e.2.1 > 0 ∧ e.2.2 < choices.size) :
    ∀ e ∈ (collectRawSpendable choices spend idx raw maxSp).1,
      e.1.Valid ∧ e.2.1 > 0 ∧ e.2.2 < choices.size := by
  unfold collectRawSpendable
  split
  · rename_i h
    dsimp only
    split
    · rename_i htot
      apply collectRawSpendable_entries
      intro e he
      rcases Array.mem_push.mp he with hmem | rfl
      · exact hraw e hmem
      · exact ⟨TapManaChoice.spendableVec_valid _ _, htot, h⟩
    · exact collectRawSpendable_entries choices spend (idx + 1) raw maxSp hraw
  · exact hraw
termination_by choices.size - idx

private def preferSingleTapChoice (cur prev : TapManaChoice) (tIdx : Nat) : Bool :=
  let curExact := cur.singleTapType? == some (idxManaType tIdx)
  let prevExact := prev.singleTapType? == some (idxManaType tIdx)
  (curExact && !prevExact) ||
    (curExact == prevExact && cur.singleTapType?.isSome && prev.singleTapType?.isNone)

private def buildSingleChoiceIdxs (choices : Array TapManaChoice)
    (raw : Array (ManaVec × Nat × Nat))
    (hraw : ∀ e ∈ raw, e.1.Valid ∧ e.2.1 > 0 ∧ e.2.2 < choices.size)
    (i : Nat) (mask : Nat) (choiceIdxs : Array (Option Nat))
    (hsz : choiceIdxs.size = 6)
    (hidxs : ∀ opt ∈ choiceIdxs, ∀ cIdx, opt = some cIdx → cIdx < choices.size) :
    Nat × Array (Option Nat) :=
  if hi : i < raw.size then
    let entry := raw[i]'hi
    have hentry := hraw entry (Array.getElem_mem hi)
    let v := entry.1
    let idx := entry.2.2
    match hsingle : manaVecSingleIdx? v hentry.1 with
    | none =>
      buildSingleChoiceIdxs choices raw hraw (i + 1) mask choiceIdxs hsz hidxs
    | some tIdx =>
      have htIdx : tIdx < 6 := manaVecSingleIdx?_lt_six v hentry.1 tIdx hsingle
      have htIdx' : tIdx < choiceIdxs.size := by rw [hsz]; exact htIdx
      let mask' := mask ||| (1 <<< tIdx)
      let ch := choices[idx]'hentry.2.2
      let prefer : Bool :=
        match hcur : choiceIdxs[tIdx]'htIdx' with
        | none => true
        | some prevIdx =>
          have hprev : prevIdx < choices.size :=
            hidxs (choiceIdxs[tIdx]'htIdx') (Array.getElem_mem htIdx') prevIdx hcur
          preferSingleTapChoice ch (choices[prevIdx]'hprev) tIdx
      match prefer with
      | true =>
        let choiceIdxs' := choiceIdxs.set tIdx (some idx) htIdx'
        have hsz' : choiceIdxs'.size = 6 := by simp [choiceIdxs', hsz]
        have hidxs' : ∀ opt ∈ choiceIdxs', ∀ cIdx, opt = some cIdx → cIdx < choices.size := by
          intro opt hopt cIdx heq
          rcases Array.mem_or_eq_of_mem_set hopt with hmem | rfl
          · exact hidxs opt hmem cIdx heq
          · cases heq; exact hentry.2.2
        buildSingleChoiceIdxs choices raw hraw (i + 1) mask' choiceIdxs' hsz' hidxs'
      | false =>
        buildSingleChoiceIdxs choices raw hraw (i + 1) mask' choiceIdxs hsz hidxs
  else (mask, choiceIdxs)
termination_by raw.size - i

private theorem buildSingleChoiceIdxs_valid (choices : Array TapManaChoice)
    (raw : Array (ManaVec × Nat × Nat))
    (hraw : ∀ e ∈ raw, e.1.Valid ∧ e.2.1 > 0 ∧ e.2.2 < choices.size)
    (i : Nat) (mask : Nat) (choiceIdxs : Array (Option Nat))
    (hsz : choiceIdxs.size = 6)
    (hidxs : ∀ opt ∈ choiceIdxs, ∀ cIdx, opt = some cIdx → cIdx < choices.size) :
    let res := (buildSingleChoiceIdxs choices raw hraw i mask choiceIdxs hsz hidxs).2
    res.size = 6 ∧ ∀ opt ∈ res, ∀ cIdx, opt = some cIdx → cIdx < choices.size := by
  unfold buildSingleChoiceIdxs
  split
  · dsimp only
    split
    · exact buildSingleChoiceIdxs_valid choices raw hraw (i + 1) mask choiceIdxs hsz hidxs
    · split
      · exact buildSingleChoiceIdxs_valid choices raw hraw (i + 1) _ _ _ _
      · exact buildSingleChoiceIdxs_valid choices raw hraw (i + 1) _ choiceIdxs hsz hidxs
  · exact ⟨hsz, hidxs⟩
termination_by raw.size - i

private def dedupSpendable (choices : Array TapManaChoice)
    (raw : Array (ManaVec × Nat × Nat))
    (hraw : ∀ e ∈ raw, e.1.Valid ∧ e.2.1 > 0 ∧ e.2.2 < choices.size)
    (i : Nat) (dedup : Array (ManaVec × Nat × Nat))
    (hdedup : ∀ e ∈ dedup, e.1.Valid ∧ e.2.1 > 0 ∧ e.2.2 < choices.size) :
    Array (ManaVec × Nat × Nat) :=
  if hi : i < raw.size then
    let entry := raw[i]'hi
    have hentry := hraw entry (Array.getElem_mem hi)
    let v := entry.1
    let idx := entry.2.2
    match hfind : dedup.findIdx? (fun (dv, _, _) => dv == v) with
    | none =>
      let dedup' := dedup.push entry
      have hdedup' : ∀ e ∈ dedup', e.1.Valid ∧ e.2.1 > 0 ∧ e.2.2 < choices.size := by
        intro e he
        rcases Array.mem_push.mp he with hmem | rfl
        · exact hdedup e hmem
        · exact hentry
      dedupSpendable choices raw hraw (i + 1) dedup' hdedup'
    | some j =>
      have hj : j < dedup.size := (Array.findIdx?_eq_some_iff_getElem.mp hfind).1
      let prevEntry := dedup[j]'hj
      have hprev := (hdedup prevEntry (Array.getElem_mem hj)).2.2
      if (choices[idx]'hentry.2.2).singleTapType?.isSome &&
          (choices[prevEntry.2.2]'hprev).singleTapType?.isNone then
        let dedup' := dedup.set j entry hj
        have hdedup' : ∀ e ∈ dedup', e.1.Valid ∧ e.2.1 > 0 ∧ e.2.2 < choices.size := by
          intro e he
          rcases Array.mem_or_eq_of_mem_set he with hmem | rfl
          · exact hdedup e hmem
          · exact hentry
        dedupSpendable choices raw hraw (i + 1) dedup' hdedup'
      else
        dedupSpendable choices raw hraw (i + 1) dedup hdedup
  else dedup
termination_by raw.size - i

private theorem dedupSpendable_valid (choices : Array TapManaChoice)
    (raw : Array (ManaVec × Nat × Nat))
    (hraw : ∀ e ∈ raw, e.1.Valid ∧ e.2.1 > 0 ∧ e.2.2 < choices.size)
    (i : Nat) (dedup : Array (ManaVec × Nat × Nat))
    (hdedup : ∀ e ∈ dedup, e.1.Valid ∧ e.2.1 > 0 ∧ e.2.2 < choices.size) :
    (∀ e ∈ dedupSpendable choices raw hraw i dedup hdedup,
      e.1.Valid ∧ e.2.1 > 0 ∧ e.2.2 < choices.size) ∧
    (0 < dedup.size ∨ i < raw.size → 0 < (dedupSpendable choices raw hraw i dedup hdedup).size) := by
  unfold dedupSpendable
  split
  · rename_i hi
    dsimp only
    split
    · have ih := dedupSpendable_valid choices raw hraw (i + 1) (dedup.push (raw[i]'hi)) (by
        intro e he
        rcases Array.mem_push.mp he with hmem | rfl
        · exact hdedup e hmem
        · exact hraw _ (Array.getElem_mem hi))
      refine ⟨ih.1, fun _ => ih.2 (Or.inl (by simp))⟩
    · rename_i j hfind
      have hj : j < dedup.size := (Array.findIdx?_eq_some_iff_getElem.mp hfind).1
      split
      · have ih := dedupSpendable_valid choices raw hraw (i + 1) (dedup.set j (raw[i]'hi) hj) (by
          intro e he
          rcases Array.mem_or_eq_of_mem_set he with hmem | rfl
          · exact hdedup e hmem
          · exact hraw _ (Array.getElem_mem hi))
        refine ⟨ih.1, fun _ => ih.2 (Or.inl (by simp; omega))⟩
      · have ih := dedupSpendable_valid choices raw hraw (i + 1) dedup hdedup
        refine ⟨ih.1, fun _ => ih.2 (Or.inl (by omega))⟩
  · rename_i hi
    refine ⟨hdedup, fun h => ?_⟩
    rcases h with hpos | hlt
    · exact hpos
    · exact absurd hlt hi
termination_by raw.size - i

private def isStrictlyDominatedIn (choices : Array TapManaChoice)
    (dedup : Array (ManaVec × Nat × Nat))
    (hdedup : ∀ e ∈ dedup, e.1.Valid ∧ e.2.1 > 0 ∧ e.2.2 < choices.size)
    (v : ManaVec) (hv : v.Valid) (j : Nat) : Bool :=
  if hj : j < dedup.size then
    let e2 := dedup[j]'hj
    let hv2 := (hdedup e2 (Array.getElem_mem hj)).1
    if e2.1 != v && manaVecGe e2.1 v hv2 hv then true
    else isStrictlyDominatedIn choices dedup hdedup v hv (j + 1)
  else false
termination_by dedup.size - j

private def filterNonDominatedLoop (choices : Array TapManaChoice)
    (dedup : Array (ManaVec × Nat × Nat))
    (hdedup : ∀ e ∈ dedup, e.1.Valid ∧ e.2.1 > 0 ∧ e.2.2 < choices.size)
    (i : Nat) (acc : Array (ManaVec × Nat × Nat)) : Array (ManaVec × Nat × Nat) :=
  if hi : i < dedup.size then
    let e := dedup[i]'hi
    let he := hdedup e (Array.getElem_mem hi)
    let acc' := if !isStrictlyDominatedIn choices dedup hdedup e.1 he.1 0 then acc.push e else acc
    filterNonDominatedLoop choices dedup hdedup (i + 1) acc'
  else acc
termination_by dedup.size - i

private theorem filterNonDominatedLoop_valid (choices : Array TapManaChoice)
    (dedup : Array (ManaVec × Nat × Nat))
    (hdedup : ∀ e ∈ dedup, e.1.Valid ∧ e.2.1 > 0 ∧ e.2.2 < choices.size)
    (i : Nat) (acc : Array (ManaVec × Nat × Nat))
    (hacc : ∀ e ∈ acc, e.1.Valid ∧ e.2.1 > 0 ∧ e.2.2 < choices.size) :
    ∀ e ∈ filterNonDominatedLoop choices dedup hdedup i acc,
      e.1.Valid ∧ e.2.1 > 0 ∧ e.2.2 < choices.size := by
  unfold filterNonDominatedLoop
  split
  · rename_i hi
    apply filterNonDominatedLoop_valid
    intro e he
    split at he
    · rcases Array.mem_push.mp he with hmem | rfl
      · exact hacc e hmem
      · exact hdedup _ (Array.getElem_mem hi)
    · exact hacc e he
  · exact hacc
termination_by dedup.size - i

/-- Prepare one source's plain `{T}` choices under `(cost, spend, prop?)`,
filtering out choices that produce zero spendable mana and pruning strictly
dominated vectors. -/
def prepareManaSource (g : Game) (src : GameObject) (types : Array ManaType)
    (cost : ManaCost) (spend : ManaSpend := {}) (prop? : Option ProposedSpell := none)
    (needSingleTapResolution : Bool := false) : Option PreparedManaSource :=
  let choices :=
    g.tapChoicesForSource src types cost
      (dedupSingleTypes := fun ts => dedupZeroReqManaTypes g src ts cost prop? spend)
      (prop? := prop?)
      (spend := spend)
      (needSingleTapResolution := needSingleTapResolution)
  if choices.isEmpty then none
  else
    let rawPair := collectRawSpendable choices spend 0 #[] 0
    let raw := rawPair.1
    let maxSp := rawPair.2
    have hraw : ∀ e ∈ raw, e.1.Valid ∧ e.2.1 > 0 ∧ e.2.2 < choices.size :=
      collectRawSpendable_entries choices spend 0 #[] 0 (fun _ h => by simp at h)
    if raw.isEmpty then none
    else if maxSp == 1 then
      let singleRes :=
        buildSingleChoiceIdxs choices raw hraw 0 0 (Array.replicate 6 none)
          (by simp) (fun opt hopt _ heq => by
            have hmem := Array.mem_replicate.mp hopt
            rw [hmem.2] at heq; cases heq)
      some {
        obj := src
        rawTypes := types
        choices
        spendableChoices := raw
        isSingleUnit := true
        singleMask := singleRes.1
        singleChoiceIdx := singleRes.2
        maxSpendable := 1
      }
    else
      let dedup := dedupSpendable choices raw hraw 0 #[] (fun _ h => by simp at h)
      have hdedup := (dedupSpendable_valid choices raw hraw 0 #[] (fun _ h => by simp at h)).1
      let nonDom := filterNonDominatedLoop choices dedup hdedup 0 #[]
      let finalChoices := if nonDom.isEmpty then dedup else nonDom
      let finalMax := finalChoices.foldl (fun m (_, tot, _) => max m tot) 0
      some {
        obj := src
        rawTypes := types
        choices
        spendableChoices := finalChoices
        isSingleUnit := false
        singleMask := 0
        singleChoiceIdx := Array.replicate 6 none
        maxSpendable := finalMax
      }

theorem prepareManaSource_valid (g : Game) (src : GameObject) (types : Array ManaType)
    (cost : ManaCost) (spend : ManaSpend) (prop? : Option ProposedSpell)
    (needSingleTapResolution : Bool) (ps : PreparedManaSource)
    (h : g.prepareManaSource src types cost spend prop? needSingleTapResolution = some ps) :
    ps.Valid := by
  unfold prepareManaSource at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hrawEmpty
      have hrawPos : 0 < (collectRawSpendable
          (g.tapChoicesForSource src types cost
            (dedupSingleTypes := fun ts => dedupZeroReqManaTypes g src ts cost prop? spend)
            (prop? := prop?) (spend := spend)
            (needSingleTapResolution := needSingleTapResolution))
          spend 0 #[] 0).1.size := by
        simp at hrawEmpty
        exact Array.size_pos_iff.mpr hrawEmpty
      let choices := g.tapChoicesForSource src types cost
        (dedupSingleTypes := fun ts => dedupZeroReqManaTypes g src ts cost prop? spend)
        (prop? := prop?) (spend := spend)
        (needSingleTapResolution := needSingleTapResolution)
      let raw := (collectRawSpendable choices spend 0 #[] 0).1
      have hrawEntries := collectRawSpendable_entries choices spend 0 #[] 0 (fun _ h => by simp at h)
      split at h
      · injection h with hps
        subst hps
        have hidxs := buildSingleChoiceIdxs_valid choices raw hrawEntries
          0 0 (Array.replicate 6 none) (by simp)
          (fun opt hopt _ heq => by
            have hmem := Array.mem_replicate.mp hopt
            rw [hmem.2] at heq; cases heq)
        exact ⟨hrawPos, hrawEntries, hidxs.1, hidxs.2⟩
      · injection h with hps
        subst hps
        have hdedupPair := dedupSpendable_valid choices raw hrawEntries
          0 #[] (fun _ h => by simp at h)
        have hdedupPos : 0 < (dedupSpendable choices raw hrawEntries 0 #[] (fun _ h => by simp at h)).size :=
          hdedupPair.2 (Or.inr hrawPos)
        have hnonDomValid := filterNonDominatedLoop_valid choices _ hdedupPair.1 0 #[] (fun _ h => by simp at h)
        refine ⟨?_, ?_, by simp, fun opt hopt _ heq => by
          have hmem := Array.mem_replicate.mp hopt
          rw [hmem.2] at heq; cases heq⟩
        · dsimp only
          split
          · exact hdedupPos
          · rename_i hne
            simp at hne
            exact Array.size_pos_iff.mpr hne
        · dsimp only
          split
          · exact hdedupPair.1
          · exact hnonDomValid

/-! ### Prepared Feasibility & Spell/Ability Wrappers -/

private def classifyPreparedSources (sources : Array PreparedManaSource)
    (hsrc : ∀ s ∈ sources, s.Valid) (idx : Nat)
    (baseVec : ManaVec) (hbase : baseVec.Valid)
    (singleMasks : Array (Nat × Nat))
    (branchGroups : Array (Array ManaVec × Nat × Nat)) :
    ManaVec × Array (Nat × Nat) × Array (Array ManaVec × Nat × Nat) :=
  if h : idx < sources.size then
    let s := sources[idx]'h
    have hs : s.Valid := hsrc s (Array.getElem_mem h)
    if s.isSingleUnit then
      let singleMasks' :=
        match hfind : singleMasks.findIdx? (·.1 == s.singleMask) with
        | some j =>
          have hj : j < singleMasks.size := (Array.findIdx?_eq_some_iff_getElem.mp hfind).1
          let (m, c) := singleMasks[j]'hj
          singleMasks.set j (m, c + 1) hj
        | none => singleMasks.push (s.singleMask, 1)
      classifyPreparedSources sources hsrc (idx + 1) baseVec hbase singleMasks' branchGroups
    else if s.spendableChoices.size == 1 then
      let e0 := s.spendableChoices[0]'hs.1
      have hv0 : e0.1.Valid := (hs.2.1 e0 (Array.getElem_mem hs.1)).1
      let baseVec' := manaVecAdd baseVec e0.1 hbase hv0
      classifyPreparedSources sources hsrc (idx + 1) baseVec'
        (manaVecAdd_valid baseVec e0.1 hbase hv0) singleMasks branchGroups
    else
      let vecs := s.spendableChoices.map (·.1)
      let branchGroups' :=
        match hfind : branchGroups.findIdx? (fun (vs, _, _) => vs == vecs) with
        | some j =>
          have hj : j < branchGroups.size := (Array.findIdx?_eq_some_iff_getElem.mp hfind).1
          let (vs, cnt, mx) := branchGroups[j]'hj
          branchGroups.set j (vs, cnt + 1, mx) hj
        | none => branchGroups.push (vecs, 1, s.maxSpendable)
      classifyPreparedSources sources hsrc (idx + 1) baseVec hbase singleMasks branchGroups'
  else (baseVec, singleMasks, branchGroups)
termination_by sources.size - idx

private theorem classifyPreparedSources_valid (sources : Array PreparedManaSource)
    (hsrc : ∀ s ∈ sources, s.Valid) (idx : Nat)
    (baseVec : ManaVec) (hbase : baseVec.Valid)
    (singleMasks : Array (Nat × Nat))
    (branchGroups : Array (Array ManaVec × Nat × Nat))
    (hbg : ∀ bg ∈ branchGroups, 0 < bg.1.size ∧ ∀ v ∈ bg.1, v.Valid) :
    let res := classifyPreparedSources sources hsrc idx baseVec hbase singleMasks branchGroups
    res.1.Valid ∧ ∀ bg ∈ res.2.2, 0 < bg.1.size ∧ ∀ v ∈ bg.1, v.Valid := by
  unfold classifyPreparedSources
  split
  · rename_i h
    dsimp only
    split
    · exact classifyPreparedSources_valid sources hsrc (idx + 1) baseVec hbase _ branchGroups hbg
    · split
      · exact classifyPreparedSources_valid sources hsrc (idx + 1) _ _ singleMasks branchGroups hbg
      · apply classifyPreparedSources_valid sources hsrc (idx + 1) baseVec hbase singleMasks _ _
        intro bg hmem
        have hs : (sources[idx]'h).Valid := hsrc _ (Array.getElem_mem h)
        split at hmem
        · rcases Array.mem_or_eq_of_mem_set hmem with h1 | rfl
          · exact hbg bg h1
          · rename_i j hfind
            have hj : j < branchGroups.size := (Array.findIdx?_eq_some_iff_getElem.mp hfind).1
            exact hbg (branchGroups[j]'hj) (Array.getElem_mem hj)
        · rcases Array.mem_push.mp hmem with h1 | rfl
          · exact hbg bg h1
          · refine ⟨by simp [hs.1], fun v hv => ?_⟩
            rcases Array.mem_map.mp hv with ⟨e, he, rfl⟩
            exact (hs.2.1 e he).1
  · exact ⟨hbase, hbg⟩
termination_by sources.size - idx

private def canPayPreparedGoGroups
    (buckets : Array SingleBucket) (pc : ParsedManaCost) (hpc : pc.Valid)
    (singleSupply : Nat)
    (branchGroups : Array (Array ManaVec × Nat × Nat))
    (hbgAll : ∀ bg ∈ branchGroups, 0 < bg.1.size ∧ ∀ v ∈ bg.1, v.Valid)
    (sufBranchMax : Array Nat) (hsufSize : sufBranchMax.size = branchGroups.size + 1)
    (gIdx : Nat) (hgIdx : gIdx ≤ branchGroups.size)
    (curBase : ManaVec) (hcur : curBase.Valid) : Bool :=
  have hgSuf : gIdx < sufBranchMax.size := by omega
  if manaVecTotal curBase hcur + singleSupply + sufBranchMax[gIdx]'hgSuf < pc.minUnits then
    false
  else if hlt : gIdx < branchGroups.size then
    let bg := branchGroups[gIdx]'hlt
    have hbg : 0 < bg.1.size ∧ ∀ v ∈ bg.1, v.Valid := hbgAll bg (Array.getElem_mem hlt)
    foldMultisetVecs bg.1 hbg.1 hbg.2 bg.2.1 false id fun addVec hadd _ _ _ =>
      canPayPreparedGoGroups buckets pc hpc singleSupply branchGroups hbgAll sufBranchMax hsufSize
        (gIdx + 1) (by omega)
        (manaVecAdd curBase addVec hcur hadd)
        (manaVecAdd_valid curBase addVec hcur hadd)
  else
    (solveFlowForParsedCost curBase hcur buckets pc hpc (findMinCost := false)).isSome
termination_by branchGroups.size - gIdx

/-- Exact feasibility check for `(poolVec, sources)` paying `pc` via compact
6-type flow + equivalence-grouped multi-unit search. -/
def canPayPrepared (poolVec : ManaVec) (hpool : poolVec.Valid)
    (sources : Array PreparedManaSource) (hsrc : ∀ s ∈ sources, s.Valid)
    (pc : ParsedManaCost) (hpc : pc.Valid) : Bool :=
  let cls := classifyPreparedSources sources hsrc 0 poolVec hpool #[] #[]
  let baseVec := cls.1
  let singleMasks := cls.2.1
  let branchGroups := cls.2.2
  have hCls := classifyPreparedSources_valid sources hsrc 0 poolVec hpool #[] #[]
    (fun _ h => by simp at h)
  let buckets : Array SingleBucket :=
    singleMasks.map fun (m, c) => { mask := m, cap := c, unitCost := 100 }
  let singleSupply := singleMasks.foldl (fun acc (_, c) => acc + c) 0
  if branchGroups.isEmpty then
    (solveFlowForParsedCost baseVec hCls.1 buckets pc hpc (findMinCost := false)).isSome
  else
    let sufBranchMax := buildSuffixSums branchGroups.size fun i hi =>
      let (_, cnt, mx) := branchGroups[i]'hi
      cnt * mx
    canPayPreparedGoGroups buckets pc hpc singleSupply branchGroups hCls.2
      sufBranchMax (buildSuffixSums_size _ _) 0 (Nat.zero_le _) baseVec hCls.1

def prepareSourcesValid (g : Game) (raw : Array (GameObject × Array ManaType))
    (cost : ManaCost) (spend : ManaSpend) (prop? : Option ProposedSpell)
    (needSingleTapResolution : Bool) : Array PreparedManaSource :=
  raw.filterMap fun (src, types) =>
    g.prepareManaSource src types cost spend prop? (needSingleTapResolution := needSingleTapResolution)

theorem prepareSourcesValid_valid (g : Game) (raw : Array (GameObject × Array ManaType))
    (cost : ManaCost) (spend : ManaSpend) (prop? : Option ProposedSpell)
    (needSingleTapResolution : Bool) :
    ∀ s ∈ prepareSourcesValid g raw cost spend prop? needSingleTapResolution, s.Valid := by
  intro s hs
  unfold prepareSourcesValid at hs
  rw [Array.mem_filterMap] at hs
  rcases hs with ⟨⟨src, types⟩, _, hprep⟩
  exact g.prepareManaSource_valid src types cost spend prop? needSingleTapResolution s hprep

/-- Reduce the non-generic symbols of `cost` using a pool of `.cantPayGeneric` mana
units (`Jegantha, the Wellspring`). Returns all minimal residual `ManaCost`s that
must be paid by generic-capable mana. -/
private def reduceCostByNonGenPoolAux (spend : ManaSpend) :
    List ManaSymbol → ManaPool → Array ManaSymbol → Array ManaCost
  | [], _, acc => #[{ symbols := acc }]
  | sym :: rest, cPool, acc =>
    match sym with
    | .generic _ | .x | .landDrop | .snow | .legendary =>
      reduceCostByNonGenPoolAux spend rest cPool (acc.push sym)
    | .colored c | .phyrexian c =>
      match cPool.spendOneUnit? (.colored c) spend with
      | some (p', _) => reduceCostByNonGenPoolAux spend rest p' acc
      | none =>
        if spend.spendAsAnyType || spend.spendAsAnyColor then
          match cPool.spendAnyUnit? spend with
          | some (p', _) => reduceCostByNonGenPoolAux spend rest p' acc
          | none => reduceCostByNonGenPoolAux spend rest cPool (acc.push sym)
        else
          let wildColors := Color.all.filter spend.spendColorAsAny.contains
          match wildColors.findSome? fun wc => cPool.spendOneUnit? (.colored wc) spend with
          | some (p', _) => reduceCostByNonGenPoolAux spend rest p' acc
          | none => reduceCostByNonGenPoolAux spend rest cPool (acc.push sym)
    | .colorless | .phyrexianColorless =>
      match cPool.spendOneUnit? .colorless spend with
      | some (p', _) => reduceCostByNonGenPoolAux spend rest p' acc
      | none =>
        if spend.spendAsAnyType then
          match cPool.spendAnyUnit? spend with
          | some (p', _) => reduceCostByNonGenPoolAux spend rest p' acc
          | none => reduceCostByNonGenPoolAux spend rest cPool (acc.push sym)
        else reduceCostByNonGenPoolAux spend rest cPool (acc.push sym)
    | .hybrid a b | .hybridPhyrexian a b =>
      let tryA := (cPool.spendOneUnit? (.colored a) spend).map Prod.fst
      let tryB := (cPool.spendOneUnit? (.colored b) spend).map Prod.fst
      match tryA, tryB with
      | some pA, some pB =>
        let rA := reduceCostByNonGenPoolAux spend rest pA acc
        let rB := reduceCostByNonGenPoolAux spend rest pB acc
        rB.foldl (fun out mc => if out.contains mc then out else out.push mc) rA
      | some pA, none => reduceCostByNonGenPoolAux spend rest pA acc
      | none, some pB => reduceCostByNonGenPoolAux spend rest pB acc
      | none, none =>
        if spend.spendAsAnyType || spend.spendAsAnyColor then
          match cPool.spendAnyUnit? spend with
          | some (p', _) => reduceCostByNonGenPoolAux spend rest p' acc
          | none => reduceCostByNonGenPoolAux spend rest cPool (acc.push sym)
        else reduceCostByNonGenPoolAux spend rest cPool (acc.push sym)
    | .colorlessHybrid c =>
      let tryC := (cPool.spendOneUnit? (.colored c) spend).map Prod.fst
      let tryCl := (cPool.spendOneUnit? .colorless spend).map Prod.fst
      match tryC, tryCl with
      | some pC, some pCl =>
        let rC := reduceCostByNonGenPoolAux spend rest pC acc
        let rCl := reduceCostByNonGenPoolAux spend rest pCl acc
        rCl.foldl (fun out mc => if out.contains mc then out else out.push mc) rC
      | some pC, none => reduceCostByNonGenPoolAux spend rest pC acc
      | none, some pCl => reduceCostByNonGenPoolAux spend rest pCl acc
      | none, none =>
        if spend.spendAsAnyType || spend.spendAsAnyColor then
          match cPool.spendAnyUnit? spend with
          | some (p', _) => reduceCostByNonGenPoolAux spend rest p' acc
          | none => reduceCostByNonGenPoolAux spend rest cPool (acc.push sym)
        else
          let wildColors := Color.all.filter spend.spendColorAsAny.contains
          match wildColors.findSome? fun wc => cPool.spendOneUnit? (.colored wc) spend with
          | some (p', _) => reduceCostByNonGenPoolAux spend rest p' acc
          | none => reduceCostByNonGenPoolAux spend rest cPool (acc.push sym)
    | .twobrid c =>
      match cPool.spendOneUnit? (.colored c) spend with
      | some (p', _) => reduceCostByNonGenPoolAux spend rest p' acc
      | none =>
        if spend.spendAsAnyType || spend.spendAsAnyColor then
          match cPool.spendAnyUnit? spend with
          | some (p', _) => reduceCostByNonGenPoolAux spend rest p' acc
          | none => reduceCostByNonGenPoolAux spend rest cPool (acc.push sym)
        else reduceCostByNonGenPoolAux spend rest cPool (acc.push sym)

def reduceCostByNonGenPool (cPool : ManaPool) (cost : ManaCost) (spend : ManaSpend) :
    Array ManaCost :=
  if cPool.units.isEmpty then #[cost]
  else
    -- Order fixed symbols before hybrids/twobrids so deterministic colored/colorless
    -- demands are greedily covered by `cPool` before branching on hybrids.
    let fixed := cost.symbols.filter fun
      | .colored _ | .phyrexian _ | .colorless | .phyrexianColorless | .snow | .legendary => true | _ => false
    let flex := cost.symbols.filter fun
      | .hybrid _ _ | .hybridPhyrexian _ _ | .colorlessHybrid _ | .twobrid _ => true | _ => false
    let gen := cost.symbols.filter fun
      | .generic _ | .landDrop | .x => true | _ => false
    reduceCostByNonGenPoolAux spend (fixed ++ flex ++ gen).toList cPool #[]

def poolHasCantPayGeneric (pool : ManaPool) : Bool :=
  pool.units.any (·.restriction == some .cantPayGeneric)

def preparedHasCantPayGeneric (prepared : Array PreparedManaSource) : Bool :=
  prepared.any fun ps => ps.choices.any (·.restriction == some .cantPayGeneric)

def costNeedsGenericGuard (pc : ParsedManaCost) : Bool :=
  pc.genericNeed > 0 || !pc.twobrids.isEmpty

/-- Enumerate subsets of `.cantPayGeneric` prepared sources (almost always 0 or 1,
e.g. `Jegantha, the Wellspring`) paired with the extra non-generic mana pool they add. -/
def nonGenSourceSubsets (cSources : Array (GameObject × TapManaChoice)) :
    Array (ManaPool × Array (GameObject × TapManaChoice)) :=
  let capped := cSources.extract 0 6
  capped.foldl (fun acc (obj, ch) =>
    acc ++ acc.map fun (p, chosen) =>
      let p' : ManaPool :=
        { units := p.units ++ ch.baseAdded.map fun m => { mana := m, restriction := ch.restriction } }
      (p', chosen.push (obj, ch)))
    #[(ManaPool.empty, #[])]

/-- Whether `cost` contains any `{S}` (snow) or `{L}` (legendary) mana symbol (CR 107.4h). -/
def costHasSnowOrLegendary (cost : ManaCost) : Bool :=
  cost.symbols.any fun | .snow | .legendary => true | _ => false

/-- One concrete `TapManaChoice` that contributes at least one snow or legendary mana unit. -/
structure QualManaChoice where
  ch : TapManaChoice
  sCnt : Nat
  lCnt : Nat
  eCnt : Nat
deriving Inhabited

/-- Equivalence class of prepared sources with identical qualifying snow/legendary choice profiles
and identical residual spendable choice vectors. -/
structure SnowLegGroup where
  members : Array PreparedManaSource
  choices : Array QualManaChoice
  maxS : Nat
  maxL : Nat
  maxE : Nat
deriving Inhabited

private def tapChoiceSnowLegProfile (ch : TapManaChoice) (remCost : ManaCost) (spend : ManaSpend) :
    Nat × Nat × Nat × Array (Option ManaType × Bool × Bool × Bool) :=
  let added := ch.applyToPool ManaPool.empty
  let sCnt := added.countUsableWhere (·.fromSnow) spend
  let lCnt := added.countUsableWhere (·.fromLegendary) spend
  let eCnt := added.countUsableWhere (fun u => u.fromSnow || u.fromLegendary) spend
  let key :=
    added.units.filterMap fun u =>
      if (u.spendPriorityTier spend).isSome then
        let tKey : Option ManaType :=
          if ManaPool.remCostDemandsType remCost spend u.mana then some u.mana else none
        some (tKey, u.fromSnow, u.fromLegendary, u.restriction == some .cantPayGeneric)
      else none
  (sCnt, lCnt, eCnt, key)

def extractQualChoices (ps : PreparedManaSource) (remCost : ManaCost) (spend : ManaSpend) :
    Array QualManaChoice × Array (Array (Option ManaType × Bool × Bool × Bool)) :=
  ps.choices.foldl (fun (acc, keys) ch =>
    let (sCnt, lCnt, eCnt, key) := tapChoiceSnowLegProfile ch remCost spend
    if eCnt == 0 || keys.contains key then (acc, keys)
    else (acc.push { ch, sCnt, lCnt, eCnt }, keys.push key)) (#[], #[])

/-- Partition `prepared` into grouped snow/legendary sources and non-qualifying other sources. -/
def partitionSnowLegGroups (prepared : Array PreparedManaSource) (remCost : ManaCost) (spend : ManaSpend)
    (idx : Nat := 0)
    (groups : Array (SnowLegGroup × Array (Array (Option ManaType × Bool × Bool × Bool)) × Array ManaVec) := #[])
    (others : Array PreparedManaSource := #[]) :
    Array SnowLegGroup × Array PreparedManaSource :=
  if h : idx < prepared.size then
    let ps := prepared[idx]'h
    let (qChoices, qKeys) := extractQualChoices ps remCost spend
    if qChoices.isEmpty then
      partitionSnowLegGroups prepared remCost spend (idx + 1) groups (others.push ps)
    else
      let spVecs := ps.spendableChoices.map Prod.fst
      let groups' :=
        match hf : groups.findIdx? (fun (_, ks, vs) => ks == qKeys && vs == spVecs) with
        | some j =>
          have hj : j < groups.size := (Array.findIdx?_eq_some_iff_getElem.mp hf).1
          let (gr, ks, vs) := groups[j]'hj
          groups.set j ({ gr with members := gr.members.push ps }, ks, vs) hj
        | none =>
          let maxS := qChoices.foldl (fun m q => max m q.sCnt) 0
          let maxL := qChoices.foldl (fun m q => max m q.lCnt) 0
          let maxE := qChoices.foldl (fun m q => max m q.eCnt) 0
          groups.push ({ members := #[ps], choices := qChoices, maxS, maxL, maxE }, qKeys, spVecs)
      partitionSnowLegGroups prepared remCost spend (idx + 1) groups' others
  else (groups.map Prod.fst, others)
termination_by prepared.size - idx

theorem partitionSnowLegGroups_valid (prepared : Array PreparedManaSource)
    (hprep : ∀ s ∈ prepared, s.Valid) (remCost : ManaCost) (spend : ManaSpend)
    (idx : Nat)
    (groups : Array (SnowLegGroup × Array (Array (Option ManaType × Bool × Bool × Bool)) × Array ManaVec))
    (others : Array PreparedManaSource)
    (hgroups : ∀ entry ∈ groups, ∀ s ∈ entry.1.members, s.Valid)
    (hothers : ∀ s ∈ others, s.Valid) :
    let res := partitionSnowLegGroups prepared remCost spend idx groups others
    (∀ gr ∈ res.1, ∀ s ∈ gr.members, s.Valid) ∧ ∀ s ∈ res.2, s.Valid := by
  unfold partitionSnowLegGroups
  split
  · rename_i h
    dsimp only
    have hps : (prepared[idx]'h).Valid := hprep _ (Array.getElem_mem h)
    split
    · apply partitionSnowLegGroups_valid prepared hprep remCost spend (idx + 1) groups _ hgroups
      intro s hs
      rcases Array.mem_push.mp hs with h1 | rfl
      · exact hothers s h1
      · exact hps
    · apply partitionSnowLegGroups_valid prepared hprep remCost spend (idx + 1) _ others _ hothers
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

/-- Whether `pool` plus already-prepared `prepared` sources can pay a snow/legendary-free `cost`
when `.cantPayGeneric` mana is present and `cost` has generic or twobrid symbols. -/
def canPayWithCantPayGenericPrepared (pool : ManaPool)
    (prepared : Array PreparedManaSource) (hprep : ∀ s ∈ prepared, s.Valid)
    (cost : ManaCost) (spend : ManaSpend) : Bool :=
  let genPool : ManaPool := { units := pool.units.filter (·.restriction != some .cantPayGeneric) }
  let cPool0 : ManaPool := { units := pool.units.filter (·.restriction == some .cantPayGeneric) }
  let cSources : Array (GameObject × TapManaChoice) :=
    prepared.filterMap fun ps =>
      (ps.choices.find? (·.restriction == some .cantPayGeneric)).map (ps.obj, ·)
  let cObjIds := cSources.map (·.1.id)
  let genPrepared := prepared.filter fun ps => !cObjIds.contains ps.obj.id
  have hgenPrepared : ∀ s ∈ genPrepared, s.Valid := by
    intro s hs; exact hprep s (Array.mem_of_mem_filter hs)
  let genPoolVec := genPool.spendableVec spend
  have hgenPoolVec : genPoolVec.Valid := genPool.spendableVec_valid spend
  (nonGenSourceSubsets cSources).any fun (extraC, _) =>
    let totalC : ManaPool := { units := cPool0.units ++ extraC.units }
    (reduceCostByNonGenPool totalC cost spend).any fun remCost =>
      let remPc := parseManaCost remCost spend
      genPool.canPay remCost spend ||
        canPayPrepared genPoolVec hgenPoolVec genPrepared hgenPrepared remPc
          (parseManaCost_valid remCost spend)

/-- Feasibility check for `(pool, prepared)` paying a `cost` that has NO `.snow` or `.legendary`
symbols (dispatches `.cantPayGeneric` guard or `canPayPrepared`). -/
def canPayNoSnowLegPrepared (pool : ManaPool)
    (prepared : Array PreparedManaSource) (hprep : ∀ s ∈ prepared, s.Valid)
    (cost : ManaCost) (spend : ManaSpend) : Bool :=
  if pool.canPay cost spend then true
  else
    let pc := parseManaCost cost spend
    if costNeedsGenericGuard pc && (poolHasCantPayGeneric pool || preparedHasCantPayGeneric prepared) then
      canPayWithCantPayGenericPrepared pool prepared hprep cost spend
    else
      let poolVec := pool.spendableVec spend
      canPayPrepared poolVec (pool.spendableVec_valid spend)
        prepared hprep pc (parseManaCost_valid cost spend)

private def forQualChoiceMultiset (choices : Array QualManaChoice)
    (cIdx remK : Nat) (curPool : ManaPool) (k : ManaPool → Bool) : Bool :=
  match remK with
  | 0 => k curPool
  | remK' + 1 =>
    if h : cIdx < choices.size then
      let ch := (choices[cIdx]'h).ch
      forQualChoiceMultiset choices cIdx remK' (ch.applyToPool curPool) k ||
        forQualChoiceMultiset choices (cIdx + 1) (remK' + 1) curPool k
    else false
termination_by (choices.size - cIdx, remK)

private def appendTailGroupMembers (groups : Array SnowLegGroup)
    (gIdx : Nat) (acc : Array PreparedManaSource) : Array PreparedManaSource :=
  if h : gIdx < groups.size then
    appendTailGroupMembers groups (gIdx + 1) (acc ++ (groups[gIdx]'h).members)
  else acc
termination_by groups.size - gIdx

private theorem appendTailGroupMembers_valid (groups : Array SnowLegGroup)
    (hgroups : ∀ gr ∈ groups, ∀ s ∈ gr.members, s.Valid)
    (gIdx : Nat) (acc : Array PreparedManaSource) (hacc : ∀ s ∈ acc, s.Valid) :
    ∀ s ∈ appendTailGroupMembers groups gIdx acc, s.Valid := by
  unfold appendTailGroupMembers
  split
  · rename_i h
    apply appendTailGroupMembers_valid groups hgroups (gIdx + 1)
    intro s hs
    rcases Array.mem_append.mp hs with h1 | h2
    · exact hacc s h1
    · exact hgroups (groups[gIdx]'h) (Array.getElem_mem h) s h2
  · exact hacc
termination_by groups.size - gIdx

private def forQualTakeCount (maxTake take : Nat) (k : Nat → Bool) : Bool :=
  if take ≤ maxTake then
    k take || forQualTakeCount maxTake (take + 1) k
  else false
termination_by maxTake + 1 - take

private def searchSnowLegGroups
    (groups : Array SnowLegGroup) (hgroups : ∀ gr ∈ groups, ∀ s ∈ gr.members, s.Valid)
    (sufS sufL sufE : Array Nat)
    (hsufS : sufS.size = groups.size + 1) (hsufL : sufL.size = groups.size + 1)
    (hsufE : sufE.size = groups.size + 1)
    (cost remCost : ManaCost) (snowNeed legNeed : Nat) (spend : ManaSpend)
    (gIdx : Nat) (hgIdx : gIdx ≤ groups.size)
    (curPool : ManaPool) (remPrepared : Array PreparedManaSource)
    (hrem : ∀ s ∈ remPrepared, s.Valid) : Bool :=
  have hS : gIdx < sufS.size := by omega
  have hL : gIdx < sufL.size := by omega
  have hE : gIdx < sufE.size := by omega
  let sHave := curPool.countUsableWhere (·.fromSnow) spend
  let lHave := curPool.countUsableWhere (·.fromLegendary) spend
  let eHave := curPool.countUsableWhere (fun u => u.fromSnow || u.fromLegendary) spend
  if sHave + sufS[gIdx]'hS < snowNeed || lHave + sufL[gIdx]'hL < legNeed ||
      eHave + sufE[gIdx]'hE < snowNeed + legNeed then
    false
  else
    let tryPay (p : ManaPool) (rem : Array PreparedManaSource) (hr : ∀ s ∈ rem, s.Valid) : Bool :=
      if p.canPay cost spend then true
      else if remCost.symbols.isEmpty then false
      else
        (ManaPool.findSnowLegExactPayment? snowNeed legNeed remCost spend p #[] fun poolAfterSL _ =>
          if canPayNoSnowLegPrepared poolAfterSL rem hr remCost spend then some () else none).isSome
    if hg : gIdx < groups.size then
      let fastOk : Bool :=
        if sHave ≥ snowNeed && lHave ≥ legNeed && eHave ≥ snowNeed + legNeed then
          let allRem := appendTailGroupMembers groups gIdx remPrepared
          have hallRem : ∀ s ∈ allRem, s.Valid :=
            appendTailGroupMembers_valid groups hgroups gIdx remPrepared hrem
          tryPay curPool allRem hallRem
        else false
      if fastOk then true
      else
        let gr := groups[gIdx]'hg
        have hgr : ∀ s ∈ gr.members, s.Valid := hgroups gr (Array.getElem_mem hg)
        let maxTake := Nat.min gr.members.size (snowNeed + legNeed)
        forQualTakeCount maxTake 0 fun take =>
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
          forQualChoiceMultiset gr.choices 0 take curPool fun nextPool =>
            searchSnowLegGroups groups hgroups sufS sufL sufE hsufS hsufL hsufE
              cost remCost snowNeed legNeed spend (gIdx + 1) (by omega)
              nextPool nextRem hnextRem
    else
      tryPay curPool remPrepared hrem
termination_by groups.size - gIdx

/-- Exact feasibility check for `(pool, prepared)` paying a `cost` containing `{S}` and/or `{L}`
symbols (CR 107.4h / 106.6), preserving snow/legendary source requirements even under
`spend.spendAsAnyType` / `spend.spendAsAnyColor`. -/
def canPayWithSnowOrLegendary (pool : ManaPool)
    (prepared : Array PreparedManaSource) (hprep : ∀ s ∈ prepared, s.Valid)
    (cost : ManaCost) (spend : ManaSpend) : Bool :=
  let (snowNeed, legNeed) := ManaPool.snowAndLegendaryCounts cost.symbols
  let remCost := cost.withoutSnowAndLegendary
  let part := partitionSnowLegGroups prepared remCost spend
  have hPart := partitionSnowLegGroups_valid prepared hprep remCost spend 0 #[] #[]
    (fun _ h => by simp at h) (fun _ h => by simp at h)
  let groups := part.1
  let others := part.2
  let sufS := buildSuffixSums groups.size fun i hi => (groups[i]'hi).members.size * (groups[i]'hi).maxS
  let sufL := buildSuffixSums groups.size fun i hi => (groups[i]'hi).members.size * (groups[i]'hi).maxL
  let sufE := buildSuffixSums groups.size fun i hi => (groups[i]'hi).members.size * (groups[i]'hi).maxE
  searchSnowLegGroups groups hPart.1 sufS sufL sufE
    (buildSuffixSums_size _ _) (buildSuffixSums_size _ _) (buildSuffixSums_size _ _)
    cost remCost snowNeed legNeed spend 0 (Nat.zero_le _) pool others hPart.2

/-- Exact feasibility check for `(pool, prepared)` paying `cost` under `spend`,
honoring `{S}`/`{L}` source requirements (CR 107.4h) and `.cantPayGeneric` restrictions (CR 106.6)
before delegating to `canPayPrepared`. -/
def canPayPreparedExact (pool : ManaPool)
    (prepared : Array PreparedManaSource) (hprep : ∀ s ∈ prepared, s.Valid)
    (cost : ManaCost) (spend : ManaSpend) : Bool :=
  if pool.canPay cost spend then true
  else if costHasSnowOrLegendary cost then
    canPayWithSnowOrLegendary pool prepared hprep cost spend
  else
    canPayNoSnowLegPrepared pool prepared hprep cost spend

/-- Whether `pool` plus `rawSources` can pay `cost` when `.cantPayGeneric` mana
is present and `cost` has generic or twobrid symbols (`Jegantha, the Wellspring`). -/
def canPayWithCantPayGeneric (g : Game) (pool : ManaPool)
    (rawSources : Array (GameObject × Array ManaType))
    (cost : ManaCost) (spend : ManaSpend) (prop? : Option ProposedSpell) : Bool :=
  let allPrepared := prepareSourcesValid g rawSources cost spend prop? false
  canPayWithCantPayGenericPrepared pool allPrepared
    (prepareSourcesValid_valid g rawSources cost spend prop? false) cost spend

/-- Whether some assignment of tap choices (including mixed-color
`ManaOutput.combination` tuples) from `sources` pays `cost`. -/
def canPayFromSources (g : Game) (pool : ManaPool) (cost : ManaCost)
    (sources : List (GameObject × Array ManaType))
    (spend : ManaSpend := {}) (prop? : Option ProposedSpell := none) : Bool :=
  if pool.canPay cost spend then true
  else
    let rawArr := sources.toArray
    let prepared := prepareSourcesValid g rawArr cost spend prop? false
    canPayPreparedExact pool prepared
      (prepareSourcesValid_valid g rawArr cost spend prop? false) cost spend

/-- Whether `p` can pay `cost` for spell `spellObj` from their current mana pool
plus plain tap mana sources (including multi-color `ManaOutput.combination`
choices), excluding `excludeIds` (CR 106.1,6 / 601.2g). -/
def canPaySpellCostFromSources (g : Game) (p : PlayerId) (spellObj : GameObject)
    (cost : ManaCost) (fromHand : Bool := spellObj.zone == .hand p)
    (excludeIds : Array ObjectId := #[])
    (prop? : Option ProposedSpell := none)
    (castFromZone : Option ZoneKind := none)
    (origPerm : Option PlayPermission := none)
    (useImplicitPermissions : Bool := true) : Bool :=
  let originZone : ZoneKind :=
    castFromZone.getD (match prop? with | some pr => pr.original.zone.kind | none => spellObj.zone.kind)
  let hasX := (g.baseCard spellObj).manaCost.containsX
  let anyType : Bool :=
    match prop? with
    | some pr =>
      pr.origPerm.any (·.anyMana) ||
        (pr.origPerm.isNone && pr.original.zone == .exile &&
          (g.exiledBySourcePlayPermission? p pr.original).any (·.anyMana)) ||
        g.playerCanSpendAnyTypeManaForSpell p
          { pr.original with controller := some p } (g.baseCard spellObj)
    | none =>
      g.spellCanSpendAnyTypeMana { spellObj with controller := some p } (g.baseCard spellObj)
        (origPerm := origPerm) (useImplicitPermissions := useImplicitPermissions)
  let spend : ManaSpend :=
    g.withSpendAsAnyColor p
      { spell := true, fromHand := fromHand
        castFromZone := some originZone
        supertypes := g.supertypes spellObj
        types := g.types spellObj
        subtypes := g.subtypes spellObj
        isCommander := spellObj.isCommander
        manaValue := g.objectManaValue spellObj
        spellIsColorless := (g.colors spellObj).isColorless
        spellIsMulticolored := (g.colors spellObj).count ≥ 2
        spellColors := g.colors spellObj
        spellHasDevoid := KeywordAbility.hasDevoid (g.currentKeywords spellObj)
        spellNotOwnedByCaster := spellObj.owner != p
        hasXInManaCost := hasX
        costContainsX := hasX || cost.containsX
        spendAsAnyType := anyType } none
  let sources :=
    ((g.manaSources p).filter (fun (src, _) => !excludeIds.contains src.id)).toList
  g.canPayFromSources (((g.findPlayer? p).map (·.manaPool)).getD {}) cost sources spend (prop? := prop?)

/-- Multi-choice `canPayFromSources` counterpart of `canPayAnnouncedAdditional`:
whether `p` can satisfy `o`'s mandatory behold/sacrifice/discard-or-pay-generic
additional cost (CR 118.8 / 601.2b,g). -/
def canPayAnnouncedAdditionalFromSources (g : Game) (p : PlayerId) (o : GameObject)
    (origPerm : Option PlayPermission := none)
    (explicitAltCost : Bool := false) (flashback : Option Bool := none)
    (useImplicitPermissions : Bool := true)
    (fromHand : Bool := o.zone == .hand p)
    (excludeIds : Array ObjectId := #[])
    (faceOverride? : Option CardDef := none)
    (castFromZone : Option ZoneKind := none) : Bool :=
  g.canPayAnnouncedAdditionalWith p o
    (fun payObj _ cost =>
      g.canPaySpellCostFromSources p payObj cost
        (fromHand := fromHand) (excludeIds := excludeIds) (castFromZone := castFromZone)
        (origPerm := origPerm) (useImplicitPermissions := useImplicitPermissions))
    (origPerm := origPerm) (explicitAltCost := explicitAltCost)
    (flashback := flashback) (useImplicitPermissions := useImplicitPermissions)
    (faceOverride? := faceOverride?)

/-- Whether `p` can pay `cost` for activated ability `ab` on `o` from their
current mana pool plus plain tap mana sources, excluding `excludeIds`
(CR 106.1,6 / 602.2b). -/
def canPayAbilityCostFromSources (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (cost : ManaCost)
    (isTurnFaceUp : Bool := false)
    (excludeIds : Array ObjectId := #[])
    (prop? : Option ProposedSpell := none) : Bool :=
  let spend : ManaSpend :=
    g.withSpendAsAnyColor p
      (if isTurnFaceUp then { ManaSpend.forTurnFaceUp with turnFaceUpIsCreature := g.isCreature o }
       else
         let abSp := ManaSpend.forAbility (g.types o) (g.supertypes o) (g.subtypes o) (equip := ab.isEquip) (powerUp := ab.isPowerUp) (sourceOnBattlefield := o.isOnBattlefield) (sourceIsColorless := (g.colors o).isColorless) (onlyManaColor? := if ab.spendOnlyChosenColor then some o.status.chosenColor else none)
         { abSp with costContainsX := ab.cost.mana.containsX || cost.containsX, spendAsAnyColor := ab.spendManaAsAnyColor })
      (forSource? := if isTurnFaceUp then none else some o.id)
  let sources :=
    ((g.manaSources p).filter (fun (src, _) => !excludeIds.contains src.id)).toList
  let pool := ((g.findPlayer? p).map (·.manaPool)).getD {}
  if g.canPayFromSources pool cost sources spend (prop? := prop?) then true
  else if !isTurnFaceUp && ab.convokeCreatures then
    let srcIds := sources.map (·.1.id)
    let tapCands := (g.permanentsOf p).filter fun perm =>
      !perm.status.tapped && g.isCreature perm &&
        !excludeIds.contains perm.id &&
        !(ab.cost.tap && perm.id == o.id)
    let freeCands := tapCands.filter fun perm => !srcIds.contains perm.id
    let dorkCands := tapCands.filter fun perm => srcIds.contains perm.id
    let allColors := ColorSet.ofList Color.all
    let c0 := freeCands.foldl (fun c _ => (c.convokePayOne allColors).getD c) cost
    if g.canPayFromSources pool c0 sources spend (prop? := prop?) then true
    else
      let rec tryDorks (rem : List GameObject) (curCost : ManaCost)
          (curSrcs : List (GameObject × Array ManaType)) : Bool :=
        match rem with
        | [] => false
        | d :: rest =>
          match curCost.convokePayOne allColors with
          | none => false
          | some c' =>
            let s' := curSrcs.filter (fun (src, _) => src.id != d.id)
            g.canPayFromSources pool c' s' spend (prop? := prop?) || tryDorks rest c' s'
      tryDorks dorkCands.toList c0 sources
  else false

/-- Whether `p` can pay Room unlock cost `cost` from their current mana pool plus
plain tap mana sources (CR 106.1,6 / 116.2m / 709.5). -/
def canPayUnlockDoorCostFromSources (g : Game) (p : PlayerId) (cost : ManaCost) : Bool :=
  let spend := g.withSpendAsAnyColor p ManaSpend.forUnlockDoor
  let sources := (g.manaSources p).toList
  g.canPayFromSources (((g.findPlayer? p).map (·.manaPool)).getD {}) cost sources spend

/-- Shared Morph face-down cast legality check (CR 702.37a,c / 708.2) parameterized
by the caller's cost-affordability predicate `canPay morphObj perm?`. -/
def canCastMorphFaceDownWith (g : Game) (p : PlayerId) (o : GameObject)
    (canPay : GameObject → Option PlayPermission → Bool) : Bool :=
  let bc := g.playBaseCard o
  let preparedBlocksMorph :=
    o.zone == .exile &&
      ((g.playPermissionFor? p o (face? := some bc)).bind (·.prepareSource)).isSome &&
      g.canCastFrontFace p o
  let kwFace := { bc with keywords := g.currentKeywords (unmaskExiledForPlay o) }
  !preparedBlocksMorph && g.canCastMorphFaceDown p o &&
    let morphObj :=
      { o with
        id := noSourceSentinelId
        controller := some p
        printed := morphCharacteristicFace kwFace.disguiseCost?.isSome
        adventurerCard := none
        status := { o.status with faceDown := true } }
    if o.zone == .exile then
      let perms := g.playPermissionsFor p o
      let cleanPerms :=
        perms.filter fun pm =>
          pm.isCleanAlt &&
            pm.extraCost?.all (fun ec =>
              g.canPayLife p ec.payLife && g.costPicksPayable p none (costPicksOfCostSpec ec)) &&
            (pm.ignoreTiming || g.timingAllowsCast p morphSpellFace (card? := some o))
      let nullPerm : Option PlayPermission :=
        g.exiledBySourcePlayPermission? p o
      cleanPerms.any (fun pm => canPay morphObj (some pm)) ||
        ((perms.isEmpty || g.mayCastExiledBySource p o) &&
          (nullPerm.bind (·.extraCost?)).all (fun ec =>
            g.canPayLife p ec.payLife && g.costPicksPayable p none (costPicksOfCostSpec ec)) &&
          g.timingAllowsCast p morphSpellFace (card? := some o) && canPay morphObj nullPerm)
    else
      canPay morphObj none

/-- Whether `p` can legally propose and afford casting `o` face down via Morph `{3}`
(CR 702.37a,c / 708.2), accounting for `CastSpell`'s `prepareSource` precedence. -/
def canCastAndPayMorphFaceDown (g : Game) (p : PlayerId) (o : GameObject)
    (excludeIds : Array ObjectId := #[]) : Bool :=
  g.canCastMorphFaceDownWith p o fun morphObj perm? =>
    let cost :=
      g.playManaCost morphObj morphSpellFace
        (origPerm := perm?) (flashback := some false)
        (explicitAltCost := true) (useImplicitPermissions := false)
    g.canPaySpellCostFromSources p morphObj cost
      (fromHand := o.zone == .hand p) (excludeIds := excludeIds)

/-- Shared More Than Meets the Eye cast legality check (CR 702.162a / 601.2b) parameterized
by the caller's cost-affordability predicate `canPay backObj altFace cs perm?`. -/
def canCastMoreThanMeetsTheEyeWith (g : Game) (p : PlayerId) (o : GameObject)
    (canPay : GameObject → CardDef → CostSpec → Option PlayPermission → Bool) : Bool :=
  let bc := g.playBaseCard o
  let preparedBlocks :=
    o.zone == .exile &&
      ((g.playPermissionFor? p o (face? := some bc)).bind (·.prepareSource)).isSome &&
      g.canCastFrontFace p o
  let kwFace := { bc with keywords := g.currentKeywords (unmaskExiledForPlay o) }
  let mtmteCosts := spellMoreThanMeetsTheEyeCosts kwFace
  match g.transformedBackFaceCardDef? o with
  | none => false
  | some backFace =>
    !preparedBlocks && !mtmteCosts.isEmpty && g.canCastMoreThanMeetsTheEye p o &&
      let backObj : GameObject :=
        { o with
          controller := some p
          printed := backFace
          status := { o.status with transformed := true } }
      mtmteCosts.any fun cs =>
        g.canPayStaticAltCostNonMana p o.id cs &&
          let altFace := { backFace with manaCost := cs.mana }
          if o.zone == .exile then
            let perms := g.playPermissionsFor p o
            let cleanPerms :=
              perms.filter fun pm =>
                pm.isCleanAlt && !pm.asAdventureOnly && g.playPermMatchesFace o pm (some backFace) &&
                  pm.extraCost?.all (fun ec =>
                    g.canPayLife p ec.payLife && g.costPicksPayable p none (costPicksOfCostSpec ec)) &&
                  (pm.ignoreTiming || g.timingAllowsCast p backFace (card? := some o))
            let nullPerm : Option PlayPermission := g.exiledBySourcePlayPermission? p o
            cleanPerms.any (fun pm => canPay backObj altFace cs (some pm)) ||
              ((perms.isEmpty || g.mayCastExiledBySource p o) &&
                (nullPerm.bind (·.extraCost?)).all (fun ec =>
                  g.canPayLife p ec.payLife && g.costPicksPayable p none (costPicksOfCostSpec ec)) &&
                g.timingAllowsCast p backFace (card? := some o) && canPay backObj altFace cs nullPerm)
          else
            canPay backObj altFace cs none

/-- Whether `p` can legally propose and afford casting `o` converted via More Than Meets the Eye
(CR 702.162a). -/
def canCastAndPayMoreThanMeetsTheEye (g : Game) (p : PlayerId) (o : GameObject)
    (excludeIds : Array ObjectId := #[]) : Bool :=
  g.canCastMoreThanMeetsTheEyeWith p o fun backObj altFace cs perm? =>
    let cost :=
      g.playManaCost backObj altFace
        (origPerm := perm?) (flashback := some false)
        (explicitAltCost := true) (useImplicitPermissions := false)
    let extraLife := (perm?.bind (·.extraCost?) |>.map (·.payLife)).getD 0
    g.canPayLife p (cs.payLife + extraLife) &&
      g.canPaySpellCostFromSources p backObj cost
        (fromHand := o.zone == .hand p) (excludeIds := excludeIds)

/-- Shared Impending alternative-cost cast legality check (CR 118.9a / 601.1a /
702.176a) parameterized by the caller's cost-affordability predicate
`canPay casterObj impFace perm?`. -/
def canCastImpendingWith (g : Game) (p : PlayerId) (o : GameObject)
    (canPay : GameObject → CardDef → Option PlayPermission → Bool) : Bool :=
  let bc := g.playBaseCard o
  let kwFace := { bc with keywords := g.currentKeywords (unmaskExiledForPlay o) }
  match kwFace.impending with
  | some (_, alt) =>
    let fromGraveyard := o.zone == .graveyard o.owner
    let gyBlocksImpending := fromGraveyard && !g.controlsStaticPlayFromZone p o .graveyard
    let preparedBlocksImpending :=
      o.zone == .exile &&
        ((g.playPermissionFor? p o (face? := some bc)).bind (·.prepareSource)).isSome
    !gyBlocksImpending && !preparedBlocksImpending && g.canCastFrontFace p o &&
      let casterObj := { o with controller := some p }
      let impFace := { bc with manaCost := alt }
      let perms := g.playPermissionsFor p o
      let hasNullSummoner := o.zone == .exile && g.mayCastExiledBySource p o
      if perms.isEmpty && !hasNullSummoner then
        g.timingAllowsCast p impFace (card? := some o) && canPay casterObj impFace none
      else
        let cleanPerms :=
          perms.filter fun pm =>
            pm.isCleanAlt &&
              (pm.ignoreTiming || g.timingAllowsCast p impFace (card? := some o))
        let nullPerm : Option PlayPermission :=
          if hasNullSummoner then some { player := p, anyMana := true } else none
        cleanPerms.any (fun pm => canPay casterObj impFace (some pm)) ||
          (hasNullSummoner && g.timingAllowsCast p impFace (card? := some o) &&
            canPay casterObj impFace nullPerm)
  | none => false

/-- Whether `p` can legally propose and afford casting `o` via its Impending
alternative cost (CR 118.9a / 601.1a / 702.176a), accounting for `prepareSource`
and Flashback precedence in `CastSpell`. -/
def canCastAndPayImpending (g : Game) (p : PlayerId) (o : GameObject)
    (excludeIds : Array ObjectId := #[]) : Bool :=
  g.canCastImpendingWith p o fun casterObj impFace perm? =>
    let cost :=
      g.playManaCost casterObj impFace
        (origPerm := perm?) (flashback := some false)
        (explicitAltCost := true) (useImplicitPermissions := false)
    g.canPaySpellCostFromSources p o cost
      (fromHand := o.zone == .hand p) (excludeIds := excludeIds) &&
      g.canPayAnnouncedAdditionalFromSources p o
        (origPerm := perm?) (explicitAltCost := true)
        (flashback := some false) (useImplicitPermissions := false)
        (fromHand := o.zone == .hand p) (excludeIds := excludeIds)
        (faceOverride? := some impFace)

/-! ### Binary-Searched `maxAffordableX` (CR 107.3a) -/

/-- Core binary-search driver for `maxAffordableX` over pre-filtered `rawSources`. -/
def maxAffordableXFrom (g : Game) (pool : ManaPool)
    (rawSources : Array (GameObject × Array ManaType))
    (cost : ManaCost) (effSpend : ManaSpend)
    (costForX? : Option (Nat → ManaCost)) (prop? : Option ProposedSpell) : Nat :=
  let poolVec := pool.spendableVec effSpend
  have hpoolVec : poolVec.Valid := pool.spendableVec_valid effSpend
  let costAt (x : Nat) : ManaCost :=
    match costForX? with
    | some f => f x
    | none => cost.substituteX x
  let c0 := costAt 0
  let prepared := prepareSourcesValid g rawSources c0 effSpend prop? false
  have hprepared : ∀ s ∈ prepared, s.Valid :=
    prepareSourcesValid_valid g rawSources c0 effSpend prop? false
  let maxPossibleMana : Nat :=
    prepared.foldl (fun acc s => acc + s.maxSpendable) (manaVecTotal poolVec hpoolVec)
  let probeCap : Nat := maxPossibleMana + 4096
  let canPayAt (x : Nat) : Bool :=
    let cx := costAt x
    let pc := parseManaCost cx effSpend
    pc.minUnits ≤ maxPossibleMana &&
      canPayPreparedExact pool prepared hprepared cx effSpend
  if (costForX?.isNone && !cost.containsX) ||
      minManaUnitsForCost (costAt probeCap) ≤ minManaUnitsForCost c0 then
    0
  else
    maxAffordableXSearch canPayAt probeCap

/-- Largest `{X}` `p` can currently pay for `cost` (CR 107.3a / 106.6), using
exponential bracketing + binary search over precomputed `PreparedManaSource`s. -/
def maxAffordableX (g : Game) (p : PlayerId) (cost : ManaCost)
    (spend : ManaSpend := {}) (exclude : Option ObjectId := none)
    (excludeIds : Array ObjectId := #[])
    (costForX? : Option (Nat → ManaCost) := none)
    (prop? : Option ProposedSpell := none) : Nat :=
  let ids :=
    match exclude with
    | some id => if excludeIds.contains id then excludeIds else excludeIds.push id
    | none => excludeIds
  let rawSources := (g.manaSources p).filter (fun (src, _) => !ids.contains src.id)
  let effSpend := g.withSpendAsAnyColor p spend (forSource? := prop?.bind (·.sourceId))
  let pool := ((g.findPlayer? p).map (·.manaPool)).getD {}
  maxAffordableXFrom g pool rawSources cost effSpend costForX? prop?

end Game
end Mtg.Engine
