import Mtg.Engine.Game.Casting
import Mtg.Engine.Game.LandsAndMana

/-!
# Mana Solver Core: Vectors, Prepared Sources & Min-Cost Max-Flow (CR 106 / 107.3a)

Compact 6-mana-type (`W, U, B, R, G, C`) vectors with explicit `ManaVec.Valid`
contracts, `PreparedManaSource`, `ParsedManaCost`, bounds-proven min-cost
max-flow feasibility (`solveSingleUnitFlow`, `solveFlowForParsedCost`,
`canPayPrepared`, `canPayFromSources`, and spell/ability/Morph/Impending
wrappers), and total binary-searched `maxAffordableX`.
-/

namespace Mtg.Engine
namespace Game

/-! ### Compact 6-Mana-Type Vectors -/

/-- Six-element spendable mana count vector indexed `[W, U, B, R, G, C]`. -/
abbrev ManaVec := Array Nat

/-- Representation invariant for a 6-mana-type vector `[W, U, B, R, G, C]`. -/
def ManaVec.Valid (v : ManaVec) : Prop :=
  v.size = 6

@[inline] def manaTypeIdx : ManaType → Nat
  | .colored .white => 0
  | .colored .blue => 1
  | .colored .black => 2
  | .colored .red => 3
  | .colored .green => 4
  | .colorless => 5

theorem manaTypeIdx_lt_six (t : ManaType) : manaTypeIdx t < 6 := by
  cases t with
  | colored c => cases c <;> decide
  | colorless => decide

@[inline] def idxManaType : Nat → ManaType
  | 0 => .colored .white
  | 1 => .colored .blue
  | 2 => .colored .black
  | 3 => .colored .red
  | 4 => .colored .green
  | _ => .colorless

theorem idxManaType_manaTypeIdx (t : ManaType) : idxManaType (manaTypeIdx t) = t := by
  cases t with
  | colored c => cases c <;> rfl
  | colorless => rfl

@[inline] def manaVecZero : ManaVec := #[0, 0, 0, 0, 0, 0]

theorem manaVecZero_valid : manaVecZero.Valid := rfl

@[inline] def manaVecAddAt (v : ManaVec) (hv : v.Valid) (i : Nat) (hi : i < 6)
    (delta : Nat) : ManaVec :=
  let hi' : i < v.size := by rw [hv]; exact hi
  v.set i (v[i]'hi' + delta) hi'

theorem manaVecAddAt_valid (v : ManaVec) (hv : v.Valid) (i : Nat) (hi : i < 6)
    (delta : Nat) : (manaVecAddAt v hv i hi delta).Valid := by
  simpa [ManaVec.Valid, manaVecAddAt] using hv

@[inline] def manaVecTotal (v : ManaVec) (hv : v.Valid) : Nat :=
  v[0]'(by rw [hv]; decide) + v[1]'(by rw [hv]; decide) + v[2]'(by rw [hv]; decide) +
  v[3]'(by rw [hv]; decide) + v[4]'(by rw [hv]; decide) + v[5]'(by rw [hv]; decide)

def manaVecAdd (a b : ManaVec) (ha : a.Valid) (hb : b.Valid) : ManaVec :=
  #[a[0]'(by rw [ha]; decide) + b[0]'(by rw [hb]; decide),
    a[1]'(by rw [ha]; decide) + b[1]'(by rw [hb]; decide),
    a[2]'(by rw [ha]; decide) + b[2]'(by rw [hb]; decide),
    a[3]'(by rw [ha]; decide) + b[3]'(by rw [hb]; decide),
    a[4]'(by rw [ha]; decide) + b[4]'(by rw [hb]; decide),
    a[5]'(by rw [ha]; decide) + b[5]'(by rw [hb]; decide)]

theorem manaVecAdd_valid (a b : ManaVec) (ha : a.Valid) (hb : b.Valid) :
    (manaVecAdd a b ha hb).Valid := rfl

def manaVecAddScaled (a b : ManaVec) (ha : a.Valid) (hb : b.Valid) (k : Nat) : ManaVec :=
  #[a[0]'(by rw [ha]; decide) + b[0]'(by rw [hb]; decide) * k,
    a[1]'(by rw [ha]; decide) + b[1]'(by rw [hb]; decide) * k,
    a[2]'(by rw [ha]; decide) + b[2]'(by rw [hb]; decide) * k,
    a[3]'(by rw [ha]; decide) + b[3]'(by rw [hb]; decide) * k,
    a[4]'(by rw [ha]; decide) + b[4]'(by rw [hb]; decide) * k,
    a[5]'(by rw [ha]; decide) + b[5]'(by rw [hb]; decide) * k]

theorem manaVecAddScaled_valid (a b : ManaVec) (ha : a.Valid) (hb : b.Valid) (k : Nat) :
    (manaVecAddScaled a b ha hb k).Valid := rfl

def manaVecGe (a b : ManaVec) (ha : a.Valid) (hb : b.Valid) : Bool :=
  a[0]'(by rw [ha]; decide) ≥ b[0]'(by rw [hb]; decide) &&
  a[1]'(by rw [ha]; decide) ≥ b[1]'(by rw [hb]; decide) &&
  a[2]'(by rw [ha]; decide) ≥ b[2]'(by rw [hb]; decide) &&
  a[3]'(by rw [ha]; decide) ≥ b[3]'(by rw [hb]; decide) &&
  a[4]'(by rw [ha]; decide) ≥ b[4]'(by rw [hb]; decide) &&
  a[5]'(by rw [ha]; decide) ≥ b[5]'(by rw [hb]; decide)

def manaVecSingleIdx? (v : ManaVec) (hv : v.Valid) : Option Nat :=
  if manaVecTotal v hv != 1 then none
  else if v[0]'(by rw [hv]; decide) == 1 then some 0
  else if v[1]'(by rw [hv]; decide) == 1 then some 1
  else if v[2]'(by rw [hv]; decide) == 1 then some 2
  else if v[3]'(by rw [hv]; decide) == 1 then some 3
  else if v[4]'(by rw [hv]; decide) == 1 then some 4
  else some 5

theorem manaVecSingleIdx?_lt_six (v : ManaVec) (hv : v.Valid) (i : Nat)
    (h : manaVecSingleIdx? v hv = some i) : i < 6 := by
  unfold manaVecSingleIdx? at h
  split at h
  · cases h
  · split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · split at h
        · cases h; decide
        · split at h
          · cases h; decide
          · split at h
            · cases h; decide
            · cases h; decide

private def addManaTypesToVec (ts : Array ManaType) (idx : Nat) (v : ManaVec) (hv : v.Valid) :
    ManaVec :=
  if h : idx < ts.size then
    let i := manaTypeIdx (ts[idx]'h)
    let v' := manaVecAddAt v hv i (manaTypeIdx_lt_six _) 1
    addManaTypesToVec ts (idx + 1) v' (manaVecAddAt_valid v hv i (manaTypeIdx_lt_six _) 1)
  else v
termination_by ts.size - idx

private theorem addManaTypesToVec_valid (ts : Array ManaType) (idx : Nat)
    (v : ManaVec) (hv : v.Valid) : (addManaTypesToVec ts idx v hv).Valid := by
  unfold addManaTypesToVec
  split
  · exact addManaTypesToVec_valid ts (idx + 1) _ _
  · exact hv
termination_by ts.size - idx

private def addSpendableUnitsToVec (us : Array ManaUnit) (spend : ManaSpend) (idx : Nat)
    (v : ManaVec) (hv : v.Valid) : ManaVec :=
  if h : idx < us.size then
    let u := us[idx]'h
    if (u.spendPriorityTier spend).isSome then
      let i := manaTypeIdx u.mana
      let v' := manaVecAddAt v hv i (manaTypeIdx_lt_six _) 1
      addSpendableUnitsToVec us spend (idx + 1) v' (manaVecAddAt_valid v hv i (manaTypeIdx_lt_six _) 1)
    else
      addSpendableUnitsToVec us spend (idx + 1) v hv
  else v
termination_by us.size - idx

private theorem addSpendableUnitsToVec_valid (us : Array ManaUnit) (spend : ManaSpend) (idx : Nat)
    (v : ManaVec) (hv : v.Valid) : (addSpendableUnitsToVec us spend idx v hv).Valid := by
  unfold addSpendableUnitsToVec
  split
  · dsimp only
    split
    · exact addSpendableUnitsToVec_valid us spend (idx + 1) _ _
    · exact addSpendableUnitsToVec_valid us spend (idx + 1) v hv
  · exact hv
termination_by us.size - idx

/-- Spendable mana count vector produced by activating `ch` under `spend`. -/
def TapManaChoice.spendableVec (ch : TapManaChoice) (spend : ManaSpend) : ManaVec :=
  let v0 :=
    if ch.restriction.all (·.allows spend) then
      addManaTypesToVec ch.baseAdded 0 manaVecZero manaVecZero_valid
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

/-- Spendable mana count vector already in `pool` under `spend`. -/
def _root_.Mtg.Engine.ManaPool.spendableVec (pool : ManaPool) (spend : ManaSpend) : ManaVec :=
  addSpendableUnitsToVec pool.units spend 0 manaVecZero manaVecZero_valid

theorem _root_.Mtg.Engine.ManaPool.spendableVec_valid (pool : ManaPool) (spend : ManaSpend) :
    (pool.spendableVec spend).Valid :=
  addSpendableUnitsToVec_valid _ _ _ _ _

/-! ### Prepared Mana Sources & Parsed Mana Costs -/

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

/-- Parsed representation of a `ManaCost` for compact 6-type min-cost max-flow,
carrying CR 609.4b any-color spending flags (`anyColor` / `wildMask`). -/
structure ParsedManaCost where
  fixedNeed : ManaVec
  /-- Distinct unordered hybrid pairs `(min a b, max a b, multiplicity)`. -/
  hybrids : Array (Nat × Nat × Nat)
  /-- Distinct twobrid colors `(colorIdx, multiplicity)`. -/
  twobrids : Array (Nat × Nat)
  genericNeed : Nat
  minUnits : Nat
  /-- Any mana (including `{C}`) may be spent as any color `0..4` (CR 609.4b). -/
  anyColor : Bool := false
  /-- Bitmask of colors `0..4` that may be spent as any color `0..4` (CR 609.4b). -/
  wildMask : Nat := 0
deriving Inhabited

/-- Representation invariant for a `ParsedManaCost`. -/
def ParsedManaCost.Valid (pc : ParsedManaCost) : Prop :=
  pc.fixedNeed.Valid ∧
  (∀ h ∈ pc.hybrids, h.1 < 6 ∧ h.2.1 < 6) ∧
  (∀ tb ∈ pc.twobrids, tb.1 < 6)

private def parseManaCostLoop (syms : Array ManaSymbol) (idx : Nat)
    (fixed : ManaVec) (hfixed : fixed.Valid)
    (hybs : Array (Nat × Nat × Nat)) (tbs : Array (Nat × Nat))
    (gen minU : Nat) :
    ManaVec × Array (Nat × Nat × Nat) × Array (Nat × Nat) × Nat × Nat :=
  if h : idx < syms.size then
    match syms[idx]'h with
    | .colored c | .phyrexian c =>
      let i := manaTypeIdx (.colored c)
      let fixed' := manaVecAddAt fixed hfixed i (manaTypeIdx_lt_six _) 1
      parseManaCostLoop syms (idx + 1) fixed' (manaVecAddAt_valid fixed hfixed i (manaTypeIdx_lt_six _) 1)
        hybs tbs gen (minU + 1)
    | .colorless =>
      let fixed' := manaVecAddAt fixed hfixed 5 (by decide) 1
      parseManaCostLoop syms (idx + 1) fixed' (manaVecAddAt_valid fixed hfixed 5 (by decide) 1)
        hybs tbs gen (minU + 1)
    | .hybrid a b =>
      let ia := manaTypeIdx (.colored a)
      let ib := manaTypeIdx (.colored b)
      let lo := min ia ib
      let hi := max ia ib
      let hybs' :=
        match hfind : hybs.findIdx? (fun (x, y, _) => x == lo && y == hi) with
        | some j =>
          have hj : j < hybs.size := (Array.findIdx?_eq_some_iff_getElem.mp hfind).1
          let (_, _, cnt) := hybs[j]'hj
          hybs.set j (lo, hi, cnt + 1) hj
        | none => hybs.push (lo, hi, 1)
      parseManaCostLoop syms (idx + 1) fixed hfixed hybs' tbs gen (minU + 1)
    | .twobrid c =>
      let ic := manaTypeIdx (.colored c)
      let tbs' :=
        match hfind : tbs.findIdx? (fun (x, _) => x == ic) with
        | some j =>
          have hj : j < tbs.size := (Array.findIdx?_eq_some_iff_getElem.mp hfind).1
          let (_, cnt) := tbs[j]'hj
          tbs.set j (ic, cnt + 1) hj
        | none => tbs.push (ic, 1)
      parseManaCostLoop syms (idx + 1) fixed hfixed hybs tbs' gen (minU + 1)
    | .generic n =>
      parseManaCostLoop syms (idx + 1) fixed hfixed hybs tbs (gen + n) (minU + n)
    | .x =>
      parseManaCostLoop syms (idx + 1) fixed hfixed hybs tbs gen minU
  else (fixed, hybs, tbs, gen, minU)
termination_by syms.size - idx

private theorem parseManaCostLoop_valid (syms : Array ManaSymbol) (idx : Nat)
    (fixed : ManaVec) (hfixed : fixed.Valid)
    (hybs : Array (Nat × Nat × Nat)) (tbs : Array (Nat × Nat))
    (gen minU : Nat)
    (hhybs : ∀ h ∈ hybs, h.1 < 6 ∧ h.2.1 < 6)
    (htbs : ∀ tb ∈ tbs, tb.1 < 6) :
    let res := parseManaCostLoop syms idx fixed hfixed hybs tbs gen minU
    res.1.Valid ∧
    (∀ h ∈ res.2.1, h.1 < 6 ∧ h.2.1 < 6) ∧
    (∀ tb ∈ res.2.2.1, tb.1 < 6) := by
  unfold parseManaCostLoop
  split
  · rename_i h
    dsimp only
    cases syms[idx]'h with
    | colored c => exact parseManaCostLoop_valid syms (idx + 1) _ _ hybs tbs gen (minU + 1) hhybs htbs
    | phyrexian c => exact parseManaCostLoop_valid syms (idx + 1) _ _ hybs tbs gen (minU + 1) hhybs htbs
    | colorless => exact parseManaCostLoop_valid syms (idx + 1) _ _ hybs tbs gen (minU + 1) hhybs htbs
    | hybrid a b =>
      apply parseManaCostLoop_valid syms (idx + 1) fixed hfixed _ tbs gen (minU + 1) _ htbs
      intro hmem hm
      have ha : manaTypeIdx (.colored a) < 6 := manaTypeIdx_lt_six _
      have hb : manaTypeIdx (.colored b) < 6 := manaTypeIdx_lt_six _
      split at hm
      · rcases Array.mem_or_eq_of_mem_set hm with h1 | rfl
        · exact hhybs hmem h1
        · dsimp only; omega
      · rcases Array.mem_push.mp hm with h1 | rfl
        · exact hhybs hmem h1
        · dsimp only; omega
    | twobrid c =>
      apply parseManaCostLoop_valid syms (idx + 1) fixed hfixed hybs _ gen (minU + 1) hhybs _
      intro tb htb
      have hc : manaTypeIdx (.colored c) < 6 := manaTypeIdx_lt_six _
      split at htb
      · rcases Array.mem_or_eq_of_mem_set htb with h1 | rfl
        · exact htbs tb h1
        · exact hc
      · rcases Array.mem_push.mp htb with h1 | rfl
        · exact htbs tb h1
        · exact hc
    | generic n => exact parseManaCostLoop_valid syms (idx + 1) fixed hfixed hybs tbs (gen + n) (minU + n) hhybs htbs
    | x => exact parseManaCostLoop_valid syms (idx + 1) fixed hfixed hybs tbs gen minU hhybs htbs
  · exact ⟨hfixed, hhybs, htbs⟩
termination_by syms.size - idx

def parseManaCost (cost : ManaCost) (spend : ManaSpend := {}) : ParsedManaCost :=
  let res := parseManaCostLoop cost.symbols 0 manaVecZero manaVecZero_valid #[] #[] 0 0
  let wildMask : Nat :=
    if spend.spendAsAnyColor || spend.spendColorAsAny.isColorless then 0
    else Color.all.foldl (fun m c =>
      if spend.spendColorAsAny.contains c then m ||| (1 <<< manaTypeIdx (.colored c)) else m) 0
  { fixedNeed := res.1, hybrids := res.2.1, twobrids := res.2.2.1,
    genericNeed := res.2.2.2.1, minUnits := res.2.2.2.2
    anyColor := spend.spendAsAnyColor, wildMask }

theorem parseManaCost_valid (cost : ManaCost) (spend : ManaSpend := {}) :
    (parseManaCost cost spend).Valid :=
  parseManaCostLoop_valid cost.symbols 0 manaVecZero manaVecZero_valid #[] #[] 0 0
    (fun _ h => by simp at h) (fun _ h => by simp at h)

/-! ### Min-Cost Max-Flow Core (`solveSingleUnitFlow`) -/

/-- Directed residual edge in the 6-mana-type min-cost max-flow network. -/
structure FlowEdge where
  src : Nat
  to : Nat
  rev : Nat
  cap : Nat
  cost : Int
deriving Inhabited

/-- Equivalence bucket of single-unit mana sources sharing `(mask, unitCost)`. -/
structure SingleBucket where
  mask : Nat
  cap : Nat
  unitCost : Int
deriving Inhabited

/-- Residual flow network (`edges` paired forward/reverse + adjacency index lists). -/
structure FlowNet where
  numNodes : Nat
  edges : Array FlowEdge
  adj : Array (Array Nat)
deriving Inhabited

/-- Graph-index invariant for `FlowNet` discharging all residual-graph indexing. -/
def FlowNet.Valid (net : FlowNet) : Prop :=
  net.adj.size = net.numNodes ∧
  (∀ i (hi : i < net.edges.size),
    (net.edges[i]'hi).src < net.numNodes ∧
    (net.edges[i]'hi).to < net.numNodes ∧
    (net.edges[i]'hi).rev < net.edges.size) ∧
  (∀ u (hu : u < net.adj.size), ∀ eIdx ∈ net.adj[u]'hu,
    ∃ (he : eIdx < net.edges.size), (net.edges[eIdx]'he).src = u)

def FlowNet.empty (numNodes : Nat) : FlowNet :=
  { numNodes, edges := #[], adj := Array.replicate numNodes #[] }

theorem FlowNet.empty_valid (numNodes : Nat) : (FlowNet.empty numNodes).Valid := by
  refine ⟨by simp [FlowNet.empty], fun i hi => by simp [FlowNet.empty] at hi, fun u hu eIdx he => ?_⟩
  simp [FlowNet.empty] at he

def FlowNet.addEdge (net : FlowNet) (u v cap : Nat) (cost : Int)
    (hvalid : net.Valid) (hu : u < net.numNodes) (hv : v < net.numNodes) :
    Nat × FlowNet :=
  let fwdIdx := net.edges.size
  let revIdx := fwdIdx + 1
  let edges' := (net.edges.push { src := u, to := v, rev := revIdx, cap, cost }).push
    { src := v, to := u, rev := fwdIdx, cap := 0, cost := -cost }
  have huAdj : u < net.adj.size := by rw [hvalid.1]; exact hu
  let adj1 := net.adj.set u ((net.adj[u]'huAdj).push fwdIdx) huAdj
  have hvAdj : v < adj1.size := by simp [adj1, hvalid.1, hv]
  let adj2 := adj1.set v ((adj1[v]'hvAdj).push revIdx) hvAdj
  (fwdIdx, { numNodes := net.numNodes, edges := edges', adj := adj2 })

theorem FlowNet.addEdge_numNodes (net : FlowNet) (u v cap : Nat) (cost : Int)
    (hvalid : net.Valid) (hu : u < net.numNodes) (hv : v < net.numNodes) :
    (net.addEdge u v cap cost hvalid hu hv).2.numNodes = net.numNodes := rfl

theorem FlowNet.addEdge_idx (net : FlowNet) (u v cap : Nat) (cost : Int)
    (hvalid : net.Valid) (hu : u < net.numNodes) (hv : v < net.numNodes) :
    (net.addEdge u v cap cost hvalid hu hv).1 = net.edges.size := rfl

theorem FlowNet.addEdge_edges_size (net : FlowNet) (u v cap : Nat) (cost : Int)
    (hvalid : net.Valid) (hu : u < net.numNodes) (hv : v < net.numNodes) :
    (net.addEdge u v cap cost hvalid hu hv).2.edges.size = net.edges.size + 2 := by
  simp [FlowNet.addEdge]

theorem FlowNet.addEdge_valid (net : FlowNet) (u v cap : Nat) (cost : Int)
    (hvalid : net.Valid) (hu : u < net.numNodes) (hv : v < net.numNodes) :
    (net.addEdge u v cap cost hvalid hu hv).2.Valid := by
  unfold FlowNet.addEdge FlowNet.Valid
  dsimp only
  let fwdEdge : FlowEdge := { src := u, to := v, rev := net.edges.size + 1, cap, cost }
  let revEdge : FlowEdge := { src := v, to := u, rev := net.edges.size, cap := 0, cost := -cost }
  let edges1 := net.edges.push fwdEdge
  let edges2 := edges1.push revEdge
  have hsz1 : edges1.size = net.edges.size + 1 := Array.size_push ..
  have hsz2 : edges2.size = net.edges.size + 2 := by rw [Array.size_push, hsz1]
  have hgetOld : ∀ (i : Nat) (hi : i < net.edges.size),
      edges2[i]'(by omega) = net.edges[i]'hi := by
    intro i hi
    rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt hi]
  have hgetFwd : edges2[net.edges.size]'(by omega) = fwdEdge := by
    rw [Array.getElem_push_lt (by omega), Array.getElem_push_eq]
  have hgetRev : edges2[net.edges.size + 1]'(by omega) = revEdge := by
    have hEq : edges2[edges1.size]'(by omega) = revEdge := Array.getElem_push_eq
    simpa [hsz1] using hEq
  have huAdj : u < net.adj.size := by rw [hvalid.1]; exact hu
  let adj1 := net.adj.set u ((net.adj[u]'huAdj).push net.edges.size) huAdj
  have hvAdj : v < adj1.size := by simp [adj1, hvalid.1, hv]
  let adj2 := adj1.set v ((adj1[v]'hvAdj).push (net.edges.size + 1)) hvAdj
  change adj2.size = net.numNodes ∧
    (∀ i (hi : i < edges2.size),
      (edges2[i]'hi).src < net.numNodes ∧ (edges2[i]'hi).to < net.numNodes ∧ (edges2[i]'hi).rev < edges2.size) ∧
    (∀ w (hw : w < adj2.size),
      ∀ eIdx ∈ adj2[w]'hw,
      ∃ (he : eIdx < edges2.size), (edges2[eIdx]'he).src = w)
  refine ⟨by simp [adj2, adj1, hvalid.1], ?_, ?_⟩
  · intro i hi
    by_cases h1 : i < net.edges.size
    · rw [hgetOld i h1]
      have hOld := hvalid.2.1 i h1
      exact ⟨hOld.1, hOld.2.1, by omega⟩
    · by_cases h2 : i = net.edges.size
      · subst h2
        rw [hgetFwd]
        exact ⟨hu, hv, by dsimp [fwdEdge]; omega⟩
      · have h3 : i = net.edges.size + 1 := by omega
        subst h3
        rw [hgetRev]
        exact ⟨hv, hu, by dsimp [revEdge]; omega⟩
  · intro w hw eIdx he
    have hwNet : w < net.adj.size := by simp [adj2, adj1] at hw; exact hw
    by_cases hwv : w = v
    · simp only [adj2, Array.getElem_set, hwv, ↓reduceIte] at he
      rcases Array.mem_push.mp he with he1 | rfl
      · by_cases hvu : v = u
        · simp only [adj1, Array.getElem_set, hvu, ↓reduceIte] at he1
          rcases Array.mem_push.mp he1 with he0 | rfl
          · obtain ⟨helt, hsrc⟩ := hvalid.2.2 u huAdj eIdx he0
            exact ⟨by omega, by rw [hgetOld eIdx helt, hsrc, hwv, hvu]⟩
          · exact ⟨by omega, by rw [hgetFwd]; exact (hwv.trans hvu).symm⟩
        · simp only [adj1, Array.getElem_set, Ne.symm hvu, ↓reduceIte] at he1
          obtain ⟨helt, hsrc⟩ := hvalid.2.2 v (by rw [hvalid.1]; exact hv) eIdx he1
          exact ⟨by omega, by rw [hgetOld eIdx helt, hsrc, hwv]⟩
      · exact ⟨by omega, by rw [hgetRev]; exact hwv.symm⟩
    · simp only [adj2, Array.getElem_set, Ne.symm hwv, ↓reduceIte] at he
      by_cases hwu : w = u
      · simp only [adj1, Array.getElem_set, hwu, ↓reduceIte] at he
        rcases Array.mem_push.mp he with he0 | rfl
        · obtain ⟨helt, hsrc⟩ := hvalid.2.2 u huAdj eIdx he0
          exact ⟨by omega, by rw [hgetOld eIdx helt, hsrc, hwu]⟩
        · exact ⟨by omega, by rw [hgetFwd]; exact hwu.symm⟩
      · simp only [adj1, Array.getElem_set, Ne.symm hwu, ↓reduceIte] at he
        obtain ⟨helt, hsrc⟩ := hvalid.2.2 w hwNet eIdx he
        exact ⟨by omega, by rw [hgetOld eIdx helt]; exact hsrc⟩

/-- Bellman-Ford shortest-path state over a `FlowNet`. -/
structure BfState where
  dist : Array Int
  parentNode : Array Nat
  parentEdge : Array Nat
  changed : Bool
deriving Inhabited

/-- Bounds & parent-edge consistency invariant for `BfState`. -/
def BfState.Valid (net : FlowNet) (st : BfState) : Prop :=
  st.dist.size = net.numNodes ∧
  st.parentNode.size = net.numNodes ∧
  st.parentEdge.size = net.numNodes ∧
  (∀ v (hv : v < st.parentNode.size) (hvpe : v < st.parentEdge.size),
    st.parentNode[v]'hv < net.numNodes →
    ∃ (he : st.parentEdge[v]'hvpe < net.edges.size),
      (net.edges[st.parentEdge[v]'hvpe]'he).src = st.parentNode[v]'hv ∧
      (net.edges[st.parentEdge[v]'hvpe]'he).to = v ∧
      0 < (net.edges[st.parentEdge[v]'hvpe]'he).cap)

def flowInf : Int := 1000000000000

def bfInit (net : FlowNet) (hsrc : 0 < net.numNodes) : BfState :=
  let dist0 := Array.replicate net.numNodes flowInf
  have h0 : 0 < dist0.size := by simp [dist0, hsrc]
  { dist := dist0.set 0 0 h0
    parentNode := Array.replicate net.numNodes net.numNodes
    parentEdge := Array.replicate net.numNodes 0
    changed := false }

theorem bfInit_valid (net : FlowNet) (hsrc : 0 < net.numNodes) :
    (bfInit net hsrc).Valid net := by
  refine ⟨by simp [bfInit], by simp [bfInit], by simp [bfInit], fun v hv _ hlt => ?_⟩
  simp [bfInit] at hlt

private def bfRelaxUpdate (st : BfState) (u to eIdx : Nat) (nd : Int)
    (htoDist : to < st.dist.size) (htoPN : to < st.parentNode.size)
    (htoPE : to < st.parentEdge.size) : BfState :=
  { dist := st.dist.set to nd htoDist
    parentNode := st.parentNode.set to u htoPN
    parentEdge := st.parentEdge.set to eIdx htoPE
    changed := true }

private theorem bfRelaxUpdate_valid (net : FlowNet) (st : BfState) (hst : st.Valid net)
    (u to eIdx : Nat) (nd : Int)
    (htoDist : to < st.dist.size) (htoPN : to < st.parentNode.size)
    (htoPE : to < st.parentEdge.size)
    (he : eIdx < net.edges.size)
    (hsrc : (net.edges[eIdx]'he).src = u) (hto : (net.edges[eIdx]'he).to = to)
    (hcap : 0 < (net.edges[eIdx]'he).cap) :
    (bfRelaxUpdate st u to eIdx nd htoDist htoPN htoPE).Valid net := by
  refine ⟨by simp [bfRelaxUpdate, hst.1], by simp [bfRelaxUpdate, hst.2.1],
    by simp [bfRelaxUpdate, hst.2.2.1], ?_⟩
  intro v hv hvpe hlt
  by_cases hve : v = to
  · subst hve
    simp only [bfRelaxUpdate, Array.getElem_set_self] at hlt ⊢
    exact ⟨he, hsrc, hto, hcap⟩
  · have hvPN : v < st.parentNode.size := by simpa [bfRelaxUpdate] using hv
    have hvPE : v < st.parentEdge.size := by simpa [bfRelaxUpdate] using hvpe
    simp only [bfRelaxUpdate, Array.getElem_set, Ne.symm hve, ↓reduceIte] at hlt ⊢
    exact hst.2.2.2 v hvPN hvPE hlt

def bfRelaxAdj (net : FlowNet) (hnet : net.Valid) (u : Nat) (hu : u < net.numNodes)
    (du : Int) (idx : Nat) (st : BfState) (hst : st.Valid net) : BfState :=
  have huAdj : u < net.adj.size := by rw [hnet.1]; exact hu
  let adjU := net.adj[u]'huAdj
  if hi : idx < adjU.size then
    let eIdx := adjU[idx]'hi
    have heSpec := hnet.2.2 u huAdj eIdx (Array.getElem_mem hi)
    have he : eIdx < net.edges.size := heSpec.1
    let e := net.edges[eIdx]'he
    if hcap : e.cap > 0 then
      let nd := du + e.cost
      have hto : e.to < net.numNodes := (hnet.2.1 eIdx he).2.1
      have htoDist : e.to < st.dist.size := by rw [hst.1]; exact hto
      if nd < st.dist[e.to]'htoDist then
        have htoPN : e.to < st.parentNode.size := by rw [hst.2.1]; exact hto
        have htoPE : e.to < st.parentEdge.size := by rw [hst.2.2.1]; exact hto
        let st' := bfRelaxUpdate st u e.to eIdx nd htoDist htoPN htoPE
        have hst' : st'.Valid net :=
          bfRelaxUpdate_valid net st hst u e.to eIdx nd htoDist htoPN htoPE he heSpec.2 rfl hcap
        bfRelaxAdj net hnet u hu du (idx + 1) st' hst'
      else
        bfRelaxAdj net hnet u hu du (idx + 1) st hst
    else
      bfRelaxAdj net hnet u hu du (idx + 1) st hst
  else st
termination_by (net.adj[u]'(by rw [hnet.1]; exact hu)).size - idx
decreasing_by all_goals (dsimp only [adjU] at hi; omega)

theorem bfRelaxAdj_valid (net : FlowNet) (hnet : net.Valid) (u : Nat) (hu : u < net.numNodes)
    (du : Int) (idx : Nat) (st : BfState) (hst : st.Valid net) :
    (bfRelaxAdj net hnet u hu du idx st hst).Valid net := by
  unfold bfRelaxAdj
  dsimp only
  split
  · split
    · split
      · exact bfRelaxAdj_valid net hnet u hu du (idx + 1) _ _
      · exact bfRelaxAdj_valid net hnet u hu du (idx + 1) st hst
    · exact bfRelaxAdj_valid net hnet u hu du (idx + 1) st hst
  · exact hst
termination_by (net.adj[u]'(by rw [hnet.1]; exact hu)).size - idx

def bfPass (net : FlowNet) (hnet : net.Valid) (u : Nat) (st : BfState) (hst : st.Valid net) :
    BfState :=
  if hu : u < net.numNodes then
    have huDist : u < st.dist.size := by rw [hst.1]; exact hu
    let du := st.dist[u]'huDist
    let st' := if du < flowInf then bfRelaxAdj net hnet u hu du 0 st hst else st
    have hst' : st'.Valid net := by
      dsimp only [st']
      split
      · exact bfRelaxAdj_valid net hnet u hu du 0 st hst
      · exact hst
    bfPass net hnet (u + 1) st' hst'
  else st
termination_by net.numNodes - u

theorem bfPass_valid (net : FlowNet) (hnet : net.Valid) (u : Nat) (st : BfState)
    (hst : st.Valid net) : (bfPass net hnet u st hst).Valid net := by
  unfold bfPass
  split
  · exact bfPass_valid net hnet (u + 1) _ _
  · exact hst
termination_by net.numNodes - u

def bfLoop (net : FlowNet) (hnet : net.Valid) :
    Nat → (st : BfState) → st.Valid net → BfState
  | 0, st, _ => st
  | iter + 1, st, hst =>
    let st0 : BfState := { st with changed := false }
    have hst0 : st0.Valid net := hst
    let st1 := bfPass net hnet 0 st0 hst0
    have hst1 : st1.Valid net := bfPass_valid net hnet 0 st0 hst0
    if !st1.changed then st1
    else bfLoop net hnet iter st1 hst1

theorem bfLoop_valid (net : FlowNet) (hnet : net.Valid) (iter : Nat)
    (st : BfState) (hst : st.Valid net) :
    (bfLoop net hnet iter st hst).Valid net := by
  induction iter generalizing st with
  | zero => exact hst
  | succ k ih =>
    unfold bfLoop
    dsimp only
    split
    · exact bfPass_valid net hnet 0 { st with changed := false } hst
    · exact ih _ (bfPass_valid net hnet 0 { st with changed := false } hst)

/-- Trace a simple augmenting path from `srcNode = 0` to `cur` in forward edge order,
returning `(pathEdges, bottleneckCap)` when `0` is reached without repeating nodes. -/
def traceAugmentPath (net : FlowNet) (st : BfState)
    (hnet : net.Valid) (hst : st.Valid net) :
    (fuel cur : Nat) → (cur < net.numNodes) →
    (visited : Array Bool) → (visited.size = net.numNodes) →
    (acc : List Nat) → (minCap : Nat) →
    Option (List Nat × Nat)
  | 0, cur, _, _, _, acc, minCap =>
    if cur == 0 then some (acc, minCap) else none
  | fuel + 1, cur, hcur, visited, hvis, acc, minCap =>
    if cur == 0 then
      some (acc, minCap)
    else
      have hcurVis : cur < visited.size := by rw [hvis]; exact hcur
      if visited[cur]'hcurVis then
        none
      else
        have hcurPN : cur < st.parentNode.size := by rw [hst.2.1]; exact hcur
        let prev := st.parentNode[cur]'hcurPN
        if hprev : prev < net.numNodes then
          have hcurPE : cur < st.parentEdge.size := by rw [hst.2.2.1]; exact hcur
          let eIdx := st.parentEdge[cur]'hcurPE
          have he : eIdx < net.edges.size := (hst.2.2.2 cur hcurPN hcurPE hprev).1
          let cap := (net.edges[eIdx]'he).cap
          let visited' := visited.set cur true hcurVis
          traceAugmentPath net st hnet hst fuel prev hprev visited'
            (by simp [visited', hvis]) (eIdx :: acc) (min minCap cap)
        else
          none

/-- Push `push` units along a single residual edge `eIdx` (and its reverse `e.rev`). -/
def augmentSingleEdge (edges : Array FlowEdge) (eIdx push : Nat)
    (he : eIdx < edges.size) (hrev : (edges[eIdx]'he).rev < edges.size) : Array FlowEdge :=
  let e := edges[eIdx]'he
  let edges1 := edges.set eIdx { e with cap := e.cap - push } he
  have hrev1 : e.rev < edges1.size := by simpa [edges1] using hrev
  let revE := edges1[e.rev]'hrev1
  edges1.set e.rev { revE with cap := revE.cap + push } hrev1

theorem augmentSingleEdge_size (edges : Array FlowEdge) (eIdx push : Nat)
    (he : eIdx < edges.size) (hrev : (edges[eIdx]'he).rev < edges.size) :
    (augmentSingleEdge edges eIdx push he hrev).size = edges.size := by
  simp [augmentSingleEdge]

theorem augmentSingleEdge_topology (edges : Array FlowEdge) (eIdx push : Nat)
    (he : eIdx < edges.size) (hrev : (edges[eIdx]'he).rev < edges.size)
    (i : Nat) (hi : i < edges.size) :
    let e' := (augmentSingleEdge edges eIdx push he hrev)[i]'(by rw [augmentSingleEdge_size]; exact hi)
    let e0 := edges[i]'hi
    e'.src = e0.src ∧ e'.to = e0.to ∧ e'.rev = e0.rev ∧ e'.cost = e0.cost := by
  unfold augmentSingleEdge
  dsimp only
  by_cases h1 : i = (edges[eIdx]'he).rev
  · subst h1
    simp only [Array.getElem_set_self]
    by_cases h2 : (edges[eIdx]'he).rev = eIdx
    · simp [h2]
    · simp [Array.getElem_set, Ne.symm h2]
  · simp only [Array.getElem_set, Ne.symm h1, ↓reduceIte]
    by_cases h2 : i = eIdx
    · subst h2; simp
    · simp [Ne.symm h2]

/-- Push `push` units along every edge in `path`, preserving `FlowNet.Valid`. -/
def applyAugmentPath (net : FlowNet) (hnet : net.Valid) (push : Nat) :
    List Nat → FlowNet
  | [] => net
  | eIdx :: rest =>
    if he : eIdx < net.edges.size then
      have hrev : (net.edges[eIdx]'he).rev < net.edges.size := (hnet.2.1 eIdx he).2.2
      let edges' := augmentSingleEdge net.edges eIdx push he hrev
      let net' : FlowNet := { net with edges := edges' }
      have hnet' : net'.Valid := by
        refine ⟨hnet.1, ?_, ?_⟩
        · intro i hi
          have hi0 : i < net.edges.size := by simpa [net', edges', augmentSingleEdge_size] using hi
          have htop := augmentSingleEdge_topology net.edges eIdx push he hrev i hi0
          have hold := hnet.2.1 i hi0
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [net', edges']; rw [htop.1]; exact hold.1
          · dsimp only [net', edges']; rw [htop.2.1]; exact hold.2.1
          · dsimp only [net', edges']; rw [htop.2.2.1, augmentSingleEdge_size]; exact hold.2.2
        · intro u hu idx hmem
          obtain ⟨hidx0, hsrc0⟩ := hnet.2.2 u hu idx hmem
          have htop := augmentSingleEdge_topology net.edges eIdx push he hrev idx hidx0
          exact ⟨by simp [net', edges', augmentSingleEdge_size, hidx0], by
            dsimp only [net', edges']; rw [htop.1]; exact hsrc0⟩
      applyAugmentPath net' hnet' push rest
    else net

theorem applyAugmentPath_numNodes (net : FlowNet) (hnet : net.Valid) (push : Nat)
    (path : List Nat) : (applyAugmentPath net hnet push path).numNodes = net.numNodes := by
  induction path generalizing net with
  | nil => rfl
  | cons eIdx rest ih =>
    unfold applyAugmentPath
    split
    · exact ih _ _
    · rfl

theorem applyAugmentPath_edges_size (net : FlowNet) (hnet : net.Valid) (push : Nat)
    (path : List Nat) : (applyAugmentPath net hnet push path).edges.size = net.edges.size := by
  induction path generalizing net with
  | nil => rfl
  | cons eIdx rest ih =>
    unfold applyAugmentPath
    split
    · rename_i he
      have hrev : (net.edges[eIdx]'he).rev < net.edges.size := (hnet.2.1 eIdx he).2.2
      have hstep := ih { net with edges := augmentSingleEdge net.edges eIdx push he hrev }
        (by
          refine ⟨hnet.1, ?_, ?_⟩
          · intro i hi
            have hi0 : i < net.edges.size := by simpa [augmentSingleEdge_size] using hi
            have htop := augmentSingleEdge_topology net.edges eIdx push he hrev i hi0
            have hold := hnet.2.1 i hi0
            exact ⟨by rw [htop.1]; exact hold.1, by rw [htop.2.1]; exact hold.2.1,
              by rw [htop.2.2.1, augmentSingleEdge_size]; exact hold.2.2⟩
          · intro u hu idx hmem
            obtain ⟨hidx0, hsrc0⟩ := hnet.2.2 u hu idx hmem
            have htop := augmentSingleEdge_topology net.edges eIdx push he hrev idx hidx0
            exact ⟨by simp [augmentSingleEdge_size, hidx0], by rw [htop.1]; exact hsrc0⟩)
      simpa [augmentSingleEdge_size] using hstep
    · rfl

theorem applyAugmentPath_valid (net : FlowNet) (hnet : net.Valid) (push : Nat)
    (path : List Nat) : (applyAugmentPath net hnet push path).Valid := by
  induction path generalizing net with
  | nil => exact hnet
  | cons eIdx rest ih =>
    unfold applyAugmentPath
    split
    · exact ih _ _
    · exact hnet

/-- Build Pool → Mana edges (`srcNode = 0 → manaBase + t`). -/
def buildPoolEdges (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (t : Nat) (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) : FlowNet :=
  if ht : t < 6 then
    let cnt := basePoolVec[t]'(by rw [hpool]; exact ht)
    if cnt > 0 then
      let net' := (net.addEdge 0 (2 + t) cnt 0 hnet (by omega) (by omega)).2
      buildPoolEdges basePoolVec hpool (t + 1) net'
        (FlowNet.addEdge_valid net 0 (2 + t) cnt 0 hnet (by omega) (by omega))
        (by rw [FlowNet.addEdge_numNodes]; exact h8)
    else
      buildPoolEdges basePoolVec hpool (t + 1) net hnet h8
  else net
termination_by 6 - t

theorem buildPoolEdges_numNodes (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (t : Nat) (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) :
    (buildPoolEdges basePoolVec hpool t net hnet h8).numNodes = net.numNodes := by
  unfold buildPoolEdges
  split
  · dsimp only
    split
    · rw [buildPoolEdges_numNodes, FlowNet.addEdge_numNodes]
    · exact buildPoolEdges_numNodes basePoolVec hpool (t + 1) net hnet h8
  · rfl
termination_by 6 - t

theorem buildPoolEdges_valid (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (t : Nat) (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) :
    (buildPoolEdges basePoolVec hpool t net hnet h8).Valid := by
  unfold buildPoolEdges
  split
  · dsimp only
    split
    · exact buildPoolEdges_valid basePoolVec hpool (t + 1) _ _ _
    · exact buildPoolEdges_valid basePoolVec hpool (t + 1) net hnet h8
  · exact hnet
termination_by 6 - t

/-- Build Bucket `k` → Mana edges (`bNode → manaBase + t` for enabled bits in `b.mask`). -/
def buildOneBucketTypeEdges (netNum bNode : Nat) (hbNode : bNode < netNum) (b : SingleBucket)
    (t : Nat) (net : FlowNet) (hnet : net.Valid) (hnum : net.numNodes = netNum)
    (h8 : 8 ≤ netNum) (row : Array (Option Nat)) (hrow : row.size = 6) :
    FlowNet × Array (Option Nat) :=
  if ht : t < 6 then
    if ((b.mask >>> t) &&& 1) == 1 then
      let typeCost : Int := if t == 5 then 0 else 1
      let addRes := net.addEdge bNode (2 + t) b.cap typeCost hnet
        (by rw [hnum]; exact hbNode) (by omega)
      let row' := row.set t (some addRes.1) (by rw [hrow]; exact ht)
      buildOneBucketTypeEdges netNum bNode hbNode b (t + 1) addRes.2
        (FlowNet.addEdge_valid net bNode (2 + t) b.cap typeCost hnet (by rw [hnum]; exact hbNode) (by omega))
        (by rw [FlowNet.addEdge_numNodes]; exact hnum) h8 row' (by simp [row', hrow])
    else
      buildOneBucketTypeEdges netNum bNode hbNode b (t + 1) net hnet hnum h8 row hrow
  else (net, row)
termination_by 6 - t

theorem buildOneBucketTypeEdges_props (netNum bNode : Nat) (hbNode : bNode < netNum) (b : SingleBucket)
    (t : Nat) (net : FlowNet) (hnet : net.Valid) (hnum : net.numNodes = netNum)
    (h8 : 8 ≤ netNum) (row : Array (Option Nat)) (hrow : row.size = 6)
    (hrowIdx : ∀ j (hj : j < row.size), ∀ eIdx, row[j]'hj = some eIdx → eIdx < net.edges.size) :
    let res := buildOneBucketTypeEdges netNum bNode hbNode b t net hnet hnum h8 row hrow
    res.1.numNodes = netNum ∧
    res.1.Valid ∧
    net.edges.size ≤ res.1.edges.size ∧
    res.2.size = 6 ∧
    (∀ j (hj : j < res.2.size), ∀ eIdx, res.2[j]'hj = some eIdx → eIdx < res.1.edges.size) := by
  unfold buildOneBucketTypeEdges
  split
  · rename_i ht
    split
    · let typeCost : Int := if t == 5 then 0 else 1
      let addRes := net.addEdge bNode (2 + t) b.cap typeCost hnet (by rw [hnum]; exact hbNode) (by omega)
      let row' := row.set t (some addRes.1) (by rw [hrow]; exact ht)
      have hsz : addRes.2.edges.size = net.edges.size + 2 := FlowNet.addEdge_edges_size ..
      have hidx : addRes.1 = net.edges.size := FlowNet.addEdge_idx ..
      have hrowIdx' : ∀ j (hj : j < row'.size), ∀ eIdx, row'[j]'hj = some eIdx → eIdx < addRes.2.edges.size := by
        intro j hj eIdx heq
        by_cases hjt : j = t
        · subst hjt
          simp only [row', Array.getElem_set_self] at heq
          cases heq; omega
        · have hj0 : j < row.size := by simpa [row'] using hj
          simp only [row', Array.getElem_set, Ne.symm hjt, ↓reduceIte] at heq
          have := hrowIdx j hj0 eIdx heq
          omega
      have ih := buildOneBucketTypeEdges_props netNum bNode hbNode b (t + 1) addRes.2
        (FlowNet.addEdge_valid net bNode (2 + t) b.cap typeCost hnet (by rw [hnum]; exact hbNode) (by omega))
        (by rw [FlowNet.addEdge_numNodes]; exact hnum) h8 row' (by simp [row', hrow]) hrowIdx'
      dsimp only [addRes, row', typeCost] at ih hsz ⊢
      exact ⟨ih.1, ih.2.1, Nat.le_trans (by omega) ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2⟩
    · exact buildOneBucketTypeEdges_props netNum bNode hbNode b (t + 1) net hnet hnum h8 row hrow hrowIdx
  · exact ⟨hnum, hnet, Nat.le_refl _, hrow, hrowIdx⟩
termination_by 6 - t

/-- Build Source → Bucket → Mana edges for all buckets `k < buckets.size`. -/
def buildBucketEdges (netNum : Nat) (buckets : Array SingleBucket) (k : Nat)
    (net : FlowNet) (hnet : net.Valid) (hnum : net.numNodes = netNum)
    (hb : 8 + buckets.size ≤ netNum)
    (bte : Array (Array (Option Nat))) (hbte : bte.size = buckets.size) :
    FlowNet × Array (Array (Option Nat)) :=
  if hk : k < buckets.size then
    let b := buckets[k]'hk
    if b.cap > 0 then
      let bNode := 8 + k
      let net1 := (net.addEdge 0 bNode b.cap b.unitCost hnet (by omega) (by omega)).2
      have hnet1 : net1.Valid := FlowNet.addEdge_valid net 0 bNode b.cap b.unitCost hnet (by omega) (by omega)
      have hnum1 : net1.numNodes = netNum := by rw [FlowNet.addEdge_numNodes]; exact hnum
      let oneRes :=
        buildOneBucketTypeEdges netNum bNode (by omega) b 0 net1 hnet1 hnum1 (by omega)
          (Array.replicate 6 none) (by simp)
      have hProps :=
        buildOneBucketTypeEdges_props netNum bNode (by omega) b 0 net1 hnet1 hnum1 (by omega)
          (Array.replicate 6 none) (by simp) (fun j hj _ heq => by
            simp only [Array.getElem_replicate] at heq; cases heq)
      let bte' := bte.set k oneRes.2 (by rw [hbte]; exact hk)
      buildBucketEdges netNum buckets (k + 1) oneRes.1 hProps.2.1 hProps.1 hb bte' (by simp [bte', hbte])
    else
      buildBucketEdges netNum buckets (k + 1) net hnet hnum hb bte hbte
  else (net, bte)
termination_by buckets.size - k

theorem buildBucketEdges_props (netNum : Nat) (buckets : Array SingleBucket) (k : Nat)
    (net : FlowNet) (hnet : net.Valid) (hnum : net.numNodes = netNum)
    (hb : 8 + buckets.size ≤ netNum)
    (bte : Array (Array (Option Nat))) (hbte : bte.size = buckets.size)
    (hbteRows : ∀ j (hj : j < bte.size),
      (bte[j]'hj).size = 6 ∧
      ∀ t (ht : t < (bte[j]'hj).size), ∀ eIdx, (bte[j]'hj)[t]'ht = some eIdx → eIdx < net.edges.size) :
    let res := buildBucketEdges netNum buckets k net hnet hnum hb bte hbte
    res.1.numNodes = netNum ∧
    res.1.Valid ∧
    net.edges.size ≤ res.1.edges.size ∧
    res.2.size = buckets.size ∧
    (∀ j (hj : j < res.2.size),
      (res.2[j]'hj).size = 6 ∧
      ∀ t (ht : t < (res.2[j]'hj).size), ∀ eIdx, (res.2[j]'hj)[t]'ht = some eIdx → eIdx < res.1.edges.size) := by
  unfold buildBucketEdges
  split
  · rename_i hk
    dsimp only
    split
    · let b := buckets[k]'hk
      let bNode := 8 + k
      let net1 := (net.addEdge 0 bNode b.cap b.unitCost hnet (by omega) (by omega)).2
      have hnet1 : net1.Valid := FlowNet.addEdge_valid net 0 bNode b.cap b.unitCost hnet (by omega) (by omega)
      have hnum1 : net1.numNodes = netNum := by rw [FlowNet.addEdge_numNodes]; exact hnum
      have hsz1 : net1.edges.size = net.edges.size + 2 := FlowNet.addEdge_edges_size ..
      let oneRes :=
        buildOneBucketTypeEdges netNum bNode (by omega) b 0 net1 hnet1 hnum1 (by omega)
          (Array.replicate 6 none) (by simp)
      have hProps :=
        buildOneBucketTypeEdges_props netNum bNode (by omega) b 0 net1 hnet1 hnum1 (by omega)
          (Array.replicate 6 none) (by simp) (fun j hj _ heq => by
            simp only [Array.getElem_replicate] at heq; cases heq)
      have hGrow : net.edges.size ≤ oneRes.1.edges.size := by
        have h2 := hProps.2.2.1
        dsimp only [oneRes] at h2 ⊢
        omega
      let bte' := bte.set k oneRes.2 (by rw [hbte]; exact hk)
      have hbteRows' : ∀ j (hj : j < bte'.size),
          (bte'[j]'hj).size = 6 ∧
          ∀ t (ht : t < (bte'[j]'hj).size), ∀ eIdx, (bte'[j]'hj)[t]'ht = some eIdx →
            eIdx < oneRes.1.edges.size := by
        intro j hj
        by_cases hjk : j = k
        · subst hjk
          simp only [bte', Array.getElem_set_self]
          exact ⟨hProps.2.2.2.1, hProps.2.2.2.2⟩
        · have hj0 : j < bte.size := by simpa [bte'] using hj
          simp only [bte', Array.getElem_set, Ne.symm hjk, ↓reduceIte]
          refine ⟨(hbteRows j hj0).1, fun t ht eIdx heq => ?_⟩
          have hlt := (hbteRows j hj0).2 t ht eIdx heq
          omega
      have ih := buildBucketEdges_props netNum buckets (k + 1) oneRes.1 hProps.2.1 hProps.1 hb bte'
        (by simp [bte', hbte]) hbteRows'
      dsimp only [oneRes, bte', net1, bNode, b] at ih hGrow ⊢
      exact ⟨ih.1, ih.2.1, Nat.le_trans hGrow ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2⟩
    · exact buildBucketEdges_props netNum buckets (k + 1) net hnet hnum hb bte hbte hbteRows
  · exact ⟨hnum, hnet, Nat.le_refl _, hbte, hbteRows⟩
termination_by buckets.size - k

/-- Build CR 609.4b wildcard Mana → Mana edges from `src` to `dst ∈ 0..4` (`dst ≠ src`). -/
def buildWildEdgesFrom (src totalNeed dst : Nat) (hsrc : src < 6)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) : FlowNet :=
  if hdst : dst < 5 then
    if src != dst then
      let net' := (net.addEdge (2 + src) (2 + dst) totalNeed 1 hnet (by omega) (by omega)).2
      buildWildEdgesFrom src totalNeed (dst + 1) hsrc net'
        (FlowNet.addEdge_valid net (2 + src) (2 + dst) totalNeed 1 hnet (by omega) (by omega))
        (by rw [FlowNet.addEdge_numNodes]; exact h8)
    else
      buildWildEdgesFrom src totalNeed (dst + 1) hsrc net hnet h8
  else net
termination_by 5 - dst

theorem buildWildEdgesFrom_props (src totalNeed dst : Nat) (hsrc : src < 6)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) :
    let res := buildWildEdgesFrom src totalNeed dst hsrc net hnet h8
    res.numNodes = net.numNodes ∧ res.Valid ∧ net.edges.size ≤ res.edges.size := by
  unfold buildWildEdgesFrom
  split
  · split
    · let net' := (net.addEdge (2 + src) (2 + dst) totalNeed 1 hnet (by omega) (by omega)).2
      have ih := buildWildEdgesFrom_props src totalNeed (dst + 1) hsrc net'
        (FlowNet.addEdge_valid net (2 + src) (2 + dst) totalNeed 1 hnet (by omega) (by omega))
        (by rw [FlowNet.addEdge_numNodes]; exact h8)
      have hsz : net'.edges.size = net.edges.size + 2 := FlowNet.addEdge_edges_size ..
      have hnum : net'.numNodes = net.numNodes := FlowNet.addEdge_numNodes ..
      dsimp only [net'] at ih hsz hnum ⊢
      exact ⟨ih.1.trans hnum, ih.2.1, Nat.le_trans (by omega) ih.2.2⟩
    · exact buildWildEdgesFrom_props src totalNeed (dst + 1) hsrc net hnet h8
  · exact ⟨rfl, hnet, Nat.le_refl _⟩
termination_by 5 - dst

/-- Build all CR 609.4b wildcard Mana → Mana edges (`anyColor` or `wildMask`). -/
def buildWildEdges (totalNeed : Nat) (anyColor : Bool) (wildMask : Nat) (src : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) : FlowNet :=
  if anyColor then
    if hsrc : src < 6 then
      let net' := buildWildEdgesFrom src totalNeed 0 hsrc net hnet h8
      have hProps := buildWildEdgesFrom_props src totalNeed 0 hsrc net hnet h8
      buildWildEdges totalNeed anyColor wildMask (src + 1) net' hProps.2.1 (by rw [hProps.1]; exact h8)
    else net
  else if wildMask != 0 then
    if hsrc : src < 5 then
      if ((wildMask >>> src) &&& 1) == 1 then
        let net' := buildWildEdgesFrom src totalNeed 0 (by omega) net hnet h8
        have hProps := buildWildEdgesFrom_props src totalNeed 0 (by omega) net hnet h8
        buildWildEdges totalNeed anyColor wildMask (src + 1) net' hProps.2.1 (by rw [hProps.1]; exact h8)
      else
        buildWildEdges totalNeed anyColor wildMask (src + 1) net hnet h8
    else net
  else net
termination_by 6 - src

theorem buildWildEdges_props (totalNeed : Nat) (anyColor : Bool) (wildMask : Nat) (src : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) :
    let res := buildWildEdges totalNeed anyColor wildMask src net hnet h8
    res.numNodes = net.numNodes ∧ res.Valid ∧ net.edges.size ≤ res.edges.size := by
  unfold buildWildEdges
  split
  · split
    · rename_i hsrc
      let net' := buildWildEdgesFrom src totalNeed 0 hsrc net hnet h8
      have h1 := buildWildEdgesFrom_props src totalNeed 0 hsrc net hnet h8
      have ih := buildWildEdges_props totalNeed anyColor wildMask (src + 1) net' h1.2.1 (by rw [h1.1]; exact h8)
      exact ⟨by rw [ih.1, h1.1], ih.2.1, Nat.le_trans h1.2.2 ih.2.2⟩
    · exact ⟨rfl, hnet, Nat.le_refl _⟩
  · split
    · split
      · rename_i hsrc
        split
        · let net' := buildWildEdgesFrom src totalNeed 0 (by omega) net hnet h8
          have h1 := buildWildEdgesFrom_props src totalNeed 0 (by omega) net hnet h8
          have ih := buildWildEdges_props totalNeed anyColor wildMask (src + 1) net' h1.2.1 (by rw [h1.1]; exact h8)
          exact ⟨by rw [ih.1, h1.1], ih.2.1, Nat.le_trans h1.2.2 ih.2.2⟩
        · exact buildWildEdges_props totalNeed anyColor wildMask (src + 1) net hnet h8
      · exact ⟨rfl, hnet, Nat.le_refl _⟩
    · exact ⟨rfl, hnet, Nat.le_refl _⟩
termination_by 6 - src

/-- Build Mana → Sink fixed demand edges (`manaBase + t → sinkNode = 1`). -/
def buildFixedDemandEdges (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid) (t : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) : FlowNet :=
  if ht : t < 6 then
    let need := fixedNeed[t]'(by rw [hfixed]; exact ht)
    if need > 0 then
      let net' := (net.addEdge (2 + t) 1 need 0 hnet (by omega) (by omega)).2
      buildFixedDemandEdges fixedNeed hfixed (t + 1) net'
        (FlowNet.addEdge_valid net (2 + t) 1 need 0 hnet (by omega) (by omega))
        (by rw [FlowNet.addEdge_numNodes]; exact h8)
    else
      buildFixedDemandEdges fixedNeed hfixed (t + 1) net hnet h8
  else net
termination_by 6 - t

theorem buildFixedDemandEdges_props (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid) (t : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) :
    let res := buildFixedDemandEdges fixedNeed hfixed t net hnet h8
    res.numNodes = net.numNodes ∧ res.Valid ∧ net.edges.size ≤ res.edges.size := by
  unfold buildFixedDemandEdges
  split
  · rename_i ht
    dsimp only
    split
    · let need := fixedNeed[t]'(by rw [hfixed]; exact ht)
      let net' := (net.addEdge (2 + t) 1 need 0 hnet (by omega) (by omega)).2
      have ih := buildFixedDemandEdges_props fixedNeed hfixed (t + 1) net'
        (FlowNet.addEdge_valid net (2 + t) 1 need 0 hnet (by omega) (by omega))
        (by rw [FlowNet.addEdge_numNodes]; exact h8)
      have hsz : net'.edges.size = net.edges.size + 2 := FlowNet.addEdge_edges_size ..
      have hnum : net'.numNodes = net.numNodes := FlowNet.addEdge_numNodes ..
      dsimp only [net'] at ih hsz hnum ⊢
      exact ⟨ih.1.trans hnum, ih.2.1, Nat.le_trans (by omega) ih.2.2⟩
    · exact buildFixedDemandEdges_props fixedNeed hfixed (t + 1) net hnet h8
  · exact ⟨rfl, hnet, Nat.le_refl _⟩
termination_by 6 - t

/-- Build Mana → Hybrid → Sink edges for `hybrids[j]`. -/
def buildHybridDemandEdges (hybBase : Nat) (hybrids : Array (Nat × Nat × Nat))
    (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6) (j : Nat)
    (net : FlowNet) (hnet : net.Valid)
    (h8 : 8 ≤ net.numNodes) (hbound : hybBase + hybrids.size ≤ net.numNodes) : FlowNet :=
  if hj : j < hybrids.size then
    let entry := hybrids[j]'hj
    have hab := hhyb entry (Array.getElem_mem hj)
    let a := entry.1
    let b := entry.2.1
    let cnt := entry.2.2
    let hNode := hybBase + j
    let net1 := (net.addEdge (2 + a) hNode cnt 0 hnet (by omega) (by omega)).2
    have hnet1 : net1.Valid := FlowNet.addEdge_valid net (2 + a) hNode cnt 0 hnet (by omega) (by omega)
    have hnum1 : net1.numNodes = net.numNodes := FlowNet.addEdge_numNodes ..
    let net2 := (net1.addEdge (2 + b) hNode cnt 0 hnet1 (by omega) (by omega)).2
    have hnet2 : net2.Valid := FlowNet.addEdge_valid net1 (2 + b) hNode cnt 0 hnet1 (by omega) (by omega)
    have hnum2 : net2.numNodes = net.numNodes := by rw [FlowNet.addEdge_numNodes, hnum1]
    let net3 := (net2.addEdge hNode 1 cnt 0 hnet2 (by omega) (by omega)).2
    have hnet3 : net3.Valid := FlowNet.addEdge_valid net2 hNode 1 cnt 0 hnet2 (by omega) (by omega)
    have hnum3 : net3.numNodes = net.numNodes := by rw [FlowNet.addEdge_numNodes, hnum2]
    buildHybridDemandEdges hybBase hybrids hhyb (j + 1) net3 hnet3
      (by omega) (by omega)
  else net
termination_by hybrids.size - j

theorem buildHybridDemandEdges_props (hybBase : Nat) (hybrids : Array (Nat × Nat × Nat))
    (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6) (j : Nat)
    (net : FlowNet) (hnet : net.Valid)
    (h8 : 8 ≤ net.numNodes) (hbound : hybBase + hybrids.size ≤ net.numNodes) :
    let res := buildHybridDemandEdges hybBase hybrids hhyb j net hnet h8 hbound
    res.numNodes = net.numNodes ∧ res.Valid ∧ net.edges.size ≤ res.edges.size := by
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
    have hnet1 : net1.Valid := FlowNet.addEdge_valid net (2 + a) hNode cnt 0 hnet (by omega) (by omega)
    have hnum1 : net1.numNodes = net.numNodes := FlowNet.addEdge_numNodes ..
    have hsz1 : net1.edges.size = net.edges.size + 2 := FlowNet.addEdge_edges_size ..
    let net2 := (net1.addEdge (2 + b) hNode cnt 0 hnet1 (by omega) (by omega)).2
    have hnet2 : net2.Valid := FlowNet.addEdge_valid net1 (2 + b) hNode cnt 0 hnet1 (by omega) (by omega)
    have hnum2 : net2.numNodes = net.numNodes := by rw [FlowNet.addEdge_numNodes, hnum1]
    have hsz2 : net2.edges.size = net1.edges.size + 2 := FlowNet.addEdge_edges_size ..
    let net3 := (net2.addEdge hNode 1 cnt 0 hnet2 (by omega) (by omega)).2
    have hnet3 : net3.Valid := FlowNet.addEdge_valid net2 hNode 1 cnt 0 hnet2 (by omega) (by omega)
    have hnum3 : net3.numNodes = net.numNodes := by rw [FlowNet.addEdge_numNodes, hnum2]
    have hsz3 : net3.edges.size = net2.edges.size + 2 := FlowNet.addEdge_edges_size ..
    have ih := buildHybridDemandEdges_props hybBase hybrids hhyb (j + 1) net3 hnet3
      (by omega) (by omega)
    dsimp only [net3, net2, net1, hNode, cnt, b, a, entry] at ih hnum3 hsz3 hsz2 hsz1 ⊢
    exact ⟨ih.1.trans hnum3, ih.2.1, Nat.le_trans (by omega) ih.2.2⟩
  · exact ⟨rfl, hnet, Nat.le_refl _⟩
termination_by hybrids.size - j

/-- Build Mana → Generic edges (`manaBase + t → genNode`). -/
def buildGenericManaEdges (genNode genericNeed t : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) (hgen : genNode < net.numNodes) :
    FlowNet :=
  if ht : t < 6 then
    let net' := (net.addEdge (2 + t) genNode genericNeed 0 hnet (by omega) hgen).2
    buildGenericManaEdges genNode genericNeed (t + 1) net'
      (FlowNet.addEdge_valid net (2 + t) genNode genericNeed 0 hnet (by omega) hgen)
      (by rw [FlowNet.addEdge_numNodes]; exact h8)
      (by rw [FlowNet.addEdge_numNodes]; exact hgen)
  else net
termination_by 6 - t

theorem buildGenericManaEdges_props (genNode genericNeed t : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) (hgen : genNode < net.numNodes) :
    let res := buildGenericManaEdges genNode genericNeed t net hnet h8 hgen
    res.numNodes = net.numNodes ∧ res.Valid ∧ net.edges.size ≤ res.edges.size := by
  unfold buildGenericManaEdges
  split
  · rename_i ht
    let net' := (net.addEdge (2 + t) genNode genericNeed 0 hnet (by omega) hgen).2
    have ih := buildGenericManaEdges_props genNode genericNeed (t + 1) net'
      (FlowNet.addEdge_valid net (2 + t) genNode genericNeed 0 hnet (by omega) hgen)
      (by rw [FlowNet.addEdge_numNodes]; exact h8)
      (by rw [FlowNet.addEdge_numNodes]; exact hgen)
    have hsz : net'.edges.size = net.edges.size + 2 := FlowNet.addEdge_edges_size ..
    have hnum : net'.numNodes = net.numNodes := FlowNet.addEdge_numNodes ..
    dsimp only [net'] at ih hsz hnum ⊢
    exact ⟨ih.1.trans hnum, ih.2.1, Nat.le_trans (by omega) ih.2.2⟩
  · exact ⟨rfl, hnet, Nat.le_refl _⟩
termination_by 6 - t

/-- Build Mana → Generic → Sink edges when `genericNeed > 0`. -/
def buildGenericDemandEdges (genNode genericNeed : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes)
    (hgen : genericNeed > 0 → genNode < net.numNodes) : FlowNet :=
  if hpos : genericNeed > 0 then
    let net1 := buildGenericManaEdges genNode genericNeed 0 net hnet h8 (hgen hpos)
    have hProps := buildGenericManaEdges_props genNode genericNeed 0 net hnet h8 (hgen hpos)
    (net1.addEdge genNode 1 genericNeed 0 hProps.2.1 (by rw [hProps.1]; exact hgen hpos)
      (by rw [hProps.1]; omega)).2
  else net

theorem buildGenericDemandEdges_props (genNode genericNeed : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes)
    (hgen : genericNeed > 0 → genNode < net.numNodes) :
    let res := buildGenericDemandEdges genNode genericNeed net hnet h8 hgen
    res.numNodes = net.numNodes ∧ res.Valid ∧ net.edges.size ≤ res.edges.size := by
  unfold buildGenericDemandEdges
  split
  · rename_i hpos
    have h1 := buildGenericManaEdges_props genNode genericNeed 0 net hnet h8 (hgen hpos)
    refine ⟨?_, FlowNet.addEdge_valid _ _ _ _ _ _ _ _, ?_⟩
    · rw [FlowNet.addEdge_numNodes]; exact h1.1
    · rw [FlowNet.addEdge_edges_size]; omega
  · exact ⟨rfl, hnet, Nat.le_refl _⟩

/-- Successive shortest augmenting path loop (`termination_by totalNeed - flow`). -/
def augmentFlowLoop (totalNeed flow : Nat) (totalCost : Int)
    (net : FlowNet) (hnet : net.Valid) (h2 : 2 ≤ net.numNodes) :
    Option (Int × FlowNet) :=
  if hrem : flow < totalNeed then
    let st0 := bfInit net (by omega)
    let st := bfLoop net hnet net.numNodes st0 (bfInit_valid net (by omega))
    have hst : st.Valid net := bfLoop_valid net hnet net.numNodes st0 (bfInit_valid net (by omega))
    have hsinkDist : 1 < st.dist.size := by rw [hst.1]; omega
    let sinkDist := st.dist[1]'hsinkDist
    if sinkDist >= flowInf then
      none
    else
      match traceAugmentPath net st hnet hst net.numNodes 1 (by omega)
          (Array.replicate net.numNodes false) (by simp) [] (totalNeed - flow) with
      | none => none
      | some (path, push) =>
        if hpush : push > 0 then
          let net' := applyAugmentPath net hnet push path
          have hnet' : net'.Valid := applyAugmentPath_valid net hnet push path
          have h2' : 2 ≤ net'.numNodes := by rw [applyAugmentPath_numNodes]; exact h2
          augmentFlowLoop totalNeed (flow + push) (totalCost + Int.ofNat push * sinkDist)
            net' hnet' h2'
        else none
  else
    some (totalCost, net)
termination_by totalNeed - flow

theorem augmentFlowLoop_edges_size (totalNeed flow : Nat) (totalCost : Int)
    (net : FlowNet) (hnet : net.Valid) (h2 : 2 ≤ net.numNodes)
    (cost : Int) (netOut : FlowNet)
    (h : augmentFlowLoop totalNeed flow totalCost net hnet h2 = some (cost, netOut)) :
    netOut.edges.size = net.edges.size := by
  unfold augmentFlowLoop at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · have ih := augmentFlowLoop_edges_size totalNeed _ _ _ _ _ cost netOut h
          rw [ih, applyAugmentPath_edges_size]
        · cases h
  · injection h with hpair
    cases hpair
    rfl
termination_by totalNeed - flow

def extractBucketRow (cap : Nat) (bteRow : Array (Option Nat)) (edges : Array FlowEdge)
    (hbteRow : bteRow.size = 6)
    (hidx : ∀ t (ht : t < bteRow.size), ∀ eIdx, bteRow[t]'ht = some eIdx → eIdx < edges.size)
    (t : Nat) (row : Array Nat) (hrow : row.size = 6) : Array Nat :=
  if ht : t < 6 then
    have htBte : t < bteRow.size := by rw [hbteRow]; exact ht
    match hopt : bteRow[t]'htBte with
    | none => extractBucketRow cap bteRow edges hbteRow hidx (t + 1) row hrow
    | some eIdx =>
      have he : eIdx < edges.size := hidx t htBte eIdx hopt
      let row' := row.set t (cap - (edges[eIdx]'he).cap) (by rw [hrow]; exact ht)
      extractBucketRow cap bteRow edges hbteRow hidx (t + 1) row' (by simp [row', hrow])
  else row
termination_by 6 - t

def extractBucketAssignsLoop (buckets : Array SingleBucket)
    (bte : Array (Array (Option Nat))) (edges : Array FlowEdge)
    (hbte : bte.size = buckets.size)
    (hbteRows : ∀ j (hj : j < bte.size),
      (bte[j]'hj).size = 6 ∧
      ∀ t (ht : t < (bte[j]'hj).size), ∀ eIdx, (bte[j]'hj)[t]'ht = some eIdx → eIdx < edges.size)
    (k : Nat) (assigns : Array (Array Nat)) : Array (Array Nat) :=
  if hk : k < buckets.size then
    have hkBte : k < bte.size := by rw [hbte]; exact hk
    let cap := (buckets[k]'hk).cap
    let bteRow := bte[k]'hkBte
    have hrowProps := hbteRows k hkBte
    let row := extractBucketRow cap bteRow edges hrowProps.1 hrowProps.2 0 (Array.replicate 6 0) (by simp)
    extractBucketAssignsLoop buckets bte edges hbte hbteRows (k + 1) (assigns.push row)
  else assigns
termination_by buckets.size - k

/-- Build the initial 6-mana-type min-cost max-flow network together with the
bucket→mana edge index table `bucketTypeEdges`. -/
def buildSingleUnitFlowNet (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (buckets : Array SingleBucket)
    (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid)
    (hybrids : Array (Nat × Nat × Nat)) (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    (genericNeed totalNeed : Nat)
    (anyColor : Bool := false) (wildMask : Nat := 0) :
    FlowNet × Array (Array (Option Nat)) :=
  let numBuckets := buckets.size
  let numHybs := hybrids.size
  let hybBase : Nat := 8 + numBuckets
  let genNode : Nat := hybBase + numHybs
  let numNodes : Nat := if genericNeed > 0 then genNode + 1 else genNode
  let net0 := FlowNet.empty numNodes
  let net1 := buildPoolEdges basePoolVec hpool 0 net0 (FlowNet.empty_valid numNodes)
    (by dsimp [net0, FlowNet.empty, numNodes, genNode, hybBase]; split <;> omega)
  have hnum1 : net1.numNodes = numNodes := buildPoolEdges_numNodes _ _ _ _ _ _
  have hnet1 : net1.Valid := buildPoolEdges_valid _ _ _ _ _ _
  let bte0 : Array (Array (Option Nat)) := Array.replicate numBuckets (Array.replicate 6 none)
  let res2 := buildBucketEdges numNodes buckets 0 net1 hnet1 hnum1
    (by dsimp [numNodes, genNode, hybBase, numBuckets]; split <;> omega) bte0 (by simp [bte0, numBuckets])
  let net2 := res2.1
  let bte := res2.2
  have hProps2 := buildBucketEdges_props numNodes buckets 0 net1 hnet1 hnum1
    (by dsimp [numNodes, genNode, hybBase, numBuckets]; split <;> omega) bte0 (by simp [bte0, numBuckets])
    (fun j hj => by
      have hrep : bte0[j]'hj = Array.replicate 6 none := Array.getElem_replicate hj
      rw [hrep]
      refine ⟨by simp, fun t ht _ heq => by
        have hnone : (Array.replicate 6 (none : Option Nat))[t]'ht = none := Array.getElem_replicate ht
        rw [hnone] at heq; cases heq⟩)
  let net3 := buildWildEdges totalNeed anyColor wildMask 0 net2 hProps2.2.1
    (by rw [hProps2.1]; dsimp [numNodes, genNode, hybBase]; split <;> omega)
  have hProps3 := buildWildEdges_props totalNeed anyColor wildMask 0 net2 hProps2.2.1
    (by rw [hProps2.1]; dsimp [numNodes, genNode, hybBase]; split <;> omega)
  let net4 := buildFixedDemandEdges fixedNeed hfixed 0 net3 hProps3.2.1
    (by rw [hProps3.1, hProps2.1]; dsimp [numNodes, genNode, hybBase]; split <;> omega)
  have hProps4 := buildFixedDemandEdges_props fixedNeed hfixed 0 net3 hProps3.2.1
    (by rw [hProps3.1, hProps2.1]; dsimp [numNodes, genNode, hybBase]; split <;> omega)
  let net5 := buildHybridDemandEdges hybBase hybrids hhyb 0 net4 hProps4.2.1
    (by rw [hProps4.1, hProps3.1, hProps2.1]; dsimp [numNodes, genNode, hybBase]; split <;> omega)
    (by rw [hProps4.1, hProps3.1, hProps2.1]; dsimp [numNodes, genNode, hybBase, numHybs]; split <;> omega)
  have hProps5 := buildHybridDemandEdges_props hybBase hybrids hhyb 0 net4 hProps4.2.1
    (by rw [hProps4.1, hProps3.1, hProps2.1]; dsimp [numNodes, genNode, hybBase]; split <;> omega)
    (by rw [hProps4.1, hProps3.1, hProps2.1]; dsimp [numNodes, genNode, hybBase, numHybs]; split <;> omega)
  let net6 := buildGenericDemandEdges genNode genericNeed net5 hProps5.2.1
    (by rw [hProps5.1, hProps4.1, hProps3.1, hProps2.1]; dsimp [numNodes, genNode, hybBase]; split <;> omega)
    (fun hpos => by
      rw [hProps5.1, hProps4.1, hProps3.1, hProps2.1]
      dsimp [numNodes]; simp [hpos])
  (net6, bte)

theorem buildSingleUnitFlowNet_props (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (buckets : Array SingleBucket)
    (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid)
    (hybrids : Array (Nat × Nat × Nat)) (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    (genericNeed totalNeed : Nat)
    (anyColor : Bool := false) (wildMask : Nat := 0) :
    let res := buildSingleUnitFlowNet basePoolVec hpool buckets fixedNeed hfixed hybrids hhyb
      genericNeed totalNeed anyColor wildMask
    let numNodes := if genericNeed > 0 then 8 + buckets.size + hybrids.size + 1
      else 8 + buckets.size + hybrids.size
    res.1.numNodes = numNodes ∧
    res.1.Valid ∧
    res.2.size = buckets.size ∧
    (∀ j (hj : j < res.2.size),
      (res.2[j]'hj).size = 6 ∧
      ∀ t (ht : t < (res.2[j]'hj).size), ∀ eIdx, (res.2[j]'hj)[t]'ht = some eIdx →
        eIdx < res.1.edges.size) := by
  unfold buildSingleUnitFlowNet
  dsimp only
  let numNodes : Nat := if genericNeed > 0 then 8 + buckets.size + hybrids.size + 1
    else 8 + buckets.size + hybrids.size
  let net1 := buildPoolEdges basePoolVec hpool 0 (FlowNet.empty numNodes) (FlowNet.empty_valid numNodes)
    (by dsimp [FlowNet.empty, numNodes]; split <;> omega)
  have hnum1 : net1.numNodes = numNodes := buildPoolEdges_numNodes _ _ _ _ _ _
  have hnet1 : net1.Valid := buildPoolEdges_valid _ _ _ _ _ _
  let bte0 : Array (Array (Option Nat)) := Array.replicate buckets.size (Array.replicate 6 none)
  let res2 := buildBucketEdges numNodes buckets 0 net1 hnet1 hnum1
    (by dsimp [numNodes]; split <;> omega) bte0 (by simp [bte0])
  have hProps2 := buildBucketEdges_props numNodes buckets 0 net1 hnet1 hnum1
    (by dsimp [numNodes]; split <;> omega) bte0 (by simp [bte0])
    (fun j hj => by
      have hrep : bte0[j]'hj = Array.replicate 6 none := Array.getElem_replicate hj
      rw [hrep]
      refine ⟨by simp, fun t ht _ heq => by
        have hnone : (Array.replicate 6 (none : Option Nat))[t]'ht = none := Array.getElem_replicate ht
        rw [hnone] at heq; cases heq⟩)
  let net3 := buildWildEdges totalNeed anyColor wildMask 0 res2.1 hProps2.2.1
    (by rw [hProps2.1]; dsimp [numNodes]; split <;> omega)
  have hProps3 := buildWildEdges_props totalNeed anyColor wildMask 0 res2.1 hProps2.2.1
    (by rw [hProps2.1]; dsimp [numNodes]; split <;> omega)
  let net4 := buildFixedDemandEdges fixedNeed hfixed 0 net3 hProps3.2.1
    (by rw [hProps3.1, hProps2.1]; dsimp [numNodes]; split <;> omega)
  have hProps4 := buildFixedDemandEdges_props fixedNeed hfixed 0 net3 hProps3.2.1
    (by rw [hProps3.1, hProps2.1]; dsimp [numNodes]; split <;> omega)
  let net5 := buildHybridDemandEdges (8 + buckets.size) hybrids hhyb 0 net4 hProps4.2.1
    (by rw [hProps4.1, hProps3.1, hProps2.1]; dsimp [numNodes]; split <;> omega)
    (by rw [hProps4.1, hProps3.1, hProps2.1]; dsimp [numNodes]; split <;> omega)
  have hProps5 := buildHybridDemandEdges_props (8 + buckets.size) hybrids hhyb 0 net4 hProps4.2.1
    (by rw [hProps4.1, hProps3.1, hProps2.1]; dsimp [numNodes]; split <;> omega)
    (by rw [hProps4.1, hProps3.1, hProps2.1]; dsimp [numNodes]; split <;> omega)
  have hProps6 := buildGenericDemandEdges_props (8 + buckets.size + hybrids.size) genericNeed net5 hProps5.2.1
    (by rw [hProps5.1, hProps4.1, hProps3.1, hProps2.1]; dsimp [numNodes]; split <;> omega)
    (fun hpos => by rw [hProps5.1, hProps4.1, hProps3.1, hProps2.1]; dsimp [numNodes]; simp [hpos])
  dsimp only at hProps2 hProps3 hProps4 hProps5 hProps6
  have hGrow : res2.1.edges.size ≤
      (buildGenericDemandEdges (8 + buckets.size + hybrids.size) genericNeed net5 hProps5.2.1
        (by rw [hProps5.1, hProps4.1, hProps3.1, hProps2.1]; dsimp [numNodes]; split <;> omega)
        (fun hpos => by rw [hProps5.1, hProps4.1, hProps3.1, hProps2.1]; dsimp [numNodes]; simp [hpos])).edges.size :=
    Nat.le_trans hProps3.2.2 (Nat.le_trans hProps4.2.2 (Nat.le_trans hProps5.2.2 hProps6.2.2))
  refine ⟨hProps6.1.trans (hProps5.1.trans (hProps4.1.trans (hProps3.1.trans hProps2.1))),
    hProps6.2.1, hProps2.2.2.2.1, fun j hj => ?_⟩
  refine ⟨(hProps2.2.2.2.2 j hj).1, fun t ht eIdx heq => ?_⟩
  exact Nat.lt_of_lt_of_le ((hProps2.2.2.2.2 j hj).2 t ht eIdx heq) hGrow

/-- Compact 6-mana-type min-cost max-flow solver for single-unit source buckets
plus an initial spendable mana vector, returning `(minCost, bucketTypeFlows)`
when the full demand is satisfiable. -/
def solveSingleUnitFlow (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (buckets : Array SingleBucket)
    (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid)
    (hybrids : Array (Nat × Nat × Nat)) (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    (genericNeed : Nat)
    (anyColor : Bool := false) (wildMask : Nat := 0) :
    Option (Int × Array (Array Nat)) :=
  let hybTotal := hybrids.foldl (fun acc (_, _, c) => acc + c) 0
  let totalNeed := manaVecTotal fixedNeed hfixed + hybTotal + genericNeed
  if totalNeed == 0 then
    some (0, Array.replicate buckets.size (Array.replicate 6 0))
  else
    let bucketSupply := buckets.foldl (fun acc b => acc + b.cap) 0
    if manaVecTotal basePoolVec hpool + bucketSupply < totalNeed then
      none
    else if hybrids.isEmpty && manaVecGe basePoolVec fixedNeed hpool hfixed &&
        manaVecTotal basePoolVec hpool ≥ totalNeed then
      some (0, Array.replicate buckets.size (Array.replicate 6 0))
    else
      let initRes :=
        buildSingleUnitFlowNet basePoolVec hpool buckets fixedNeed hfixed hybrids hhyb
          genericNeed totalNeed anyColor wildMask
      let netInit := initRes.1
      let bte := initRes.2
      have hInit :=
        buildSingleUnitFlowNet_props basePoolVec hpool buckets fixedNeed hfixed hybrids hhyb
          genericNeed totalNeed anyColor wildMask
      have h2 : 2 ≤ netInit.numNodes := by
        rw [hInit.1]; split <;> omega
      match hloop : augmentFlowLoop totalNeed 0 0 netInit hInit.2.1 h2 with
      | none => none
      | some (totalCost, netFinal) =>
        have hSzEq : netFinal.edges.size = netInit.edges.size :=
          augmentFlowLoop_edges_size totalNeed 0 0 netInit hInit.2.1 h2 totalCost netFinal hloop
        have hbteFinal : ∀ j (hj : j < bte.size),
            (bte[j]'hj).size = 6 ∧
            ∀ t (ht : t < (bte[j]'hj).size), ∀ eIdx, (bte[j]'hj)[t]'ht = some eIdx →
              eIdx < netFinal.edges.size := by
          intro j hj
          refine ⟨(hInit.2.2.2 j hj).1, fun t ht eIdx heq => ?_⟩
          rw [hSzEq]
          exact (hInit.2.2.2 j hj).2 t ht eIdx heq
        let assigns := extractBucketAssignsLoop buckets bte netFinal.edges hInit.2.2.1 hbteFinal 0 #[]
        some (totalCost, assigns)

/-! ### Twobrid Branching, Multiset Enumeration & Prepared Feasibility -/

private def foldNatRange {α : Type} (n : Nat) (init : α) (stop : α → Bool)
    (f : Nat → α → α) : α :=
  let rec loop (i : Nat) (acc : α) : α :=
    if stop acc then acc
    else if h : i < n then loop (i + 1) (f i acc)
    else acc
  termination_by n - i
  loop 0 init

/-- Solve `ParsedManaCost` (including any `{2/c}` twobrid choices) over
`basePoolVec` and `buckets`. When `findMinCost = false`, returns immediately on
the first feasible twobrid split. -/
def solveFlowForParsedCost (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (buckets : Array SingleBucket) (pc : ParsedManaCost) (hpc : pc.Valid)
    (findMinCost : Bool := false) : Option (Int × Array (Array Nat)) :=
  if pc.twobrids.isEmpty then
    solveSingleUnitFlow basePoolVec hpool buckets pc.fixedNeed hpc.1 pc.hybrids hpc.2.1
      pc.genericNeed (anyColor := pc.anyColor) (wildMask := pc.wildMask)
  else
    let maxSupply := manaVecTotal basePoolVec hpool + buckets.foldl (fun acc b => acc + b.cap) 0
    let hybTotal := pc.hybrids.foldl (fun acc (_, _, c) => acc + c) 0
    let rec go (idx : Nat) (curFixed : ManaVec) (hfixed : curFixed.Valid) (curGen : Nat)
        (best? : Option (Int × Array (Array Nat))) :
        Option (Int × Array (Array Nat)) :=
      if !findMinCost && best?.isSome then best?
      else if hidx : idx < pc.twobrids.size then
        let tb := pc.twobrids[idx]'hidx
        let cIdx := tb.1
        let cnt := tb.2
        have hcIdx : cIdx < 6 := hpc.2.2 tb (Array.getElem_mem hidx)
        let remMinTb :=
          (pc.twobrids.extract (idx + 1) pc.twobrids.size).foldl (fun acc (_, m) => acc + m) 0
        foldNatRange (cnt + 1) best? (fun acc => !findMinCost && acc.isSome) fun offset acc =>
          let paidColored := cnt - offset
          let paidGeneric := offset * 2
          let nextFixed := manaVecAddAt curFixed hfixed cIdx hcIdx paidColored
          have hnextFixed := manaVecAddAt_valid curFixed hfixed cIdx hcIdx paidColored
          let nextGen := curGen + paidGeneric
          if manaVecTotal nextFixed hnextFixed + hybTotal + nextGen + remMinTb ≤ maxSupply then
            go (idx + 1) nextFixed hnextFixed nextGen acc
          else acc
      else
        match solveSingleUnitFlow basePoolVec hpool buckets curFixed hfixed pc.hybrids hpc.2.1
            curGen (anyColor := pc.anyColor) (wildMask := pc.wildMask) with
        | none => best?
        | some sol@(c, _) =>
          match best? with
          | none => some sol
          | some (bc, _) => if c < bc then some sol else best?
    termination_by pc.twobrids.size - idx
    go 0 pc.fixedNeed hpc.1 pc.genericNeed none

/-- Enumerate multiset distributions of `total` identical branching multi-unit
sources across `vecs` (`0 < vecs.size`, every `v ∈ vecs` valid), invoking
`onLeaf addVec haddValid counts hcountsSize acc` until `isDone acc` holds. -/
def foldMultisetVecs {α : Type} (vecs : Array ManaVec)
    (hvecs : 0 < vecs.size) (hvalid : ∀ v ∈ vecs, v.Valid) (total : Nat)
    (init : α) (isDone : α → Bool)
    (onLeaf : (v : ManaVec) → v.Valid → (counts : Array Nat) → counts.size = vecs.size → α → α) :
    α :=
  let rec go (vIdx : Nat) (hvIdx : vIdx < vecs.size) (rem : Nat)
      (curVec : ManaVec) (hcur : curVec.Valid)
      (counts : Array Nat) (hcnt : counts.size = vIdx) (acc : α) : α :=
    if isDone acc then acc
    else
      let v := vecs[vIdx]'hvIdx
      have hv : v.Valid := hvalid v (Array.getElem_mem hvIdx)
      if hnext : vIdx + 1 < vecs.size then
        foldNatRange (rem + 1) acc isDone fun take a =>
          let nextVec := manaVecAddScaled curVec v hcur hv take
          go (vIdx + 1) hnext (rem - take) nextVec
            (manaVecAddScaled_valid curVec v hcur hv take)
            (counts.push take) (by simp [hcnt]) a
      else
        let finalVec := manaVecAddScaled curVec v hcur hv rem
        onLeaf finalVec (manaVecAddScaled_valid curVec v hcur hv rem)
          (counts.push rem) (by simp [hcnt]; omega) acc
  termination_by vecs.size - vIdx
  go 0 hvecs total manaVecZero manaVecZero_valid #[] rfl init

/-- Build suffix sums `out[i] = ∑_{j=i}^{n-1} f j` of size `n + 1`. -/
def buildSuffixSums (n : Nat) (f : (i : Nat) → i < n → Nat) : Array Nat :=
  let rec go (i : Nat) (hi : i ≤ n) (out : Array Nat) (hout : out.size = n + 1) : Array Nat :=
    match i, hi with
    | 0, _ => out
    | k + 1, hk =>
      have hkLt : k < n := by omega
      have hkOut : k < out.size := by omega
      have hk1Out : k + 1 < out.size := by omega
      let out' := out.set k (f k hkLt + out[k + 1]'hk1Out) hkOut
      go k (by omega) out' (by simp [out', hout])
  go n (Nat.le_refl n) (Array.replicate (n + 1) 0) (by simp)

theorem buildSuffixSums_size (n : Nat) (f : (i : Nat) → i < n → Nat) :
    (buildSuffixSums n f).size = n + 1 := by
  unfold buildSuffixSums
  suffices ∀ (i : Nat) (hi : i ≤ n) (out : Array Nat) (hout : out.size = n + 1),
      (buildSuffixSums.go n f i hi out hout).size = n + 1 from
    this n (Nat.le_refl n) (Array.replicate (n + 1) 0) (by simp)
  intro i
  induction i with
  | zero => intro hi out hout; exact hout
  | succ k ih =>
    intro hk out hout
    exact ih (by omega) _ (by simp [hout])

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

/-- Whether some assignment of tap choices (including mixed-color
`ManaOutput.combination` tuples) from `sources` pays `cost`. -/
def canPayFromSources (g : Game) (pool : ManaPool) (cost : ManaCost)
    (sources : List (GameObject × Array ManaType))
    (spend : ManaSpend := {}) (prop? : Option ProposedSpell := none) : Bool :=
  if pool.canPay cost spend then true
  else
    let pc := parseManaCost cost spend
    let poolVec := pool.spendableVec spend
    let prepared := prepareSourcesValid g sources.toArray cost spend prop? false
    canPayPrepared poolVec (pool.spendableVec_valid spend)
      prepared (prepareSourcesValid_valid g sources.toArray cost spend prop? false)
      pc (parseManaCost_valid cost spend)

/-- Whether `p` can pay `cost` for spell `spellObj` from their current mana pool
plus plain tap mana sources (including multi-color `ManaOutput.combination`
choices), excluding `excludeIds` (CR 106.1,6 / 601.2g). -/
def canPaySpellCostFromSources (g : Game) (p : PlayerId) (spellObj : GameObject)
    (cost : ManaCost) (fromHand : Bool := spellObj.zone == .hand p)
    (excludeIds : Array ObjectId := #[])
    (prop? : Option ProposedSpell := none)
    (castFromZone : Option ZoneKind := none) : Bool :=
  let originZone : ZoneKind :=
    castFromZone.getD (match prop? with | some pr => pr.original.zone.kind | none => spellObj.zone.kind)
  let spend : ManaSpend :=
    g.withSpendAsAnyColor p
      { spell := true, fromHand := fromHand
        castFromZone := some originZone
        supertypes := g.supertypes spellObj
        types := g.types spellObj
        subtypes := g.subtypes spellObj
        isCommander := spellObj.isCommander } none
  let sources :=
    ((g.manaSources p).filter (fun (src, _) => !excludeIds.contains src.id)).toList
  g.canPayFromSources (g.player p).manaPool cost sources spend (prop? := prop?)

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
        (fromHand := fromHand) (excludeIds := excludeIds) (castFromZone := castFromZone))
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
      (if isTurnFaceUp then {}
       else ManaSpend.forAbility (g.types o) (g.supertypes o) (g.subtypes o) (equip := ab.isEquip) (powerUp := ab.isPowerUp))
      (forSource? := if isTurnFaceUp then none else some o.id)
  let sources :=
    ((g.manaSources p).filter (fun (src, _) => !excludeIds.contains src.id)).toList
  g.canPayFromSources (g.player p).manaPool cost sources spend (prop? := prop?)

/-- Shared Morph face-down cast legality check (CR 702.37a,c / 708.2) parameterized
by the caller's cost-affordability predicate `canPay morphObj perm?`. -/
def canCastMorphFaceDownWith (g : Game) (p : PlayerId) (o : GameObject)
    (canPay : GameObject → Option PlayPermission → Bool) : Bool :=
  let bc := g.baseCard o
  let preparedBlocksMorph :=
    o.zone == .exile &&
      ((g.playPermissionFor? p o (face? := some bc)).bind (·.prepareSource)).isSome &&
      g.canCastFrontFace p o
  !preparedBlocksMorph && g.canCastMorphFaceDown p o &&
    let morphObj :=
      { o with
        id := noSourceSentinelId
        controller := some p
        printed := morphSpellFace
        adventurerCard := none
        status := { o.status with faceDown := true } }
    if o.zone == .exile then
      let perms := g.playPermissionsFor p o
      let cleanPerms :=
        perms.filter fun pm =>
          pm.isCleanAlt &&
            (pm.ignoreTiming || g.timingAllowsCast p morphSpellFace (card? := some o))
      let nullPerm : Option PlayPermission :=
        if g.mayCastExiledBySource p o then some { player := p, anyMana := true } else none
      cleanPerms.any (fun pm => canPay morphObj (some pm)) ||
        ((perms.isEmpty || g.mayCastExiledBySource p o) &&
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

/-- Shared Impending alternative-cost cast legality check (CR 118.9a / 601.1a /
702.176a) parameterized by the caller's cost-affordability predicate
`canPay casterObj impFace perm?`. -/
def canCastImpendingWith (g : Game) (p : PlayerId) (o : GameObject)
    (canPay : GameObject → CardDef → Option PlayPermission → Bool) : Bool :=
  let bc := g.baseCard o
  let kwFace := { bc with keywords := g.currentKeywords o }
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

/-- Exponentially bracket an unpayable upper bound `hi ≤ probeCap` starting from `lo < hi`. -/
def bracketMaxTrue (canPayAt : Nat → Bool) (probeCap lo hi : Nat) (hhiPos : 0 < hi) : Nat × Nat :=
  if h : hi < probeCap ∧ canPayAt hi = true then
    let nextHi := min probeCap (hi * 2)
    have hlt : hi < nextHi := by omega
    bracketMaxTrue canPayAt probeCap hi nextHi (by omega)
  else
    (lo, hi)
termination_by probeCap - hi

/-- Binary search the largest `x ∈ [lo, hi)` satisfying `canPayAt x = true`. -/
def bsearchMaxTrue (canPayAt : Nat → Bool) (lo hi : Nat) : Nat :=
  if h : lo + 1 < hi then
    let mid := lo + (hi - lo) / 2
    if canPayAt mid then
      bsearchMaxTrue canPayAt mid hi
    else
      bsearchMaxTrue canPayAt lo mid
  else
    lo
termination_by hi - lo

/-- Total exponential-bracketing + binary-search driver for `maxAffordableX`. -/
def maxAffordableXSearch (canPayAt : Nat → Bool) (probeCap : Nat) : Nat :=
  if !canPayAt 0 then
    0
  else
    let (lo, hi) := bracketMaxTrue canPayAt probeCap 0 1 (by omega)
    if hi == probeCap && canPayAt probeCap then
      probeCap
    else
      bsearchMaxTrue canPayAt lo hi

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
      (pool.canPay cx effSpend || canPayPrepared poolVec hpoolVec prepared hprepared pc
        (parseManaCost_valid cx effSpend))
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
  let pool := (g.player p).manaPool
  maxAffordableXFrom g pool rawSources cost effSpend costForX? prop?

end Game
end Mtg.Engine
