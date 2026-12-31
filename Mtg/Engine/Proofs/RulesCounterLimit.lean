import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.StateBasedActions
import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Proofs.CardAstExprFold
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.RulesCoreBase

/-!
# CR 122.4 & CR 704.5r Counter-Limit Rules & SBA Proofs (`Mtg.Engine.Proofs.RulesCounterLimit`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 122.4** and
**CR 704.5r** (*"If a permanent with an ability that says it can't have more than
N counters of a certain kind on it has more than N counters of that kind on it,
all but N of those counters are removed from it [as a state-based action]."*),
together with their interactions with **CR 101.2** ("can't" beats "can" for
counter placement, counter-limit stacking via `min`, and counter-removal locks),
**CR 114.4** (command-zone emblems), **CR 118.3 / 606.4** (counter-putting costs
including planeswalker `+N` loyalty costs), **CR 122.5** (moving counters),
**CR 612.2 / 613.1c** (Layer-3 text-change functoriality), **CR 613.1f / 708.2a**
(Layer-6 ability loss and face-down masking), **CR 614.12 / 616.1** (entering
permanent lookahead and replacement-effect capping), **CR 701.56a** (time travel
counter-addition guard), **CR 702.26b** (phased-out permanent exclusion), and
**CR 704.3 / 704.5q** (simultaneous SBA pass and `+1/+1` / `-1 / -1` pair
annihilation ordering):

1. **Card AST, `AstFold`, `AstTransform`, `foldRulesWithScope`, & Layer-3 `HasTextChange`**:
   - `AstFold.foldStaticGameRule_maxCounters`, `AstTransform.mapStaticGameRule_maxCounters`
   - `TextChange.applyStaticGameRule_maxCounters_self`,
     `TextChange.applyStaticGameRule_maxCounters_matching`
   - `StaticAbility.foldRulesWithScope_ruleModifying_maxCounters`,
     `StaticAbility.foldRulesWithScope_continuous_applyRule_maxCounters`,
     `StaticAbility.foldRulesWithScope_replacement`
2. **`mergeCounterLimit` Algebraic Uniqueness & `min` Semantics (CR 101.2)**:
   - `mergeCounterLimit_empty`, `mergeCounterLimit_nodup`,
     `mergeCounterLimit_lookup_same`, `mergeCounterLimit_lookup_other`
3. **`maxCountersLimit` & `maxCountersLimitsOf` Exact Equivalence & Layer/Zone Scoping**:
   - `maxCountersLimit_of_not_onBattlefield`, `maxCountersLimitsOf_of_not_onBattlefield`
   - `maxCountersLimitFromSource_empty_statics`, `maxCountersLimitsFromSource_empty_statics`
   - `maxCountersLimitFromSource_le`, `maxCountersLimitsFromSource_equiv`
   - `maxCountersLimitsOf_nodup`, `maxCountersLimitsOf_lookup_eq`
   - `maxCountersLimit_clean`, `maxCountersLimitFromSource_self_static`,
     `maxCountersLimit_self_of_static`, `maxCountersLimit_entering_self`
4. **Counter-Putting Capping, Costs, & CR 122.5 Counter Moving**:
   - `maxCountersHeadroom_eq_none`, `maxCountersHeadroom_eq_some`, `maxCountersHeadroom_zero_iff`
   - `cantPutCountersOn_iff`, `cantPutCountersOn_zero`,
     `cantPutCountersOn_of_cantHave`, `cantPutCountersOn_of_exceeds_limit`,
     `cantPutCountersOn_false_of_within_limit`
   - `canTimeTravelAdd_false_of_at_limit`
   - `replaceCountersPutChoice_at_or_above_limit`, `replaceCountersPutChoice_caps_to_limit`,
     `recordPutCounters_at_or_above_limit_noop`
   - `movableCounterBag_mem_sound`, `movableCounterBag_not_mem_of_at_limit`
5. **CR 122.4 / CR 704.5r Counter-Limit SBA Specification, Reducers, & CR 704.5q Interaction**:
   - `counterLimitRemovalsOf_not_onBattlefield`, `counterLimitRemovalsOf_no_counters`,
     `status_counterCount_zero_of_hasCounters_false`,
     `counterLimitRemovalsOf_mem_iff`, `counterLimitRemovalsOf_empty_of_within_limits`,
     `counterLimitRemovalsOf_cantRemove_blocked`
   - `status_counterLimit_704_5r`, `status_counterAnnihilation_then_counterLimit_704_5qr`
   - `applyPermanentCounterEvent_counterLimit_704_5r`,
     `eventCause_counterLimit_ne_counterAnnihilation`,
     `finishSbaSweep_counterLimit_empty`
-/

namespace Mtg.Engine

private def counterKindOfIdxCL : Nat → CounterKind
  | 0 => .plusOnePlusOne | 1 => .minusOneMinusOne | 2 => .loyalty | 3 => .hope
  | 4 => .charge | 5 => .stun | 6 => .shield | 7 => .finality
  | 8 => .plan | 9 => .burden | 10 => .quest | 11 => .invasion
  | 12 => .influence | 13 => .trample | 14 => .indestructible | 15 => .lifelink
  | 16 => .hone | 17 => .shadow | 18 => .lore | 19 => .story
  | 20 => .time | 21 => .haste | 22 => .vigilance | 23 => .flying
  | 24 => .menace | 25 => .reach | 26 => .deathtouch | 27 => .firstStrike
  | 28 => .doubleStrike | 29 => .decayed | 30 => .exalted | 31 => .hexproof
  | 32 => .poison | 33 => .peace | 34 => .promotion | 35 => .vow
  | 36 => .contract | 37 => .odor | 38 => .tide | 39 => .acorn | 40 => .tower
  | 41 => .page | 42 => .saurian | 43 => .void | 44 => .incarnation
  | 45 => .growth | 46 => .study | 47 => .pressure | 48 => .defense | 49 => .dream
  | 50 => .hoofprint | 51 => .fire | 52 => .conqueror | 53 => .experience
  | 54 => .ice | 55 => .age | 56 => .film | 57 => .ingenuity | 58 => .fuse | 59 => .fade
  | 60 => .hatchling | 61 => .luck | 62 => .blight | 63 => .soul | 64 => .cell
  | 65 => .point | 66 => .minusZeroMinusOne | 67 => .rally | 68 => .gold
  | 69 => .energy | 70 => .corpse | 71 => .hour | 72 => .omen | 73 => .invitation
  | 74 => .feeding | 75 => .bait | 76 => .divinity | 77 => .fellowship
  | 78 => .incubation | 79 => .revival | 80 => .stash | 81 => .wish
  | 82 => .minusTwoMinusOne | 83 => .level | 84 => .soot | 85 => .primeval
  | 86 => .basePowerFour | 87 => .baseToughnessFour | 88 => .milk | 89 => .release
  | 90 => .possession | 91 => .rev | 92 => .nest | 93 => .slumber
  | 94 => .coin | 95 => .flood | 96 => .supply | 97 => .ingredient | 98 => .memory
  | 99 => .bounty | 100 => .fate | 101 => .everything | 102 => .oil | 103 => .collection
  | 104 => .loot | 105 => .hit | 106 => .rad | 107 => .brain | 108 => .muster
  | 109 => .impostor | 110 => .bloodstain | 111 => .unlock | 112 => .duty
  | 113 => .net | 114 => .bore | 115 => .dread | 116 => .chorus | 117 => .landmark | 118 => .verse | 119 => .unity | 120 => .ribbon | 121 => .exposure | 122 => .eruption | 123 => .takeover | 124 => .skewer | 125 => .blessing | 126 => .storage | 127 => .suspect | 128 => .rejection | 129 => .night | 130 => .slime | 131 => .mining | 132 => .javelin | 133 => .petal | 134 => .brick | 135 => .reprieve | _ => .intel

private theorem counterKindOfIdxCL_ctorIdx (k : CounterKind) :
    counterKindOfIdxCL k.ctorIdx = k := by
  cases k <;> rfl

private local instance instLawfulBEqCounterKindCL : LawfulBEq CounterKind where
  eq_of_beq {a b} h := by
    change (a.ctorIdx == b.ctorIdx) = true at h
    have heq : a.ctorIdx = b.ctorIdx := eq_of_beq h
    rw [← counterKindOfIdxCL_ctorIdx a, ← counterKindOfIdxCL_ctorIdx b, heq]
  rfl {a} := by
    change (a.ctorIdx == a.ctorIdx) = true
    exact beq_self_eq_true _

private local instance instLawfulBEqObjectIdCL : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a with | mk n => cases b with | mk m =>
      exact congrArg ObjectId.mk (Nat.eq_of_beq_eq_true h)
  rfl {a} := by
    cases a with | mk n => exact Nat.beq_refl n

/-! ### 1. Card AST, `AstFold`, `AstTransform`, `foldRulesWithScope`, & Layer-3 `HasTextChange` -/

/-- CR 122.4 / 704.5r: `AstFold.foldStaticGameRule` delegates `.maxCounters` to its `StaticSubject`. -/
theorem AstFold.foldStaticGameRule_maxCounters {α : Type} (f : AstFold α) (acc : α)
    (s : StaticSubject) (k : CounterKind) (lim : Nat) :
    f.foldStaticGameRule acc (.maxCounters s k lim) = f.foldStaticSubject acc s := rfl

/-- CR 122.4 / 704.5r: `AstTransform.mapStaticGameRule` maps the subject while leaving counter
kind `k` and numeric limit `lim` invariant. -/
theorem AstTransform.mapStaticGameRule_maxCounters (tr : AstTransform)
    (s : StaticSubject) (k : CounterKind) (lim : Nat) :
    tr.mapStaticGameRule (.maxCounters s k lim) = .maxCounters (tr.mapStaticSubject s) k lim := rfl

/-- CR 612.2 / 613.1c / 122.4: Layer-3 text changes leave a self-scoped counter limit
(`.maxCounters .self k lim`) identically unchanged (counter kinds and numbers are immune). -/
theorem TextChange.applyStaticGameRule_maxCounters_self (tcs : Array TextChange)
    (k : CounterKind) (lim : Nat) :
    HasTextChange.applyTextChanges tcs (StaticGameRule.maxCounters .self k lim) =
      StaticGameRule.maxCounters .self k lim := by
  change (if tcs.isEmpty then StaticGameRule.maxCounters .self k lim
    else StaticGameRule.maxCounters (HasTextChange.applyTextChanges tcs StaticSubject.self) k lim) = _
  split
  · rfl
  · change StaticGameRule.maxCounters (if tcs.isEmpty then .self else .self) k lim = _
    split <;> rfl

/-- CR 612.2 / 613.1c / 122.4: Layer-3 text changes transform a `.matching` scope functorially
while leaving counter kind `k` and numeric limit `lim` invariant. -/
theorem TextChange.applyStaticGameRule_maxCounters_matching (tcs : Array TextChange)
    (sc : ObjectFilter) (k : CounterKind) (lim : Nat) :
    HasTextChange.applyTextChanges tcs (StaticGameRule.maxCounters (.matching sc) k lim) =
      StaticGameRule.maxCounters (.matching (HasTextChange.applyTextChanges tcs sc)) k lim := by
  change (if tcs.isEmpty then StaticGameRule.maxCounters (.matching sc) k lim
    else StaticGameRule.maxCounters (HasTextChange.applyTextChanges tcs (.matching sc)) k lim) = _
  by_cases hempty : tcs.isEmpty
  · simp only [hempty, ↓reduceIte]
    have htcs : tcs = #[] := Array.isEmpty_iff.mp hempty
    subst htcs
    rfl
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    change StaticGameRule.maxCounters (if tcs.isEmpty then .matching sc
      else .matching (HasTextChange.applyTextChanges tcs sc)) k lim = _
    simp [hempty]

/-- `StaticAbility.foldRulesWithScope` on a direct `.ruleModifying cond? (.game (.maxCounters ..))`
invokes `f` once with `outerScope? = none`. -/
theorem StaticAbility.foldRulesWithScope_ruleModifying_maxCounters {α : Type} (init : α)
    (cond? : Option Condition) (rs : StaticSubject) (k : CounterKind) (lim : Nat)
    (f : α → Option Condition → Option ObjectFilter → RuleModification → α) :
    (StaticAbility.ruleModifying cond? (.game (.maxCounters rs k lim))).foldRulesWithScope init f =
      f init cond? none (.game (.maxCounters rs k lim)) := by
  simp [StaticAbility.foldRulesWithScope, RuleModification.flatten]

/-- `StaticAbility.foldRulesWithScope` on `.continuous cond? sc (.applyRule (.game (.maxCounters ..)))`
invokes `f` once with `outerScope? = some sc`. -/
theorem StaticAbility.foldRulesWithScope_continuous_applyRule_maxCounters {α : Type} (init : α)
    (cond? : Option Condition) (sc : ObjectFilter) (rs : StaticSubject) (k : CounterKind) (lim : Nat)
    (f : α → Option Condition → Option ObjectFilter → RuleModification → α) :
    (StaticAbility.continuous cond? sc (.applyRule (.game (.maxCounters rs k lim)))).foldRulesWithScope init f =
      f init cond? (some sc) (.game (.maxCounters rs k lim)) := by
  simp [StaticAbility.foldRulesWithScope, ContinuousModification.flatten, RuleModification.flatten]

/-- Non-rule static abilities (`enchantRestriction`, `replacement`, etc.) leave `foldRulesWithScope`
unchanged. -/
theorem StaticAbility.foldRulesWithScope_replacement {α : Type} (init : α)
    (cond? : Option Condition) (spec : StaticReplacementSpec)
    (f : α → Option Condition → Option ObjectFilter → RuleModification → α) :
    (StaticAbility.replacement cond? spec).foldRulesWithScope init f = init := rfl

namespace Game

/-! ### 2. `mergeCounterLimit` Algebraic Uniqueness & `min` Semantics (CR 101.2 / 122.4 / 704.5r) -/

/-- Lookup helper for `(CounterKind × Nat)` limit arrays used in exact equivalence proofs. -/
def lookupCounterLimit (arr : Array (CounterKind × Nat)) (k : CounterKind) : Option Nat :=
  (arr.find? (·.1 == k)).map Prod.snd

/-- Key-uniqueness invariant for `(CounterKind × Nat)` limit arrays. -/
def CounterLimitKeysUnique (arr : Array (CounterKind × Nat)) : Prop :=
  ∀ (i j : Nat) (hi : i < arr.size) (hj : j < arr.size),
    (arr[i]'hi).1 = (arr[j]'hj).1 → i = j

private theorem counterLimitKeysUnique_empty : CounterLimitKeysUnique #[] := by
  intro i _ hi
  exact absurd hi (Nat.not_lt_zero i)

private theorem find?_eq_some_of_unique {arr : Array (CounterKind × Nat)}
    (huniq : CounterLimitKeysUnique arr) (i : Nat) (hi : i < arr.size) (k : CounterKind)
    (hk : (arr[i]'hi).1 = k) :
    arr.find? (·.1 == k) = some (arr[i]'hi) := by
  rw [Array.find?_eq_some_iff_getElem]
  refine ⟨by simp [hk], i, hi, rfl, ?_⟩
  intro j hj
  by_cases hmatch : ((arr[j]'(Nat.lt_trans hj hi)).1 == k) = true
  · have hjk : (arr[j]'(Nat.lt_trans hj hi)).1 = k := eq_of_beq hmatch
    have heq := huniq j i (Nat.lt_trans hj hi) hi (hjk.trans hk.symm)
    omega
  · simp [Bool.eq_false_iff.mpr hmatch]

private theorem find?_eq_none_of_findIdx?_none {arr : Array (CounterKind × Nat)} (k : CounterKind)
    (hnone : arr.findIdx? (·.1 == k) = none) :
    arr.find? (·.1 == k) = none := by
  rw [Array.find?_eq_none]
  rw [Array.findIdx?_eq_none_iff] at hnone
  intro x hx
  have hx' := hnone x hx
  simpa using hx'

/-- Merging `(k, lim)` into an empty limit array produces `#[(k, lim)]`. -/
theorem mergeCounterLimit_empty (k : CounterKind) (lim : Nat) :
    mergeCounterLimit #[] k lim = #[(k, lim)] := by
  unfold mergeCounterLimit
  split
  next i h =>
    have hi : i < (#[] : Array (CounterKind × Nat)).size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
    simp at hi
  next => rfl

/-- `mergeCounterLimit` preserves `CounterLimitKeysUnique`. -/
theorem mergeCounterLimit_nodup {arr : Array (CounterKind × Nat)}
    (huniq : CounterLimitKeysUnique arr) (k : CounterKind) (lim : Nat) :
    CounterLimitKeysUnique (mergeCounterLimit arr k lim) := by
  unfold mergeCounterLimit
  split
  next i h =>
    have hi : i < arr.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
    have hki : (arr[i]'hi).1 = k := by
      simpa using (Array.findIdx?_eq_some_iff_getElem.mp h).2.1
    intro a b ha hb heq
    have ha' : a < arr.size := by simpa using ha
    have hb' : b < arr.size := by simpa using hb
    have hkey : ∀ (x : Nat) (hx : x < (arr.set i (k, min (arr[i]'hi).2 lim) hi).size)
        (hx' : x < arr.size),
        ((arr.set i (k, min (arr[i]'hi).2 lim) hi)[x]'hx).1 = (arr[x]'hx').1 := by
      intro x hx hx'
      by_cases hxi : x = i
      · subst hxi
        simp [hki]
      · rw [Array.getElem_set_ne hi hx' (Ne.symm hxi)]
    rw [hkey a ha ha', hkey b hb hb'] at heq
    exact huniq a b ha' hb' heq
  next h =>
    rw [Array.findIdx?_eq_none_iff] at h
    intro a b ha hb heq
    simp only [Array.size_push] at ha hb
    by_cases ha_last : a = arr.size <;> by_cases hb_last : b = arr.size
    · omega
    · have hb' : b < arr.size := by omega
      subst ha_last
      rw [Array.getElem_push_eq, Array.getElem_push_lt hb'] at heq
      have hbad := h (arr[b]'hb') (Array.getElem_mem hb')
      simp [heq.symm] at hbad
    · have ha' : a < arr.size := by omega
      subst hb_last
      rw [Array.getElem_push_lt ha', Array.getElem_push_eq] at heq
      have hbad := h (arr[a]'ha') (Array.getElem_mem ha')
      simp [heq] at hbad
    · have ha' : a < arr.size := by omega
      have hb' : b < arr.size := by omega
      rw [Array.getElem_push_lt ha', Array.getElem_push_lt hb'] at heq
      exact huniq a b ha' hb' heq

/-- CR 101.2 / 122.4 / 704.5r: Looking up `k` after `mergeCounterLimit arr k lim` yields
`some lim` if absent or `some (min prev lim)` if `prev` was already present. -/
theorem mergeCounterLimit_lookup_same {arr : Array (CounterKind × Nat)}
    (huniq : CounterLimitKeysUnique arr) (k : CounterKind) (lim : Nat) :
    lookupCounterLimit (mergeCounterLimit arr k lim) k =
      some (match lookupCounterLimit arr k with
        | none => lim
        | some prev => min prev lim) := by
  have huniq' := mergeCounterLimit_nodup huniq k lim
  cases h : arr.findIdx? (·.1 == k) with
  | some i =>
    have hi : i < arr.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
    have hki : (arr[i]'hi).1 = k := by
      simpa using (Array.findIdx?_eq_some_iff_getElem.mp h).2.1
    have hmergeEq : mergeCounterLimit arr k lim = arr.set i (k, min (arr[i]'hi).2 lim) hi := by
      unfold mergeCounterLimit
      split
      next i' h' =>
        have heq : i' = i := Option.some.inj (h'.symm.trans h)
        subst i'
        rfl
      next h' => exact absurd (h'.symm.trans h) (by simp)
    rw [hmergeEq] at huniq' ⊢
    have hfindOld : arr.find? (·.1 == k) = some (arr[i]'hi) :=
      find?_eq_some_of_unique huniq i hi k hki
    have hi' : i < (arr.set i (k, min (arr[i]'hi).2 lim) hi).size := by simpa using hi
    have hki' : ((arr.set i (k, min (arr[i]'hi).2 lim) hi)[i]'hi').1 = k := by simp
    have hfindNew : (arr.set i (k, min (arr[i]'hi).2 lim) hi).find? (·.1 == k) =
        some (k, min (arr[i]'hi).2 lim) := by
      have hf := find?_eq_some_of_unique huniq' i hi' k hki'
      simpa using hf
    simp [lookupCounterLimit, hfindOld, hfindNew]
  | none =>
    have hmergeEq : mergeCounterLimit arr k lim = arr.push (k, lim) := by
      unfold mergeCounterLimit
      split
      next _ h' => exact absurd (h'.symm.trans h) (by simp)
      next => rfl
    rw [hmergeEq] at huniq' ⊢
    have hfindOld : arr.find? (·.1 == k) = none := find?_eq_none_of_findIdx?_none k h
    have hi' : arr.size < (arr.push (k, lim)).size := by simp
    have hki' : ((arr.push (k, lim))[arr.size]'hi').1 = k := by simp
    have hfindNew : (arr.push (k, lim)).find? (·.1 == k) = some (k, lim) := by
      have hf := find?_eq_some_of_unique huniq' arr.size hi' k hki'
      simpa using hf
    simp [lookupCounterLimit, hfindOld, hfindNew]

/-- CR 122.4 / 704.5r: Merging a limit for counter kind `k` leaves lookup for every distinct
counter kind `k' ≠ k` completely unchanged. -/
theorem mergeCounterLimit_lookup_other {arr : Array (CounterKind × Nat)}
    (huniq : CounterLimitKeysUnique arr) (k k' : CounterKind) (lim : Nat) (hne : k' ≠ k) :
    lookupCounterLimit (mergeCounterLimit arr k lim) k' = lookupCounterLimit arr k' := by
  have huniq' := mergeCounterLimit_nodup huniq k lim
  cases hfind : arr.find? (·.1 == k') with
  | some p =>
    rw [Array.find?_eq_some_iff_getElem] at hfind
    rcases hfind with ⟨hpk', j, hj, hgetP, _⟩
    have hjkey : (arr[j]'hj).1 = k' := by
      rw [hgetP]
      exact eq_of_beq hpk'
    have hfindOld : arr.find? (·.1 == k') = some (arr[j]'hj) :=
      find?_eq_some_of_unique huniq j hj k' hjkey
    cases h : arr.findIdx? (·.1 == k) with
    | some i =>
      have hi : i < arr.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
      have hki : (arr[i]'hi).1 = k := by
        simpa using (Array.findIdx?_eq_some_iff_getElem.mp h).2.1
      have hmergeEq : mergeCounterLimit arr k lim = arr.set i (k, min (arr[i]'hi).2 lim) hi := by
        unfold mergeCounterLimit
        split
        next i' h' =>
          have heq : i' = i := Option.some.inj (h'.symm.trans h)
          subst i'
          rfl
        next h' => exact absurd (h'.symm.trans h) (by simp)
      rw [hmergeEq] at huniq' ⊢
      have hji : j ≠ i := by
        intro hEq
        subst hEq
        exact hne (hjkey.symm.trans hki)
      have hj' : j < (arr.set i (k, min (arr[i]'hi).2 lim) hi).size := by simpa using hj
      have hget : (arr.set i (k, min (arr[i]'hi).2 lim) hi)[j]'hj' = arr[j]'hj :=
        Array.getElem_set_ne hi hj (Ne.symm hji)
      have hfindNew : (arr.set i (k, min (arr[i]'hi).2 lim) hi).find? (·.1 == k') = some (arr[j]'hj) := by
        have hf := find?_eq_some_of_unique huniq' j hj' k' (by rw [hget]; exact hjkey)
        rwa [hget] at hf
      simp [lookupCounterLimit, hfindOld, hfindNew]
    | none =>
      have hmergeEq : mergeCounterLimit arr k lim = arr.push (k, lim) := by
        unfold mergeCounterLimit
        split
        next _ h' => exact absurd (h'.symm.trans h) (by simp)
        next => rfl
      rw [hmergeEq] at huniq' ⊢
      have hj' : j < (arr.push (k, lim)).size := by simp; omega
      have hget : (arr.push (k, lim))[j]'hj' = arr[j]'hj := Array.getElem_push_lt hj
      have hfindNew : (arr.push (k, lim)).find? (·.1 == k') = some (arr[j]'hj) := by
        have hf := find?_eq_some_of_unique huniq' j hj' k' (by rw [hget]; exact hjkey)
        rwa [hget] at hf
      simp [lookupCounterLimit, hfindOld, hfindNew]
  | none =>
    have hnoneAll : ∀ x ∈ arr, x.1 ≠ k' := by
      rw [Array.find?_eq_none] at hfind
      intro x hx heq
      have hbad := hfind x hx
      simp [heq] at hbad
    have hfindNew : (mergeCounterLimit arr k lim).find? (·.1 == k') = none := by
      rw [Array.find?_eq_none]
      intro x hx
      unfold mergeCounterLimit at hx
      split at hx
      next i h =>
        have hi : i < arr.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
        rw [Array.mem_iff_getElem] at hx
        rcases hx with ⟨idx, hidx, hEq⟩
        have hidx' : idx < arr.size := by simpa using hidx
        by_cases hxi : idx = i
        · subst hxi
          simp only [Array.getElem_set_self] at hEq
          rw [← hEq]
          simp [beq_false_of_ne (Ne.symm hne)]
        · rw [Array.getElem_set_ne hi hidx' (Ne.symm hxi)] at hEq
          have hne' := hnoneAll (arr[idx]'hidx') (Array.getElem_mem hidx')
          rw [← hEq]
          simp [beq_false_of_ne hne']
      next _ =>
        rw [Array.mem_push] at hx
        rcases hx with hmem | hEq
        · have hne' := hnoneAll x hmem
          simp [beq_false_of_ne hne']
        · rw [hEq]
          simp [beq_false_of_ne (Ne.symm hne)]
    simp [lookupCounterLimit, hfind, hfindNew]

/-! ### 3. `maxCountersLimit` & `maxCountersLimitsOf` Exact Equivalence & Layer/Zone Scoping -/

/-- CR 122.4 / 704.5r / 702.26b: Objects not phased-in on the battlefield (non-battlefield zones
or phased-out permanents) have no active counter limit (`maxCountersLimit = none`). -/
theorem maxCountersLimit_of_not_onBattlefield (g : Game) (target : GameObject) (kind : CounterKind)
    (entering : Option GameObject := none) (hnotBf : target.isOnBattlefield = false) :
    g.maxCountersLimit target kind entering = none := by
  unfold maxCountersLimit
  simp [hnotBf]

/-- CR 122.4 / 704.5r / 702.26b: Objects not phased-in on the battlefield have empty
`maxCountersLimitsOf`. -/
theorem maxCountersLimitsOf_of_not_onBattlefield (g : Game) (target : GameObject)
    (hnotBf : target.isOnBattlefield = false) :
    g.maxCountersLimitsOf target = #[] := by
  unfold maxCountersLimitsOf
  simp [hnotBf]

/-- CR 613.1f / 708.2a: A source with no active Layer-6 static abilities (e.g., face-down
permanent or under *Dress Down* / `loseAllAbilities`) contributes no counter limit. -/
theorem maxCountersLimitFromSource_empty_statics (g : Game) (src target : GameObject)
    (kind : CounterKind) (acc : Option Nat) (hempty : g.staticAbilities src = #[]) :
    g.maxCountersLimitFromSource src target kind acc = acc := by
  unfold maxCountersLimitFromSource
  simp [hempty]

/-- CR 613.1f / 708.2a: A source with no active Layer-6 static abilities leaves
`maxCountersLimitsFromSource` unchanged. -/
theorem maxCountersLimitsFromSource_empty_statics (g : Game) (src target : GameObject)
    (acc : Array (CounterKind × Nat)) (hempty : g.staticAbilities src = #[]) :
    g.maxCountersLimitsFromSource src target acc = acc := by
  unfold maxCountersLimitsFromSource
  simp [hempty]

/-- CR 122.4 / 704.5r: On a clean board with no battlefield permanents or active command-zone
objects and no entering permanent, `maxCountersLimit` returns `none`. -/
theorem maxCountersLimit_clean (g : Game) (target : GameObject) (kind : CounterKind)
    (hclean : g.battlefieldAndEmblems = #[]) :
    g.maxCountersLimit target kind none = none := by
  unfold maxCountersLimit
  by_cases hbf : target.isOnBattlefield = true <;> simp [hbf, hclean]

private theorem option_min_le_left (prev lim : Nat) :
    ∀ m, (some (min prev lim) : Option Nat) = some m → m ≤ prev := by
  intro m hm
  cases hm
  exact Nat.min_le_left prev lim

private theorem foldl_rules_limit_le (g : Game) (src target : GameObject) (srcCtrl : PlayerId)
    (kind : CounterKind) (cond? : Option Condition) (outerScope? : Option ObjectFilter)
    (rs : Array RuleModification) :
    ∀ (prev : Nat) (acc : Option Nat), (∃ p, acc = some p ∧ p ≤ prev) →
      ∃ p', rs.foldl (fun cur r =>
        match r with
        | .game (.maxCounters subj k lim) =>
          if k == kind &&
              cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
              g.ruleScopeMatches src srcCtrl target outerScope? subj then
            match cur with
            | none => some lim
            | some x => some (min x lim)
          else cur
        | _ => cur) acc = some p' ∧ p' ≤ prev := by
  intro prev acc hacc
  rw [← Array.foldl_toList]
  induction rs.toList generalizing acc with
  | nil => exact hacc
  | cons r rest ih =>
    apply ih
    rcases hacc with ⟨p, rfl, hp⟩
    dsimp only
    cases r with
    | game gr =>
      cases gr with
      | maxCounters subj k lim =>
        by_cases hcond : (k == kind &&
            cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
            g.ruleScopeMatches src srcCtrl target outerScope? subj) = true
        · simp only [hcond, ↓reduceIte]
          exact ⟨min p lim, rfl, Nat.le_trans (Nat.min_le_left p lim) hp⟩
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact ⟨p, rfl, hp⟩
      | _ => exact ⟨p, rfl, hp⟩
    | _ => exact ⟨p, rfl, hp⟩

private theorem foldRulesWithScope_limit_le (g : Game) (src target : GameObject) (srcCtrl : PlayerId)
    (kind : CounterKind) (ab : StaticAbility) (prev : Nat) (acc : Option Nat)
    (hacc : ∃ p, acc = some p ∧ p ≤ prev) :
    ∃ p', ab.foldRulesWithScope acc (fun cur cond? outerScope? r =>
      match r with
      | .game (.maxCounters subj k lim) =>
        if k == kind &&
            cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
            g.ruleScopeMatches src srcCtrl target outerScope? subj then
          match cur with
          | none => some lim
          | some x => some (min x lim)
        else cur
      | _ => cur) = some p' ∧ p' ≤ prev := by
  cases ab with
  | ruleModifying cond? rule =>
    exact foldl_rules_limit_le g src target srcCtrl kind cond? none rule.flatten prev acc hacc
  | continuous cond? sc mod =>
    dsimp only [StaticAbility.foldRulesWithScope]
    rw [← Array.foldl_toList]
    induction mod.flatten.toList generalizing acc with
    | nil => exact hacc
    | cons m rest ih =>
      apply ih
      cases m with
      | applyRule r =>
        exact foldl_rules_limit_le g src target srcCtrl kind cond? (some sc) r.flatten prev acc hacc
      | _ => exact hacc
  | _ => exact hacc

/-- CR 101.2 / 122.4: Folding additional sources in `maxCountersLimitFromSource` is monotone
decreasing: once a bound `≤ prev` is established, the accumulated bound remains `some p'` with
`p' ≤ prev`. -/
theorem maxCountersLimitFromSource_le (g : Game) (src target : GameObject) (kind : CounterKind)
    (prev : Nat) (acc : Option Nat) (hacc : ∃ p, acc = some p ∧ p ≤ prev) :
    ∃ p', g.maxCountersLimitFromSource src target kind acc = some p' ∧ p' ≤ prev := by
  unfold maxCountersLimitFromSource
  rw [← Array.foldl_toList]
  induction (g.staticAbilities src).toList generalizing acc with
  | nil => exact hacc
  | cons ab rest ih =>
    exact ih _ (foldRulesWithScope_limit_le g src target _ kind ab prev acc hacc)

private theorem foldl_rules_limits_equiv (g : Game) (src target : GameObject) (srcCtrl : PlayerId)
    (cond? : Option Condition) (outerScope? : Option ObjectFilter)
    (rs : Array RuleModification) :
    ∀ (acc : Array (CounterKind × Nat)), CounterLimitKeysUnique acc →
      let out := rs.foldl (fun cur r =>
        match r with
        | .game (.maxCounters subj k lim) =>
          if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
              g.ruleScopeMatches src srcCtrl target outerScope? subj then
            mergeCounterLimit cur k lim
          else cur
        | _ => cur) acc
      CounterLimitKeysUnique out ∧
      ∀ (kind : CounterKind),
        lookupCounterLimit out kind =
          rs.foldl (fun cur r =>
            match r with
            | .game (.maxCounters subj k lim) =>
              if k == kind &&
                  cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
                  g.ruleScopeMatches src srcCtrl target outerScope? subj then
                match cur with
                | none => some lim
                | some x => some (min x lim)
              else cur
            | _ => cur) (lookupCounterLimit acc kind) := by
  intro acc huniq
  dsimp only
  simp only [← Array.foldl_toList]
  have hstep1 : ∀ (r : RuleModification) (a : Array (CounterKind × Nat)),
      CounterLimitKeysUnique a →
      let a' := match r with
        | .game (.maxCounters subj k lim) =>
          if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
              g.ruleScopeMatches src srcCtrl target outerScope? subj then
            mergeCounterLimit a k lim
          else a
        | _ => a
      CounterLimitKeysUnique a' ∧
      ∀ (kind : CounterKind),
        lookupCounterLimit a' kind =
          match r with
          | .game (.maxCounters subj k lim) =>
            if k == kind &&
                cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
                g.ruleScopeMatches src srcCtrl target outerScope? subj then
              match lookupCounterLimit a kind with
              | none => some lim
              | some x => some (min x lim)
            else lookupCounterLimit a kind
          | _ => lookupCounterLimit a kind := by
    intro r a ha
    cases r with
    | game gr =>
      cases gr with
      | maxCounters subj k lim =>
        dsimp only
        by_cases hc1 : cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) = true
        · by_cases hc2 : g.ruleScopeMatches src srcCtrl target outerScope? subj = true
          · simp only [hc1, hc2, Bool.and_true, ↓reduceIte]
            refine ⟨mergeCounterLimit_nodup ha k lim, fun kind => ?_⟩
            by_cases hk : k = kind
            · subst hk
              simp only [beq_self_eq_true, ↓reduceIte, mergeCounterLimit_lookup_same ha]
              cases lookupCounterLimit a k <;> rfl
            · have hkbeq : (k == kind) = false := beq_false_of_ne hk
              simp [hkbeq, mergeCounterLimit_lookup_other ha k kind lim (Ne.symm hk)]
          · have hc2F : g.ruleScopeMatches src srcCtrl target outerScope? subj = false :=
              Bool.eq_false_iff.mpr hc2
            simp only [hc1, hc2F, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact ⟨ha, fun _ => trivial⟩
        · have hc1F : cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) = false :=
            Bool.eq_false_iff.mpr hc1
          simp only [hc1F, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ha, fun _ => trivial⟩
      | _ => exact ⟨ha, fun _ => rfl⟩
    | _ => exact ⟨ha, fun _ => rfl⟩
  induction rs.toList generalizing acc with
  | nil => exact ⟨huniq, fun _ => rfl⟩
  | cons r rest ih =>
    simp only [List.foldl_cons]
    have h1 := hstep1 r acc huniq
    have h2 := ih _ h1.1
    refine ⟨h2.1, fun kind => ?_⟩
    rw [h2.2 kind, h1.2 kind]

private theorem foldRulesWithScope_limits_equiv (g : Game) (src target : GameObject)
    (srcCtrl : PlayerId) (ab : StaticAbility) (acc : Array (CounterKind × Nat))
    (huniq : CounterLimitKeysUnique acc) :
    let out := ab.foldRulesWithScope acc (fun cur cond? outerScope? r =>
      match r with
      | .game (.maxCounters subj k lim) =>
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
            g.ruleScopeMatches src srcCtrl target outerScope? subj then
          mergeCounterLimit cur k lim
        else cur
      | _ => cur)
    CounterLimitKeysUnique out ∧
    ∀ (kind : CounterKind),
      lookupCounterLimit out kind =
        ab.foldRulesWithScope (lookupCounterLimit acc kind) (fun cur cond? outerScope? r =>
          match r with
          | .game (.maxCounters subj k lim) =>
            if k == kind &&
                cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
                g.ruleScopeMatches src srcCtrl target outerScope? subj then
              match cur with
              | none => some lim
              | some x => some (min x lim)
            else cur
          | _ => cur) := by
  cases ab with
  | ruleModifying cond? rule =>
    exact foldl_rules_limits_equiv g src target srcCtrl cond? none rule.flatten acc huniq
  | continuous cond? sc mod =>
    dsimp only [StaticAbility.foldRulesWithScope]
    rw [← Array.foldl_toList]
    have hfold : ∀ (ms : List ContinuousModification) (a : Array (CounterKind × Nat)),
        CounterLimitKeysUnique a →
        let out := ms.foldl (fun cur m =>
          match m with
          | .applyRule r => r.flatten.foldl (fun cur' x =>
              match x with
              | .game (.maxCounters subj k lim) =>
                if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
                    g.ruleScopeMatches src srcCtrl target (some sc) subj then
                  mergeCounterLimit cur' k lim
                else cur'
              | _ => cur') cur
          | _ => cur) a
        CounterLimitKeysUnique out ∧
        ∀ (kind : CounterKind),
          lookupCounterLimit out kind =
            ms.foldl (fun cur m =>
              match m with
              | .applyRule r => r.flatten.foldl (fun cur' x =>
                  match x with
                  | .game (.maxCounters subj k lim) =>
                    if k == kind &&
                        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
                        g.ruleScopeMatches src srcCtrl target (some sc) subj then
                      match cur' with
                      | none => some lim
                      | some prev => some (min prev lim)
                    else cur'
                  | _ => cur') cur
              | _ => cur) (lookupCounterLimit a kind) := by
      intro ms
      induction ms with
      | nil => intro a ha; exact ⟨ha, fun _ => rfl⟩
      | cons m rest ih =>
        intro a ha
        dsimp only
        cases m with
        | applyRule r =>
          have h1 := foldl_rules_limits_equiv g src target srcCtrl cond? (some sc) r.flatten a ha
          have h2 := ih _ h1.1
          refine ⟨h2.1, fun kind => ?_⟩
          dsimp only [List.foldl_cons]
          rw [h2.2 kind, h1.2 kind]
        | _ => exact ih a ha
    have res := hfold mod.flatten.toList acc huniq
    refine ⟨res.1, fun kind => ?_⟩
    rw [← Array.foldl_toList]
    exact res.2 kind
  | _ => exact ⟨huniq, fun _ => rfl⟩

/-- Per-source exact agreement between `maxCountersLimitsFromSource` (all-kinds table) and
`maxCountersLimitFromSource` (single-kind query), preserving key uniqueness. -/
theorem maxCountersLimitsFromSource_equiv (g : Game) (src target : GameObject)
    (acc : Array (CounterKind × Nat)) (huniq : CounterLimitKeysUnique acc) :
    CounterLimitKeysUnique (g.maxCountersLimitsFromSource src target acc) ∧
    ∀ (kind : CounterKind),
      lookupCounterLimit (g.maxCountersLimitsFromSource src target acc) kind =
        g.maxCountersLimitFromSource src target kind (lookupCounterLimit acc kind) := by
  unfold maxCountersLimitsFromSource maxCountersLimitFromSource
  rw [← Array.foldl_toList]
  have hfold : ∀ (abs : List StaticAbility) (a : Array (CounterKind × Nat)),
      CounterLimitKeysUnique a →
      let out := abs.foldl (fun cur ab =>
        ab.foldRulesWithScope cur fun c cond? outerScope? r =>
          match r with
          | .game (.maxCounters rs k lim) =>
            if cond?.all (fun cd => g.evalStaticCondFull src ((g.controllerOf src).getD src.owner) cd) &&
                g.ruleScopeMatches src ((g.controllerOf src).getD src.owner) target outerScope? rs then
              mergeCounterLimit c k lim
            else c
          | _ => c) a
      CounterLimitKeysUnique out ∧
      ∀ (kind : CounterKind),
        lookupCounterLimit out kind =
          abs.foldl (fun cur ab =>
            ab.foldRulesWithScope cur fun c cond? outerScope? r =>
              match r with
              | .game (.maxCounters rs k lim) =>
                if k == kind &&
                    cond?.all (fun cd => g.evalStaticCondFull src ((g.controllerOf src).getD src.owner) cd) &&
                    g.ruleScopeMatches src ((g.controllerOf src).getD src.owner) target outerScope? rs then
                  match c with
                  | none => some lim
                  | some prev => some (min prev lim)
                else c
              | _ => c) (lookupCounterLimit a kind) := by
    intro abs
    induction abs with
    | nil => intro a ha; exact ⟨ha, fun _ => rfl⟩
    | cons ab rest ih =>
      intro a ha
      dsimp only [List.foldl_cons]
      have h1 := foldRulesWithScope_limits_equiv g src target ((g.controllerOf src).getD src.owner) ab a ha
      have h2 := ih _ h1.1
      refine ⟨h2.1, fun kind => ?_⟩
      rw [h2.2 kind, h1.2 kind]
  have res := hfold (g.staticAbilities src).toList acc huniq
  refine ⟨res.1, fun kind => ?_⟩
  rw [← Array.foldl_toList]
  exact res.2 kind

/-- CR 122.4 / 704.5r: `maxCountersLimitsOf target` always has unique `CounterKind` keys. -/
theorem maxCountersLimitsOf_nodup (g : Game) (target : GameObject) :
    CounterLimitKeysUnique (g.maxCountersLimitsOf target) := by
  unfold maxCountersLimitsOf
  by_cases hbf : target.isOnBattlefield = true
  · simp only [hbf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hfold : ∀ (srcs : List GameObject) (a : Array (CounterKind × Nat)),
        CounterLimitKeysUnique a →
        CounterLimitKeysUnique (srcs.foldl (fun acc src => g.maxCountersLimitsFromSource src target acc) a) := by
      intro srcs
      induction srcs with
      | nil => intro a ha; exact ha
      | cons src rest ih =>
        intro a ha
        exact ih _ (g.maxCountersLimitsFromSource_equiv src target a ha).1
    exact hfold (g.boardStaticsCandidates staticHasMaxCountersLimit).toList #[] counterLimitKeysUnique_empty
  · simp only [Bool.eq_false_iff.mpr hbf, Bool.not_false, ↓reduceIte]
    exact counterLimitKeysUnique_empty

/-- CR 122.4 / 704.5r: Exact agreement between the per-permanent table `maxCountersLimitsOf`
used by the CR 704.5r SBA and the single-kind query `maxCountersLimit _ _ _ none` used by
counter-putting and cost checks. -/
theorem maxCountersLimitsOf_lookup_eq (g : Game) (target : GameObject) (kind : CounterKind) :
    lookupCounterLimit (g.maxCountersLimitsOf target) kind = g.maxCountersLimit target kind none := by
  unfold maxCountersLimitsOf maxCountersLimit
  by_cases hbf : target.isOnBattlefield = true
  · simp only [hbf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    have hfold : ∀ (srcs : List GameObject) (a : Array (CounterKind × Nat)),
        CounterLimitKeysUnique a →
        lookupCounterLimit (srcs.foldl (fun acc src => g.maxCountersLimitsFromSource src target acc) a) kind =
          srcs.foldl (fun acc src => g.maxCountersLimitFromSource src target kind acc) (lookupCounterLimit a kind) := by
      intro srcs
      induction srcs with
      | nil => intro a _; rfl
      | cons src rest ih =>
        intro a ha
        simp only [List.foldl_cons]
        have h1 := g.maxCountersLimitsFromSource_equiv src target a ha
        rw [ih _ h1.1, h1.2 kind]
    simpa [lookupCounterLimit] using
      hfold (g.boardStaticsCandidates staticHasMaxCountersLimit).toList #[] counterLimitKeysUnique_empty
  · simp [Bool.eq_false_iff.mpr hbf, lookupCounterLimit]

/-- CR 122.4 / 704.5r: If `target` is phased-in on the battlefield and has an unconditional
self-scoped `StaticGameRule.maxCounters .self k lim` among its Layer-6 `staticAbilities`, then
`maxCountersLimitFromSource target target k acc` returns `some lim'` with `lim' ≤ lim`. -/
theorem maxCountersLimitFromSource_self_static (g : Game) (target : GameObject)
    (k : CounterKind) (lim : Nat) (acc : Option Nat)
    (hmem : StaticAbility.ruleModifying none (.game (.maxCounters .self k lim)) ∈ g.staticAbilities target) :
    ∃ lim', g.maxCountersLimitFromSource target target k acc = some lim' ∧ lim' ≤ lim := by
  unfold maxCountersLimitFromSource
  rw [← Array.foldl_toList]
  have hmemL : StaticAbility.ruleModifying none (.game (.maxCounters .self k lim)) ∈
      (g.staticAbilities target).toList := Array.mem_toList_iff.mpr hmem
  generalize (g.staticAbilities target).toList = abs at hmemL ⊢
  induction abs generalizing acc with
  | nil => cases hmemL
  | cons ab rest ih =>
    simp only [List.mem_cons] at hmemL
    rcases hmemL with rfl | hrest
    · dsimp only [List.foldl]
      rw [StaticAbility.foldRulesWithScope_ruleModifying_maxCounters]
      have hself : g.ruleScopeMatches target ((g.controllerOf target).getD target.owner) target none .self = true := by
        simp [ruleScopeMatches]
      simp only [beq_self_eq_true, Option.all_none, hself, Bool.and_self, ↓reduceIte]
      have hrestLe : ∀ (ls : List StaticAbility) (a : Option Nat), (∃ x, a = some x ∧ x ≤ lim) →
          ∃ p', ls.foldl (fun a0 ab0 =>
            ab0.foldRulesWithScope a0 fun cur cond? outerScope? r =>
              match r with
              | .game (.maxCounters rs k0 lim0) =>
                if k0 == k &&
                    cond?.all (fun c => g.evalStaticCondFull target ((g.controllerOf target).getD target.owner) c) &&
                    g.ruleScopeMatches target ((g.controllerOf target).getD target.owner) target outerScope? rs then
                  match cur with
                  | none => some lim0
                  | some prev => some (min prev lim0)
                else cur
              | _ => cur) a = some p' ∧ p' ≤ lim := by
        intro ls
        induction ls with
        | nil => intro a ha; exact ha
        | cons ab1 rest1 ih1 =>
          intro a ha
          exact ih1 _ (foldRulesWithScope_limit_le g target target _ k ab1 lim a ha)
      cases acc with
      | none => exact hrestLe rest (some lim) ⟨lim, rfl, Nat.le_refl lim⟩
      | some prev => exact hrestLe rest (some (min prev lim)) ⟨min prev lim, rfl, Nat.min_le_right prev lim⟩
    · exact ih _ hrest

/-- CR 122.4 / 704.5r: Whenever a phased-in battlefield permanent
`target ∈ g.boardStaticsCandidates staticHasMaxCountersLimit` has
`StaticAbility.ruleModifying none (.game (.maxCounters .self k lim)) ∈ g.staticAbilities target`,
`g.maxCountersLimit target k none` is `some lim'` with `lim' ≤ lim`. -/
theorem maxCountersLimit_self_of_static (g : Game) (target : GameObject)
    (k : CounterKind) (lim : Nat)
    (hbf : target.isOnBattlefield = true)
    (hsrc : target ∈ g.boardStaticsCandidates staticHasMaxCountersLimit)
    (hmem : StaticAbility.ruleModifying none (.game (.maxCounters .self k lim)) ∈ g.staticAbilities target) :
    ∃ lim', g.maxCountersLimit target k none = some lim' ∧ lim' ≤ lim := by
  unfold maxCountersLimit
  simp only [hbf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [← Array.foldl_toList]
  have hsrcL : target ∈ (g.boardStaticsCandidates staticHasMaxCountersLimit).toList :=
    Array.mem_toList_iff.mpr hsrc
  have hfold : ∀ (srcs : List GameObject) (acc : Option Nat), target ∈ srcs →
      ∃ lim', srcs.foldl (fun a src => g.maxCountersLimitFromSource src target k a) acc = some lim' ∧ lim' ≤ lim := by
    intro srcs
    induction srcs with
    | nil => intro _ h; cases h
    | cons src rest ih =>
      intro acc hIn
      simp only [List.mem_cons] at hIn
      rcases hIn with rfl | hrest
      · dsimp only [List.foldl]
        have h1 := g.maxCountersLimitFromSource_self_static target k lim acc hmem
        have htail : ∀ (rs : List GameObject) (a : Option Nat), (∃ x, a = some x ∧ x ≤ lim) →
            ∃ lim', rs.foldl (fun a0 s0 => g.maxCountersLimitFromSource s0 target k a0) a = some lim' ∧ lim' ≤ lim := by
          intro rs
          induction rs with
          | nil => intro a ha; exact ha
          | cons s0 rs0 ih0 =>
            intro a ha
            exact ih0 _ (g.maxCountersLimitFromSource_le s0 target k lim a ha)
        exact htail rest _ h1
      · exact ih _ hrest
  exact hfold (g.boardStaticsCandidates staticHasMaxCountersLimit).toList none hsrcL

/-- CR 122.4 / 704.5r: Any face-up permanent in `g.battlefieldAndEmblems` whose Layer-1 base
card carries a `maxCounters` static ability is retained by `boardStaticsCandidates` and therefore
bounds `g.maxCountersLimit target k none` by `≤ lim`. -/
theorem maxCountersLimit_self_of_printed_static (g : Game) (target : GameObject)
    (k : CounterKind) (lim : Nat)
    (hbf : target.isOnBattlefield = true)
    (hsrc : target ∈ g.battlefieldAndEmblems)
    (hfd : target.status.faceDown = false)
    (hbase : (g.fastBaseCard g.layerSummary.hasCopy target).staticAbilities.any staticHasMaxCountersLimit = true)
    (hmem : StaticAbility.ruleModifying none (.game (.maxCounters .self k lim)) ∈ g.staticAbilities target) :
    ∃ lim', g.maxCountersLimit target k none = some lim' ∧ lim' ≤ lim := by
  have hcand : target ∈ g.boardStaticsCandidates staticHasMaxCountersLimit := by
    unfold boardStaticsCandidates
    have hne : g.battlefieldAndEmblems.isEmpty = false := by
      rcases Array.mem_iff_getElem.mp hsrc with ⟨i, hi, _⟩
      simp only [Array.isEmpty]; exact decide_eq_false (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    split
    · exact hsrc
    · apply Array.mem_filter.mpr
      refine ⟨hsrc, ?_⟩
      have hstNe : (g.fastBaseCard g.layerSummary.hasCopy target).staticAbilities.isEmpty = false := by
        rcases Array.any_eq_true.mp hbase with ⟨i, hi, _⟩
        simp only [Array.isEmpty]; exact decide_eq_false (by omega)
      simp [hfd, hstNe, hbase]
  exact g.maxCountersLimit_self_of_static target k lim hbf hcand hmem

/-- CR 614.12 / 122.4: During ETB `entersWith` lookahead (`entering = some ent` with
`ent.isOnBattlefield = true` and `ent` not yet in `g.battlefield`), `ent`'s own
`StaticGameRule.maxCounters .self k lim` bounds `g.maxCountersLimit ent k (some ent)` by `≤ lim`. -/
theorem maxCountersLimit_entering_self (g : Game) (ent : GameObject)
    (k : CounterKind) (lim : Nat)
    (hbf : ent.isOnBattlefield = true)
    (hnotIn : g.battlefield.any (·.id == ent.id) = false)
    (hmem : StaticAbility.ruleModifying none (.game (.maxCounters .self k lim)) ∈ g.staticAbilities ent) :
    ∃ lim', g.maxCountersLimit ent k (some ent) = some lim' ∧ lim' ≤ lim := by
  unfold maxCountersLimit
  simp only [hbf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, anyBattlefield_eq_battlefield_any,
    hnotIn, Bool.not_false, Bool.and_self]
  exact g.maxCountersLimitFromSource_self_static ent k lim _ hmem

/-! ### 4. Counter-Putting Capping, Costs, & CR 122.5 Counter Moving -/

theorem maxCountersHeadroom_eq_none (g : Game) (target : GameObject) (kind : CounterKind)
    (entering : Option GameObject := none)
    (hnone : g.maxCountersLimit target kind entering = none) :
    g.maxCountersHeadroom target kind entering = none := by
  simp [maxCountersHeadroom, hnone]

theorem maxCountersHeadroom_eq_some (g : Game) (target : GameObject) (kind : CounterKind)
    (lim : Nat) (entering : Option GameObject := none)
    (hsome : g.maxCountersLimit target kind entering = some lim) :
    g.maxCountersHeadroom target kind entering = some (lim - target.status.counterCount kind) := by
  simp [maxCountersHeadroom, hsome]

theorem maxCountersHeadroom_zero_iff (g : Game) (target : GameObject) (kind : CounterKind)
    (entering : Option GameObject := none) :
    g.maxCountersHeadroom target kind entering = some 0 ↔
      ∃ lim, g.maxCountersLimit target kind entering = some lim ∧
        lim ≤ target.status.counterCount kind := by
  unfold maxCountersHeadroom
  cases h : g.maxCountersLimit target kind entering with
  | none => simp
  | some lim =>
    simp only [Option.map_some, Option.some.injEq, exists_eq_left']
    omega

/-- CR 101.2 / 118.3 / 122.4: Exact characterization of `Game.cantPutCountersOn`. -/
theorem cantPutCountersOn_iff (g : Game) (target : GameObject) (kind : CounterKind)
    (n : Nat := 1) (entering : Option GameObject := none) :
    g.cantPutCountersOn target kind n entering = true ↔
      n > 0 ∧
      (g.cantHaveCountersPutOn target kind = true ∨
        ∃ lim, g.maxCountersLimit target kind entering = some lim ∧
          target.status.counterCount kind + n > lim) := by
  unfold cantPutCountersOn
  cases h : g.maxCountersLimit target kind entering with
  | none => simp [Bool.and_eq_true]
  | some lim => simp [Bool.and_eq_true, Bool.or_eq_true]

theorem cantPutCountersOn_zero (g : Game) (target : GameObject) (kind : CounterKind)
    (entering : Option GameObject := none) :
    g.cantPutCountersOn target kind 0 entering = false := by
  simp [cantPutCountersOn]

theorem cantPutCountersOn_of_cantHave (g : Game) (target : GameObject) (kind : CounterKind)
    (n : Nat) (entering : Option GameObject := none) (hn : n > 0)
    (hcant : g.cantHaveCountersPutOn target kind = true) :
    g.cantPutCountersOn target kind n entering = true :=
  (cantPutCountersOn_iff g target kind n entering).mpr ⟨hn, Or.inl hcant⟩

theorem cantPutCountersOn_of_exceeds_limit (g : Game) (target : GameObject) (kind : CounterKind)
    (n lim : Nat) (entering : Option GameObject := none) (hn : n > 0)
    (hlim : g.maxCountersLimit target kind entering = some lim)
    (hexceed : target.status.counterCount kind + n > lim) :
    g.cantPutCountersOn target kind n entering = true :=
  (cantPutCountersOn_iff g target kind n entering).mpr ⟨hn, Or.inr ⟨lim, hlim, hexceed⟩⟩

theorem cantPutCountersOn_false_of_within_limit (g : Game) (target : GameObject) (kind : CounterKind)
    (n lim : Nat) (entering : Option GameObject := none)
    (hcan : g.cantHaveCountersPutOn target kind = false)
    (hlim : g.maxCountersLimit target kind entering = some lim)
    (hle : target.status.counterCount kind + n ≤ lim) :
    g.cantPutCountersOn target kind n entering = false := by
  unfold cantPutCountersOn
  simp only [hcan, hlim, Bool.false_or]
  by_cases hn : n > 0
  · have hnotgt : ¬(target.status.counterCount kind + n > lim) := by omega
    simp [hn, hnotgt]
  · simp [hn]

/-- CR 701.56a / 122.4: Time travel cannot add a time counter to a permanent already at or above
its time-counter limit. -/
theorem canTimeTravelAdd_false_of_at_limit (g : Game) (p : PlayerId) (o : GameObject) (lim : Nat)
    (hlim : g.maxCountersLimit o .time none = some lim)
    (hat : o.status.counterCount .time ≥ lim) :
    g.canTimeTravelAdd p o = false := by
  have hcant : g.cantPutCountersOn o .time 1 none = true :=
    cantPutCountersOn_of_exceeds_limit g o .time 1 lim none (by omega) hlim (by omega)
  unfold canTimeTravelAdd
  simp [hcant]

/-- CR 101.2 / 122.4 (*Rasputin Dreamweaver* ruling 1): When `target` already has at least `lim`
counters of `kind` under an active `maxCountersLimit`, `replaceCountersPutChoice` returns `0`
counters with zero replacement prompts. -/
theorem replaceCountersPutChoice_at_or_above_limit (g : Game) (target : GameObject)
    (kind : CounterKind) (n lim : Nat)
    (putter : Option PlayerId := none) (entersWith : Bool := false)
    (entering : Option GameObject := none)
    (applied : Array ReplacementId := #[])
    (cause : Option EventCause := none)
    (order : Array ReplacementId := g.replacementOrder)
    (preBattlefield : Option (Array GameObject) := none)
    (originStackId? : Option ObjectId := none)
    (hlim : g.maxCountersLimit target kind entering = some lim)
    (hat : lim ≤ target.status.counterCount kind) :
    g.replaceCountersPutChoice target kind n putter entersWith entering applied cause
      order preBattlefield originStackId? = (0, applied, cause, none, order) := by
  unfold replaceCountersPutChoice
  have hhr : g.maxCountersHeadroom target kind entering = some 0 :=
    (maxCountersHeadroom_zero_iff g target kind entering).mpr ⟨lim, hlim, hat⟩
  simp [hhr]

/-- CR 101.2 / 122.4 / 616.1 (*Rasputin Dreamweaver* ruling 1): Whenever an active counter limit
`some lim` applies to `(target, kind)` and `replaceCountersPutChoice` completes without pausing
(`choice? = none`), if `target` starts at `≤ lim` counters then the resulting count `finalN`
never pushes `target` above `lim` (`target.status.counterCount kind + finalN ≤ lim`). -/
theorem replaceCountersPutChoice_caps_to_limit (g : Game) (target : GameObject)
    (kind : CounterKind) (n lim : Nat)
    (putter : Option PlayerId := none) (entersWith : Bool := false)
    (entering : Option GameObject := none)
    (applied : Array ReplacementId := #[])
    (cause : Option EventCause := none)
    (order : Array ReplacementId := g.replacementOrder)
    (preBattlefield : Option (Array GameObject) := none)
    (originStackId? : Option ObjectId := none)
    (hlim : g.maxCountersLimit target kind entering = some lim)
    (hle : target.status.counterCount kind ≤ lim)
    (hnoChoice : (g.replaceCountersPutChoice target kind n putter entersWith entering applied cause
      order preBattlefield originStackId?).2.2.2.1 = none) :
    target.status.counterCount kind +
      (g.replaceCountersPutChoice target kind n putter entersWith entering applied cause
        order preBattlefield originStackId?).1 ≤ lim := by
  unfold replaceCountersPutChoice at hnoChoice ⊢
  have hhr : g.maxCountersHeadroom target kind entering = some (lim - target.status.counterCount kind) :=
    maxCountersHeadroom_eq_some g target kind lim entering hlim
  dsimp only at hnoChoice ⊢
  rw [hhr] at hnoChoice ⊢
  by_cases hzero : (n == 0 || g.cantHaveCountersPutOn target kind ||
      (some (lim - target.status.counterCount kind) == some 0)) = true
  · simp only [hzero, ↓reduceIte]
    omega
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at hnoChoice ⊢
    rw [hnoChoice]
    dsimp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) _) (by omega)

/-- CR 101.2 / 122.4: When `g.sbaPaused = false`, `g.findObject? o.id = some o`, and `o` is
already at or above its `maxCountersLimit` for `k`, `g.recordPutCounters o.id k n` is an exact
no-op (zero counters added, zero events recorded). -/
theorem recordPutCounters_at_or_above_limit_noop (g : Game) (o : GameObject)
    (k : CounterKind) (n lim : Nat)
    (byPlayer : Option PlayerId := none) (cause : Option EventCause := none)
    (hnotPaused : g.sbaPaused = false)
    (hfind : g.findObject? o.id = some o)
    (hlim : g.maxCountersLimit o k none = some lim)
    (hat : lim ≤ o.status.counterCount k) :
    g.recordPutCounters o.id k n byPlayer cause = g := by
  unfold recordPutCounters putCountersCore
  by_cases hn0 : n = 0
  · simp [hn0]
  · have hne : (n == 0) = false := beq_false_of_ne hn0
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hnotPaused, hfind, Bool.false_and]
    rw [replaceCountersPutChoice_at_or_above_limit g o k n lim _ false none #[] cause
      g.replacementOrder none none hlim hat]
    simp [consumeReplacementOrder]

/-- CR 122.5 / 122.4 / 101.2: Every `(k, take)` entry in `movableCounterBag g src cur kind?`
is positive, respects `cantRemoveCounterFrom src k` and `cantHaveCountersPutOn cur k`, and never
exceeds any active `maxCountersLimit` on `cur`. -/
theorem movableCounterBag_mem_sound (g : Game) (src cur : GameObject) (kind? : Option CounterKind)
    (k : CounterKind) (take : Nat)
    (hmem : (k, take) ∈ movableCounterBag g src cur kind?) :
    take > 0 ∧
    g.cantRemoveCounterFrom src k = false ∧
    g.cantHaveCountersPutOn cur k = false ∧
    (∀ lim, g.maxCountersLimit cur k none = some lim →
      cur.status.counterCount k ≤ lim → cur.status.counterCount k + take ≤ lim) := by
  unfold movableCounterBag at hmem
  rw [Array.mem_filterMap] at hmem
  rcases hmem with ⟨⟨k0, cnt⟩, _, hEq⟩
  change (if (cnt > 0 && kind?.all (· == k0) && !g.cantRemoveCounterFrom src k0 &&
      !g.cantHaveCountersPutOn cur k0) = true then
      let take := match g.maxCountersHeadroom cur k0 none with
        | some room => min cnt room
        | none => cnt
      if take > 0 then some (k0, take) else none
    else none) = some (k, take) at hEq
  split at hEq
  next hcond =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    dsimp only at hEq
    by_cases hpos : (match g.maxCountersHeadroom cur k0 none with
      | some room => min cnt room
      | none => cnt) > 0
    · simp only [hpos, ↓reduceIte] at hEq
      have hpair := Option.some.inj hEq
      have hk0 : k0 = k := congrArg Prod.fst hpair
      have htake : (match g.maxCountersHeadroom cur k0 none with
        | some room => min cnt room
        | none => cnt) = take := congrArg Prod.snd hpair
      subst hk0
      refine ⟨by omega, hcond.1.2, hcond.2, ?_⟩
      intro lim hlim hle
      have hhr : g.maxCountersHeadroom cur k0 none = some (lim - cur.status.counterCount k0) :=
        maxCountersHeadroom_eq_some g cur k0 lim none hlim
      rw [hhr] at htake
      dsimp only at htake
      rw [← htake]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) _) (by omega)
    · simp only [hpos, ↓reduceIte] at hEq
      cases hEq
  next => cases hEq

/-- CR 122.5 / 122.4: When `cur` is already at or above its `maxCountersLimit` for `k`,
`movableCounterBag` never includes any `k` counters (neither removing from `src` nor putting on `cur`). -/
theorem movableCounterBag_not_mem_of_at_limit (g : Game) (src cur : GameObject)
    (kind? : Option CounterKind) (k : CounterKind) (take lim : Nat)
    (hlim : g.maxCountersLimit cur k none = some lim)
    (hat : lim ≤ cur.status.counterCount k) :
    (k, take) ∉ movableCounterBag g src cur kind? := by
  intro hmem
  unfold movableCounterBag at hmem
  rw [Array.mem_filterMap] at hmem
  rcases hmem with ⟨⟨k0, cnt⟩, _, hEq⟩
  change (if (cnt > 0 && kind?.all (· == k0) && !g.cantRemoveCounterFrom src k0 &&
      !g.cantHaveCountersPutOn cur k0) = true then
      let take := match g.maxCountersHeadroom cur k0 none with
        | some room => min cnt room
        | none => cnt
      if take > 0 then some (k0, take) else none
    else none) = some (k, take) at hEq
  split at hEq
  next _ =>
    dsimp only at hEq
    by_cases hpos : (match g.maxCountersHeadroom cur k0 none with
      | some room => min cnt room
      | none => cnt) > 0
    · simp only [hpos, ↓reduceIte] at hEq
      have hpair := Option.some.inj hEq
      have hk0 : k0 = k := congrArg Prod.fst hpair
      subst hk0
      have hhr : g.maxCountersHeadroom cur k0 none = some 0 :=
        (maxCountersHeadroom_zero_iff g cur k0 none).mpr ⟨lim, hlim, hat⟩
      rw [hhr] at hpos
      simp at hpos
    · simp only [hpos, ↓reduceIte] at hEq
      cases hEq
  next => cases hEq

/-! ### 5. CR 122.4 / CR 704.5r Counter-Limit SBA Specification, Reducers, & CR 704.5q Interaction -/

/-- CR 122.4 / 704.5r / 702.26b: Objects not phased-in on the battlefield require zero counter-limit
SBA removals. -/
theorem counterLimitRemovalsOf_not_onBattlefield (g : Game) (o : GameObject)
    (hnotBf : o.isOnBattlefield = false) :
    g.counterLimitRemovalsOf o = #[] := by
  unfold counterLimitRemovalsOf
  simp [hnotBf]

/-- CR 122.4 / 704.5r: Permanents with no counters require zero counter-limit SBA removals. -/
theorem counterLimitRemovalsOf_no_counters (g : Game) (o : GameObject)
    (hno : o.status.hasCounters = false) :
    g.counterLimitRemovalsOf o = #[] := by
  unfold counterLimitRemovalsOf
  simp [hno]

/-- Helper: if `Status.hasCounters = false`, every `CounterKind` has `counterCount k = 0`. -/
theorem status_counterCount_zero_of_hasCounters_false (s : Status) (k : CounterKind)
    (hno : s.hasCounters = false) :
    s.counterCount k = 0 := by
  unfold Status.hasCounters at hno
  unfold Status.counterCount CounterBag.count
  rw [Array.any_eq_false] at hno
  have hall : ∀ (xs : List (CounterKind × Nat)), (∀ x ∈ xs, ¬(x.2 > 0)) →
      xs.foldl (fun acc (_, n) => acc + n) 0 = 0 := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      have hx0 : x.2 = 0 := by
        have h := hxs x (List.mem_cons_self ..)
        omega
      dsimp only [List.foldl]
      rw [hx0, Nat.zero_add]
      exact ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
  rw [← Array.foldl_toList]
  apply hall
  intro x hx
  have hxMem : x ∈ s.counters.filter (·.1 == k) := Array.mem_toList_iff.mp hx
  have hxIn : x ∈ s.counters := (Array.mem_filter.mp hxMem).1
  rw [Array.mem_iff_getElem] at hxIn
  rcases hxIn with ⟨i, hi, rfl⟩
  have hbad := hno i hi
  simpa using hbad

/-- CR 122.4 / CR 704.5r / CR 101.2 / CR 702.26b: Exact specification of `counterLimitRemovalsOf`:
`(k, excess)` is scheduled for CR 704.5r removal on `o` if and only if `o` is a phased-in
permanent on the battlefield, has an active counter limit `lim` for `k`, currently has strictly
more than `lim` counters of kind `k`, is not blocked by CR 101.2 `cantRemoveCounterFrom o k`,
and `excess = o.status.counterCount k - lim`. -/
theorem counterLimitRemovalsOf_mem_iff (g : Game) (o : GameObject)
    (k : CounterKind) (excess : Nat) :
    (k, excess) ∈ g.counterLimitRemovalsOf o ↔
      o.isOnBattlefield = true ∧
      ∃ lim,
        g.maxCountersLimit o k none = some lim ∧
        o.status.counterCount k > lim ∧
        g.cantRemoveCounterFrom o k = false ∧
        excess = o.status.counterCount k - lim := by
  unfold counterLimitRemovalsOf
  by_cases hbf : o.isOnBattlefield = true
  · by_cases hhc : o.status.hasCounters = true
    · simp only [hbf, hhc, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        Array.mem_filterMap, true_and]
      have huniq := g.maxCountersLimitsOf_nodup o
      constructor
      · rintro ⟨⟨k0, lim⟩, hmem, hEq⟩
        split at hEq
        next hcond =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
          have hpair := Option.some.inj hEq
          have hk0 : k0 = k := congrArg Prod.fst hpair
          have hex : o.status.counterCount k0 - lim = excess := congrArg Prod.snd hpair
          subst hk0
          rw [Array.mem_iff_getElem] at hmem
          rcases hmem with ⟨i, hi, hget⟩
          have hfind := find?_eq_some_of_unique huniq i hi k0 (by rw [hget])
          have hlook : lookupCounterLimit (g.maxCountersLimitsOf o) k0 = some lim := by
            simp [lookupCounterLimit, hfind, hget]
          rw [maxCountersLimitsOf_lookup_eq] at hlook
          exact ⟨lim, hlook, hcond.1, hcond.2, hex.symm⟩
        next => cases hEq
      · rintro ⟨lim, hlim, hgt, hcanRem, rfl⟩
        rw [← maxCountersLimitsOf_lookup_eq] at hlim
        unfold lookupCounterLimit at hlim
        cases hf : (g.maxCountersLimitsOf o).find? (·.1 == k) with
        | none => simp [hf] at hlim
        | some p =>
          simp only [hf, Option.map_some, Option.some.injEq] at hlim
          have hmemP : p ∈ g.maxCountersLimitsOf o := Array.mem_of_find?_eq_some hf
          have hpk : p.1 = k := by
            have := Array.find?_some hf
            simpa using this
          have hpEq : p = (k, lim) := Prod.ext hpk hlim
          rw [hpEq] at hmemP
          refine ⟨(k, lim), hmemP, ?_⟩
          simp [hgt, hcanRem]
    · have hhcF : o.status.hasCounters = false := Bool.eq_false_iff.mpr hhc
      simp only [hbf, hhcF, Bool.not_true, Bool.not_false, Bool.false_or, ↓reduceIte,
        Array.not_mem_empty, false_iff, not_and, not_exists]
      intro _ lim _ hgt
      have hz := status_counterCount_zero_of_hasCounters_false o.status k hhcF
      omega
  · have hbfF : o.isOnBattlefield = false := Bool.eq_false_iff.mpr hbf
    simp [hbfF]

/-- CR 122.4 / 704.5r: When every active counter limit on `o` is already satisfied (`cur ≤ lim`),
`counterLimitRemovalsOf o = #[]` (the SBA does nothing). -/
theorem counterLimitRemovalsOf_empty_of_within_limits (g : Game) (o : GameObject)
    (hwithin : ∀ k lim, g.maxCountersLimit o k none = some lim → o.status.counterCount k ≤ lim) :
    g.counterLimitRemovalsOf o = #[] := by
  cases h : g.counterLimitRemovalsOf o with
  | mk xs =>
    cases xs with
    | nil => rfl
    | cons x rest =>
      have hmem : x ∈ g.counterLimitRemovalsOf o := by
        simp [h]
      have hspec := (counterLimitRemovalsOf_mem_iff g o x.1 x.2).mp hmem
      rcases hspec with ⟨_, lim, hlim, hgt, _, _⟩
      have hle := hwithin x.1 lim hlim
      omega

/-- CR 101.2 / 704.5r: When `g.cantRemoveCounterFrom o k = true`, CR 704.5r never schedules `k`
for removal on `o` (preventing any infinite SBA loop). -/
theorem counterLimitRemovalsOf_cantRemove_blocked (g : Game) (o : GameObject)
    (k : CounterKind) (excess : Nat)
    (hcant : g.cantRemoveCounterFrom o k = true) :
    (k, excess) ∉ g.counterLimitRemovalsOf o := by
  intro hmem
  have hspec := (counterLimitRemovalsOf_mem_iff g o k excess).mp hmem
  rcases hspec with ⟨_, _, _, _, hcanRem, _⟩
  simp [hcant] at hcanRem

/-- CR 122.4 / CR 704.5r: Removing the excess `s.counterCount k - lim` counters of kind `k` from
`s` when `s.counterCount k > lim` leaves **exact** count `lim` for `k`, satisfies `≤ lim`
(fixpoint idempotence), and leaves every other counter kind `ck ≠ k` completely unchanged. -/
theorem status_counterLimit_704_5r (s : Status) (k : CounterKind) (lim : Nat)
    (hgt : s.counterCount k > lim) :
    let excess := s.counterCount k - lim
    let s' := s.applyCounterDelta k (.removed excess)
    excess > 0 ∧
    s'.counterCount k = lim ∧
    s'.counterCount k ≤ lim ∧
    (∀ ck : CounterKind, ck ≠ k → s'.counterCount ck = s.counterCount ck) := by
  intro excess s'
  have hsame : s'.counterCount k = lim := by
    dsimp only [s', excess, Status.counterCount, Status.applyCounterDelta] at hgt ⊢
    rw [CounterBag.sub_count]
    simp only [↓reduceIte]
    omega
  refine ⟨by omega, hsame, by omega, ?_⟩
  intro ck hne
  dsimp only [s', Status.counterCount, Status.applyCounterDelta]
  rw [CounterBag.sub_count]
  simp [hne]

/-- CR 704.5q + CR 704.5r: Running CR 704.5q `+1/+1` / `-1 / -1` pair annihilation followed by
CR 704.5r counter-limit removal on `+1/+1` counters with limit `lim` leaves `min (p - min p m) lim`
`+1/+1` counters (never under-shooting below `lim` when `p - min p m ≥ lim`), leaves at least one
of `+1/+1` / `-1 / -1` at `0`, satisfies `+1/+1 ≤ lim`, and leaves every other counter kind untouched. -/
theorem status_counterAnnihilation_then_counterLimit_704_5qr (s : Status) (lim : Nat) :
    let pairK := Nat.min s.plusOnePlusOne s.minusOneMinusOne
    let s1 := (s.applyCounterDelta .plusOnePlusOne (.removed pairK)).applyCounterDelta
      .minusOneMinusOne (.removed pairK)
    let excess := s1.plusOnePlusOne - lim
    let s2 := if s1.plusOnePlusOne > lim then s1.applyCounterDelta .plusOnePlusOne (.removed excess) else s1
    s2.plusOnePlusOne = Nat.min (s.plusOnePlusOne - pairK) lim ∧
    s2.plusOnePlusOne ≤ lim ∧
    (s2.plusOnePlusOne = 0 ∨ s2.minusOneMinusOne = 0) ∧
    (∀ ck : CounterKind, ck ≠ .plusOnePlusOne → ck ≠ .minusOneMinusOne →
      s2.counterCount ck = s.counterCount ck) := by
  intro pairK s1 excess s2
  have hne : CounterKind.plusOnePlusOne ≠ CounterKind.minusOneMinusOne := by decide
  have hp1 : s1.plusOnePlusOne = s.plusOnePlusOne - pairK := by
    dsimp only [s1, Status.plusOnePlusOne, Status.applyCounterDelta]
    rw [CounterBag.sub_count]
    simp only [hne, ↓reduceIte]
    rw [CounterBag.sub_count]
    simp
  have hm1 : s1.minusOneMinusOne = s.minusOneMinusOne - pairK := by
    dsimp only [s1, Status.minusOneMinusOne, Status.applyCounterDelta]
    rw [CounterBag.sub_count]
    simp only [↓reduceIte]
    rw [CounterBag.sub_count]
    simp [Ne.symm hne]
  have hother1 : ∀ ck : CounterKind, ck ≠ .plusOnePlusOne → ck ≠ .minusOneMinusOne →
      s1.counterCount ck = s.counterCount ck := by
    intro ck h1 h2
    dsimp only [s1, Status.counterCount, Status.applyCounterDelta]
    rw [CounterBag.sub_count]
    simp only [h2, ↓reduceIte]
    rw [CounterBag.sub_count]
    simp [h1]
  by_cases hgt : s1.plusOnePlusOne > lim
  · have hs2 : s2 = s1.applyCounterDelta .plusOnePlusOne (.removed excess) := by
      simp [s2, hgt]
    have hp2 : s2.plusOnePlusOne = lim := by
      rw [hs2]
      exact (status_counterLimit_704_5r s1 .plusOnePlusOne lim hgt).2.1
    have hm2 : s2.minusOneMinusOne = s1.minusOneMinusOne := by
      rw [hs2]
      exact (status_counterLimit_704_5r s1 .plusOnePlusOne lim hgt).2.2.2 .minusOneMinusOne (Ne.symm hne)
    refine ⟨?_, by omega, ?_, ?_⟩
    · rw [hp2, ← hp1]
      exact (Nat.min_eq_right (Nat.le_of_lt hgt)).symm
    · rw [hm2, hm1]
      by_cases hle : s.plusOnePlusOne ≤ s.minusOneMinusOne
      · have hk : pairK = s.plusOnePlusOne := Nat.min_eq_left hle
        omega
      · right
        have hk : pairK = s.minusOneMinusOne := Nat.min_eq_right (Nat.le_of_not_le hle)
        omega
    · intro ck h1 h2
      rw [hs2]
      have hstep := (status_counterLimit_704_5r s1 .plusOnePlusOne lim hgt).2.2.2 ck h1
      exact hstep.trans (hother1 ck h1 h2)
  · have hs2 : s2 = s1 := by
      simp [s2, hgt]
    rw [hs2]
    refine ⟨?_, by omega, ?_, hother1⟩
    · rw [hp1]
      exact (Nat.min_eq_left (by omega)).symm
    · rw [hp1, hm1]
      by_cases hle : s.plusOnePlusOne ≤ s.minusOneMinusOne
      · left; have hk : pairK = s.plusOnePlusOne := Nat.min_eq_left hle; omega
      · right; have hk : pairK = s.minusOneMinusOne := Nat.min_eq_right (Nat.le_of_not_le hle); omega

private theorem findEventObjectIdx?_lt_cl (g : Game) (id? : Option ObjectId) (i : Nat)
    (h : findEventObjectIdx? g id? = some i) : i < g.objects.size := by
  unfold findEventObjectIdx? at h
  cases id? with
  | none => cases h
  | some oid => exact g.findObjectIdx?_lt oid i h

private theorem eraseCounterEventIdx_id_cl (o : GameObject) (k : CounterKind) :
    (o.eraseCounterEventIdx k).id = o.id := by
  unfold GameObject.eraseCounterEventIdx
  split <;> rfl

private theorem eraseCounterEventIdx_zone_cl (o : GameObject) (k : CounterKind) :
    (o.eraseCounterEventIdx k).zone = o.zone := by
  unfold GameObject.eraseCounterEventIdx
  split <;> rfl

private theorem eraseCounterEventIdx_controller_cl (o : GameObject) (k : CounterKind) :
    (o.eraseCounterEventIdx k).controller = o.controller := by
  unfold GameObject.eraseCounterEventIdx
  split <;> rfl

private theorem eraseCounterEventIdx_status_cl (o : GameObject) (k : CounterKind) :
    (o.eraseCounterEventIdx k).status = o.status := by
  unfold GameObject.eraseCounterEventIdx
  split <;> rfl

/-- CR 122.4 / CR 704.5r: Applying the `PermanentEvent.counters` removal event emitted by
`StateBasedActions.finishSbaSweep` / `Game.recordRemoveCountersMulti` with `excess = cur - lim`
onto object `eo` at index `i` sets its `k`-counter count to **exact** `lim`, preserves all other
counter kinds, preserves object identity/zone/controller, and leaves every other object untouched. -/
theorem applyPermanentCounterEvent_counterLimit_704_5r (g : Game) (eo : EventObject)
    (k : CounterKind) (lim : Nat) (evIdx? : Option Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i)
    (hgt : (g.objects[i]'(findEventObjectIdx?_lt_cl g eo.id i hfind)).status.counterCount k > lim) :
    have hi : i < g.objects.size := findEventObjectIdx?_lt_cl g eo.id i hfind
    let o := g.objects[i]'hi
    let excess := o.status.counterCount k - lim
    let g' := applyPermanentCounterEvent g (.object eo) k (.removed excess) evIdx?
    g'.objects.size = g.objects.size ∧
    ∃ hi' : i < g'.objects.size,
      let o' := g'.objects[i]'hi'
      o'.id = o.id ∧
      o'.zone = o.zone ∧
      o'.controller = o.controller ∧
      o'.status.counterCount k = lim ∧
      (∀ ck : CounterKind, ck ≠ k → o'.status.counterCount ck = o.status.counterCount ck) ∧
      (∀ (j : Nat) (hj : j < g.objects.size) (hj' : j < g'.objects.size),
        j ≠ i → g'.objects[j]'hj' = g.objects[j]'hj) := by
  have hi : i < g.objects.size := findEventObjectIdx?_lt_cl g eo.id i hfind
  dsimp only
  unfold applyPermanentCounterEvent
  dsimp only
  split
  next i' h' =>
    have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
    subst i'
    dsimp only
    have hstat := status_counterLimit_704_5r (g.objects[i]'hi).status k lim hgt
    refine ⟨by simp [Game.setObjectAt], by simp [Game.setObjectAt, hi], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Game.setObjectAt, Array.getElem_set_self]
      split <;> simp [eraseCounterEventIdx_id_cl]
    · simp only [Game.setObjectAt, Array.getElem_set_self]
      split <;> simp [eraseCounterEventIdx_zone_cl]
    · simp only [Game.setObjectAt, Array.getElem_set_self]
      split <;> simp [eraseCounterEventIdx_controller_cl]
    · simp only [Game.setObjectAt, Array.getElem_set_self]
      split <;> simpa [eraseCounterEventIdx_status_cl] using hstat.2.1
    · intro ck hne
      simp only [Game.setObjectAt, Array.getElem_set_self]
      split <;> simpa [eraseCounterEventIdx_status_cl] using hstat.2.2.2 ck hne
    · intro j hj hj' hne
      simp only [Game.setObjectAt]
      exact Array.getElem_set_ne hi hj (Ne.symm hne)
  next h' => exact absurd (h'.symm.trans hfind) (by simp)

/-- CR 704.5r / CR 704.5q: `StateBasedAction.counterLimit` has a distinct event cause from
`StateBasedAction.counterAnnihilation`. -/
theorem eventCause_counterLimit_ne_counterAnnihilation :
    EventCause.stateBased .counterLimit ≠ EventCause.stateBased .counterAnnihilation := by
  decide

/-- CR 704.3 / 704.5r: Resuming `finishSbaSweep` at `.counterLimit 0` with empty pre-pass
collections and an unfinished game records `.sbaChecked` and returns
`(g.change .sbaChecked, (changedIn, false))`. -/
theorem finishSbaSweep_counterLimit_empty (g : Game) (changedIn : Bool)
    (hnotFin : (g.change .sbaChecked).decideGameIfFinished = none) :
    g.finishSbaSweep #[] #[] (.counterLimit 0) #[] #[] #[] #[] #[] #[] #[] #[] #[] #[] changedIn =
      (g.change .sbaChecked, (changedIn, false)) := by
  unfold finishSbaSweep
  simp only [Game.change] at hnotFin ⊢
  simp [hnotFin]

end Game
end Mtg.Engine
