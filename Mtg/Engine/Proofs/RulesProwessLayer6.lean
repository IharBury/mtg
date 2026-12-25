import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.108 Prowess AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesProwessLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.108 (Prowess)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.108a** (AST, `SimpleKeyword.prowess` canonical Oracle name and parsing across
  lowercase/title/uppercase forms, `KeywordTag` matching and `hasTag` equivalence with
  `KeywordAbility.hasProwess`, exact `KeywordAbility.expand Keyword.prowess` producing the sole
  `"Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn"` triggered
  ability `prowessTrigger` matching `TriggeredAbility.ofPattern .youCastNoncreature
  (Instruction.pumpFixed .this 1 1)` with zero static/activated/special-action/additional-cost/
  alternative-cost/spell-instruction expansions, `usesLookBack = false` and `isAttackTrigger = false`
  per CR 601.2i / 603.10, `activeZones = #[.battlefield]` per CR 113.6, `interveningIf? = none`
  per CR 603.4, `effect.targets = .none` per CR 115.10a, `grouping = .perOccurrence` per CR 603.2c,
  `limit = .unlimited`, `isManaSpentCastScry = false`, Layer-3 text-change invariance across
  `Keyword.prowess`, `hasProwess`, and `prowessCount` (plus empty text-change invariance on
  `prowessTrigger`) per CR 612.2 / 613.1c, and `EventObject` LKI consistency)
- **CR 702.108b** (cumulative multiplicity of multiple prowess instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` retaining every `Keyword.prowess` instance additively
  rather than deduplicating, `KeywordAbility.prowessCount` exact additivity across `add`, `merge`,
  `mergeAll`, and `Array.replicate`, and `KeywordAbility.expandAll` emitting one `prowessTrigger`
  per `Keyword.prowess` instance)
- **CR 122.1b** (absence of prowess keyword counters: `CounterKind.grantedKeyword?_ne_prowess`,
  `keywordCounterAbilities_hasProwess_false`, and `keywordCounterAbilities_prowessCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.26b / 702.108a–b / 702.178b / 708.2a**
  (CR 702.178b battlefield-only zone filter in `keywordFunctionsInZone`, zero double-counting in
  `expandedKeywordTriggers`, `resolveProtectionKeywords`, `baseKeywordsWithCounters`, LKI
  snapshots, `mkLayer6InitState` face-down/stripped masking and face-up multiplicity preservation,
  `applyLayer6Removal` across `.all`, `.loseIndestructible`, and selective `.loseKeywords`,
  `applyLayer6Entry` cumulative addition, `finalizeLayer6State` CR 101.2 `cantHaveKeywords`
  suppression and `.full`-mode `prowessCount := KeywordAbility.prowessCount st.kw` synchronization,
  `evalLayer6Fast` vs. `evalLayer6` agreement on both keywords and `prowessCount`,
  `Game.prowessTriggers` exact battlefield-only / LKI multiplicity bijection with `prowessTrigger`,
  `Game.snapshot` & `lkiEventObjectAsGameObject` round-trip consistency, and
  `Game.objectHasNoAbilities` exclusion when prowess is present).

Re-exported by `Mtg.Engine.Proofs.RulesProwess`, which adds CR 702.108a–b trigger-pattern
matching (`BatchEventMask`, `patternCouldMatchMask`, `matchCastAndTargetPattern`,
`matchAtomicPattern`, `matchTriggerPlayerFilter`, `evalTriggerPred`), non-cast / uncast-stack-copy /
creature-spell / face-down-spell / opponent-and-teammate exclusions and noncreature-spell /
Bestow-Aura inclusion (CR 109.5 / 305.1 / 601.2i / 602.2 / 603.2c / 702.103b / 707.10 / 708.2 /
708.4 / 810.5), trigger conditions and CR 603.2d trigger doubling (`triggerConditionHolds`,
`extraTriggerCopies`, `enqueueWaitingTriggers`, CR 603.4 / 800.4d), trigger-resolution effect
installation (`execInstallEffect`, `pumpPermanent`, CR 113.7a / 400.7 / 611.2a,c / 700.7 /
702.26b), Layer 7c additive `+1/+1` P/T evaluation and Layer 7d P/T-switch interaction (`pumpOf`,
`snapshotPT`, CR 613.4c–d), and CR 514.2 cleanup expiry.
-/

namespace Mtg.Engine

namespace KeywordAbility

/-- The CR 702.108a triggered ability expanded from `Prowess`:
`"Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn."` -/
def prowessTrigger : TriggeredAbility :=
  TriggeredAbility.ofPattern .youCastNoncreature (Instruction.pumpFixed .this 1 1)

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Prowess` keyword ability in Layer 6 (CR 702.108a). -/
def hasProwess (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .prowess

/-- Number of `Prowess` instances currently on `o` in Layer 6 keywords (CR 702.108b). -/
def prowessCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.prowessCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `Keyword.prowess` -/

private theorem list_countSimple_prowess_filter_eq (p : KeywordAbility → Bool)
    (xs : List KeywordAbility) (init : Nat) :
    (xs.filter p).foldl (fun n k => if k == Keyword.prowess then n + 1 else n) init =
      if p Keyword.prowess then
        xs.foldl (fun n k => if k == Keyword.prowess then n + 1 else n) init
      else init := by
  induction xs generalizing init with
  | nil =>
    cases p Keyword.prowess <;> rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k with
    | true =>
      by_cases hk : k = Keyword.prowess
      · subst hk
        have hbeq : (Keyword.prowess == Keyword.prowess) = true :=
          (keyword_beq_simple_iff Keyword.prowess .prowess).mpr rfl
        simp only [List.foldl_cons, hp, hbeq, ↓reduceIte]
        have h := ih (init + 1)
        simpa [hp] using h
      · have hbeq : (k == Keyword.prowess) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k .prowess).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init
    | false =>
      by_cases hk : k = Keyword.prowess
      · subst hk
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        have h := ih init
        simpa [hp] using h
      · have hbeq : (k == Keyword.prowess) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k .prowess).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init

private theorem array_filter_prowessCount_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.prowessCount (ks.filter p) =
      if p Keyword.prowess then KeywordAbility.prowessCount ks else 0 := by
  unfold KeywordAbility.prowessCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_filter, ← Array.foldl_toList]
  exact list_countSimple_prowess_filter_eq p ks.toList 0

private theorem array_contains_prowess_iff (ks : Array KeywordAbility) :
    ks.contains Keyword.prowess = true ↔ Keyword.prowess ∈ ks :=
  KeywordAbility.hasSimple_iff_mem .prowess ks

private theorem foldl_prowessCount_add_init (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.prowess then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.prowess then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    cases h : (k == Keyword.prowess) with
    | true =>
      simp only [List.foldl_cons, h, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    | false =>
      simp only [List.foldl_cons, h, Bool.false_eq_true, ↓reduceIte]
      exact ih init

private theorem prowessCount_append (a b : Array KeywordAbility) :
    KeywordAbility.prowessCount (a ++ b) =
      KeywordAbility.prowessCount a + KeywordAbility.prowessCount b := by
  unfold KeywordAbility.prowessCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_append, List.foldl_append, ← Array.foldl_toList,
    ← Array.foldl_toList]
  exact foldl_prowessCount_add_init b.toList _

/-! ### 1. CR 702.108a — AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer-3 Invariance -/

namespace SimpleKeyword

/-- CR 702.108a: Canonical Oracle text name of `SimpleKeyword.prowess`. -/
theorem prowess_oracleName : SimpleKeyword.prowess.oracleName = "prowess" := rfl

/-- CR 702.108a: `SimpleKeyword.prowess` belongs to `SimpleKeyword.all`. -/
theorem prowess_mem_all : SimpleKeyword.prowess ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all .prowess

/-- CR 702.108a: `SimpleKeyword.ofName?` parses `"prowess"` to `some .prowess`. -/
theorem prowess_ofName? : SimpleKeyword.ofName? "prowess" = some .prowess := by
  unfold SimpleKeyword.ofName?
  have htr : "prowess".trimAscii.copy = "prowess" :=
    trimAscii_copy_eq_self_of_no_ws "prowess" (by decide)
  have hlow : "prowess".map Char.toLower = "prowess" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.108a: `SimpleKeyword.ofName?` parses title-case `"Prowess"` to `some .prowess`. -/
theorem prowess_ofName?_title : SimpleKeyword.ofName? "Prowess" = some .prowess := by
  unfold SimpleKeyword.ofName?
  have htr : "Prowess".trimAscii.copy = "Prowess" :=
    trimAscii_copy_eq_self_of_no_ws "Prowess" (by decide)
  have hlow : "Prowess".map Char.toLower = "prowess" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.108b: Multiple instances of prowess on the same creature trigger separately
(`SimpleKeyword.isCumulative = true`). -/
theorem prowess_isCumulative : SimpleKeyword.prowess.isCumulative = true := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.108a: Layer-3 text-changing effects leave `Keyword.prowess`
unchanged. -/
theorem applyTextChanges_prowess (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.prowess = Keyword.prowess :=
  applyTextChanges_simple .prowess tcs

/-- CR 612.2 / 613.1c / 702.108a: Empty Layer-3 text-change list leaves `prowessTrigger`
unchanged. -/
theorem applyTextChanges_empty_prowessTrigger :
    HasTextChange.applyTextChanges (#[] : Array TextChange) KeywordAbility.prowessTrigger =
      KeywordAbility.prowessTrigger := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.108b: `Keyword.prowess` is cumulative (`isCumulative = true`). -/
theorem prowess_isCumulative : Keyword.prowess.isCumulative = true := rfl

/-- CR 702.108a: `KeywordAbility.ofSimpleName?` parses lowercase `"prowess"` to
`some Keyword.prowess`. -/
theorem ofSimpleName?_prowess :
    KeywordAbility.ofSimpleName? "prowess" = some Keyword.prowess := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "prowess".trimAscii.copy = "prowess" :=
    trimAscii_copy_eq_self_of_no_ws "prowess" (by decide)
  have hlow : "prowess".map Char.toLower = "prowess" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.prowess_ofName?]
  rfl

/-- CR 702.108a: `KeywordAbility.ofSimpleName?` parses title-case `"Prowess"` to
`some Keyword.prowess`. -/
theorem ofSimpleName?_prowess_title :
    KeywordAbility.ofSimpleName? "Prowess" = some Keyword.prowess := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Prowess".trimAscii.copy = "Prowess" :=
    trimAscii_copy_eq_self_of_no_ws "Prowess" (by decide)
  have hlow : "Prowess".map Char.toLower = "prowess" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.prowess_ofName?]
  rfl

/-- CR 702.108a: `KeywordAbility.ofSimpleName?` parses uppercase `"PROWESS"` to
`some Keyword.prowess`. -/
theorem ofSimpleName?_prowess_upper :
    KeywordAbility.ofSimpleName? "PROWESS" = some Keyword.prowess := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "PROWESS".trimAscii.copy = "PROWESS" :=
    trimAscii_copy_eq_self_of_no_ws "PROWESS" (by decide)
  have hlow : "PROWESS".map Char.toLower = "prowess" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.prowess_ofName?]
  rfl

/-- CR 702.108a: `Keyword.prowess` matches the simple keyword tag `.simple sk` if and only if
`sk = .prowess`. -/
theorem matchesTag_prowess_simple_iff (sk : SimpleKeyword) :
    Keyword.prowess.matchesTag (.simple sk) = true ↔ sk = .prowess :=
  matchesTag_simple_simple_iff .prowess sk

/-- CR 702.108a: `Keyword.prowess` never matches any parameterized keyword tag. -/
theorem matchesTag_prowess_param (pt : ParamKeywordTag) :
    Keyword.prowess.matchesTag (.param pt) = false :=
  matchesTag_simple_param .prowess (by decide) pt

/-- CR 702.108a: A `KeywordAbility` matches `KeywordTag.simple .prowess` if and only if it is
`Keyword.prowess`. -/
theorem matchesTag_eq_simple_prowess_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple .prowess) = true ↔ kw = Keyword.prowess := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.prowess) = true ↔ KeywordAbility.simple sk = Keyword.prowess
    rw [simpleKeyword_beq_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.108a: `KeywordAbility.hasTag ks (.simple .prowess)` agrees identically with
`KeywordAbility.hasProwess ks`. -/
theorem hasTag_prowess_eq_hasProwess (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple .prowess) = KeywordAbility.hasProwess ks := by
  apply Bool.eq_iff_iff.mpr
  unfold KeywordAbility.hasTag KeywordAbility.hasProwess
  rw [← Array.any_toList, List.any_eq_true, hasSimple_iff_mem]
  constructor
  · rintro ⟨k, hk, hm⟩
    rw [(matchesTag_eq_simple_prowess_iff k).mp hm] at hk
    exact Array.mem_toList_iff.mp hk
  · intro hmem
    exact ⟨Keyword.prowess, Array.mem_toList_iff.mpr hmem,
      (matchesTag_eq_simple_prowess_iff Keyword.prowess).mpr rfl⟩

/-- CR 702.108a: `KeywordAbility.expand Keyword.prowess` expands purely to the sole
`"Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn"` triggered
ability `prowessTrigger`, with zero static, activated, special-action, additional-cost,
alternative-cost, or spell-instruction components. -/
theorem expand_prowess :
    KeywordAbility.expand Keyword.prowess =
      { triggeredAbilities := #[KeywordAbility.prowessTrigger] } := rfl

/-- CR 702.108a: Component projection of `KeywordAbility.expand Keyword.prowess`. -/
theorem expand_prowess_components :
    (KeywordAbility.expand Keyword.prowess).triggeredAbilities = #[KeywordAbility.prowessTrigger] ∧
    (KeywordAbility.expand Keyword.prowess).staticAbilities = #[] ∧
    (KeywordAbility.expand Keyword.prowess).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.prowess).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.prowess).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.prowess).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.prowess).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.108a / 113.6 / 115.10a / 601.2i / 603.2c / 603.4 / 603.10: Exact structural fields of
`KeywordAbility.prowessTrigger` — `"Whenever you cast a noncreature spell, this creature gets +1/+1
until end of turn"`: `.whenever`, `.castSpell .you (.not (.hasType .creature))`, non-look-back,
non-attack trigger, `.perOccurrence` grouping, no intervening-if, battlefield-only `activeZones`,
`.unlimited` per-turn limit, not a mana-spent-cast scry trigger, untargeted (`TargetSpec.none`),
and `+1/+1` until end of turn on `.this`. -/
theorem prowessTrigger_fields :
    prowessTrigger.word = .whenever ∧
    prowessTrigger.pattern = .castSpell .you (.not (.hasType .creature)) ∧
    prowessTrigger.pattern.usesLookBack = false ∧
    prowessTrigger.pattern.isAttackTrigger = false ∧
    prowessTrigger.grouping = .perOccurrence ∧
    prowessTrigger.interveningIf? = none ∧
    prowessTrigger.activeZones = #[.battlefield] ∧
    prowessTrigger.limit = .unlimited ∧
    prowessTrigger.isManaSpentCastScry = false ∧
    prowessTrigger.effect.targets = .none ∧
    prowessTrigger.effect.body = Instruction.pumpFixed .this 1 1 := by
  have hnotScry : prowessTrigger.isManaSpentCastScry = false := by
    change (_ && (_ && (_ && ((none == (some ManaSpentPred.fromSource : Option ManaSpentPred)) && _)))) = false
    have hnone : ((none : Option ManaSpentPred) == some .fromSource) = false := rfl
    simp [hnone]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnotScry, rfl, rfl⟩

/-- CR 612.2 / 613.1c / 702.108a: Layer-3 text-changing effects neither add nor remove prowess
from any keyword array. -/
theorem hasProwess_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasProwess (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasProwess ks :=
  hasSimple_applyTextChanges .prowess tcs ks

/-- CR 612.2 / 613.1c / 702.108a–b: Layer-3 text-changing effects preserve the exact number of
prowess instances in any keyword array. -/
theorem prowessCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.prowessCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.prowessCount ks :=
  countSimple_applyTextChanges .prowess tcs ks

/-! ### 2. CR 702.108b — Cumulativity & Multiplicity Preservation -/

/-- `KeywordAbility.prowessCount ks` is definitionally `KeywordAbility.countSimple ks .prowess`. -/
theorem prowessCount_eq_countSimple (ks : Array KeywordAbility) :
    KeywordAbility.prowessCount ks = KeywordAbility.countSimple ks .prowess := rfl

/-- `KeywordAbility.hasProwess ks = true` if and only if `Keyword.prowess ∈ ks`. -/
theorem hasProwess_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasProwess ks = true ↔ Keyword.prowess ∈ ks :=
  hasSimple_iff_mem .prowess ks

/-- `0 < KeywordAbility.prowessCount ks` if and only if `KeywordAbility.hasProwess ks = true`. -/
theorem prowessCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.prowessCount ks ↔ KeywordAbility.hasProwess ks = true :=
  countSimple_pos_iff .prowess ks

/-- `KeywordAbility.prowessCount ks = 0` if and only if `KeywordAbility.hasProwess ks = false`. -/
theorem prowessCount_eq_zero_iff (ks : Array KeywordAbility) :
    KeywordAbility.prowessCount ks = 0 ↔ KeywordAbility.hasProwess ks = false := by
  constructor
  · intro h
    cases hhas : KeywordAbility.hasProwess ks with
    | false => rfl
    | true =>
      have hpos := (prowessCount_pos_iff ks).mpr hhas
      omega
  · exact countSimple_eq_zero_of_not_hasSimple .prowess

/-- CR 702.108b: Adding `Keyword.prowess` always appends a new instance (never deduplicating). -/
theorem add_prowess (ks : Array KeywordAbility) :
    KeywordAbility.add ks Keyword.prowess = ks.push Keyword.prowess := rfl

/-- CR 702.108b: Adding `Keyword.prowess` increments `prowessCount` by exactly `1`, even when `ks`
already contains one or more prowess instances. -/
theorem prowessCount_add_prowess (ks : Array KeywordAbility) :
    KeywordAbility.prowessCount (KeywordAbility.add ks Keyword.prowess) =
      KeywordAbility.prowessCount ks + 1 := by
  rw [add_prowess, prowessCount_eq_countSimple, countSimple_push]
  rfl

/-- CR 702.108b: `KeywordAbility.add ks k` increases `prowessCount` by `1` when `k = Keyword.prowess`
and leaves `prowessCount` unchanged for every other keyword `k`. -/
theorem prowessCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.prowessCount (KeywordAbility.add ks k) =
      KeywordAbility.prowessCount ks + (if k == Keyword.prowess then 1 else 0) := by
  by_cases hk : k = Keyword.prowess
  · subst hk
    rw [prowessCount_add_prowess]
    rfl
  · have hbeq : (k == KeywordAbility.simple .prowess) = false :=
      Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k .prowess).mp h)
    have hbeq' : (k == Keyword.prowess) = false := hbeq
    rw [hbeq']
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    unfold KeywordAbility.add
    split
    · rw [prowessCount_eq_countSimple, countSimple_push, hbeq]
      rfl
    · rfl

/-- CR 702.108b: Merging two prowess arrays retains both instances rather than deduplicating. -/
theorem merge_prowess_preserves_multiplicity :
    KeywordAbility.merge #[Keyword.prowess] #[Keyword.prowess] =
      #[Keyword.prowess, Keyword.prowess] := rfl

/-- CR 702.108b: `KeywordAbility.merge` sums `prowessCount` additively across both arrays. -/
theorem prowessCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.prowessCount (KeywordAbility.merge a b) =
      KeywordAbility.prowessCount a + KeywordAbility.prowessCount b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  have h : ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.prowessCount (xs.foldl KeywordAbility.add acc) =
        KeywordAbility.prowessCount acc +
          xs.foldl (fun n k => if k == Keyword.prowess then n + 1 else n) 0 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.add acc k), prowessCount_add]
      rw [foldl_prowessCount_add_init rest (if k == Keyword.prowess then 1 else 0)]
      cases (k == Keyword.prowess) <;> simp <;> omega
  have h0 := h b.toList a
  rw [h0]
  unfold KeywordAbility.prowessCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  rfl

/-- CR 702.108a: `KeywordAbility.merge a b` has prowess if and only if `a` or `b` has prowess. -/
theorem merge_hasProwess_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasProwess (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasProwess a = true ∨ KeywordAbility.hasProwess b = true :=
  merge_hasSimple_iff .prowess a b

/-- CR 702.108b: `KeywordAbility.mergeAll` sums `prowessCount` additively across all arrays. -/
theorem prowessCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.prowessCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.prowessCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have h : ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.prowessCount (xss.foldl KeywordAbility.merge acc) =
        xss.foldl (fun n ks => n + KeywordAbility.prowessCount ks)
          (KeywordAbility.prowessCount acc) := by
    intro xss
    induction xss with
    | nil => intro acc; rfl
    | cons ks rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.merge acc ks), prowessCount_merge]
  exact h kss.toList #[]

/-- CR 702.108a: `KeywordAbility.mergeAll kss` has prowess if and only if at least one member
array has prowess. -/
theorem mergeAll_hasProwess_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasProwess (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasProwess ks = true :=
  mergeAll_hasSimple_iff .prowess kss

/-- CR 702.108b: `Array.replicate k Keyword.prowess` has exact `prowessCount = k`. -/
theorem prowessCount_replicate (k : Nat) :
    KeywordAbility.prowessCount (Array.replicate k Keyword.prowess) = k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hrep : Array.replicate (n + 1) Keyword.prowess =
        (Array.replicate n Keyword.prowess).push Keyword.prowess := by
      apply Array.ext'
      simp [List.replicate_succ']
    rw [hrep, prowessCount_eq_countSimple, countSimple_push]
    change KeywordAbility.prowessCount (Array.replicate n Keyword.prowess) + 1 = n + 1
    rw [ih]

/-- CR 702.108a–b: `KeywordAbility.expandAll` on `k` prowess instances produces exactly `k`
independent copies of `prowessTrigger` and zero non-trigger components. -/
theorem expandAll_prowess_replicate (k : Nat) :
    KeywordAbility.expandAll (Array.replicate k Keyword.prowess) =
      { triggeredAbilities := Array.replicate k KeywordAbility.prowessTrigger } := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_replicate, List.map_replicate]
  suffices ∀ (n : Nat) (acc : ExpandedKeyword),
      (List.replicate n (KeywordAbility.expand Keyword.prowess)).foldl ExpandedKeyword.merge acc =
        { acc with triggeredAbilities :=
            acc.triggeredAbilities ++ Array.replicate n KeywordAbility.prowessTrigger } by
    have h := this k ExpandedKeyword.empty
    simpa [ExpandedKeyword.empty] using h
  intro n
  induction n with
  | zero =>
    intro acc
    simp
  | succ m ih =>
    intro acc
    simp only [List.replicate_succ, List.foldl_cons]
    rw [ih]
    have hstep :
        ExpandedKeyword.merge acc (KeywordAbility.expand Keyword.prowess) =
          { acc with triggeredAbilities := acc.triggeredAbilities ++ #[KeywordAbility.prowessTrigger] } := by
      simp [ExpandedKeyword.merge, expand_prowess]
    rw [hstep]
    congr 1
    apply Array.ext'
    simp [List.replicate_succ]

end KeywordAbility

namespace EventObject

/-- CR 113.7a / 702.108a: `EventObject.hasSimpleKeyword .prowess` agrees with
`KeywordAbility.hasProwess eo.keywords`. -/
theorem hasSimpleKeyword_prowess_eq_hasProwess (eo : EventObject) :
    eo.hasSimpleKeyword .prowess = KeywordAbility.hasProwess eo.keywords := rfl

/-- CR 113.7a / 702.108a: `EventObject.hasSimpleKeyword .prowess` holds if and only if
`Keyword.prowess ∈ eo.keywords`. -/
theorem hasSimpleKeyword_prowess_iff (eo : EventObject) :
    eo.hasSimpleKeyword .prowess = true ↔ Keyword.prowess ∈ eo.keywords :=
  KeywordAbility.hasProwess_iff_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Prowess Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants prowess (prowess is not in the CR 122.1b list of
keyword counters). -/
theorem grantedKeyword?_ne_prowess (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.prowess :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.prowess rfl

end CounterKind

namespace Game

/-- CR 122.1b: Keyword counters on an object never grant prowess. -/
theorem keywordCounterAbilities_hasProwess_false (o : GameObject) :
    KeywordAbility.hasProwess (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false .prowess CounterKind.grantedKeyword?_ne_prowess o

/-- CR 122.1b: Keyword counters contribute `0` prowess instances. -/
theorem keywordCounterAbilities_prowessCount_zero (o : GameObject) :
    KeywordAbility.prowessCount (keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countSimple_zero .prowess CounterKind.grantedKeyword?_ne_prowess o

/-! ### 4. CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.26b / 702.108a–b / 702.178b / 708.2a — Zone Scope, Layer 6, `prowessTriggers`, LKI & Snapshot -/

/-- CR 113.6 / 702.108a / 702.178b: Prowess functions exclusively on the battlefield (so off-battlefield
`Max speed —` or non-battlefield zone filters never activate prowess outside the battlefield). -/
theorem keywordFunctionsInZone_prowess (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.prowess = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.108a: `expandedKeywordTriggers` emits zero entries for `Keyword.prowess` (prowess
triggers are emitted exclusively through the dedicated `prowessCount` / `Game.prowessTriggers`
pipeline so no double-counting occurs). -/
theorem expandedKeywordTriggers_prowess_singleton :
    expandedKeywordTriggers #[Keyword.prowess] = #[] := rfl

/-- CR 702.108a–b: `expandedKeywordTriggers` emits zero entries for any multiplicity of
`Keyword.prowess`. -/
theorem expandedKeywordTriggers_prowess_replicate (k : Nat) :
    expandedKeywordTriggers (Array.replicate k Keyword.prowess) = #[] :=
  expandedKeywordTriggers_replicate_empty Keyword.prowess rfl k

/-- CR 613.1f / 702.108a: Resolving dynamic protection placeholders neither adds nor removes
prowess. -/
theorem resolveProtectionKeywords_hasProwess (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.hasProwess (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.hasProwess ks :=
  resolveProtectionKeywords_hasSimple .prowess src ks isLki

/-- CR 613.1f / 702.108b: Resolving dynamic protection placeholders preserves exact
`prowessCount`. -/
theorem resolveProtectionKeywords_prowessCount (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.prowessCount (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.prowessCount ks :=
  resolveProtectionKeywords_countSimple .prowess src ks isLki

/-- CR 113.7a / 702.108a: `baseKeywordsWithCounters` on an LKI snapshot preserves its recorded
prowess presence. -/
theorem baseKeywordsWithCounters_lki_hasProwess (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasProwess (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasProwess o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple .prowess g o hlki

/-- CR 113.7a / 702.108b: `baseKeywordsWithCounters` on an LKI snapshot preserves its exact
`prowessCount`. -/
theorem baseKeywordsWithCounters_lki_prowessCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.prowessCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.prowessCount o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_prowessCount o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.108a: A face-down masked non-LKI permanent has no base prowess
(printed prowess is hidden face down, and no keyword counter grants prowess). -/
theorem baseKeywordsWithCounters_faceDown_hasProwess_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasProwess (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false .prowess
    CounterKind.grantedKeyword?_ne_prowess g o hlki hfd

/-- CR 708.2a / 122.1b / 702.108b: A face-down masked non-LKI permanent has base `prowessCount = 0`. -/
theorem baseKeywordsWithCounters_faceDown_prowessCount_zero (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.prowessCount (g.baseKeywordsWithCounters o) = 0 :=
  (KeywordAbility.prowessCount_eq_zero_iff _).mpr
    (baseKeywordsWithCounters_faceDown_hasProwess_false g o hlki hfd)

/-- CR 613.1a,c / 122.1b / 702.108a: On a face-up non-LKI object, `baseKeywordsWithCounters` has
prowess if and only if its Layer-1 `baseCard` has prowess. -/
theorem baseKeywordsWithCounters_faceUp_hasProwess (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasProwess (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasProwess (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter .prowess
    CounterKind.grantedKeyword?_ne_prowess g o hlki hfd

/-- CR 613.1a,c / 122.1b / 702.108b: On a face-up non-LKI object, `baseKeywordsWithCounters` has
the exact `prowessCount` of its Layer-1 `baseCard`. -/
theorem baseKeywordsWithCounters_faceUp_prowessCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.prowessCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.prowessCount (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.prowessCount_merge, resolveProtectionKeywords_prowessCount,
    keywordCounterAbilities_prowessCount_zero, Nat.add_zero]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.prowessCount_applyTextChanges]

/-- CR 113.7a / 702.108a: `Game.hasProwess` on an LKI snapshot reads `o.printed.keywords`. -/
theorem hasProwess_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasProwess o = KeywordAbility.hasProwess o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot .prowess g o hlki

/-- CR 708.2a / 305.7 / 702.108a: `mkLayer6InitState` masks all base prowess when face down or
stripped by a Layer-4 basic-land-type change. -/
theorem mkLayer6InitState_masked_hasProwess (mode : Layer6Mode) (trackKw : Bool) (o : GameObject)
    (bc : CardDef) (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasProwess
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple .prowess mode trackKw o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

/-- CR 708.2a / 305.7 / 702.108b: `mkLayer6InitState` yields `prowessCount = 0` when face down or
stripped by CR 305.7. -/
theorem mkLayer6InitState_masked_prowessCount (mode : Layer6Mode) (trackKw : Bool) (o : GameObject)
    (bc : CardDef) (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.prowessCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 :=
  (KeywordAbility.prowessCount_eq_zero_iff _).mpr
    (mkLayer6InitState_masked_hasProwess mode trackKw o bc oTcs intrinsicLandMana
      mappedOwnStatics initBaseTs)

/-- CR 613.1a,c,f / 702.108a: `mkLayer6InitState` on a face-up unstripped object preserves base
prowess presence whenever keywords are tracked. -/
theorem mkLayer6InitState_faceUp_hasProwess (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasProwess
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasProwess bc.keywords :=
  mkLayer6InitState_faceUp_hasSimple .prowess mode trackKw hnotStat o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 702.108b: `mkLayer6InitState` on a face-up unstripped object preserves the
exact printed `prowessCount` (including multiple printed prowess instances) whenever keywords are
tracked. -/
theorem mkLayer6InitState_faceUp_prowessCount (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.prowessCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.prowessCount bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcond : (mode == .statics && !trackKw) = false := by
    cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [resolveProtectionKeywords_prowessCount]
  split
  · rfl
  · exact KeywordAbility.prowessCount_applyTextChanges oTcs bc.keywords

/-- CR 613.1f / 702.108a: `"loses all abilities"` (`AbilityRemoval.all`) removes all prowess. -/
theorem applyLayer6Removal_all_hasProwess (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasProwess (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple .prowess trackKw isOnBf st

/-- CR 613.1f / 702.108b: `"loses all abilities"` reduces `prowessCount` to `0`. -/
theorem applyLayer6Removal_all_prowessCount (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.prowessCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 :=
  (KeywordAbility.prowessCount_eq_zero_iff _).mpr
    (applyLayer6Removal_all_hasProwess trackKw isOnBf st)

/-- CR 613.1f / 702.108a: `"loses indestructible"` leaves prowess presence untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasProwess (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasProwess (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasProwess st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple .prowess (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.108b: `"loses indestructible"` preserves exact `prowessCount`. -/
theorem applyLayer6Removal_loseIndestructible_prowessCount (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.prowessCount (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.prowessCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_prowessCount_eq]
    rfl
  · rfl

/-- CR 613.1f / 702.108a: `"loses [keywords]"` removes prowess whenever `Keyword.prowess ∈ ks`. -/
theorem applyLayer6Removal_loseProwess_hasProwess (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.prowess ∈ ks) :
    KeywordAbility.hasProwess (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple .prowess isOnBf ks st hmem

/-- CR 613.1f / 702.108b: `"loses [keywords]"` zeroes `prowessCount` (removing every prowess
instance) whenever `Keyword.prowess ∈ ks`. -/
theorem applyLayer6Removal_loseProwess_prowessCount (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.prowess ∈ ks) :
    KeywordAbility.prowessCount (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = 0 :=
  (KeywordAbility.prowessCount_eq_zero_iff _).mpr
    (applyLayer6Removal_loseProwess_hasProwess isOnBf ks st hmem)

/-- CR 613.1f / 702.108a: `"loses [keywords]"` leaves prowess presence untouched whenever
`Keyword.prowess ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_prowess (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.prowess ∉ ks) :
    KeywordAbility.hasProwess (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasProwess st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple .prowess trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.108b: `"loses [keywords]"` preserves exact `prowessCount` whenever
`Keyword.prowess ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_prowessCount (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.prowess ∉ ks) :
    KeywordAbility.prowessCount (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.prowessCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_prowessCount_eq]
    split
    · rfl
    · next hfalse =>
      exfalso
      simp only [Bool.not_eq_true', ← Array.any_toList] at hfalse
      have hex : ∃ r ∈ ks.toList,
          (match r, Keyword.prowess with
           | .hexproof none, .hexproof _ => true
           | .protection .any, .protection _ => true
           | .landwalk p1, .landwalk p2 => p1 == .all #[] || p1 == p2
           | .ward c1, .ward c2 => c1.items.isEmpty || c1 == c2
           | .disguise c1, .disguise c2 => c1.items.isEmpty || c1 == c2
           | .outlast c1, .outlast c2 => c1.items.isEmpty || c1 == c2
           | .blitz c1, .blitz c2 => c1.items.isEmpty || c1 == c2
           | .reinforce n1? c1, .reinforce n2? c2 =>
             (n1?.isNone && c1.items.isEmpty) || (n1? == n2? && (c1.items.isEmpty || c1 == c2))
           | .transfigure c1, .transfigure c2 => c1.items.isEmpty || c1 == c2
           | .transmute c1, .transmute c2 => c1.items.isEmpty || c1 == c2
           | .scavenge c1, .scavenge c2 => c1.items.isEmpty || c1 == c2
           | .entwine c1, .entwine c2 => c1.items.isEmpty || c1 == c2
           | .escalate c1, .escalate c2 => c1.items.isEmpty || c1 == c2
           | .buyback c1, .buyback c2 => c1.items.isEmpty || c1 == c2
           | .recover c1, .recover c2 => c1.items.isEmpty || c1 == c2
           | .fortify c1, .fortify c2 => c1.items.isEmpty || c1 == c2
           | .auraSwap c1, .auraSwap c2 => c1.items.isEmpty || c1 == c2
           | .freerunning c1, .freerunning c2 => c1.items.isEmpty || c1 == c2
           | .surge c1, .surge c2 => c1.items.isEmpty || c1 == c2
           | .offspring c1, .offspring c2 => c1.items.isEmpty || c1 == c2
           | .prowl c1, .prowl c2 => c1.items.isEmpty || c1 == c2
           | .emerge c1 q1?, .emerge c2 q2? =>
             (c1.items.isEmpty && q1?.isNone) || (q1? == q2? && (c1.items.isEmpty || c1 == c2))
           | a, b => a == b) = true := by
        cases h : ks.toList.any _ with
        | false => exact absurd h hfalse
        | true => exact List.any_eq_true.mp h
      rcases hex with ⟨r, hr, hmatch⟩
      have hr' : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | simple sk' =>
        have hsk : sk' = .prowess := (simpleKeyword_beq_iff sk' .prowess).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? => cases q? <;> exact Bool.noConfusion hmatch
      | protection pq => cases pq <;> exact Bool.noConfusion hmatch
      | ward _ | disguise _ | outlast _ | blitz _ | reinforce _ _ | transfigure _ | transmute _ | scavenge _ | entwine _ | freerunning _ | surge _ | offspring _ | prowl _ | emerge _ _ =>
        exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.108b: Layer-6 ability removals never increase `prowessCount`. -/
theorem applyLayer6Removal_prowessCount_le (trackKw isOnBf : Bool) (rem : AbilityRemoval)
    (st : Layer6State) :
    KeywordAbility.prowessCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.prowessCount st.kw :=
  applyLayer6Removal_countSimple_le .prowess trackKw isOnBf rem st

/-- CR 613.1f / 702.108a: Any Layer-6 entry whose `addKw` contains prowess grants prowess to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasProwess_of_addProwess (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasProwess e.addKw = true) :
    KeywordAbility.hasProwess (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple .prowess mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.108b: Applying a non-removing Layer-6 entry (`e.rem = .none`) with
`trackKw = true` adds `e.addKw`'s `prowessCount` cumulatively onto `cur.kw`. -/
theorem applyLayer6Entry_prowessCount_of_no_removal (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hrem : e.rem = .none) :
    KeywordAbility.prowessCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.prowessCount cur.kw + KeywordAbility.prowessCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact KeywordAbility.prowessCount_merge cur.kw e.addKw

/-- CR 101.2 / 613.1f / 702.108b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering on the battlefield) never increases `prowessCount`. -/
theorem finalizeLayer6State_prowessCount_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    KeywordAbility.prowessCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.prowessCount st.kw :=
  finalizeLayer6State_countSimple_le .prowess g mode trackKw o bc oTcs intrinsicLandMana
    peerStaticsOf? st

/-- CR 101.2 / 613.1f / 702.108a–b: In `.full` mode, `finalizeLayer6State` sets its
`prowessCount` field to the exact `KeywordAbility.prowessCount` of its finalized (post-`cantHaveKeywords`)
`kw` array. -/
theorem finalizeLayer6State_full_prowessCount_eq (g : Game) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st
    fin.prowessCount = KeywordAbility.prowessCount fin.kw := by
  unfold finalizeLayer6State
  have h1 : (Layer6Mode.full == .statics && !trackKw) = false := by cases trackKw <;> rfl
  have h2 : (Layer6Mode.full != .full) = false := rfl
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

private theorem runLayer6Entries_full_prowessCount_eq (needStaticsTs : Bool) (trackKw isOnBf : Bool)
    (oObjTs : Unit → Nat × Nat) (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, (finalize s).prowessCount = KeywordAbility.prowessCount (finalize s).kw)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State) :
    let res := runLayer6Entries needStaticsTs .full trackKw isOnBf oObjTs mkResolveTs entryApplies
      finalize pending initState
    res.prowessCount = KeywordAbility.prowessCount res.kw := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact hfin initState
  · split
    · split
      · exact hfin _
      · exact hfin initState
    · exact hfin _

/-- CR 613.1f / 702.108a–b: For every non-LKI object `o`, full Layer-6 evaluation (`evalLayer6Aux`
with `mode = .full`) synchronizes its `prowessCount` field with the exact `KeywordAbility.prowessCount`
of its evaluated `.kw` array. -/
theorem evalLayer6Aux_full_prowessCount_eq_kw_of_nonLki (g : Game) (needStaticsTs : Bool)
    (fuel : Nat) (o : GameObject) (hlki : o.isLkiSnapshot = false) :
    (evalLayer6Aux g needStaticsTs .full fuel o).prowessCount =
      KeywordAbility.prowessCount (evalLayer6Aux g needStaticsTs .full fuel o).kw := by
  have hstep : ∀ evalPeer?,
      (evalLayer6Step g needStaticsTs .full evalPeer? o).prowessCount =
        KeywordAbility.prowessCount (evalLayer6Step g needStaticsTs .full evalPeer? o).kw := by
    intro evalPeer?
    unfold evalLayer6Step
    simp only [hlki, Bool.false_eq_true, ↓reduceIte]
    unfold evalLayer6FromPrepared
    exact runLayer6Entries_full_prowessCount_eq needStaticsTs _ _ _ _ _ _
      (fun s => finalizeLayer6State_full_prowessCount_eq g _ o _ _ _ _ s) _ _
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 613.1f / 702.108a–b: For every non-LKI object `o`, `(g.evalLayer6Fast o).prowessCount`
equals `KeywordAbility.prowessCount (g.evalLayer6Fast o).kw`. -/
theorem evalLayer6Fast_prowessCount_eq_kw_of_nonLki (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) :
    (g.evalLayer6Fast o).prowessCount = KeywordAbility.prowessCount (g.evalLayer6Fast o).kw :=
  evalLayer6Aux_full_prowessCount_eq_kw_of_nonLki g false 2 o hlki

/-- CR 613.1f / 702.108a–b: For every non-LKI object `o`, `(g.evalLayer6 o).prowessCount` equals
`KeywordAbility.prowessCount (g.evalLayer6 o).kw`. -/
theorem evalLayer6_prowessCount_eq_kw_of_nonLki (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) :
    (g.evalLayer6 o).prowessCount = KeywordAbility.prowessCount (g.evalLayer6 o).kw :=
  evalLayer6Aux_full_prowessCount_eq_kw_of_nonLki g true 2 o hlki

/-- CR 613.1f / 702.108a: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasProwess`. -/
theorem evalLayer6Fast_hasProwess_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasProwess (g.evalLayer6Fast o).kw =
      KeywordAbility.hasProwess (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasProwess (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.108b: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.prowessCount`
over `.kw`. -/
theorem evalLayer6Fast_prowessCount_kw_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.prowessCount (g.evalLayer6Fast o).kw =
      KeywordAbility.prowessCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.prowessCount (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.108b: `evalLayer6Fast` and `evalLayer6` agree on their `.prowessCount` field. -/
theorem evalLayer6Fast_prowessCount_field_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).prowessCount = (g.evalLayer6 o).prowessCount :=
  g.evalLayer6Fast_prowessCount o

/-- CR 113.6 / 702.26b / 702.108a: Any non-LKI object not phased in on the battlefield (whether in
hand, library, graveyard, exile, stack, command, ante, outside, or phased out on the battlefield)
emits zero `prowessTriggers`. -/
theorem prowessTriggers_nonBattlefield_nonLki (g : Game) (o : GameObject)
    (hnonBf : o.isOnBattlefield = false) (hlki : o.isLkiSnapshot = false) :
    g.prowessTriggers o = #[] := by
  unfold Game.prowessTriggers
  simp [hnonBf, hlki]

/-- CR 702.26b / 702.108a: A phased-out non-LKI permanent emits zero `prowessTriggers`. -/
theorem prowessTriggers_phasedOut_nonLki (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) (hlki : o.isLkiSnapshot = false) :
    g.prowessTriggers o = #[] := by
  apply prowessTriggers_nonBattlefield_nonLki g o _ hlki
  unfold GameObject.isOnBattlefield
  simp [hph]

/-- CR 113.6 / 702.108a: A non-LKI object in any non-battlefield zone emits zero `prowessTriggers`. -/
theorem prowessTriggers_of_zone_ne_battlefield (g : Game) (o : GameObject)
    (hz : o.zone ≠ .battlefield) (hlki : o.isLkiSnapshot = false) :
    g.prowessTriggers o = #[] := by
  apply prowessTriggers_nonBattlefield_nonLki g o _ hlki
  unfold GameObject.isOnBattlefield
  have hbeq : (o.zone == Zone.battlefield) = false := by
    cases h : o.zone with
    | battlefield => exact absurd h hz
    | _ => rfl
  simp [hbeq]

/-- CR 702.108a–b / 613.1f: On any phased-in battlefield permanent (or LKI snapshot),
`Game.prowessTriggers g o` equals `Array.replicate (g.evalLayer6 o).prowessCount prowessTrigger`
— one separate `prowessTrigger` for each Layer-6 prowess instance, regardless of whether `o` is
currently a creature (CR 700.7). -/
theorem prowessTriggers_eq_replicate (g : Game) (o : GameObject)
    (hact : o.isOnBattlefield = true ∨ o.isLkiSnapshot = true) :
    g.prowessTriggers o =
      Array.replicate (g.evalLayer6 o).prowessCount KeywordAbility.prowessTrigger := by
  unfold Game.prowessTriggers
  have hcond : (!o.isOnBattlefield && !o.isLkiSnapshot) = false := by
    rcases hact with hbf | hlki
    · simp [hbf]
    · simp [hlki]
  rw [hcond, evalLayer6Fast_prowessCount_field_eq_evalLayer6]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hc : (g.evalLayer6 o).prowessCount with
  | zero => rfl
  | succ n => rfl

/-- CR 702.108a–b / 613.1f: Every entry in `Game.prowessTriggers g o` is identically
`KeywordAbility.prowessTrigger`. -/
theorem prowessTriggers_mem_eq (g : Game) (o : GameObject) {tr : TriggeredAbility}
    (hmem : tr ∈ g.prowessTriggers o) :
    tr = KeywordAbility.prowessTrigger := by
  by_cases hact : o.isOnBattlefield = true ∨ o.isLkiSnapshot = true
  · rw [prowessTriggers_eq_replicate g o hact] at hmem
    have hl : tr ∈ List.replicate (g.evalLayer6 o).prowessCount KeywordAbility.prowessTrigger := by
      simpa [Array.mem_toList_iff, Array.toList_replicate] using hmem
    exact List.eq_of_mem_replicate hl
  · have hbf : o.isOnBattlefield = false := by
      cases h : o.isOnBattlefield
      · rfl
      · exact absurd (Or.inl h) hact
    have hlki : o.isLkiSnapshot = false := by
      cases h : o.isLkiSnapshot
      · rfl
      · exact absurd (Or.inr h) hact
    rw [prowessTriggers_nonBattlefield_nonLki g o hbf hlki] at hmem
    exact nomatch hmem

/-- CR 702.108a–b / 613.1f: On any phased-in non-LKI battlefield permanent `o`,
`Game.prowessTriggers g o` contains exactly `KeywordAbility.prowessCount (g.evalLayer6 o).kw`
independent copies of `KeywordAbility.prowessTrigger`. -/
theorem prowessTriggers_battlefield_eq_replicate_kw (g : Game) (o : GameObject)
    (hbf : o.isOnBattlefield = true) (hlki : o.isLkiSnapshot = false) :
    g.prowessTriggers o =
      Array.replicate (KeywordAbility.prowessCount (g.evalLayer6 o).kw)
        KeywordAbility.prowessTrigger ∧
    (g.prowessTriggers o).size = KeywordAbility.prowessCount (g.evalLayer6 o).kw := by
  have hrep := prowessTriggers_eq_replicate g o (Or.inl hbf)
  rw [evalLayer6_prowessCount_eq_kw_of_nonLki g o hlki] at hrep
  exact ⟨hrep, by rw [hrep, Array.size_replicate]⟩

/-- CR 113.7a / 702.108a–b: On an LKI snapshot `o`, `Game.prowessTriggers g o` yields
`(o.lkiLayer6.map (·.prowessCount)).getD 0` copies of `KeywordAbility.prowessTrigger`. -/
theorem prowessTriggers_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.prowessTriggers o =
      Array.replicate ((o.lkiLayer6.map (·.prowessCount)).getD 0)
        KeywordAbility.prowessTrigger := by
  rw [prowessTriggers_eq_replicate g o (Or.inr hlki)]
  unfold evalLayer6 evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
  have hne : (Layer6Mode.full != Layer6Mode.full) = false := rfl
  simp [hlki, hne]

/-- CR 113.7a / 613.1f / 702.108a: `Game.snapshot g o` records the exact Layer-6 prowess presence
of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasProwess_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasProwess (g.snapshot o).keywords =
      KeywordAbility.hasProwess (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.108a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on prowess presence. -/
theorem snapshot_hasProwess_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasProwess (g.snapshot o).keywords =
      KeywordAbility.hasProwess (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasProwess_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.108b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on keyword-array `prowessCount`. -/
theorem snapshot_prowessCount_kw_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.prowessCount (g.snapshot o).keywords =
      KeywordAbility.prowessCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_prowessCount_kw_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.108b: For any battlefield permanent or LKI snapshot `o`,
`(g.snapshot o).prowessCount` equals `(g.evalLayer6 o).prowessCount`. -/
theorem snapshot_prowessCount_field_active (g : Game) (o : GameObject)
    (hact : o.isOnBattlefield = true ∨ o.isLkiSnapshot = true) :
    (g.snapshot o).prowessCount = (g.evalLayer6 o).prowessCount := by
  have hcond : (o.isOnBattlefield || o.isLkiSnapshot) = true := by
    rcases hact with h | h <;> simp [h]
  change (if (o.isOnBattlefield || o.isLkiSnapshot) = true then (g.evalLayer6Fast o).prowessCount else 0) = _
  rw [hcond]
  exact evalLayer6Fast_prowessCount_field_eq_evalLayer6 g o

/-- CR 113.6 / 702.26b / 702.108a: For any non-LKI object not phased in on the battlefield,
`(g.snapshot o).prowessCount = 0`. -/
theorem snapshot_prowessCount_field_inactive (g : Game) (o : GameObject)
    (hnonBf : o.isOnBattlefield = false) (hlki : o.isLkiSnapshot = false) :
    (g.snapshot o).prowessCount = 0 := by
  change (if (o.isOnBattlefield || o.isLkiSnapshot) = true then (g.evalLayer6Fast o).prowessCount else 0) = 0
  simp [hnonBf, hlki]

/-- CR 113.7a / 702.108a–b: Round-tripping a phased-in battlefield permanent through `Game.snapshot`
and `lkiEventObjectAsGameObject` preserves its exact `prowessTriggers` count and elements. -/
theorem prowessTriggers_lkiEventObjectAsGameObject_snapshot (g g' : Game) (o : GameObject)
    (hbf : o.isOnBattlefield = true) :
    g'.prowessTriggers (lkiEventObjectAsGameObject (g.snapshot o)) =
      g.prowessTriggers o := by
  rw [prowessTriggers_lkiSnapshot g' _ rfl]
  rw [prowessTriggers_eq_replicate g o (Or.inl hbf)]
  change Array.replicate (g.snapshot o).prowessCount KeywordAbility.prowessTrigger = _
  rw [snapshot_prowessCount_field_active g o (Or.inl hbf)]

/-- CR 613.1f / 702.108a: Any object with at least one Layer-6 prowess instance
(`(g.evalLayer6 o).prowessCount > 0`) does NOT satisfy `Game.objectHasNoAbilities`. -/
theorem objectHasNoAbilities_false_of_prowess (g : Game) (o : GameObject)
    (hpos : 0 < (g.evalLayer6 o).prowessCount) :
    g.objectHasNoAbilities o = false := by
  unfold objectHasNoAbilities
  dsimp only
  rw [evalLayer6Fast_prowessCount_field_eq_evalLayer6]
  have hne : ((g.evalLayer6 o).prowessCount == 0) = false :=
    beq_false_of_ne (Nat.ne_of_gt hpos)
  simp [hne]

end Game
end Mtg.Engine
