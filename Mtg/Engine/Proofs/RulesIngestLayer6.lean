import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.115 Ingest AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesIngestLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.115 (Ingest)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.115a** (AST, `MechanicKeyword.ingest` / `SimpleKeyword.mechanic .ingest` canonical
  Oracle name and parsing across lowercase/title/uppercase forms, `KeywordTag` matching and
  `hasTag` equivalence with `KeywordAbility.hasIngest`, exact `KeywordAbility.expand Keyword.ingest`
  producing the sole `"Whenever this creature deals combat damage to a player, that player exiles
  the top card of their library."` triggered ability `ingestTrigger` with zero static, activated,
  special-action, additional-cost, alternative-cost, or spell-instruction expansions,
  `usesLookBack = false` and `isAttackTrigger = false` per CR 508.3a / 603.10,
  `grouping = .perPlayerInBatch` per CR 510.2 / 603.2c, `activeZones = #[.battlefield]` per
  CR 113.6, `interveningIf? = none` per CR 603.4, `effect.targets = .none` per CR 115.10a,
  `limit = .unlimited`, `isManaAbility = false` per CR 605.1b, `isManaSpentCastScry = false`,
  Layer-3 text-change invariance across `Keyword.ingest`, `hasIngest`, and `ingestCount` plus
  empty text-change invariance on `ingestTrigger` per CR 612.1 / 612.2 / 613.1c, and
  `EventObject` / `staticLkiHasKeyword` / `viewHasKeywordWith` LKI consistency)
- **CR 702.115b** (cumulative multiplicity of multiple ingest instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` retaining every `Keyword.ingest` instance additively
  rather than deduplicating, `KeywordAbility.ingestCount` exact additivity across `add`, `merge`,
  `mergeAll`, and `Array.replicate`, `KeywordAbility.expandAll` emitting one `ingestTrigger` per
  `Keyword.ingest` instance, and exact `expandedKeywordTriggers` bijection with
  `KeywordAbility.ingestCount` across arbitrary keyword arrays)
- **CR 122.1b** (absence of ingest keyword counters: `CounterKind.grantedKeyword?_ne_ingest`,
  `keywordCounterAbilities_hasIngest_false`, and `keywordCounterAbilities_ingestCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.115a–b / 708.2a**
  (CR 113.6 / 702.115a battlefield-only default in `keywordFunctionsInZone`—consulted by
  `extractNonBattlefieldSelfL6` for off-battlefield `Max speed —` self-grants under
  CR 702.178b / 113.6c—, `resolveProtectionKeywords`,
  `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState` face-down/stripped masking and
  face-up multiplicity preservation, `applyLayer6Removal` across `.all`, `.loseIndestructible`, and
  selective `.loseKeywords`, `applyLayer6Entry` cumulative addition, `finalizeLayer6State` CR 101.2
  `cantHaveKeywords` suppression and `.full`-mode trigger preservation, `evalLayer6Fast` vs.
  `evalLayer6` agreement on keywords, ingest count, and triggered abilities, and `Game.snapshot` /
  `lkiEventObjectAsGameObject` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesIngest`, which adds CR 702.115a–b combat-damage trigger
matching, stack binding, resolution-time top-of-library evaluation, `execMoveZone` / `moveOneObject`
exile dispatch, zone-move reducer semantics, cumulative multi-instance folding, and CR 704.5b
empty-library non-loss proofs.
-/

namespace Mtg.Engine

namespace KeywordAbility

/-- The CR 702.115a triggered ability expanded from `Ingest`:
`"Whenever this creature deals combat damage to a player, that player exiles the top card of their
library."` -/
def ingestTrigger : TriggeredAbility :=
  { word := .whenever
    pattern := .damageDealt (.sameAs .this) (.player .any) (combatOnly := true)
    grouping := .perPlayerInBatch
    effect := {
      body := .moveZone (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) .exile .exile {} } }

/-- Number of `Ingest` instances in `ks` (CR 702.115b cumulative multiplicity). -/
def ingestCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countSimple ks (.mechanic .ingest)

/-- Recognizer matching exclusively `KeywordAbility.ingestTrigger` (used to establish an exact
bijection between `Keyword.ingest` instances and expanded ingest triggers across arbitrary
keyword arrays). -/
def isIngestTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .whenever,
    .damageDealt (.sameAs .this) (.player ⟨.anyPlayer, .any⟩) true false false none none,
    .perPlayerInBatch, none, [.battlefield], .unlimited, [], [],
    .moveZone (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) .exile .exile mods =>
    mods == {}
  | _, _, _, _, _, _, _, _, _ => false

theorem isIngestTrigger_ingestTrigger :
    isIngestTrigger ingestTrigger = true := rfl

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Ingest` keyword ability in Layer 6 (CR 702.115a). -/
def hasIngest (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .ingest)

/-- Number of `Ingest` instances currently on `o` in Layer 6 keywords (CR 702.115b). -/
def ingestCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.ingestCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `Keyword.ingest` -/

private theorem list_countSimple_ingest_filter_eq (p : KeywordAbility → Bool)
    (xs : List KeywordAbility) (init : Nat) :
    (xs.filter p).foldl (fun n k => if k == Keyword.ingest then n + 1 else n) init =
      if p Keyword.ingest then
        xs.foldl (fun n k => if k == Keyword.ingest then n + 1 else n) init
      else init := by
  induction xs generalizing init with
  | nil =>
    cases p Keyword.ingest <;> rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k with
    | true =>
      by_cases hk : k = Keyword.ingest
      · subst hk
        have hbeq : (Keyword.ingest == Keyword.ingest) = true :=
          (keyword_beq_simple_iff Keyword.ingest (.mechanic .ingest)).mpr rfl
        simp only [List.foldl_cons, hp, hbeq, ↓reduceIte]
        have h := ih (init + 1)
        simpa [hp] using h
      · have hbeq : (k == Keyword.ingest) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .ingest)).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init
    | false =>
      by_cases hk : k = Keyword.ingest
      · subst hk
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        have h := ih init
        simpa [hp] using h
      · have hbeq : (k == Keyword.ingest) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .ingest)).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init

private theorem array_filter_ingestCount_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.ingestCount (ks.filter p) =
      if p Keyword.ingest then KeywordAbility.ingestCount ks else 0 := by
  unfold KeywordAbility.ingestCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_filter, ← Array.foldl_toList]
  exact list_countSimple_ingest_filter_eq p ks.toList 0

private theorem foldl_ingestCount_add_init (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.ingest then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.ingest then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    cases h : (k == Keyword.ingest) with
    | true =>
      simp only [List.foldl_cons, h, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    | false =>
      simp only [List.foldl_cons, h, Bool.false_eq_true, ↓reduceIte]
      exact ih init

/-! ### 1. CR 702.115a — AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer-3 Invariance -/

namespace MechanicKeyword

/-- CR 702.115a: Canonical Oracle text name of `MechanicKeyword.ingest`. -/
theorem ingest_oracleName : MechanicKeyword.ingest.oracleName = "ingest" := rfl

/-- CR 702.115a: `MechanicKeyword.ingest` belongs to `MechanicKeyword.all`. -/
theorem ingest_mem_all : MechanicKeyword.ingest ∈ MechanicKeyword.all :=
  MechanicKeyword.mem_all .ingest

/-- CR 702.115a: `MechanicKeyword.ofName?` parses `"ingest"` to `some .ingest`. -/
theorem ingest_ofName? : MechanicKeyword.ofName? "ingest" = some .ingest := rfl

/-- CR 702.115b: Multiple instances of ingest on the same creature trigger separately
(`MechanicKeyword.isCumulative = true`). -/
theorem ingest_isCumulative : MechanicKeyword.ingest.isCumulative = true := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.115a: Canonical Oracle text name of `SimpleKeyword.mechanic .ingest`. -/
theorem ingest_oracleName : (SimpleKeyword.mechanic .ingest).oracleName = "ingest" := rfl

/-- CR 702.115a: `SimpleKeyword.mechanic .ingest` belongs to `SimpleKeyword.all`. -/
theorem ingest_mem_all : SimpleKeyword.mechanic .ingest ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all (.mechanic .ingest)

/-- CR 702.115a: `SimpleKeyword.ofName?` parses `"ingest"` to `some (.mechanic .ingest)`. -/
theorem ingest_ofName? : SimpleKeyword.ofName? "ingest" = some (.mechanic .ingest) := by
  unfold SimpleKeyword.ofName?
  have htr : "ingest".trimAscii.copy = "ingest" :=
    trimAscii_copy_eq_self_of_no_ws "ingest" (by decide)
  have hlow : "ingest".map Char.toLower = "ingest" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.115a: `SimpleKeyword.ofName?` parses title-case `"Ingest"` to
`some (.mechanic .ingest)`. -/
theorem ingest_ofName?_title :
    SimpleKeyword.ofName? "Ingest" = some (.mechanic .ingest) := by
  unfold SimpleKeyword.ofName?
  have htr : "Ingest".trimAscii.copy = "Ingest" :=
    trimAscii_copy_eq_self_of_no_ws "Ingest" (by decide)
  have hlow : "Ingest".map Char.toLower = "ingest" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.115a: `SimpleKeyword.ofName?` parses uppercase `"INGEST"` to
`some (.mechanic .ingest)`. -/
theorem ingest_ofName?_upper :
    SimpleKeyword.ofName? "INGEST" = some (.mechanic .ingest) := by
  unfold SimpleKeyword.ofName?
  have htr : "INGEST".trimAscii.copy = "INGEST" :=
    trimAscii_copy_eq_self_of_no_ws "INGEST" (by decide)
  have hlow : "INGEST".map Char.toLower = "ingest" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.115b: Multiple instances of ingest on the same creature trigger separately
(`SimpleKeyword.isCumulative = true`). -/
theorem ingest_isCumulative : (SimpleKeyword.mechanic .ingest).isCumulative = true := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.1 / 612.2 / 613.1c / 702.115a: Layer-3 text-changing effects leave `Keyword.ingest`
unchanged. -/
theorem applyTextChanges_ingest (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.ingest = Keyword.ingest :=
  applyTextChanges_simple (.mechanic .ingest) tcs

/-- CR 612.2 / 613.1c / 702.115a: Empty Layer-3 text-change list leaves `ingestTrigger`
unchanged. -/
theorem applyTextChanges_empty_ingestTrigger :
    HasTextChange.applyTextChanges (#[] : Array TextChange) KeywordAbility.ingestTrigger =
      KeywordAbility.ingestTrigger := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.115b: `Keyword.ingest` is cumulative (`isCumulative = true`). -/
theorem ingest_isCumulative : Keyword.ingest.isCumulative = true := rfl

/-- CR 702.115a: `KeywordAbility.ofSimpleName?` parses lowercase `"ingest"` to
`some Keyword.ingest`. -/
theorem ofSimpleName?_ingest :
    KeywordAbility.ofSimpleName? "ingest" = some Keyword.ingest := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "ingest".trimAscii.copy = "ingest" :=
    trimAscii_copy_eq_self_of_no_ws "ingest" (by decide)
  have hlow : "ingest".map Char.toLower = "ingest" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.ingest_ofName?]
  rfl

/-- CR 702.115a: `KeywordAbility.ofSimpleName?` parses title-case `"Ingest"` to
`some Keyword.ingest`. -/
theorem ofSimpleName?_ingest_title :
    KeywordAbility.ofSimpleName? "Ingest" = some Keyword.ingest := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Ingest".trimAscii.copy = "Ingest" :=
    trimAscii_copy_eq_self_of_no_ws "Ingest" (by decide)
  have hlow : "Ingest".map Char.toLower = "ingest" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.ingest_ofName?]
  rfl

/-- CR 702.115a: `KeywordAbility.ofSimpleName?` parses uppercase `"INGEST"` to
`some Keyword.ingest`. -/
theorem ofSimpleName?_ingest_upper :
    KeywordAbility.ofSimpleName? "INGEST" = some Keyword.ingest := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "INGEST".trimAscii.copy = "INGEST" :=
    trimAscii_copy_eq_self_of_no_ws "INGEST" (by decide)
  have hlow : "INGEST".map Char.toLower = "ingest" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.ingest_ofName?]
  rfl

/-- CR 702.115a: `Keyword.ingest` matches `KeywordTag.simple (.mechanic .ingest)`. -/
theorem matchesTag_ingest :
    Keyword.ingest.matchesTag (.simple (.mechanic .ingest)) = true := rfl

/-- CR 702.115a: `Keyword.ingest` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .ingest`. -/
theorem matchesTag_ingest_simple_iff (sk : SimpleKeyword) :
    Keyword.ingest.matchesTag (.simple sk) = true ↔ sk = .mechanic .ingest :=
  matchesTag_simple_simple_iff (.mechanic .ingest) sk

/-- CR 702.115a: `Keyword.ingest` never matches any parameterized keyword tag. -/
theorem matchesTag_ingest_param (pt : ParamKeywordTag) :
    Keyword.ingest.matchesTag (.param pt) = false :=
  matchesTag_simple_param (.mechanic .ingest) (by decide) pt

/-- CR 702.115a: A `KeywordAbility` matches `KeywordTag.simple (.mechanic .ingest)` if and only if
it is `Keyword.ingest`. -/
theorem matchesTag_eq_simple_ingest_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .ingest)) = true ↔ kw = Keyword.ingest := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .ingest) = true ↔
      KeywordAbility.simple sk = Keyword.ingest
    rw [simpleKeyword_beq_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.115a: `KeywordAbility.hasTag ks (.simple (.mechanic .ingest))` agrees identically with
`KeywordAbility.hasIngest ks`. -/
theorem hasTag_ingest_eq_hasIngest (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .ingest)) = KeywordAbility.hasIngest ks := by
  apply Bool.eq_iff_iff.mpr
  unfold KeywordAbility.hasTag KeywordAbility.hasIngest
  rw [← Array.any_toList, List.any_eq_true, hasSimple_iff_mem]
  constructor
  · rintro ⟨k, hk, hm⟩
    rw [(matchesTag_eq_simple_ingest_iff k).mp hm] at hk
    exact Array.mem_toList_iff.mp hk
  · intro hmem
    exact ⟨Keyword.ingest, Array.mem_toList_iff.mpr hmem,
      (matchesTag_eq_simple_ingest_iff Keyword.ingest).mpr rfl⟩

/-- CR 702.115a: `KeywordAbility.expand Keyword.ingest` expands purely to the sole
`"Whenever this creature deals combat damage to a player, that player exiles the top card of their
library."` triggered ability `ingestTrigger`, with zero static, activated, special-action,
additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_ingest :
    KeywordAbility.expand Keyword.ingest =
      { triggeredAbilities := #[KeywordAbility.ingestTrigger] } := rfl

/-- CR 702.115a: Component projection of `KeywordAbility.expand Keyword.ingest`. -/
theorem expand_ingest_components :
    (KeywordAbility.expand Keyword.ingest).triggeredAbilities = #[KeywordAbility.ingestTrigger] ∧
    (KeywordAbility.expand Keyword.ingest).staticAbilities = #[] ∧
    (KeywordAbility.expand Keyword.ingest).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.ingest).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.ingest).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.ingest).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.ingest).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.115a / 113.6 / 115.10a / 508.3a / 510.2 / 603.2c / 603.4 / 603.10 / 605.1b: Exact
structural fields of `KeywordAbility.ingestTrigger` — `.whenever`,
`.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)`, non-look-back, non-attack
trigger, `.perPlayerInBatch` grouping, no intervening-if, battlefield-only `activeZones`,
`.unlimited` per-turn limit, not a mana ability, not a mana-spent-cast scry trigger, untargeted
(`TargetSpec.none`), and exiling the top 1 card of the damaged player's library face up
(`.moveZone (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) .exile .exile {}`). -/
theorem ingestTrigger_fields :
    ingestTrigger.word = .whenever ∧
    ingestTrigger.pattern =
      .damageDealt (.sameAs .this) (.player .any) (combatOnly := true) ∧
    ingestTrigger.pattern.usesLookBack = false ∧
    ingestTrigger.pattern.isAttackTrigger = false ∧
    ingestTrigger.grouping = .perPlayerInBatch ∧
    ingestTrigger.interveningIf? = none ∧
    ingestTrigger.activeZones = #[.battlefield] ∧
    ingestTrigger.limit = .unlimited ∧
    ingestTrigger.isManaAbility = false ∧
    ingestTrigger.isManaSpentCastScry = false ∧
    ingestTrigger.effect.targets = .none ∧
    ingestTrigger.effect.body =
      .moveZone (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) .exile .exile {} := by
  have hmana : ingestTrigger.isManaAbility = false := by
    simp [ingestTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl, rfl, rfl⟩

/-- CR 612.2 / 613.1c / 702.115a: Layer-3 text-changing effects neither add nor remove ingest
from any keyword array. -/
theorem hasIngest_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasIngest (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasIngest ks :=
  hasSimple_applyTextChanges (.mechanic .ingest) tcs ks

/-- CR 612.2 / 613.1c / 702.115a–b: Layer-3 text-changing effects preserve the exact number of
ingest instances in any keyword array. -/
theorem ingestCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.ingestCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.ingestCount ks :=
  countSimple_applyTextChanges (.mechanic .ingest) tcs ks

/-! ### 2. CR 702.115b — Cumulativity & Multiplicity Preservation -/

/-- `KeywordAbility.ingestCount ks` is definitionally
`KeywordAbility.countSimple ks (.mechanic .ingest)`. -/
theorem ingestCount_eq_countSimple (ks : Array KeywordAbility) :
    KeywordAbility.ingestCount ks = KeywordAbility.countSimple ks (.mechanic .ingest) := rfl

/-- `KeywordAbility.hasIngest ks = true` if and only if `Keyword.ingest ∈ ks`. -/
theorem hasIngest_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasIngest ks = true ↔ Keyword.ingest ∈ ks :=
  hasSimple_iff_mem (.mechanic .ingest) ks

/-- `0 < KeywordAbility.ingestCount ks` if and only if `KeywordAbility.hasIngest ks = true`. -/
theorem ingestCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.ingestCount ks ↔ KeywordAbility.hasIngest ks = true :=
  countSimple_pos_iff (.mechanic .ingest) ks

/-- `KeywordAbility.ingestCount ks = 0` if and only if `KeywordAbility.hasIngest ks = false`. -/
theorem ingestCount_eq_zero_iff (ks : Array KeywordAbility) :
    KeywordAbility.ingestCount ks = 0 ↔ KeywordAbility.hasIngest ks = false := by
  constructor
  · intro h
    cases hhas : KeywordAbility.hasIngest ks with
    | false => rfl
    | true =>
      have hpos := (ingestCount_pos_iff ks).mpr hhas
      omega
  · exact countSimple_eq_zero_of_not_hasSimple (.mechanic .ingest)

/-- CR 702.115b: Adding `Keyword.ingest` always appends a new instance (never deduplicating). -/
theorem add_ingest (ks : Array KeywordAbility) :
    KeywordAbility.add ks Keyword.ingest = ks.push Keyword.ingest := rfl

/-- CR 702.115b: Adding `Keyword.ingest` increments `ingestCount` by exactly `1`, even when
`ks` already contains one or more ingest instances. -/
theorem ingestCount_add_ingest (ks : Array KeywordAbility) :
    KeywordAbility.ingestCount (KeywordAbility.add ks Keyword.ingest) =
      KeywordAbility.ingestCount ks + 1 := by
  rw [add_ingest, ingestCount_eq_countSimple, countSimple_push]
  rfl

/-- CR 702.115b: `KeywordAbility.add ks k` increases `ingestCount` by `1` when
`k = Keyword.ingest` and leaves `ingestCount` unchanged for every other keyword `k`. -/
theorem ingestCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.ingestCount (KeywordAbility.add ks k) =
      KeywordAbility.ingestCount ks + (if k == Keyword.ingest then 1 else 0) := by
  by_cases hk : k = Keyword.ingest
  · subst hk
    rw [ingestCount_add_ingest]
    rfl
  · have hbeq : (k == KeywordAbility.simple (.mechanic .ingest)) = false :=
      Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .ingest)).mp h)
    have hbeq' : (k == Keyword.ingest) = false := hbeq
    rw [hbeq']
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    unfold KeywordAbility.add
    split
    · rw [ingestCount_eq_countSimple, countSimple_push, hbeq]
      rfl
    · rfl

/-- CR 702.115b: Merging two ingest arrays retains both instances rather than deduplicating. -/
theorem merge_ingest_preserves_multiplicity :
    KeywordAbility.merge #[Keyword.ingest] #[Keyword.ingest] =
      #[Keyword.ingest, Keyword.ingest] := rfl

/-- CR 702.115b: `KeywordAbility.merge` sums `ingestCount` additively across both arrays. -/
theorem ingestCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.ingestCount (KeywordAbility.merge a b) =
      KeywordAbility.ingestCount a + KeywordAbility.ingestCount b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  have h : ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.ingestCount (xs.foldl KeywordAbility.add acc) =
        KeywordAbility.ingestCount acc +
          xs.foldl (fun n k => if k == Keyword.ingest then n + 1 else n) 0 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.add acc k), ingestCount_add]
      rw [foldl_ingestCount_add_init rest (if k == Keyword.ingest then 1 else 0)]
      cases (k == Keyword.ingest) <;> simp <;> omega
  have h0 := h b.toList a
  rw [h0]
  unfold KeywordAbility.ingestCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  rfl

/-- CR 702.115a: `KeywordAbility.merge a b` has ingest if and only if `a` or `b` has ingest. -/
theorem merge_hasIngest_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasIngest (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasIngest a = true ∨ KeywordAbility.hasIngest b = true :=
  merge_hasSimple_iff (.mechanic .ingest) a b

/-- CR 702.115b: `KeywordAbility.mergeAll` sums `ingestCount` additively across all arrays. -/
theorem ingestCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.ingestCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.ingestCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have h : ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.ingestCount (xss.foldl KeywordAbility.merge acc) =
        xss.foldl (fun n ks => n + KeywordAbility.ingestCount ks)
          (KeywordAbility.ingestCount acc) := by
    intro xss
    induction xss with
    | nil => intro acc; rfl
    | cons ks rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.merge acc ks), ingestCount_merge]
  exact h kss.toList #[]

/-- CR 702.115a: `KeywordAbility.mergeAll kss` has ingest if and only if at least one member
array has ingest. -/
theorem mergeAll_hasIngest_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasIngest (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasIngest ks = true :=
  mergeAll_hasSimple_iff (.mechanic .ingest) kss

/-- CR 702.115b: `Array.replicate k Keyword.ingest` has exact `ingestCount = k`. -/
theorem ingestCount_replicate (k : Nat) :
    KeywordAbility.ingestCount (Array.replicate k Keyword.ingest) = k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hrep : Array.replicate (n + 1) Keyword.ingest =
        (Array.replicate n Keyword.ingest).push Keyword.ingest := by
      apply Array.ext'
      simp [List.replicate_succ']
    rw [hrep, ingestCount_eq_countSimple, countSimple_push]
    change KeywordAbility.ingestCount (Array.replicate n Keyword.ingest) + 1 = n + 1
    rw [ih]

/-- CR 702.115a–b: `KeywordAbility.expandAll` on `k` ingest instances produces exactly `k`
independent copies of `ingestTrigger` and zero non-trigger components. -/
theorem expandAll_ingest_replicate (k : Nat) :
    KeywordAbility.expandAll (Array.replicate k Keyword.ingest) =
      { triggeredAbilities := Array.replicate k KeywordAbility.ingestTrigger } := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_replicate, List.map_replicate]
  suffices ∀ (n : Nat) (acc : ExpandedKeyword),
      (List.replicate n (KeywordAbility.expand Keyword.ingest)).foldl ExpandedKeyword.merge acc =
        { acc with triggeredAbilities :=
            acc.triggeredAbilities ++ Array.replicate n KeywordAbility.ingestTrigger } by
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
        ExpandedKeyword.merge acc (KeywordAbility.expand Keyword.ingest) =
          { acc with triggeredAbilities := acc.triggeredAbilities ++ #[KeywordAbility.ingestTrigger] } := by
      simp [ExpandedKeyword.merge, expand_ingest]
    rw [hstep]
    congr 1
    apply Array.ext'
    simp [List.replicate_succ]

end KeywordAbility

namespace EventObject

/-- CR 113.7a / 702.115a: `EventObject.hasSimpleKeyword (.mechanic .ingest)` agrees with
`KeywordAbility.hasIngest eo.keywords`. -/
theorem hasSimpleKeyword_ingest_eq_hasIngest (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .ingest) = KeywordAbility.hasIngest eo.keywords := rfl

/-- CR 113.7a / 702.115a: `EventObject.hasSimpleKeyword (.mechanic .ingest)` holds if and only if
`Keyword.ingest ∈ eo.keywords`. -/
theorem hasSimpleKeyword_ingest_iff (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .ingest) = true ↔ Keyword.ingest ∈ eo.keywords :=
  KeywordAbility.hasIngest_iff_mem eo.keywords

end EventObject

namespace Game

/-- CR 113.7a / 702.115a: `staticLkiHasKeyword` for the ingest keyword tag checks
`KeywordAbility.hasIngest target.printed.keywords`. -/
theorem staticLkiHasKeyword_ingest (target : GameObject) :
    staticLkiHasKeyword target (.simple (.mechanic .ingest)) =
      KeywordAbility.hasIngest target.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_ingest_eq_hasIngest]
  cases KeywordAbility.hasIngest target.printed.keywords <;> rfl

end Game

namespace EvalExpr

/-- CR 113.7a / 702.115a: `viewHasKeywordWith` on an LKI `EventObject` checks
`KeywordAbility.hasIngest eo.keywords`. -/
theorem viewHasKeywordWith_lki_ingest (ops : CharacteristicOps) (st : Game) (eo : EventObject) :
    viewHasKeywordWith ops st (.lki eo) (.simple (.mechanic .ingest)) =
      KeywordAbility.hasIngest eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_ingest_eq_hasIngest]
  cases KeywordAbility.hasIngest eo.keywords <;> rfl

/-- CR 113.7a / 702.115a: `viewHasKeywordWith` on a live LKI-snapshot `GameObject` checks
`KeywordAbility.hasIngest o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_ingest (ops : CharacteristicOps) (st : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops st (.live o) (.simple (.mechanic .ingest)) =
      KeywordAbility.hasIngest o.printed.keywords := by
  unfold viewHasKeywordWith
  simp only [hlki, ↓reduceIte]
  exact Game.staticLkiHasKeyword_ingest o

end EvalExpr

/-! ### 3. CR 122.1b — Absence of Ingest Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants ingest (ingest is not in the CR 122.1b list of
keyword counters). -/
theorem grantedKeyword?_ne_ingest (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.ingest :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.ingest rfl

end CounterKind

namespace Game

/-- CR 122.1b: Keyword counters on an object never grant ingest. -/
theorem keywordCounterAbilities_hasIngest_false (o : GameObject) :
    KeywordAbility.hasIngest (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .ingest)
    CounterKind.grantedKeyword?_ne_ingest o

/-- CR 122.1b: Keyword counters contribute `0` ingest instances. -/
theorem keywordCounterAbilities_ingestCount_zero (o : GameObject) :
    KeywordAbility.ingestCount (keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .ingest)
    CounterKind.grantedKeyword?_ne_ingest o

/-! ### 4. CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.115a–b / 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot -/

/-- CR 113.6 / CR 702.115a: Because ingest does not state which zones it functions in,
`keywordFunctionsInZone` applies the CR 113.6 default and classifies `Keyword.ingest` as
battlefield-only (consulted by `extractNonBattlefieldSelfL6` for off-battlefield `Max speed —`
self-grants under CR 702.178b / 113.6c). -/
theorem keywordFunctionsInZone_ingest (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.ingest = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.115a: `expandedKeywordTriggers` expands a single `Ingest` instance into its
`KeywordAbility.expand` combat-damage triggered ability. -/
theorem expandedKeywordTriggers_ingest_singleton :
    expandedKeywordTriggers #[Keyword.ingest] =
      (KeywordAbility.expand Keyword.ingest).triggeredAbilities := rfl

/-- CR 702.115b: `expandedKeywordTriggers` preserves multiplicity for multiple `Ingest`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_ingest_pair :
    expandedKeywordTriggers #[Keyword.ingest, Keyword.ingest] =
      (KeywordAbility.expand Keyword.ingest).triggeredAbilities ++
        (KeywordAbility.expand Keyword.ingest).triggeredAbilities := rfl

/-- `expandedKeywordTriggers` distributes over array concatenation (`a ++ b`). -/
theorem expandedKeywordTriggers_append_ing (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b :=
  expandedKeywordTriggers_append_shared a b

/-- CR 702.115a–b: Pushing `Keyword.ingest` onto `ks` appends `ingestTrigger` onto
`expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_push_ingest (ks : Array KeywordAbility) :
    expandedKeywordTriggers (ks.push Keyword.ingest) =
      (expandedKeywordTriggers ks).push KeywordAbility.ingestTrigger := by
  rw [Array.push_eq_append, expandedKeywordTriggers_append_ing,
    expandedKeywordTriggers_ingest_singleton, KeywordAbility.expand_ingest]
  rfl

/-- CR 702.115b: `expandedKeywordTriggers` on `k` instances of `Keyword.ingest` produces exactly
`k` copies of `ingestTrigger`. -/
theorem expandedKeywordTriggers_ingest_replicate (k : Nat) :
    expandedKeywordTriggers (Array.replicate k Keyword.ingest) =
      Array.replicate k KeywordAbility.ingestTrigger := by
  induction k with
  | zero => exact expandedKeywordTriggers_empty
  | succ m ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_ingest, ih, Array.replicate_succ]

private theorem expandKwTrigStep_filter_nonIngest_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.ingest) :
    (expandKwTrigStep #[] k).filter KeywordAbility.isIngestTrigger = #[] := by
  rcases expandKwTrigStep_eq_or #[] k with h0 | h1
  · rw [h0]; rfl
  · rw [h1, Array.empty_append]
    cases k with
    | simple sk =>
      cases sk with
      | mechanic mk =>
        cases mk with
        | ingest => exact absurd rfl hnon
        | _ => rfl
      | playtest pk => cases pk <;> rfl
      | _ => rfl
    | playtest pk => cases pk <;> rfl
    | counted ck _ => cases ck <;> rfl
    | mayhem cost =>
      have hno : expandKwTrigStep #[] (.mayhem cost) = #[] := rfl
      rw [hno, Array.empty_append] at h1
      rw [← h1]; rfl
    | _ => rfl

/-- CR 702.115a–b: Across ANY keyword array `ks` (containing Ingest alongside arbitrary other
keywords), filtering `expandedKeywordTriggers ks` by `isIngestTrigger` yields exactly
`Array.replicate (KeywordAbility.ingestCount ks) KeywordAbility.ingestTrigger` — proving an
exact multiplicity-preserving bijection with zero spurious ingest triggers from other keywords. -/
theorem expandedKeywordTriggers_filter_isIngestTrigger (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filter KeywordAbility.isIngestTrigger =
      Array.replicate (KeywordAbility.ingestCount ks) KeywordAbility.ingestTrigger :=
  expandedKeywordTriggers_filter_of_singleton (.mechanic .ingest)
    KeywordAbility.ingestTrigger KeywordAbility.isIngestTrigger rfl
    KeywordAbility.isIngestTrigger_ingestTrigger expandKwTrigStep_filter_nonIngest_empty ks

/-- CR 702.115a: If `Keyword.ingest ∈ ks`, then
`KeywordAbility.ingestTrigger ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_ingest_of_mem {ks : Array KeywordAbility}
    (hmem : Keyword.ingest ∈ ks) :
    KeywordAbility.ingestTrigger ∈ expandedKeywordTriggers ks := by
  have hpos : 0 < KeywordAbility.ingestCount ks :=
    (KeywordAbility.ingestCount_pos_iff ks).mpr ((KeywordAbility.hasIngest_iff_mem ks).mpr hmem)
  have hmemRep : KeywordAbility.ingestTrigger ∈
      Array.replicate (KeywordAbility.ingestCount ks) KeywordAbility.ingestTrigger := by
    rw [← Array.mem_toList_iff, Array.toList_replicate, List.mem_replicate]
    exact ⟨Nat.ne_of_gt hpos, rfl⟩
  rw [← expandedKeywordTriggers_filter_isIngestTrigger] at hmemRep
  exact (Array.mem_filter.mp hmemRep).1

/-- CR 613.1f / 702.115a: Resolving dynamic protection placeholders neither adds nor removes
ingest. -/
theorem resolveProtectionKeywords_hasIngest (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.hasIngest (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.hasIngest ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .ingest) src ks isLki

/-- CR 613.1f / 702.115b: Resolving dynamic protection placeholders preserves exact
`ingestCount`. -/
theorem resolveProtectionKeywords_ingestCount (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.ingestCount (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.ingestCount ks :=
  resolveProtectionKeywords_countSimple (.mechanic .ingest) src ks isLki

/-- CR 113.7a / 702.115a: `baseKeywordsWithCounters` on an LKI snapshot preserves its recorded
ingest presence. -/
theorem baseKeywordsWithCounters_lki_hasIngest (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasIngest (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasIngest o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .ingest) g o hlki

/-- CR 113.7a / 702.115b: `baseKeywordsWithCounters` on an LKI snapshot preserves its exact
`ingestCount`. -/
theorem baseKeywordsWithCounters_lki_ingestCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.ingestCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.ingestCount o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_ingestCount o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.115a: A face-down masked non-LKI permanent has no base ingest
(printed ingest is hidden face down, and no keyword counter grants ingest). -/
theorem baseKeywordsWithCounters_faceDown_hasIngest_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasIngest (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .ingest)
    CounterKind.grantedKeyword?_ne_ingest g o hlki hfd

/-- CR 708.2a / 122.1b / 702.115b: A face-down masked non-LKI permanent has base
`ingestCount = 0`. -/
theorem baseKeywordsWithCounters_faceDown_ingestCount_zero (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.ingestCount (g.baseKeywordsWithCounters o) = 0 :=
  (KeywordAbility.ingestCount_eq_zero_iff _).mpr
    (baseKeywordsWithCounters_faceDown_hasIngest_false g o hlki hfd)

/-- CR 613.1a,c / 122.1b / 702.115a: On a face-up non-LKI object, `baseKeywordsWithCounters` has
ingest if and only if its Layer-1 `baseCard` has ingest. -/
theorem baseKeywordsWithCounters_faceUp_hasIngest (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasIngest (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasIngest (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .ingest)
    CounterKind.grantedKeyword?_ne_ingest g o hlki hfd

/-- CR 613.1a,c / 122.1b / 702.115b: On a face-up non-LKI object, `baseKeywordsWithCounters` has
the exact `ingestCount` of its Layer-1 `baseCard`. -/
theorem baseKeywordsWithCounters_faceUp_ingestCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.ingestCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.ingestCount (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.ingestCount_merge, resolveProtectionKeywords_ingestCount,
    keywordCounterAbilities_ingestCount_zero, Nat.add_zero]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.ingestCount_applyTextChanges]

/-- CR 113.7a / 702.115a: `Game.hasIngest` on an LKI snapshot reads `o.printed.keywords`. -/
theorem hasIngest_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasIngest o = KeywordAbility.hasIngest o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .ingest) g o hlki

/-- CR 113.7a / 702.115a: `Game.hasIngest` on `lkiEventObjectAsGameObject eo` recovers
`KeywordAbility.hasIngest eo.keywords`. -/
theorem hasIngest_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasIngest (lkiEventObjectAsGameObject eo prepared) =
      KeywordAbility.hasIngest eo.keywords := by
  rw [hasIngest_lkiSnapshot g (lkiEventObjectAsGameObject eo prepared) rfl]
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasIngest (if cond then kws.push (.toxic eo.toxic) else kws) =
        KeywordAbility.hasIngest kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      unfold KeywordAbility.hasIngest
      rw [KeywordAbility.hasSimple_push]
      change (KeywordAbility.hasSimple kws (.mechanic .ingest) || false) =
        KeywordAbility.hasSimple kws (.mechanic .ingest)
      exact Bool.or_false _
  have hch : KeywordAbility.hasIngest
      (if eo.changeling = true then KeywordAbility.merge eo.keywords #[Keyword.changeling] else eo.keywords) =
      KeywordAbility.hasIngest eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasIngest_iff]
      have hnc : KeywordAbility.hasIngest #[Keyword.changeling] = false := by
        unfold KeywordAbility.hasIngest
        rw [KeywordAbility.hasSimple_eq_any_list]
        rfl
      simp [hnc]
  change KeywordAbility.hasIngest (lkiEventObjectAsGameObject eo prepared).printed.keywords =
    KeywordAbility.hasIngest eo.keywords
  unfold lkiEventObjectAsGameObject
  dsimp only
  rw [htoxic, hch]

/-- CR 708.2a / 305.7 / 702.115a: `mkLayer6InitState` masks all base ingest when face down or
stripped by a Layer-4 basic-land-type change. -/
theorem mkLayer6InitState_masked_hasIngest (mode : Layer6Mode) (trackKw : Bool) (o : GameObject)
    (bc : CardDef) (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasIngest
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .ingest) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 708.2a / 305.7 / 702.115b: `mkLayer6InitState` yields `ingestCount = 0` when face down or
stripped by CR 305.7. -/
theorem mkLayer6InitState_masked_ingestCount (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.ingestCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 :=
  (KeywordAbility.ingestCount_eq_zero_iff _).mpr
    (mkLayer6InitState_masked_hasIngest mode trackKw o bc oTcs intrinsicLandMana
      mappedOwnStatics initBaseTs)

/-- CR 613.1a,c,f / 702.115a: `mkLayer6InitState` on a face-up unstripped object preserves base
ingest presence whenever keywords are tracked. -/
theorem mkLayer6InitState_faceUp_hasIngest (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasIngest
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasIngest bc.keywords :=
  mkLayer6InitState_faceUp_hasSimple (.mechanic .ingest) mode trackKw hnotStat o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 702.115b: `mkLayer6InitState` on a face-up unstripped object preserves the
exact printed `ingestCount` (including multiple printed ingest instances) whenever keywords are
tracked. -/
theorem mkLayer6InitState_faceUp_ingestCount (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.ingestCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.ingestCount bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcond : (mode == .statics && !trackKw) = false := by
    cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [resolveProtectionKeywords_ingestCount]
  split
  · rfl
  · exact KeywordAbility.ingestCount_applyTextChanges oTcs bc.keywords

/-- CR 613.1f / 702.115a: `"loses all abilities"` (`AbilityRemoval.all`) removes all ingest. -/
theorem applyLayer6Removal_all_hasIngest (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasIngest (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .ingest) trackKw isOnBf st

/-- CR 613.1f / 702.115b: `"loses all abilities"` reduces `ingestCount` to `0`. -/
theorem applyLayer6Removal_all_ingestCount (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.ingestCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 :=
  (KeywordAbility.ingestCount_eq_zero_iff _).mpr
    (applyLayer6Removal_all_hasIngest trackKw isOnBf st)

/-- CR 613.1f / 702.115a: `"loses indestructible"` leaves ingest presence untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasIngest (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasIngest (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasIngest st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .ingest) (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.115b: `"loses indestructible"` preserves exact `ingestCount`. -/
theorem applyLayer6Removal_loseIndestructible_ingestCount (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.ingestCount (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.ingestCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_ingestCount_eq]
    rfl
  · rfl

/-- CR 613.1f / 702.115a: `"loses [keywords]"` removes ingest whenever `Keyword.ingest ∈ ks`. -/
theorem applyLayer6Removal_loseIngest_hasIngest (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.ingest ∈ ks) :
    KeywordAbility.hasIngest (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .ingest) isOnBf ks st hmem

/-- CR 613.1f / 702.115b: `"loses [keywords]"` zeroes `ingestCount` (removing every ingest
instance) whenever `Keyword.ingest ∈ ks`. -/
theorem applyLayer6Removal_loseIngest_ingestCount (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.ingest ∈ ks) :
    KeywordAbility.ingestCount (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = 0 :=
  (KeywordAbility.ingestCount_eq_zero_iff _).mpr
    (applyLayer6Removal_loseIngest_hasIngest isOnBf ks st hmem)

/-- CR 613.1f / 702.115a: `"loses [keywords]"` leaves ingest presence untouched whenever
`Keyword.ingest ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_ingest (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.ingest ∉ ks) :
    KeywordAbility.hasIngest (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasIngest st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .ingest) trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.115b: `"loses [keywords]"` preserves exact `ingestCount` whenever
`Keyword.ingest ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_ingestCount (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.ingest ∉ ks) :
    KeywordAbility.ingestCount (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.ingestCount st.kw := by
  have hkeep :
      KeywordAbility.hasIngest
        (applyLayer6Removal true isOnBf (.loseKeywords ks) { st with kw := #[Keyword.ingest] }).kw =
        true := by
    rw [applyLayer6Removal_loseKeywords_preserves_ingest true isOnBf ks _ hnot]
    exact (KeywordAbility.hasIngest_iff_mem #[Keyword.ingest]).mpr (by simp)
  unfold applyLayer6Removal at hkeep ⊢
  dsimp only at hkeep ⊢
  split
  · rw [array_filter_ingestCount_eq]
    split
    · rfl
    · next hfalse =>
      exfalso
      simp only [↓reduceIte] at hkeep
      have hmem := (KeywordAbility.hasIngest_iff_mem _).mp hkeep
      exact hfalse (Array.mem_filter.mp hmem).2
  · rfl

/-- CR 613.1f / 702.115b: Layer-6 ability removals never increase `ingestCount`. -/
theorem applyLayer6Removal_ingestCount_le (trackKw isOnBf : Bool) (rem : AbilityRemoval)
    (st : Layer6State) :
    KeywordAbility.ingestCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.ingestCount st.kw :=
  applyLayer6Removal_countSimple_le (.mechanic .ingest) trackKw isOnBf rem st

/-- CR 613.1f / 702.115a: Any Layer-6 entry whose `addKw` contains ingest grants ingest to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasIngest_of_addIngest (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasIngest e.addKw = true) :
    KeywordAbility.hasIngest (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .ingest) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.115b: Applying a non-removing Layer-6 entry (`e.rem = .none`) with
`trackKw = true` adds `e.addKw`'s `ingestCount` cumulatively onto `cur.kw`. -/
theorem applyLayer6Entry_ingestCount_of_no_removal (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hrem : e.rem = .none) :
    KeywordAbility.ingestCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.ingestCount cur.kw + KeywordAbility.ingestCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact KeywordAbility.ingestCount_merge cur.kw e.addKw

/-- CR 101.2 / 613.1f / 702.115b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering on the battlefield) never increases `ingestCount`. -/
theorem finalizeLayer6State_ingestCount_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    KeywordAbility.ingestCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.ingestCount st.kw :=
  finalizeLayer6State_countSimple_le (.mechanic .ingest) g mode trackKw o bc oTcs
    intrinsicLandMana peerStaticsOf? st

/-- CR 101.2 / 613.1f / 702.115a–b: In `.full` mode, `finalizeLayer6State` preserves every
unforbidden Ingest instance in `fin.kw` as an `ingestTrigger` in the finalized `triggers` array
(while stripping any ingest forbidden by `cantHaveKeywords`). -/
theorem finalizeLayer6State_full_ingest_triggers (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    Keyword.ingest ∈ fin.kw → KeywordAbility.ingestTrigger ∈ fin.triggers := by
  intro fin hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.ingestTrigger ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_ingest_of_mem hmem
  simp only [Array.mem_append]
  exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hkw))))

/-- CR 702.115a–b / 613.1f: In `.full` mode, the number of `ingestTrigger` entries in the
finalized `triggers` array is always at least `KeywordAbility.ingestCount fin.kw` (one separate
`ingestTrigger` per finalized Ingest instance). -/
theorem finalizeLayer6State_full_ingestTriggers_ge (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.ingestCount fin.kw ≤
      (fin.triggers.filter KeywordAbility.isIngestTrigger).size := by
  intro fin
  change KeywordAbility.ingestCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filter
      KeywordAbility.isIngestTrigger).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filter KeywordAbility.isIngestTrigger).size =
        (u.filter KeywordAbility.isIngestTrigger).size +
          (v.filter KeywordAbility.isIngestTrigger).size := fun u v => by
    have h : (u ++ v).filter KeywordAbility.isIngestTrigger =
        u.filter KeywordAbility.isIngestTrigger ++
          v.filter KeywordAbility.isIngestTrigger := by
      apply Array.ext'
      simp
    rw [h, Array.size_append]
  repeat rw [hfApp]
  rw [expandedKeywordTriggers_filter_isIngestTrigger, Array.size_replicate]
  omega

/-- CR 613.1f / 702.115a: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasIngest`. -/
theorem evalLayer6Fast_hasIngest_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasIngest (g.evalLayer6Fast o).kw =
      KeywordAbility.hasIngest (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasIngest (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.115b: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.ingestCount`
over `.kw`. -/
theorem evalLayer6Fast_ingestCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.ingestCount (g.evalLayer6Fast o).kw =
      KeywordAbility.ingestCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.ingestCount (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.115a–b: `Game.triggeredAbilities g o` agrees with full Layer-6 evaluation
`(g.evalLayer6 o).triggers` (preserving all expanded Ingest triggers). -/
theorem triggeredAbilities_eq_evalLayer6_ingest (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 613.1f / 702.115a: `Game.snapshot g o` records the exact Layer-6 ingest presence
of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasIngest_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasIngest (g.snapshot o).keywords =
      KeywordAbility.hasIngest (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.115a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on ingest presence. -/
theorem snapshot_hasIngest_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasIngest (g.snapshot o).keywords =
      KeywordAbility.hasIngest (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasIngest_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.115b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on keyword-array `ingestCount`. -/
theorem snapshot_ingestCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.ingestCount (g.snapshot o).keywords =
      KeywordAbility.ingestCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_ingestCount_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.115a–b: `Game.snapshot g o` records the exact Layer-6 triggered
abilities of `o` (agreeing with `g.evalLayer6 o`). -/
theorem snapshot_triggeredAbilities_eq_evalLayer6_ingest (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 702.115a: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` preserves its Layer-6 ingest presence. -/
theorem hasIngest_lkiEventObjectAsGameObject_snapshot (g g' : Game) (o : GameObject) :
    g'.hasIngest (lkiEventObjectAsGameObject (g.snapshot o)) =
      KeywordAbility.hasIngest (g.evalLayer6 o).kw := by
  rw [hasIngest_lkiEventObjectAsGameObject, snapshot_hasIngest_eq_evalLayer6]

end Game
end Mtg.Engine
