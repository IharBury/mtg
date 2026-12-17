import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.118 Skulk Rule Proofs (`Mtg.Engine.Proofs.RulesSkulk`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.118 (Skulk)** and its interactions with CR 107.1b, CR 113.6,
CR 113.7a, CR 122.1b, CR 208.2 / 613.1g, CR 305.7, CR 612.2 / 613.1c,
CR 613.1f, and CR 708.2a:

- **CR 702.118a** (evasion ability, AST / canonical name / `ofName?` / tag
  matching / direct empty `KeywordAbility.expand` / zero expanded triggers /
  Layer-3 text-change invariance)
- **CR 702.118c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... (.mechanic .skulk) ≤ 1` preservation, and end-to-end
  Layer-6 `currentKeywords_skulk_count_le_one` /
  `currentKeywords_skulk_count` whenever the base card or LKI snapshot has at
  most one printed skulk instance)
- **CR 122.1b** (no keyword counter grants skulk:
  `CounterKind.grantedKeyword?_ne_skulk`,
  `keywordCounterAbilities_hasSkulk_false`, and
  `keywordCounterAbilities_skulk_count_zero`)
- **CR 113.6 / 113.7a / 305.7 / 613.1f / 708.2a** (battlefield-only zone scope,
  `resolveProtectionKeywords` and `baseKeywordsWithCounters` characterizations
  for LKI snapshots, face-down permanents, and face-up permanents,
  `hasSkulk_lkiSnapshot`, `mkLayer6InitState` masked/count bounds,
  `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux` skulk semantics and
  `countSimple ≤ 1` preservation, and `evalLayer6Fast` vs. `evalLayer6`
  agreement)
- **CR 702.118b, CR 208.2 / 613.1g & CR 107.1b** (combat blocking evasion in
  `Game.canBlock`: a creature with skulk can't be blocked by creatures with
  greater evaluated power, including signed negative-power comparisons such as
  a non-negative-power creature unable to block a negative-power skulk
  attacker, necessity `canBlock_skulk_requires_creature_power_le`, exact
  conjunct characterization `canBlock_skulk_clause_iff`, asymmetry showing a
  blocker's own skulk imposes no restriction when the attacker lacks skulk, and
  sufficiency of lesser-or-equal power — including equal power — for the skulk
  conjunct).
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.skulk` -/

/-! ### 1. CR 702.118a — Evasion Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace MechanicKeyword

/-- CR 702.118a: Canonical Oracle text name of `MechanicKeyword.skulk`. -/
theorem skulk_oracleName : MechanicKeyword.skulk.oracleName = "skulk" := rfl

/-- CR 702.118a: `MechanicKeyword.skulk` belongs to `MechanicKeyword.all`. -/
theorem skulk_mem_all : MechanicKeyword.skulk ∈ MechanicKeyword.all :=
  MechanicKeyword.mem_all .skulk

/-- CR 702.118a: `MechanicKeyword.ofName?` parses `"skulk"` to `some .skulk`. -/
theorem skulk_ofName? : MechanicKeyword.ofName? "skulk" = some .skulk := rfl

/-- CR 702.118c: Multiple instances of skulk on the same creature are redundant
(`MechanicKeyword.isCumulative = false`). -/
theorem skulk_not_cumulative : MechanicKeyword.skulk.isCumulative = false := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.118a: Canonical Oracle text name of `SimpleKeyword.mechanic .skulk`. -/
theorem skulk_oracleName :
    (SimpleKeyword.mechanic .skulk).oracleName = "skulk" := rfl

/-- CR 702.118a: `SimpleKeyword.mechanic .skulk` belongs to `SimpleKeyword.all`. -/
theorem skulk_mem_all : SimpleKeyword.mechanic .skulk ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all (.mechanic .skulk)

/-- CR 702.118a: `SimpleKeyword.ofName?` parses `"skulk"` to `some (.mechanic .skulk)`. -/
theorem skulk_ofName? : SimpleKeyword.ofName? "skulk" = some (.mechanic .skulk) := by
  unfold SimpleKeyword.ofName?
  have htr : "skulk".trimAscii.copy = "skulk" :=
    trimAscii_copy_eq_self_of_no_ws "skulk" (by decide)
  have hlow : "skulk".map Char.toLower = "skulk" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.118a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Skulk"` to
`some (.mechanic .skulk)`. -/
theorem skulk_ofName?_title : SimpleKeyword.ofName? "Skulk" = some (.mechanic .skulk) := by
  unfold SimpleKeyword.ofName?
  have htr : "Skulk".trimAscii.copy = "Skulk" :=
    trimAscii_copy_eq_self_of_no_ws "Skulk" (by decide)
  have hlow : "Skulk".map Char.toLower = "skulk" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.118c: Multiple instances of skulk on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem skulk_not_cumulative :
    (SimpleKeyword.mechanic .skulk).isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.118a: Layer-3 text-changing effects leave `Keyword.skulk`
unchanged. -/
theorem applyTextChanges_skulk (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.skulk = Keyword.skulk :=
  applyTextChanges_simple (.mechanic .skulk) tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.118a: `Keyword.skulk` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .skulk`. -/
theorem matchesTag_skulk_simple_iff (sk : SimpleKeyword) :
    Keyword.skulk.matchesTag (.simple sk) = true ↔ sk = .mechanic .skulk :=
  matchesTag_simple_simple_iff (.mechanic .skulk) sk

/-- CR 702.118a: `Keyword.skulk` never matches any parameterized keyword tag. -/
theorem matchesTag_skulk_param (pt : ParamKeywordTag) :
    Keyword.skulk.matchesTag (.param pt) = false :=
  matchesTag_simple_param (.mechanic .skulk) (by decide) pt

/-- CR 702.118a: Skulk is a direct evasion ability with an empty `KeywordAbility.expand` (no
expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_skulk_empty :
    KeywordAbility.expand Keyword.skulk = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.118a: Layer-3 text-changing effects neither add nor remove skulk from
any keyword array. -/
theorem hasSkulk_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasSkulk (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasSkulk ks :=
  hasSimple_applyTextChanges (.mechanic .skulk) tcs ks

/-- CR 612.2 / 613.1c / 702.118a: Layer-3 text-changing effects preserve the exact number of skulk
instances in any keyword array. -/
theorem countSimple_applyTextChanges_skulk (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) (.mechanic .skulk) =
      KeywordAbility.countSimple ks (.mechanic .skulk) :=
  countSimple_applyTextChanges (.mechanic .skulk) tcs ks

/-! ### 2. CR 702.118c — Redundancy & Deduplication of Multiple Skulk Instances -/

/-- CR 702.118c: Multiple instances of skulk on the same creature are redundant. -/
theorem skulk_not_cumulative : Keyword.skulk.isCumulative = false := rfl

/-- `KeywordAbility.hasSkulk ks = true` if and only if `Keyword.skulk ∈ ks`. -/
theorem hasSkulk_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasSkulk ks = true ↔ Keyword.skulk ∈ ks :=
  hasSimple_iff_mem (.mechanic .skulk) ks

/-- `0 < KeywordAbility.countSimple ks (.mechanic .skulk)` if and only if
`KeywordAbility.hasSkulk ks = true`. -/
theorem countSimple_skulk_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks (.mechanic .skulk) ↔
      KeywordAbility.hasSkulk ks = true :=
  countSimple_pos_iff (.mechanic .skulk) ks

/-- CR 702.118c: Adding `Keyword.skulk` to a keyword array that already has skulk is a no-op. -/
theorem add_skulk_of_hasSkulk {ks : Array KeywordAbility}
    (h : KeywordAbility.hasSkulk ks = true) :
    KeywordAbility.add ks Keyword.skulk = ks :=
  add_simple_of_hasSimple (.mechanic .skulk) rfl h

/-- Adding `Keyword.skulk` guarantees `hasSkulk = true`. -/
theorem add_skulk_hasSkulk (ks : Array KeywordAbility) :
    KeywordAbility.hasSkulk (KeywordAbility.add ks Keyword.skulk) = true :=
  add_simple_hasSimple (.mechanic .skulk) rfl ks

/-- Adding any keyword `k` yields `hasSkulk = true` iff `ks` already had skulk or
`k = Keyword.skulk`. -/
theorem add_hasSkulk_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasSkulk (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasSkulk ks = true ∨ k = Keyword.skulk :=
  add_hasSimple_iff (.mechanic .skulk) ks k

/-- CR 702.118c: Merging two skulk instances deduplicates to a single instance. -/
theorem merge_skulk_dup :
    KeywordAbility.merge #[Keyword.skulk] #[Keyword.skulk] = #[Keyword.skulk] :=
  merge_simple_dup (.mechanic .skulk) rfl

/-- CR 702.118c: Merging `#[Keyword.skulk]` into an array that already has skulk is a no-op. -/
theorem merge_skulk_of_hasSkulk {ks : Array KeywordAbility}
    (h : KeywordAbility.hasSkulk ks = true) :
    KeywordAbility.merge ks #[Keyword.skulk] = ks :=
  merge_simple_of_hasSimple (.mechanic .skulk) rfl h

/-- Merging two keyword arrays has skulk iff either input array has skulk. -/
theorem merge_hasSkulk_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasSkulk (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasSkulk a = true ∨ KeywordAbility.hasSkulk b = true :=
  merge_hasSimple_iff (.mechanic .skulk) a b

/-- CR 702.118c: Adding `Keyword.skulk` to an array with at most one skulk instance produces
exactly one skulk instance (never two). -/
theorem countSimple_add_skulk_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.skulk) (.mechanic .skulk) = 1 :=
  countSimple_add_simple_of_le_one (.mechanic .skulk) rfl hle

/-- CR 702.118c: Adding any keyword `k` to an array with at most one skulk instance preserves
`countSimple ... (.mechanic .skulk) ≤ 1`. -/
theorem countSimple_add_skulk_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) (.mechanic .skulk) ≤ 1 :=
  countSimple_add_le_one (.mechanic .skulk) rfl ks k hle

/-- CR 702.118c: Merging any keyword array `b` (even containing repeated skulk entries) into an
array `a` with at most one skulk instance never exceeds one skulk instance. -/
theorem countSimple_merge_skulk_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) (.mechanic .skulk) ≤ 1 :=
  countSimple_merge_le_one (.mechanic .skulk) rfl a b hle

/-- `KeywordAbility.mergeAll kss` has skulk iff some input array in `kss` has skulk. -/
theorem mergeAll_hasSkulk_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasSkulk (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasSkulk ks = true :=
  mergeAll_hasSimple_iff (.mechanic .skulk) kss

/-- CR 702.118c: `KeywordAbility.mergeAll kss` unconditionally contains at most one `Keyword.skulk`
instance, regardless of how many skulk entries appear across `kss`. -/
theorem countSimple_mergeAll_skulk_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) (.mechanic .skulk) ≤ 1 :=
  countSimple_mergeAll_le_one (.mechanic .skulk) rfl kss

end KeywordAbility

/-! ### 3. CR 122.1b — No Skulk Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grants `Keyword.skulk`. -/
theorem grantedKeyword?_ne_skulk (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.skulk :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.skulk rfl

end CounterKind

namespace Game

/-- CR 122.1b / 702.118a: Keyword counters on `o` never grant `Keyword.skulk`. -/
theorem keywordCounterAbilities_hasSkulk_false (o : GameObject) :
    KeywordAbility.hasSkulk (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .skulk)
    CounterKind.grantedKeyword?_ne_skulk o

/-- CR 122.1b / 702.118c: `keywordCounterAbilities o` always contains zero `Keyword.skulk`
instances. -/
theorem keywordCounterAbilities_skulk_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) (.mechanic .skulk) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .skulk)
    CounterKind.grantedKeyword?_ne_skulk o

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.118a / 702.178b: Skulk functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_skulk (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.skulk = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.118a: Any multiplicity of `Keyword.skulk` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_skulk_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.skulk) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple (.mechanic .skulk)) rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes `Keyword.skulk`. -/
theorem resolveProtectionKeywords_hasSkulk (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasSkulk (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasSkulk ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .skulk) src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.skulk`. -/
theorem resolveProtectionKeywords_countSimple_skulk (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?)
      (.mechanic .skulk) =
      KeywordAbility.countSimple ks (.mechanic .skulk) :=
  resolveProtectionKeywords_countSimple (.mechanic .skulk) src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.118a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the snapshot's
recorded skulk status. -/
theorem baseKeywordsWithCounters_lki_hasSkulk (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasSkulk (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasSkulk o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .skulk) g o hlki

/-- CR 708.2a / 122.1b / 702.118a: A face-down masked non-LKI object has no skulk in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants skulk). -/
theorem baseKeywordsWithCounters_faceDown_hasSkulk (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasSkulk (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .skulk)
    CounterKind.grantedKeyword?_ne_skulk g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.118a: A face-up non-LKI object has skulk in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has skulk (regardless of
Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasSkulk (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasSkulk (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasSkulk (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .skulk)
    CounterKind.grantedKeyword?_ne_skulk g o hlki hfd

/-- CR 113.7a / 702.118a: On an LKI snapshot, `Game.hasSkulk` evaluates directly to
`KeywordAbility.hasSkulk o.printed.keywords`. -/
theorem hasSkulk_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasSkulk o = KeywordAbility.hasSkulk o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .skulk) g o hlki

/-- CR 613.1f / 702.118a: `"loses all abilities"` (`AbilityRemoval.all`) removes skulk. -/
theorem applyLayer6Removal_all_hasSkulk (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasSkulk (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .skulk) trackKw isOnBf st

/-- CR 613.1f / 702.118a: `"loses indestructible"` leaves skulk untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasSkulk (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasSkulk (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasSkulk st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .skulk) (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.118a: `"loses [keywords]"` removes skulk when `Keyword.skulk ∈ ks`. -/
theorem applyLayer6Removal_loseSkulk_hasSkulk (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.skulk ∈ ks) :
    KeywordAbility.hasSkulk (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .skulk) isOnBf ks st hmem

/-- CR 613.1f / 702.118a: `"loses [keywords]"` leaves skulk untouched when
`Keyword.skulk ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_skulk (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.skulk ∉ ks) :
    KeywordAbility.hasSkulk (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasSkulk st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .skulk) trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.118c: Layer-6 ability removals never increase the count of skulk instances. -/
theorem applyLayer6Removal_countSimple_skulk_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw (.mechanic .skulk) ≤
      KeywordAbility.countSimple st.kw (.mechanic .skulk) :=
  applyLayer6Removal_countSimple_le (.mechanic .skulk) trackKw isOnBf rem st

/-- CR 613.1f / 702.118a: Any Layer-6 entry whose `addKw` contains skulk grants skulk to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasSkulk_of_addSkulk (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasSkulk e.addKw = true) :
    KeywordAbility.hasSkulk (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .skulk) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.118c: Applying any Layer-6 entry preserves the single-instance skulk bound
`countSimple ... (.mechanic .skulk) ≤ 1`. -/
theorem applyLayer6Entry_countSimple_skulk_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw
      (.mechanic .skulk) ≤ 1 :=
  applyLayer6Entry_countSimple_le_one (.mechanic .skulk) rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f / 702.118a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasSkulk`. -/
theorem evalLayer6Fast_hasSkulk_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasSkulk (g.evalLayer6Fast o).kw =
      KeywordAbility.hasSkulk (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasSkulk (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed skulk. -/
theorem mkLayer6InitState_masked_hasSkulk (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasSkulk
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .skulk) mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1f / 702.118c: `mkLayer6InitState` produces at most as many skulk instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_skulk_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw (.mechanic .skulk) ≤
      KeywordAbility.countSimple bc.keywords (.mechanic .skulk) :=
  mkLayer6InitState_countSimple_le (.mechanic .skulk) mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 613.1f / 702.118c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords` filtering)
never increases the count of skulk instances. -/
theorem finalizeLayer6State_countSimple_skulk_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      (.mechanic .skulk) ≤
      KeywordAbility.countSimple st.kw (.mechanic .skulk) :=
  finalizeLayer6State_countSimple_le (.mechanic .skulk) g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.118c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... (.mechanic .skulk) ≤ 1` across arbitrary numbers of grants,
counters, and removals. -/
theorem evalLayer6Loop_countSimple_skulk_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      (.mechanic .skulk) ≤ 1 :=
  evalLayer6Loop_countSimple_le_one (.mechanic .skulk) rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur hle

/-- CR 613.1f / 702.118c: `runLayer6Entries` preserves
`countSimple ... (.mechanic .skulk) ≤ 1` whenever `initState` has at most one skulk instance
and `finalize` does not increase skulk count. -/
theorem runLayer6Entries_countSimple_skulk_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw (.mechanic .skulk) ≤
      KeywordAbility.countSimple s.kw (.mechanic .skulk))
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw (.mechanic .skulk) ≤ 1 :=
  runLayer6Entries_countSimple_le_one (.mechanic .skulk) rfl needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.118c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one skulk
instance on any object whose base card (or LKI snapshot) has at most one printed skulk instance
(`hle`), regardless of Auras, Equipment, static abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_skulk_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      (.mechanic .skulk) ≤ 1 :=
  evalLayer6Aux_countSimple_le_one (.mechanic .skulk) rfl g needStaticsTs mode fuel o hle

/-- CR 702.118c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.skulk`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed skulk instance
(`hle`). -/
theorem evalLayer6Fast_skulk_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw (.mechanic .skulk) ≤ 1 :=
  evalLayer6Fast_countSimple_le_one (.mechanic .skulk) rfl g o hle

/-- CR 702.118c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.skulk` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed skulk instance (`hle`). -/
theorem evalLayer6_skulk_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw (.mechanic .skulk) ≤ 1 :=
  evalLayer6_countSimple_le_one (.mechanic .skulk) rfl g o hle

/-- CR 702.118c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.skulk`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed skulk instance
(`hle`). -/
theorem currentKeywords_skulk_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .skulk) ≤ 1 :=
  currentKeywords_countSimple_le_one (.mechanic .skulk) rfl g o hle

/-- CR 702.118c / 613.1f: Exact skulk-instance count in `Game.currentKeywords g o` (`1` if
`g.hasSkulk o = true` and `0` if `g.hasSkulk o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed skulk instance (`hle`). -/
theorem currentKeywords_skulk_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .skulk) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .skulk) =
      if g.hasSkulk o then 1 else 0 :=
  currentKeywords_countSimple (.mechanic .skulk) rfl g o hle

/-! ### 5. CR 702.118b, CR 208.2 / 613.1g & CR 107.1b — Combat Blocking Evasion (`Game.canBlock`) -/

/-- CR 208.2 / 613.1g / 702.118b: `Game.power` is definitionally `Game.snapshotPower`, so the
skulk check in `Game.canBlock` compares full Layer-7 evaluated powers. -/
theorem power_eq_snapshotPower (g : Game) (o : GameObject) :
    g.power o = g.snapshotPower o := rfl

/-- CR 702.118b: A creature with skulk can't be blocked by a creature with strictly greater
evaluated power (`g.power attacker < g.power blocker`). -/
theorem canBlock_false_of_skulk_greater_power (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasSkulk attacker = true)
    (hgt : g.power attacker < g.power blocker) :
    g.canBlock blocker attacker = false := by
  have hnotle : decide (g.snapshotPower blocker ≤ g.snapshotPower attacker) = false := by
    apply decide_eq_false
    change ¬(g.power blocker ≤ g.power attacker)
    omega
  unfold canBlock
  simp [hatk, hnotle]

/-- CR 702.118b / 107.1b: Because power is compared as a signed integer, a creature with
non-negative power (including 0 power) can't block a negative-power creature with skulk. -/
theorem canBlock_false_of_skulk_nonneg_blocker_neg_attacker (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasSkulk attacker = true)
    (hneg : g.power attacker < 0)
    (hnonneg : 0 ≤ g.power blocker) :
    g.canBlock blocker attacker = false :=
  canBlock_false_of_skulk_greater_power g blocker attacker hatk (by omega)

/-- CR 702.118b (necessity): Every legal blocker of an attacking creature with skulk has
evaluated power less than or equal to the attacker's evaluated power. -/
theorem canBlock_skulk_power_le (g : Game) (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasSkulk attacker = true) :
    g.power blocker ≤ g.power attacker := by
  by_cases hle : g.power blocker ≤ g.power attacker
  · exact hle
  · have hgt : g.power attacker < g.power blocker := by omega
    exact absurd
      ((canBlock_false_of_skulk_greater_power g blocker attacker hatk hgt) ▸ h)
      Bool.noConfusion

/-- CR 702.118b (full necessity): Every legal blocker of an attacking creature with skulk is a
creature whose evaluated power is at most the attacker's evaluated power. -/
theorem canBlock_skulk_requires_creature_power_le (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasSkulk attacker = true) :
    g.isCreature blocker = true ∧ g.power blocker ≤ g.power attacker := by
  have hcr : g.isCreature blocker = true := by
    cases hcb : g.isCreature blocker with
    | true => rfl
    | false =>
      have hfalse : g.canBlock blocker attacker = false := by
        unfold canBlock
        simp [hcb]
      exact absurd (hfalse ▸ h) Bool.noConfusion
  exact ⟨hcr, canBlock_skulk_power_le g blocker attacker h hatk⟩

/-- CR 702.118b (exact conjunct characterization): The skulk evasion conjunct in `Game.canBlock`
holds if and only if whenever `attacker` has skulk, `blocker`'s evaluated power is less than or
equal to `attacker`'s evaluated power. (This characterizes only the skulk conjunct; other blocking
legality conditions and evasions in `Game.canBlock` still apply.) -/
theorem canBlock_skulk_clause_iff (g : Game) (blocker attacker : GameObject) :
    (!g.hasSkulk attacker || decide (g.snapshotPower blocker ≤ g.snapshotPower attacker)) = true ↔
      (g.hasSkulk attacker = true → g.power blocker ≤ g.power attacker) := by
  cases g.hasSkulk attacker with
  | false =>
    simp
  | true =>
    change decide (g.power blocker ≤ g.power attacker) = true ↔
      (true = true → g.power blocker ≤ g.power attacker)
    simp

/-- CR 702.118b (asymmetry): Unlike shadow, skulk is one-directional — a blocker's own skulk
imposes no blocking restriction when `attacker` does not have skulk (the skulk conjunct in
`Game.canBlock` holds vacuously). -/
theorem canBlock_skulk_clause_of_no_attacker_skulk (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasSkulk attacker = false) :
    (!g.hasSkulk attacker || decide (g.snapshotPower blocker ≤ g.snapshotPower attacker)) = true := by
  simp [hatk]

/-- CR 702.118b: Any blocker whose evaluated power is less than or equal to the attacker's
evaluated power (including negative-power comparisons per CR 107.1b) satisfies the skulk conjunct
in `Game.canBlock`. -/
theorem canBlock_skulk_clause_of_power_le (g : Game)
    (blocker attacker : GameObject)
    (hle : g.power blocker ≤ g.power attacker) :
    (!g.hasSkulk attacker || decide (g.snapshotPower blocker ≤ g.snapshotPower attacker)) = true := by
  have hd : decide (g.snapshotPower blocker ≤ g.snapshotPower attacker) = true :=
    decide_eq_true hle
  simp [hd]

/-- CR 702.118b: A creature with power equal to the attacker's power does not have greater power
and therefore satisfies the skulk conjunct in `Game.canBlock`. -/
theorem canBlock_skulk_clause_of_equal_power (g : Game)
    (blocker attacker : GameObject)
    (heq : g.power blocker = g.power attacker) :
    (!g.hasSkulk attacker || decide (g.snapshotPower blocker ≤ g.snapshotPower attacker)) = true :=
  canBlock_skulk_clause_of_power_le g blocker attacker (Int.le_of_eq heq)

end Game
end Mtg.Engine
