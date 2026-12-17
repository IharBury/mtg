import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6
import Mtg.Engine.Proofs.Primitives

/-!
# CR 702.13 Intimidate Rule Proofs (`Mtg.Engine.Proofs.RulesIntimidate`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.13 (Intimidate)** and its interactions with CR 105.2c, CR 113.6,
CR 113.7a, CR 122.1b, CR 612.2 / 613.1c, CR 613.1f, and CR 708.2a:

- **CR 702.13a** (evasion ability, AST / canonical name / `ofName?` / tag
  matching / direct empty `KeywordAbility.expand` / zero expanded triggers /
  Layer-3 text-change invariance)
- **CR 702.13c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... (.mechanic .intimidate) ≤ 1` preservation, and end-to-end
  Layer-6 `currentKeywords_intimidate_count_le_one` /
  `currentKeywords_intimidate_count` whenever the base card or LKI snapshot has
  at most one printed intimidate instance)
- **CR 122.1b** (no keyword counter grants intimidate:
  `CounterKind.grantedKeyword?_ne_intimidate`,
  `keywordCounterAbilities_hasIntimidate_false`, and
  `keywordCounterAbilities_intimidate_count_zero`)
- **CR 113.6 / 113.7a / 613.1f / 708.2a** (battlefield-only zone scope,
  `resolveProtectionKeywords` and `baseKeywordsWithCounters` characterizations
  for LKI snapshots, face-down permanents, and face-up permanents,
  `hasIntimidate_lkiSnapshot`, `mkLayer6InitState` masked/count bounds,
  `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux` intimidate semantics
  and `countSimple ≤ 1` preservation, and `evalLayer6Fast` vs. `evalLayer6`
  agreement)
- **CR 702.13b & CR 105.2c** (combat blocking evasion in `Game.canBlock`: a
  creature with intimidate can't be blocked except by artifact creatures and/or
  creatures that share a color with it, colorless exclusion for both colorless
  intimidate attackers and colorless non-artifact blockers, necessity
  `canBlock_intimidate_requires_artifact_or_shared_color_creature`, exact
  conjunct characterization `canBlock_intimidate_clause_iff`, and asymmetry
  showing a blocker's own intimidate imposes no restriction when the attacker
  lacks intimidate).
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.intimidate` -/

/-! ### 1. CR 702.13a — Evasion Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace MechanicKeyword

/-- CR 702.13a: Canonical Oracle text name of `MechanicKeyword.intimidate`. -/
theorem intimidate_oracleName : MechanicKeyword.intimidate.oracleName = "intimidate" := rfl

/-- CR 702.13a: `MechanicKeyword.intimidate` belongs to `MechanicKeyword.all`. -/
theorem intimidate_mem_all : MechanicKeyword.intimidate ∈ MechanicKeyword.all :=
  MechanicKeyword.mem_all .intimidate

/-- CR 702.13a: `MechanicKeyword.ofName?` parses `"intimidate"` to `some .intimidate`. -/
theorem intimidate_ofName? : MechanicKeyword.ofName? "intimidate" = some .intimidate := rfl

/-- CR 702.13c: Multiple instances of intimidate on the same creature are redundant
(`MechanicKeyword.isCumulative = false`). -/
theorem intimidate_not_cumulative : MechanicKeyword.intimidate.isCumulative = false := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.13a: Canonical Oracle text name of `SimpleKeyword.mechanic .intimidate`. -/
theorem intimidate_oracleName :
    (SimpleKeyword.mechanic .intimidate).oracleName = "intimidate" := rfl

/-- CR 702.13a: `SimpleKeyword.mechanic .intimidate` belongs to `SimpleKeyword.all`. -/
theorem intimidate_mem_all : SimpleKeyword.mechanic .intimidate ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all (.mechanic .intimidate)

/-- CR 702.13c: Multiple instances of intimidate on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem intimidate_not_cumulative :
    (SimpleKeyword.mechanic .intimidate).isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.13a: Layer-3 text-changing effects leave `Keyword.intimidate`
unchanged. -/
theorem applyTextChanges_intimidate (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.intimidate = Keyword.intimidate :=
  applyTextChanges_simple (.mechanic .intimidate) tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.13a: `Keyword.intimidate` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .intimidate`. -/
theorem matchesTag_intimidate_simple_iff (sk : SimpleKeyword) :
    Keyword.intimidate.matchesTag (.simple sk) = true ↔ sk = .mechanic .intimidate :=
  matchesTag_simple_simple_iff (.mechanic .intimidate) sk

/-- CR 702.13a: `Keyword.intimidate` never matches any parameterized keyword tag. -/
theorem matchesTag_intimidate_param (pt : ParamKeywordTag) :
    Keyword.intimidate.matchesTag (.param pt) = false :=
  matchesTag_simple_param (.mechanic .intimidate) (by decide) pt

/-- CR 702.13a: Intimidate is a direct evasion ability with an empty `KeywordAbility.expand`
(no expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_intimidate_empty :
    KeywordAbility.expand Keyword.intimidate = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.13a: Layer-3 text-changing effects neither add nor remove
intimidate from any keyword array. -/
theorem hasIntimidate_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasIntimidate (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasIntimidate ks :=
  hasSimple_applyTextChanges (.mechanic .intimidate) tcs ks

/-- CR 612.2 / 613.1c / 702.13a: Layer-3 text-changing effects preserve the exact number of
intimidate instances in any keyword array. -/
theorem countSimple_applyTextChanges_intimidate (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) (.mechanic .intimidate) =
      KeywordAbility.countSimple ks (.mechanic .intimidate) :=
  countSimple_applyTextChanges (.mechanic .intimidate) tcs ks

/-! ### 2. CR 702.13c — Redundancy & Deduplication of Multiple Intimidate Instances -/

/-- CR 702.13c: Multiple instances of intimidate on the same creature are redundant. -/
theorem intimidate_not_cumulative : Keyword.intimidate.isCumulative = false := rfl

/-- `KeywordAbility.hasIntimidate ks = true` if and only if `Keyword.intimidate ∈ ks`. -/
theorem hasIntimidate_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasIntimidate ks = true ↔ Keyword.intimidate ∈ ks :=
  hasSimple_iff_mem (.mechanic .intimidate) ks

/-- `0 < KeywordAbility.countSimple ks (.mechanic .intimidate)` if and only if
`KeywordAbility.hasIntimidate ks = true`. -/
theorem countSimple_intimidate_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks (.mechanic .intimidate) ↔
      KeywordAbility.hasIntimidate ks = true :=
  countSimple_pos_iff (.mechanic .intimidate) ks

/-- CR 702.13c: Adding `Keyword.intimidate` to a keyword array that already has intimidate is a
no-op. -/
theorem add_intimidate_of_hasIntimidate {ks : Array KeywordAbility}
    (h : KeywordAbility.hasIntimidate ks = true) :
    KeywordAbility.add ks Keyword.intimidate = ks :=
  add_simple_of_hasSimple (.mechanic .intimidate) rfl h

/-- Adding `Keyword.intimidate` guarantees `hasIntimidate = true`. -/
theorem add_intimidate_hasIntimidate (ks : Array KeywordAbility) :
    KeywordAbility.hasIntimidate (KeywordAbility.add ks Keyword.intimidate) = true :=
  add_simple_hasSimple (.mechanic .intimidate) rfl ks

/-- Adding any keyword `k` yields `hasIntimidate = true` iff `ks` already had intimidate or
`k = Keyword.intimidate`. -/
theorem add_hasIntimidate_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasIntimidate (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasIntimidate ks = true ∨ k = Keyword.intimidate :=
  add_hasSimple_iff (.mechanic .intimidate) ks k

/-- CR 702.13c: Merging two intimidate instances deduplicates to a single instance. -/
theorem merge_intimidate_dup :
    KeywordAbility.merge #[Keyword.intimidate] #[Keyword.intimidate] = #[Keyword.intimidate] :=
  merge_simple_dup (.mechanic .intimidate) rfl

/-- CR 702.13c: Merging `#[Keyword.intimidate]` into an array that already has intimidate is a
no-op. -/
theorem merge_intimidate_of_hasIntimidate {ks : Array KeywordAbility}
    (h : KeywordAbility.hasIntimidate ks = true) :
    KeywordAbility.merge ks #[Keyword.intimidate] = ks :=
  merge_simple_of_hasSimple (.mechanic .intimidate) rfl h

/-- Merging two keyword arrays has intimidate iff either input array has intimidate. -/
theorem merge_hasIntimidate_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasIntimidate (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasIntimidate a = true ∨ KeywordAbility.hasIntimidate b = true :=
  merge_hasSimple_iff (.mechanic .intimidate) a b

/-- CR 702.13c: Adding `Keyword.intimidate` to an array with at most one intimidate instance
produces exactly one intimidate instance (never two). -/
theorem countSimple_add_intimidate_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.intimidate)
      (.mechanic .intimidate) = 1 :=
  countSimple_add_simple_of_le_one (.mechanic .intimidate) rfl hle

/-- CR 702.13c: Adding any keyword `k` to an array with at most one intimidate instance preserves
`countSimple ... (.mechanic .intimidate) ≤ 1`. -/
theorem countSimple_add_intimidate_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) (.mechanic .intimidate) ≤ 1 :=
  countSimple_add_le_one (.mechanic .intimidate) rfl ks k hle

/-- CR 702.13c: Merging any keyword array `b` (even containing repeated intimidate entries) into an
array `a` with at most one intimidate instance never exceeds one intimidate instance. -/
theorem countSimple_merge_intimidate_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) (.mechanic .intimidate) ≤ 1 :=
  countSimple_merge_le_one (.mechanic .intimidate) rfl a b hle

/-- `KeywordAbility.mergeAll kss` has intimidate iff some input array in `kss` has intimidate. -/
theorem mergeAll_hasIntimidate_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasIntimidate (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasIntimidate ks = true :=
  mergeAll_hasSimple_iff (.mechanic .intimidate) kss

/-- CR 702.13c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.intimidate` instance, regardless of how many intimidate entries appear across `kss`. -/
theorem countSimple_mergeAll_intimidate_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) (.mechanic .intimidate) ≤ 1 :=
  countSimple_mergeAll_le_one (.mechanic .intimidate) rfl kss

end KeywordAbility

/-! ### 3. CR 122.1b — No Intimidate Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the 15 CR 122.1b keyword counters grants `Keyword.intimidate`. -/
theorem grantedKeyword?_ne_intimidate (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.intimidate :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.intimidate rfl

end CounterKind

namespace Game

/-- CR 122.1b / 702.13a: Keyword counters on `o` never grant `Keyword.intimidate`. -/
theorem keywordCounterAbilities_hasIntimidate_false (o : GameObject) :
    KeywordAbility.hasIntimidate (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .intimidate)
    CounterKind.grantedKeyword?_ne_intimidate o

/-- CR 122.1b / 702.13c: `keywordCounterAbilities o` always contains zero `Keyword.intimidate`
instances. -/
theorem keywordCounterAbilities_intimidate_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) (.mechanic .intimidate) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .intimidate)
    CounterKind.grantedKeyword?_ne_intimidate o

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.13a / 702.178b: Intimidate functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_intimidate (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.intimidate = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.13a: Any multiplicity of `Keyword.intimidate` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_intimidate_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.intimidate) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple (.mechanic .intimidate)) rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.intimidate`. -/
theorem resolveProtectionKeywords_hasIntimidate (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasIntimidate (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasIntimidate ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .intimidate) src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.intimidate`. -/
theorem resolveProtectionKeywords_countSimple_intimidate (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?)
      (.mechanic .intimidate) =
      KeywordAbility.countSimple ks (.mechanic .intimidate) :=
  resolveProtectionKeywords_countSimple (.mechanic .intimidate) src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.13a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded intimidate status. -/
theorem baseKeywordsWithCounters_lki_hasIntimidate (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasIntimidate (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasIntimidate o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .intimidate) g o hlki

/-- CR 708.2a / 122.1b / 702.13a: A face-down masked non-LKI object has no intimidate in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants
intimidate). -/
theorem baseKeywordsWithCounters_faceDown_hasIntimidate (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasIntimidate (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .intimidate)
    CounterKind.grantedKeyword?_ne_intimidate g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.13a: A face-up non-LKI object has intimidate in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has intimidate (regardless
of Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasIntimidate (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasIntimidate (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasIntimidate (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .intimidate)
    CounterKind.grantedKeyword?_ne_intimidate g o hlki hfd

/-- CR 113.7a / 702.13a: On an LKI snapshot, `Game.hasIntimidate` evaluates directly to
`KeywordAbility.hasIntimidate o.printed.keywords`. -/
theorem hasIntimidate_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasIntimidate o = KeywordAbility.hasIntimidate o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .intimidate) g o hlki

/-- CR 613.1f / 702.13a: `"loses all abilities"` (`AbilityRemoval.all`) removes intimidate. -/
theorem applyLayer6Removal_all_hasIntimidate (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasIntimidate (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .intimidate) trackKw isOnBf st

/-- CR 613.1f / 702.13a: `"loses indestructible"` leaves intimidate untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasIntimidate (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasIntimidate (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasIntimidate st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .intimidate) (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.13a: `"loses [keywords]"` removes intimidate when
`Keyword.intimidate ∈ ks`. -/
theorem applyLayer6Removal_loseIntimidate_hasIntimidate (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.intimidate ∈ ks) :
    KeywordAbility.hasIntimidate
      (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .intimidate) isOnBf ks st hmem

/-- CR 613.1f / 702.13a: `"loses [keywords]"` leaves intimidate untouched when
`Keyword.intimidate ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_intimidate (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.intimidate ∉ ks) :
    KeywordAbility.hasIntimidate
      (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasIntimidate st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .intimidate) trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.13c: Layer-6 ability removals never increase the count of intimidate
instances. -/
theorem applyLayer6Removal_countSimple_intimidate_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw
      (.mechanic .intimidate) ≤
      KeywordAbility.countSimple st.kw (.mechanic .intimidate) :=
  applyLayer6Removal_countSimple_le (.mechanic .intimidate) trackKw isOnBf rem st

/-- CR 613.1f / 702.13a: Any Layer-6 entry whose `addKw` contains intimidate grants intimidate to
the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasIntimidate_of_addIntimidate (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasIntimidate e.addKw = true) :
    KeywordAbility.hasIntimidate (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .intimidate) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.13c: Applying any Layer-6 entry preserves the single-instance intimidate
bound `countSimple ... (.mechanic .intimidate) ≤ 1`. -/
theorem applyLayer6Entry_countSimple_intimidate_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw
      (.mechanic .intimidate) ≤ 1 :=
  applyLayer6Entry_countSimple_le_one (.mechanic .intimidate) rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f / 702.13a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasIntimidate`. -/
theorem evalLayer6Fast_hasIntimidate_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasIntimidate (g.evalLayer6Fast o).kw =
      KeywordAbility.hasIntimidate (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasIntimidate (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed intimidate. -/
theorem mkLayer6InitState_masked_hasIntimidate (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasIntimidate
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .intimidate) mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1f / 702.13c: `mkLayer6InitState` produces at most as many intimidate instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_intimidate_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw (.mechanic .intimidate) ≤
      KeywordAbility.countSimple bc.keywords (.mechanic .intimidate) :=
  mkLayer6InitState_countSimple_le (.mechanic .intimidate) mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 613.1f / 702.13c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of intimidate instances. -/
theorem finalizeLayer6State_countSimple_intimidate_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      (.mechanic .intimidate) ≤
      KeywordAbility.countSimple st.kw (.mechanic .intimidate) :=
  finalizeLayer6State_countSimple_le (.mechanic .intimidate) g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.13c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... (.mechanic .intimidate) ≤ 1` across arbitrary numbers of grants,
counters, and removals. -/
theorem evalLayer6Loop_countSimple_intimidate_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      (.mechanic .intimidate) ≤ 1 :=
  evalLayer6Loop_countSimple_le_one (.mechanic .intimidate) rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur hle

/-- CR 613.1f / 702.13c: `runLayer6Entries` preserves
`countSimple ... (.mechanic .intimidate) ≤ 1` whenever `initState` has at most one intimidate
instance and `finalize` does not increase intimidate count. -/
theorem runLayer6Entries_countSimple_intimidate_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw (.mechanic .intimidate) ≤
      KeywordAbility.countSimple s.kw (.mechanic .intimidate))
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw (.mechanic .intimidate) ≤ 1 :=
  runLayer6Entries_countSimple_le_one (.mechanic .intimidate) rfl needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.13c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
intimidate instance on any object whose base card (or LKI snapshot) has at most one printed
intimidate instance, regardless of Auras, Equipment, static abilities, or continuous effects
in `g`. -/
theorem evalLayer6Aux_countSimple_intimidate_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      (.mechanic .intimidate) ≤ 1 :=
  evalLayer6Aux_countSimple_le_one (.mechanic .intimidate) rfl g needStaticsTs mode fuel o hle

/-- CR 702.13c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.intimidate`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed intimidate
instance (`hle`). -/
theorem evalLayer6Fast_intimidate_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw (.mechanic .intimidate) ≤ 1 :=
  evalLayer6Fast_countSimple_le_one (.mechanic .intimidate) rfl g o hle

/-- CR 702.13c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.intimidate`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed intimidate
instance (`hle`). -/
theorem evalLayer6_intimidate_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw (.mechanic .intimidate) ≤ 1 :=
  evalLayer6_countSimple_le_one (.mechanic .intimidate) rfl g o hle

/-- CR 702.13c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.intimidate`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed intimidate
instance (`hle`). -/
theorem currentKeywords_intimidate_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .intimidate) ≤ 1 :=
  currentKeywords_countSimple_le_one (.mechanic .intimidate) rfl g o hle

/-- CR 702.13c / 613.1f: Exact intimidate-instance count in `Game.currentKeywords g o` (`1` if
`g.hasIntimidate o = true` and `0` if `g.hasIntimidate o = false`) whenever `o`'s base card
(or LKI snapshot) has at most one printed intimidate instance (`hle`). -/
theorem currentKeywords_intimidate_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .intimidate) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .intimidate) =
      if g.hasIntimidate o then 1 else 0 :=
  currentKeywords_countSimple (.mechanic .intimidate) rfl g o hle

/-! ### 5. CR 702.13b & CR 105.2c — Combat Blocking Evasion (`Game.canBlock`) -/

/-- CR 702.13b: A creature with intimidate can't be blocked by a non-artifact creature that shares
no color with it. -/
theorem canBlock_false_of_intimidate_nonartifact_disjoint (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasIntimidate attacker = true)
    (hnonart : g.isArtifact blocker = false)
    (hdisj : (g.colors blocker).sharesColor (g.colors attacker) = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hatk, hnonart, hdisj]

/-- CR 702.13b: Equivalent per-color formulation — if `attacker` has intimidate, `blocker` is not
an artifact, and no color belongs to both `g.colors blocker` and `g.colors attacker`, then
`blocker` can't block `attacker`. -/
theorem canBlock_false_of_intimidate_nonartifact_no_shared_color (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasIntimidate attacker = true)
    (hnonart : g.isArtifact blocker = false)
    (hno : ∀ c : Color, (g.colors blocker).contains c = true →
      (g.colors attacker).contains c = false) :
    g.canBlock blocker attacker = false := by
  have hdisj : (g.colors blocker).sharesColor (g.colors attacker) = false := by
    apply Bool.eq_false_iff.mpr
    intro hsh
    rcases (ColorSet.sharesColor_iff (g.colors blocker) (g.colors attacker)).mp hsh with
      ⟨c, hb, ha⟩
    exact Bool.noConfusion ((hno c hb).symm.trans ha)
  exact canBlock_false_of_intimidate_nonartifact_disjoint g blocker attacker hatk hnonart hdisj

/-- CR 702.13b / 105.2c: A colorless creature with intimidate (including Devoid or face-down
creatures) can't be blocked by any non-artifact creature — even another colorless creature,
because colorless is not a color. -/
theorem canBlock_false_of_intimidate_colorless_attacker_nonartifact (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasIntimidate attacker = true)
    (hcol : (g.colors attacker).isColorless = true)
    (hnonart : g.isArtifact blocker = false) :
    g.canBlock blocker attacker = false :=
  canBlock_false_of_intimidate_nonartifact_disjoint g blocker attacker hatk hnonart
    (ColorSet.sharesColor_of_isColorless_right (g.colors blocker) hcol)

/-- CR 702.13b / 105.2c: A colorless non-artifact creature can't block any creature with
intimidate. -/
theorem canBlock_false_of_intimidate_colorless_blocker_nonartifact (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasIntimidate attacker = true)
    (hcol : (g.colors blocker).isColorless = true)
    (hnonart : g.isArtifact blocker = false) :
    g.canBlock blocker attacker = false :=
  canBlock_false_of_intimidate_nonartifact_disjoint g blocker attacker hatk hnonart
    (ColorSet.sharesColor_of_isColorless_left hcol (g.colors attacker))

/-- CR 702.13b (necessity): Every legal blocker of an attacking creature with intimidate must be
an artifact or share a color with the attacker. -/
theorem canBlock_intimidate_artifact_or_sharesColor (g : Game) (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasIntimidate attacker = true) :
    g.isArtifact blocker = true ∨
      (g.colors blocker).sharesColor (g.colors attacker) = true := by
  cases hart : g.isArtifact blocker with
  | true => exact Or.inl rfl
  | false =>
    cases hsh : (g.colors blocker).sharesColor (g.colors attacker) with
    | true => exact Or.inr rfl
    | false =>
      exact absurd
        ((canBlock_false_of_intimidate_nonartifact_disjoint g blocker attacker hatk hart hsh) ▸ h)
        Bool.noConfusion

/-- CR 702.13b (full necessity): Every legal blocker of an attacking creature with intimidate is
a creature that is either an artifact creature or shares at least one of the five colors with
the attacker. -/
theorem canBlock_intimidate_requires_artifact_or_shared_color_creature (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasIntimidate attacker = true) :
    g.isCreature blocker = true ∧
      (g.isArtifact blocker = true ∨
        ∃ c : Color, (g.colors blocker).contains c = true ∧
          (g.colors attacker).contains c = true) := by
  have hcr : g.isCreature blocker = true := by
    cases hcb : g.isCreature blocker with
    | true => rfl
    | false =>
      have hfalse : g.canBlock blocker attacker = false := by
        unfold canBlock
        simp [hcb]
      exact absurd (hfalse ▸ h) Bool.noConfusion
  refine ⟨hcr, ?_⟩
  rcases canBlock_intimidate_artifact_or_sharesColor g blocker attacker h hatk with hart | hsh
  · exact Or.inl hart
  · exact Or.inr ((ColorSet.sharesColor_iff (g.colors blocker) (g.colors attacker)).mp hsh)

/-- CR 702.13b / 105.2c: Every legal blocker of a colorless attacking creature with intimidate
must be an artifact creature. -/
theorem canBlock_intimidate_colorless_attacker_requires_artifact_creature (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasIntimidate attacker = true)
    (hcol : (g.colors attacker).isColorless = true) :
    g.isArtifact blocker = true ∧ g.isCreature blocker = true := by
  rcases canBlock_intimidate_requires_artifact_or_shared_color_creature g blocker attacker h hatk with
    ⟨hcr, hart | ⟨c, hb, ha⟩⟩
  · exact ⟨hart, hcr⟩
  · have hsh : (g.colors blocker).sharesColor (g.colors attacker) = true :=
      (ColorSet.sharesColor_iff _ _).mpr ⟨c, hb, ha⟩
    have hdisj : (g.colors blocker).sharesColor (g.colors attacker) = false :=
      ColorSet.sharesColor_of_isColorless_right (g.colors blocker) hcol
    exact absurd (hdisj.symm.trans hsh) Bool.noConfusion

/-- CR 702.13b (exact conjunct characterization): The intimidate evasion conjunct in
`Game.canBlock` holds if and only if whenever `attacker` has intimidate, `blocker` is an
artifact or shares at least one color with `attacker`. (This characterizes only the intimidate
conjunct; other blocking legality conditions and evasions in `Game.canBlock` still apply.) -/
theorem canBlock_intimidate_clause_iff (g : Game) (blocker attacker : GameObject) :
    (!g.hasIntimidate attacker || g.isArtifact blocker ||
      (g.colors blocker).sharesColor (g.colors attacker)) = true ↔
      (g.hasIntimidate attacker = true →
        g.isArtifact blocker = true ∨
          ∃ c : Color, (g.colors blocker).contains c = true ∧
            (g.colors attacker).contains c = true) := by
  rw [← ColorSet.sharesColor_iff]
  cases g.hasIntimidate attacker <;>
    cases g.isArtifact blocker <;>
    cases (g.colors blocker).sharesColor (g.colors attacker) <;>
    decide

/-- CR 702.13b (asymmetry): Unlike shadow, intimidate is one-directional — a blocker's own
intimidate imposes no blocking restriction when `attacker` does not have intimidate (the
intimidate conjunct in `Game.canBlock` holds vacuously). -/
theorem canBlock_intimidate_clause_of_no_attacker_intimidate (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasIntimidate attacker = false) :
    (!g.hasIntimidate attacker || g.isArtifact blocker ||
      (g.colors blocker).sharesColor (g.colors attacker)) = true := by
  simp [hatk]

/-- CR 702.13b: Any artifact blocker satisfies the intimidate conjunct in `Game.canBlock`
regardless of the attacker's or blocker's colors. -/
theorem canBlock_intimidate_clause_of_artifact_blocker (g : Game)
    (blocker attacker : GameObject)
    (hart : g.isArtifact blocker = true) :
    (!g.hasIntimidate attacker || g.isArtifact blocker ||
      (g.colors blocker).sharesColor (g.colors attacker)) = true := by
  simp [hart]

/-- CR 702.13b: Any blocker sharing some color `c` with `attacker` satisfies the intimidate
conjunct in `Game.canBlock` regardless of whether `blocker` is an artifact. -/
theorem canBlock_intimidate_clause_of_shared_color (g : Game)
    (blocker attacker : GameObject) (c : Color)
    (hb : (g.colors blocker).contains c = true)
    (ha : (g.colors attacker).contains c = true) :
    (!g.hasIntimidate attacker || g.isArtifact blocker ||
      (g.colors blocker).sharesColor (g.colors attacker)) = true := by
  have hsh : (g.colors blocker).sharesColor (g.colors attacker) = true :=
    (ColorSet.sharesColor_iff _ _).mpr ⟨c, hb, ha⟩
  simp [hsh]

end Game
end Mtg.Engine
