import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesCountedKeywordLayer6

/-!
# CR 702.130 Afflict AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesAfflictLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.130 (Afflict)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesCountedKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`). Generic cumulative `CountedKeyword` Layer-6 lemmas delegate to
`Mtg.Engine.Proofs.RulesCountedKeywordLayer6`.
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Afflict n` keyword ability (CR 702.130a). -/
def afflict (n : Nat) : KeywordAbility := .counted .afflict n

end Keyword

namespace KeywordAbility

/-- The CR 702.130a triggered ability expanded from `Afflict n`:
`"Whenever this creature becomes blocked, defending player loses N life."` -/
def afflictTrigger (n : Nat) : TriggeredAbility :=
  { word := .whenever
    pattern := .becomesBlocked (.sameAs .this)
    effect := {
      body := .life (.lose .defendingPlayer (.const (Int.ofNat n))) } }

/-- True when `ks` contains any `Afflict N` keyword ability (CR 702.130a). -/
def hasAfflict (ks : Array KeywordAbility) : Bool :=
  KeywordAbility.hasCounted .afflict ks

/-- Individual afflict values `n` for each `.counted .afflict n` instance in `ks`, preserving
order and multiplicity (CR 702.130a–b). -/
def afflictValues (ks : Array KeywordAbility) : Array Nat :=
  KeywordAbility.countedValues .afflict ks

/-- Total number of `Afflict N` instances in `ks` (CR 702.130b: each triggers separately). -/
def afflictCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countedCount .afflict ks

/-- Extract `n` when `tr` is the exact CR 702.130a Afflict trigger `afflictTrigger n`. -/
def afflictTriggerVal? (tr : TriggeredAbility) : Option Nat :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body, tr.isBackup with
  | .whenever, .becomesBlocked (.sameAs .this) 1, .perOccurrence, none, [.battlefield],
    .unlimited, [], [], .life (.lose .defendingPlayer (.const (Int.ofNat n))), false =>
    some n
  | _, _, _, _, _, _, _, _, _, _ => none

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Afflict N` keyword ability in Layer 6 (CR 702.130a). -/
def hasAfflict (g : Game) (o : GameObject) : Bool :=
  g.hasCounted .afflict o

/-- Individual afflict values for each `.counted .afflict n` instance currently on `o` in
Layer 6, preserving order and multiplicity (CR 702.130a–b). -/
def afflictValues (g : Game) (o : GameObject) : Array Nat :=
  g.countedValues .afflict o

/-- Number of `Afflict N` instances currently on `o` in Layer 6 (CR 702.130b). -/
def afflictCount (g : Game) (o : GameObject) : Nat :=
  g.countedCount .afflict o

end Game

/-! ### 1. CR 702.130a — AST, Canonical Name, Tag Matching, Expansion & Layer-3 Invariance -/

namespace CountedKeyword

/-- CR 702.130a: Canonical Oracle text name of `CountedKeyword.afflict`. -/
theorem afflict_oracleName : CountedKeyword.afflict.oracleName = "afflict" := rfl

/-- CR 702.130a: `CountedKeyword.afflict` belongs to `CountedKeyword.all`. -/
theorem afflict_mem_all : CountedKeyword.afflict ∈ CountedKeyword.all :=
  CountedKeyword.mem_all .afflict

/-- CR 702.130a: `CountedKeyword.ofOracle?` parses `"afflict"` to `some .afflict`. -/
theorem afflict_ofOracle? : CountedKeyword.ofOracle? "afflict" = some .afflict := rfl

/-- CR 702.130b: Multiple instances of afflict are cumulative (`CountedKeyword.isCumulative = true`). -/
theorem afflict_isCumulative : CountedKeyword.afflict.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

/-- CR 702.130a: Canonical Oracle text name of `ParamKeywordTag.counted .afflict`. -/
theorem counted_afflict_oracleName :
    (ParamKeywordTag.counted .afflict).oracleName = "afflict" := rfl

/-- CR 702.130a: `ParamKeywordTag.ofOracle?` parses `"afflict"` to `some (.counted .afflict)`. -/
theorem counted_afflict_ofOracle? :
    ParamKeywordTag.ofOracle? "afflict" = some (.counted .afflict) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "afflict".trimAscii.copy = "afflict" :=
    trimAscii_copy_eq_self_of_no_ws "afflict" (by decide)
  have hlow : "afflict".map Char.toLower = "afflict" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.130a: `ParamKeywordTag.ofOracle?` parses capitalized Oracle text `"Afflict"` to
`some (.counted .afflict)`. -/
theorem counted_afflict_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Afflict" = some (.counted .afflict) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Afflict".trimAscii.copy = "Afflict" :=
    trimAscii_copy_eq_self_of_no_ws "Afflict" (by decide)
  have hlow : "Afflict".map Char.toLower = "afflict" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.130a: Layer-3 text-changing effects leave `CountedKeyword.afflict`
unchanged. -/
theorem applyTextChanges_countedKeyword_afflict (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.afflict = CountedKeyword.afflict := rfl

/-- CR 612.2 / 613.1c / 702.130a: Layer-3 text-changing effects leave `KeywordAbility.counted .afflict n`
completely unchanged. -/
theorem applyTextChanges_afflict (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .afflict n) =
      KeywordAbility.counted .afflict n :=
  applyTextChanges_counted .afflict tcs n

/-- CR 612.2 / 613.1c / 702.130a: Empty Layer-3 text changes leave `KeywordAbility.afflictTrigger n`
unchanged. -/
theorem applyTextChanges_empty_afflictTrigger (n : Nat) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.afflictTrigger n) =
      KeywordAbility.afflictTrigger n := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.130b: Multiple instances of afflict on the same creature trigger separately. -/
theorem afflict_isCumulative (n : Nat) :
    (KeywordAbility.counted .afflict n).isCumulative = true := rfl

/-- CR 702.130a: Keyword-tag matching for `Afflict N`. -/
theorem matchesTag_afflict (n : Nat) :
    (KeywordAbility.counted .afflict n).matchesTag (.param (.counted .afflict)) = true := rfl

/-- CR 702.130a: `Afflict N` never matches any `SimpleKeyword` tag. -/
theorem matchesTag_afflict_simple_false (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.counted .afflict n).matchesTag (.simple sk) = false := rfl

/-- CR 702.130a: `Afflict N` matches a parameterized tag `.param pt` iff `pt = .counted .afflict`. -/
theorem matchesTag_afflict_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.counted .afflict n).matchesTag (.param pt) = true ↔ pt = .counted .afflict :=
  matchesTag_counted_param_iff .afflict n pt

/-- CR 702.130a: A `KeywordAbility` matches `.param (.counted .afflict)` iff it is `.counted .afflict n`
for some `n : Nat`. -/
theorem matchesTag_eq_param_afflict_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .afflict)) = true ↔ ∃ n, kw = .counted .afflict n :=
  matchesTag_eq_param_counted_iff .afflict rfl kw

/-- CR 702.130a: `KeywordAbility.hasTag ks (.param (.counted .afflict))` agrees identically with
`KeywordAbility.hasAfflict ks`. -/
theorem hasTag_afflict_eq_hasAfflict (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .afflict)) = KeywordAbility.hasAfflict ks :=
  hasTag_counted_eq_hasCounted .afflict rfl ks

/-- CR 702.130a: `Afflict N` expands purely to its `"becomes blocked"` defending-player life-loss
triggered ability (`afflictTrigger n`). -/
theorem expand_afflict_triggered (n : Nat) :
    (KeywordAbility.expand (.counted .afflict n)).triggeredAbilities = #[afflictTrigger n] ∧
    (KeywordAbility.expand (.counted .afflict n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .afflict n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .afflict n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .afflict n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .afflict n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .afflict n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.130a / 508.3a / 509.3c / 603.10: Afflict's `"becomes blocked"` trigger pattern is
neither a look-back trigger nor an attack trigger. -/
theorem expand_afflict_pattern_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .afflict n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, false)] := by
  rw [(expand_afflict_triggered n).1]
  simp [afflictTrigger, TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger]

/-- CR 702.130a / 113.6 / 115.10a / 509.3c / 603.2c / 603.4 / 605.1b:
Structural contract of `afflictTrigger n`. -/
theorem afflictTrigger_fields (n : Nat) :
    (afflictTrigger n).word = .whenever ∧
    (afflictTrigger n).pattern = .becomesBlocked (.sameAs .this) ∧
    (afflictTrigger n).grouping = .perOccurrence ∧
    (afflictTrigger n).interveningIf? = none ∧
    (afflictTrigger n).activeZones = #[.battlefield] ∧
    (afflictTrigger n).limit = .unlimited ∧
    (afflictTrigger n).effect.targets = .none ∧
    (afflictTrigger n).effect.body =
      .life (.lose .defendingPlayer (.const (Int.ofNat n))) ∧
    (afflictTrigger n).onceEachTurn = false ∧
    (afflictTrigger n).onceEver = false ∧
    (afflictTrigger n).optionalOnceEachTurn = false ∧
    (afflictTrigger n).isManaAbility = false ∧
    (afflictTrigger n).isManaSpentCastScry = false := by
  have hmana : (afflictTrigger n).isManaAbility = false := by
    simp [afflictTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

/-- `afflictTriggerVal?` recovers `some n` from `afflictTrigger n`. -/
theorem afflictTriggerVal?_afflictTrigger (n : Nat) :
    afflictTriggerVal? (afflictTrigger n) = some n := rfl

/-- `afflictTriggerVal? tr = some n` iff `tr = afflictTrigger n`. -/
theorem afflictTriggerVal?_eq_some_iff (tr : TriggeredAbility) (n : Nat) :
    afflictTriggerVal? tr = some n ↔ tr = afflictTrigger n := by
  constructor
  · intro h
    rcases tr with ⟨word, pat, grp, intIf, zones, lim, ⟨⟨slots, cross⟩, body⟩, isBak⟩
    unfold afflictTriggerVal? at h
    dsimp only at h
    split at h
    · rename_i k hzones hslots hcross
      injection h with hnk
      subst hnk
      have hz : zones = #[.battlefield] := Array.ext' hzones
      have hs : slots = #[] := Array.ext' hslots
      have hc : cross = #[] := Array.ext' hcross
      rw [hz, hs, hc]
      rfl
    · exact nomatch h
  · rintro rfl
    exact afflictTriggerVal?_afflictTrigger n

/-- `afflictTrigger` is injective in `n`. -/
theorem afflictTrigger_injective {n m : Nat}
    (h : afflictTrigger n = afflictTrigger m) : n = m := by
  have h1 := congrArg afflictTriggerVal? h
  simp [afflictTriggerVal?_afflictTrigger] at h1
  exact h1

/-- CR 612.2 / 613.1c / 702.130a–b: Layer-3 text-changing effects preserve `afflictValues`. -/
theorem afflictValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.afflictValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.afflictValues ks :=
  countedValues_applyTextChanges .afflict tcs ks

/-- CR 612.2 / 613.1c / 702.130b: Layer-3 text-changing effects preserve `afflictCount`. -/
theorem afflictCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.afflictCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.afflictCount ks :=
  countedCount_applyTextChanges .afflict tcs ks

/-- CR 612.2 / 613.1c / 702.130a: Layer-3 text-changing effects neither add nor remove Afflict. -/
theorem hasAfflict_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasAfflict (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasAfflict ks :=
  hasCounted_applyTextChanges .afflict tcs ks

/-! ### 2. CR 702.130b — Cumulativity & Multiplicity Preservation -/

theorem afflictCount_eq_afflictValues_size (ks : Array KeywordAbility) :
    KeywordAbility.afflictCount ks = (KeywordAbility.afflictValues ks).size :=
  countedCount_eq_countedValues_size .afflict ks

theorem hasAfflict_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasAfflict ks = true ↔ ∃ n, KeywordAbility.counted .afflict n ∈ ks :=
  hasCounted_iff_exists_mem .afflict ks

theorem afflictCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.afflictCount ks ↔ KeywordAbility.hasAfflict ks = true :=
  countedCount_pos_iff .afflict ks

theorem add_afflict (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted .afflict n) = ks.push (.counted .afflict n) :=
  add_counted .afflict rfl ks n

theorem afflictValues_add_afflict (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.afflictValues (KeywordAbility.add ks (.counted .afflict n)) =
      (KeywordAbility.afflictValues ks).push n :=
  countedValues_add_counted .afflict rfl ks n

theorem afflictValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.afflictValues (KeywordAbility.add ks k) =
      match k with
      | .counted .afflict n => (KeywordAbility.afflictValues ks).push n
      | _ => KeywordAbility.afflictValues ks := by
  change KeywordAbility.countedValues .afflict (KeywordAbility.add ks k) = _
  rw [countedValues_add .afflict rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem afflictCount_add_afflict (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.afflictCount (KeywordAbility.add ks (.counted .afflict n)) =
      KeywordAbility.afflictCount ks + 1 :=
  countedCount_add_counted .afflict rfl ks n

theorem afflictCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.afflictCount (KeywordAbility.add ks k) =
      KeywordAbility.afflictCount ks + match k with | .counted .afflict _ => 1 | _ => 0 := by
  change KeywordAbility.countedCount .afflict (KeywordAbility.add ks k) = _
  rw [countedCount_add .afflict rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem merge_afflict_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .afflict n] #[.counted .afflict m] =
      #[.counted .afflict n, .counted .afflict m] :=
  merge_counted_preserves_multiplicity .afflict rfl n m

theorem afflictValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.afflictValues (KeywordAbility.merge a b) =
      KeywordAbility.afflictValues a ++ KeywordAbility.afflictValues b :=
  countedValues_merge .afflict rfl a b

theorem merge_hasAfflict_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasAfflict (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasAfflict a = true ∨ KeywordAbility.hasAfflict b = true :=
  merge_hasCounted_iff .afflict rfl a b

theorem afflictCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.afflictCount (KeywordAbility.merge a b) =
      KeywordAbility.afflictCount a + KeywordAbility.afflictCount b :=
  countedCount_merge .afflict rfl a b

theorem afflictCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.afflictCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.afflictCount ks) 0 :=
  countedCount_mergeAll .afflict rfl kss

theorem expandAll_append_triggeredAbilities_af (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).triggeredAbilities =
      (KeywordAbility.expandAll a).triggeredAbilities ++
        (KeywordAbility.expandAll b).triggeredAbilities :=
  expandAll_append_triggeredAbilities a b

theorem expandAll_push_afflict_triggeredAbilities (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted .afflict n))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (afflictTrigger n) :=
  expandAll_push_counted_triggeredAbilities .afflict afflictTrigger (fun _ => rfl) ks n

theorem expandAll_replicate_afflict_triggeredAbilities (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted .afflict n))).triggeredAbilities =
      Array.replicate k (afflictTrigger n) :=
  expandAll_replicate_counted_triggeredAbilities .afflict afflictTrigger (fun _ => rfl) k n

theorem expandAll_map_afflict_triggeredAbilities (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted .afflict))).triggeredAbilities =
      ns.map afflictTrigger :=
  expandAll_map_counted_triggeredAbilities .afflict afflictTrigger (fun _ => rfl) ns

end KeywordAbility

namespace EventObject

theorem hasAfflict_iff_mem (eo : EventObject) :
    KeywordAbility.hasAfflict eo.keywords = true ↔ ∃ n, KeywordAbility.counted .afflict n ∈ eo.keywords :=
  KeywordAbility.hasAfflict_iff_exists_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Afflict Keyword Counters -/

namespace CounterKind

theorem grantedKeyword?_ne_afflict (ck : CounterKind) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted .afflict n) :=
  CounterKind.grantedKeyword?_ne_counted ck .afflict n

end CounterKind

namespace Game

theorem keywordCounterAbilities_afflictValues_empty (o : GameObject) :
    KeywordAbility.afflictValues (Game.keywordCounterAbilities o) = #[] :=
  keywordCounterAbilities_countedValues_empty .afflict rfl o

theorem keywordCounterAbilities_hasAfflict_false (o : GameObject) :
    KeywordAbility.hasAfflict (Game.keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasCounted_false .afflict rfl o

theorem keywordCounterAbilities_afflictCount_zero (o : GameObject) :
    KeywordAbility.afflictCount (Game.keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countedCount_zero .afflict rfl o

/-! ### 4. Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot Consistency -/

theorem keywordFunctionsInZone_afflict (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .afflict n) = (zk == .battlefield) := by
  cases zk <;> rfl

theorem expandedKeywordTriggers_afflict_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .afflict n] =
      (KeywordAbility.expand (.counted .afflict n)).triggeredAbilities := rfl

theorem expandedKeywordTriggers_afflict_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .afflict n, .counted .afflict m] =
      (KeywordAbility.expand (.counted .afflict n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .afflict m)).triggeredAbilities := rfl

theorem expandedKeywordTriggers_append_af (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b :=
  expandedKeywordTriggers_append_counted a b

theorem expandedKeywordTriggers_push_afflict (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted .afflict n)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.afflictTrigger n) :=
  expandedKeywordTriggers_push_counted .afflict KeywordAbility.afflictTrigger (fun _ => rfl) ks n

theorem expandedKeywordTriggers_afflict_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.counted .afflict n)) =
      Array.replicate k (KeywordAbility.afflictTrigger n) :=
  expandedKeywordTriggers_counted_replicate .afflict KeywordAbility.afflictTrigger (fun _ => rfl) k n

theorem expandedKeywordTriggers_afflict_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted .afflict)) =
      ns.map KeywordAbility.afflictTrigger :=
  expandedKeywordTriggers_counted_map .afflict KeywordAbility.afflictTrigger (fun _ => rfl) ns

private theorem expand_nonAfflict_afflictTriggerVal?_empty (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .afflict n) :
    (KeywordAbility.expand k).triggeredAbilities.filterMap KeywordAbility.afflictTriggerVal? = #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk => cases mk <;> rfl
    | playtest pk => cases pk <;> rfl
    | _ => rfl
  | playtest pk => cases pk <;> rfl
  | counted ck n =>
    cases ck with
    | afflict => exact absurd rfl (hnon n)
    | _ => rfl
  | mayhem cost =>
    dsimp only [KeywordAbility.expand]
    split <;> rfl
  | _ => rfl

theorem expandedKeywordTriggers_filterMap_afflictTriggerVal? (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filterMap KeywordAbility.afflictTriggerVal? =
      KeywordAbility.afflictValues ks :=
  expandedKeywordTriggers_filterMap_countedTriggerVal? .afflict KeywordAbility.afflictTrigger
    KeywordAbility.afflictTriggerVal? (fun _ => rfl) KeywordAbility.afflictTriggerVal?_afflictTrigger
    expand_nonAfflict_afflictTriggerVal?_empty ks

theorem mem_expandedKeywordTriggers_afflict_of_mem {ks : Array KeywordAbility} {n : Nat}
    (hmem : KeywordAbility.counted .afflict n ∈ ks) :
    KeywordAbility.afflictTrigger n ∈ expandedKeywordTriggers ks :=
  mem_expandedKeywordTriggers_counted_of_mem .afflict KeywordAbility.afflictTrigger
    KeywordAbility.afflictTriggerVal? (fun _ => rfl) KeywordAbility.afflictTriggerVal?_afflictTrigger
    KeywordAbility.afflictTriggerVal?_eq_some_iff expand_nonAfflict_afflictTriggerVal?_empty hmem

theorem resolveProtectionKeywords_afflictValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.afflictValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.afflictValues ks :=
  resolveProtectionKeywords_countedValues .afflict src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_afflictCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.afflictCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.afflictCount ks :=
  resolveProtectionKeywords_countedCount .afflict src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_hasAfflict (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasAfflict (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasAfflict ks :=
  resolveProtectionKeywords_hasCounted .afflict src ks dropUnchosen cmdId?

theorem baseKeywordsWithCounters_lki_afflictValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.afflictValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.afflictValues o.printed.keywords :=
  baseKeywordsWithCounters_lki_countedValues .afflict g o hlki

theorem baseKeywordsWithCounters_faceDown_afflictValues_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.afflictValues (g.baseKeywordsWithCounters o) = #[] :=
  baseKeywordsWithCounters_faceDown_countedValues_empty .afflict rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceDown_no_afflict (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasAfflict (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.afflictCount (g.baseKeywordsWithCounters o) = 0 :=
  baseKeywordsWithCounters_faceDown_no_counted .afflict rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_afflictValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.afflictValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.afflictValues (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedValues .afflict rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_afflictCount_and_has (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.afflictCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.afflictCount (g.baseCard o).keywords ∧
    KeywordAbility.hasAfflict (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasAfflict (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedCount_and_has .afflict rfl g o hlki hfd

theorem afflictValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.afflictValues o = KeywordAbility.afflictValues o.printed.keywords :=
  countedValues_lkiSnapshot .afflict g o hlki

theorem hasAfflict_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasAfflict o = KeywordAbility.hasAfflict o.printed.keywords ∧
    g.afflictCount o = KeywordAbility.afflictCount o.printed.keywords :=
  hasCounted_and_count_lkiSnapshot .afflict g o hlki

theorem afflictValues_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.afflictValues (lkiEventObjectAsGameObject eo) =
      KeywordAbility.afflictValues eo.keywords :=
  countedValues_lkiEventObjectAsGameObject .afflict rfl g eo

theorem hasAfflict_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasAfflict (lkiEventObjectAsGameObject eo) = KeywordAbility.hasAfflict eo.keywords ∧
    g.afflictCount (lkiEventObjectAsGameObject eo) = KeywordAbility.afflictCount eo.keywords :=
  hasCounted_and_count_lkiEventObjectAsGameObject .afflict rfl g eo

theorem mkLayer6InitState_masked_no_afflict (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.afflictValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasAfflict
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.afflictCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false :=
  mkLayer6InitState_masked_no_counted .afflict mode trackKw o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

theorem mkLayer6InitState_faceUp_afflict (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.afflictValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.afflictValues bc.keywords ∧
    KeywordAbility.afflictCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.afflictCount bc.keywords ∧
    KeywordAbility.hasAfflict
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasAfflict bc.keywords :=
  mkLayer6InitState_faceUp_counted .afflict mode trackKw hnotStat o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

theorem applyLayer6Removal_all_no_afflict (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.afflictValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasAfflict (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.afflictCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false :=
  applyLayer6Removal_all_no_counted .afflict trackKw isOnBf st

theorem applyLayer6Removal_loseIndestructible_preserves_afflict (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.afflictValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.afflictValues st.kw :=
  applyLayer6Removal_loseIndestructible_preserves_counted .afflict trackKw isOnBf st

theorem applyLayer6Removal_loseKeywords_afflictValues (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.afflictValues
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.afflictValues st.kw).filter (fun n => !ks.contains (.counted .afflict n)) :=
  applyLayer6Removal_loseKeywords_countedValues .afflict isOnBf ks st

theorem applyLayer6Removal_loseKeywords_preserves_afflict (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasAfflict ks = false) :
    KeywordAbility.afflictValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.afflictValues st.kw :=
  applyLayer6Removal_loseKeywords_preserves_counted .afflict trackKw isOnBf ks st hno

theorem applyLayer6Removal_afflictCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.afflictCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.afflictCount st.kw :=
  applyLayer6Removal_countedCount_le .afflict trackKw isOnBf rem st

theorem applyLayer6Entry_hasAfflict_of_addAfflict (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasAfflict e.addKw = true) :
    KeywordAbility.hasAfflict (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasCounted_of_addCounted .afflict rfl mode isOnBf tsOf cur e hadd

theorem applyLayer6Entry_afflict_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.afflictValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.afflictValues cur.kw ++ KeywordAbility.afflictValues e.addKw ∧
    KeywordAbility.afflictCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.afflictCount cur.kw + KeywordAbility.afflictCount e.addKw :=
  applyLayer6Entry_counted_of_no_removal .afflict rfl mode isOnBf tsOf cur e hrem

theorem finalizeLayer6State_afflictCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.afflictCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.afflictCount st.kw :=
  finalizeLayer6State_countedCount_le .afflict g mode trackKw o bc oTcs intrinsicLandMana
    peerStaticsOf? st

theorem finalizeLayer6State_full_afflict_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ n, KeywordAbility.counted .afflict n ∈ fin.kw →
      KeywordAbility.afflictTrigger n ∈ fin.triggers :=
  finalizeLayer6State_full_counted_triggers .afflict KeywordAbility.afflictTrigger
    KeywordAbility.afflictTriggerVal? (fun _ => rfl) KeywordAbility.afflictTriggerVal?_afflictTrigger
    KeywordAbility.afflictTriggerVal?_eq_some_iff expand_nonAfflict_afflictTriggerVal?_empty
    g o bc oTcs intrinsicLandMana peerStaticsOf? st

theorem finalizeLayer6State_full_afflictTriggerVals_ge (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.afflictCount fin.kw ≤
      (fin.triggers.filterMap KeywordAbility.afflictTriggerVal?).size :=
  finalizeLayer6State_full_countedTriggerVals_ge .afflict KeywordAbility.afflictTrigger
    KeywordAbility.afflictTriggerVal? (fun _ => rfl) KeywordAbility.afflictTriggerVal?_afflictTrigger
    expand_nonAfflict_afflictTriggerVal?_empty g o bc oTcs intrinsicLandMana peerStaticsOf? st

theorem evalLayer6Fast_hasAfflict_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasAfflict (g.evalLayer6Fast o).kw =
      KeywordAbility.hasAfflict (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasAfflict (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_afflictValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.afflictValues (g.evalLayer6Fast o).kw =
      KeywordAbility.afflictValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.afflictValues (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_afflictCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.afflictCount (g.evalLayer6Fast o).kw =
      KeywordAbility.afflictCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.afflictCount (g.evalLayer6Fast_kw o)

theorem triggeredAbilities_eq_evalLayer6_afflict (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

theorem snapshot_hasAfflict_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasAfflict (g.snapshot o).keywords =
      KeywordAbility.hasAfflict (g.evalLayer6Fast o).kw := rfl

theorem snapshot_hasAfflict_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasAfflict (g.snapshot o).keywords =
      KeywordAbility.hasAfflict (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasAfflict_eq_evalLayer6 g o

theorem snapshot_afflictValues_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.afflictValues (g.snapshot o).keywords =
      KeywordAbility.afflictValues (g.evalLayer6Fast o).kw := rfl

theorem snapshot_afflictValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.afflictValues (g.snapshot o).keywords =
      KeywordAbility.afflictValues (g.evalLayer6 o).kw :=
  evalLayer6Fast_afflictValues_eq_evalLayer6 g o

theorem snapshot_afflictCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.afflictCount (g.snapshot o).keywords =
      KeywordAbility.afflictCount (g.evalLayer6Fast o).kw := rfl

theorem snapshot_afflictCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.afflictCount (g.snapshot o).keywords =
      KeywordAbility.afflictCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_afflictCount_eq_evalLayer6 g o

theorem snapshot_triggeredAbilities_eq_evalLayer6_afflict (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

end Game
end Mtg.Engine
