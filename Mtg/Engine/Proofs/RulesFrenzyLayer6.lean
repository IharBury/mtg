import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesCountedKeywordLayer6

/-!
# CR 702.68 Frenzy AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesFrenzyLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.68 (Frenzy)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesCountedKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`). Generic cumulative `CountedKeyword` Layer-6 lemmas delegate to
`Mtg.Engine.Proofs.RulesCountedKeywordLayer6`.
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Frenzy n` keyword ability (CR 702.68a). -/
def frenzy (n : Nat) : KeywordAbility := .counted .frenzy n

end Keyword

namespace KeywordAbility

/-- The CR 702.68a triggered ability expanded from `Frenzy n`:
`"Whenever this creature attacks and isn't blocked, it gets +N/+0 until end of turn."` -/
def frenzyTrigger (n : Nat) : TriggeredAbility :=
  { word := .whenever
    pattern := .attackersUnblocked (.sameAs .this) .any
    effect := { body := Instruction.pumpFixed .this (Int.ofNat n) 0 } }

/-- True when `ks` contains any `Frenzy N` keyword ability (CR 702.68a). -/
def hasFrenzy (ks : Array KeywordAbility) : Bool :=
  KeywordAbility.hasCounted .frenzy ks

/-- Individual frenzy values `n` for each `.counted .frenzy n` instance in `ks`, preserving
order and multiplicity (CR 702.68a–b). -/
def frenzyValues (ks : Array KeywordAbility) : Array Nat :=
  KeywordAbility.countedValues .frenzy ks

/-- Total number of `Frenzy N` instances in `ks` (CR 702.68b: each triggers separately). -/
def frenzyCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countedCount .frenzy ks

/-- Extract `n` when `tr` is the exact CR 702.68a Frenzy trigger `frenzyTrigger n`. -/
def frenzyTriggerVal? (tr : TriggeredAbility) : Option Nat :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body, tr.isBackup with
  | .whenever, .attackersUnblocked (.sameAs .this) .any, .perOccurrence, none,
    [.battlefield], .unlimited, [], [],
    .installEffect (.applyContinuous .untilEndOfTurn .this
      (.modifyPT (.const (Int.ofNat n)) (.const 0))), false => some n
  | _, _, _, _, _, _, _, _, _, _ => none

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Frenzy N` keyword ability in Layer 6 (CR 702.68a). -/
def hasFrenzy (g : Game) (o : GameObject) : Bool :=
  g.hasCounted .frenzy o

/-- Individual frenzy values for each `.counted .frenzy n` instance currently on `o` in Layer 6,
preserving order and multiplicity (CR 702.68a–b). -/
def frenzyValues (g : Game) (o : GameObject) : Array Nat :=
  g.countedValues .frenzy o

/-- Number of `Frenzy N` instances currently on `o` in Layer 6 (CR 702.68b). -/
def frenzyCount (g : Game) (o : GameObject) : Nat :=
  g.countedCount .frenzy o

end Game

/-! ### 1. CR 702.68a — AST, Canonical Name, Tag Matching, Expansion & Layer-3 Invariance -/

namespace CountedKeyword

theorem frenzy_oracleName : CountedKeyword.frenzy.oracleName = "frenzy" := rfl

theorem frenzy_mem_all : CountedKeyword.frenzy ∈ CountedKeyword.all :=
  CountedKeyword.mem_all .frenzy

theorem frenzy_ofOracle? : CountedKeyword.ofOracle? "frenzy" = some .frenzy := rfl

theorem frenzy_isCumulative : CountedKeyword.frenzy.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

theorem counted_frenzy_oracleName :
    (ParamKeywordTag.counted .frenzy).oracleName = "frenzy" := rfl

theorem counted_frenzy_ofOracle? :
    ParamKeywordTag.ofOracle? "frenzy" = some (.counted .frenzy) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "frenzy".trimAscii.copy = "frenzy" :=
    trimAscii_copy_eq_self_of_no_ws "frenzy" (by decide)
  have hlow : "frenzy".map Char.toLower = "frenzy" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

theorem counted_frenzy_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Frenzy" = some (.counted .frenzy) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Frenzy".trimAscii.copy = "Frenzy" :=
    trimAscii_copy_eq_self_of_no_ws "Frenzy" (by decide)
  have hlow : "Frenzy".map Char.toLower = "frenzy" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

theorem applyTextChanges_countedKeyword_frenzy (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.frenzy = CountedKeyword.frenzy := rfl

theorem applyTextChanges_frenzy (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .frenzy n) =
      KeywordAbility.counted .frenzy n :=
  applyTextChanges_counted .frenzy tcs n

theorem applyTextChanges_empty_frenzyTrigger (n : Nat) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.frenzyTrigger n) =
      KeywordAbility.frenzyTrigger n := rfl

end HasTextChange

namespace KeywordAbility

theorem frenzy_isCumulative (n : Nat) :
    (KeywordAbility.counted .frenzy n).isCumulative = true := rfl

theorem matchesTag_frenzy (n : Nat) :
    (KeywordAbility.counted .frenzy n).matchesTag (.param (.counted .frenzy)) = true := rfl

theorem matchesTag_frenzy_simple_false (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.counted .frenzy n).matchesTag (.simple sk) = false := rfl

theorem matchesTag_frenzy_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.counted .frenzy n).matchesTag (.param pt) = true ↔ pt = .counted .frenzy :=
  matchesTag_counted_param_iff .frenzy n pt

theorem matchesTag_eq_param_frenzy_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .frenzy)) = true ↔ ∃ n, kw = .counted .frenzy n :=
  matchesTag_eq_param_counted_iff .frenzy rfl kw

theorem hasTag_frenzy_eq_hasFrenzy (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .frenzy)) = KeywordAbility.hasFrenzy ks :=
  hasTag_counted_eq_hasCounted .frenzy rfl ks

theorem expand_frenzy_triggered (n : Nat) :
    (KeywordAbility.expand (.counted .frenzy n)).triggeredAbilities = #[frenzyTrigger n] ∧
    (KeywordAbility.expand (.counted .frenzy n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .frenzy n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .frenzy n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .frenzy n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .frenzy n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .frenzy n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem expand_frenzy_pattern_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .frenzy n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, false)] := by
  rw [(expand_frenzy_triggered n).1]
  simp [frenzyTrigger, TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger]

theorem frenzyTrigger_fields (n : Nat) :
    (frenzyTrigger n).word = .whenever ∧
    (frenzyTrigger n).pattern = .attackersUnblocked (.sameAs .this) .any ∧
    (frenzyTrigger n).grouping = .perOccurrence ∧
    (frenzyTrigger n).interveningIf? = none ∧
    (frenzyTrigger n).activeZones = #[.battlefield] ∧
    (frenzyTrigger n).limit = .unlimited ∧
    (frenzyTrigger n).effect.targets = .none ∧
    (frenzyTrigger n).effect.body =
      .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT (.const (Int.ofNat n)) (.const 0))) ∧
    (frenzyTrigger n).onceEachTurn = false ∧
    (frenzyTrigger n).onceEver = false ∧
    (frenzyTrigger n).optionalOnceEachTurn = false ∧
    (frenzyTrigger n).isManaAbility = false ∧
    (frenzyTrigger n).isManaSpentCastScry = false := by
  have hmana : (frenzyTrigger n).isManaAbility = false := by
    simp [frenzyTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

theorem frenzyTriggerVal?_frenzyTrigger (n : Nat) :
    frenzyTriggerVal? (frenzyTrigger n) = some n := rfl

theorem frenzyTriggerVal?_eq_some_iff (tr : TriggeredAbility) (n : Nat) :
    frenzyTriggerVal? tr = some n ↔ tr = frenzyTrigger n := by
  constructor
  · intro h
    rcases tr with ⟨word, pat, grp, intIf, zones, lim, ⟨⟨slots, cross⟩, body⟩, isBak⟩
    unfold frenzyTriggerVal? at h
    dsimp only at h
    split at h
    · rename_i m hzones hslots hcross
      injection h with hnm
      subst hnm
      have hz : zones = #[.battlefield] := Array.ext' hzones
      have hs : slots = #[] := Array.ext' hslots
      have hc : cross = #[] := Array.ext' hcross
      rw [hz, hs, hc]
      rfl
    · exact nomatch h
  · rintro rfl
    rfl

theorem frenzyTrigger_injective {n m : Nat} (h : frenzyTrigger n = frenzyTrigger m) : n = m := by
  have h1 := congrArg frenzyTriggerVal? h
  simp [frenzyTriggerVal?_frenzyTrigger] at h1
  exact h1

theorem frenzyValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.frenzyValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.frenzyValues ks :=
  countedValues_applyTextChanges .frenzy tcs ks

theorem frenzyCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.frenzyCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.frenzyCount ks :=
  countedCount_applyTextChanges .frenzy tcs ks

theorem hasFrenzy_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasFrenzy (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasFrenzy ks :=
  hasCounted_applyTextChanges .frenzy tcs ks

/-! ### 2. CR 702.68b — Cumulativity & Multiplicity Preservation -/

theorem frenzyCount_eq_frenzyValues_size (ks : Array KeywordAbility) :
    KeywordAbility.frenzyCount ks = (KeywordAbility.frenzyValues ks).size :=
  countedCount_eq_countedValues_size .frenzy ks

theorem hasFrenzy_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasFrenzy ks = true ↔ ∃ n, KeywordAbility.counted .frenzy n ∈ ks :=
  hasCounted_iff_exists_mem .frenzy ks

theorem frenzyCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.frenzyCount ks ↔ KeywordAbility.hasFrenzy ks = true :=
  countedCount_pos_iff .frenzy ks

theorem add_frenzy (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted .frenzy n) = ks.push (.counted .frenzy n) :=
  add_counted .frenzy rfl ks n

theorem frenzyValues_add_frenzy (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.frenzyValues (KeywordAbility.add ks (.counted .frenzy n)) =
      (KeywordAbility.frenzyValues ks).push n :=
  countedValues_add_counted .frenzy rfl ks n

theorem frenzyValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.frenzyValues (KeywordAbility.add ks k) =
      match k with
      | .counted .frenzy n => (KeywordAbility.frenzyValues ks).push n
      | _ => KeywordAbility.frenzyValues ks := by
  change KeywordAbility.countedValues .frenzy (KeywordAbility.add ks k) = _
  rw [countedValues_add .frenzy rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem frenzyCount_add_frenzy (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.frenzyCount (KeywordAbility.add ks (.counted .frenzy n)) =
      KeywordAbility.frenzyCount ks + 1 :=
  countedCount_add_counted .frenzy rfl ks n

theorem frenzyCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.frenzyCount (KeywordAbility.add ks k) =
      KeywordAbility.frenzyCount ks + match k with | .counted .frenzy _ => 1 | _ => 0 := by
  change KeywordAbility.countedCount .frenzy (KeywordAbility.add ks k) = _
  rw [countedCount_add .frenzy rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem merge_frenzy_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .frenzy n] #[.counted .frenzy m] =
      #[.counted .frenzy n, .counted .frenzy m] :=
  merge_counted_preserves_multiplicity .frenzy rfl n m

theorem frenzyValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.frenzyValues (KeywordAbility.merge a b) =
      KeywordAbility.frenzyValues a ++ KeywordAbility.frenzyValues b :=
  countedValues_merge .frenzy rfl a b

theorem merge_hasFrenzy_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasFrenzy (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasFrenzy a = true ∨ KeywordAbility.hasFrenzy b = true :=
  merge_hasCounted_iff .frenzy rfl a b

theorem frenzyCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.frenzyCount (KeywordAbility.merge a b) =
      KeywordAbility.frenzyCount a + KeywordAbility.frenzyCount b :=
  countedCount_merge .frenzy rfl a b

theorem frenzyCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.frenzyCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.frenzyCount ks) 0 :=
  countedCount_mergeAll .frenzy rfl kss

theorem expandAll_append_triggeredAbilities_fr (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).triggeredAbilities =
      (KeywordAbility.expandAll a).triggeredAbilities ++
        (KeywordAbility.expandAll b).triggeredAbilities :=
  expandAll_append_triggeredAbilities a b

theorem expandAll_push_frenzy_triggeredAbilities (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted .frenzy n))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (frenzyTrigger n) :=
  expandAll_push_counted_triggeredAbilities .frenzy frenzyTrigger (fun _ => rfl) ks n

theorem expandAll_replicate_frenzy_triggeredAbilities (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted .frenzy n))).triggeredAbilities =
      Array.replicate k (frenzyTrigger n) :=
  expandAll_replicate_counted_triggeredAbilities .frenzy frenzyTrigger (fun _ => rfl) k n

theorem expandAll_map_frenzy_triggeredAbilities (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted .frenzy))).triggeredAbilities =
      ns.map frenzyTrigger :=
  expandAll_map_counted_triggeredAbilities .frenzy frenzyTrigger (fun _ => rfl) ns

end KeywordAbility

namespace EventObject

theorem hasFrenzy_iff_mem (eo : EventObject) :
    KeywordAbility.hasFrenzy eo.keywords = true ↔ ∃ n, KeywordAbility.counted .frenzy n ∈ eo.keywords :=
  KeywordAbility.hasFrenzy_iff_exists_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Frenzy Keyword Counters -/

namespace CounterKind

theorem grantedKeyword?_ne_frenzy (ck : CounterKind) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted .frenzy n) :=
  CounterKind.grantedKeyword?_ne_counted ck .frenzy n

end CounterKind

namespace Game

theorem keywordCounterAbilities_frenzyValues_empty (o : GameObject) :
    KeywordAbility.frenzyValues (Game.keywordCounterAbilities o) = #[] :=
  keywordCounterAbilities_countedValues_empty .frenzy rfl o

theorem keywordCounterAbilities_hasFrenzy_false (o : GameObject) :
    KeywordAbility.hasFrenzy (Game.keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasCounted_false .frenzy rfl o

theorem keywordCounterAbilities_frenzyCount_zero (o : GameObject) :
    KeywordAbility.frenzyCount (Game.keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countedCount_zero .frenzy rfl o

/-! ### 4. Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot Consistency -/

theorem keywordFunctionsInZone_frenzy (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .frenzy n) = (zk == .battlefield) := by
  cases zk <;> rfl

theorem expandedKeywordTriggers_frenzy_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .frenzy n] =
      (KeywordAbility.expand (.counted .frenzy n)).triggeredAbilities := rfl

theorem expandedKeywordTriggers_frenzy_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .frenzy n, .counted .frenzy m] =
      (KeywordAbility.expand (.counted .frenzy n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .frenzy m)).triggeredAbilities := rfl

theorem expandedKeywordTriggers_append (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b :=
  expandedKeywordTriggers_append_counted a b

theorem expandedKeywordTriggers_push_frenzy (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted .frenzy n)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.frenzyTrigger n) :=
  expandedKeywordTriggers_push_counted .frenzy KeywordAbility.frenzyTrigger (fun _ => rfl) ks n

theorem expandedKeywordTriggers_frenzy_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.counted .frenzy n)) =
      Array.replicate k (KeywordAbility.frenzyTrigger n) :=
  expandedKeywordTriggers_counted_replicate .frenzy KeywordAbility.frenzyTrigger (fun _ => rfl) k n

theorem expandedKeywordTriggers_frenzy_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted .frenzy)) =
      ns.map KeywordAbility.frenzyTrigger :=
  expandedKeywordTriggers_counted_map .frenzy KeywordAbility.frenzyTrigger (fun _ => rfl) ns

private theorem expand_nonFrenzy_frenzyTriggerVal?_empty (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .frenzy n) :
    (KeywordAbility.expand k).triggeredAbilities.filterMap KeywordAbility.frenzyTriggerVal? = #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk => cases mk <;> rfl
    | playtest pk => cases pk <;> rfl
    | _ => rfl
  | playtest pk => cases pk <;> rfl
  | counted ck n =>
    cases ck with
    | frenzy => exact absurd rfl (hnon n)
    | _ => rfl
  | mayhem cost =>
    dsimp only [KeywordAbility.expand]
    split <;> rfl
  | _ => rfl

theorem expandedKeywordTriggers_filterMap_frenzyTriggerVal? (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filterMap KeywordAbility.frenzyTriggerVal? =
      KeywordAbility.frenzyValues ks :=
  expandedKeywordTriggers_filterMap_countedTriggerVal? .frenzy KeywordAbility.frenzyTrigger
    KeywordAbility.frenzyTriggerVal? (fun _ => rfl) KeywordAbility.frenzyTriggerVal?_frenzyTrigger
    expand_nonFrenzy_frenzyTriggerVal?_empty ks

theorem mem_expandedKeywordTriggers_frenzy_of_mem {ks : Array KeywordAbility} {n : Nat}
    (hmem : KeywordAbility.counted .frenzy n ∈ ks) :
    KeywordAbility.frenzyTrigger n ∈ expandedKeywordTriggers ks :=
  mem_expandedKeywordTriggers_counted_of_mem .frenzy KeywordAbility.frenzyTrigger
    KeywordAbility.frenzyTriggerVal? (fun _ => rfl) KeywordAbility.frenzyTriggerVal?_frenzyTrigger
    KeywordAbility.frenzyTriggerVal?_eq_some_iff expand_nonFrenzy_frenzyTriggerVal?_empty hmem

theorem resolveProtectionKeywords_frenzyValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.frenzyValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.frenzyValues ks :=
  resolveProtectionKeywords_countedValues .frenzy src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_frenzyCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.frenzyCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.frenzyCount ks :=
  resolveProtectionKeywords_countedCount .frenzy src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_hasFrenzy (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasFrenzy (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasFrenzy ks :=
  resolveProtectionKeywords_hasCounted .frenzy src ks dropUnchosen cmdId?

theorem baseKeywordsWithCounters_lki_frenzyValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.frenzyValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.frenzyValues o.printed.keywords :=
  baseKeywordsWithCounters_lki_countedValues .frenzy g o hlki

theorem baseKeywordsWithCounters_faceDown_frenzyValues_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.frenzyValues (g.baseKeywordsWithCounters o) = #[] :=
  baseKeywordsWithCounters_faceDown_countedValues_empty .frenzy rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceDown_no_frenzy (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasFrenzy (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.frenzyCount (g.baseKeywordsWithCounters o) = 0 :=
  baseKeywordsWithCounters_faceDown_no_counted .frenzy rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_frenzyValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.frenzyValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.frenzyValues (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedValues .frenzy rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_frenzyCount_and_has (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.frenzyCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.frenzyCount (g.baseCard o).keywords ∧
    KeywordAbility.hasFrenzy (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasFrenzy (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedCount_and_has .frenzy rfl g o hlki hfd

theorem frenzyValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.frenzyValues o = KeywordAbility.frenzyValues o.printed.keywords :=
  countedValues_lkiSnapshot .frenzy g o hlki

theorem hasFrenzy_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasFrenzy o = KeywordAbility.hasFrenzy o.printed.keywords ∧
    g.frenzyCount o = KeywordAbility.frenzyCount o.printed.keywords :=
  hasCounted_and_count_lkiSnapshot .frenzy g o hlki

theorem frenzyValues_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.frenzyValues (lkiEventObjectAsGameObject eo) =
      KeywordAbility.frenzyValues eo.keywords :=
  countedValues_lkiEventObjectAsGameObject .frenzy rfl g eo

theorem hasFrenzy_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasFrenzy (lkiEventObjectAsGameObject eo) = KeywordAbility.hasFrenzy eo.keywords ∧
    g.frenzyCount (lkiEventObjectAsGameObject eo) = KeywordAbility.frenzyCount eo.keywords :=
  hasCounted_and_count_lkiEventObjectAsGameObject .frenzy rfl g eo

theorem mkLayer6InitState_masked_no_frenzy (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.frenzyValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasFrenzy
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.frenzyCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false :=
  mkLayer6InitState_masked_no_counted .frenzy mode trackKw o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

theorem mkLayer6InitState_faceUp_frenzy (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.frenzyValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.frenzyValues bc.keywords ∧
    KeywordAbility.frenzyCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.frenzyCount bc.keywords ∧
    KeywordAbility.hasFrenzy
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasFrenzy bc.keywords :=
  mkLayer6InitState_faceUp_counted .frenzy mode trackKw hnotStat o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

theorem applyLayer6Removal_all_no_frenzy (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.frenzyValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasFrenzy (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.frenzyCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false :=
  applyLayer6Removal_all_no_counted .frenzy trackKw isOnBf st

theorem applyLayer6Removal_loseIndestructible_preserves_frenzy (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.frenzyValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.frenzyValues st.kw :=
  applyLayer6Removal_loseIndestructible_preserves_counted .frenzy trackKw isOnBf st

theorem applyLayer6Removal_loseKeywords_frenzyValues (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.frenzyValues
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.frenzyValues st.kw).filter (fun n => !ks.contains (.counted .frenzy n)) :=
  applyLayer6Removal_loseKeywords_countedValues .frenzy isOnBf ks st

theorem applyLayer6Removal_loseKeywords_preserves_frenzy (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasFrenzy ks = false) :
    KeywordAbility.frenzyValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.frenzyValues st.kw :=
  applyLayer6Removal_loseKeywords_preserves_counted .frenzy trackKw isOnBf ks st hno

theorem applyLayer6Removal_frenzyCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.frenzyCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.frenzyCount st.kw :=
  applyLayer6Removal_countedCount_le .frenzy trackKw isOnBf rem st

theorem applyLayer6Entry_hasFrenzy_of_addFrenzy (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasFrenzy e.addKw = true) :
    KeywordAbility.hasFrenzy (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasCounted_of_addCounted .frenzy rfl mode isOnBf tsOf cur e hadd

theorem applyLayer6Entry_frenzy_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.frenzyValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.frenzyValues cur.kw ++ KeywordAbility.frenzyValues e.addKw ∧
    KeywordAbility.frenzyCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.frenzyCount cur.kw + KeywordAbility.frenzyCount e.addKw :=
  applyLayer6Entry_counted_of_no_removal .frenzy rfl mode isOnBf tsOf cur e hrem

theorem finalizeLayer6State_frenzyCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.frenzyCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.frenzyCount st.kw :=
  finalizeLayer6State_countedCount_le .frenzy g mode trackKw o bc oTcs intrinsicLandMana
    peerStaticsOf? st

theorem finalizeLayer6State_full_frenzy_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ n, KeywordAbility.counted .frenzy n ∈ fin.kw →
      KeywordAbility.frenzyTrigger n ∈ fin.triggers :=
  finalizeLayer6State_full_counted_triggers .frenzy KeywordAbility.frenzyTrigger
    KeywordAbility.frenzyTriggerVal? (fun _ => rfl) KeywordAbility.frenzyTriggerVal?_frenzyTrigger
    KeywordAbility.frenzyTriggerVal?_eq_some_iff expand_nonFrenzy_frenzyTriggerVal?_empty
    g o bc oTcs intrinsicLandMana peerStaticsOf? st

theorem finalizeLayer6State_full_frenzyTriggerVals_ge (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.frenzyCount fin.kw ≤
      (fin.triggers.filterMap KeywordAbility.frenzyTriggerVal?).size :=
  finalizeLayer6State_full_countedTriggerVals_ge .frenzy KeywordAbility.frenzyTrigger
    KeywordAbility.frenzyTriggerVal? (fun _ => rfl) KeywordAbility.frenzyTriggerVal?_frenzyTrigger
    expand_nonFrenzy_frenzyTriggerVal?_empty g o bc oTcs intrinsicLandMana peerStaticsOf? st

theorem evalLayer6Fast_hasFrenzy_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasFrenzy (g.evalLayer6Fast o).kw =
      KeywordAbility.hasFrenzy (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasFrenzy (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_frenzyValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.frenzyValues (g.evalLayer6Fast o).kw =
      KeywordAbility.frenzyValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.frenzyValues (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_frenzyCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.frenzyCount (g.evalLayer6Fast o).kw =
      KeywordAbility.frenzyCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.frenzyCount (g.evalLayer6Fast_kw o)

theorem triggeredAbilities_eq_evalLayer6_frenzy (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

theorem snapshot_hasFrenzy_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasFrenzy (g.snapshot o).keywords =
      KeywordAbility.hasFrenzy (g.evalLayer6Fast o).kw := rfl

theorem snapshot_hasFrenzy_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasFrenzy (g.snapshot o).keywords =
      KeywordAbility.hasFrenzy (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasFrenzy_eq_evalLayer6 g o

theorem snapshot_frenzyValues_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.frenzyValues (g.snapshot o).keywords =
      KeywordAbility.frenzyValues (g.evalLayer6Fast o).kw := rfl

theorem snapshot_frenzyValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.frenzyValues (g.snapshot o).keywords =
      KeywordAbility.frenzyValues (g.evalLayer6 o).kw :=
  evalLayer6Fast_frenzyValues_eq_evalLayer6 g o

theorem snapshot_frenzyCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.frenzyCount (g.snapshot o).keywords =
      KeywordAbility.frenzyCount (g.evalLayer6Fast o).kw := rfl

theorem snapshot_frenzyCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.frenzyCount (g.snapshot o).keywords =
      KeywordAbility.frenzyCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_frenzyCount_eq_evalLayer6 g o

theorem snapshot_triggeredAbilities_eq_evalLayer6_frenzy (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

end Game
end Mtg.Engine
