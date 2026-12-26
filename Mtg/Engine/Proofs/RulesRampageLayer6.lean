import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesCountedKeywordLayer6

/-!
# CR 702.23 Rampage AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesRampageLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.23 (Rampage)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesCountedKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`). Generic cumulative `CountedKeyword` Layer-6 lemmas delegate to
`Mtg.Engine.Proofs.RulesCountedKeywordLayer6`.
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Rampage n` keyword ability (CR 702.23a). -/
def rampage (n : Nat) : KeywordAbility := .counted .rampage n

end Keyword

namespace KeywordAbility

/-- The CR 702.23a battlefield blocking-creature count subexpression of Rampage:
number of creatures on the battlefield blocking `this`. -/
def rampageBlockersCount : ValueExpr :=
  .aggregate .count .one
    (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)]))

/-- The CR 702.23a `"each creature blocking it beyond the first"` subexpression of Rampage:
`max(0, blockersCount - 1)`. -/
def rampageBeyondFirst : ValueExpr :=
  .binary .max (.const 0) (.binary .sub rampageBlockersCount (.const 1))

/-- The CR 702.23a–b P/T bonus expression of `Rampage n`:
`n * max(0, blockersCount - 1)`. -/
def rampageBonus (n : Nat) : ValueExpr :=
  .binary .mul (.const (Int.ofNat n)) rampageBeyondFirst

/-- The CR 702.23a triggered ability expanded from `Rampage n`:
`"Whenever this creature becomes blocked, it gets +N/+N until end of turn for each creature
blocking it beyond the first."` -/
def rampageTrigger (n : Nat) : TriggeredAbility :=
  { word := .whenever
    pattern := .becomesBlocked (.sameAs .this)
    effect := {
      body := .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT (rampageBonus n) (rampageBonus n))) } }

/-- True when `ks` contains any `Rampage N` keyword ability (CR 702.23a). -/
def hasRampage (ks : Array KeywordAbility) : Bool :=
  KeywordAbility.hasCounted .rampage ks

/-- Individual rampage values `n` for each `.counted .rampage n` instance in `ks`, preserving
order and multiplicity (CR 702.23a,c). -/
def rampageValues (ks : Array KeywordAbility) : Array Nat :=
  KeywordAbility.countedValues .rampage ks

/-- Total number of `Rampage N` instances in `ks` (CR 702.23c: each triggers separately). -/
def rampageCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countedCount .rampage ks

private def isRampageBeyondFirstExpr : ValueExpr → Bool
  | .binary .max (.const 0)
      (.binary .sub
        (.aggregate .count .one
          (.inZones ⟨zs, .any⟩ (.all ps)))
        (.const 1)) =>
    match zs.toList, ps.toList with
    | [.battlefield], [.hasType .creature, .combatRole (.blockingObject .this)] => true
    | _, _ => false
  | _ => false

private theorem isRampageBeyondFirstExpr_eq_true_iff (e : ValueExpr) :
    isRampageBeyondFirstExpr e = true ↔ e = rampageBeyondFirst := by
  constructor
  · intro h
    unfold isRampageBeyondFirstExpr at h
    split at h
    · rename_i zs ps
      split at h
      · rename_i hzs hps
        have hzs' : zs = #[.battlefield] := Array.ext' hzs
        have hps' : ps = #[.hasType .creature, .combatRole (.blockingObject .this)] := Array.ext' hps
        rw [hzs', hps']
        rfl
      · exact Bool.noConfusion h
    · exact Bool.noConfusion h
  · rintro rfl
    rfl

/-- Extract `n` when `tr` is the exact CR 702.23a Rampage trigger `rampageTrigger n`. -/
def rampageTriggerVal? (tr : TriggeredAbility) : Option Nat :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body, tr.isBackup with
  | .whenever, .becomesBlocked (.sameAs .this) 1, .perOccurrence, none, [.battlefield],
    .unlimited, [], [],
    .installEffect (.applyContinuous .untilEndOfTurn .this
      (.modifyPT (.binary .mul (.const (Int.ofNat n)) bf1) (.binary .mul (.const (Int.ofNat m)) bf2))), false =>
    if n == m && isRampageBeyondFirstExpr bf1 && isRampageBeyondFirstExpr bf2 then some n else none
  | _, _, _, _, _, _, _, _, _, _ => none

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Rampage N` keyword ability in Layer 6 (CR 702.23a). -/
def hasRampage (g : Game) (o : GameObject) : Bool :=
  g.hasCounted .rampage o

/-- Individual rampage values for each `.counted .rampage n` instance currently on `o` in
Layer 6, preserving order and multiplicity (CR 702.23a,c). -/
def rampageValues (g : Game) (o : GameObject) : Array Nat :=
  g.countedValues .rampage o

/-- Number of `Rampage N` instances currently on `o` in Layer 6 (CR 702.23c). -/
def rampageCount (g : Game) (o : GameObject) : Nat :=
  g.countedCount .rampage o

end Game

/-! ### 1. CR 702.23a — AST, Canonical Name, Tag Matching, Expansion & Layer-3 Invariance -/

namespace CountedKeyword

theorem rampage_oracleName : CountedKeyword.rampage.oracleName = "rampage" := rfl

theorem rampage_mem_all : CountedKeyword.rampage ∈ CountedKeyword.all :=
  CountedKeyword.mem_all .rampage

theorem rampage_ofOracle? : CountedKeyword.ofOracle? "rampage" = some .rampage := rfl

theorem rampage_isCumulative : CountedKeyword.rampage.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

theorem counted_rampage_oracleName :
    (ParamKeywordTag.counted .rampage).oracleName = "rampage" := rfl

theorem counted_rampage_ofOracle? :
    ParamKeywordTag.ofOracle? "rampage" = some (.counted .rampage) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "rampage".trimAscii.copy = "rampage" :=
    trimAscii_copy_eq_self_of_no_ws "rampage" (by decide)
  have hlow : "rampage".map Char.toLower = "rampage" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

theorem counted_rampage_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Rampage" = some (.counted .rampage) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Rampage".trimAscii.copy = "Rampage" :=
    trimAscii_copy_eq_self_of_no_ws "Rampage" (by decide)
  have hlow : "Rampage".map Char.toLower = "rampage" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

theorem applyTextChanges_countedKeyword_rampage (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.rampage = CountedKeyword.rampage := rfl

theorem applyTextChanges_rampage (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .rampage n) =
      KeywordAbility.counted .rampage n :=
  applyTextChanges_counted .rampage tcs n

theorem applyTextChanges_empty_rampageTrigger (n : Nat) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.rampageTrigger n) =
      KeywordAbility.rampageTrigger n := rfl

end HasTextChange

namespace KeywordAbility

theorem rampage_isCumulative (n : Nat) :
    (KeywordAbility.counted .rampage n).isCumulative = true := rfl

theorem matchesTag_rampage (n : Nat) :
    (KeywordAbility.counted .rampage n).matchesTag (.param (.counted .rampage)) = true := rfl

theorem matchesTag_rampage_simple_false (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.counted .rampage n).matchesTag (.simple sk) = false := rfl

theorem matchesTag_rampage_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.counted .rampage n).matchesTag (.param pt) = true ↔ pt = .counted .rampage :=
  matchesTag_counted_param_iff .rampage n pt

theorem matchesTag_eq_param_rampage_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .rampage)) = true ↔ ∃ n, kw = .counted .rampage n :=
  matchesTag_eq_param_counted_iff .rampage rfl kw

theorem hasTag_rampage_eq_hasRampage (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .rampage)) = KeywordAbility.hasRampage ks :=
  hasTag_counted_eq_hasCounted .rampage rfl ks

theorem expand_rampage_triggered (n : Nat) :
    (KeywordAbility.expand (.counted .rampage n)).triggeredAbilities = #[rampageTrigger n] ∧
    (KeywordAbility.expand (.counted .rampage n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .rampage n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .rampage n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .rampage n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .rampage n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .rampage n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem expand_rampage_pattern_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .rampage n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, false)] := by
  rw [(expand_rampage_triggered n).1]
  simp [rampageTrigger, TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger]

theorem rampageTrigger_fields (n : Nat) :
    (rampageTrigger n).word = .whenever ∧
    (rampageTrigger n).pattern = .becomesBlocked (.sameAs .this) ∧
    (rampageTrigger n).grouping = .perOccurrence ∧
    (rampageTrigger n).interveningIf? = none ∧
    (rampageTrigger n).activeZones = #[.battlefield] ∧
    (rampageTrigger n).limit = .unlimited ∧
    (rampageTrigger n).effect.targets = .none ∧
    (rampageTrigger n).effect.body =
      .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT (rampageBonus n) (rampageBonus n))) ∧
    (rampageTrigger n).onceEachTurn = false ∧
    (rampageTrigger n).onceEver = false ∧
    (rampageTrigger n).optionalOnceEachTurn = false ∧
    (rampageTrigger n).isManaAbility = false ∧
    (rampageTrigger n).isManaSpentCastScry = false := by
  have hmana : (rampageTrigger n).isManaAbility = false := by
    simp [rampageTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

theorem rampageTriggerVal?_rampageTrigger (n : Nat) :
    rampageTriggerVal? (rampageTrigger n) = some n := by
  change (if (n == n && true && true) = true then some n else none) = some n
  simp

theorem rampageTriggerVal?_eq_some_iff (tr : TriggeredAbility) (n : Nat) :
    rampageTriggerVal? tr = some n ↔ tr = rampageTrigger n := by
  constructor
  · intro h
    rcases tr with ⟨word, pat, grp, intIf, zones, lim, ⟨⟨slots, cross⟩, body⟩, isBak⟩
    unfold rampageTriggerVal? at h
    dsimp only at h
    split at h
    · rename_i k bf1 m bf2 hzones hslots hcross
      split at h
      · rename_i hcond
        injection h with hnk
        subst hnk
        rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq,
          isRampageBeyondFirstExpr_eq_true_iff, isRampageBeyondFirstExpr_eq_true_iff] at hcond
        rcases hcond with ⟨⟨hkm, hbf1⟩, hbf2⟩
        subst hkm; subst hbf1; subst hbf2
        have hz : zones = #[.battlefield] := Array.ext' hzones
        have hs : slots = #[] := Array.ext' hslots
        have hc : cross = #[] := Array.ext' hcross
        rw [hz, hs, hc]
        rfl
      · exact nomatch h
    · exact nomatch h
  · rintro rfl
    exact rampageTriggerVal?_rampageTrigger n

theorem rampageTrigger_injective {n m : Nat}
    (h : rampageTrigger n = rampageTrigger m) : n = m := by
  have h1 := congrArg rampageTriggerVal? h
  simp [rampageTriggerVal?_rampageTrigger] at h1
  exact h1

theorem rampageValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.rampageValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.rampageValues ks :=
  countedValues_applyTextChanges .rampage tcs ks

theorem rampageCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.rampageCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.rampageCount ks :=
  countedCount_applyTextChanges .rampage tcs ks

theorem hasRampage_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasRampage (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasRampage ks :=
  hasCounted_applyTextChanges .rampage tcs ks

/-! ### 2. CR 702.23c — Cumulativity & Multiplicity Preservation -/

theorem rampageCount_eq_rampageValues_size (ks : Array KeywordAbility) :
    KeywordAbility.rampageCount ks = (KeywordAbility.rampageValues ks).size :=
  countedCount_eq_countedValues_size .rampage ks

theorem hasRampage_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasRampage ks = true ↔ ∃ n, KeywordAbility.counted .rampage n ∈ ks :=
  hasCounted_iff_exists_mem .rampage ks

theorem rampageCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.rampageCount ks ↔ KeywordAbility.hasRampage ks = true :=
  countedCount_pos_iff .rampage ks

theorem add_rampage (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted .rampage n) = ks.push (.counted .rampage n) :=
  add_counted .rampage rfl ks n

theorem rampageValues_add_rampage (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.rampageValues (KeywordAbility.add ks (.counted .rampage n)) =
      (KeywordAbility.rampageValues ks).push n :=
  countedValues_add_counted .rampage rfl ks n

theorem rampageValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.rampageValues (KeywordAbility.add ks k) =
      match k with
      | .counted .rampage n => (KeywordAbility.rampageValues ks).push n
      | _ => KeywordAbility.rampageValues ks := by
  change KeywordAbility.countedValues .rampage (KeywordAbility.add ks k) = _
  rw [countedValues_add .rampage rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem rampageCount_add_rampage (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.rampageCount (KeywordAbility.add ks (.counted .rampage n)) =
      KeywordAbility.rampageCount ks + 1 :=
  countedCount_add_counted .rampage rfl ks n

theorem rampageCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.rampageCount (KeywordAbility.add ks k) =
      KeywordAbility.rampageCount ks + match k with | .counted .rampage _ => 1 | _ => 0 := by
  change KeywordAbility.countedCount .rampage (KeywordAbility.add ks k) = _
  rw [countedCount_add .rampage rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem merge_rampage_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .rampage n] #[.counted .rampage m] =
      #[.counted .rampage n, .counted .rampage m] :=
  merge_counted_preserves_multiplicity .rampage rfl n m

theorem rampageValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.rampageValues (KeywordAbility.merge a b) =
      KeywordAbility.rampageValues a ++ KeywordAbility.rampageValues b :=
  countedValues_merge .rampage rfl a b

theorem merge_hasRampage_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasRampage (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasRampage a = true ∨ KeywordAbility.hasRampage b = true :=
  merge_hasCounted_iff .rampage rfl a b

theorem rampageCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.rampageCount (KeywordAbility.merge a b) =
      KeywordAbility.rampageCount a + KeywordAbility.rampageCount b :=
  countedCount_merge .rampage rfl a b

theorem rampageCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.rampageCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.rampageCount ks) 0 :=
  countedCount_mergeAll .rampage rfl kss

theorem expandAll_append_triggeredAbilities_rp (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).triggeredAbilities =
      (KeywordAbility.expandAll a).triggeredAbilities ++
        (KeywordAbility.expandAll b).triggeredAbilities :=
  expandAll_append_triggeredAbilities a b

theorem expandAll_push_rampage_triggeredAbilities (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted .rampage n))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (rampageTrigger n) :=
  expandAll_push_counted_triggeredAbilities .rampage rampageTrigger (fun _ => rfl) ks n

theorem expandAll_replicate_rampage_triggeredAbilities (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted .rampage n))).triggeredAbilities =
      Array.replicate k (rampageTrigger n) :=
  expandAll_replicate_counted_triggeredAbilities .rampage rampageTrigger (fun _ => rfl) k n

theorem expandAll_map_rampage_triggeredAbilities (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted .rampage))).triggeredAbilities =
      ns.map rampageTrigger :=
  expandAll_map_counted_triggeredAbilities .rampage rampageTrigger (fun _ => rfl) ns

end KeywordAbility

namespace EventObject

theorem hasRampage_iff_mem (eo : EventObject) :
    KeywordAbility.hasRampage eo.keywords = true ↔ ∃ n, KeywordAbility.counted .rampage n ∈ eo.keywords :=
  KeywordAbility.hasRampage_iff_exists_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Rampage Keyword Counters -/

namespace CounterKind

theorem grantedKeyword?_ne_rampage (ck : CounterKind) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted .rampage n) :=
  CounterKind.grantedKeyword?_ne_counted ck .rampage n

end CounterKind

namespace Game

theorem keywordCounterAbilities_rampageValues_empty (o : GameObject) :
    KeywordAbility.rampageValues (Game.keywordCounterAbilities o) = #[] :=
  keywordCounterAbilities_countedValues_empty .rampage rfl o

theorem keywordCounterAbilities_hasRampage_false (o : GameObject) :
    KeywordAbility.hasRampage (Game.keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasCounted_false .rampage rfl o

theorem keywordCounterAbilities_rampageCount_zero (o : GameObject) :
    KeywordAbility.rampageCount (Game.keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countedCount_zero .rampage rfl o

/-! ### 4. Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot Consistency -/

theorem keywordFunctionsInZone_rampage (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .rampage n) = (zk == .battlefield) := by
  cases zk <;> rfl

theorem expandedKeywordTriggers_rampage_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .rampage n] =
      (KeywordAbility.expand (.counted .rampage n)).triggeredAbilities := rfl

theorem expandedKeywordTriggers_rampage_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .rampage n, .counted .rampage m] =
      (KeywordAbility.expand (.counted .rampage n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .rampage m)).triggeredAbilities := rfl

theorem expandedKeywordTriggers_append_rp (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b :=
  expandedKeywordTriggers_append_counted a b

theorem expandedKeywordTriggers_push_rampage (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted .rampage n)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.rampageTrigger n) :=
  expandedKeywordTriggers_push_counted .rampage KeywordAbility.rampageTrigger (fun _ => rfl) ks n

theorem expandedKeywordTriggers_rampage_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.counted .rampage n)) =
      Array.replicate k (KeywordAbility.rampageTrigger n) :=
  expandedKeywordTriggers_counted_replicate .rampage KeywordAbility.rampageTrigger (fun _ => rfl) k n

theorem expandedKeywordTriggers_rampage_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted .rampage)) =
      ns.map KeywordAbility.rampageTrigger :=
  expandedKeywordTriggers_counted_map .rampage KeywordAbility.rampageTrigger (fun _ => rfl) ns

private theorem expand_nonRampage_rampageTriggerVal?_empty (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .rampage n) :
    (KeywordAbility.expand k).triggeredAbilities.filterMap KeywordAbility.rampageTriggerVal? = #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk => cases mk <;> rfl
    | playtest pk => cases pk <;> rfl
    | _ => rfl
  | playtest pk => cases pk <;> rfl
  | counted ck n =>
    cases ck with
    | rampage => exact absurd rfl (hnon n)
    | _ => rfl
  | mayhem cost =>
    dsimp only [KeywordAbility.expand]
    split <;> rfl
  | _ => rfl

theorem expandedKeywordTriggers_filterMap_rampageTriggerVal? (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filterMap KeywordAbility.rampageTriggerVal? =
      KeywordAbility.rampageValues ks :=
  expandedKeywordTriggers_filterMap_countedTriggerVal? .rampage KeywordAbility.rampageTrigger
    KeywordAbility.rampageTriggerVal? (fun _ => rfl) KeywordAbility.rampageTriggerVal?_rampageTrigger
    expand_nonRampage_rampageTriggerVal?_empty ks

theorem mem_expandedKeywordTriggers_rampage_of_mem {ks : Array KeywordAbility} {n : Nat}
    (hmem : KeywordAbility.counted .rampage n ∈ ks) :
    KeywordAbility.rampageTrigger n ∈ expandedKeywordTriggers ks :=
  mem_expandedKeywordTriggers_counted_of_mem .rampage KeywordAbility.rampageTrigger
    KeywordAbility.rampageTriggerVal? (fun _ => rfl) KeywordAbility.rampageTriggerVal?_rampageTrigger
    KeywordAbility.rampageTriggerVal?_eq_some_iff expand_nonRampage_rampageTriggerVal?_empty hmem

theorem resolveProtectionKeywords_rampageValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.rampageValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.rampageValues ks :=
  resolveProtectionKeywords_countedValues .rampage src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_rampageCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.rampageCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.rampageCount ks :=
  resolveProtectionKeywords_countedCount .rampage src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_hasRampage (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasRampage (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasRampage ks :=
  resolveProtectionKeywords_hasCounted .rampage src ks dropUnchosen cmdId?

theorem baseKeywordsWithCounters_lki_rampageValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.rampageValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.rampageValues o.printed.keywords :=
  baseKeywordsWithCounters_lki_countedValues .rampage g o hlki

theorem baseKeywordsWithCounters_faceDown_rampageValues_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.rampageValues (g.baseKeywordsWithCounters o) = #[] :=
  baseKeywordsWithCounters_faceDown_countedValues_empty .rampage rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceDown_no_rampage (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasRampage (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.rampageCount (g.baseKeywordsWithCounters o) = 0 :=
  baseKeywordsWithCounters_faceDown_no_counted .rampage rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_rampageValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.rampageValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.rampageValues (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedValues .rampage rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_rampageCount_and_has (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.rampageCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.rampageCount (g.baseCard o).keywords ∧
    KeywordAbility.hasRampage (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasRampage (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedCount_and_has .rampage rfl g o hlki hfd

theorem rampageValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.rampageValues o = KeywordAbility.rampageValues o.printed.keywords :=
  countedValues_lkiSnapshot .rampage g o hlki

theorem hasRampage_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasRampage o = KeywordAbility.hasRampage o.printed.keywords ∧
    g.rampageCount o = KeywordAbility.rampageCount o.printed.keywords :=
  hasCounted_and_count_lkiSnapshot .rampage g o hlki

theorem rampageValues_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.rampageValues (lkiEventObjectAsGameObject eo) =
      KeywordAbility.rampageValues eo.keywords :=
  countedValues_lkiEventObjectAsGameObject .rampage rfl g eo

theorem hasRampage_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasRampage (lkiEventObjectAsGameObject eo) = KeywordAbility.hasRampage eo.keywords ∧
    g.rampageCount (lkiEventObjectAsGameObject eo) = KeywordAbility.rampageCount eo.keywords :=
  hasCounted_and_count_lkiEventObjectAsGameObject .rampage rfl g eo

theorem mkLayer6InitState_masked_no_rampage (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.rampageValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasRampage
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.rampageCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false :=
  mkLayer6InitState_masked_no_counted .rampage mode trackKw o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

theorem mkLayer6InitState_faceUp_rampage (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.rampageValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.rampageValues bc.keywords ∧
    KeywordAbility.rampageCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.rampageCount bc.keywords ∧
    KeywordAbility.hasRampage
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasRampage bc.keywords :=
  mkLayer6InitState_faceUp_counted .rampage mode trackKw hnotStat o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

theorem applyLayer6Removal_all_no_rampage (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.rampageValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasRampage (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.rampageCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false :=
  applyLayer6Removal_all_no_counted .rampage trackKw isOnBf st

theorem applyLayer6Removal_loseIndestructible_preserves_rampage (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.rampageValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.rampageValues st.kw :=
  applyLayer6Removal_loseIndestructible_preserves_counted .rampage trackKw isOnBf st

theorem applyLayer6Removal_loseKeywords_rampageValues (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.rampageValues
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.rampageValues st.kw).filter (fun n => !ks.contains (.counted .rampage n)) :=
  applyLayer6Removal_loseKeywords_countedValues .rampage isOnBf ks st

theorem applyLayer6Removal_loseKeywords_preserves_rampage (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasRampage ks = false) :
    KeywordAbility.rampageValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.rampageValues st.kw :=
  applyLayer6Removal_loseKeywords_preserves_counted .rampage trackKw isOnBf ks st hno

theorem applyLayer6Removal_rampageCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.rampageCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.rampageCount st.kw :=
  applyLayer6Removal_countedCount_le .rampage trackKw isOnBf rem st

theorem applyLayer6Entry_hasRampage_of_addRampage (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasRampage e.addKw = true) :
    KeywordAbility.hasRampage (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasCounted_of_addCounted .rampage rfl mode isOnBf tsOf cur e hadd

theorem applyLayer6Entry_rampage_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.rampageValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.rampageValues cur.kw ++ KeywordAbility.rampageValues e.addKw ∧
    KeywordAbility.rampageCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.rampageCount cur.kw + KeywordAbility.rampageCount e.addKw :=
  applyLayer6Entry_counted_of_no_removal .rampage rfl mode isOnBf tsOf cur e hrem

theorem finalizeLayer6State_rampageCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.rampageCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.rampageCount st.kw :=
  finalizeLayer6State_countedCount_le .rampage g mode trackKw o bc oTcs intrinsicLandMana
    peerStaticsOf? st

theorem finalizeLayer6State_full_rampage_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ n, KeywordAbility.counted .rampage n ∈ fin.kw →
      KeywordAbility.rampageTrigger n ∈ fin.triggers :=
  finalizeLayer6State_full_counted_triggers .rampage KeywordAbility.rampageTrigger
    KeywordAbility.rampageTriggerVal? (fun _ => rfl) KeywordAbility.rampageTriggerVal?_rampageTrigger
    KeywordAbility.rampageTriggerVal?_eq_some_iff expand_nonRampage_rampageTriggerVal?_empty
    g o bc oTcs intrinsicLandMana peerStaticsOf? st

theorem finalizeLayer6State_full_rampageTriggerVals_ge (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.rampageCount fin.kw ≤
      (fin.triggers.filterMap KeywordAbility.rampageTriggerVal?).size :=
  finalizeLayer6State_full_countedTriggerVals_ge .rampage KeywordAbility.rampageTrigger
    KeywordAbility.rampageTriggerVal? (fun _ => rfl) KeywordAbility.rampageTriggerVal?_rampageTrigger
    expand_nonRampage_rampageTriggerVal?_empty g o bc oTcs intrinsicLandMana peerStaticsOf? st

theorem evalLayer6Fast_hasRampage_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasRampage (g.evalLayer6Fast o).kw =
      KeywordAbility.hasRampage (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasRampage (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_rampageValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.rampageValues (g.evalLayer6Fast o).kw =
      KeywordAbility.rampageValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.rampageValues (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_rampageCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.rampageCount (g.evalLayer6Fast o).kw =
      KeywordAbility.rampageCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.rampageCount (g.evalLayer6Fast_kw o)

theorem triggeredAbilities_eq_evalLayer6_rampage (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

theorem snapshot_hasRampage_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasRampage (g.snapshot o).keywords =
      KeywordAbility.hasRampage (g.evalLayer6Fast o).kw := rfl

theorem snapshot_hasRampage_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasRampage (g.snapshot o).keywords =
      KeywordAbility.hasRampage (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasRampage_eq_evalLayer6 g o

theorem snapshot_rampageValues_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.rampageValues (g.snapshot o).keywords =
      KeywordAbility.rampageValues (g.evalLayer6Fast o).kw := rfl

theorem snapshot_rampageValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.rampageValues (g.snapshot o).keywords =
      KeywordAbility.rampageValues (g.evalLayer6 o).kw :=
  evalLayer6Fast_rampageValues_eq_evalLayer6 g o

theorem snapshot_rampageCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.rampageCount (g.snapshot o).keywords =
      KeywordAbility.rampageCount (g.evalLayer6Fast o).kw := rfl

theorem snapshot_rampageCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.rampageCount (g.snapshot o).keywords =
      KeywordAbility.rampageCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_rampageCount_eq_evalLayer6 g o

theorem snapshot_triggeredAbilities_eq_evalLayer6_rampage (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

end Game
end Mtg.Engine
