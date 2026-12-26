import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesCountedKeywordLayer6

/-!
# CR 702.70 Poisonous AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesPoisonousLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.70 (Poisonous)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesCountedKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`). Generic cumulative `CountedKeyword` Layer-6 lemmas delegate to
`Mtg.Engine.Proofs.RulesCountedKeywordLayer6`.
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Poisonous n` keyword ability (CR 702.70a). -/
def poisonous (n : Nat) : KeywordAbility := .counted .poisonous n

end Keyword

namespace KeywordAbility

/-- The CR 702.70a triggered ability expanded from `Poisonous n`:
`"Whenever this creature deals combat damage to a player, that player gets N poison counters."` -/
def poisonousTrigger (n : Nat) : TriggeredAbility :=
  { word := .whenever
    pattern := .damageDealt (.sameAs .this) (.player .any) (combatOnly := true)
    grouping := .perPlayerInBatch
    effect := {
      body := .player (.giveCounters (.triggerPlayer .damagedPlayer) .poison (.const (Int.ofNat n))) } }

/-- True when `ks` contains any `Poisonous N` keyword ability (CR 702.70a). -/
def hasPoisonous (ks : Array KeywordAbility) : Bool :=
  KeywordAbility.hasCounted .poisonous ks

/-- Individual poisonous values `n` for each `.counted .poisonous n` instance in `ks`, preserving
order and multiplicity (CR 702.70a–b). -/
def poisonousValues (ks : Array KeywordAbility) : Array Nat :=
  KeywordAbility.countedValues .poisonous ks

/-- Total number of `Poisonous N` instances in `ks` (CR 702.70b: each triggers separately). -/
def poisonousCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countedCount .poisonous ks

/-- Extract `n` when `tr` is the exact CR 702.70a Poisonous trigger `poisonousTrigger n`. -/
def poisonousTriggerVal? (tr : TriggeredAbility) : Option Nat :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body, tr.isBackup with
  | .whenever,
    .damageDealt (.sameAs .this) (.player ⟨.anyPlayer, .any⟩) true false false none none,
    .perPlayerInBatch, none, [.battlefield], .unlimited, [], [],
    .player (.giveCounters (.triggerPlayer .damagedPlayer) .poison (.const (Int.ofNat n))), false =>
    some n
  | _, _, _, _, _, _, _, _, _, _ => none

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Poisonous N` keyword ability in Layer 6 (CR 702.70a). -/
def hasPoisonous (g : Game) (o : GameObject) : Bool :=
  g.hasCounted .poisonous o

/-- Individual poisonous values for each `.counted .poisonous n` instance currently on `o` in
Layer 6, preserving order and multiplicity (CR 702.70a–b). -/
def poisonousValues (g : Game) (o : GameObject) : Array Nat :=
  g.countedValues .poisonous o

/-- Number of `Poisonous N` instances currently on `o` in Layer 6 (CR 702.70b). -/
def poisonousCount (g : Game) (o : GameObject) : Nat :=
  g.countedCount .poisonous o

end Game

/-! ### 1. CR 702.70a — AST, Canonical Name, Tag Matching, Expansion & Layer-3 Invariance -/

namespace CountedKeyword

theorem poisonous_oracleName : CountedKeyword.poisonous.oracleName = "poisonous" := rfl

theorem poisonous_mem_all : CountedKeyword.poisonous ∈ CountedKeyword.all :=
  CountedKeyword.mem_all .poisonous

theorem poisonous_ofOracle? : CountedKeyword.ofOracle? "poisonous" = some .poisonous := rfl

theorem poisonous_isCumulative : CountedKeyword.poisonous.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

theorem counted_poisonous_oracleName :
    (ParamKeywordTag.counted .poisonous).oracleName = "poisonous" := rfl

theorem counted_poisonous_ofOracle? :
    ParamKeywordTag.ofOracle? "poisonous" = some (.counted .poisonous) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "poisonous".trimAscii.copy = "poisonous" :=
    trimAscii_copy_eq_self_of_no_ws "poisonous" (by decide)
  have hlow : "poisonous".map Char.toLower = "poisonous" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

theorem counted_poisonous_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Poisonous" = some (.counted .poisonous) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Poisonous".trimAscii.copy = "Poisonous" :=
    trimAscii_copy_eq_self_of_no_ws "Poisonous" (by decide)
  have hlow : "Poisonous".map Char.toLower = "poisonous" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

theorem applyTextChanges_countedKeyword_poisonous (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.poisonous = CountedKeyword.poisonous := rfl

theorem applyTextChanges_poisonous (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .poisonous n) =
      KeywordAbility.counted .poisonous n :=
  applyTextChanges_counted .poisonous tcs n

theorem applyTextChanges_empty_poisonousTrigger (n : Nat) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.poisonousTrigger n) =
      KeywordAbility.poisonousTrigger n := rfl

end HasTextChange

namespace KeywordAbility

theorem poisonous_isCumulative (n : Nat) :
    (KeywordAbility.counted .poisonous n).isCumulative = true := rfl

theorem matchesTag_poisonous (n : Nat) :
    (KeywordAbility.counted .poisonous n).matchesTag (.param (.counted .poisonous)) = true := rfl

theorem matchesTag_poisonous_simple_false (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.counted .poisonous n).matchesTag (.simple sk) = false := rfl

theorem matchesTag_poisonous_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.counted .poisonous n).matchesTag (.param pt) = true ↔ pt = .counted .poisonous :=
  matchesTag_counted_param_iff .poisonous n pt

theorem matchesTag_eq_param_poisonous_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .poisonous)) = true ↔ ∃ n, kw = .counted .poisonous n :=
  matchesTag_eq_param_counted_iff .poisonous rfl kw

theorem hasTag_poisonous_eq_hasPoisonous (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .poisonous)) = KeywordAbility.hasPoisonous ks :=
  hasTag_counted_eq_hasCounted .poisonous rfl ks

theorem expand_poisonous_triggered (n : Nat) :
    (KeywordAbility.expand (.counted .poisonous n)).triggeredAbilities = #[poisonousTrigger n] ∧
    (KeywordAbility.expand (.counted .poisonous n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .poisonous n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .poisonous n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .poisonous n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .poisonous n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .poisonous n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem expand_poisonous_pattern_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .poisonous n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, false)] := by
  rw [(expand_poisonous_triggered n).1]
  simp [poisonousTrigger, TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger]

theorem poisonousTrigger_fields (n : Nat) :
    (poisonousTrigger n).word = .whenever ∧
    (poisonousTrigger n).pattern =
      .damageDealt (.sameAs .this) (.player .any) (combatOnly := true) ∧
    (poisonousTrigger n).grouping = .perPlayerInBatch ∧
    (poisonousTrigger n).interveningIf? = none ∧
    (poisonousTrigger n).activeZones = #[.battlefield] ∧
    (poisonousTrigger n).limit = .unlimited ∧
    (poisonousTrigger n).effect.targets = .none ∧
    (poisonousTrigger n).effect.body =
      .player (.giveCounters (.triggerPlayer .damagedPlayer) .poison (.const (Int.ofNat n))) ∧
    (poisonousTrigger n).onceEachTurn = false ∧
    (poisonousTrigger n).onceEver = false ∧
    (poisonousTrigger n).optionalOnceEachTurn = false ∧
    (poisonousTrigger n).isManaAbility = false ∧
    (poisonousTrigger n).isManaSpentCastScry = false := by
  have hmana : (poisonousTrigger n).isManaAbility = false := by
    simp [poisonousTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

theorem poisonousTriggerVal?_poisonousTrigger (n : Nat) :
    poisonousTriggerVal? (poisonousTrigger n) = some n := rfl

theorem poisonousTriggerVal?_eq_some_iff (tr : TriggeredAbility) (n : Nat) :
    poisonousTriggerVal? tr = some n ↔ tr = poisonousTrigger n := by
  constructor
  · intro h
    rcases tr with ⟨word, pat, grp, intIf, zones, lim, ⟨⟨slots, cross⟩, body⟩, isBak⟩
    unfold poisonousTriggerVal? at h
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
    exact poisonousTriggerVal?_poisonousTrigger n

theorem poisonousTrigger_injective {n m : Nat}
    (h : poisonousTrigger n = poisonousTrigger m) : n = m := by
  have h1 := congrArg poisonousTriggerVal? h
  simp [poisonousTriggerVal?_poisonousTrigger] at h1
  exact h1

theorem poisonousValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.poisonousValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.poisonousValues ks :=
  countedValues_applyTextChanges .poisonous tcs ks

theorem poisonousCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.poisonousCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.poisonousCount ks :=
  countedCount_applyTextChanges .poisonous tcs ks

theorem hasPoisonous_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasPoisonous (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasPoisonous ks :=
  hasCounted_applyTextChanges .poisonous tcs ks

/-! ### 2. CR 702.70b — Cumulativity & Multiplicity Preservation -/

theorem poisonousCount_eq_poisonousValues_size (ks : Array KeywordAbility) :
    KeywordAbility.poisonousCount ks = (KeywordAbility.poisonousValues ks).size :=
  countedCount_eq_countedValues_size .poisonous ks

theorem hasPoisonous_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasPoisonous ks = true ↔ ∃ n, KeywordAbility.counted .poisonous n ∈ ks :=
  hasCounted_iff_exists_mem .poisonous ks

theorem poisonousCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.poisonousCount ks ↔ KeywordAbility.hasPoisonous ks = true :=
  countedCount_pos_iff .poisonous ks

theorem add_poisonous (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted .poisonous n) = ks.push (.counted .poisonous n) :=
  add_counted .poisonous rfl ks n

theorem poisonousValues_add_poisonous (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.poisonousValues (KeywordAbility.add ks (.counted .poisonous n)) =
      (KeywordAbility.poisonousValues ks).push n :=
  countedValues_add_counted .poisonous rfl ks n

theorem poisonousValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.poisonousValues (KeywordAbility.add ks k) =
      match k with
      | .counted .poisonous n => (KeywordAbility.poisonousValues ks).push n
      | _ => KeywordAbility.poisonousValues ks := by
  change KeywordAbility.countedValues .poisonous (KeywordAbility.add ks k) = _
  rw [countedValues_add .poisonous rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem poisonousCount_add_poisonous (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.poisonousCount (KeywordAbility.add ks (.counted .poisonous n)) =
      KeywordAbility.poisonousCount ks + 1 :=
  countedCount_add_counted .poisonous rfl ks n

theorem poisonousCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.poisonousCount (KeywordAbility.add ks k) =
      KeywordAbility.poisonousCount ks + match k with | .counted .poisonous _ => 1 | _ => 0 := by
  change KeywordAbility.countedCount .poisonous (KeywordAbility.add ks k) = _
  rw [countedCount_add .poisonous rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem merge_poisonous_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .poisonous n] #[.counted .poisonous m] =
      #[.counted .poisonous n, .counted .poisonous m] :=
  merge_counted_preserves_multiplicity .poisonous rfl n m

theorem poisonousValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.poisonousValues (KeywordAbility.merge a b) =
      KeywordAbility.poisonousValues a ++ KeywordAbility.poisonousValues b :=
  countedValues_merge .poisonous rfl a b

theorem merge_hasPoisonous_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasPoisonous (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasPoisonous a = true ∨ KeywordAbility.hasPoisonous b = true :=
  merge_hasCounted_iff .poisonous rfl a b

theorem poisonousCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.poisonousCount (KeywordAbility.merge a b) =
      KeywordAbility.poisonousCount a + KeywordAbility.poisonousCount b :=
  countedCount_merge .poisonous rfl a b

theorem poisonousCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.poisonousCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.poisonousCount ks) 0 :=
  countedCount_mergeAll .poisonous rfl kss

theorem expandAll_append_triggeredAbilities_po (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).triggeredAbilities =
      (KeywordAbility.expandAll a).triggeredAbilities ++
        (KeywordAbility.expandAll b).triggeredAbilities :=
  expandAll_append_triggeredAbilities a b

theorem expandAll_push_poisonous_triggeredAbilities (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted .poisonous n))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (poisonousTrigger n) :=
  expandAll_push_counted_triggeredAbilities .poisonous poisonousTrigger (fun _ => rfl) ks n

theorem expandAll_replicate_poisonous_triggeredAbilities (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted .poisonous n))).triggeredAbilities =
      Array.replicate k (poisonousTrigger n) :=
  expandAll_replicate_counted_triggeredAbilities .poisonous poisonousTrigger (fun _ => rfl) k n

theorem expandAll_map_poisonous_triggeredAbilities (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted .poisonous))).triggeredAbilities =
      ns.map poisonousTrigger :=
  expandAll_map_counted_triggeredAbilities .poisonous poisonousTrigger (fun _ => rfl) ns

end KeywordAbility

namespace EventObject

theorem hasPoisonous_iff_mem (eo : EventObject) :
    KeywordAbility.hasPoisonous eo.keywords = true ↔ ∃ n, KeywordAbility.counted .poisonous n ∈ eo.keywords :=
  KeywordAbility.hasPoisonous_iff_exists_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Poisonous Keyword Counters -/

namespace CounterKind

theorem grantedKeyword?_ne_poisonous (ck : CounterKind) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted .poisonous n) :=
  CounterKind.grantedKeyword?_ne_counted ck .poisonous n

end CounterKind

namespace Game

theorem keywordCounterAbilities_poisonousValues_empty (o : GameObject) :
    KeywordAbility.poisonousValues (Game.keywordCounterAbilities o) = #[] :=
  keywordCounterAbilities_countedValues_empty .poisonous rfl o

theorem keywordCounterAbilities_hasPoisonous_false (o : GameObject) :
    KeywordAbility.hasPoisonous (Game.keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasCounted_false .poisonous rfl o

theorem keywordCounterAbilities_poisonousCount_zero (o : GameObject) :
    KeywordAbility.poisonousCount (Game.keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countedCount_zero .poisonous rfl o

/-! ### 4. Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot Consistency -/

theorem keywordFunctionsInZone_poisonous (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .poisonous n) = (zk == .battlefield) := by
  cases zk <;> rfl

theorem expandedKeywordTriggers_poisonous_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .poisonous n] =
      (KeywordAbility.expand (.counted .poisonous n)).triggeredAbilities := rfl

theorem expandedKeywordTriggers_poisonous_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .poisonous n, .counted .poisonous m] =
      (KeywordAbility.expand (.counted .poisonous n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .poisonous m)).triggeredAbilities := rfl

theorem expandedKeywordTriggers_append_po (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b :=
  expandedKeywordTriggers_append_counted a b

theorem expandedKeywordTriggers_push_poisonous (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted .poisonous n)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.poisonousTrigger n) :=
  expandedKeywordTriggers_push_counted .poisonous KeywordAbility.poisonousTrigger (fun _ => rfl) ks n

theorem expandedKeywordTriggers_poisonous_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.counted .poisonous n)) =
      Array.replicate k (KeywordAbility.poisonousTrigger n) :=
  expandedKeywordTriggers_counted_replicate .poisonous KeywordAbility.poisonousTrigger (fun _ => rfl) k n

theorem expandedKeywordTriggers_poisonous_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted .poisonous)) =
      ns.map KeywordAbility.poisonousTrigger :=
  expandedKeywordTriggers_counted_map .poisonous KeywordAbility.poisonousTrigger (fun _ => rfl) ns

private theorem expand_nonPoisonous_poisonousTriggerVal?_empty (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .poisonous n) :
    (KeywordAbility.expand k).triggeredAbilities.filterMap KeywordAbility.poisonousTriggerVal? = #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk => cases mk <;> rfl
    | playtest pk => cases pk <;> rfl
    | _ => rfl
  | playtest pk => cases pk <;> rfl
  | counted ck n =>
    cases ck with
    | poisonous => exact absurd rfl (hnon n)
    | _ => rfl
  | mayhem cost =>
    dsimp only [KeywordAbility.expand]
    split <;> rfl
  | _ => rfl

theorem expandedKeywordTriggers_filterMap_poisonousTriggerVal? (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filterMap KeywordAbility.poisonousTriggerVal? =
      KeywordAbility.poisonousValues ks :=
  expandedKeywordTriggers_filterMap_countedTriggerVal? .poisonous KeywordAbility.poisonousTrigger
    KeywordAbility.poisonousTriggerVal? (fun _ => rfl) KeywordAbility.poisonousTriggerVal?_poisonousTrigger
    expand_nonPoisonous_poisonousTriggerVal?_empty ks

theorem mem_expandedKeywordTriggers_poisonous_of_mem {ks : Array KeywordAbility} {n : Nat}
    (hmem : KeywordAbility.counted .poisonous n ∈ ks) :
    KeywordAbility.poisonousTrigger n ∈ expandedKeywordTriggers ks :=
  mem_expandedKeywordTriggers_counted_of_mem .poisonous KeywordAbility.poisonousTrigger
    KeywordAbility.poisonousTriggerVal? (fun _ => rfl) KeywordAbility.poisonousTriggerVal?_poisonousTrigger
    KeywordAbility.poisonousTriggerVal?_eq_some_iff expand_nonPoisonous_poisonousTriggerVal?_empty hmem

theorem resolveProtectionKeywords_poisonousValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.poisonousValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.poisonousValues ks :=
  resolveProtectionKeywords_countedValues .poisonous src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_poisonousCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.poisonousCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.poisonousCount ks :=
  resolveProtectionKeywords_countedCount .poisonous src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_hasPoisonous (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasPoisonous (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasPoisonous ks :=
  resolveProtectionKeywords_hasCounted .poisonous src ks dropUnchosen cmdId?

theorem baseKeywordsWithCounters_lki_poisonousValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.poisonousValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.poisonousValues o.printed.keywords :=
  baseKeywordsWithCounters_lki_countedValues .poisonous g o hlki

theorem baseKeywordsWithCounters_faceDown_poisonousValues_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.poisonousValues (g.baseKeywordsWithCounters o) = #[] :=
  baseKeywordsWithCounters_faceDown_countedValues_empty .poisonous rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceDown_no_poisonous (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasPoisonous (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.poisonousCount (g.baseKeywordsWithCounters o) = 0 :=
  baseKeywordsWithCounters_faceDown_no_counted .poisonous rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_poisonousValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.poisonousValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.poisonousValues (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedValues .poisonous rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_poisonousCount_and_has (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.poisonousCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.poisonousCount (g.baseCard o).keywords ∧
    KeywordAbility.hasPoisonous (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasPoisonous (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedCount_and_has .poisonous rfl g o hlki hfd

theorem poisonousValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.poisonousValues o = KeywordAbility.poisonousValues o.printed.keywords :=
  countedValues_lkiSnapshot .poisonous g o hlki

theorem hasPoisonous_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasPoisonous o = KeywordAbility.hasPoisonous o.printed.keywords ∧
    g.poisonousCount o = KeywordAbility.poisonousCount o.printed.keywords :=
  hasCounted_and_count_lkiSnapshot .poisonous g o hlki

theorem poisonousValues_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.poisonousValues (lkiEventObjectAsGameObject eo) =
      KeywordAbility.poisonousValues eo.keywords :=
  countedValues_lkiEventObjectAsGameObject .poisonous rfl g eo

theorem hasPoisonous_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasPoisonous (lkiEventObjectAsGameObject eo) = KeywordAbility.hasPoisonous eo.keywords ∧
    g.poisonousCount (lkiEventObjectAsGameObject eo) = KeywordAbility.poisonousCount eo.keywords :=
  hasCounted_and_count_lkiEventObjectAsGameObject .poisonous rfl g eo

theorem mkLayer6InitState_masked_no_poisonous (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.poisonousValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasPoisonous
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.poisonousCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false :=
  mkLayer6InitState_masked_no_counted .poisonous mode trackKw o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

theorem mkLayer6InitState_faceUp_poisonous (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.poisonousValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.poisonousValues bc.keywords ∧
    KeywordAbility.poisonousCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.poisonousCount bc.keywords ∧
    KeywordAbility.hasPoisonous
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasPoisonous bc.keywords :=
  mkLayer6InitState_faceUp_counted .poisonous mode trackKw hnotStat o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

theorem applyLayer6Removal_all_no_poisonous (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.poisonousValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasPoisonous (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.poisonousCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false :=
  applyLayer6Removal_all_no_counted .poisonous trackKw isOnBf st

theorem applyLayer6Removal_loseIndestructible_preserves_poisonous (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.poisonousValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.poisonousValues st.kw :=
  applyLayer6Removal_loseIndestructible_preserves_counted .poisonous trackKw isOnBf st

theorem applyLayer6Removal_loseKeywords_poisonousValues (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.poisonousValues
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.poisonousValues st.kw).filter (fun n => !ks.contains (.counted .poisonous n)) :=
  applyLayer6Removal_loseKeywords_countedValues .poisonous isOnBf ks st

theorem applyLayer6Removal_loseKeywords_preserves_poisonous (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasPoisonous ks = false) :
    KeywordAbility.poisonousValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.poisonousValues st.kw :=
  applyLayer6Removal_loseKeywords_preserves_counted .poisonous trackKw isOnBf ks st hno

theorem applyLayer6Removal_poisonousCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.poisonousCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.poisonousCount st.kw :=
  applyLayer6Removal_countedCount_le .poisonous trackKw isOnBf rem st

theorem applyLayer6Entry_hasPoisonous_of_addPoisonous (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasPoisonous e.addKw = true) :
    KeywordAbility.hasPoisonous (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasCounted_of_addCounted .poisonous rfl mode isOnBf tsOf cur e hadd

theorem applyLayer6Entry_poisonous_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.poisonousValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.poisonousValues cur.kw ++ KeywordAbility.poisonousValues e.addKw ∧
    KeywordAbility.poisonousCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.poisonousCount cur.kw + KeywordAbility.poisonousCount e.addKw :=
  applyLayer6Entry_counted_of_no_removal .poisonous rfl mode isOnBf tsOf cur e hrem

theorem finalizeLayer6State_poisonousCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.poisonousCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.poisonousCount st.kw :=
  finalizeLayer6State_countedCount_le .poisonous g mode trackKw o bc oTcs intrinsicLandMana
    peerStaticsOf? st

theorem finalizeLayer6State_full_poisonous_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ n, KeywordAbility.counted .poisonous n ∈ fin.kw →
      KeywordAbility.poisonousTrigger n ∈ fin.triggers :=
  finalizeLayer6State_full_counted_triggers .poisonous KeywordAbility.poisonousTrigger
    KeywordAbility.poisonousTriggerVal? (fun _ => rfl) KeywordAbility.poisonousTriggerVal?_poisonousTrigger
    KeywordAbility.poisonousTriggerVal?_eq_some_iff expand_nonPoisonous_poisonousTriggerVal?_empty
    g o bc oTcs intrinsicLandMana peerStaticsOf? st

theorem finalizeLayer6State_full_poisonousTriggerVals_ge (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.poisonousCount fin.kw ≤
      (fin.triggers.filterMap KeywordAbility.poisonousTriggerVal?).size :=
  finalizeLayer6State_full_countedTriggerVals_ge .poisonous KeywordAbility.poisonousTrigger
    KeywordAbility.poisonousTriggerVal? (fun _ => rfl) KeywordAbility.poisonousTriggerVal?_poisonousTrigger
    expand_nonPoisonous_poisonousTriggerVal?_empty g o bc oTcs intrinsicLandMana peerStaticsOf? st

theorem evalLayer6Fast_hasPoisonous_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasPoisonous (g.evalLayer6Fast o).kw =
      KeywordAbility.hasPoisonous (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasPoisonous (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_poisonousValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.poisonousValues (g.evalLayer6Fast o).kw =
      KeywordAbility.poisonousValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.poisonousValues (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_poisonousCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.poisonousCount (g.evalLayer6Fast o).kw =
      KeywordAbility.poisonousCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.poisonousCount (g.evalLayer6Fast_kw o)

theorem triggeredAbilities_eq_evalLayer6_poisonous (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

theorem snapshot_hasPoisonous_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasPoisonous (g.snapshot o).keywords =
      KeywordAbility.hasPoisonous (g.evalLayer6Fast o).kw := rfl

theorem snapshot_hasPoisonous_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasPoisonous (g.snapshot o).keywords =
      KeywordAbility.hasPoisonous (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasPoisonous_eq_evalLayer6 g o

theorem snapshot_poisonousValues_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.poisonousValues (g.snapshot o).keywords =
      KeywordAbility.poisonousValues (g.evalLayer6Fast o).kw := rfl

theorem snapshot_poisonousValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.poisonousValues (g.snapshot o).keywords =
      KeywordAbility.poisonousValues (g.evalLayer6 o).kw :=
  evalLayer6Fast_poisonousValues_eq_evalLayer6 g o

theorem snapshot_poisonousCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.poisonousCount (g.snapshot o).keywords =
      KeywordAbility.poisonousCount (g.evalLayer6Fast o).kw := rfl

theorem snapshot_poisonousCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.poisonousCount (g.snapshot o).keywords =
      KeywordAbility.poisonousCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_poisonousCount_eq_evalLayer6 g o

theorem snapshot_triggeredAbilities_eq_evalLayer6_poisonous (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

end Game
end Mtg.Engine
