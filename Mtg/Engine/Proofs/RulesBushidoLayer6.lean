import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesCountedKeywordLayer6

/-!
# CR 702.45 Bushido AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesBushidoLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.45 (Bushido)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesCountedKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`). Generic cumulative `CountedKeyword` Layer-6 lemmas delegate to
`Mtg.Engine.Proofs.RulesCountedKeywordLayer6`.
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Bushido n` keyword ability (CR 702.45a). -/
def bushido (n : Nat) : KeywordAbility := .counted .bushido n

end Keyword

namespace KeywordAbility

/-- The CR 702.45a triggered ability expanded from `Bushido n`:
`"Whenever this creature blocks or becomes blocked, it gets +N/+N until end of turn."` -/
def bushidoTrigger (n : Nat) : TriggeredAbility :=
  { word := .whenever
    pattern := .or (.blocks (.sameAs .this)) (.becomesBlocked (.sameAs .this))
    effect := { body := Instruction.pumpFixed .this (Int.ofNat n) (Int.ofNat n) } }

/-- True when `ks` contains any `Bushido N` keyword ability (CR 702.45a). -/
def hasBushido (ks : Array KeywordAbility) : Bool :=
  KeywordAbility.hasCounted .bushido ks

/-- Individual bushido values `n` for each `.counted .bushido n` instance in `ks`, preserving
order and multiplicity (CR 702.45a–b). -/
def bushidoValues (ks : Array KeywordAbility) : Array Nat :=
  KeywordAbility.countedValues .bushido ks

/-- Total number of `Bushido N` instances in `ks` (CR 702.45b: each triggers separately). -/
def bushidoCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countedCount .bushido ks

/-- Extract `n` when `tr` is the exact CR 702.45a Bushido trigger `bushidoTrigger n`. -/
def bushidoTriggerVal? (tr : TriggeredAbility) : Option Nat :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body, tr.isBackup with
  | .whenever, .or (.blocks (.sameAs .this)) (.becomesBlocked (.sameAs .this) 1), .perOccurrence,
    none, [.battlefield], .unlimited, [], [],
    .installEffect (.applyContinuous .untilEndOfTurn .this
      (.modifyPT (.const (Int.ofNat n)) (.const (Int.ofNat m)))), false =>
    if n == m then some n else none
  | _, _, _, _, _, _, _, _, _, _ => none

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Bushido N` keyword ability in Layer 6 (CR 702.45a). -/
def hasBushido (g : Game) (o : GameObject) : Bool :=
  g.hasCounted .bushido o

/-- Individual bushido values for each `.counted .bushido n` instance currently on `o` in Layer 6,
preserving order and multiplicity (CR 702.45a–b). -/
def bushidoValues (g : Game) (o : GameObject) : Array Nat :=
  g.countedValues .bushido o

/-- Number of `Bushido N` instances currently on `o` in Layer 6 (CR 702.45b). -/
def bushidoCount (g : Game) (o : GameObject) : Nat :=
  g.countedCount .bushido o

end Game

/-! ### 1. CR 702.45a — AST, Canonical Name, Tag Matching, Expansion & Layer-3 Invariance -/

namespace CountedKeyword

/-- CR 702.45a: Canonical Oracle text name of `CountedKeyword.bushido`. -/
theorem bushido_oracleName : CountedKeyword.bushido.oracleName = "bushido" := rfl

/-- CR 702.45a: `CountedKeyword.bushido` belongs to `CountedKeyword.all`. -/
theorem bushido_mem_all : CountedKeyword.bushido ∈ CountedKeyword.all :=
  CountedKeyword.mem_all .bushido

/-- CR 702.45a: `CountedKeyword.ofOracle?` parses `"bushido"` to `some .bushido`. -/
theorem bushido_ofOracle? : CountedKeyword.ofOracle? "bushido" = some .bushido := rfl

/-- CR 702.45b: Multiple instances of bushido are cumulative (`CountedKeyword.isCumulative = true`). -/
theorem bushido_isCumulative : CountedKeyword.bushido.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

/-- CR 702.45a: Canonical Oracle text name of `ParamKeywordTag.counted .bushido`. -/
theorem counted_bushido_oracleName :
    (ParamKeywordTag.counted .bushido).oracleName = "bushido" := rfl

/-- CR 702.45a: `ParamKeywordTag.ofOracle?` parses `"bushido"` to `some (.counted .bushido)`. -/
theorem counted_bushido_ofOracle? :
    ParamKeywordTag.ofOracle? "bushido" = some (.counted .bushido) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "bushido".trimAscii.copy = "bushido" :=
    trimAscii_copy_eq_self_of_no_ws "bushido" (by decide)
  have hlow : "bushido".map Char.toLower = "bushido" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.45a: `ParamKeywordTag.ofOracle?` parses capitalized Oracle text `"Bushido"` to
`some (.counted .bushido)`. -/
theorem counted_bushido_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Bushido" = some (.counted .bushido) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Bushido".trimAscii.copy = "Bushido" :=
    trimAscii_copy_eq_self_of_no_ws "Bushido" (by decide)
  have hlow : "Bushido".map Char.toLower = "bushido" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.45a: Layer-3 text-changing effects leave `CountedKeyword.bushido`
unchanged. -/
theorem applyTextChanges_countedKeyword_bushido (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.bushido = CountedKeyword.bushido := rfl

/-- CR 612.2 / 613.1c / 702.45a: Layer-3 text-changing effects leave `KeywordAbility.counted .bushido n`
completely unchanged. -/
theorem applyTextChanges_bushido (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .bushido n) =
      KeywordAbility.counted .bushido n :=
  applyTextChanges_counted .bushido tcs n

/-- CR 612.2 / 613.1c / 702.45a: Empty Layer-3 text changes leave `KeywordAbility.bushidoTrigger n`
unchanged. -/
theorem applyTextChanges_empty_bushidoTrigger (n : Nat) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.bushidoTrigger n) =
      KeywordAbility.bushidoTrigger n := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.45b: Multiple instances of bushido on the same creature trigger separately. -/
theorem bushido_isCumulative (n : Nat) :
    (KeywordAbility.counted .bushido n).isCumulative = true := rfl

/-- CR 702.45a: Keyword-tag matching for `Bushido N` (`"with bushido"` / `"without bushido"`). -/
theorem matchesTag_bushido (n : Nat) :
    (KeywordAbility.counted .bushido n).matchesTag (.param (.counted .bushido)) = true := rfl

/-- CR 702.45a: `Bushido N` never matches any `SimpleKeyword` tag. -/
theorem matchesTag_bushido_simple_false (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.counted .bushido n).matchesTag (.simple sk) = false := rfl

/-- CR 702.45a: `Bushido N` matches a parameterized tag `.param pt` iff `pt = .counted .bushido`. -/
theorem matchesTag_bushido_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.counted .bushido n).matchesTag (.param pt) = true ↔ pt = .counted .bushido :=
  matchesTag_counted_param_iff .bushido n pt

/-- CR 702.45a: A `KeywordAbility` matches `.param (.counted .bushido)` iff it is `.counted .bushido n`
for some `n : Nat`. -/
theorem matchesTag_eq_param_bushido_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .bushido)) = true ↔ ∃ n, kw = .counted .bushido n :=
  matchesTag_eq_param_counted_iff .bushido rfl kw

/-- CR 702.45a: `KeywordAbility.hasTag ks (.param (.counted .bushido))` agrees identically with
`KeywordAbility.hasBushido ks`. -/
theorem hasTag_bushido_eq_hasBushido (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .bushido)) = KeywordAbility.hasBushido ks :=
  hasTag_counted_eq_hasCounted .bushido rfl ks

/-- CR 702.45a: `Bushido N` expands purely to its `"blocks or becomes blocked"` `+N/+N`
until-end-of-turn triggered ability (`bushidoTrigger n`), with no static, activated,
special-action, additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_bushido_triggered (n : Nat) :
    (KeywordAbility.expand (.counted .bushido n)).triggeredAbilities = #[bushidoTrigger n] ∧
    (KeywordAbility.expand (.counted .bushido n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .bushido n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .bushido n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .bushido n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .bushido n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .bushido n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.45a / 508.3a / 509.3a,c / 603.10: Bushido's `"blocks or becomes blocked"` trigger
pattern is neither a look-back trigger nor an attack trigger. -/
theorem expand_bushido_pattern_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .bushido n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, false)] := by
  rw [(expand_bushido_triggered n).1]
  simp [bushidoTrigger, TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger]

/-- CR 702.45a / 113.6 / 115.10a / 509.3a,c / 603.4 / 605.1b / 611.2 / 613.4c / 514.2:
Structural contract of `bushidoTrigger n`. -/
theorem bushidoTrigger_fields (n : Nat) :
    (bushidoTrigger n).word = .whenever ∧
    (bushidoTrigger n).pattern = .or (.blocks (.sameAs .this)) (.becomesBlocked (.sameAs .this)) ∧
    (bushidoTrigger n).grouping = .perOccurrence ∧
    (bushidoTrigger n).interveningIf? = none ∧
    (bushidoTrigger n).activeZones = #[.battlefield] ∧
    (bushidoTrigger n).limit = .unlimited ∧
    (bushidoTrigger n).effect.targets = .none ∧
    (bushidoTrigger n).effect.body =
      .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT (.const (Int.ofNat n)) (.const (Int.ofNat n)))) ∧
    (bushidoTrigger n).onceEachTurn = false ∧
    (bushidoTrigger n).onceEver = false ∧
    (bushidoTrigger n).optionalOnceEachTurn = false ∧
    (bushidoTrigger n).isManaAbility = false ∧
    (bushidoTrigger n).isManaSpentCastScry = false := by
  have hmana : (bushidoTrigger n).isManaAbility = false := by
    simp [bushidoTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

/-- `bushidoTriggerVal?` recovers `some n` from `bushidoTrigger n`. -/
theorem bushidoTriggerVal?_bushidoTrigger (n : Nat) :
    bushidoTriggerVal? (bushidoTrigger n) = some n := by
  change (if n == n then some n else none) = some n
  simp

/-- `bushidoTriggerVal? tr = some n` iff `tr = bushidoTrigger n`. -/
theorem bushidoTriggerVal?_eq_some_iff (tr : TriggeredAbility) (n : Nat) :
    bushidoTriggerVal? tr = some n ↔ tr = bushidoTrigger n := by
  constructor
  · intro h
    rcases tr with ⟨word, pat, grp, intIf, zones, lim, ⟨⟨slots, cross⟩, body⟩, isBak⟩
    unfold bushidoTriggerVal? at h
    dsimp only at h
    split at h
    · rename_i k m hzones hslots hcross
      split at h
      next heq =>
        have hkm : k = m := beq_iff_eq.mp heq
        subst hkm
        injection h with hnk
        subst hnk
        have hz : zones = #[.battlefield] := Array.ext' hzones
        have hs : slots = #[] := Array.ext' hslots
        have hc : cross = #[] := Array.ext' hcross
        rw [hz, hs, hc]
        rfl
      next => exact nomatch h
    · exact nomatch h
  · rintro rfl
    exact bushidoTriggerVal?_bushidoTrigger n

/-- `bushidoTrigger` is injective in `n` (distinct `Bushido n` and `Bushido m` produce distinct
triggered abilities). -/
theorem bushidoTrigger_injective {n m : Nat} (h : bushidoTrigger n = bushidoTrigger m) : n = m := by
  have h1 := congrArg bushidoTriggerVal? h
  simp [bushidoTriggerVal?_bushidoTrigger] at h1
  exact h1

/-- CR 612.2 / 613.1c / 702.45a–b: Layer-3 text-changing effects preserve `bushidoValues`
identically across any keyword array. -/
theorem bushidoValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.bushidoValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.bushidoValues ks :=
  countedValues_applyTextChanges .bushido tcs ks

/-- CR 612.2 / 613.1c / 702.45b: Layer-3 text-changing effects preserve `bushidoCount` identically. -/
theorem bushidoCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.bushidoCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.bushidoCount ks :=
  countedCount_applyTextChanges .bushido tcs ks

/-- CR 612.2 / 613.1c / 702.45a: Layer-3 text-changing effects neither add nor remove Bushido. -/
theorem hasBushido_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasBushido (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasBushido ks :=
  hasCounted_applyTextChanges .bushido tcs ks

/-! ### 2. CR 702.45b — Cumulativity & Multiplicity Preservation -/

/-- CR 702.45b: `bushidoCount ks` equals `(bushidoValues ks).size`. -/
theorem bushidoCount_eq_bushidoValues_size (ks : Array KeywordAbility) :
    KeywordAbility.bushidoCount ks = (KeywordAbility.bushidoValues ks).size :=
  countedCount_eq_countedValues_size .bushido ks

/-- CR 702.45a: `hasBushido ks = true` iff some `.counted .bushido n` belongs to `ks`. -/
theorem hasBushido_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasBushido ks = true ↔ ∃ n, KeywordAbility.counted .bushido n ∈ ks :=
  hasCounted_iff_exists_mem .bushido ks

/-- CR 702.45a–b: `0 < bushidoCount ks` iff `hasBushido ks = true`. -/
theorem bushidoCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.bushidoCount ks ↔ KeywordAbility.hasBushido ks = true :=
  countedCount_pos_iff .bushido ks

/-- CR 702.45b / 113.2c: Adding `.counted .bushido n` always pushes a new entry. -/
theorem add_bushido (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted .bushido n) = ks.push (.counted .bushido n) :=
  add_counted .bushido rfl ks n

/-- CR 702.45b: Adding `.counted .bushido n` appends `n` to `bushidoValues`. -/
theorem bushidoValues_add_bushido (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.bushidoValues (KeywordAbility.add ks (.counted .bushido n)) =
      (KeywordAbility.bushidoValues ks).push n :=
  countedValues_add_counted .bushido rfl ks n

/-- CR 702.45b: Adding any keyword `k` appends `n` to `bushidoValues` iff `k = .counted .bushido n`,
and leaves `bushidoValues` unchanged otherwise. -/
theorem bushidoValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.bushidoValues (KeywordAbility.add ks k) =
      match k with
      | .counted .bushido n => (KeywordAbility.bushidoValues ks).push n
      | _ => KeywordAbility.bushidoValues ks := by
  change KeywordAbility.countedValues .bushido (KeywordAbility.add ks k) = _
  rw [countedValues_add .bushido rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

/-- CR 702.45b: Adding `.counted .bushido n` strictly increments `bushidoCount` by `1`. -/
theorem bushidoCount_add_bushido (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.bushidoCount (KeywordAbility.add ks (.counted .bushido n)) =
      KeywordAbility.bushidoCount ks + 1 :=
  countedCount_add_counted .bushido rfl ks n

/-- CR 702.45b: Adding any keyword `k` increments `bushidoCount` by `1` iff `k` is a Bushido
instance, and preserves it otherwise. -/
theorem bushidoCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.bushidoCount (KeywordAbility.add ks k) =
      KeywordAbility.bushidoCount ks + match k with | .counted .bushido _ => 1 | _ => 0 := by
  change KeywordAbility.countedCount .bushido (KeywordAbility.add ks k) = _
  rw [countedCount_add .bushido rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

/-- CR 702.45b: Merging two bushido instances retains both entries (even for identical `n`). -/
theorem merge_bushido_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .bushido n] #[.counted .bushido m] =
      #[.counted .bushido n, .counted .bushido m] :=
  merge_counted_preserves_multiplicity .bushido rfl n m

/-- CR 702.45b: Merging `a` and `b` concatenates their `bushidoValues` in order. -/
theorem bushidoValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.bushidoValues (KeywordAbility.merge a b) =
      KeywordAbility.bushidoValues a ++ KeywordAbility.bushidoValues b :=
  countedValues_merge .bushido rfl a b

/-- Merging two keyword arrays has Bushido iff either input array has Bushido. -/
theorem merge_hasBushido_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasBushido (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasBushido a = true ∨ KeywordAbility.hasBushido b = true :=
  merge_hasCounted_iff .bushido rfl a b

/-- CR 702.45b: Merging `a` and `b` adds their Bushido counts exactly. -/
theorem bushidoCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.bushidoCount (KeywordAbility.merge a b) =
      KeywordAbility.bushidoCount a + KeywordAbility.bushidoCount b :=
  countedCount_merge .bushido rfl a b

/-- CR 702.45b: Merging an array of keyword arrays via `KeywordAbility.mergeAll` adds their
Bushido counts across every input array. -/
theorem bushidoCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.bushidoCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.bushidoCount ks) 0 :=
  countedCount_mergeAll .bushido rfl kss

/-- `KeywordAbility.expandAll` distributes `triggeredAbilities` over array concatenation. -/
theorem expandAll_append_triggeredAbilities_bu (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).triggeredAbilities =
      (KeywordAbility.expandAll a).triggeredAbilities ++
        (KeywordAbility.expandAll b).triggeredAbilities :=
  expandAll_append_triggeredAbilities a b

/-- CR 702.45a–b: Pushing `.counted .bushido n` onto `ks` appends `bushidoTrigger n` onto
`(KeywordAbility.expandAll ks).triggeredAbilities`. -/
theorem expandAll_push_bushido_triggeredAbilities (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted .bushido n))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (bushidoTrigger n) :=
  expandAll_push_counted_triggeredAbilities .bushido bushidoTrigger (fun _ => rfl) ks n

/-- CR 702.45b: Expanding `k` identical instances of `Bushido n` yields `k` separate copies of
`bushidoTrigger n`. -/
theorem expandAll_replicate_bushido_triggeredAbilities (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted .bushido n))).triggeredAbilities =
      Array.replicate k (bushidoTrigger n) :=
  expandAll_replicate_counted_triggeredAbilities .bushido bushidoTrigger (fun _ => rfl) k n

/-- CR 702.45a–b: Expanding any array of Bushido instances `ns.map (.counted .bushido)` yields
exactly `ns.map bushidoTrigger` in order (including distinct values and `Bushido 0`). -/
theorem expandAll_map_bushido_triggeredAbilities (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted .bushido))).triggeredAbilities =
      ns.map bushidoTrigger :=
  expandAll_map_counted_triggeredAbilities .bushido bushidoTrigger (fun _ => rfl) ns

end KeywordAbility

namespace EventObject

/-- CR 702.45a / 113.7a: An `EventObject` snapshot has Bushido iff its recorded `keywords`
contains `.counted .bushido n` for some `n`. -/
theorem hasBushido_iff_mem (eo : EventObject) :
    KeywordAbility.hasBushido eo.keywords = true ↔ ∃ n, KeywordAbility.counted .bushido n ∈ eo.keywords :=
  KeywordAbility.hasBushido_iff_exists_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Bushido Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grant Bushido. -/
theorem grantedKeyword?_ne_bushido (ck : CounterKind) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted .bushido n) :=
  CounterKind.grantedKeyword?_ne_counted ck .bushido n

end CounterKind

namespace Game

/-- CR 122.1b: `Game.keywordCounterAbilities o` never contains any Bushido value. -/
theorem keywordCounterAbilities_bushidoValues_empty (o : GameObject) :
    KeywordAbility.bushidoValues (Game.keywordCounterAbilities o) = #[] :=
  keywordCounterAbilities_countedValues_empty .bushido rfl o

/-- CR 122.1b: `Game.keywordCounterAbilities o` never grants Bushido (`hasBushido = false`). -/
theorem keywordCounterAbilities_hasBushido_false (o : GameObject) :
    KeywordAbility.hasBushido (Game.keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasCounted_false .bushido rfl o

/-- CR 122.1b: `Game.keywordCounterAbilities o` contributes `0` Bushido instances. -/
theorem keywordCounterAbilities_bushidoCount_zero (o : GameObject) :
    KeywordAbility.bushidoCount (Game.keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countedCount_zero .bushido rfl o

/-! ### 4. CR 702.45a–b / CR 101.2 / CR 113.2c / CR 113.6 / CR 113.7a / CR 305.7 / CR 613.1a,c,f / CR 702.178b / CR 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot Consistency -/

/-- CR 113.6 / 702.45a / 702.178b: `keywordFunctionsInZone` classifies `Bushido N` as
battlefield-only. -/
theorem keywordFunctionsInZone_bushido (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .bushido n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.45a: `expandedKeywordTriggers` expands a single `Bushido N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_bushido_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .bushido n] =
      (KeywordAbility.expand (.counted .bushido n)).triggeredAbilities := rfl

/-- CR 702.45b: `expandedKeywordTriggers` preserves multiplicity for multiple `Bushido`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_bushido_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .bushido n, .counted .bushido m] =
      (KeywordAbility.expand (.counted .bushido n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .bushido m)).triggeredAbilities := rfl

/-- `expandedKeywordTriggers` distributes over array concatenation (`a ++ b`). -/
theorem expandedKeywordTriggers_append_bu (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b :=
  expandedKeywordTriggers_append_counted a b

/-- CR 702.45a–b: Pushing `.counted .bushido n` onto `ks` appends `bushidoTrigger n` onto
`expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_push_bushido (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted .bushido n)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.bushidoTrigger n) :=
  expandedKeywordTriggers_push_counted .bushido KeywordAbility.bushidoTrigger (fun _ => rfl) ks n

/-- CR 702.45b: `expandedKeywordTriggers` on `k` identical instances of `Bushido n` produces
`k` copies of `bushidoTrigger n`. -/
theorem expandedKeywordTriggers_bushido_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.counted .bushido n)) =
      Array.replicate k (KeywordAbility.bushidoTrigger n) :=
  expandedKeywordTriggers_counted_replicate .bushido KeywordAbility.bushidoTrigger (fun _ => rfl) k n

/-- CR 702.45a–b: `expandedKeywordTriggers` on any array of Bushido instances
`ns.map (.counted .bushido)` produces exactly `ns.map bushidoTrigger`. -/
theorem expandedKeywordTriggers_bushido_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted .bushido)) =
      ns.map KeywordAbility.bushidoTrigger :=
  expandedKeywordTriggers_counted_map .bushido KeywordAbility.bushidoTrigger (fun _ => rfl) ns

private theorem expand_nonBushido_bushidoTriggerVal?_empty (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .bushido n) :
    (KeywordAbility.expand k).triggeredAbilities.filterMap KeywordAbility.bushidoTriggerVal? = #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk => cases mk <;> rfl
    | playtest pk => cases pk <;> rfl
    | _ => rfl
  | playtest pk => cases pk <;> rfl
  | counted ck n =>
    cases ck with
    | bushido => exact absurd rfl (hnon n)
    | _ => rfl
  | mayhem cost =>
    dsimp only [KeywordAbility.expand]
    split <;> rfl
  | _ => rfl

/-- CR 702.45a–b: Across ANY keyword array `ks`, filtering `expandedKeywordTriggers ks` by
`bushidoTriggerVal?` recovers the exact `KeywordAbility.bushidoValues ks` array. -/
theorem expandedKeywordTriggers_filterMap_bushidoTriggerVal? (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filterMap KeywordAbility.bushidoTriggerVal? =
      KeywordAbility.bushidoValues ks :=
  expandedKeywordTriggers_filterMap_countedTriggerVal? .bushido KeywordAbility.bushidoTrigger
    KeywordAbility.bushidoTriggerVal? (fun _ => rfl) KeywordAbility.bushidoTriggerVal?_bushidoTrigger
    expand_nonBushido_bushidoTriggerVal?_empty ks

/-- CR 702.45a: If `KeywordAbility.counted .bushido n ∈ ks`, then
`bushidoTrigger n ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_bushido_of_mem {ks : Array KeywordAbility} {n : Nat}
    (hmem : KeywordAbility.counted .bushido n ∈ ks) :
    KeywordAbility.bushidoTrigger n ∈ expandedKeywordTriggers ks :=
  mem_expandedKeywordTriggers_counted_of_mem .bushido KeywordAbility.bushidoTrigger
    KeywordAbility.bushidoTriggerVal? (fun _ => rfl) KeywordAbility.bushidoTriggerVal?_bushidoTrigger
    KeywordAbility.bushidoTriggerVal?_eq_some_iff expand_nonBushido_bushidoTriggerVal?_empty hmem

/-- `resolveProtectionKeywords` preserves `KeywordAbility.bushidoValues` identically. -/
theorem resolveProtectionKeywords_bushidoValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.bushidoValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.bushidoValues ks :=
  resolveProtectionKeywords_countedValues .bushido src ks dropUnchosen cmdId?

/-- `resolveProtectionKeywords` preserves `KeywordAbility.bushidoCount`. -/
theorem resolveProtectionKeywords_bushidoCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.bushidoCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.bushidoCount ks :=
  resolveProtectionKeywords_countedCount .bushido src ks dropUnchosen cmdId?

/-- `resolveProtectionKeywords` preserves `KeywordAbility.hasBushido`. -/
theorem resolveProtectionKeywords_hasBushido (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasBushido (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasBushido ks :=
  resolveProtectionKeywords_hasCounted .bushido src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.45a–b: On an LKI snapshot, `baseKeywordsWithCounters` preserves the exact
`bushidoValues` of `o.printed.keywords`. -/
theorem baseKeywordsWithCounters_lki_bushidoValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.bushidoValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.bushidoValues o.printed.keywords :=
  baseKeywordsWithCounters_lki_countedValues .bushido g o hlki

/-- CR 708.2a / 122.1b / 702.45a: A face-down non-LKI object's `baseKeywordsWithCounters`
never has Bushido. -/
theorem baseKeywordsWithCounters_faceDown_bushidoValues_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.bushidoValues (g.baseKeywordsWithCounters o) = #[] :=
  baseKeywordsWithCounters_faceDown_countedValues_empty .bushido rfl g o hlki hfd

/-- CR 708.2a / 122.1b / 702.45a: A face-down non-LKI object's `baseKeywordsWithCounters` has
`hasBushido = false` and `bushidoCount = 0`. -/
theorem baseKeywordsWithCounters_faceDown_no_bushido (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasBushido (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.bushidoCount (g.baseKeywordsWithCounters o) = 0 :=
  baseKeywordsWithCounters_faceDown_no_counted .bushido rfl g o hlki hfd

/-- CR 613.1a,c / 122.1b / 702.45a–b: A face-up non-LKI object's `baseKeywordsWithCounters`
preserves the exact `bushidoValues` of its Layer-1 base card `(g.baseCard o).keywords`. -/
theorem baseKeywordsWithCounters_faceUp_bushidoValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.bushidoValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.bushidoValues (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedValues .bushido rfl g o hlki hfd

/-- CR 613.1a,c / 122.1b / 702.45b: A face-up non-LKI object's `baseKeywordsWithCounters`
preserves `bushidoCount` and `hasBushido` of `(g.baseCard o).keywords`. -/
theorem baseKeywordsWithCounters_faceUp_bushidoCount_and_has (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.bushidoCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.bushidoCount (g.baseCard o).keywords ∧
    KeywordAbility.hasBushido (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasBushido (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedCount_and_has .bushido rfl g o hlki hfd

/-- CR 113.7a / 702.45a–b: On an LKI snapshot, `Game.bushidoValues` evaluates directly to
`KeywordAbility.bushidoValues o.printed.keywords`. -/
theorem bushidoValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.bushidoValues o = KeywordAbility.bushidoValues o.printed.keywords :=
  countedValues_lkiSnapshot .bushido g o hlki

/-- CR 113.7a / 702.45a–b: On an LKI snapshot, `Game.hasBushido` and `Game.bushidoCount` evaluate
directly to `o.printed.keywords`. -/
theorem hasBushido_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasBushido o = KeywordAbility.hasBushido o.printed.keywords ∧
    g.bushidoCount o = KeywordAbility.bushidoCount o.printed.keywords :=
  hasCounted_and_count_lkiSnapshot .bushido g o hlki

/-- CR 113.7a / 702.45a–b: Converting an `EventObject` snapshot `eo` via
`lkiEventObjectAsGameObject` preserves `bushidoValues`. -/
theorem bushidoValues_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.bushidoValues (lkiEventObjectAsGameObject eo) =
      KeywordAbility.bushidoValues eo.keywords :=
  countedValues_lkiEventObjectAsGameObject .bushido rfl g eo

/-- CR 113.7a / 702.45a–b: Converting an `EventObject` snapshot `eo` via
`lkiEventObjectAsGameObject` preserves `hasBushido` and `bushidoCount`. -/
theorem hasBushido_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasBushido (lkiEventObjectAsGameObject eo) = KeywordAbility.hasBushido eo.keywords ∧
    g.bushidoCount (lkiEventObjectAsGameObject eo) = KeywordAbility.bushidoCount eo.keywords :=
  hasCounted_and_count_lkiEventObjectAsGameObject .bushido rfl g eo

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped, `mkLayer6InitState`
starts with no printed Bushido and `retainsBase = false`. -/
theorem mkLayer6InitState_masked_no_bushido (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.bushidoValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasBushido
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.bushidoCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false :=
  mkLayer6InitState_masked_no_counted .bushido mode trackKw o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 702.45a–b: For any unmasked, unstripped object, `mkLayer6InitState`
preserves the exact `bushidoValues`, `bushidoCount`, and `hasBushido` of `bc.keywords`. -/
theorem mkLayer6InitState_faceUp_bushido (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.bushidoValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.bushidoValues bc.keywords ∧
    KeywordAbility.bushidoCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.bushidoCount bc.keywords ∧
    KeywordAbility.hasBushido
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasBushido bc.keywords :=
  mkLayer6InitState_faceUp_counted .bushido mode trackKw hnotStat o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

/-- CR 613.1f / 702.45a: `"loses all abilities"` (`AbilityRemoval.all`) strips all Bushido
instances, all triggers, and `retainsBase`. -/
theorem applyLayer6Removal_all_no_bushido (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.bushidoValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasBushido (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.bushidoCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false :=
  applyLayer6Removal_all_no_counted .bushido trackKw isOnBf st

/-- CR 613.1f / 702.45a: `"loses indestructible"` leaves Bushido completely untouched. -/
theorem applyLayer6Removal_loseIndestructible_preserves_bushido (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.bushidoValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.bushidoValues st.kw :=
  applyLayer6Removal_loseIndestructible_preserves_counted .bushido trackKw isOnBf st

/-- CR 613.1f / 702.45a–b: `"loses [keywords]"` removes exactly those `Bushido n` instances
whose `.counted .bushido n` appears in `ks`. -/
theorem applyLayer6Removal_loseKeywords_bushidoValues (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.bushidoValues
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.bushidoValues st.kw).filter (fun n => !ks.contains (.counted .bushido n)) :=
  applyLayer6Removal_loseKeywords_countedValues .bushido isOnBf ks st

/-- CR 613.1f / 702.45a: `"loses [keywords]"` leaves Bushido completely untouched whenever `ks`
contains no Bushido keyword. -/
theorem applyLayer6Removal_loseKeywords_preserves_bushido (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasBushido ks = false) :
    KeywordAbility.bushidoValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.bushidoValues st.kw :=
  applyLayer6Removal_loseKeywords_preserves_counted .bushido trackKw isOnBf ks st hno

/-- CR 613.1f / 702.45b: Layer-6 ability removals never increase the count of Bushido instances. -/
theorem applyLayer6Removal_bushidoCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.bushidoCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.bushidoCount st.kw :=
  applyLayer6Removal_countedCount_le .bushido trackKw isOnBf rem st

/-- CR 613.1f / 702.45a: Any Layer-6 entry whose `addKw` contains Bushido grants Bushido. -/
theorem applyLayer6Entry_hasBushido_of_addBushido (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasBushido e.addKw = true) :
    KeywordAbility.hasBushido (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasCounted_of_addCounted .bushido rfl mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.45b: Applying a non-removing Layer-6 entry (`e.rem = .none`) appends
`e.addKw`'s `bushidoValues` cumulatively onto `cur.kw` and adds their `bushidoCount`s. -/
theorem applyLayer6Entry_bushido_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.bushidoValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.bushidoValues cur.kw ++ KeywordAbility.bushidoValues e.addKw ∧
    KeywordAbility.bushidoCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.bushidoCount cur.kw + KeywordAbility.bushidoCount e.addKw :=
  applyLayer6Entry_counted_of_no_removal .bushido rfl mode isOnBf tsOf cur e hrem

/-- CR 101.2 / 613.1f / 702.45b: `finalizeLayer6State` never increases the count of Bushido
instances. -/
theorem finalizeLayer6State_bushidoCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.bushidoCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.bushidoCount st.kw :=
  finalizeLayer6State_countedCount_le .bushido g mode trackKw o bc oTcs intrinsicLandMana
    peerStaticsOf? st

/-- CR 101.2 / 613.1f / 702.45a–b: In `.full` mode, `finalizeLayer6State` preserves every
unforbidden Bushido instance `n` in `st.kw` as a `bushidoTrigger n` in `fin.triggers`. -/
theorem finalizeLayer6State_full_bushido_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ n, KeywordAbility.counted .bushido n ∈ fin.kw →
      KeywordAbility.bushidoTrigger n ∈ fin.triggers :=
  finalizeLayer6State_full_counted_triggers .bushido KeywordAbility.bushidoTrigger
    KeywordAbility.bushidoTriggerVal? (fun _ => rfl) KeywordAbility.bushidoTriggerVal?_bushidoTrigger
    KeywordAbility.bushidoTriggerVal?_eq_some_iff expand_nonBushido_bushidoTriggerVal?_empty
    g o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 702.45a–b / 613.1f: In `.full` mode, the number of `bushidoTrigger` entries in the
finalized `triggers` array is always at least `KeywordAbility.bushidoCount fin.kw`. -/
theorem finalizeLayer6State_full_bushidoTriggerVals_ge (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.bushidoCount fin.kw ≤
      (fin.triggers.filterMap KeywordAbility.bushidoTriggerVal?).size :=
  finalizeLayer6State_full_countedTriggerVals_ge .bushido KeywordAbility.bushidoTrigger
    KeywordAbility.bushidoTriggerVal? (fun _ => rfl) KeywordAbility.bushidoTriggerVal?_bushidoTrigger
    expand_nonBushido_bushidoTriggerVal?_empty g o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.45a: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasBushido`. -/
theorem evalLayer6Fast_hasBushido_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasBushido (g.evalLayer6Fast o).kw =
      KeywordAbility.hasBushido (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasBushido (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.45a–b: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.bushidoValues`. -/
theorem evalLayer6Fast_bushidoValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.bushidoValues (g.evalLayer6Fast o).kw =
      KeywordAbility.bushidoValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.bushidoValues (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.45b: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.bushidoCount`. -/
theorem evalLayer6Fast_bushidoCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.bushidoCount (g.evalLayer6Fast o).kw =
      KeywordAbility.bushidoCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.bushidoCount (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.45a–b: `Game.triggeredAbilities g o` agrees with full Layer-6 evaluation
`(g.evalLayer6 o).triggers`. -/
theorem triggeredAbilities_eq_evalLayer6_bushido (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 613.1f / 702.45a: `Game.snapshot g o` records the exact Layer-6 Bushido presence. -/
theorem snapshot_hasBushido_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasBushido (g.snapshot o).keywords =
      KeywordAbility.hasBushido (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.45a: `Game.snapshot g o` agrees with `g.evalLayer6 o` on Bushido
presence. -/
theorem snapshot_hasBushido_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasBushido (g.snapshot o).keywords =
      KeywordAbility.hasBushido (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasBushido_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.45a–b: `Game.snapshot g o` records the exact Layer-6 Bushido values. -/
theorem snapshot_bushidoValues_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.bushidoValues (g.snapshot o).keywords =
      KeywordAbility.bushidoValues (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.45a–b: `Game.snapshot g o` agrees with `g.evalLayer6 o` on Bushido
values. -/
theorem snapshot_bushidoValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.bushidoValues (g.snapshot o).keywords =
      KeywordAbility.bushidoValues (g.evalLayer6 o).kw :=
  evalLayer6Fast_bushidoValues_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.45b: `Game.snapshot g o` records the exact Layer-6 Bushido
multiplicity. -/
theorem snapshot_bushidoCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.bushidoCount (g.snapshot o).keywords =
      KeywordAbility.bushidoCount (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.45b: `Game.snapshot g o` agrees with `g.evalLayer6 o` on Bushido
multiplicity. -/
theorem snapshot_bushidoCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.bushidoCount (g.snapshot o).keywords =
      KeywordAbility.bushidoCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_bushidoCount_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.45a–b: `Game.snapshot g o` records the exact Layer-6 triggered
abilities of `o` (agreeing with `g.evalLayer6 o`). -/
theorem snapshot_triggeredAbilities_eq_evalLayer6_bushido (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

end Game
end Mtg.Engine
