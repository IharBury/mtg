import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesCountedKeywordLayer6

/-!
# CR 702.123 Fabricate AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesFabricateLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.123 (Fabricate)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesCountedKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`). Generic cumulative `CountedKeyword` Layer-6 lemmas delegate to
`Mtg.Engine.Proofs.RulesCountedKeywordLayer6`:

- **CR 702.123a / CR 105.2c / CR 111.3 / CR 115.10a–b / CR 118.12 / CR 603.4 / CR 603.6a /
  CR 603.10 / CR 612.2 / CR 613.1c**
  (AST / `CountedKeyword.fabricate` & `ParamKeywordTag.counted .fabricate` metadata and parsing /
  `KeywordTag` matching / `KeywordAbility.expand` producing `fabricateTrigger n` with
  `usesLookBack = false`, `isAttackTrigger = false`, `interveningIf? = none`, non-targeting
  `effect.targets = .none`, CR 118.12 optional counter-placement cost `fabricateCounterCost n`,
  fallback token-creation instruction `fabricateCreateInstr n`, and exact
  `TokenSpec.fabricateServo` 1/1 colorless Servo artifact creature token /
  Layer-3 text-change invariance of `KeywordAbility.counted .fabricate n`)
- **CR 702.123b** (cumulative keyword multiplicity, `add`/`merge`/`mergeAll`/`expandAll`
  preservation, and `expandedKeywordTriggers` bijection with `fabricateValues`)
- **CR 122.1b** (absence of fabricate keyword counters)
- **CR 113.6 / CR 113.7a / CR 305.7 / CR 613.1f / CR 702.178b / CR 708.2a**
  (battlefield-only zone scope in `keywordFunctionsInZone`, `expandedKeywordTriggers`,
  `resolveProtectionKeywords`, `baseKeywordsWithCounters`, LKI snapshots, face-down masking,
  `mkLayer6InitState`, `applyLayer6Removal`, `applyLayer6Entry`, `finalizeLayer6State`,
  `evalLayer6Fast` vs. `evalLayer6` agreement, and `Game.snapshot` consistency).
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Fabricate n` keyword ability (CR 702.123a). -/
def fabricate (n : Nat) : KeywordAbility := .counted .fabricate n

end Keyword

namespace KeywordAbility

/-- The CR 702.123a / CR 118.12 optional resolution cost of `Fabricate n`:
putting `n` `+1/+1` counters on this permanent (`CostSpec.ofItem (.putCounters ...)`). -/
def fabricateCounterCost (n : Nat) : CostSpec :=
  CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) .plusOnePlusOne .self)

/-- The CR 702.123a fallback instruction of `Fabricate n`:
creating `n` `1/1` colorless Servo artifact creature tokens (`TokenSpec.fabricateServo`). -/
def fabricateCreateInstr (n : Nat) : Instruction :=
  .create (.tokens .you (.const (Int.ofNat n)) TokenSpec.fabricateServo {})

/-- The CR 702.123a triggered ability expanded from `Fabricate n`:
`"When this permanent enters, you may put N +1/+1 counters on it. If you don't, create N 1/1
colorless Servo artifact creature tokens."` -/
def fabricateTrigger (n : Nat) : TriggeredAbility :=
  { word := .when
    pattern := TriggerPattern.thisEnters
    effect := {
      body := .optional .you
        (some (fabricateCounterCost n))
        .noop
        (fabricateCreateInstr n) } }

/-- True when `ks` contains any `Fabricate N` keyword ability (CR 702.123a). -/
def hasFabricate (ks : Array KeywordAbility) : Bool :=
  KeywordAbility.hasCounted .fabricate ks

/-- Individual fabricate values `n` for each `.counted .fabricate n` instance in `ks`, preserving
order and multiplicity (CR 702.123a–b). -/
def fabricateValues (ks : Array KeywordAbility) : Array Nat :=
  KeywordAbility.countedValues .fabricate ks

/-- Total number of `Fabricate N` instances in `ks` (CR 702.123b: each triggers separately). -/
def fabricateCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countedCount .fabricate ks

/-- Structural matcher checking whether `spec` is literally `TokenSpec.fabricateServo`. -/
private def isFabricateServoSpec : TokenSpec → Bool
  | .custom s =>
    match s.name?, s.supertypes.toList, s.types.toList, s.subtypes.toList, s.colors,
        s.power?, s.toughness?, s.loyalty?, s.keywords.toList, s.abilities.toList with
    | none, [], [.artifact, .creature], [sub],
      { white := false, blue := false, black := false, red := false, green := false },
      some (.const 1), some (.const 1), none, [], [] =>
      decide (sub = .servo)
    | _, _, _, _, _, _, _, _, _, _ => false
  | _ => false

/-- Structural matcher checking whether `mods` is literally the default empty `EnterMods` (`{}`). -/
private def isEmptyEnterModsFab (mods : EnterMods) : Bool :=
  match mods.tapped, mods.attacking, mods.attackingPlayer?, mods.attackingPlayerOnly, mods.mustAttackPlayer?,
      mods.attacksThisCombatIfAble, mods.linkObjects?, mods.linkCreatedToSource, mods.goaded, mods.goadIndefinitely,
      mods.attachTo?, mods.attachToPlayer?, mods.counters.toList,
      mods.grantKeywordsUntilEot.toList, mods.grantKeywordsIndefinite.toList,
      mods.delayedAction?, mods.chooseOneCopySource, mods.isEmbalmed, mods.blocking?,
      mods.chooseName, mods.isInvestigate, mods.copyEachSource with
  | false, false, none, false, none, false, none, false, false, false, none, none, [], [], [],
    none, false, false, none, false, false, false => true
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false

/-- Extract `n` when `tr` is the exact CR 702.123a Fabricate trigger `fabricateTrigger n`. -/
def fabricateTriggerVal? (tr : TriggeredAbility) : Option Nat :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body, tr.isBackup with
  | .when,
    .zoneChange (.sameAs .this) (.notIn .battlefield) (.inZones tz) none none none,
    .perOccurrence, none, [.battlefield], .unlimited, [], [],
    .optional .you (some cost) .noop
      (.create (.tokens .you (.const (Int.ofNat m)) spec mods)) 1, false =>
    match tz.zones.toList, tz.owner, cost.items.toList, cost.bindVar? with
    | [.battlefield], .any, [.putCounters (.const (Int.ofNat n)) .plusOnePlusOne .self], none =>
      if n == m && isFabricateServoSpec spec && isEmptyEnterModsFab mods then some n else none
    | _, _, _, _ => none
  | _, _, _, _, _, _, _, _, _, _ => none

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Fabricate N` keyword ability in Layer 6 (CR 702.123a). -/
def hasFabricate (g : Game) (o : GameObject) : Bool :=
  g.hasCounted .fabricate o

/-- Individual fabricate values for each `.counted .fabricate n` instance currently on `o` in
Layer 6, preserving order and multiplicity (CR 702.123a–b). -/
def fabricateValues (g : Game) (o : GameObject) : Array Nat :=
  g.countedValues .fabricate o

/-- Number of `Fabricate N` instances currently on `o` in Layer 6 (CR 702.123b). -/
def fabricateCount (g : Game) (o : GameObject) : Nat :=
  g.countedCount .fabricate o

end Game

/-! ### 1. CR 702.123a — AST, Canonical Name, Parsing, Tag Matching, Expansion, Servo Token Spec & Layer-3 Invariance -/

namespace CountedKeyword

/-- CR 702.123a: Canonical Oracle text name of `CountedKeyword.fabricate`. -/
theorem fabricate_oracleName : CountedKeyword.fabricate.oracleName = "fabricate" := rfl

/-- CR 702.123a: `CountedKeyword.fabricate` belongs to `CountedKeyword.all`. -/
theorem fabricate_mem_all : CountedKeyword.fabricate ∈ CountedKeyword.all :=
  CountedKeyword.mem_all .fabricate

/-- CR 702.123a: `CountedKeyword.ofOracle?` parses `"fabricate"` to `some .fabricate`. -/
theorem fabricate_ofOracle? : CountedKeyword.ofOracle? "fabricate" = some .fabricate := rfl

/-- CR 702.123b: Multiple instances of fabricate are cumulative (`isCumulative = true`). -/
theorem fabricate_isCumulative : CountedKeyword.fabricate.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

/-- CR 702.123a: Canonical Oracle text name of `ParamKeywordTag.counted .fabricate`. -/
theorem counted_fabricate_oracleName :
    (ParamKeywordTag.counted .fabricate).oracleName = "fabricate" := rfl

/-- CR 702.123a: `ParamKeywordTag.ofOracle?` parses lowercase `"fabricate"`. -/
theorem counted_fabricate_ofOracle? :
    ParamKeywordTag.ofOracle? "fabricate" = some (.counted .fabricate) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "fabricate".trimAscii.copy = "fabricate" :=
    trimAscii_copy_eq_self_of_no_ws "fabricate" (by decide)
  have hlow : "fabricate".map Char.toLower = "fabricate" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.123a: `ParamKeywordTag.ofOracle?` parses title-case `"Fabricate"`. -/
theorem counted_fabricate_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Fabricate" = some (.counted .fabricate) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Fabricate".trimAscii.copy = "Fabricate" :=
    trimAscii_copy_eq_self_of_no_ws "Fabricate" (by decide)
  have hlow : "Fabricate".map Char.toLower = "fabricate" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.2 / CR 613.1c / CR 702.123a: `CountedKeyword.fabricate` is invariant under Layer-3
text-changing effects. -/
theorem applyTextChanges_countedKeyword_fabricate (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.fabricate = CountedKeyword.fabricate := rfl

/-- CR 612.2 / CR 613.1c / CR 702.123a: `KeywordAbility.counted .fabricate n` is invariant under
Layer-3 text-changing effects (including color-word and creature-type text changes). -/
theorem applyTextChanges_fabricate (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .fabricate n) =
      KeywordAbility.counted .fabricate n :=
  applyTextChanges_counted .fabricate tcs n

/-- Empty Layer-3 text changes leave `fabricateTrigger n` unchanged. -/
theorem applyTextChanges_empty_fabricateTrigger (n : Nat) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.fabricateTrigger n) =
      KeywordAbility.fabricateTrigger n := rfl

end HasTextChange

namespace TokenSpec

/-- CR 702.123a / CR 105.2c / CR 111.3: `TokenSpec.fabricateServo` defines the exact custom token
specification for a 1/1 colorless Servo artifact creature token (`name? := none` leaves the token
unnamed in the spec; `buildCustomTokenPrinted` currently realizes this as the subtype-only default
`"Servo"`, outside CR 111.4's `"Servo Token"` naming rule). -/
theorem fabricateServo_spec :
    TokenSpec.fabricateServo = .custom {
      name? := none
      supertypes := #[]
      types := #[.artifact, .creature]
      subtypes := #[.servo]
      colors := ColorSet.empty
      power? := some (.const 1)
      toughness? := some (.const 1)
      loyalty? := none
      keywords := #[]
      abilities := #[]
    } := rfl

/-- CR 105.2c / CR 702.123a: The Fabricate Servo token's color set is colorless (`ColorSet.empty`,
containing none of the five colors with `count = 0` and `isColorless = true`). -/
theorem fabricateServo_colors :
    ColorSet.empty.contains .white = false ∧
    ColorSet.empty.contains .blue = false ∧
    ColorSet.empty.contains .black = false ∧
    ColorSet.empty.contains .red = false ∧
    ColorSet.empty.contains .green = false ∧
    ColorSet.empty.count = 0 ∧
    ColorSet.empty.isColorless = true := by
  decide

end TokenSpec

namespace KeywordAbility

private theorem isFabricateServoSpec_eq_true_iff (spec : TokenSpec) :
    isFabricateServoSpec spec = true ↔ spec = TokenSpec.fabricateServo := by
  constructor
  · intro h
    cases spec with
    | custom s =>
      rcases s with ⟨nm, sups, tys, subs, cols, pw, tg, loy, kws, abs⟩
      unfold isFabricateServoSpec at h
      dsimp only at h
      split at h
      · rename_i hsups htys hsubs hkws habs
        have hsub := of_decide_eq_true h
        subst hsub
        have hsu : sups = #[] := Array.ext' hsups
        have hty : tys = #[.artifact, .creature] := Array.ext' htys
        have hsb : subs = #[.servo] := Array.ext' hsubs
        have hkw : kws = #[] := Array.ext' hkws
        have hab : abs = #[] := Array.ext' habs
        rw [hsu, hty, hsb, hkw, hab]
        rfl
      · exact Bool.noConfusion h
    | _ => exact Bool.noConfusion h
  · rintro rfl
    simp [isFabricateServoSpec, TokenSpec.fabricateServo, TokenSpec.creature, ColorSet.empty]

private theorem isEmptyEnterModsFab_eq_true_iff (mods : EnterMods) :
    isEmptyEnterModsFab mods = true ↔ mods = {} := by
  constructor
  · intro h
    rcases mods with ⟨tap, atk, atkP, atkPOnly, mustAtk, atkIf, lnk, lnkSrc, gd, gdInf, att, attP, cnts,
      gkEot, gkInf, del, chooseOne, emb, blk, chName, isInv, copyEach⟩
    unfold isEmptyEnterModsFab at h
    dsimp only at h
    split at h
    · rename_i hcnts hgkEot hgkInf
      have hc : cnts = #[] := Array.ext' hcnts
      have he : gkEot = #[] := Array.ext' hgkEot
      have hi : gkInf = #[] := Array.ext' hgkInf
      rw [hc, he, hi]
    · exact Bool.noConfusion h
  · rintro rfl
    rfl

/-- CR 702.123b: Multiple instances of fabricate are cumulative (`isCumulative = true`). -/
theorem isCumulative_fabricate (n : Nat) :
    (KeywordAbility.counted .fabricate n).isCumulative = true := rfl

/-- CR 702.123a: `Fabricate n` matches `.param (.counted .fabricate)`. -/
theorem matchesTag_fabricate_self (n : Nat) :
    (KeywordAbility.counted .fabricate n).matchesTag (.param (.counted .fabricate)) = true := rfl

/-- CR 702.123a: `Fabricate n` never matches any `SimpleKeyword` tag. -/
theorem matchesTag_fabricate_simple_false (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.counted .fabricate n).matchesTag (.simple sk) = false := rfl

/-- CR 702.123a: `Fabricate n` matches `.param pt` iff `pt = .counted .fabricate`. -/
theorem matchesTag_fabricate_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.counted .fabricate n).matchesTag (.param pt) = true ↔
      pt = .counted .fabricate :=
  matchesTag_counted_param_iff .fabricate n pt

/-- CR 702.123a: Any keyword `kw` matches `.param (.counted .fabricate)` iff
`∃ n, kw = .counted .fabricate n`. -/
theorem matchesTag_eq_param_fabricate_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .fabricate)) = true ↔ ∃ n, kw = .counted .fabricate n :=
  matchesTag_eq_param_counted_iff .fabricate rfl kw

/-- CR 702.123a: `KeywordAbility.hasTag ks (.param (.counted .fabricate))` equals
`hasFabricate ks`. -/
theorem hasTag_fabricate_eq_hasFabricate (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .fabricate)) = KeywordAbility.hasFabricate ks :=
  hasTag_counted_eq_hasCounted .fabricate rfl ks

/-- CR 702.123a / CR 118.12: `KeywordAbility.expand (.counted .fabricate n)` produces solely
`#[fabricateTrigger n]` with empty static, activated, special-action, cost, and spell fields. -/
theorem expand_fabricate_components (n : Nat) :
    (KeywordAbility.expand (.counted .fabricate n)).triggeredAbilities = #[fabricateTrigger n] ∧
    (KeywordAbility.expand (.counted .fabricate n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .fabricate n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .fabricate n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .fabricate n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .fabricate n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .fabricate n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.123a / CR 603.6a / CR 603.10: The expanded Fabricate ETB trigger does NOT use look-back
in time (`usesLookBack = false`) and is not an attack trigger (`isAttackTrigger = false`). -/
theorem expand_fabricate_trigger_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .fabricate n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, false)] := by
  rw [(expand_fabricate_components n).1]
  simp [fabricateTrigger, TriggerPattern.thisEnters, TriggerPattern.permanentEnters,
    TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger,
    ZoneEndpointSpec.battlefield, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isBattlefieldOnly]
  decide

/-- CR 702.123a / CR 113.6 / CR 115.10a–b / CR 118.12 / CR 603.4: Exact structural fields of
`fabricateTrigger n`. -/
theorem fabricateTrigger_fields (n : Nat) :
    (fabricateTrigger n).word = .when ∧
    (fabricateTrigger n).pattern = .zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield ∧
    (fabricateTrigger n).grouping = .perOccurrence ∧
    (fabricateTrigger n).pattern.usesLookBack = false ∧
    (fabricateTrigger n).pattern.isAttackTrigger = false ∧
    (fabricateTrigger n).interveningIf? = none ∧
    (fabricateTrigger n).activeZones = #[.battlefield] ∧
    (fabricateTrigger n).limit = .unlimited ∧
    (fabricateTrigger n).effect.targets = .none ∧
    (fabricateTrigger n).effect.body =
      .optional .you (some (fabricateCounterCost n)) .noop (fabricateCreateInstr n) ∧
    (fabricateTrigger n).onceEachTurn = false ∧
    (fabricateTrigger n).onceEver = false ∧
    (fabricateTrigger n).optionalOnceEachTurn = false ∧
    (fabricateTrigger n).isManaAbility = false ∧
    (fabricateTrigger n).isManaSpentCastScry = false := by
  have hlb : (fabricateTrigger n).pattern.usesLookBack = false := by
    simp [fabricateTrigger, TriggerPattern.thisEnters, TriggerPattern.permanentEnters,
      TriggerPattern.usesLookBack, ZoneEndpointSpec.isBattlefieldOnly]
    decide
  have hmana : (fabricateTrigger n).isManaAbility = false := by
    simp [fabricateTrigger, TriggeredAbility.isManaAbility, TriggerPattern.thisEnters,
      TriggerPattern.permanentEnters, TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, hlb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

/-- `fabricateTriggerVal?` recovers `some n` from `fabricateTrigger n`. -/
theorem fabricateTriggerVal?_fabricateTrigger (n : Nat) :
    fabricateTriggerVal? (fabricateTrigger n) = some n := by
  change (if (n == n && isFabricateServoSpec TokenSpec.fabricateServo &&
      isEmptyEnterModsFab {}) = true then some n else none) = some n
  rw [beq_self_eq_true, (isFabricateServoSpec_eq_true_iff _).mpr rfl,
    (isEmptyEnterModsFab_eq_true_iff _).mpr rfl]
  rfl

/-- `fabricateTriggerVal? tr = some n` iff `tr = fabricateTrigger n`. -/
theorem fabricateTriggerVal?_eq_some_iff (tr : TriggeredAbility) (n : Nat) :
    fabricateTriggerVal? tr = some n ↔ tr = fabricateTrigger n := by
  constructor
  · intro h
    rcases tr with ⟨word, pat, grp, intIf, zones, lim, ⟨⟨slots, cross⟩, body⟩, isBak⟩
    unfold fabricateTriggerVal? at h
    dsimp only at h
    split at h
    · rename_i tz cost m spec mods hzones hslots hcross
      rcases tz with ⟨tzs, town⟩
      rcases cost with ⟨citems, cbind⟩
      dsimp only at h
      split at h
      · rename_i k htzs hcitems
        split at h
        · rename_i hcond
          injection h with hkn
          subst hkn
          have hpair1 := Bool.and_eq_true_iff.mp hcond
          have hpair2 := Bool.and_eq_true_iff.mp hpair1.1
          have hkm : k = m := beq_iff_eq.mp hpair2.1
          subst hkm
          have hspec : spec = TokenSpec.fabricateServo :=
            (isFabricateServoSpec_eq_true_iff spec).mp hpair2.2
          have hmods : mods = {} :=
            (isEmptyEnterModsFab_eq_true_iff mods).mp hpair1.2
          have hz : zones = #[.battlefield] := Array.ext' hzones
          have hs : slots = #[] := Array.ext' hslots
          have hc : cross = #[] := Array.ext' hcross
          have ht : tzs = #[.battlefield] := Array.ext' htzs
          have hi : citems = #[.putCounters (.const (Int.ofNat k)) .plusOnePlusOne .self] :=
            Array.ext' hcitems
          rw [hspec, hmods, hz, hs, hc, ht, hi]
          rfl
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · rintro rfl
    exact fabricateTriggerVal?_fabricateTrigger n

/-- `fabricateTrigger` is injective in `n`. -/
theorem fabricateTrigger_injective {n m : Nat}
    (h : fabricateTrigger n = fabricateTrigger m) : n = m := by
  have h1 := congrArg fabricateTriggerVal? h
  simp [fabricateTriggerVal?_fabricateTrigger] at h1
  exact h1

/-- CR 612.2 / CR 613.1c / CR 702.123a: Layer-3 text changes preserve `fabricateValues`. -/
theorem fabricateValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.fabricateValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.fabricateValues ks :=
  countedValues_applyTextChanges .fabricate tcs ks

/-- CR 612.2 / CR 613.1c / CR 702.123a: Layer-3 text changes preserve `fabricateCount`. -/
theorem fabricateCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.fabricateCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.fabricateCount ks :=
  countedCount_applyTextChanges .fabricate tcs ks

/-- CR 612.2 / CR 613.1c / CR 702.123a: Layer-3 text changes preserve `hasFabricate`. -/
theorem hasFabricate_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasFabricate (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasFabricate ks :=
  hasCounted_applyTextChanges .fabricate tcs ks

/-! ### 2. CR 702.123b — Cumulativity & Multiplicity Preservation -/

theorem fabricateCount_eq_fabricateValues_size (ks : Array KeywordAbility) :
    KeywordAbility.fabricateCount ks = (KeywordAbility.fabricateValues ks).size :=
  countedCount_eq_countedValues_size .fabricate ks

theorem hasFabricate_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasFabricate ks = true ↔ ∃ n, KeywordAbility.counted .fabricate n ∈ ks :=
  hasCounted_iff_exists_mem .fabricate ks

theorem fabricateCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.fabricateCount ks ↔ KeywordAbility.hasFabricate ks = true :=
  countedCount_pos_iff .fabricate ks

theorem add_fabricate (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted .fabricate n) = ks.push (.counted .fabricate n) :=
  add_counted .fabricate rfl ks n

theorem fabricateValues_add_fabricate (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.fabricateValues (KeywordAbility.add ks (.counted .fabricate n)) =
      (KeywordAbility.fabricateValues ks).push n :=
  countedValues_add_counted .fabricate rfl ks n

theorem fabricateValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.fabricateValues (KeywordAbility.add ks k) =
      match k with
      | .counted .fabricate n => (KeywordAbility.fabricateValues ks).push n
      | _ => KeywordAbility.fabricateValues ks := by
  change KeywordAbility.countedValues .fabricate (KeywordAbility.add ks k) = _
  rw [countedValues_add .fabricate rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem fabricateCount_add_fabricate (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.fabricateCount (KeywordAbility.add ks (.counted .fabricate n)) =
      KeywordAbility.fabricateCount ks + 1 :=
  countedCount_add_counted .fabricate rfl ks n

theorem fabricateCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.fabricateCount (KeywordAbility.add ks k) =
      KeywordAbility.fabricateCount ks + match k with | .counted .fabricate _ => 1 | _ => 0 := by
  change KeywordAbility.countedCount .fabricate (KeywordAbility.add ks k) = _
  rw [countedCount_add .fabricate rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

/-- CR 702.123b: Merging two Fabricate instances retains both instances separately. -/
theorem merge_fabricate_pair (n m : Nat) :
    KeywordAbility.merge #[.counted .fabricate n] #[.counted .fabricate m] =
      #[.counted .fabricate n, .counted .fabricate m] :=
  merge_counted_preserves_multiplicity .fabricate rfl n m

theorem fabricateValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.fabricateValues (KeywordAbility.merge a b) =
      KeywordAbility.fabricateValues a ++ KeywordAbility.fabricateValues b :=
  countedValues_merge .fabricate rfl a b

theorem merge_hasFabricate_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasFabricate (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasFabricate a = true ∨ KeywordAbility.hasFabricate b = true :=
  merge_hasCounted_iff .fabricate rfl a b

theorem fabricateCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.fabricateCount (KeywordAbility.merge a b) =
      KeywordAbility.fabricateCount a + KeywordAbility.fabricateCount b :=
  countedCount_merge .fabricate rfl a b

theorem fabricateCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.fabricateCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.fabricateCount ks) 0 :=
  countedCount_mergeAll .fabricate rfl kss

theorem expandAll_append_triggeredAbilities_fab (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).triggeredAbilities =
      (KeywordAbility.expandAll a).triggeredAbilities ++
        (KeywordAbility.expandAll b).triggeredAbilities :=
  expandAll_append_triggeredAbilities a b

theorem expandAll_push_fabricate_triggeredAbilities (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted .fabricate n))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (fabricateTrigger n) :=
  expandAll_push_counted_triggeredAbilities .fabricate fabricateTrigger (fun _ => rfl) ks n

theorem expandAll_replicate_fabricate_triggeredAbilities (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted .fabricate n))).triggeredAbilities =
      Array.replicate k (fabricateTrigger n) :=
  expandAll_replicate_counted_triggeredAbilities .fabricate fabricateTrigger (fun _ => rfl) k n

theorem expandAll_map_fabricate_triggeredAbilities (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted .fabricate))).triggeredAbilities =
      ns.map fabricateTrigger :=
  expandAll_map_counted_triggeredAbilities .fabricate fabricateTrigger (fun _ => rfl) ns

end KeywordAbility

namespace EventObject

theorem hasFabricate_iff_mem (eo : EventObject) :
    KeywordAbility.hasFabricate eo.keywords = true ↔
      ∃ n, KeywordAbility.counted .fabricate n ∈ eo.keywords :=
  KeywordAbility.hasFabricate_iff_exists_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Fabricate Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants Fabricate. -/
theorem grantedKeyword?_ne_fabricate (ck : CounterKind) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted .fabricate n) :=
  CounterKind.grantedKeyword?_ne_counted ck .fabricate n

end CounterKind

namespace Game

theorem keywordCounterAbilities_fabricateValues_empty (o : GameObject) :
    KeywordAbility.fabricateValues (Game.keywordCounterAbilities o) = #[] :=
  keywordCounterAbilities_countedValues_empty .fabricate rfl o

theorem keywordCounterAbilities_hasFabricate_false (o : GameObject) :
    KeywordAbility.hasFabricate (Game.keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasCounted_false .fabricate rfl o

theorem keywordCounterAbilities_fabricateCount_zero (o : GameObject) :
    KeywordAbility.fabricateCount (Game.keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countedCount_zero .fabricate rfl o

/-! ### 4. CR 113.6 / CR 113.7a / CR 305.7 / CR 613.1f / CR 702.178b / CR 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot Consistency -/

/-- CR 113.6 / CR 702.123a / CR 702.178b: Fabricate functions only on the battlefield
(`zk == .battlefield`). -/
theorem keywordFunctionsInZone_fabricate_eq (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .fabricate n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 113.6 / CR 702.123a / CR 702.178b: `keywordFunctionsInZone zk (.counted .fabricate n) = true`
iff `zk = .battlefield`. -/
theorem keywordFunctionsInZone_fabricate_iff (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .fabricate n) = true ↔ zk = .battlefield := by
  rw [keywordFunctionsInZone_fabricate_eq]
  cases zk <;> decide

theorem expandedKeywordTriggers_fabricate_single (n : Nat) :
    expandedKeywordTriggers #[.counted .fabricate n] =
      (KeywordAbility.expand (.counted .fabricate n)).triggeredAbilities := rfl

theorem expandedKeywordTriggers_fabricate_two (n m : Nat) :
    expandedKeywordTriggers #[.counted .fabricate n, .counted .fabricate m] =
      (KeywordAbility.expand (.counted .fabricate n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .fabricate m)).triggeredAbilities := rfl

theorem expandedKeywordTriggers_append_fab (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b :=
  expandedKeywordTriggers_append_counted a b

theorem expandedKeywordTriggers_push_fabricate (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted .fabricate n)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.fabricateTrigger n) :=
  expandedKeywordTriggers_push_counted .fabricate KeywordAbility.fabricateTrigger
    (fun _ => rfl) ks n

theorem expandedKeywordTriggers_fabricate_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.counted .fabricate n)) =
      Array.replicate k (KeywordAbility.fabricateTrigger n) :=
  expandedKeywordTriggers_counted_replicate .fabricate KeywordAbility.fabricateTrigger
    (fun _ => rfl) k n

theorem expandedKeywordTriggers_fabricate_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted .fabricate)) =
      ns.map KeywordAbility.fabricateTrigger :=
  expandedKeywordTriggers_counted_map .fabricate KeywordAbility.fabricateTrigger (fun _ => rfl) ns

private theorem expand_nonFabricate_fabricateTriggerVal?_empty (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .fabricate n) :
    (KeywordAbility.expand k).triggeredAbilities.filterMap KeywordAbility.fabricateTriggerVal? =
      #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk => cases mk <;> rfl
    | playtest pk => cases pk <;> rfl
    | _ => rfl
  | playtest pk => cases pk <;> rfl
  | counted ck n =>
    cases ck with
    | fabricate => exact absurd rfl (hnon n)
    | _ => rfl
  | mayhem cost =>
    dsimp only [KeywordAbility.expand]
    split <;> rfl
  | _ => rfl

/-- CR 702.123a–b: `expandedKeywordTriggers ks` contains an exact order- and multiplicity-preserving
bijection between `fabricateTrigger n` entries and `KeywordAbility.fabricateValues ks`. -/
theorem expandedKeywordTriggers_filterMap_fabricateTriggerVal? (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filterMap KeywordAbility.fabricateTriggerVal? =
      KeywordAbility.fabricateValues ks :=
  expandedKeywordTriggers_filterMap_countedTriggerVal? .fabricate KeywordAbility.fabricateTrigger
    KeywordAbility.fabricateTriggerVal? (fun _ => rfl)
    KeywordAbility.fabricateTriggerVal?_fabricateTrigger
    expand_nonFabricate_fabricateTriggerVal?_empty ks

theorem mem_expandedKeywordTriggers_fabricate_of_mem {ks : Array KeywordAbility} {n : Nat}
    (hmem : KeywordAbility.counted .fabricate n ∈ ks) :
    KeywordAbility.fabricateTrigger n ∈ expandedKeywordTriggers ks :=
  mem_expandedKeywordTriggers_counted_of_mem .fabricate KeywordAbility.fabricateTrigger
    KeywordAbility.fabricateTriggerVal? (fun _ => rfl)
    KeywordAbility.fabricateTriggerVal?_fabricateTrigger
    KeywordAbility.fabricateTriggerVal?_eq_some_iff
    expand_nonFabricate_fabricateTriggerVal?_empty hmem

theorem resolveProtectionKeywords_fabricateValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.fabricateValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.fabricateValues ks :=
  resolveProtectionKeywords_countedValues .fabricate src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_fabricateCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.fabricateCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.fabricateCount ks :=
  resolveProtectionKeywords_countedCount .fabricate src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_hasFabricate (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasFabricate (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasFabricate ks :=
  resolveProtectionKeywords_hasCounted .fabricate src ks dropUnchosen cmdId?

theorem baseKeywordsWithCounters_lki_fabricateValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.fabricateValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.fabricateValues o.printed.keywords :=
  baseKeywordsWithCounters_lki_countedValues .fabricate g o hlki

/-- CR 708.2a: Face-down permanents have no printed Fabricate abilities. -/
theorem baseKeywordsWithCounters_faceDown_fabricateValues_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.fabricateValues (g.baseKeywordsWithCounters o) = #[] :=
  baseKeywordsWithCounters_faceDown_countedValues_empty .fabricate rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceDown_no_fabricate (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasFabricate (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.fabricateCount (g.baseKeywordsWithCounters o) = 0 :=
  baseKeywordsWithCounters_faceDown_no_counted .fabricate rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_fabricateValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.fabricateValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.fabricateValues (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedValues .fabricate rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_fabricateCount_and_has (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.fabricateCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.fabricateCount (g.baseCard o).keywords ∧
    KeywordAbility.hasFabricate (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasFabricate (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedCount_and_has .fabricate rfl g o hlki hfd

/-- CR 113.7a: Layer-6 `fabricateValues` on an LKI snapshot reflects its recorded
`printed.keywords` directly. -/
theorem fabricateValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.fabricateValues o = KeywordAbility.fabricateValues o.printed.keywords :=
  countedValues_lkiSnapshot .fabricate g o hlki

theorem hasFabricate_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasFabricate o = KeywordAbility.hasFabricate o.printed.keywords ∧
    g.fabricateCount o = KeywordAbility.fabricateCount o.printed.keywords :=
  hasCounted_and_count_lkiSnapshot .fabricate g o hlki

theorem fabricateValues_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.fabricateValues (lkiEventObjectAsGameObject eo) =
      KeywordAbility.fabricateValues eo.keywords :=
  countedValues_lkiEventObjectAsGameObject .fabricate rfl g eo

theorem hasFabricate_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasFabricate (lkiEventObjectAsGameObject eo) = KeywordAbility.hasFabricate eo.keywords ∧
    g.fabricateCount (lkiEventObjectAsGameObject eo) = KeywordAbility.fabricateCount eo.keywords :=
  hasCounted_and_count_lkiEventObjectAsGameObject .fabricate rfl g eo

/-- CR 708.2a / CR 305.7: Masked Layer-6 initialization clears Fabricate values, count, and
`retainsBase`. -/
theorem mkLayer6InitState_masked_no_fabricate (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.fabricateValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasFabricate
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.fabricateCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false :=
  mkLayer6InitState_masked_no_counted .fabricate mode trackKw o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

theorem mkLayer6InitState_faceUp_fabricate (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.fabricateValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.fabricateValues bc.keywords ∧
    KeywordAbility.fabricateCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.fabricateCount bc.keywords ∧
    KeywordAbility.hasFabricate
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasFabricate bc.keywords :=
  mkLayer6InitState_faceUp_counted .fabricate mode trackKw hnotStat o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

/-- CR 613.1f / CR 305.7: Full ability removal (`.all`) strips all Fabricate keywords and
triggers. -/
theorem applyLayer6Removal_all_no_fabricate (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.fabricateValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasFabricate (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.fabricateCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false :=
  applyLayer6Removal_all_no_counted .fabricate trackKw isOnBf st

theorem applyLayer6Removal_loseIndestructible_preserves_fabricate (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.fabricateValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.fabricateValues st.kw :=
  applyLayer6Removal_loseIndestructible_preserves_counted .fabricate trackKw isOnBf st

theorem applyLayer6Removal_loseKeywords_fabricateValues (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.fabricateValues
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.fabricateValues st.kw).filter
        (fun n => !ks.contains (.counted .fabricate n)) :=
  applyLayer6Removal_loseKeywords_countedValues .fabricate isOnBf ks st

theorem applyLayer6Removal_loseKeywords_preserves_fabricate (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasFabricate ks = false) :
    KeywordAbility.fabricateValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.fabricateValues st.kw :=
  applyLayer6Removal_loseKeywords_preserves_counted .fabricate trackKw isOnBf ks st hno

theorem applyLayer6Removal_fabricateCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.fabricateCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.fabricateCount st.kw :=
  applyLayer6Removal_countedCount_le .fabricate trackKw isOnBf rem st

theorem applyLayer6Entry_hasFabricate_of_addFabricate (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasFabricate e.addKw = true) :
    KeywordAbility.hasFabricate (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasCounted_of_addCounted .fabricate rfl mode isOnBf tsOf cur e hadd

/-- CR 613.1f / CR 702.123b: A Layer-6 entry with no ability removal appends its granted
Fabricate values and adds its Fabricate count cumulatively. -/
theorem applyLayer6Entry_fabricate_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.fabricateValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.fabricateValues cur.kw ++ KeywordAbility.fabricateValues e.addKw ∧
    KeywordAbility.fabricateCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.fabricateCount cur.kw + KeywordAbility.fabricateCount e.addKw :=
  applyLayer6Entry_counted_of_no_removal .fabricate rfl mode isOnBf tsOf cur e hrem

theorem finalizeLayer6State_fabricateCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.fabricateCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.fabricateCount st.kw :=
  finalizeLayer6State_countedCount_le .fabricate g mode trackKw o bc oTcs intrinsicLandMana
    peerStaticsOf? st

/-- CR 613.1f / CR 702.123a–b: Every finalized `Fabricate n` keyword in `fin.kw` yields its
corresponding `fabricateTrigger n` in `fin.triggers`. -/
theorem finalizeLayer6State_full_fabricate_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ n, KeywordAbility.counted .fabricate n ∈ fin.kw →
      KeywordAbility.fabricateTrigger n ∈ fin.triggers :=
  finalizeLayer6State_full_counted_triggers .fabricate KeywordAbility.fabricateTrigger
    KeywordAbility.fabricateTriggerVal? (fun _ => rfl)
    KeywordAbility.fabricateTriggerVal?_fabricateTrigger
    KeywordAbility.fabricateTriggerVal?_eq_some_iff
    expand_nonFabricate_fabricateTriggerVal?_empty
    g o bc oTcs intrinsicLandMana peerStaticsOf? st

theorem finalizeLayer6State_full_fabricateTriggerVals_ge (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.fabricateCount fin.kw ≤
      (fin.triggers.filterMap KeywordAbility.fabricateTriggerVal?).size :=
  finalizeLayer6State_full_countedTriggerVals_ge .fabricate KeywordAbility.fabricateTrigger
    KeywordAbility.fabricateTriggerVal? (fun _ => rfl)
    KeywordAbility.fabricateTriggerVal?_fabricateTrigger
    expand_nonFabricate_fabricateTriggerVal?_empty g o bc oTcs intrinsicLandMana peerStaticsOf? st

theorem evalLayer6Fast_hasFabricate_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasFabricate (g.evalLayer6Fast o).kw =
      KeywordAbility.hasFabricate (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasFabricate (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_fabricateValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.fabricateValues (g.evalLayer6Fast o).kw =
      KeywordAbility.fabricateValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.fabricateValues (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_fabricateCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.fabricateCount (g.evalLayer6Fast o).kw =
      KeywordAbility.fabricateCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.fabricateCount (g.evalLayer6Fast_kw o)

theorem triggeredAbilities_eq_evalLayer6_fabricate (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

theorem snapshot_hasFabricate_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasFabricate (g.snapshot o).keywords =
      KeywordAbility.hasFabricate (g.evalLayer6Fast o).kw := rfl

theorem snapshot_hasFabricate_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasFabricate (g.snapshot o).keywords =
      KeywordAbility.hasFabricate (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasFabricate_eq_evalLayer6 g o

theorem snapshot_fabricateValues_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.fabricateValues (g.snapshot o).keywords =
      KeywordAbility.fabricateValues (g.evalLayer6Fast o).kw := rfl

theorem snapshot_fabricateValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.fabricateValues (g.snapshot o).keywords =
      KeywordAbility.fabricateValues (g.evalLayer6 o).kw :=
  evalLayer6Fast_fabricateValues_eq_evalLayer6 g o

theorem snapshot_fabricateCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.fabricateCount (g.snapshot o).keywords =
      KeywordAbility.fabricateCount (g.evalLayer6Fast o).kw := rfl

theorem snapshot_fabricateCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.fabricateCount (g.snapshot o).keywords =
      KeywordAbility.fabricateCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_fabricateCount_eq_evalLayer6 g o

theorem snapshot_triggeredAbilities_eq_evalLayer6_fabricate (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

end Game
end Mtg.Engine
