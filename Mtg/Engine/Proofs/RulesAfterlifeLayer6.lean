import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesCountedKeywordLayer6

/-!
# CR 702.135 Afterlife AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesAfterlifeLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.135 (Afterlife)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesCountedKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`). Generic cumulative `CountedKeyword` Layer-6 lemmas delegate to
`Mtg.Engine.Proofs.RulesCountedKeywordLayer6`:

- **CR 702.135a / CR 105.2b / CR 111.3 / CR 115.10a–b / CR 603.6c / CR 603.10a / CR 612.2 / CR 613.1c / CR 702.9**
  (AST / `CountedKeyword.afterlife` & `ParamKeywordTag.counted .afterlife` metadata and parsing /
  `KeywordTag` matching / `KeywordAbility.expand` producing `afterlifeTrigger n` with
  `usesLookBack = true`, `isAttackTrigger = false`, non-targeting `effect.targets = .none`, and
  exact `TokenSpec.afterlifeSpirit` 1/1 white and black Spirit creature token with flying /
  Layer-3 text-change invariance of `KeywordAbility.counted .afterlife n`)
- **CR 702.135b** (cumulative keyword multiplicity, `add`/`merge`/`mergeAll`/`expandAll`
  preservation, and `expandedKeywordTriggers` bijection with `afterlifeValues`)
- **CR 122.1b** (absence of afterlife keyword counters)
- **CR 113.6 / CR 113.7a / CR 305.7 / CR 613.1f / CR 708.2a** (battlefield-only zone scope in
  `keywordFunctionsInZone`, `expandedKeywordTriggers`, `resolveProtectionKeywords`,
  `baseKeywordsWithCounters`, LKI snapshots, face-down masking, `mkLayer6InitState`,
  `applyLayer6Removal`, `applyLayer6Entry`, `finalizeLayer6State`, `evalLayer6Fast` vs.
  `evalLayer6` agreement, and `Game.snapshot` consistency).
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Afterlife n` keyword ability (CR 702.135a). -/
def afterlife (n : Nat) : KeywordAbility := .counted .afterlife n

end Keyword

namespace KeywordAbility

/-- The CR 702.135a triggered ability expanded from `Afterlife n`:
`"When this permanent is put into a graveyard from the battlefield, create N 1/1 white and black
Spirit creature tokens with flying."` -/
def afterlifeTrigger (n : Nat) : TriggeredAbility :=
  { word := .when
    pattern := .zoneChange (.sameAs .this) .battlefield .graveyard
    effect := {
      body := .create (.tokens .you (.const (Int.ofNat n)) TokenSpec.afterlifeSpirit) } }

/-- True when `ks` contains any `Afterlife N` keyword ability (CR 702.135a). -/
def hasAfterlife (ks : Array KeywordAbility) : Bool :=
  KeywordAbility.hasCounted .afterlife ks

/-- Individual afterlife values `n` for each `.counted .afterlife n` instance in `ks`, preserving
order and multiplicity (CR 702.135a–b). -/
def afterlifeValues (ks : Array KeywordAbility) : Array Nat :=
  KeywordAbility.countedValues .afterlife ks

/-- Total number of `Afterlife N` instances in `ks` (CR 702.135b: each triggers separately). -/
def afterlifeCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countedCount .afterlife ks

/-- Structural matcher checking whether `spec` is literally `TokenSpec.afterlifeSpirit`. -/
private def isAfterlifeSpiritSpec : TokenSpec → Bool
  | .custom s =>
    match s.name?, s.supertypes.toList, s.types.toList, s.subtypes.toList, s.colors,
        s.power?, s.toughness?, s.loyalty?, s.keywords.toList, s.abilities.toList with
    | none, [], [.creature], [sub],
      { white := true, blue := false, black := true, red := false, green := false },
      some (.const 1), some (.const 1), none, [.simple .flying], [] =>
      decide (sub = .spirit)
    | _, _, _, _, _, _, _, _, _, _ => false
  | _ => false

/-- Structural matcher checking whether `mods` is literally the default empty `EnterMods` (`{}`). -/
private def isEmptyEnterMods (mods : EnterMods) : Bool :=
  match mods.tapped, mods.attacking, mods.attackingPlayer?, mods.attackingPlayerOnly, mods.mustAttackPlayer?,
      mods.attacksThisCombatIfAble, mods.linkObjects?, mods.linkCreatedToSource, mods.goaded, mods.goadIndefinitely,
      mods.attachTo?, mods.attachToPlayer?, mods.counters.toList,
      mods.grantKeywordsUntilEot.toList, mods.grantKeywordsIndefinite.toList,
      mods.delayedAction?, mods.chooseOneCopySource, mods.isEmbalmed, mods.blocking?,
      mods.chooseName, mods.isInvestigate, mods.copyEachSource with
  | false, false, none, false, none, false, none, false, false, false, none, none, [], [], [],
    none, false, false, none, false, false, false => true
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false

/-- Extract `n` when `tr` is the exact CR 702.135a Afterlife trigger `afterlifeTrigger n`. -/
def afterlifeTriggerVal? (tr : TriggeredAbility) : Option Nat :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body, tr.isBackup with
  | .when,
    .zoneChange (.sameAs .this) (.inZones fz) (.inZones tz) none none none,
    .perOccurrence, none, [.battlefield], .unlimited, [], [],
    .create (.tokens .you (.const (Int.ofNat n)) spec mods), false =>
    match fz.zones.toList, fz.owner, tz.zones.toList, tz.owner with
    | [.battlefield], .any, [.graveyard], .any =>
      if isAfterlifeSpiritSpec spec && isEmptyEnterMods mods then some n else none
    | _, _, _, _ => none
  | _, _, _, _, _, _, _, _, _, _ => none

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Afterlife N` keyword ability in Layer 6 (CR 702.135a). -/
def hasAfterlife (g : Game) (o : GameObject) : Bool :=
  g.hasCounted .afterlife o

/-- Individual afterlife values for each `.counted .afterlife n` instance currently on `o` in
Layer 6, preserving order and multiplicity (CR 702.135a–b). -/
def afterlifeValues (g : Game) (o : GameObject) : Array Nat :=
  g.countedValues .afterlife o

/-- Number of `Afterlife N` instances currently on `o` in Layer 6 (CR 702.135b). -/
def afterlifeCount (g : Game) (o : GameObject) : Nat :=
  g.countedCount .afterlife o

end Game

/-! ### 1. CR 702.135a — AST, Canonical Name, Tag Matching, Expansion, Spirit Token Spec & Layer-3 Invariance -/

namespace CountedKeyword

/-- CR 702.135a: Canonical Oracle text name of `CountedKeyword.afterlife`. -/
theorem afterlife_oracleName : CountedKeyword.afterlife.oracleName = "afterlife" := rfl

/-- CR 702.135a: `CountedKeyword.afterlife` belongs to `CountedKeyword.all`. -/
theorem afterlife_mem_all : CountedKeyword.afterlife ∈ CountedKeyword.all :=
  CountedKeyword.mem_all .afterlife

/-- CR 702.135a: `CountedKeyword.ofOracle?` parses `"afterlife"` to `some .afterlife`. -/
theorem afterlife_ofOracle? : CountedKeyword.ofOracle? "afterlife" = some .afterlife := rfl

/-- CR 702.135b: Multiple instances of afterlife are cumulative (`isCumulative = true`). -/
theorem afterlife_isCumulative : CountedKeyword.afterlife.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

/-- CR 702.135a: Canonical Oracle text name of `ParamKeywordTag.counted .afterlife`. -/
theorem counted_afterlife_oracleName :
    (ParamKeywordTag.counted .afterlife).oracleName = "afterlife" := rfl

/-- CR 702.135a: `ParamKeywordTag.ofOracle?` parses lowercase `"afterlife"`. -/
theorem counted_afterlife_ofOracle? :
    ParamKeywordTag.ofOracle? "afterlife" = some (.counted .afterlife) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "afterlife".trimAscii.copy = "afterlife" :=
    trimAscii_copy_eq_self_of_no_ws "afterlife" (by decide)
  have hlow : "afterlife".map Char.toLower = "afterlife" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.135a: `ParamKeywordTag.ofOracle?` parses title-case `"Afterlife"`. -/
theorem counted_afterlife_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Afterlife" = some (.counted .afterlife) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Afterlife".trimAscii.copy = "Afterlife" :=
    trimAscii_copy_eq_self_of_no_ws "Afterlife" (by decide)
  have hlow : "Afterlife".map Char.toLower = "afterlife" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.2 / CR 613.1c / CR 702.135a: `CountedKeyword.afterlife` is invariant under Layer-3
text-changing effects. -/
theorem applyTextChanges_countedKeyword_afterlife (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.afterlife = CountedKeyword.afterlife := rfl

/-- CR 612.2 / CR 613.1c / CR 702.135a: `KeywordAbility.counted .afterlife n` is invariant under
Layer-3 text-changing effects (including color-word and creature-type text changes). -/
theorem applyTextChanges_afterlife (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .afterlife n) =
      KeywordAbility.counted .afterlife n :=
  applyTextChanges_counted .afterlife tcs n

/-- Empty Layer-3 text changes leave `afterlifeTrigger n` unchanged. -/
theorem applyTextChanges_empty_afterlifeTrigger (n : Nat) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.afterlifeTrigger n) =
      KeywordAbility.afterlifeTrigger n := rfl

end HasTextChange

namespace TokenSpec

/-- CR 702.135a / CR 105.2b / CR 111.3 / CR 702.9: `TokenSpec.afterlifeSpirit` defines
the exact custom token specification for a 1/1 white and black Spirit creature token with flying
(`name? := none` leaves the token unnamed in the spec; `buildCustomTokenPrinted` currently realizes
this as the subtype-only default `"Spirit"`, outside CR 111.4's `"Spirit Token"` naming rule). -/
theorem afterlifeSpirit_spec :
    TokenSpec.afterlifeSpirit = .custom {
      name? := none
      supertypes := #[]
      types := #[.creature]
      subtypes := #[.spirit]
      colors := { white := true, black := true }
      power? := some (.const 1)
      toughness? := some (.const 1)
      loyalty? := none
      keywords := #[Keyword.flying]
      abilities := #[]
    } := rfl

/-- CR 105.2b / CR 702.135a: The Afterlife Spirit token's color set is white and black
(multicolored with count 2, not colorless). -/
theorem afterlifeSpirit_colors :
    ({ white := true, black := true } : ColorSet).contains .white = true ∧
    ({ white := true, black := true } : ColorSet).contains .black = true ∧
    ({ white := true, black := true } : ColorSet).contains .blue = false ∧
    ({ white := true, black := true } : ColorSet).contains .red = false ∧
    ({ white := true, black := true } : ColorSet).contains .green = false ∧
    ({ white := true, black := true } : ColorSet).count = 2 ∧
    ({ white := true, black := true } : ColorSet).isColorless = false := by
  decide

end TokenSpec

namespace KeywordAbility

private theorem isAfterlifeSpiritSpec_eq_true_iff (spec : TokenSpec) :
    isAfterlifeSpiritSpec spec = true ↔ spec = TokenSpec.afterlifeSpirit := by
  constructor
  · intro h
    cases spec with
    | custom s =>
      rcases s with ⟨nm, sups, tys, subs, cols, pw, tg, loy, kws, abs⟩
      unfold isAfterlifeSpiritSpec at h
      dsimp only at h
      split at h
      · rename_i hsups htys hsubs hkws habs
        have hsub := of_decide_eq_true h
        subst hsub
        have hsu : sups = #[] := Array.ext' hsups
        have hty : tys = #[.creature] := Array.ext' htys
        have hsb : subs = #[.spirit] := Array.ext' hsubs
        have hkw : kws = #[.simple .flying] := Array.ext' hkws
        have hab : abs = #[] := Array.ext' habs
        rw [hsu, hty, hsb, hkw, hab]
        rfl
      · exact Bool.noConfusion h
    | _ => exact Bool.noConfusion h
  · rintro rfl
    simp [isAfterlifeSpiritSpec, TokenSpec.afterlifeSpirit, TokenSpec.creature, Keyword.flying]

private theorem isEmptyEnterMods_eq_true_iff (mods : EnterMods) :
    isEmptyEnterMods mods = true ↔ mods = {} := by
  constructor
  · intro h
    rcases mods with ⟨tap, atk, atkP, atkPOnly, mustAtk, atkIf, lnk, lnkSrc, gd, gdInf, att, attP, cnts,
      gkEot, gkInf, del, chooseOne, emb, blk, chName, isInv, copyEach⟩
    unfold isEmptyEnterMods at h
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

/-- CR 702.135b: Multiple instances of afterlife are cumulative (`isCumulative = true`). -/
theorem afterlife_isCumulative (n : Nat) :
    (KeywordAbility.counted .afterlife n).isCumulative = true := rfl

/-- CR 702.135a: `Afterlife n` matches `.param (.counted .afterlife)`. -/
theorem matchesTag_afterlife (n : Nat) :
    (KeywordAbility.counted .afterlife n).matchesTag (.param (.counted .afterlife)) = true := rfl

/-- CR 702.135a: `Afterlife n` never matches any `SimpleKeyword` tag. -/
theorem matchesTag_afterlife_simple_false (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.counted .afterlife n).matchesTag (.simple sk) = false := rfl

/-- CR 702.135a: `Afterlife n` matches `.param pt` iff `pt = .counted .afterlife`. -/
theorem matchesTag_afterlife_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.counted .afterlife n).matchesTag (.param pt) = true ↔
      pt = .counted .afterlife :=
  matchesTag_counted_param_iff .afterlife n pt

/-- CR 702.135a: Any keyword `kw` matches `.param (.counted .afterlife)` iff `∃ n, kw = .counted .afterlife n`. -/
theorem matchesTag_eq_param_afterlife_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .afterlife)) = true ↔ ∃ n, kw = .counted .afterlife n :=
  matchesTag_eq_param_counted_iff .afterlife rfl kw

/-- CR 702.135a: `KeywordAbility.hasTag ks (.param (.counted .afterlife))` equals `hasAfterlife ks`. -/
theorem hasTag_afterlife_eq_hasAfterlife (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .afterlife)) = KeywordAbility.hasAfterlife ks :=
  hasTag_counted_eq_hasCounted .afterlife rfl ks

/-- CR 702.135a: `KeywordAbility.expand (.counted .afterlife n)` produces solely
`#[afterlifeTrigger n]` with empty static, activated, special-action, cost, and spell fields. -/
theorem expand_afterlife_triggered (n : Nat) :
    (KeywordAbility.expand (.counted .afterlife n)).triggeredAbilities = #[afterlifeTrigger n] ∧
    (KeywordAbility.expand (.counted .afterlife n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .afterlife n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .afterlife n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .afterlife n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .afterlife n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .afterlife n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.135a / CR 603.6c / CR 603.10a: The expanded Afterlife trigger uses look-back in time
(`usesLookBack = true`) and is not an attack trigger (`isAttackTrigger = false`). -/
theorem expand_afterlife_pattern_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .afterlife n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(true, false)] := by
  rw [(expand_afterlife_triggered n).1]
  simp [afterlifeTrigger, TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger,
    ZoneEndpointSpec.battlefield, ZoneEndpointSpec.graveyard, ZoneEndpointSpec.ofZone,
    ZoneEndpointSpec.isBattlefieldOnly]
  decide

/-- CR 702.135a / CR 113.6 / CR 115.10a–b: Exact structural fields of `afterlifeTrigger n`. -/
theorem afterlifeTrigger_fields (n : Nat) :
    (afterlifeTrigger n).word = .when ∧
    (afterlifeTrigger n).pattern = .zoneChange (.sameAs .this) .battlefield .graveyard ∧
    (afterlifeTrigger n).grouping = .perOccurrence ∧
    (afterlifeTrigger n).interveningIf? = none ∧
    (afterlifeTrigger n).activeZones = #[.battlefield] ∧
    (afterlifeTrigger n).limit = .unlimited ∧
    (afterlifeTrigger n).effect.targets = .none ∧
    (afterlifeTrigger n).effect.body =
      .create (.tokens .you (.const (Int.ofNat n)) TokenSpec.afterlifeSpirit) ∧
    (afterlifeTrigger n).onceEachTurn = false ∧
    (afterlifeTrigger n).onceEver = false ∧
    (afterlifeTrigger n).optionalOnceEachTurn = false ∧
    (afterlifeTrigger n).isManaAbility = false ∧
    (afterlifeTrigger n).isManaSpentCastScry = false := by
  have hmana : (afterlifeTrigger n).isManaAbility = false := by
    simp [afterlifeTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

/-- `afterlifeTriggerVal?` recovers `some n` from `afterlifeTrigger n`. -/
theorem afterlifeTriggerVal?_afterlifeTrigger (n : Nat) :
    afterlifeTriggerVal? (afterlifeTrigger n) = some n := by
  unfold afterlifeTriggerVal? afterlifeTrigger
  dsimp only [ZoneEndpointSpec.battlefield, ZoneEndpointSpec.graveyard, ZoneEndpointSpec.ofZone,
    TargetSpec.none]
  rw [(isAfterlifeSpiritSpec_eq_true_iff _).mpr rfl,
    (isEmptyEnterMods_eq_true_iff _).mpr rfl]
  rfl

/-- `afterlifeTriggerVal? tr = some n` iff `tr = afterlifeTrigger n`. -/
theorem afterlifeTriggerVal?_eq_some_iff (tr : TriggeredAbility) (n : Nat) :
    afterlifeTriggerVal? tr = some n ↔ tr = afterlifeTrigger n := by
  constructor
  · intro h
    rcases tr with ⟨word, pat, grp, intIf, zones, lim, ⟨⟨slots, cross⟩, body⟩, isBak⟩
    unfold afterlifeTriggerVal? at h
    dsimp only at h
    split at h
    · rename_i fz tz m spec mods hzones hslots hcross
      rcases fz with ⟨fzs, fown⟩
      rcases tz with ⟨tzs, town⟩
      dsimp only at h
      split at h
      · rename_i hfzs htzs
        split at h
        · rename_i hcond
          injection h with hnm
          subst hnm
          have hpair := Bool.and_eq_true_iff.mp hcond
          have hspec : spec = TokenSpec.afterlifeSpirit :=
            (isAfterlifeSpiritSpec_eq_true_iff spec).mp hpair.1
          have hmods : mods = {} :=
            (isEmptyEnterMods_eq_true_iff mods).mp hpair.2
          have hz : zones = #[.battlefield] := Array.ext' hzones
          have hs : slots = #[] := Array.ext' hslots
          have hc : cross = #[] := Array.ext' hcross
          have hf : fzs = #[.battlefield] := Array.ext' hfzs
          have ht : tzs = #[.graveyard] := Array.ext' htzs
          rw [hspec, hmods, hz, hs, hc, hf, ht]
          rfl
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · rintro rfl
    exact afterlifeTriggerVal?_afterlifeTrigger n

/-- `afterlifeTrigger` is injective in `n`. -/
theorem afterlifeTrigger_injective {n m : Nat}
    (h : afterlifeTrigger n = afterlifeTrigger m) : n = m := by
  have h1 := congrArg afterlifeTriggerVal? h
  simp [afterlifeTriggerVal?_afterlifeTrigger] at h1
  exact h1

/-- CR 612.2 / CR 613.1c / CR 702.135a: Layer-3 text changes preserve `afterlifeValues`. -/
theorem afterlifeValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.afterlifeValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.afterlifeValues ks :=
  countedValues_applyTextChanges .afterlife tcs ks

/-- CR 612.2 / CR 613.1c / CR 702.135a: Layer-3 text changes preserve `afterlifeCount`. -/
theorem afterlifeCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.afterlifeCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.afterlifeCount ks :=
  countedCount_applyTextChanges .afterlife tcs ks

/-- CR 612.2 / CR 613.1c / CR 702.135a: Layer-3 text changes preserve `hasAfterlife`. -/
theorem hasAfterlife_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasAfterlife (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasAfterlife ks :=
  hasCounted_applyTextChanges .afterlife tcs ks

/-! ### 2. CR 702.135b — Cumulativity & Multiplicity Preservation -/

theorem afterlifeCount_eq_afterlifeValues_size (ks : Array KeywordAbility) :
    KeywordAbility.afterlifeCount ks = (KeywordAbility.afterlifeValues ks).size :=
  countedCount_eq_countedValues_size .afterlife ks

theorem hasAfterlife_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasAfterlife ks = true ↔ ∃ n, KeywordAbility.counted .afterlife n ∈ ks :=
  hasCounted_iff_exists_mem .afterlife ks

theorem afterlifeCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.afterlifeCount ks ↔ KeywordAbility.hasAfterlife ks = true :=
  countedCount_pos_iff .afterlife ks

theorem add_afterlife (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted .afterlife n) = ks.push (.counted .afterlife n) :=
  add_counted .afterlife rfl ks n

theorem afterlifeValues_add_afterlife (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.afterlifeValues (KeywordAbility.add ks (.counted .afterlife n)) =
      (KeywordAbility.afterlifeValues ks).push n :=
  countedValues_add_counted .afterlife rfl ks n

theorem afterlifeValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.afterlifeValues (KeywordAbility.add ks k) =
      match k with
      | .counted .afterlife n => (KeywordAbility.afterlifeValues ks).push n
      | _ => KeywordAbility.afterlifeValues ks := by
  change KeywordAbility.countedValues .afterlife (KeywordAbility.add ks k) = _
  rw [countedValues_add .afterlife rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem afterlifeCount_add_afterlife (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.afterlifeCount (KeywordAbility.add ks (.counted .afterlife n)) =
      KeywordAbility.afterlifeCount ks + 1 :=
  countedCount_add_counted .afterlife rfl ks n

theorem afterlifeCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.afterlifeCount (KeywordAbility.add ks k) =
      KeywordAbility.afterlifeCount ks + match k with | .counted .afterlife _ => 1 | _ => 0 := by
  change KeywordAbility.countedCount .afterlife (KeywordAbility.add ks k) = _
  rw [countedCount_add .afterlife rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

/-- CR 702.135b: Merging two Afterlife instances retains both instances separately. -/
theorem merge_afterlife_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .afterlife n] #[.counted .afterlife m] =
      #[.counted .afterlife n, .counted .afterlife m] :=
  merge_counted_preserves_multiplicity .afterlife rfl n m

theorem afterlifeValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.afterlifeValues (KeywordAbility.merge a b) =
      KeywordAbility.afterlifeValues a ++ KeywordAbility.afterlifeValues b :=
  countedValues_merge .afterlife rfl a b

theorem merge_hasAfterlife_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasAfterlife (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasAfterlife a = true ∨ KeywordAbility.hasAfterlife b = true :=
  merge_hasCounted_iff .afterlife rfl a b

theorem afterlifeCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.afterlifeCount (KeywordAbility.merge a b) =
      KeywordAbility.afterlifeCount a + KeywordAbility.afterlifeCount b :=
  countedCount_merge .afterlife rfl a b

theorem afterlifeCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.afterlifeCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.afterlifeCount ks) 0 :=
  countedCount_mergeAll .afterlife rfl kss

theorem expandAll_append_triggeredAbilities_af (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).triggeredAbilities =
      (KeywordAbility.expandAll a).triggeredAbilities ++
        (KeywordAbility.expandAll b).triggeredAbilities :=
  expandAll_append_triggeredAbilities a b

theorem expandAll_push_afterlife_triggeredAbilities (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted .afterlife n))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (afterlifeTrigger n) :=
  expandAll_push_counted_triggeredAbilities .afterlife afterlifeTrigger (fun _ => rfl) ks n

theorem expandAll_replicate_afterlife_triggeredAbilities (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted .afterlife n))).triggeredAbilities =
      Array.replicate k (afterlifeTrigger n) :=
  expandAll_replicate_counted_triggeredAbilities .afterlife afterlifeTrigger (fun _ => rfl) k n

theorem expandAll_map_afterlife_triggeredAbilities (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted .afterlife))).triggeredAbilities =
      ns.map afterlifeTrigger :=
  expandAll_map_counted_triggeredAbilities .afterlife afterlifeTrigger (fun _ => rfl) ns

end KeywordAbility

namespace EventObject

theorem hasAfterlife_iff_mem (eo : EventObject) :
    KeywordAbility.hasAfterlife eo.keywords = true ↔
      ∃ n, KeywordAbility.counted .afterlife n ∈ eo.keywords :=
  KeywordAbility.hasAfterlife_iff_exists_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Afterlife Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants Afterlife. -/
theorem grantedKeyword?_ne_afterlife (ck : CounterKind) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted .afterlife n) :=
  CounterKind.grantedKeyword?_ne_counted ck .afterlife n

end CounterKind

namespace Game

theorem keywordCounterAbilities_afterlifeValues_empty (o : GameObject) :
    KeywordAbility.afterlifeValues (Game.keywordCounterAbilities o) = #[] :=
  keywordCounterAbilities_countedValues_empty .afterlife rfl o

theorem keywordCounterAbilities_hasAfterlife_false (o : GameObject) :
    KeywordAbility.hasAfterlife (Game.keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasCounted_false .afterlife rfl o

theorem keywordCounterAbilities_afterlifeCount_zero (o : GameObject) :
    KeywordAbility.afterlifeCount (Game.keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countedCount_zero .afterlife rfl o

/-! ### 4. CR 113.6 / CR 113.7a / CR 305.7 / CR 613.1f / CR 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot Consistency -/

/-- CR 113.6 / CR 702.135a: Afterlife functions only on the battlefield (`zk == .battlefield`). -/
theorem keywordFunctionsInZone_afterlife (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .afterlife n) = (zk == .battlefield) := by
  cases zk <;> rfl

theorem expandedKeywordTriggers_afterlife_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .afterlife n] =
      (KeywordAbility.expand (.counted .afterlife n)).triggeredAbilities := rfl

theorem expandedKeywordTriggers_afterlife_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .afterlife n, .counted .afterlife m] =
      (KeywordAbility.expand (.counted .afterlife n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .afterlife m)).triggeredAbilities := rfl

theorem expandedKeywordTriggers_append_af (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b :=
  expandedKeywordTriggers_append_counted a b

theorem expandedKeywordTriggers_push_afterlife (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted .afterlife n)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.afterlifeTrigger n) :=
  expandedKeywordTriggers_push_counted .afterlife KeywordAbility.afterlifeTrigger (fun _ => rfl) ks n

theorem expandedKeywordTriggers_afterlife_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.counted .afterlife n)) =
      Array.replicate k (KeywordAbility.afterlifeTrigger n) :=
  expandedKeywordTriggers_counted_replicate .afterlife KeywordAbility.afterlifeTrigger
    (fun _ => rfl) k n

theorem expandedKeywordTriggers_afterlife_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted .afterlife)) =
      ns.map KeywordAbility.afterlifeTrigger :=
  expandedKeywordTriggers_counted_map .afterlife KeywordAbility.afterlifeTrigger (fun _ => rfl) ns

private theorem expand_nonAfterlife_afterlifeTriggerVal?_empty (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .afterlife n) :
    (KeywordAbility.expand k).triggeredAbilities.filterMap KeywordAbility.afterlifeTriggerVal? = #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk => cases mk <;> rfl
    | playtest pk => cases pk <;> rfl
    | _ => rfl
  | playtest pk => cases pk <;> rfl
  | counted ck n =>
    cases ck with
    | afterlife => exact absurd rfl (hnon n)
    | _ => rfl
  | mayhem cost =>
    dsimp only [KeywordAbility.expand]
    split <;> rfl
  | _ => rfl

/-- CR 702.135a–b: `expandedKeywordTriggers ks` contains an exact order- and multiplicity-preserving
bijection between `afterlifeTrigger n` entries and `KeywordAbility.afterlifeValues ks`. -/
theorem expandedKeywordTriggers_filterMap_afterlifeTriggerVal? (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filterMap KeywordAbility.afterlifeTriggerVal? =
      KeywordAbility.afterlifeValues ks :=
  expandedKeywordTriggers_filterMap_countedTriggerVal? .afterlife KeywordAbility.afterlifeTrigger
    KeywordAbility.afterlifeTriggerVal? (fun _ => rfl)
    KeywordAbility.afterlifeTriggerVal?_afterlifeTrigger
    expand_nonAfterlife_afterlifeTriggerVal?_empty ks

theorem mem_expandedKeywordTriggers_afterlife_of_mem {ks : Array KeywordAbility} {n : Nat}
    (hmem : KeywordAbility.counted .afterlife n ∈ ks) :
    KeywordAbility.afterlifeTrigger n ∈ expandedKeywordTriggers ks :=
  mem_expandedKeywordTriggers_counted_of_mem .afterlife KeywordAbility.afterlifeTrigger
    KeywordAbility.afterlifeTriggerVal? (fun _ => rfl)
    KeywordAbility.afterlifeTriggerVal?_afterlifeTrigger
    KeywordAbility.afterlifeTriggerVal?_eq_some_iff
    expand_nonAfterlife_afterlifeTriggerVal?_empty hmem

theorem resolveProtectionKeywords_afterlifeValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.afterlifeValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.afterlifeValues ks :=
  resolveProtectionKeywords_countedValues .afterlife src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_afterlifeCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.afterlifeCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.afterlifeCount ks :=
  resolveProtectionKeywords_countedCount .afterlife src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_hasAfterlife (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasAfterlife (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasAfterlife ks :=
  resolveProtectionKeywords_hasCounted .afterlife src ks dropUnchosen cmdId?

theorem baseKeywordsWithCounters_lki_afterlifeValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.afterlifeValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.afterlifeValues o.printed.keywords :=
  baseKeywordsWithCounters_lki_countedValues .afterlife g o hlki

/-- CR 708.2a: Face-down permanents have no printed Afterlife abilities. -/
theorem baseKeywordsWithCounters_faceDown_afterlifeValues_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.afterlifeValues (g.baseKeywordsWithCounters o) = #[] :=
  baseKeywordsWithCounters_faceDown_countedValues_empty .afterlife rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceDown_no_afterlife (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasAfterlife (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.afterlifeCount (g.baseKeywordsWithCounters o) = 0 :=
  baseKeywordsWithCounters_faceDown_no_counted .afterlife rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_afterlifeValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.afterlifeValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.afterlifeValues (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedValues .afterlife rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_afterlifeCount_and_has (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.afterlifeCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.afterlifeCount (g.baseCard o).keywords ∧
    KeywordAbility.hasAfterlife (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasAfterlife (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_countedCount_and_has .afterlife rfl g o hlki hfd

/-- CR 113.7a / CR 603.10a: Layer-6 `afterlifeValues` on an LKI snapshot reflects its recorded
`printed.keywords` directly. -/
theorem afterlifeValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.afterlifeValues o = KeywordAbility.afterlifeValues o.printed.keywords :=
  countedValues_lkiSnapshot .afterlife g o hlki

theorem hasAfterlife_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasAfterlife o = KeywordAbility.hasAfterlife o.printed.keywords ∧
    g.afterlifeCount o = KeywordAbility.afterlifeCount o.printed.keywords :=
  hasCounted_and_count_lkiSnapshot .afterlife g o hlki

theorem afterlifeValues_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.afterlifeValues (lkiEventObjectAsGameObject eo) =
      KeywordAbility.afterlifeValues eo.keywords :=
  countedValues_lkiEventObjectAsGameObject .afterlife rfl g eo

theorem hasAfterlife_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasAfterlife (lkiEventObjectAsGameObject eo) = KeywordAbility.hasAfterlife eo.keywords ∧
    g.afterlifeCount (lkiEventObjectAsGameObject eo) = KeywordAbility.afterlifeCount eo.keywords :=
  hasCounted_and_count_lkiEventObjectAsGameObject .afterlife rfl g eo

/-- CR 708.2a / CR 305.7: Masked Layer-6 initialization clears Afterlife values, count, and
`retainsBase`. -/
theorem mkLayer6InitState_masked_no_afterlife (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.afterlifeValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasAfterlife
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.afterlifeCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false :=
  mkLayer6InitState_masked_no_counted .afterlife mode trackKw o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

theorem mkLayer6InitState_faceUp_afterlife (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.afterlifeValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.afterlifeValues bc.keywords ∧
    KeywordAbility.afterlifeCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.afterlifeCount bc.keywords ∧
    KeywordAbility.hasAfterlife
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasAfterlife bc.keywords :=
  mkLayer6InitState_faceUp_counted .afterlife mode trackKw hnotStat o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

/-- CR 613.1f / CR 305.7: Full ability removal (`.all`) strips all Afterlife keywords and
triggers. -/
theorem applyLayer6Removal_all_no_afterlife (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.afterlifeValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasAfterlife (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.afterlifeCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false :=
  applyLayer6Removal_all_no_counted .afterlife trackKw isOnBf st

theorem applyLayer6Removal_loseIndestructible_preserves_afterlife (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.afterlifeValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.afterlifeValues st.kw :=
  applyLayer6Removal_loseIndestructible_preserves_counted .afterlife trackKw isOnBf st

theorem applyLayer6Removal_loseKeywords_afterlifeValues (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.afterlifeValues
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.afterlifeValues st.kw).filter
        (fun n => !ks.contains (.counted .afterlife n)) :=
  applyLayer6Removal_loseKeywords_countedValues .afterlife isOnBf ks st

theorem applyLayer6Removal_loseKeywords_preserves_afterlife (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasAfterlife ks = false) :
    KeywordAbility.afterlifeValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.afterlifeValues st.kw :=
  applyLayer6Removal_loseKeywords_preserves_counted .afterlife trackKw isOnBf ks st hno

theorem applyLayer6Removal_afterlifeCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.afterlifeCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.afterlifeCount st.kw :=
  applyLayer6Removal_countedCount_le .afterlife trackKw isOnBf rem st

theorem applyLayer6Entry_hasAfterlife_of_addAfterlife (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasAfterlife e.addKw = true) :
    KeywordAbility.hasAfterlife (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasCounted_of_addCounted .afterlife rfl mode isOnBf tsOf cur e hadd

/-- CR 613.1f / CR 702.135b: A Layer-6 entry with no ability removal appends its granted
Afterlife values and adds its Afterlife count cumulatively. -/
theorem applyLayer6Entry_afterlife_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.afterlifeValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.afterlifeValues cur.kw ++ KeywordAbility.afterlifeValues e.addKw ∧
    KeywordAbility.afterlifeCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.afterlifeCount cur.kw + KeywordAbility.afterlifeCount e.addKw :=
  applyLayer6Entry_counted_of_no_removal .afterlife rfl mode isOnBf tsOf cur e hrem

theorem finalizeLayer6State_afterlifeCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.afterlifeCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.afterlifeCount st.kw :=
  finalizeLayer6State_countedCount_le .afterlife g mode trackKw o bc oTcs intrinsicLandMana
    peerStaticsOf? st

/-- CR 613.1f / CR 702.135a–b: Every finalized `Afterlife n` keyword in `fin.kw` yields its
corresponding `afterlifeTrigger n` in `fin.triggers`. -/
theorem finalizeLayer6State_full_afterlife_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ n, KeywordAbility.counted .afterlife n ∈ fin.kw →
      KeywordAbility.afterlifeTrigger n ∈ fin.triggers :=
  finalizeLayer6State_full_counted_triggers .afterlife KeywordAbility.afterlifeTrigger
    KeywordAbility.afterlifeTriggerVal? (fun _ => rfl)
    KeywordAbility.afterlifeTriggerVal?_afterlifeTrigger
    KeywordAbility.afterlifeTriggerVal?_eq_some_iff
    expand_nonAfterlife_afterlifeTriggerVal?_empty
    g o bc oTcs intrinsicLandMana peerStaticsOf? st

theorem finalizeLayer6State_full_afterlifeTriggerVals_ge (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.afterlifeCount fin.kw ≤
      (fin.triggers.filterMap KeywordAbility.afterlifeTriggerVal?).size :=
  finalizeLayer6State_full_countedTriggerVals_ge .afterlife KeywordAbility.afterlifeTrigger
    KeywordAbility.afterlifeTriggerVal? (fun _ => rfl)
    KeywordAbility.afterlifeTriggerVal?_afterlifeTrigger
    expand_nonAfterlife_afterlifeTriggerVal?_empty g o bc oTcs intrinsicLandMana peerStaticsOf? st

theorem evalLayer6Fast_hasAfterlife_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasAfterlife (g.evalLayer6Fast o).kw =
      KeywordAbility.hasAfterlife (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasAfterlife (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_afterlifeValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.afterlifeValues (g.evalLayer6Fast o).kw =
      KeywordAbility.afterlifeValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.afterlifeValues (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_afterlifeCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.afterlifeCount (g.evalLayer6Fast o).kw =
      KeywordAbility.afterlifeCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.afterlifeCount (g.evalLayer6Fast_kw o)

theorem triggeredAbilities_eq_evalLayer6_afterlife (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

theorem snapshot_hasAfterlife_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasAfterlife (g.snapshot o).keywords =
      KeywordAbility.hasAfterlife (g.evalLayer6Fast o).kw := rfl

theorem snapshot_hasAfterlife_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasAfterlife (g.snapshot o).keywords =
      KeywordAbility.hasAfterlife (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasAfterlife_eq_evalLayer6 g o

theorem snapshot_afterlifeValues_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.afterlifeValues (g.snapshot o).keywords =
      KeywordAbility.afterlifeValues (g.evalLayer6Fast o).kw := rfl

theorem snapshot_afterlifeValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.afterlifeValues (g.snapshot o).keywords =
      KeywordAbility.afterlifeValues (g.evalLayer6 o).kw :=
  evalLayer6Fast_afterlifeValues_eq_evalLayer6 g o

theorem snapshot_afterlifeCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.afterlifeCount (g.snapshot o).keywords =
      KeywordAbility.afterlifeCount (g.evalLayer6Fast o).kw := rfl

theorem snapshot_afterlifeCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.afterlifeCount (g.snapshot o).keywords =
      KeywordAbility.afterlifeCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_afterlifeCount_eq_evalLayer6 g o

theorem snapshot_triggeredAbilities_eq_evalLayer6_afterlife (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

end Game
end Mtg.Engine
