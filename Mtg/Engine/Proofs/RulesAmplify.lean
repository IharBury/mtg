import Mtg.Engine.Game.Movement
import Mtg.Engine.Proofs.RulesCountedKeywordLayer6

/-!
# CR 702.38 Amplify Contracts (`Mtg.Engine.Proofs.RulesAmplify`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 702.38** (**CR 702.38a–b**),
**CR 113.2c** (cumulative multiplicity of multiple Amplify instances), **CR 113.6 / 113.6h /
614.12** (default battlefield zone scope for `keywordFunctionsInZone`, with entry-time
evaluation per CR 113.6h / CR 614.12), **CR 122.1b** (absence of amplify keyword counters),
**CR 205.3m / 613.1d / 702.73a** (Layer-4 creature-type sharing), **CR 400.7a–b**
(stack-to-battlefield ETB keyword and characteristic-effect transfer), **CR 612.2 / 613.1c**
(Layer-3 text-change invariance), **CR 613.1f / 708.2a** (Layer-6 grants, removals, face-down
masking, and `evalLayer6Fast`/`evalLayer6`/snapshot agreement), and **CR 616.1 / 701.20a**
(replacement tier ordering, commutation, stack characteristic lookahead, and reveal-batch helpers):

- **AST, Canonical Name, Tag Matching, Expansion, Stack Transfer, & Layer-3 Invariance**:
  - `CountedKeyword.amplify_oracleName`, `amplify_mem_all`, `amplify_ofOracle?`,
    `amplify_isCumulative`
  - `ParamKeywordTag.counted_amplify_oracleName`, `counted_amplify_ofOracle?`,
    `counted_amplify_ofOracle?_title`
  - `HasTextChange.applyTextChanges_countedKeyword_amplify`, `applyTextChanges_amplify`
  - `KeywordAbility.isAmplify_amplify`, `isAmplify_iff`, `hasAmplify_eq_hasCounted`,
    `amplifyValues_eq_countedValues`, `isStackTransferableEtbKeyword_amplify`, `expand_amplify`,
    `hasTag_amplify_eq_hasAmplify`, `merge_amplify_preserves_multiplicity`,
    `amplifyValues_merge_append`
- **CR 122.1b Non-Keyword-Counter Guard, Zone Scope, & Layer-6 Contracts**:
  - `CounterKind.grantedKeyword?_ne_amplify`
  - `Game.keywordFunctionsInZone_amplify_iff`, `expandedKeywordTriggers_amplify_empty`
  - `Game.mkLayer6InitState_masked_hasAmplify`, `applyLayer6Removal_all_hasAmplify`,
    `applyLayer6Removal_loseKeywords_amplify`, `applyLayer6Entry_hasAmplify_of_add`,
    `evalLayer6Fast_hasAmplify_eq_evalLayer6`, `evalLayer6Fast_amplifyValues_eq_evalLayer6`,
    `amplifyValues_lkiSnapshot`
- **CR 702.38a / 205.3m / 613.1d Creature-Type Sharing (`Game.sharesCreatureType`)**:
  - `Game.sharesCreatureType_iff`, `sharesCreatureType_symm`,
    `sharesCreatureType_false_of_empty_left`, `sharesCreatureType_false_of_empty_right`,
    `sharesCreatureType_true_of_common_subtype`
- **CR 616.1 / 400.7a / 701.20a Replacement Tier, Commutation, Stack Lookahead, & Reveal Batch**:
  - `Game.replacementKind_tier_amplifyReveal`, `replacementKind_tier_amplifyDone`
  - `Game.replacementPairCommutes_amplify_noncommuting`,
    `replacementPairCommutes_amplify_entersTappedSelf`,
    `replacementPairCommutes_amplify_entersWithCountersSelf`,
    `replacementPairCommutes_amplify_entersWithExtraCounters`,
    `replacementPairCommutes_amplify_unleash`
  - `Game.isStackTransferableCharEffect_text`, `isStackTransferableCharEffect_types`,
    `mkEtbStackCharBoard_none`, `applyEngineChange_retargetEffect_preserves_events`,
    `applyEngineChange_retargetEffect_preserves_effectTimestamp`
  - `Game.recordAmplifyRevealBatch_empty`, `amplifyPickedInOrder_of_empty_order`
-/

namespace Mtg.Engine

/-! ### 1. CR 702.38a–b — AST, Canonical Name, Tag Matching, Expansion & Layer-3 Invariance -/

namespace CountedKeyword

theorem amplify_oracleName : CountedKeyword.amplify.oracleName = "amplify" := rfl

theorem amplify_mem_all : CountedKeyword.amplify ∈ CountedKeyword.all :=
  CountedKeyword.mem_all .amplify

theorem amplify_ofOracle? : CountedKeyword.ofOracle? "amplify" = some .amplify := rfl

theorem amplify_isCumulative : CountedKeyword.amplify.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

theorem counted_amplify_oracleName :
    (ParamKeywordTag.counted .amplify).oracleName = "amplify" := rfl

theorem counted_amplify_ofOracle? :
    ParamKeywordTag.ofOracle? "amplify" = some (.counted .amplify) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "amplify".trimAscii.copy = "amplify" :=
    trimAscii_copy_eq_self_of_no_ws "amplify" (by decide)
  have hlow : "amplify".map Char.toLower = "amplify" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

theorem counted_amplify_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Amplify" = some (.counted .amplify) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Amplify".trimAscii.copy = "Amplify" :=
    trimAscii_copy_eq_self_of_no_ws "Amplify" (by decide)
  have hlow : "Amplify".map Char.toLower = "amplify" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

theorem applyTextChanges_countedKeyword_amplify (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.amplify = CountedKeyword.amplify := rfl

theorem applyTextChanges_amplify (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (Keyword.amplify n) = Keyword.amplify n :=
  HasTextChange.applyTextChanges_counted .amplify tcs n

end HasTextChange

namespace KeywordAbility

theorem isAmplify_amplify (n : Nat) :
    KeywordAbility.isAmplify (Keyword.amplify n) = true := rfl

theorem isAmplify_iff (k : KeywordAbility) :
    KeywordAbility.isAmplify k = true ↔ ∃ n, k = .counted .amplify n := by
  cases k with
  | counted ck n =>
    cases ck <;> simp [KeywordAbility.isAmplify]
  | _ =>
    simp [KeywordAbility.isAmplify]

theorem hasAmplify_eq_hasCounted (ks : Array KeywordAbility) :
    KeywordAbility.hasAmplify ks = KeywordAbility.hasCounted .amplify ks := by
  unfold KeywordAbility.hasAmplify KeywordAbility.hasCounted
  congr 1
  funext k
  cases k with
  | counted ck _ => cases ck <;> rfl
  | _ => rfl

theorem amplifyValues_eq_countedValues (ks : Array KeywordAbility) :
    KeywordAbility.amplifyValues ks = KeywordAbility.countedValues .amplify ks := by
  unfold KeywordAbility.amplifyValues KeywordAbility.countedValues
  congr 1
  funext k
  cases k with
  | counted ck n => cases ck <;> rfl
  | _ => rfl

/-- CR 400.7a–b / 702.38a: Stack-spell grants of `Amplify N` transfer to the entering
permanent across the stack-to-battlefield boundary. -/
theorem isStackTransferableEtbKeyword_amplify (n : Nat) :
    KeywordAbility.isStackTransferableEtbKeyword (Keyword.amplify n) = true := rfl

/-- CR 702.38a: Amplify is a static ETB replacement ability evaluated directly in
`EtbReplacements.lean`, so `KeywordAbility.expand` lowers it to `ExpandedKeyword.empty`. -/
theorem expand_amplify (n : Nat) :
    KeywordAbility.expand (Keyword.amplify n) = ExpandedKeyword.empty := rfl

theorem hasTag_amplify_eq_hasAmplify (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .amplify)) = KeywordAbility.hasAmplify ks := by
  rw [hasAmplify_eq_hasCounted]
  exact KeywordAbility.hasTag_counted_eq_hasCounted .amplify rfl ks

/-- CR 702.38b / 113.2c: Multiple instances of Amplify (both identical and distinct) are
cumulative and preserve order and multiplicity under `KeywordAbility.merge`. -/
theorem merge_amplify_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[Keyword.amplify n] #[Keyword.amplify m] =
      #[Keyword.amplify n, Keyword.amplify m] := rfl

theorem amplifyValues_merge_append (a b : Array KeywordAbility) :
    KeywordAbility.amplifyValues (KeywordAbility.merge a b) =
      KeywordAbility.amplifyValues a ++ KeywordAbility.amplifyValues b := by
  rw [amplifyValues_eq_countedValues, amplifyValues_eq_countedValues,
    amplifyValues_eq_countedValues]
  exact KeywordAbility.countedValues_merge .amplify rfl a b

end KeywordAbility

namespace CounterKind

/-- CR 122.1b: No keyword counter grants `Amplify N`. -/
theorem grantedKeyword?_ne_amplify (k : CounterKind) (n : Nat) :
    k.grantedKeyword? ≠ some (Keyword.amplify n) :=
  CounterKind.grantedKeyword?_ne_counted k .amplify n

end CounterKind

/-! ### 2. CR 113.6 / 613.1f / 708.2a — Zone Scope & Layer-6 Contracts -/

namespace Game

/-- CR 113.6 / 113.6h / 702.38a: `keywordFunctionsInZone` treats `Amplify N` under the shared
battlefield-only default (CR 113.6); as an enters-the-battlefield replacement ability it
functions as the object is entering the battlefield (CR 113.6h / 614.12), including via
CR 400.7a–b stack-to-battlefield transfer. -/
theorem keywordFunctionsInZone_amplify_iff (zk : ZoneKind) (n : Nat) :
    Game.keywordFunctionsInZone zk (Keyword.amplify n) = (zk == .battlefield) := by
  cases zk <;> rfl

theorem expandedKeywordTriggers_amplify_empty (n : Nat) :
    Game.expandedKeywordTriggers #[Keyword.amplify n] = #[] := rfl

theorem hasAmplify_eq_hasCounted (g : Game) (o : GameObject) :
    g.hasAmplify o = g.hasCounted .amplify o :=
  KeywordAbility.hasAmplify_eq_hasCounted (g.currentKeywords o)

theorem amplifyValues_eq_countedValues (g : Game) (o : GameObject) :
    g.amplifyValues o = g.countedValues .amplify o :=
  KeywordAbility.amplifyValues_eq_countedValues (g.currentKeywords o)

/-- CR 708.2a: Face-down permanents mask printed `Amplify N` keywords in `mkLayer6InitState`. -/
theorem mkLayer6InitState_masked_hasAmplify (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasAmplify
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  rw [KeywordAbility.hasAmplify_eq_hasCounted]
  exact (mkLayer6InitState_masked_no_counted .amplify mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs).2.1

/-- CR 613.1f / 614.12: `AbilityRemoval.all` (e.g. *Humility* / *Dress Down*) removes all
`Amplify N` instances in Layer 6. -/
theorem applyLayer6Removal_all_hasAmplify (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasAmplify (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  rw [KeywordAbility.hasAmplify_eq_hasCounted]
  exact (applyLayer6Removal_all_no_counted .amplify trackKw isOnBf st).2.1

/-- CR 613.1f: `AbilityRemoval.loseKeywords` targeting `Keyword.amplify n` strips matching
Amplify instances in Layer 6. -/
theorem applyLayer6Removal_loseKeywords_amplify (isOnBf : Bool) (n : Nat) (st : Layer6State) :
    (applyLayer6Removal true isOnBf (.loseKeywords #[Keyword.amplify n])
      { st with kw := #[Keyword.amplify n] }).kw = #[] := by
  have hself : (KeywordAbility.counted CountedKeyword.amplify n ==
      KeywordAbility.counted CountedKeyword.amplify n) = true := by
    change ((CountedKeyword.amplify == CountedKeyword.amplify) && (n == n)) = true
    simp [countedKeyword_beq_iff]
  unfold Keyword.amplify
  simp [applyLayer6Removal, hself]

/-- CR 613.1f: Adding an `Amplify N` keyword in a Layer-6 entry causes
`hasAmplify` to hold on the resulting keyword array. -/
theorem applyLayer6Entry_hasAmplify_of_add (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasAmplify e.addKw = true) :
    KeywordAbility.hasAmplify (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  rw [KeywordAbility.hasAmplify_eq_hasCounted] at hadd ⊢
  exact applyLayer6Entry_hasCounted_of_addCounted .amplify rfl mode isOnBf tsOf cur e hadd

/-- CR 613.1f: `evalLayer6Fast` and `evalLayer6` agree on `hasAmplify` and `amplifyValues`. -/
theorem evalLayer6Fast_hasAmplify_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasAmplify (g.evalLayer6Fast o).kw =
      KeywordAbility.hasAmplify (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasAmplify (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_amplifyValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.amplifyValues (g.evalLayer6Fast o).kw =
      KeywordAbility.amplifyValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.amplifyValues (g.evalLayer6Fast_kw o)

/-- CR 113.7a / 613.1f: LKI snapshots preserve `hasAmplify` and `amplifyValues`. -/
theorem amplifyValues_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.amplifyValues o = KeywordAbility.amplifyValues o.printed.keywords := by
  rw [amplifyValues_eq_countedValues, KeywordAbility.amplifyValues_eq_countedValues]
  exact countedValues_lkiSnapshot .amplify g o hlki

/-! ### 3. CR 702.38a / 205.3m / 613.1d — Creature-Type Sharing (`Game.sharesCreatureType`) -/

private theorem cardSubtype_beq_iff (a b : CardSubtype) : (a == b) = true ↔ a = b := by
  cases a; cases b
  change (UInt16.decEq _ _).decide = true ↔ _
  simp

private theorem array_contains_cardSubtype_iff (xs : Array CardSubtype) (s : CardSubtype) :
    xs.contains s = true ↔ s ∈ xs := by
  rw [Array.contains_iff_exists_mem_beq]
  constructor
  · rintro ⟨x, hx, hbeq⟩
    have hEq : s = x := (cardSubtype_beq_iff s x).mp hbeq
    exact hEq ▸ hx
  · intro hs
    exact ⟨s, hs, (cardSubtype_beq_iff s s).mpr rfl⟩

/-- CR 205.3m / 613.1d / 702.38a: `Game.sharesCreatureType g a b` holds if and only if
there is a creature subtype present in both `(g.evalLayer4Full a).subtypes` and
`(g.evalLayer4Full b).subtypes`. -/
theorem sharesCreatureType_iff (g : Game) (a b : GameObject) :
    g.sharesCreatureType a b = true ↔
      ∃ s : CardSubtype, s.isCreatureType = true ∧
        s ∈ (g.evalLayer4Full a).subtypes ∧ s ∈ (g.evalLayer4Full b).subtypes := by
  unfold Game.sharesCreatureType
  dsimp only
  let aSubs := (g.evalLayer4Full a).subtypes.filter CardSubtype.isCreatureType
  let bSubs := (g.evalLayer4Full b).subtypes.filter CardSubtype.isCreatureType
  change (if aSubs.isEmpty then false else aSubs.any (fun s => bSubs.contains s)) = true ↔ _
  by_cases hemp : aSubs.isEmpty = true
  · simp only [hemp, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨s, hcr, ha, _⟩
    have hmem : s ∈ aSubs := Array.mem_filter.mpr ⟨ha, hcr⟩
    have hsz : aSubs.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hemp
    have hnil : aSubs = #[] := Array.eq_empty_of_size_eq_zero hsz
    rw [hnil] at hmem
    simp at hmem
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, Array.any_eq_true]
    constructor
    · rintro ⟨i, hi, hcontains⟩
      let s := aSubs[i]'hi
      have hmemA : s ∈ aSubs := Array.getElem_mem hi
      have ⟨ha, hcr⟩ := Array.mem_filter.mp hmemA
      have hmemB : s ∈ bSubs := (array_contains_cardSubtype_iff bSubs s).mp hcontains
      have ⟨hb, _⟩ := Array.mem_filter.mp hmemB
      exact ⟨s, hcr, ha, hb⟩
    · rintro ⟨s, hcr, ha, hb⟩
      have hmemA : s ∈ aSubs := Array.mem_filter.mpr ⟨ha, hcr⟩
      have hmemB : s ∈ bSubs := Array.mem_filter.mpr ⟨hb, hcr⟩
      obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp hmemA
      refine ⟨i, hi, ?_⟩
      rw [hget]
      exact (array_contains_cardSubtype_iff bSubs s).mpr hmemB

/-- CR 702.38a: Sharing a creature type is symmetric. -/
theorem sharesCreatureType_symm (g : Game) (a b : GameObject) :
    g.sharesCreatureType a b = g.sharesCreatureType b a := by
  apply Bool.eq_iff_iff.mpr
  rw [sharesCreatureType_iff, sharesCreatureType_iff]
  exact ⟨fun ⟨s, hcr, ha, hb⟩ => ⟨s, hcr, hb, ha⟩, fun ⟨s, hcr, hb, ha⟩ => ⟨s, hcr, ha, hb⟩⟩

/-- CR 702.38a / 205.3d: An object with zero creature types shares a creature type with
nothing (not even a card with changeling). -/
theorem sharesCreatureType_false_of_empty_left (g : Game) (a b : GameObject)
    (h : ((g.evalLayer4Full a).subtypes.filter CardSubtype.isCreatureType).isEmpty = true) :
    g.sharesCreatureType a b = false := by
  unfold Game.sharesCreatureType
  simp [h]

theorem sharesCreatureType_false_of_empty_right (g : Game) (a b : GameObject)
    (h : ((g.evalLayer4Full b).subtypes.filter CardSubtype.isCreatureType).isEmpty = true) :
    g.sharesCreatureType a b = false := by
  rw [sharesCreatureType_symm]
  exact sharesCreatureType_false_of_empty_left g b a h

theorem sharesCreatureType_true_of_common_subtype (g : Game) (a b : GameObject)
    (s : CardSubtype) (hcr : s.isCreatureType = true)
    (ha : s ∈ (g.evalLayer4Full a).subtypes) (hb : s ∈ (g.evalLayer4Full b).subtypes) :
    g.sharesCreatureType a b = true :=
  (sharesCreatureType_iff g a b).mpr ⟨s, hcr, ha, hb⟩

/-! ### 4. CR 616.1 — Replacement Tier, Commutation, & Empty Reveal Commit -/

theorem replacementKind_tier_amplifyReveal (oid : ObjectId) (instIdx : Nat) (cid : ObjectId) :
    (ReplacementKind.amplifyReveal oid instIdx cid).tier = .other := rfl

theorem replacementKind_tier_amplifyDone (oid : ObjectId) (instIdx amplifyN : Nat) :
    (ReplacementKind.amplifyDone oid instIdx amplifyN).tier = .other := rfl

/-- CR 702.38a–b / 616.1: Two Amplify replacement candidates do not commute, so the engine
always pauses for `Pending.chooseReplacement` whenever a matching hand card can be revealed. -/
theorem replacementPairCommutes_amplify_noncommuting
    (sa sb : ReplacementSpec) (oid : ObjectId) (instIdx amplifyN : Nat) (cid : ObjectId)
    (ha : sa.kind = .amplifyReveal oid instIdx cid)
    (hb : sb.kind = .amplifyDone oid instIdx amplifyN) :
    replacementPairCommutes (.replacement sa) (.replacement sb) = false := by
  simp [replacementPairCommutes, classifyReplKind, replClassCommutes, ha, hb]

/-- CR 616.1e: Amplify commutes with independent enters-tapped and counter-adding ETB
replacements (`entersTappedSelf`, `entersWithCountersSelf`, `entersWithExtraCounters`, `Unleash`). -/
theorem replacementPairCommutes_amplify_entersTappedSelf
    (sa sb : ReplacementSpec) (oid : ObjectId) (instIdx amplifyN : Nat)
    (ha : sa.kind = .amplifyDone oid instIdx amplifyN)
    (hb : sb.kind = .entersTappedSelf oid) :
    replacementPairCommutes (.replacement sa) (.replacement sb) = true := by
  simp [replacementPairCommutes, classifyReplKind, replClassCommutes, ha, hb]

theorem replacementPairCommutes_amplify_entersWithCountersSelf
    (sa sb : ReplacementSpec) (oid : ObjectId) (instIdx amplifyN : Nat)
    (k : CounterKind) (n : Nat)
    (ha : sa.kind = .amplifyDone oid instIdx amplifyN)
    (hb : sb.kind = .entersWithCountersSelf oid k n) :
    replacementPairCommutes (.replacement sa) (.replacement sb) = true := by
  simp [replacementPairCommutes, classifyReplKind, replClassCommutes, ha, hb]

theorem replacementPairCommutes_amplify_entersWithExtraCounters
    (sa sb : ReplacementSpec) (oid : ObjectId) (instIdx amplifyN : Nat)
    (oid? : Option ObjectId) (k : CounterKind) (n : Nat)
    (ha : sa.kind = .amplifyDone oid instIdx amplifyN)
    (hb : sb.kind = .entersWithExtraCounters oid? k n) :
    replacementPairCommutes (.replacement sa) (.replacement sb) = true := by
  simp [replacementPairCommutes, classifyReplKind, replClassCommutes, ha, hb]

theorem replacementPairCommutes_amplify_unleash
    (sa sb : ReplacementSpec) (oid : ObjectId) (instIdx amplifyN uIdx : Nat)
    (ha : sa.kind = .amplifyDone oid instIdx amplifyN)
    (hb : sb.kind = .unleashPlusOneCounter oid uIdx) :
    replacementPairCommutes (.replacement sa) (.replacement sb) = true := by
  simp [replacementPairCommutes, classifyReplKind, replClassCommutes, ha, hb]

/-- CR 400.7a / 614.12: Layer-3 text changes (e.g. *Artificial Evolution*) and Layer-4
type changes on a permanent spell transfer across the stack-to-battlefield boundary and
are remapped onto the entering candidate during ETB replacement lookahead. -/
theorem isStackTransferableCharEffect_text (tc : TextChange) :
    isStackTransferableCharEffect (.text tc) = true := rfl

theorem isStackTransferableCharEffect_types (mode : SetOrAdd)
    (ts : Array CardType) (subs : Array CardSubtype) (sups : Array Supertype)
    (remTs : Array CardType) (remSubs : Array CardSubtype) (remSups : Array Supertype)
    (remAllC remAllL : Bool) :
    isStackTransferableCharEffect (.types mode ts subs sups remTs remSubs remSups remAllC remAllL) = true := rfl

theorem mkEtbStackCharBoard_none (g board : Game) (cur : GameObject) :
    mkEtbStackCharBoard g board cur none = board := rfl

/-- CR 400.7a / 613.7b: Retargeting an active continuous effect in place via
`EngineChange.retargetEffect` leaves `Game.events` and every `effectTimestamp` unchanged. -/
theorem applyEngineChange_retargetEffect_preserves_events (g : Game)
    (eid : EffectId) (spec : ContinuousEffectSpec) (evIdx? : Option Nat) :
    (g.applyEngineChange (.retargetEffect eid spec) evIdx?).events = g.events := rfl

theorem applyEngineChange_retargetEffect_preserves_effectTimestamp (g : Game)
    (eid : EffectId) (spec : ContinuousEffectSpec) (evIdx? : Option Nat)
    (q : EffectId) (pos : Nat) :
    (g.applyEngineChange (.retargetEffect eid spec) evIdx?).effectTimestamp q pos =
      g.effectTimestamp q pos := rfl

/-- CR 702.38a / 701.20a: Recording an empty Amplify reveal batch emits zero
`GameEvent.revealed` events and leaves the game state unchanged. -/
theorem recordAmplifyRevealBatch_empty (g : Game) (chooser : PlayerId) (cause : EventCause) :
    g.recordAmplifyRevealBatch chooser #[] cause = g := rfl

theorem amplifyPickedInOrder_of_empty_order (g : Game) (obj? : Option ObjectId) (instIdx : Nat)
    (h : g.replacementOrder = #[]) :
    g.amplifyPickedInOrder obj? instIdx = #[] := by
  unfold Game.amplifyPickedInOrder
  rw [h]
  rfl

end Game
end Mtg.Engine
