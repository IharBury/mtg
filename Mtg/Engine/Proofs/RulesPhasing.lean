import Mtg.Engine.Deck
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Game.Phasing
import Mtg.Engine.Game.StateBasedActions
import Mtg.Engine.Game.Turns
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.26 / CR 502.1 / CR 703.4a / CR 702.103f–g Phasing Rule Proofs (`Mtg.Engine.Proofs.RulesPhasing`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 702.26
(Phasing)**, **CR 502.1**, **CR 703.4a**, **CR 702.103f–g**, and **CR 704.5m–n**,
alongside their interactions with CR 101.2, CR 113.6, CR 113.7a, CR 122.1b, CR 305.7,
CR 500.11 / 614.10, CR 612.2 / 613.1c, CR 613.1a,f, CR 702.178b, CR 708.2a,
CR 805.4a–b / 810.2, and CR 903.4:

- **CR 702.26a & CR 903.4** (AST / canonical name / `MechanicKeyword.ofName?` /
  `SimpleKeyword.ofName?` / `KeywordAbility.ofSimpleName?` / `KeywordTag`
  matching and `hasTag` equivalence / empty `KeywordAbility.expand` / zero
  expanded triggers / Layer-3 text-change invariance / `EventObject` &
  `viewHasKeywordWith` LKI consistency / Commander color identity neutrality)
- **CR 702.26p** (redundancy of multiple phasing instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... (.mechanic .phasing) ≤ 1` preservation, and end-to-end
  Layer-6 `currentKeywords_phasing_count_le_one` / `currentKeywords_phasing_count`)
- **CR 122.1b** (no keyword counter grants phasing:
  `CounterKind.grantedKeyword?_ne_phasing`,
  `keywordCounterAbilities_hasPhasing_false`, and
  `keywordCounterAbilities_phasing_count_zero`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a**
  (battlefield-only zone scope, `resolveProtectionKeywords` and
  `baseKeywordsWithCounters` characterizations, LKI snapshot consistency,
  `mkLayer6InitState`, `applyLayer6Removal`, `applyLayer6Entry`,
  `finalizeLayer6State`, `evalLayer6Loop`, `runLayer6Entries`, `evalLayer6Aux`,
  `evalLayer6Fast` vs. `evalLayer6` agreement, and `Game.snapshot` consistency)
- **CR 502.1 / 702.26a,g–h / 703.4a / 805.4a–b / 810.2** (untap-step target
  selection and simultaneity: `sortByAttachmentDepthIds_mem_iff`,
  `untapPhaseOutTargetIds_mem_iff` characterizing phased-in controlled phasing
  permanents, `untapPhaseInTargetIds_mem_implies` characterizing phased-out
  direct-eligible non-`cantPhaseIn` permanents,
  `untapPhaseOutTargetIds_disjoint_untapPhaseInTargetIds` proving strict
  disjointness of simultaneous phase-out and phase-in sets under `Game.CoreInv`,
  `untapStepPhasing_noop_of_empty`, and `untapStepPhasing_paused_chains`)
- **CR 702.26b–d, g, i, j, CR 702.103f–g & CR 704.5m–n**
  (`applyPermanentTapPhaseEvent` reducer exact contracts for direct and indirect
  phase-out preserving zone, counters, tapped, and attachment fields without
  zone/attach events; indirect phase-in preserving attachments; direct phase-in
  keeping attachments whenever the host remains in `.battlefield` — including
  while phased out per CR 702.26d — or the attached player remains in the game,
  while unattaching from missing/other-zone hosts and departed players and
  clearing `Status.bestowed` when phasing in unattached per CR 702.103g; plus
  post-phase-in CR 704.5m / CR 704.5n / CR 702.103f SBA contracts for phased-out
  hosts via `sbaAuraAttachmentLegal`, `sbaEquipOrFortAttachmentLegal`,
  `applyPermanentAttachEvent`, and `finishSbaSweep`)
- **CR 702.26m / CR 500.11 / CR 614.10** (`skipsStepByRule_of_active_playerRule`
  and `stepTurnMachineWith_beginStep_untap_skipped_eq` proving that skipping the
  untap step records `phaseBegan .beginning` and never enters
  `.beginStepAfterPhaseBegan .untap` or `.beginStepBody .untap`, so neither
  phasing nor untapping occurs).
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.phasing` -/

private theorem simpleKeyword_beq_phasing_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.mechanic .phasing) = true ↔ sk = .mechanic .phasing :=
  simpleKeyword_beq_iff sk (.mechanic .phasing)

private theorem keyword_beq_phasing_iff (k : KeywordAbility) :
    (k == Keyword.phasing) = true ↔ k = Keyword.phasing :=
  keyword_beq_simple_iff k (.mechanic .phasing)

private theorem hasPhasing_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasPhasing ks = ks.toList.any (· == Keyword.phasing) :=
  KeywordAbility.hasSimple_eq_any_list ks (.mechanic .phasing)

private theorem hasPhasing_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasPhasing (a.push k) =
      (KeywordAbility.hasPhasing a || (k == Keyword.phasing)) :=
  KeywordAbility.hasSimple_push a k (.mechanic .phasing)

/-! ### 1. CR 702.26a & CR 903.4 — AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer 3 -/

namespace MechanicKeyword

/-- CR 702.26a: Canonical Oracle text name of `MechanicKeyword.phasing`. -/
theorem phasing_oracleName : MechanicKeyword.phasing.oracleName = "phasing" := rfl

/-- CR 702.26a: `MechanicKeyword.phasing` belongs to `MechanicKeyword.all`. -/
theorem phasing_mem_all : MechanicKeyword.phasing ∈ MechanicKeyword.all :=
  MechanicKeyword.mem_all .phasing

/-- CR 702.26a: `MechanicKeyword.ofName?` parses `"phasing"` to `some .phasing`. -/
theorem phasing_ofName? : MechanicKeyword.ofName? "phasing" = some .phasing := rfl

/-- CR 702.26p: Multiple instances of phasing on the same permanent are redundant
(`MechanicKeyword.isCumulative = false`). -/
theorem phasing_not_cumulative : MechanicKeyword.phasing.isCumulative = false := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.26a: Canonical Oracle text name of `SimpleKeyword.mechanic .phasing`. -/
theorem phasing_oracleName :
    (SimpleKeyword.mechanic .phasing).oracleName = "phasing" := rfl

/-- CR 702.26a: `SimpleKeyword.mechanic .phasing` belongs to `SimpleKeyword.all`. -/
theorem phasing_mem_all : SimpleKeyword.mechanic .phasing ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all (.mechanic .phasing)

/-- CR 702.26a: `SimpleKeyword.ofName?` parses `"phasing"` to
`some (.mechanic .phasing)`. -/
theorem phasing_ofName? :
    SimpleKeyword.ofName? "phasing" = some (.mechanic .phasing) := by
  unfold SimpleKeyword.ofName?
  have htr : "phasing".trimAscii.copy = "phasing" :=
    trimAscii_copy_eq_self_of_no_ws "phasing" (by decide)
  have hlow : "phasing".map Char.toLower = "phasing" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.26a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Phasing"` to
`some (.mechanic .phasing)`. -/
theorem phasing_ofName?_title :
    SimpleKeyword.ofName? "Phasing" = some (.mechanic .phasing) := by
  unfold SimpleKeyword.ofName?
  have htr : "Phasing".trimAscii.copy = "Phasing" :=
    trimAscii_copy_eq_self_of_no_ws "Phasing" (by decide)
  have hlow : "Phasing".map Char.toLower = "phasing" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.26p: Multiple instances of phasing on the same permanent are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem phasing_not_cumulative :
    (SimpleKeyword.mechanic .phasing).isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.26a: Layer-3 text-changing effects leave `Keyword.phasing`
unchanged. -/
theorem applyTextChanges_phasing (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.phasing = Keyword.phasing :=
  applyTextChanges_simple (.mechanic .phasing) tcs

end HasTextChange

/-- CR 903.4 / 702.26a: Phasing contributes no mana symbols to Commander color identity. -/
theorem keywordColors_phasing_empty :
    keywordColors Keyword.phasing = ColorSet.empty := rfl

namespace KeywordAbility

/-- CR 702.26a: `KeywordAbility.ofSimpleName?` parses `"phasing"` to
`some Keyword.phasing`. -/
theorem ofSimpleName?_phasing :
    KeywordAbility.ofSimpleName? "phasing" = some Keyword.phasing := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "phasing".trimAscii.copy = "phasing" :=
    trimAscii_copy_eq_self_of_no_ws "phasing" (by decide)
  have hlow : "phasing".map Char.toLower = "phasing" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.phasing_ofName?]
  rfl

/-- CR 702.26a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Phasing"` to
`some Keyword.phasing`. -/
theorem ofSimpleName?_phasing_title :
    KeywordAbility.ofSimpleName? "Phasing" = some Keyword.phasing := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Phasing".trimAscii.copy = "Phasing" :=
    trimAscii_copy_eq_self_of_no_ws "Phasing" (by decide)
  have hlow : "Phasing".map Char.toLower = "phasing" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.phasing_ofName?]
  rfl

/-- CR 702.26a: `Keyword.phasing` matches `.simple sk` iff `sk = .mechanic .phasing`. -/
theorem matchesTag_phasing_simple_iff (sk : SimpleKeyword) :
    Keyword.phasing.matchesTag (.simple sk) = true ↔ sk = .mechanic .phasing :=
  matchesTag_simple_simple_iff (.mechanic .phasing) sk

/-- CR 702.26a: `Keyword.phasing` never matches any parameterized keyword tag. -/
theorem matchesTag_phasing_param (pt : ParamKeywordTag) :
    Keyword.phasing.matchesTag (.param pt) = false :=
  matchesTag_simple_param (.mechanic .phasing) (by decide) pt

/-- CR 702.26a: `kw` matches the phasing tag `.simple (.mechanic .phasing)` iff
`kw = Keyword.phasing`. -/
theorem matchesTag_eq_simple_phasing_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .phasing)) = true ↔ kw = Keyword.phasing := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .phasing) = true ↔
      KeywordAbility.simple sk = Keyword.phasing
    rw [simpleKeyword_beq_phasing_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.26a: `KeywordAbility.hasTag ks (.simple (.mechanic .phasing))` agrees with
`KeywordAbility.hasPhasing ks`. -/
theorem hasTag_phasing_eq_hasPhasing (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .phasing)) =
      KeywordAbility.hasPhasing ks := by
  unfold KeywordAbility.hasTag
  rw [← Array.any_toList, hasPhasing_eq_any_list]
  have hfn : (fun k : KeywordAbility => k.matchesTag (.simple (.mechanic .phasing))) =
      (fun k : KeywordAbility => k == Keyword.phasing) := by
    funext k
    exact Bool.eq_iff_iff.mpr
      ((matchesTag_eq_simple_phasing_iff k).trans (keyword_beq_phasing_iff k).symm)
  exact congrArg (List.any ks.toList) hfn

/-- CR 702.26a: Phasing is a static ability modifying the untap step with an empty
`KeywordAbility.expand`. -/
theorem expand_phasing_empty :
    KeywordAbility.expand Keyword.phasing = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.26a: Layer-3 text-changing effects preserve `hasPhasing`. -/
theorem hasPhasing_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasPhasing (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasPhasing ks :=
  hasSimple_applyTextChanges (.mechanic .phasing) tcs ks

/-- CR 612.2 / 613.1c / 702.26a: Layer-3 text-changing effects preserve the exact count of
phasing instances in any keyword array. -/
theorem countSimple_applyTextChanges_phasing (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) (.mechanic .phasing) =
      KeywordAbility.countSimple ks (.mechanic .phasing) :=
  countSimple_applyTextChanges (.mechanic .phasing) tcs ks

/-! ### 2. CR 702.26p — Redundancy & Deduplication of Multiple Phasing Instances -/

/-- CR 702.26p: Multiple instances of phasing on the same permanent are redundant. -/
theorem phasing_not_cumulative : Keyword.phasing.isCumulative = false := rfl

/-- `KeywordAbility.hasPhasing ks = true` iff `Keyword.phasing ∈ ks`. -/
theorem hasPhasing_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasPhasing ks = true ↔ Keyword.phasing ∈ ks :=
  hasSimple_iff_mem (.mechanic .phasing) ks

/-- `0 < KeywordAbility.countSimple ks (.mechanic .phasing)` iff
`KeywordAbility.hasPhasing ks = true`. -/
theorem countSimple_phasing_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks (.mechanic .phasing) ↔
      KeywordAbility.hasPhasing ks = true :=
  countSimple_pos_iff (.mechanic .phasing) ks

/-- CR 702.26p: Adding `Keyword.phasing` to an array that already has phasing is a no-op. -/
theorem add_phasing_of_hasPhasing {ks : Array KeywordAbility}
    (h : KeywordAbility.hasPhasing ks = true) :
    KeywordAbility.add ks Keyword.phasing = ks :=
  add_simple_of_hasSimple (.mechanic .phasing) rfl h

/-- Adding `Keyword.phasing` guarantees `hasPhasing = true`. -/
theorem add_phasing_hasPhasing (ks : Array KeywordAbility) :
    KeywordAbility.hasPhasing (KeywordAbility.add ks Keyword.phasing) = true :=
  add_simple_hasSimple (.mechanic .phasing) rfl ks

/-- CR 702.26p: Adding `Keyword.phasing` twice is identical to adding it once. -/
theorem add_phasing_twice (ks : Array KeywordAbility) :
    KeywordAbility.add (KeywordAbility.add ks Keyword.phasing) Keyword.phasing =
      KeywordAbility.add ks Keyword.phasing :=
  add_phasing_of_hasPhasing (add_phasing_hasPhasing ks)

/-- Adding any keyword `k` yields `hasPhasing = true` iff `ks` already had phasing or
`k = Keyword.phasing`. -/
theorem add_hasPhasing_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasPhasing (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasPhasing ks = true ∨ k = Keyword.phasing :=
  add_hasSimple_iff (.mechanic .phasing) ks k

/-- CR 702.26p: Merging two phasing instances deduplicates to a single instance. -/
theorem merge_phasing_dup :
    KeywordAbility.merge #[Keyword.phasing] #[Keyword.phasing] = #[Keyword.phasing] :=
  merge_simple_dup (.mechanic .phasing) rfl

/-- CR 702.26p: Merging `#[Keyword.phasing]` into an array that already has phasing is a no-op. -/
theorem merge_phasing_of_hasPhasing {ks : Array KeywordAbility}
    (h : KeywordAbility.hasPhasing ks = true) :
    KeywordAbility.merge ks #[Keyword.phasing] = ks :=
  merge_simple_of_hasSimple (.mechanic .phasing) rfl h

/-- Merging two keyword arrays has phasing iff either input array has phasing. -/
theorem merge_hasPhasing_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasPhasing (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasPhasing a = true ∨ KeywordAbility.hasPhasing b = true :=
  merge_hasSimple_iff (.mechanic .phasing) a b

/-- CR 702.26p: Adding `Keyword.phasing` to an array with at most one phasing instance
produces exactly one phasing instance. -/
theorem countSimple_add_phasing_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks (.mechanic .phasing) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.phasing)
      (.mechanic .phasing) = 1 :=
  countSimple_add_simple_of_le_one (.mechanic .phasing) rfl hle

/-- CR 702.26p: Adding any keyword preserves `countSimple ... (.mechanic .phasing) ≤ 1`. -/
theorem countSimple_add_phasing_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks (.mechanic .phasing) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) (.mechanic .phasing) ≤ 1 :=
  countSimple_add_le_one (.mechanic .phasing) rfl ks k hle

/-- CR 702.26p: Merging any keyword array preserves `countSimple ... (.mechanic .phasing) ≤ 1`. -/
theorem countSimple_merge_phasing_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a (.mechanic .phasing) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) (.mechanic .phasing) ≤ 1 :=
  countSimple_merge_le_one (.mechanic .phasing) rfl a b hle

/-- `KeywordAbility.mergeAll kss` has phasing iff some input array in `kss` has phasing. -/
theorem mergeAll_hasPhasing_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasPhasing (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasPhasing ks = true :=
  mergeAll_hasSimple_iff (.mechanic .phasing) kss

/-- CR 702.26p: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.phasing` instance. -/
theorem countSimple_mergeAll_phasing_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) (.mechanic .phasing) ≤ 1 :=
  countSimple_mergeAll_le_one (.mechanic .phasing) rfl kss

end KeywordAbility

/-! ### 3. CR 113.7a & CR 122.1b — LKI `EventObject`, `viewHasKeywordWith`, & No Phasing Counter -/

namespace EventObject

/-- CR 113.7a / 702.26a: `EventObject.hasSimpleKeyword o (.mechanic .phasing)` agrees with
`KeywordAbility.hasPhasing o.keywords`. -/
theorem hasSimpleKeyword_phasing_eq_hasPhasing (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .phasing) = KeywordAbility.hasPhasing o.keywords := rfl

/-- CR 113.7a / 702.26a: `o.hasSimpleKeyword (.mechanic .phasing) = true` iff
`Keyword.phasing ∈ o.keywords`. -/
theorem hasSimpleKeyword_phasing_iff_mem (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .phasing) = true ↔ Keyword.phasing ∈ o.keywords :=
  KeywordAbility.hasPhasing_iff_mem o.keywords

/-- CR 113.7a / 702.26a: Reconstructing a `CardDef` from an `EventObject` with `printed = none`
preserves phasing. -/
theorem hasSimpleKeyword_phasing_toCardDef_none (o : EventObject) (hpr : o.printed = none) :
    o.toCardDef.hasSimpleKeyword (.mechanic .phasing) =
      o.hasSimpleKeyword (.mechanic .phasing) := by
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasPhasing (if cond then kws.push (.toxic o.toxic) else kws) =
        KeywordAbility.hasPhasing kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasPhasing_push]
      change (KeywordAbility.hasPhasing kws || false) = KeywordAbility.hasPhasing kws
      exact Bool.or_false _
  have hch : KeywordAbility.hasPhasing
      (if o.changeling = true then KeywordAbility.merge o.keywords #[Keyword.changeling]
       else o.keywords) = KeywordAbility.hasPhasing o.keywords := by
    cases o.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasPhasing_iff]
      have hne : KeywordAbility.hasPhasing #[Keyword.changeling] = false := by
        rw [hasPhasing_eq_any_list]; rfl
      simp [hne]
  change KeywordAbility.hasPhasing o.toCardDef.keywords =
    KeywordAbility.hasPhasing o.keywords
  unfold EventObject.toCardDef
  simp only [hpr]
  rw [htoxic, hch]

/-- CR 113.7a / 702.26a: Reconstructing a `CardDef` from an `EventObject` with `printed = some c`
yields `c.hasSimpleKeyword (.mechanic .phasing)`. -/
theorem hasSimpleKeyword_phasing_toCardDef_some (o : EventObject) (c : CardDef)
    (hpr : o.printed = some c) :
    o.toCardDef.hasSimpleKeyword (.mechanic .phasing) =
      c.hasSimpleKeyword (.mechanic .phasing) := by
  unfold EventObject.toCardDef
  simp [hpr]

end EventObject

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grants `Keyword.phasing`. -/
theorem grantedKeyword?_ne_phasing (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.phasing :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.phasing rfl

end CounterKind

namespace EvalExpr

/-- CR 113.7a / 702.26a: Evaluating `ObjectPred.hasKeyword` for phasing against an LKI
`EventObject` view agrees with `KeywordAbility.hasPhasing eo.keywords`. -/
theorem viewHasKeywordWith_lki_phasing (ops : CharacteristicOps) (g : Game)
    (eo : EventObject) :
    viewHasKeywordWith ops g (.lki eo) (.simple (.mechanic .phasing)) =
      KeywordAbility.hasPhasing eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_phasing_eq_hasPhasing]
  cases KeywordAbility.hasPhasing eo.keywords <;> rfl

/-- CR 113.7a / 702.26a: Evaluating `ObjectPred.hasKeyword` for phasing against an LKI-snapshot
`GameObject` view agrees with `KeywordAbility.hasPhasing o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_phasing (ops : CharacteristicOps) (g : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops g (.live o) (.simple (.mechanic .phasing)) =
      KeywordAbility.hasPhasing o.printed.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  simp only [hlki, ↓reduceIte]
  unfold Game.staticLkiHasKeyword
  rw [KeywordAbility.hasTag_phasing_eq_hasPhasing]
  cases KeywordAbility.hasPhasing o.printed.keywords <;> rfl

end EvalExpr

/-! ### 4. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a — Layer-6 Evaluation -/

namespace Game

/-- CR 113.7a / 702.26a: `staticLkiHasKeyword` for phasing agrees with
`KeywordAbility.hasPhasing o.printed.keywords`. -/
theorem staticLkiHasKeyword_phasing (o : GameObject) :
    staticLkiHasKeyword o (.simple (.mechanic .phasing)) =
      KeywordAbility.hasPhasing o.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_phasing_eq_hasPhasing]
  cases KeywordAbility.hasPhasing o.printed.keywords <;> rfl

/-- CR 122.1b / 702.26a: Keyword counters on `o` never grant `Keyword.phasing`. -/
theorem keywordCounterAbilities_hasPhasing_false (o : GameObject) :
    KeywordAbility.hasPhasing (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .phasing)
    CounterKind.grantedKeyword?_ne_phasing o

/-- CR 122.1b / 702.26p: `keywordCounterAbilities o` contains zero `Keyword.phasing` instances. -/
theorem keywordCounterAbilities_phasing_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) (.mechanic .phasing) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .phasing)
    CounterKind.grantedKeyword?_ne_phasing o

/-- CR 113.6 / 702.26a / 702.178b: Phasing functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_phasing (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.phasing = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.26a: Any multiplicity of `Keyword.phasing` expands to zero triggered abilities. -/
theorem expandedKeywordTriggers_phasing_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.phasing) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple (.mechanic .phasing)) rfl n

/-- Resolving source-bound protection/hexproof keywords preserves `hasPhasing`. -/
theorem resolveProtectionKeywords_hasPhasing (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasPhasing (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasPhasing ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .phasing) src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.26a: On an LKI snapshot, `baseKeywordsWithCounters` preserves phasing. -/
theorem baseKeywordsWithCounters_lki_hasPhasing (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasPhasing (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasPhasing o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .phasing) g o hlki

/-- CR 708.2a / 122.1b / 702.26a: A face-down masked non-LKI object has no phasing in
`baseKeywordsWithCounters`. -/
theorem baseKeywordsWithCounters_faceDown_hasPhasing (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasPhasing (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .phasing)
    CounterKind.grantedKeyword?_ne_phasing g o hlki hfd

/-- CR 613.1a,c / 122.1b / 702.26a: A face-up non-LKI object has phasing in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has phasing. -/
theorem baseKeywordsWithCounters_faceUp_hasPhasing (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasPhasing (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasPhasing (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .phasing)
    CounterKind.grantedKeyword?_ne_phasing g o hlki hfd

/-- CR 113.7a / 702.26a: On an LKI snapshot, `Game.hasPhasing` evaluates directly to
`KeywordAbility.hasPhasing o.printed.keywords`. -/
theorem hasPhasing_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasPhasing o = KeywordAbility.hasPhasing o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .phasing) g o hlki

/-- CR 613.1f / 702.26a: `"loses all abilities"` removes phasing. -/
theorem applyLayer6Removal_all_hasPhasing (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasPhasing (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .phasing) trackKw isOnBf st

/-- CR 613.1f / 702.26a: `"loses indestructible"` leaves phasing untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasPhasing (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasPhasing (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasPhasing st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .phasing) (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.26a: `"loses [keywords]"` removes phasing when `Keyword.phasing ∈ ks`. -/
theorem applyLayer6Removal_losePhasing_hasPhasing (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.phasing ∈ ks) :
    KeywordAbility.hasPhasing (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .phasing) isOnBf ks st hmem

/-- CR 613.1f / 702.26a: `"loses [keywords]"` leaves phasing untouched when
`Keyword.phasing ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_phasing (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.phasing ∉ ks) :
    KeywordAbility.hasPhasing (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasPhasing st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .phasing) trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.26a: Any Layer-6 entry granting phasing sets `hasPhasing = true`. -/
theorem applyLayer6Entry_hasPhasing_of_addPhasing (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasPhasing e.addKw = true) :
    KeywordAbility.hasPhasing (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .phasing) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.26p: Applying any Layer-6 entry preserves `countSimple ... (.mechanic .phasing) ≤ 1`. -/
theorem applyLayer6Entry_countSimple_phasing_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .phasing) ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw
      (.mechanic .phasing) ≤ 1 :=
  applyLayer6Entry_countSimple_le_one (.mechanic .phasing) rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f / 702.26a: `evalLayer6Fast` and `evalLayer6` agree on `hasPhasing`. -/
theorem evalLayer6Fast_hasPhasing_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasPhasing (g.evalLayer6Fast o).kw =
      KeywordAbility.hasPhasing (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasPhasing (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: Face-down masked or basic-land-stripped objects start Layer 6
without phasing. -/
theorem mkLayer6InitState_masked_hasPhasing (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasPhasing
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .phasing) mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 702.26a: Unmasked objects preserve `bc.keywords`'s phasing status into Layer 6
regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasPhasing (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasPhasing
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasPhasing bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasPhasing]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasPhasing_applyTextChanges]

/-- CR 702.26p / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.phasing`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed phasing instance. -/
theorem currentKeywords_phasing_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .phasing) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .phasing) ≤ 1 :=
  currentKeywords_countSimple_le_one (.mechanic .phasing) rfl g o hle

/-- CR 702.26p / 613.1f: Exact phasing-instance count in `Game.currentKeywords g o`. -/
theorem currentKeywords_phasing_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .phasing) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .phasing) =
      if g.hasPhasing o then 1 else 0 :=
  currentKeywords_countSimple (.mechanic .phasing) rfl g o hle

/-- CR 113.7a / 613.1f / 702.26a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on `EventObject.hasSimpleKeyword (.mechanic .phasing)`. -/
theorem snapshot_hasPhasing_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword (.mechanic .phasing) =
      KeywordAbility.hasPhasing (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasPhasing_eq_evalLayer6 g o

/-! ### 5. CR 502.1 / 702.26a,g–h / 703.4a / 805.4a–b / 810.2 — Simultaneous Untap-Step Phasing Targets -/

/-- `sortByAttachmentDepthIds` preserves exact object-ID membership (total `List.mergeSort`
permutation property). -/
theorem sortByAttachmentDepthIds_mem_iff (g : Game) (objs : Array GameObject) (id : ObjectId) :
    id ∈ g.sortByAttachmentDepthIds objs ↔ ∃ o ∈ objs, o.id = id := by
  unfold sortByAttachmentDepthIds
  simp only [List.mem_toArray, List.mem_map, List.mem_mergeSort, Array.mem_toList_iff]

/-- CR 702.26g–i: `sortByAttachmentDepthIds` emits hosts before attached permanents
(nondecreasing `attachmentDepth`). -/
theorem sortByAttachmentDepthIds_pairwise_depth (g : Game) (objs : Array GameObject) :
    (objs.toList.mergeSort fun a b => decide (g.attachmentDepth a ≤ g.attachmentDepth b)).Pairwise
      (fun a b => g.attachmentDepth a ≤ g.attachmentDepth b) := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (g.attachmentDepth a ≤ g.attachmentDepth b))
    (l := objs.toList)
    (by
      intro a b c hab hbc
      simp only [decide_eq_true_eq] at hab hbc ⊢
      omega)
    (by
      intro a b
      by_cases hab : g.attachmentDepth a ≤ g.attachmentDepth b
      · simp [hab]
      · simp [show g.attachmentDepth b ≤ g.attachmentDepth a by omega])
  exact h.imp (fun h => of_decide_eq_true h)

/-- CR 502.1 / 702.26a / 703.4a / 805.4a–b / 810.2: Exact membership characterization of
`Game.untapPhaseOutTargetIds`: an `ObjectId` is selected to phase out during `p`'s untap step
iff some phased-in battlefield permanent `o ∈ g.battlefield` has `o.id = id`, is controlled by
`p` (or a teammate when `includeTeammates = true`), and currently has Phasing in Layer 6. -/
theorem untapPhaseOutTargetIds_mem_iff (g : Game) (p : PlayerId) (includeTeammates : Bool)
    (id : ObjectId) :
    id ∈ g.untapPhaseOutTargetIds p includeTeammates ↔
      ∃ o ∈ g.battlefield,
        (g.controllerOf o).any (fun c => c == p || (includeTeammates && g.areTeammates c p)) = true ∧
        g.hasPhasing o = true ∧
        o.id = id := by
  unfold untapPhaseOutTargetIds
  rw [sortByAttachmentDepthIds_mem_iff]
  constructor
  · rintro ⟨o, hmem, hid⟩
    rw [Array.mem_filter] at hmem
    rcases hmem with ⟨hbf, hcond⟩
    rw [Bool.and_eq_true] at hcond
    exact ⟨o, hbf, hcond.1, hcond.2, hid⟩
  · rintro ⟨o, hbf, hctrl, hph, hid⟩
    refine ⟨o, ?_, hid⟩
    rw [Array.mem_filter]
    exact ⟨hbf, Bool.and_eq_true _ _ |>.mpr ⟨hctrl, hph⟩⟩

private theorem zone_eq_battlefield_of_beq {z : Zone} (h : (z == .battlefield) = true) :
    z = .battlefield := by
  cases z <;> first | rfl | exact Bool.noConfusion h

private theorem zone_eq_battlefield_of_kind_beq {z : Zone} (h : (z.kind == .battlefield) = true) :
    z = .battlefield := by
  cases z <;> first | rfl | exact Bool.noConfusion h

private theorem mem_battlefield_implies_mem_objects_phasedIn (g : Game) (o : GameObject)
    (hmem : o ∈ g.battlefield) :
    o ∈ g.objects ∧ o.zone = .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield Game.zoneObjects at hmem
  rw [Array.mem_filter] at hmem
  rcases hmem with ⟨hz, hnotpo⟩
  have hpo : o.status.phasedOut = false := Bool.not_eq_true' _ |>.mp hnotpo
  dsimp only at hz
  split at hz
  · split at hz
    · rw [Array.mem_filterMap] at hz
      rcases hz with ⟨id, _, hfm⟩
      cases hf : g.findObject? id with
      | none => simp [hf] at hfm
      | some o' =>
        simp only [hf] at hfm
        split at hfm
        · rename_i hzk
          cases hfm
          refine ⟨?_, zone_eq_battlefield_of_kind_beq hzk, hpo⟩
          unfold Game.findObject? at hf
          cases hidx : g.findObjectIdx? id with
          | none => simp [hidx] at hf
          | some i =>
            have hi := g.findObjectIdx?_lt id i hidx
            simp only [hidx, Array.getElem?_eq_getElem hi, Option.some.injEq] at hf
            rw [← hf]
            exact Array.getElem_mem hi
        · cases hfm
    · rcases Array.mem_filter.mp hz with ⟨ho, hzk⟩
      exact ⟨ho, zone_eq_battlefield_of_kind_beq hzk, hpo⟩
  · rcases Array.mem_filter.mp hz with ⟨ho, hzk⟩
    exact ⟨ho, zone_eq_battlefield_of_kind_beq hzk, hpo⟩

/-- CR 502.1 / 702.26a,g–h,n: Every `ObjectId` selected by `Game.untapPhaseInTargetIds` belongs
to a currently phased-out battlefield permanent `o ∈ g.objects` that satisfies
`g.canPhaseInDirectly o = true` and `g.cantPhaseIn o = false`. -/
theorem untapPhaseInTargetIds_mem_implies (g : Game) (p : PlayerId) (includeTeammates : Bool)
    (id : ObjectId) (hmem : id ∈ g.untapPhaseInTargetIds p includeTeammates) :
    ∃ o ∈ g.objects,
      o.zone = .battlefield ∧
      o.status.phasedOut = true ∧
      g.canPhaseInDirectly o = true ∧
      g.cantPhaseIn o = false ∧
      o.id = id := by
  unfold untapPhaseInTargetIds at hmem
  rw [sortByAttachmentDepthIds_mem_iff] at hmem
  rcases hmem with ⟨o, hf, hid⟩
  rw [Array.mem_filter] at hf
  rcases hf with ⟨ho, hcond⟩
  dsimp only at hcond
  split at hcond
  · rename_i hguard
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hguard
    exact ⟨o, ho, zone_eq_battlefield_of_beq hguard.1.1.1, hguard.1.1.2, hguard.1.2, hguard.2, hid⟩
  · cases hcond

private theorem coreInv_unique_object_of_id {g : Game} (hinv : g.CoreInv)
    {o1 o2 : GameObject} (h1 : o1 ∈ g.objects) (h2 : o2 ∈ g.objects)
    (hid : o1.id = o2.id) : o1 = o2 := by
  obtain ⟨i1, hi1, rfl⟩ := Array.mem_iff_getElem.mp h1
  obtain ⟨i2, hi2, rfl⟩ := Array.mem_iff_getElem.mp h2
  have heq : i1 = i2 := hinv.distinctIds i1 i2 hi1 hi2 hid
  subst heq
  rfl

/-- CR 502.1 / 702.26a / 703.4a (simultaneity disjointness): Under `g.CoreInv`, the set of
permanents selected to phase out and the set of permanents selected to phase in during `p`'s
untap step are strictly disjoint — no permanent can simultaneously be scheduled to phase out
and phase in during the same untap step. -/
theorem untapPhaseOutTargetIds_disjoint_untapPhaseInTargetIds {g : Game} (hinv : g.CoreInv)
    (p : PlayerId) (includeTeammates : Bool) (id : ObjectId)
    (hout : id ∈ g.untapPhaseOutTargetIds p includeTeammates)
    (hin : id ∈ g.untapPhaseInTargetIds p includeTeammates) : False := by
  rw [untapPhaseOutTargetIds_mem_iff] at hout
  rcases hout with ⟨o1, hbf1, _, _, hid1⟩
  have ⟨hobj1, _, hpo1⟩ := mem_battlefield_implies_mem_objects_phasedIn g o1 hbf1
  rcases untapPhaseInTargetIds_mem_implies g p includeTeammates id hin with
    ⟨o2, hobj2, _, hpo2, _, _, hid2⟩
  have heq := coreInv_unique_object_of_id hinv hobj1 hobj2 (hid1.trans hid2.symm)
  subst heq
  rw [hpo1] at hpo2
  cases hpo2

/-- CR 502.1 / 702.26a: When no permanents qualify to phase out or phase in (and phasing is not
paused on an SBA prompt), `Game.untapStepPhasing` is an exact no-op. -/
theorem untapStepPhasing_noop_of_empty (g : Game) (p : PlayerId) (includeTeammates : Bool)
    (hnp : g.sbaPausedOnPhasing = false)
    (hout : (g.untapPhaseOutTargetIds p includeTeammates).isEmpty = true)
    (hin : (g.untapPhaseInTargetIds p includeTeammates).isEmpty = true) :
    g.untapStepPhasing p includeTeammates = g := by
  unfold untapStepPhasing
  simp [hnp, hout, hin]

/-- When an SBA replacement or legend prompt is active, `Game.untapStepPhasing` defers itself via
`WorkStep.untapStepPhasing`. -/
theorem untapStepPhasing_paused_chains (g : Game) (p : PlayerId) (includeTeammates : Bool)
    (hp : g.sbaPausedOnPhasing = true) :
    g.untapStepPhasing p includeTeammates = g.chainWork (.untapStepPhasing p includeTeammates) := by
  unfold untapStepPhasing
  simp [hp]

/-! ### 6. CR 702.26b–d, g, i, j & CR 702.103g — `applyPermanentTapPhaseEvent` Reducer Contracts -/

/-- CR 702.26b, d, g, j: Direct phase-out (`indirectly = false`) sets `phasedOut = true` and
`phasedWith = none` while preserving zone, counters, tapped, summoning sickness, and attachments
without changing zones or emitting attach/unattach events. -/
theorem applyPermanentTapPhaseEvent_phasedOut_direct (g : Game) (eo : EventObject)
    (i : Nat) (hidx : findEventObjectIdx? g eo.id = some i) :
    have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
    let o := g.objects[i]'hi
    applyPermanentTapPhaseEvent g (.phasedOut eo false) =
      g.setObjectAt i { o with status := { o.status with phasedOut := true, phasedWith := none } }
        hi rfl rfl := by
  unfold applyPermanentTapPhaseEvent
  dsimp only
  split
  · rename_i i' h'
    have heq : i' = i := Option.some.inj (h'.symm.trans hidx)
    subst heq
    rfl
  · rename_i h'
    exact nomatch (h'.symm.trans hidx)

/-- CR 702.26g: Indirect phase-out (`indirectly = true`) records `phasedWith = o.attachedTo`
alongside `phasedOut = true`. -/
theorem applyPermanentTapPhaseEvent_phasedOut_indirect (g : Game) (eo : EventObject)
    (i : Nat) (hidx : findEventObjectIdx? g eo.id = some i) :
    have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
    let o := g.objects[i]'hi
    applyPermanentTapPhaseEvent g (.phasedOut eo true) =
      g.setObjectAt i { o with status := { o.status with phasedOut := true, phasedWith := o.attachedTo } }
        hi rfl rfl := by
  unfold applyPermanentTapPhaseEvent
  dsimp only
  split
  · rename_i i' h'
    have heq : i' = i := Option.some.inj (h'.symm.trans hidx)
    subst heq
    rfl
  · rename_i h'
    exact nomatch (h'.symm.trans hidx)

/-- CR 702.26c, g: Indirect phase-in (`indirectly = true`) clears `phasedOut`, `phasedWith`,
`phasedOutController`, and `phasedOutEventIdx` while keeping `attachedTo`, `attachedEventIdx`,
`attachedToPlayer`, and `bestowed` intact (when still attached). -/
theorem applyPermanentTapPhaseEvent_phasedIn_indirect (g : Game) (eo : EventObject)
    (i : Nat) (hidx : findEventObjectIdx? g eo.id = some i)
    (hatt : (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hidx)).attachedTo.isSome = true) :
    have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
    let o := g.objects[i]'hi
    applyPermanentTapPhaseEvent g (.phasedIn eo true) =
      g.setObjectAt i { o with
        status := { o.status with
          phasedOut := false
          phasedWith := none
          phasedOutController := none
          phasedOutEventIdx := none
          phasedOutUntilSourceLeaves := none
          phasedOutUntilPlaneswalk := false
          phasedOutPermanently := false } }
        hi rfl rfl := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
  have hnone : (g.objects[i]'hi).attachedTo.isNone = false := by
    cases h : (g.objects[i]'hi).attachedTo <;> simp [h] at hatt ⊢
  unfold applyPermanentTapPhaseEvent
  dsimp only
  split
  · rename_i i' h'
    have heq : i' = i := Option.some.inj (h'.symm.trans hidx)
    subst heq
    simp only [Bool.true_or, ↓reduceIte, hnone, Bool.and_false, Bool.false_and]
    rfl
  · rename_i h'
    exact nomatch (h'.symm.trans hidx)

/-- CR 702.26i, j & CR 702.103g: Direct phase-in (`indirectly = false`) when `o.attachedTo = some hostId`
and `hostId` is no longer present in `g` (`g.findObject? hostId = none`, e.g., left the zone)
phases `o` in unattached (`attachedTo = none`, `attachedEventIdx = none`) and clears
`Status.bestowed` when no player attachment remains. -/
theorem applyPermanentTapPhaseEvent_phasedIn_direct_missing_host (g : Game) (eo : EventObject)
    (i : Nat) (hidx : findEventObjectIdx? g eo.id = some i)
    (hostId : ObjectId)
    (hatt : (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hidx)).attachedTo = some hostId)
    (hpl : (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hidx)).attachedToPlayer = none)
    (hgone : g.findObject? hostId = none) :
    have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
    let o := g.objects[i]'hi
    applyPermanentTapPhaseEvent g (.phasedIn eo false) =
      g.setObjectAt i { o with
        attachedTo := none
        attachedEventIdx := none
        attachedToPlayer := none
        status := { o.status with
          phasedOut := false
          phasedWith := none
          phasedOutController := none
          phasedOutEventIdx := none
          phasedOutUntilSourceLeaves := none
          phasedOutUntilPlaneswalk := false
          phasedOutPermanently := false
          bestowed := false } }
        hi rfl rfl := by
  unfold applyPermanentTapPhaseEvent
  dsimp only
  split
  · rename_i i' h'
    have heq : i' = i := Option.some.inj (h'.symm.trans hidx)
    subst heq
    simp only [Bool.false_or, hatt, hpl, hgone, Bool.false_eq_true, ↓reduceIte, Option.isNone_none,
      Bool.and_true]
    cases (g.objects[i']'(g.option_bind_findObjectIdx?_lt eo.id i' hidx)).status.bestowed <;> rfl
  · rename_i h'
    exact nomatch (h'.symm.trans hidx)

/-- CR 702.26i, j & CR 702.103g: Direct phase-in (`indirectly = false`) when `o.attachedTo = some hostId`
and `host` is no longer in the same zone (`host.zone ≠ .battlefield`) phases `o` in unattached and
clears `Status.bestowed`. -/
theorem applyPermanentTapPhaseEvent_phasedIn_direct_other_zone_host (g : Game) (eo : EventObject)
    (i : Nat) (hidx : findEventObjectIdx? g eo.id = some i)
    (hostId : ObjectId) (host : GameObject)
    (hatt : (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hidx)).attachedTo = some hostId)
    (hpl : (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hidx)).attachedToPlayer = none)
    (hfind : g.findObject? hostId = some host)
    (hzone : host.zone ≠ .battlefield) :
    have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
    let o := g.objects[i]'hi
    applyPermanentTapPhaseEvent g (.phasedIn eo false) =
      g.setObjectAt i { o with
        attachedTo := none
        attachedEventIdx := none
        attachedToPlayer := none
        status := { o.status with
          phasedOut := false
          phasedWith := none
          phasedOutController := none
          phasedOutEventIdx := none
          phasedOutUntilSourceLeaves := none
          phasedOutUntilPlaneswalk := false
          phasedOutPermanently := false
          bestowed := false } }
        hi rfl rfl := by
  have hbeq : (host.zone == .battlefield) = false := by
    cases hz : host.zone <;> first | exact absurd hz hzone | rfl
  unfold applyPermanentTapPhaseEvent
  dsimp only
  split
  · rename_i i' h'
    have heq : i' = i := Option.some.inj (h'.symm.trans hidx)
    subst heq
    simp only [Bool.false_or, hatt, hpl, hfind, hbeq, Bool.false_eq_true, ↓reduceIte,
      Option.isNone_none, Bool.and_true]
    cases (g.objects[i']'(g.option_bind_findObjectIdx?_lt eo.id i' hidx)).status.bestowed <;> rfl
  · rename_i h'
    exact nomatch (h'.symm.trans hidx)

/-- CR 702.26d, i: Direct phase-in (`indirectly = false`) when `o.attachedTo = some hostId` and
`host` is still in the same zone (`host.zone = .battlefield`, regardless of whether `host` is
currently phased in or phased out) preserves `attachedTo`, `attachedEventIdx`, and `bestowed`. -/
theorem applyPermanentTapPhaseEvent_phasedIn_direct_battlefield_host (g : Game) (eo : EventObject)
    (i : Nat) (hidx : findEventObjectIdx? g eo.id = some i)
    (hostId : ObjectId) (host : GameObject)
    (hatt : (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hidx)).attachedTo = some hostId)
    (hpl : (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hidx)).attachedToPlayer = none)
    (hfind : g.findObject? hostId = some host)
    (hbf : host.zone = .battlefield) :
    have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
    let o := g.objects[i]'hi
    applyPermanentTapPhaseEvent g (.phasedIn eo false) =
      g.setObjectAt i { o with
        status := { o.status with
          phasedOut := false
          phasedWith := none
          phasedOutController := none
          phasedOutEventIdx := none
          phasedOutUntilSourceLeaves := none
          phasedOutUntilPlaneswalk := false
          phasedOutPermanently := false } }
        hi rfl rfl := by
  have hbeq : (Zone.battlefield == Zone.battlefield) = true := rfl
  unfold applyPermanentTapPhaseEvent
  dsimp only
  split
  · rename_i i' h'
    have heq : i' = i := Option.some.inj (h'.symm.trans hidx)
    subst heq
    simp only [Bool.false_or, hatt, hpl, hfind, hbf, hbeq, ↓reduceIte,
      Bool.false_eq_true, Option.isNone_some, Bool.and_false, Bool.false_and]
  · rename_i h'
    exact nomatch (h'.symm.trans hidx)

/-- CR 702.26d, i: Explicit phased-out host corollary — because phasing does not change zones
(CR 702.26d), a directly phased-out Aura, Equipment, or Fortification whose host is still on
`.battlefield` and phased out (`host.status.phasedOut = true`) phases in **still attached**
(preserving `attachedTo`, `attachedEventIdx`, and `bestowed`); CR 704.5m / 704.5n / 702.103f
state-based actions then handle it after phase-in. -/
theorem applyPermanentTapPhaseEvent_phasedIn_direct_phasedOut_host (g : Game) (eo : EventObject)
    (i : Nat) (hidx : findEventObjectIdx? g eo.id = some i)
    (hostId : ObjectId) (host : GameObject)
    (hatt : (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hidx)).attachedTo = some hostId)
    (hpl : (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hidx)).attachedToPlayer = none)
    (hfind : g.findObject? hostId = some host)
    (hbf : host.zone = .battlefield)
    (_hpo : host.status.phasedOut = true) :
    have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
    let o := g.objects[i]'hi
    applyPermanentTapPhaseEvent g (.phasedIn eo false) =
      g.setObjectAt i { o with
        status := { o.status with
          phasedOut := false
          phasedWith := none
          phasedOutController := none
          phasedOutEventIdx := none
          phasedOutUntilSourceLeaves := none
          phasedOutUntilPlaneswalk := false
          phasedOutPermanently := false } }
        hi rfl rfl :=
  applyPermanentTapPhaseEvent_phasedIn_direct_battlefield_host g eo i hidx hostId host hatt hpl hfind hbf

/-- CR 702.26i: Direct phase-in (`indirectly = false`) when `o.attachedToPlayer = some pid` and
`pid` is no longer in the game (`g.stillInGame pid = false`) clears `attachedToPlayer`. -/
theorem applyPermanentTapPhaseEvent_phasedIn_direct_departed_player (g : Game) (eo : EventObject)
    (i : Nat) (hidx : findEventObjectIdx? g eo.id = some i)
    (pid : PlayerId)
    (hatt : (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hidx)).attachedTo = none)
    (hpl : (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hidx)).attachedToPlayer = some pid)
    (hdep : g.stillInGame pid = false) :
    have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
    let o := g.objects[i]'hi
    applyPermanentTapPhaseEvent g (.phasedIn eo false) =
      g.setObjectAt i { o with
        attachedTo := none
        attachedEventIdx := none
        attachedToPlayer := none
        status := { o.status with
          phasedOut := false
          phasedWith := none
          phasedOutController := none
          phasedOutEventIdx := none
          phasedOutUntilSourceLeaves := none
          phasedOutUntilPlaneswalk := false
          phasedOutPermanently := false
          bestowed := false } }
        hi rfl rfl := by
  unfold applyPermanentTapPhaseEvent
  dsimp only
  split
  · rename_i i' h'
    have heq : i' = i := Option.some.inj (h'.symm.trans hidx)
    subst heq
    simp only [Bool.false_or, hatt, hpl, hdep, Bool.false_eq_true, ↓reduceIte, Option.isNone_none,
      Bool.and_true]
    cases (g.objects[i']'(g.option_bind_findObjectIdx?_lt eo.id i' hidx)).status.bestowed <;> rfl
  · rename_i h'
    exact nomatch (h'.symm.trans hidx)

/-! ### 6b. CR 704.5m / CR 704.5n / CR 702.103f — Post-Phase-In SBAs for Phased-Out Hosts -/

/-- CR 702.26b, i / CR 704.5m / CR 702.103f: When an Aura `o` phases in attached to a host that
is still on `.battlefield` but phased out (`host.status.phasedOut = true`), `host.isOnBattlefield`
is `false`, so `sbaAuraAttachmentLegal` returns `false` for any default or battlefield-object
enchant restriction — causing CR 704.5m / 702.103f SBAs to classify `o` as illegally attached. -/
theorem sbaAuraAttachmentLegal_phasedOut_host_false (g : Game) (o host : GameObject)
    (hostId : ObjectId)
    (hatt : o.attachedTo = some hostId)
    (hfind : g.findObject? hostId = some host)
    (hpo : host.status.phasedOut = true)
    (hbfRestr : ∀ slot, g.effectiveEnchantRestriction? o = some slot →
      ∃ zs pred, slot.domain = .object zs pred ∧ (zs.zones.isEmpty || zs.zones.contains .battlefield) = true) :
    g.sbaAuraAttachmentLegal o = false := by
  have hnotbf : host.isOnBattlefield = false := by
    simp [GameObject.isOnBattlefield, hpo]
  unfold sbaAuraAttachmentLegal
  rw [hatt, Option.bind_some, hfind]
  unfold auraObjCanEnchant
  dsimp only
  cases hslot : g.effectiveEnchantRestriction? o with
  | none =>
    simp [hnotbf]
  | some slot =>
    obtain ⟨zs, pred, hdom, hzs⟩ := hbfRestr slot hslot
    dsimp only
    rw [hdom]
    simp [hzs, hnotbf]

/-- CR 702.26b, i / CR 704.5n: When an Equipment or Fortification `o` phases in attached to a
host that is still on `.battlefield` but phased out (`host.status.phasedOut = true`),
`host.isOnBattlefield` is `false`, so `sbaEquipOrFortAttachmentLegal` returns `false` — causing
CR 704.5n SBAs to classify `(o.id, hostId)` as illegally attached. -/
theorem sbaEquipOrFortAttachmentLegal_phasedOut_host_false (g : Game) (o host : GameObject)
    (isEquip isFort : Bool) (hostId : ObjectId)
    (hfind : g.findObject? hostId = some host)
    (hpo : host.status.phasedOut = true) :
    g.sbaEquipOrFortAttachmentLegal o isEquip isFort hostId = false := by
  have hnotbf : host.isOnBattlefield = false := by
    simp [GameObject.isOnBattlefield, hpo]
  unfold sbaEquipOrFortAttachmentLegal
  rw [hfind]
  simp [hnotbf]

/-- CR 702.103f / CR 704.5m / CR 704.5n: Recording `PermanentEvent.unattached` (as emitted by
CR 704.5m / 702.103f for an illegally attached bestowed Aura and by CR 704.5n for an illegally
attached Equipment or Fortification) clears `attachedTo`, `attachedEventIdx`, and
`Status.bestowed`. -/
theorem applyPermanentAttachEvent_unattached_clears_bestowed (g : Game) (eo : EventObject)
    (hostId : ObjectId) (evIdx? : Option Nat)
    (i : Nat) (hidx : findEventObjectIdx? g eo.id = some i) :
    have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
    let o := g.objects[i]'hi
    applyPermanentAttachEvent g (.unattached eo hostId) evIdx? =
      g.setObjectAt i { o with
        status := { o.status with bestowed := false }
        attachedTo := none
        attachedEventIdx := none }
        hi rfl rfl := by
  unfold applyPermanentAttachEvent
  dsimp only
  split
  · rename_i i' h'
    have heq : i' = i := Option.some.inj (h'.symm.trans hidx)
    subst heq
    cases hb : (g.objects[i']'(g.option_bind_findObjectIdx?_lt eo.id i' hidx)).status.bestowed
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hst : { (g.objects[i']'(g.option_bind_findObjectIdx?_lt eo.id i' hidx)).status with bestowed := false } =
          (g.objects[i']'(g.option_bind_findObjectIdx?_lt eo.id i' hidx)).status := by
        cases hs : (g.objects[i']'(g.option_bind_findObjectIdx?_lt eo.id i' hidx)).status
        simp_all
      rw [hst]
    · simp only [↓reduceIte]
  · rename_i h'
    exact nomatch (h'.symm.trans hidx)

/-- CR 702.26i, j / CR 704.5n: After an Equipment or Fortification `eq` phases in still attached
to a phased-out host `hostId`, `finishSbaSweep` at `.illegalAttachments` emits
`GameEvent.unattached` with `cause := .stateBased .illegalEquipmentOrFortification` (so unattach
triggers are NOT suppressed by CR 702.26j) and expires `whileAttached` effects. -/
theorem finishSbaSweep_illegalEquip_phasedOut_host_unattaches (g : Game)
    (preBf : Array GameObject) (eq : GameObject) (hostId : ObjectId)
    (hfind : g.findObject? eq.id = some eq)
    (hbf : eq.isOnBattlefield = true)
    (hatt : eq.attachedTo = some hostId)
    (hnotEnd :
      let g1 := g.record (GameEvent.unattached g.turnNumber (g.snapshot eq) hostId
        (cause := .stateBased .illegalEquipmentOrFortification))
      let g2 := g1.expireWhileAttachedEffects eq.id none
        (cause := some (.stateBased .illegalEquipmentOrFortification)) (preState? := some g)
      let g3 := g2.logMsg s!"{g2.name eq} becomes unattached (CR 704.5n)"
      g3.decideGameIfFinished = none) :
    let g1 := g.record (GameEvent.unattached g.turnNumber (g.snapshot eq) hostId
      (cause := .stateBased .illegalEquipmentOrFortification))
    let g2 := g1.expireWhileAttachedEffects eq.id none
      (cause := some (.stateBased .illegalEquipmentOrFortification)) (preState? := some g)
    let g3 := g2.logMsg s!"{g2.name eq} becomes unattached (CR 704.5n)"
    g.finishSbaSweep #[] preBf .illegalAttachments #[] #[] #[] #[] #[] #[(eq.id, hostId)] #[] #[] #[] =
      (g3, (true, false)) := by
  have h1 : (SbaSweepStage.illegalAttachments == .dyingCreatures) = false := rfl
  have h2 : (SbaSweepStage.illegalAttachments == .planeswalkersAndLegend) = false := rfl
  have hw : (SbaSweepStage.illegalAttachments == .worldRule) = false := rfl
  have h3 : (SbaSweepStage.illegalAttachments == .tokensOutside) = false := rfl
  have h4 : (SbaSweepStage.illegalAttachments == .copiesOutside) = false := rfl
  have h5 : (SbaSweepStage.illegalAttachments == .finalChapterSagas) = false := rfl
  have h6 : (SbaSweepStage.illegalAttachments == .illegalAttachments) = true := rfl
  have hid : (hostId == hostId) = true := by
    cases hostId with
    | mk r => exact Nat.beq_refl r
  unfold finishSbaSweep
  simp [h1, h2, hw, h3, h4, h5, h6, hfind, hbf, hatt, hid, hnotEnd]

/-- CR 702.26i / CR 702.103f / CR 704.5m: After a bestowed Aura `o` phases in still attached to a
phased-out host `hostId`, `finishSbaSweep` at `.illegalAttachments` handles it via the CR 702.103f
SBA path — emitting `GameEvent.unattached` with `cause := .stateBased .illegalAura` (which clears
`attachedTo` and `Status.bestowed`) rather than putting `o` into its owner's graveyard. -/
theorem finishSbaSweep_illegalBestowAura_phasedOut_host_unattaches (g : Game)
    (preBf : Array GameObject) (o : GameObject) (hostId : ObjectId) (m : SbaGraveyardMove)
    (hm : m.objectId = o.id)
    (hfind : g.findObject? o.id = some o)
    (hbf : o.isOnBattlefield = true)
    (hbest : o.status.bestowed = true)
    (hatt : o.attachedTo = some hostId)
    (hnotEnd :
      let g1 := g.record (GameEvent.unattached g.turnNumber (g.snapshot o) hostId
        (cause := .stateBased .illegalAura))
      let g2 := g1.expireWhileAttachedEffects o.id none
        (cause := some (.stateBased .illegalAura)) (preState? := some g)
      let g3 := g2.logMsg s!"{g2.name o} becomes unattached and is a creature again (CR 702.103f)"
      g3.decideGameIfFinished = none) :
    let g1 := g.record (GameEvent.unattached g.turnNumber (g.snapshot o) hostId
      (cause := .stateBased .illegalAura))
    let g2 := g1.expireWhileAttachedEffects o.id none
      (cause := some (.stateBased .illegalAura)) (preState? := some g)
    let g3 := g2.logMsg s!"{g2.name o} becomes unattached and is a creature again (CR 702.103f)"
    g.finishSbaSweep #[m] preBf .illegalAttachments #[] #[] #[] #[] #[] #[] #[] #[] #[] =
      (g3, (true, false)) := by
  have h1 : (SbaSweepStage.illegalAttachments == .dyingCreatures) = false := rfl
  have h2 : (SbaSweepStage.illegalAttachments == .planeswalkersAndLegend) = false := rfl
  have hw : (SbaSweepStage.illegalAttachments == .worldRule) = false := rfl
  have h3 : (SbaSweepStage.illegalAttachments == .tokensOutside) = false := rfl
  have h4 : (SbaSweepStage.illegalAttachments == .copiesOutside) = false := rfl
  have h5 : (SbaSweepStage.illegalAttachments == .finalChapterSagas) = false := rfl
  have h6 : (SbaSweepStage.illegalAttachments == .illegalAttachments) = true := rfl
  unfold finishSbaSweep
  simp [h1, h2, hw, h3, h4, h5, h6, hm, hfind, hbf, hbest, hatt, hnotEnd]

/-! ### 7. CR 702.26m / CR 500.11 / CR 614.10 — Skipping the Untap Step Skips Phasing -/

/-- CR 500.11 / 614.10 / 702.26m: An active `PlayerRule.skipStep st` continuous effect for
`g.activePlayer` causes `g.skipsStepByRule st = true`. -/
theorem skipsStepByRule_of_active_playerRule (g : Game) (st : Step)
    (eid : EffectId) (d : EffectDuration)
    (hmem : (eid, ContinuousEffectSpec.playerRule g.activePlayer (.skipStep st) d) ∈ g.activeEffects)
    (hact : g.durationActive d = true) :
    g.skipsStepByRule st = true := by
  unfold skipsStepByRule
  apply Bool.or_eq_true_iff.mpr
  right
  rw [Array.any_eq_true]
  obtain ⟨i, hi, heq⟩ := Array.mem_iff_getElem.mp hmem
  refine ⟨i, hi, ?_⟩
  rw [heq]
  have hp : (g.activePlayer == g.activePlayer) = true := by
    cases g.activePlayer with
    | mk idx => exact Nat.beq_refl idx
  have hst : (st == st) = true := by cases st <;> rfl
  simp [hp, hst, hact]

/-- CR 702.26m / 500.11 / 614.10: When `skipsStepByRule .untap = true`, stage 1 of the untap
step (`.beginStep .untap`) records `phaseBegan .beginning`, logs the skipped untap step, and
chains ZERO untap-step tasks — never running `.beginStepAfterPhaseBegan .untap`,
`.beginStepBody .untap` (`untapStepPhasing`), or `.untapStepAfterPhaseIn`
(`untapStepPermanents`), so the phasing event simply does not occur that turn. -/
theorem stepTurnMachineWith_beginStep_untap_skipped_eq (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hskip :
      ((g.clearProposalScopesFuel g.tasks.size).changes #[
        .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none]).skipsStepByRule .untap = true) :
    let g0 := (g.clearProposalScopesFuel g.tasks.size).changes #[
      .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none]
    let g1 := g0.recordPhaseBegan .beginning
    g.stepTurnMachineWith drain (.beginStep .untap) =
      if g1.over then g1
      else g1.logMsg s!"{g1.playerName g1.activePlayer} skips their untap step (CR 614.10 / 702.26m)" := by
  unfold stepTurnMachineWith
  have hne : (Step.untap == Step.beginningOfCombat) = false := rfl
  have heq : (Step.untap == Step.untap) = true := rfl
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hne, Bool.false_and, heq, hskip, Bool.and_true]

end Game
end Mtg.Engine
