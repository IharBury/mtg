import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.31 Horsemanship Rule Proofs (`Mtg.Engine.Proofs.RulesHorsemanship`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.31 (Horsemanship)** and its interactions with CR 101.2, CR 113.6,
CR 113.7a, CR 122.1b, CR 305.7, CR 506.3, CR 509.1b, CR 612.2 / 613.1c,
CR 613.1a,f, CR 702.178b, and CR 708.2a:

- **CR 702.31a** (evasion ability, AST / canonical name / `MechanicKeyword.ofName?`
  / `SimpleKeyword.ofName?` / `KeywordAbility.ofSimpleName?` / `KeywordTag`
  matching and `hasTag` equivalence / direct empty `KeywordAbility.expand` /
  zero expanded triggers / Layer-3 text-change invariance / `EventObject` &
  `viewHasKeywordWith` LKI consistency)
- **CR 702.31c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... (.mechanic .horsemanship) ≤ 1` preservation, and end-to-end
  Layer-6 `currentKeywords_horsemanship_count_le_one` /
  `currentKeywords_horsemanship_count` whenever the base card or LKI snapshot
  has at most one printed horsemanship instance)
- **CR 122.1b** (no keyword counter grants horsemanship:
  `CounterKind.grantedKeyword?_ne_horsemanship`,
  `keywordCounterAbilities_hasHorsemanship_false`, and
  `keywordCounterAbilities_horsemanship_count_zero`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a**
  (battlefield-only zone scope, `resolveProtectionKeywords` and
  `baseKeywordsWithCounters` characterizations for LKI snapshots, face-down
  permanents, and face-up permanents, `hasHorsemanship_lkiSnapshot`,
  `hasHorsemanship_lkiEventObjectAsGameObject`, `mkLayer6InitState`
  masked/face-up/count bounds, `applyLayer6Removal` / `applyLayer6Entry` /
  `finalizeLayer6State` / `evalLayer6Loop` / `runLayer6Entries` /
  `evalLayer6Aux` horsemanship semantics and `countSimple ≤ 1` preservation,
  `evalLayer6Fast` vs. `evalLayer6` agreement, and `Game.snapshot` consistency)
- **CR 702.31b, CR 506.3 & CR 509.1b** (combat blocking evasion in
  `Game.canBlock`: a creature with horsemanship can't be blocked by creatures
  without horsemanship, necessity `canBlock_horsemanship_requires_horsemanship`
  and `canBlock_horsemanship_requires_creature_and_horsemanship`, exact conjunct
  characterization `canBlock_horsemanship_clause_iff`, asymmetry showing a
  blocker's own horsemanship imposes no restriction when the attacker lacks
  horsemanship, and sufficiency `canBlock_horsemanship_clause_of_horsemanship_blocker`
  matching CR 702.31b sentence 2 that a creature with horsemanship can block a
  creature with or without horsemanship).
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.horsemanship` -/

private theorem simpleKeyword_beq_horsemanship_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.mechanic .horsemanship) = true ↔ sk = .mechanic .horsemanship :=
  simpleKeyword_beq_iff sk (.mechanic .horsemanship)

private theorem keyword_beq_horsemanship_iff (k : KeywordAbility) :
    (k == Keyword.horsemanship) = true ↔ k = Keyword.horsemanship :=
  keyword_beq_simple_iff k (.mechanic .horsemanship)

private theorem hasHorsemanship_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasHorsemanship ks = ks.toList.any (· == Keyword.horsemanship) :=
  KeywordAbility.hasSimple_eq_any_list ks (.mechanic .horsemanship)

private theorem hasHorsemanship_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasHorsemanship (a.push k) =
      (KeywordAbility.hasHorsemanship a || (k == Keyword.horsemanship)) :=
  KeywordAbility.hasSimple_push a k (.mechanic .horsemanship)

/-! ### 1. CR 702.31a — Evasion Ability AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer 3 -/

namespace MechanicKeyword

/-- CR 702.31a: Canonical Oracle text name of `MechanicKeyword.horsemanship`. -/
theorem horsemanship_oracleName : MechanicKeyword.horsemanship.oracleName = "horsemanship" := rfl

/-- CR 702.31a: `MechanicKeyword.horsemanship` belongs to `MechanicKeyword.all`. -/
theorem horsemanship_mem_all : MechanicKeyword.horsemanship ∈ MechanicKeyword.all :=
  MechanicKeyword.mem_all .horsemanship

/-- CR 702.31a: `MechanicKeyword.ofName?` parses `"horsemanship"` to `some .horsemanship`. -/
theorem horsemanship_ofName? : MechanicKeyword.ofName? "horsemanship" = some .horsemanship := rfl

/-- CR 702.31c: Multiple instances of horsemanship on the same creature are redundant
(`MechanicKeyword.isCumulative = false`). -/
theorem horsemanship_not_cumulative : MechanicKeyword.horsemanship.isCumulative = false := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.31a: Canonical Oracle text name of `SimpleKeyword.mechanic .horsemanship`. -/
theorem horsemanship_oracleName :
    (SimpleKeyword.mechanic .horsemanship).oracleName = "horsemanship" := rfl

/-- CR 702.31a: `SimpleKeyword.mechanic .horsemanship` belongs to `SimpleKeyword.all`. -/
theorem horsemanship_mem_all : SimpleKeyword.mechanic .horsemanship ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all (.mechanic .horsemanship)

/-- CR 702.31a: `SimpleKeyword.ofName?` parses `"horsemanship"` to
`some (.mechanic .horsemanship)`. -/
theorem horsemanship_ofName? :
    SimpleKeyword.ofName? "horsemanship" = some (.mechanic .horsemanship) := by
  unfold SimpleKeyword.ofName?
  have htr : "horsemanship".trimAscii.copy = "horsemanship" :=
    trimAscii_copy_eq_self_of_no_ws "horsemanship" (by decide)
  have hlow : "horsemanship".map Char.toLower = "horsemanship" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.31a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Horsemanship"` to
`some (.mechanic .horsemanship)`. -/
theorem horsemanship_ofName?_title :
    SimpleKeyword.ofName? "Horsemanship" = some (.mechanic .horsemanship) := by
  unfold SimpleKeyword.ofName?
  have htr : "Horsemanship".trimAscii.copy = "Horsemanship" :=
    trimAscii_copy_eq_self_of_no_ws "Horsemanship" (by decide)
  have hlow : "Horsemanship".map Char.toLower = "horsemanship" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.31c: Multiple instances of horsemanship on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem horsemanship_not_cumulative :
    (SimpleKeyword.mechanic .horsemanship).isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.31a: Layer-3 text-changing effects leave `Keyword.horsemanship`
unchanged. -/
theorem applyTextChanges_horsemanship (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.horsemanship = Keyword.horsemanship :=
  applyTextChanges_simple (.mechanic .horsemanship) tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.31a: `KeywordAbility.ofSimpleName?` parses `"horsemanship"` to
`some Keyword.horsemanship`. -/
theorem ofSimpleName?_horsemanship :
    KeywordAbility.ofSimpleName? "horsemanship" = some Keyword.horsemanship := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "horsemanship".trimAscii.copy = "horsemanship" :=
    trimAscii_copy_eq_self_of_no_ws "horsemanship" (by decide)
  have hlow : "horsemanship".map Char.toLower = "horsemanship" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.horsemanship_ofName?]
  rfl

/-- CR 702.31a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Horsemanship"` to
`some Keyword.horsemanship`. -/
theorem ofSimpleName?_horsemanship_title :
    KeywordAbility.ofSimpleName? "Horsemanship" = some Keyword.horsemanship := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Horsemanship".trimAscii.copy = "Horsemanship" :=
    trimAscii_copy_eq_self_of_no_ws "Horsemanship" (by decide)
  have hlow : "Horsemanship".map Char.toLower = "horsemanship" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.horsemanship_ofName?]
  rfl

/-- CR 702.31a: `Keyword.horsemanship` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .horsemanship`. -/
theorem matchesTag_horsemanship_simple_iff (sk : SimpleKeyword) :
    Keyword.horsemanship.matchesTag (.simple sk) = true ↔ sk = .mechanic .horsemanship :=
  matchesTag_simple_simple_iff (.mechanic .horsemanship) sk

/-- CR 702.31a: `Keyword.horsemanship` never matches any parameterized keyword tag. -/
theorem matchesTag_horsemanship_param (pt : ParamKeywordTag) :
    Keyword.horsemanship.matchesTag (.param pt) = false :=
  matchesTag_simple_param (.mechanic .horsemanship) (by decide) pt

/-- CR 702.31a: A keyword `kw` matches the horsemanship tag `.simple (.mechanic .horsemanship)` if
and only if `kw = Keyword.horsemanship`. -/
theorem matchesTag_eq_simple_horsemanship_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .horsemanship)) = true ↔ kw = Keyword.horsemanship := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .horsemanship) = true ↔
      KeywordAbility.simple sk = Keyword.horsemanship
    rw [simpleKeyword_beq_horsemanship_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.31a: `KeywordAbility.hasTag ks (.simple (.mechanic .horsemanship))` agrees with
`KeywordAbility.hasHorsemanship ks`. -/
theorem hasTag_horsemanship_eq_hasHorsemanship (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .horsemanship)) =
      KeywordAbility.hasHorsemanship ks := by
  unfold KeywordAbility.hasTag
  rw [← Array.any_toList, hasHorsemanship_eq_any_list]
  have hfn : (fun k : KeywordAbility => k.matchesTag (.simple (.mechanic .horsemanship))) =
      (fun k : KeywordAbility => k == Keyword.horsemanship) := by
    funext k
    exact Bool.eq_iff_iff.mpr
      ((matchesTag_eq_simple_horsemanship_iff k).trans (keyword_beq_horsemanship_iff k).symm)
  exact congrArg (List.any ks.toList) hfn

/-- CR 702.31a: Horsemanship is a direct evasion ability with an empty `KeywordAbility.expand` (no
expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_horsemanship_empty :
    KeywordAbility.expand Keyword.horsemanship = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.31a: Layer-3 text-changing effects neither add nor remove horsemanship
from any keyword array. -/
theorem hasHorsemanship_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasHorsemanship (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasHorsemanship ks :=
  hasSimple_applyTextChanges (.mechanic .horsemanship) tcs ks

/-- CR 612.2 / 613.1c / 702.31a: Layer-3 text-changing effects preserve the exact number of
horsemanship instances in any keyword array. -/
theorem countSimple_applyTextChanges_horsemanship (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) (.mechanic .horsemanship) =
      KeywordAbility.countSimple ks (.mechanic .horsemanship) :=
  countSimple_applyTextChanges (.mechanic .horsemanship) tcs ks

/-! ### 2. CR 702.31c — Redundancy & Deduplication of Multiple Horsemanship Instances -/

/-- CR 702.31c: Multiple instances of horsemanship on the same creature are redundant. -/
theorem horsemanship_not_cumulative : Keyword.horsemanship.isCumulative = false := rfl

/-- `KeywordAbility.hasHorsemanship ks = true` if and only if `Keyword.horsemanship ∈ ks`. -/
theorem hasHorsemanship_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasHorsemanship ks = true ↔ Keyword.horsemanship ∈ ks :=
  hasSimple_iff_mem (.mechanic .horsemanship) ks

/-- `0 < KeywordAbility.countSimple ks (.mechanic .horsemanship)` if and only if
`KeywordAbility.hasHorsemanship ks = true`. -/
theorem countSimple_horsemanship_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks (.mechanic .horsemanship) ↔
      KeywordAbility.hasHorsemanship ks = true :=
  countSimple_pos_iff (.mechanic .horsemanship) ks

/-- CR 702.31c: Adding `Keyword.horsemanship` to a keyword array that already has horsemanship is a
no-op. -/
theorem add_horsemanship_of_hasHorsemanship {ks : Array KeywordAbility}
    (h : KeywordAbility.hasHorsemanship ks = true) :
    KeywordAbility.add ks Keyword.horsemanship = ks :=
  add_simple_of_hasSimple (.mechanic .horsemanship) rfl h

/-- Adding `Keyword.horsemanship` guarantees `hasHorsemanship = true`. -/
theorem add_horsemanship_hasHorsemanship (ks : Array KeywordAbility) :
    KeywordAbility.hasHorsemanship (KeywordAbility.add ks Keyword.horsemanship) = true :=
  add_simple_hasSimple (.mechanic .horsemanship) rfl ks

/-- CR 702.31c: Adding `Keyword.horsemanship` twice is identical to adding it once. -/
theorem add_horsemanship_twice (ks : Array KeywordAbility) :
    KeywordAbility.add (KeywordAbility.add ks Keyword.horsemanship) Keyword.horsemanship =
      KeywordAbility.add ks Keyword.horsemanship :=
  add_horsemanship_of_hasHorsemanship (add_horsemanship_hasHorsemanship ks)

/-- Adding any keyword `k` yields `hasHorsemanship = true` iff `ks` already had horsemanship or
`k = Keyword.horsemanship`. -/
theorem add_hasHorsemanship_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasHorsemanship (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasHorsemanship ks = true ∨ k = Keyword.horsemanship :=
  add_hasSimple_iff (.mechanic .horsemanship) ks k

/-- CR 702.31c: Merging two horsemanship instances deduplicates to a single instance. -/
theorem merge_horsemanship_dup :
    KeywordAbility.merge #[Keyword.horsemanship] #[Keyword.horsemanship] =
      #[Keyword.horsemanship] :=
  merge_simple_dup (.mechanic .horsemanship) rfl

/-- CR 702.31c: Merging `#[Keyword.horsemanship]` into an array that already has horsemanship is a
no-op. -/
theorem merge_horsemanship_of_hasHorsemanship {ks : Array KeywordAbility}
    (h : KeywordAbility.hasHorsemanship ks = true) :
    KeywordAbility.merge ks #[Keyword.horsemanship] = ks :=
  merge_simple_of_hasSimple (.mechanic .horsemanship) rfl h

/-- Merging two keyword arrays has horsemanship iff either input array has horsemanship. -/
theorem merge_hasHorsemanship_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasHorsemanship (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasHorsemanship a = true ∨ KeywordAbility.hasHorsemanship b = true :=
  merge_hasSimple_iff (.mechanic .horsemanship) a b

/-- CR 702.31c: Adding `Keyword.horsemanship` to an array with at most one horsemanship instance
produces exactly one horsemanship instance (never two). -/
theorem countSimple_add_horsemanship_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.horsemanship)
      (.mechanic .horsemanship) = 1 :=
  countSimple_add_simple_of_le_one (.mechanic .horsemanship) rfl hle

/-- CR 702.31c: Adding any keyword `k` to an array with at most one horsemanship instance preserves
`countSimple ... (.mechanic .horsemanship) ≤ 1`. -/
theorem countSimple_add_horsemanship_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) (.mechanic .horsemanship) ≤ 1 :=
  countSimple_add_le_one (.mechanic .horsemanship) rfl ks k hle

/-- CR 702.31c: Merging any keyword array `b` (even containing repeated horsemanship entries) into
an array `a` with at most one horsemanship instance never exceeds one horsemanship instance. -/
theorem countSimple_merge_horsemanship_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) (.mechanic .horsemanship) ≤ 1 :=
  countSimple_merge_le_one (.mechanic .horsemanship) rfl a b hle

/-- `KeywordAbility.mergeAll kss` has horsemanship iff some input array in `kss` has
horsemanship. -/
theorem mergeAll_hasHorsemanship_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasHorsemanship (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasHorsemanship ks = true :=
  mergeAll_hasSimple_iff (.mechanic .horsemanship) kss

/-- CR 702.31c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.horsemanship` instance, regardless of how many horsemanship entries appear across
`kss`. -/
theorem countSimple_mergeAll_horsemanship_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) (.mechanic .horsemanship) ≤ 1 :=
  countSimple_mergeAll_le_one (.mechanic .horsemanship) rfl kss

end KeywordAbility

/-! ### 3. CR 113.7a — LKI `EventObject` Consistency & `viewHasKeywordWith` -/

namespace EventObject

/-- CR 113.7a / 702.31a: `EventObject.hasSimpleKeyword o (.mechanic .horsemanship)` agrees with
`KeywordAbility.hasHorsemanship o.keywords`. -/
theorem hasSimpleKeyword_horsemanship_eq_hasHorsemanship (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .horsemanship) = KeywordAbility.hasHorsemanship o.keywords := rfl

/-- CR 113.7a / 702.31a: `o.hasSimpleKeyword (.mechanic .horsemanship) = true` iff
`Keyword.horsemanship ∈ o.keywords`. -/
theorem hasSimpleKeyword_horsemanship_iff_mem (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .horsemanship) = true ↔ Keyword.horsemanship ∈ o.keywords :=
  KeywordAbility.hasHorsemanship_iff_mem o.keywords

/-- CR 113.7a / 702.31a: Reconstructing a `CardDef` from an `EventObject` with `printed = none`
preserves horsemanship (neither changeling merging nor toxic injection adds or removes
horsemanship). -/
theorem hasSimpleKeyword_horsemanship_toCardDef_none (o : EventObject) (hpr : o.printed = none) :
    o.toCardDef.hasSimpleKeyword (.mechanic .horsemanship) =
      o.hasSimpleKeyword (.mechanic .horsemanship) := by
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasHorsemanship (if cond then kws.push (.toxic o.toxic) else kws) =
        KeywordAbility.hasHorsemanship kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasHorsemanship_push]
      change (KeywordAbility.hasHorsemanship kws || false) = KeywordAbility.hasHorsemanship kws
      exact Bool.or_false _
  have hch : KeywordAbility.hasHorsemanship
      (if o.changeling = true then KeywordAbility.merge o.keywords #[Keyword.changeling]
       else o.keywords) = KeywordAbility.hasHorsemanship o.keywords := by
    cases o.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasHorsemanship_iff]
      have hne : KeywordAbility.hasHorsemanship #[Keyword.changeling] = false := by
        rw [hasHorsemanship_eq_any_list]; rfl
      simp [hne]
  change KeywordAbility.hasHorsemanship o.toCardDef.keywords =
    KeywordAbility.hasHorsemanship o.keywords
  unfold EventObject.toCardDef
  simp only [hpr]
  rw [htoxic, hch]

/-- CR 113.7a / 702.31a: Reconstructing a `CardDef` from an `EventObject` with `printed = some c`
yields `c.hasSimpleKeyword (.mechanic .horsemanship)`. -/
theorem hasSimpleKeyword_horsemanship_toCardDef_some (o : EventObject) (c : CardDef)
    (hpr : o.printed = some c) :
    o.toCardDef.hasSimpleKeyword (.mechanic .horsemanship) =
      c.hasSimpleKeyword (.mechanic .horsemanship) := by
  unfold EventObject.toCardDef
  simp [hpr]

end EventObject

/-! ### 4. CR 122.1b — No Horsemanship Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grants `Keyword.horsemanship`. -/
theorem grantedKeyword?_ne_horsemanship (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.horsemanship :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.horsemanship rfl

end CounterKind

namespace EvalExpr

/-- CR 113.7a / 702.31a: Evaluating an `ObjectPred.hasKeyword` horsemanship test against any LKI
`EventObject` view agrees with `KeywordAbility.hasHorsemanship eo.keywords`. -/
theorem viewHasKeywordWith_lki_horsemanship (ops : CharacteristicOps) (g : Game)
    (eo : EventObject) :
    viewHasKeywordWith ops g (.lki eo) (.simple (.mechanic .horsemanship)) =
      KeywordAbility.hasHorsemanship eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_horsemanship_eq_hasHorsemanship]
  cases KeywordAbility.hasHorsemanship eo.keywords <;> rfl

/-- CR 113.7a / 702.31a: Evaluating an `ObjectPred.hasKeyword` horsemanship test against any live
LKI-snapshot `GameObject` view (`o.isLkiSnapshot = true`) agrees with
`KeywordAbility.hasHorsemanship o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_horsemanship (ops : CharacteristicOps) (g : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops g (.live o) (.simple (.mechanic .horsemanship)) =
      KeywordAbility.hasHorsemanship o.printed.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  simp only [hlki, ↓reduceIte]
  unfold Game.staticLkiHasKeyword
  rw [KeywordAbility.hasTag_horsemanship_eq_hasHorsemanship]
  cases KeywordAbility.hasHorsemanship o.printed.keywords <;> rfl

end EvalExpr

namespace Game

/-- CR 113.7a / 702.31a: `staticLkiHasKeyword` for the horsemanship tag agrees with
`KeywordAbility.hasHorsemanship` on the LKI snapshot's frozen keywords. -/
theorem staticLkiHasKeyword_horsemanship (o : GameObject) :
    staticLkiHasKeyword o (.simple (.mechanic .horsemanship)) =
      KeywordAbility.hasHorsemanship o.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_horsemanship_eq_hasHorsemanship]
  cases KeywordAbility.hasHorsemanship o.printed.keywords <;> rfl

/-- CR 122.1b / 702.31a: Keyword counters on `o` never grant `Keyword.horsemanship`. -/
theorem keywordCounterAbilities_hasHorsemanship_false (o : GameObject) :
    KeywordAbility.hasHorsemanship (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .horsemanship)
    CounterKind.grantedKeyword?_ne_horsemanship o

/-- CR 122.1b / 702.31c: `keywordCounterAbilities o` always contains zero `Keyword.horsemanship`
instances. -/
theorem keywordCounterAbilities_horsemanship_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) (.mechanic .horsemanship) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .horsemanship)
    CounterKind.grantedKeyword?_ne_horsemanship o

/-! ### 5. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a — Zone Scope, LKI, Face-Down, Snapshot & Layer 6 -/

/-- CR 113.6 / 702.31a / 702.178b: Horsemanship functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_horsemanship (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.horsemanship = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.31a: Any multiplicity of `Keyword.horsemanship` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_horsemanship_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.horsemanship) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple (.mechanic .horsemanship)) rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.horsemanship`. -/
theorem resolveProtectionKeywords_hasHorsemanship (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasHorsemanship (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasHorsemanship ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .horsemanship) src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.horsemanship`. -/
theorem resolveProtectionKeywords_countSimple_horsemanship (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?)
      (.mechanic .horsemanship) =
      KeywordAbility.countSimple ks (.mechanic .horsemanship) :=
  resolveProtectionKeywords_countSimple (.mechanic .horsemanship) src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.31a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the snapshot's
recorded horsemanship status. -/
theorem baseKeywordsWithCounters_lki_hasHorsemanship (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasHorsemanship (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasHorsemanship o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .horsemanship) g o hlki

/-- CR 708.2a / 122.1b / 702.31a: A face-down masked non-LKI object has no horsemanship in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants
horsemanship). -/
theorem baseKeywordsWithCounters_faceDown_hasHorsemanship (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasHorsemanship (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .horsemanship)
    CounterKind.grantedKeyword?_ne_horsemanship g o hlki hfd

/-- CR 613.1a / 613.1c / 122.1b / 702.31a: A face-up non-LKI object has horsemanship in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has horsemanship (regardless of
Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasHorsemanship (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasHorsemanship (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasHorsemanship (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .horsemanship)
    CounterKind.grantedKeyword?_ne_horsemanship g o hlki hfd

/-- CR 113.7a / 702.31a: On an LKI snapshot, `Game.hasHorsemanship` evaluates directly to
`KeywordAbility.hasHorsemanship o.printed.keywords`. -/
theorem hasHorsemanship_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasHorsemanship o = KeywordAbility.hasHorsemanship o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .horsemanship) g o hlki

/-- CR 113.7a / 702.31a: Reconstructing an `EventObject` snapshot via
`lkiEventObjectAsGameObject` preserves horsemanship in `Game.hasHorsemanship`. -/
theorem hasHorsemanship_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasHorsemanship (lkiEventObjectAsGameObject eo prepared) =
      eo.hasSimpleKeyword (.mechanic .horsemanship) := by
  rw [hasHorsemanship_lkiSnapshot g (lkiEventObjectAsGameObject eo prepared) rfl]
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasHorsemanship (if cond then kws.push (.toxic eo.toxic) else kws) =
        KeywordAbility.hasHorsemanship kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasHorsemanship_push]
      change (KeywordAbility.hasHorsemanship kws || false) = KeywordAbility.hasHorsemanship kws
      exact Bool.or_false _
  have hch : KeywordAbility.hasHorsemanship
      (if eo.changeling = true then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = KeywordAbility.hasHorsemanship eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasHorsemanship_iff]
      have hne : KeywordAbility.hasHorsemanship #[Keyword.changeling] = false := by
        rw [hasHorsemanship_eq_any_list]; rfl
      simp [hne]
  change KeywordAbility.hasHorsemanship (lkiEventObjectAsGameObject eo prepared).printed.keywords =
    KeywordAbility.hasHorsemanship eo.keywords
  unfold lkiEventObjectAsGameObject
  dsimp only
  rw [htoxic, hch]

/-- CR 613.1f / 702.31a: `"loses all abilities"` (`AbilityRemoval.all`) removes horsemanship. -/
theorem applyLayer6Removal_all_hasHorsemanship (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasHorsemanship (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .horsemanship) trackKw isOnBf st

/-- CR 613.1f / 702.31a: `"loses indestructible"` leaves horsemanship untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasHorsemanship (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasHorsemanship
      (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasHorsemanship st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .horsemanship) (by decide) trackKw isOnBf st

/-- CR 613.1f / 702.31a: `"loses [keywords]"` removes horsemanship when
`Keyword.horsemanship ∈ ks`. -/
theorem applyLayer6Removal_loseHorsemanship_hasHorsemanship (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.horsemanship ∈ ks) :
    KeywordAbility.hasHorsemanship
      (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .horsemanship) isOnBf ks st hmem

/-- CR 613.1f / 702.31a: `"loses [keywords]"` leaves horsemanship untouched when
`Keyword.horsemanship ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_horsemanship (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.horsemanship ∉ ks) :
    KeywordAbility.hasHorsemanship
      (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasHorsemanship st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .horsemanship) trackKw isOnBf ks st hnot

/-- CR 613.1f / 702.31c: Layer-6 ability removals never increase the count of horsemanship
instances. -/
theorem applyLayer6Removal_countSimple_horsemanship_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw
      (.mechanic .horsemanship) ≤
      KeywordAbility.countSimple st.kw (.mechanic .horsemanship) :=
  applyLayer6Removal_countSimple_le (.mechanic .horsemanship) trackKw isOnBf rem st

/-- CR 613.1f / 702.31a: Any Layer-6 entry whose `addKw` contains horsemanship grants horsemanship
to the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasHorsemanship_of_addHorsemanship (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasHorsemanship e.addKw = true) :
    KeywordAbility.hasHorsemanship (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .horsemanship) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.31c: Applying any Layer-6 entry preserves the single-instance horsemanship
bound `countSimple ... (.mechanic .horsemanship) ≤ 1`. -/
theorem applyLayer6Entry_countSimple_horsemanship_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw
      (.mechanic .horsemanship) ≤ 1 :=
  applyLayer6Entry_countSimple_le_one (.mechanic .horsemanship) rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f / 702.31a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasHorsemanship`. -/
theorem evalLayer6Fast_hasHorsemanship_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasHorsemanship (g.evalLayer6Fast o).kw =
      KeywordAbility.hasHorsemanship (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasHorsemanship (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed horsemanship. -/
theorem mkLayer6InitState_masked_hasHorsemanship (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasHorsemanship
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .horsemanship) mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 702.31a: For any unmasked, unstripped object, `mkLayer6InitState` preserves
`KeywordAbility.hasHorsemanship bc.keywords` when tracking keywords (`trackKw = true`),
regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasHorsemanship (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasHorsemanship
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasHorsemanship bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasHorsemanship]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasHorsemanship_applyTextChanges]

/-- CR 613.1f / 702.31c: `mkLayer6InitState` produces at most as many horsemanship instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_horsemanship_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw (.mechanic .horsemanship) ≤
      KeywordAbility.countSimple bc.keywords (.mechanic .horsemanship) :=
  mkLayer6InitState_countSimple_le (.mechanic .horsemanship) mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 101.2 / 613.1f / 702.31c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of horsemanship instances. -/
theorem finalizeLayer6State_countSimple_horsemanship_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      (.mechanic .horsemanship) ≤
      KeywordAbility.countSimple st.kw (.mechanic .horsemanship) :=
  finalizeLayer6State_countSimple_le (.mechanic .horsemanship) g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.31c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... (.mechanic .horsemanship) ≤ 1` across arbitrary numbers of grants,
counters, and removals. -/
theorem evalLayer6Loop_countSimple_horsemanship_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      (.mechanic .horsemanship) ≤ 1 :=
  evalLayer6Loop_countSimple_le_one (.mechanic .horsemanship) rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur hle

/-- CR 613.1f / 702.31c: `runLayer6Entries` preserves
`countSimple ... (.mechanic .horsemanship) ≤ 1` whenever `initState` has at most one horsemanship
instance and `finalize` does not increase horsemanship count. -/
theorem runLayer6Entries_countSimple_horsemanship_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw (.mechanic .horsemanship) ≤
      KeywordAbility.countSimple s.kw (.mechanic .horsemanship))
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw (.mechanic .horsemanship) ≤ 1 :=
  runLayer6Entries_countSimple_le_one (.mechanic .horsemanship) rfl needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.31c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
horsemanship instance on any object whose base card (or LKI snapshot) has at most one printed
horsemanship instance (`hle`), regardless of Auras, Equipment, static abilities, or continuous
effects in `g`. -/
theorem evalLayer6Aux_countSimple_horsemanship_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      (.mechanic .horsemanship) ≤ 1 :=
  evalLayer6Aux_countSimple_le_one (.mechanic .horsemanship) rfl g needStaticsTs mode fuel o hle

/-- CR 702.31c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.horsemanship`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed horsemanship instance
(`hle`). -/
theorem evalLayer6Fast_horsemanship_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw (.mechanic .horsemanship) ≤ 1 :=
  evalLayer6Fast_countSimple_le_one (.mechanic .horsemanship) rfl g o hle

/-- CR 702.31c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.horsemanship` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed horsemanship instance
(`hle`). -/
theorem evalLayer6_horsemanship_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw (.mechanic .horsemanship) ≤ 1 :=
  evalLayer6_countSimple_le_one (.mechanic .horsemanship) rfl g o hle

/-- CR 702.31c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.horsemanship`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed horsemanship instance
(`hle`). -/
theorem currentKeywords_horsemanship_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .horsemanship) ≤ 1 :=
  currentKeywords_countSimple_le_one (.mechanic .horsemanship) rfl g o hle

/-- CR 702.31c / 613.1f: Exact horsemanship-instance count in `Game.currentKeywords g o` (`1` if
`g.hasHorsemanship o = true` and `0` if `g.hasHorsemanship o = false`) whenever `o`'s base card
(or LKI snapshot) has at most one printed horsemanship instance (`hle`). -/
theorem currentKeywords_horsemanship_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .horsemanship) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .horsemanship) =
      if g.hasHorsemanship o then 1 else 0 :=
  currentKeywords_countSimple (.mechanic .horsemanship) rfl g o hle

/-- CR 113.7a / 613.1f / 702.31a: `Game.snapshot g o` records the exact Layer-6 horsemanship status
of `o` from `g.evalLayer6Fast o`. -/
theorem snapshot_hasHorsemanship_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword (.mechanic .horsemanship) =
      KeywordAbility.hasHorsemanship (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.31a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on `EventObject.hasSimpleKeyword (.mechanic .horsemanship)`. -/
theorem snapshot_hasHorsemanship_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword (.mechanic .horsemanship) =
      KeywordAbility.hasHorsemanship (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasHorsemanship_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.31a: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` yields the exact Layer-6 horsemanship status from
`g.evalLayer6 o`. -/
theorem hasHorsemanship_lkiEventObjectAsGameObject_snapshot (g : Game) (o : GameObject)
    (prepared : Option Bool := none) :
    g.hasHorsemanship (lkiEventObjectAsGameObject (g.snapshot o) prepared) =
      KeywordAbility.hasHorsemanship (g.evalLayer6 o).kw :=
  (hasHorsemanship_lkiEventObjectAsGameObject g (g.snapshot o) prepared).trans
    (snapshot_hasHorsemanship_eq_evalLayer6 g o)

/-! ### 6. CR 702.31b, CR 506.3 & CR 509.1b — Combat Blocking Evasion (`Game.canBlock`) -/

/-- CR 702.31b / 509.1b: A creature with horsemanship can't be blocked by a creature without
horsemanship. -/
theorem canBlock_false_of_horsemanship_without (g : Game) (blocker attacker : GameObject)
    (hatk : g.hasHorsemanship attacker = true)
    (hblk : g.hasHorsemanship blocker = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hatk, hblk]

/-- CR 702.31b / 509.1b (necessity): Every legal blocker of an attacking creature with horsemanship
under `Game.canBlock` must have horsemanship. -/
theorem canBlock_horsemanship_requires_horsemanship (g : Game) (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasHorsemanship attacker = true) :
    g.hasHorsemanship blocker = true := by
  cases hblk : g.hasHorsemanship blocker with
  | true => rfl
  | false =>
    exact absurd
      ((canBlock_false_of_horsemanship_without g blocker attacker hatk hblk) ▸ h)
      Bool.noConfusion

/-- CR 506.3 / 509.1b / 702.31b (full necessity): Every legal blocker of an attacking creature with
horsemanship under `Game.canBlock` is a creature (CR 506.3) with horsemanship
(CR 702.31b / 509.1b). (Other `Game.canBlock` checks — such as battlefield presence, defending-team
control, untapped/unblocked status, and other evasion/blocking restrictions — still apply.) -/
theorem canBlock_horsemanship_requires_creature_and_horsemanship (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasHorsemanship attacker = true) :
    g.isCreature blocker = true ∧ g.hasHorsemanship blocker = true := by
  have hcr : g.isCreature blocker = true := by
    cases hcb : g.isCreature blocker with
    | true => rfl
    | false =>
      have hfalse : g.canBlock blocker attacker = false := by
        unfold canBlock
        simp [hcb]
      exact absurd (hfalse ▸ h) Bool.noConfusion
  exact ⟨hcr, canBlock_horsemanship_requires_horsemanship g blocker attacker h hatk⟩

/-- CR 702.31b (exact conjunct characterization): The horsemanship evasion conjunct in
`Game.canBlock` holds if and only if whenever `attacker` has horsemanship, `blocker` has
horsemanship. (This characterizes only the CR 702.31b horsemanship evasion conjunct; other
`Game.canBlock` checks and blocking restrictions/evasions still apply.) -/
theorem canBlock_horsemanship_clause_iff (g : Game) (blocker attacker : GameObject) :
    (!g.hasHorsemanship attacker || g.hasHorsemanship blocker) = true ↔
      (g.hasHorsemanship attacker = true → g.hasHorsemanship blocker = true) := by
  cases g.hasHorsemanship attacker <;>
    cases g.hasHorsemanship blocker <;>
    decide

/-- CR 702.31b (vacuous case / asymmetry): Unlike shadow (CR 702.28b), horsemanship is
one-directional — when `attacker` does not have horsemanship, the CR 702.31b horsemanship evasion
conjunct in `Game.canBlock` holds vacuously regardless of whether `blocker` has horsemanship (so a
blocker's own horsemanship imposes no restriction in this conjunct). (Other `Game.canBlock` checks
and blocking restrictions/evasions still apply.) -/
theorem canBlock_horsemanship_clause_of_no_attacker_horsemanship (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasHorsemanship attacker = false) :
    (!g.hasHorsemanship attacker || g.hasHorsemanship blocker) = true := by
  simp [hatk]

/-- CR 702.31b (second sentence — "A creature with horsemanship can block a creature with or
without horsemanship"): Any blocker with horsemanship satisfies the horsemanship evasion conjunct
in `Game.canBlock` regardless of whether `attacker` has horsemanship. (Other `Game.canBlock` checks
and blocking restrictions/evasions — such as flying, shadow, fear, intimidate, skulk, landwalk, and
protection — still apply.) -/
theorem canBlock_horsemanship_clause_of_horsemanship_blocker (g : Game)
    (blocker attacker : GameObject)
    (hblk : g.hasHorsemanship blocker = true) :
    (!g.hasHorsemanship attacker || g.hasHorsemanship blocker) = true := by
  simp [hblk]

end Game
end Mtg.Engine
