import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesCountedKeywordLayer6

/-!
# CR 702.64 Absorb AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesAbsorbLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.64 (Absorb)** (`Card/AstTransform.lean` + `Game/Layers/Snapshot.lean` +
`Proofs/RulesCountedKeywordLayer6.lean`, completely off `Mtg.Engine.Game`, `Mtg.Engine.OracleParser`,
and `Mtg.Engine.CardPrint`). Generic cumulative `CountedKeyword` Layer-6 lemmas delegate to
`Mtg.Engine.Proofs.RulesCountedKeywordLayer6` and transfer directly onto the production
`KeywordAbility.hasAbsorb`, `KeywordAbility.absorbValues`, `Game.hasAbsorb`, and
`Game.absorbValues` definitions:

- **CR 702.64a / CR 113.6 / CR 612.1 / CR 612.2 / CR 613.1c / CR 615.10** (AST /
  `CountedKeyword.absorb` & `ParamKeywordTag.counted .absorb` metadata and parsing /
  `KeywordTag` matching & `hasTag` equivalence / pure `AstTransform` invariance /
  `KeywordAbility.expand` producing the sole CR 702.64a static damage-prevention ability
  `absorbStaticAbility n = .replacement none (.preventDamage .self (some (.const (Int.ofNat n))))`
  with zero triggered, activated, special-action, additional-cost, alternative-cost, or
  spell-instruction components, exact `absorbStaticAbility_injective` /
  `absorbStaticAbilityVal?` round-trip, and Layer-3 text-change invariance of
  `KeywordAbility.counted .absorb n` across arbitrary color/land/subtype text changes)
- **CR 702.64c / CR 113.2c** (cumulative keyword multiplicity across identical and distinct
  values, including `Absorb 0`, `add`/`merge`/`mergeAll`/`expandAll` preservation, and zero
  triggered abilities in `expandedKeywordTriggers`)
- **CR 122.1b** (absence of absorb keyword counters)
- **CR 101.2 / CR 113.6 / CR 113.7a / CR 305.7 / CR 613.1a,c,f / CR 708.2a**
  (battlefield-only zone scope in `keywordFunctionsInZone` per CR 113.6 / CR 702.64a,
  `expandedKeywordTriggers` invariance under Absorb additions, `resolveProtectionKeywords`,
  `baseKeywordsWithCounters`, LKI snapshots, face-down masking, `mkLayer6InitState`,
  `applyLayer6Removal`, `applyLayer6Entry`, `finalizeLayer6State`, `evalLayer6Fast` vs.
  `evalLayer6` agreement, and `Game.snapshot` consistency).
-/

namespace Mtg.Engine

namespace KeywordAbility

/-- Exact CR 702.64a static damage-prevention replacement ability expanded from `Absorb n`:
`"If a source would deal damage to this creature, prevent N of that damage."` -/
def absorbStaticAbility (n : Nat) : StaticAbility :=
  .replacement none (.preventDamage .self (some (.const (Int.ofNat n))))

/-- Total number of `Absorb N` instances in `ks` (CR 702.64c: each applies separately). -/
def absorbCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countedCount .absorb ks

/-- Extract `n` when `sa` is literally the CR 702.64a static damage-prevention ability
`absorbStaticAbility n`. -/
def absorbStaticAbilityVal? (sa : StaticAbility) : Option Nat :=
  match sa with
  | .replacement none (.preventDamage .self (some (.const (Int.ofNat n)))
      none false none none false false none false none false) => some n
  | _ => none

/-- Bridge theorem: production `KeywordAbility.hasAbsorb` is identically
`KeywordAbility.hasCounted .absorb`. -/
theorem hasAbsorb_eq_hasCounted (ks : Array KeywordAbility) :
    KeywordAbility.hasAbsorb ks = KeywordAbility.hasCounted .absorb ks := by
  unfold KeywordAbility.hasAbsorb KeywordAbility.hasCounted
  rw [← Array.any_toList, ← Array.any_toList]
  congr 1
  funext k
  cases k with
  | counted c _ => cases c <;> rfl
  | _ => rfl

/-- Bridge theorem: production `KeywordAbility.absorbValues` is identically
`KeywordAbility.countedValues .absorb`. -/
theorem absorbValues_eq_countedValues (ks : Array KeywordAbility) :
    KeywordAbility.absorbValues ks = KeywordAbility.countedValues .absorb ks := by
  unfold KeywordAbility.absorbValues KeywordAbility.countedValues
  apply Array.ext'
  rw [Array.toList_filterMap, Array.toList_filterMap]
  congr 1
  funext k
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

end KeywordAbility

namespace Game

/-- Number of `Absorb N` instances currently on `o` in Layer 6 (CR 702.64c). -/
def absorbCount (g : Game) (o : GameObject) : Nat :=
  g.countedCount .absorb o

/-- Bridge theorem: production `Game.hasAbsorb` is identically `Game.hasCounted .absorb`. -/
theorem hasAbsorb_eq_hasCounted (g : Game) (o : GameObject) :
    g.hasAbsorb o = g.hasCounted .absorb o :=
  KeywordAbility.hasAbsorb_eq_hasCounted (g.currentKeywords o)

/-- Bridge theorem: production `Game.absorbValues` is identically `Game.countedValues .absorb`. -/
theorem absorbValues_eq_countedValues (g : Game) (o : GameObject) :
    g.absorbValues o = g.countedValues .absorb o :=
  KeywordAbility.absorbValues_eq_countedValues (g.currentKeywords o)

end Game

/-! ### 1. CR 702.64a — AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer-3 Invariance -/

namespace CountedKeyword

/-- CR 702.64a: Canonical Oracle text name of `CountedKeyword.absorb`. -/
theorem absorb_oracleName : CountedKeyword.absorb.oracleName = "absorb" := rfl

/-- CR 702.64a: `CountedKeyword.absorb` belongs to `CountedKeyword.all`. -/
theorem absorb_mem_all : CountedKeyword.absorb ∈ CountedKeyword.all :=
  CountedKeyword.mem_all .absorb

/-- CR 702.64a: `CountedKeyword.ofOracle?` parses `"absorb"` to `some .absorb`. -/
theorem absorb_ofOracle? : CountedKeyword.ofOracle? "absorb" = some .absorb := rfl

/-- CR 702.64c: Multiple instances of absorb are cumulative (`isCumulative = true`). -/
theorem absorb_isCumulative : CountedKeyword.absorb.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

/-- CR 702.64a: Canonical Oracle text name of `ParamKeywordTag.counted .absorb`. -/
theorem counted_absorb_oracleName :
    (ParamKeywordTag.counted .absorb).oracleName = "absorb" := rfl

/-- CR 702.64a: `ParamKeywordTag.ofOracle?` parses lowercase `"absorb"`. -/
theorem counted_absorb_ofOracle? :
    ParamKeywordTag.ofOracle? "absorb" = some (.counted .absorb) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "absorb".trimAscii.copy = "absorb" :=
    trimAscii_copy_eq_self_of_no_ws "absorb" (by decide)
  have hlow : "absorb".map Char.toLower = "absorb" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.64a: `ParamKeywordTag.ofOracle?` parses title-case `"Absorb"`. -/
theorem counted_absorb_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Absorb" = some (.counted .absorb) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Absorb".trimAscii.copy = "Absorb" :=
    trimAscii_copy_eq_self_of_no_ws "Absorb" (by decide)
  have hlow : "Absorb".map Char.toLower = "absorb" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.64a: `ParamKeywordTag.ofOracle?` parses uppercase `"ABSORB"`. -/
theorem counted_absorb_ofOracle?_upper :
    ParamKeywordTag.ofOracle? "ABSORB" = some (.counted .absorb) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "ABSORB".trimAscii.copy = "ABSORB" :=
    trimAscii_copy_eq_self_of_no_ws "ABSORB" (by decide)
  have hlow : "ABSORB".map Char.toLower = "absorb" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.1 / CR 612.2 / CR 613.1c / CR 702.64a: Layer-3 text changes leave
`CountedKeyword.absorb` unchanged. -/
theorem applyTextChanges_countedKeyword_absorb (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.absorb = CountedKeyword.absorb := rfl

/-- CR 612.1 / CR 612.2 / CR 613.1c / CR 702.64a: Layer-3 text changes leave `Keyword.absorb n`
unchanged. -/
theorem applyTextChanges_absorb (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (Keyword.absorb n) = Keyword.absorb n :=
  applyTextChanges_counted .absorb tcs n

/-- CR 612.2 / CR 613.1c / CR 702.64a: Specifically, color-word and creature-type text-changing
effects leave `Keyword.absorb n` unchanged. -/
theorem applyTextChanges_absorb_colorAndSubtype (c1 c2 : Color) (s1 s2 : CardSubtype) (n : Nat) :
    HasTextChange.applyTextChanges #[.replaceColorWord c1 c2] (Keyword.absorb n) =
      Keyword.absorb n ∧
    HasTextChange.applyTextChanges #[.replaceCreatureType s1 s2] (Keyword.absorb n) =
      Keyword.absorb n :=
  ⟨applyTextChanges_absorb _ n, applyTextChanges_absorb _ n⟩

/-- CR 612.2 / CR 613.1c / CR 702.64a: Empty text-change arrays leave `absorbStaticAbility n`
unchanged. -/
theorem applyTextChanges_empty_absorbStaticAbility (n : Nat) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.absorbStaticAbility n) =
      KeywordAbility.absorbStaticAbility n := rfl

end HasTextChange

namespace AstTransform

/-- CR 702.64a: Pure `AstTransform` traversals preserve `Keyword.absorb n` identically. -/
theorem mapKeywordAbility_absorb (tr : AstTransform) (n : Nat) :
    tr.mapKeywordAbility (Keyword.absorb n) = Keyword.absorb n := rfl

end AstTransform

namespace KeywordAbility

/-- CR 702.64c: Multiple instances of Absorb on the same object apply separately
(`isCumulative = true`). -/
theorem isCumulative_absorb (n : Nat) : (Keyword.absorb n).isCumulative = true := rfl

/-- CR 702.64a: `Keyword.absorb n` matches `.param (.counted .absorb)`. -/
theorem matchesTag_absorb_self (n : Nat) :
    (Keyword.absorb n).matchesTag (.param (.counted .absorb)) = true :=
  matchesTag_counted .absorb n

/-- CR 702.64a: `Keyword.absorb n` never matches any `SimpleKeyword` tag. -/
theorem matchesTag_absorb_simple_false (n : Nat) (sk : SimpleKeyword) :
    (Keyword.absorb n).matchesTag (.simple sk) = false := rfl

/-- CR 702.64a: `Keyword.absorb n` matches `.param pt` iff `pt = .counted .absorb`. -/
theorem matchesTag_absorb_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (Keyword.absorb n).matchesTag (.param pt) = true ↔ pt = .counted .absorb :=
  matchesTag_counted_param_iff .absorb n pt

/-- CR 702.64a: Any `KeywordAbility` matches `.param (.counted .absorb)` iff it is
`.counted .absorb n` for some `n`. -/
theorem matchesTag_eq_param_absorb_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .absorb)) = true ↔ ∃ n, kw = .counted .absorb n :=
  matchesTag_eq_param_counted_iff .absorb (by decide) kw

/-- CR 702.64a: `KeywordAbility.hasTag ks (.param (.counted .absorb))` is identically
`KeywordAbility.hasAbsorb ks` (supporting `"with absorb"` / `"without absorb"` predicates). -/
theorem hasTag_absorb_eq_hasAbsorb (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .absorb)) = KeywordAbility.hasAbsorb ks := by
  rw [hasAbsorb_eq_hasCounted]
  exact hasTag_counted_eq_hasCounted .absorb (by decide) ks

/-- CR 702.64a / CR 615.10: `KeywordAbility.expand (Keyword.absorb n)` expands to the exact
static damage-prevention ability `absorbStaticAbility n`. -/
theorem expand_absorb (n : Nat) :
    KeywordAbility.expand (Keyword.absorb n) =
      { staticAbilities := #[absorbStaticAbility n] } := rfl

/-- CR 702.64a: `KeywordAbility.expand (Keyword.absorb n)` produces strictly one static ability
(`absorbStaticAbility n`) and zero triggered, activated, special-action, additional-cost,
alternative-cost, or spell-instruction components. -/
theorem expand_absorb_components (n : Nat) :
    (KeywordAbility.expand (Keyword.absorb n)).staticAbilities = #[absorbStaticAbility n] ∧
    (KeywordAbility.expand (Keyword.absorb n)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (Keyword.absorb n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (Keyword.absorb n)).specialActions = #[] ∧
    (KeywordAbility.expand (Keyword.absorb n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (Keyword.absorb n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (Keyword.absorb n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.64a: `absorbStaticAbilityVal?` recovers the exact `n` from `absorbStaticAbility n`. -/
theorem absorbStaticAbilityVal?_absorbStaticAbility (n : Nat) :
    absorbStaticAbilityVal? (absorbStaticAbility n) = some n := rfl

/-- CR 702.64a: `absorbStaticAbilityVal? sa = some n` iff `sa = absorbStaticAbility n`. -/
theorem absorbStaticAbilityVal?_eq_some_iff (sa : StaticAbility) (n : Nat) :
    absorbStaticAbilityVal? sa = some n ↔ sa = absorbStaticAbility n := by
  constructor
  · intro h
    cases sa with
    | replacement cond? spec =>
      cases cond? with
      | some _ => cases h
      | none =>
        cases spec with
        | preventDamage subj amt? srcPred? combatOnly allBut? putCtr? dealBack toPermEff remCtr? noncombatOnly giveEach? uncondRem =>
          cases subj <;> try cases h
          cases amt? with
          | none => cases h
          | some ve =>
            cases ve with
            | const z =>
              cases z with
              | ofNat m =>
                cases srcPred? <;> try cases h
                cases combatOnly <;> try cases h
                cases allBut? <;> try cases h
                cases putCtr? <;> try cases h
                cases dealBack <;> try cases h
                cases toPermEff <;> try cases h
                cases remCtr? <;> try cases h
                cases noncombatOnly <;> try cases h
                cases giveEach? with
                | some _ => cases h
                | none =>
                  cases uncondRem with
                  | true => cases h
                  | false =>
                    change (some m : Option Nat) = some n at h
                    have hm : m = n := Option.some.inj h
                    subst hm
                    rfl
              | negSucc _ => cases h
            | _ => cases h
        | _ => cases h
    | _ => cases h
  · rintro rfl; rfl

/-- CR 702.64a: Distinct Absorb counts yield distinct expanded static abilities. -/
theorem absorbStaticAbility_injective {n m : Nat}
    (h : absorbStaticAbility n = absorbStaticAbility m) : n = m := by
  have hv := congrArg absorbStaticAbilityVal? h
  simpa only [absorbStaticAbilityVal?_absorbStaticAbility, Option.some.injEq] using hv

/-- CR 612.2 / CR 613.1c / CR 702.64a: Layer-3 text changes preserve `absorbValues`. -/
theorem absorbValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.absorbValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.absorbValues ks := by
  rw [absorbValues_eq_countedValues, absorbValues_eq_countedValues]
  exact countedValues_applyTextChanges .absorb tcs ks

/-- CR 612.2 / CR 613.1c / CR 702.64a: Layer-3 text changes preserve `absorbCount`. -/
theorem absorbCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.absorbCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.absorbCount ks :=
  countedCount_applyTextChanges .absorb tcs ks

/-- CR 612.2 / CR 613.1c / CR 702.64a: Layer-3 text changes preserve `hasAbsorb`. -/
theorem hasAbsorb_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasAbsorb (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasAbsorb ks := by
  rw [hasAbsorb_eq_hasCounted, hasAbsorb_eq_hasCounted]
  exact hasCounted_applyTextChanges .absorb tcs ks

/-! ### 2. CR 702.64c — Cumulativity & Multiplicity Preservation -/

theorem absorbCount_eq_absorbValues_size (ks : Array KeywordAbility) :
    KeywordAbility.absorbCount ks = (KeywordAbility.absorbValues ks).size := by
  rw [absorbValues_eq_countedValues]
  exact countedCount_eq_countedValues_size .absorb ks

theorem hasAbsorb_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasAbsorb ks = true ↔ ∃ n, KeywordAbility.counted .absorb n ∈ ks := by
  rw [hasAbsorb_eq_hasCounted]
  exact hasCounted_iff_exists_mem .absorb ks

theorem absorbCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.absorbCount ks ↔ KeywordAbility.hasAbsorb ks = true := by
  rw [hasAbsorb_eq_hasCounted]
  exact countedCount_pos_iff .absorb ks

theorem add_absorb (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted .absorb n) = ks.push (.counted .absorb n) :=
  add_counted .absorb rfl ks n

theorem absorbValues_add_absorb (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.absorbValues (KeywordAbility.add ks (.counted .absorb n)) =
      (KeywordAbility.absorbValues ks).push n := by
  rw [absorbValues_eq_countedValues, absorbValues_eq_countedValues]
  exact countedValues_add_counted .absorb rfl ks n

theorem absorbValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.absorbValues (KeywordAbility.add ks k) =
      match k with
      | .counted .absorb n => (KeywordAbility.absorbValues ks).push n
      | _ => KeywordAbility.absorbValues ks := by
  rw [absorbValues_eq_countedValues, absorbValues_eq_countedValues]
  rw [countedValues_add .absorb rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem absorbCount_add_absorb (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.absorbCount (KeywordAbility.add ks (.counted .absorb n)) =
      KeywordAbility.absorbCount ks + 1 :=
  countedCount_add_counted .absorb rfl ks n

theorem absorbCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.absorbCount (KeywordAbility.add ks k) =
      KeywordAbility.absorbCount ks + match k with | .counted .absorb _ => 1 | _ => 0 := by
  change KeywordAbility.countedCount .absorb (KeywordAbility.add ks k) = _
  rw [countedCount_add .absorb rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

/-- CR 702.64c: Merging two Absorb instances retains both instances separately (including
identical values and `Absorb 0`). -/
theorem merge_absorb_pair (n m : Nat) :
    KeywordAbility.merge #[.counted .absorb n] #[.counted .absorb m] =
      #[.counted .absorb n, .counted .absorb m] :=
  merge_counted_preserves_multiplicity .absorb rfl n m

theorem absorbValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.absorbValues (KeywordAbility.merge a b) =
      KeywordAbility.absorbValues a ++ KeywordAbility.absorbValues b := by
  rw [absorbValues_eq_countedValues, absorbValues_eq_countedValues, absorbValues_eq_countedValues]
  exact countedValues_merge .absorb rfl a b

theorem merge_hasAbsorb_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasAbsorb (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasAbsorb a = true ∨ KeywordAbility.hasAbsorb b = true := by
  rw [hasAbsorb_eq_hasCounted, hasAbsorb_eq_hasCounted, hasAbsorb_eq_hasCounted]
  exact merge_hasCounted_iff .absorb rfl a b

theorem absorbCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.absorbCount (KeywordAbility.merge a b) =
      KeywordAbility.absorbCount a + KeywordAbility.absorbCount b :=
  countedCount_merge .absorb rfl a b

theorem absorbCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.absorbCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.absorbCount ks) 0 :=
  countedCount_mergeAll .absorb rfl kss

private theorem mergeAll_foldl_staticAbilities_acc (init : ExpandedKeyword)
    (xs : List ExpandedKeyword) :
    (xs.foldl ExpandedKeyword.merge init).staticAbilities =
      init.staticAbilities ++
        (xs.foldl ExpandedKeyword.merge ExpandedKeyword.empty).staticAbilities := by
  induction xs generalizing init with
  | nil => simp [ExpandedKeyword.empty]
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih (init.merge x), ih (ExpandedKeyword.empty.merge x)]
    simp [ExpandedKeyword.merge, ExpandedKeyword.empty, Array.append_assoc]

theorem expandAll_append_staticAbilities_ab (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).staticAbilities =
      (KeywordAbility.expandAll a).staticAbilities ++
        (KeywordAbility.expandAll b).staticAbilities := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [Array.map_append, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_append, List.foldl_append]
  exact mergeAll_foldl_staticAbilities_acc _ (b.map KeywordAbility.expand).toList

theorem expandAll_singleton_absorb_staticAbilities (n : Nat) :
    (KeywordAbility.expandAll #[KeywordAbility.counted .absorb n]).staticAbilities =
      #[absorbStaticAbility n] := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList, Array.toList_map]
  rfl

theorem expandAll_push_absorb_staticAbilities (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted .absorb n))).staticAbilities =
      (KeywordAbility.expandAll ks).staticAbilities.push (absorbStaticAbility n) := by
  have hpush : ks.push (.counted .absorb n) = ks ++ #[.counted .absorb n] := by
    apply Array.ext'; simp
  rw [hpush, expandAll_append_staticAbilities_ab, expandAll_singleton_absorb_staticAbilities]
  apply Array.ext'; simp

theorem expandAll_replicate_absorb_staticAbilities (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted .absorb n))).staticAbilities =
      Array.replicate k (absorbStaticAbility n) := by
  induction k with
  | zero =>
    unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
    simp [ExpandedKeyword.empty]
  | succ k ih =>
    have hrep : Array.replicate (k + 1) (KeywordAbility.counted .absorb n) =
        (Array.replicate k (KeywordAbility.counted .absorb n)).push (.counted .absorb n) := by
      apply Array.ext'; simp [List.replicate_succ']
    have hrepS : Array.replicate (k + 1) (absorbStaticAbility n) =
        (Array.replicate k (absorbStaticAbility n)).push (absorbStaticAbility n) := by
      apply Array.ext'; simp [List.replicate_succ']
    rw [hrep, expandAll_push_absorb_staticAbilities, ih, hrepS]

theorem expandAll_map_absorb_staticAbilities (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted .absorb))).staticAbilities =
      ns.map absorbStaticAbility := by
  rcases ns with ⟨ls⟩
  induction ls with
  | nil =>
    unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
    simp [ExpandedKeyword.empty]
  | cons n rest ih =>
    have h1 : (⟨n :: rest⟩ : Array Nat).map (KeywordAbility.counted .absorb) =
        #[KeywordAbility.counted .absorb n] ++
          (⟨rest⟩ : Array Nat).map (KeywordAbility.counted .absorb) := by
      apply Array.ext'; simp
    have h2 : (⟨n :: rest⟩ : Array Nat).map absorbStaticAbility =
        #[absorbStaticAbility n] ++ (⟨rest⟩ : Array Nat).map absorbStaticAbility := by
      apply Array.ext'; simp
    rw [h1, expandAll_append_staticAbilities_ab, expandAll_singleton_absorb_staticAbilities,
      ih, h2]

end KeywordAbility

namespace EventObject

theorem hasAbsorb_iff_mem (eo : EventObject) :
    KeywordAbility.hasAbsorb eo.keywords = true ↔
      ∃ n, KeywordAbility.counted .absorb n ∈ eo.keywords :=
  KeywordAbility.hasAbsorb_iff_exists_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Absorb Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants Absorb. -/
theorem grantedKeyword?_ne_absorb (ck : CounterKind) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted .absorb n) :=
  CounterKind.grantedKeyword?_ne_counted ck .absorb n

end CounterKind

namespace Game

theorem keywordCounterAbilities_absorbValues_empty (o : GameObject) :
    KeywordAbility.absorbValues (Game.keywordCounterAbilities o) = #[] := by
  rw [KeywordAbility.absorbValues_eq_countedValues]
  exact keywordCounterAbilities_countedValues_empty .absorb rfl o

theorem keywordCounterAbilities_hasAbsorb_false (o : GameObject) :
    KeywordAbility.hasAbsorb (Game.keywordCounterAbilities o) = false := by
  rw [KeywordAbility.hasAbsorb_eq_hasCounted]
  exact keywordCounterAbilities_hasCounted_false .absorb rfl o

theorem keywordCounterAbilities_absorbCount_zero (o : GameObject) :
    KeywordAbility.absorbCount (Game.keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countedCount_zero .absorb rfl o

/-! ### 4. CR 101.2 / CR 113.6 / CR 113.7a / CR 305.7 / CR 613.1a,c,f / CR 708.2a — Zone Scope, Trigger-Free Expansion, Layer 6, LKI & Snapshot Consistency -/

/-- CR 113.6 / CR 702.64a: Absorb functions exclusively on the battlefield
(`zk == .battlefield`). -/
theorem keywordFunctionsInZone_absorb_eq (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .absorb n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 113.6 / CR 702.64a: `keywordFunctionsInZone zk (.counted .absorb n) = true`
iff `zk = .battlefield`. -/
theorem keywordFunctionsInZone_absorb_iff (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .absorb n) = true ↔ zk = .battlefield := by
  rw [keywordFunctionsInZone_absorb_eq]
  cases zk <;> decide

/-- CR 702.64a: Absorb is a static prevention ability and produces zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_absorb_single (n : Nat) :
    expandedKeywordTriggers #[.counted .absorb n] = #[] := rfl

theorem expandedKeywordTriggers_append_ab (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b :=
  expandedKeywordTriggers_append_counted a b

/-- CR 702.64a: Pushing an `Absorb n` instance onto `ks` leaves `expandedKeywordTriggers ks`
unchanged. -/
theorem expandedKeywordTriggers_push_absorb (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted .absorb n)) =
      expandedKeywordTriggers ks := by
  have hpush : ks.push (.counted .absorb n) = ks ++ #[.counted .absorb n] := by
    apply Array.ext'; simp
  rw [hpush, expandedKeywordTriggers_append_ab, expandedKeywordTriggers_absorb_single]
  simp

/-- CR 702.64a,c: Any number of `Absorb n` instances produce zero expanded triggers. -/
theorem expandedKeywordTriggers_absorb_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (KeywordAbility.counted .absorb n)) = #[] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hrep : Array.replicate (k + 1) (KeywordAbility.counted .absorb n) =
        (Array.replicate k (KeywordAbility.counted .absorb n)).push (.counted .absorb n) := by
      apply Array.ext'; simp [List.replicate_succ']
    rw [hrep, expandedKeywordTriggers_push_absorb, ih]

/-- CR 702.64a,c: Any array of `Absorb` instances with arbitrary amounts produces zero expanded
triggers. -/
theorem expandedKeywordTriggers_absorb_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted .absorb)) = #[] := by
  rcases ns with ⟨ls⟩
  induction ls with
  | nil => simp [expandedKeywordTriggers]
  | cons n rest ih =>
    have h1 : (⟨n :: rest⟩ : Array Nat).map (KeywordAbility.counted .absorb) =
        #[KeywordAbility.counted .absorb n] ++
          (⟨rest⟩ : Array Nat).map (KeywordAbility.counted .absorb) := by
      apply Array.ext'; simp
    rw [h1, expandedKeywordTriggers_append_ab, expandedKeywordTriggers_absorb_single, ih]
    rfl

theorem resolveProtectionKeywords_absorbValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.absorbValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.absorbValues ks := by
  rw [KeywordAbility.absorbValues_eq_countedValues, KeywordAbility.absorbValues_eq_countedValues]
  exact resolveProtectionKeywords_countedValues .absorb src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_absorbCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.absorbCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.absorbCount ks :=
  resolveProtectionKeywords_countedCount .absorb src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_hasAbsorb (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasAbsorb (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasAbsorb ks := by
  rw [KeywordAbility.hasAbsorb_eq_hasCounted, KeywordAbility.hasAbsorb_eq_hasCounted]
  exact resolveProtectionKeywords_hasCounted .absorb src ks dropUnchosen cmdId?

theorem baseKeywordsWithCounters_lki_absorbValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.absorbValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.absorbValues o.printed.keywords := by
  rw [KeywordAbility.absorbValues_eq_countedValues, KeywordAbility.absorbValues_eq_countedValues]
  exact baseKeywordsWithCounters_lki_countedValues .absorb g o hlki

/-- CR 708.2a: Face-down permanents have no printed Absorb abilities. -/
theorem baseKeywordsWithCounters_faceDown_absorbValues_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.absorbValues (g.baseKeywordsWithCounters o) = #[] := by
  rw [KeywordAbility.absorbValues_eq_countedValues]
  exact baseKeywordsWithCounters_faceDown_countedValues_empty .absorb rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceDown_no_absorb (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasAbsorb (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.absorbCount (g.baseKeywordsWithCounters o) = 0 := by
  rw [KeywordAbility.hasAbsorb_eq_hasCounted]
  exact baseKeywordsWithCounters_faceDown_no_counted .absorb rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_absorbValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.absorbValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.absorbValues (g.baseCard o).keywords := by
  rw [KeywordAbility.absorbValues_eq_countedValues, KeywordAbility.absorbValues_eq_countedValues]
  exact baseKeywordsWithCounters_faceUp_countedValues .absorb rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_absorbCount_and_has (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.absorbCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.absorbCount (g.baseCard o).keywords ∧
    KeywordAbility.hasAbsorb (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasAbsorb (g.baseCard o).keywords := by
  rw [KeywordAbility.hasAbsorb_eq_hasCounted, KeywordAbility.hasAbsorb_eq_hasCounted]
  exact baseKeywordsWithCounters_faceUp_countedCount_and_has .absorb rfl g o hlki hfd

/-- CR 113.7a: Layer-6 `absorbValues` on an LKI snapshot reflects its recorded `printed.keywords`
directly. -/
theorem absorbValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.absorbValues o = KeywordAbility.absorbValues o.printed.keywords := by
  rw [absorbValues_eq_countedValues, KeywordAbility.absorbValues_eq_countedValues]
  exact countedValues_lkiSnapshot .absorb g o hlki

theorem hasAbsorb_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasAbsorb o = KeywordAbility.hasAbsorb o.printed.keywords ∧
    g.absorbCount o = KeywordAbility.absorbCount o.printed.keywords := by
  rw [hasAbsorb_eq_hasCounted, KeywordAbility.hasAbsorb_eq_hasCounted]
  exact hasCounted_and_count_lkiSnapshot .absorb g o hlki

theorem absorbValues_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.absorbValues (lkiEventObjectAsGameObject eo) =
      KeywordAbility.absorbValues eo.keywords := by
  rw [absorbValues_eq_countedValues, KeywordAbility.absorbValues_eq_countedValues]
  exact countedValues_lkiEventObjectAsGameObject .absorb rfl g eo

theorem hasAbsorb_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasAbsorb (lkiEventObjectAsGameObject eo) = KeywordAbility.hasAbsorb eo.keywords ∧
    g.absorbCount (lkiEventObjectAsGameObject eo) = KeywordAbility.absorbCount eo.keywords := by
  rw [hasAbsorb_eq_hasCounted, KeywordAbility.hasAbsorb_eq_hasCounted]
  exact hasCounted_and_count_lkiEventObjectAsGameObject .absorb rfl g eo

/-- CR 708.2a / CR 305.7: Masked Layer-6 initialization clears Absorb values, count, and
`retainsBase`. -/
theorem mkLayer6InitState_masked_no_absorb (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.absorbValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasAbsorb
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.absorbCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false := by
  rw [KeywordAbility.absorbValues_eq_countedValues, KeywordAbility.hasAbsorb_eq_hasCounted]
  exact mkLayer6InitState_masked_no_counted .absorb mode trackKw o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

theorem mkLayer6InitState_faceUp_absorb (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.absorbValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.absorbValues bc.keywords ∧
    KeywordAbility.absorbCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.absorbCount bc.keywords ∧
    KeywordAbility.hasAbsorb
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasAbsorb bc.keywords := by
  rw [KeywordAbility.absorbValues_eq_countedValues, KeywordAbility.absorbValues_eq_countedValues,
    KeywordAbility.hasAbsorb_eq_hasCounted, KeywordAbility.hasAbsorb_eq_hasCounted]
  exact mkLayer6InitState_faceUp_counted .absorb mode trackKw hnotStat o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

/-- CR 613.1f / CR 305.7: Full ability removal (`.all`) strips all Absorb keywords and
`retainsBase`. -/
theorem applyLayer6Removal_all_no_absorb (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.absorbValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasAbsorb (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.absorbCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false := by
  rw [KeywordAbility.absorbValues_eq_countedValues, KeywordAbility.hasAbsorb_eq_hasCounted]
  exact applyLayer6Removal_all_no_counted .absorb trackKw isOnBf st

theorem applyLayer6Removal_loseIndestructible_preserves_absorb (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.absorbValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.absorbValues st.kw := by
  rw [KeywordAbility.absorbValues_eq_countedValues, KeywordAbility.absorbValues_eq_countedValues]
  exact applyLayer6Removal_loseIndestructible_preserves_counted .absorb trackKw isOnBf st

theorem applyLayer6Removal_loseKeywords_absorbValues (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.absorbValues
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.absorbValues st.kw).filter
        (fun n => !ks.contains (.counted .absorb n)) := by
  rw [KeywordAbility.absorbValues_eq_countedValues, KeywordAbility.absorbValues_eq_countedValues]
  exact applyLayer6Removal_loseKeywords_countedValues .absorb isOnBf ks st

theorem applyLayer6Removal_loseKeywords_preserves_absorb (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasAbsorb ks = false) :
    KeywordAbility.absorbValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.absorbValues st.kw := by
  rw [KeywordAbility.absorbValues_eq_countedValues, KeywordAbility.absorbValues_eq_countedValues]
  rw [KeywordAbility.hasAbsorb_eq_hasCounted] at hno
  exact applyLayer6Removal_loseKeywords_preserves_counted .absorb trackKw isOnBf ks st hno

theorem applyLayer6Removal_absorbCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.absorbCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.absorbCount st.kw :=
  applyLayer6Removal_countedCount_le .absorb trackKw isOnBf rem st

theorem applyLayer6Entry_hasAbsorb_of_addAbsorb (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasAbsorb e.addKw = true) :
    KeywordAbility.hasAbsorb (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  rw [KeywordAbility.hasAbsorb_eq_hasCounted] at hadd ⊢
  exact applyLayer6Entry_hasCounted_of_addCounted .absorb rfl mode isOnBf tsOf cur e hadd

/-- CR 613.1f / CR 702.64c: A Layer-6 entry with no ability removal appends its granted Absorb
values and adds its Absorb count cumulatively. -/
theorem applyLayer6Entry_absorb_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.absorbValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.absorbValues cur.kw ++ KeywordAbility.absorbValues e.addKw ∧
    KeywordAbility.absorbCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.absorbCount cur.kw + KeywordAbility.absorbCount e.addKw := by
  rw [KeywordAbility.absorbValues_eq_countedValues, KeywordAbility.absorbValues_eq_countedValues,
    KeywordAbility.absorbValues_eq_countedValues]
  exact applyLayer6Entry_counted_of_no_removal .absorb rfl mode isOnBf tsOf cur e hrem

theorem finalizeLayer6State_absorbCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.absorbCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.absorbCount st.kw :=
  finalizeLayer6State_countedCount_le .absorb g mode trackKw o bc oTcs intrinsicLandMana
    peerStaticsOf? st

theorem evalLayer6Fast_hasAbsorb_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasAbsorb (g.evalLayer6Fast o).kw =
      KeywordAbility.hasAbsorb (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasAbsorb (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_absorbValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.absorbValues (g.evalLayer6Fast o).kw =
      KeywordAbility.absorbValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.absorbValues (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_absorbCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.absorbCount (g.evalLayer6Fast o).kw =
      KeywordAbility.absorbCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.absorbCount (g.evalLayer6Fast_kw o)

theorem snapshot_hasAbsorb_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasAbsorb (g.snapshot o).keywords =
      KeywordAbility.hasAbsorb (g.evalLayer6Fast o).kw := rfl

theorem snapshot_hasAbsorb_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasAbsorb (g.snapshot o).keywords =
      KeywordAbility.hasAbsorb (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasAbsorb_eq_evalLayer6 g o

theorem snapshot_absorbValues_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.absorbValues (g.snapshot o).keywords =
      KeywordAbility.absorbValues (g.evalLayer6Fast o).kw := rfl

theorem snapshot_absorbValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.absorbValues (g.snapshot o).keywords =
      KeywordAbility.absorbValues (g.evalLayer6 o).kw :=
  evalLayer6Fast_absorbValues_eq_evalLayer6 g o

theorem snapshot_absorbCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.absorbCount (g.snapshot o).keywords =
      KeywordAbility.absorbCount (g.evalLayer6Fast o).kw := rfl

theorem snapshot_absorbCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.absorbCount (g.snapshot o).keywords =
      KeywordAbility.absorbCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_absorbCount_eq_evalLayer6 g o

end Game
end Mtg.Engine
