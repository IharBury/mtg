import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Deck
import Mtg.Engine.Game.Casting

/-!
# CR 702.120 Escalate Contracts (`Mtg.Engine.Proofs.RulesEscalate`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 702.120a** (Escalate),
**CR 113.2c** (cumulative multiplicity of multiple Escalate instances), **CR 113.6 / 702.178b**
(castable-zone scope), **CR 118.9d** (preserving Escalate life payment alongside alternative
costs), **CR 107.3a–b** (preserving `{X}` when an announced Escalate cost contains `{X}`),
**CR 612.2 / 613.1c** (Layer-3 text-change functoriality), **CR 613.1f** (Layer-6 wildcard and
exact keyword removal), and **CR 903.4** (Commander color identity):

- **AST, `AstTransform`, Layer-3 `HasTextChange`, Zone Scope, Layer-6 Removal, & Color Identity**:
  - `escalate_applyTextChanges`, `escalate_applyTextChanges_empty`
  - `mapKeywordAbility_escalate`
  - `keywordFunctionsInZone_escalate_iff`
  - `applyLayer6Removal_loseKeywords_escalate_wildcard`,
    `applyLayer6Removal_loseKeywords_escalate_exact`,
    `applyLayer6Removal_loseKeywords_escalate_other_cost_preserves`
  - `keywordColors_escalate`
- **CR 702.120a / CR 113.2c Mode-Count Scaling & Multi-Instance Multiplicity**:
  - `escalateExtraModes_zero`, `escalateExtraModes_one`, `escalateExtraModes_succ`
  - `spellEscalateCosts_empty`, `spellEscalateCosts_pair`
  - `escalateRepeatedCostSpecs_zero`, `escalateRepeatedCostSpecs_empty`,
    `escalateRepeatedCostSpecs_one`, `escalateRepeatedCostSpecs_two`,
    `escalateRepeatedCostSpecs_size`
- **Legacy Single-Prompt Shape Guards & Non-Mana Cost Partitioning**:
  - `soleEscalateTapPred?_single`, `soleEscalateTapPred?_multi_count_none`,
    `soleEscalateTapPred?_multi_instance_none`, `soleEscalateTapPred?_mixed_none`
  - `soleEscalateDiscardPred?_hand`, `soleEscalateDiscardPred?_matching`,
    `soleEscalateDiscardPred?_entireHand_none`, `soleEscalateDiscardPred?_multi_count_none`,
    `soleEscalateDiscardPred?_multi_instance_none`, `soleEscalateDiscardPred?_mixed_none`
  - `pendingNonManaCostSpec?_empty`, `pendingNonManaCostSpec?_mana_only_none`,
    `pendingNonManaCostSpec?_life_only_none`, `pendingNonManaCostSpec?_waterbend_only_none`,
    `pendingNonManaCostSpec?_sacrifice_some`, `pendingNonManaCostSpec?_mixed_strips_mana_and_life`
- **CR 118.9d & CR 107.3a–b `ProposedSpell` Invariants**:
  - `additionalPayLife_eq`, `additionalCostPreservesX_false_of_manaCost_containsX`,
    `additionalCostPreservesX_of_escalate_no_manaX`, `forcesZeroX_of_manaX_without_altX`,
    `forcesZeroX_false_of_no_manaX`, `forcesZeroX_false_of_normal_cast`,
    `forcesZeroX_false_of_altCostSpec_containsX`, `forcesZeroX_false_of_flashback_containsX`
-/

namespace Mtg.Engine

/-! ### AST, `AstTransform`, Layer-3 `HasTextChange`, Zone Scope, Layer-6 Removal, & Color Identity -/

theorem escalate_applyTextChanges (tcs : Array TextChange) (c : CostSpec) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.escalate c) =
      KeywordAbility.escalate (HasTextChange.applyTextChanges tcs c) := by
  change (if tcs.isEmpty then KeywordAbility.escalate c
          else KeywordAbility.escalate (HasTextChange.applyTextChanges tcs c)) = _
  split
  · rename_i hemp
    have hc : HasTextChange.applyTextChanges tcs c = c := by
      change (if tcs.isEmpty then c else _) = c
      simp [hemp]
    simp [hc]
  · rfl

theorem escalate_applyTextChanges_empty (c : CostSpec) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.escalate c) =
      KeywordAbility.escalate c := rfl

theorem mapKeywordAbility_escalate (tr : AstTransform) (c : CostSpec) :
    tr.mapKeywordAbility (.escalate c) = .escalate (tr.mapCostSpec c) := rfl

/-- CR 113.6 / 702.120a / 702.178b: `Escalate [cost]` functions in battlefield and all castable
zones (`.hand`, `.graveyard`, `.exile`, `.command`, `.library`, `.stack`), and never in `.ante`
or `.outside`. -/
theorem keywordFunctionsInZone_escalate_iff (zk : ZoneKind) (c : CostSpec) :
    Game.keywordFunctionsInZone zk (.escalate c) =
      (zk == .battlefield || Game.isCastableZoneKind zk) := by
  cases zk <;> rfl

/-- CR 613.1f / 702.120a: Layer-6 wildcard `.loseKeywords #[.escalate {}]` strips any
`Escalate [cost]` from `st.kw`. -/
theorem applyLayer6Removal_loseKeywords_escalate_wildcard (isOnBf : Bool) (c : CostSpec)
    (st : Game.Layer6State) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.escalate {}])
      { st with kw := #[.escalate c] }).kw = #[] := by
  simp [Game.applyLayer6Removal]

/-- CR 613.1f / 702.120a: Layer-6 exact `.loseKeywords #[.escalate c]` strips a matching
escalate instance when `(c == c) = true`. -/
theorem applyLayer6Removal_loseKeywords_escalate_exact (isOnBf : Bool) (c : CostSpec)
    (st : Game.Layer6State) (hc : (c == c) = true) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.escalate c])
      { st with kw := #[.escalate c] }).kw = #[] := by
  simp [Game.applyLayer6Removal, hc]

/-- CR 613.1f / 702.120a: Layer-6 `.loseKeywords #[.escalate c₁]` with non-empty `c₁`
preserves a distinct `Escalate c₂` instance when `(c₁ == c₂) = false`. -/
theorem applyLayer6Removal_loseKeywords_escalate_other_cost_preserves (isOnBf : Bool)
    (c₁ c₂ : CostSpec) (st : Game.Layer6State)
    (hne : c₁.items.isEmpty = false) (hdiff : (c₁ == c₂) = false) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.escalate c₁])
      { st with kw := #[.escalate c₂] }).kw = #[.escalate c₂] := by
  simp [Game.applyLayer6Removal, hne, hdiff]

/-- CR 903.4: Mana symbols inside `Escalate [cost]` contribute to Commander color identity via
`keywordColors`. -/
theorem keywordColors_escalate (c : CostSpec) :
    keywordColors (.escalate c) = costSpecColors c := rfl

/-! ### CR 702.120a / CR 113.2c Mode-Count Scaling & Multi-Instance Multiplicity -/

theorem escalateExtraModes_zero : Game.escalateExtraModes 0 = 0 := rfl

theorem escalateExtraModes_one : Game.escalateExtraModes 1 = 0 := rfl

theorem escalateExtraModes_succ (k : Nat) : Game.escalateExtraModes (k + 1) = k := by
  simp [Game.escalateExtraModes]

theorem spellEscalateCosts_empty (c : CardDef) (h : c.keywords = #[]) :
    Game.spellEscalateCosts c = #[] := by
  simp [Game.spellEscalateCosts, KeywordAbility.escalateCosts, h]

theorem spellEscalateCosts_pair (c : CardDef) (cs1 cs2 : CostSpec)
    (h : c.keywords = #[.escalate cs1, .escalate cs2]) :
    Game.spellEscalateCosts c = #[cs1, cs2] := by
  simp [Game.spellEscalateCosts, KeywordAbility.escalateCosts, h]

theorem escalateRepeatedCostSpecs_zero (escSpecs : Array CostSpec) :
    Game.escalateRepeatedCostSpecs escSpecs 0 = #[] := by
  simp [Game.escalateRepeatedCostSpecs]

theorem escalateRepeatedCostSpecs_empty (extra : Nat) :
    Game.escalateRepeatedCostSpecs #[] extra = #[] := by
  simp [Game.escalateRepeatedCostSpecs]

theorem escalateRepeatedCostSpecs_one (escSpecs : Array CostSpec) :
    Game.escalateRepeatedCostSpecs escSpecs 1 = escSpecs := by
  by_cases h : escSpecs.isEmpty
  · have heq : escSpecs = #[] := Array.isEmpty_iff.mp h
    simp [Game.escalateRepeatedCostSpecs, heq]
  · simp [Game.escalateRepeatedCostSpecs, h]

theorem escalateRepeatedCostSpecs_two (escSpecs : Array CostSpec) :
    Game.escalateRepeatedCostSpecs escSpecs 2 = escSpecs ++ escSpecs := by
  by_cases h : escSpecs.isEmpty
  · have heq : escSpecs = #[] := Array.isEmpty_iff.mp h
    simp [Game.escalateRepeatedCostSpecs, heq]
  · simp [Game.escalateRepeatedCostSpecs, h, List.range_succ]

private theorem foldl_append_size {α : Type} (xs : Array α) (l : List Nat) (acc : Array α) :
    (l.foldl (fun a _ => a ++ xs) acc).size = acc.size + l.length * xs.size := by
  induction l generalizing acc with
  | nil => simp
  | cons _ tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, Array.size_append, Nat.succ_mul]
    omega

/-- CR 702.120a / 113.2c: Repeating `escSpecs` for `extra = chosenModes - 1` modes beyond the
first produces exactly `extra * escSpecs.size` cost specifications. -/
theorem escalateRepeatedCostSpecs_size (escSpecs : Array CostSpec) (extra : Nat) :
    (Game.escalateRepeatedCostSpecs escSpecs extra).size = extra * escSpecs.size := by
  unfold Game.escalateRepeatedCostSpecs
  by_cases h0 : extra = 0
  · subst h0; simp
  · by_cases he : escSpecs.isEmpty
    · have hsz : escSpecs.size = 0 := Array.size_eq_zero_iff.mpr (Array.isEmpty_iff.mp he)
      simp [he, hsz]
    · have hbeq : (extra == 0) = false := beq_false_of_ne h0
      simp only [hbeq, he, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rw [foldl_append_size, List.length_range]
      simp

/-! ### Legacy Single-Prompt Shape Guards & Non-Mana Cost Partitioning -/

theorem soleEscalateTapPred?_single (pred : ObjectPred) :
    Game.soleEscalateTapPred? #[{ items := #[.tapObjects (.count (.const 1)) pred] }] =
      some pred := rfl

theorem soleEscalateTapPred?_multi_count_none (pred : ObjectPred) :
    Game.soleEscalateTapPred? #[{ items := #[.tapObjects (.count (.const 2)) pred] }] =
      none := rfl

theorem soleEscalateTapPred?_multi_instance_none (c1 c2 : CostSpec) :
    Game.soleEscalateTapPred? #[c1, c2] = none := rfl

theorem soleEscalateTapPred?_mixed_none (mc : ManaCost) (pred : ObjectPred) :
    Game.soleEscalateTapPred? #[{ items := #[.mana mc, .tapObjects (.count (.const 1)) pred] }] =
      none := rfl

theorem soleEscalateDiscardPred?_hand :
    Game.soleEscalateDiscardPred? #[{ items := #[.discard (.count (.const 1)) .hand] }] =
      some none := rfl

theorem soleEscalateDiscardPred?_matching (pred : ObjectPred) :
    Game.soleEscalateDiscardPred? #[{ items := #[.discard (.count (.const 1)) (.matching pred)] }] =
      some (some pred) := rfl

theorem soleEscalateDiscardPred?_entireHand_none :
    Game.soleEscalateDiscardPred? #[{ items := #[.discard (.count (.const 1)) .entireHand] }] =
      none := rfl

theorem soleEscalateDiscardPred?_multi_count_none :
    Game.soleEscalateDiscardPred? #[{ items := #[.discard (.count (.const 2)) .hand] }] =
      none := rfl

theorem soleEscalateDiscardPred?_multi_instance_none (c1 c2 : CostSpec) :
    Game.soleEscalateDiscardPred? #[c1, c2] = none := rfl

theorem soleEscalateDiscardPred?_mixed_none (mc : ManaCost) :
    Game.soleEscalateDiscardPred? #[{ items := #[.mana mc, .discard (.count (.const 1)) .hand] }] =
      none := rfl

theorem pendingNonManaCostSpec?_empty :
    Game.pendingNonManaCostSpec? #[] = none := rfl

theorem pendingNonManaCostSpec?_mana_only_none (mc : ManaCost) :
    Game.pendingNonManaCostSpec? #[CostSpec.ofMana mc] = none := by
  unfold Game.pendingNonManaCostSpec? CostSpec.ofMana
  split <;> rfl

theorem pendingNonManaCostSpec?_life_only_none (v : ValueExpr) :
    Game.pendingNonManaCostSpec? #[CostSpec.ofItem (.payLife v)] = none := rfl

theorem pendingNonManaCostSpec?_waterbend_only_none (v : ValueExpr) :
    Game.pendingNonManaCostSpec? #[CostSpec.ofItem (.waterbend v)] = none := rfl

theorem pendingNonManaCostSpec?_sacrifice_some (pred : ObjectPred) :
    Game.pendingNonManaCostSpec?
        #[CostSpec.ofItem (.sacrifice (.count (.const 1)) (.filter pred))] =
      some { items := #[.sacrifice (.count (.const 1)) (.filter pred)] } := rfl

theorem pendingNonManaCostSpec?_mixed_strips_mana_and_life (mc : ManaCost) (v : ValueExpr)
    (pred : ObjectPred) :
    Game.pendingNonManaCostSpec?
        #[{ items := #[.mana mc, .payLife v, .sacrifice (.count (.const 1)) (.filter pred)] }] =
      some { items := #[.sacrifice (.count (.const 1)) (.filter pred)] } := rfl

/-! ### CR 118.9d & CR 107.3a–b `ProposedSpell` Invariants -/

theorem additionalPayLife_eq (prop : ProposedSpell) :
    prop.additionalPayLife = prop.entwinePayLife + prop.escalatePayLife + prop.buybackPayLife := rfl

/-- CR 107.3b: When the spell's printed mana cost contains `{X}`, additional costs containing
`{X}` (mandatory, Entwine, or Escalate) never exempt the spell from forcing `X = 0` under an
alternative cost without `{X}`. -/
theorem additionalCostPreservesX_false_of_manaCost_containsX (prop : ProposedSpell)
    (rawFace : CardDef) (hm : rawFace.manaCost.containsX = true) :
    prop.additionalCostPreservesX rawFace = false := by
  simp [ProposedSpell.additionalCostPreservesX, hm]

/-- CR 107.3a: When the spell's printed mana cost does NOT contain `{X}`, an announced Escalate
cost containing `{X}` preserves the announced `X` across alternative costs without `{X}`. -/
theorem additionalCostPreservesX_of_escalate_no_manaX (prop : ProposedSpell) (rawFace : CardDef)
    (hno : rawFace.manaCost.containsX = false)
    (h : prop.escalateCostSpecs.any CostSpec.containsX = true) :
    prop.additionalCostPreservesX rawFace = true := by
  simp [ProposedSpell.additionalCostPreservesX, hno, h]

/-- CR 107.3b: A spell whose printed mana cost contains `{X}` cast via an alternative cost (or
without paying its mana cost) that does not include `{X}` forces `X = 0`. -/
theorem forcesZeroX_of_manaX_without_altX (prop : ProposedSpell) (rawFace kwFace : CardDef)
    (hsp : prop.kind = .spell) (hm : rawFace.manaCost.containsX = true)
    (halt : prop.alternativeCost = true) (hnoAltX : prop.activeAltCostHasX kwFace = false) :
    prop.forcesZeroX rawFace kwFace = true := by
  simp [ProposedSpell.forcesZeroX, hsp, hm, halt, hnoAltX]
  rfl

/-- CR 107.3a–b: A spell whose printed mana cost has no `{X}` never triggers CR 107.3b. -/
theorem forcesZeroX_false_of_no_manaX (prop : ProposedSpell) (rawFace kwFace : CardDef)
    (hno : rawFace.manaCost.containsX = false) :
    prop.forcesZeroX rawFace kwFace = false := by
  simp [ProposedSpell.forcesZeroX, hno]

/-- CR 107.3b: Casting a spell normally (paying its mana cost, including after cost reductions)
never forces `X = 0`. -/
theorem forcesZeroX_false_of_normal_cast (prop : ProposedSpell) (rawFace kwFace : CardDef)
    (hnorm : prop.alternativeCost = false) :
    prop.forcesZeroX rawFace kwFace = false := by
  simp [ProposedSpell.forcesZeroX, hnorm]

/-- CR 107.3b: An active `altCostSpec?` that includes `{X}` does not force `X = 0`. -/
theorem forcesZeroX_false_of_altCostSpec_containsX (prop : ProposedSpell) (rawFace kwFace : CardDef)
    (cs : CostSpec) (hspec : prop.altCostSpec? = some cs) (hx : cs.containsX = true) :
    prop.forcesZeroX rawFace kwFace = false := by
  simp [ProposedSpell.forcesZeroX, ProposedSpell.activeAltCostHasX, hspec, hx]

/-- CR 107.3b: An active Flashback cost that includes `{X}` does not force `X = 0`. -/
theorem forcesZeroX_false_of_flashback_containsX (prop : ProposedSpell) (rawFace kwFace : CardDef)
    (cs : CostSpec) (hspec : prop.flashbackCostSpec? = some cs) (hx : cs.containsX = true) :
    prop.forcesZeroX rawFace kwFace = false := by
  simp [ProposedSpell.forcesZeroX, ProposedSpell.activeAltCostHasX, hspec, hx]

end Mtg.Engine
