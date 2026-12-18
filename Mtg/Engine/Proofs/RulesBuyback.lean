import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Deck
import Mtg.Engine.Game.Casting
import Mtg.Engine.Game.ProposalReversal.Remap

/-!
# CR 702.27 Buyback Contracts (`Mtg.Engine.Proofs.RulesBuyback`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 702.27** (**CR 702.27a**),
**CR 113.2c** (cumulative multiplicity of multiple Buyback instances), **CR 113.6 / 702.178b**
(castable-zone scope), **CR 118.9d** (preserving Buyback life payment alongside alternative costs),
**CR 107.3a–b** (preserving `{X}` when an announced Buyback cost contains `{X}`), **CR 612.2 /
613.1c** (Layer-3 text-change functoriality), **CR 613.1f** (Layer-6 wildcard and exact keyword
removal), **CR 616.1e** (replacement-effect tiering and non-commutation with *Rest in Peace*,
Rebound, Adventure, Omen, self-shuffle, and stack-leave exile), **CR 707.10 / 400.7d**
(`GameEvent.wasBuybackPaid` cast/copy queries), and **CR 903.4** (Commander color identity):

- **AST, `AstTransform`, Layer-3 `HasTextChange`, Zone Scope, Layer-6 Removal, & Color Identity**:
  - `buyback_applyTextChanges`, `buyback_applyTextChanges_empty`
  - `mapKeywordAbility_buyback`
  - `keywordFunctionsInZone_buyback_iff`, `expandedKeywordTriggers_buyback_empty`
  - `applyLayer6Removal_loseKeywords_buyback_wildcard`,
    `applyLayer6Removal_loseKeywords_buyback_exact`,
    `applyLayer6Removal_loseKeywords_buyback_other_cost_preserves`
  - `keywordColors_buyback`
- **CR 702.27a / CR 113.2c Multiplicity & Query Helpers**:
  - `KeywordAbility.isBuyback_buyback`, `KeywordAbility.isBuyback_iff`
  - `spellBuybackCosts_empty`, `spellBuybackCosts_singleton`, `spellBuybackCosts_pair`
  - `CardDef.buybackCosts_eq`, `CardDef.hasBuyback_eq`
  - `Game.hasBuyback_eq`, `Game.buybackCosts_eq`
- **CR 118.9d, CR 107.3a–b, & `ProposedSpell.applyChange` Reducer Contracts**:
  - `additionalPayLife_buyback_eq`, `additionalCostPreservesX_of_buyback_no_manaX`,
    `additionalCostPreservesX_false_of_manaCost_containsX_buyback`
  - `applyChange_buybackAnnounced`, `applyChange_buybackPaid`, `applyChange_buybackNextIdx`,
    `applyChange_buybackCostSpecs`, `applyChange_buybackPendingCostSpec`,
    `applyChange_buybackPayLife`
- **CR 702.27a / CR 707.10 Cast Query, CR 616.1e Replacement Tier/Commutation, & Proposal Remap**:
  - `GameEvent.wasBuybackPaid_empty`, `wasBuybackPaid_singleton_buyback`,
    `wasBuybackPaid_singleton_other_cost`, `wasBuybackPaid_singleton_other_spell`
  - `ReplacementKind.tier_buybackReturnToHand`, `tier_adventureExile`, `tier_omenShuffle`
  - `Game.classifyReplKind_buybackReturnToHand`
  - `Game.replacementPairCommutes_buyback_exileInsteadOfGraveyard_false`,
    `replacementPairCommutes_buyback_reboundExile_false`,
    `replacementPairCommutes_buyback_adventureExile_false`,
    `replacementPairCommutes_buyback_omenShuffle_false`,
    `replacementPairCommutes_buyback_shuffleIntoLibrary_false`,
    `replacementPairCommutes_buyback_exileInsteadOfStackLeave_false`
  - `remapProposalRepKind_buybackReturnToHand`, `remapProposalRepKind_adventureExile`,
    `remapProposalRepKind_omenShuffle`
-/

namespace Mtg.Engine

/-! ### 1. AST, `AstTransform`, Layer-3 `HasTextChange`, Zone Scope, Layer-6 Removal, & Color Identity -/

theorem buyback_applyTextChanges (tcs : Array TextChange) (c : CostSpec) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.buyback c) =
      KeywordAbility.buyback (HasTextChange.applyTextChanges tcs c) := by
  change (if tcs.isEmpty then KeywordAbility.buyback c
          else KeywordAbility.buyback (HasTextChange.applyTextChanges tcs c)) = _
  split
  · rename_i hemp
    have hc : HasTextChange.applyTextChanges tcs c = c := by
      change (if tcs.isEmpty then c else _) = c
      simp [hemp]
    simp [hc]
  · rfl

theorem buyback_applyTextChanges_empty (c : CostSpec) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.buyback c) =
      KeywordAbility.buyback c := rfl

theorem mapKeywordAbility_buyback (tr : AstTransform) (c : CostSpec) :
    tr.mapKeywordAbility (.buyback c) = .buyback (tr.mapCostSpec c) := rfl

/-- CR 113.6 / 702.27a / 702.178b: `Buyback [cost]` functions in battlefield and all castable
zones (`.hand`, `.graveyard`, `.exile`, `.command`, `.library`, `.stack`), and never in `.ante`
or `.outside`. -/
theorem keywordFunctionsInZone_buyback_iff (zk : ZoneKind) (c : CostSpec) :
    Game.keywordFunctionsInZone zk (.buyback c) =
      (zk == .battlefield || Game.isCastableZoneKind zk) := by
  cases zk <;> rfl

/-- CR 702.27a: Buyback represents two static abilities (no triggered abilities). -/
theorem expandedKeywordTriggers_buyback_empty (c : CostSpec) :
    Game.expandedKeywordTriggers #[.buyback c] = #[] := rfl

/-- CR 613.1f / 702.27a: Layer-6 wildcard `.loseKeywords #[.buyback {}]` strips any
`Buyback [cost]` from `st.kw`. -/
theorem applyLayer6Removal_loseKeywords_buyback_wildcard (isOnBf : Bool) (c : CostSpec)
    (st : Game.Layer6State) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.buyback {}])
      { st with kw := #[.buyback c] }).kw = #[] := by
  simp [Game.applyLayer6Removal]

/-- CR 613.1f / 702.27a: Layer-6 exact `.loseKeywords #[.buyback c]` strips a matching
buyback instance when `(c == c) = true`. -/
theorem applyLayer6Removal_loseKeywords_buyback_exact (isOnBf : Bool) (c : CostSpec)
    (st : Game.Layer6State) (hc : (c == c) = true) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.buyback c])
      { st with kw := #[.buyback c] }).kw = #[] := by
  simp [Game.applyLayer6Removal, hc]

/-- CR 613.1f / 702.27a: Layer-6 `.loseKeywords #[.buyback c₁]` with non-empty `c₁`
preserves a distinct `Buyback c₂` instance when `(c₁ == c₂) = false`. -/
theorem applyLayer6Removal_loseKeywords_buyback_other_cost_preserves (isOnBf : Bool)
    (c₁ c₂ : CostSpec) (st : Game.Layer6State)
    (hne : c₁.items.isEmpty = false) (hdiff : (c₁ == c₂) = false) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.buyback c₁])
      { st with kw := #[.buyback c₂] }).kw = #[.buyback c₂] := by
  simp [Game.applyLayer6Removal, hne, hdiff]

/-- CR 903.4: Mana symbols inside `Buyback [cost]` contribute to Commander color identity via
`keywordColors`. -/
theorem keywordColors_buyback (c : CostSpec) :
    keywordColors (.buyback c) = costSpecColors c := rfl

/-! ### 2. CR 702.27a / CR 113.2c Multiplicity & Query Helpers -/

theorem KeywordAbility.isBuyback_buyback (c : CostSpec) :
    KeywordAbility.isBuyback (.buyback c) = true := rfl

theorem KeywordAbility.isBuyback_iff (k : KeywordAbility) :
    KeywordAbility.isBuyback k = true ↔ ∃ c, k = .buyback c := by
  cases k <;> simp [KeywordAbility.isBuyback]

theorem spellBuybackCosts_empty (c : CardDef) (h : c.keywords = #[]) :
    Game.spellBuybackCosts c = #[] := by
  simp [Game.spellBuybackCosts, KeywordAbility.buybackCosts, h]

theorem spellBuybackCosts_singleton (c : CardDef) (cs : CostSpec)
    (h : c.keywords = #[.buyback cs]) :
    Game.spellBuybackCosts c = #[cs] := by
  simp [Game.spellBuybackCosts, KeywordAbility.buybackCosts, h]

theorem spellBuybackCosts_pair (c : CardDef) (cs1 cs2 : CostSpec)
    (h : c.keywords = #[.buyback cs1, .buyback cs2]) :
    Game.spellBuybackCosts c = #[cs1, cs2] := by
  simp [Game.spellBuybackCosts, KeywordAbility.buybackCosts, h]

theorem CardDef.buybackCosts_eq (c : CardDef) :
    c.buybackCosts = KeywordAbility.buybackCosts c.keywords := rfl

theorem CardDef.hasBuyback_eq (c : CardDef) :
    c.hasBuyback = KeywordAbility.hasBuyback c.keywords := rfl

theorem Game.hasBuyback_eq (g : Game) (o : GameObject) :
    g.hasBuyback o = KeywordAbility.hasBuyback (g.currentKeywords o) := rfl

theorem Game.buybackCosts_eq (g : Game) (o : GameObject) :
    g.buybackCosts o = KeywordAbility.buybackCosts (g.currentKeywords o) := rfl

/-! ### 3. CR 118.9d, CR 107.3a–b, & `ProposedSpell.applyChange` Reducer Contracts -/

/-- CR 118.9d: `ProposedSpell.additionalPayLife` sums Entwine, Escalate, and Buyback life commitments. -/
theorem additionalPayLife_buyback_eq (prop : ProposedSpell) :
    prop.additionalPayLife = prop.entwinePayLife + prop.escalatePayLife + prop.buybackPayLife := rfl

/-- CR 107.3a / 702.27a: When a spell's printed mana cost has no `{X}` and an announced Buyback
cost contains `{X}`, `additionalCostPreservesX` is `true` so an alternative cost without `{X}`
does not force `X = 0`. -/
theorem additionalCostPreservesX_of_buyback_no_manaX (prop : ProposedSpell) (rawFace : CardDef)
    (hno : rawFace.manaCost.containsX = false)
    (h : prop.buybackCostSpecs.any CostSpec.containsX = true) :
    prop.additionalCostPreservesX rawFace = true := by
  simp [ProposedSpell.additionalCostPreservesX, hno, h]

/-- CR 107.3b: When the spell's printed mana cost contains `{X}`, `additionalCostPreservesX` is
always `false` (no additional-cost exception for Buyback). -/
theorem additionalCostPreservesX_false_of_manaCost_containsX_buyback (prop : ProposedSpell)
    (rawFace : CardDef) (hm : rawFace.manaCost.containsX = true) :
    prop.additionalCostPreservesX rawFace = false := by
  simp [ProposedSpell.additionalCostPreservesX, hm]

theorem applyChange_buybackAnnounced (p : ProposedSpell) (v : Bool) :
    (p.applyChange (.buybackAnnounced v)).buybackAnnounced = v := rfl

theorem applyChange_buybackPaid (p : ProposedSpell) (v : Bool) :
    (p.applyChange (.buybackPaid v)).buybackPaid = v := rfl

theorem applyChange_buybackNextIdx (p : ProposedSpell) (n : Nat) :
    (p.applyChange (.buybackNextIdx n)).buybackNextIdx = n := rfl

theorem applyChange_buybackCostSpecs (p : ProposedSpell) (cs : Array CostSpec) :
    (p.applyChange (.buybackCostSpecs cs)).buybackCostSpecs = cs := rfl

theorem applyChange_buybackPendingCostSpec (p : ProposedSpell) (cs? : Option CostSpec) :
    (p.applyChange (.buybackPendingCostSpec cs?)).buybackPendingCostSpec? = cs? := rfl

theorem applyChange_buybackPayLife (p : ProposedSpell) (n : Nat) :
    (p.applyChange (.buybackPayLife n)).buybackPayLife = n := rfl

/-! ### 4. CR 702.27a / CR 707.10 Cast Query, CR 616.1e Replacement Tier/Commutation, & Proposal Remap -/

theorem GameEvent.wasBuybackPaid_empty (spell : ObjectId) :
    GameEvent.wasBuybackPaid #[] spell = false := by
  simp [GameEvent.wasBuybackPaid]

theorem GameEvent.wasBuybackPaid_singleton_buyback (turn : Nat) (spell : ObjectId) :
    GameEvent.wasBuybackPaid #[GameEvent.announced turn spell (costs := #[.buyback])] spell = true := by
  cases spell with | mk raw =>
  have hself : ({ raw := raw } : ObjectId) == { raw := raw } := beq_self_eq_true raw
  simp [GameEvent.wasBuybackPaid, GameEvent.announced, GameEvent.change, hself]

theorem GameEvent.wasBuybackPaid_singleton_other_cost (turn : Nat) (spell : ObjectId) :
    GameEvent.wasBuybackPaid #[GameEvent.announced turn spell (costs := #[.kicker])] spell = false := by
  simp [GameEvent.wasBuybackPaid, GameEvent.announced, GameEvent.change]

theorem GameEvent.wasBuybackPaid_singleton_other_spell (turn : Nat) (s1 s2 : ObjectId)
    (hne : s1 ≠ s2) :
    GameEvent.wasBuybackPaid #[GameEvent.announced turn s1 (costs := #[.buyback])] s2 = false := by
  cases s1 with | mk r1 =>
  cases s2 with | mk r2 =>
  have hr : r1 ≠ r2 := fun h => hne (by subst h; rfl)
  have hbeq : (({ raw := r1 } : ObjectId) == { raw := r2 }) = false := by
    change (r1 == r2) = false
    exact beq_false_of_ne hr
  have h1 : GameEvent.stackSpellIdOf #[GameEvent.announced turn ⟨r1⟩ (costs := #[.buyback])] ⟨r2⟩ = ⟨r2⟩ := by
    simp [GameEvent.stackSpellIdOf, GameEvent.announced, GameEvent.change]
  have h2 : GameEvent.rootCopiedSpellId #[GameEvent.announced turn ⟨r1⟩ (costs := #[.buyback])] ⟨r2⟩ = ⟨r2⟩ := by
    unfold GameEvent.rootCopiedSpellId
    rw [h1]
    simp [GameEvent.announced, GameEvent.change]
  unfold GameEvent.wasBuybackPaid
  rw [h1, h2]
  simp [GameEvent.announced, GameEvent.change, hbeq]

/-- CR 702.27a / 616.1e: Buyback's resolve-to-hand static replacement effect belongs to CR 616.1e
(`.other`), NOT a CR 614.15 / 616.1a self-replacement, so it competes with *Rest in Peace*,
Rebound, Adventure, Omen, and self-shuffle effects for controller choice. -/
theorem ReplacementKind.tier_buybackReturnToHand (oid : ObjectId) :
    (ReplacementKind.buybackReturnToHand oid).tier = .other := rfl

theorem ReplacementKind.tier_adventureExile (oid : ObjectId) (ctrl : PlayerId) :
    (ReplacementKind.adventureExile oid ctrl).tier = .other := rfl

theorem ReplacementKind.tier_omenShuffle (oid : ObjectId) :
    (ReplacementKind.omenShuffle oid).tier = .other := rfl

theorem Game.classifyReplKind_buybackReturnToHand (oid : ObjectId) :
    Game.classifyReplKind (.buybackReturnToHand oid) = .other := rfl

/-- CR 616.1e / 702.27a: Buyback and graveyard-to-exile replacements (*Rest in Peace*,
*Leyline of the Void*, *Dauthi Voidwalker*) do not commute, opening a CR 616.1e controller choice. -/
theorem Game.replacementPairCommutes_buyback_exileInsteadOfGraveyard_false
    (a b : ReplacementSpec) (oid : ObjectId) (oid? : Option ObjectId)
    (cw : Bool) (wc? : Option CounterKind) (oo? : Option PlayerId) (it : Bool)
    (ha : a.kind = .buybackReturnToHand oid)
    (hb : b.kind = .exileInsteadOfGraveyard oid? cw wc? oo? it) :
    Game.replacementPairCommutes (.replacement a) (.replacement b) = false := by
  simp [Game.replacementPairCommutes, Game.classifyReplKind, Game.replClassCommutes, ha, hb]

/-- CR 616.1e / 702.27a / 702.88a: Buyback and Rebound do not commute, opening a CR 616.1e
controller choice between returning to owner's hand and exiling with rebound. -/
theorem Game.replacementPairCommutes_buyback_reboundExile_false
    (a b : ReplacementSpec) (oid1 oid2 : ObjectId) (ctrl : PlayerId)
    (ha : a.kind = .buybackReturnToHand oid1)
    (hb : b.kind = .reboundExile oid2 ctrl) :
    Game.replacementPairCommutes (.replacement a) (.replacement b) = false := by
  simp [Game.replacementPairCommutes, Game.classifyReplKind, Game.replClassCommutes, ha, hb]

/-- CR 616.1e / 702.27a / 716.3d: Buyback and Adventure's exile-on-resolve do not commute. -/
theorem Game.replacementPairCommutes_buyback_adventureExile_false
    (a b : ReplacementSpec) (oid1 oid2 : ObjectId) (ctrl : PlayerId)
    (ha : a.kind = .buybackReturnToHand oid1)
    (hb : b.kind = .adventureExile oid2 ctrl) :
    Game.replacementPairCommutes (.replacement a) (.replacement b) = false := by
  simp [Game.replacementPairCommutes, Game.classifyReplKind, Game.replClassCommutes, ha, hb]

/-- CR 616.1e / 702.27a / 721.3d: Buyback and Omen's shuffle-on-resolve do not commute. -/
theorem Game.replacementPairCommutes_buyback_omenShuffle_false
    (a b : ReplacementSpec) (oid1 oid2 : ObjectId)
    (ha : a.kind = .buybackReturnToHand oid1)
    (hb : b.kind = .omenShuffle oid2) :
    Game.replacementPairCommutes (.replacement a) (.replacement b) = false := by
  simp [Game.replacementPairCommutes, Game.classifyReplKind, Game.replClassCommutes, ha, hb]

/-- CR 616.1e / 702.27a: Buyback and shuffle-into-library-instead-of-graveyard do not commute. -/
theorem Game.replacementPairCommutes_buyback_shuffleIntoLibrary_false
    (a b : ReplacementSpec) (oid1 oid2 : ObjectId) (rev : Bool)
    (ha : a.kind = .buybackReturnToHand oid1)
    (hb : b.kind = .shuffleIntoLibraryInsteadOfGraveyard oid2 rev) :
    Game.replacementPairCommutes (.replacement a) (.replacement b) = false := by
  simp [Game.replacementPairCommutes, Game.classifyReplKind, Game.replClassCommutes, ha, hb]

/-- CR 616.1e / 702.27a / 702.196a: Buyback and leave-stack exile replacements (*Beam me up*,
Flashback) are classified as non-commuting (with CR 616.1f re-applying stack-leave exile after
Buyback). -/
theorem Game.replacementPairCommutes_buyback_exileInsteadOfStackLeave_false
    (a b : ReplacementSpec) (oid : ObjectId) (oid? : Option ObjectId)
    (ha : a.kind = .buybackReturnToHand oid)
    (hb : b.kind = .exileInsteadOfStackLeave oid?) :
    Game.replacementPairCommutes (.replacement a) (.replacement b) = false := by
  simp [Game.replacementPairCommutes, Game.classifyReplKind, Game.replClassCommutes, ha, hb]

theorem remapProposalRepKind_buybackReturnToHand (ro : ObjectId → ObjectId) (oid : ObjectId) :
    Game.remapProposalRepKind ro (.buybackReturnToHand oid) = .buybackReturnToHand (ro oid) := rfl

theorem remapProposalRepKind_adventureExile (ro : ObjectId → ObjectId)
    (oid : ObjectId) (ctrl : PlayerId) :
    Game.remapProposalRepKind ro (.adventureExile oid ctrl) = .adventureExile (ro oid) ctrl := rfl

theorem remapProposalRepKind_omenShuffle (ro : ObjectId → ObjectId) (oid : ObjectId) :
    Game.remapProposalRepKind ro (.omenShuffle oid) = .omenShuffle (ro oid) := rfl

end Mtg.Engine
