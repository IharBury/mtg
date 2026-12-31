import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Deck
import Mtg.Engine.Game.ActivationCosts.Reservations
import Mtg.Engine.Game.ManaAbilities.PlainTap
import Mtg.Engine.Proofs.CardAstContracts
import Mtg.Engine.Proofs.LayersLayer6

/-!
# CR 702.97 Scavenge Contracts (`Mtg.Engine.Proofs.RulesScavenge`)

Non-precompiled Tier-B kernel-checked formal contracts covering **CR 702.97 (Scavenge)**
(sole subrule **CR 702.97a**):

- **CR 702.97a / 612.2 / 903.4 AST, Tag Matching, `AstTransform`, Layer-3 Text Changes & Color Identity**:
  - `ParamKeywordTag.scavenge_oracleName`,
    `KeywordAbility.hasScavenge_iff_mem`, `KeywordAbility.scavengeCosts_singleton`,
    `KeywordAbility.hasTag_scavenge_eq_hasScavenge`,
    `scavenge_applyTextChanges`, `scavenge_applyTextChanges_empty`,
    `applyTextChanges_empty_grantScavengeEqualManaCost`,
    `mapKeywordAbility_scavenge`, `mapActivationMechanicTag_scavenge`,
    `keywordColors_scavenge`.
- **CR 613.1f / 702.97a Layer-6 Removals & Equal-to-Mana-Cost Static Classification**:
  - `Game.applyLayer6Removal_loseKeywords_scavenge_wildcard`,
    `Game.applyLayer6Removal_loseKeywords_scavenge_exact`,
    `Game.applyLayer6Removal_loseKeywords_scavenge_other_preserves`,
    `Game.staticAffectsL6_grantScavengeEqualManaCost`.
- **CR 702.97a / 113.6b,m / 108.2b / 109.5 (and CR 810.5 for Two-Headed Giant teammates)
  Activation Zone Enforcement (`Game.validateActivationZone`)**:
  - `Game.validateActivationZone_scavenge_err_of_not_owner_graveyard`,
    `Game.validateActivationZone_scavenge_err_of_not_owner`,
    `Game.validateActivationZone_scavenge_err_of_not_discardable`,
    `Game.validateActivationZone_scavenge_err_of_battlefield_cost`,
    `Game.validateActivationZone_scavenge_err_of_hand_cost`,
    `Game.validateActivationZone_scavenge_ok`.
- **CR 118.3 Disjoint Graveyard Cost Payment (`Game.costPickAllows`)**:
  - `Game.costPickAllows_exile_graveyard_self_false_of_exileGraveyardSource`,
    `Game.costPickAllows_putOnLibrary_graveyard_self_false_of_exileGraveyardSource`.
- **CR 208.3 / 608.2h / 107.1b / 702.97a Graveyard LKI Power Evaluation
  (`EvalExpr.viewStatWith?`)**:
  - `EvalExpr.viewStatWith?_lki_power_creature`,
    `EvalExpr.viewStatWith?_lki_power_noncreature_printed`,
    `EvalExpr.viewStatWith?_lki_power_noncreature_no_pt`,
    `scavenge_nonpos_power_toNat_zero`.
-/

namespace Mtg.Engine

private theorem playerId_beq_iff_sc (a b : PlayerId) : (a == b) = true ↔ a = b := by
  cases a with | mk x =>
  cases b with | mk y =>
    change (x == y) = true ↔ PlayerId.mk x = PlayerId.mk y
    simp

private theorem objectId_bne_self_sc (id : ObjectId) : (id != id) = false := by
  cases id with | mk n =>
    change (!(n == n)) = false
    simp

private theorem zone_beq_iff_sc (a b : Zone) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
    | (rename_i x y
       change (x == y) = true ↔ _
       rw [playerId_beq_iff_sc]
       exact ⟨fun h => by subst h; rfl, fun h => by injection h⟩)

private theorem zoneKind_beq_refl_sc (zk : ZoneKind) : (zk == zk) = true := by
  cases zk <;> rfl

/-! ### 1. CR 702.97a / 612.2 / 903.4 — AST, Tag Matching, `AstTransform`, Layer 3 & Color Identity -/

namespace ParamKeywordTag

/-- CR 702.97a: Canonical Oracle text name of `ParamKeywordTag.scavenge`. -/
theorem scavenge_oracleName : ParamKeywordTag.scavenge.oracleName = "scavenge" := rfl

end ParamKeywordTag

namespace KeywordAbility

/-- CR 702.97a: `KeywordAbility.scavengeCosts` extracts the sole cost from `#[.scavenge c]`. -/
theorem scavengeCosts_singleton (c : CostSpec) :
    KeywordAbility.scavengeCosts #[.scavenge c] = #[c] := rfl

/-- CR 702.97a: `KeywordAbility.hasScavenge ks = true` iff some `.scavenge c` belongs to `ks`. -/
theorem hasScavenge_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasScavenge ks = true ↔ ∃ c, KeywordAbility.scavenge c ∈ ks := by
  unfold hasScavenge
  rw [Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, hm⟩
    have hmem : ks[i]'hi ∈ ks := Array.getElem_mem hi
    cases hk : ks[i]'hi with
    | scavenge c => exact ⟨c, hk ▸ hmem⟩
    | _ => simp [hk] at hm
  · rintro ⟨c, hmem⟩
    have ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (Array.mem_toList_iff.mpr hmem)
    refine ⟨i, by simpa using hi, ?_⟩
    have hget : ks[i]'(by simpa using hi) = .scavenge c := by simpa using heq
    simp [hget]

/-- CR 702.97a: `hasTag ks (.param .scavenge)` equals `hasScavenge ks`. -/
theorem hasTag_scavenge_eq_hasScavenge (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param .scavenge) = KeywordAbility.hasScavenge ks := by
  unfold hasTag hasScavenge
  rw [← Array.any_toList, ← Array.any_toList]
  congr 1
  funext k
  cases k with
  | simple s =>
    cases s with
    | mechanic m => cases m <;> rfl
    | _ => rfl
  | _ => rfl

end KeywordAbility

/-- CR 612.2 / 613.1c / 702.97a: Layer-3 text-changing effects map structurally through
`KeywordAbility.scavenge c` into its cost (rewriting color/subtype words in non-mana costs
while leaving mana symbols unchanged). -/
theorem scavenge_applyTextChanges (tcs : Array TextChange) (c : CostSpec) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.scavenge c) =
      KeywordAbility.scavenge (HasTextChange.applyTextChanges tcs c) := by
  change (if tcs.isEmpty then KeywordAbility.scavenge c
          else KeywordAbility.scavenge (HasTextChange.applyTextChanges tcs c)) = _
  split
  · rename_i hemp
    simp [HasTextChange.applyTextChanges, hemp]
  · rfl

/-- CR 612.2 / 702.97a: Empty Layer-3 text changes leave `KeywordAbility.scavenge c` unchanged. -/
theorem scavenge_applyTextChanges_empty (c : CostSpec) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.scavenge c) =
      KeywordAbility.scavenge c := rfl

/-- CR 702.97a: `AstTransform.mapKeywordAbility` maps `.scavenge c` structurally over `c`. -/
theorem mapKeywordAbility_scavenge (tr : AstTransform) (c : CostSpec) :
    tr.mapKeywordAbility (.scavenge c) = .scavenge (tr.mapCostSpec c) := rfl

/-- CR 702.97a: `AstTransform.mapActivationMechanicTag` preserves `.scavenge`. -/
theorem mapActivationMechanicTag_scavenge (tr : AstTransform) :
    tr.mapActivationMechanicTag .scavenge = .scavenge := rfl

/-- CR 612.2 / 613.1c / 702.97a: Empty Layer-3 text changes leave
`ContinuousModification.grantScavengeEqualManaCost` unchanged. -/
theorem applyTextChanges_empty_grantScavengeEqualManaCost :
    HasTextChange.applyTextChanges #[] ContinuousModification.grantScavengeEqualManaCost =
      .grantScavengeEqualManaCost := rfl

/-- CR 903.4 / 702.97a: Colored mana symbols in `Scavenge [cost]` contribute to a card's
Commander color identity via `Deck.keywordColors`. -/
theorem keywordColors_scavenge (c : CostSpec) :
    keywordColors (.scavenge c) = costSpecColors c := rfl

/-! ### 2. CR 613.1f / 702.97a — Layer-6 Removals & Equal-to-Mana-Cost Static Classification -/

namespace Game

/-- CR 613.1f / 702.97a: Wildcard `loseKeywords #[.scavenge {}]` removes every `Scavenge [cost]`
instance from `st.kw`. -/
theorem applyLayer6Removal_loseKeywords_scavenge_wildcard (isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasScavenge
        (applyLayer6Removal true isOnBf (.loseKeywords #[.scavenge {}]) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hhas
  rw [KeywordAbility.hasScavenge_iff_mem] at hhas
  rcases hhas with ⟨c, hmem⟩
  rw [Array.mem_filter] at hmem
  rcases hmem with ⟨_, hkeep⟩
  simp [Array.isEmpty] at hkeep

/-- CR 613.1f / 702.97a: Selective `loseKeywords #[.scavenge c]` removes `.scavenge c` whenever
`c == c` holds (reflexive `BEq`). -/
theorem applyLayer6Removal_loseKeywords_scavenge_exact (isOnBf : Bool) (c : CostSpec)
    (hrefl : (c == c) = true) (st : Layer6State) :
    KeywordAbility.scavenge c ∉
      (applyLayer6Removal true isOnBf (.loseKeywords #[.scavenge c]) st).kw := by
  intro hmem
  dsimp only [applyLayer6Removal] at hmem
  simp only [↓reduceIte, Array.mem_filter] at hmem
  rcases hmem with ⟨_, hkeep⟩
  simp [hrefl] at hkeep

/-- CR 613.1f / 702.97a: Selective `loseKeywords #[.scavenge c₁]` preserves a distinct
`.scavenge c₂` instance when `c₁` is non-empty and `(c₁ == c₂) = false`. -/
theorem applyLayer6Removal_loseKeywords_scavenge_other_preserves (isOnBf : Bool)
    (c₁ c₂ : CostSpec) (hneEmpty : c₁.items.isEmpty = false) (hne : (c₁ == c₂) = false)
    (st : Layer6State) (hmem : KeywordAbility.scavenge c₂ ∈ st.kw) :
    KeywordAbility.scavenge c₂ ∈
      (applyLayer6Removal true isOnBf (.loseKeywords #[.scavenge c₁]) st).kw := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte, Array.mem_filter]
  refine ⟨hmem, ?_⟩
  simp [hneEmpty, hne]

/-- CR 613.1f / 702.97a: Static abilities with `ContinuousModification.grantScavengeEqualManaCost`
(e.g., *Varolz, the Scar-Striped*) are classified as Layer-6 keyword and general Layer-6 static
abilities affecting graveyard zones. -/
theorem staticAffectsL6_grantScavengeEqualManaCost (cond? : Option Condition)
    (pred : ObjectPred) :
    staticAffectsKeywordsL6 (.continuous cond? { zones := .yourGraveyard, pred } .grantScavengeEqualManaCost) = true ∧
    staticAffectsAnyL6 (.continuous cond? { zones := .yourGraveyard, pred } .grantScavengeEqualManaCost) = true ∧
    staticMayAffectZone .graveyard (.continuous cond? { zones := .yourGraveyard, pred } .grantScavengeEqualManaCost) = true := by
  refine ⟨?_, ?_, ?_⟩
  · simp [staticAffectsKeywordsL6, modAnyLeaf]
  · simp [staticAffectsAnyL6, modAnyLeaf]
  · simp [staticMayAffectZone, ZoneSetSpec.yourGraveyard, zoneKind_beq_refl_sc]

/-! ### 3. CR 702.97a / 113.6b,m / 108.2b / 109.5 (and 2HG CR 810.5) — Activation Zone Enforcement -/

private theorem scavengeAbility_isFromGraveyard (c : CostSpec) :
    (ActivatedAbility.scavengeAbility c).isFromGraveyard = true := by
  simp [ActivatedAbility.scavengeAbility, ActivatedAbility.isFromGraveyard,
    zoneKind_beq_refl_sc]

private theorem scavengeAbility_isFromExile (c : CostSpec) :
    (ActivatedAbility.scavengeAbility c).isFromExile = false := by
  simp [ActivatedAbility.scavengeAbility, ActivatedAbility.isFromExile] <;> decide

private theorem scavengeAbility_isFromCommand (c : CostSpec) :
    (ActivatedAbility.scavengeAbility c).activeZones.contains .command = false := by
  simp [ActivatedAbility.scavengeAbility] <;> decide

private theorem scavengeAbility_isFromHand_eq (c : CostSpec) :
    (ActivatedAbility.scavengeAbility c).isFromHand =
      (c.discardSource || c.exileSourceFromHand) := by
  have hmem : (ActivatedAbility.scavengeAbility c).activeZones.contains .hand = false := by
    simp [ActivatedAbility.scavengeAbility] <;> decide
  have hdisc : (ActivatedAbility.scavengeAbility c).cost.discardSource = c.discardSource := by
    simp [ActivatedAbility.scavengeAbility, CostSpec.discardSource, CostSpec.append, CostSpec.ofItem]
  have hex : (ActivatedAbility.scavengeAbility c).cost.exileSourceFromHand = c.exileSourceFromHand := by
    simp [ActivatedAbility.scavengeAbility, CostSpec.exileSourceFromHand, CostSpec.append,
      CostSpec.ofItem, ZoneSetSpec.yourGraveyard,
      show (ZoneKind.hand == ZoneKind.graveyard) = false from rfl]
  have hfc : (ActivatedAbility.scavengeAbility c).isForecast = false := rfl
  simp [ActivatedAbility.isFromHand, hmem, hdisc, hex, hfc]

/-- CR 702.97a / 113.6b,m: Activating a Scavenge ability on any object outside its owner's
graveyard (battlefield, hand, exile, library, stack, command, or another player's graveyard)
is rejected by `Game.validateActivationZone`. -/
theorem validateActivationZone_scavenge_err_of_not_owner_graveyard (g : Game) (p : PlayerId)
    (o : GameObject) (c : CostSpec) (isMana : Bool)
    (hz : o.zone ≠ .graveyard o.owner) :
    (g.validateActivationZone p o (ActivatedAbility.scavengeAbility c) isMana).isOk = false := by
  unfold validateActivationZone
  rw [scavengeAbility_isFromGraveyard c, scavengeAbility_isFromExile c,
      scavengeAbility_isFromCommand c]
  have hzne : (o.zone == .graveyard o.owner) = false :=
    Bool.eq_false_iff.mpr (fun h => hz ((zone_beq_iff_sc _ _).mp h))
  by_cases hhand : (ActivatedAbility.scavengeAbility c).isFromHand = true
  · simp [hhand]; rfl
  · have hhandF : (ActivatedAbility.scavengeAbility c).isFromHand = false :=
      Bool.eq_false_iff.mpr hhand
    by_cases hbf : (ActivatedAbility.scavengeAbility c).needsBattlefieldSource = true
    · simp [hhandF, hbf]; rfl
    · have hbfF : (ActivatedAbility.scavengeAbility c).needsBattlefieldSource = false :=
        Bool.eq_false_iff.mpr hbf
      simp [hhandF, hbfF, hzne]; rfl

/-- CR 702.97a / 109.5: A player cannot activate Scavenge on a card owned by another
player (including a duel opponent, and in Two-Headed Giant a teammate since teammates
do not share cards or graveyards under CR 810.5). -/
theorem validateActivationZone_scavenge_err_of_not_owner (g : Game) (p : PlayerId)
    (o : GameObject) (c : CostSpec) (isMana : Bool)
    (ho : o.owner ≠ p) :
    (g.validateActivationZone p o (ActivatedAbility.scavengeAbility c) isMana).isOk = false := by
  unfold validateActivationZone
  rw [scavengeAbility_isFromGraveyard c, scavengeAbility_isFromExile c,
      scavengeAbility_isFromCommand c]
  have hone : (o.owner == p) = false :=
    Bool.eq_false_iff.mpr (fun h => ho ((playerId_beq_iff_sc _ _).mp h))
  by_cases hhand : (ActivatedAbility.scavengeAbility c).isFromHand = true
  · simp [hhand]; rfl
  · have hhandF : (ActivatedAbility.scavengeAbility c).isFromHand = false :=
      Bool.eq_false_iff.mpr hhand
    by_cases hbf : (ActivatedAbility.scavengeAbility c).needsBattlefieldSource = true
    · simp [hhandF, hbf]; rfl
    · have hbfF : (ActivatedAbility.scavengeAbility c).needsBattlefieldSource = false :=
        Bool.eq_false_iff.mpr hbf
      simp [hhandF, hbfF, hone]; rfl

/-- CR 702.97a / 108.2b / 111.6: Tokens and non-card objects cannot activate Scavenge. -/
theorem validateActivationZone_scavenge_err_of_not_discardable (g : Game) (p : PlayerId)
    (o : GameObject) (c : CostSpec) (isMana : Bool)
    (hnd : isDiscardableCard o = false) :
    (g.validateActivationZone p o (ActivatedAbility.scavengeAbility c) isMana).isOk = false := by
  unfold validateActivationZone
  rw [scavengeAbility_isFromGraveyard c, scavengeAbility_isFromExile c,
      scavengeAbility_isFromCommand c]
  by_cases hhand : (ActivatedAbility.scavengeAbility c).isFromHand = true
  · simp [hhand]; rfl
  · have hhandF : (ActivatedAbility.scavengeAbility c).isFromHand = false :=
      Bool.eq_false_iff.mpr hhand
    by_cases hbf : (ActivatedAbility.scavengeAbility c).needsBattlefieldSource = true
    · simp [hhandF, hbf]; rfl
    · have hbfF : (ActivatedAbility.scavengeAbility c).needsBattlefieldSource = false :=
        Bool.eq_false_iff.mpr hbf
      simp [hhandF, hbfF, hnd]; rfl

/-- CR 702.97a / 118.3: A Scavenge ability whose cost requires a battlefield source action
(e.g., `{T}`, sacrificing this permanent, or exiling from the battlefield) is rejected. -/
theorem validateActivationZone_scavenge_err_of_battlefield_cost (g : Game) (p : PlayerId)
    (o : GameObject) (c : CostSpec) (isMana : Bool)
    (hbf : (ActivatedAbility.scavengeAbility c).needsBattlefieldSource = true) :
    (g.validateActivationZone p o (ActivatedAbility.scavengeAbility c) isMana).isOk = false := by
  unfold validateActivationZone
  rw [scavengeAbility_isFromGraveyard c, scavengeAbility_isFromExile c,
      scavengeAbility_isFromCommand c, hbf]
  by_cases hhand : (ActivatedAbility.scavengeAbility c).isFromHand = true
  · simp [hhand]; rfl
  · have hhandF : (ActivatedAbility.scavengeAbility c).isFromHand = false :=
      Bool.eq_false_iff.mpr hhand
    simp [hhandF]; rfl

/-- CR 702.97a / 118.3: A Scavenge ability whose cost requires discarding this card or exiling
this card from hand is rejected as a conflicting activation zone. -/
theorem validateActivationZone_scavenge_err_of_hand_cost (g : Game) (p : PlayerId)
    (o : GameObject) (c : CostSpec) (isMana : Bool)
    (hhand : c.discardSource = true ∨ c.exileSourceFromHand = true) :
    (g.validateActivationZone p o (ActivatedAbility.scavengeAbility c) isMana).isOk = false := by
  unfold validateActivationZone
  have hfh : (ActivatedAbility.scavengeAbility c).isFromHand = true := by
    rw [scavengeAbility_isFromHand_eq c]
    rcases hhand with h | h <;> simp [h]
  rw [scavengeAbility_isFromGraveyard c, hfh]
  simp; rfl

/-- CR 702.97a: A non-token card in `p`'s own graveyard passes `Game.validateActivationZone`
for `ActivatedAbility.scavengeAbility c` whenever `c` introduces no conflicting hand or
battlefield self-zone cost. -/
theorem validateActivationZone_scavenge_ok (g : Game) (p : PlayerId) (o : GameObject)
    (c : CostSpec) (isMana : Bool)
    (hz : o.zone = .graveyard p) (ho : o.owner = p) (hd : isDiscardableCard o = true)
    (hdisc : c.discardSource = false) (hhandEx : c.exileSourceFromHand = false)
    (hbf : (ActivatedAbility.scavengeAbility c).needsBattlefieldSource = false) :
    g.validateActivationZone p o (ActivatedAbility.scavengeAbility c) isMana = .ok () := by
  unfold validateActivationZone
  have hfh : (ActivatedAbility.scavengeAbility c).isFromHand = false := by
    rw [scavengeAbility_isFromHand_eq c, hdisc, hhandEx]
    rfl
  rw [scavengeAbility_isFromGraveyard c, scavengeAbility_isFromExile c,
      scavengeAbility_isFromCommand c, hfh, hbf]
  have hzeq : (o.zone == .graveyard o.owner) = true := (zone_beq_iff_sc _ _).mpr (by rw [hz, ho])
  have hoeq : (o.owner == p) = true := (playerId_beq_iff_sc _ _).mpr ho
  simp [hzeq, hoeq, hd]
  rfl

/-! ### 4. CR 118.3 — Disjoint Graveyard Cost Payment -/

/-- CR 118.3 / 702.97a: When `exileGraveyardSource = true` (as on Scavenge), a card in `p`'s
graveyard cannot also be chosen to pay an `"Exile [count] card(s) from your graveyard"` cost
pick on its own activation. -/
theorem costPickAllows_exile_graveyard_self_false_of_exileGraveyardSource
    (g : Game) (p : PlayerId) (o : GameObject) (cnt : CostCountSpec)
    (pred : ObjectPred) (isCE : Bool)
    (tapSrc sacSrc discSrc : Bool)
    (hgy : o.zone = .graveyard p) :
    g.costPickAllows p (some o.id)
      (.custom (.exile cnt .yourGraveyard (.filter pred) isCE)) o
      (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
      (discardOrExileHandSource := discSrc) (exileGraveyardSource := true) = false := by
  unfold costPickAllows costItemAllowsObject
  simp [ZoneSetSpec.yourGraveyard, objectId_bne_self_sc, hgy, GameObject.isOnBattlefield,
    show (ZoneKind.hand == ZoneKind.graveyard) = false from rfl,
    show (ZoneKind.battlefield == ZoneKind.graveyard) = false from rfl,
    show (ZoneKind.stack == ZoneKind.graveyard) = false from rfl]

/-- CR 118.3 / 702.97a: When `exileGraveyardSource = true` (as on Scavenge), a card in `p`'s
graveyard cannot also be chosen to pay a `"Put [count] card(s) from your graveyard on ...
library"` cost pick on its own activation. -/
theorem costPickAllows_putOnLibrary_graveyard_self_false_of_exileGraveyardSource
    (g : Game) (p : PlayerId) (o : GameObject) (cnt : CostCountSpec)
    (pred : ObjectPred) (pos : LibraryPosition)
    (tapSrc sacSrc discSrc : Bool)
    (hgy : o.zone = .graveyard p) :
    g.costPickAllows p (some o.id)
      (.custom (.putOnLibrary cnt .yourGraveyard (.filter pred) pos)) o
      (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
      (discardOrExileHandSource := discSrc) (exileGraveyardSource := true) = false := by
  unfold costPickAllows costItemAllowsObject
  simp [ZoneSetSpec.yourGraveyard, objectId_bne_self_sc, hgy, GameObject.isOnBattlefield,
    show (ZoneKind.hand == ZoneKind.graveyard) = false from rfl,
    show (ZoneKind.battlefield == ZoneKind.graveyard) = false from rfl]

end Game

/-! ### 5. CR 208.3 / 608.2h / 107.1b / 702.97a — Graveyard LKI Power Evaluation -/

namespace EvalExpr

/-- CR 608.2h / 702.97a: Evaluating `.power` on an LKI snapshot `eo` of an exiled creature card
returns `eo.power` (the power of the card as it last existed in the graveyard, including any
Layer 7a characteristic-defining ability evaluated in `Game.snapshot`). -/
theorem viewStatWith?_lki_power_creature (ops : CharacteristicOps) (st : Game) (eo : EventObject)
    (hcrea : eo.hasType .creature = true) :
    viewStatWith? ops st (.lki eo) .power = eo.power := by
  simp [viewStatWith?, hcrea]

/-- CR 208.3 / 608.2h / 702.97a: Evaluating `.power` on an LKI snapshot `eo` of a noncreature
card in a graveyard that has a printed power box (e.g. a Vehicle) returns `eo.power` (falling
back to printed `powerValue`). -/
theorem viewStatWith?_lki_power_noncreature_printed (ops : CharacteristicOps) (st : Game)
    (eo : EventObject) (p : PlayerId)
    (hnotCrea : eo.hasType .creature = false)
    (hz : eo.zone = .graveyard p)
    (hprinted : ((eo.copiable.orElse (fun _ => eo.printed)).bind (·.power)).isSome = true) :
    viewStatWith? ops st (.lki eo) .power =
      eo.power.orElse (fun _ => (eo.copiable.orElse (fun _ => eo.printed)).bind (·.powerValue)) := by
  have hprinted' : ((eo.copiable.or eo.printed).bind (·.power)).isSome = true := by
    simpa [Option.orElse_eq_or] using hprinted
  simp [viewStatWith?, hnotCrea, hz, hprinted',
    show (Zone.graveyard p != Zone.battlefield) = true from rfl,
    show (Zone.graveyard p == Zone.stack) = false from rfl]

/-- CR 208.3 / 608.2h / 702.97a: Evaluating `.power` on an LKI snapshot `eo` of a noncreature
card in a graveyard without a power/toughness box returns `none` (so Scavenge puts `0` counters). -/
theorem viewStatWith?_lki_power_noncreature_no_pt (ops : CharacteristicOps) (st : Game)
    (eo : EventObject)
    (hnotCrea : eo.hasType .creature = false)
    (hnoPt : ((eo.copiable.orElse (fun _ => eo.printed)).bind (·.power)).isSome = false) :
    viewStatWith? ops st (.lki eo) .power = none := by
  have hnoPt' : ((eo.copiable.or eo.printed).bind (·.power)).isSome = false := by
    simpa [Option.orElse_eq_or] using hnoPt
  simp [viewStatWith?, hnotCrea, hnoPt']

end EvalExpr

/-- CR 107.1b / 702.97a: Non-positive power (`≤ 0`, including negative power such as `-1`)
converts via `Int.toNat` to `0`, so Scavenge places zero `+1/+1` counters and emits no
counter-placement events. -/
theorem scavenge_nonpos_power_toNat_zero (pw : Int) (hle : pw ≤ 0) :
    pw.toNat = 0 := by
  omega

end Mtg.Engine
