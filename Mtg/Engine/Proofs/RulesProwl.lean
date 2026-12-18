import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Deck
import Mtg.Engine.Game.Casting

/-!
# CR 702.76 Prowl Contracts (`Mtg.Engine.Proofs.RulesProwl`)

Non-precompiled Tier-B kernel-checked theorem suite covering CR 702.76a (Prowl),
CR 118.9a (alternative-cost exclusivity), CR 120.8 (prevented / zero damage), CR 205.3m
(creature-subtype matching vs. non-creature subtype exclusion), CR 612.2 / 613.1c (Layer-3
text-change functoriality), CR 613.1f (Layer-6 keyword removal), CR 113.6 / 702.178b
(zone scope), CR 102.3 / 109.5 / 810.5 (controller isolation from opponents and Two-Headed
Giant teammates), and CR 903.4 (Commander color identity):

- **AST, `AstTransform`, Layer-3 `HasTextChange`, Zone Scope, Layer-6 Removal, & Color Identity**:
  - `prowl_applyTextChanges`, `prowl_applyTextChanges_empty`,
    `mapKeywordAbility_prowl`, `prowlPaid_objRef`, `prowlPaid_mapObjRef`
  - `prowl_not_cumulative`, `merge_prowl_dedup`
  - `keywordFunctionsInZone_prowl_iff`
  - `applyLayer6Removal_loseKeywords_prowl_wildcard`,
    `applyLayer6Removal_loseKeywords_prowl_exact`,
    `applyLayer6Removal_loseKeywords_prowl_other_preserves`
  - `keywordColors_prowl`
- **CR 702.76a Combat-Damage Qualification Contracts (`isProwlQualifyingPacket`,
  `satisfiesProwlOnEvent`, `dealtCombatDamageToPlayerBySharedCreatureTypeThisTurn`,
  `castForProwl`)**:
  - `isProwlQualifyingPacket_iff`: exact biconditional characterizing when a `DamagePacket`
    unlocks Prowl for caster `p` and stack subtypes `spellSubtypes`.
  - `isProwlQualifyingPacket_noncombat`: noncombat damage never qualifies.
  - `isProwlQualifyingPacket_zero`: zero/prevented damage never qualifies (CR 120.8).
  - `isProwlQualifyingPacket_permanent_recipient`: combat damage to a creature or planeswalker
    never qualifies.
  - `isProwlQualifyingPacket_battle_recipient`: combat damage to a battle never qualifies.
  - `isProwlQualifyingPacket_other_controller`: combat damage dealt by an opponent's or
    Two-Headed Giant teammate's source never qualifies (CR 102.3 / 109.5 / 810.5).
  - `isProwlQualifyingPacket_empty_subtypes`: a spell with no subtypes never unlocks Prowl.
  - `isProwlQualifyingPacket_noncreature_subtypes_only`: sharing only non-creature subtypes
    (such as land, artifact, enchantment, or spell subtypes) never unlocks Prowl (CR 205.3m).
  - `isProwlQualifyingPacket_no_shared_creature_type`: a source lacking every creature subtype
    of the spell never qualifies.
  - `isProwlQualifyingPacket_shared_creature_type_player`: any positive combat damage dealt to
    any player by a source controlled by `p` sharing a creature subtype with the spell qualifies
    (CR 702.76a, covering Creature and Kindred spells and sources regardless of card type).
  - `satisfiesProwlOnEvent_engine`: engine events never satisfy Prowl.
  - `dealtCombatDamageToPlayerBySharedCreatureTypeThisTurn_empty`: empty event logs never
    satisfy Prowl.
  - `castForProwl_empty`: empty event logs yield `castForProwl = false`.
- **CR 702.76a / CR 118.9a Proposal & Cost-Option Contracts**:
  - `spellProwlCosts_empty`: cards without Prowl yield `#[]`.
  - `spellProwlCosts_dedup_pair`: identical duplicate Prowl costs deduplicate to a single option.
  - `proposalProwlCosts_of_not_conditionMet`: no Prowl costs when condition is unmet.
  - `proposalCanChooseProwl_of_not_conditionMet`: Prowl prompt never offered when condition is
    unmet for `spell`.
  - `proposalCanChooseProwl_of_chosenAltCast`: CR 118.9a exclusivity when another alternative
    cost is already chosen.
  - `proposalCanChooseProwl_of_forcedWithoutManaCost`: CR 118.9a exclusivity under forced
    `"without paying its mana cost"` casts.
  - `proposalCanChooseProwl_of_announced`: not re-offered after already announced.
  - `proposalCanChooseProwl_of_flashback`: CR 118.9a exclusivity when casting via Flashback.
  - `proposalCanChooseProwl_of_harmonize`: CR 118.9a exclusivity when casting via Harmonize.
-/

namespace Mtg.Engine

/-! ### AST, `AstTransform`, Layer-3 `HasTextChange`, Zone Scope, Layer-6 Removal, & Color Identity -/

theorem prowl_applyTextChanges (tcs : Array TextChange) (c : CostSpec) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.prowl c) =
      KeywordAbility.prowl (HasTextChange.applyTextChanges tcs c) := by
  change (if tcs.isEmpty then KeywordAbility.prowl c
          else KeywordAbility.prowl (HasTextChange.applyTextChanges tcs c)) = _
  split
  · rename_i hemp
    simp [HasTextChange.applyTextChanges, hemp]
  · rfl

theorem prowl_applyTextChanges_empty (c : CostSpec) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.prowl c) =
      KeywordAbility.prowl c := rfl

theorem mapKeywordAbility_prowl (tr : AstTransform) (c : CostSpec) :
    tr.mapKeywordAbility (.prowl c) = .prowl (tr.mapCostSpec c) := rfl

theorem prowlPaid_objRef (obj : ObjectRef) :
    (CastContextPred.prowlPaid obj).objRef = obj := rfl

theorem prowlPaid_mapObjRef (f : ObjectRef → ObjectRef) (obj : ObjectRef) :
    (CastContextPred.prowlPaid obj).mapObjRef f = .prowlPaid (f obj) := rfl

theorem prowl_not_cumulative (c : CostSpec) :
    (KeywordAbility.prowl c).isCumulative = false := rfl

theorem merge_prowl_dedup (c : CostSpec)
    (hbeq : (KeywordAbility.prowl c == KeywordAbility.prowl c) = true) :
    KeywordAbility.merge #[.prowl c] #[.prowl c] = #[.prowl c] := by
  have hmem : (#[KeywordAbility.prowl c]).contains (.prowl c) = true := by
    simp [Array.contains, hbeq]
  simp [KeywordAbility.merge, KeywordAbility.add, KeywordAbility.isCumulative, hmem]

/-- CR 113.6 / 702.76a / 702.178b: `Prowl [cost]` functions in battlefield and all castable
zones (`.hand`, `.graveyard`, `.exile`, `.command`, `.library`, `.stack`), and never in
`.ante` or `.outside`. -/
theorem keywordFunctionsInZone_prowl_iff (zk : ZoneKind) (c : CostSpec) :
    Game.keywordFunctionsInZone zk (.prowl c) =
      (zk == .battlefield || Game.isCastableZoneKind zk) := by
  cases zk <;> rfl

/-- CR 613.1f / 702.76a: Layer-6 wildcard `.loseKeywords #[.prowl {}]` strips every `Prowl`
instance from `st.kw`. -/
theorem applyLayer6Removal_loseKeywords_prowl_wildcard (isOnBf : Bool) (c : CostSpec)
    (st : Game.Layer6State) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.prowl {}])
      { st with kw := #[.prowl c] }).kw = #[] := by
  simp [Game.applyLayer6Removal]

/-- CR 613.1f / 702.76a: Layer-6 exact `.loseKeywords #[.prowl c]` strips a matching
`Prowl` instance when `c == c`. -/
theorem applyLayer6Removal_loseKeywords_prowl_exact (isOnBf : Bool) (c : CostSpec)
    (st : Game.Layer6State) (hbeq : (c == c) = true) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.prowl c])
      { st with kw := #[.prowl c] }).kw = #[] := by
  simp [Game.applyLayer6Removal, hbeq]

/-- CR 613.1f / 702.76a: Layer-6 `.loseKeywords #[.prowl c₁]` with a non-empty `c₁` preserves
a distinct `Prowl c₂` instance when `(c₁ == c₂) = false`. -/
theorem applyLayer6Removal_loseKeywords_prowl_other_preserves (isOnBf : Bool)
    (c₁ c₂ : CostSpec) (st : Game.Layer6State)
    (hne : c₁.items.isEmpty = false) (hdiff : (c₁ == c₂) = false) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.prowl c₁])
      { st with kw := #[.prowl c₂] }).kw = #[.prowl c₂] := by
  simp [Game.applyLayer6Removal, hne, hdiff]

/-- CR 903.4: Mana symbols inside `Prowl [cost]` contribute to Commander color identity
via `keywordColors`. -/
theorem keywordColors_prowl (c : CostSpec) :
    keywordColors (.prowl c) = costSpecColors c := rfl

/-! ### CR 702.76a Combat-Damage Qualification Contracts -/

namespace GameEvent

private theorem optPlayerBeq_iff (a b : Option PlayerId) : (a == b) = true ↔ a = b := by
  cases a with
  | none => cases b <;> simp
  | some p1 =>
    cases b with
    | none => simp
    | some p2 =>
      cases p1 with | mk x =>
      cases p2 with | mk y =>
      change (x == y) = true ↔ some (PlayerId.mk x) = some (PlayerId.mk y)
      simp [beq_iff_eq]

private theorem array_any_eq_true_iff {α : Type} (xs : Array α) (f : α → Bool) :
    xs.any f = true ↔ ∃ x ∈ xs, f x = true := by
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hfx⟩
    exact ⟨x, Array.mem_toList_iff.mp hx, hfx⟩
  · rintro ⟨x, hx, hfx⟩
    exact ⟨x, Array.mem_toList_iff.mpr hx, hfx⟩

theorem isProwlQualifyingPacket_iff (p : PlayerId) (spellSubtypes : Array CardSubtype)
    (pkt : DamagePacket) :
    isProwlQualifyingPacket p spellSubtypes pkt = true ↔
      pkt.combat = true ∧
      pkt.amount > 0 ∧
      (∃ target : PlayerId, pkt.recipient = .player target) ∧
      pkt.source.controller = some p ∧
      (∃ s ∈ spellSubtypes, s.isCreatureType = true ∧ pkt.source.hasSubtype s = true) := by
  unfold isProwlQualifyingPacket
  cases hrec : pkt.recipient with
  | player pid =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, optPlayerBeq_iff,
      array_any_eq_true_iff, DamageRecipient.player.injEq, exists_eq', and_true]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, trivial, h3, h4⟩
    · rintro ⟨h1, h2, _, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  | permanent eo =>
    simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, false_iff, not_and]
    intro _ _ ⟨_, h⟩
    cases h
  | battle eo =>
    simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, false_iff, not_and]
    intro _ _ ⟨_, h⟩
    cases h

theorem isProwlQualifyingPacket_noncombat (p : PlayerId) (spellSubtypes : Array CardSubtype)
    (pkt : DamagePacket) (h : pkt.combat = false) :
    isProwlQualifyingPacket p spellSubtypes pkt = false := by
  simp [isProwlQualifyingPacket, h]

theorem isProwlQualifyingPacket_zero (p : PlayerId) (spellSubtypes : Array CardSubtype)
    (pkt : DamagePacket) (h : pkt.amount = 0) :
    isProwlQualifyingPacket p spellSubtypes pkt = false := by
  simp [isProwlQualifyingPacket, h]

theorem isProwlQualifyingPacket_permanent_recipient (p : PlayerId)
    (spellSubtypes : Array CardSubtype) (pkt : DamagePacket)
    (eo : EventObject) (h : pkt.recipient = .permanent eo) :
    isProwlQualifyingPacket p spellSubtypes pkt = false := by
  simp [isProwlQualifyingPacket, h]

theorem isProwlQualifyingPacket_battle_recipient (p : PlayerId)
    (spellSubtypes : Array CardSubtype) (pkt : DamagePacket)
    (eo : EventObject) (h : pkt.recipient = .battle eo) :
    isProwlQualifyingPacket p spellSubtypes pkt = false := by
  simp [isProwlQualifyingPacket, h]

theorem isProwlQualifyingPacket_other_controller (p : PlayerId)
    (spellSubtypes : Array CardSubtype) (pkt : DamagePacket)
    (h : pkt.source.controller ≠ some p) :
    isProwlQualifyingPacket p spellSubtypes pkt = false := by
  cases hbeq : (pkt.source.controller == some p) with
  | false => simp [isProwlQualifyingPacket, hbeq]
  | true => exact absurd ((optPlayerBeq_iff _ _).mp hbeq) h

theorem isProwlQualifyingPacket_empty_subtypes (p : PlayerId) (pkt : DamagePacket) :
    isProwlQualifyingPacket p #[] pkt = false := by
  simp [isProwlQualifyingPacket]

/-- CR 205.3m / 702.76a: Sharing only non-creature subtypes (such as land, artifact, enchantment,
or spell subtypes) never unlocks Prowl. -/
theorem isProwlQualifyingPacket_noncreature_subtypes_only (p : PlayerId)
    (spellSubtypes : Array CardSubtype) (pkt : DamagePacket)
    (hNonCrea : ∀ s ∈ spellSubtypes, s.isCreatureType = false) :
    isProwlQualifyingPacket p spellSubtypes pkt = false := by
  cases hq : isProwlQualifyingPacket p spellSubtypes pkt with
  | false => rfl
  | true =>
    rcases (isProwlQualifyingPacket_iff p spellSubtypes pkt).mp hq with
      ⟨_, _, _, _, ⟨s, hs, hcr, _⟩⟩
    exact absurd hcr (by rw [hNonCrea s hs]; decide)

theorem isProwlQualifyingPacket_no_shared_creature_type (p : PlayerId)
    (spellSubtypes : Array CardSubtype) (pkt : DamagePacket)
    (hNoShare : ∀ s ∈ spellSubtypes, s.isCreatureType = true → pkt.source.hasSubtype s = false) :
    isProwlQualifyingPacket p spellSubtypes pkt = false := by
  cases hq : isProwlQualifyingPacket p spellSubtypes pkt with
  | false => rfl
  | true =>
    rcases (isProwlQualifyingPacket_iff p spellSubtypes pkt).mp hq with
      ⟨_, _, _, _, ⟨s, hs, hcr, hsrc⟩⟩
    exact absurd hsrc (by rw [hNoShare s hs hcr]; decide)

theorem isProwlQualifyingPacket_shared_creature_type_player (p target : PlayerId)
    (spellSubtypes : Array CardSubtype) (pkt : DamagePacket) (s : CardSubtype)
    (hCombat : pkt.combat = true) (hAmt : pkt.amount > 0)
    (hRec : pkt.recipient = .player target) (hCtrl : pkt.source.controller = some p)
    (hMem : s ∈ spellSubtypes) (hCrea : s.isCreatureType = true)
    (hSrc : pkt.source.hasSubtype s = true) :
    isProwlQualifyingPacket p spellSubtypes pkt = true :=
  (isProwlQualifyingPacket_iff p spellSubtypes pkt).mpr
    ⟨hCombat, hAmt, ⟨target, hRec⟩, hCtrl, ⟨s, hMem, hCrea, hSrc⟩⟩

theorem satisfiesProwlOnEvent_engine (p : PlayerId) (spellSubtypes : Array CardSubtype)
    (turn : Nat) (ec : EngineChange) (b : Option BatchId) :
    satisfiesProwlOnEvent p spellSubtypes (.engine turn ec b) = false := rfl

theorem dealtCombatDamageToPlayerBySharedCreatureTypeThisTurn_empty (turn : Nat) (p : PlayerId)
    (spellSubtypes : Array CardSubtype) :
    dealtCombatDamageToPlayerBySharedCreatureTypeThisTurn #[] turn p spellSubtypes = false := by
  simp [dealtCombatDamageToPlayerBySharedCreatureTypeThisTurn, anyTurnRange]

theorem castForProwl_empty (spell : ObjectId) :
    castForProwl #[] spell = false := by
  simp [castForProwl]

end GameEvent

/-! ### CR 702.76a / CR 118.9a Proposal & Cost-Option Contracts -/

theorem spellProwlCosts_empty (c : CardDef) (h : c.keywords = #[]) :
    Game.spellProwlCosts c = #[] := by
  simp [Game.spellProwlCosts, h]

theorem spellProwlCosts_dedup_pair (c : CardDef) (cs : CostSpec)
    (h : c.keywords = #[.prowl cs, .prowl cs])
    (hbeq : (cs == cs) = true) :
    Game.spellProwlCosts c = #[cs] := by
  have hmem : (#[cs]).contains cs = true := by simp [Array.contains, hbeq]
  simp [Game.spellProwlCosts, h, hmem]

namespace Game

theorem proposalProwlCosts_of_not_conditionMet (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace : CardDef)
    (h : g.prowlConditionMet prop.caster spell = false) :
    g.proposalProwlCosts prop spell rawFace = #[] := by
  simp [proposalProwlCosts, h]

theorem proposalCanChooseProwl_of_not_conditionMet (g : Game) (prop : ProposedSpell)
    (spell : GameObject)
    (hfind : g.findObject? prop.spellId = some spell)
    (h : g.prowlConditionMet prop.caster spell = false) :
    g.proposalCanChooseProwl prop = false := by
  simp [proposalCanChooseProwl, hfind, h]

theorem proposalCanChooseProwl_of_chosenAltCast (g : Game) (prop : ProposedSpell)
    (alt : AlternativeCastChoice) (h : prop.chosenAltCast = some alt) :
    g.proposalCanChooseProwl prop = false := by
  simp [proposalCanChooseProwl, h]

theorem proposalCanChooseProwl_of_forcedWithoutManaCost (g : Game) (prop : ProposedSpell)
    (h : g.isForcedWithoutManaCostProposal prop = true) :
    g.proposalCanChooseProwl prop = false := by
  simp [proposalCanChooseProwl, h]

theorem proposalCanChooseProwl_of_announced (g : Game) (prop : ProposedSpell)
    (h : prop.prowlAnnounced = true) :
    g.proposalCanChooseProwl prop = false := by
  simp [proposalCanChooseProwl, h]

theorem proposalCanChooseProwl_of_flashback (g : Game) (prop : ProposedSpell)
    (h : GameEvent.castWithFlashback g.events prop.spellId = true) :
    g.proposalCanChooseProwl prop = false := by
  simp [proposalCanChooseProwl, h]

theorem proposalCanChooseProwl_of_harmonize (g : Game) (prop : ProposedSpell)
    (h : GameEvent.castWithHarmonize g.events prop.spellId = true) :
    g.proposalCanChooseProwl prop = false := by
  simp [proposalCanChooseProwl, h]

end Game

end Mtg.Engine
