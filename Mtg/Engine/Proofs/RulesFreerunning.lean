import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Deck
import Mtg.Engine.Game.Casting

/-!
# CR 702.173 Freerunning Contracts (`Mtg.Engine.Proofs.RulesFreerunning`)

Non-precompiled Tier-B kernel-checked theorem suite covering CR 702.173a (Freerunning),
CR 118.9a (alternative-cost exclusivity), CR 120.8 (prevented / zero damage), CR 612.2 / 613.1c
(Layer-3 text-change functoriality), CR 702.178b (castable-zone scope), and CR 903.3 / 903.4
(commander combat-damage qualification and Commander color identity):

- **AST, `AstTransform`, Layer-3 `HasTextChange`, Zone Scope, & Color Identity**:
  - `freerunning_applyTextChanges`, `freerunning_applyTextChanges_empty`,
    `mapKeywordAbility_freerunning`, `freerunningPaid_objRef`, `freerunningPaid_mapObjRef`
  - `freerunning_not_cumulative`, `merge_freerunning_dedup`
  - `keywordFunctionsInZone_freerunning_iff`
  - `keywordColors_freerunning`
- **CR 702.173a Combat-Damage Qualification Contracts (`isFreerunningQualifyingPacket`,
  `satisfiesFreerunningOnEvent`)**:
  - `isFreerunningQualifyingPacket_iff`: exact biconditional characterizing when a `DamagePacket`
    unlocks Freerunning for `p`.
  - `isFreerunningQualifyingPacket_noncombat`: noncombat damage never qualifies.
  - `isFreerunningQualifyingPacket_zero`: zero/prevented damage never qualifies (CR 120.8).
  - `isFreerunningQualifyingPacket_permanent_recipient`: damage to a creature or planeswalker
    never qualifies.
  - `isFreerunningQualifyingPacket_battle_recipient`: damage to a battle never qualifies.
  - `isFreerunningQualifyingPacket_other_controller`: damage dealt by an opponent's or
    Two-Headed Giant teammate's permanent never qualifies (CR 102.3 / 810.5).
  - `isFreerunningQualifyingPacket_noncreature`: noncreature source never qualifies.
  - `isFreerunningQualifyingPacket_neither_assassin_nor_commander`: non-Assassin non-commander
    creature never qualifies.
  - `isFreerunningQualifyingPacket_assassin_player`: any positive combat damage dealt to any
    player by an Assassin creature controlled by `p` qualifies.
  - `isFreerunningQualifyingPacket_commander_player`: any positive combat damage dealt to any
    player by a commander creature controlled by `p` qualifies (CR 903.3).
  - `satisfiesFreerunningOnEvent_engine`: engine events never satisfy Freerunning.
- **CR 702.173a / CR 118.9a Proposal & Cost-Option Contracts**:
  - `proposalFreerunningCosts_of_not_conditionMet`: no Freerunning costs when condition is unmet.
  - `proposalCanChooseFreerunning_of_not_conditionMet`: Freerunning prompt never offered when
    condition is unmet.
  - `proposalCanChooseFreerunning_of_chosenAltCast`: CR 118.9a exclusivity when another
    alternative cost is already chosen.
  - `proposalCanChooseFreerunning_of_forcedWithoutManaCost`: CR 118.9a exclusivity under
    forced `"without paying its mana cost"` casts.
  - `proposalCanChooseFreerunning_of_announced`: not re-offered after already announced.
  - `spellFreerunningCosts_empty`: cards without Freerunning yield `#[]`.
  - `spellFreerunningCosts_dedup_pair`: identical duplicate Freerunning costs deduplicate to a
    single option.
-/

namespace Mtg.Engine

/-! ### AST, `AstTransform`, Layer-3 `HasTextChange`, Zone Scope, & Color Identity -/

theorem freerunning_applyTextChanges (tcs : Array TextChange) (c : CostSpec) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.freerunning c) =
      KeywordAbility.freerunning (HasTextChange.applyTextChanges tcs c) := by
  change (if tcs.isEmpty then KeywordAbility.freerunning c
          else KeywordAbility.freerunning (HasTextChange.applyTextChanges tcs c)) = _
  split
  · rename_i hemp
    simp [HasTextChange.applyTextChanges, hemp]
  · rfl

theorem freerunning_applyTextChanges_empty (c : CostSpec) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.freerunning c) =
      KeywordAbility.freerunning c := rfl

theorem mapKeywordAbility_freerunning (tr : AstTransform) (c : CostSpec) :
    tr.mapKeywordAbility (.freerunning c) = .freerunning (tr.mapCostSpec c) := rfl

theorem freerunningPaid_objRef (obj : ObjectRef) :
    (CastContextPred.freerunningPaid obj).objRef = obj := rfl

theorem freerunningPaid_mapObjRef (f : ObjectRef → ObjectRef) (obj : ObjectRef) :
    (CastContextPred.freerunningPaid obj).mapObjRef f = .freerunningPaid (f obj) := rfl

theorem freerunning_not_cumulative (c : CostSpec) :
    (KeywordAbility.freerunning c).isCumulative = false := rfl

theorem merge_freerunning_dedup (c : CostSpec) (hbeq : (KeywordAbility.freerunning c == KeywordAbility.freerunning c) = true) :
    KeywordAbility.merge #[.freerunning c] #[.freerunning c] = #[.freerunning c] := by
  have hmem : (#[KeywordAbility.freerunning c]).contains (.freerunning c) = true := by
    simp [Array.contains, hbeq]
  simp [KeywordAbility.merge, KeywordAbility.add, KeywordAbility.isCumulative, hmem]

/-- CR 702.173a / 702.178b: `Freerunning [cost]` functions in battlefield and all castable
zones (`.hand`, `.graveyard`, `.exile`, `.command`, `.library`, `.stack`), and never in
`.ante` or `.outside`. -/
theorem keywordFunctionsInZone_freerunning_iff (zk : ZoneKind) (c : CostSpec) :
    Game.keywordFunctionsInZone zk (.freerunning c) =
      (zk == .battlefield || Game.isCastableZoneKind zk) := by
  cases zk <;> rfl

/-- CR 903.4: Mana symbols inside `Freerunning [cost]` contribute to Commander color identity
via `keywordColors`. -/
theorem keywordColors_freerunning (c : CostSpec) :
    keywordColors (.freerunning c) = costSpecColors c := rfl

/-! ### CR 702.173a Combat-Damage Qualification Contracts -/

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

theorem isFreerunningQualifyingPacket_iff (p : PlayerId) (pkt : DamagePacket) :
    isFreerunningQualifyingPacket p pkt = true ↔
      pkt.combat = true ∧
      pkt.amount > 0 ∧
      (∃ target : PlayerId, pkt.recipient = .player target) ∧
      pkt.source.controller = some p ∧
      pkt.source.types.contains .creature = true ∧
      (pkt.source.hasSubtype .assassin = true ∨ pkt.source.isCommander = true) := by
  unfold isFreerunningQualifyingPacket
  cases hrec : pkt.recipient with
  | player pid =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, optPlayerBeq_iff,
      DamageRecipient.player.injEq, exists_eq', and_true]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      exact ⟨h1, h2, trivial, h3, h4, h5⟩
    · rintro ⟨h1, h2, _, h3, h4, h5⟩
      exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  | permanent eo =>
    simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, false_iff, not_and]
    intro _ _ ⟨_, h⟩
    cases h
  | battle eo =>
    simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, false_iff, not_and]
    intro _ _ ⟨_, h⟩
    cases h

theorem isFreerunningQualifyingPacket_noncombat (p : PlayerId) (pkt : DamagePacket)
    (h : pkt.combat = false) :
    isFreerunningQualifyingPacket p pkt = false := by
  simp [isFreerunningQualifyingPacket, h]

theorem isFreerunningQualifyingPacket_zero (p : PlayerId) (pkt : DamagePacket)
    (h : pkt.amount = 0) :
    isFreerunningQualifyingPacket p pkt = false := by
  simp [isFreerunningQualifyingPacket, h]

theorem isFreerunningQualifyingPacket_permanent_recipient (p : PlayerId) (pkt : DamagePacket)
    (eo : EventObject) (h : pkt.recipient = .permanent eo) :
    isFreerunningQualifyingPacket p pkt = false := by
  simp [isFreerunningQualifyingPacket, h]

theorem isFreerunningQualifyingPacket_battle_recipient (p : PlayerId) (pkt : DamagePacket)
    (eo : EventObject) (h : pkt.recipient = .battle eo) :
    isFreerunningQualifyingPacket p pkt = false := by
  simp [isFreerunningQualifyingPacket, h]

theorem isFreerunningQualifyingPacket_other_controller (p : PlayerId) (pkt : DamagePacket)
    (h : pkt.source.controller ≠ some p) :
    isFreerunningQualifyingPacket p pkt = false := by
  cases hbeq : (pkt.source.controller == some p) with
  | false => simp [isFreerunningQualifyingPacket, hbeq]
  | true => exact absurd ((optPlayerBeq_iff _ _).mp hbeq) h

theorem isFreerunningQualifyingPacket_noncreature (p : PlayerId) (pkt : DamagePacket)
    (h : pkt.source.types.contains .creature = false) :
    isFreerunningQualifyingPacket p pkt = false := by
  simp [isFreerunningQualifyingPacket, h]

theorem isFreerunningQualifyingPacket_neither_assassin_nor_commander (p : PlayerId)
    (pkt : DamagePacket)
    (hAss : pkt.source.hasSubtype .assassin = false)
    (hCmd : pkt.source.isCommander = false) :
    isFreerunningQualifyingPacket p pkt = false := by
  simp [isFreerunningQualifyingPacket, hAss, hCmd]

theorem isFreerunningQualifyingPacket_assassin_player (p target : PlayerId) (pkt : DamagePacket)
    (hCombat : pkt.combat = true) (hAmt : pkt.amount > 0)
    (hRec : pkt.recipient = .player target) (hCtrl : pkt.source.controller = some p)
    (hCrea : pkt.source.types.contains .creature = true)
    (hAss : pkt.source.hasSubtype .assassin = true) :
    isFreerunningQualifyingPacket p pkt = true :=
  (isFreerunningQualifyingPacket_iff p pkt).mpr
    ⟨hCombat, hAmt, ⟨target, hRec⟩, hCtrl, hCrea, Or.inl hAss⟩

theorem isFreerunningQualifyingPacket_commander_player (p target : PlayerId) (pkt : DamagePacket)
    (hCombat : pkt.combat = true) (hAmt : pkt.amount > 0)
    (hRec : pkt.recipient = .player target) (hCtrl : pkt.source.controller = some p)
    (hCrea : pkt.source.types.contains .creature = true)
    (hCmd : pkt.source.isCommander = true) :
    isFreerunningQualifyingPacket p pkt = true :=
  (isFreerunningQualifyingPacket_iff p pkt).mpr
    ⟨hCombat, hAmt, ⟨target, hRec⟩, hCtrl, hCrea, Or.inr hCmd⟩

theorem satisfiesFreerunningOnEvent_engine (p : PlayerId) (turn : Nat) (ec : EngineChange)
    (b : Option BatchId) :
    satisfiesFreerunningOnEvent p (.engine turn ec b) = false := rfl

end GameEvent

/-! ### CR 702.173a / CR 118.9a Proposal & Cost-Option Contracts -/

theorem spellFreerunningCosts_empty (c : CardDef) (h : c.keywords = #[]) :
    Game.spellFreerunningCosts c = #[] := by
  simp [Game.spellFreerunningCosts, h]

theorem spellFreerunningCosts_dedup_pair (c : CardDef) (cs : CostSpec)
    (h : c.keywords = #[.freerunning cs, .freerunning cs])
    (hbeq : (cs == cs) = true) :
    Game.spellFreerunningCosts c = #[cs] := by
  have hmem : (#[cs]).contains cs = true := by simp [Array.contains, hbeq]
  simp [Game.spellFreerunningCosts, h, hmem]

namespace Game

theorem proposalFreerunningCosts_of_not_conditionMet (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace : CardDef)
    (h : g.freerunningConditionMet prop.caster = false) :
    g.proposalFreerunningCosts prop spell rawFace = #[] := by
  simp [proposalFreerunningCosts, h]

theorem proposalCanChooseFreerunning_of_not_conditionMet (g : Game) (prop : ProposedSpell)
    (h : g.freerunningConditionMet prop.caster = false) :
    g.proposalCanChooseFreerunning prop = false := by
  simp [proposalCanChooseFreerunning, h]

theorem proposalCanChooseFreerunning_of_chosenAltCast (g : Game) (prop : ProposedSpell)
    (alt : AlternativeCastChoice) (h : prop.chosenAltCast = some alt) :
    g.proposalCanChooseFreerunning prop = false := by
  simp [proposalCanChooseFreerunning, h]

theorem proposalCanChooseFreerunning_of_forcedWithoutManaCost (g : Game) (prop : ProposedSpell)
    (h : g.isForcedWithoutManaCostProposal prop = true) :
    g.proposalCanChooseFreerunning prop = false := by
  simp [proposalCanChooseFreerunning, h]

theorem proposalCanChooseFreerunning_of_announced (g : Game) (prop : ProposedSpell)
    (h : prop.freerunningAnnounced = true) :
    g.proposalCanChooseFreerunning prop = false := by
  simp [proposalCanChooseFreerunning, h]

end Game

end Mtg.Engine
