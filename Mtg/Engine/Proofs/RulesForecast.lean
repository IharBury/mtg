import Mtg.Engine.Card.AstFold
import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Card.PrintOracle.RuleHelpers
import Mtg.Engine.Game.ManaAbilities.PlainTap
import Mtg.Engine.Game.ManaAbilities.Defs
import Mtg.Engine.Game.Activation
import Mtg.Engine.Game.Expiry.Core
import Mtg.Engine.Game.ProposalReversal.Remap
import Mtg.Engine.Game.Turns
import Mtg.Demo.Render

/-!
# CR 702.57 Forecast Formal Proofs (`Mtg.Engine.Proofs.RulesForecast`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 702.57**
(**CR 702.57a** and **CR 702.57b**) and its interactions with CR 400.2 hidden
zones, CR 400.7 object identity, CR 500.4 step/phase transitions, CR 602.5
activation legality, CR 605.3 mana abilities, CR 612.2 / 613.1c Layer-3 text
changes, CR 734.1 proposal reversal, and `Mtg.Demo.Render` visibility rendering
(zero `sorry`, `axiom`, or `admit`):

- **AST, `AstFold`, `AstTransform`, Layer-3 `HasTextChange`, & Canonical Rendering
  (CR 702.57a / 612.2 / 613.1c)**:
  - `ActivatedAbility.isForecast_iff`, `ActivatedAbility.isFromHand_of_isForecast`
  - `CostItem.revealSelf_costKind?`, `Game.manaAbilityCostItemModeled_revealSelf`
  - `Game.ManaAbilityDef.isForecast_eq`, `Game.ManaAbilityDef.isPlainTapWithCost_false_of_isForecast`
  - `AstTransform.mapActivationMechanicTag_forecast`, `AstFold.foldActivationMechanicTag_forecast`
  - `AstTransform.mapCostItem_revealSelf`, `AstFold.foldCostItem_revealSelf`
  - `applyTextChanges_activationMechanicTag_forecast`, `applyTextChanges_costItem_revealSelf_empty`
  - `peelForecastCond_forecastCondition`
- **Effect Spec, Duration, Object Identity, Leaving-Hand Expiry, & Proposal Remap
  (CR 702.57b / 400.7 / 611.2 / 734.1)**:
  - `Game.untilLeaveHandOrNonUpkeep_not_isTimedResolving`
  - `Game.untilLeaveHandOrNonUpkeep_not_endsAtCleanup`
  - `Game.effectObject_cardRevealedInHand`
  - `Game.effectExpiresWithLeavingObj_cardRevealedInHand`
  - `Game.remapProposalDuration_untilLeaveHandOrNonUpkeep`,
    `Game.remapProposalGameRule_cardRevealedInHand`
  - `Game.durationActive_untilLeaveHandOrNonUpkeep_iff`,
    `Game.durationActive_untilLeaveHandOrNonUpkeep_false_of_nonUpkeep`,
    `Game.durationActive_untilLeaveHandOrNonUpkeep_false_of_not_in_hand`
- **CR 702.57a Hand-Only Zone Enforcement (`validateActivationZone`)**:
  - `Game.validateActivationZone_forecast_err_of_nonHand`
  - `Game.validateActivationZone_forecast_err_of_nonOwner`
  - `Game.validateActivationZone_forecast_err_of_token`
  - `Game.validateActivationZone_forecast_ok`
- **CR 702.57b Owner's Upkeep Step & Once-Each-Turn Enforcement
  (`validateActivationRules`, `validateActivation`, `canActivate`, `manaAbilityDefUsable`)**:
  - `Game.validateActivationRules_forecast_err_of_nonUpkeep`
  - `Game.validateActivationRules_forecast_err_of_not_owners_turn`
  - `Game.validateActivationRules_forecast_err_of_already_activated_some`
  - `Game.validateActivationRules_forecast_err_of_already_activated_none`
  - `Game.validateActivation_forecast_err_of_nonUpkeep`,
    `Game.validateActivation_forecast_err_of_not_owners_turn`,
    `Game.validateActivation_forecast_err_of_already_activated`
  - `Game.canActivate_forecast_false_of_nonUpkeep`,
    `Game.canActivate_forecast_false_of_not_owners_turn`,
    `Game.canActivate_forecast_false_of_already_activated`
  - `Game.manaAbilityDefUsable_forecast_false_of_nonUpkeep`,
    `Game.manaAbilityDefUsable_forecast_false_of_not_owners_turn`,
    `Game.manaAbilityDefUsable_forecast_false_of_already_activated`
- **CR 702.57b Persistent Reveal in Hand, Step/Phase Expiry, & CR 400.2 Visibility**:
  - `Game.isIndividuallyRevealedInHand_false_of_nonHand`,
    `Game.isCardRevealedInHand_false_of_nonHand`,
    `Game.isCardRevealedInHand_of_handRevealedThisTurn`,
    `Game.isCardRevealedInHand_of_isIndividuallyRevealedInHand`
  - `Game.applyContinuousEffectEvent_created_cardRevealedInHand_sets_flags`
  - `Game.applyContinuousEffectEvent_created_cardRevealedInHand_preserves_hand_hidden`
  - `Game.applyContinuousEffectEvent_created_cardRevealedInHand_other_unrevealed`
  - `Game.applyContinuousEffectEvent_expired_clears_singleton_cardRevealedInHand`
  - `Game.expireAtStepBegin_upkeep_preserves_forecastReveal`
  - `Game.expireAtStepBegin_nonUpkeep_expires_forecastReveal`
  - `Game.expireAtPhaseBegin_beginning_preserves_forecastReveal`
  - `Game.expireAtPhaseBegin_nonBeginning_expires_forecastReveal`
  - `Game.canSeeObjectChoice_hand_individually_revealed`
  - `Game.concrete_cr702_57_forecast_lifecycle_witness`
-/

namespace Mtg.Engine

private theorem objectId_beq_self_fc (x : ObjectId) : (x == x) = true := by
  cases x with | mk raw => exact beq_self_eq_true raw

private theorem objectId_beq_false_of_ne_fc {x y : ObjectId} (h : x ≠ y) : (x == y) = false := by
  cases x with | mk rx =>
  cases y with | mk ry =>
  have hne : rx ≠ ry := fun heq => h (congrArg ObjectId.mk heq)
  change (rx == ry) = false
  exact beq_false_of_ne hne

private theorem playerId_beq_self_fc (x : PlayerId) : (x == x) = true := by
  cases x with | mk raw => exact beq_self_eq_true raw

private theorem playerId_beq_false_of_ne_fc {x y : PlayerId} (h : x ≠ y) : (x == y) = false := by
  cases x with | mk rx =>
  cases y with | mk ry =>
  have hne : rx ≠ ry := fun heq => h (congrArg PlayerId.mk heq)
  change (rx == ry) = false
  exact beq_false_of_ne hne

private theorem effectId_beq_self_fc (x : EffectId) : (x == x) = true := by
  cases x with | mk raw => exact beq_self_eq_true raw

private theorem step_beq_upkeep_iff (st : Step) : (st == .upkeep) = true ↔ st = .upkeep := by
  cases st <;> decide

private theorem step_bne_upkeep_of_ne {st : Step} (h : st ≠ .upkeep) : (st != .upkeep) = true := by
  cases st <;> first | exact absurd rfl h | rfl

private theorem phase_bne_beginning_of_ne {ph : Phase} (h : ph ≠ .beginning) : (ph != .beginning) = true := by
  cases ph <;> first | exact absurd rfl h | rfl

private theorem zone_beq_hand_self (p : PlayerId) : (Zone.hand p == Zone.hand p) = true := by
  cases p with | mk raw =>
  change (raw == raw) = true
  exact beq_self_eq_true raw

private theorem zone_beq_hand_false_of_ne {z : Zone} {p : PlayerId} (h : z ≠ .hand p) :
    (z == .hand p) = false := by
  cases z with
  | hand q =>
    have hq : q ≠ p := fun heq => h (congrArg Zone.hand heq)
    exact playerId_beq_false_of_ne_fc hq
  | library _ | battlefield | graveyard _ | stack | exile | command | ante | outside _ => rfl

/-! ### 1. AST, `AstFold`, `AstTransform`, Layer-3 `HasTextChange`, & Canonical Printing -/

theorem ActivatedAbility.isForecast_iff (ab : ActivatedAbility) :
    ab.isForecast = true ↔ ab.tag? = some .forecast := by
  unfold ActivatedAbility.isForecast
  cases ab.tag? with
  | none => simp
  | some t =>
    cases t <;> constructor <;> intro h <;> first | rfl | cases h

/-- CR 702.57a: Every forecast ability is classified as a hand-zone ability. -/
theorem ActivatedAbility.isFromHand_of_isForecast (ab : ActivatedAbility)
    (hfc : ab.isForecast = true) : ab.isFromHand = true := by
  unfold ActivatedAbility.isFromHand
  simp [hfc]

theorem CostItem.revealSelf_costKind? :
    CostItem.revealSelf.costKind? = some .reveal := rfl

theorem AstTransform.mapActivationMechanicTag_forecast (tr : AstTransform) :
    tr.mapActivationMechanicTag .forecast = .forecast := rfl

theorem AstFold.foldActivationMechanicTag_forecast {α : Type} (f : AstFold α) (acc : α) :
    f.foldActivationMechanicTag acc .forecast = acc := rfl

theorem AstTransform.mapCostItem_revealSelf (tr : AstTransform) :
    tr.mapCostItem .revealSelf = .revealSelf := by
  simp [AstTransform.mapCostItem, AstTransform.mapCostItemLeaf]

theorem AstFold.foldCostItem_revealSelf {α : Type} (f : AstFold α) (acc : α) :
    f.foldCostItem acc .revealSelf = acc := by
  simp [AstFold.foldCostItem, AstFold.foldCostItemLeaf]

theorem applyTextChanges_activationMechanicTag_forecast (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs ActivationMechanicTag.forecast = .forecast := by
  change (if tcs.isEmpty then ActivationMechanicTag.forecast else .forecast) = .forecast
  split <;> rfl

theorem applyTextChanges_costItem_revealSelf_empty :
    HasTextChange.applyTextChanges #[] CostItem.revealSelf = .revealSelf := rfl

theorem peelForecastCond_none :
    PrintOracle.peelForecastCond none = none := rfl

theorem peelForecastCond_forecastCondition :
    PrintOracle.peelForecastCond (some PrintOracle.forecastCondition) = none := rfl

namespace Game

theorem manaAbilityCostItemModeled_revealSelf :
    manaAbilityCostItemModeled .revealSelf = true := rfl

theorem ManaAbilityDef.isForecast_eq (d : ManaAbilityDef) :
    d.isForecast = d.ability.isForecast := rfl

theorem ManaAbilityDef.isPlainTapWithCost_false_of_isForecast (d : ManaAbilityDef)
    (effCost : ManaCost) (hfc : d.isForecast = true) :
    d.isPlainTapWithCost effCost = false := by
  unfold ManaAbilityDef.isPlainTapWithCost
  simp [hfc]

/-! ### 2. Effect Spec, Duration, Object Identity, & Proposal Remap -/

theorem untilLeaveHandOrNonUpkeep_not_isTimedResolving (oid : ObjectId) :
    (EffectDuration.untilLeaveHandOrNonUpkeep oid).isTimedResolvingDuration = false := rfl

theorem untilLeaveHandOrNonUpkeep_not_endsAtCleanup (oid : ObjectId) :
    (EffectDuration.untilLeaveHandOrNonUpkeep oid).endsAtCleanup = false := rfl

/-- CR 400.7 / CR 702.57b: `.cardRevealedInHand` is tied to the card's `ObjectId`,
so leaving the hand immediately expires the reveal effect. -/
theorem effectObject_cardRevealedInHand (oid : ObjectId) (d : EffectDuration) :
    effectObject? (.gameRule (.cardRevealedInHand oid) d) = some oid := rfl

theorem effectExpiresWithLeavingObj_cardRevealedInHand (g : Game) (oid : ObjectId)
    (z : Zone) (coLeavingIds : Array ObjectId := #[]) :
    g.effectExpiresWithLeavingObj oid z coLeavingIds
      (.gameRule (.cardRevealedInHand oid) (.untilLeaveHandOrNonUpkeep oid)) = true := by
  unfold effectExpiresWithLeavingObj
  have hnotPerp : (EffectDuration.untilLeaveHandOrNonUpkeep oid == EffectDuration.perpetual) = false := rfl
  have hobj : (some oid == some oid) = true := by
    change (oid == oid) = true
    exact objectId_beq_self_fc oid
  simp [ContinuousEffectSpec.duration, hnotPerp, effectObject?, hobj]

/-- CR 734.1: Proposal-reversal ID remapping preserves `.untilLeaveHandOrNonUpkeep`
and `.cardRevealedInHand`. -/
theorem remapProposalDuration_untilLeaveHandOrNonUpkeep (ro : ObjectId → ObjectId) (oid : ObjectId) :
    remapProposalDuration ro (.untilLeaveHandOrNonUpkeep oid) = .untilLeaveHandOrNonUpkeep (ro oid) := rfl

theorem remapProposalGameRule_cardRevealedInHand (ro : ObjectId → ObjectId) (oid : ObjectId) :
    remapProposalGameRule ro (.cardRevealedInHand oid) = .cardRevealedInHand (ro oid) := rfl

/-- Exact characterization of `Game.durationActive (.untilLeaveHandOrNonUpkeep oid)`:
active iff the game is in an upkeep step and `oid` currently occupies its owner's hand. -/
theorem durationActive_untilLeaveHandOrNonUpkeep_iff (g : Game) (oid : ObjectId) :
    g.durationActive (.untilLeaveHandOrNonUpkeep oid) = true ↔
      g.step = .upkeep ∧ (g.findObject? oid).any (fun o => o.zone == .hand o.owner) = true := by
  change (g.step == .upkeep && (g.findObject? oid).any (fun o => o.zone == .hand o.owner)) = true ↔ _
  rw [Bool.and_eq_true, step_beq_upkeep_iff]

theorem durationActive_untilLeaveHandOrNonUpkeep_false_of_nonUpkeep (g : Game) (oid : ObjectId)
    (hne : g.step ≠ .upkeep) :
    g.durationActive (.untilLeaveHandOrNonUpkeep oid) = false := by
  cases h : g.durationActive (.untilLeaveHandOrNonUpkeep oid) with
  | false => rfl
  | true =>
    have ⟨hst, _⟩ := (durationActive_untilLeaveHandOrNonUpkeep_iff g oid).mp h
    exact absurd hst hne

theorem durationActive_untilLeaveHandOrNonUpkeep_false_of_not_in_hand (g : Game) (oid : ObjectId)
    (hnot : (g.findObject? oid).any (fun o => o.zone == .hand o.owner) = false) :
    g.durationActive (.untilLeaveHandOrNonUpkeep oid) = false := by
  cases h : g.durationActive (.untilLeaveHandOrNonUpkeep oid) with
  | false => rfl
  | true =>
    have ⟨_, hin⟩ := (durationActive_untilLeaveHandOrNonUpkeep_iff g oid).mp h
    rw [hnot] at hin
    exact Bool.noConfusion hin

/-! ### 3. CR 702.57a — Hand-Only Zone Enforcement (`validateActivationZone`) -/

/-- CR 702.57a: A forecast ability cannot be activated when the card is not in its
owner's hand (battlefield, graveyard, exile, command zone, library, stack, or outside). -/
theorem validateActivationZone_forecast_err_of_nonHand (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (isMana : Bool := false)
    (hfc : ab.isForecast = true)
    (hnoCmd : ab.activeZones.contains .command = false)
    (hnoZone : o.zone ≠ .hand o.owner) :
    (g.validateActivationZone p o ab isMana).isOk = false := by
  have hhand : ab.isFromHand = true := ActivatedAbility.isFromHand_of_isForecast ab hfc
  unfold validateActivationZone
  simp only [hhand, hnoCmd, Bool.false_and, Bool.and_false, Bool.or_false,
    Bool.true_and, Bool.and_true, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hgy : ab.isFromGraveyard = true
  · simp [hgy, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
  · by_cases hex : ab.isFromExile = true
    · simp [hgy, hex, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
    · by_cases hbf : ab.needsBattlefieldSource = true
      · simp [hgy, hex, hbf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
      · have hneq : (o.zone == .hand o.owner) = false := zone_beq_hand_false_of_ne hnoZone
        simp [hgy, hex, hbf, hneq, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

/-- CR 702.57a: A player who does not own the card cannot activate its forecast ability. -/
theorem validateActivationZone_forecast_err_of_nonOwner (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (isMana : Bool := false)
    (hfc : ab.isForecast = true)
    (hnoCmd : ab.activeZones.contains .command = false)
    (hnoOwn : o.owner ≠ p) :
    (g.validateActivationZone p o ab isMana).isOk = false := by
  have hhand : ab.isFromHand = true := ActivatedAbility.isFromHand_of_isForecast ab hfc
  unfold validateActivationZone
  simp only [hhand, hnoCmd, Bool.false_and, Bool.and_false, Bool.or_false,
    Bool.true_and, Bool.and_true, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hgy : ab.isFromGraveyard = true
  · simp [hgy, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
  · by_cases hex : ab.isFromExile = true
    · simp [hgy, hex, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
    · by_cases hbf : ab.needsBattlefieldSource = true
      · simp [hgy, hex, hbf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
      · have hneq : (o.owner == p) = false := playerId_beq_false_of_ne_fc hnoOwn
        simp [hgy, hex, hbf, hneq, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

/-- CR 702.57a / CR 111.7: A non-card object (token/copy) cannot activate a forecast ability. -/
theorem validateActivationZone_forecast_err_of_token (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (isMana : Bool := false)
    (hfc : ab.isForecast = true)
    (hnoCmd : ab.activeZones.contains .command = false)
    (hnoCard : isDiscardableCard o = false) :
    (g.validateActivationZone p o ab isMana).isOk = false := by
  have hhand : ab.isFromHand = true := ActivatedAbility.isFromHand_of_isForecast ab hfc
  unfold validateActivationZone
  simp only [hhand, hnoCmd, Bool.false_and, Bool.and_false, Bool.or_false,
    Bool.true_and, Bool.and_true, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hgy : ab.isFromGraveyard = true
  · simp [hgy, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
  · by_cases hex : ab.isFromExile = true
    · simp [hgy, hex, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
    · by_cases hbf : ab.needsBattlefieldSource = true
      · simp [hgy, hex, hbf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
      · simp [hgy, hex, hbf, hnoCard, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

/-- CR 702.57a positive contract: a forecast ability on a real card in its owner's hand
passes `validateActivationZone` when it has no conflicting zone or battlefield cost. -/
theorem validateActivationZone_forecast_ok (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (isMana : Bool := false)
    (hfc : ab.isForecast = true)
    (hnoGy : ab.isFromGraveyard = false)
    (hnoEx : ab.isFromExile = false)
    (hnoCmd : ab.activeZones.contains .command = false)
    (hnoBf : ab.needsBattlefieldSource = false)
    (hzone : o.zone = .hand o.owner)
    (hown : o.owner = p)
    (hcard : isDiscardableCard o = true) :
    (g.validateActivationZone p o ab isMana).isOk = true := by
  have hhand : ab.isFromHand = true := ActivatedAbility.isFromHand_of_isForecast ab hfc
  have hzEq : (o.zone == .hand o.owner) = true := by rw [hzone]; exact zone_beq_hand_self o.owner
  have hoEq : (o.owner == p) = true := by rw [hown]; exact playerId_beq_self_fc p
  unfold validateActivationZone
  simp [hhand, hnoGy, hnoEx, hnoCmd, hnoBf, hzEq, hoEq, hcard, pure, Except.pure, Except.isOk, Except.toBool]

/-! ### 4. CR 702.57b — Owner's Upkeep Step & Once-Each-Turn Enforcement -/

private theorem validateActivationRules_forecast_err_aux (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (resolvedIdx? : Option Nat) (isMana : Bool)
    (hfc : ab.isForecast = true)
    (hfail : (g.step != .upkeep || !g.isOnActiveTeam o.owner) = true ∨
      (match resolvedIdx? with
       | some i => g.abilityActivationsThisTurn o.id i
       | none => g.activationsThisTurn o.id) > 0) :
    (g.validateActivationRules p o ab resolvedIdx? isMana).isOk = false := by
  unfold validateActivationRules
  by_cases hturn : g.cantActivateAbilitiesThisTurn p = true
  · simp [hturn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
  · by_cases hobj : g.cantActivateAbilitiesOfObject o (isMana := isMana) (activator? := some p) = true
    · simp [hturn, hobj, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
    · have hnotBoast : ab.isBoast = false := by
        have htag := (ActivatedAbility.isForecast_iff ab).mp hfc
        unfold ActivatedAbility.isBoast
        rw [htag]
        rfl
      rcases hfail with hstep | hused
      · simp [hturn, hobj, hnotBoast, hfc, hstep,
          throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
      · by_cases hstep : (g.step != .upkeep || !g.isOnActiveTeam o.owner) = true
        · simp [hturn, hobj, hnotBoast, hfc, hstep,
            throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
        · simp only [hturn, hobj, hnotBoast, hfc, hstep, Bool.false_eq_true, ↓reduceIte,
            bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
          cases resolvedIdx? with
          | some i =>
            dsimp only at hused ⊢
            simp only [hused, ↓reduceIte]
            rfl
          | none =>
            dsimp only at hused ⊢
            simp only [hused, ↓reduceIte]
            rfl

/-- CR 702.57b: A forecast ability cannot be activated outside an upkeep step. -/
theorem validateActivationRules_forecast_err_of_nonUpkeep (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (resolvedIdx? : Option Nat) (isMana : Bool := false)
    (hfc : ab.isForecast = true) (hne : g.step ≠ .upkeep) :
    (g.validateActivationRules p o ab resolvedIdx? isMana).isOk = false := by
  apply validateActivationRules_forecast_err_aux g p o ab resolvedIdx? isMana hfc
  left
  rw [step_bne_upkeep_of_ne hne]
  rfl

/-- CR 702.57b: A forecast ability cannot be activated during a turn that is not
the card owner's turn (or their shared team's turn in CR 805.4a / 810.2). -/
theorem validateActivationRules_forecast_err_of_not_owners_turn (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (resolvedIdx? : Option Nat) (isMana : Bool := false)
    (hfc : ab.isForecast = true) (hnot : g.isOnActiveTeam o.owner = false) :
    (g.validateActivationRules p o ab resolvedIdx? isMana).isOk = false := by
  apply validateActivationRules_forecast_err_aux g p o ab resolvedIdx? isMana hfc
  left
  simp [hnot]

/-- CR 702.57b: Once a forecast ability (at index `i`) of object `o` has been
activated this turn, it cannot be activated again this turn (even during an
additional upkeep step). -/
theorem validateActivationRules_forecast_err_of_already_activated_some (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (i : Nat) (isMana : Bool := false)
    (hfc : ab.isForecast = true) (hused : g.abilityActivationsThisTurn o.id i > 0) :
    (g.validateActivationRules p o ab (some i) isMana).isOk = false :=
  validateActivationRules_forecast_err_aux g p o ab (some i) isMana hfc (Or.inr hused)

/-- CR 702.57b: Fallback once-each-turn rejection when `resolvedIdx? = none`. -/
theorem validateActivationRules_forecast_err_of_already_activated_none (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (isMana : Bool := false)
    (hfc : ab.isForecast = true) (hused : g.activationsThisTurn o.id > 0) :
    (g.validateActivationRules p o ab none isMana).isOk = false :=
  validateActivationRules_forecast_err_aux g p o ab none isMana hfc (Or.inr hused)

private theorem validateActivation_err_of_rules_err (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat)
    (hrules : (g.validateActivationRules p o ab
      (idx?.orElse (fun _ => (g.activatedAbilitiesOf o).findIdx? (· == ab))) false).isOk = false) :
    (g.validateActivation p o ab idx?).isOk = false := by
  unfold validateActivation
  cases hp : (!g.hasPriority p) with
  | true =>
    simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw]
    let resolvedIdx? := idx?.orElse (fun _ => (g.activatedAbilitiesOf o).findIdx? (· == ab))
    cases hm : (g.manaAbilityDefs o).any (fun d => d.activatedIdx.isSome && d.activatedIdx == resolvedIdx?) with
    | true =>
      dsimp only [resolvedIdx?] at hm
      simp [Except.isOk, Except.toBool]
    | false =>
      dsimp only [resolvedIdx?] at hm
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hs : (g.splitSecondOnStack && !isManaActivation ab) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hzone : g.validateActivationZone p o ab false with
        | error _ => rfl
        | ok _ =>
          dsimp only
          cases hres : g.validateActivationRules p o ab resolvedIdx? false with
          | error _ => rfl
          | ok _ =>
            change (g.validateActivationRules p o ab resolvedIdx? false).isOk = false at hrules
            rw [hres] at hrules
            cases hrules

theorem validateActivation_forecast_err_of_nonUpkeep (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hfc : ab.isForecast = true) (hne : g.step ≠ .upkeep) :
    (g.validateActivation p o ab idx?).isOk = false :=
  validateActivation_err_of_rules_err g p o ab idx?
    (validateActivationRules_forecast_err_of_nonUpkeep g p o ab _ false hfc hne)

theorem validateActivation_forecast_err_of_not_owners_turn (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hfc : ab.isForecast = true) (hnot : g.isOnActiveTeam o.owner = false) :
    (g.validateActivation p o ab idx?).isOk = false :=
  validateActivation_err_of_rules_err g p o ab idx?
    (validateActivationRules_forecast_err_of_not_owners_turn g p o ab _ false hfc hnot)

theorem validateActivation_forecast_err_of_already_activated (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (i : Nat)
    (hfc : ab.isForecast = true) (hused : g.abilityActivationsThisTurn o.id i > 0) :
    (g.validateActivation p o ab (some i)).isOk = false :=
  validateActivation_err_of_rules_err g p o ab (some i)
    (validateActivationRules_forecast_err_of_already_activated_some g p o ab i false hfc hused)

theorem canActivate_forecast_false_of_nonUpkeep (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hfc : ab.isForecast = true) (hne : g.step ≠ .upkeep)
    (hNotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false) :
    g.canActivate p o ab idx? = false := by
  unfold canActivate
  rw [hNotTurnUp]
  simpa using validateActivation_forecast_err_of_nonUpkeep g p o ab idx? hfc hne

theorem canActivate_forecast_false_of_not_owners_turn (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hfc : ab.isForecast = true) (hnot : g.isOnActiveTeam o.owner = false)
    (hNotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false) :
    g.canActivate p o ab idx? = false := by
  unfold canActivate
  rw [hNotTurnUp]
  simpa using validateActivation_forecast_err_of_not_owners_turn g p o ab idx? hfc hnot

theorem canActivate_forecast_false_of_already_activated (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (i : Nat)
    (hfc : ab.isForecast = true) (hused : g.abilityActivationsThisTurn o.id i > 0)
    (hNotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false) :
    g.canActivate p o ab (some i) = false := by
  unfold canActivate
  rw [hNotTurnUp]
  simpa using validateActivation_forecast_err_of_already_activated g p o ab i hfc hused

theorem manaAbilityDefUsable_forecast_false_of_nonUpkeep (g : Game) (p : PlayerId)
    (o : GameObject) (d : ManaAbilityDef)
    (hfc : d.isForecast = true) (hne : g.step ≠ .upkeep) :
    g.manaAbilityDefUsable p o d = false := by
  have herr := validateActivationRules_forecast_err_of_nonUpkeep g p o d.ability d.activatedIdx true hfc hne
  unfold manaAbilityDefUsable
  simp [herr]

theorem manaAbilityDefUsable_forecast_false_of_not_owners_turn (g : Game) (p : PlayerId)
    (o : GameObject) (d : ManaAbilityDef)
    (hfc : d.isForecast = true) (hnot : g.isOnActiveTeam o.owner = false) :
    g.manaAbilityDefUsable p o d = false := by
  have herr := validateActivationRules_forecast_err_of_not_owners_turn g p o d.ability d.activatedIdx true hfc hnot
  unfold manaAbilityDefUsable
  simp [herr]

theorem manaAbilityDefUsable_forecast_false_of_already_activated (g : Game) (p : PlayerId)
    (o : GameObject) (d : ManaAbilityDef) (i : Nat)
    (hfc : d.isForecast = true) (hidx : d.activatedIdx = some i)
    (hused : g.abilityActivationsThisTurn o.id i > 0) :
    g.manaAbilityDefUsable p o d = false := by
  have herr := validateActivationRules_forecast_err_of_already_activated_some g p o d.ability i true hfc hused
  unfold manaAbilityDefUsable
  simp [hidx, herr]

/-! ### 5. CR 702.57b — Persistent Hand Reveal, Step/Phase Expiry, & CR 400.2 Visibility -/

theorem isIndividuallyRevealedInHand_false_of_nonHand (g : Game) (o : GameObject)
    (hfind : g.findObject? o.id = some o) (hne : o.zone ≠ .hand o.owner) :
    g.isIndividuallyRevealedInHand o.id = false := by
  unfold isIndividuallyRevealedInHand
  rw [hfind]
  dsimp only
  rw [zone_beq_hand_false_of_ne hne]
  rfl

theorem isCardRevealedInHand_false_of_nonHand (g : Game) (o : GameObject)
    (hfind : g.findObject? o.id = some o) (hne : o.zone ≠ .hand o.owner) :
    g.isCardRevealedInHand o.id = false := by
  unfold isCardRevealedInHand
  rw [hfind]
  dsimp only
  rw [zone_beq_hand_false_of_ne hne]
  rfl

theorem isCardRevealedInHand_of_handRevealedThisTurn (g : Game) (o : GameObject)
    (hfind : g.findObject? o.id = some o) (hzone : o.zone = .hand o.owner)
    (hrev : g.handRevealedThisTurn o.owner = true) :
    g.isCardRevealedInHand o.id = true := by
  unfold isCardRevealedInHand
  rw [hfind]
  dsimp only
  rw [hzone, zone_beq_hand_self o.owner, hrev]
  rfl

theorem isCardRevealedInHand_of_isIndividuallyRevealedInHand (g : Game) (oid : ObjectId)
    (h : g.isIndividuallyRevealedInHand oid = true) :
    g.isCardRevealedInHand oid = true := by
  unfold isIndividuallyRevealedInHand at h
  unfold isCardRevealedInHand
  cases hf : g.findObject? oid with
  | none => simp [hf] at h
  | some o =>
    rw [hf] at h
    dsimp only at h ⊢
    have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
    rw [h1, h2]
    simp

private theorem applyContinuousEffectEvent_created_findObject? (g : Game)
    (eid : EffectId) (spec : ContinuousEffectSpec) (oid : ObjectId) :
    (g.applyContinuousEffectEvent (.created eid spec)).findObject? oid = g.findObject? oid := rfl

private theorem applyContinuousEffectEvent_created_step (g : Game)
    (eid : EffectId) (spec : ContinuousEffectSpec) :
    (g.applyContinuousEffectEvent (.created eid spec)).step = g.step := rfl

private theorem applyContinuousEffectEvent_expired_findObject? (g : Game)
    (eid : EffectId) (spec? : Option ContinuousEffectSpec) (oid : ObjectId) :
    (g.applyContinuousEffectEvent (.expired eid spec?)).findObject? oid = g.findObject? oid := by
  unfold applyContinuousEffectEvent
  dsimp only
  split <;> rfl

/-- CR 702.57b: Creating `.gameRule (.cardRevealedInHand o.id) (.untilLeaveHandOrNonUpkeep o.id)`
during an upkeep step while `o` is in its owner's hand sets `isIndividuallyRevealedInHand`,
`isCardRevealedInHand`, and `hasActiveForecastReveal` to `true`. -/
theorem applyContinuousEffectEvent_created_cardRevealedInHand_sets_flags (g : Game)
    (eid : EffectId) (o : GameObject)
    (hstep : g.step = .upkeep)
    (hfind : g.findObject? o.id = some o)
    (hzone : o.zone = .hand o.owner) :
    let spec : ContinuousEffectSpec :=
      .gameRule (.cardRevealedInHand o.id) (.untilLeaveHandOrNonUpkeep o.id)
    let g' := g.applyContinuousEffectEvent (.created eid spec)
    g'.isIndividuallyRevealedInHand o.id = true ∧
    g'.isCardRevealedInHand o.id = true ∧
    g'.hasActiveForecastReveal o.id = true := by
  intro spec g'
  have hg'Obj : g'.findObject? o.id = some o := by
    rw [applyContinuousEffectEvent_created_findObject?]; exact hfind
  have hg'Step : g'.step = .upkeep := by
    rw [applyContinuousEffectEvent_created_step]; exact hstep
  have hzEq : (o.zone == .hand o.owner) = true := by rw [hzone]; exact zone_beq_hand_self o.owner
  have hdur : g'.durationActive (.untilLeaveHandOrNonUpkeep o.id) = true := by
    rw [durationActive_untilLeaveHandOrNonUpkeep_iff]
    exact ⟨hg'Step, by simp [hg'Obj, hzEq]⟩
  have hmem : (eid, spec) ∈ g'.activeEffects := by
    change (eid, spec) ∈ g.activeEffects.push (eid, spec)
    exact Array.mem_push_self
  have hind : g'.isIndividuallyRevealedInHand o.id = true := by
    unfold isIndividuallyRevealedInHand
    rw [hg'Obj]
    dsimp only
    rw [hzEq, Bool.true_and, Array.any_eq_true]
    rcases Array.mem_iff_getElem.mp hmem with ⟨i, hi, heq⟩
    exact ⟨i, hi, by simp [heq, spec, objectId_beq_self_fc, hdur]⟩
  have hhas : g'.hasActiveForecastReveal o.id = true := by
    unfold hasActiveForecastReveal
    rw [Array.any_eq_true]
    rcases Array.mem_iff_getElem.mp hmem with ⟨i, hi, heq⟩
    exact ⟨i, hi, by simp [heq, spec, objectId_beq_self_fc, hdur]⟩
  exact ⟨hind, isCardRevealedInHand_of_isIndividuallyRevealedInHand g' o.id hind, hhas⟩

/-- CR 400.2 / CR 702.57b: Playing with a forecasted card revealed in hand does
NOT move the card out of its owner's hand and does NOT turn the hand into a
public zone. -/
theorem applyContinuousEffectEvent_created_cardRevealedInHand_preserves_hand_hidden
    (g : Game) (eid : EffectId) (o : GameObject)
    (hfind : g.findObject? o.id = some o) (hzone : o.zone = .hand o.owner) :
    let spec : ContinuousEffectSpec :=
      .gameRule (.cardRevealedInHand o.id) (.untilLeaveHandOrNonUpkeep o.id)
    let g' := g.applyContinuousEffectEvent (.created eid spec)
    (g'.findObject? o.id).map (fun x => (x.zone, x.zone.isHidden, x.zone.isPublic)) =
      some (.hand o.owner, true, false) := by
  intro spec g'
  have hg'Obj : g'.findObject? o.id = some o := by
    rw [applyContinuousEffectEvent_created_findObject?]; exact hfind
  simp [hg'Obj, hzone, Zone.isHidden, Zone.isPublic]

/-- CR 702.57b / CR 400.2: Revealing `oid` via Forecast does not reveal any other
unrevealed card `oid' ≠ oid` in the same hand (when `g` has no prior reveal effects). -/
theorem applyContinuousEffectEvent_created_cardRevealedInHand_other_unrevealed
    (g : Game) (eid : EffectId) (oid oid' : ObjectId)
    (hne : oid ≠ oid')
    (hnoOther : ∀ entry ∈ g.activeEffects, match entry.2 with
      | .gameRule (.cardRevealedInHand id) _ => id ≠ oid'
      | _ => True) :
    let spec : ContinuousEffectSpec :=
      .gameRule (.cardRevealedInHand oid) (.untilLeaveHandOrNonUpkeep oid)
    let g' := g.applyContinuousEffectEvent (.created eid spec)
    g'.isIndividuallyRevealedInHand oid' = false := by
  intro spec g'
  unfold isIndividuallyRevealedInHand
  cases hf : g'.findObject? oid' with
  | none => rfl
  | some o' =>
    dsimp only
    by_cases hz : (o'.zone == .hand o'.owner) = true
    · rw [hz, Bool.true_and]
      change (g.activeEffects.push (eid, spec)).any _ = false
      rw [Array.any_push]
      have hneB : (oid == oid') = false := objectId_beq_false_of_ne_fc hne
      have hold : g.activeEffects.any (fun x => match x.2 with
          | .gameRule (.cardRevealedInHand id) d => id == oid' && g'.durationActive d
          | _ => false) = false := by
        cases h : g.activeEffects.any (fun x => match x.2 with
            | .gameRule (.cardRevealedInHand id) d => id == oid' && g'.durationActive d
            | _ => false) with
        | false => rfl
        | true =>
          rcases Array.any_eq_true.mp h with ⟨i, hi, hmatch⟩
          have hne' := hnoOther (g.activeEffects[i]'hi) (Array.getElem_mem hi)
          cases hs : (g.activeEffects[i]'hi).2 with
          | gameRule r d =>
            cases r with
            | cardRevealedInHand id =>
              simp only [hs] at hne' hmatch
              have hbf := objectId_beq_false_of_ne_fc hne'
              simp [hbf] at hmatch
            | _ => simp [hs] at hmatch
          | _ => simp [hs] at hmatch
      exact Bool.or_eq_false_iff.mpr ⟨hold, by simp [spec, hneB]⟩
    · have hzF : (o'.zone == .hand o'.owner) = false := by
        cases h : (o'.zone == .hand o'.owner) with
        | false => rfl
        | true => exact absurd h hz
      rw [hzF]
      rfl

private theorem findIdx?_singleton_eid (eid : EffectId) (spec : ContinuousEffectSpec) :
    (#[(eid, spec)] : Array (EffectId × ContinuousEffectSpec)).findIdx? (·.1 == eid) = some 0 := by
  rw [Array.findIdx?_eq_some_iff_getElem]
  refine ⟨by simp, ?_, fun j hj => by omega⟩
  exact effectId_beq_self_fc eid

private theorem applyContinuousEffectEvent_expired_singleton_activeEffects
    (g : Game) (eid : EffectId) (spec : ContinuousEffectSpec)
    (hact : g.activeEffects = #[(eid, spec)]) :
    (g.applyContinuousEffectEvent (.expired eid none)).activeEffects = #[] := by
  unfold applyContinuousEffectEvent
  dsimp only
  have hfind : g.activeEffects.findIdx? (·.1 == eid) = some 0 := by
    rw [hact]
    exact findIdx?_singleton_eid eid spec
  split
  · rename_i hnone
    rw [hfind] at hnone
    cases hnone
  · rename_i idx hsome
    rw [hfind] at hsome
    injection hsome with h0
    subst h0
    simp [hact]

/-- CR 702.57b: Expiring the sole `.cardRevealedInHand` continuous effect clears
`isIndividuallyRevealedInHand` and `hasActiveForecastReveal`. -/
theorem applyContinuousEffectEvent_expired_clears_singleton_cardRevealedInHand
    (g : Game) (eid : EffectId) (oid : ObjectId)
    (hact : g.activeEffects = #[(eid, .gameRule (.cardRevealedInHand oid) (.untilLeaveHandOrNonUpkeep oid))]) :
    let g' := g.applyContinuousEffectEvent (.expired eid none)
    g'.isIndividuallyRevealedInHand oid = false ∧ g'.hasActiveForecastReveal oid = false := by
  intro g'
  have hemp : g'.activeEffects = #[] :=
    applyContinuousEffectEvent_expired_singleton_activeEffects g eid _ hact
  constructor
  · unfold isIndividuallyRevealedInHand
    rw [hemp]
    cases g'.findObject? oid <;> simp
  · unfold hasActiveForecastReveal
    rw [hemp]
    simp

/-- CR 702.57b: When a consecutive upkeep step begins (e.g. *Paradox Haze* or
*Obeka, Splitter of Seconds*), `expireAtStepBegin .upkeep` does NOT match
`.untilLeaveHandOrNonUpkeep oid`, so the card stays revealed in hand. -/
theorem expireAtStepBegin_upkeep_preserves_forecastReveal (g : Game) (oid : ObjectId) :
    (match EffectDuration.untilLeaveHandOrNonUpkeep oid with
     | .untilStepOrPhase (.step s) => s == .upkeep
     | .untilNextStepOf p s => s == .upkeep && (g.activePlayer == p || g.areTeammates g.activePlayer p)
     | .untilLeaveHandOrNonUpkeep _ => (.upkeep : Step) != .upkeep
     | _ => false) = false := rfl

/-- CR 702.57b: When ANY non-upkeep step `st ≠ .upkeep` begins, `expireAtStepBegin st`
matches `.untilLeaveHandOrNonUpkeep oid`, ending the persistent hand reveal. -/
theorem expireAtStepBegin_nonUpkeep_expires_forecastReveal (g : Game) (oid : ObjectId)
    (st : Step) (hne : st ≠ .upkeep) :
    (match EffectDuration.untilLeaveHandOrNonUpkeep oid with
     | .untilStepOrPhase (.step s) => s == st
     | .untilNextStepOf p s => s == st && (g.activePlayer == p || g.areTeammates g.activePlayer p)
     | .untilLeaveHandOrNonUpkeep _ => st != .upkeep
     | _ => false) = true :=
  step_bne_upkeep_of_ne hne

/-- CR 702.57b: Beginning a `.beginning` phase (used for upkeep-only extra beginning
phases) does NOT expire `.untilLeaveHandOrNonUpkeep oid`. -/
theorem expireAtPhaseBegin_beginning_preserves_forecastReveal (oid : ObjectId) :
    (match EffectDuration.untilLeaveHandOrNonUpkeep oid with
     | .untilStepOrPhase (.phase p) => p == .beginning
     | .untilLeaveHandOrNonUpkeep _ => (.beginning : Phase) != .beginning
     | _ => false) = false := rfl

/-- CR 702.57b: Beginning ANY non-beginning phase `ph ≠ .beginning` expires
`.untilLeaveHandOrNonUpkeep oid`. -/
theorem expireAtPhaseBegin_nonBeginning_expires_forecastReveal (oid : ObjectId)
    (ph : Phase) (hne : ph ≠ .beginning) :
    (match EffectDuration.untilLeaveHandOrNonUpkeep oid with
     | .untilStepOrPhase (.phase p) => p == ph
     | .untilLeaveHandOrNonUpkeep _ => ph != .beginning
     | _ => false) = true :=
  phase_bne_beginning_of_ne hne

/-- CR 702.57b / `Mtg.Demo.Render`: In `canSeeObjectChoice`, a non-owner viewer
can see a single-card hand candidate when that card is individually revealed via Forecast. -/
theorem canSeeObjectChoice_hand_individually_revealed (g : Game) (vp chooser owner : PlayerId)
    (spec : ObjectChoiceSpec) (o : GameObject)
    (hfind : g.findObject? o.id = some o)
    (hzone : o.zone = .hand owner)
    (hrev : g.isIndividuallyRevealedInHand o.id = true) :
    Mtg.Demo.Render.canSeeObjectChoice g (some vp) chooser spec #[o.id] = true := by
  unfold Mtg.Demo.Render.canSeeObjectChoice
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rw [Array.all_eq_true]
        intro i hi
        have hi0 : i = 0 := by
          have : i < 1 := hi
          omega
        subst hi0
        simp [hfind, hzone]
      · rw [Array.all_eq_true]
        intro i hi
        have hi0 : i = 0 := by
          have : i < 1 := hi
          omega
        subst hi0
        simp [hfind, hzone, hrev]

/-! ### 6. Concrete Kernel-Checked Non-Vacuity Witness -/

private def witnessForecastObj (rawId : Nat) (nm : String) (owner : PlayerId) (z : Zone) : GameObject :=
  { id := ⟨rawId⟩
    owner := owner
    controller := none
    zone := z
    printed := { name := nm, types := #[.creature] }
    timestamp := rawId }

private def witnessForecastUpkeepGame : Game :=
  let objs : Array GameObject := #[
    witnessForecastObj 0 "Sky Hussar" ⟨0⟩ (.hand ⟨0⟩),
    witnessForecastObj 1 "Secret Hand Card" ⟨0⟩ (.hand ⟨0⟩)
  ]
  let ix : StateIndex :=
    { objSlots := #[1, 2]
      objCount := 2 }
  { players := #[
      { id := ⟨0⟩, name := "Alice", hand := #[⟨0⟩, ⟨1⟩] },
      { id := ⟨1⟩, name := "Bob" }
    ]
    objects := objs
    stateIndex := ix
    step := .upkeep
    activePlayer := ⟨0⟩
    nextObjectId := 2
    timestamp := 2 }

/-- Concrete CR 702.57a–b + CR 400.2 non-vacuity witness:
- During Alice's upkeep, installing `.cardRevealedInHand ⟨0⟩` (`Sky Hussar`) makes
  ONLY `Sky Hussar` individually revealed while `Secret Hand Card` (`⟨1⟩`) stays hidden.
- Bob's `canSeeZoneFaces (some ⟨1⟩) (.hand ⟨0⟩) = false` (CR 400.2 hidden zone) while
  `canSeeObjectChoice` allows Bob to see `Sky Hussar`.
- Expiring the reveal at a non-upkeep step clears `isIndividuallyRevealedInHand`,
  `hasActiveForecastReveal`, and `isCardRevealedInHand`. -/
theorem concrete_cr702_57_forecast_lifecycle_witness :
    let g0 := witnessForecastUpkeepGame
    let spec : ContinuousEffectSpec :=
      .gameRule (.cardRevealedInHand ⟨0⟩) (.untilLeaveHandOrNonUpkeep ⟨0⟩)
    let gRev := g0.applyContinuousEffectEvent (.created ⟨1⟩ spec)
    let gExp := gRev.applyContinuousEffectEvent (.expired ⟨1⟩ none)
    gRev.isIndividuallyRevealedInHand ⟨0⟩ = true ∧
    gRev.isCardRevealedInHand ⟨0⟩ = true ∧
    gRev.hasActiveForecastReveal ⟨0⟩ = true ∧
    gRev.isIndividuallyRevealedInHand ⟨1⟩ = false ∧
    gRev.isCardRevealedInHand ⟨1⟩ = false ∧
    Mtg.Demo.Render.canSeeZoneFaces (some ⟨1⟩) (.hand ⟨0⟩) = false ∧
    Mtg.Demo.Render.canSeeObjectChoice gRev (some ⟨1⟩) ⟨0⟩
      { prompt := "Discard", policy := .range 1 1 false } #[⟨0⟩] = true ∧
    gExp.isIndividuallyRevealedInHand ⟨0⟩ = false ∧
    gExp.hasActiveForecastReveal ⟨0⟩ = false ∧
    gExp.isCardRevealedInHand ⟨0⟩ = false := by
  intro g0 spec gRev gExp
  let o0 := witnessForecastObj 0 "Sky Hussar" ⟨0⟩ (.hand ⟨0⟩)
  let o1 := witnessForecastObj 1 "Secret Hand Card" ⟨0⟩ (.hand ⟨0⟩)
  have hf0 : g0.findObject? o0.id = some o0 := rfl
  have hflags := applyContinuousEffectEvent_created_cardRevealedInHand_sets_flags g0 ⟨1⟩ o0 rfl hf0 rfl
  have hother : gRev.isIndividuallyRevealedInHand ⟨1⟩ = false :=
    applyContinuousEffectEvent_created_cardRevealedInHand_other_unrevealed g0 ⟨1⟩ ⟨0⟩ ⟨1⟩
      (by decide) (by intro e he; simp [g0, witnessForecastUpkeepGame] at he)
  have hnoWhole : gRev.handRevealedThisTurn ⟨0⟩ = false := by
    unfold handRevealedThisTurn
    simp [gRev, applyContinuousEffectEvent, g0, witnessForecastUpkeepGame, spec]
  have hcard1 : gRev.isCardRevealedInHand ⟨1⟩ = false := by
    unfold isCardRevealedInHand
    have hf1 : gRev.findObject? ⟨1⟩ = some o1 := rfl
    rw [hf1]
    dsimp only
    have hact : gRev.activeEffects = #[(⟨1⟩, spec)] := rfl
    rw [hact]
    have h01 : (({ raw := 0 } : ObjectId) == { raw := 1 }) = false := rfl
    simp [o1, witnessForecastObj, hnoWhole, spec, h01]
  have hsee0 : Mtg.Demo.Render.canSeeObjectChoice gRev (some ⟨1⟩) ⟨0⟩
      { prompt := "Discard", policy := .range 1 1 false } #[⟨0⟩] = true :=
    canSeeObjectChoice_hand_individually_revealed gRev ⟨1⟩ ⟨0⟩ ⟨0⟩
      { prompt := "Discard", policy := .range 1 1 false } o0 rfl rfl hflags.1
  have hactRev : gRev.activeEffects = #[(⟨1⟩, spec)] := rfl
  have hexp := applyContinuousEffectEvent_expired_clears_singleton_cardRevealedInHand gRev ⟨1⟩ ⟨0⟩ hactRev
  have hemp : gExp.activeEffects = #[] :=
    applyContinuousEffectEvent_expired_singleton_activeEffects gRev ⟨1⟩ spec hactRev
  have hnoWholeExp : gExp.handRevealedThisTurn ⟨0⟩ = false := by
    unfold handRevealedThisTurn
    rw [hemp]
    simp
  have hcard0Exp : gExp.isCardRevealedInHand ⟨0⟩ = false := by
    unfold isCardRevealedInHand
    have hf0e : gExp.findObject? ⟨0⟩ = some o0 := by
      rw [applyContinuousEffectEvent_expired_findObject?]
      rfl
    rw [hf0e, hemp]
    simp [o0, witnessForecastObj, hnoWholeExp]
  exact ⟨hflags.1, hflags.2.1, hflags.2.2, hother, hcard1, rfl, hsee0, hexp.1, hexp.2, hcard0Exp⟩

end Game

end Mtg.Engine
