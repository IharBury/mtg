import Mtg.Engine.Game.Actions
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.RulesCoreActions

/-!
# CR 502.4 Untap Step Priority & Trigger-Holding Proofs (`Mtg.Engine.Proofs.RulesUntapStepPriority`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every clause
of **CR 502.4** (6 November 2026 Comprehensive Rules):

> **502.4.** No player receives priority during the untap step, so no spells can
> be cast or resolve and no abilities can be activated or resolve. Any ability
> that triggers during this step will be held until the next time a player
> would receive priority, which is usually during the upkeep step. (See rule
> 503, “Upkeep Step.”)

The suite is organized into five sections:

1. **Turn-Structure & Step Metadata (`Turn.lean`, CR 502.4 / 501.1 / 503.1)**:
   - `Step.untap_playersReceivePriority`, `Step.untap_phase`,
     `Step.untap_isMainPhase`, `Step.untap_isCombatPhase`,
     `Step.untap_orderIndex`, `Step.untap_next?`,
     `Step.upkeep_playersReceivePriority`, `Step.upkeep_phase`,
     `Step.untap_next_receivesPriority`.

2. **Game-Level Priority, Actor, Sorcery-Speed, Cast-Timing & Mana-Ability
   Gates (`Timing.lean`, `Casting.lean`, `Activation.lean`,
   `ManaAbilities/Defs.lean`, `Actions.lean`, CR 502.4 / 117.3a / 305.3 /
   605.3a)**:
   - `Game.playersReceivePriority_of_untap` (unconditional — unlike cleanup's
     CR 514.3a `cleanupGivesPriority` exception, `.untap` never grants
     priority), `Game.hasPriority_of_untap`, `Game.asSorcery?_of_untap`,
     `Game.canPlayLand_of_untap`, `Game.canUnlockDoor_of_untap`,
     `Game.rawActor_of_untap_none`, `Game.actor_of_untap_none`,
     `Game.timingAllowsCast_of_untap` (rejecting even Instants and Flash spells
     whenever `requirePriority = true`), `Game.canCastFrontFace_of_untap`,
     `Game.canCastMorphFaceDown_of_untap`, `Game.canCast_of_untap`,
     `Game.canActivateManaAbility_of_untap_none`,
     `Game.canActivateManaAbility_of_untap_chooseReplacement`,
     `Game.canActivateManaAbility_of_untap_chooseLegend`,
     `Game.isUntapPending`, `Game.canActivateManaAbility_of_untap_pending`,
     `Game.validateActivation_of_untap`, `Game.canActivate_of_untap`.

3. **Runtime Rejection of Casting, Activating, Mana Abilities, Special Actions
   & Priority Passing / Stack Resolution During Untap (`CastSpell.lean`,
   `Activation.lean`, `ManaAbilities.lean`, `LandsAndMana.lean`,
   `PriorityActions.lean`, `Actions.lean`, CR 502.4)**:
   - `Game.castSpell_of_untap` (all cast modes: normal, Adventure, Omen, MDFC
     back face, Prototype, split right, Fused, Sneak, Beam me up),
     `Game.activateManaAbilityWith_of_untap`,
     `Game.activateManaAbility_of_untap`, `Game.tapForManaWith_of_untap`,
     `Game.tapForMana_of_untap`, `Game.payLifeForColorlessMana_of_untap`,
     `Game.activateAbility_of_untap` (covering face-down turn-face-up, mana
     abilities, and non-mana/loyalty activated abilities),
     `Game.pass_of_untap` / `Game.pass_of_untap_idle` (blocking stack
     resolution via passing priority), `Game.playLandWith_of_untap`,
     `Game.playLand_of_untap`, `Game.playBackFaceLandWith_of_untap`,
     `Game.playBackFaceLand_of_untap`, `Game.suspendCard_of_untap`,
     `Game.foretellCard_of_untap`, `Game.plotCard_of_untap`,
     `Game.putCompanionIntoHand_of_untap`, `Game.unlockDoor_of_untap`.
   - Unified `Game.isUntapBlockedAction`,
     `Game.applyActionFor_untapBlocked_isOk_false`,
     `Game.applyAction_untapBlocked_isOk_false`,
     `Game.apply_untapBlocked_isOk_false`, and `Game.applyAction_pass_ne_untap`.

4. **Event-Journal & Batch Trigger-Holding Invariants (`ApplyChange.lean`,
   `TriggerMatch/Batch.lean`, `TriggerMatch/Patterns.lean`, CR 502.4 / 603.2 /
   603.3)**:
   - `Game.applyTurnEvent_stepBegan_step`,
     `Game.applyTurnEvent_stepBegan_preserves_stack_waiting_tasks`,
     `Game.applyTurnEvent_stepEnded_untap_eq`,
     `Game.applyTurnEvent_phaseBegan_preserves_stack_waiting_tasks`,
     `Game.applyPermanentEvent_untapped_preserves_stack_waiting_tasks_step`,
     `Game.applyPermanentEvent_phasedIn_preserves_stack_waiting_tasks_step`,
     `Game.enqueueWaitingTriggers_preserves_stack_tasks_step`,
     `Game.enqueueWaitingTriggers_appends_waitingTriggers`,
     `Game.recordTriggeredWithOrigin_preserves_stack_waiting_tasks_step`,
     `Game.closeBatch_preserves_stack_tasks_step_pending_priority`,
     `Game.closeBatch_waitingTriggers_size_le`,
     `Game.closeBatch_holds_matched_nonDamage_trigger`,
     `Game.flushPendingPfeCheck_preserves_stack_waiting_tasks_step`,
     `Game.record_untap_event_holds_triggers`,
     `Game.finishOpenBatchSync_preserves_stack_tasks_step_pending_priority`.

5. **Turn-Machine Untap Pipeline, Upkeep Transition & Held-Trigger Delivery
   (`Turns.lean`, `Entering.lean`, `Trampoline.lean`, CR 502.4 / 501.1 /
   503.1 / 603.3b / 704.3)**:
   - `TaskFrame.isReceivePriority`, `TaskFrame.isFinishResolution`,
     `Game.chainTask_preserves_stack_waiting_step`,
     `Game.chainTask_mem_tasks`,
     `Game.withBatchCoreReturn_outermost_holds_triggers`,
     `Game.clearProposalScopesFuel_preserves_stack_waiting_step`,
     `Game.clearProposalScopesFuel_no_proposalScope`,
     `Game.chainTask_two_in_fresh_scope` (exact
     FIFO-within-LIFO task ordering),
     `Game.stepTurnMachineWith_beginTurnAfterStartExpiry_chains_untap_then_upkeep`,
     `Game.stepTurnMachineWith_extraBeginning_from_skippedDraw_chains_untap_then_upkeep`,
     `Game.stepTurnMachineWith_extraBeginning_after_postcombatMain_chains_untap_then_upkeep`,
     `Game.stepTurnMachineWith_extraBeginning_after_draw_chains_untap_then_upkeep`,
     `Game.stepTurnMachineWith_beginStep_untap_eq`,
     `Game.stepTurnMachineWith_beginStepAfterPhaseBegan_untap_eq`,
     `Game.stepTurnMachineWith_beginStepBody_untap_eq`,
     `Game.stepTurnMachineWith_untapStepAfterPhaseIn_eq`,
     `Game.stepTurnMachineWith_recordUntapStepEnded_eq`,
     `Game.stepTurnMachineWith_beginStepCont_upkeep_from_untap`,
     `Game.stepTurnMachineWith_beginStepBody_upkeep_chains_receivePriority`,
     `Game.stepReceivePriority_full_chains_sba_then_afterSba`,
     `Game.stepReceivePriority_afterSba_nonempty_waitingTriggers_stacks_before_priority`,
     `Game.stepReceivePriority_afterSba_empty_grants_priority`,
     `Game.stepTrampolineOnceWith_beginTurnAfterStartExpiry_schedules_untap_then_upkeep`,
     `Game.stepTrampolineOnceWith_beginStepBody_upkeep_schedules_receivePriority`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqStepUSP : LawfulBEq Step where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

private local instance instLawfulBEqPhaseUSP : LawfulBEq Phase where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

private local instance instLawfulBEqPlayerIdUSP : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk i => exact beq_self_eq_true i

/-! ### 1. Turn-Structure & Step Metadata (`Turn.lean`, CR 502.4 / 501.1 / 503.1) -/

namespace Step

/-- CR 502.4: No player receives priority during the untap step. -/
theorem untap_playersReceivePriority : Step.untap.playersReceivePriority = false := rfl

/-- CR 501.1: The untap step is part of the beginning phase. -/
theorem untap_phase : Step.untap.phase = .beginning := rfl

/-- CR 501.1 / 505: The untap step is not a main phase. -/
theorem untap_isMainPhase : Step.untap.isMainPhase = false := rfl

/-- CR 501.1 / 506: The untap step is not part of the combat phase. -/
theorem untap_isCombatPhase : Step.untap.isCombatPhase = false := rfl

/-- CR 500.1 / 501.1: The untap step is the first step of a turn (`orderIndex = 0`). -/
theorem untap_orderIndex : Step.untap.orderIndex = 0 := rfl

/-- CR 501.1 / 502.4 / 503: The step immediately following the untap step is the upkeep step. -/
theorem untap_next? : Step.untap.next? = some .upkeep := rfl

/-- CR 503.1: Players normally receive priority during the upkeep step. -/
theorem upkeep_playersReceivePriority : Step.upkeep.playersReceivePriority = true := rfl

/-- CR 501.1 / 503: The upkeep step is part of the beginning phase. -/
theorem upkeep_phase : Step.upkeep.phase = .beginning := rfl

/-- CR 502.4 / 503.1: The next step after untap exists and grants priority (the upkeep step). -/
theorem untap_next_receivesPriority :
    ∃ st : Step, Step.untap.next? = some st ∧ st.playersReceivePriority = true :=
  ⟨.upkeep, rfl, rfl⟩

end Step

/-! ### 2. Priority, Actor, Sorcery-Speed, Cast-Timing & Mana-Ability Gates -/

namespace Game

/-- CR 502.4: Regardless of `cleanupGivesPriority`, `skipsFirstDraw`, or any other
game state field, `Game.playersReceivePriority` is unconditionally `false` during
the untap step (no CR 514.3a exception exists for untap). -/
theorem playersReceivePriority_of_untap {g : Game} (hstep : g.step = .untap) :
    g.playersReceivePriority = false := by
  unfold playersReceivePriority
  rw [hstep]
  rfl

/-- CR 502.4: No player `p` has priority during the untap step. -/
theorem hasPriority_of_untap {g : Game} (p : PlayerId) (hstep : g.step = .untap) :
    g.hasPriority p = false := by
  unfold hasPriority
  rw [playersReceivePriority_of_untap hstep]
  simp

/-- CR 502.4 / 307.5: No player may act at sorcery speed during the untap step. -/
theorem asSorcery?_of_untap {g : Game} (p : PlayerId) (hstep : g.step = .untap) :
    g.asSorcery? p = false := by
  unfold asSorcery?
  rw [hstep]
  simp [Step.isMainPhase]

/-- CR 502.4 / 305.3 / 116.2a: No player may play a land during the untap step. -/
theorem canPlayLand_of_untap {g : Game} (p : PlayerId) (hstep : g.step = .untap) :
    g.canPlayLand p = false := by
  unfold canPlayLand
  rw [asSorcery?_of_untap p hstep]
  rfl

/-- CR 502.4 / 116.2m: No player may unlock a Room door during the untap step. -/
theorem canUnlockDoor_of_untap {g : Game} (p : PlayerId) (o : GameObject)
    (rightDoor : Bool) (hstep : g.step = .untap) :
    g.canUnlockDoor p o rightDoor = false := by
  unfold canUnlockDoor
  rw [hasPriority_of_untap p hstep]
  rfl

/-- CR 502.4: When no interactive prompt is open during the untap step, `Game.rawActor`
is `none` (no player has priority to act). -/
theorem rawActor_of_untap_none {g : Game} (hstep : g.step = .untap) (hpend : g.pending = .none) :
    g.rawActor = none := by
  unfold rawActor
  cases hover : g.over with
  | true => rfl
  | false =>
    simp [hpend, playersReceivePriority_of_untap hstep]

/-- CR 502.4: When no interactive prompt is open during the untap step, `Game.actor`
is `none` (even under CR 724.5 player-control effects). -/
theorem actor_of_untap_none {g : Game} (hstep : g.step = .untap) (hpend : g.pending = .none) :
    g.actor = none := by
  unfold actor
  rw [rawActor_of_untap_none hstep hpend]
  rfl

/-- CR 502.4: Priority-requiring cast timing (`requirePriority = true`) is unconditionally
`false` during the untap step—even for Instants, spells with Flash, spells granted
as-though-Flash, and even with `ignorePending = true` or `excludeStackId = some _`. -/
theorem timingAllowsCast_of_untap {g : Game} (p : PlayerId) (face : CardDef)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (card? : Option GameObject := none) (hstep : g.step = .untap) :
    g.timingAllowsCast p face excludeStackId ignorePending card? true = false := by
  unfold timingAllowsCast
  have hpr : g.playersReceivePriority = false := playersReceivePriority_of_untap hstep
  have hhp : g.hasPriority p = false := hasPriority_of_untap p hstep
  have hprioOk :
      (if !true then true
       else if excludeStackId.isSome || ignorePending then
         !g.over && g.priority == p && g.playersReceivePriority
       else g.hasPriority p) = false := by
    cases h : (excludeStackId.isSome || ignorePending) with
    | true => simp [hpr]
    | false => simp [hhp]
  dsimp only
  rw [hprioOk]
  rfl

/-- CR 502.4: Without an active `ignoreTiming` resolution-cast permission on the card's
effective front face, `Game.canCastFrontFace` is `false` during the untap step. -/
theorem canCastFrontFace_of_untap {g : Game} (p : PlayerId) (o : GameObject)
    (hstep : g.step = .untap)
    (hnoIgn :
      let bc0 := g.playBaseCard o
      let o' := if bc0.isSplitCard then { o with printed := bc0.leftSplitCardDef } else o
      ∀ perm ∈ g.playPermissionsFor p o' ++ g.libraryTopPlayPermissionsFor p o',
        perm.ignoreTiming = false) :
    g.canCastFrontFace p o = false := by
  unfold canCastFrontFace
  dsimp only at hnoIgn ⊢
  let bc0 := g.playBaseCard o
  let rawFace := if bc0.isSplitCard then bc0.leftSplitCardDef else bc0
  let o' := if bc0.isSplitCard then { o with printed := rawFace } else o
  let perms := g.playPermissionsFor p o' ++ g.libraryTopPlayPermissionsFor p o'
  have htim : g.timingAllowsCast p rawFace none false (some o') true = false :=
    timingAllowsCast_of_untap p rawFace none false (some o') hstep
  have hnoIgn' : ∀ perm ∈ perms, perm.ignoreTiming = false := by
    intro perm hmem
    apply hnoIgn perm
    have ho' : o' = (if (g.playBaseCard o).isSplitCard then { o with printed := (g.playBaseCard o).leftSplitCardDef } else o) := by
      dsimp only [o', rawFace, bc0]
      split <;> rfl
    rwa [← ho']
  let frontPerms := perms.filter fun pm =>
    !pm.asAdventureOnly && g.playPermMatchesFace o' pm (some rawFace)
  have hbranch :
      (if perms.isEmpty then
        g.timingAllowsCast p rawFace (card? := some o') &&
          (o'.zone != .exile ||
            (g.exiledBySourceExtraCost? p o').all fun ec =>
              g.costPicksPayable p none (costPicksOfCostSpec ec))
       else
        frontPerms.any (fun perm =>
          ((!g.castSpellsOnlyAsSorcery p && perm.ignoreTiming) ||
              g.timingAllowsCast p rawFace (card? := some o')) &&
            (!perm.payLifeEqualManaValue || g.canPayLife p (g.faceManaValue o' (some rawFace))) &&
            perm.extraCost?.all (fun ec => g.costPicksPayable p none (costPicksOfCostSpec ec))) ||
          (o'.zone == .exile && g.hasSelfStaticPlayFromZone p o' rawFace .exile &&
            g.timingAllowsCast p rawFace (card? := some o')) ||
          (g.mayCastExiledBySource p o' &&
            g.timingAllowsCast p rawFace (card? := some o') &&
            (g.exiledBySourceExtraCost? p o').all fun ec =>
              g.costPicksPayable p none (costPicksOfCostSpec ec))) = false := by
    split
    · rw [htim]; rfl
    · have hany :
          frontPerms.any (fun perm =>
            ((!g.castSpellsOnlyAsSorcery p && perm.ignoreTiming) ||
                g.timingAllowsCast p rawFace (card? := some o')) &&
              (!perm.payLifeEqualManaValue || g.canPayLife p (g.faceManaValue o' (some rawFace))) &&
              perm.extraCost?.all (fun ec => g.costPicksPayable p none (costPicksOfCostSpec ec))) = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        rw [Array.any_eq_true] at htrue
        rcases htrue with ⟨i, hi, hbody⟩
        have hmemFilt : frontPerms[i]'hi ∈ frontPerms :=
          Array.getElem_mem hi
        have hmemPerms : frontPerms[i]'hi ∈ perms :=
          (Array.mem_filter.mp hmemFilt).1
        have hign := hnoIgn' _ hmemPerms
        rw [hign, htim] at hbody
        simp at hbody
      rw [hany, htim]
      simp
  dsimp only [bc0, rawFace, o', perms, frontPerms] at hbranch
  rw [hbranch]
  simp

/-- CR 502.4: Without an active `ignoreTiming` resolution-cast permission on `o`,
`Game.canCastMorphFaceDown` is `false` during the untap step. -/
theorem canCastMorphFaceDown_of_untap {g : Game} (p : PlayerId) (o : GameObject)
    (hstep : g.step = .untap)
    (hnoIgn : ∀ perm ∈ g.playPermissionsFor p o, perm.ignoreTiming = false) :
    g.canCastMorphFaceDown p o = false := by
  unfold canCastMorphFaceDown
  dsimp only
  let evalO := unmaskExiledForPlay o
  let kwFace := { g.playBaseCard o with keywords := g.currentKeywords evalO }
  let fdFace := morphCharacteristicFace kwFace.disguiseCost?.isSome
  let perms := g.playPermissionsFor p o
  let cleanPerms :=
    perms.filter fun pm =>
      pm.isCleanAlt && !pm.asAdventureOnly && g.playPermMatchesFace o pm (some fdFace)
  have htim : g.timingAllowsCast p morphSpellFace none false (some o) true = false :=
    timingAllowsCast_of_untap p morphSpellFace none false (some o) hstep
  have hbranch :
      (if perms.isEmpty then
        g.timingAllowsCast p morphSpellFace (card? := some o) &&
          (o.zone != .exile ||
            (g.exiledBySourceExtraCost? p o).all fun ec =>
              g.canPayLife p ec.payLife && g.costPicksPayable p none (costPicksOfCostSpec ec))
       else
        cleanPerms.any (fun pm =>
          pm.extraCost?.all (fun ec =>
            g.canPayLife p ec.payLife &&
              g.costPicksPayable p (some o.id) (costPicksOfCostSpec ec)
                (exileGraveyardSource := o.zone == .graveyard p)) &&
            ((!g.castSpellsOnlyAsSorcery p && pm.ignoreTiming) ||
              g.timingAllowsCast p morphSpellFace (card? := some o))) ||
          (g.mayCastExiledBySource p o &&
            (g.exiledBySourceExtraCost? p o).all (fun ec =>
              g.canPayLife p ec.payLife && g.costPicksPayable p none (costPicksOfCostSpec ec)) &&
            g.timingAllowsCast p morphSpellFace (card? := some o))) = false := by
    split
    · rw [htim]; rfl
    · have hany :
          cleanPerms.any (fun pm =>
            pm.extraCost?.all (fun ec =>
              g.canPayLife p ec.payLife &&
                g.costPicksPayable p (some o.id) (costPicksOfCostSpec ec)
                  (exileGraveyardSource := o.zone == .graveyard p)) &&
              ((!g.castSpellsOnlyAsSorcery p && pm.ignoreTiming) ||
                g.timingAllowsCast p morphSpellFace (card? := some o))) = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        rw [Array.any_eq_true] at htrue
        rcases htrue with ⟨i, hi, hbody⟩
        have hmemFilt : cleanPerms[i]'hi ∈ cleanPerms :=
          Array.getElem_mem hi
        have hmemPerms : cleanPerms[i]'hi ∈ perms :=
          (Array.mem_filter.mp hmemFilt).1
        have hign := hnoIgn _ hmemPerms
        rw [hign, htim] at hbody
        simp at hbody
      rw [hany, htim]
      simp
  dsimp only [evalO, kwFace, fdFace, perms, cleanPerms] at hbranch
  rw [hbranch]
  simp

/-- CR 502.4 / 702.162a: Without an active `ignoreTiming` resolution-cast permission on `o`,
`Game.canCastMoreThanMeetsTheEye` is `false` during the untap step. -/
theorem canCastMoreThanMeetsTheEye_of_untap {g : Game} (p : PlayerId) (o : GameObject)
    (hstep : g.step = .untap)
    (hnoIgn : ∀ perm ∈ g.playPermissionsFor p o, perm.ignoreTiming = false) :
    g.canCastMoreThanMeetsTheEye p o = false := by
  unfold canCastMoreThanMeetsTheEye
  dsimp only
  cases hof : (g.playBaseCard o).otherFace with
  | none => rfl
  | some back =>
    dsimp only
    split
    · rfl
    · let evalO := unmaskExiledForPlay o
      let bc := g.playBaseCard o
      let backFace : CardDef :=
        { back with
          isToken := bc.isToken
          otherFace := some { bc with isToken := bc.isToken, otherFace := none } }
      let perms := g.playPermissionsFor p o
      let cleanPerms :=
        perms.filter fun pm =>
          pm.isCleanAlt && !pm.asAdventureOnly && g.playPermMatchesFace o pm (some backFace)
      have htim : g.timingAllowsCast p backFace none false (some o) true = false :=
        timingAllowsCast_of_untap p backFace none false (some o) hstep
      have hbranch :
          (if perms.isEmpty then
            g.timingAllowsCast p backFace (card? := some o) &&
              (o.zone != .exile ||
                (g.exiledBySourceExtraCost? p o).all fun ec =>
                  g.canPayLife p ec.payLife && g.costPicksPayable p none (costPicksOfCostSpec ec))
           else
            cleanPerms.any (fun pm =>
              pm.extraCost?.all (fun ec =>
                g.canPayLife p ec.payLife &&
                  g.costPicksPayable p (some o.id) (costPicksOfCostSpec ec)
                    (exileGraveyardSource := o.zone == .graveyard p)) &&
                ((!g.castSpellsOnlyAsSorcery p && pm.ignoreTiming) ||
                  g.timingAllowsCast p backFace (card? := some o))) ||
              (g.mayCastExiledBySource p o &&
                (g.exiledBySourceExtraCost? p o).all (fun ec =>
                  g.canPayLife p ec.payLife && g.costPicksPayable p none (costPicksOfCostSpec ec)) &&
                g.timingAllowsCast p backFace (card? := some o))) = false := by
        split
        · rw [htim]; rfl
        · have hany :
              cleanPerms.any (fun pm =>
                pm.extraCost?.all (fun ec =>
                  g.canPayLife p ec.payLife &&
                    g.costPicksPayable p (some o.id) (costPicksOfCostSpec ec)
                      (exileGraveyardSource := o.zone == .graveyard p)) &&
                  ((!g.castSpellsOnlyAsSorcery p && pm.ignoreTiming) ||
                    g.timingAllowsCast p backFace (card? := some o))) = false := by
            rw [Bool.eq_false_iff]
            intro htrue
            rw [Array.any_eq_true] at htrue
            rcases htrue with ⟨i, hi, hbody⟩
            have hmemFilt : cleanPerms[i]'hi ∈ cleanPerms :=
              Array.getElem_mem hi
            have hmemPerms : cleanPerms[i]'hi ∈ perms :=
              (Array.mem_filter.mp hmemFilt).1
            have hign := hnoIgn _ hmemPerms
            rw [hign, htim] at hbody
            simp at hbody
          rw [hany, htim]
          simp
      dsimp only [evalO, bc, backFace, perms, cleanPerms] at hbranch
      rw [hbranch]
      simp

/-- CR 502.4: Without active `ignoreTiming` resolution-cast permissions, `Game.canCast`
(front-face, face-down Morph/Disguise, and More Than Meets the Eye casting) is `false` during the untap step. -/
theorem canCast_of_untap {g : Game} (p : PlayerId) (o : GameObject)
    (hstep : g.step = .untap)
    (hnoIgnFront :
      let bc0 := g.playBaseCard o
      let o' := if bc0.isSplitCard then { o with printed := bc0.leftSplitCardDef } else o
      ∀ perm ∈ g.playPermissionsFor p o' ++ g.libraryTopPlayPermissionsFor p o',
        perm.ignoreTiming = false)
    (hnoIgnMorph : ∀ perm ∈ g.playPermissionsFor p o, perm.ignoreTiming = false) :
    g.canCast p o = false := by
  unfold canCast
  rw [canCastFrontFace_of_untap p o hstep hnoIgnFront,
      canCastMorphFaceDown_of_untap p o hstep hnoIgnMorph,
      canCastMoreThanMeetsTheEye_of_untap p o hstep hnoIgnMorph]
  rfl

/-- CR 502.4 / 605.3a: No player can activate a mana ability during the untap step
when no mana-payment prompt is pending (`g.pending = .none`). -/
theorem canActivateManaAbility_of_untap_none {g : Game} (p : PlayerId)
    (hstep : g.step = .untap) (hpend : g.pending = .none) :
    g.canActivateManaAbility p = false := by
  unfold canActivateManaAbility
  cases hover : g.over with
  | true => rfl
  | false =>
    simp [hasPriority_of_untap p hstep, hpend]

/-- CR 502.4 / 605.3a: Even when a CR 122.1d stun-counter or CR 616.1 replacement
choice opens during the untap step, no player can activate a mana ability. -/
theorem canActivateManaAbility_of_untap_chooseReplacement {g : Game} (p chooser : PlayerId)
    (choices : Array ReplacementId) (hstep : g.step = .untap)
    (hpend : g.pending = .chooseReplacement chooser choices) :
    g.canActivateManaAbility p = false := by
  unfold canActivateManaAbility
  cases hover : g.over with
  | true => rfl
  | false =>
    simp [hasPriority_of_untap p hstep, hpend]

/-- CR 502.4 / 605.3a: Even if a legend-rule choice opens during untap-step phasing,
no player can activate a mana ability. -/
theorem canActivateManaAbility_of_untap_chooseLegend {g : Game} (p chooser : PlayerId)
    (name : String) (ids : Array ObjectId) (hstep : g.step = .untap)
    (hpend : g.pending = .chooseLegend chooser name ids) :
    g.canActivateManaAbility p = false := by
  unfold canActivateManaAbility
  cases hover : g.over with
  | true => rfl
  | false =>
    simp [hasPriority_of_untap p hstep, hpend]

/-- Predicate characterizing pending states reachable during the untap step
(idle `.none`, CR 122.1d / 616.1 `.chooseReplacement`, or `.chooseLegend`). -/
def isUntapPending : Pending → Prop
  | .none => True
  | .chooseReplacement _ _ => True
  | .chooseLegend _ _ _ => True
  | _ => False

/-- CR 502.4 / 605.3a: No player can activate a mana ability during the untap step
under any untap-reachable pending state (`isUntapPending g.pending`). -/
theorem canActivateManaAbility_of_untap_pending {g : Game} (p : PlayerId)
    (hstep : g.step = .untap) (hpend : isUntapPending g.pending) :
    g.canActivateManaAbility p = false := by
  cases hp : g.pending with
  | none => exact canActivateManaAbility_of_untap_none p hstep hp
  | chooseReplacement ch cs => exact canActivateManaAbility_of_untap_chooseReplacement p ch cs hstep hp
  | chooseLegend ch nm ids => exact canActivateManaAbility_of_untap_chooseLegend p ch nm ids hstep hp
  | _ => rw [hp] at hpend; exact False.elim hpend

/-- CR 502.4 / 602.5: `Game.validateActivation` unconditionally fails during the untap step. -/
theorem validateActivation_of_untap {g : Game} (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (idx? : Option Nat := none) (hstep : g.step = .untap) :
    g.validateActivation p o ab idx? = .error "You don't have priority" := by
  unfold validateActivation
  rw [hasPriority_of_untap p hstep]
  rfl

/-- CR 502.4 / 602.5: `Game.canActivate` is unconditionally `false` during the untap step
(covering both face-down turn-face-up special actions and all normal/loyalty abilities). -/
theorem canActivate_of_untap {g : Game} (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (idx? : Option Nat := none) (hstep : g.step = .untap) :
    g.canActivate p o ab idx? = false := by
  unfold canActivate
  split
  · rw [hasPriority_of_untap p hstep]
    rfl
  · rw [validateActivation_of_untap p o ab idx? hstep]
    rfl

/-! ### 3. No Spells Cast/Resolved & No Abilities Activated/Resolved During Untap -/

/-- CR 502.4: No spell can be cast during the untap step in any casting mode
(normal, Adventure, Omen, MDFC back face, Prototype, split right, Fused,
Sneak, or Beam me up), even if the spell is an Instant or has Flash. -/
theorem castSpell_of_untap {g : Game} (p : PlayerId) (id : ObjectId)
    (asAdventure : Bool := false)
    (sneakAttacker : Option ObjectId := none)
    (beamMeUpCreature : Option ObjectId := none)
    (asBackFace : Bool := false) (asSplitRight : Bool := false)
    (asFused : Bool := false) (asOmen : Bool := false)
    (asPrototyped : Bool := false)
    (hstep : g.step = .untap) :
    g.castSpell p id asAdventure sneakAttacker beamMeUpCreature
      asBackFace asSplitRight asFused asOmen asPrototyped =
      .error "You don't have priority" := by
  unfold castSpell
  rw [hasPriority_of_untap p hstep]
  rfl

/-- CR 502.4 / 605.3a: `Game.activateManaAbilityWith` fails during the untap step
whenever `isUntapPending g.pending` holds. -/
theorem activateManaAbilityWith_of_untap {g : Game} (drain : TrampolineDrain)
    (p : PlayerId) (id : ObjectId) (idx : Nat) (mana : Array ManaType)
    (costIds : Array ObjectId := #[])
    (hstep : g.step = .untap) (hpend : isUntapPending g.pending) :
    g.activateManaAbilityWith drain p id idx mana costIds =
      .error "You can't activate a mana ability now (CR 605.3a)" := by
  unfold activateManaAbilityWith
  rw [canActivateManaAbility_of_untap_pending p hstep hpend]
  rfl

/-- CR 502.4 / 605.3a: `Game.activateManaAbility` fails during the untap step
whenever `isUntapPending g.pending` holds. -/
theorem activateManaAbility_of_untap {g : Game} (p : PlayerId) (id : ObjectId)
    (idx : Nat) (mana : Array ManaType) (costIds : Array ObjectId := #[])
    (hstep : g.step = .untap) (hpend : isUntapPending g.pending) :
    g.activateManaAbility p id idx mana costIds =
      .error "You can't activate a mana ability now (CR 605.3a)" := by
  unfold activateManaAbility
  exact activateManaAbilityWith_of_untap trampolineDrain p id idx mana costIds hstep hpend

/-- CR 502.4 / 605.3a: `Game.tapForManaWith` always returns an error during the
untap step whenever `isUntapPending g.pending` holds. -/
theorem tapForManaWith_of_untap {g : Game} (drain : TrampolineDrain)
    (p : PlayerId) (id : ObjectId) (mana : ManaType)
    (hstep : g.step = .untap) (hpend : isUntapPending g.pending) :
    (g.tapForManaWith drain p id mana).isOk = false := by
  unfold tapForManaWith
  cases hobj : g.findObject? id with
  | none => rfl
  | some o =>
    dsimp only
    cases hidx :
        (g.manaAbilityIndexForWithDefs o (g.manaAbilityDefs o) mana true (prop? := g.proposedSpell) <|>
         g.manaAbilityIndexForWithDefs o (g.manaAbilityDefs o) mana false (prop? := g.proposedSpell)) with
    | none =>
      dsimp only
      cases hfind : (g.manaAbilityDefs o).find? (fun d =>
          g.manaAbilityDefUsable p o d && d.picks.isEmpty &&
          !d.fromHand && !d.fromGraveyard && !d.hasExtraInteractiveCost &&
          d.modeChoices.isEmpty && d.extraEffect?.isNone &&
          (d.output.withType mana).isSome) with
      | none =>
        dsimp only
        split <;> rfl
      | some d =>
        dsimp only
        rw [canActivateManaAbility_of_untap_pending p hstep hpend]
        rfl
    | some i =>
      dsimp only
      cases hdef : (g.manaAbilityDefs o)[i]? with
      | none => rfl
      | some d =>
        dsimp only
        cases hwt : d.output.withType mana with
        | none => rfl
        | some added =>
          dsimp only
          rw [activateManaAbilityWith_of_untap drain p id i added #[] hstep hpend]
          rfl

/-- CR 502.4 / 605.3a: `Game.tapForMana` always returns an error during the untap step
whenever `isUntapPending g.pending` holds. -/
theorem tapForMana_of_untap {g : Game} (p : PlayerId) (id : ObjectId) (mana : ManaType)
    (hstep : g.step = .untap) (hpend : isUntapPending g.pending) :
    (g.tapForMana p id mana).isOk = false := by
  unfold tapForMana
  exact tapForManaWith_of_untap trampolineDrain p id mana hstep hpend

/-- CR 502.4 / 605.3a: `Game.payLifeForColorlessMana` always returns an error during
the untap step whenever `isUntapPending g.pending` holds. -/
theorem payLifeForColorlessMana_of_untap {g : Game} (p : PlayerId) (amount : Nat := 1)
    (hstep : g.step = .untap) (hpend : isUntapPending g.pending) :
    (g.payLifeForColorlessMana p amount).isOk = false := by
  unfold payLifeForColorlessMana
  cases amount with
  | zero => rfl
  | succ n =>
    have hne : (Nat.succ n == 0) = false := rfl
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [canActivateManaAbility_of_untap_pending p hstep hpend]
    rfl

private theorem isOk_ite {ε α : Type} (c : Bool) (t e : Except ε α)
    (ht : c = true → t.isOk = false) (he : c = false → e.isOk = false) :
    (if c = true then t else e).isOk = false := by
  cases c with
  | true => exact ht rfl
  | false => exact he rfl

private theorem fst_ite {α β : Type} (c : Bool) (a b : α) (r : β) :
    (if c = true then (a, r) else (b, r)).1 = if c = true then a else b := by
  cases c <;> rfl

/-- CR 502.4: No ability (face-down turn-face-up special action, mana ability,
loyalty ability, or normal activated ability) can be activated via
`Game.activateAbility` during the untap step whenever `isUntapPending g.pending`. -/
theorem activateAbility_of_untap {g : Game} (p : PlayerId) (id : ObjectId)
    (abilityIdx : Nat) (hstep : g.step = .untap) (hpend : isUntapPending g.pending) :
    (g.activateAbility p id abilityIdx).isOk = false := by
  unfold activateAbility
  cases hobj : g.findObject? id with
  | none => rfl
  | some o =>
    dsimp only
    apply isOk_ite
    · intro _
      cases o.status.faceDown <;> rfl
    · intro _
      cases hab : (g.activatedAbilitiesOf o)[abilityIdx]? with
      | none => rfl
      | some ab =>
        dsimp only
        apply isOk_ite
        · intro _
          rw [hasPriority_of_untap p hstep]
          rfl
        · intro _
          split
          · rename_i i _
            split
            · rename_i d _
              apply isOk_ite
              · intro _
                cases d.output with
                | fixed m =>
                  dsimp only
                  rw [activateManaAbility_of_untap p id i m #[] hstep hpend]
                  rfl
                | _ => rfl
              · intro _; rfl
            · rw [hasPriority_of_untap p hstep]
              rfl
          · rw [hasPriority_of_untap p hstep]
            rfl

/-- CR 502.4: No player can pass priority during the untap step (so no spell or ability
on the stack can resolve via all players passing priority). -/
theorem pass_of_untap {g : Game} (p : PlayerId) (hstep : g.step = .untap) :
    (g.pass p).isOk = false := by
  unfold pass
  cases hover : g.over with
  | true => rfl
  | false =>
    dsimp only
    cases hpne : (g.pending != .none) with
    | true => rfl
    | false =>
      rw [playersReceivePriority_of_untap hstep]
      rfl

/-- CR 502.4: Exact error returned by `Game.pass` during an active, unprompted untap step. -/
theorem pass_of_untap_idle {g : Game} (p : PlayerId)
    (hover : g.over = false) (hpend : g.pending = .none) (hstep : g.step = .untap) :
    g.pass p = .error "No player receives priority right now (CR 117.3a / 514.3)" := by
  unfold pass
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  simp only [hover, hpne, playersReceivePriority_of_untap hstep, Bool.false_eq_true,
    Bool.not_false, ↓reduceIte]
  rfl

/-- CR 502.4 / 305.3: `Game.playLandWith` always fails during the untap step. -/
theorem playLandWith_of_untap {g : Game} (drain : TrampolineDrain) (p : PlayerId)
    (id : ObjectId) (hstep : g.step = .untap) :
    g.playLandWith drain p id = .error "Can't play a land now (CR 116.2a / 305.3)" := by
  unfold playLandWith
  rw [canPlayLand_of_untap p hstep]
  rfl

/-- CR 502.4 / 305.3: `Game.playLand` always fails during the untap step. -/
theorem playLand_of_untap {g : Game} (p : PlayerId) (id : ObjectId)
    (hstep : g.step = .untap) :
    g.playLand p id = .error "Can't play a land now (CR 116.2a / 305.3)" := by
  unfold playLand
  exact playLandWith_of_untap trampolineDrain p id hstep

/-- CR 502.4 / 305.3 / 712.8b: `Game.playBackFaceLandWith` always fails during the untap step. -/
theorem playBackFaceLandWith_of_untap {g : Game} (drain : TrampolineDrain) (p : PlayerId)
    (id : ObjectId) (hstep : g.step = .untap) :
    g.playBackFaceLandWith drain p id = .error "Can't play a land now (CR 116.2a / 305.3)" := by
  unfold playBackFaceLandWith
  rw [canPlayLand_of_untap p hstep]
  rfl

/-- CR 502.4 / 305.3 / 712.8b: `Game.playBackFaceLand` always fails during the untap step. -/
theorem playBackFaceLand_of_untap {g : Game} (p : PlayerId) (id : ObjectId)
    (hstep : g.step = .untap) :
    g.playBackFaceLand p id = .error "Can't play a land now (CR 116.2a / 305.3)" := by
  unfold playBackFaceLand
  exact playBackFaceLandWith_of_untap trampolineDrain p id hstep

/-- CR 502.4 / 116.2f / 702.62a: `Game.suspendCard` always fails during the untap step. -/
theorem suspendCard_of_untap {g : Game} (p : PlayerId) (id : ObjectId)
    (hstep : g.step = .untap) :
    g.suspendCard p id = .error "You don't have priority" := by
  unfold suspendCard
  rw [hasPriority_of_untap p hstep]
  rfl

/-- CR 502.4 / 116.2h / 702.143a: `Game.foretellCard` always fails during the untap step. -/
theorem foretellCard_of_untap {g : Game} (p : PlayerId) (id : ObjectId)
    (hstep : g.step = .untap) :
    g.foretellCard p id = .error "You don't have priority" := by
  unfold foretellCard
  rw [hasPriority_of_untap p hstep]
  rfl

/-- CR 502.4 / 116.2k / 702.170a: `Game.plotCard` always fails during the untap step. -/
theorem plotCard_of_untap {g : Game} (p : PlayerId) (id : ObjectId)
    (useLibraryPlotCost? : Option Bool := none) (hstep : g.step = .untap) :
    g.plotCard p id useLibraryPlotCost? =
      .error "You can only plot a card any time you could cast a sorcery (CR 702.170a)" := by
  unfold plotCard
  rw [asSorcery?_of_untap p hstep]
  rfl

/-- CR 502.4 / 116.2g / 702.139a: `Game.putCompanionIntoHand` always fails during the untap step. -/
theorem putCompanionIntoHand_of_untap {g : Game} (p : PlayerId) (hstep : g.step = .untap) :
    g.putCompanionIntoHand p =
      .error "You can put your companion into your hand only any time you could cast a sorcery (CR 702.139a)" := by
  unfold putCompanionIntoHand
  rw [asSorcery?_of_untap p hstep]
  rfl

/-- CR 502.4 / 116.2m / 709.5: `Game.unlockDoor` always fails during the untap step. -/
theorem unlockDoor_of_untap {g : Game} (p : PlayerId) (id : ObjectId) (rightDoor : Bool)
    (hstep : g.step = .untap) :
    g.unlockDoor p id rightDoor = .error "You don't have priority" := by
  unfold unlockDoor
  rw [hasPriority_of_untap p hstep]
  rfl

/-- Every priority action blocked by CR 502.4 during the untap step: passing
priority (blocking stack resolution), casting any spell variant, activating any
ability or mana ability, playing a land, and taking any priority special action. -/
def isUntapBlockedAction : Action → Bool
  | .pass
  | .playLand _ | .playBackFaceLand _
  | .tapForMana _ _ | .activateManaAbility _ _ _ _ | .payLifeForColorless _
  | .cast _ | .castAdventure _ | .castOmen _ | .castBackFace _
  | .castPrototyped _ | .castSplitRight _ | .castFused _
  | .castWithSneak _ _ | .castWithBeamMeUp _ _
  | .activate _ _
  | .suspend _ | .foretell _ | .plot _ _ | .companionToHand | .unlockDoor _ _ => true
  | _ => false

/-- CR 502.4: Every untap-blocked action fails in `Game.applyActionFor` during the
untap step whenever `isUntapPending g.pending` holds (covering both idle untap
and untap-step replacement/legend choices). -/
theorem applyActionFor_untapBlocked_isOk_false {g : Game} (p : PlayerId) (a : Action)
    (hblk : isUntapBlockedAction a = true)
    (hstep : g.step = .untap) (hpend : isUntapPending g.pending) :
    (g.applyActionFor p a).isOk = false := by
  cases a with
  | pass =>
    exact pass_of_untap p hstep
  | playLand id =>
    simp only [applyActionFor]
    cases hp : g.pending with
    | none | chooseReplacement _ _ | chooseLegend _ _ _ =>
      dsimp only; rw [playLand_of_untap p id hstep]; rfl
    | _ => rw [hp] at hpend; exact False.elim hpend
  | playBackFaceLand id =>
    simp only [applyActionFor]
    cases hp : g.pending with
    | none | chooseReplacement _ _ | chooseLegend _ _ _ =>
      dsimp only; rw [playBackFaceLand_of_untap p id hstep]; rfl
    | _ => rw [hp] at hpend; exact False.elim hpend
  | tapForMana id m =>
    exact tapForMana_of_untap p id m hstep hpend
  | activateManaAbility id idx mana costIds =>
    simp only [applyActionFor]
    rw [activateManaAbility_of_untap p id idx mana costIds hstep hpend]; rfl
  | payLifeForColorless amt =>
    exact payLifeForColorlessMana_of_untap p amt hstep hpend
  | cast id =>
    simp only [applyActionFor]
    cases hp : g.pending with
    | none | chooseReplacement _ _ | chooseLegend _ _ _ =>
      dsimp only; rw [castSpell_of_untap p id (hstep := hstep)]; rfl
    | _ => rw [hp] at hpend; exact False.elim hpend
  | castAdventure id =>
    simp only [applyActionFor]
    cases hp : g.pending with
    | none | chooseReplacement _ _ | chooseLegend _ _ _ =>
      dsimp only; rw [castSpell_of_untap p id (asAdventure := true) (hstep := hstep)]; rfl
    | _ => rw [hp] at hpend; exact False.elim hpend
  | castOmen id =>
    simp only [applyActionFor]
    cases hp : g.pending with
    | none | chooseReplacement _ _ | chooseLegend _ _ _ =>
      dsimp only; rw [castSpell_of_untap p id (asOmen := true) (hstep := hstep)]; rfl
    | _ => rw [hp] at hpend; exact False.elim hpend
  | castBackFace id =>
    simp only [applyActionFor]
    cases hp : g.pending with
    | none | chooseReplacement _ _ | chooseLegend _ _ _ =>
      dsimp only; rw [castSpell_of_untap p id (asBackFace := true) (hstep := hstep)]; rfl
    | _ => rw [hp] at hpend; exact False.elim hpend
  | castPrototyped id =>
    simp only [applyActionFor]
    cases hp : g.pending with
    | none | chooseReplacement _ _ | chooseLegend _ _ _ =>
      dsimp only; rw [castSpell_of_untap p id (asPrototyped := true) (hstep := hstep)]; rfl
    | _ => rw [hp] at hpend; exact False.elim hpend
  | castSplitRight id =>
    simp only [applyActionFor]
    cases hp : g.pending with
    | none | chooseReplacement _ _ | chooseLegend _ _ _ =>
      dsimp only; rw [castSpell_of_untap p id (asSplitRight := true) (hstep := hstep)]; rfl
    | _ => rw [hp] at hpend; exact False.elim hpend
  | castFused id =>
    simp only [applyActionFor]
    rw [castSpell_of_untap p id (asFused := true) (hstep := hstep)]; rfl
  | castWithSneak id atk =>
    simp only [applyActionFor]
    rw [castSpell_of_untap p id (sneakAttacker := some atk) (hstep := hstep)]; rfl
  | castWithBeamMeUp id cr =>
    simp only [applyActionFor]
    rw [castSpell_of_untap p id (beamMeUpCreature := some cr) (hstep := hstep)]; rfl
  | activate id idx =>
    exact activateAbility_of_untap p id idx hstep hpend
  | suspend id =>
    simp only [applyActionFor]
    rw [suspendCard_of_untap p id hstep]; rfl
  | foretell id =>
    simp only [applyActionFor]
    rw [foretellCard_of_untap p id hstep]; rfl
  | plot id useLib =>
    simp only [applyActionFor]
    rw [plotCard_of_untap p id useLib hstep]; rfl
  | companionToHand =>
    simp only [applyActionFor]
    rw [putCompanionIntoHand_of_untap p hstep]; rfl
  | unlockDoor id rightDoor =>
    simp only [applyActionFor]
    rw [unlockDoor_of_untap p id rightDoor hstep]; rfl
  | _ => simp [isUntapBlockedAction] at hblk

private theorem isDirectBypassAction_false_of_untapBlocked {a : Action}
    (hblk : isUntapBlockedAction a = true) :
    isDirectBypassAction a = false := by
  cases a <;> first | rfl | simp [isUntapBlockedAction] at hblk

/-- CR 502.4: Every untap-blocked action fails in `Game.applyAction` (for any caller,
even under CR 724.5 player control) whenever `g.step = .untap` and
`isUntapPending g.pending`. -/
theorem applyAction_untapBlocked_isOk_false {g : Game} (caller : PlayerId) (a : Action)
    (hblk : isUntapBlockedAction a = true)
    (hstep : g.step = .untap) (hpend : isUntapPending g.pending) :
    (g.applyAction caller a).isOk = false := by
  have hnb : isDirectBypassAction a = false := isDirectBypassAction_false_of_untapBlocked hblk
  have hdis : g.applyAction caller a =
      if g.over then .error "The game is over"
      else
        match g.rawActor with
        | some whose =>
          if g.decidesFor caller whose then g.applyActionFor whose a
          else
            match g.controllingPlayerOf? whose with
            | some ctrl =>
              .error s!"{g.playerName ctrl} controls {g.playerName whose} and makes their choices (CR 724.5)"
            | none => g.applyActionFor caller a
        | none => g.applyActionFor caller a := by
    cases a <;> simp only [isDirectBypassAction, Bool.true_eq_false] at hnb
    all_goals
      unfold applyAction
      cases hover : g.over with
      | true => rfl
      | false =>
        cases hraw : g.rawActor with
        | none => rfl
        | some whose =>
          cases hdec : g.decidesFor caller whose with
          | true => rfl
          | false =>
            cases hctrl : g.controllingPlayerOf? whose with
            | none => rfl
            | some ctrl => rfl
  rw [hdis]
  cases hover : g.over with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hraw : g.rawActor with
    | none => exact applyActionFor_untapBlocked_isOk_false caller a hblk hstep hpend
    | some whose =>
      dsimp only
      cases hdec : g.decidesFor caller whose with
      | true =>
        simp only [↓reduceIte]
        exact applyActionFor_untapBlocked_isOk_false whose a hblk hstep hpend
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hctrl : g.controllingPlayerOf? whose with
        | none => exact applyActionFor_untapBlocked_isOk_false caller a hblk hstep hpend
        | some ctrl => rfl

/-- CR 502.4: Every untap-blocked action fails at the top-level `Game.apply`
entry point whenever `g.step = .untap` and `isUntapPending g.pending`. -/
theorem apply_untapBlocked_isOk_false {g : Game} (caller : PlayerId) (a : Action)
    (hblk : isUntapBlockedAction a = true)
    (hstep : g.step = .untap) (hpend : isUntapPending g.pending) :
    (g.apply caller a).isOk = false := by
  unfold apply
  have hfail := applyAction_untapBlocked_isOk_false caller a hblk hstep hpend
  cases hres : g.applyAction caller a with
  | error e => rfl
  | ok g1 =>
    rw [hres] at hfail
    cases hfail

/-- CR 502.4: Any successful `.pass` through `Game.applyAction` guarantees the
game is not in the untap step (connecting with `applyAction_pass_boundary`). -/
theorem applyAction_pass_ne_untap {g g' : Game} {caller : PlayerId}
    (hok : g.applyAction caller .pass = .ok g') :
    g.step ≠ .untap := by
  have ⟨_, _, hpr, _⟩ := applyAction_pass_boundary hok
  intro hstep
  rw [playersReceivePriority_of_untap hstep] at hpr
  exact Bool.noConfusion hpr

/-! ### 4. Event-Journal & Batch Trigger-Holding Invariants (CR 502.4 / 603.2 / 603.3) -/

/-- Projection of the fields governed by CR 502.4 across event-journal reducers:
stack, held waiting triggers, task queue, step, pending prompt, priority, game
result, task-insertion base, and active player. -/
private structure UntapCoreFields where
  stack : Array StackEntry
  waitingTriggers : Array WaitingTrigger
  tasks : Array TaskFrame
  step : Step
  pending : Pending
  priority : PlayerId
  result : Option GameResult
  taskInsertBase : Option Nat
  activePlayer : PlayerId

private def untapCoreFields (g : Game) : UntapCoreFields :=
  { stack := g.stack
    waitingTriggers := g.waitingTriggers
    tasks := g.tasks
    step := g.step
    pending := g.pending
    priority := g.priority
    result := g.result
    taskInsertBase := g.taskInsertBase
    activePlayer := g.activePlayer }

private theorem untapCoreFields_stack {g1 g2 : Game}
    (h : untapCoreFields g1 = untapCoreFields g2) : g1.stack = g2.stack :=
  congrArg UntapCoreFields.stack h

private theorem untapCoreFields_waitingTriggers {g1 g2 : Game}
    (h : untapCoreFields g1 = untapCoreFields g2) : g1.waitingTriggers = g2.waitingTriggers :=
  congrArg UntapCoreFields.waitingTriggers h

private theorem untapCoreFields_tasks {g1 g2 : Game}
    (h : untapCoreFields g1 = untapCoreFields g2) : g1.tasks = g2.tasks :=
  congrArg UntapCoreFields.tasks h

private theorem untapCoreFields_step {g1 g2 : Game}
    (h : untapCoreFields g1 = untapCoreFields g2) : g1.step = g2.step :=
  congrArg UntapCoreFields.step h

private theorem untapCoreFields_pending {g1 g2 : Game}
    (h : untapCoreFields g1 = untapCoreFields g2) : g1.pending = g2.pending :=
  congrArg UntapCoreFields.pending h

private theorem untapCoreFields_priority {g1 g2 : Game}
    (h : untapCoreFields g1 = untapCoreFields g2) : g1.priority = g2.priority :=
  congrArg UntapCoreFields.priority h

private theorem untapCoreFields_result {g1 g2 : Game}
    (h : untapCoreFields g1 = untapCoreFields g2) : g1.result = g2.result :=
  congrArg UntapCoreFields.result h

private theorem untapCoreFields_taskInsertBase {g1 g2 : Game}
    (h : untapCoreFields g1 = untapCoreFields g2) : g1.taskInsertBase = g2.taskInsertBase :=
  congrArg UntapCoreFields.taskInsertBase h

private theorem untapCoreFields_activePlayer {g1 g2 : Game}
    (h : untapCoreFields g1 = untapCoreFields g2) : g1.activePlayer = g2.activePlayer :=
  congrArg UntapCoreFields.activePlayer h

/-- Every post-processing pass in `Game.applyChange` (`capturedExilePerms?`,
`updatePhasedOutTracking`, and `syncBattlefieldControlChanges`) mutates `Game`
exclusively via `setObjectAt`, so any projection invariant under `setObjectAt`
is determined solely by the inner `applyRulesEvent` / `applyEngineChange`. -/
private theorem applyChange_proj {α : Type} (proj : Game → α)
    (hset : ∀ (g : Game) (i : Nat) (o : GameObject) (hi : i < g.objects.size)
      (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone),
      proj (g.setObjectAt i o hi hid hzone) = proj g)
    (g : Game) (c : GameChange) (evIdx? : Option Nat) :
    proj (g.applyChange c evIdx?) =
      proj (match c with
        | .rules r => g.applyRulesEvent r evIdx?
        | .engine e => g.applyEngineChange e evIdx?) := by
  have hph : ∀ (st : Game) (oid : ObjectId) (pIdx? : Option Nat) (pCtrl? : Option PlayerId),
      proj (setPhasedFields st oid pIdx? pCtrl?) = proj st := by
    intro st oid pIdx? pCtrl?
    unfold setPhasedFields
    split
    · exact hset ..
    · rfl
  have hupd : ∀ (ga gb : Game) (ch : GameChange) (ev? : Option Nat),
      proj (updatePhasedOutTracking ga gb ch ev?) = proj gb := by
    intro ga gb ch ev?
    unfold updatePhasedOutTracking
    split
    · split
      · exact hph ..
      · rfl
    · split
      · rfl
      · dsimp only; split
        · split
          · exact hph ..
          · rw [hph, hph]
        · rw [hph, hph]
    · split
      · rfl
      · rw [hph, hph]
    · split
      · dsimp only; split
        · exact hph ..
        · rw [hph, hph]
      · split
        · exact hph ..
        · rfl
    · rfl
  have hsync : ∀ (st : Game) (ch : GameChange) (preBf : Array (ObjectId × Option PlayerId))
      (ev? : Option Nat),
      proj (syncBattlefieldControlChanges st ch preBf ev?) = proj st := by
    intro st ch preBf ev?
    unfold syncBattlefieldControlChanges
    extract_lets nonInitMatId?
    rw [← Array.foldl_toList]
    have hfold : ∀ (ls : List GameObject) (acc : Game),
        proj (ls.foldl (syncBattlefieldControlChangesStep st nonInitMatId? preBf ev?) acc) =
          proj acc := by
      intro ls
      induction ls with
      | nil => intro acc; rfl
      | cons x rest ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih]
        unfold syncBattlefieldControlChangesStep
        extract_lets res sick' cc' echo' echoIdx'
        split
        · split
          · exact hset ..
          · rfl
        · rfl
    exact hfold _ st
  unfold applyChange
  extract_lets capturedExilePerms? mayAffectLayer2 preBf g1 g1' g2
  have hg1' : proj g1' = proj g1 := by
    dsimp only [g1']
    cases capturedExilePerms? with
    | none => rfl
    | some p =>
      dsimp only
      split
      · exact hset ..
      · rfl
  have hg2 : proj g2 = proj g1 := (hupd g g1' c evIdx?).trans hg1'
  split
  · exact hg2
  · exact (hsync g2 c preBf evIdx?).trans hg2

private theorem applyChange_rules_untapCoreFields (g : Game) (r : RulesEvent)
    (evIdx? : Option Nat) :
    untapCoreFields (g.applyChange (.rules r) evIdx?) =
      untapCoreFields (g.applyRulesEvent r evIdx?) :=
  applyChange_proj untapCoreFields (fun _ _ _ _ _ _ => rfl) g (.rules r) evIdx?

private theorem applyChange_engine_untapCoreFields (g : Game) (e : EngineChange)
    (evIdx? : Option Nat) :
    untapCoreFields (g.applyChange (.engine e) evIdx?) =
      untapCoreFields (g.applyEngineChange e evIdx?) :=
  applyChange_proj untapCoreFields (fun _ _ _ _ _ _ => rfl) g (.engine e) evIdx?

private theorem applyChange_rules_players (g : Game) (r : RulesEvent)
    (evIdx? : Option Nat) :
    (g.applyChange (.rules r) evIdx?).players = (g.applyRulesEvent r evIdx?).players :=
  applyChange_proj (·.players) (fun _ _ _ _ _ _ => rfl) g (.rules r) evIdx?

private theorem applyChange_engine_players (g : Game) (e : EngineChange)
    (evIdx? : Option Nat) :
    (g.applyChange (.engine e) evIdx?).players = (g.applyEngineChange e evIdx?).players :=
  applyChange_proj (·.players) (fun _ _ _ _ _ _ => rfl) g (.engine e) evIdx?

private theorem stillInGame_eq_of_players_eq {g1 g2 : Game} (h : g1.players = g2.players)
    (p : PlayerId) :
    g1.stillInGame p = g2.stillInGame p := by
  unfold stillInGame Game.HasPlayer Game.playerOf
  simp only [h]
  rfl

/-- CR 500.1 / 502.4: `TurnEvent.stepBegan st ap` sets `g.step := st`. -/
theorem applyTurnEvent_stepBegan_step (g : Game) (st : Step) (ap : PlayerId) :
    (g.applyTurnEvent (.stepBegan st ap)).step = st := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  rfl

/-- CR 502.4: `TurnEvent.stepBegan st ap` leaves `stack`, `waitingTriggers`,
`tasks`, `pending`, and `priority` unchanged (step entry never flushes held
triggers or modifies the stack). -/
theorem applyTurnEvent_stepBegan_preserves_stack_waiting_tasks (g : Game)
    (st : Step) (ap : PlayerId) :
    (g.applyTurnEvent (.stepBegan st ap)).stack = g.stack ∧
    (g.applyTurnEvent (.stepBegan st ap)).waitingTriggers = g.waitingTriggers ∧
    (g.applyTurnEvent (.stepBegan st ap)).tasks = g.tasks ∧
    (g.applyTurnEvent (.stepBegan st ap)).pending = g.pending ∧
    (g.applyTurnEvent (.stepBegan st ap)).priority = g.priority := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- CR 502.4: `TurnEvent.stepEnded .untap` is the identity on `Game` state
(leaving `stack`, `waitingTriggers`, `tasks`, `step`, `pending`, and `priority` untouched). -/
theorem applyTurnEvent_stepEnded_untap_eq (g : Game) :
    g.applyTurnEvent (.stepEnded .untap) = g := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  rfl

/-- CR 502.4: `TurnEvent.phaseBegan ph` leaves `stack`, `waitingTriggers`,
`tasks`, `step`, `pending`, and `priority` unchanged. -/
theorem applyTurnEvent_phaseBegan_preserves_stack_waiting_tasks (g : Game) (ph : Phase) :
    (g.applyTurnEvent (.phaseBegan ph)).stack = g.stack ∧
    (g.applyTurnEvent (.phaseBegan ph)).waitingTriggers = g.waitingTriggers ∧
    (g.applyTurnEvent (.phaseBegan ph)).tasks = g.tasks ∧
    (g.applyTurnEvent (.phaseBegan ph)).step = g.step ∧
    (g.applyTurnEvent (.phaseBegan ph)).pending = g.pending ∧
    (g.applyTurnEvent (.phaseBegan ph)).priority = g.priority := by
  have h : untapCoreFields (g.applyTurnEvent (.phaseBegan ph)) = untapCoreFields g := by
    unfold applyTurnEvent
    dsimp only
    unfold applyPhaseBeganEvent
    repeat (first | rfl | dsimp only | split)
  exact ⟨untapCoreFields_stack h, untapCoreFields_waitingTriggers h,
         untapCoreFields_tasks h, untapCoreFields_step h,
         untapCoreFields_pending h, untapCoreFields_priority h⟩

/-- CR 502.3 / 502.4: Applying `PermanentEvent.untapped` modifies only the tapped
object's status, leaving `stack`, `waitingTriggers`, `tasks`, `step`, `pending`,
and `priority` unchanged. -/
theorem applyPermanentEvent_untapped_preserves_stack_waiting_tasks_step
    (g : Game) (eo : EventObject) (evIdx? : Option Nat) :
    (g.applyPermanentEvent (.untapped eo) evIdx?).stack = g.stack ∧
    (g.applyPermanentEvent (.untapped eo) evIdx?).waitingTriggers = g.waitingTriggers ∧
    (g.applyPermanentEvent (.untapped eo) evIdx?).tasks = g.tasks ∧
    (g.applyPermanentEvent (.untapped eo) evIdx?).step = g.step ∧
    (g.applyPermanentEvent (.untapped eo) evIdx?).pending = g.pending ∧
    (g.applyPermanentEvent (.untapped eo) evIdx?).priority = g.priority := by
  have h : untapCoreFields (g.applyPermanentEvent (.untapped eo) evIdx?) = untapCoreFields g := by
    unfold applyPermanentEvent applyPermanentTapPhaseEvent
    dsimp only
    split <;> rfl
  exact ⟨untapCoreFields_stack h, untapCoreFields_waitingTriggers h,
         untapCoreFields_tasks h, untapCoreFields_step h,
         untapCoreFields_pending h, untapCoreFields_priority h⟩

/-- CR 502.1 / 502.4: Applying `PermanentEvent.phasedIn` modifies only the phased-in
object's status, leaving `stack`, `waitingTriggers`, `tasks`, `step`, `pending`,
and `priority` unchanged. -/
theorem applyPermanentEvent_phasedIn_preserves_stack_waiting_tasks_step
    (g : Game) (eo : EventObject) (evIdx? : Option Nat) :
    (g.applyPermanentEvent (.phasedIn eo) evIdx?).stack = g.stack ∧
    (g.applyPermanentEvent (.phasedIn eo) evIdx?).waitingTriggers = g.waitingTriggers ∧
    (g.applyPermanentEvent (.phasedIn eo) evIdx?).tasks = g.tasks ∧
    (g.applyPermanentEvent (.phasedIn eo) evIdx?).step = g.step ∧
    (g.applyPermanentEvent (.phasedIn eo) evIdx?).pending = g.pending ∧
    (g.applyPermanentEvent (.phasedIn eo) evIdx?).priority = g.priority := by
  have h : untapCoreFields (g.applyPermanentEvent (.phasedIn eo) evIdx?) = untapCoreFields g := by
    unfold applyPermanentEvent applyPermanentTapPhaseEvent
    dsimp only
    split <;> rfl
  exact ⟨untapCoreFields_stack h, untapCoreFields_waitingTriggers h,
         untapCoreFields_tasks h, untapCoreFields_step h,
         untapCoreFields_pending h, untapCoreFields_priority h⟩

/-- CR 502.4 / 603.2: Enqueuing triggered abilities onto `waitingTriggers` never
pushes onto `g.stack`, never schedules tasks on `g.tasks`, and preserves `step`,
`pending`, and `priority`. -/
theorem enqueueWaitingTriggers_preserves_stack_tasks_step (g : Game)
    (wts : Array WaitingTrigger) :
    (g.enqueueWaitingTriggers wts).stack = g.stack ∧
    (g.enqueueWaitingTriggers wts).tasks = g.tasks ∧
    (g.enqueueWaitingTriggers wts).step = g.step ∧
    (g.enqueueWaitingTriggers wts).pending = g.pending ∧
    (g.enqueueWaitingTriggers wts).priority = g.priority := by
  unfold enqueueWaitingTriggers
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [applyEngineChange, applyQueueLogPfeChange, applyQueueLogChange]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- CR 502.4 / 603.2: `Game.enqueueWaitingTriggers` appends all living-controller
triggers to the back of `g.waitingTriggers`, preserving all previously held triggers. -/
theorem enqueueWaitingTriggers_appends_waitingTriggers (g : Game)
    (wts : Array WaitingTrigger) :
    (g.enqueueWaitingTriggers wts).waitingTriggers =
      g.waitingTriggers ++ wts.filter (fun wt => g.stillInGame wt.controller) := by
  unfold enqueueWaitingTriggers
  dsimp only
  cases h : (wts.filter (fun wt => g.stillInGame wt.controller)).isEmpty with
  | true =>
    simp only [↓reduceIte]
    have hsz : (wts.filter (fun wt => g.stillInGame wt.controller)).size = 0 :=
      Array.isEmpty_iff_size_eq_zero.mp h
    have hempty : wts.filter (fun wt => g.stillInGame wt.controller) = #[] :=
      Array.eq_empty_of_size_eq_zero hsz
    simp [hempty]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [applyEngineChange, applyQueueLogPfeChange, applyQueueLogChange]
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem recordTriggeredWithOrigin_untapCoreFields (g : Game)
    (source : EventObject) (controller : PlayerId) (ability : TriggeredAbility)
    (origin : BatchId) (grantorId? : Option ObjectId := none) :
    untapCoreFields (g.recordTriggeredWithOrigin source controller ability origin grantorId?) =
      untapCoreFields g := by
  unfold recordTriggeredWithOrigin
  dsimp only [GameEvent.change, GameEvent.withBatch, GameEvent.triggered]
  rw [applyChange_rules_untapCoreFields]
  dsimp only [applyRulesEvent, applyTriggerQueueEvent]
  rfl

private theorem recordTriggeredWithOrigin_players (g : Game)
    (source : EventObject) (controller : PlayerId) (ability : TriggeredAbility)
    (origin : BatchId) (grantorId? : Option ObjectId := none) :
    (g.recordTriggeredWithOrigin source controller ability origin grantorId?).players = g.players := by
  unfold recordTriggeredWithOrigin
  dsimp only [GameEvent.change, GameEvent.withBatch, GameEvent.triggered]
  rw [applyChange_rules_players]
  dsimp only [applyRulesEvent, applyTriggerQueueEvent]
  rfl

/-- CR 502.4 / 603.2: `Game.recordTriggeredWithOrigin` records `TriggerQueueEvent.triggered`
without modifying `stack`, `waitingTriggers`, `tasks`, `step`, `pending`, or `priority`. -/
theorem recordTriggeredWithOrigin_preserves_stack_waiting_tasks_step (g : Game)
    (source : EventObject) (controller : PlayerId) (ability : TriggeredAbility)
    (origin : BatchId) :
    (g.recordTriggeredWithOrigin source controller ability origin).stack = g.stack ∧
    (g.recordTriggeredWithOrigin source controller ability origin).waitingTriggers = g.waitingTriggers ∧
    (g.recordTriggeredWithOrigin source controller ability origin).tasks = g.tasks ∧
    (g.recordTriggeredWithOrigin source controller ability origin).step = g.step ∧
    (g.recordTriggeredWithOrigin source controller ability origin).pending = g.pending ∧
    (g.recordTriggeredWithOrigin source controller ability origin).priority = g.priority := by
  have h := recordTriggeredWithOrigin_untapCoreFields g source controller ability origin
  exact ⟨untapCoreFields_stack h, untapCoreFields_waitingTriggers h,
         untapCoreFields_tasks h, untapCoreFields_step h,
         untapCoreFields_pending h, untapCoreFields_priority h⟩

private theorem closeBatchPlayerDesignations_untapCoreFields (batchId : BatchId)
    (g : Game) (pl : Player) :
    untapCoreFields (closeBatchPlayerDesignations batchId g pl) = untapCoreFields g := by
  unfold closeBatchPlayerDesignations
  dsimp only
  have hdesig : ∀ (acc : Game) (p : PlayerId) (d : PlayerDesignation),
      untapCoreFields (pushInBatch batchId acc
        (GameEvent.gainedDesignation acc.turnNumber p d (cause := some (.gameRule .staticAbility)))) =
        untapCoreFields acc := by
    intro acc p d
    unfold pushInBatch
    dsimp only [GameEvent.gainedDesignation, GameEvent.withBatch, GameEvent.change]
    rw [applyChange_rules_untapCoreFields]
    dsimp only [applyRulesEvent, applyPlayerEvent, applyPlayerStatusEvent,
      applyPlayerRingMonarchDesignationEvent]
    split <;> rfl
  have hlog : ∀ (acc : Game) (msg : String),
      untapCoreFields (pushInBatch batchId acc (GameEvent.engine acc.turnNumber (.logMsg msg))) =
        untapCoreFields acc := by
    intro acc msg
    unfold pushInBatch
    dsimp only [GameEvent.change]
    rw [applyChange_engine_untapCoreFields]
    dsimp only [applyEngineChange, applyQueueLogPfeChange, applyQueueLogChange]
    rfl
  split
  · split
    · rw [hlog, hdesig, hlog, hdesig]
    · rw [hlog, hdesig]
  · split
    · rw [hlog, hdesig]
    · rfl

private theorem closeBatchRingBearer_untapCoreFields (batchId : BatchId)
    (g : Game) (pl : Player) :
    untapCoreFields (closeBatchRingBearer batchId g pl) = untapCoreFields g := by
  unfold closeBatchRingBearer
  cases pl.ringBearerId with
  | none => rfl
  | some rid =>
    dsimp only
    have hrb : ∀ (acc : Game) (snap : EventObject),
        untapCoreFields (pushInBatch batchId acc
          (GameEvent.designation acc.turnNumber snap .ringBearer false
            (cause := .gameRule .staticAbility))) = untapCoreFields acc := by
      intro acc snap
      unfold pushInBatch
      dsimp only [GameEvent.designation, GameEvent.withBatch, GameEvent.change]
      rw [applyChange_rules_untapCoreFields]
      dsimp only [applyRulesEvent, applyPermanentEvent, applyPermanentDesignationEvent]
      split
      · cases snap.controller.orElse _ <;> rfl
      · cases snap.id <;> rfl
    cases g.findObject? rid with
    | none => exact hrb g _
    | some o =>
      dsimp only
      split
      · rfl
      · exact hrb g _

private theorem closeBatchNonCreatureCombat_untapCoreFields (pre : GameSnapshot)
    (batchId : BatchId) (acc : Game) (o : GameObject) :
    untapCoreFields (closeBatchNonCreatureCombat pre batchId acc o) = untapCoreFields acc :=
  closeBatchNonCreatureCombat_proj untapCoreFields pre batchId acc o (fun st snap => by
    unfold pushInBatch
    dsimp only [GameEvent.removedFromCombat, GameEvent.withBatch, GameEvent.change]
    rw [applyChange_rules_untapCoreFields]
    dsimp only [applyRulesEvent, applyCombatEvent]
    split <;> rfl)

private theorem closeBatchConsumeDelayed_untapCoreFields (batchId : BatchId)
    (acc : Game) (item : PlayerId × DelayedTriggerKind × EventCause) :
    untapCoreFields (closeBatchConsumeDelayed batchId acc item) = untapCoreFields acc := by
  unfold closeBatchConsumeDelayed
  dsimp only
  split
  · unfold pushInBatch
    dsimp only [GameEvent.delayedTriggerConsumed, GameEvent.withBatch, GameEvent.change]
    rw [applyChange_rules_untapCoreFields]
    dsimp only [applyRulesEvent, applyDelayedTriggerEvent]
    split <;> rfl
  · rfl

private theorem closeBatchConsumeDelayed_players (batchId : BatchId)
    (acc : Game) (item : PlayerId × DelayedTriggerKind × EventCause) :
    (closeBatchConsumeDelayed batchId acc item).players = acc.players := by
  unfold closeBatchConsumeDelayed
  dsimp only
  split
  · unfold pushInBatch
    dsimp only [GameEvent.delayedTriggerConsumed, GameEvent.withBatch, GameEvent.change]
    rw [applyChange_rules_players]
    dsimp only [applyRulesEvent, applyDelayedTriggerEvent]
    split <;> rfl
  · rfl

private theorem closeBatchPreSteps_untapCoreFields (pre : GameSnapshot) (batchId : BatchId)
    (g : Game) :
    let g1 := g.players.foldl (closeBatchPlayerDesignations batchId) g
    let g2 := g1.players.foldl (closeBatchRingBearer batchId) g1
    let g3 := g2.battlefield.foldl (closeBatchNonCreatureCombat pre batchId) g2
    untapCoreFields g3 = untapCoreFields g := by
  have hfold1 : ∀ (ls : List Player) (acc : Game),
      untapCoreFields (ls.foldl (closeBatchPlayerDesignations batchId) acc) = untapCoreFields acc := by
    intro ls; induction ls with
    | nil => intro acc; rfl
    | cons pl rest ih => intro acc; simp only [List.foldl_cons]; rw [ih, closeBatchPlayerDesignations_untapCoreFields]
  have hfold2 : ∀ (ls : List Player) (acc : Game),
      untapCoreFields (ls.foldl (closeBatchRingBearer batchId) acc) = untapCoreFields acc := by
    intro ls; induction ls with
    | nil => intro acc; rfl
    | cons pl rest ih => intro acc; simp only [List.foldl_cons]; rw [ih, closeBatchRingBearer_untapCoreFields]
  have hfold3 : ∀ (ls : List GameObject) (acc : Game),
      untapCoreFields (ls.foldl (closeBatchNonCreatureCombat pre batchId) acc) = untapCoreFields acc := by
    intro ls; induction ls with
    | nil => intro acc; rfl
    | cons o rest ih => intro acc; simp only [List.foldl_cons]; rw [ih, closeBatchNonCreatureCombat_untapCoreFields]
  dsimp only
  rw [← Array.foldl_toList, hfold3, ← Array.foldl_toList, hfold2, ← Array.foldl_toList, hfold1]

private theorem closeBatchConsumeDelayed_foldl_untapCoreFields (batchId : BatchId)
    (xs : Array (PlayerId × DelayedTriggerKind × EventCause)) (g : Game) :
    untapCoreFields (xs.foldl (closeBatchConsumeDelayed batchId) g) = untapCoreFields g := by
  rw [← Array.foldl_toList]
  have hf : ∀ (ls : List (PlayerId × DelayedTriggerKind × EventCause)) (acc : Game),
      untapCoreFields (ls.foldl (closeBatchConsumeDelayed batchId) acc) = untapCoreFields acc := by
    intro ls; induction ls with
    | nil => intro acc; rfl
    | cons x rest ih => intro acc; simp only [List.foldl_cons]; rw [ih, closeBatchConsumeDelayed_untapCoreFields]
  exact hf xs.toList g

private theorem closeBatchConsumeDelayed_foldl_players (batchId : BatchId)
    (xs : Array (PlayerId × DelayedTriggerKind × EventCause)) (g : Game) :
    (xs.foldl (closeBatchConsumeDelayed batchId) g).players = g.players := by
  rw [← Array.foldl_toList]
  have hf : ∀ (ls : List (PlayerId × DelayedTriggerKind × EventCause)) (acc : Game),
      (ls.foldl (closeBatchConsumeDelayed batchId) acc).players = acc.players := by
    intro ls; induction ls with
    | nil => intro acc; rfl
    | cons x rest ih => intro acc; simp only [List.foldl_cons]; rw [ih, closeBatchConsumeDelayed_players]
  exact hf xs.toList g

private theorem closeBatchEnqueueStep_preserves (batchId : BatchId)
    (preWaiting : Array WaitingTrigger)
    (state : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility))
    (wt : WaitingTrigger) :
    let res := closeBatchEnqueueStep batchId preWaiting state wt
    res.1.stack = state.1.stack ∧
    res.1.tasks = state.1.tasks ∧
    res.1.step = state.1.step ∧
    res.1.pending = state.1.pending ∧
    res.1.priority = state.1.priority ∧
    res.1.players = state.1.players ∧
    res.1.waitingTriggers.size = state.1.waitingTriggers.size ∧
    (∀ x ∈ state.2.1, x ∈ res.2.1) := by
  rcases state with ⟨acc, q, coal⟩
  unfold closeBatchEnqueueStep
  dsimp only
  split
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ hx => hx⟩
    · have hpush :
          untapCoreFields (pushInBatch batchId acc (GameEvent.engine acc.turnNumber (.waitingTriggers
            (acc.waitingTriggers.map (fun t =>
              if t.source.id == wt.source.id && t.ability == wt.ability &&
                  ((t.pattern == .thisDealtDamage || t.pattern == .thisDealtNoncombatDamage) &&
                    t.ability.grouping == .oncePerBatch) then
                { t with lastKnownPower := some (t.lastKnownPower.getD 0 + wt.lastKnownPower.getD 0) }
              else t))))) =
          { untapCoreFields acc with
            waitingTriggers := acc.waitingTriggers.map (fun t =>
              if t.source.id == wt.source.id && t.ability == wt.ability &&
                  ((t.pattern == .thisDealtDamage || t.pattern == .thisDealtNoncombatDamage) &&
                    t.ability.grouping == .oncePerBatch) then
                { t with lastKnownPower := some (t.lastKnownPower.getD 0 + wt.lastKnownPower.getD 0) }
              else t) } := by
        unfold pushInBatch
        dsimp only [GameEvent.change]
        rw [applyChange_engine_untapCoreFields]
        dsimp only [applyEngineChange, applyQueueLogPfeChange, applyQueueLogChange]
        rfl
      have hpl :
          (pushInBatch batchId acc (GameEvent.engine acc.turnNumber (.waitingTriggers
            (acc.waitingTriggers.map (fun t =>
              if t.source.id == wt.source.id && t.ability == wt.ability &&
                  ((t.pattern == .thisDealtDamage || t.pattern == .thisDealtNoncombatDamage) &&
                    t.ability.grouping == .oncePerBatch) then
                { t with lastKnownPower := some (t.lastKnownPower.getD 0 + wt.lastKnownPower.getD 0) }
              else t))))).players = acc.players := by
        unfold pushInBatch
        dsimp only [GameEvent.change]
        rw [applyChange_engine_players]
        dsimp only [applyEngineChange, applyQueueLogPfeChange, applyQueueLogChange]
        rfl
      refine ⟨congrArg UntapCoreFields.stack hpush,
              congrArg UntapCoreFields.tasks hpush,
              congrArg UntapCoreFields.step hpush,
              congrArg UntapCoreFields.pending hpush,
              congrArg UntapCoreFields.priority hpush,
              hpl, ?_, fun _ hx => hx⟩
      have hwt : (pushInBatch batchId acc _).waitingTriggers = acc.waitingTriggers.map _ :=
        congrArg UntapCoreFields.waitingTriggers hpush
      rw [hwt, Array.size_map]
  · refine ⟨untapCoreFields_stack (recordTriggeredWithOrigin_untapCoreFields acc _ wt.controller wt.ability batchId wt.grantorId?),
            untapCoreFields_tasks (recordTriggeredWithOrigin_untapCoreFields acc _ wt.controller wt.ability batchId wt.grantorId?),
            untapCoreFields_step (recordTriggeredWithOrigin_untapCoreFields acc _ wt.controller wt.ability batchId wt.grantorId?),
            untapCoreFields_pending (recordTriggeredWithOrigin_untapCoreFields acc _ wt.controller wt.ability batchId wt.grantorId?),
            untapCoreFields_priority (recordTriggeredWithOrigin_untapCoreFields acc _ wt.controller wt.ability batchId wt.grantorId?),
            recordTriggeredWithOrigin_players acc _ wt.controller wt.ability batchId wt.grantorId?,
            congrArg Array.size (untapCoreFields_waitingTriggers (recordTriggeredWithOrigin_untapCoreFields acc _ wt.controller wt.ability batchId wt.grantorId?)),
            fun x hx => Array.mem_push.mpr (Or.inl hx)⟩

private theorem closeBatchEnqueueStep_mem_of_nonDamage (batchId : BatchId)
    (preWaiting : Array WaitingTrigger)
    (state : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility))
    (wt : WaitingTrigger)
    (hnondmg : (wt.pattern == .thisDealtDamage || wt.pattern == .thisDealtNoncombatDamage) = false) :
    wt ∈ (closeBatchEnqueueStep batchId preWaiting state wt).2.1 := by
  rcases state with ⟨acc, q, coal⟩
  unfold closeBatchEnqueueStep
  dsimp only
  simp only [hnondmg, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact Array.mem_push.mpr (Or.inr rfl)

private theorem closeBatchEnqueue_foldl_preserves (batchId : BatchId)
    (preWaiting : Array WaitingTrigger) (ls : List WaitingTrigger)
    (st : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility)) :
    let r := ls.foldl (closeBatchEnqueueStep batchId preWaiting) st
    r.1.stack = st.1.stack ∧ r.1.tasks = st.1.tasks ∧ r.1.step = st.1.step ∧
      r.1.pending = st.1.pending ∧ r.1.priority = st.1.priority ∧
      r.1.players = st.1.players ∧ r.1.waitingTriggers.size = st.1.waitingTriggers.size ∧
      (∀ x ∈ st.2.1, x ∈ r.2.1) := by
  induction ls generalizing st with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ hx => hx⟩
  | cons wt rest ih =>
    simp only [List.foldl_cons]
    have h1 := closeBatchEnqueueStep_preserves batchId preWaiting st wt
    have h2 := ih (closeBatchEnqueueStep batchId preWaiting st wt)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
           h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
           h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
           h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
           fun x hx => h2.2.2.2.2.2.2.2 x (h1.2.2.2.2.2.2.2 x hx)⟩

private theorem closeBatchEnqueue_foldl_mem_of_nonDamage (batchId : BatchId)
    (preWaiting : Array WaitingTrigger) (ls : List WaitingTrigger)
    (st : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility))
    (wt : WaitingTrigger) (hmem : wt ∈ ls)
    (hnondmg : (wt.pattern == .thisDealtDamage || wt.pattern == .thisDealtNoncombatDamage) = false) :
    wt ∈ (ls.foldl (closeBatchEnqueueStep batchId preWaiting) st).2.1 := by
  induction ls generalizing st with
  | nil => cases hmem
  | cons head rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have hpush := closeBatchEnqueueStep_mem_of_nonDamage batchId preWaiting st wt hnondmg
      exact (closeBatchEnqueue_foldl_preserves batchId preWaiting rest _).2.2.2.2.2.2.2 wt hpush
    · exact ih (closeBatchEnqueueStep batchId preWaiting st head) hrest

private theorem closeBatch_nonempty_body_preserves (batchId : BatchId)
    (g3 : Game) (wts : Array WaitingTrigger) :
    let out :=
      if wts.isEmpty then g3
      else
        let firedDelayed := wts.filterMap (fun wt =>
          match wt.delayedTrigger with
          | some (k, c) => if k.isOneShot then some (wt.controller, k, c) else none
          | none => none)
        let g4 := firedDelayed.foldl (closeBatchConsumeDelayed batchId) g3
        let res := wts.foldl (closeBatchEnqueueStep batchId g4.waitingTriggers) (g4, #[], #[])
        if res.2.1.isEmpty then res.1 else res.1.enqueueWaitingTriggers res.2.1
    out.stack = g3.stack ∧
    out.tasks = g3.tasks ∧
    out.step = g3.step ∧
    out.pending = g3.pending ∧
    out.priority = g3.priority ∧
    g3.waitingTriggers.size ≤ out.waitingTriggers.size := by
  dsimp only
  cases hwts : wts.isEmpty with
  | true =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    generalize hfd : wts.filterMap (fun wt =>
      match wt.delayedTrigger with
      | some (k, c) => if k.isOneShot then some (wt.controller, k, c) else none
      | none => none) = firedDelayed
    have hg4 : untapCoreFields (firedDelayed.foldl (closeBatchConsumeDelayed batchId) g3) =
        untapCoreFields g3 :=
      closeBatchConsumeDelayed_foldl_untapCoreFields batchId firedDelayed g3
    generalize hg4eq : firedDelayed.foldl (closeBatchConsumeDelayed batchId) g3 = g4 at hg4 ⊢
    have hfold := closeBatchEnqueue_foldl_preserves batchId g4.waitingTriggers wts.toList (g4, #[], #[])
    rw [Array.foldl_toList] at hfold
    generalize hreseq : wts.foldl (closeBatchEnqueueStep batchId g4.waitingTriggers) (g4, #[], #[]) = res at hfold ⊢
    have hres :
        res.1.stack = g3.stack ∧ res.1.tasks = g3.tasks ∧ res.1.step = g3.step ∧
        res.1.pending = g3.pending ∧ res.1.priority = g3.priority ∧
        res.1.waitingTriggers.size = g3.waitingTriggers.size :=
      ⟨hfold.1.trans (untapCoreFields_stack hg4),
       hfold.2.1.trans (untapCoreFields_tasks hg4),
       hfold.2.2.1.trans (untapCoreFields_step hg4),
       hfold.2.2.2.1.trans (untapCoreFields_pending hg4),
       hfold.2.2.2.2.1.trans (untapCoreFields_priority hg4),
       hfold.2.2.2.2.2.2.1.trans (congrArg Array.size (untapCoreFields_waitingTriggers hg4))⟩
    cases hq : res.2.1.isEmpty with
    | true =>
      simp only [↓reduceIte]
      exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, Nat.le_of_eq hres.2.2.2.2.2.symm⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have henq := enqueueWaitingTriggers_preserves_stack_tasks_step res.1 res.2.1
      refine ⟨henq.1.trans hres.1, henq.2.1.trans hres.2.1, henq.2.2.1.trans hres.2.2.1,
              henq.2.2.2.1.trans hres.2.2.2.1, henq.2.2.2.2.trans hres.2.2.2.2.1, ?_⟩
      rw [enqueueWaitingTriggers_appends_waitingTriggers, Array.size_append, hres.2.2.2.2.2]
      exact Nat.le_add_right _ _

private theorem closeBatchWorldSupertypes_untapCoreFields (pre : GameSnapshot)
    (batchId : BatchId) (batchEvents : Array GameEvent) (g : Game) :
    untapCoreFields (closeBatchWorldSupertypes pre batchId batchEvents g) = untapCoreFields g := by
  have hobj : ∀ (acc : Game) (oid : ObjectId) (v : Option (Nat × Nat)),
      untapCoreFields (pushInBatch batchId acc (GameEvent.engine acc.turnNumber
        (.object oid (.worldSupertypeSince v)))) = untapCoreFields acc := by
    intro acc oid v
    unfold pushInBatch
    dsimp only [GameEvent.change]
    rw [applyChange_engine_untapCoreFields]
    dsimp only [applyEngineChange, applyObjectOrStackChange]
    split <;> rfl
  have hstep1 : ∀ (acc : Game) (o : GameObject),
      untapCoreFields (closeBatchWorldSupertype pre batchId acc o) = untapCoreFields acc := by
    intro acc o
    unfold closeBatchWorldSupertype
    dsimp only
    split
    · rfl
    · rfl
    · exact hobj ..
    · exact hobj ..
  have hstep2 : ∀ (acc : Game) (prev : GameObject),
      untapCoreFields (closeBatchWorldSupertypePhasedOut pre batchId acc prev) = untapCoreFields acc := by
    intro acc prev
    unfold closeBatchWorldSupertypePhasedOut
    split
    · rfl
    · cases acc.findObject? prev.id with
      | none => rfl
      | some cur =>
        dsimp only
        split
        · exact hobj ..
        · rfl
  have hfold : ∀ {α : Type} (xs : Array α) (init : Game) (f : Game → α → Game),
      (∀ acc x, untapCoreFields (f acc x) = untapCoreFields acc) →
      untapCoreFields (xs.foldl f init) = untapCoreFields init := by
    intro α xs init f hf
    rw [← Array.foldl_toList]
    induction xs.toList generalizing init with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.foldl_cons]
      exact (ih (f init x)).trans (hf init x)
  unfold closeBatchWorldSupertypes
  dsimp only
  have hg1 := hfold g.battlefield g (closeBatchWorldSupertype pre batchId) hstep1
  generalize hg1eq : g.battlefield.foldl (closeBatchWorldSupertype pre batchId) g = g1 at hg1 ⊢
  split
  · exact (hfold pre.battlefield g1 (closeBatchWorldSupertypePhasedOut pre batchId) hstep2).trans hg1
  · exact hg1

/-- CR 502.4 / 603.2 / 603.3: Closing an event batch (`Game.closeBatch`) NEVER
puts triggers directly onto `g.stack`, NEVER schedules `.receivePriority` or any
other task on `g.tasks`, and preserves `step`, `pending`, and `priority`. -/
theorem closeBatch_preserves_stack_tasks_step_pending_priority (g : Game)
    (pre : GameSnapshot) (batchId : BatchId) (batchEvents : Array GameEvent) :
    (g.closeBatch pre batchId batchEvents).stack = g.stack ∧
    (g.closeBatch pre batchId batchEvents).tasks = g.tasks ∧
    (g.closeBatch pre batchId batchEvents).step = g.step ∧
    (g.closeBatch pre batchId batchEvents).pending = g.pending ∧
    (g.closeBatch pre batchId batchEvents).priority = g.priority := by
  unfold closeBatch
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have hg3 := closeBatchPreSteps_untapCoreFields pre batchId g
    dsimp only at hg3 ⊢
    generalize hg3eq :
      (g.players.foldl (closeBatchPlayerDesignations batchId) g |>.players.foldl
        (closeBatchRingBearer batchId) (g.players.foldl (closeBatchPlayerDesignations batchId) g) |>.battlefield.foldl
          (closeBatchNonCreatureCombat pre batchId)
          (g.players.foldl (closeBatchPlayerDesignations batchId) g |>.players.foldl
            (closeBatchRingBearer batchId) (g.players.foldl (closeBatchPlayerDesignations batchId) g))) = g3 at hg3 ⊢
    have hb := closeBatch_nonempty_body_preserves batchId g3
      ((matchTriggers pre g3 batchEvents).filter (fun wt => g3.stillInGame wt.controller))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [untapCoreFields_stack (closeBatchWorldSupertypes_untapCoreFields pre batchId batchEvents _)]
      exact hb.1.trans (untapCoreFields_stack hg3)
    · rw [untapCoreFields_tasks (closeBatchWorldSupertypes_untapCoreFields pre batchId batchEvents _)]
      exact hb.2.1.trans (untapCoreFields_tasks hg3)
    · rw [untapCoreFields_step (closeBatchWorldSupertypes_untapCoreFields pre batchId batchEvents _)]
      exact hb.2.2.1.trans (untapCoreFields_step hg3)
    · rw [untapCoreFields_pending (closeBatchWorldSupertypes_untapCoreFields pre batchId batchEvents _)]
      exact hb.2.2.2.1.trans (untapCoreFields_pending hg3)
    · rw [untapCoreFields_priority (closeBatchWorldSupertypes_untapCoreFields pre batchId batchEvents _)]
      exact hb.2.2.2.2.1.trans (untapCoreFields_priority hg3)

/-- CR 502.4 / 603.2: Closing an event batch never drops previously held waiting triggers
(`g.waitingTriggers.size ≤ (g.closeBatch ...).waitingTriggers.size`). -/
theorem closeBatch_waitingTriggers_size_le (g : Game)
    (pre : GameSnapshot) (batchId : BatchId) (batchEvents : Array GameEvent) :
    g.waitingTriggers.size ≤ (g.closeBatch pre batchId batchEvents).waitingTriggers.size := by
  unfold closeBatch
  split
  · exact Nat.le_refl _
  · have hg3 := closeBatchPreSteps_untapCoreFields pre batchId g
    dsimp only at hg3 ⊢
    generalize hg3eq :
      (g.players.foldl (closeBatchPlayerDesignations batchId) g |>.players.foldl
        (closeBatchRingBearer batchId) (g.players.foldl (closeBatchPlayerDesignations batchId) g) |>.battlefield.foldl
          (closeBatchNonCreatureCombat pre batchId)
          (g.players.foldl (closeBatchPlayerDesignations batchId) g |>.players.foldl
            (closeBatchRingBearer batchId) (g.players.foldl (closeBatchPlayerDesignations batchId) g))) = g3 at hg3 ⊢
    have hb := closeBatch_nonempty_body_preserves batchId g3
      ((matchTriggers pre g3 batchEvents).filter (fun wt => g3.stillInGame wt.controller))
    rw [untapCoreFields_waitingTriggers (closeBatchWorldSupertypes_untapCoreFields pre batchId batchEvents _)]
    rw [← untapCoreFields_waitingTriggers hg3]
    exact hb.2.2.2.2.2

/-- CR 502.4 / 603.2: Every non-damage triggered ability (including all untap-step
triggers such as untapping, phasing in, or step/phase events) matched in a non-empty
batch for a living controller is positively held in `(g.closeBatch ...).waitingTriggers`
— never dropped and never placed directly on `g.stack`. -/
theorem closeBatch_holds_matched_nonDamage_trigger (g : Game)
    (pre : GameSnapshot) (batchId : BatchId) (batchEvents : Array GameEvent)
    (hne : batchEvents.isEmpty = false)
    (wt : WaitingTrigger)
    (hmatch :
      let g1 := g.players.foldl (closeBatchPlayerDesignations batchId) g
      let g2 := g1.players.foldl (closeBatchRingBearer batchId) g1
      let g3 := g2.battlefield.foldl (closeBatchNonCreatureCombat pre batchId) g2
      wt ∈ matchTriggers pre g3 batchEvents ∧ g3.stillInGame wt.controller = true)
    (hnondmg : (wt.pattern == .thisDealtDamage || wt.pattern == .thisDealtNoncombatDamage) = false) :
    wt ∈ (g.closeBatch pre batchId batchEvents).waitingTriggers := by
  unfold closeBatch
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  dsimp only at hmatch ⊢
  rw [untapCoreFields_waitingTriggers (closeBatchWorldSupertypes_untapCoreFields pre batchId batchEvents _)]
  let g1 := g.players.foldl (closeBatchPlayerDesignations batchId) g
  let g2 := g1.players.foldl (closeBatchRingBearer batchId) g1
  let g3 := g2.battlefield.foldl (closeBatchNonCreatureCombat pre batchId) g2
  let wts := (matchTriggers pre g3 batchEvents).filter (fun t => g3.stillInGame t.controller)
  have hmemWts : wt ∈ wts := Array.mem_filter.mpr hmatch
  have hwtsNe : wts.isEmpty = false := by
    cases h : wts.isEmpty with
    | false => rfl
    | true =>
      have hemp : wts = #[] := Array.eq_empty_of_size_eq_zero (Array.isEmpty_iff_size_eq_zero.mp h)
      rw [hemp] at hmemWts
      simp at hmemWts
  change wt ∈ (if wts.isEmpty then g3 else _).waitingTriggers
  rw [hwtsNe]
  simp only [Bool.false_eq_true, ↓reduceIte]
  let firedDelayed := wts.filterMap (fun wt =>
    match wt.delayedTrigger with
    | some (k, c) => if k.isOneShot then some (wt.controller, k, c) else none
    | none => none)
  let g4 := firedDelayed.foldl (closeBatchConsumeDelayed batchId) g3
  have hg4Pl : g4.players = g3.players := closeBatchConsumeDelayed_foldl_players batchId firedDelayed g3
  let res := wts.foldl (closeBatchEnqueueStep batchId g4.waitingTriggers) (g4, #[], #[])
  have hreq : res = wts.toList.foldl (closeBatchEnqueueStep batchId g4.waitingTriggers) (g4, #[], #[]) := by
    dsimp only [res]; rw [← Array.foldl_toList]
  have hresPres := closeBatchEnqueue_foldl_preserves batchId g4.waitingTriggers wts.toList (g4, #[], #[])
  rw [← hreq] at hresPres
  have hmemQ : wt ∈ res.2.1 := by
    rw [hreq]
    exact closeBatchEnqueue_foldl_mem_of_nonDamage batchId g4.waitingTriggers wts.toList (g4, #[], #[])
      wt (Array.mem_toList_iff.mpr hmemWts) hnondmg
  have hqNe : res.2.1.isEmpty = false := by
    cases h : res.2.1.isEmpty with
    | false => rfl
    | true =>
      have hemp : res.2.1 = #[] := Array.eq_empty_of_size_eq_zero (Array.isEmpty_iff_size_eq_zero.mp h)
      rw [hemp] at hmemQ
      simp at hmemQ
  change wt ∈ (if res.2.1.isEmpty then res.1 else res.1.enqueueWaitingTriggers res.2.1).waitingTriggers
  rw [hqNe]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [enqueueWaitingTriggers_appends_waitingTriggers]
  apply Array.mem_append.mpr
  apply Or.inr
  apply Array.mem_filter.mpr
  refine ⟨hmemQ, ?_⟩
  have hpl : res.1.players = g3.players := hresPres.2.2.2.2.2.1.trans hg4Pl
  rw [stillInGame_eq_of_players_eq hpl]
  exact hmatch.2

private theorem flushPendingPfeCheck_untapCoreFields (g : Game)
    (keepStillPlayable : Bool := false) :
    untapCoreFields (g.flushPendingPfeCheck keepStillPlayable) = untapCoreFields g := by
  unfold flushPendingPfeCheck
  split
  · rfl
  · have hlogPfe : ∀ (acc : Game) (oid : ObjectId) (nm : String),
        untapCoreFields (recordEngineInline acc (.logPlayFromExileExpired oid nm)) = untapCoreFields acc := by
      intro acc oid nm
      unfold recordEngineInline
      dsimp only [GameEvent.change]
      rw [applyChange_engine_untapCoreFields]
      dsimp only [applyEngineChange, applyQueueLogPfeChange, applyPfeChange]
      rfl
    have hclrPfe : ∀ (acc : Game) (oids : Array ObjectId),
        untapCoreFields (recordEngineInline acc (.clearPfeCheck oids)) = untapCoreFields acc := by
      intro acc oids
      unfold recordEngineInline
      dsimp only [GameEvent.change]
      rw [applyChange_engine_untapCoreFields]
      dsimp only [applyEngineChange, applyQueueLogPfeChange, applyPfeChange]
      split <;> rfl
    have hfold : ∀ (ls : List ObjectId) (st : Game × Array ObjectId),
        untapCoreFields (ls.foldl (flushPfeStep keepStillPlayable) st).1 = untapCoreFields st.1 := by
      intro ls; induction ls with
      | nil => intro st; rfl
      | cons oid rest ih =>
        intro st
        rcases st with ⟨acc, clearAcc⟩
        simp only [List.foldl_cons]
        rw [ih]
        unfold flushPfeStep
        dsimp only
        cases acc.findObject? oid with
        | none => rfl
        | some o =>
          dsimp only
          split
          · split
            · exact hlogPfe acc oid (acc.name o)
            · split <;> rfl
          · rfl
    have hres : untapCoreFields (g.pendingPfeCheck.foldl (flushPfeStep keepStillPlayable) (g, #[])).1 =
        untapCoreFields g := by
      rw [← Array.foldl_toList, hfold]
    dsimp only
    split
    · exact hres
    · rw [hclrPfe, hres]

/-- CR 502.4 / 603.2: `Game.flushPendingPfeCheck` preserves `stack`,
`waitingTriggers`, `tasks`, `step`, `pending`, and `priority`. -/
theorem flushPendingPfeCheck_preserves_stack_waiting_tasks_step (g : Game)
    (keepStillPlayable : Bool := false) :
    (g.flushPendingPfeCheck keepStillPlayable).stack = g.stack ∧
    (g.flushPendingPfeCheck keepStillPlayable).waitingTriggers = g.waitingTriggers ∧
    (g.flushPendingPfeCheck keepStillPlayable).tasks = g.tasks ∧
    (g.flushPendingPfeCheck keepStillPlayable).step = g.step ∧
    (g.flushPendingPfeCheck keepStillPlayable).pending = g.pending ∧
    (g.flushPendingPfeCheck keepStillPlayable).priority = g.priority := by
  have h := flushPendingPfeCheck_untapCoreFields g keepStillPlayable
  exact ⟨untapCoreFields_stack h, untapCoreFields_waitingTriggers h,
         untapCoreFields_tasks h, untapCoreFields_step h,
         untapCoreFields_pending h, untapCoreFields_priority h⟩

/-- CR 502.4 / 603.2: Recording an untap-step event (`TurnEvent.stepBegan .untap`,
`TurnEvent.stepEnded .untap`, `TurnEvent.phaseBegan .beginning`,
`PermanentEvent.untapped`, or `PermanentEvent.phasedIn`) via `Game.record`
(whether inside or outside an open batch) NEVER puts triggers onto `g.stack`,
NEVER schedules priority/resolution tasks on `g.tasks`, NEVER drops previously
held `waitingTriggers`, and preserves `pending` and `priority`. -/
theorem record_untap_event_holds_triggers (g : Game) (t : Nat) (r : RulesEvent)
    (c : EventCause) (b : Option BatchId)
    (hr : (∃ ap, r = .turn (.stepBegan .untap ap)) ∨
          r = .turn (.stepEnded .untap) ∨
          r = .turn (.phaseBegan .beginning) ∨
          (∃ eo, r = .permanent (.untapped eo)) ∨
          (∃ eo, r = .permanent (.phasedIn eo))) :
    let g' := g.record (.rules t r c b)
    g'.stack = g.stack ∧
    g'.tasks = g.tasks ∧
    g'.pending = g.pending ∧
    g'.priority = g.priority ∧
    g.waitingTriggers.size ≤ g'.waitingTriggers.size := by
  have hsingle : ∀ (st : Game) (bid : BatchId),
      let r1 := (st.applySingleRulesEventInBatch bid (.rules t r c b)).1
      r1.stack = st.stack ∧ r1.waitingTriggers = st.waitingTriggers ∧
        r1.tasks = st.tasks ∧ r1.pending = st.pending ∧ r1.priority = st.priority := by
    intro st bid
    rcases hr with ⟨ap, rfl⟩ | rfl | rfl | ⟨eo, rfl⟩ | ⟨eo, rfl⟩
    · unfold applySingleRulesEventInBatch
      dsimp only [GameEvent.change]
      have hch := applyChange_rules_untapCoreFields
        { st.pushEvent (.rules t (.turn (.stepBegan .untap ap)) (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).1 (some bid)) with
          nextBatchId := max st.nextBatchId (bid.raw + 1)
          currentBatch := st.currentBatch.map (fun (bid, _) => (bid, (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).2.2)) }
        (.turn (.stepBegan .untap ap)) (some st.events.size)
      have hru := applyTurnEvent_stepBegan_preserves_stack_waiting_tasks
        { st.pushEvent (.rules t (.turn (.stepBegan .untap ap)) (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).1 (some bid)) with
          nextBatchId := max st.nextBatchId (bid.raw + 1)
          currentBatch := st.currentBatch.map (fun (bid, _) => (bid, (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).2.2)) }
        .untap ap
      cases (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).2.1 <;>
        exact ⟨(untapCoreFields_stack hch).trans hru.1,
               (untapCoreFields_waitingTriggers hch).trans hru.2.1,
               (untapCoreFields_tasks hch).trans hru.2.2.1,
               (untapCoreFields_pending hch).trans hru.2.2.2.1,
               (untapCoreFields_priority hch).trans hru.2.2.2.2⟩
    · unfold applySingleRulesEventInBatch
      dsimp only [GameEvent.change]
      have hch := applyChange_rules_untapCoreFields
        { st.pushEvent (.rules t (.turn (.stepEnded .untap)) (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).1 (some bid)) with
          nextBatchId := max st.nextBatchId (bid.raw + 1)
          currentBatch := st.currentBatch.map (fun (bid, _) => (bid, (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).2.2)) }
        (.turn (.stepEnded .untap)) (some st.events.size)
      dsimp only [applyRulesEvent] at hch
      rw [applyTurnEvent_stepEnded_untap_eq] at hch
      cases (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).2.1 <;>
        exact ⟨untapCoreFields_stack hch, untapCoreFields_waitingTriggers hch,
               untapCoreFields_tasks hch, untapCoreFields_pending hch,
               untapCoreFields_priority hch⟩
    · unfold applySingleRulesEventInBatch
      dsimp only [GameEvent.change]
      have hch := applyChange_rules_untapCoreFields
        { st.pushEvent (.rules t (.turn (.phaseBegan .beginning)) (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).1 (some bid)) with
          nextBatchId := max st.nextBatchId (bid.raw + 1)
          currentBatch := st.currentBatch.map (fun (bid, _) => (bid, (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).2.2)) }
        (.turn (.phaseBegan .beginning)) (some st.events.size)
      have hru := applyTurnEvent_phaseBegan_preserves_stack_waiting_tasks
        { st.pushEvent (.rules t (.turn (.phaseBegan .beginning)) (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).1 (some bid)) with
          nextBatchId := max st.nextBatchId (bid.raw + 1)
          currentBatch := st.currentBatch.map (fun (bid, _) => (bid, (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).2.2)) }
        .beginning
      cases (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).2.1 <;>
        exact ⟨(untapCoreFields_stack hch).trans hru.1,
               (untapCoreFields_waitingTriggers hch).trans hru.2.1,
               (untapCoreFields_tasks hch).trans hru.2.2.1,
               (untapCoreFields_pending hch).trans hru.2.2.2.2.1,
               (untapCoreFields_priority hch).trans hru.2.2.2.2.2⟩
    · unfold applySingleRulesEventInBatch
      dsimp only [GameEvent.change]
      have hch := applyChange_rules_untapCoreFields
        { st.pushEvent (.rules t (.permanent (.untapped eo)) (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).1 (some bid)) with
          nextBatchId := max st.nextBatchId (bid.raw + 1)
          currentBatch := st.currentBatch.map (fun (bid, _) => (bid, (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).2.2)) }
        (.permanent (.untapped eo)) (some st.events.size)
      have hru := applyPermanentEvent_untapped_preserves_stack_waiting_tasks_step
        { st.pushEvent (.rules t (.permanent (.untapped eo)) (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).1 (some bid)) with
          nextBatchId := max st.nextBatchId (bid.raw + 1)
          currentBatch := st.currentBatch.map (fun (bid, _) => (bid, (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).2.2)) }
        eo (some st.events.size)
      cases (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).2.1 <;>
        exact ⟨(untapCoreFields_stack hch).trans hru.1,
               (untapCoreFields_waitingTriggers hch).trans hru.2.1,
               (untapCoreFields_tasks hch).trans hru.2.2.1,
               (untapCoreFields_pending hch).trans hru.2.2.2.2.1,
               (untapCoreFields_priority hch).trans hru.2.2.2.2.2⟩
    · unfold applySingleRulesEventInBatch
      dsimp only [GameEvent.change]
      have hch := applyChange_rules_untapCoreFields
        { st.pushEvent (.rules t (.permanent (.phasedIn eo)) (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).1 (some bid)) with
          nextBatchId := max st.nextBatchId (bid.raw + 1)
          currentBatch := st.currentBatch.map (fun (bid, _) => (bid, (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).2.2)) }
        (.permanent (.phasedIn eo)) (some st.events.size)
      have hru := applyPermanentEvent_phasedIn_preserves_stack_waiting_tasks_step
        { st.pushEvent (.rules t (.permanent (.phasedIn eo)) (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).1 (some bid)) with
          nextBatchId := max st.nextBatchId (bid.raw + 1)
          currentBatch := st.currentBatch.map (fun (bid, _) => (bid, (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).2.2)) }
        eo (some st.events.size)
      cases (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c).2.1 <;>
        exact ⟨(untapCoreFields_stack hch).trans hru.1,
               (untapCoreFields_waitingTriggers hch).trans hru.2.1,
               (untapCoreFields_tasks hch).trans hru.2.2.1,
               (untapCoreFields_pending hch).trans hru.2.2.2.2.1,
               (untapCoreFields_priority hch).trans hru.2.2.2.2.2⟩
  dsimp only
  unfold record applyEvent
  dsimp only
  cases hcb : g.currentBatch with
  | some pair =>
    dsimp only
    have h1 := hsingle g pair.1
    exact ⟨h1.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, Nat.le_of_eq (congrArg Array.size h1.2.1).symm⟩
  | none =>
    dsimp only
    have h1 := hsingle { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩
    generalize hres : ({ g with currentBatch := some (⟨g.nextBatchId⟩, none) } : Game).applySingleRulesEventInBatch
      ⟨g.nextBatchId⟩ (.rules t r c b) = res at h1 ⊢
    have hcl := closeBatch_preserves_stack_tasks_step_pending_priority
      { res.1 with currentBatch := none } g ⟨g.nextBatchId⟩ #[res.2]
    have hsz := closeBatch_waitingTriggers_size_le
      { res.1 with currentBatch := none } g ⟨g.nextBatchId⟩ #[res.2]
    generalize hg3 : ({ res.1 with currentBatch := none } : Game).closeBatch g ⟨g.nextBatchId⟩ #[res.2] = g3 at hcl hsz ⊢
    have h3 : g3.stack = g.stack ∧ g3.tasks = g.tasks ∧ g3.pending = g.pending ∧
        g3.priority = g.priority ∧ g.waitingTriggers.size ≤ g3.waitingTriggers.size := by
      refine ⟨hcl.1.trans h1.1, hcl.2.1.trans h1.2.2.1, hcl.2.2.2.1.trans h1.2.2.2.1,
              hcl.2.2.2.2.trans h1.2.2.2.2, ?_⟩
      have heq : res.1.waitingTriggers = g.waitingTriggers := h1.2.1
      rw [← heq]; exact hsz
    cases g3.suppressInteractiveReplay with
    | true =>
      simp only [↓reduceIte]
      exact h3
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpfe := flushPendingPfeCheck_untapCoreFields g3 g3.hasPendingPfeWork
      exact ⟨(untapCoreFields_stack hpfe).trans h3.1,
             (untapCoreFields_tasks hpfe).trans h3.2.1,
             (untapCoreFields_pending hpfe).trans h3.2.2.1,
             (untapCoreFields_priority hpfe).trans h3.2.2.2.1,
             by rw [untapCoreFields_waitingTriggers hpfe]; exact h3.2.2.2.2⟩

/-- CR 502.4 / 603.2c: Closing a synchronous outermost rules-event batch via
`finishOpenBatchSync` preserves `stack`, `tasks`, `step`, `pending`, and
`priority`, and never drops previously held `waitingTriggers`. -/
theorem finishOpenBatchSync_preserves_stack_tasks_step_pending_priority
    (g : Game) (batchId : BatchId) (startIdx : Nat) (suppressInteractive : Bool := false) :
    let g' := g.finishOpenBatchSync batchId startIdx suppressInteractive
    g'.stack = g.stack ∧
    g'.tasks = g.tasks ∧
    g'.step = g.step ∧
    g'.pending = g.pending ∧
    g'.priority = g.priority ∧
    g.waitingTriggers.size ≤ g'.waitingTriggers.size := by
  unfold finishOpenBatchSync
  dsimp only
  let g2 : Game := { g with currentBatch := none, openBatch := {}, openBatchSuppressInteractive := false }
  let slice := g2.events.extract (min startIdx g2.events.size) g2.events.size
  let batchEvents := slice.filter (fun ev =>
    match ev.change with | .rules _ => ev.batch == some batchId | .engine _ => false)
  let g3 : Game :=
    if suppressInteractive || g2.over || g2.suppressInteractiveReplay || batchEvents.isEmpty then g2
    else g2.closeBatch (g.withOpenBatchSnapshot g.openBatch (some startIdx)) batchId batchEvents
  have h3 : g3.stack = g.stack ∧ g3.tasks = g.tasks ∧ g3.step = g.step ∧
      g3.pending = g.pending ∧ g3.priority = g.priority ∧
      g.waitingTriggers.size ≤ g3.waitingTriggers.size := by
    dsimp only [g3]
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
    · have hcl := closeBatch_preserves_stack_tasks_step_pending_priority g2
        (g.withOpenBatchSnapshot g.openBatch (some startIdx)) batchId batchEvents
      have hsz := closeBatch_waitingTriggers_size_le g2
        (g.withOpenBatchSnapshot g.openBatch (some startIdx)) batchId batchEvents
      exact ⟨hcl.1, hcl.2.1, hcl.2.2.1, hcl.2.2.2.1, hcl.2.2.2.2, hsz⟩
  have hfin : ∀ (flag : Bool),
      let out := if flag then g3 else g3.flushPendingPfeCheck g3.hasPendingPfeWork
      out.stack = g.stack ∧ out.tasks = g.tasks ∧ out.step = g.step ∧
        out.pending = g.pending ∧ out.priority = g.priority ∧
        g.waitingTriggers.size ≤ out.waitingTriggers.size := by
    intro flag
    cases flag with
    | true =>
      simp only [↓reduceIte]
      exact h3
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpfe := flushPendingPfeCheck_untapCoreFields g3 g3.hasPendingPfeWork
      exact ⟨(untapCoreFields_stack hpfe).trans h3.1,
             (untapCoreFields_tasks hpfe).trans h3.2.1,
             (untapCoreFields_step hpfe).trans h3.2.2.1,
             (untapCoreFields_pending hpfe).trans h3.2.2.2.1,
             (untapCoreFields_priority hpfe).trans h3.2.2.2.2.1,
             by rw [untapCoreFields_waitingTriggers hpfe]; exact h3.2.2.2.2.2⟩
  exact hfin (suppressInteractive || g3.suppressInteractiveReplay)

private theorem pauseBatchWithSnapshot_untapCoreFields (g : Game) (batchId : BatchId)
    (cause : Option EventCause) (snap : OpenBatchSnapshot) :
    untapCoreFields (g.pauseBatchWithSnapshot batchId cause snap) = untapCoreFields g := by
  unfold pauseBatchWithSnapshot
  cases snap.startIdx? with
  | none =>
    unfold change applyEngineEvent
    dsimp only [GameEvent.change]
    rw [applyChange_engine_untapCoreFields]
    dsimp only [applyEngineChange, applyBatchOrContChange]
    rfl
  | some sIdx =>
    unfold change applyEngineEvent
    dsimp only [GameEvent.change]
    rw [applyChange_engine_untapCoreFields]
    dsimp only [applyEngineChange, applyBatchOrContChange]
    rfl

/-! ### 5. Turn-Machine Untap Pipeline, Upkeep Transition & Held-Trigger Delivery -/

/-- Whether a `TaskFrame` is a priority-granting control driver. -/
def _root_.Mtg.Engine.TaskFrame.isReceivePriority : TaskFrame → Bool
  | .driver (.receivePriority _ _) => true
  | _ => false

/-- Whether a `TaskFrame` is a stack-resolution driver. -/
def _root_.Mtg.Engine.TaskFrame.isFinishResolution : TaskFrame → Bool
  | .driver .finishResolution => true
  | _ => false

private theorem change_pushTask_tasks (g : Game) (frame : TaskFrame) :
    (g.change (.pushTask frame)).tasks = g.tasks.push frame := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  have h := applyChange_engine_untapCoreFields
    (g.pushEvent (GameEvent.engine g.turnNumber (.pushTask frame)))
    (.pushTask frame) (some g.events.size)
  rw [untapCoreFields_tasks h]
  rfl

private theorem change_pushTask_taskInsertBase (g : Game) (frame : TaskFrame) :
    (g.change (.pushTask frame)).taskInsertBase = g.taskInsertBase := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  have h := applyChange_engine_untapCoreFields
    (g.pushEvent (GameEvent.engine g.turnNumber (.pushTask frame)))
    (.pushTask frame) (some g.events.size)
  rw [untapCoreFields_taskInsertBase h]
  rfl

private theorem change_insertTask_tasks (g : Game) (idx : Nat) (frame : TaskFrame) :
    let pos := min idx g.tasks.size
    (g.change (.insertTask idx frame)).tasks =
      g.tasks.extract 0 pos ++ #[frame] ++ g.tasks.extract pos g.tasks.size := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  have h := applyChange_engine_untapCoreFields
    (g.pushEvent (GameEvent.engine g.turnNumber (.insertTask idx frame)))
    (.insertTask idx frame) (some g.events.size)
  rw [untapCoreFields_tasks h]
  rfl

/-- CR 502.4: `Game.chainTask` preserves `stack`, `waitingTriggers`, `step`,
`pending`, and `priority`. -/
theorem chainTask_preserves_stack_waiting_step (g : Game) (frame : TaskFrame) :
    (g.chainTask frame).stack = g.stack ∧
    (g.chainTask frame).waitingTriggers = g.waitingTriggers ∧
    (g.chainTask frame).step = g.step ∧
    (g.chainTask frame).pending = g.pending ∧
    (g.chainTask frame).priority = g.priority := by
  unfold chainTask
  extract_lets base
  split
  · unfold change applyEngineEvent
    dsimp only [GameEvent.change]
    have h := applyChange_engine_untapCoreFields
      (g.pushEvent (GameEvent.engine g.turnNumber (.insertTask base frame)))
      (.insertTask base frame) (some g.events.size)
    dsimp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange] at h
    exact ⟨congrArg UntapCoreFields.stack h, congrArg UntapCoreFields.waitingTriggers h,
           congrArg UntapCoreFields.step h, congrArg UntapCoreFields.pending h,
           congrArg UntapCoreFields.priority h⟩
  · unfold change applyEngineEvent
    dsimp only [GameEvent.change]
    have h := applyChange_engine_untapCoreFields
      (g.pushEvent (GameEvent.engine g.turnNumber (.pushTask frame)))
      (.pushTask frame) (some g.events.size)
    dsimp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange] at h
    exact ⟨congrArg UntapCoreFields.stack h, congrArg UntapCoreFields.waitingTriggers h,
           congrArg UntapCoreFields.step h, congrArg UntapCoreFields.pending h,
           congrArg UntapCoreFields.priority h⟩

private theorem mem_of_mem_extract {α : Type} {xs : Array α} {start stop : Nat} {x : α}
    (h : x ∈ xs.extract start stop) : x ∈ xs := by
  rcases Array.mem_iff_getElem.mp h with ⟨i, hi, rfl⟩
  rw [Array.getElem_extract]
  exact Array.getElem_mem _

/-- CR 502.4: Every task in `(g.chainTask frame).tasks` is either `frame` or was
already in `g.tasks` — so chaining a non-priority, non-resolution frame never
introduces `.receivePriority` or `.finishResolution`. -/
theorem chainTask_mem_tasks (g : Game) (frame f : TaskFrame)
    (hf : f ∈ (g.chainTask frame).tasks) :
    f = frame ∨ f ∈ g.tasks := by
  unfold chainTask at hf
  extract_lets base at hf
  split at hf
  · rw [change_insertTask_tasks] at hf
    simp only [Array.mem_append, Array.mem_singleton] at hf
    rcases hf with (h1 | rfl) | h2
    · exact Or.inr (mem_of_mem_extract h1)
    · exact Or.inl rfl
    · exact Or.inr (mem_of_mem_extract h2)
  · rw [change_pushTask_tasks] at hf
    rcases Array.mem_push.mp hf with h1 | rfl
    · exact Or.inr h1
    · exact Or.inl rfl

/-- CR 502.4 / 603.2c: Running an outermost rules-event batch via
`withBatchCoreReturn` (such as untap-step phasing or untapping) preserves
`stack`, `step`, `pending`, and `priority` from the body output `g1`, never drops
held `waitingTriggers`, and NEVER adds `.receivePriority` or `.finishResolution`
to `g.tasks` (whether the batch completes synchronously or pauses for a
CR 122.1d / 616.1 replacement choice). -/
theorem withBatchCoreReturn_outermost_holds_triggers {α : Type} (g : Game)
    (cause : Option EventCause := none) (f : Game → Game × α)
    (suppressInteractive : Bool := false)
    (hbatch : g.currentBatch = none) :
    let batchId : BatchId := ⟨g.nextBatchId⟩
    let quiet0 := suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay
    let g0 : Game :=
      { g with
        currentBatch := some (batchId, cause)
        openBatch := g.captureOpenBatchSnapshot
        openBatchSuppressInteractive := quiet0 }
    let g1 := (f g0).1
    let gOut := (g.withBatchCoreReturn cause f suppressInteractive).1
    gOut.stack = g1.stack ∧
    gOut.step = g1.step ∧
    gOut.pending = g1.pending ∧
    gOut.priority = g1.priority ∧
    g1.waitingTriggers.size ≤ gOut.waitingTriggers.size ∧
    (∀ tf ∈ gOut.tasks, tf ∈ g1.tasks ∨ (tf.isReceivePriority = false ∧ tf.isFinishResolution = false)) := by
  dsimp only
  let batchId : BatchId := ⟨g.nextBatchId⟩
  let startIdx := g.events.size
  let preSnap := g.captureOpenBatchSnapshot
  let quiet0 := suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay
  let g0 : Game :=
    { g with
      currentBatch := some (batchId, cause)
      openBatch := preSnap
      openBatchSuppressInteractive := quiet0 }
  let g1 := (f g0).1
  have hOutEq : (g.withBatchCoreReturn cause f suppressInteractive).1 =
      let noInteractive := quiet0 || g1.over || g1.suppressInteractiveReplay
      let isPauseTask : TaskFrame → Bool := fun | .work _ | .sbaFixpoint _ => true | _ => false
      let keepOpen := !noInteractive &&
        match g1.pending with
        | .chooseReplacement .. | .chooseLegend .. => true
        | .none => false
        | _ => g1.tasks.filter isPauseTask != g.tasks.filter isPauseTask
      if keepOpen then
        (g1.pauseBatchWithSnapshot batchId ((g1.currentBatch.map Prod.snd).join) preSnap).chainWork
          (.closeBatch batchId startIdx)
      else
        g1.finishOpenBatchSync batchId startIdx
          (suppressInteractive || g.openBatchSuppressInteractive || g1.suppressInteractiveReplay) := by
    unfold withBatchCoreReturn
    rw [hbatch]
    dsimp only
    cases hfg : f g0 with
    | mk g1' res' =>
      dsimp only [g1, quiet0, batchId, startIdx, preSnap]
      simp only [hfg]
      exact fst_ite _ _ _ res'
  rw [hOutEq]
  have hfin : ∀ (keepOpen : Bool),
      let gOut :=
        if keepOpen then
          (g1.pauseBatchWithSnapshot batchId ((g1.currentBatch.map Prod.snd).join) preSnap).chainWork
            (.closeBatch batchId startIdx)
        else
          g1.finishOpenBatchSync batchId startIdx
            (suppressInteractive || g.openBatchSuppressInteractive || g1.suppressInteractiveReplay)
      gOut.stack = g1.stack ∧
      gOut.step = g1.step ∧
      gOut.pending = g1.pending ∧
      gOut.priority = g1.priority ∧
      g1.waitingTriggers.size ≤ gOut.waitingTriggers.size ∧
      (∀ tf ∈ gOut.tasks, tf ∈ g1.tasks ∨ (tf.isReceivePriority = false ∧ tf.isFinishResolution = false)) := by
    intro keepOpen
    cases keepOpen with
    | true =>
      simp only [↓reduceIte]
      have hpause := pauseBatchWithSnapshot_untapCoreFields g1 batchId
        ((g1.currentBatch.map Prod.snd).join) preSnap
      have hch := chainTask_preserves_stack_waiting_step
        (g1.pauseBatchWithSnapshot batchId ((g1.currentBatch.map Prod.snd).join) preSnap)
        (.work (.closeBatch batchId startIdx))
      refine ⟨hch.1.trans (untapCoreFields_stack hpause),
              hch.2.2.1.trans (untapCoreFields_step hpause),
              hch.2.2.2.1.trans (untapCoreFields_pending hpause),
              hch.2.2.2.2.trans (untapCoreFields_priority hpause),
              ?_, ?_⟩
      · unfold chainWork
        rw [hch.2.1, untapCoreFields_waitingTriggers hpause]
        exact Nat.le_refl _
      · intro tf htf
        rcases chainTask_mem_tasks _ (.work (.closeBatch batchId startIdx)) tf htf with rfl | hmem
        · exact Or.inr ⟨rfl, rfl⟩
        · rw [untapCoreFields_tasks hpause] at hmem
          exact Or.inl hmem
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsync := finishOpenBatchSync_preserves_stack_tasks_step_pending_priority g1
        batchId startIdx
        (suppressInteractive || g.openBatchSuppressInteractive || g1.suppressInteractiveReplay)
      refine ⟨hsync.1, hsync.2.2.1, hsync.2.2.2.1, hsync.2.2.2.2.1, hsync.2.2.2.2.2, ?_⟩
      intro tf htf
      rw [hsync.2.1] at htf
      exact Or.inl htf
  exact hfin _

private theorem applyEngineChange_clearProposalScope_fields (g : Game) (evIdx? : Option Nat) :
    (g.applyEngineChange .clearProposalScope evIdx?).stack = g.stack ∧
    (g.applyEngineChange .clearProposalScope evIdx?).waitingTriggers = g.waitingTriggers ∧
    (g.applyEngineChange .clearProposalScope evIdx?).step = g.step ∧
    (g.applyEngineChange .clearProposalScope evIdx?).pending = g.pending ∧
    (g.applyEngineChange .clearProposalScope evIdx?).priority = g.priority ∧
    (g.applyEngineChange .clearProposalScope evIdx?).result = g.result := by
  unfold applyEngineChange applyProposalOrScopeChange
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem change_clearProposalScope_fields (g : Game) :
    (g.change .clearProposalScope).stack = g.stack ∧
    (g.change .clearProposalScope).waitingTriggers = g.waitingTriggers ∧
    (g.change .clearProposalScope).step = g.step ∧
    (g.change .clearProposalScope).pending = g.pending ∧
    (g.change .clearProposalScope).priority = g.priority ∧
    (g.change .clearProposalScope).result = g.result := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  have h1 := applyChange_engine_untapCoreFields
    (g.pushEvent (GameEvent.engine g.turnNumber .clearProposalScope))
    .clearProposalScope (some g.events.size)
  have h2 := applyEngineChange_clearProposalScope_fields
    (g.pushEvent (GameEvent.engine g.turnNumber .clearProposalScope)) (some g.events.size)
  exact ⟨(untapCoreFields_stack h1).trans h2.1,
         (untapCoreFields_waitingTriggers h1).trans h2.2.1,
         (untapCoreFields_step h1).trans h2.2.2.1,
         (untapCoreFields_pending h1).trans h2.2.2.2.1,
         (untapCoreFields_priority h1).trans h2.2.2.2.2.1,
         (untapCoreFields_result h1).trans h2.2.2.2.2.2⟩

private theorem clearProposalScope_tasks_size_lt (g : Game)
    (hany : g.tasks.any TaskFrame.isProposalScope = true) :
    (g.change .clearProposalScope).tasks.size < g.tasks.size := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  have h := applyChange_engine_untapCoreFields
    (g.pushEvent (GameEvent.engine g.turnNumber .clearProposalScope))
    .clearProposalScope (some g.events.size)
  rw [untapCoreFields_tasks h]
  exact applyEngineChange_clearProposalScope_tasks_size_lt
    (g.pushEvent (GameEvent.engine g.turnNumber .clearProposalScope)) (some g.events.size) hany

/-- CR 502.4: `clearProposalScopesFuel` preserves `stack`, `waitingTriggers`,
`step`, `pending`, `priority`, and `result`. -/
theorem clearProposalScopesFuel_preserves_stack_waiting_step (g : Game) (fuel : Nat) :
    (g.clearProposalScopesFuel fuel).stack = g.stack ∧
    (g.clearProposalScopesFuel fuel).waitingTriggers = g.waitingTriggers ∧
    (g.clearProposalScopesFuel fuel).step = g.step ∧
    (g.clearProposalScopesFuel fuel).pending = g.pending ∧
    (g.clearProposalScopesFuel fuel).priority = g.priority ∧
    (g.clearProposalScopesFuel fuel).result = g.result := by
  induction fuel generalizing g with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ fuel ih =>
    unfold clearProposalScopesFuel
    split
    · have h1 := change_clearProposalScope_fields g
      have h2 := ih (g.change .clearProposalScope)
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
             h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
             h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 502.4: Giving `clearProposalScopesFuel` fuel at least `g.tasks.size`
eliminates every `.proposalScope` frame from `g.tasks` (establishing exact
behavioral equivalence with the unbounded `while` loop). -/
theorem clearProposalScopesFuel_no_proposalScope (g : Game) (fuel : Nat)
    (hfuel : g.tasks.size ≤ fuel) :
    (g.clearProposalScopesFuel fuel).tasks.any TaskFrame.isProposalScope = false := by
  induction fuel generalizing g with
  | zero =>
    have hsz : g.tasks.size = 0 := Nat.le_zero.mp hfuel
    have hemp : g.tasks = #[] := Array.eq_empty_of_size_eq_zero hsz
    unfold clearProposalScopesFuel
    rw [hemp]
    simp
  | succ fuel ih =>
    unfold clearProposalScopesFuel
    cases hany : g.tasks.any TaskFrame.isProposalScope with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hany
    | true =>
      simp only [↓reduceIte]
      have hlt := clearProposalScope_tasks_size_lt g hany
      exact ih (g.change .clearProposalScope) (by omega)

/-- CR 502.4: Inside a fresh task scope (`g.taskInsertBase = some g.tasks.size`),
chaining `f1` then `f2` places `f1` on top of `f2` on the LIFO task stack
(`tasks = g.tasks ++ #[f2, f1]`), so `f1` runs first and `f2` runs immediately after. -/
theorem chainTask_two_in_fresh_scope (g : Game) (f1 f2 : TaskFrame)
    (hbase : g.taskInsertBase = some g.tasks.size) :
    ((g.chainTask f1).chainTask f2).tasks = g.tasks ++ #[f2, f1] := by
  have h1 : g.chainTask f1 = g.change (.pushTask f1) := by
    unfold chainTask
    rw [hbase]
    simp
  rw [h1]
  have htasks1 : (g.change (.pushTask f1)).tasks = g.tasks.push f1 := change_pushTask_tasks g f1
  have hbase1 : (g.change (.pushTask f1)).taskInsertBase = some g.tasks.size := by
    rw [change_pushTask_taskInsertBase, hbase]
  unfold chainTask
  rw [hbase1]
  dsimp only
  rw [htasks1]
  simp only [Array.size_push, Nat.min_eq_left (Nat.le_succ g.tasks.size),
    Nat.lt_succ_self, ↓reduceIte]
  rw [change_insertTask_tasks]
  rw [htasks1]
  simp only [Array.size_push, Nat.min_eq_left (Nat.le_succ g.tasks.size)]
  have hex1 : (g.tasks.push f1).extract 0 g.tasks.size = g.tasks := by
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp only [Array.getElem_extract, Nat.zero_add, Array.getElem_push_lt hi2]
  have hex2 : (g.tasks.push f1).extract g.tasks.size (g.tasks.size + 1) = #[f1] := by
    apply Array.ext
    · simp
    · intro i hi1 hi2
      have hi0 : i = 0 := by simp at hi2; omega
      subst hi0
      simp only [Array.getElem_extract, Nat.add_zero, Array.getElem_push_eq]
      rfl
  rw [hex1, hex2, Array.append_assoc]
  rfl

/-- CR 502.4 / 501.1: Starting a turn's untap step from `.beginTurnAfterStartExpiry`
(once deferred turn-start expiry completes without ending the game) chains
`.beginStep .untap` on top of `.beginStepCont .upkeep` with no `.receivePriority`
between them. -/
theorem stepTurnMachineWith_beginTurnAfterStartExpiry_chains_untap_then_upkeep
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hnoDef :
      (g.isSharedTurnFirstSeat &&
        (g.teamMembers g.activePlayer).any (fun q =>
          g.activeEffects.any (fun (_, s) =>
            s == .lifeCantChange q || s == .protectionFromEverything q ||
              (match s with
               | .playerRule r (.protectionFrom _ _ _) (.untilNextTurnOf r')
               | .playerRule r (.hexproof _ _ _) (.untilNextTurnOf r') => r == q && r' == q
               | _ => false)))) = false) :
    g.stepTurnMachineWith drain .beginTurnAfterStartExpiry =
      (g.chainTask (.driver (.turnStep (.beginStep .untap)))).chainTask
        (.driver (.turnStep (.beginStepCont .upkeep))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  have haux : ∀ (b : Bool), b = false →
      (let g1 := if b then g.withBatch none (fun g => g.expireTurnStartProtectionAndLife g.activePlayer) else g
       if g1.over then g1
       else (g1.chainTask (.driver (.turnStep (.beginStep .untap)))).chainTask
         (.driver (.turnStep (.beginStepCont .upkeep)))) =
      (g.chainTask (.driver (.turnStep (.beginStep .untap)))).chainTask
        (.driver (.turnStep (.beginStepCont .upkeep))) := by
    intro b hb
    subst hb
    simp only [Bool.false_eq_true, ↓reduceIte, hover]
  exact haux _ hnoDef

/-- CR 502.4 / 500.8: An additional beginning phase triggered from a skipped draw
step chains `.beginStep .untap` followed immediately by `.beginStepCont .upkeep`
(never `.receivePriority` during untap). -/
theorem stepTurnMachineWith_extraBeginning_from_skippedDraw_chains_untap_then_upkeep
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hskip :
      let g0 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
      (g0.skipsFirstDraw || g0.skipsStepByRule .draw) = true)
    (hextra : g.inExtraBeginningPhase = true)
    (hpost :
      let g0 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
      let msg :=
        if g0.skipsFirstDraw then
          let crRef := if (g0.teamMembers g0.activePlayer).size > 1 then "CR 103.8b / 810.6" else "CR 103.8a"
          s!"{g0.playerName g0.activePlayer} skips their first draw step ({crRef})"
        else
          s!"{g0.playerName g0.activePlayer} skips their draw step (CR 614.10)"
      let g1 := (g0.logMsg msg).recordPhaseEnded .beginning
      g1.over = false ∧ 0 < g1.pendingExtraBeginningPhases) :
    let g0 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
    let msg :=
      if g0.skipsFirstDraw then
        let crRef := if (g0.teamMembers g0.activePlayer).size > 1 then "CR 103.8b / 810.6" else "CR 103.8a"
        s!"{g0.playerName g0.activePlayer} skips their first draw step ({crRef})"
      else
        s!"{g0.playerName g0.activePlayer} skips their draw step (CR 614.10)"
    let g1 := (g0.logMsg msg).recordPhaseEnded .beginning
    let g2 := g1.logMsg "An additional beginning phase begins"
    g.stepTurnMachineWith drain (.beginStepBody .draw) =
      (g2.chainTask (.driver (.turnStep (.beginStep .untap)))).chainTask
        (.driver (.turnStep (.beginStepCont .upkeep))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  dsimp only at hskip hpost ⊢
  have hlogExtra : ∀ (st : Game) (m : String),
      (st.logMsg m).inExtraBeginningPhase = st.inExtraBeginningPhase := by
    intro st m
    unfold logMsg change applyEngineEvent
    dsimp only [GameEvent.change]
    rw [applyChange_proj (·.inExtraBeginningPhase) (fun _ _ _ _ _ _ => rfl)]
    rfl
  simp only [hskip, ↓reduceIte, hlogExtra, hextra, hpost.1, Bool.false_eq_true, hpost.2]

/-- CR 502.4 / 500.8: An additional beginning phase triggered after `.postcombatMain`
chains `.beginStep .untap` followed immediately by `.beginStepCont .upkeep`. -/
theorem stepTurnMachineWith_extraBeginning_after_postcombatMain_chains_untap_then_upkeep
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .postcombatMain)
    (hnoExtraStep : g.pendingExtraSteps.back? = none)
    (hnoExtraCombat : g.nextStepIsExtraCombat = false)
    (hpos : 0 < g.pendingExtraBeginningPhases)
    (hoverAfter : (g.recordPhaseEnded .postcombatMain).over = false) :
    let g1 := g.recordPhaseEnded .postcombatMain
    let g2 := g1.logMsg "An additional beginning phase begins"
    g.stepTurnMachineWith drain .advanceAfterStepEnded =
      (g2.chainTask (.driver (.turnStep (.beginStep .untap)))).chainTask
        (.driver (.turnStep (.beginStepCont .upkeep))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hnoExtraStep, hstep, hnoExtraCombat, hpos,
    Step.phase, hoverAfter]
  rfl

/-- CR 502.4 / 500.8: An additional beginning phase triggered after an extra
beginning phase's `.draw` step chains `.beginStep .untap` followed immediately
by `.beginStepCont .upkeep`. -/
theorem stepTurnMachineWith_extraBeginning_after_draw_chains_untap_then_upkeep
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .draw)
    (hnoExtraStep : g.pendingExtraSteps.back? = none)
    (hnoExtraCombat : g.nextStepIsExtraCombat = false)
    (hextra : g.inExtraBeginningPhase = true)
    (hnoCombatBeg : g.inCombatExtraBeginningPhase = false)
    (hpost :
      let g1 := g.recordPhaseEnded .beginning
      g1.over = false ∧ 0 < g1.pendingExtraBeginningPhases) :
    let g1 := g.recordPhaseEnded .beginning
    let g2 := g1.logMsg "An additional beginning phase begins"
    g.stepTurnMachineWith drain .advanceAfterStepEnded =
      (g2.chainTask (.driver (.turnStep (.beginStep .untap)))).chainTask
        (.driver (.turnStep (.beginStepCont .upkeep))) := by
  unfold stepTurnMachineWith
  dsimp only at hpost ⊢
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hnoExtraStep, hstep, hnoExtraCombat, hextra,
    hnoCombatBeg, Step.phase, hpost.1, hpost.2]
  rfl

/-- CR 502.4: Stage 1 of the untap step (`.beginStep .untap`) clears proposal
scopes, resets step flags, records `phaseBegan .beginning`, and (when the untap
step is not skipped per CR 614.10 / 702.26m) chains ONLY
`.beginStepAfterPhaseBegan .untap` — never `.receivePriority` or `.finishResolution`. -/
theorem stepTurnMachineWith_beginStep_untap_eq (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hnoSkip :
      ((g.clearProposalScopesFuel g.tasks.size).changes #[
        .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none]).skipsStepByRule .untap = false) :
    let g0 := (g.clearProposalScopesFuel g.tasks.size).changes #[
      .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none]
    let g1 := g0.recordPhaseBegan .beginning
    g.stepTurnMachineWith drain (.beginStep .untap) =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .untap))) := by
  unfold stepTurnMachineWith
  have hne : (Step.untap == Step.beginningOfCombat) = false := rfl
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hne, Bool.false_and, hnoSkip, Bool.and_false]
  rfl

/-- CR 502.4: Stage 2 of the untap step (`.beginStepAfterPhaseBegan .untap`)
records `stepBegan .untap` and chains ONLY `.beginStepBody .untap` — never
`.receivePriority` or `.finishResolution`. -/
theorem stepTurnMachineWith_beginStepAfterPhaseBegan_untap_eq (g : Game)
    (drain : TrampolineDrain) (hover : g.over = false) :
    let g1 := g.recordStepBegan .untap
    g.stepTurnMachineWith drain (.beginStepAfterPhaseBegan .untap) =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepBody .untap))) := by
  unfold stepTurnMachineWith
  have hne : (Step.untap == Step.draw) = false := rfl
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hne, Bool.false_and]

/-- CR 502.4: Stage 3 of the untap step (`.beginStepBody .untap`) runs simultaneous
untap-step phasing (CR 502.1 / 702.26a / 703.4a) and chains ONLY
`.untapStepAfterPhaseIn` — never `.receivePriority` or `.finishResolution`. -/
theorem stepTurnMachineWith_beginStepBody_untap_eq (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let g0 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.untap} —"
    let g1 := if g0.isSharedTurnFirstSeat then g0.untapStepPhasing g0.activePlayer (includeTeammates := true) else g0
    g.stepTurnMachineWith drain (.beginStepBody .untap) =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep .untapStepAfterPhaseIn)) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]

/-- CR 502.4: Stage 4 of the untap step (`.untapStepAfterPhaseIn`) runs
`untapStepPermanents` in a batch (CR 502.3) and chains ONLY `.recordUntapStepEnded` —
never `.receivePriority` or `.finishResolution`. -/
theorem stepTurnMachineWith_untapStepAfterPhaseIn_eq (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let ap := g.activePlayer
    let ownIds := (g.permanentsOf ap).map (·.id)
    let otherIds :=
      (g.battlefield.filter (fun o => g.untapsDuringOtherUntapStep o ap && !ownIds.contains o.id)).map (·.id)
    let ids := ownIds ++ otherIds
    let g1 := g.withBatch (some (.turnBased .untapAll)) fun g => g.untapStepPermanents ids
    g.stepTurnMachineWith drain .untapStepAfterPhaseIn =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep .recordUntapStepEnded)) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]

/-- CR 502.4: Stage 5 of the untap step (`.recordUntapStepEnded`) records
`stepEnded .untap` and chains ZERO tasks (no `.receivePriority`, no `.sbaFixpoint`,
no `.finishResolution`), yielding control directly to the already-queued
`.beginStepCont .upkeep`. -/
theorem stepTurnMachineWith_recordUntapStepEnded_eq (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    g.stepTurnMachineWith drain .recordUntapStepEnded = g.recordStepEnded .untap := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]

/-- CR 502.4 / 503.1: Transitioning from the untap step into `.beginStepCont .upkeep`
preserves `stack`, `waitingTriggers`, `step`, `pending`, and `priority` and chains
`.beginStep .upkeep`. -/
theorem stepTurnMachineWith_beginStepCont_upkeep_from_untap (g : Game)
    (drain : TrampolineDrain) (hover : g.over = false) (hstep : g.step = .untap) :
    g.stepTurnMachineWith drain (.beginStepCont .upkeep) =
      g.chainTask (.driver (.turnStep (.beginStep .upkeep))) ∧
    (g.stepTurnMachineWith drain (.beginStepCont .upkeep)).stack = g.stack ∧
    (g.stepTurnMachineWith drain (.beginStepCont .upkeep)).waitingTriggers = g.waitingTriggers := by
  have heq : g.stepTurnMachineWith drain (.beginStepCont .upkeep) =
      g.chainTask (.driver (.turnStep (.beginStep .upkeep))) := by
    unfold stepTurnMachineWith
    have hne : (Step.untap == Step.endOfCombat) = false := rfl
    simp only [hover, Bool.false_eq_true, ↓reduceIte, hstep, hne, Bool.false_and]
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]; exact (chainTask_preserves_stack_waiting_step g _).1
  · rw [heq]; exact (chainTask_preserves_stack_waiting_step g _).2.1

/-- CR 502.4 / 503.1: Entering `.beginStepBody .upkeep` preserves every held waiting
trigger (including all abilities that triggered during the untap step) and chains
`.driver (.receivePriority g.activePlayer)` — the first priority window of the turn. -/
theorem stepTurnMachineWith_beginStepBody_upkeep_chains_receivePriority (g : Game)
    (drain : TrampolineDrain) (hover : g.over = false) :
    let gLog := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.upkeep} —"
    g.stepTurnMachineWith drain (.beginStepBody .upkeep) =
      gLog.chainTask (.driver (.receivePriority gLog.activePlayer)) ∧
    (g.stepTurnMachineWith drain (.beginStepBody .upkeep)).waitingTriggers = g.waitingTriggers ∧
    (g.stepTurnMachineWith drain (.beginStepBody .upkeep)).stack = g.stack := by
  have hlog : untapCoreFields (g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.upkeep} —") =
      untapCoreFields g := by
    unfold logMsg change applyEngineEvent
    dsimp only [GameEvent.change]
    rw [applyChange_engine_untapCoreFields]
    rfl
  have heq : g.stepTurnMachineWith drain (.beginStepBody .upkeep) =
      (g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.upkeep} —").chainTask
        (.driver (.receivePriority (g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.upkeep} —").activePlayer)) := by
    unfold stepTurnMachineWith
    simp only [hover, Bool.false_eq_true, ↓reduceIte]
  refine ⟨heq, ?_, ?_⟩
  · rw [heq, (chainTask_preserves_stack_waiting_step _ _).2.1, untapCoreFields_waitingTriggers hlog]
  · rw [heq, (chainTask_preserves_stack_waiting_step _ _).1, untapCoreFields_stack hlog]

private theorem chainTask_players (g : Game) (frame : TaskFrame) :
    (g.chainTask frame).players = g.players := by
  unfold chainTask
  extract_lets base
  split <;> (unfold change applyEngineEvent; dsimp only [GameEvent.change]; rw [applyChange_engine_players]; rfl)

/-- CR 502.4 / 503.1 / 603.3 / 704.3: At the start of `.receivePriority p .full`
(when idle with no deferred exile casts or target prompts), `stepReceivePriority`
chains `.sbaFixpoint {}` followed by `.receivePriority p' .afterSba` rather than
granting priority before SBAs and held triggers are processed. -/
theorem stepReceivePriority_full_chains_sba_then_afterSba (g : Game) (p : PlayerId)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hnoExile :
      (g.proposedSpell.isNone &&
        (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome)) = false)
    (hcont : g.continuations.isEmpty = true)
    (hcomp : g.completeActiveResolutions = g)
    (hnoTgt : g.triggerNeedingTargets = none) :
    let p' := g.priorityInstead (g.priorityInstead p)
    g.stepReceivePriority p .full =
      (g.chainTask (.sbaFixpoint {})).chainTask (.driver (.receivePriority p' .afterSba)) := by
  unfold stepReceivePriority
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (g.afterRandom != .none) = false := by rw [hrand]; rfl
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.or_self,
    hnoExile, hcomp, hcont, Bool.not_true, hnoTgt, Option.isSome_none]

/-- CR 502.4 / 503.1 / 603.3b: When `g.waitingTriggers` is non-empty (e.g., holding
abilities that triggered during the untap step), `stepReceivePriority g p .afterSba`
NEVER grants priority directly — it either stacks the held triggers onto `g.stack`
via `putTriggerBatch` (looping through `.stackingTriggers` / `.full`) or prompts
`Pending.chooseTriggerToStack q` for CR 603.3b APNAP ordering. -/
theorem stepReceivePriority_afterSba_nonempty_waitingTriggers_stacks_before_priority
    (g : Game) (p : PlayerId)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hnoState : g.queueStateTriggers = g)
    (hnoTgt : g.triggerNeedingTargets = none)
    (hne : g.waitingTriggers.isEmpty = false) :
    let p' := g.priorityInstead p
    match g.nextTriggerStackingPlayer? with
    | none =>
      let g1 := g.putTriggerBatch g.currentTriggerBatch
      g.stepReceivePriority p .afterSba =
        if g1.over then g1.completeActiveResolutions
        else g1.chainTask (.driver (.receivePriority (g1.priorityInstead p') .full))
    | some q =>
      let mine := g.waitingTriggersOf q
      (∃ g1, g1 = g.putTriggerBatch mine ∧
        g.stepReceivePriority p .afterSba =
          if g1.over then g1.completeActiveResolutions
          else g1.chainTask (.driver (.receivePriority (g1.priorityInstead p') .stackingTriggers))) ∨
      g.stepReceivePriority p .afterSba =
        ((g.chainTask (.driver (.receivePriority p' .stackingTriggers))).change
          (.pending (.chooseTriggerToStack q))).logMsg
            s!"{g.playerName q} chooses the order of triggered abilities (CR 603.3b)" := by
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (g.afterRandom != .none) = false := by rw [hrand]; rfl
  unfold stepReceivePriority
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.or_self,
    hnoState, hnoTgt, Option.isSome_none]
  cases hnext : g.nextTriggerStackingPlayer? with
  | none =>
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
  | some q =>
    dsimp only
    have haux : ∀ (b : Bool),
        let out :=
          if b then
            let g1 := g.putTriggerBatch (g.waitingTriggersOf q)
            if g1.over then g1.completeActiveResolutions
            else g1.chainTask (.driver (.receivePriority (g1.priorityInstead (g.priorityInstead p)) .stackingTriggers))
          else
            let g1 := g.chainTask (.driver (.receivePriority (g.priorityInstead p) .stackingTriggers))
            (g1.change (.pending (.chooseTriggerToStack q))).logMsg
              s!"{g1.playerName q} chooses the order of triggered abilities (CR 603.3b)"
        (∃ g1, g1 = g.putTriggerBatch (g.waitingTriggersOf q) ∧
          out = if g1.over then g1.completeActiveResolutions
                else g1.chainTask (.driver (.receivePriority (g1.priorityInstead (g.priorityInstead p)) .stackingTriggers))) ∨
        out = ((g.chainTask (.driver (.receivePriority (g.priorityInstead p) .stackingTriggers))).change
          (.pending (.chooseTriggerToStack q))).logMsg
            s!"{g.playerName q} chooses the order of triggered abilities (CR 603.3b)" := by
      intro b
      cases b with
      | true => exact Or.inl ⟨g.putTriggerBatch (g.waitingTriggersOf q), rfl, rfl⟩
      | false =>
        apply Or.inr
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnm : (g.chainTask (.driver (.receivePriority (g.priorityInstead p) .stackingTriggers))).playerName q =
            g.playerName q := by
          unfold playerName Game.HasPlayer Game.playerOf
          simp only [chainTask_players]
          rfl
        rw [hnm]
    exact haux _

/-- CR 502.4 / 503.1 / 117.3a: Once all held triggers (including any queued during
the untap step) have been stacked (`g.waitingTriggers.isEmpty = true`, with no
newly queued state triggers), `stepReceivePriority g p .afterSba` grants priority
to `g.priorityInstead p` and resets `consecutivePasses` to `0`. -/
theorem stepReceivePriority_afterSba_empty_grants_priority (g : Game) (p : PlayerId)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hnoState : g.queueStateTriggers = g)
    (hnoTgt : g.triggerNeedingTargets = none)
    (hnoPlayer : g.nextTriggerStackingPlayer? = none)
    (hemp : g.waitingTriggers.isEmpty = true) :
    g.stepReceivePriority p .afterSba =
      g.changes #[.priority (g.priorityInstead p), .consecutivePasses 0] := by
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (g.afterRandom != .none) = false := by rw [hrand]; rfl
  have hst : (PriorityStage.afterSba == PriorityStage.afterSba) = true := rfl
  unfold stepReceivePriority
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.or_self,
    hnoState, hnoTgt, Option.isSome_none, hnoPlayer, hemp, hst]

private theorem popEmptyTopContinuationFrames_untapCoreFields (g : Game) :
    untapCoreFields g.popEmptyTopContinuationFrames = untapCoreFields g := by
  unfold popEmptyTopContinuationFrames
  suffices ∀ (k fuel : Nat) (st : Game),
      untapCoreFields (popEmptyTopContinuationFramesAux k st fuel) = untapCoreFields st from this _ _ g
  intro k fuel
  induction fuel with
  | zero => intro st; rfl
  | succ fuel ih =>
    intro st
    unfold popEmptyTopContinuationFramesAux
    split
    · rw [ih]
      unfold change applyEngineEvent
      dsimp only [GameEvent.change]
      rw [applyChange_engine_untapCoreFields]
      rfl
    · rfl

private theorem popEmptyTopContinuationFrames_players (g : Game) :
    g.popEmptyTopContinuationFrames.players = g.players := by
  unfold popEmptyTopContinuationFrames
  suffices ∀ (k fuel : Nat) (st : Game),
      (popEmptyTopContinuationFramesAux k st fuel).players = st.players from this _ _ g
  intro k fuel
  induction fuel with
  | zero => intro st; rfl
  | succ fuel ih =>
    intro st
    unfold popEmptyTopContinuationFramesAux
    split
    · rw [ih]
      unfold change applyEngineEvent
      dsimp only [GameEvent.change]
      rw [applyChange_engine_players]
      rfl
    · rfl

private theorem change_popTask_fields (g : Game) :
    (g.change .popTask).tasks = g.tasks.pop ∧
    (g.change .popTask).stack = g.stack ∧
    (g.change .popTask).waitingTriggers = g.waitingTriggers ∧
    (g.change .popTask).step = g.step ∧
    (g.change .popTask).pending = g.pending ∧
    (g.change .popTask).result = g.result ∧
    (g.change .popTask).activePlayer = g.activePlayer := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  have h := applyChange_engine_untapCoreFields
    (g.pushEvent (GameEvent.engine g.turnNumber .popTask))
    .popTask (some g.events.size)
  dsimp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange] at h
  exact ⟨congrArg UntapCoreFields.tasks h, congrArg UntapCoreFields.stack h,
         congrArg UntapCoreFields.waitingTriggers h, congrArg UntapCoreFields.step h,
         congrArg UntapCoreFields.pending h, congrArg UntapCoreFields.result h,
         congrArg UntapCoreFields.activePlayer h⟩

private theorem withFreshTaskScope_unit_eq_of_step {gPop gStep : Game} {f : Game → Game}
    (h : f { gPop with taskInsertBase := some gPop.tasks.size } = gStep) :
    gPop.withFreshTaskScope (fun g => (f g, ())) =
      ({ gStep with taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks gStep.tasks) }, ()) := by
  unfold withFreshTaskScope
  dsimp only
  rw [h]

private theorem change_popTask_players (g : Game) :
    (g.change .popTask).players = g.players := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_engine_players]
  rfl

private theorem logMsg_players (g : Game) (msg : String) :
    (g.logMsg msg).players = g.players := by
  unfold logMsg change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_engine_players]
  rfl

private theorem newlyDeparted_empty_of_same_players {gBefore g2 : Game}
    (haligned : PlayerSeatsAligned gBefore.players) (hpl : g2.players = gBefore.players) :
    (g2.players.foldl (fun acc pl =>
      if pl.leftTheGame && !(gBefore.findPlayer? pl.id).any (·.leftTheGame) &&
          !acc.contains pl.id then
        acc.push pl.id
      else acc) #[]) = #[] := by
  rw [hpl]
  have hmem : ∀ pl ∈ gBefore.players,
      (pl.leftTheGame && !(gBefore.findPlayer? pl.id).any (·.leftTheGame)) = false := by
    intro pl hmemPl
    rcases Array.mem_iff_getElem.mp hmemPl with ⟨i, hi, rfl⟩
    have hidIdx : (gBefore.players[i]'hi).id.idx = i := haligned i hi
    have hhp : gBefore.HasPlayer (gBefore.players[i]'hi).id := by
      unfold Game.HasPlayer
      rw [hidIdx]
      exact hi
    have hplEq : gBefore.playerOf (gBefore.players[i]'hi).id hhp = gBefore.players[i]'hi := by
      unfold Game.playerOf
      simp only [hidIdx]
    unfold findPlayer?
    simp only [hhp, ↓reduceDIte, hplEq, Option.any_some]
    cases (gBefore.players[i]'hi).leftTheGame <;> rfl
  rw [← Array.foldl_toList]
  have hfold : ∀ (ls : List Player),
      (∀ pl ∈ ls, (pl.leftTheGame && !(gBefore.findPlayer? pl.id).any (·.leftTheGame)) = false) →
      ls.foldl (fun acc pl =>
        if pl.leftTheGame && !(gBefore.findPlayer? pl.id).any (·.leftTheGame) &&
            !acc.contains pl.id then
          acc.push pl.id
        else acc) #[] = #[] := by
    intro ls hls
    induction ls with
    | nil => rfl
    | cons pl rest ih =>
      simp only [List.foldl_cons]
      have h0 := hls pl (List.mem_cons_self ..)
      simp only [h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q hq => hls q (List.mem_cons_of_mem pl hq))
  exact hfold gBefore.players.toList (fun pl h => hmem pl (Array.mem_toList_iff.mp h))

/-- CR 502.4 / 501.1: One trampoline step popping `.beginTurnAfterStartExpiry`
(with aligned player seats and no deferred turn-start expiry) places
`.beginStep .untap` on top of `.beginStepCont .upkeep` on `g.tasks`
(`tasks = baseTasks ++ #[.beginStepCont .upkeep, .beginStep .untap]`)
while preserving `waitingTriggers` and `stack` and scheduling ZERO
`.receivePriority` frames between them. -/
theorem stepTrampolineOnceWith_beginTurnAfterStartExpiry_schedules_untap_then_upkeep
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep .beginTurnAfterStartExpiry)))
    (hnoDef :
      let g2 := { g.popEmptyTopContinuationFrames.change .popTask with
        taskInsertBase := some (g.popEmptyTopContinuationFrames.change .popTask).tasks.size }
      (g2.isSharedTurnFirstSeat &&
        (g2.teamMembers g2.activePlayer).any (fun q =>
          g2.activeEffects.any (fun (_, s) =>
            s == .lifeCantChange q || s == .protectionFromEverything q ||
              (match s with
               | .playerRule r (.protectionFrom _ _ _) (.untilNextTurnOf r')
               | .playerRule r (.hexproof _ _ _) (.untilNextTurnOf r') => r == q && r' == q
               | _ => false)))) = false) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks ++
      #[.driver (.turnStep (.beginStepCont .upkeep)),
        .driver (.turnStep (.beginStep .untap))] ∧
    res.1.waitingTriggers = g.waitingTriggers ∧
    res.1.stack = g.stack := by
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (g.afterRandom != .none) = false := by rw [hrand]; rfl
  have hle : ¬(g.tasks.size ≤ g.activeStopDepth) := Nat.not_le.mpr hstop
  have hback : g.tasks.back? = some (.driver (.turnStep .beginTurnAfterStartExpiry)) := by
    rw [htasks, Array.back?_push]
  unfold stepTrampolineOnceWith
  dsimp only
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and,
    Bool.false_or, hle, decide_false, hback]
  have hPopCont := popEmptyTopContinuationFrames_untapCoreFields g
  have hPopTask := change_popTask_fields g.popEmptyTopContinuationFrames
  have hPopTasks0 : (g.popEmptyTopContinuationFrames.change .popTask).tasks = baseTasks := by
    rw [hPopTask.1, untapCoreFields_tasks hPopCont, htasks, Array.pop_push]
  have hPopOver0 : (g.popEmptyTopContinuationFrames.change .popTask).over = false := by
    unfold Game.over at hover ⊢
    rw [hPopTask.2.2.2.2.2.1, untapCoreFields_result hPopCont]
    exact hover
  have hPopWt0 : (g.popEmptyTopContinuationFrames.change .popTask).waitingTriggers = g.waitingTriggers :=
    hPopTask.2.2.1.trans (untapCoreFields_waitingTriggers hPopCont)
  have hPopStack0 : (g.popEmptyTopContinuationFrames.change .popTask).stack = g.stack :=
    hPopTask.2.1.trans (untapCoreFields_stack hPopCont)
  have hPopPl0 : (g.popEmptyTopContinuationFrames.change .popTask).players = g.players := by
    rw [change_popTask_players, popEmptyTopContinuationFrames_players]
  generalize hgPop : g.popEmptyTopContinuationFrames.change .popTask = gPop at hPopTasks0 hPopOver0 hPopWt0 hPopStack0 hPopPl0 hnoDef ⊢
  have hStep : ({ gPop with taskInsertBase := some gPop.tasks.size } : Game).stepTaskFrameWith drain
      (.driver (.turnStep .beginTurnAfterStartExpiry)) =
      (({ gPop with taskInsertBase := some gPop.tasks.size } : Game).chainTask
          (.driver (.turnStep (.beginStep .untap)))).chainTask
        (.driver (.turnStep (.beginStepCont .upkeep))) := by
    unfold stepTaskFrameWith
    exact stepTurnMachineWith_beginTurnAfterStartExpiry_chains_untap_then_upkeep
      { gPop with taskInsertBase := some gPop.tasks.size } drain hPopOver0 hnoDef
  rw [withFreshTaskScope_unit_eq_of_step hStep]
  dsimp only
  have hPlFinal :
      ((({ gPop with taskInsertBase := some gPop.tasks.size } : Game).chainTask
          (.driver (.turnStep (.beginStep .untap)))).chainTask
        (.driver (.turnStep (.beginStepCont .upkeep)))).players = g.players := by
    rw [chainTask_players, chainTask_players]
    exact hPopPl0
  have hDep :
      ({ (({ gPop with taskInsertBase := some gPop.tasks.size } : Game).chainTask
            (.driver (.turnStep (.beginStep .untap)))).chainTask
          (.driver (.turnStep (.beginStepCont .upkeep))) with
          taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks
            ((({ gPop with taskInsertBase := some gPop.tasks.size } : Game).chainTask
              (.driver (.turnStep (.beginStep .untap)))).chainTask
              (.driver (.turnStep (.beginStepCont .upkeep)))).tasks) } : Game).players.foldl
        (fun acc pl =>
          if pl.leftTheGame && !(g.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
            acc.push pl.id else acc) #[] = #[] :=
    newlyDeparted_empty_of_same_players haligned hPlFinal
  rw [hDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · rw [chainTask_two_in_fresh_scope { gPop with taskInsertBase := some gPop.tasks.size } _ _ rfl]
    exact congrArg (· ++ _) hPopTasks0
  · rw [(chainTask_preserves_stack_waiting_step _ _).2.1,
        (chainTask_preserves_stack_waiting_step _ _).2.1]
    exact hPopWt0
  · rw [(chainTask_preserves_stack_waiting_step _ _).1,
        (chainTask_preserves_stack_waiting_step _ _).1]
    exact hPopStack0

/-- CR 502.4 / 503.1: One trampoline step popping `.beginStepBody .upkeep`
(with aligned player seats) schedules `.driver (.receivePriority g.activePlayer)`
on top of `baseTasks` while preserving all waiting triggers held from the untap
step and leaving `g.stack` untouched. -/
theorem stepTrampolineOnceWith_beginStepBody_upkeep_schedules_receivePriority
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep (.beginStepBody .upkeep)))) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.driver (.receivePriority g.activePlayer)) ∧
    res.1.waitingTriggers = g.waitingTriggers ∧
    res.1.stack = g.stack := by
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (g.afterRandom != .none) = false := by rw [hrand]; rfl
  have hle : ¬(g.tasks.size ≤ g.activeStopDepth) := Nat.not_le.mpr hstop
  have hback : g.tasks.back? = some (.driver (.turnStep (.beginStepBody .upkeep))) := by
    rw [htasks, Array.back?_push]
  unfold stepTrampolineOnceWith
  dsimp only
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and,
    Bool.false_or, hle, decide_false, hback]
  have hPopCont := popEmptyTopContinuationFrames_untapCoreFields g
  have hPopTask := change_popTask_fields g.popEmptyTopContinuationFrames
  have hPopTasks0 : (g.popEmptyTopContinuationFrames.change .popTask).tasks = baseTasks := by
    rw [hPopTask.1, untapCoreFields_tasks hPopCont, htasks, Array.pop_push]
  have hPopOver0 : (g.popEmptyTopContinuationFrames.change .popTask).over = false := by
    unfold Game.over at hover ⊢
    rw [hPopTask.2.2.2.2.2.1, untapCoreFields_result hPopCont]
    exact hover
  have hPopWt0 : (g.popEmptyTopContinuationFrames.change .popTask).waitingTriggers = g.waitingTriggers :=
    hPopTask.2.2.1.trans (untapCoreFields_waitingTriggers hPopCont)
  have hPopStack0 : (g.popEmptyTopContinuationFrames.change .popTask).stack = g.stack :=
    hPopTask.2.1.trans (untapCoreFields_stack hPopCont)
  have hPopAp0 : (g.popEmptyTopContinuationFrames.change .popTask).activePlayer = g.activePlayer :=
    hPopTask.2.2.2.2.2.2.trans (untapCoreFields_activePlayer hPopCont)
  have hPopPl0 : (g.popEmptyTopContinuationFrames.change .popTask).players = g.players := by
    rw [change_popTask_players, popEmptyTopContinuationFrames_players]
  generalize hgPop : g.popEmptyTopContinuationFrames.change .popTask = gPop at hPopTasks0 hPopOver0 hPopWt0 hPopStack0 hPopAp0 hPopPl0 ⊢
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hStep := stepTurnMachineWith_beginStepBody_upkeep_chains_receivePriority gScoped drain hPopOver0
  let msg := s!"— Turn {gScoped.turnNumber}, {gScoped.playerName gScoped.activePlayer}: {Step.upkeep} —"
  have hStepEq : gScoped.stepTaskFrameWith drain (.driver (.turnStep (.beginStepBody .upkeep))) =
      (gScoped.logMsg msg).chainTask (.driver (.receivePriority (gScoped.logMsg msg).activePlayer)) :=
    hStep.1
  have hLogCore : untapCoreFields (gScoped.logMsg msg) = untapCoreFields gScoped := by
    unfold logMsg change applyEngineEvent
    dsimp only [GameEvent.change]
    rw [applyChange_engine_untapCoreFields]
    rfl
  have hLogTasks : (gScoped.logMsg msg).tasks = baseTasks :=
    (untapCoreFields_tasks hLogCore).trans hPopTasks0
  have hLogBase : (gScoped.logMsg msg).taskInsertBase = some baseTasks.size := by
    rw [untapCoreFields_taskInsertBase hLogCore]
    change some gPop.tasks.size = some baseTasks.size
    rw [hPopTasks0]
  have hLogAp : (gScoped.logMsg msg).activePlayer = g.activePlayer :=
    (untapCoreFields_activePlayer hLogCore).trans hPopAp0
  rw [withFreshTaskScope_unit_eq_of_step hStepEq]
  dsimp only
  have hPlFinal :
      ((gScoped.logMsg msg).chainTask (.driver (.receivePriority (gScoped.logMsg msg).activePlayer))).players =
        g.players := by
    rw [chainTask_players, logMsg_players]
    exact hPopPl0
  have hDep :
      ({ (gScoped.logMsg msg).chainTask (.driver (.receivePriority (gScoped.logMsg msg).activePlayer)) with
          taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks
            ((gScoped.logMsg msg).chainTask (.driver (.receivePriority (gScoped.logMsg msg).activePlayer))).tasks) } : Game).players.foldl
        (fun acc pl =>
          if pl.leftTheGame && !(g.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
            acc.push pl.id else acc) #[] = #[] :=
    newlyDeparted_empty_of_same_players haligned hPlFinal
  rw [hDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · unfold chainTask
    rw [hLogBase]
    dsimp only
    rw [hLogTasks]
    simp only [Nat.min_self, Nat.lt_irrefl, ↓reduceIte]
    rw [change_pushTask_tasks, hLogTasks, hLogAp]
  · rw [(chainTask_preserves_stack_waiting_step _ _).2.1, untapCoreFields_waitingTriggers hLogCore]
    exact hPopWt0
  · rw [(chainTask_preserves_stack_waiting_step _ _).1, untapCoreFields_stack hLogCore]
    exact hPopStack0

end Game
end Mtg.Engine
