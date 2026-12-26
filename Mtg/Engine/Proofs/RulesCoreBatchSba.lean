import Mtg.Engine.Game.Concede
import Mtg.Engine.Proofs.RulesCoreBase

/-!
# Atomic Batch, Callback & SBA Single-Step Contracts (`Mtg.Engine.Proofs.RulesCoreBatchSba`)

Parallel non-precompiled shard of `Mtg.Engine.Proofs.RulesCore` over
`Mtg.Engine.Proofs.RulesCoreBase`, covering:
- Atomic batch & event preservation (`recordTriggeredWithOrigin_preserves_coreInv`,
  `closeBatch_preserves_coreInv`, `flushPendingPfeCheck_preserves_coreInv`,
  `finishOpenBatch_preserves_coreInv`, `withBatchCoreReturn_preserves_coreInv`,
  `record_speedSet_preserves_coreInv`, `record_playerLost_preserves_coreInv`,
  `record_gameEnded_preserves_coreInv`, `record_effectCreated_preserves_coreInv`,
  `decideGameIfFinished_preserves_coreInv`, `createEffectWith_noReconcile_preserves_coreInv`,
  `createEffectNoReconcile_preserves_coreInv`).
- Assumption-guarantee callback contracts for `MovementHooks` and `TrampolineDrain`
  (`MovementHooks.PreservesCoreInv`, `TrampolineDrain.PreservesCoreInv`,
  `resumeAfterBecomeCastWith_preserves_coreInv`, `runConcedeTailWith_preserves_coreInv`,
  `normalizePendingLegendChoice_preserves_coreInv`, `sbaApplyStartYourEngines_preserves_coreInv`,
  `sbaApplyPlayerLosses_preserves_coreInv`, `runSingleSbaPass_over_or_paused`,
  `runSingleSbaPass_over_or_paused_coreInv`, `runSingleSbaPassWith_preserves_coreInv`,
  `runSingleSbaPassWith_hooks_preserves_coreInv`).
-/

namespace Mtg.Engine
namespace Game

/-! ### 1. Atomic Batch, CloseBatch & Rules-Event `CoreInv` Preservation -/

private theorem applyPermanentDesignationEvent_preserves_coreInv {g : Game}
    (eo : EventObject) (d : PermanentDesignation) (gained : Bool) (evIdx? : Option Nat)
    (hinv : g.CoreInv) :
    (applyPermanentDesignationEvent g eo d gained evIdx?).CoreInv := by
  unfold applyPermanentDesignationEvent
  split
  · cases d with
    | ringBearer =>
      dsimp only
      split
      · split
        · exact coreInv_of_modifyPlayer _ _ hinv (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        · exact coreInv_of_players_map _ hinv
            (fun pl => by split <;> rfl) (fun pl => by split <;> rfl)
            (fun pl => by split <;> rfl) (fun pl => by split <;> rfl)
      · split
        · exact hinv
        · exact coreInv_of_players_map _ hinv
            (fun pl => by split <;> rfl) (fun pl => by split <;> rfl)
            (fun pl => by split <;> rfl) (fun pl => by split <;> rfl)
    | goaded _ _ | prepared | harnessed | saddled | solved | suspected | monstrous _
    | classLevel _ | echoUnpaid | renowned =>
      exact setObjectAt_preserves_coreInv _ _ _ hinv
  · split
    · exact coreInv_of_players_map _ hinv
        (fun pl => by split <;> rfl) (fun pl => by split <;> rfl)
        (fun pl => by split <;> rfl) (fun pl => by split <;> rfl)
    · exact hinv

private theorem applyPlayerLifecycle_preserves_coreInv {g : Game} (e : PlayerEvent)
    (hinv : g.CoreInv) :
    (applyPlayerLifecycleEvent g e).CoreInv := by
  unfold applyPlayerLifecycleEvent
  cases e with
  | lost p _ =>
    dsimp only; split
    · exact coreInv_of_player_field_update hinv rfl rfl rfl rfl
    · exact hinv
  | leftGame p =>
    dsimp only
    have h1 : (if h : p.idx < g.players.size then
        let pl := g.players[p.idx]
        { g with players := g.players.set p.idx { pl with lost := true, leftTheGame := true, isMonarch := false } h }
      else g).CoreInv := by
      split
      · exact coreInv_of_player_field_update hinv rfl rfl rfl rfl
      · exact hinv
    exact coreInv_of_same_fields h1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | speedSet p spd =>
    dsimp only; split
    · exact coreInv_of_player_field_update hinv rfl rfl rfl rfl
    · exact hinv
  | gameEnded res =>
    exact coreInv_of_same_fields hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | _ => exact hinv

private theorem applyGainedDesignation_preserves_coreInv {g : Game} (p : PlayerId)
    (d : PlayerDesignation) (hinv : g.CoreInv) :
    (applyPlayerRingMonarchDesignationEvent g (.gainedDesignation p d)).CoreInv := by
  unfold applyPlayerRingMonarchDesignationEvent
  dsimp only; split
  · cases d <;> exact coreInv_of_player_field_update hinv rfl rfl rfl rfl
  · exact hinv

private theorem applyRemovedFromCombat_preserves_coreInv {g : Game} (eo : EventObject)
    (hinv : g.CoreInv) :
    (g.applyCombatEvent (.removedFromCombat eo)).CoreInv := by
  unfold applyCombatEvent
  dsimp only; split
  · exact setObjectAt_preserves_coreInv _ _ _ hinv
  · exact hinv

private theorem applyDelayedTriggerConsumed_preserves_coreInv {g : Game} (dt : DelayedTrigger)
    (hinv : g.CoreInv) :
    (g.applyDelayedTriggerEvent (.consumed dt)).CoreInv := by
  unfold applyDelayedTriggerEvent
  dsimp only
  split
  · exact coreInv_of_same_fields hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact hinv

private theorem applyContinuousEffectCreated_preserves_coreInv {g : Game} (eid : EffectId)
    (spec : ContinuousEffectSpec) (hinv : g.CoreInv) :
    (g.applyContinuousEffectEvent (.created eid spec)).CoreInv := by
  unfold applyContinuousEffectEvent
  dsimp only
  refine
    { seatsAligned := hinv.seatsAligned
      distinctIds := hinv.distinctIds
      indexValid := hinv.indexValid
      objIdBounds := hinv.objIdBounds
      effectIdBounds := fun e he => ?_
      ownedZonesIntegrity := hinv.ownedZonesIntegrity
      stackIntegrity := hinv.stackIntegrity
      proposalScopePairing := hinv.proposalScopePairing }
  rcases Array.mem_push.mp he with hmem | rfl
  · exact Nat.lt_of_lt_of_le (hinv.effectIdBounds e hmem) (Nat.le_max_left _ _)
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self eid.raw) (Nat.le_max_right _ _)

private theorem pushInBatch_preserves_coreInv {g : Game} (batchId : BatchId) (ev : GameEvent)
    (hinv : g.CoreInv)
    (hstep : ∀ (g0 : Game) (evIdx? : Option Nat),
      g0.CoreInv →
      (match ev.change with
       | .rules r => g0.applyRulesEvent r evIdx?
       | .engine e => g0.applyEngineChange e evIdx?).CoreInv) :
    (pushInBatch batchId g ev).CoreInv := by
  unfold pushInBatch
  cases ev with
  | rules t r cause b =>
    dsimp only [GameEvent.withBatch, GameEvent.change]
    apply applyChange_coreInv_of_step
    let ev' := GameEvent.rules t r cause (some batchId)
    have h0 : ({ g.pushEvent ev' with
        nextBatchId := max g.nextBatchId (batchId.raw + 1) } : Game).CoreInv :=
      coreInv_of_same_fields (pushEvent_preserves_coreInv ev' hinv)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact hstep _ _ h0
  | engine t c b =>
    dsimp only [GameEvent.change]
    apply applyChange_coreInv_of_step
    let ev' := GameEvent.engine t c b
    have h0 : ({ g.pushEvent ev' with nextBatchId := g.nextBatchId } : Game).CoreInv :=
      coreInv_of_same_fields (pushEvent_preserves_coreInv ev' hinv)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact hstep _ _ h0

theorem recordTriggeredWithOrigin_preserves_coreInv {g : Game} (src : EventObject)
    (ctrl : PlayerId) (ab : TriggeredAbility) (origin : BatchId)
    (grantorId? : Option ObjectId := none) (hinv : g.CoreInv) :
    (g.recordTriggeredWithOrigin src ctrl ab origin grantorId?).CoreInv := by
  unfold recordTriggeredWithOrigin
  dsimp only [GameEvent.triggered, GameEvent.withBatch, GameEvent.change]
  apply applyChange_coreInv_of_step
  let ev := (GameEvent.triggered g.turnNumber src ctrl ab origin (grantorId? := grantorId?)).withBatch origin
  have h0 : ({ g.pushEvent ev with nextBatchId := max g.nextBatchId (origin.raw + 1) } : Game).CoreInv :=
    coreInv_of_same_fields (pushEvent_preserves_coreInv ev hinv)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact h0

private theorem closeBatchPlayerDesignations_preserves_coreInv (batchId : BatchId) (g : Game)
    (pl : Player) (hinv : g.CoreInv) :
    (closeBatchPlayerDesignations batchId g pl).CoreInv := by
  unfold closeBatchPlayerDesignations
  have hstep1 : ∀ (st : Game) (d : PlayerDesignation), st.CoreInv →
      (pushInBatch batchId st (GameEvent.gainedDesignation st.turnNumber pl.id d
        (cause := some (.gameRule .staticAbility)))).CoreInv := by
    intro st d hst
    exact pushInBatch_preserves_coreInv batchId _ hst (fun g0 _ hg0 => by
      dsimp only [GameEvent.gainedDesignation, GameEvent.change]
      unfold applyRulesEvent applyPlayerEvent applyPlayerStatusEvent
      exact applyGainedDesignation_preserves_coreInv pl.id d hg0)
  have hlog : ∀ (st : Game) (m : String), st.CoreInv →
      (pushInBatch batchId st (GameEvent.engine st.turnNumber (.logMsg m))).CoreInv := by
    intro st m hst
    exact pushInBatch_preserves_coreInv batchId _ hst (fun g0 _ hg0 => by
      dsimp only [GameEvent.engine, GameEvent.change]
      exact coreInv_of_same_fields hg0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  dsimp only
  have hstepEnduring : (if !g.hasEnduringStory pl.id && g.controlsStoried pl.id && g.storiedPermanentCount pl.id ≥ 3 then
      let g1 := pushInBatch batchId g (GameEvent.gainedDesignation g.turnNumber pl.id .enduringStory
        (cause := some (.gameRule .staticAbility)))
      pushInBatch batchId g1 (GameEvent.engine g1.turnNumber (.logMsg s!"{g1.playerName pl.id} has an enduring story"))
    else g).CoreInv := by
    split
    · exact hlog _ _ (hstep1 g .enduringStory hinv)
    · exact hinv
  have hstepBlessing : ∀ (st : Game), st.CoreInv →
      (if !st.hasCitysBlessing pl.id && st.controlsAscend pl.id && st.permanentCount pl.id ≥ 10 then
        let st1 := pushInBatch batchId st (GameEvent.gainedDesignation st.turnNumber pl.id .citysBlessing
          (cause := some (.gameRule .staticAbility)))
        pushInBatch batchId st1 (GameEvent.engine st1.turnNumber (.logMsg s!"{st1.playerName pl.id} has the city's blessing"))
      else st).CoreInv := by
    intro st hst
    split
    · exact hlog _ _ (hstep1 st .citysBlessing hst)
    · exact hst
  exact hstepBlessing _ hstepEnduring

private theorem closeBatchRingBearer_preserves_coreInv (batchId : BatchId) (g : Game)
    (pl : Player) (hinv : g.CoreInv) :
    (closeBatchRingBearer batchId g pl).CoreInv := by
  unfold closeBatchRingBearer
  split
  · exact hinv
  · split
    · exact pushInBatch_preserves_coreInv batchId _ hinv (fun g0 evIdx? hg0 => by
        dsimp only [GameEvent.designation, GameEvent.change]
        unfold applyRulesEvent applyPermanentEvent
        exact applyPermanentDesignationEvent_preserves_coreInv _ .ringBearer false evIdx? hg0)
    · split
      · exact hinv
      · exact pushInBatch_preserves_coreInv batchId _ hinv (fun g0 evIdx? hg0 => by
          dsimp only [GameEvent.designation, GameEvent.change]
          unfold applyRulesEvent applyPermanentEvent
          exact applyPermanentDesignationEvent_preserves_coreInv _ .ringBearer false evIdx? hg0)

private theorem closeBatchNonCreatureCombat_preserves_coreInv (pre : GameSnapshot)
    (batchId : BatchId) (acc : Game) (o : GameObject) (hinv : acc.CoreInv) :
    (closeBatchNonCreatureCombat pre batchId acc o).CoreInv :=
  closeBatchNonCreatureCombat_preserves pre batchId acc o (fun st snap hst =>
    pushInBatch_preserves_coreInv batchId _ hst (fun g0 _ hg0 => by
      dsimp only [GameEvent.removedFromCombat, GameEvent.change]
      unfold applyRulesEvent
      exact applyRemovedFromCombat_preserves_coreInv _ hg0)) hinv

private theorem pushInBatch_object_preserves_coreInv (batchId : BatchId) (acc : Game)
    (oid : ObjectId) (oc : ObjectChange) (hinv : acc.CoreInv) :
    (pushInBatch batchId acc (GameEvent.engine acc.turnNumber (.object oid oc))).CoreInv :=
  pushInBatch_preserves_coreInv batchId _ hinv (fun g0 _ hg0 => by
    dsimp only [GameEvent.engine, GameEvent.change]
    unfold applyEngineChange applyObjectOrStackChange
    dsimp only
    split
    · exact setObjectAt_preserves_coreInv _ _ _ hg0
    · exact hg0)

private theorem closeBatchWorldSupertypes_preserves_coreInv (pre : GameSnapshot)
    (batchId : BatchId) (batchEvents : Array GameEvent) (g : Game) (hinv : g.CoreInv) :
    (closeBatchWorldSupertypes pre batchId batchEvents g).CoreInv := by
  unfold closeBatchWorldSupertypes
  dsimp only
  have h1 : (g.battlefield.foldl (closeBatchWorldSupertype pre batchId) g).CoreInv :=
    foldl_preserves_coreInv g.battlefield (closeBatchWorldSupertype pre batchId)
      (fun acc o hacc => by
        unfold closeBatchWorldSupertype
        split
        · exact hacc
        · exact hacc
        · exact pushInBatch_object_preserves_coreInv batchId acc o.id _ hacc
        · exact pushInBatch_object_preserves_coreInv batchId acc o.id _ hacc) hinv
  split
  · exact foldl_preserves_coreInv pre.battlefield (closeBatchWorldSupertypePhasedOut pre batchId)
      (fun acc prev hacc => by
        unfold closeBatchWorldSupertypePhasedOut
        split
        · exact hacc
        · split
          · split
            · exact pushInBatch_object_preserves_coreInv batchId acc prev.id _ hacc
            · exact hacc
          · exact hacc) h1
  · exact h1

private theorem closeBatchConsumeDelayed_preserves_coreInv (batchId : BatchId) (acc : Game)
    (item : PlayerId × DelayedTriggerKind × EventCause) (hinv : acc.CoreInv) :
    (closeBatchConsumeDelayed batchId acc item).CoreInv := by
  unfold closeBatchConsumeDelayed
  dsimp only
  split
  · exact pushInBatch_preserves_coreInv batchId _ hinv (fun g0 _ hg0 => by
      dsimp only [GameEvent.delayedTriggerConsumed, GameEvent.change]
      unfold applyRulesEvent
      exact applyDelayedTriggerConsumed_preserves_coreInv _ hg0)
  · exact hinv

private theorem closeBatchEnqueueStep_preserves_coreInv (batchId : BatchId)
    (preWaiting : Array WaitingTrigger)
    (state : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility))
    (wt : WaitingTrigger) (hinv : state.1.CoreInv) :
    (closeBatchEnqueueStep batchId preWaiting state wt).1.CoreInv := by
  unfold closeBatchEnqueueStep
  dsimp only
  split
  · split
    · exact hinv
    · exact pushInBatch_preserves_coreInv batchId
        (GameEvent.engine state.1.turnNumber (.waitingTriggers _)) hinv (fun g0 _ hg0 => by
          dsimp only [GameEvent.engine, GameEvent.change]
          exact coreInv_of_same_fields hg0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · exact recordTriggeredWithOrigin_preserves_coreInv _ _ _ _ _ hinv

private theorem enqueueWaitingTriggers_preserves_coreInv {g : Game} (wts : Array WaitingTrigger)
    (hinv : g.CoreInv) :
    (g.enqueueWaitingTriggers wts).CoreInv := by
  unfold enqueueWaitingTriggers
  extract_lets wts'
  split
  · exact hinv
  · let e := GameEvent.engine g.turnNumber (.enqueueWaitingTriggers wts')
    have h0 := pushEvent_preserves_coreInv e hinv
    unfold applyEngineChange applyQueueLogPfeChange applyQueueLogChange
    dsimp only
    split
    · exact h0
    · exact coreInv_of_same_fields h0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem closeBatch_preserves_coreInv {g : Game} (pre : GameSnapshot) (batchId : BatchId)
    (batchEvents : Array GameEvent) (hinv : g.CoreInv) :
    (g.closeBatch pre batchId batchEvents).CoreInv := by
  unfold closeBatch
  split
  · exact hinv
  · dsimp only
    have hg1 : (g.players.foldl (closeBatchPlayerDesignations batchId) g).CoreInv :=
      foldl_preserves_coreInv g.players (closeBatchPlayerDesignations batchId)
        (fun acc pl h => closeBatchPlayerDesignations_preserves_coreInv batchId acc pl h) hinv
    generalize g.players.foldl (closeBatchPlayerDesignations batchId) g = g1 at hg1 ⊢
    have hg2 : (g1.players.foldl (closeBatchRingBearer batchId) g1).CoreInv :=
      foldl_preserves_coreInv g1.players (closeBatchRingBearer batchId)
        (fun acc pl h => closeBatchRingBearer_preserves_coreInv batchId acc pl h) hg1
    generalize g1.players.foldl (closeBatchRingBearer batchId) g1 = g2 at hg2 ⊢
    have hg3 : (g2.battlefield.foldl (closeBatchNonCreatureCombat pre batchId) g2).CoreInv :=
      foldl_preserves_coreInv g2.battlefield (closeBatchNonCreatureCombat pre batchId)
        (fun acc o h => closeBatchNonCreatureCombat_preserves_coreInv pre batchId acc o h) hg2
    generalize g2.battlefield.foldl (closeBatchNonCreatureCombat pre batchId) g2 = g3 at hg3 ⊢
    generalize (matchTriggers pre g3 batchEvents).filter (fun wt => g3.stillInGame wt.controller) = wts
    apply closeBatchWorldSupertypes_preserves_coreInv
    cases hw : wts.isEmpty with
    | true =>
      simp only [↓reduceIte]
      exact hg3
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have htail : ∀ (firedDelayed : Array (PlayerId × DelayedTriggerKind × EventCause)),
          (let g4 := firedDelayed.foldl (closeBatchConsumeDelayed batchId) g3
           let preWaiting := g4.waitingTriggers
           let res := wts.foldl (closeBatchEnqueueStep batchId preWaiting)
             (g4, #[], (#[] : Array (ObjectId × TriggeredAbility)))
           if res.2.1.isEmpty then res.1 else res.1.enqueueWaitingTriggers res.2.1).CoreInv := by
        intro firedDelayed
        dsimp only
        have hg4 : (firedDelayed.foldl (closeBatchConsumeDelayed batchId) g3).CoreInv :=
          foldl_preserves_coreInv firedDelayed (closeBatchConsumeDelayed batchId)
            (fun acc item h => closeBatchConsumeDelayed_preserves_coreInv batchId acc item h) hg3
        have hres : ∀ (ls : List WaitingTrigger)
            (st : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility)),
            st.1.CoreInv →
            (ls.foldl (closeBatchEnqueueStep batchId (firedDelayed.foldl (closeBatchConsumeDelayed batchId) g3).waitingTriggers) st).1.CoreInv := by
          intro ls
          induction ls with
          | nil => intro st hst; exact hst
          | cons wt rest ih =>
            intro st hst
            exact ih _ (closeBatchEnqueueStep_preserves_coreInv batchId _ st wt hst)
        have hg5 : (wts.foldl (closeBatchEnqueueStep batchId (firedDelayed.foldl (closeBatchConsumeDelayed batchId) g3).waitingTriggers)
            (firedDelayed.foldl (closeBatchConsumeDelayed batchId) g3, #[], #[])).1.CoreInv := by
          rw [← Array.foldl_toList]
          exact hres wts.toList _ hg4
        split
        · exact hg5
        · exact enqueueWaitingTriggers_preserves_coreInv _ hg5
      exact htail _

theorem flushPendingPfeCheck_preserves_coreInv {g : Game} (keepStillPlayable : Bool := false)
    (hinv : g.CoreInv) :
    (g.flushPendingPfeCheck keepStillPlayable).CoreInv := by
  unfold flushPendingPfeCheck
  split
  · exact hinv
  · dsimp only
    have hrec : ∀ (acc : Game) (c : EngineChange), acc.CoreInv →
        (∀ (g0 : Game) (evIdx? : Option Nat),
          let g' := g0.applyEngineChange c evIdx?
          g'.players = g0.players ∧ g'.objects = g0.objects ∧ g'.stateIndex = g0.stateIndex ∧
          g'.events = g0.events ∧ g'.nextObjectId = g0.nextObjectId ∧ g'.nextEffectId = g0.nextEffectId ∧
          g'.activeEffects = g0.activeEffects ∧ g'.stack = g0.stack ∧
          g'.tasks = g0.tasks ∧ g'.proposalCheckpoints = g0.proposalCheckpoints) →
        (recordEngineInline acc c).CoreInv := by
      intro acc c hacc hsame
      unfold recordEngineInline
      dsimp only [GameEvent.engine, GameEvent.change]
      apply applyChange_coreInv_of_step
      have h0 := pushEvent_preserves_coreInv (GameEvent.engine acc.turnNumber c) hacc
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hsame _ _
      exact coreInv_of_same_fields h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    have hstep : ∀ (ls : List ObjectId) (st : Game × Array ObjectId), st.1.CoreInv →
        (ls.foldl (flushPfeStep keepStillPlayable) st).1.CoreInv := by
      intro ls
      induction ls with
      | nil => intro st hst; exact hst
      | cons oid rest ih =>
        intro st hst
        apply ih
        unfold flushPfeStep
        dsimp only
        split
        · split
          · split
            · exact hrec st.1 (.logPlayFromExileExpired oid _) hst (fun _ _ =>
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
            · split <;> exact hst
          · exact hst
        · exact hst
    have hfold := hstep g.pendingPfeCheck.toList (g, #[]) hinv
    rw [Array.foldl_toList] at hfold
    split
    · exact hfold
    · exact hrec _ (.clearPfeCheck _) hfold (fun g0 _ => by
        unfold applyEngineChange applyQueueLogPfeChange applyPfeChange
        dsimp only
        split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

private theorem finishOpenBatchSync_preserves_coreInv {g : Game} (batchId : BatchId)
    (startIdx : Nat) (suppressInteractive : Bool) (hinv : g.CoreInv) :
    (finishOpenBatchSync g batchId startIdx suppressInteractive).CoreInv := by
  unfold finishOpenBatchSync
  extract_lets g2 slice batchEvents pre g3
  have hg2 : g2.CoreInv :=
    coreInv_of_same_fields hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have htail : ∀ (st : Game), st.CoreInv →
      (if suppressInteractive || st.suppressInteractiveReplay then st
       else st.flushPendingPfeCheck (keepStillPlayable := st.hasPendingPfeWork)).CoreInv := by
    intro st hst
    split
    · exact hst
    · exact flushPendingPfeCheck_preserves_coreInv _ hst
  apply htail
  dsimp only [g3]
  split
  · exact hg2
  · exact closeBatch_preserves_coreInv _ batchId batchEvents hg2

theorem finishOpenBatch_preserves_coreInv {g : Game} (batchId : BatchId) (startIdx : Nat)
    (hinv : g.CoreInv) :
    (g.finishOpenBatch batchId startIdx).CoreInv := by
  unfold finishOpenBatch
  extract_lets openSnap g2 slice batchEvents pre g3
  have hg2 : g2.CoreInv := change_clearPausedBatch_preserves_coreInv hinv
  have htail : ∀ (st : Game), st.CoreInv →
      (if st.suppressInteractiveReplay then st
       else st.flushPendingPfeCheck (keepStillPlayable := st.hasPendingPfeWork)).CoreInv := by
    intro st hst
    split
    · exact hst
    · exact flushPendingPfeCheck_preserves_coreInv _ hst
  apply htail
  dsimp only [g3]
  split
  · exact hg2
  · exact closeBatch_preserves_coreInv _ batchId batchEvents hg2

theorem withBatchCoreReturn_preserves_coreInv {α : Type} {g : Game}
    (cause : Option EventCause := none) (f : Game → Game × α)
    (suppressInteractive : Bool := false)
    (hinv : g.CoreInv)
    (hf : ∀ g0 : Game, g0.CoreInv → (f g0).1.CoreInv) :
    (g.withBatchCoreReturn cause f suppressInteractive).1.CoreInv := by
  unfold withBatchCoreReturn
  extract_lets isPausePending isPauseTask quiet0
  cases hcb0 : g.currentBatch with
  | some pr =>
    rcases pr with ⟨batchId, prevCause?⟩
    dsimp only
    let g0 : Game :=
      { g with
        currentBatch := some (batchId, prevCause?.orElse (fun _ => cause))
        openBatchSuppressInteractive := quiet0 }
    have hg0 : g0.CoreInv := coreInv_of_same_fields hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hg1 : (f g0).1.CoreInv := hf g0 hg0
    cases hcb : (f g0).1.currentBatch with
    | none =>
      exact coreInv_of_same_fields hg1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | some _ =>
      dsimp only
      have hcore : ∀ (replayed : Option (BatchId × Option EventCause)) (tc : Option EventCause),
          (match replayed with
           | some (pBid, pCause?) =>
             if pBid == batchId && pCause? != tc then (f g0).1.change (.setPausedBatchCause tc)
             else { (f g0).1 with currentBatch := some (batchId, tc) }
           | none => { (f g0).1 with currentBatch := some (batchId, tc) }).CoreInv := by
        intro replayed tc
        cases replayed with
        | none => exact coreInv_of_same_fields hg1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        | some pr' =>
          rcases pr' with ⟨pBid, pCause?⟩
          dsimp only
          split
          · exact change_setPausedBatchCause_preserves_coreInv tc hg1
          · exact coreInv_of_same_fields hg1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      exact coreInv_of_same_fields (hcore _ _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | none =>
    let batchId : BatchId := ⟨g.nextBatchId⟩
    let preSnap := g.captureOpenBatchSnapshot
    let g0 : Game :=
      { g with
        currentBatch := some (batchId, cause)
        openBatch := preSnap
        openBatchSuppressInteractive := quiet0 }
    have hg0 : g0.CoreInv := coreInv_of_same_fields hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hg1 : (f g0).1.CoreInv := hf g0 hg0
    have htail : ∀ (keepOpen : Bool),
        (if keepOpen then
          let batchCause? := ((f g0).1.currentBatch.map Prod.snd).join
          let g2 := (f g0).1.pauseBatchWithSnapshot batchId batchCause? preSnap
          (g2.chainWork (.closeBatch batchId g.events.size), (f g0).2)
        else
          ((f g0).1.finishOpenBatchSync batchId g.events.size
            (suppressInteractive := suppressInteractive || g.openBatchSuppressInteractive || (f g0).1.suppressInteractiveReplay), (f g0).2)).1.CoreInv := by
      intro keepOpen
      cases keepOpen with
      | true =>
        dsimp only
        apply chainWork_preserves_coreInv
        unfold pauseBatchWithSnapshot
        split
        · exact change_pauseBatch_preserves_coreInv _ _ _ _
            (coreInv_of_same_fields hg1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        · exact change_pauseBatch_preserves_coreInv _ _ _ _ hg1
      | false =>
        exact finishOpenBatchSync_preserves_coreInv _ _ _ hg1
    exact htail _

private theorem applySingleRulesEventInBatch_preserves_coreInv {g : Game}
    (batchId : BatchId) (t : Nat) (r : RulesEvent) (rawCause : EventCause) (b : Option BatchId)
    (hinv : g.CoreInv)
    (hnoRewrite :
      (match r with
       | .zone (.moved ..) | .zone (.created ..) | .stackObject (.copied ..) => False
       | _ => True))
    (hstep : ∀ (g0 : Game) (evIdx? : Option Nat), g0.CoreInv → (g0.applyRulesEvent r evIdx?).CoreInv) :
    (g.applySingleRulesEventInBatch batchId (.rules t r rawCause b)).1.CoreInv := by
  have htail : ∀ (r' : RulesEvent) (cause' : EventCause) (bumpId? : Option EffectId)
      (nextBatchCause? : Option EventCause),
      r' = r →
      (let e' : GameEvent := .rules t r' cause' (some batchId)
       let evIdx := g.events.size
       let g1 : Game := g.pushEvent e'
       let g2 : Game :=
         { g1 with
           nextBatchId := max g1.nextBatchId (batchId.raw + 1)
           currentBatch := g1.currentBatch.map (fun (pr : BatchId × Option EventCause) => (pr.1, nextBatchCause?)) }
       let g3 := g2.applyChange e'.change (some evIdx)
       match bumpId? with
       | some actualId => { g3 with nextEffectId := max g3.nextEffectId (actualId.raw + 1) }
       | none => g3).CoreInv := by
    intro r' cause' bumpId? nextBatchCause? heq
    subst r'
    dsimp only [GameEvent.change]
    let e' : GameEvent := .rules t r cause' (some batchId)
    have hg1 : ({ g.pushEvent e' with
        nextBatchId := max (g.pushEvent e').nextBatchId (batchId.raw + 1)
        currentBatch := (g.pushEvent e').currentBatch.map (fun (pr : BatchId × Option EventCause) => (pr.1, nextBatchCause?)) } : Game).CoreInv :=
      coreInv_of_same_fields (pushEvent_preserves_coreInv e' hinv)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hg2 : ({ g.pushEvent e' with
        nextBatchId := max (g.pushEvent e').nextBatchId (batchId.raw + 1)
        currentBatch := (g.pushEvent e').currentBatch.map (fun (pr : BatchId × Option EventCause) => (pr.1, nextBatchCause?)) } : Game).applyChange
        (.rules r) (some g.events.size) |>.CoreInv :=
      applyChange_coreInv_of_step (.rules r) (some g.events.size) (hstep _ _ hg1)
    cases bumpId? with
    | none => exact hg2
    | some actualId =>
      exact
        { seatsAligned := hg2.seatsAligned
          distinctIds := hg2.distinctIds
          indexValid := hg2.indexValid
          objIdBounds := hg2.objIdBounds
          effectIdBounds := fun e he => Nat.lt_of_lt_of_le (hg2.effectIdBounds e he) (Nat.le_max_left _ _)
          ownedZonesIntegrity := hg2.ownedZonesIntegrity
          stackIntegrity := hg2.stackIntegrity
          proposalScopePairing := hg2.proposalScopePairing }
  unfold applySingleRulesEventInBatch
  dsimp only
  cases hrcb : g.resolveCauseInBatch ((g.currentBatch.map Prod.snd).join) rawCause with
  | mk cause' p2 =>
    rcases p2 with ⟨bumpId?, nextBatchCause?⟩
    dsimp only
    exact htail _ cause' bumpId? nextBatchCause? (by
      cases r with
      | zone z => cases z <;> first | exact False.elim hnoRewrite | rfl
      | stackObject s => cases s <;> first | exact False.elim hnoRewrite | rfl
      | _ => rfl)

private theorem record_rules_preserves_coreInv {g : Game} (t : Nat) (r : RulesEvent)
    (cause : EventCause) (b : Option BatchId) (hinv : g.CoreInv)
    (hnoRewrite :
      (match r with
       | .zone (.moved ..) | .zone (.created ..) | .stackObject (.copied ..) => False
       | _ => True))
    (hstep : ∀ (g0 : Game) (evIdx? : Option Nat), g0.CoreInv → (g0.applyRulesEvent r evIdx?).CoreInv) :
    (g.record (.rules t r cause b)).CoreInv := by
  unfold record applyEvent
  dsimp only
  split
  · exact applySingleRulesEventInBatch_preserves_coreInv _ t r cause b hinv hnoRewrite hstep
  · let g0 : Game := { g with currentBatch := some (⟨g.nextBatchId⟩, none) }
    have hg0 : g0.CoreInv :=
      coreInv_of_same_fields hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    let res := g0.applySingleRulesEventInBatch ⟨g.nextBatchId⟩ (.rules t r cause b)
    have hg1 : res.1.CoreInv :=
      applySingleRulesEventInBatch_preserves_coreInv ⟨g.nextBatchId⟩ t r cause b hg0 hnoRewrite hstep
    let g2 : Game := { res.1 with currentBatch := none }
    have hg2 : g2.CoreInv :=
      coreInv_of_same_fields hg1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hg3 : (g2.closeBatch g ⟨g.nextBatchId⟩ #[res.2]).CoreInv :=
      closeBatch_preserves_coreInv g ⟨g.nextBatchId⟩ #[res.2] hg2
    split
    · exact hg3
    · exact flushPendingPfeCheck_preserves_coreInv _ hg3

theorem record_speedSet_preserves_coreInv {g : Game} (t : Nat) (p : PlayerId) (spd : Nat)
    (cause : EventCause) (hinv : g.CoreInv) :
    (g.record (GameEvent.speedSet t p spd cause)).CoreInv :=
  record_rules_preserves_coreInv t _ _ _ hinv trivial
    (fun _ _ hg0 => applyPlayerLifecycle_preserves_coreInv (.speedSet p spd) hg0)

theorem record_playerLost_preserves_coreInv {g : Game} (t : Nat) (p : PlayerId)
    (reason : LossReason) (cause : Option EventCause) (hinv : g.CoreInv) :
    (g.record (GameEvent.playerLost t p reason cause)).CoreInv :=
  record_rules_preserves_coreInv t _ _ _ hinv trivial
    (fun _ _ hg0 => applyPlayerLifecycle_preserves_coreInv (.lost p reason) hg0)

theorem record_gameEnded_preserves_coreInv {g : Game} (t : Nat) (res : GameResult)
    (hinv : g.CoreInv) :
    (g.record (GameEvent.gameEnded t res)).CoreInv :=
  record_rules_preserves_coreInv t _ _ _ hinv trivial
    (fun _ _ hg0 => applyPlayerLifecycle_preserves_coreInv (.gameEnded res) hg0)

theorem record_effectCreated_preserves_coreInv {g : Game} (t : Nat) (eid : EffectId)
    (spec : ContinuousEffectSpec) (cause : EventCause) (hinv : g.CoreInv) :
    (g.record (GameEvent.effectCreated t eid spec cause)).CoreInv :=
  record_rules_preserves_coreInv t _ _ _ hinv trivial
    (fun _ _ hg0 => applyContinuousEffectCreated_preserves_coreInv eid spec hg0)

theorem record_revealed_preserves_coreInv {g : Game} (t : Nat) (p : PlayerId)
    (ids : Array ObjectId) (cause : Option EventCause) (hinv : g.CoreInv) :
    (g.record (GameEvent.revealed t p ids cause)).CoreInv :=
  record_rules_preserves_coreInv t _ _ _ hinv trivial (fun _ _ hg0 => hg0)

theorem record_unpaired_preserves_coreInv {g : Game} (t : Nat) (a b : ObjectId)
    (cause : EventCause) (hinv : g.CoreInv) :
    (g.record (GameEvent.unpaired t a b cause)).CoreInv := by
  refine record_rules_preserves_coreInv t _ _ _ hinv trivial fun g0 _ hg0 => ?_
  unfold applyRulesEvent applyPermanentEvent
  have hstep : ∀ (st : Game) (oid partner : ObjectId), st.CoreInv →
      (match h : st.findObjectIdx? oid with
        | some i =>
          let o := st.objects[i]'(st.findObjectIdx?_lt oid i h)
          if o.status.pairedWith == some partner then
            st.setObjectAt i
              { o with status := { o.status with pairedWith := none, pairedController := none } }
              (st.findObjectIdx?_lt oid i h) rfl rfl
          else st
        | none => st).CoreInv := by
    intro st oid partner hst
    split
    · dsimp only; split
      · exact setObjectAt_preserves_coreInv _ _ _ hst
      · exact hst
    · exact hst
  exact hstep _ b a (hstep g0 a b hg0)

theorem record_protectorChanged_preserves_coreInv {g : Game} (t : Nat) (battle : EventObject)
    (prot? : Option PlayerId) (cause : EventCause) (hinv : g.CoreInv) :
    (g.record (GameEvent.protectorChanged t battle prot? cause)).CoreInv := by
  refine record_rules_preserves_coreInv t _ _ _ hinv trivial fun g0 _ hg0 => ?_
  unfold applyRulesEvent applyPermanentEvent
  dsimp only
  split
  · exact setObjectAt_preserves_coreInv _ _ _ hg0
  · exact hg0

private theorem ite_coreInv {P : Prop} [Decidable P] {a b : Game}
    (ha : a.CoreInv) (hb : b.CoreInv) : (if P then a else b).CoreInv := by
  split
  · exact ha
  · exact hb

private theorem beginResolutionChoice_preserves_coreInv {g : Game} (p : PlayerId)
    (choice : ResolutionChoice) (msg : String) (hinv : g.CoreInv) :
    (g.beginResolutionChoice p choice msg).CoreInv := by
  unfold beginResolutionChoice
  have h1 : (if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g).CoreInv := by
    refine ite_coreInv ?_ hinv
    unfold Game.change
    rw [applyEngineEvent_of_ne_materialize g g.turnNumber (.pushContinuationFrame {}) none (fun _ _ _ h => nomatch h)]
    apply applyChange_coreInv_of_step
    have h0 := pushEvent_preserves_coreInv (GameEvent.engine g.turnNumber (.pushContinuationFrame {})) hinv
    exact coreInv_of_same_fields h0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h2 := change_pending_preserves_coreInv (.resolutionChoice p choice) h1
  exact ite_coreInv h2 (change_logMsg_preserves_coreInv msg h2)

theorem change_object_preserves_coreInv {g : Game} (id : ObjectId) (oc : ObjectChange)
    (hinv : g.CoreInv) :
    (g.change (.object id oc)).CoreInv := by
  unfold Game.change
  rw [applyEngineEvent_of_ne_materialize g g.turnNumber (.object id oc) none (fun _ _ _ h => nomatch h)]
  apply applyChange_coreInv_of_step
  have h0 := pushEvent_preserves_coreInv (GameEvent.engine g.turnNumber (.object id oc)) hinv
  unfold applyEngineChange applyObjectOrStackChange
  dsimp only
  split
  · exact setObjectAt_preserves_coreInv _ _ _ h0
  · exact h0

theorem revealFaceDownForetold_preserves_coreInv {g : Game}
    (owner? : Option PlayerId := none) (cause : EventCause := .gameRule .gameEnded)
    (reason : String := "") (hinv : g.CoreInv) :
    (g.revealFaceDownForetold owner? cause reason).CoreInv := by
  unfold revealFaceDownForetold
  dsimp only
  split
  · exact hinv
  · apply foldl_preserves_coreInv
    · intro acc pl hacc
      split
      · exact hacc
      · exact record_revealed_preserves_coreInv _ _ _ _ hacc
    · apply foldl_preserves_coreInv
      · intro acc o hacc
        exact logMsg_preserves_coreInv _ (change_object_preserves_coreInv o.id (.faceDown false) hacc)
      · exact hinv

theorem revealFaceDownObjects_preserves_coreInv {g : Game}
    (owner? : Option PlayerId := none) (cause : EventCause := .gameRule .faceDownReveal)
    (reason : String := "") (hinv : g.CoreInv) :
    (g.revealFaceDownObjects owner? cause reason).CoreInv := by
  unfold revealFaceDownObjects
  dsimp only
  split
  · exact hinv
  · apply foldl_preserves_coreInv
    · intro acc pl hacc
      split
      · exact hacc
      · exact record_revealed_preserves_coreInv _ _ _ _ hacc
    · apply foldl_preserves_coreInv
      · intro acc e hacc
        exact logMsg_preserves_coreInv _ hacc
      · exact hinv

theorem revealFaceDownAtGameEnd_preserves_coreInv {g : Game} (hinv : g.CoreInv) :
    g.revealFaceDownAtGameEnd.CoreInv := by
  unfold revealFaceDownAtGameEnd
  exact revealFaceDownObjects_preserves_coreInv _ _ _
    (revealFaceDownForetold_preserves_coreInv _ _ _ hinv)

theorem decideGameIfFinished_preserves_coreInv {g g' : Game} (hinv : g.CoreInv)
    (h : g.decideGameIfFinished = some g') :
    g'.CoreInv := by
  unfold decideGameIfFinished at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
      exact change_logMsg_preserves_coreInv _
        (record_gameEnded_preserves_coreInv _ _ (revealFaceDownAtGameEnd_preserves_coreInv hinv))
    · split at h
      · split at h
        · cases h
        · cases h
          exact change_logMsg_preserves_coreInv _
            (record_gameEnded_preserves_coreInv _ _ (revealFaceDownAtGameEnd_preserves_coreInv hinv))
      · cases h

private theorem allocDelayedCause_preserves_coreInv {g : Game} (ctrl : Option PlayerId)
    (src : Option ObjectId) (hinv : g.CoreInv) :
    (g.allocDelayedCause ctrl src).1.CoreInv := by
  unfold allocDelayedCause
  exact change_nextEffectId_preserves_coreInv (Nat.le_succ g.nextEffectId) hinv

theorem createEffectWith_noReconcile_preserves_coreInv {g : Game} (hooks : MovementHooks)
    (eff : ContinuousEffect) (cause : Option EventCause := none) (hinv : g.CoreInv) :
    (g.createEffectWith hooks eff cause (reconcileControl := false)).CoreInv := by
  unfold createEffectWith
  dsimp only
  have hpre : ∀ (st : Game) (c : EventCause), st.CoreInv →
      (match eff with
       | .layered _ (.control _) _ | .layered _ (.copy _) _ =>
         if false then reconcileControlAfterTransitionWith st
           (st.record (GameEvent.effectCreated st.turnNumber ⟨st.nextEffectId⟩ eff (cause := c)))
           hooks (cause := some c)
         else st.record (GameEvent.effectCreated st.turnNumber ⟨st.nextEffectId⟩ eff (cause := c))
       | _ => st.record (GameEvent.effectCreated st.turnNumber ⟨st.nextEffectId⟩ eff (cause := c))).CoreInv := by
    intro st c hst
    cases eff with
    | layered _ le _ =>
      cases le <;> exact record_effectCreated_preserves_coreInv _ _ _ _ hst
    | _ => exact record_effectCreated_preserves_coreInv _ _ _ _ hst
  apply hpre
  cases cause with
  | some c =>
    cases c with
    | oneShotEffect eid? _ _ =>
      cases eid? with
      | some cid =>
        dsimp only; split
        · rename_i hle
          exact change_nextEffectId_preserves_coreInv (by omega) hinv
        · exact hinv
      | none =>
        dsimp only; split
        · exact change_nextEffectId_preserves_coreInv (Nat.le_max_left _ _) hinv
        · exact hinv
    | _ => exact hinv
  | none =>
    cases (g.currentBatch.map Prod.snd).join with
    | some bc =>
      cases bc with
      | oneShotEffect eid? _ _ =>
        cases eid? with
        | some _ => exact hinv
        | none =>
          dsimp only; split
          · exact change_nextEffectId_preserves_coreInv (Nat.le_max_left _ _) hinv
          · exact hinv
      | _ => exact hinv
    | none =>
      cases g.currentResolvingContext? with
      | some sc => exact allocDelayedCause_preserves_coreInv sc.2 sc.1 hinv
      | none => exact hinv

theorem createEffectNoReconcile_preserves_coreInv {g : Game} (eff : ContinuousEffect)
    (cause : Option EventCause := none) (hinv : g.CoreInv) :
    (g.createEffectNoReconcile eff cause).CoreInv :=
  createEffectWith_noReconcile_preserves_coreInv _ eff cause hinv

/-! ### 2. Callback Assumption-Guarantee & SBA Single-Step Contracts -/

/-- Assumption predicate stating that every callback in a `MovementHooks` bundle
preserves `Game.CoreInv`. -/
def MovementHooks.PreservesCoreInv (hooks : MovementHooks) : Prop :=
  (∀ g a b c d e, g.CoreInv → (hooks.runEndControlExileLoop g a b c d e).CoreInv) ∧
  (∀ g b, g.CoreInv → (hooks.flushQueuedLinkedExile g b).CoreInv)

/-- Assumption predicate stating that a `TrampolineDrain` callback preserves `Game.CoreInv`. -/
def TrampolineDrain.PreservesCoreInv (drain : TrampolineDrain) : Prop :=
  ∀ g depth, g.CoreInv → (drain g depth).CoreInv

theorem resumeAfterBecomeCastWith_preserves_coreInv {g : Game} {drain : TrampolineDrain}
    (hdrain : drain.PreservesCoreInv) (hinv : g.CoreInv) :
    (g.resumeAfterBecomeCastWith drain).CoreInv := by
  unfold resumeAfterBecomeCastWith
  split
  · exact hdrain g g.activeStopDepth hinv
  · exact hinv

theorem runConcedeTailWith_preserves_coreInv {g : Game} {drain : TrampolineDrain}
    (st : ConcedeTailState)
    (hdrain : drain.PreservesCoreInv)
    (hstep : ∀ g0 : Game, g0.CoreInv → (g0.stepConcedeTailWith drain st).CoreInv)
    (hinv : g.CoreInv) :
    (g.runConcedeTailWith drain st).CoreInv := by
  unfold runConcedeTailWith
  exact hdrain _ 0 (withFreshTaskScope_preserves_coreInv
    (fun g0 => (g0.stepConcedeTailWith drain st, ())) hinv (fun g0 hg0 => hstep g0 hg0))

theorem normalizePendingLegendChoice_preserves_coreInv {g : Game} (hinv : g.CoreInv) :
    g.normalizePendingLegendChoice.1.CoreInv := by
  unfold normalizePendingLegendChoice
  split
  · dsimp only; split
    · split
      · exact change_pending_preserves_coreInv _ hinv
      · exact hinv
    · exact change_pending_preserves_coreInv _ hinv
  · exact hinv

private theorem ite_fst_coreInv {α : Type} {P : Prop} [Decidable P] {a b : Game × α}
    (ha : a.1.CoreInv) (hb : b.1.CoreInv) : (if P then a else b).1.CoreInv := by
  split
  · exact ha
  · exact hb

private theorem dite_fst_coreInv {α : Type} {P : Prop} [Decidable P]
    {a : P → Game × α} {b : ¬P → Game × α}
    (ha : ∀ h, (a h).1.CoreInv) (hb : ∀ h, (b h).1.CoreInv) :
    (if h : P then a h else b h).1.CoreInv := by
  split
  · next h => exact ha h
  · next h => exact hb h

theorem sbaApplySoulbondUnpair_preserves_coreInv {g : Game} (preBf : Array GameObject)
    (changed : Bool) (hinv : g.CoreInv) :
    (sbaApplySoulbondUnpair preBf g changed).1.CoreInv := by
  unfold sbaApplySoulbondUnpair
  rw [← Array.foldl_toList]
  generalize preBf.toList = os
  induction os generalizing g changed with
  | nil => exact hinv
  | cons o rest ih =>
    simp only [List.foldl_cons]
    apply ih
    cases o.status.pairedWith with
    | none => exact hinv
    | some pid =>
      cases g.findObject? o.id with
      | none => exact hinv
      | some cur =>
        dsimp only
        refine ite_fst_coreInv ?_ hinv
        exact ite_fst_coreInv (record_unpaired_preserves_coreInv _ _ _ _ hinv) hinv

theorem sbaApplySiegeProtectors_preserves_coreInv {g : Game}
    (preBf : Array GameObject)
    (changed : Bool) (hinv : g.CoreInv) :
    (sbaApplySiegeProtectors preBf g changed).1.CoreInv := by
  unfold sbaApplySiegeProtectors
  dsimp only
  refine ite_fst_coreInv hinv ?_
  rw [← Array.foldl_toList]
  generalize preBf.toList = os
  induction os generalizing g changed with
  | nil => exact hinv
  | cons o rest ih =>
    simp only [List.foldl_cons]
    apply ih
    refine ite_fst_coreInv hinv ?_
    cases g.findObject? o.id with
    | none => exact hinv
    | some cur =>
      dsimp only
      refine ite_fst_coreInv hinv ?_
      refine ite_fst_coreInv hinv ?_
      refine ite_fst_coreInv ?_ ?_
      · refine dite_fst_coreInv (fun _ => ?_) (fun _ => ?_)
        · exact change_logMsg_preserves_coreInv _
            (record_protectorChanged_preserves_coreInv _ _ _ _ hinv)
        · exact ite_fst_coreInv (beginResolutionChoice_preserves_coreInv _ _ _ hinv) hinv
      · refine ite_fst_coreInv ?_ hinv
        exact change_logMsg_preserves_coreInv _
          (record_protectorChanged_preserves_coreInv _ _ _ _ hinv)

theorem sbaApplyStartYourEngines_preserves_coreInv {g : Game} (preBf : Array GameObject)
    (changed : Bool) (hinv : g.CoreInv) :
    (sbaApplyStartYourEngines preBf g changed).1.CoreInv := by
  unfold sbaApplyStartYourEngines
  dsimp only
  split
  · exact hinv
  · rename_i hmay
    clear hmay
    rw [← Array.foldl_toList]
    generalize g.players.toList = pls
    induction pls generalizing g changed with
    | nil => exact hinv
    | cons pl rest ih =>
      simp only [List.foldl_cons]
      apply ih
      split
      · exact hinv
      · split
        · split
          · exact change_logMsg_preserves_coreInv _ (record_speedSet_preserves_coreInv _ _ _ _ hinv)
          · exact hinv
        · exact hinv

theorem sbaApplyPlayerLosses_preserves_coreInv {g : Game} (changed : Bool) (hinv : g.CoreInv) :
    (sbaApplyPlayerLosses g changed).1.CoreInv := by
  unfold sbaApplyPlayerLosses
  extract_lets hasCantLose
  rw [← Array.foldl_toList]
  generalize g.players.toList = pls
  induction pls generalizing g changed with
  | nil => exact hinv
  | cons pl rest ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    · exact hinv
    · split
      · exact hinv
      · split
        · exact hinv
        · rename_i curPl hfind hnotStill lossReason sbaKind hmatch
          split
          · exact hinv
          · have hg1 : (g.record (GameEvent.playerLost g.turnNumber pl.id lossReason
                (cause := some (.stateBased sbaKind)))).CoreInv :=
              record_playerLost_preserves_coreInv _ _ _ _ hinv
            exact foldl_preserves_coreInv _ _ (fun acc mate hacc => by
              split
              · exact change_logMsg_preserves_coreInv _ (record_playerLost_preserves_coreInv _ _ _ _ hacc)
              · exact hacc) (change_logMsg_preserves_coreInv _ hg1)

theorem runSingleSbaPass_over_or_paused {g : Game}
    (h : g.over = true ∨ g.sbaPaused = true) :
    g.runSingleSbaPass = (g, false) := by
  unfold runSingleSbaPass runSingleSbaPassWith
  have hcond : (g.over || g.sbaPaused) = true := by
    rcases h with h1 | h2
    · simp [h1]
    · simp [h2]
  simp [hcond]

theorem runSingleSbaPass_over_or_paused_coreInv {g : Game}
    (h : g.over = true ∨ g.sbaPaused = true) (hinv : g.CoreInv) :
    g.runSingleSbaPass.1.CoreInv := by
  rw [runSingleSbaPass_over_or_paused h]
  exact hinv

/-- Assumption-guarantee single-step `CoreInv` preservation for a full CR 704.5
state-based action pass (`runSingleSbaPassWith`), discharging batch entry/close,
Start Your Engines speed updates, player/team losses, game-end detection,
permanent sweep, and post-batch linked-exile flushing. -/
theorem runSingleSbaPassWith_preserves_coreInv {g : Game}
    (flushLinkedExile : Game → Game)
    (runSweep : Game → Array SbaGraveyardMove → Array GameObject →
      Array SbaGraveyardMove → Array SbaGraveyardMove → Array ObjectId →
      Array ObjectId → Array ObjectId → Array (ObjectId × ObjectId) →
      Array (ObjectId × ObjectId) → Array (ObjectId × PlayerId × StateBasedAction) →
      Array (PlayerId × String × Array ObjectId) →
      Array SbaGraveyardMove →
      Bool → Game × (Bool × Bool))
    (hflush : ∀ st : Game, st.CoreInv → (flushLinkedExile st).CoreInv)
    (hsweep : ∀ st victims preBf pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves changed,
      st.CoreInv →
      (runSweep st victims preBf pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves changed).1.CoreInv)
    (hinv : g.CoreInv) :
    (g.runSingleSbaPassWith flushLinkedExile runSweep).1.CoreInv := by
  unfold runSingleSbaPassWith
  have hite : ∀ {c : Prop} [Decidable c] {a b : Game × Bool},
      a.1.CoreInv → b.1.CoreInv → (if c then a else b).1.CoreInv := by
    intro c _ a b ha hb
    by_cases h : c <;> simp only [h, ↓reduceIte]
    · exact ha
    · exact hb
  apply hite hinv
  dsimp only
  apply hflush
  apply withBatchCoreReturn_preserves_coreInv (hinv := hinv)
  intro g0 hg0
  have hs4inv :
      (sbaApplyPlayerLosses
        (sbaApplyStartYourEngines g0.battlefield
          (sbaApplySiegeProtectors g0.battlefield
            (sbaApplySoulbondUnpair g0.battlefield g0 false).1
            (sbaApplySoulbondUnpair g0.battlefield g0 false).2).1
          (sbaApplySiegeProtectors g0.battlefield
            (sbaApplySoulbondUnpair g0.battlefield g0 false).1
            (sbaApplySoulbondUnpair g0.battlefield g0 false).2).2).1
        (sbaApplyStartYourEngines g0.battlefield
          (sbaApplySiegeProtectors g0.battlefield
            (sbaApplySoulbondUnpair g0.battlefield g0 false).1
            (sbaApplySoulbondUnpair g0.battlefield g0 false).2).1
          (sbaApplySiegeProtectors g0.battlefield
            (sbaApplySoulbondUnpair g0.battlefield g0 false).1
            (sbaApplySoulbondUnpair g0.battlefield g0 false).2).2).2).1.CoreInv := by
    have hg0a := sbaApplySoulbondUnpair_preserves_coreInv g0.battlefield false hg0
    have hg0b := sbaApplySiegeProtectors_preserves_coreInv g0.battlefield
      (sbaApplySoulbondUnpair g0.battlefield g0 false).2 hg0a
    have hg1 := sbaApplyStartYourEngines_preserves_coreInv g0.battlefield
      (sbaApplySiegeProtectors g0.battlefield
        (sbaApplySoulbondUnpair g0.battlefield g0 false).1
        (sbaApplySoulbondUnpair g0.battlefield g0 false).2).2 hg0b
    exact sbaApplyPlayerLosses_preserves_coreInv
      (sbaApplyStartYourEngines g0.battlefield
        (sbaApplySiegeProtectors g0.battlefield
          (sbaApplySoulbondUnpair g0.battlefield g0 false).1
          (sbaApplySoulbondUnpair g0.battlefield g0 false).2).1
        (sbaApplySiegeProtectors g0.battlefield
          (sbaApplySoulbondUnpair g0.battlefield g0 false).1
          (sbaApplySoulbondUnpair g0.battlefield g0 false).2).2).2 hg1
  cases g0.pending with
  | chooseReplacement _ _ => exact hg0
  | _ =>
    dsimp only
    generalize
      (sbaApplyPlayerLosses
        (sbaApplyStartYourEngines g0.battlefield
          (sbaApplySiegeProtectors g0.battlefield
            (sbaApplySoulbondUnpair g0.battlefield g0 false).1
            (sbaApplySoulbondUnpair g0.battlefield g0 false).2).1
          (sbaApplySiegeProtectors g0.battlefield
            (sbaApplySoulbondUnpair g0.battlefield g0 false).1
            (sbaApplySoulbondUnpair g0.battlefield g0 false).2).2).1
        (sbaApplyStartYourEngines g0.battlefield
          (sbaApplySiegeProtectors g0.battlefield
            (sbaApplySoulbondUnpair g0.battlefield g0 false).1
            (sbaApplySoulbondUnpair g0.battlefield g0 false).2).1
          (sbaApplySiegeProtectors g0.battlefield
            (sbaApplySoulbondUnpair g0.battlefield g0 false).1
            (sbaApplySoulbondUnpair g0.battlefield g0 false).2).2).2) = s4 at hs4inv ⊢
    cases hfin : s4.1.decideGameIfFinished with
    | some finished =>
      exact decideGameIfFinished_preserves_coreInv hs4inv hfin
    | none =>
      dsimp only
      refine ite_fst_coreInv hs4inv ?_
      exact hsweep _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs4inv

theorem runSingleSbaPassWith_hooks_preserves_coreInv {g : Game}
    (hooks : MovementHooks)
    (runSweep : Game → Array SbaGraveyardMove → Array GameObject →
      Array SbaGraveyardMove → Array SbaGraveyardMove → Array ObjectId →
      Array ObjectId → Array ObjectId → Array (ObjectId × ObjectId) →
      Array (ObjectId × ObjectId) → Array (ObjectId × PlayerId × StateBasedAction) →
      Array (PlayerId × String × Array ObjectId) →
      Array SbaGraveyardMove →
      Bool → Game × (Bool × Bool))
    (hhooks : hooks.PreservesCoreInv)
    (hsweep : ∀ st victims preBf pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves changed,
      st.CoreInv →
      (runSweep st victims preBf pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves changed).1.CoreInv)
    (hinv : g.CoreInv) :
    (g.runSingleSbaPassWith (fun st => hooks.flushQueuedLinkedExile st false) runSweep).1.CoreInv :=
  runSingleSbaPassWith_preserves_coreInv _ runSweep
    (fun st hst => hhooks.2 st false hst) hsweep hinv

end Game
end Mtg.Engine
