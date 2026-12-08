import Mtg.Engine.Game.Actions
import Mtg.Engine.Proofs.StateIndex

/-!
# Rules Engine Core, SBA, Trampoline & Action Boundary Contracts (`Mtg.Engine.Proofs.RulesCore`)

Non-precompiled Tier-B kernel-checked theorem suite for Phase 7 covering:
- Reusable `Game.CoreInv` preservation building blocks (`change_trivial_coreInv`,
  task-stack operations, `withFreshTaskScope`, `popEmptyTopContinuationFrames`,
  `popEmptyContinuationFrames`, `appendDepartedManyToTasks`).
- Atomic batch & event preservation (`closeBatch_preserves_coreInv`,
  `flushPendingPfeCheck_preserves_coreInv`, `withBatchCoreReturn_preserves_coreInv`,
  `decideGameIfFinished_preserves_coreInv`, `createEffectWith_noReconcile_preserves_coreInv`,
  `createEffectNoReconcile_preserves_coreInv`).
- Assumption-guarantee callback contracts for `MovementHooks` and `TrampolineDrain`
  (`MovementHooks.PreservesCoreInv`, `TrampolineDrain.PreservesCoreInv`,
  `resumeAfterBecomeCastWith_preserves_coreInv`, `runConcedeTailWith_preserves_coreInv`,
  `normalizePendingLegendChoice_preserves_coreInv`, `runSingleSbaPass_over_or_paused`,
  `runSingleSbaPassWith_preserves_coreInv`).
- Trampoline single-step & fueled multi-step invariants (`trampolineShouldStop_iff`,
  `stepTrampolineOnceWith_preserves_coreInv`, `runTrampolineLoopFuelWith_preserves_coreInv`,
  `stepTrampolineOnceWith_stopped`, `runTrampolineLoopFuelWith_stopped_uncond`,
  `runTrampolineLoopFuelWith_stopped_spec`, `runTrampolineLoopFuel_preserves_coreInv`,
  `runTrampolineLoopFuel_stopped_spec`).
- Public action boundary contracts (`controllingPlayerOf?_stillInGame`,
  `actor_eq_some_iff_decidesFor`, `applyAction_not_over`,
  `applyAction_controlled_actor`, `applyAction_pass_boundary`,
  `applyAction_pass_coreInv`, `apply_not_over`, `apply_pass_boundary`,
  `apply_pass_coreInv`, `applyAction_concede_not_in_game_eq`).
-/

namespace Mtg.Engine

private local instance instLawfulBEqPlayerId : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk i => exact beq_self_eq_true i

namespace Game

/-! ### 1. Core `Game.CoreInv` Preservation Building Blocks -/

private theorem setObjectAt_preserves_coreInv {g : Game} {i : Nat} {o : GameObject}
    (hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone)
    (hinv : g.CoreInv) :
    (g.setObjectAt i o hi hid hzone).CoreInv := by
  refine
    { seatsAligned := hinv.seatsAligned
      distinctIds := setObjectAt_preserves_distinctIds hi hid hzone hinv.distinctIds
      indexValid := setObjectAt_preserves_indexValid hi hid hzone hinv.indexValid
      objIdBounds := fun obj hobj => ?_
      effectIdBounds := hinv.effectIdBounds
      ownedZonesIntegrity := fun pl hpl => ?_
      stackIntegrity := fun se hse => ?_
      proposalScopePairing := hinv.proposalScopePairing }
  · unfold setObjectAt at hobj
    dsimp only at hobj
    rcases Array.mem_or_eq_of_mem_set hobj with hmem | rfl
    · exact hinv.objIdBounds obj hmem
    · rw [← hid]
      exact hinv.objIdBounds g.objects[i] (Array.getElem_mem hi)
  · have ⟨hlib, hhand, hgy⟩ := hinv.ownedZonesIntegrity pl hpl
    exact ⟨fun id hid' => (setObjectAt_hasObject_iff g i o hi hid hzone id).mpr (hlib id hid'),
           fun id hid' => (setObjectAt_hasObject_iff g i o hi hid hzone id).mpr (hhand id hid'),
           fun id hid' => (setObjectAt_hasObject_iff g i o hi hid hzone id).mpr (hgy id hid')⟩
  · exact (setObjectAt_hasObject_iff g i o hi hid hzone se.objectId).mpr
      (hinv.stackIntegrity se hse)

private theorem setPhasedFields_preserves_coreInv {g : Game} (oid : ObjectId)
    (pIdx? : Option Nat) (pCtrl? : Option PlayerId) (hinv : g.CoreInv) :
    (setPhasedFields g oid pIdx? pCtrl?).CoreInv := by
  unfold setPhasedFields
  split
  · exact setObjectAt_preserves_coreInv _ _ _ hinv
  · exact hinv

private theorem updatePhasedOutTracking_preserves_coreInv {g g1 : Game} (c : GameChange)
    (evIdx? : Option Nat) (hinv : g1.CoreInv) :
    (updatePhasedOutTracking g g1 c evIdx?).CoreInv := by
  unfold updatePhasedOutTracking
  split
  · split
    · exact setPhasedFields_preserves_coreInv _ _ _ hinv
    · exact hinv
  · split
    · exact hinv
    · dsimp only; split
      · split
        · exact setPhasedFields_preserves_coreInv _ _ _ hinv
        · exact setPhasedFields_preserves_coreInv _ _ _
            (setPhasedFields_preserves_coreInv _ _ _ hinv)
      · exact setPhasedFields_preserves_coreInv _ _ _
          (setPhasedFields_preserves_coreInv _ _ _ hinv)
  · split
    · exact hinv
    · exact setPhasedFields_preserves_coreInv _ _ _
        (setPhasedFields_preserves_coreInv _ _ _ hinv)
  · split
    · dsimp only; split
      · exact setPhasedFields_preserves_coreInv _ _ _ hinv
      · exact setPhasedFields_preserves_coreInv _ _ _
          (setPhasedFields_preserves_coreInv _ _ _ hinv)
    · split
      · exact setPhasedFields_preserves_coreInv _ _ _ hinv
      · exact hinv
  · exact hinv

private theorem syncBattlefieldControlChanges_preserves_coreInv {g2 : Game} (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) (hinv : g2.CoreInv) :
    (syncBattlefieldControlChanges g2 c preBf).CoreInv := by
  unfold syncBattlefieldControlChanges
  extract_lets nonInitMatId?
  rw [← Array.foldl_toList]
  generalize (g2.zoneObjects .battlefield).toList = xs
  have hfold : ∀ (ls : List GameObject) (acc : Game),
      acc.CoreInv →
      (ls.foldl (fun gOut o' =>
        let (postCtrl, applied) := g2.effectiveControllerWithApplied o'
        let (sick', cc') :=
          match preBf.find? (·.1 == o'.id) with
          | some (_, preCtrl) =>
            let ctrlChangedNow := preCtrl != postCtrl
            (o'.status.summoningSick || ctrlChangedNow,
             o'.status.controlChanged || ctrlChangedNow || !applied.isEmpty)
          | none =>
            let matArrival := nonInitMatId? == some o'.id
            (o'.status.summoningSick || matArrival,
             o'.status.controlChanged || !applied.isEmpty)
        if sick' != o'.status.summoningSick || cc' != o'.status.controlChanged then
          match hidx : gOut.findObjectIdx? o'.id with
          | some idx =>
            have hi : idx < gOut.objects.size := gOut.findObjectIdx?_lt o'.id idx hidx
            let cur := gOut.objects[idx]
            gOut.setObjectAt idx
              { cur with status := { cur.status with summoningSick := sick', controlChanged := cc' } }
              hi rfl rfl
          | none => gOut
        else gOut) acc).CoreInv := by
    intro ls
    induction ls with
    | nil => intro acc h; exact h
    | cons o' rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      cases g2.effectiveControllerWithApplied o' with
      | mk postCtrl applied =>
        dsimp only
        cases preBf.find? (·.1 == o'.id) with
        | some p =>
          dsimp only
          split
          · split
            · exact setObjectAt_preserves_coreInv _ _ _ hacc
            · exact hacc
          · exact hacc
        | none =>
          dsimp only
          split
          · split
            · exact setObjectAt_preserves_coreInv _ _ _ hacc
            · exact hacc
          · exact hacc
  exact hfold xs g2 hinv

private theorem applyChange_coreInv_of_step {g : Game} (c : GameChange) (evIdx? : Option Nat)
    (hstep :
      (match c with
       | .rules r => g.applyRulesEvent r evIdx?
       | .engine e => g.applyEngineChange e evIdx?).CoreInv) :
    (g.applyChange c evIdx?).CoreInv := by
  unfold applyChange
  extract_lets capturedExilePerms? mayAffectLayer2 preBf g1 g1' g2
  have hg1' : g1'.CoreInv := by
    dsimp only [g1']
    cases capturedExilePerms? with
    | none => exact hstep
    | some p =>
      dsimp only
      split
      · exact setObjectAt_preserves_coreInv _ _ _ hstep
      · exact hstep
  have hg2 : g2.CoreInv := updatePhasedOutTracking_preserves_coreInv c evIdx? hg1'
  split
  · exact hg2
  · exact syncBattlefieldControlChanges_preserves_coreInv c preBf hg2

private theorem pushEvent_preserves_coreInv {g : Game} (e : GameEvent) (hinv : g.CoreInv) :
    (g.pushEvent e).CoreInv :=
  { seatsAligned := hinv.seatsAligned
    distinctIds := hinv.distinctIds
    indexValid := pushEvent_preserves_indexValid e hinv.indexValid
    objIdBounds := hinv.objIdBounds
    effectIdBounds := hinv.effectIdBounds
    ownedZonesIntegrity := fun pl hpl =>
      let ⟨h1, h2, h3⟩ := hinv.ownedZonesIntegrity pl hpl
      ⟨fun id h => (g.pushEvent_hasObject_iff e id).mpr (h1 id h),
       fun id h => (g.pushEvent_hasObject_iff e id).mpr (h2 id h),
       fun id h => (g.pushEvent_hasObject_iff e id).mpr (h3 id h)⟩
    stackIntegrity := fun se hse =>
      (g.pushEvent_hasObject_iff e se.objectId).mpr (hinv.stackIntegrity se hse)
    proposalScopePairing := hinv.proposalScopePairing }

private theorem coreInv_of_same_fields {g g' : Game} (hinv : g.CoreInv)
    (hpl : g'.players = g.players) (ho : g'.objects = g.objects)
    (hi : g'.stateIndex = g.stateIndex) (hev : g'.events = g.events)
    (hno : g'.nextObjectId = g.nextObjectId) (hne : g'.nextEffectId = g.nextEffectId)
    (hae : g'.activeEffects = g.activeEffects) (hst : g'.stack = g.stack)
    (htk : g'.tasks = g.tasks) (hpc : g'.proposalCheckpoints = g.proposalCheckpoints) :
    g'.CoreInv := by
  have hget : ∀ (a b : Array GameObject) (hab : a = b) (k : Nat) (hk : k < a.size),
      (a[k]'hk).id = (b[k]'(congrArg Array.size hab ▸ hk)).id := by
    rintro a _ rfl k hk; rfl
  have hiff : ∀ id, g'.HasObject id ↔ g.HasObject id :=
    fun id => hasObject_iff_of_sameObjIds
      (congrArg Array.size ho)
      (hget g'.objects g.objects ho)
      (congrArg StateIndex.objCount hi)
      (congrArg StateIndex.objSlots hi)
      (congrArg StateIndex.objOverflow hi)
      id
  refine
    { seatsAligned := hpl ▸ hinv.seatsAligned
      distinctIds := ho ▸ hinv.distinctIds
      indexValid := by rw [hi, ho, hev]; exact hinv.indexValid
      objIdBounds := by rw [ho, hno]; exact hinv.objIdBounds
      effectIdBounds := by rw [hae, hne]; exact hinv.effectIdBounds
      ownedZonesIntegrity := fun pl hpl' => ?_
      stackIntegrity := fun se hse => ?_
      proposalScopePairing := by rw [htk, hpc]; exact hinv.proposalScopePairing }
  · have hmem : pl ∈ g.players := hpl ▸ hpl'
    have ⟨h1, h2, h3⟩ := hinv.ownedZonesIntegrity pl hmem
    exact ⟨fun id h => (hiff id).mpr (h1 id h),
           fun id h => (hiff id).mpr (h2 id h),
           fun id h => (hiff id).mpr (h3 id h)⟩
  · have hmem : se ∈ g.stack := hst ▸ hse
    exact (hiff se.objectId).mpr (hinv.stackIntegrity se hmem)

private theorem coreInv_of_player_field_update {g : Game} {i : Nat} {hi : i < g.players.size}
    {pl' : Player} (hinv : g.CoreInv)
    (hid : pl'.id = g.players[i].id)
    (hlib : pl'.library = g.players[i].library)
    (hhand : pl'.hand = g.players[i].hand)
    (hgy : pl'.graveyard = g.players[i].graveyard) :
    ({ g with players := g.players.set i pl' hi } : Game).CoreInv := by
  refine
    { seatsAligned := fun j hj => ?_
      distinctIds := hinv.distinctIds
      indexValid := hinv.indexValid
      objIdBounds := hinv.objIdBounds
      effectIdBounds := hinv.effectIdBounds
      ownedZonesIntegrity := fun pl hpl => ?_
      stackIntegrity := hinv.stackIntegrity
      proposalScopePairing := hinv.proposalScopePairing }
  · dsimp only
    by_cases hji : j = i
    · subst hji
      rw [Array.getElem_set_self, hid]
      exact hinv.seatsAligned j hi
    · simp only [Array.getElem_set, Ne.symm hji, ↓reduceIte]
      exact hinv.seatsAligned j (by simpa [Array.size_set] using hj)
  · dsimp only at hpl
    rcases Array.mem_or_eq_of_mem_set hpl with hmem | rfl
    · exact hinv.ownedZonesIntegrity pl hmem
    · rw [hlib, hhand, hgy]
      exact hinv.ownedZonesIntegrity g.players[i] (Array.getElem_mem hi)

private theorem coreInv_of_players_map {g : Game} (f : Player → Player) (hinv : g.CoreInv)
    (hid : ∀ pl, (f pl).id = pl.id)
    (hlib : ∀ pl, (f pl).library = pl.library)
    (hhand : ∀ pl, (f pl).hand = pl.hand)
    (hgy : ∀ pl, (f pl).graveyard = pl.graveyard) :
    ({ g with players := g.players.map f } : Game).CoreInv := by
  refine
    { seatsAligned := fun j hj => ?_
      distinctIds := hinv.distinctIds
      indexValid := hinv.indexValid
      objIdBounds := hinv.objIdBounds
      effectIdBounds := hinv.effectIdBounds
      ownedZonesIntegrity := fun pl hpl => ?_
      stackIntegrity := hinv.stackIntegrity
      proposalScopePairing := hinv.proposalScopePairing }
  · dsimp only at hj ⊢
    rw [Array.getElem_map, hid]
    exact hinv.seatsAligned j (by simpa [Array.size_map] using hj)
  · dsimp only at hpl
    rcases Array.mem_map.mp hpl with ⟨pl0, hmem0, rfl⟩
    rw [hlib, hhand, hgy]
    exact hinv.ownedZonesIntegrity pl0 hmem0

private theorem coreInv_of_modifyPlayer {g : Game} (p : PlayerId) (f : Player → Player)
    (hinv : g.CoreInv)
    (hid : ∀ pl, (f pl).id = pl.id)
    (hlib : ∀ pl, (f pl).library = pl.library)
    (hhand : ∀ pl, (f pl).hand = pl.hand)
    (hgy : ∀ pl, (f pl).graveyard = pl.graveyard) :
    (g.modifyPlayer p f).CoreInv := by
  unfold modifyPlayer
  split
  · exact coreInv_of_player_field_update hinv (hid _) (hlib _) (hhand _) (hgy _)
  · exact hinv

private theorem change_trivial_coreInv {g : Game} {c : EngineChange} (hinv : g.CoreInv)
    (hnotMat : ∀ obj lp b, c ≠ .materializeObject obj lp b)
    (hsame : ∀ (g0 : Game) (evIdx? : Option Nat),
      let g' := g0.applyEngineChange c evIdx?
      g'.players = g0.players ∧ g'.objects = g0.objects ∧ g'.stateIndex = g0.stateIndex ∧
      g'.events = g0.events ∧ g'.nextObjectId = g0.nextObjectId ∧ g'.nextEffectId = g0.nextEffectId ∧
      g'.activeEffects = g0.activeEffects ∧ g'.stack = g0.stack ∧
      g'.tasks = g0.tasks ∧ g'.proposalCheckpoints = g0.proposalCheckpoints) :
    (g.change c).CoreInv := by
  unfold change applyEngineEvent
  split
  · rename_i _ _ obj lp b _ heq
    cases heq
    exact absurd rfl (hnotMat obj lp b)
  · dsimp only
    apply applyChange_coreInv_of_step
    have h0 := pushEvent_preserves_coreInv (GameEvent.engine g.turnNumber c) hinv
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hsame _ _
    exact coreInv_of_same_fields h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

theorem change_logMsg_preserves_coreInv {g : Game} (msg : String) (hinv : g.CoreInv) :
    (g.logMsg msg).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => by cases h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_pending_preserves_coreInv {g : Game} (p : Pending) (hinv : g.CoreInv) :
    (g.change (.pending p)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => by cases h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_consecutivePasses_preserves_coreInv {g : Game} (n : Nat) (hinv : g.CoreInv) :
    (g.change (.consecutivePasses n)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => by cases h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_priority_preserves_coreInv {g : Game} (p : PlayerId) (hinv : g.CoreInv) :
    (g.change (.priority p)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => by cases h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_popContinuationFrame_preserves_coreInv {g : Game} (hinv : g.CoreInv) :
    (g.change .popContinuationFrame).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => by cases h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_waitingTriggers_preserves_coreInv {g : Game} (wts : Array WaitingTrigger)
    (hinv : g.CoreInv) :
    (g.change (.waitingTriggers wts)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => by cases h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_logPlayFromExileExpired_preserves_coreInv {g : Game} (oid : ObjectId)
    (name : String) (hinv : g.CoreInv) :
    (g.change (.logPlayFromExileExpired oid name)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => by cases h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_clearPfeCheck_preserves_coreInv {g : Game} (ids : Array ObjectId)
    (hinv : g.CoreInv) :
    (g.change (.clearPfeCheck ids)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => by cases h) (fun g0 _ => by
    unfold applyEngineChange applyQueueLogPfeChange applyPfeChange
    dsimp only
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_pauseBatch_preserves_coreInv {g : Game} (bid : BatchId)
    (cause : Option EventCause) (startIdx? : Option Nat) (snap? : Option OpenBatchSnapshot)
    (hinv : g.CoreInv) :
    (g.change (.pauseBatch bid cause startIdx? snap?)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => by cases h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_setPausedBatchCause_preserves_coreInv {g : Game} (cause : Option EventCause)
    (hinv : g.CoreInv) :
    (g.change (.setPausedBatchCause cause)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => by cases h) (fun g0 _ => by
    unfold applyEngineChange applyTaskOrBatchChange applyBatchOrContChange
    cases g0.currentBatch <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_clearPausedBatch_preserves_coreInv {g : Game} (hinv : g.CoreInv) :
    (g.change .clearPausedBatch).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => by cases h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_nextEffectId_preserves_coreInv {g : Game} {v : Nat}
    (hle : g.nextEffectId ≤ v) (hinv : g.CoreInv) :
    (g.change (.nextEffectId v)).CoreInv := by
  unfold change applyEngineEvent
  dsimp only
  apply applyChange_coreInv_of_step
  have h0 := pushEvent_preserves_coreInv (GameEvent.engine g.turnNumber (.nextEffectId v)) hinv
  change ({ g.pushEvent (GameEvent.engine g.turnNumber (.nextEffectId v)) with nextEffectId := v } : Game).CoreInv
  exact
    { seatsAligned := h0.seatsAligned
      distinctIds := h0.distinctIds
      indexValid := h0.indexValid
      objIdBounds := h0.objIdBounds
      effectIdBounds := fun e he => Nat.lt_of_lt_of_le (h0.effectIdBounds e he) hle
      ownedZonesIntegrity := h0.ownedZonesIntegrity
      stackIntegrity := h0.stackIntegrity
      proposalScopePairing := h0.proposalScopePairing }

theorem change_pushTask_preserves_coreInv {g : Game} {frame : TaskFrame}
    (hnot : frame.proposalScopeEventsSize? = none) (hinv : g.CoreInv) :
    (g.change (.pushTask frame)).CoreInv := by
  unfold change applyEngineEvent
  dsimp only
  apply applyChange_coreInv_of_step
  let ev := GameEvent.engine g.turnNumber (.pushTask frame)
  have h0 := pushEvent_preserves_coreInv ev hinv
  change ({ g.pushEvent ev with tasks := g.tasks.push frame } : Game).CoreInv
  refine
    { seatsAligned := h0.seatsAligned
      distinctIds := h0.distinctIds
      indexValid := h0.indexValid
      objIdBounds := h0.objIdBounds
      effectIdBounds := h0.effectIdBounds
      ownedZonesIntegrity := h0.ownedZonesIntegrity
      stackIntegrity := h0.stackIntegrity
      proposalScopePairing := ?_ }
  constructor
  · intro f hf evSz hsz
    rcases Array.mem_push.mp hf with hmem | rfl
    · exact h0.proposalScopePairing.1 f hmem evSz hsz
    · rw [hnot] at hsz; cases hsz
  · intro c hc
    obtain ⟨f, hf, hsz⟩ := h0.proposalScopePairing.2 c hc
    exact ⟨f, Array.mem_push.mpr (Or.inl hf), hsz⟩

theorem change_insertTask_preserves_coreInv {g : Game} (idx : Nat) {frame : TaskFrame}
    (hnot : frame.proposalScopeEventsSize? = none) (hinv : g.CoreInv) :
    (g.change (.insertTask idx frame)).CoreInv := by
  unfold change applyEngineEvent
  dsimp only
  apply applyChange_coreInv_of_step
  let ev := GameEvent.engine g.turnNumber (.insertTask idx frame)
  let g0 := g.pushEvent ev
  have h0 : g0.CoreInv := pushEvent_preserves_coreInv ev hinv
  change (applyTaskChange g0 (.insertTask idx frame)).CoreInv
  unfold applyTaskChange
  dsimp only
  refine
    { seatsAligned := h0.seatsAligned
      distinctIds := h0.distinctIds
      indexValid := h0.indexValid
      objIdBounds := h0.objIdBounds
      effectIdBounds := h0.effectIdBounds
      ownedZonesIntegrity := h0.ownedZonesIntegrity
      stackIntegrity := h0.stackIntegrity
      proposalScopePairing := ?_ }
  have hmem_ext : ∀ {a b : Nat} {x : TaskFrame}, x ∈ g0.tasks.extract a b → x ∈ g0.tasks := by
    intro a b x hx
    rw [Array.mem_def, Array.toList_extract] at hx
    rw [Array.mem_def]
    exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
  constructor
  · intro f hf evSz hsz
    rcases Array.mem_append.mp hf with h1 | h2
    · rcases Array.mem_append.mp h1 with h11 | h12
      · exact h0.proposalScopePairing.1 f (hmem_ext h11) evSz hsz
      · simp only [Array.mem_def, List.mem_singleton] at h12
        subst h12
        rw [hnot] at hsz; cases hsz
    · exact h0.proposalScopePairing.1 f (hmem_ext h2) evSz hsz
  · intro c hc
    obtain ⟨f, hf, hsz⟩ := h0.proposalScopePairing.2 c hc
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hf
    refine ⟨g0.tasks[k], ?_, hsz⟩
    let pos := min idx g0.tasks.size
    by_cases hkp : k < pos
    · apply Array.mem_append.mpr; left
      apply Array.mem_append.mpr; left
      rw [Array.mem_iff_getElem]
      have hsz1 : k < (g0.tasks.extract 0 pos).size := by
        rw [Array.size_extract]; omega
      refine ⟨k, hsz1, ?_⟩
      simp [Array.getElem_extract]
    · apply Array.mem_append.mpr; right
      rw [Array.mem_iff_getElem]
      have hsz2 : k - pos < (g0.tasks.extract pos g0.tasks.size).size := by
        rw [Array.size_extract]; omega
      refine ⟨k - pos, hsz2, ?_⟩
      rw [Array.getElem_extract]
      congr 1; omega

theorem chainTask_preserves_coreInv {g : Game} {frame : TaskFrame}
    (hnot : frame.proposalScopeEventsSize? = none) (hinv : g.CoreInv) :
    (g.chainTask frame).CoreInv := by
  unfold chainTask
  extract_lets base
  split
  · exact change_insertTask_preserves_coreInv base hnot hinv
  · exact change_pushTask_preserves_coreInv hnot hinv

theorem chainWork_preserves_coreInv {g : Game} (step : WorkStep) (hinv : g.CoreInv) :
    (g.chainWork step).CoreInv :=
  chainTask_preserves_coreInv rfl hinv

private theorem proposalScopeEventsSize?_none_of_not_isProposalScope {f : TaskFrame}
    (h : f.isProposalScope = false) : f.proposalScopeEventsSize? = none := by
  cases f <;> simp_all [TaskFrame.isProposalScope, TaskFrame.proposalScopeEventsSize?]

theorem change_popTask_preserves_coreInv {g : Game}
    (htop : g.tasks.back?.any TaskFrame.isProposalScope = false) (hinv : g.CoreInv) :
    (g.change .popTask).CoreInv := by
  unfold change applyEngineEvent
  dsimp only
  apply applyChange_coreInv_of_step
  let ev := GameEvent.engine g.turnNumber .popTask
  let g0 := g.pushEvent ev
  have h0 : g0.CoreInv := pushEvent_preserves_coreInv ev hinv
  have htop0 : g0.tasks.back?.any TaskFrame.isProposalScope = false := htop
  change (applyTaskChange g0 .popTask).CoreInv
  unfold applyTaskChange
  dsimp only
  refine
    { seatsAligned := h0.seatsAligned
      distinctIds := h0.distinctIds
      indexValid := h0.indexValid
      objIdBounds := h0.objIdBounds
      effectIdBounds := h0.effectIdBounds
      ownedZonesIntegrity := h0.ownedZonesIntegrity
      stackIntegrity := h0.stackIntegrity
      proposalScopePairing := ?_ }
  have hmem_pop : ∀ f ∈ g0.tasks.pop, f ∈ g0.tasks := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hf
    have hi' : i < g0.tasks.size := by simp [Array.size_pop] at hi; omega
    rw [Array.getElem_pop]
    exact Array.getElem_mem hi'
  constructor
  · intro f hf evSz hsz
    exact h0.proposalScopePairing.1 f (hmem_pop f hf) evSz hsz
  · intro c hc
    obtain ⟨f, hf, hsz⟩ := h0.proposalScopePairing.2 c hc
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hf
    by_cases hlast : i + 1 = g0.tasks.size
    · have hback : g0.tasks.back? = some (g0.tasks[i]'hi) := by
        rw [Array.back?_eq_getElem?]
        have : g0.tasks.size - 1 = i := by omega
        rw [this, Array.getElem?_eq_getElem hi]
      rw [hback] at htop0
      simp only [Option.any_some] at htop0
      have hnone := proposalScopeEventsSize?_none_of_not_isProposalScope htop0
      rw [hnone] at hsz; cases hsz
    · have hiPop : i < g0.tasks.pop.size := by rw [Array.size_pop]; omega
      refine ⟨g0.tasks.pop[i]'hiPop, Array.getElem_mem hiPop, ?_⟩
      simpa [Array.getElem_pop] using hsz

theorem change_setTasks_preserves_coreInv {g : Game} {frames : Array TaskFrame}
    (hsub : ∀ f ∈ frames, ∀ evSz : Nat,
      f.proposalScopeEventsSize? = some evSz →
      ∃ f0 ∈ g.tasks, f0.proposalScopeEventsSize? = some evSz)
    (hinv : g.CoreInv) :
    (g.change (.setTasks frames)).CoreInv := by
  unfold change applyEngineEvent
  dsimp only
  apply applyChange_coreInv_of_step
  let ev := GameEvent.engine g.turnNumber (.setTasks frames)
  let g0 := g.pushEvent ev
  have h0 : g0.CoreInv := pushEvent_preserves_coreInv ev hinv
  change (applyTaskChange g0 (.setTasks frames)).CoreInv
  unfold applyTaskChange
  dsimp only
  refine
    { seatsAligned := h0.seatsAligned
      distinctIds := h0.distinctIds
      indexValid := h0.indexValid
      objIdBounds := h0.objIdBounds
      effectIdBounds := h0.effectIdBounds
      ownedZonesIntegrity := h0.ownedZonesIntegrity
      stackIntegrity := h0.stackIntegrity
      proposalScopePairing := ?_ }
  have hcontains : ∀ evSz : Nat,
      (frames.filterMap TaskFrame.proposalScopeEventsSize?).contains evSz = true ↔
        ∃ f ∈ frames, f.proposalScopeEventsSize? = some evSz := by
    intro evSz
    rw [Array.contains_iff_exists_mem_beq]
    constructor
    · rintro ⟨x, hx, hbeq⟩
      have hxeq : x = evSz := (beq_iff_eq.mp hbeq).symm
      subst hxeq
      rw [Array.mem_def, Array.toList_filterMap, List.mem_filterMap] at hx
      obtain ⟨f, hf, hsz⟩ := hx
      exact ⟨f, Array.mem_def.mpr hf, hsz⟩
    · rintro ⟨f, hf, hsz⟩
      refine ⟨evSz, ?_, beq_self_eq_true evSz⟩
      rw [Array.mem_def, Array.toList_filterMap, List.mem_filterMap]
      exact ⟨f, Array.mem_def.mp hf, hsz⟩
  constructor
  · intro f hf evSz hsz
    obtain ⟨f0, hf0, hsz0⟩ := hsub f hf evSz hsz
    obtain ⟨c, hc, hceq⟩ := h0.proposalScopePairing.1 f0 hf0 evSz hsz0
    refine ⟨c, ?_, hceq⟩
    rw [Array.mem_filter]
    refine ⟨hc, ?_⟩
    rw [hceq]
    exact (hcontains evSz).mpr ⟨f, hf, hsz⟩
  · intro c hc
    rw [Array.mem_filter] at hc
    exact (hcontains c.eventsSize).mp hc.2

theorem withFreshTaskScope_preserves_coreInv {α : Type} {g : Game} (f : Game → Game × α)
    (hinv : g.CoreInv)
    (hf : ∀ g0 : Game, g0.CoreInv → (f g0).1.CoreInv) :
    (g.withFreshTaskScope f).1.CoreInv := by
  unfold withFreshTaskScope
  dsimp only
  have h0 : ({ g with taskInsertBase := some g.tasks.size } : Game).CoreInv :=
    coreInv_of_same_fields hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 : (f { g with taskInsertBase := some g.tasks.size }).1.CoreInv := hf _ h0
  exact coreInv_of_same_fields h1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem popEmptyTopContinuationFramesAux_preserves_coreInv (interpCount : Nat) :
    ∀ (fuel : Nat) (g : Game), g.CoreInv →
      (popEmptyTopContinuationFramesAux interpCount g fuel).CoreInv := by
  intro fuel
  induction fuel with
  | zero => intro g h; exact h
  | succ fuel ih =>
    intro g h
    unfold popEmptyTopContinuationFramesAux
    split
    · exact ih _ (change_popContinuationFrame_preserves_coreInv h)
    · exact h

private theorem popEmptyTopContinuationFramesAux_tasks (interpCount : Nat) :
    ∀ (fuel : Nat) (g : Game),
      (popEmptyTopContinuationFramesAux interpCount g fuel).tasks = g.tasks := by
  intro fuel
  induction fuel with
  | zero => intro g; rfl
  | succ fuel ih =>
    intro g
    unfold popEmptyTopContinuationFramesAux
    split
    · rw [ih]
      rfl
    · rfl

theorem popEmptyTopContinuationFrames_preserves_coreInv {g : Game} (hinv : g.CoreInv) :
    g.popEmptyTopContinuationFrames.CoreInv :=
  popEmptyTopContinuationFramesAux_preserves_coreInv _ _ g hinv

theorem popEmptyTopContinuationFrames_tasks (g : Game) :
    g.popEmptyTopContinuationFrames.tasks = g.tasks :=
  popEmptyTopContinuationFramesAux_tasks _ _ g

private theorem popEmptyContinuationFramesAux_preserves_coreInv :
    ∀ (fuel : Nat) (g : Game), g.CoreInv →
      (popEmptyContinuationFramesAux g fuel).CoreInv := by
  intro fuel
  induction fuel with
  | zero => intro g h; exact h
  | succ fuel ih =>
    intro g h
    unfold popEmptyContinuationFramesAux
    split
    · split
      · split
        · exact ih _ (change_popContinuationFrame_preserves_coreInv h)
        · exact h
      · exact h
    · exact h

theorem popEmptyContinuationFrames_preserves_coreInv {g : Game} (hinv : g.CoreInv) :
    g.popEmptyContinuationFrames.CoreInv :=
  popEmptyContinuationFramesAux_preserves_coreInv _ g hinv

private theorem taskFrame_appendDeparted_proposalScopeEventsSize?
    (p : PlayerId) (f : TaskFrame) :
    (f.appendDeparted p).proposalScopeEventsSize? = f.proposalScopeEventsSize? := by
  cases f with
  | work w =>
    cases w <;> rfl
  | interp _ => rfl
  | proposalScope _ _ _ => rfl
  | sbaFixpoint _ => rfl
  | driver d =>
    cases d <;> rfl

private theorem taskFrame_appendDepartedMany_proposalScopeEventsSize?
    (dep : Array PlayerId) (f : TaskFrame) :
    (TaskFrame.appendDepartedMany dep f).proposalScopeEventsSize? = f.proposalScopeEventsSize? := by
  unfold TaskFrame.appendDepartedMany
  rw [← Array.foldl_toList]
  generalize dep.toList = ps
  induction ps generalizing f with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    rw [ih, taskFrame_appendDeparted_proposalScopeEventsSize?]

theorem appendDepartedManyToTasks_preserves_coreInv {g : Game} (dep : Array PlayerId)
    (hinv : g.CoreInv) :
    (g.appendDepartedManyToTasks dep).CoreInv := by
  unfold appendDepartedManyToTasks
  split
  · exact hinv
  · dsimp only
    split
    · exact hinv
    · apply change_setTasks_preserves_coreInv _ hinv
      intro f hf evSz hsz
      rcases Array.mem_map.mp hf with ⟨f0, hf0, rfl⟩
      rw [taskFrame_appendDepartedMany_proposalScopeEventsSize?] at hsz
      exact ⟨f0, hf0, hsz⟩

/-! ### 2. Atomic Batch, CloseBatch & Rules-Event `CoreInv` Preservation -/

private theorem applyRulesEvent_coreInv_of_trivial {g : Game} {r : RulesEvent}
    (evIdx? : Option Nat) (hinv : g.CoreInv)
    (hsame :
      let g' := g.applyRulesEvent r evIdx?
      g'.players = g.players ∧ g'.objects = g.objects ∧ g'.stateIndex = g.stateIndex ∧
      g'.events = g.events ∧ g'.nextObjectId = g.nextObjectId ∧ g'.nextEffectId = g.nextEffectId ∧
      g'.activeEffects = g.activeEffects ∧ g'.stack = g.stack ∧
      g'.tasks = g.tasks ∧ g'.proposalCheckpoints = g.proposalCheckpoints) :
    (g.applyRulesEvent r evIdx?).CoreInv := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hsame
  exact coreInv_of_same_fields hinv h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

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
    | goaded _ _ | prepared | harnessed | saddled | solved | suspected | monstrous =>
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
    (ctrl : PlayerId) (ab : TriggeredAbility) (origin : BatchId) (hinv : g.CoreInv) :
    (g.recordTriggeredWithOrigin src ctrl ab origin).CoreInv := by
  unfold recordTriggeredWithOrigin
  dsimp only [GameEvent.triggered, GameEvent.withBatch, GameEvent.change]
  apply applyChange_coreInv_of_step
  let ev := (GameEvent.triggered g.turnNumber src ctrl ab origin).withBatch origin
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
    (closeBatchNonCreatureCombat pre batchId acc o).CoreInv := by
  unfold closeBatchNonCreatureCombat
  split
  · exact pushInBatch_preserves_coreInv batchId _ hinv (fun g0 _ hg0 => by
      dsimp only [GameEvent.removedFromCombat, GameEvent.change]
      unfold applyRulesEvent
      exact applyRemovedFromCombat_preserves_coreInv _ hg0)
  · exact hinv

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
  · exact recordTriggeredWithOrigin_preserves_coreInv _ _ _ _ hinv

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

private theorem foldl_preserves_coreInv {α : Type} (xs : Array α) (f : Game → α → Game)
    (hstep : ∀ acc x, acc.CoreInv → (f acc x).CoreInv) {g : Game} (hinv : g.CoreInv) :
    (xs.foldl f g).CoreInv := by
  rw [← Array.foldl_toList]
  generalize xs.toList = ls
  induction ls generalizing g with
  | nil => exact hinv
  | cons x rest ih => exact ih (hstep g x hinv)

theorem closeBatch_preserves_coreInv {g : Game} (pre : GameSnapshot) (batchId : BatchId)
    (batchEvents : Array GameEvent) (hinv : g.CoreInv) :
    (g.closeBatch pre batchId batchEvents).CoreInv := by
  unfold closeBatch
  split
  · exact hinv
  · extract_lets g1 g2 g3 wts
    have hg1 : g1.CoreInv :=
      foldl_preserves_coreInv g.players (closeBatchPlayerDesignations batchId)
        (fun acc pl h => closeBatchPlayerDesignations_preserves_coreInv batchId acc pl h) hinv
    have hg2 : g2.CoreInv :=
      foldl_preserves_coreInv g1.players (closeBatchRingBearer batchId)
        (fun acc pl h => closeBatchRingBearer_preserves_coreInv batchId acc pl h) hg1
    have hg3 : g3.CoreInv :=
      foldl_preserves_coreInv g2.battlefield (closeBatchNonCreatureCombat pre batchId)
        (fun acc o h => closeBatchNonCreatureCombat_preserves_coreInv pre batchId acc o h) hg2
    split
    · exact hg3
    · have htail : ∀ (firedDelayed : Array (PlayerId × DelayedTriggerKind × EventCause)),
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
      | zone z => cases z <;> simp at hnoRewrite ⊢
      | stackObject s => cases s <;> simp at hnoRewrite ⊢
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

theorem decideGameIfFinished_preserves_coreInv {g g' : Game} (hinv : g.CoreInv)
    (h : g.decideGameIfFinished = some g') :
    g'.CoreInv := by
  unfold decideGameIfFinished at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
      exact change_logMsg_preserves_coreInv _ (record_gameEnded_preserves_coreInv _ _ hinv)
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
            exact change_logMsg_preserves_coreInv _ (record_gameEnded_preserves_coreInv _ _ hinv)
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

/-! ### 3. Callback Assumption-Guarantee & SBA Single-Step Contracts -/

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

theorem sbaApplyStartYourEngines_preserves_coreInv {g : Game} (preBf : Array GameObject)
    (changed : Bool) (hinv : g.CoreInv) :
    (sbaApplyStartYourEngines preBf g changed).1.CoreInv := by
  unfold sbaApplyStartYourEngines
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
        · split
          · exact hinv
          · rename_i curPl hfind hnotStill hnotSh hloss lossReason sbaKind hmatch
            have hg1 : (g.record (GameEvent.playerLost g.turnNumber pl.id lossReason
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
      Array (ObjectId × ObjectId) → Array (PlayerId × String × Array ObjectId) →
      Bool → Game × (Bool × Bool))
    (hflush : ∀ st : Game, st.CoreInv → (flushLinkedExile st).CoreInv)
    (hsweep : ∀ st victims preBf pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts legendGroups changed,
      st.CoreInv →
      (runSweep st victims preBf pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts legendGroups changed).1.CoreInv)
    (hinv : g.CoreInv) :
    (g.runSingleSbaPassWith flushLinkedExile runSweep).1.CoreInv := by
  unfold runSingleSbaPassWith
  split
  · exact hinv
  · dsimp only
    apply hflush
    apply withBatchCoreReturn_preserves_coreInv (hinv := hinv)
    intro g0 hg0
    cases g0.pending with
    | chooseReplacement _ _ => exact hg0
    | _ =>
      dsimp only
      have hg1 := sbaApplyStartYourEngines_preserves_coreInv g0.battlefield false hg0
      have hg2 := sbaApplyPlayerLosses_preserves_coreInv
        (sbaApplyStartYourEngines g0.battlefield g0 false).2 hg1
      cases hfin : (sbaApplyPlayerLosses (sbaApplyStartYourEngines g0.battlefield g0 false).1
          (sbaApplyStartYourEngines g0.battlefield g0 false).2).1.decideGameIfFinished with
      | some finished =>
        exact decideGameIfFinished_preserves_coreInv hg2 hfin
      | none =>
        exact hsweep _ _ _ _ _ _ _ _ _ _ _ _ hg2

theorem runSingleSbaPassWith_hooks_preserves_coreInv {g : Game}
    (hooks : MovementHooks)
    (runSweep : Game → Array SbaGraveyardMove → Array GameObject →
      Array SbaGraveyardMove → Array SbaGraveyardMove → Array ObjectId →
      Array ObjectId → Array ObjectId → Array (ObjectId × ObjectId) →
      Array (ObjectId × ObjectId) → Array (PlayerId × String × Array ObjectId) →
      Bool → Game × (Bool × Bool))
    (hhooks : hooks.PreservesCoreInv)
    (hsweep : ∀ st victims preBf pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts legendGroups changed,
      st.CoreInv →
      (runSweep st victims preBf pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts legendGroups changed).1.CoreInv)
    (hinv : g.CoreInv) :
    (g.runSingleSbaPassWith (fun st => hooks.flushQueuedLinkedExile st false) runSweep).1.CoreInv :=
  runSingleSbaPassWith_preserves_coreInv _ runSweep
    (fun st hst => hhooks.2 st false hst) hsweep hinv

/-! ### 4. Trampoline Single-Step & Fueled Multi-Step Contracts -/

private theorem pending_bne_none_iff (p : Pending) :
    (p != .none) = true ↔ p ≠ .none := by
  cases p <;> (constructor <;> intro h <;> first | exact absurd h (by decide) | exact absurd rfl h | intro h0; cases h0 | rfl)

private theorem afterRandom_bne_none_iff (a : AfterRandom) :
    (a != .none) = true ↔ a ≠ .none := by
  cases a <;> (constructor <;> intro h <;> first | exact absurd h (by decide) | exact absurd rfl h | intro h0; cases h0 | rfl)

theorem trampolineShouldStop_iff (g : Game) (stop : Nat) :
    g.trampolineShouldStop stop = true ↔
      g.over = true ∨ g.pending ≠ .none ∨ g.tasks.size ≤ stop ∨
        (g.afterRandom ≠ .none ∧ isRestoreResolveRandom g.tasks.back? = false) ∨
        g.tasks.back?.any TaskFrame.isProposalScope = true := by
  unfold trampolineShouldStop
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    pending_bne_none_iff, afterRandom_bne_none_iff, decide_eq_true_eq, or_assoc]

/-- Single-step `CoreInv` preservation for `stepTrampolineOnceWith`. -/
theorem stepTrampolineOnceWith_preserves_coreInv {g : Game} {drain : TrampolineDrain}
    (hinv : g.CoreInv)
    (hstep : ∀ (st : Game) (frame : TaskFrame),
      st.CoreInv → (st.stepTaskFrameWith drain frame).CoreInv)
    (hfin : ∀ (st : Game), st.CoreInv → st.over = true →
      (st.finalizeOverTrampolineWith drain).CoreInv) :
    (g.stepTrampolineOnceWith drain).1.CoreInv := by
  unfold stepTrampolineOnceWith
  dsimp only
  split
  · rename_i hover
    cases hback : g.tasks.back? with
    | none => exact hfin g hinv hover
    | some frame =>
      cases frame with
      | work w =>
        cases w with
        | continueCheckpointReplay st =>
          dsimp only
          split
          · have htop : g.tasks.back?.any TaskFrame.isProposalScope = false := by
              rw [hback]; rfl
            have hg1 := change_popTask_preserves_coreInv htop hinv
            exact withFreshTaskScope_preserves_coreInv
              (fun g0 => (g0.stepWorkStepWith drain (.continueCheckpointReplay st), ())) hg1
              (fun g0 hg0 => hstep g0 (.work (.continueCheckpointReplay st)) hg0)
          · exact hinv
        | _ => exact hfin g hinv hover
      | _ => exact hfin g hinv hover
  · split
    · exact hinv
    · cases hback : g.tasks.back? with
      | none => exact hinv
      | some frame =>
        cases frame with
        | proposalScope _ _ _ => exact hinv
        | work w =>
          dsimp only
          have hg1 := popEmptyTopContinuationFrames_preserves_coreInv hinv
          have htop : g.popEmptyTopContinuationFrames.tasks.back?.any TaskFrame.isProposalScope = false := by
            rw [popEmptyTopContinuationFrames_tasks, hback]; rfl
          have hg2 := change_popTask_preserves_coreInv htop hg1
          have hg3 := withFreshTaskScope_preserves_coreInv
            (fun g0 => (g0.stepTaskFrameWith drain (.work w), ())) hg2
            (fun g0 hg0 => hstep g0 (.work w) hg0)
          split
          · exact hg3
          · exact appendDepartedManyToTasks_preserves_coreInv _ hg3
        | interp st =>
          dsimp only
          have hg1 := popEmptyTopContinuationFrames_preserves_coreInv hinv
          have htop : g.popEmptyTopContinuationFrames.tasks.back?.any TaskFrame.isProposalScope = false := by
            rw [popEmptyTopContinuationFrames_tasks, hback]; rfl
          have hg2 := change_popTask_preserves_coreInv htop hg1
          have hg3 := withFreshTaskScope_preserves_coreInv
            (fun g0 => (g0.stepTaskFrameWith drain (.interp st), ())) hg2
            (fun g0 hg0 => hstep g0 (.interp st) hg0)
          split
          · exact hg3
          · exact appendDepartedManyToTasks_preserves_coreInv _ hg3
        | sbaFixpoint st =>
          dsimp only
          have hg1 := popEmptyTopContinuationFrames_preserves_coreInv hinv
          have htop : g.popEmptyTopContinuationFrames.tasks.back?.any TaskFrame.isProposalScope = false := by
            rw [popEmptyTopContinuationFrames_tasks, hback]; rfl
          have hg2 := change_popTask_preserves_coreInv htop hg1
          have hg3 := withFreshTaskScope_preserves_coreInv
            (fun g0 => (g0.stepTaskFrameWith drain (.sbaFixpoint st), ())) hg2
            (fun g0 hg0 => hstep g0 (.sbaFixpoint st) hg0)
          split
          · exact hg3
          · exact appendDepartedManyToTasks_preserves_coreInv _ hg3
        | driver d =>
          dsimp only
          have hg1 := popEmptyTopContinuationFrames_preserves_coreInv hinv
          have htop : g.popEmptyTopContinuationFrames.tasks.back?.any TaskFrame.isProposalScope = false := by
            rw [popEmptyTopContinuationFrames_tasks, hback]; rfl
          have hg2 := change_popTask_preserves_coreInv htop hg1
          have hg3 := withFreshTaskScope_preserves_coreInv
            (fun g0 => (g0.stepTaskFrameWith drain (.driver d), ())) hg2
            (fun g0 hg0 => hstep g0 (.driver d) hg0)
          split
          · exact hg3
          · exact appendDepartedManyToTasks_preserves_coreInv _ hg3

/-- Inductive multi-step `CoreInv` preservation for `runTrampolineLoopFuelWith`. -/
theorem runTrampolineLoopFuelWith_preserves_coreInv {drain : TrampolineDrain}
    (hstep : ∀ (st : Game) (frame : TaskFrame),
      st.CoreInv → (st.stepTaskFrameWith drain frame).CoreInv)
    (hfin : ∀ (st : Game), st.CoreInv → st.over = true →
      (st.finalizeOverTrampolineWith drain).CoreInv) :
    ∀ (fuel : Nat) (g : Game), g.CoreInv →
      (g.runTrampolineLoopFuelWith drain fuel).1.CoreInv := by
  intro fuel
  induction fuel with
  | zero => intro g hinv; exact hinv
  | succ fuel ih =>
    intro g hinv
    unfold runTrampolineLoopFuelWith
    have h1 := stepTrampolineOnceWith_preserves_coreInv (drain := drain) hinv hstep hfin
    dsimp only
    split
    · exact h1
    · exact ih _ h1

theorem runTrampolineLoopFuel_preserves_coreInv
    (hstep : ∀ (st : Game) (frame : TaskFrame),
      st.CoreInv → (st.stepTaskFrameWith trampolineDrain frame).CoreInv)
    (hfin : ∀ (st : Game), st.CoreInv → st.over = true →
      (st.finalizeOverTrampolineWith trampolineDrain).CoreInv)
    (fuel : Nat) {g : Game} (hinv : g.CoreInv) :
    (g.runTrampolineLoopFuel fuel).1.CoreInv :=
  runTrampolineLoopFuelWith_preserves_coreInv hstep hfin fuel g hinv

/-- Exact single-step stopping characterization of `stepTrampolineOnceWith`:
whenever `stopped = true`, either `g.over = true` triggered finalization, or
`g' = g` and `g.trampolineShouldStop g.activeStopDepth = true`. -/
theorem stepTrampolineOnceWith_stopped {g g' : Game} {drain : TrampolineDrain}
    (h : g.stepTrampolineOnceWith drain = (g', true)) :
    (g.over = true ∧ g' = g.finalizeOverTrampolineWith drain) ∨
      (g' = g ∧ g.trampolineShouldStop g.activeStopDepth = true) := by
  unfold stepTrampolineOnceWith at h
  dsimp only at h
  split at h
  · rename_i hover
    cases hback : g.tasks.back? with
    | none =>
      simp only [hback, Prod.mk.injEq, and_true] at h
      exact Or.inl ⟨hover, h.symm⟩
    | some frame =>
      cases frame with
      | work w =>
        cases w with
        | continueCheckpointReplay st =>
          simp only [hback] at h
          split at h
          · simp only [Prod.mk.injEq, Bool.false_eq_true, and_false] at h
          · simp only [Prod.mk.injEq, and_true] at h
            exact Or.inr ⟨h.symm, (trampolineShouldStop_iff g g.activeStopDepth).mpr (Or.inl hover)⟩
        | _ =>
          simp only [hback, Prod.mk.injEq, and_true] at h
          exact Or.inl ⟨hover, h.symm⟩
      | _ =>
        simp only [hback, Prod.mk.injEq, and_true] at h
        exact Or.inl ⟨hover, h.symm⟩
  · split at h
    · rename_i hstop
      simp only [Prod.mk.injEq, and_true] at h
      right
      refine ⟨h.symm, ?_⟩
      unfold trampolineShouldStop
      simp only [Bool.or_eq_true] at hstop ⊢
      rcases hstop with (h1 | h2) | h3
      · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inr h3)
    · cases hback : g.tasks.back? with
      | none =>
        simp only [hback, Prod.mk.injEq, and_true] at h
        -- `g.tasks.back? = none` implies `g.tasks.size = 0 ≤ g.activeStopDepth`.
        have hsz : g.tasks.size = 0 := by
          rw [Array.back?_eq_getElem?] at hback
          by_cases hne : g.tasks.size = 0
          · exact hne
          · have hlt : g.tasks.size - 1 < g.tasks.size := by omega
            rw [Array.getElem?_eq_getElem hlt] at hback
            cases hback
        exact Or.inr ⟨h.symm, (trampolineShouldStop_iff g g.activeStopDepth).mpr
          (Or.inr (Or.inr (Or.inl (by omega))))⟩
      | some frame =>
        cases frame with
        | proposalScope _ _ _ =>
          simp only [hback, Prod.mk.injEq, and_true] at h
          exact Or.inr ⟨h.symm, (trampolineShouldStop_iff g g.activeStopDepth).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hback]; rfl)))))⟩
        | work _ | interp _ | sbaFixpoint _ | driver _ =>
          simp only [hback, Prod.mk.injEq, Bool.false_eq_true, and_false] at h

/-- Unconditional stopping post-condition for `runTrampolineLoopFuelWith`
requiring no assumptions on `drain`. -/
theorem runTrampolineLoopFuelWith_stopped_uncond {drain : TrampolineDrain} :
    ∀ (fuel : Nat) (g g' : Game),
      g.runTrampolineLoopFuelWith drain fuel = (g', true) →
      g'.trampolineShouldStop g'.activeStopDepth = true ∨
        ∃ st : Game, st.over = true ∧ g' = st.finalizeOverTrampolineWith drain := by
  intro fuel
  induction fuel with
  | zero =>
    intro g g' h
    simp [runTrampolineLoopFuelWith] at h
  | succ fuel ih =>
    intro g g' h
    unfold runTrampolineLoopFuelWith at h
    cases hstep : g.stepTrampolineOnceWith drain with
    | mk g1 stopped =>
      rw [hstep] at h
      cases stopped with
      | true =>
        simp only [↓reduceIte, Prod.mk.injEq, and_true] at h
        subst h
        rcases stepTrampolineOnceWith_stopped hstep with ⟨hover, heq⟩ | ⟨rfl, hstop⟩
        · exact Or.inr ⟨g, hover, heq⟩
        · exact Or.inl hstop
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact ih g1 g' h

/-- Exact stopping post-condition for `runTrampolineLoopFuelWith` when
`finalizeOverTrampolineWith` preserves `over = true`: terminating before fuel
exhaustion guarantees the exact five-disjunct trampoline stopping predicate. -/
theorem runTrampolineLoopFuelWith_stopped_spec {drain : TrampolineDrain}
    (hfinOver : ∀ st : Game, st.over = true → (st.finalizeOverTrampolineWith drain).over = true)
    (fuel : Nat) {g g' : Game}
    (h : g.runTrampolineLoopFuelWith drain fuel = (g', true)) :
    g'.over = true ∨ g'.pending ≠ .none ∨ g'.tasks.size ≤ g'.activeStopDepth ∨
      (g'.afterRandom ≠ .none ∧ isRestoreResolveRandom g'.tasks.back? = false) ∨
      g'.tasks.back?.any TaskFrame.isProposalScope = true := by
  rcases runTrampolineLoopFuelWith_stopped_uncond fuel g g' h with hstop | ⟨st, hover, rfl⟩
  · exact (trampolineShouldStop_iff g' g'.activeStopDepth).mp hstop
  · exact Or.inl (hfinOver st hover)

theorem runTrampolineLoopFuel_stopped_spec
    (hfinOver : ∀ st : Game, st.over = true →
      (st.finalizeOverTrampolineWith trampolineDrain).over = true)
    (fuel : Nat) {g g' : Game}
    (h : g.runTrampolineLoopFuel fuel = (g', true)) :
    g'.over = true ∨ g'.pending ≠ .none ∨ g'.tasks.size ≤ g'.activeStopDepth ∨
      (g'.afterRandom ≠ .none ∧ isRestoreResolveRandom g'.tasks.back? = false) ∨
      g'.tasks.back?.any TaskFrame.isProposalScope = true :=
  runTrampolineLoopFuelWith_stopped_spec hfinOver fuel h

/-! ### 5. Public Action Boundary Contracts (`Actions.lean`) -/

/-- Any player returned by `controllingPlayerOf?` is still in the game (CR 724.5). -/
theorem controllingPlayerOf?_stillInGame {g : Game} {whose ctrl : PlayerId}
    (h : g.controllingPlayerOf? whose = some ctrl) :
    g.stillInGame ctrl = true := by
  unfold controllingPlayerOf? at h
  rw [← Array.foldl_toList] at h
  generalize g.activeEffects.toList = ls at h
  have hfold : ∀ (es : List (EffectId × ContinuousEffectSpec)) (acc : Option PlayerId),
      (∀ q, acc = some q → g.stillInGame q = true) →
      (es.foldl (fun acc (eid, s) =>
        match s with
        | .playerRule you (.controlsPlayer them onNextTurn) d =>
          let inWindow := !onNextTurn || (g.hasTurnBegunSince eid them && !g.hasTurnAfterBegunSince eid them)
          if g.durationActive d && inWindow &&
              you.idx < g.players.size && g.stillInGame you &&
              (them == whose || g.areTeammates them whose) then
            some you
          else acc
        | _ => acc) acc) = some ctrl →
      g.stillInGame ctrl = true := by
    intro es
    induction es with
    | nil => intro acc hacc heq; exact hacc ctrl heq
    | cons entry rest ih =>
      intro acc hacc heq
      simp only [List.foldl_cons] at heq
      apply ih _ _ heq
      intro q hq
      cases entry with
      | mk eid s =>
        cases s with
        | playerRule you pr d =>
          cases pr with
          | controlsPlayer them onNextTurn =>
            dsimp only at hq
            split at hq
            · rename_i hcond
              cases hq
              simp only [Bool.and_eq_true] at hcond
              exact hcond.1.2
            · exact hacc q hq
          | _ => exact hacc q hq
        | _ => exact hacc q hq
  exact hfold ls none (fun _ h => by cases h) h

/-- When `g.rawActor = some whose`, `g.actor = some caller` holds iff
`g.decidesFor caller whose = true` (CR 724.5). -/
theorem actor_eq_some_iff_decidesFor {g : Game} {whose caller : PlayerId}
    (hraw : g.rawActor = some whose) :
    g.actor = some caller ↔ g.decidesFor caller whose = true := by
  unfold actor decidesFor
  rw [hraw]
  dsimp only [Option.map_some]
  cases hctrl : g.controllingPlayerOf? whose with
  | none =>
    simp only [Option.some.injEq]
    constructor
    · intro h; subst h; exact beq_self_eq_true _
    · intro h; exact (beq_iff_eq.mp h).symm
  | some ctrl =>
    have hstill : g.stillInGame ctrl = true := controllingPlayerOf?_stillInGame hctrl
    simp only [hstill, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    constructor
    · intro h; subst h; exact beq_self_eq_true _
    · intro h; exact (beq_iff_eq.mp h).symm

/-- Actions that bypass normal priority/game-over routing (concession under
CR 104.3a / 724.5b, and external RNG supply actions). -/
def isDirectBypassAction : Action → Bool
  | .concede | .supplyOrder _ | .supplyIndex _ => true
  | _ => false

/-- Every non-bypass action accepted by `Game.applyAction` requires `!g.over`. -/
theorem applyAction_not_over {g g' : Game} {caller : PlayerId} {action : Action}
    (hnb : isDirectBypassAction action = false)
    (hok : g.applyAction caller action = .ok g') :
    g.over = false := by
  cases hover : g.over with
  | false => rfl
  | true =>
    exfalso
    cases action <;> simp only [isDirectBypassAction, Bool.true_eq_false] at hnb
    all_goals
      unfold applyAction at hok
      simp [hover, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok

/-- When `g.rawActor = some whose` is controlled by another player under CR 724.5,
any non-bypass action accepted by `Game.applyAction` requires `!g.over` and
`g.actor = some caller`. -/
theorem applyAction_controlled_actor {g g' : Game} {caller whose ctrl : PlayerId}
    {action : Action}
    (hnb : isDirectBypassAction action = false)
    (hraw : g.rawActor = some whose)
    (hctrl : g.controllingPlayerOf? whose = some ctrl)
    (hok : g.applyAction caller action = .ok g') :
    g.over = false ∧ g.actor = some caller := by
  have hnotover : g.over = false := applyAction_not_over hnb hok
  refine ⟨hnotover, ?_⟩
  rw [actor_eq_some_iff_decidesFor hraw]
  cases hdec : g.decidesFor caller whose with
  | true => rfl
  | false =>
    exfalso
    cases action <;> simp only [isDirectBypassAction, Bool.true_eq_false] at hnb
    all_goals
      unfold applyAction at hok
      simp [hnotover, hraw, hdec, hctrl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok

/-- Exact boundary post-condition for `Game.applyAction caller .pass`:
if `.pass` succeeds, then the game is not over, no prompt is pending, players
receive priority, and `g.actor = some caller` (accounting for CR 724.5 control). -/
theorem applyAction_pass_boundary {g g' : Game} {caller : PlayerId}
    (hok : g.applyAction caller .pass = .ok g') :
    g.over = false ∧ g.pending = .none ∧ g.playersReceivePriority = true ∧
      g.actor = some caller := by
  have hnotover : g.over = false := applyAction_not_over rfl hok
  unfold applyAction at hok
  simp only [hnotover, Bool.false_eq_true, ↓reduceIte] at hok
  have hpass_ok : ∀ {p : PlayerId}, applyActionFor g p .pass = .ok g' →
      g.pending = .none ∧ g.playersReceivePriority = true ∧ g.priority = p := by
    intro p hp
    unfold applyActionFor pass at hp
    simp only [hnotover, Bool.false_eq_true, ↓reduceIte] at hp
    cases hpend : g.pending with
    | none =>
      have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
      simp only [hpne, Bool.false_eq_true, ↓reduceIte] at hp
      cases hpr : g.playersReceivePriority with
      | false => simp [hpr, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hp
      | true =>
        simp only [hpr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
        cases hpri : (g.priority != p) with
        | true => simp [hpri, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hp
        | false =>
          have hpeq : g.priority = p := by
            simp only [bne, Bool.not_eq_false', beq_iff_eq] at hpri
            exact hpri
          exact ⟨rfl, rfl, hpeq⟩
    | _ =>
      have hne : (g.pending != .none) = true := by rw [hpend]; rfl
      simp [hne, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hp
  cases hraw : g.rawActor with
  | none =>
    simp only [hraw, bind, Except.bind, pure, Except.pure] at hok
    obtain ⟨hpend, hpr, _⟩ := hpass_ok hok
    exfalso
    unfold rawActor at hraw
    simp [hnotover, hpend, hpr] at hraw
  | some whose =>
    simp only [hraw] at hok
    cases hdec : g.decidesFor caller whose with
    | true =>
      simp only [hdec, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hok
      obtain ⟨hpend, hpr, _⟩ := hpass_ok hok
      exact ⟨hnotover, hpend, hpr, (actor_eq_some_iff_decidesFor hraw).mpr hdec⟩
    | false =>
      simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hok
      cases hctrl : g.controllingPlayerOf? whose with
      | some ctrl =>
        simp [hctrl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
      | none =>
        simp only [hctrl, bind, Except.bind, pure, Except.pure] at hok
        obtain ⟨hpend, hpr, hpri⟩ := hpass_ok hok
        exfalso
        have hwhose : whose = g.priority := by
          unfold rawActor at hraw
          simp [hnotover, hpend, hpr] at hraw
          exact hraw.symm
        subst hwhose
        subst hpri
        unfold decidesFor at hdec
        rw [hctrl] at hdec
        simp at hdec

private theorem applyActionFor_pass_eq_of_lt {g g' : Game} {p : PlayerId}
    (hnotover : g.over = false) (hpend : g.pending = .none)
    (hpr : g.playersReceivePriority = true)
    (hlt : g.consecutivePasses + 1 < g.livingPlayers.size)
    (hp : applyActionFor g p .pass = .ok g') :
    ∃ nextP : PlayerId,
      g' = ((g.logMsg s!"{g.playerName p} passes priority").change
        (.consecutivePasses (g.consecutivePasses + 1))).change (.priority nextP) := by
  unfold applyActionFor pass at hp
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  simp only [hnotover, hpne, hpr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
  cases hpri : (g.priority != p) with
  | true =>
    simp [hpri, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hp
  | false =>
    simp only [hpri, Bool.false_eq_true, ↓reduceIte] at hp
    have hge : ¬(g.consecutivePasses + 1 ≥ g.livingPlayers.size) := Nat.not_le.mpr hlt
    have hcp1 : (g.logMsg s!"{g.playerName p} passes priority").consecutivePasses = g.consecutivePasses := rfl
    have hcp2 : ((g.logMsg s!"{g.playerName p} passes priority").change
        (.consecutivePasses (g.consecutivePasses + 1))).consecutivePasses = g.consecutivePasses + 1 := rfl
    have hlp2 : ((g.logMsg s!"{g.playerName p} passes priority").change
        (.consecutivePasses (g.consecutivePasses + 1))).livingPlayers = g.livingPlayers := rfl
    rw [hcp1] at hp
    rw [hcp2, hlp2] at hp
    simp only [hge, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hp
    exact ⟨_, hp.symm⟩

/-- Non-resolving priority pass preserves `Game.CoreInv` across `Game.applyAction`. -/
theorem applyAction_pass_coreInv {g g' : Game} {caller : PlayerId}
    (hinv : g.CoreInv)
    (hlt : g.consecutivePasses + 1 < g.livingPlayers.size)
    (hok : g.applyAction caller .pass = .ok g') :
    g'.CoreInv := by
  have ⟨hnotover, hpend, hpr, _⟩ := applyAction_pass_boundary hok
  have hraw : g.rawActor = some g.priority := by
    unfold rawActor; simp [hnotover, hpend, hpr]
  unfold applyAction at hok
  simp only [hnotover, Bool.false_eq_true, ↓reduceIte, hraw] at hok
  have hstep : ∀ p : PlayerId, applyActionFor g p .pass = .ok g' → g'.CoreInv := by
    intro p hp
    obtain ⟨nextP, hdef⟩ := applyActionFor_pass_eq_of_lt hnotover hpend hpr hlt hp
    rw [hdef]
    exact change_priority_preserves_coreInv nextP
      (change_consecutivePasses_preserves_coreInv _ (change_logMsg_preserves_coreInv _ hinv))
  split at hok
  · simp only [bind, Except.bind, pure, Except.pure] at hok
    exact hstep g.priority hok
  · cases hctrl : g.controllingPlayerOf? g.priority with
    | some ctrl =>
      simp [hctrl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
    | none =>
      simp only [hctrl, bind, Except.bind, pure, Except.pure] at hok
      exact hstep caller hok

/-- Every non-bypass action accepted by `Game.apply` requires `!g.over`. -/
theorem apply_not_over {g g' : Game} {caller : PlayerId} {action : Action}
    (hnb : isDirectBypassAction action = false)
    (hok : g.apply caller action = .ok g') :
    g.over = false := by
  unfold apply at hok
  cases ha : g.applyAction caller action with
  | error e => simp [ha, bind, Except.bind] at hok
  | ok g1 => exact applyAction_not_over hnb ha

/-- Boundary post-condition lifted onto `Game.apply caller .pass`. -/
theorem apply_pass_boundary {g g' : Game} {caller : PlayerId}
    (hok : g.apply caller .pass = .ok g') :
    g.over = false ∧ g.pending = .none ∧ g.playersReceivePriority = true ∧
      g.actor = some caller := by
  unfold apply at hok
  cases ha : g.applyAction caller .pass with
  | error e => simp [ha, bind, Except.bind] at hok
  | ok g1 => exact applyAction_pass_boundary ha

/-- Full `Game.apply` `CoreInv` preservation for a non-resolving priority pass
when the task stack is empty. -/
theorem apply_pass_coreInv {g g' : Game} {caller : PlayerId}
    (hinv : g.CoreInv)
    (hlt : g.consecutivePasses + 1 < g.livingPlayers.size)
    (htasks : g.tasks.isEmpty = true)
    (hok : g.apply caller .pass = .ok g') :
    g'.CoreInv := by
  unfold apply at hok
  cases ha : g.applyAction caller .pass with
  | error e => simp [ha, bind, Except.bind] at hok
  | ok g1 =>
    simp only [ha, bind, Except.bind] at hok
    have hg1_inv : g1.CoreInv := applyAction_pass_coreInv hinv hlt ha
    have ⟨hnotover, hpend, hpr, _⟩ := applyAction_pass_boundary ha
    have hraw : g.rawActor = some g.priority := by
      unfold rawActor; simp [hnotover, hpend, hpr]
    have hg1_eq : ∃ (p nextP : PlayerId),
        g1 = ((g.logMsg s!"{g.playerName p} passes priority").change
          (.consecutivePasses (g.consecutivePasses + 1))).change (.priority nextP) := by
      unfold applyAction at ha
      simp only [hnotover, Bool.false_eq_true, ↓reduceIte, hraw] at ha
      split at ha
      · simp only [bind, Except.bind, pure, Except.pure] at ha
        obtain ⟨nextP, hdef⟩ := applyActionFor_pass_eq_of_lt hnotover hpend hpr hlt ha
        exact ⟨g.priority, nextP, hdef⟩
      · cases hctrl : g.controllingPlayerOf? g.priority with
        | some ctrl =>
          simp [hctrl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ha
        | none =>
          simp only [hctrl, bind, Except.bind, pure, Except.pure] at ha
          obtain ⟨nextP, hdef⟩ := applyActionFor_pass_eq_of_lt hnotover hpend hpr hlt ha
          exact ⟨caller, nextP, hdef⟩
    obtain ⟨p, nextP, hg1_def⟩ := hg1_eq
    have hg1_tasks : g1.tasks.isEmpty = true := by rw [hg1_def]; exact htasks
    have hg1_wt : g1.waitingTriggers.size = g.waitingTriggers.size := by rw [hg1_def]; rfl
    simp only [hg1_tasks, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, hg1_wt, Nat.lt_irrefl, decide_false, pure, Except.pure, Except.ok.injEq] at hok
    subst hok
    exact hg1_inv

/-- Conceding when already out of the game is a pure no-op preserving `Game.CoreInv`. -/
theorem applyAction_concede_not_in_game_eq {g : Game} {p : PlayerId}
    (hout : g.stillInGame p = false) :
    g.applyAction p .concede = .ok g := by
  unfold applyAction concede
  simp [hout, pure, Except.pure]

end Game
end Mtg.Engine
