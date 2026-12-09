import Mtg.Engine.Game.TriggerMatch.Tasks
import Mtg.Engine.Proofs.StateIndex

/-!
# Shared `Game.CoreInv` Preservation Building Blocks (`Mtg.Engine.Proofs.RulesCoreBase`)

Non-precompiled Tier-B kernel-checked theorem suite depending only on
`Mtg.Engine.GameReplay` (`TriggerMatch.Tasks`) and `Mtg.Engine.Proofs.StateIndex`,
so it elaborates early in parallel with `Mtg.Engine.Game`.

Provides:
- Reusable `Game.CoreInv` building blocks (`setObjectAt_preserves_coreInv`,
  `setPhasedFields_preserves_coreInv`, `updatePhasedOutTracking_preserves_coreInv`,
  `syncBattlefieldControlChanges_preserves_coreInv`, `applyChange_coreInv_of_step`,
  `pushEvent_preserves_coreInv`, `coreInv_of_same_fields`, `coreInv_of_player_field_update`,
  `coreInv_of_players_map`, `coreInv_of_modifyPlayer`, `change_trivial_coreInv`,
  `foldl_preserves_coreInv`).
- `EngineChange` preservation theorems (`change_format_preserves_coreInv`,
  `change_brawl_preserves_coreInv`, `change_pending_preserves_coreInv`,
  `change_pregameRandom_preserves_coreInv`, `change_logMsg_preserves_coreInv`,
  `logMsg_preserves_coreInv`, `change_addPlayer_preserves_coreInv`,
  `change_materializeObject_preserves_coreInv`, `change_consecutivePasses_preserves_coreInv`,
  `change_priority_preserves_coreInv`, `change_popContinuationFrame_preserves_coreInv`,
  `change_waitingTriggers_preserves_coreInv`, `change_logPlayFromExileExpired_preserves_coreInv`,
  `change_clearPfeCheck_preserves_coreInv`, `change_pauseBatch_preserves_coreInv`,
  `change_setPausedBatchCause_preserves_coreInv`, `change_clearPausedBatch_preserves_coreInv`,
  `change_nextEffectId_preserves_coreInv`, `change_pushTask_preserves_coreInv`,
  `change_insertTask_preserves_coreInv`, `change_popTask_preserves_coreInv`,
  `change_setTasks_preserves_coreInv`).
- Task-stack preservation theorems (`chainTask_preserves_coreInv`,
  `chainWork_preserves_coreInv`, `withFreshTaskScope_preserves_coreInv`,
  `appendDepartedManyToTasks_preserves_coreInv`).
-/

namespace Mtg.Engine
namespace Game

theorem setObjectAt_preserves_coreInv {g : Game} {i : Nat} {o : GameObject}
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

theorem setPhasedFields_preserves_coreInv {g : Game} (oid : ObjectId)
    (pIdx? : Option Nat) (pCtrl? : Option PlayerId) (hinv : g.CoreInv) :
    (setPhasedFields g oid pIdx? pCtrl?).CoreInv := by
  unfold setPhasedFields
  split
  · exact setObjectAt_preserves_coreInv _ _ _ hinv
  · exact hinv

theorem updatePhasedOutTracking_preserves_coreInv {g g1 : Game} (c : GameChange)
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

theorem syncBattlefieldControlChanges_preserves_coreInv {g2 : Game} (c : GameChange)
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
        let (sick', cc', echo') :=
          match preBf.find? (·.1 == o'.id) with
          | some (_, preCtrl) =>
            let ctrlChangedNow := preCtrl != postCtrl
            let echoNow :=
              o'.status.echoUnpaid ||
                (ctrlChangedNow && (o'.printed.hasEcho || (g2.evalLayer6Fast o').kw.any (fun | .echo _ => true | _ => false)))
            (o'.status.summoningSick || ctrlChangedNow,
             o'.status.controlChanged || ctrlChangedNow || !applied.isEmpty,
             echoNow)
          | none =>
            let matArrival := nonInitMatId? == some o'.id
            let echoNow :=
              o'.status.echoUnpaid ||
                (matArrival && (o'.printed.hasEcho || (g2.evalLayer6Fast o').kw.any (fun | .echo _ => true | _ => false)))
            (o'.status.summoningSick || matArrival,
             o'.status.controlChanged || !applied.isEmpty,
             echoNow)
        if sick' != o'.status.summoningSick || cc' != o'.status.controlChanged || echo' != o'.status.echoUnpaid then
          match hidx : gOut.findObjectIdx? o'.id with
          | some idx =>
            have hi : idx < gOut.objects.size := gOut.findObjectIdx?_lt o'.id idx hidx
            let cur := gOut.objects[idx]
            gOut.setObjectAt idx
              { cur with status := { cur.status with summoningSick := sick', controlChanged := cc', echoUnpaid := echo' } }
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

theorem applyChange_coreInv_of_step {g : Game} (c : GameChange) (evIdx? : Option Nat)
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

theorem pushEvent_preserves_coreInv {g : Game} (e : GameEvent) (hinv : g.CoreInv) :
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

theorem hasObject_iff_of_eq_objects_index {g1 g2 : Game}
    (ho : g1.objects = g2.objects) (hi : g1.stateIndex = g2.stateIndex) (id : ObjectId) :
    g1.HasObject id ↔ g2.HasObject id :=
  hasObject_iff_of_sameObjIds (congrArg Array.size ho)
    (fun k hk => by
      have heq : ∀ (a b : Array GameObject) (h : a = b) (hk' : k < a.size),
          a[k]'hk' = b[k]'(congrArg Array.size h ▸ hk') := by
        rintro a _ rfl hk'; rfl
      exact congrArg GameObject.id (heq g1.objects g2.objects ho hk))
    (congrArg StateIndex.objCount hi)
    (congrArg StateIndex.objSlots hi)
    (congrArg StateIndex.objOverflow hi)
    id

theorem coreInv_of_same_fields {g g' : Game} (hinv : g.CoreInv)
    (hpl : g'.players = g.players) (ho : g'.objects = g.objects)
    (hi : g'.stateIndex = g.stateIndex) (hev : g'.events = g.events)
    (hno : g'.nextObjectId = g.nextObjectId) (hne : g'.nextEffectId = g.nextEffectId)
    (hae : g'.activeEffects = g.activeEffects) (hst : g'.stack = g.stack)
    (htk : g'.tasks = g.tasks) (hpc : g'.proposalCheckpoints = g.proposalCheckpoints) :
    g'.CoreInv := by
  have hiff : ∀ id, g'.HasObject id ↔ g.HasObject id :=
    fun id => hasObject_iff_of_eq_objects_index ho hi id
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

theorem coreInv_of_player_field_update {g : Game} {i : Nat} {hi : i < g.players.size}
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

theorem coreInv_of_players_map {g : Game} (f : Player → Player) (hinv : g.CoreInv)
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

theorem coreInv_of_modifyPlayer {g : Game} (p : PlayerId) (f : Player → Player)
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

theorem applyEngineEvent_of_ne_materialize (g : Game) (t : Nat) (c : EngineChange)
    (b : Option BatchId) (hne : ∀ obj lp init, c ≠ .materializeObject obj lp init) :
    g.applyEngineEvent (.engine t c b) =
      (g.pushEvent (.engine t c b)).applyChange (.engine c) (some g.events.size) := by
  unfold applyEngineEvent
  split
  · rename_i _ obj lp init _ heq
    injection heq with _ hc _
    exact absurd hc (hne obj lp init)
  · rfl

theorem change_trivial_coreInv {g : Game} {c : EngineChange} (hinv : g.CoreInv)
    (hnotMat : ∀ obj lp b, c ≠ .materializeObject obj lp b)
    (hsame : ∀ (g0 : Game) (evIdx? : Option Nat),
      let g' := g0.applyEngineChange c evIdx?
      g'.players = g0.players ∧ g'.objects = g0.objects ∧ g'.stateIndex = g0.stateIndex ∧
      g'.events = g0.events ∧ g'.nextObjectId = g0.nextObjectId ∧ g'.nextEffectId = g0.nextEffectId ∧
      g'.activeEffects = g0.activeEffects ∧ g'.stack = g0.stack ∧
      g'.tasks = g0.tasks ∧ g'.proposalCheckpoints = g0.proposalCheckpoints) :
    (g.change c).CoreInv := by
  unfold change
  rw [applyEngineEvent_of_ne_materialize g g.turnNumber c none hnotMat]
  apply applyChange_coreInv_of_step
  have h0 := pushEvent_preserves_coreInv (GameEvent.engine g.turnNumber c) hinv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hsame _ _
  exact coreInv_of_same_fields h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

theorem foldl_preserves_coreInv {α : Type} (xs : Array α) (f : Game → α → Game)
    (hstep : ∀ acc x, acc.CoreInv → (f acc x).CoreInv) {g : Game} (hinv : g.CoreInv) :
    (xs.foldl f g).CoreInv := by
  rw [← Array.foldl_toList]
  generalize xs.toList = ls
  induction ls generalizing g with
  | nil => exact hinv
  | cons x rest ih => exact ih (hstep g x hinv)

/-! ### `EngineChange` `CoreInv` Preservation Theorems -/

theorem change_format_preserves_coreInv {g : Game} (fmt : Format) (hinv : g.CoreInv) :
    (g.change (.format fmt)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_brawl_preserves_coreInv {g : Game} (b : Bool) (hinv : g.CoreInv) :
    (g.change (.brawl b)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_pregameRandom_preserves_coreInv {g : Game} (pr : PregameRandom) (hinv : g.CoreInv) :
    (g.change (.pregameRandom pr)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_logMsg_preserves_coreInv {g : Game} (msg : String) (hinv : g.CoreInv) :
    (g.logMsg msg).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem logMsg_preserves_coreInv {g : Game} (msg : String) (hinv : g.CoreInv) :
    (g.logMsg msg).CoreInv :=
  change_logMsg_preserves_coreInv msg hinv

theorem change_pending_preserves_coreInv {g : Game} (p : Pending) (hinv : g.CoreInv) :
    (g.change (.pending p)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_consecutivePasses_preserves_coreInv {g : Game} (n : Nat) (hinv : g.CoreInv) :
    (g.change (.consecutivePasses n)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_priority_preserves_coreInv {g : Game} (p : PlayerId) (hinv : g.CoreInv) :
    (g.change (.priority p)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_popContinuationFrame_preserves_coreInv {g : Game} (hinv : g.CoreInv) :
    (g.change .popContinuationFrame).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_waitingTriggers_preserves_coreInv {g : Game} (wts : Array WaitingTrigger)
    (hinv : g.CoreInv) :
    (g.change (.waitingTriggers wts)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_logPlayFromExileExpired_preserves_coreInv {g : Game} (oid : ObjectId)
    (name : String) (hinv : g.CoreInv) :
    (g.change (.logPlayFromExileExpired oid name)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_clearPfeCheck_preserves_coreInv {g : Game} (ids : Array ObjectId)
    (hinv : g.CoreInv) :
    (g.change (.clearPfeCheck ids)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h) (fun g0 _ => by
    unfold applyEngineChange applyQueueLogPfeChange applyPfeChange
    dsimp only
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_pauseBatch_preserves_coreInv {g : Game} (bid : BatchId)
    (cause : Option EventCause) (startIdx? : Option Nat) (snap? : Option OpenBatchSnapshot)
    (hinv : g.CoreInv) :
    (g.change (.pauseBatch bid cause startIdx? snap?)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_setPausedBatchCause_preserves_coreInv {g : Game} (cause : Option EventCause)
    (hinv : g.CoreInv) :
    (g.change (.setPausedBatchCause cause)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h) (fun g0 _ => by
    unfold applyEngineChange applyTaskOrBatchChange applyBatchOrContChange
    cases g0.currentBatch <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_clearPausedBatch_preserves_coreInv {g : Game} (hinv : g.CoreInv) :
    (g.change .clearPausedBatch).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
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

theorem change_addPlayer_preserves_coreInv {g : Game} (pl : Player)
    (hid : pl.id.idx = g.players.size)
    (hlib : pl.library = #[]) (hhand : pl.hand = #[]) (hgy : pl.graveyard = #[])
    (hinv : g.CoreInv) :
    (g.change (.addPlayer pl)).CoreInv := by
  unfold change
  rw [applyEngineEvent_of_ne_materialize g g.turnNumber (.addPlayer pl) none (fun _ _ _ h => nomatch h)]
  apply applyChange_coreInv_of_step
  have hp := pushEvent_preserves_coreInv (GameEvent.engine g.turnNumber (.addPlayer pl)) hinv
  change ((g.pushEvent (GameEvent.engine g.turnNumber (.addPlayer pl))).applyEngineChange
    (.addPlayer pl) (some g.events.size)).CoreInv
  unfold applyEngineChange applyObjectOrStackChange
  dsimp only
  refine
    { seatsAligned := fun i hi => ?_
      distinctIds := hp.distinctIds
      indexValid := hp.indexValid
      objIdBounds := hp.objIdBounds
      effectIdBounds := hp.effectIdBounds
      ownedZonesIntegrity := fun q hq => ?_
      stackIntegrity := hp.stackIntegrity
      proposalScopePairing := hp.proposalScopePairing }
  · change i < (g.players.push pl).size at hi
    change ((g.players.push pl)[i]'hi).id.idx = i
    simp only [Array.size_push] at hi
    by_cases hlt : i < g.players.size
    · rw [Array.getElem_push_lt hlt]
      exact hp.seatsAligned i hlt
    · have heq : i = g.players.size := by omega
      subst heq
      rw [Array.getElem_push_eq]
      exact hid
  · rcases Array.mem_push.mp hq with hmem | rfl
    · exact hp.ownedZonesIntegrity q hmem
    · simp [hlib, hhand, hgy]

private theorem mem_putObject_objects {g : Game} {obj o : GameObject}
    (ho : o ∈ (g.putObject obj).objects) : o ∈ g.objects ∨ o = obj := by
  unfold putObject at ho
  dsimp only at ho
  split at ho
  · dsimp only at ho
    rcases Array.mem_or_eq_of_mem_set ho with hmem | rfl
    · left; split at hmem <;> exact hmem
    · exact Or.inr rfl
  · dsimp only at ho
    rcases Array.mem_push.mp ho with hmem | rfl
    · left; split at hmem <;> exact hmem
    · exact Or.inr rfl

theorem putObject_unchanged_fields (g : Game) (obj : GameObject) :
    (g.putObject obj).players = g.players ∧
    (g.putObject obj).nextObjectId = g.nextObjectId ∧
    (g.putObject obj).activeEffects = g.activeEffects ∧
    (g.putObject obj).nextEffectId = g.nextEffectId ∧
    (g.putObject obj).stack = g.stack ∧
    (g.putObject obj).tasks = g.tasks ∧
    (g.putObject obj).proposalCheckpoints = g.proposalCheckpoints ∧
    (g.putObject obj).format = g.format := by
  unfold putObject
  let g0 : Game :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  have hg0 :
      g0.players = g.players ∧ g0.nextObjectId = g.nextObjectId ∧
      g0.activeEffects = g.activeEffects ∧ g0.nextEffectId = g.nextEffectId ∧
      g0.stack = g.stack ∧ g0.tasks = g.tasks ∧
      g0.proposalCheckpoints = g.proposalCheckpoints ∧ g0.format = g.format := by
    dsimp only [g0]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  split <;> exact hg0

private theorem modifyPlayer_seatsAligned {g : Game} (p : PlayerId) (f : Player → Player)
    (hfid : ∀ pl, (f pl).id = pl.id) (h : PlayerSeatsAligned g.players) :
    PlayerSeatsAligned (g.modifyPlayer p f).players := by
  unfold modifyPlayer
  split
  · rename_i hp
    intro i hi
    simp only [Array.size_set] at hi
    by_cases heq : i = p.idx
    · subst heq
      rw [Array.getElem_set_self, hfid]
      exact h p.idx hi
    · rw [Array.getElem_set_ne hp hi (Ne.symm heq)]
      exact h i hi
  · exact h

private theorem mem_of_mem_extract_base {α : Type} {xs : Array α} {start stop : Nat} {x : α}
    (h : x ∈ xs.extract start stop) : x ∈ xs := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp h
  rw [Array.getElem_extract]
  exact Array.getElem_mem (by simp only [Array.size_extract] at hi; omega)

private theorem insertIntoZoneList_preserves_coreInv {g : Game} (id : ObjectId) (z : Zone)
    (libPos : Option LibraryPosition) (hhas : g.HasObject id) (hinv : g.CoreInv) :
    (g.insertIntoZoneList id z libPos).CoreInv := by
  have hmod : ∀ (p : PlayerId) (f : Player → Player),
      (∀ pl, (f pl).id = pl.id) →
      (∀ pl, (∀ x ∈ (f pl).library, x ∈ pl.library ∨ x = id) ∧
             (∀ x ∈ (f pl).hand, x ∈ pl.hand ∨ x = id) ∧
             (∀ x ∈ (f pl).graveyard, x ∈ pl.graveyard ∨ x = id)) →
      (g.modifyPlayer p f).CoreInv := by
    intro p f hfid hzones
    refine
      { seatsAligned := modifyPlayer_seatsAligned p f hfid hinv.seatsAligned
        distinctIds := by unfold modifyPlayer; split <;> exact hinv.distinctIds
        indexValid := by unfold modifyPlayer; split <;> exact hinv.indexValid
        objIdBounds := by unfold modifyPlayer; split <;> exact hinv.objIdBounds
        effectIdBounds := by unfold modifyPlayer; split <;> exact hinv.effectIdBounds
        ownedZonesIntegrity := fun pl hpl => ?_
        stackIntegrity := fun se hse => ?_
        proposalScopePairing := by unfold modifyPlayer; split <;> exact hinv.proposalScopePairing }
    · have hiff : ∀ q, (g.modifyPlayer p f).HasObject q ↔ g.HasObject q :=
        fun q => g.modifyPlayer_hasObject_iff p f q
      unfold modifyPlayer at hpl
      split at hpl
      · rename_i hp
        dsimp only at hpl
        rcases Array.mem_or_eq_of_mem_set hpl with hmem | rfl
        · have ⟨h1, h2, h3⟩ := hinv.ownedZonesIntegrity pl hmem
          exact ⟨fun x hx => (hiff x).mpr (h1 x hx),
                 fun x hx => (hiff x).mpr (h2 x hx),
                 fun x hx => (hiff x).mpr (h3 x hx)⟩
        · have ⟨h1, h2, h3⟩ := hinv.ownedZonesIntegrity g.players[p.idx] (Array.getElem_mem hp)
          have ⟨z1, z2, z3⟩ := hzones g.players[p.idx]
          exact ⟨fun x hx => (hiff x).mpr (match z1 x hx with | .inl h => h1 x h | .inr rfl => hhas),
                 fun x hx => (hiff x).mpr (match z2 x hx with | .inl h => h2 x h | .inr rfl => hhas),
                 fun x hx => (hiff x).mpr (match z3 x hx with | .inl h => h3 x h | .inr rfl => hhas)⟩
      · have ⟨h1, h2, h3⟩ := hinv.ownedZonesIntegrity pl hpl
        exact ⟨fun x hx => (hiff x).mpr (h1 x hx),
               fun x hx => (hiff x).mpr (h2 x hx),
               fun x hx => (hiff x).mpr (h3 x hx)⟩
    · have hmem : se ∈ g.stack := by unfold modifyPlayer at hse; split at hse <;> exact hse
      exact (g.modifyPlayer_hasObject_iff p f se.objectId).mpr (hinv.stackIntegrity se hmem)
  cases z with
  | library p =>
    unfold insertIntoZoneList
    dsimp only
    refine hmod p _ (fun _ => rfl) fun pl => ?_
    refine ⟨fun x hx => ?_, fun x hx => Or.inl hx, fun x hx => Or.inl hx⟩
    dsimp only at hx
    cases libPos with
    | none =>
      rcases Array.mem_push.mp hx with hf | rfl
      · exact Or.inl (Array.mem_filter.mp hf).1
      · exact Or.inr rfl
    | some pos =>
      cases pos with
      | top =>
        rcases Array.mem_push.mp hx with hf | rfl
        · exact Or.inl (Array.mem_filter.mp hf).1
        · exact Or.inr rfl
      | shuffledIn =>
        rcases Array.mem_push.mp hx with hf | rfl
        · exact Or.inl (Array.mem_filter.mp hf).1
        · exact Or.inr rfl
      | bottom =>
        rcases Array.mem_append.mp hx with h1 | h2
        · simp only [Array.mem_singleton] at h1; exact Or.inr h1
        · exact Or.inl (Array.mem_filter.mp h2).1
      | fromTop offset =>
        rcases Array.mem_append.mp hx with h1 | h2
        · rcases Array.mem_append.mp h1 with ha | hb
          · exact Or.inl (Array.mem_filter.mp (mem_of_mem_extract_base ha)).1
          · simp only [Array.mem_singleton] at hb; exact Or.inr hb
        · exact Or.inl (Array.mem_filter.mp (mem_of_mem_extract_base h2)).1
  | hand p =>
    unfold insertIntoZoneList
    dsimp only
    refine hmod p _ (fun _ => rfl) fun pl => ?_
    refine ⟨fun x hx => Or.inl hx, fun x hx => ?_, fun x hx => Or.inl hx⟩
    dsimp only at hx
    rcases Array.mem_push.mp hx with hf | rfl
    · exact Or.inl (Array.mem_filter.mp hf).1
    · exact Or.inr rfl
  | graveyard p =>
    unfold insertIntoZoneList
    dsimp only
    refine hmod p _ (fun _ => rfl) fun pl => ?_
    refine ⟨fun x hx => Or.inl hx, fun x hx => Or.inl hx, fun x hx => ?_⟩
    dsimp only at hx
    rcases Array.mem_push.mp hx with hf | rfl
    · exact Or.inl (Array.mem_filter.mp hf).1
    · exact Or.inr rfl
  | battlefield | stack | exile | command | ante | outside _ =>
    exact hinv

theorem change_materializeObject_preserves_coreInv {g : Game} (obj : GameObject)
    (libPos : Option LibraryPosition) (isInitial : Bool) (hinv : g.CoreInv) :
    (g.change (.materializeObject obj libPos isInitial)).CoreInv := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  apply applyChange_coreInv_of_step
  let isInit : Bool := isInitial && (g.findObject? obj.id).isNone
  let g0 : Game := g.pushEvent (GameEvent.engine g.turnNumber (.materializeObject obj libPos isInit))
  have hp : g0.CoreInv := pushEvent_preserves_coreInv _ hinv
  change (g0.applyEngineChange (.materializeObject obj libPos isInit) (some g.events.size)).CoreInv
  unfold applyEngineChange applyObjectOrStackChange
  dsimp only
  unfold applyMaterializeObject
  extract_lets ts defaultCtrl attached chosenX fresh g1 g2
  have hput := putObject_unchanged_fields g0 fresh
  obtain ⟨hpl, hnext, hae, hne, hst, htk, hpc, _⟩ := hput
  have hg2 : g2.CoreInv :=
    { seatsAligned := hpl ▸ hp.seatsAligned
      distinctIds := putObject_preserves_distinctIds fresh hp.indexValid.1 hp.distinctIds
      indexValid := putObject_preserves_indexValid fresh hp.indexValid hp.distinctIds
      objIdBounds := fun o ho => by
        rcases mem_putObject_objects ho with hold | rfl
        · have := hp.objIdBounds o hold
          have hn : g1.nextObjectId = g0.nextObjectId := hnext
          change o.id.raw < max g1.nextObjectId (fresh.id.raw + 1)
          omega
        · change fresh.id.raw < max g1.nextObjectId (fresh.id.raw + 1)
          omega
      effectIdBounds := by
        dsimp only [g2, g1]
        rw [hae, hne]
        exact hp.effectIdBounds
      ownedZonesIntegrity := fun pl hpl' => by
        have ⟨h1, h2, h3⟩ := hp.ownedZonesIntegrity pl (hpl ▸ hpl')
        have hiff : ∀ id, g2.HasObject id ↔ g1.HasObject id :=
          fun id => hasObject_iff_of_eq_objects_index rfl rfl id
        exact ⟨fun id hid => (hiff id).mpr (putObject_hasObject_of_hasObject g0 fresh id (h1 id hid)),
               fun id hid => (hiff id).mpr (putObject_hasObject_of_hasObject g0 fresh id (h2 id hid)),
               fun id hid => (hiff id).mpr (putObject_hasObject_of_hasObject g0 fresh id (h3 id hid))⟩
      stackIntegrity := fun se hse => by
        have hiff := hasObject_iff_of_eq_objects_index (g1 := g2) (g2 := g1) rfl rfl se.objectId
        exact hiff.mpr (putObject_hasObject_of_hasObject g0 fresh se.objectId
          (hp.stackIntegrity se (hst ▸ hse)))
      proposalScopePairing := by
        dsimp only [g2, g1]
        rw [htk, hpc]
        exact hp.proposalScopePairing }
  have hhas : g2.HasObject fresh.id :=
    (hasObject_iff_of_eq_objects_index (g1 := g2) (g2 := g1) rfl rfl fresh.id).mpr
      (putObject_hasObject g0 fresh)
  exact insertIntoZoneList_preserves_coreInv fresh.id fresh.zone libPos hhas hg2

/-! ### Task-Stack `CoreInv` Preservation Theorems -/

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

end Game
end Mtg.Engine
