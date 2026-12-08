import Mtg.Engine.Game.Start
import Mtg.Engine.Game.ProposalReversal.Remap
import Mtg.Engine.Proofs.Deck
import Mtg.Engine.Proofs.ReducersReplay

/-!
# Start, Allocation & Proposal-Remap Formal Contracts (`Mtg.Engine.Proofs.RulesStartAlloc`)

Non-precompiled Tier-B kernel-checked theorem suite for Phase 7 covering:
- `Game.Allocation`: `allocObject_preserves_coreInv`, `allocObject_players_size`
- `Start`: `materializeSeat_players_size`, `materializeSeat_preserves_coreInv`,
  `materializeAllSeats_ok_inv`, `startWithRng_ok_decks_valid`,
  `startWithRng_norandom_ok_coreInv`
- `Game.ProposalReversal.Remap`: `resolveProposalRevId_empty`,
  `resolveProposalEffId_empty`, and identity-preservation theorems
  (`remapProposalGameObj_id`, `remapProposalEffSpec_id`, and all supporting
  `remapProposal*_id` lemmas).
-/

namespace Mtg.Engine

/-! ### 1. `CoreInv` Preservation Helpers for `Allocation` & `Start` -/

namespace Game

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

private theorem hasObject_iff_of_eq_objects_index {g1 g2 : Game}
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

private theorem applyEngineEvent_of_ne_materialize (g : Game) (t : Nat) (c : EngineChange)
    (b : Option BatchId) (hne : ∀ obj lp init, c ≠ .materializeObject obj lp init) :
    g.applyEngineEvent (.engine t c b) =
      (g.pushEvent (.engine t c b)).applyChange (.engine c) (some g.events.size) := by
  unfold applyEngineEvent
  split
  · rename_i _ obj lp init _ heq
    injection heq with _ hc _
    exact absurd hc (hne obj lp init)
  · rfl

private theorem applyEngineChange_trivial_coreInv {g : Game} {c : EngineChange}
    (evIdx? : Option Nat) (hinv : g.CoreInv)
    (hsame :
      let g' := g.applyEngineChange c evIdx?
      g'.players = g.players ∧ g'.objects = g.objects ∧ g'.stateIndex = g.stateIndex ∧
      g'.events = g.events ∧ g'.nextObjectId = g.nextObjectId ∧ g'.nextEffectId = g.nextEffectId ∧
      g'.activeEffects = g.activeEffects ∧ g'.stack = g.stack ∧
      g'.tasks = g.tasks ∧ g'.proposalCheckpoints = g.proposalCheckpoints) :
    (g.applyEngineChange c evIdx?).CoreInv := by
  obtain ⟨hpl, ho, hi, hev, hno, hne, hae, hst, htk, hpc⟩ := hsame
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
    have hiff : ∀ id, (g.applyEngineChange c evIdx?).HasObject id ↔ g.HasObject id :=
      fun id => hasObject_iff_of_eq_objects_index ho hi id
    exact ⟨fun id h => (hiff id).mpr (h1 id h),
           fun id h => (hiff id).mpr (h2 id h),
           fun id h => (hiff id).mpr (h3 id h)⟩
  · have hmem : se ∈ g.stack := hst ▸ hse
    exact (hasObject_iff_of_eq_objects_index ho hi se.objectId).mpr (hinv.stackIntegrity se hmem)

private theorem change_trivial_coreInv {g : Game} {c : EngineChange} (hinv : g.CoreInv)
    (hne : ∀ obj lp init, c ≠ .materializeObject obj lp init)
    (hsame : ∀ (g0 : Game) (evIdx? : Option Nat),
      let g' := g0.applyEngineChange c evIdx?
      g'.players = g0.players ∧ g'.objects = g0.objects ∧ g'.stateIndex = g0.stateIndex ∧
      g'.events = g0.events ∧ g'.nextObjectId = g0.nextObjectId ∧ g'.nextEffectId = g0.nextEffectId ∧
      g'.activeEffects = g0.activeEffects ∧ g'.stack = g0.stack ∧
      g'.tasks = g0.tasks ∧ g'.proposalCheckpoints = g0.proposalCheckpoints) :
    (g.change c).CoreInv := by
  unfold change
  rw [applyEngineEvent_of_ne_materialize g g.turnNumber c none hne]
  apply applyChange_coreInv_of_step
  exact applyEngineChange_trivial_coreInv _ (pushEvent_preserves_coreInv _ hinv) (hsame _ _)

theorem change_format_preserves_coreInv {g : Game} (fmt : Format) (hinv : g.CoreInv) :
    (g.change (.format fmt)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_brawl_preserves_coreInv {g : Game} (b : Bool) (hinv : g.CoreInv) :
    (g.change (.brawl b)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_pending_preserves_coreInv {g : Game} (pend : Pending) (hinv : g.CoreInv) :
    (g.change (.pending pend)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem change_pregameRandom_preserves_coreInv {g : Game} (pr : PregameRandom) (hinv : g.CoreInv) :
    (g.change (.pregameRandom pr)).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem logMsg_preserves_coreInv {g : Game} (msg : String) (hinv : g.CoreInv) :
    (g.logMsg msg).CoreInv :=
  change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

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

private theorem putObject_unchanged_fields (g : Game) (obj : GameObject) :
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

private theorem mem_of_mem_extract {α : Type} {xs : Array α} {start stop : Nat} {x : α}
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
          · exact Or.inl (Array.mem_filter.mp (mem_of_mem_extract ha)).1
          · simp only [Array.mem_singleton] at hb; exact Or.inr hb
        · exact Or.inl (Array.mem_filter.mp (mem_of_mem_extract h2)).1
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

theorem allocObject_preserves_coreInv {g : Game} (printed : CardDef) (owner : PlayerId)
    (zone : Zone) (controller : Option PlayerId := none) (status : Status := {})
    (abilityEffect : Option Effect := none)
    (triggeredAbility : Option TriggeredAbility := none)
    (sourceId : Option ObjectId := none)
    (attachedTo : Option ObjectId := none)
    (adventurerCard : Option CardDef := none)
    (isCommander : Bool := false)
    (hinv : g.CoreInv) :
    (g.allocObject printed owner zone controller status abilityEffect
      triggeredAbility sourceId attachedTo adventurerCard isCommander).1.CoreInv := by
  unfold allocObject
  dsimp only
  exact change_materializeObject_preserves_coreInv _ none true hinv

theorem allocObject_players_size (g : Game) (printed : CardDef) (owner : PlayerId)
    (zone : Zone) (controller : Option PlayerId := none) (status : Status := {})
    (abilityEffect : Option Effect := none)
    (triggeredAbility : Option TriggeredAbility := none)
    (sourceId : Option ObjectId := none)
    (attachedTo : Option ObjectId := none)
    (adventurerCard : Option CardDef := none)
    (isCommander : Bool := false) :
    (g.allocObject printed owner zone controller status abilityEffect
      triggeredAbility sourceId attachedTo adventurerCard isCommander).1.players.size =
      g.players.size := by
  unfold allocObject change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_players_size_eq_step]
  unfold applyEngineChange applyObjectOrStackChange applyMaterializeObject
  dsimp only
  have hins : ∀ (st : Game) (id : ObjectId) (z : Zone),
      (st.insertIntoZoneList id z none).players.size = st.players.size := by
    intro st id z
    cases z with
    | library p | hand p | graveyard p =>
      unfold insertIntoZoneList; dsimp only; unfold modifyPlayer; split <;> simp
    | battlefield | stack | exile | command | ante | outside _ => rfl
  rw [hins]
  exact congrArg Array.size (putObject_unchanged_fields _ _).1

private theorem change_players_size_trivial (g : Game) (c : EngineChange)
    (hne : ∀ obj lp init, c ≠ .materializeObject obj lp init)
    (h : ∀ (g0 : Game) (evIdx? : Option Nat), (g0.applyEngineChange c evIdx?).players.size = g0.players.size) :
    (g.change c).players.size = g.players.size := by
  unfold change
  rw [applyEngineEvent_of_ne_materialize g g.turnNumber c none hne, applyChange_players_size_eq_step]
  exact h _ _

private theorem change_format_players_size (g : Game) (fmt : Format) :
    (g.change (.format fmt)).players.size = g.players.size :=
  change_players_size_trivial g (.format fmt) (fun _ _ _ h => nomatch h) (fun _ _ => rfl)

private theorem change_brawl_players_size (g : Game) (b : Bool) :
    (g.change (.brawl b)).players.size = g.players.size :=
  change_players_size_trivial g (.brawl b) (fun _ _ _ h => nomatch h) (fun _ _ => rfl)

private theorem change_pending_players_size (g : Game) (p : Pending) :
    (g.change (.pending p)).players.size = g.players.size :=
  change_players_size_trivial g (.pending p) (fun _ _ _ h => nomatch h) (fun _ _ => rfl)

private theorem change_pregameRandom_players_size (g : Game) (pr : PregameRandom) :
    (g.change (.pregameRandom pr)).players.size = g.players.size :=
  change_players_size_trivial g (.pregameRandom pr) (fun _ _ _ h => nomatch h) (fun _ _ => rfl)

private theorem logMsg_players_size (g : Game) (msg : String) :
    (g.logMsg msg).players.size = g.players.size :=
  change_players_size_trivial g (.logMsg msg) (fun _ _ _ h => nomatch h) (fun _ _ => rfl)

private theorem setPhasedFields_format (st : Game) (oid : ObjectId)
    (p1 : Option Nat) (p2 : Option PlayerId) :
    (setPhasedFields st oid p1 p2).format = st.format := by
  unfold setPhasedFields; split <;> rfl

private theorem updatePhasedOutTracking_format (g0 g1 : Game) (c : GameChange) (ev : Option Nat) :
    (updatePhasedOutTracking g0 g1 c ev).format = g1.format := by
  unfold updatePhasedOutTracking
  split
  · split
    · dsimp only; exact setPhasedFields_format ..
    · rfl
  · split
    · rfl
    · dsimp only; split
      · split
        · exact setPhasedFields_format ..
        · rw [setPhasedFields_format, setPhasedFields_format]
      · rw [setPhasedFields_format, setPhasedFields_format]
  · split
    · rfl
    · dsimp only; rw [setPhasedFields_format, setPhasedFields_format]
  · split
    · dsimp only; split
      · exact setPhasedFields_format ..
      · rw [setPhasedFields_format, setPhasedFields_format]
    · split
      · exact setPhasedFields_format ..
      · rfl
  · rfl

private theorem syncBattlefieldControlChanges_format (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) :
    (syncBattlefieldControlChanges g2 c preBf).format = g2.format := by
  unfold syncBattlefieldControlChanges
  extract_lets nonInitMatId?
  rw [← Array.foldl_toList]
  generalize (g2.zoneObjects .battlefield).toList = xs
  have hfold : ∀ (ls : List GameObject) (acc : Game),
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
        else gOut) acc).format = acc.format := by
    intro ls; induction ls with
    | nil => intro acc; rfl
    | cons o' rest ih =>
      intro acc; simp only [List.foldl_cons]; rw [ih]
      cases g2.effectiveControllerWithApplied o' with
      | mk _ _ =>
        dsimp only
        cases preBf.find? (·.1 == o'.id) <;> (dsimp only; split <;> (try split) <;> rfl)
  exact hfold xs g2

private theorem applyChange_format_eq_step (g : Game) (c : GameChange) (evIdx? : Option Nat) :
    (g.applyChange c evIdx?).format =
      (match c with
       | .rules r => g.applyRulesEvent r evIdx?
       | .engine e => g.applyEngineChange e evIdx?).format := by
  unfold applyChange
  extract_lets capturedExilePerms? mayAffectLayer2 preBf g1 g1' g2
  have hstep : g1'.format = g1.format := by
    dsimp only [g1']
    cases capturedExilePerms? with
    | none => rfl
    | some p => dsimp only; split <;> rfl
  have hg2 : g2.format = g1'.format := updatePhasedOutTracking_format g g1' c evIdx?
  split
  · exact hg2.trans hstep
  · exact (syncBattlefieldControlChanges_format g2 c preBf).trans (hg2.trans hstep)

private theorem change_format_eq (g : Game) (fmt : Format) :
    (g.change (.format fmt)).format = fmt := by
  unfold change
  rw [applyEngineEvent_of_ne_materialize g g.turnNumber (.format fmt) none (fun _ _ _ h => nomatch h),
      applyChange_format_eq_step]
  rfl

private theorem change_preserves_format {g : Game} {c : EngineChange}
    (hne : ∀ obj lp init, c ≠ .materializeObject obj lp init)
    (h : ∀ (g0 : Game) (evIdx? : Option Nat), (g0.applyEngineChange c evIdx?).format = g0.format) :
    (g.change c).format = g.format := by
  unfold change
  rw [applyEngineEvent_of_ne_materialize g g.turnNumber c none hne, applyChange_format_eq_step]
  exact h _ _

private theorem change_brawl_preserves_format (g : Game) (b : Bool) :
    (g.change (.brawl b)).format = g.format :=
  change_preserves_format (c := .brawl b) (fun _ _ _ h => nomatch h) (fun _ _ => rfl)

private theorem change_addPlayer_preserves_format (g : Game) (pl : Player) :
    (g.change (.addPlayer pl)).format = g.format :=
  change_preserves_format (c := .addPlayer pl) (fun _ _ _ h => nomatch h) (fun _ _ => rfl)

private theorem allocObject_preserves_format (g : Game) (printed : CardDef) (owner : PlayerId)
    (zone : Zone) (isCommander : Bool) :
    (g.allocObject printed owner zone (isCommander := isCommander)).1.format = g.format := by
  unfold allocObject change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_format_eq_step]
  unfold applyEngineChange applyObjectOrStackChange applyMaterializeObject
  dsimp only
  have hins : ∀ (st : Game) (id : ObjectId) (z : Zone),
      (st.insertIntoZoneList id z none).format = st.format := by
    intro st id z
    cases z with
    | library p | hand p | graveyard p =>
      unfold insertIntoZoneList; dsimp only; unfold modifyPlayer; split <;> rfl
    | battlefield | stack | exile | command | ante | outside _ => rfl
  rw [hins]
  exact (putObject_unchanged_fields _ _).2.2.2.2.2.2.2

end Game

/-! ### 2. `Start` Contracts -/

namespace Start

private theorem foldl_allocObject_players_size (cards : Array CardDef) (g : Game)
    (pid : PlayerId) (zone : Zone) (isCommander : Bool) :
    (cards.foldl (fun g c => (g.allocObject c pid zone (isCommander := isCommander)).1) g).players.size =
      g.players.size := by
  rw [← Array.foldl_toList]
  induction cards.toList generalizing g with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons]
    rw [ih, Game.allocObject_players_size (isCommander := isCommander)]

private theorem foldl_allocObject_preserves_coreInv (cards : Array CardDef) (g : Game)
    (pid : PlayerId) (zone : Zone) (isCommander : Bool) (hinv : g.CoreInv) :
    (cards.foldl (fun g c => (g.allocObject c pid zone (isCommander := isCommander)).1) g).CoreInv := by
  rw [← Array.foldl_toList]
  induction cards.toList generalizing g with
  | nil => exact hinv
  | cons c rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (Game.allocObject_preserves_coreInv c pid zone (isCommander := isCommander) (hinv := hinv))

private theorem foldl_allocObject_preserves_format (cards : Array CardDef) (g : Game)
    (pid : PlayerId) (zone : Zone) (isCommander : Bool) :
    (cards.foldl (fun g c => (g.allocObject c pid zone (isCommander := isCommander)).1) g).format =
      g.format := by
  rw [← Array.foldl_toList]
  induction cards.toList generalizing g with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons]
    rw [ih, Game.allocObject_preserves_format _ _ _ _ isCommander]

theorem materializeSeat_ok_deckValid {g g' : Game} {seatIdx : Nat} {seat : Seat}
    {teamSize : Nat} (h : materializeSeat g seatIdx seat teamSize = .ok g') :
    DeckValid g.format seat.deck := by
  unfold materializeSeat at h
  by_cases hemp : seat.deck.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hv : validateDeck g.format seat.deck with
    | error e =>
      simp [hv, throw, throwThe, MonadExceptOf.throw] at h
    | ok u =>
      cases u
      exact (validateDeck_ok_iff g.format seat.deck).mp hv

theorem materializeSeat_players_size {g g' : Game} {seatIdx : Nat} {seat : Seat}
    {teamSize : Nat} (h : materializeSeat g seatIdx seat teamSize = .ok g') :
    g'.players.size = g.players.size + 1 := by
  unfold materializeSeat at h
  by_cases hemp : seat.deck.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hv : validateDeck g.format seat.deck with
    | error e =>
      simp [hv, throw, throwThe, MonadExceptOf.throw] at h
    | ok u =>
      simp only [hv, pure, Except.pure, Except.ok.injEq] at h
      subst h
      rw [foldl_allocObject_players_size _ _ _ _ true, foldl_allocObject_players_size _ _ _ _ false]
      unfold Game.change
      rw [Game.applyEngineEvent_of_ne_materialize _ _ (.addPlayer _) none (fun _ _ _ h => nomatch h),
          Game.applyChange_players_size_eq_step]
      unfold Game.applyEngineChange Game.applyObjectOrStackChange
      simp
      rfl

theorem materializeSeat_preserves_format {g g' : Game} {seatIdx : Nat} {seat : Seat}
    {teamSize : Nat} (h : materializeSeat g seatIdx seat teamSize = .ok g') :
    g'.format = g.format := by
  unfold materializeSeat at h
  by_cases hemp : seat.deck.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hv : validateDeck g.format seat.deck with
    | error e =>
      simp [hv, throw, throwThe, MonadExceptOf.throw] at h
    | ok u =>
      simp only [hv, pure, Except.pure, Except.ok.injEq] at h
      subst h
      rw [foldl_allocObject_preserves_format _ _ _ _ true, foldl_allocObject_preserves_format _ _ _ _ false]
      exact Game.change_addPlayer_preserves_format _ _

theorem materializeSeat_preserves_coreInv {g g' : Game} {seatIdx : Nat} {seat : Seat}
    {teamSize : Nat} (hidx : seatIdx = g.players.size) (hinv : g.CoreInv)
    (h : materializeSeat g seatIdx seat teamSize = .ok g') :
    g'.CoreInv := by
  unfold materializeSeat at h
  by_cases hemp : seat.deck.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hv : validateDeck g.format seat.deck with
    | error e =>
      simp [hv, throw, throwThe, MonadExceptOf.throw] at h
    | ok u =>
      simp only [hv, pure, Except.pure, Except.ok.injEq] at h
      subst h
      apply foldl_allocObject_preserves_coreInv _ _ _ _ true
      apply foldl_allocObject_preserves_coreInv _ _ _ _ false
      exact Game.change_addPlayer_preserves_coreInv _ hidx rfl rfl rfl hinv

private theorem materializeAllSeatsLoop_ok_inv (cfg : StartConfig) (g : Game) (i : Nat)
    (g' : Game) (hsz : g.players.size = i) (hinv : g.CoreInv)
    (h : materializeAllSeatsLoop cfg g i = .ok g') :
    g'.CoreInv ∧
    g'.players.size = max i cfg.seats.size ∧
    g'.format = g.format ∧
    ∀ j (hj : j < cfg.seats.size), i ≤ j → DeckValid g.format cfg.seats[j].deck := by
  unfold materializeAllSeatsLoop at h
  split at h
  · rename_i hi
    cases hm : materializeSeat g i cfg.seats[i] (seatTeamSize cfg.seats i) with
    | error e =>
      rw [hm] at h; cases h
    | ok g1 =>
      rw [hm] at h
      have hsz1 : g1.players.size = i + 1 := by
        rw [materializeSeat_players_size hm, hsz]
      have hinv1 : g1.CoreInv := materializeSeat_preserves_coreInv hsz.symm hinv hm
      have hfmt1 : g1.format = g.format := materializeSeat_preserves_format hm
      have hdeckI : DeckValid g.format cfg.seats[i].deck := materializeSeat_ok_deckValid hm
      have ⟨hinv', hsz', hfmt', hdecks'⟩ :=
        materializeAllSeatsLoop_ok_inv cfg g1 (i + 1) g' hsz1 hinv1 h
      refine ⟨hinv', by omega, hfmt'.trans hfmt1, fun j hj hle => ?_⟩
      by_cases heq : j = i
      · subst heq; exact hdeckI
      · rw [← hfmt1]; exact hdecks' j hj (by omega)
  · rename_i hge
    cases h
    refine ⟨hinv, by omega, rfl, fun j hj hle => by omega⟩
termination_by cfg.seats.size - i

theorem materializeAllSeats_ok_inv (cfg : StartConfig) (g g' : Game)
    (hsz : g.players.size = 0) (hinv : g.CoreInv)
    (h : materializeAllSeats cfg g = .ok g') :
    g'.CoreInv ∧
    g'.players.size = cfg.seats.size ∧
    g'.format = g.format ∧
    ∀ seat ∈ cfg.seats, DeckValid g.format seat.deck := by
  have ⟨hinv', hsz', hfmt', hdecks'⟩ :=
    materializeAllSeatsLoop_ok_inv cfg g 0 g' hsz hinv h
  refine ⟨hinv', by simpa using hsz', hfmt', fun seat hmem => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hmem
  exact hdecks' j hj (Nat.zero_le j)

theorem startWithRng_ok_decks_valid (cfg : StartConfig) (g : Game) (rng : Rng)
    (h : startWithRng cfg = .ok (g, rng)) :
    2 ≤ cfg.seats.size ∧ ∀ seat ∈ cfg.seats, DeckValid cfg.format seat.deck := by
  unfold startWithRng at h
  by_cases hlt : cfg.seats.size < 2
  · simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hlt, ↓reduceIte, bind, Except.bind] at h
    let g0 : Game := ({} : Game).changes #[.format cfg.format, .brawl cfg.brawl]
    have hg0_inv : g0.CoreInv := by
      dsimp only [g0, Game.changes]
      exact Game.change_brawl_preserves_coreInv cfg.brawl
        (Game.change_format_preserves_coreInv cfg.format Game.empty_coreInv)
    have hg0_sz : g0.players.size = 0 := by
      change ((({} : Game).change (.format cfg.format)).change (.brawl cfg.brawl)).players.size = 0
      rw [Game.change_brawl_players_size, Game.change_format_players_size]
      rfl
    have hg0_fmt : g0.format = cfg.format := by
      change ((({} : Game).change (.format cfg.format)).change (.brawl cfg.brawl)).format = cfg.format
      rw [Game.change_brawl_preserves_format, Game.change_format_eq]
    cases hm : materializeAllSeats cfg g0 with
    | error e =>
      rw [hm] at h; cases h
    | ok gMat =>
      have ⟨_, _, _, hdecks⟩ := materializeAllSeats_ok_inv cfg g0 gMat hg0_sz hg0_inv hm
      exact ⟨by omega, hg0_fmt ▸ hdecks⟩

/-- For deterministic no-random starts without a preset starting player
(`cfg.norandom = true` and `cfg.startingPlayer = none`), `Start.startWithRng`
produces a game satisfying full `CoreInv`, exact seat count `≥ 2`, and valid
decks for every seat (alongside `rng.state ≠ 0` from `startWithRng_ok_rng_ne_zero`). -/
theorem startWithRng_norandom_ok_coreInv (cfg : StartConfig) (g : Game) (rng : Rng)
    (hnorand : cfg.norandom = true) (hsp : cfg.startingPlayer = none)
    (h : startWithRng cfg = .ok (g, rng)) :
    g.CoreInv ∧
    g.players.size = cfg.seats.size ∧
    2 ≤ g.players.size ∧
    rng.state ≠ 0 ∧
    ∀ seat ∈ cfg.seats, DeckValid cfg.format seat.deck := by
  have hrng := startWithRng_ok_rng_ne_zero cfg g rng h
  unfold startWithRng at h
  by_cases hlt : cfg.seats.size < 2
  · simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hlt, ↓reduceIte, bind, Except.bind] at h
    let g0 : Game := ({} : Game).changes #[.format cfg.format, .brawl cfg.brawl]
    have hg0_inv : g0.CoreInv := by
      dsimp only [g0, Game.changes]
      exact Game.change_brawl_preserves_coreInv cfg.brawl
        (Game.change_format_preserves_coreInv cfg.format Game.empty_coreInv)
    have hg0_sz : g0.players.size = 0 := by
      change ((({} : Game).change (.format cfg.format)).change (.brawl cfg.brawl)).players.size = 0
      rw [Game.change_brawl_players_size, Game.change_format_players_size]
      rfl
    have hg0_fmt : g0.format = cfg.format := by
      change ((({} : Game).change (.format cfg.format)).change (.brawl cfg.brawl)).format = cfg.format
      rw [Game.change_brawl_preserves_format, Game.change_format_eq]
    cases hm : materializeAllSeats cfg g0 with
    | error e =>
      rw [hm] at h; cases h
    | ok gMat =>
      rw [hm] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      have ⟨hinvMat, hszMat, _, hdecks⟩ := materializeAllSeats_ok_inv cfg g0 gMat hg0_sz hg0_inv hm
      have hgEq : g = (startAfterSeats cfg gMat).1 := by
        simpa using (congrArg Prod.fst h).symm
      rw [hgEq]
      unfold startAfterSeats
      simp only [hsp, hnorand, ↓reduceIte]
      let g1 : Game := gMat.logMsg s!"Rules: {Mtg.Engine.Rules.identification}"
      let g2 : Game := g1.change (.pending (.resolveRandom (.chooseIndex g1.players.size)))
      let g3 : Game := g2.change (.pregameRandom (.setStartingPlayer 0))
      let g4 : Game := g3.logMsg
        "Choose who takes the first turn (CR 103.1); the engine will not roll"
      change g4.CoreInv ∧ g4.players.size = cfg.seats.size ∧ 2 ≤ g4.players.size ∧
        rng.state ≠ 0 ∧ ∀ seat ∈ cfg.seats, DeckValid cfg.format seat.deck
      have hg4_sz : g4.players.size = cfg.seats.size := by
        dsimp only [g4, g3, g2, g1]
        rw [Game.logMsg_players_size, Game.change_pregameRandom_players_size,
            Game.change_pending_players_size, Game.logMsg_players_size, hszMat]
      refine ⟨?_, hg4_sz, by omega, hrng, hg0_fmt ▸ hdecks⟩
      exact Game.logMsg_preserves_coreInv _
        (Game.change_pregameRandom_preserves_coreInv _
          (Game.change_pending_preserves_coreInv _
            (Game.logMsg_preserves_coreInv _ hinvMat)))

end Start

/-! ### 3. `ProposalReversal/Remap` Identity & Empty-Table Contracts -/

namespace Game

theorem resolveProposalRevId_empty (oid : ObjectId) :
    resolveProposalRevId #[] oid = oid := rfl

theorem resolveProposalEffId_empty (eid : EffectId) :
    resolveProposalEffId #[] eid = eid := rfl

theorem remapProposalAttackTarget_id (t : AttackTarget) :
    remapProposalAttackTarget id t = t := by
  cases t <;> rfl

theorem remapProposalTarget_id (t : Target) :
    remapProposalTarget id t = t := by
  cases t <;> rfl

theorem remapProposalStatus_id (s : Status) :
    remapProposalStatus id s = s := by
  have h : remapProposalAttackTarget id = id := funext remapProposalAttackTarget_id
  cases s
  simp [remapProposalStatus, h]

theorem remapProposalPlayPerm_id (p : PlayPermission) :
    remapProposalPlayPerm id p = p := by
  cases p
  simp [remapProposalPlayPerm]

theorem remapProposalGameObjNoId_id (o : GameObject) :
    remapProposalGameObjNoId id o = o := by
  have hs : remapProposalStatus id = id := funext remapProposalStatus_id
  have hp : remapProposalPlayPerm id = id := funext remapProposalPlayPerm_id
  cases o
  simp [remapProposalGameObjNoId, remapProposalStatus_id, hs, hp]

theorem remapProposalGameObj_id (o : GameObject) :
    remapProposalGameObj id o = o := by
  simp [remapProposalGameObj, remapProposalGameObjNoId_id]

theorem remapProposalEventObjNoId_id (eo : EventObject) :
    remapProposalEventObjNoId id eo = eo := by
  have h : remapProposalAttackTarget id = id := funext remapProposalAttackTarget_id
  cases eo
  simp [remapProposalEventObjNoId, h]

theorem remapProposalEventObj_id (eo : EventObject) :
    remapProposalEventObj id eo = eo := by
  cases eo
  simp [remapProposalEventObj, remapProposalEventObjNoId_id]

theorem remapProposalRepEffKind_id (k : ReplacementEffectKind) :
    remapProposalRepEffKind id k = k := by
  have h : remapProposalAttackTarget id = id := funext remapProposalAttackTarget_id
  cases k <;> simp [remapProposalRepEffKind, h]

theorem remapProposalRepId_id (r : ReplacementId) :
    remapProposalRepId id r = r := by
  cases r
  simp [remapProposalRepId, remapProposalRepEffKind_id]

theorem remapProposalRepKind_id (k : ReplacementKind) :
    remapProposalRepKind id k = k := by
  have h : remapProposalAttackTarget id = id := funext remapProposalAttackTarget_id
  cases k <;> simp [remapProposalRepKind, h]

theorem remapProposalPrevKind_id (k : PreventionKind) :
    remapProposalPrevKind id k = k := by
  cases k <;> rfl

theorem remapProposalDuration_id (d : EffectDuration) :
    remapProposalDuration id d = d := by
  cases d <;> rfl

theorem remapProposalScope_id (s : ObjectScope) :
    remapProposalScope id s = s := by
  cases s <;> simp [remapProposalScope]

theorem remapProposalGameRule_id (r : GameRule) :
    remapProposalGameRule id r = r := by
  cases r <;> rfl

theorem remapProposalPlayPermSpec_id (p : PlayPermissionSpec) :
    remapProposalPlayPermSpec id p = p := by
  cases p <;> simp [remapProposalPlayPermSpec, remapProposalPlayPerm_id]

theorem remapProposalEffSpec_id (e : ContinuousEffectSpec) :
    remapProposalEffSpec id e = e := by
  cases e with
  | layered sc le dur =>
    cases le <;> simp [remapProposalEffSpec, remapProposalScope_id, remapProposalDuration_id]
  | playerRule p r dur =>
    cases r <;> simp [remapProposalEffSpec, remapProposalDuration_id]
  | gameRule r dur =>
    simp [remapProposalEffSpec, remapProposalGameRule_id, remapProposalDuration_id]
  | replacement r dur =>
    cases r
    simp [remapProposalEffSpec, remapProposalRepId_id, remapProposalRepKind_id, remapProposalDuration_id]
  | prevention r dur =>
    cases r
    simp [remapProposalEffSpec, remapProposalRepId_id, remapProposalPrevKind_id, remapProposalDuration_id]
  | permission p r dur =>
    simp [remapProposalEffSpec, remapProposalPlayPermSpec_id, remapProposalDuration_id]

theorem remapProposalCause_id (c : EventCause) :
    remapProposalCause id id c = c := by
  induction c with
  | replaced rep orig ih =>
    simp [remapProposalCause, remapProposalRepId_id, ih]
  | _ => simp [remapProposalCause]

theorem remapProposalStepOutcome_id (o : StepOutcome) :
    remapProposalStepOutcome id o = o := by
  cases o; simp [remapProposalStepOutcome]

theorem remapProposalResolutionCastSpec_id (spec : ResolutionCastSpec) :
    remapProposalResolutionCastSpec id spec = spec := by
  cases spec
  unfold remapProposalResolutionCastSpec
  dsimp only
  split <;> simp_all

theorem remapProposalDelayedKind_id (k : DelayedTriggerKind) :
    remapProposalDelayedKind id k = k := by
  cases k with
  | copyNextInstantSorceryThisTurn opt =>
    cases opt with
    | none => rfl
    | some p => rcases p with ⟨sid?, fp⟩; simp [remapProposalDelayedKind]
  | generic pat grp intIf? eff oneShot expiry capTgts capSlots =>
    have h1 : remapProposalTarget id = id := funext remapProposalTarget_id
    simp [remapProposalDelayedKind, h1]
  | _ => rfl

theorem remapProposalStackEntry_id (se : StackEntry) :
    remapProposalStackEntry id id se = se := by
  cases se
  have h1 : remapProposalTarget id = id := funext remapProposalTarget_id
  have h2 : (fun (p : DelayedTriggerKind × EventCause) =>
      (remapProposalDelayedKind id p.1, remapProposalCause id id p.2)) = id :=
    funext fun ⟨k, c⟩ => by simp [remapProposalDelayedKind_id, remapProposalCause_id]
  have h3 : (fun (p : VarId × StepOutcome) => (p.1, remapProposalStepOutcome id p.2)) = id :=
    funext fun ⟨v, o⟩ => by simp [remapProposalStepOutcome_id]
  simp [remapProposalStackEntry, h1, h2, h3]

theorem remapProposalObjectChange_id (oc : ObjectChange) :
    remapProposalObjectChange id oc = oc := by
  cases oc <;> simp [remapProposalObjectChange]

theorem remapProposalContinuationChange_id (cc : ContinuationChange) :
    remapProposalContinuationChange id id cc = cc := by
  cases cc with
  | pendingMayCastFromExile v spec? =>
    have h2 : remapProposalResolutionCastSpec id = id :=
      funext remapProposalResolutionCastSpec_id
    simp [remapProposalContinuationChange, h2]
  | postCastCleanup v =>
    cases v with
    | none => rfl
    | some c => cases c <;> simp [remapProposalContinuationChange]
  | stagedAttackTokenBatches v =>
    have h1 : remapProposalAttackTarget id = id := funext remapProposalAttackTarget_id
    have h2 : remapProposalCause id id = id := funext remapProposalCause_id
    simp [remapProposalContinuationChange, h1, h2]
  | stashedCause v =>
    simp [remapProposalContinuationChange, funext remapProposalCause_id]
  | afterRandom v =>
    cases v <;> simp [remapProposalContinuationChange]
  | resolutionFinish v =>
    cases v with
    | none => rfl
    | some rf =>
      cases rf <;>
        simp [remapProposalContinuationChange, remapProposalEventObj_id, remapProposalStackEntry_id]
  | pendingResolvedEvent v =>
    cases v with
    | none => rfl
    | some x =>
      rcases x with ⟨eo, p, c⟩
      simp [remapProposalContinuationChange, remapProposalEventObj_id, remapProposalCause_id]
  | stepEnv v =>
    simp [remapProposalContinuationChange, remapProposalStepOutcome_id]
  | bindStepOutcome vid o =>
    simp [remapProposalContinuationChange, remapProposalStepOutcome_id]
  | _ => simp [remapProposalContinuationChange]

end Game

end Mtg.Engine
