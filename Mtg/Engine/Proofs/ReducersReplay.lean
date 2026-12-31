import Mtg.Engine.Game.TriggerMatch.Replay
import Mtg.Engine.Proofs.StateIndex
import Mtg.Engine.Proofs.ManaCost

/-!
# Single-Event Reducer, Checkpoint, Task-Stack & Replay Proofs (`Mtg.Engine.Proofs.ReducersReplay`)

Non-precompiled Tier-B kernel-checked theorem suite for:
- `Event/Tasks.lean` CR 734.1 round-trip projections (`ReplayableEngineChange.toEngineChange_toReplayable?`,
  `EngineChange.toReplayable?_toEngineChange`, `GameEvent.toCheckpointReplayEvent?_toGameEvent`)
- `State/Changes.lean` `ProposedSpell.applyChange` field contracts (`.flashbackCostAnnounced`,
  `.flashbackCostSpec`, `.gyCastAnnounced`, `.additionalSacrificeAnnounced`,
  `.additionalSacrificeIds`, `.timesKicked`, `.reduceCostBy`)
- `State/ZoneReducers.lean` LKI followers (`followMovedToZone?_sound`,
  `followMovedWithOrigin?_sound`, `followMilledPublic?_sound`) and `.perpetual` effect
  remapping/pruning (`remapPerpetualEffects_preserves_effectIdBounds`,
  `prunePerpetualEffects_preserves_effectIdBounds`)
- `StateIndex.Valid` + `DistinctObjectIds` + `events` preservation across all 15 single-event
  reducers (`applyContinuousEffectEvent`, `applyPermanentEvent`, `applyDamageEvent`,
  `applyLifeEvent`, `applyPlayerEvent`, `applyTriggerQueueEvent`, `applyZoneEvent`,
  `applyStackObjectEvent`, `applyCombatEvent`, `applyDelayedTriggerEvent`, `applyTurnEvent`
  including `pendingExtraSteps`, `applyCastEvent`, `applyEngineChange`, `applyRulesEvent`,
  `applyChange`)
- `Layers/ProposalCheckpoint.lean` (`remapTaskDepth_le`, `restoreProposalCheckpoint_events_size`,
  `restoreProposalCheckpoint_preserves_indexValid`, `playersDepartedSinceCheckpoint_nodup`)
- `TriggerMatch/Tasks.lean` (`pushStopDepth_monotone`, `pushStopDepth_le_tasks_size`,
  `withFreshTaskScope_restores_base`, `applyEngineEvent_events_size`, `change_events_size`,
  `changes_events_size`, `mergeStepOutcomeOverride_*`, `deliverRandomIndex_*`,
  `deliverPayLifeAmount_*`)
- `TriggerMatch/Replay.lean` (`replayEvent_events_eq`, `replayEvent_events_size`,
  `replayEvents_events_eq`, `replayEvent_preserves_indexValid`, `replayEvents_preserves_indexValid`,
  `replayEvent_matches_live_engine`, `replayEvent_matches_live_rules`).
-/

namespace Mtg.Engine

/-! ### Local Lawful `BEq` Instances & Small Array Helpers -/

private local instance instLawfulBEqObjectIdRR : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqPlayerIdRR : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqZoneRR : LawfulBEq Zone where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> try cases h
    case library.library p1 p2 =>
      change (p1 == p2) = true at h; exact congrArg Zone.library (eq_of_beq h)
    case hand.hand p1 p2 =>
      change (p1 == p2) = true at h; exact congrArg Zone.hand (eq_of_beq h)
    case battlefield.battlefield => rfl
    case graveyard.graveyard p1 p2 =>
      change (p1 == p2) = true at h; exact congrArg Zone.graveyard (eq_of_beq h)
    case stack.stack => rfl
    case exile.exile => rfl
    case command.command => rfl
    case ante.ante => rfl
    case outside.outside p1 p2 =>
      change (p1 == p2) = true at h; exact congrArg Zone.outside (eq_of_beq h)
  rfl {a} := by
    cases a with
    | library p | hand p | graveyard p | outside p => exact beq_self_eq_true p
    | battlefield | stack | exile | command | ante => rfl

private theorem array_push_nodup_rr {α : Type} {arr : Array α} {a : α}
    (hnodup : arr.toList.Nodup) (hnot : a ∉ arr) :
    (arr.push a).toList.Nodup := by
  rw [Array.toList_push]
  exact List.nodup_append.mpr ⟨hnodup, List.pairwise_singleton _ a, fun x hx y hy => by
    simp only [List.mem_singleton] at hy
    subst hy
    intro hEq
    subst hEq
    exact hnot (Array.mem_toList_iff.mp hx)⟩

private theorem array_foldl_inv {α β : Type} {P : α → Prop} {step : α → β → α}
    (hstep : ∀ acc x, P acc → P (step acc x)) (xs : Array β) (init : α)
    (hinit : P init) : P (xs.foldl step init) := by
  rw [← Array.foldl_toList]
  induction xs.toList generalizing init with
  | nil => exact hinit
  | cons y ys ih => exact ih (step init y) (hstep init y hinit)

private theorem array_foldl_push_dedup_nodup {α : Type} [BEq α] [LawfulBEq α]
    (xs : Array α) (init : Array α) (hinit : init.toList.Nodup) :
    (xs.foldl (fun acc x => if acc.contains x then acc else acc.push x) init).toList.Nodup := by
  refine array_foldl_inv (P := fun acc => acc.toList.Nodup) ?_ xs init hinit
  intro acc x hnd
  by_cases hc : acc.contains x = true
  · simp only [hc, ↓reduceIte]; exact hnd
  · simp only [hc]
    have hnot : x ∉ acc := fun hin => hc (Array.contains_iff_mem.mpr hin)
    exact array_push_nodup_rr hnd hnot

private theorem array_foldl_push_dedup_mem_iff {α : Type} [BEq α] [LawfulBEq α]
    (xs : Array α) (init : Array α) (q : α) :
    q ∈ xs.foldl (fun acc x => if acc.contains x then acc else acc.push x) init ↔
      q ∈ init ∨ q ∈ xs := by
  rw [← Array.foldl_toList, ← Array.mem_toList_iff (a := q) (xs := xs)]
  induction xs.toList generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    cases hc : init.contains y with
    | true =>
      simp only [↓reduceIte]
      have hy : y ∈ init := Array.contains_iff_mem.mp hc
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hy
        · exact Or.inr h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Array.mem_push]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h

private theorem array_findSome?_eq_some_exists {α β : Type} {xs : Array α}
    {f : α → Option β} {b : β} (h : xs.findSome? f = some b) :
    ∃ a ∈ xs, f a = some b := by
  rw [← Array.findSome?_toList] at h
  obtain ⟨l₁, a, l₂, hEq, hfa, _⟩ := List.findSome?_eq_some_iff.mp h
  have ha : a ∈ xs.toList := by rw [hEq]; simp
  exact ⟨a, Array.mem_toList_iff.mp ha, hfa⟩

/-! ### 1. `Event/Tasks.lean` CR 734.1 Round-Trip Projections -/

theorem ReplayableEngineChange.toEngineChange_toReplayable? (r : ReplayableEngineChange) :
    r.toEngineChange.toReplayable? = some r := by
  cases r <;> rfl

theorem EngineChange.toReplayable?_toEngineChange {c : EngineChange}
    {r : ReplayableEngineChange} (h : c.toReplayable? = some r) :
    r.toEngineChange = c := by
  cases c <;> simp only [EngineChange.toReplayable?, Option.some.injEq] at h <;> cases h <;> rfl

theorem GameEvent.toCheckpointReplayEvent?_toGameEvent {e : GameEvent}
    {ce : CheckpointReplayEvent} (h : e.toCheckpointReplayEvent? = some ce) :
    ce.toGameEvent = e := by
  cases e with
  | rules t r cause batch =>
    cases r with
    | triggerQueue tq =>
      cases tq with
      | triggered _ _ _ _ => simp [GameEvent.toCheckpointReplayEvent?] at h
      | putOnStack _ _ _ _ | modeChosen _ _ =>
        simp only [GameEvent.toCheckpointReplayEvent?, Option.some.injEq] at h
        subst h; rfl
    | delayedTrigger dt =>
      cases dt with
      | consumed _ => simp [GameEvent.toCheckpointReplayEvent?] at h
      | created _ | expired _ =>
        simp only [GameEvent.toCheckpointReplayEvent?, Option.some.injEq] at h
        subst h; rfl
    | zone _ | permanent _ | damage _ | life _ | player _ | turn _
    | cast _ | stackObject _ | combat _ | continuousEffect _ =>
      simp only [GameEvent.toCheckpointReplayEvent?, Option.some.injEq] at h
      subst h; rfl
  | engine t c batch =>
    simp only [GameEvent.toCheckpointReplayEvent?] at h
    cases hr : c.toReplayable? with
    | none => simp [hr] at h
    | some rc =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [CheckpointReplayEvent.toGameEvent, EngineChange.toReplayable?_toEngineChange hr]

/-! ### 2. `ProposedSpell.applyChange` Contracts -/

namespace ProposedSpell

theorem applyChange_flashbackCostAnnounced (p : ProposedSpell) (v : Bool) :
    (p.applyChange (.flashbackCostAnnounced v)).flashbackCostAnnounced = v := rfl

theorem applyChange_flashbackCostSpec (p : ProposedSpell) (v : Option CostSpec) :
    (p.applyChange (.flashbackCostSpec v)).flashbackCostSpec? = v := rfl

theorem applyChange_gyCastAnnounced (p : ProposedSpell) (v : Bool) :
    (p.applyChange (.gyCastAnnounced v)).gyCastAnnounced = v ∧
    (p.applyChange (.gyCastAnnounced v)).gyCastOptions = if v then #[] else p.gyCastOptions :=
  ⟨rfl, rfl⟩

theorem applyChange_additionalSacrificeAnnounced (p : ProposedSpell) (v : Bool) :
    (p.applyChange (.additionalSacrificeAnnounced v)).additionalSacrificeAnnounced = v := rfl

theorem applyChange_additionalSacrificeIds (p : ProposedSpell) (ids : Array ObjectId) :
    (p.applyChange (.additionalSacrificeIds ids)).additionalSacrificeIds = ids := rfl

theorem applyChange_timesKicked (p : ProposedSpell) (n : Nat) :
    (p.applyChange (.timesKicked n)).timesKicked = n ∧
    (p.applyChange (.timesKicked n)).kicked = decide (n > 0) :=
  ⟨rfl, rfl⟩

theorem applyChange_reduceCostBy_manaValue_le (p : ProposedSpell) (mc : ManaCost) :
    (p.applyChange (.reduceCostBy mc)).cost.manaValue ≤ p.cost.manaValue :=
  ManaCost.manaValue_reduceByCost_le p.cost mc

theorem applyChange_entwineAnnounced (p : ProposedSpell) (v : Bool) :
    (p.applyChange (.entwineAnnounced v)).entwineAnnounced = v := rfl

theorem applyChange_entwined (p : ProposedSpell) (v : Bool) :
    (p.applyChange (.entwined v)).entwined = v := rfl

theorem applyChange_entwineNextIdx (p : ProposedSpell) (n : Nat) :
    (p.applyChange (.entwineNextIdx n)).entwineNextIdx = n := rfl

theorem applyChange_entwineCostSpecs (p : ProposedSpell) (v : Array CostSpec) :
    (p.applyChange (.entwineCostSpecs v)).entwineCostSpecs = v := rfl

theorem applyChange_entwinePendingCostSpec (p : ProposedSpell) (v : Option CostSpec) :
    (p.applyChange (.entwinePendingCostSpec v)).entwinePendingCostSpec? = v := rfl

theorem applyChange_entwinePayLife (p : ProposedSpell) (n : Nat) :
    (p.applyChange (.entwinePayLife n)).entwinePayLife = n := rfl

theorem applyChange_lateChooseX (p : ProposedSpell) (v : Bool) :
    (p.applyChange (.lateChooseX v)).lateChooseX = v := rfl

end ProposedSpell

/-! ### 3. `ZoneReducers` LKI Followers & `.perpetual` Effect Preservation -/

namespace Game

theorem followMovedToZone?_sound {g : Game} {id : ObjectId}
    {expectedZone : Zone → Bool} {o : GameObject}
    (h : g.followMovedToZone? id expectedZone = some o) :
    g.findObject? o.id = some o ∧ g.HasObject o.id ∧ expectedZone o.zone = true := by
  unfold followMovedToZone? at h
  cases hf : g.findObject? id with
  | some o0 =>
    simp only [hf] at h
    by_cases hexp : expectedZone o0.zone = true
    · simp only [hexp, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hid : o0.id = id := g.findObject?_get_id id o0 hf
      rw [hid]
      exact ⟨hf, by simp [HasObject, hf], hexp⟩
    · simp only [hexp] at h
      cases h
  | none =>
    simp only [hf] at h
    split at h
    · rename_i afterId toZone _
      by_cases hexp : expectedZone toZone = true
      · simp only [hexp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hf2 : g.findObject? afterId with
        | none => simp [hf2] at h
        | some o0 =>
          simp only [hf2, Option.filter_some] at h
          by_cases hz : (o0.zone == toZone) = true
          · simp only [hz, ↓reduceIte, Option.some.injEq] at h
            subst h
            have hid : o0.id = afterId := g.findObject?_get_id afterId o0 hf2
            have hzEq : o0.zone = toZone := eq_of_beq hz
            rw [hid, hzEq]
            exact ⟨hf2, by simp [HasObject, hf2], hexp⟩
          · simp only [hz] at h
            cases h
      · have hnot : (!expectedZone toZone) = true := by
          cases hb : expectedZone toZone <;> simp_all
        simp only [hnot, ↓reduceIte] at h
        cases h
    · cases h

theorem followMovedWithOrigin?_sound {g : Game} {id : ObjectId}
    {expectedZone : Zone → Bool} {o : GameObject} {orig : Zone}
    (h : g.followMovedWithOrigin? id expectedZone = some (o, orig)) :
    g.findObject? o.id = some o ∧ g.HasObject o.id ∧ expectedZone o.zone = true := by
  unfold followMovedWithOrigin? at h
  cases hf : g.findObject? id with
  | some o0 =>
    simp only [hf] at h
    by_cases hexp : expectedZone o0.zone = true
    · simp only [hexp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      have hid : o0.id = id := g.findObject?_get_id id o0 hf
      rw [hid]
      exact ⟨hf, by simp [HasObject, hf], hexp⟩
    · simp only [hexp] at h
      cases h
  | none =>
    simp only [hf] at h
    split at h
    · rename_i afterId fromZone toZone _
      by_cases hexp : expectedZone toZone = true
      · simp only [hexp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hf2 : g.findObject? afterId with
        | none => simp [hf2] at h
        | some o0 =>
          simp only [hf2, Option.filter_some] at h
          by_cases hz : (o0.zone == toZone) = true
          · simp only [hz, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, _⟩ := h
            have hid : o0.id = afterId := g.findObject?_get_id afterId o0 hf2
            have hzEq : o0.zone = toZone := eq_of_beq hz
            rw [hid, hzEq]
            exact ⟨hf2, by simp [HasObject, hf2], hexp⟩
          · simp only [hz] at h
            cases h
      · have hnot : (!expectedZone toZone) = true := by
          cases hb : expectedZone toZone <;> simp_all
        simp only [hnot, ↓reduceIte] at h
        cases h
    · cases h

theorem followMilledPublic?_sound {g : Game} {preId : ObjectId} {o : GameObject}
    (h : g.followMilledPublic? preId = some o) :
    g.findObject? o.id = some o ∧ g.HasObject o.id ∧ isPublicZone o.zone = true := by
  unfold followMilledPublic? at h
  split at h
  · rename_i afterId toZone hfind
    obtain ⟨ev, _, hev⟩ := array_findSome?_eq_some_exists hfind
    have hpub : isPublicZone toZone = true := by
      cases hch : ev.change with
      | engine _ => simp [hch] at hev
      | rules r =>
        cases r with
        | zone ze =>
          cases ze with
          | moved before after fromZ toZ verb _ _ _ meldSec =>
            cases meldSec with
            | true => simp [hch] at hev
            | false =>
              cases fromZ with
              | library _ =>
                cases verb with
                | mill =>
                  simp only [hch] at hev
                  by_cases hc : (before.id == some preId && isPublicZone toZ) = true
                  · simp only [hc, ↓reduceIte] at hev
                    cases ha : after.id with
                    | none => simp [ha] at hev
                    | some aid =>
                      simp only [ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hev
                      obtain ⟨_, rfl⟩ := hev
                      exact (Bool.and_eq_true _ _ ▸ hc).2
                  · simp only [hc] at hev
                    cases hev
                | _ => simp [hch] at hev
              | _ => simp [hch] at hev
          | _ => simp [hch] at hev
        | _ => simp [hch] at hev
    cases hf : g.findObject? afterId with
    | none => simp [hf] at h
    | some o0 =>
      simp only [hf, Option.filter_some] at h
      by_cases hz : (o0.zone == toZone) = true
      · simp only [hz, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hid : o0.id = afterId := g.findObject?_get_id afterId o0 hf
        have hzEq : o0.zone = toZone := eq_of_beq hz
        rw [hid, hzEq]
        exact ⟨hf, by simp [HasObject, hf], hpub⟩
      · simp only [hz] at h
        cases h
  · cases h

theorem remapPerpetualEffects_preserves_effectIdBounds {g : Game}
    (oldId newId : ObjectId)
    (hb : ∀ e ∈ g.activeEffects, e.1.raw < g.nextEffectId) :
    ∀ e ∈ (g.remapPerpetualEffects oldId newId).activeEffects,
      e.1.raw < (g.remapPerpetualEffects oldId newId).nextEffectId := by
  unfold remapPerpetualEffects
  split
  · exact hb
  · split
    · exact hb
    · intro e he
      obtain ⟨⟨eid, spec⟩, hmem, rfl⟩ := Array.mem_map.mp he
      have hlt := hb (eid, spec) hmem
      cases spec with
      | layered tgt le dur =>
        cases tgt with
        | objects ids =>
          cases dur with
          | perpetual =>
            dsimp only
            split <;> exact hlt
          | _ => exact hlt
        | _ => exact hlt
      | _ => exact hlt

theorem prunePerpetualEffects_preserves_effectIdBounds {g : Game}
    (id : ObjectId)
    (hb : ∀ e ∈ g.activeEffects, e.1.raw < g.nextEffectId) :
    ∀ e ∈ (g.prunePerpetualEffects id).activeEffects,
      e.1.raw < (g.prunePerpetualEffects id).nextEffectId := by
  unfold prunePerpetualEffects
  split
  · exact hb
  · intro e he
    obtain ⟨⟨eid, spec⟩, hmem, hres⟩ := Array.mem_filterMap.mp he
    have hlt := hb (eid, spec) hmem
    cases spec with
    | layered tgt le dur =>
      cases tgt with
      | objects ids =>
        cases dur with
        | perpetual =>
          dsimp only at hres
          split at hres
          · split at hres
            · cases hres
            · simp only [Option.some.injEq] at hres
              subst hres; exact hlt
          · simp only [Option.some.injEq] at hres
            subst hres; exact hlt
        | _ =>
          simp only [Option.some.injEq] at hres
          subst hres; exact hlt
      | _ =>
        simp only [Option.some.injEq] at hres
        subst hres; exact hlt
    | _ =>
      simp only [Option.some.injEq] at hres
      subst hres; exact hlt

/-! ### 4. Uniform `StateIndex.Valid` + `DistinctObjectIds` + `events` Preservation Across All Single-Event Reducers -/

/-- Compositional invariant-preservation bundle for single-event reducers that do not mutate `events`. -/
private abbrev PreservesStateInv (g g' : Game) : Prop :=
  g'.events = g.events ∧
  (g.stateIndex.Valid g.objects g.events → DistinctObjectIds g.objects →
    g'.stateIndex.Valid g'.objects g'.events ∧ DistinctObjectIds g'.objects)

private theorem PreservesStateInv.refl (g : Game) : PreservesStateInv g g :=
  ⟨rfl, fun hval hdist => ⟨hval, hdist⟩⟩

private theorem PreservesStateInv.trans {g1 g2 g3 : Game}
    (h12 : PreservesStateInv g1 g2) (h23 : PreservesStateInv g2 g3) :
    PreservesStateInv g1 g3 :=
  ⟨h23.1.trans h12.1, fun hval hdist =>
    let ⟨hv2, hd2⟩ := h12.2 hval hdist
    h23.2 hv2 hd2⟩

private theorem PreservesStateInv.of_same {g g' : Game}
    (ho : g'.objects = g.objects) (hi : g'.stateIndex = g.stateIndex)
    (he : g'.events = g.events) : PreservesStateInv g g' :=
  ⟨he, fun hval hdist => by rw [ho, hi, he]; exact ⟨hval, hdist⟩⟩

private theorem PreservesStateInv.of_setObjectAt {g : Game} {i : Nat} {o : GameObject}
    (hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone) :
    PreservesStateInv g (g.setObjectAt i o hi hid hzone) :=
  ⟨rfl, fun hval hdist =>
    ⟨setObjectAt_preserves_indexValid hi hid hzone hval,
     setObjectAt_preserves_distinctIds hi hid hzone hdist⟩⟩

private theorem PreservesStateInv.of_putObject (g : Game) (o : GameObject) :
    PreservesStateInv g (g.putObject o) :=
  ⟨by unfold putObject; dsimp only; split <;> (dsimp only; split <;> rfl),
   fun hval hdist =>
    ⟨putObject_preserves_indexValid o hval hdist,
     putObject_preserves_distinctIds o hval.1 hdist⟩⟩

private theorem PreservesStateInv.of_removeObjectById (g : Game) (id : ObjectId) :
    PreservesStateInv g (g.removeObjectById id) :=
  ⟨by unfold removeObjectById; dsimp only; split <;> (split <;> rfl),
   fun hval hdist =>
    ⟨removeObjectById_preserves_indexValid id hval hdist,
     removeObjectById_preserves_distinctIds id hdist⟩⟩

private theorem PreservesStateInv.of_replaceObjectMoved (g : Game) (oldId : ObjectId)
    (fresh : GameObject) : PreservesStateInv g (g.replaceObjectMoved oldId fresh) :=
  (PreservesStateInv.of_removeObjectById g oldId).trans (PreservesStateInv.of_putObject _ fresh)

private theorem PreservesStateInv.of_foldl {α : Type} {xs : Array α} {step : Game → α → Game}
    (hstep : ∀ acc x, PreservesStateInv acc (step acc x)) (g : Game) :
    PreservesStateInv g (xs.foldl step g) :=
  array_foldl_inv (P := fun acc => PreservesStateInv g acc)
    (fun acc x h => h.trans (hstep acc x)) xs g (PreservesStateInv.refl g)

private theorem PreservesStateInv.of_modifyPlayer (g : Game) (p : PlayerId) (f : Player → Player) :
    PreservesStateInv g (g.modifyPlayer p f) := by
  unfold modifyPlayer; split <;> exact PreservesStateInv.refl g

private theorem PreservesStateInv.of_modifyTopFrame (g : Game)
    (f : ContinuationFrame → ContinuationFrame) :
    PreservesStateInv g (g.modifyTopFrame f) := by
  unfold modifyTopFrame; split <;> exact PreservesStateInv.refl g

private theorem PreservesStateInv.of_stripFromZoneList (g : Game) (id : ObjectId) (z : Zone) :
    PreservesStateInv g (g.stripFromZoneList id z) := by
  cases z <;> unfold stripFromZoneList
  all_goals first
    | exact PreservesStateInv.of_modifyPlayer ..
    | exact PreservesStateInv.refl g

private theorem PreservesStateInv.of_insertIntoZoneList (g : Game) (id : ObjectId) (z : Zone)
    (libPos : Option LibraryPosition := none) :
    PreservesStateInv g (g.insertIntoZoneList id z libPos) := by
  cases z <;> unfold insertIntoZoneList
  all_goals first
    | exact PreservesStateInv.of_modifyPlayer ..
    | exact PreservesStateInv.refl g

private theorem PreservesStateInv.of_remapPerpetualEffects (g : Game) (oldId newId : ObjectId) :
    PreservesStateInv g (g.remapPerpetualEffects oldId newId) := by
  unfold remapPerpetualEffects; split
  · exact PreservesStateInv.refl g
  · split <;> exact PreservesStateInv.refl g

private theorem PreservesStateInv.of_prunePerpetualEffects (g : Game) (id : ObjectId) :
    PreservesStateInv g (g.prunePerpetualEffects id) := by
  unfold prunePerpetualEffects; split <;> exact PreservesStateInv.refl g

private theorem PreservesStateInv.of_clearSummoningSickFor (g : Game) (ap : PlayerId) :
    PreservesStateInv g (g.clearSummoningSickFor ap) := by
  unfold clearSummoningSickFor
  refine ⟨rfl, fun hval hdist => ?_⟩
  have hf : ∀ o ∈ g.objects,
      (if o.zone == .battlefield && o.status.summoningSick &&
          (g.teamMembers ap).any (fun tm => g.controlledBy o tm) then
        { o with status := { o.status with summoningSick := false } }
      else o).id = o.id ∧
      (if o.zone == .battlefield && o.status.summoningSick &&
          (g.teamMembers ap).any (fun tm => g.controlledBy o tm) then
        { o with status := { o.status with summoningSick := false } }
      else o).zone = o.zone := by
    intro o _; split <;> exact ⟨rfl, rfl⟩
  exact ⟨⟨StateIndex.objectsValid_of_map_id_zone hval.1 hf, hval.2⟩,
         hdist.map (fun o ho => (hf o ho).1)⟩

private theorem applyContinuousEffectEvent_preserves (g : Game) (e : ContinuousEffectEvent) :
    PreservesStateInv g (g.applyContinuousEffectEvent e) := by
  cases e with
  | created _ _ => exact PreservesStateInv.refl g
  | expired _ _ =>
    unfold applyContinuousEffectEvent; dsimp only; split <;> exact PreservesStateInv.refl g

private theorem applyPermanentTapPhaseEvent_preserves (g : Game) (e : PermanentEvent) :
    PreservesStateInv g (applyPermanentTapPhaseEvent g e) := by
  unfold applyPermanentTapPhaseEvent
  split <;> try exact PreservesStateInv.refl g
  all_goals (split; exact PreservesStateInv.of_setObjectAt ..; exact PreservesStateInv.refl g)

private theorem applyPermanentFaceEvent_preserves (g : Game) (e : PermanentEvent) :
    PreservesStateInv g (applyPermanentFaceEvent g e) := by
  unfold applyPermanentFaceEvent
  split <;> try exact PreservesStateInv.refl g
  all_goals (split; exact PreservesStateInv.of_setObjectAt ..; exact PreservesStateInv.refl g)

private theorem applyPermanentExertRegenEvent_preserves (g : Game) (e : PermanentEvent) :
    PreservesStateInv g (applyPermanentExertRegenEvent g e) := by
  unfold applyPermanentExertRegenEvent
  split <;> try exact PreservesStateInv.refl g
  all_goals first
    | (split; exact PreservesStateInv.of_setObjectAt ..; exact PreservesStateInv.refl g)
    | (apply PreservesStateInv.of_foldl; intro acc id; split
       · exact PreservesStateInv.of_setObjectAt ..
       · exact PreservesStateInv.refl acc)

private theorem applyPermanentFaceExertEvent_preserves (g : Game) (e : PermanentEvent) :
    PreservesStateInv g (applyPermanentFaceExertEvent g e) := by
  unfold applyPermanentFaceExertEvent
  split <;> first
    | exact applyPermanentFaceEvent_preserves g _
    | exact applyPermanentExertRegenEvent_preserves g _
    | exact PreservesStateInv.refl g

private theorem applyPermanentCounterEvent_preserves (g : Game) (target : CounterTarget)
    (kind : CounterKind) (delta : CounterDelta) (evIdx? : Option Nat) :
    PreservesStateInv g (applyPermanentCounterEvent g target kind delta evIdx?) := by
  unfold applyPermanentCounterEvent
  split
  · split
    · dsimp only
      split
      · exact PreservesStateInv.refl g
      · exact PreservesStateInv.refl g
    · exact PreservesStateInv.refl g
  · split <;> exact PreservesStateInv.refl g
  · split
    · exact PreservesStateInv.of_setObjectAt ..
    · exact PreservesStateInv.refl g

private theorem applyPermanentAttachEvent_preserves (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat) :
    PreservesStateInv g (applyPermanentAttachEvent g e evIdx?) := by
  unfold applyPermanentAttachEvent
  split <;> try exact PreservesStateInv.refl g
  all_goals (
    split
    · first
        | exact PreservesStateInv.of_setObjectAt ..
        | (extract_lets hi o ts g1
           refine PreservesStateInv.trans (g2 := g1) ?_ (PreservesStateInv.refl g1)
           dsimp only [g1]
           exact PreservesStateInv.of_setObjectAt ..)
    · exact PreservesStateInv.refl g)

private theorem applyPermanentDesignationEvent_preserves (g : Game) (object : EventObject)
    (d : PermanentDesignation) (gained : Bool) (evIdx? : Option Nat := none) :
    PreservesStateInv g (applyPermanentDesignationEvent g object d gained evIdx?) := by
  unfold applyPermanentDesignationEvent
  split
  · cases d with
    | ringBearer =>
      dsimp only
      split
      · split
        · exact PreservesStateInv.of_modifyPlayer ..
        · exact PreservesStateInv.refl g
      · split <;> exact PreservesStateInv.refl g
    | goaded _ _ | prepared | harnessed | saddled | solved | suspected | monstrous _
    | classLevel _ | echoUnpaid | renowned =>
      exact PreservesStateInv.of_setObjectAt ..
  · split <;> exact PreservesStateInv.refl g

private theorem applyPermanentEvent_preserves (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat := none) :
    PreservesStateInv g (g.applyPermanentEvent e evIdx?) := by
  cases e with
  | tapped _ _ _ | untapped _ | phasedOut _ _ | phasedIn _ _ =>
    exact applyPermanentTapPhaseEvent_preserves g _
  | transformed _ _ | turnedFaceUp _ | turnedFaceDown _ | notedManaType _ _
  | exerted _ _ | exertCleared _ _ | chosenCopyName _ _
  | regenerationShieldAdded _ | regenerationShieldConsumed _
  | regenerationShieldsCleared _ =>
    exact applyPermanentFaceExertEvent_preserves g _
  | connived _ _ | explored _ _ _ | exiledWhileActivating _ _ _ _
  | evolved _ _ | trained _ _ | mentored _ _ | exploited _ _ _ | mutated _ _ =>
    exact PreservesStateInv.refl g
  | paired a b ctrl =>
    unfold applyPermanentEvent
    have hstep : ∀ (g0 : Game) (oid partner : ObjectId),
        PreservesStateInv g0 (match h : g0.findObjectIdx? oid with
          | some i =>
            let o := g0.objects[i]'(g0.findObjectIdx?_lt oid i h)
            g0.setObjectAt i
              { o with status := { o.status with pairedWith := some partner, pairedController := some ctrl } }
              (g0.findObjectIdx?_lt oid i h) rfl rfl
          | none => g0) := by
      intro g0 oid partner
      split
      · exact PreservesStateInv.of_setObjectAt ..
      · exact PreservesStateInv.refl g0
    exact PreservesStateInv.trans (hstep g a b) (hstep _ b a)
  | unpaired a b =>
    unfold applyPermanentEvent
    have hstep : ∀ (g0 : Game) (oid partner : ObjectId),
        PreservesStateInv g0 (match h : g0.findObjectIdx? oid with
          | some i =>
            let o := g0.objects[i]'(g0.findObjectIdx?_lt oid i h)
            if o.status.pairedWith == some partner then
              g0.setObjectAt i
                { o with status := { o.status with pairedWith := none, pairedController := none } }
                (g0.findObjectIdx?_lt oid i h) rfl rfl
            else g0
          | none => g0) := by
      intro g0 oid partner
      split
      · dsimp only
        split
        · exact PreservesStateInv.of_setObjectAt ..
        · exact PreservesStateInv.refl g0
      · exact PreservesStateInv.refl g0
    exact PreservesStateInv.trans (hstep g a b) (hstep _ b a)
  | protectorChanged battle prot? =>
    unfold applyPermanentEvent
    dsimp only
    split
    · exact PreservesStateInv.of_setObjectAt ..
    · exact PreservesStateInv.refl g
  | becamePlotted _ _ =>
    unfold applyPermanentEvent
    dsimp only
    split
    · exact PreservesStateInv.of_setObjectAt ..
    · exact PreservesStateInv.refl g
  | doorChanged target _ _ _ _ =>
    unfold applyPermanentEvent
    dsimp only
    split
    · exact PreservesStateInv.of_setObjectAt ..
    · exact PreservesStateInv.refl g
  | counters target kind delta _ =>
    exact applyPermanentCounterEvent_preserves g target kind delta evIdx?
  | attached _ _ _ | unattached _ _ | attachedToPlayer _ _ _ _ | unattachedFromPlayer _ _ =>
    exact applyPermanentAttachEvent_preserves g _ evIdx?
  | designation eo d active =>
    exact applyPermanentDesignationEvent_preserves g eo d active evIdx?

private theorem applyDamageEvent_preserves (g : Game) (e : DamageEvent) :
    PreservesStateInv g (g.applyDamageEvent e) := by
  cases e with
  | dealt _ | prevented _ _ _ => exact PreservesStateInv.refl g
  | marked _ _ =>
    unfold applyDamageEvent; dsimp only; split
    · exact PreservesStateInv.of_setObjectAt ..
    · exact PreservesStateInv.refl g
  | markedCleared ids =>
    unfold applyDamageEvent; dsimp only
    apply PreservesStateInv.of_foldl
    intro acc id
    split
    · exact PreservesStateInv.of_setObjectAt ..
    · exact PreservesStateInv.refl acc
  | markedRemoved _ _ =>
    unfold applyDamageEvent; dsimp only; split
    · exact PreservesStateInv.of_setObjectAt ..
    · exact PreservesStateInv.refl g

private theorem applyLifeEvent_preserves (g : Game) (e : LifeEvent) :
    PreservesStateInv g (g.applyLifeEvent e) := by
  unfold applyLifeEvent
  dsimp only
  split <;> (split; (split <;> exact PreservesStateInv.refl g); exact PreservesStateInv.refl g)

private theorem applyPlayerManaEvent_preserves (g : Game) (e : PlayerEvent) :
    PreservesStateInv g (applyPlayerManaEvent g e) := by
  unfold applyPlayerManaEvent
  split <;> first
    | (split <;> exact PreservesStateInv.refl g)
    | exact PreservesStateInv.refl g

private theorem applyPlayerLibraryEvent_preserves (g : Game) (e : PlayerEvent) :
    PreservesStateInv g (applyPlayerLibraryEvent g e) := by
  unfold applyPlayerLibraryEvent
  split <;> first
    | (split; (split <;> exact PreservesStateInv.refl g); exact PreservesStateInv.refl g)
    | (split <;> exact PreservesStateInv.refl g)
    | exact PreservesStateInv.refl g

private theorem applyPlayerRingMonarchDesignationEvent_preserves (g : Game) (e : PlayerEvent) :
    PreservesStateInv g (applyPlayerRingMonarchDesignationEvent g e) := by
  unfold applyPlayerRingMonarchDesignationEvent
  split <;> first
    | (split <;> exact PreservesStateInv.refl g)
    | exact PreservesStateInv.refl g

private theorem applyPlayerLifecycleEvent_preserves (g : Game) (e : PlayerEvent) :
    PreservesStateInv g (applyPlayerLifecycleEvent g e) := by
  unfold applyPlayerLifecycleEvent
  split <;> first
    | (split <;> exact PreservesStateInv.refl g)
    | exact PreservesStateInv.refl g

private theorem applyPlayerStatusEvent_preserves (g : Game) (e : PlayerEvent) :
    PreservesStateInv g (applyPlayerStatusEvent g e) := by
  unfold applyPlayerStatusEvent
  split <;> first
    | exact applyPlayerRingMonarchDesignationEvent_preserves g _
    | exact applyPlayerLifecycleEvent_preserves g _

private theorem applyPlayerEvent_preserves (g : Game) (e : PlayerEvent) :
    PreservesStateInv g (g.applyPlayerEvent e) := by
  unfold applyPlayerEvent
  split <;> first
    | exact applyPlayerManaEvent_preserves g _
    | exact applyPlayerLibraryEvent_preserves g _
    | exact applyPlayerStatusEvent_preserves g _
    | exact PreservesStateInv.refl g

private theorem applyTriggerQueueEvent_preserves (g : Game) (e : TriggerQueueEvent)
    (evIdx? : Option Nat := none) :
    PreservesStateInv g (g.applyTriggerQueueEvent e evIdx?) := by
  cases e with
  | triggered _ _ _ _ | modeChosen _ _ => exact PreservesStateInv.refl g
  | putOnStack stackObj source controller spec =>
    unfold applyTriggerQueueEvent; dsimp only; split
    · exact PreservesStateInv.refl g
    · exact PreservesStateInv.of_putObject g _

private theorem applyZoneEvent_preserves (g : Game) (e : ZoneEvent)
    (evIdx? : Option Nat := none) :
    PreservesStateInv g (g.applyZoneEvent e evIdx?) := by
  cases e with
  | moved before after fromZone toZone _ _ entersWith libPos =>
    unfold applyZoneEvent applyZoneMovedEvent; dsimp only
    split
    · refine PreservesStateInv.trans ?_ (PreservesStateInv.of_insertIntoZoneList _ _ (toZone.toOwnerZone after.owner) libPos)
      refine PreservesStateInv.trans ?_ (PreservesStateInv.of_remapPerpetualEffects _ _ _)
      refine PreservesStateInv.trans (g2 := _) ?_ (by
        split
        · apply PreservesStateInv.of_foldl
          intro acc eid
          split
          · split
            · exact PreservesStateInv.of_setObjectAt ..
            · exact PreservesStateInv.refl acc
          · exact PreservesStateInv.refl acc
        · exact PreservesStateInv.refl _)
      refine PreservesStateInv.trans ?_ (PreservesStateInv.of_replaceObjectMoved _ _ _)
      exact PreservesStateInv.of_stripFromZoneList g _ fromZone
    · split
      · refine PreservesStateInv.trans ?_ (PreservesStateInv.of_insertIntoZoneList _ _ (toZone.toOwnerZone after.owner) libPos)
        have hremap : ∀ (st : Game) (nid : ObjectId),
            PreservesStateInv st
              (match before.id with
               | some bid => st.remapPerpetualEffects bid nid
               | none => st) := by
          intro st nid
          cases before.id with
          | none => exact PreservesStateInv.refl st
          | some bid => exact PreservesStateInv.of_remapPerpetualEffects st bid nid
        refine PreservesStateInv.trans ?_ (hremap _ _)
        refine PreservesStateInv.trans ?_ (PreservesStateInv.of_putObject _ _)
        cases before.id with
        | none => exact PreservesStateInv.refl g
        | some bid => exact PreservesStateInv.of_stripFromZoneList g bid fromZone
      · exact PreservesStateInv.refl g
  | created object controller =>
    unfold applyZoneEvent applyZoneCreatedEvent; dsimp only
    refine PreservesStateInv.trans ?_ (PreservesStateInv.of_insertIntoZoneList _ _ _ _)
    exact PreservesStateInv.of_putObject g _
  | ceasedToExist object =>
    unfold applyZoneEvent applyZoneCeasedEvent; dsimp only
    cases object.id with
    | none => exact PreservesStateInv.refl g
    | some id =>
      refine PreservesStateInv.trans ?_ (PreservesStateInv.of_removeObjectById _ id)
      refine PreservesStateInv.trans ?_ (PreservesStateInv.of_prunePerpetualEffects _ id)
      refine PreservesStateInv.trans ?_ (PreservesStateInv.of_stripFromZoneList _ id object.zone)
      cases g.findObject? id with
      | none => exact PreservesStateInv.refl g
      | some cur => exact PreservesStateInv.of_stripFromZoneList g id cur.zone

private theorem applyStackObjectEvent_preserves (g : Game) (e : StackObjectEvent)
    (evIdx? : Option Nat := none) :
    PreservesStateInv g (g.applyStackObjectEvent e evIdx?) := by
  cases e with
  | resolved _ | removedOnResolution _ => exact PreservesStateInv.refl g
  | copied _ _ _ =>
    unfold applyStackObjectEvent; dsimp only
    exact PreservesStateInv.of_putObject g _

private theorem applyCombatEvent_preserves (g : Game) (e : CombatEvent) :
    PreservesStateInv g (g.applyCombatEvent e) := by
  cases e with
  | attackersDeclared _ decls =>
    unfold applyCombatEvent; dsimp only
    apply PreservesStateInv.of_foldl
    intro acc ⟨attacker, target⟩
    split
    · exact PreservesStateInv.of_setObjectAt ..
    · exact PreservesStateInv.refl acc
  | becameAttacking _ _ =>
    unfold applyCombatEvent; dsimp only; split
    · exact PreservesStateInv.of_setObjectAt ..
    · exact PreservesStateInv.refl g
  | blockersDeclared _ decls =>
    unfold applyCombatEvent; dsimp only
    apply PreservesStateInv.of_foldl
    intro acc ⟨blocker, attackerId⟩
    split
    · exact PreservesStateInv.of_setObjectAt ..
    · exact PreservesStateInv.refl acc
  | becameBlocked _ _ =>
    unfold applyCombatEvent; dsimp only; split
    · exact PreservesStateInv.of_setObjectAt ..
    · exact PreservesStateInv.refl g
  | addedBlockers _ _ _ _ => exact PreservesStateInv.refl g
  | remainedUnblocked _ => exact PreservesStateInv.refl g
  | damageAssigned _ _ _ =>
    unfold applyCombatEvent; dsimp only; split <;> exact PreservesStateInv.refl g
  | removedFromCombat _ =>
    unfold applyCombatEvent; dsimp only; split
    · exact PreservesStateInv.of_setObjectAt ..
    · exact PreservesStateInv.refl g

private theorem applyDelayedTriggerEvent_preserves (g : Game) (e : DelayedTriggerEvent) :
    PreservesStateInv g (g.applyDelayedTriggerEvent e) := by
  cases e with
  | created _ => exact PreservesStateInv.refl g
  | consumed _ | expired _ =>
    unfold applyDelayedTriggerEvent; dsimp only; split <;> exact PreservesStateInv.refl g

private theorem applyTurnBeganEvent_preserves (g : Game) (priorLimit : Nat)
    (player : PlayerId) (extra : Bool) :
    PreservesStateInv g (applyTurnBeganEvent g priorLimit player extra) := by
  unfold applyTurnBeganEvent
  cases g.currentSharedTurnState (some priorLimit) with
  | mk seats seatsExtra =>
    dsimp -zeta only
    extract_lets _ sameShared dropLost restExtra nextPlayers g1
    have hg1 : PreservesStateInv g g1 := PreservesStateInv.refl g
    refine hg1.trans ?_
    split
    · exact PreservesStateInv.refl g1
    · exact PreservesStateInv.of_clearSummoningSickFor g1 player

private theorem applyPhaseBeganEvent_preserves (g : Game) (phase : Phase) :
    PreservesStateInv g (applyPhaseBeganEvent g phase) := by
  unfold applyPhaseBeganEvent; dsimp only
  (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> exact PreservesStateInv.refl g

private theorem applyExtraTurnAddedEvent_preserves (g : Game) (priorLimit : Nat)
    (player : PlayerId) (rule? : Option RuleModification) :
    PreservesStateInv g (applyExtraTurnAddedEvent g priorLimit player rule?) := by
  unfold applyExtraTurnAddedEvent; dsimp only
  exact PreservesStateInv.refl g

private theorem applyTurnStepPhaseEvent_preserves (g : Game) (e : TurnEvent) :
    PreservesStateInv g (applyTurnStepPhaseEvent g e) := by
  unfold applyTurnStepPhaseEvent
  split <;> first
    | exact PreservesStateInv.refl g
    | ((try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> exact PreservesStateInv.refl g)

private theorem applyTurnExtraAndDayNightEvent_preserves (g : Game) (e : TurnEvent) :
    PreservesStateInv g (applyTurnExtraAndDayNightEvent g e) := by
  unfold applyTurnExtraAndDayNightEvent
  split <;> first
    | exact PreservesStateInv.refl g
    | ((try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> exact PreservesStateInv.refl g)

private theorem applyTurnStepPhaseMiscEvent_preserves (g : Game) (e : TurnEvent) :
    PreservesStateInv g (applyTurnStepPhaseMiscEvent g e) := by
  unfold applyTurnStepPhaseMiscEvent
  split <;> first
    | exact applyTurnStepPhaseEvent_preserves g _
    | exact applyTurnExtraAndDayNightEvent_preserves g _
    | exact PreservesStateInv.refl g

private theorem applyTurnEvent_preserves (g : Game) (e : TurnEvent) :
    PreservesStateInv g (g.applyTurnEvent e) := by
  cases e with
  | turnBegan player extra => exact applyTurnBeganEvent_preserves g _ player extra
  | phaseBegan phase => exact applyPhaseBeganEvent_preserves g phase
  | extraTurnAdded player _ rule? => exact applyExtraTurnAddedEvent_preserves g _ player rule?
  | turnEnded _ | departedTurnSkipped _ | turnOrderReversed => exact PreservesStateInv.refl g
  | stepBegan _ _ | stepEnded _ | phaseEnded _ | extraStepAdded _ _
  | dayNightChanged _ | extraPhaseAdded _ _ _ _ _ _ =>
    exact applyTurnStepPhaseMiscEvent_preserves g _

private theorem applyCastEvent_preserves (g : Game) (e : CastEvent)
    (evIdx? : Option Nat := none) :
    PreservesStateInv g (g.applyCastEvent e evIdx?) := by
  cases e with
  | proposed _ _ | spellCast _ _ _ => exact PreservesStateInv.refl g
  | announced obj modes x costs =>
    unfold applyCastEvent applyCastAnnouncedEvent
    dsimp -zeta only
    extract_lets g1
    have hg1 : PreservesStateInv g g1 := by
      dsimp only [g1]
      split
      · exact PreservesStateInv.of_setObjectAt ..
      · exact PreservesStateInv.refl g
    refine hg1.trans ?_
    split
    · split <;> exact PreservesStateInv.refl g1
    · exact PreservesStateInv.refl g1
  | targeted _ _ _ _ =>
    unfold applyCastEvent applyCastTargetedEvent; dsimp only; split <;> exact PreservesStateInv.refl g
  | abilityActivated ability source player kind =>
    unfold applyCastEvent; dsimp only
    cases kind with
    | mana _ _ _ => exact PreservesStateInv.refl g
    | nonMana _ _ _ _ _ _ _ =>
      unfold applyCastNonManaActivatedEvent; dsimp only; split
      · exact PreservesStateInv.refl g
      · exact PreservesStateInv.of_putObject g _

private theorem applyMaterializeObject_preserves (g : Game) (obj : GameObject)
    (libPos : Option LibraryPosition) (evIdx? : Option Nat) :
    PreservesStateInv g (applyMaterializeObject g obj libPos evIdx?) := by
  unfold applyMaterializeObject; dsimp only
  refine PreservesStateInv.trans ?_ (PreservesStateInv.of_insertIntoZoneList _ _ _ libPos)
  exact PreservesStateInv.of_putObject g _

private theorem applyStackEntryChange_preserves (g : Game) (oid : ObjectId)
    (sc : StackEntryChange) :
    PreservesStateInv g (applyStackEntryChange g oid sc) := by
  unfold applyStackEntryChange; split <;> exact PreservesStateInv.refl g

private theorem applyObjectOrStackChange_preserves (g : Game) (c : EngineChange)
    (evIdx? : Option Nat) :
    PreservesStateInv g (applyObjectOrStackChange g c evIdx?) := by
  unfold applyObjectOrStackChange
  split <;> first
    | (split <;> exact PreservesStateInv.refl g)
    | exact applyMaterializeObject_preserves g _ _ evIdx?
    | (split; exact PreservesStateInv.of_setObjectAt ..; exact PreservesStateInv.refl g)
    | exact applyStackEntryChange_preserves g _ _
    | exact PreservesStateInv.refl g

private theorem applyProposalOrScopeChange_preserves (g : Game) (c : EngineChange) :
    PreservesStateInv g (applyProposalOrScopeChange g c) := by
  unfold applyProposalOrScopeChange
  split <;> first
    | exact PreservesStateInv.refl g
    | (split <;> exact PreservesStateInv.refl g)

private theorem applyTaskChange_preserves (g : Game) (c : EngineChange) :
    PreservesStateInv g (applyTaskChange g c) := by
  unfold applyTaskChange
  split <;> exact PreservesStateInv.refl g

private theorem applyBatchOrContChange_preserves (g : Game) (c : EngineChange) :
    PreservesStateInv g (applyBatchOrContChange g c) := by
  unfold applyBatchOrContChange
  split <;> first
    | exact PreservesStateInv.refl g
    | (split <;> exact PreservesStateInv.refl g)
    | exact PreservesStateInv.of_modifyTopFrame ..

private theorem applyTaskOrBatchChange_preserves (g : Game) (c : EngineChange) :
    PreservesStateInv g (applyTaskOrBatchChange g c) := by
  unfold applyTaskOrBatchChange
  split <;> first
    | exact applyTaskChange_preserves g _
    | exact applyBatchOrContChange_preserves g _

private theorem applyTurnPregameChangeA_preserves (g : Game) (c : EngineChange) :
    PreservesStateInv g (applyTurnPregameChangeA g c) := by
  unfold applyTurnPregameChangeA
  split <;> exact PreservesStateInv.refl g

private theorem applyTurnPregameChangeB_preserves (g : Game) (c : EngineChange) :
    PreservesStateInv g (applyTurnPregameChangeB g c) := by
  unfold applyTurnPregameChangeB
  split <;> first
    | exact PreservesStateInv.refl g
    | (repeat (split <;> try exact PreservesStateInv.refl g))

private theorem applyTurnPregameChange_preserves (g : Game) (c : EngineChange) :
    PreservesStateInv g (applyTurnPregameChange g c) := by
  unfold applyTurnPregameChange
  split <;> first
    | exact applyTurnPregameChangeA_preserves g _
    | exact applyTurnPregameChangeB_preserves g _

private theorem applyQueueLogChange_preserves (g : Game) (c : EngineChange) :
    PreservesStateInv g (applyQueueLogChange g c) := by
  unfold applyQueueLogChange
  split <;> first
    | exact PreservesStateInv.refl g
    | (split <;> exact PreservesStateInv.refl g)

private theorem applyPfeChange_preserves (g : Game) (c : EngineChange) :
    PreservesStateInv g (applyPfeChange g c) := by
  unfold applyPfeChange
  split <;> first
    | exact PreservesStateInv.refl g
    | (split <;> exact PreservesStateInv.refl g)

private theorem applyQueueLogPfeChange_preserves (g : Game) (c : EngineChange) :
    PreservesStateInv g (applyQueueLogPfeChange g c) := by
  unfold applyQueueLogPfeChange
  split <;> first
    | exact applyPfeChange_preserves g _
    | exact applyQueueLogChange_preserves g _

private theorem distinctObjectIds_toList_map_nodup {objs : Array GameObject}
    (hdist : DistinctObjectIds objs) : (objs.toList.map (·.id)).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hlt hEq
  simp only [List.length_map, Array.length_toList] at hi hj
  simp only [List.getElem_map, Array.getElem_toList] at hEq
  have := hdist i j hi hj hEq
  omega

private theorem distinctObjectIds_of_toList_map_nodup {objs : Array GameObject}
    (hnd : (objs.toList.map (·.id)).Nodup) : DistinctObjectIds objs := by
  intro i j hi hj hEq
  have hpw := List.pairwise_iff_getElem.mp hnd
  by_cases hlt : i < j
  · have h1 := hpw i j (by simpa using hi) (by simpa using hj) hlt
    simp only [List.getElem_map, Array.getElem_toList] at h1
    exact absurd hEq h1
  · by_cases hgt : j < i
    · have h1 := hpw j i (by simpa using hj) (by simpa using hi) hgt
      simp only [List.getElem_map, Array.getElem_toList] at h1
      exact absurd hEq.symm h1
    · omega

private theorem list_forIn_id_yield_distinct {α : Type}
    (xs : List GameObject) (init : α × Array GameObject)
    (step : GameObject → α × Array GameObject → Id (ForInStep (α × Array GameObject)))
    (hstep : ∀ o acc, ∃ acc', step o acc = pure (.yield acc') ∧
      (acc'.2 = acc.2 ∨ ∃ o', acc'.2 = acc.2.push o' ∧ o'.id = o.id))
    (hxs : (xs.map (·.id)).Nodup)
    (hinit : (init.2.toList.map (·.id)).Nodup)
    (hdisj : ∀ id ∈ init.2.toList.map (·.id), id ∉ xs.map (·.id)) :
    ((Id.run (ForIn.forIn xs init step)).2.toList.map (·.id)).Nodup := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons o os ih =>
    rcases List.nodup_cons.mp hxs with ⟨hnotMem, hnodupOs⟩
    rcases hstep o init with ⟨acc', hEq, hcase⟩
    have hrun : Id.run (ForIn.forIn (o :: os) init step) = Id.run (ForIn.forIn os acc' step) := by
      rw [List.forIn_cons, hEq]
      rfl
    rw [hrun]
    rcases hcase with heq2 | ⟨o', hpush, hid⟩
    · exact ih acc' hnodupOs (heq2 ▸ hinit)
        (fun id hidM hmemOs => hdisj id (heq2 ▸ hidM) (List.mem_cons_of_mem _ hmemOs))
    · have hoNotIn : o.id ∉ init.2.toList.map (·.id) := fun hin => hdisj o.id hin List.mem_cons_self
      have hnd' : (acc'.2.toList.map (·.id)).Nodup := by
        rw [hpush, Array.toList_push, List.map_append, List.map_singleton, hid]
        exact List.nodup_append.mpr ⟨hinit, List.pairwise_singleton _ _, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; intro hxy; subst hxy; exact hoNotIn hx⟩
      have hdisj' : ∀ id ∈ acc'.2.toList.map (·.id), id ∉ os.map (·.id) := by
        intro id hidM hmemOs
        rw [hpush, Array.toList_push, List.map_append, List.map_singleton, hid, List.mem_append, List.mem_singleton] at hidM
        rcases hidM with hin | rfl
        · exact hdisj id hin (List.mem_cons_of_mem _ hmemOs)
        · exact hnotMem hmemOs
      exact ih acc' hnodupOs hnd' hdisj'

private theorem applyRestartGame_preserves (g : Game) (startingPlayer : PlayerId)
    (keepExiled : Array (ObjectId × PlayerId)) (evIdx? : Option Nat := none) :
    PreservesStateInv g (applyRestartGame g startingPlayer keepExiled evIdx?) := by
  unfold applyRestartGame
  dsimp only [Id.run, pure, bind, Game.withObjects]
  refine ⟨rfl, fun hval hdist => ?_⟩
  suffices hdistNew : DistinctObjectIds _ by
    exact ⟨⟨StateIndex.rebuildObjects_valid g.stateIndex _ hdistNew,
      (StateIndex.rebuildObjects_preserves_eventsValid g.stateIndex _ g.events).mpr hval.2⟩,
      hdistNew⟩
  rw [← Array.forIn_toList]
  apply distinctObjectIds_of_toList_map_nodup
  refine list_forIn_id_yield_distinct g.objects.toList _ _ ?_
    (distinctObjectIds_toList_map_nodup hdist) List.nodup_nil (fun _ h => by cases h)
  intro o acc
  split
  · split
    · exact ⟨_, rfl, Or.inr ⟨_, rfl, rfl⟩⟩
    · split
      · exact ⟨_, rfl, Or.inr ⟨_, rfl, rfl⟩⟩
      · split
        · exact ⟨_, rfl, Or.inr ⟨_, rfl, rfl⟩⟩
        · split
          · exact ⟨_, rfl, Or.inr ⟨_, rfl, rfl⟩⟩
          · exact ⟨_, rfl, Or.inr ⟨_, rfl, rfl⟩⟩
  · exact ⟨_, rfl, Or.inl rfl⟩

private theorem applyEngineChange_preserves (g : Game) (c : EngineChange)
    (evIdx? : Option Nat := none) :
    PreservesStateInv g (g.applyEngineChange c evIdx?) := by
  cases c <;> simp only [applyEngineChange] <;> first
    | exact applyRestartGame_preserves g _ _ evIdx?
    | exact applyObjectOrStackChange_preserves g _ evIdx?
    | exact applyProposalOrScopeChange_preserves g _
    | exact PreservesStateInv.refl g
    | exact applyTaskOrBatchChange_preserves g _
    | exact applyTurnPregameChange_preserves g _
    | exact applyQueueLogPfeChange_preserves g _

private theorem applyRulesEvent_preserves (g : Game) (r : RulesEvent)
    (evIdx? : Option Nat := none) :
    PreservesStateInv g (g.applyRulesEvent r evIdx?) := by
  cases r with
  | zone e => exact applyZoneEvent_preserves g e evIdx?
  | permanent e => exact applyPermanentEvent_preserves g e evIdx?
  | damage e => exact applyDamageEvent_preserves g e
  | life e => exact applyLifeEvent_preserves g e
  | player e => exact applyPlayerEvent_preserves g e
  | turn e => exact applyTurnEvent_preserves g e
  | cast e => exact applyCastEvent_preserves g e evIdx?
  | triggerQueue e => exact applyTriggerQueueEvent_preserves g e evIdx?
  | stackObject e => exact applyStackObjectEvent_preserves g e evIdx?
  | combat e => exact applyCombatEvent_preserves g e
  | continuousEffect e => exact applyContinuousEffectEvent_preserves g e
  | delayedTrigger e => exact applyDelayedTriggerEvent_preserves g e

private theorem setPhasedFields_preserves (st : Game) (oid : ObjectId) (pIdx? : Option Nat)
    (pCtrl? : Option PlayerId) :
    PreservesStateInv st (setPhasedFields st oid pIdx? pCtrl?) := by
  unfold setPhasedFields
  split
  · exact PreservesStateInv.of_setObjectAt ..
  · exact PreservesStateInv.refl st

private theorem updatePhasedOutTracking_preserves (g g1 : Game) (c : GameChange)
    (evIdx? : Option Nat) :
    PreservesStateInv g1 (updatePhasedOutTracking g g1 c evIdx?) := by
  unfold updatePhasedOutTracking
  split
  · split
    · exact setPhasedFields_preserves ..
    · exact PreservesStateInv.refl g1
  · split
    · exact PreservesStateInv.refl g1
    · dsimp only; split
      · split
        · exact setPhasedFields_preserves ..
        · exact (setPhasedFields_preserves ..).trans (setPhasedFields_preserves ..)
      · exact (setPhasedFields_preserves ..).trans (setPhasedFields_preserves ..)
  · split
    · exact PreservesStateInv.refl g1
    · exact (setPhasedFields_preserves ..).trans (setPhasedFields_preserves ..)
  · split
    · dsimp only; split
      · exact setPhasedFields_preserves ..
      · exact (setPhasedFields_preserves ..).trans (setPhasedFields_preserves ..)
    · split
      · exact setPhasedFields_preserves ..
      · exact PreservesStateInv.refl g1
  · exact PreservesStateInv.refl g1

private theorem syncBattlefieldControlChanges_preserves (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat := none) :
    PreservesStateInv g2 (syncBattlefieldControlChanges g2 c preBf evIdx?) := by
  unfold syncBattlefieldControlChanges
  extract_lets nonInitMatId?
  apply PreservesStateInv.of_foldl
  intro gOut o'
  unfold syncBattlefieldControlChangesStep
  extract_lets res sick' cc' echo' echoIdx'
  split
  · split
    · exact PreservesStateInv.of_setObjectAt ..
    · exact PreservesStateInv.refl gOut
  · exact PreservesStateInv.refl gOut

private theorem applyChange_preserves (g : Game) (c : GameChange)
    (evIdx? : Option Nat := none) :
    PreservesStateInv g (g.applyChange c evIdx?) := by
  unfold applyChange
  extract_lets capturedExilePerms? mayAffectLayer2 preBf g1 g1' g2
  have hg1 : PreservesStateInv g g1 := by
    dsimp only [g1]
    cases c with
    | rules r => exact applyRulesEvent_preserves g r evIdx?
    | engine e => exact applyEngineChange_preserves g e evIdx?
  have hg1' : PreservesStateInv g1 g1' := by
    dsimp only [g1']
    cases capturedExilePerms? with
    | none => exact PreservesStateInv.refl g1
    | some p =>
      dsimp only; split
      · exact PreservesStateInv.of_setObjectAt ..
      · exact PreservesStateInv.refl g1
  have hg2 : PreservesStateInv g1' g2 :=
    updatePhasedOutTracking_preserves g g1' c evIdx?
  refine (hg1.trans (hg1'.trans hg2)).trans ?_
  split
  · exact PreservesStateInv.refl g2
  · exact syncBattlefieldControlChanges_preserves g2 c preBf evIdx?

/-! #### Public `StateIndex.Valid` / `DistinctObjectIds` / `events` Preservation Theorems (All 15 Reducers) -/

theorem applyContinuousEffectEvent_preserves_indexValid {g : Game} (e : ContinuousEffectEvent)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.applyContinuousEffectEvent e).stateIndex.Valid
      (g.applyContinuousEffectEvent e).objects (g.applyContinuousEffectEvent e).events :=
  ((applyContinuousEffectEvent_preserves g e).2 hval hdist).1

theorem applyPermanentEvent_preserves_indexValid {g : Game} (e : PermanentEvent)
    (evIdx? : Option Nat := none)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.applyPermanentEvent e evIdx?).stateIndex.Valid
      (g.applyPermanentEvent e evIdx?).objects (g.applyPermanentEvent e evIdx?).events :=
  ((applyPermanentEvent_preserves g e evIdx?).2 hval hdist).1

theorem applyDamageEvent_preserves_indexValid {g : Game} (e : DamageEvent)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.applyDamageEvent e).stateIndex.Valid
      (g.applyDamageEvent e).objects (g.applyDamageEvent e).events :=
  ((applyDamageEvent_preserves g e).2 hval hdist).1

theorem applyLifeEvent_preserves_indexValid {g : Game} (e : LifeEvent)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.applyLifeEvent e).stateIndex.Valid
      (g.applyLifeEvent e).objects (g.applyLifeEvent e).events :=
  ((applyLifeEvent_preserves g e).2 hval hdist).1

theorem applyPlayerEvent_preserves_indexValid {g : Game} (e : PlayerEvent)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.applyPlayerEvent e).stateIndex.Valid
      (g.applyPlayerEvent e).objects (g.applyPlayerEvent e).events :=
  ((applyPlayerEvent_preserves g e).2 hval hdist).1

theorem applyTriggerQueueEvent_preserves_indexValid {g : Game} (e : TriggerQueueEvent)
    (evIdx? : Option Nat := none)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.applyTriggerQueueEvent e evIdx?).stateIndex.Valid
      (g.applyTriggerQueueEvent e evIdx?).objects (g.applyTriggerQueueEvent e evIdx?).events :=
  ((applyTriggerQueueEvent_preserves g e evIdx?).2 hval hdist).1

theorem applyZoneEvent_preserves_indexValid {g : Game} (e : ZoneEvent)
    (evIdx? : Option Nat := none)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.applyZoneEvent e evIdx?).stateIndex.Valid
      (g.applyZoneEvent e evIdx?).objects (g.applyZoneEvent e evIdx?).events :=
  ((applyZoneEvent_preserves g e evIdx?).2 hval hdist).1

theorem applyStackObjectEvent_preserves_indexValid {g : Game} (e : StackObjectEvent)
    (evIdx? : Option Nat := none)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.applyStackObjectEvent e evIdx?).stateIndex.Valid
      (g.applyStackObjectEvent e evIdx?).objects (g.applyStackObjectEvent e evIdx?).events :=
  ((applyStackObjectEvent_preserves g e evIdx?).2 hval hdist).1

theorem applyCombatEvent_preserves_indexValid {g : Game} (e : CombatEvent)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.applyCombatEvent e).stateIndex.Valid
      (g.applyCombatEvent e).objects (g.applyCombatEvent e).events :=
  ((applyCombatEvent_preserves g e).2 hval hdist).1

theorem applyDelayedTriggerEvent_preserves_indexValid {g : Game} (e : DelayedTriggerEvent)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.applyDelayedTriggerEvent e).stateIndex.Valid
      (g.applyDelayedTriggerEvent e).objects (g.applyDelayedTriggerEvent e).events :=
  ((applyDelayedTriggerEvent_preserves g e).2 hval hdist).1

theorem applyTurnEvent_preserves_indexValid {g : Game} (e : TurnEvent)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.applyTurnEvent e).stateIndex.Valid
      (g.applyTurnEvent e).objects (g.applyTurnEvent e).events :=
  ((applyTurnEvent_preserves g e).2 hval hdist).1

theorem applyCastEvent_preserves_indexValid {g : Game} (e : CastEvent)
    (evIdx? : Option Nat := none)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.applyCastEvent e evIdx?).stateIndex.Valid
      (g.applyCastEvent e evIdx?).objects (g.applyCastEvent e evIdx?).events :=
  ((applyCastEvent_preserves g e evIdx?).2 hval hdist).1

theorem applyEngineChange_preserves_indexValid {g : Game} (c : EngineChange)
    (evIdx? : Option Nat := none)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.applyEngineChange c evIdx?).stateIndex.Valid
      (g.applyEngineChange c evIdx?).objects (g.applyEngineChange c evIdx?).events :=
  ((applyEngineChange_preserves g c evIdx?).2 hval hdist).1

theorem applyRulesEvent_preserves_indexValid {g : Game} (r : RulesEvent)
    (evIdx? : Option Nat := none)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.applyRulesEvent r evIdx?).stateIndex.Valid
      (g.applyRulesEvent r evIdx?).objects (g.applyRulesEvent r evIdx?).events :=
  ((applyRulesEvent_preserves g r evIdx?).2 hval hdist).1

theorem applyChange_preserves_indexValid {g : Game} (c : GameChange)
    (evIdx? : Option Nat := none)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.applyChange c evIdx?).stateIndex.Valid
      (g.applyChange c evIdx?).objects (g.applyChange c evIdx?).events :=
  ((applyChange_preserves g c evIdx?).2 hval hdist).1

theorem applyChange_preserves_distinctIds {g : Game} (c : GameChange)
    (evIdx? : Option Nat := none)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    DistinctObjectIds (g.applyChange c evIdx?).objects :=
  ((applyChange_preserves g c evIdx?).2 hval hdist).2

theorem applyChange_events (g : Game) (c : GameChange) (evIdx? : Option Nat := none) :
    (g.applyChange c evIdx?).events = g.events :=
  (applyChange_preserves g c evIdx?).1

/-! #### `applyTurnEvent` `pendingExtraSteps` Behavioral Contracts -/

theorem applyTurnEvent_stepBegan_pendingExtraSteps (g : Game) (st : Step) (ap : PlayerId) :
    (g.applyTurnEvent (.stepBegan st ap)).pendingExtraSteps =
      if g.pendingExtraSteps.back? == some st then g.pendingExtraSteps.pop
      else g.pendingExtraSteps := rfl

theorem applyTurnEvent_extraStepAdded_afterCurrent (g : Game) (st : Step)
    (hne : st ≠ .combatDamage) :
    (g.applyTurnEvent (.extraStepAdded st .afterCurrent)).pendingExtraSteps =
      g.pendingExtraSteps.push st := by
  have hneq : (st == .combatDamage) = false := by
    cases st <;> first | exact absurd rfl hne | rfl
  have hwhere : (StepAnchor.afterCurrent == StepAnchor.afterCurrent) = true := rfl
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnExtraAndDayNightEvent
  dsimp only
  simp only [hneq, hwhere, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem applyTurnEvent_turnBegan_clears_pendingExtraSteps (g : Game)
    (player : PlayerId) (extra : Bool)
    (hnew :
      let priorLimit :=
        match g.events.back? with
        | some last =>
          if last.change == .rules (.turn (.turnBegan player extra)) then g.events.size - 1
          else g.events.size
        | none => 0
      let (seats, seatsExtra) := g.currentSharedTurnState (some priorLimit)
      (if hseats : 0 < seats.size then
        extra == seatsExtra && g.areTeammates seats[0] player && !seats.contains player
       else false) = false) :
    (g.applyTurnEvent (.turnBegan player extra)).pendingExtraSteps = #[] := by
  unfold applyTurnEvent applyTurnBeganEvent
  dsimp only at hnew ⊢
  generalize g.currentSharedTurnState _ = st at hnew ⊢
  rcases st with ⟨seats, seatsExtra⟩
  dsimp only at hnew ⊢
  rw [hnew]
  simp [clearSummoningSickFor]

/-! ### 5. `Layers/ProposalCheckpoint.lean` Contracts -/

-- `Game.remapTaskDepth_le` is proved directly in `Mtg/Engine/Game/Layers/ProposalCheckpoint.lean`.

theorem restoreProposalCheckpoint_events_size (g : Game) (ckpt : ProposalCheckpoint) :
    (g.restoreProposalCheckpoint ckpt).events.size = min ckpt.eventsSize g.events.size := by
  unfold restoreProposalCheckpoint
  simp

theorem restoreProposalCheckpoint_preserves_indexValid {g : Game} {ckpt : ProposalCheckpoint}
    (hval : g.stateIndex.Valid g.objects g.events)
    (hdistEv : StateIndex.DistinctCreatedEffectIds g.events)
    (hdistCkpt : DistinctObjectIds ckpt.state.objects) :
    (g.restoreProposalCheckpoint ckpt).stateIndex.Valid
      (g.restoreProposalCheckpoint ckpt).objects
      (g.restoreProposalCheckpoint ckpt).events := by
  unfold restoreProposalCheckpoint
  dsimp only
  let evs := g.events.extract 0 (min ckpt.eventsSize g.events.size)
  let ix0 :=
    if h : evs.size ≤ g.stateIndex.indexedEventsSize then
      let truncated := g.stateIndex.truncateEvents evs.size h
      if truncated.indexedEventsSize == evs.size then truncated
      else g.stateIndex.rebuildEvents evs
    else g.stateIndex.rebuildEvents evs
  have hev0 : ix0.EventsValid evs := by
    dsimp only [ix0]
    split
    · rename_i hle
      split
      · rename_i hszEq
        have hevsEq : evs = g.events.extract 0 evs.size := by
          dsimp only [evs]
          simp [Nat.min_le_right]
        cases htm : g.stateIndex.turnsMonotonic with
        | true =>
          have htr := StateIndex.truncateEvents_valid hval.2 hdistEv htm hle
          rwa [← hevsEq] at htr
        | false =>
          have hsz := beq_iff_eq.mp hszEq
          by_cases hfull : evs.size = g.stateIndex.indexedEventsSize
          · have hfull' : evs.size = g.events.size := hfull.trans hval.2.1
            have hevsFull : evs = g.events := by
              rw [hevsEq, hfull']
              apply Array.ext <;> simp
            have htrId : g.stateIndex.truncateEvents evs.size hle = g.stateIndex := by
              unfold StateIndex.truncateEvents
              simp [hfull]
            rw [htrId, hevsFull]
            exact hval.2
          · by_cases hzero : evs.size = 0
            · have hevsEmpty : evs = #[] := by
                apply Array.ext
                · simp [hzero]
                · intro i hi _; omega
              have htrClear : g.stateIndex.truncateEvents evs.size hle = g.stateIndex.clearEventCaches := by
                unfold StateIndex.truncateEvents
                have hneB : (evs.size == g.stateIndex.indexedEventsSize) = false :=
                  beq_eq_false_iff_ne.mpr hfull
                rw [hneB]
                simp [hzero]
              rw [htrClear, hevsEmpty]
              exact StateIndex.clearEventCaches_valid g.stateIndex
            · have hpos : 0 < evs.size := Nat.pos_of_ne_zero hzero
              have hlt : evs.size < g.stateIndex.indexedEventsSize := by omega
              have hinv := StateIndex.truncateEvents_invalidates_nonmonotonic htm hpos hlt
              rw [hinv] at hsz
              omega
      · exact StateIndex.rebuildEvents_valid g.stateIndex evs
    · exact StateIndex.rebuildEvents_valid g.stateIndex evs
  refine ⟨StateIndex.rebuildObjects_valid ix0 ckpt.state.objects hdistCkpt, ?_⟩
  exact (StateIndex.rebuildObjects_preserves_eventsValid ix0 ckpt.state.objects evs).mpr hev0

theorem playersDepartedSinceCheckpoint_nodup (g : Game) (ckpt : ProposalCheckpoint)
    (extra : Array PlayerId := #[]) :
    (g.playersDepartedSinceCheckpoint ckpt extra).toList.Nodup := by
  unfold playersDepartedSinceCheckpoint
  dsimp only
  apply array_foldl_push_dedup_nodup
  have hinit : (#[] : Array PlayerId).toList.Nodup := List.Pairwise.nil
  exact array_foldl_inv (P := fun acc : Array PlayerId => acc.toList.Nodup)
    (fun acc pl hnd => by
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        have hnot : pl.id ∉ acc := fun hin => by
          have hc := Array.contains_iff_mem.mpr hin
          rw [hcond.2] at hc; cases hc
        exact array_push_nodup_rr hnd hnot
      · exact hnd)
    g.players #[] hinit

/-! ### 6. `TriggerMatch/Tasks.lean` Contracts -/

theorem pushStopDepth_monotone (g : Game) (depth : Nat) :
    g.activeStopDepth ≤ (g.pushStopDepth depth).activeStopDepth := by
  unfold pushStopDepth activeStopDepth
  simp only [Array.back?_push, Option.getD_some]
  exact Nat.le_max_left _ _

theorem pushStopDepth_le_tasks_size (g : Game) (depth : Nat)
    (houter : g.activeStopDepth ≤ g.tasks.size) :
    (g.pushStopDepth depth).activeStopDepth ≤ (g.pushStopDepth depth).tasks.size := by
  unfold pushStopDepth activeStopDepth
  simp only [Array.back?_push, Option.getD_some]
  exact Nat.max_le.mpr ⟨houter, Nat.min_le_right _ _⟩

theorem withFreshTaskScope_restores_base {α : Type} (g : Game) (f : Game → Game × α) :
    (g.withFreshTaskScope f).1.taskInsertBase =
      g.taskInsertBase.map (remapTaskInsertBase g.tasks (f { g with taskInsertBase := some g.tasks.size }).1.tasks) := by
  unfold withFreshTaskScope
  cases hf : f { g with taskInsertBase := some g.tasks.size } with
  | mk g1 res => rfl

theorem withFreshTaskScope_none_restores_none {α : Type} (g : Game) (f : Game → Game × α)
    (hnone : g.taskInsertBase = none) :
    (g.withFreshTaskScope f).1.taskInsertBase = none := by
  rw [withFreshTaskScope_restores_base, hnone]; rfl

theorem applyEngineEvent_events_size (g : Game) (e : GameEvent) :
    (g.applyEngineEvent e).events.size = g.events.size + 1 := by
  unfold applyEngineEvent
  split
  · dsimp only; rw [applyChange_events _ _ (some _)]; simp [pushEvent]
  · dsimp only; rw [applyChange_events _ _ (some _)]; simp [pushEvent]

theorem change_events_size (g : Game) (c : EngineChange) :
    (g.change c).events.size = g.events.size + 1 :=
  applyEngineEvent_events_size g (GameEvent.engine g.turnNumber c)

theorem changes_events_size (g : Game) (cs : Array EngineChange) :
    (g.changes cs).events.size = g.events.size + cs.size := by
  unfold changes
  rw [← Array.foldl_toList, ← Array.length_toList]
  have hlist : ∀ (ls : List EngineChange) (acc : Game),
      (ls.foldl Game.change acc).events.size = acc.events.size + ls.length := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons c rest ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (acc.change c), change_events_size]
      omega
  exact hlist cs.toList g

theorem applyEngineEvent_preserves_indexValid {g : Game} (e : GameEvent)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.applyEngineEvent e).stateIndex.Valid
      (g.applyEngineEvent e).objects (g.applyEngineEvent e).events := by
  unfold applyEngineEvent
  split
  · exact applyChange_preserves_indexValid _ _ (pushEvent_preserves_indexValid _ hval) hdist
  · exact applyChange_preserves_indexValid _ _ (pushEvent_preserves_indexValid _ hval) hdist

theorem applyEngineEvent_preserves_distinctIds {g : Game} (e : GameEvent)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    DistinctObjectIds (g.applyEngineEvent e).objects := by
  unfold applyEngineEvent
  split
  · exact applyChange_preserves_distinctIds _ _ (pushEvent_preserves_indexValid _ hval) hdist
  · exact applyChange_preserves_distinctIds _ _ (pushEvent_preserves_indexValid _ hval) hdist

theorem change_preserves_indexValid {g : Game} (c : EngineChange)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.change c).stateIndex.Valid (g.change c).objects (g.change c).events :=
  applyEngineEvent_preserves_indexValid _ hval hdist

theorem changes_preserves_indexValid {g : Game} (cs : Array EngineChange)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.changes cs).stateIndex.Valid (g.changes cs).objects (g.changes cs).events := by
  unfold changes
  refine (array_foldl_inv
    (P := fun acc => acc.stateIndex.Valid acc.objects acc.events ∧ DistinctObjectIds acc.objects)
    (fun acc c ⟨hv, hd⟩ =>
      ⟨change_preserves_indexValid c hv hd,
       applyEngineEvent_preserves_distinctIds _ hv hd⟩)
    cs g ⟨hval, hdist⟩).1

/-! #### `mergeStepOutcomeOverride` & Choice Delivery Contracts -/

theorem mergeStepOutcomeOverride_none (ov : StepOutcome) (appendObjects : Bool := false) :
    mergeStepOutcomeOverride none ov appendObjects = ov := rfl

theorem mergeStepOutcomeOverride_succeeded (prev ov : StepOutcome)
    (appendObjects : Bool := false) :
    (mergeStepOutcomeOverride (some prev) ov appendObjects).succeeded =
      (prev.succeeded || ov.succeeded) := rfl

theorem mergeStepOutcomeOverride_excessDamage_ge_left (prev ov : StepOutcome)
    (appendObjects : Bool := false) :
    prev.excessDamage ≤ (mergeStepOutcomeOverride (some prev) ov appendObjects).excessDamage :=
  Nat.le_max_left _ _

theorem mergeStepOutcomeOverride_excessDamage_ge_right (prev ov : StepOutcome)
    (appendObjects : Bool := false) :
    ov.excessDamage ≤ (mergeStepOutcomeOverride (some prev) ov appendObjects).excessDamage :=
  Nat.le_max_right _ _

theorem mergeStepOutcomeOverride_chosenSubtype? (prev ov : StepOutcome)
    (appendObjects : Bool := false) :
    (mergeStepOutcomeOverride (some prev) ov appendObjects).chosenSubtype? =
      (ov.chosenSubtype? <|> prev.chosenSubtype?) := rfl

theorem mergeStepOutcomeOverride_chosenColor? (prev ov : StepOutcome)
    (appendObjects : Bool := false) :
    (mergeStepOutcomeOverride (some prev) ov appendObjects).chosenColor? =
      (ov.chosenColor? <|> prev.chosenColor?) := rfl

theorem mergeStepOutcomeOverride_chosenParity? (prev ov : StepOutcome)
    (appendObjects : Bool := false) :
    (mergeStepOutcomeOverride (some prev) ov appendObjects).chosenParity? =
      (ov.chosenParity? <|> prev.chosenParity?) := rfl

theorem mergeStepOutcomeOverride_chosenName? (prev ov : StepOutcome)
    (appendObjects : Bool := false) :
    (mergeStepOutcomeOverride (some prev) ov appendObjects).chosenName? =
      (ov.chosenName? <|> prev.chosenName?) := rfl

theorem mergeStepOutcomeOverride_dieResult (prev ov : StepOutcome)
    (appendObjects : Bool := false) :
    (mergeStepOutcomeOverride (some prev) ov appendObjects).dieResult =
      if ov.dieResult == 0 then prev.dieResult else ov.dieResult := rfl

theorem mergeStepOutcomeOverride_appendObjects_movedCount (prev ov : StepOutcome) :
    (mergeStepOutcomeOverride (some prev) ov true).movedCount =
      prev.movedCount + ov.movedCount := rfl

theorem mergeStepOutcomeOverride_appendObjects_mem_iff (prev ov : StepOutcome) (id : ObjectId) :
    id ∈ (mergeStepOutcomeOverride (some prev) ov true).objects ↔
      id ∈ prev.objects ∨ id ∈ ov.objects := by
  unfold mergeStepOutcomeOverride
  dsimp only
  by_cases hemp : ov.objects.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hsz : ov.objects.size = 0 := by simpa [Array.isEmpty] using hemp
    have hnot : id ∉ ov.objects := fun hin => by
      obtain ⟨i, hi, _⟩ := Array.mem_iff_getElem.mp hin; omega
    simp [hnot]
  · simp only [hemp, ↓reduceIte]
    exact array_foldl_push_dedup_mem_iff ov.objects prev.objects id

theorem mergeStepOutcomeOverride_appendObjects_nodup {prev : StepOutcome} (ov : StepOutcome)
    (hnd : prev.objects.toList.Nodup) :
    (mergeStepOutcomeOverride (some prev) ov true).objects.toList.Nodup := by
  unfold mergeStepOutcomeOverride
  dsimp only
  split
  · exact hnd
  · exact array_foldl_push_dedup_nodup ov.objects prev.objects hnd

theorem updateTopInterp_preserves_indexValid {g : Game} (st' : InterpState)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.updateTopInterp st').stateIndex.Valid
      (g.updateTopInterp st').objects (g.updateTopInterp st').events := by
  unfold updateTopInterp
  split
  · exact change_preserves_indexValid _ hval hdist
  · exact hval

theorem modifyTopInterpCont_preserves_indexValid {g : Game}
    (f : InterpCont → Option InterpCont)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.modifyTopInterpCont f).stateIndex.Valid
      (g.modifyTopInterpCont f).objects (g.modifyTopInterpCont f).events := by
  unfold modifyTopInterpCont
  split
  · exact hval
  · split
    · exact hval
    · exact updateTopInterp_preserves_indexValid _ hval hdist

theorem deliverRandomIndex_preserves_indexValid {g : Game} (idx : Nat)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.deliverRandomIndex idx).stateIndex.Valid
      (g.deliverRandomIndex idx).objects (g.deliverRandomIndex idx).events := by
  unfold deliverRandomIndex
  split
  · split
    · exact updateTopInterp_preserves_indexValid _ hval hdist
    · split
      · exact change_preserves_indexValid _ hval hdist
      · exact hval
  · split
    · exact change_preserves_indexValid _ hval hdist
    · exact hval

theorem deliverPayLifeAmount_preserves_indexValid {g : Game} (amt : Nat)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.deliverPayLifeAmount amt).stateIndex.Valid
      (g.deliverPayLifeAmount amt).objects (g.deliverPayLifeAmount amt).events :=
  modifyTopInterpCont_preserves_indexValid _ hval hdist

theorem deliverRandomIndex_updates_top {g : Game} {st : InterpState}
    {action : RandomIndexAction} {prev? : Option Nat} (idx : Nat)
    (htop : g.topInterp? = some st)
    (hback : st.stack.back? = some (.afterRandomIndex action prev?)) :
    g.deliverRandomIndex idx =
      g.updateTopInterp { st with stack := st.stack.pop.push (.afterRandomIndex action (some idx)) } := by
  simp [deliverRandomIndex, htop, hback]

theorem deliverPayLifeAmount_updates_top {g : Game} {st : InterpState}
    {payer : PlayerId} {onYes onNo : Instruction} {cause : EventCause}
    {prev? : Option Nat} (amt : Nat)
    (htop : g.topInterp? = some st)
    (hback : st.stack.back? = some (.payAnyLifeStep payer onYes onNo cause prev?)) :
    g.deliverPayLifeAmount amt =
      g.updateTopInterp { st with stack := st.stack.pop.push (.payAnyLifeStep payer onYes onNo cause (some amt)) } := by
  simp [deliverPayLifeAmount, modifyTopInterpCont, htop, hback]

/-! ### 7. `TriggerMatch/Replay.lean` Deterministic Replay Contracts -/

theorem replayEventCore_events_eq (g : Game) (e : GameEvent) :
    (g.replayEventCore e).events = g.events.push e := by
  unfold replayEventCore
  dsimp only
  cases e with
  | engine _ _ _ =>
    exact applyChange_events (g.pushEvent _) _ _
  | rules _ _ _ _ =>
    exact applyChange_events (g.pushEvent _) _ _

theorem replayEvent_events_eq (g : Game) (e : GameEvent) :
    (g.replayEvent e).events = g.events.push e := by
  unfold replayEvent
  extract_lets g0
  have hpre : g0.events = g.events := by
    dsimp only [g0]
    split
    · split
      · rfl
      · split <;> rfl
    · rfl
  rw [replayEventCore_events_eq, hpre]

theorem replayEvent_events_size (g : Game) (e : GameEvent) :
    (g.replayEvent e).events.size = g.events.size + 1 := by
  rw [replayEvent_events_eq, Array.size_push]

private theorem replayEventCore_preserves_inv {g : Game} (e : GameEvent)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.replayEventCore e).stateIndex.Valid
      (g.replayEventCore e).objects (g.replayEventCore e).events ∧
    DistinctObjectIds (g.replayEventCore e).objects := by
  have h1 := pushEvent_preserves_indexValid e hval
  have h2 := (applyChange_preserves (g.pushEvent e) e.change (some g.events.size)).2 h1 hdist
  unfold replayEventCore
  dsimp only
  cases e with
  | engine _ _ _ => exact h2
  | rules _ _ _ _ => exact h2

theorem replayEvent_preserves_indexValid {g : Game} (e : GameEvent)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.replayEvent e).stateIndex.Valid
      (g.replayEvent e).objects (g.replayEvent e).events := by
  unfold replayEvent
  extract_lets g0
  have hpre : g0.objects = g.objects ∧ g0.stateIndex = g.stateIndex ∧ g0.events = g.events := by
    dsimp only [g0]
    split
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨ho, hi, he⟩ := hpre
  exact (replayEventCore_preserves_inv e (by rw [ho, hi, he]; exact hval) (by rw [ho]; exact hdist)).1

theorem replayEvent_preserves_distinctIds {g : Game} (e : GameEvent)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    DistinctObjectIds (g.replayEvent e).objects := by
  unfold replayEvent
  extract_lets g0
  have hpre : g0.objects = g.objects ∧ g0.stateIndex = g.stateIndex ∧ g0.events = g.events := by
    dsimp only [g0]
    split
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨ho, hi, he⟩ := hpre
  exact (replayEventCore_preserves_inv e (by rw [ho, hi, he]; exact hval) (by rw [ho]; exact hdist)).2

theorem replayEvents_events_eq (es : Array GameEvent) (init : Game := {}) :
    (replayEvents es init).events = init.events ++ es := by
  unfold replayEvents
  extract_lets neededStartIdxs
  split
  · rw [← Array.foldl_toList]
    have hfold : ∀ (ls : List GameEvent) (acc : Game),
        (ls.foldl Game.replayEventCore acc).events = acc.events ++ ls.toArray := by
      intro ls
      induction ls with
      | nil => intro acc; simp
      | cons e rest ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih, replayEventCore_events_eq]
        exact Array.toList_inj.mp (by simp)
    simpa using hfold es.toList init
  · rename_i initSnaps _
    rw [← Array.foldl_toList]
    let step : Game × Array (Nat × OpenBatchSnapshot) → GameEvent → Game × Array (Nat × OpenBatchSnapshot) :=
      fun (cur, snaps) e =>
        let curIdx := cur.events.size
        let snaps :=
          if neededStartIdxs.contains curIdx && !snaps.any (·.1 == curIdx) then
            snaps.push (curIdx, cur.captureOpenBatchSnapshot)
          else snaps
        let cur' :=
          match e with
          | .engine _ (.pauseBatch _ _ (some sIdx) none) _ =>
            match snaps.find? (·.1 == sIdx) with
            | some (_, snap) => ({ cur with openBatch := snap }).replayEventCore e
            | none => cur.replayEvent e
          | _ => cur.replayEventCore e
        (cur', snaps)
    have hstepEv : ∀ (st : Game × Array (Nat × OpenBatchSnapshot)) (e : GameEvent),
        (step st e).1.events = st.1.events.push e := by
      rintro ⟨cur, snaps⟩ e
      dsimp only [step]
      split
      · split
        · exact replayEventCore_events_eq { cur with openBatch := _ } _
        · exact replayEvent_events_eq cur _
      · exact replayEventCore_events_eq cur _
    have hfold : ∀ (ls : List GameEvent) (st : Game × Array (Nat × OpenBatchSnapshot)),
        (ls.foldl step st).1.events = st.1.events ++ ls.toArray := by
      intro ls
      induction ls with
      | nil => intro st; simp
      | cons e rest ih =>
        intro st
        simp only [List.foldl_cons]
        rw [ih, hstepEv]
        exact Array.toList_inj.mp (by simp)
    have hres := hfold es.toList (init, initSnaps)
    simp only [Array.toArray_toList] at hres
    exact hres

theorem replayEvents_preserves_indexValid {init : Game} (es : Array GameEvent)
    (hval : init.stateIndex.Valid init.objects init.events)
    (hdist : DistinctObjectIds init.objects) :
    (replayEvents es init).stateIndex.Valid
      (replayEvents es init).objects (replayEvents es init).events := by
  unfold replayEvents
  dsimp only
  split
  · exact (array_foldl_inv
      (P := fun acc => acc.stateIndex.Valid acc.objects acc.events ∧ DistinctObjectIds acc.objects)
      (fun acc e ⟨hv, hd⟩ => replayEventCore_preserves_inv e hv hd)
      es init ⟨hval, hdist⟩).1
  · exact (array_foldl_inv
      (P := fun st : Game × Array (Nat × OpenBatchSnapshot) =>
        st.1.stateIndex.Valid st.1.objects st.1.events ∧ DistinctObjectIds st.1.objects)
      (fun ⟨cur, snaps⟩ e ⟨hv, hd⟩ => by
        dsimp only
        split
        · split
          · exact replayEventCore_preserves_inv (g := { cur with openBatch := _ }) _ hv hd
          · exact ⟨replayEvent_preserves_indexValid _ hv hd,
                   replayEvent_preserves_distinctIds _ hv hd⟩
        · exact replayEventCore_preserves_inv _ hv hd)
      es (init, _) ⟨hval, hdist⟩).1

theorem replayEvent_matches_live_engine (g : Game) (t : Nat) (c : EngineChange)
    (batch : Option BatchId := none)
    (hmat : ∀ obj libPos, c = .materializeObject obj libPos true → (g.findObject? obj.id).isNone = true)
    (hpause : ∀ bid cause sIdx, c = .pauseBatch bid cause (some sIdx) none →
      g.openBatch.startIdx? = some sIdx ∨ g.events.size ≤ sIdx) :
    g.replayEvent (.engine t c batch) = g.applyEngineEvent (.engine t c batch) := by
  unfold replayEvent replayEventCore applyEngineEvent
  cases c with
  | materializeObject obj libPos isInitial =>
    dsimp only
    cases isInitial with
    | false => rfl
    | true =>
      have hnone := hmat obj libPos rfl
      simp [hnone]
  | pauseBatch bid cause startIdx? snap? =>
    cases startIdx? with
    | none => rfl
    | some sIdx =>
      cases snap? with
      | some _ => rfl
      | none =>
        dsimp only
        rcases hpause bid cause sIdx rfl with hsame | hge
        · simp [hsame]
        · by_cases heq : sIdx = g.events.size
          · simp [heq]
          · split
            · rfl
            · split
              · omega
              · rfl
  | _ => rfl

theorem replayEvent_matches_live_rules (g : Game) (t : Nat) (r : RulesEvent)
    (cause : EventCause) (batch : Option BatchId := none) :
    let e : GameEvent := .rules t r cause batch
    let live := (g.pushEvent e).applyChange (.rules r) (some g.events.size)
    let rep := g.replayEvent e
    rep.objects = live.objects ∧
    rep.players = live.players ∧
    rep.stateIndex = live.stateIndex ∧
    rep.events = live.events ∧
    rep.stack = live.stack ∧
    rep.activeEffects = live.activeEffects ∧
    rep.delayedTriggers = live.delayedTriggers ∧
    rep.step = live.step ∧
    rep.turnNumber = live.turnNumber ∧
    rep.tasks = live.tasks ∧
    rep.pending = live.pending ∧
    rep.result = live.result := by
  dsimp only
  unfold replayEvent replayEventCore
  dsimp only [GameEvent.change]
  generalize (g.pushEvent (.rules t r cause batch)).applyChange (.rules r) (some g.events.size) = st
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Game
end Mtg.Engine
