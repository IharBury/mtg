import Mtg.Engine.Game.StateBasedActions
import Mtg.Engine.Game.ResolutionHelpers
import Mtg.Engine.Game.Damage
import Mtg.Engine.Game.CombatAssignment
import Mtg.Engine.Proofs.RulesIndestructibleLayer6

/-!
# CR 702.12 Indestructible Destroy, SBA & Lethal-Damage Proofs (`Mtg.Engine.Proofs.RulesIndestructible`)

Re-exports `Mtg.Engine.Proofs.RulesIndestructibleLayer6` (AST, redundancy, keyword counters,
zone scope, LKI, face-down masking, and CR 613.1f Layer 6 proofs) and proves destroy
prevention, SBA lethal-damage victim exclusion, and lethal-damage calculation independence
(`Game/StateBasedActions.lean`, `Game/ResolutionHelpers.lean`, `Game/Damage.lean`,
`Game/CombatAssignment.lean`).
-/

namespace Mtg.Engine
namespace Game

/-! ### 5. CR 702.12b / CR 701.8a–c / CR 701.19 / CR 122.1c — Destroy Prevention (`Game.destroyPermanent` & `Game.destroyPermanentsLoop`) -/

private theorem logMsg_eq_struct (g : Game) (msg : String) :
    g.logMsg msg =
      { g.pushEvent (GameEvent.engine g.turnNumber (.logMsg msg)) with
        log := g.log.push msg } := by
  unfold logMsg change applyEngineEvent applyChange
  rfl

private theorem logMsg_objects (g : Game) (msg : String) :
    (g.logMsg msg).objects = g.objects := by
  rw [logMsg_eq_struct]; rfl

private theorem recordEvent_battlefieldIds (ix : StateIndex) (e : GameEvent) (evIdx : Nat) :
    (ix.recordEvent e evIdx).battlefieldIds = ix.battlefieldIds := by
  have hflags : (ix.recordEventFlags e).battlefieldIds = ix.battlefieldIds := by
    unfold StateIndex.recordEventFlags
    cases e.change with
    | rules re =>
      cases re with
      | cast ce =>
        cases ce with
        | proposed _ _ _ way =>
          cases way with
          | alternative s =>
            dsimp only
            by_cases h1 : (s == "evoke") = true
            · simp only [h1, ↓reduceIte]
            · simp only [h1, Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : (s == "blitz") = true
              · simp only [h2, ↓reduceIte]
              · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                by_cases h3 : (s == "dash") = true <;> simp only [h3, Bool.false_eq_true, ↓reduceIte]
          | _ => rfl
        | announced _ _ _ _ => rfl
        | _ => rfl
      | player pe =>
        cases pe with
        | drawFromEmptyAttempted _ => rfl
        | _ => rfl
      | continuousEffect ce =>
        cases ce with
        | created _ spec =>
          cases spec with
          | permission _ perm _ =>
            cases perm <;> rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | engine _ => rfl
  have hstep : ∀ ix0 : StateIndex,
      (match e.change with
        | .rules (.continuousEffect (.created eid _)) =>
          if eid.raw < stateIndexSlotCap then
            { ix0 with effectCreatedSlots := StateIndex.setSlot ix0.effectCreatedSlots eid.raw (evIdx + 1) }
          else
            { ix0 with effectCreatedOverflow := ix0.effectCreatedOverflow.insert eid evIdx }
        | _ => ix0).battlefieldIds = ix0.battlefieldIds := by
    intro ix0
    cases e.change with
    | rules re =>
      cases re with
      | continuousEffect ce =>
        cases ce with
        | created eid _ =>
          dsimp only
          by_cases hlt : eid.raw < stateIndexSlotCap <;> simp only [hlt, ↓reduceIte]
        | _ => rfl
      | _ => rfl
    | engine _ => rfl
  unfold StateIndex.recordEvent
  have hrec : ∀ ix1 : StateIndex, ix1.battlefieldIds = ix.battlefieldIds →
      (let t := e.turn
       if evIdx == 0 then
         let tr := (Array.replicate (t + 1) (0, 0)).set t (0, 1) (by simp)
         { ix1 with turnRanges := tr, turnsMonotonic := true, maxRecordedTurn := t, indexedEventsSize := 1 }
       else if ix1.turnsMonotonic && t ≥ ix1.maxRecordedTurn then
         if t == ix1.maxRecordedTurn then
           let tr :=
             if h : t < ix1.turnRanges.size then
               let (lo, _) := ix1.turnRanges[t]
               ix1.turnRanges.set t (lo, evIdx + 1) h
             else
               let grown := ix1.turnRanges ++ Array.replicate (t + 1 - ix1.turnRanges.size) (0, 0)
               grown.set t (evIdx, evIdx + 1) (by simp [grown]; omega)
           { ix1 with turnRanges := tr, indexedEventsSize := evIdx + 1 }
         else
           let tr :=
             if h : t < ix1.turnRanges.size then
               ix1.turnRanges.set t (evIdx, evIdx + 1) h
             else
               let grown := ix1.turnRanges ++ Array.replicate (t + 1 - ix1.turnRanges.size) (0, 0)
               grown.set t (evIdx, evIdx + 1) (by simp [grown]; omega)
           { ix1 with turnRanges := tr, maxRecordedTurn := t, indexedEventsSize := evIdx + 1 }
       else
         { ix1 with turnsMonotonic := false, indexedEventsSize := evIdx + 1 }).battlefieldIds =
      ix.battlefieldIds := by
    intro ix1 hix1
    dsimp only
    by_cases h0 : (evIdx == 0) = true
    · simp only [h0, ↓reduceIte]; exact hix1
    · simp only [h0]
      by_cases h1 : (ix1.turnsMonotonic && decide (e.turn ≥ ix1.maxRecordedTurn)) = true
      · simp only [h1, ↓reduceIte]
        by_cases h2 : (e.turn == ix1.maxRecordedTurn) = true <;> simp only [h2, ↓reduceIte] <;> exact hix1
      · simp only [h1]; exact hix1
  exact hrec _ ((hstep _).trans hflags)

private theorem rebuildEventsLoop_battlefieldIds (ix : StateIndex) (evs : Array GameEvent)
    (i : Nat) :
    (StateIndex.rebuildEventsLoop ix evs i).battlefieldIds = ix.battlefieldIds := by
  unfold StateIndex.rebuildEventsLoop
  split
  · rename_i hlt
    have hstep := recordEvent_battlefieldIds ix evs[i] i
    have ih := rebuildEventsLoop_battlefieldIds (ix.recordEvent evs[i] i) evs (i + 1)
    exact ih.trans hstep
  · rfl
termination_by evs.size - i

private theorem rebuildEvents_battlefieldIds (ix : StateIndex) (evs : Array GameEvent) :
    (ix.rebuildEvents evs).battlefieldIds = ix.battlefieldIds :=
  rebuildEventsLoop_battlefieldIds ix.clearEventCaches evs 0

private theorem logMsg_stateIndex_objFields (g : Game) (msg : String) :
    (g.logMsg msg).stateIndex.objCount = g.stateIndex.objCount ∧
    (g.logMsg msg).stateIndex.objSlots = g.stateIndex.objSlots ∧
    (g.logMsg msg).stateIndex.objOverflow = g.stateIndex.objOverflow ∧
    (g.logMsg msg).stateIndex.battlefieldIds = g.stateIndex.battlefieldIds := by
  rw [logMsg_eq_struct]
  dsimp only
  unfold pushEvent
  dsimp only
  split
  · have h := StateIndex.recordEvent_objFields g.stateIndex
      (GameEvent.engine g.turnNumber (.logMsg msg)) g.events.size
    exact ⟨h.1, h.2.1, h.2.2,
      recordEvent_battlefieldIds g.stateIndex
        (GameEvent.engine g.turnNumber (.logMsg msg)) g.events.size⟩
  · have h := StateIndex.rebuildEvents_objFields g.stateIndex
      (g.events.push (GameEvent.engine g.turnNumber (.logMsg msg)))
    exact ⟨h.1, h.2.1, h.2.2,
      rebuildEvents_battlefieldIds g.stateIndex
        (g.events.push (GameEvent.engine g.turnNumber (.logMsg msg)))⟩

private theorem logMsg_findObject? (g : Game) (msg : String) (id : ObjectId) :
    (g.logMsg msg).findObject? id = g.findObject? id := by
  have hix := logMsg_stateIndex_objFields g msg
  have hobjs := logMsg_objects g msg
  unfold findObject? findObjectIdx? StateIndex.findObjIdx?
  dsimp only
  rw [hobjs, hix.1, hix.2.1, hix.2.2.1]

private theorem logMsg_battlefield (g : Game) (msg : String) :
    (g.logMsg msg).battlefield = g.battlefield := by
  have hix := logMsg_stateIndex_objFields g msg
  have hobjs := logMsg_objects g msg
  unfold battlefield zoneObjects StateIndex.zoneIds?
  dsimp only
  rw [hobjs, hix.1, hix.2.2.2]
  simp only [logMsg_findObject?]

private theorem logMsg_players (g : Game) (msg : String) :
    (g.logMsg msg).players = g.players := by
  rw [logMsg_eq_struct]; rfl

private theorem logMsg_stack (g : Game) (msg : String) :
    (g.logMsg msg).stack = g.stack := by
  rw [logMsg_eq_struct]; rfl

private theorem logMsg_pending (g : Game) (msg : String) :
    (g.logMsg msg).pending = g.pending := by
  rw [logMsg_eq_struct]; rfl

private theorem logMsg_activeEffects (g : Game) (msg : String) :
    (g.logMsg msg).activeEffects = g.activeEffects := by
  rw [logMsg_eq_struct]; rfl

private theorem logMsg_tasks (g : Game) (msg : String) :
    (g.logMsg msg).tasks = g.tasks := by
  rw [logMsg_eq_struct]; rfl

private theorem logMsg_sbaPaused (g : Game) (msg : String) :
    (g.logMsg msg).sbaPaused = g.sbaPaused := by
  unfold sbaPaused
  rw [logMsg_pending]

private theorem logMsg_events (g : Game) (msg : String) :
    (g.logMsg msg).events = g.events.push (GameEvent.engine g.turnNumber (.logMsg msg)) := by
  rw [logMsg_eq_struct]; rfl

private theorem wasPermanentDestroyed_logMsg (g : Game) (msg : String) (id : ObjectId) :
    (g.logMsg msg).wasPermanentDestroyed id = g.wasPermanentDestroyed id := by
  unfold wasPermanentDestroyed
  rw [logMsg_events, Array.findSomeRev?_push]
  rfl

/-- CR 702.12b / 701.8a–b / 701.19: When no SBA replacement pause is active and no enclosing
batch is open (`g.currentBatch = none`), destroying an indestructible permanent does not
destroy it (even when `cantBeRegenerated = true`) and reduces strictly to logging the
indestructible message. -/
theorem destroyPermanent_of_indestructible (g : Game) (o : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hind : g.hasIndestructible o = true) :
    g.destroyPermanent o cause preBattlefield reason cantBeRegenerated =
      g.logMsg s!"{g.name o} is indestructible and isn't destroyed" := by
  unfold destroyPermanent
  simp only [hnotPaused, Bool.false_eq_true, ↓reduceIte]
  have hpre :
      (if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then
        let preG : Game :=
          { g.withObjects g.openBatch.objects with
            players := g.openBatch.players
            activeEffects := g.openBatch.effects
            stack := g.openBatch.stack }
        match preG.findObject? o.id with
        | some preO =>
          if preO.isOnBattlefield then (preG, preO) else (g, o)
        | none => (g, o)
      else (g, o)) = (g, o) := by
    simp [hnoBatch]
  change (let (checkG, checkO) :=
      if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then
        let preG : Game :=
          { g.withObjects g.openBatch.objects with
            players := g.openBatch.players
            activeEffects := g.openBatch.effects
            stack := g.openBatch.stack }
        match preG.findObject? o.id with
        | some preO =>
          if preO.isOnBattlefield then (preG, preO) else (g, o)
        | none => (g, o)
      else (g, o)
    if checkG.hasIndestructible checkO then
      g.logMsg s!"{g.name o} is indestructible and isn't destroyed"
    else _) = _
  rw [hpre]
  simp only [hind, ↓reduceIte]

/-- CR 702.12b / 701.8a–b: Even inside an open batch whose `openBatch.objects` snapshot is
empty, `Game.destroyPermanent` checks `g.hasIndestructible o` and refuses to destroy an
indestructible permanent. -/
theorem destroyPermanent_of_indestructible_openBatch_empty (g : Game) (o : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hempty : g.openBatch.objects = #[])
    (hind : g.hasIndestructible o = true) :
    g.destroyPermanent o cause preBattlefield reason cantBeRegenerated =
      g.logMsg s!"{g.name o} is indestructible and isn't destroyed" := by
  unfold destroyPermanent
  simp only [hnotPaused, Bool.false_eq_true, ↓reduceIte]
  have hpre :
      (if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then
        let preG : Game :=
          { g.withObjects g.openBatch.objects with
            players := g.openBatch.players
            activeEffects := g.openBatch.effects
            stack := g.openBatch.stack }
        match preG.findObject? o.id with
        | some preO =>
          if preO.isOnBattlefield then (preG, preO) else (g, o)
        | none => (g, o)
      else (g, o)) = (g, o) := by
    simp [hempty]
  change (let (checkG, checkO) :=
      if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then
        let preG : Game :=
          { g.withObjects g.openBatch.objects with
            players := g.openBatch.players
            activeEffects := g.openBatch.effects
            stack := g.openBatch.stack }
        match preG.findObject? o.id with
        | some preO =>
          if preO.isOnBattlefield then (preG, preO) else (g, o)
        | none => (g, o)
      else (g, o)
    if checkG.hasIndestructible checkO then
      g.logMsg s!"{g.name o} is indestructible and isn't destroyed"
    else _) = _
  rw [hpre]
  simp only [hind, ↓reduceIte]

/-- CR 702.12b / 608.2f / 704.3 / 701.8b: Inside an enclosing simultaneous batch, if `o.id`
existed on the battlefield in the pre-batch snapshot `preG` and had indestructible there,
`Game.destroyPermanent` does not destroy `o` (even if an earlier simultaneous destruction in
the same batch already removed an indestructible-granting permanent). -/
theorem destroyPermanent_of_preBatch_indestructible (g : Game) (o preO : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hbatch : g.currentBatch.isSome = true)
    (hne : g.openBatch.objects.isEmpty = false)
    (hfind :
      ({ g.withObjects g.openBatch.objects with
          players := g.openBatch.players
          activeEffects := g.openBatch.effects
          stack := g.openBatch.stack } : Game).findObject? o.id = some preO)
    (hbf : preO.isOnBattlefield = true)
    (hind :
      ({ g.withObjects g.openBatch.objects with
          players := g.openBatch.players
          activeEffects := g.openBatch.effects
          stack := g.openBatch.stack } : Game).hasIndestructible preO = true) :
    g.destroyPermanent o cause preBattlefield reason cantBeRegenerated =
      g.logMsg s!"{g.name o} is indestructible and isn't destroyed" := by
  unfold destroyPermanent
  simp only [hnotPaused, Bool.false_eq_true, ↓reduceIte]
  let preG : Game :=
    { g.withObjects g.openBatch.objects with
      players := g.openBatch.players
      activeEffects := g.openBatch.effects
      stack := g.openBatch.stack }
  have hpre :
      (if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then
        match preG.findObject? o.id with
        | some preO =>
          if preO.isOnBattlefield then (preG, preO) else (g, o)
        | none => (g, o)
      else (g, o)) = (preG, preO) := by
    have hfind' : preG.findObject? o.id = some preO := hfind
    simp only [hbatch, hne, Bool.not_false, Bool.and_self, ↓reduceIte, hfind', hbf]
  have hind' : preG.hasIndestructible preO = true := hind
  change (let (checkG, checkO) :=
      if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then
        match preG.findObject? o.id with
        | some preO =>
          if preO.isOnBattlefield then (preG, preO) else (g, o)
        | none => (g, o)
      else (g, o)
    if checkG.hasIndestructible checkO then
      g.logMsg s!"{g.name o} is indestructible and isn't destroyed"
    else _) = _
  rw [hpre]
  simp only [hind', ↓reduceIte]

/-- CR 702.12b / 701.8a–b: Destroying an indestructible permanent leaves `g.objects` completely
unchanged (it remains in its zone with its counters, shield counters, regeneration shields,
damage, and attachments untouched). -/
theorem destroyPermanent_preserves_objects_of_indestructible (g : Game) (o : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hind : g.hasIndestructible o = true) :
    (g.destroyPermanent o cause preBattlefield reason cantBeRegenerated).objects = g.objects := by
  rw [destroyPermanent_of_indestructible g o cause preBattlefield reason cantBeRegenerated
    hnotPaused hnoBatch hind]
  exact logMsg_objects g _

/-- CR 702.12b / 701.8a–b: Destroying an indestructible permanent leaves `g.findObject? id`
unchanged for every object ID (in particular, `o.id` stays on the battlefield with identical
status). -/
theorem destroyPermanent_preserves_findObject?_of_indestructible (g : Game) (o : GameObject)
    (id : ObjectId)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hind : g.hasIndestructible o = true) :
    (g.destroyPermanent o cause preBattlefield reason cantBeRegenerated).findObject? id =
      g.findObject? id := by
  rw [destroyPermanent_of_indestructible g o cause preBattlefield reason cantBeRegenerated
    hnotPaused hnoBatch hind]
  exact logMsg_findObject? g _ id

/-- CR 702.12b / 701.8a–b: Destroying an indestructible permanent leaves `g.battlefield`
unchanged. -/
theorem destroyPermanent_preserves_battlefield_of_indestructible (g : Game) (o : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hind : g.hasIndestructible o = true) :
    (g.destroyPermanent o cause preBattlefield reason cantBeRegenerated).battlefield =
      g.battlefield := by
  rw [destroyPermanent_of_indestructible g o cause preBattlefield reason cantBeRegenerated
    hnotPaused hnoBatch hind]
  exact logMsg_battlefield g _

/-- CR 702.12b / 701.8a–b: Destroying an indestructible permanent leaves `g.players`, `g.stack`,
`g.pending`, `g.activeEffects`, `g.tasks`, and `g.sbaPaused` unchanged (no graveyard ownership
list mutation, no replacement choice prompt, and no queued follow-up work). -/
theorem destroyPermanent_preserves_state_of_indestructible (g : Game) (o : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hind : g.hasIndestructible o = true) :
    let g' := g.destroyPermanent o cause preBattlefield reason cantBeRegenerated
    g'.players = g.players ∧
      g'.stack = g.stack ∧
      g'.pending = g.pending ∧
      g'.activeEffects = g.activeEffects ∧
      g'.tasks = g.tasks ∧
      g'.sbaPaused = g.sbaPaused := by
  dsimp only
  rw [destroyPermanent_of_indestructible g o cause preBattlefield reason cantBeRegenerated
    hnotPaused hnoBatch hind]
  exact ⟨logMsg_players g _, logMsg_stack g _, logMsg_pending g _,
    logMsg_activeEffects g _, logMsg_tasks g _, logMsg_sbaPaused g _⟩

/-- CR 702.12b / 701.8a–c / 122.1c: Destroying an indestructible permanent appends only a
single engine `.logMsg` event to `g.events`—emitting zero zone-movement,
regeneration-consumption, or shield-counter-removal rules events. -/
theorem destroyPermanent_events_of_indestructible (g : Game) (o : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hind : g.hasIndestructible o = true) :
    (g.destroyPermanent o cause preBattlefield reason cantBeRegenerated).events =
      g.events.push
        (GameEvent.engine g.turnNumber
          (.logMsg s!"{g.name o} is indestructible and isn't destroyed")) := by
  rw [destroyPermanent_of_indestructible g o cause preBattlefield reason cantBeRegenerated
    hnotPaused hnoBatch hind]
  exact logMsg_events g _

/-- CR 702.12b / 701.8a–c: Attempting to destroy an indestructible permanent leaves
`Game.wasPermanentDestroyed` unchanged for every object ID (in particular, a permanent not
previously destroyed is still not counted as `"destroyed this way"`). -/
theorem wasPermanentDestroyed_destroyPermanent_of_indestructible (g : Game) (o : GameObject)
    (id : ObjectId)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hind : g.hasIndestructible o = true) :
    (g.destroyPermanent o cause preBattlefield reason cantBeRegenerated).wasPermanentDestroyed
        id =
      g.wasPermanentDestroyed id := by
  rw [destroyPermanent_of_indestructible g o cause preBattlefield reason cantBeRegenerated
    hnotPaused hnoBatch hind]
  exact wasPermanentDestroyed_logMsg g _ id

/-- CR 702.12b / 701.8a–b: Running `Game.destroyPermanentsLoop` on a singleton indestructible
battlefield permanent `#[o.id]` (outside an open batch and not SBA-paused) does not destroy it,
leaving `objects`, `battlefield`, `findObject?`, `pending`, and `wasPermanentDestroyed`
unchanged. -/
theorem destroyPermanentsLoop_singleton_of_indestructible (g : Game) (o : GameObject)
    (logMsgAfter : Option String := none)
    (preBattlefield : Option (Array GameObject) := none)
    (cause : Option EventCause := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hfind : g.findObject? o.id = some o)
    (hbf : o.isOnBattlefield = true)
    (hind : g.hasIndestructible o = true) :
    let g' :=
      g.destroyPermanentsLoop #[o.id] logMsgAfter preBattlefield cause cantBeRegenerated
    g'.objects = g.objects ∧
      g'.battlefield = g.battlefield ∧
      g'.findObject? o.id = some o ∧
      g'.pending = g.pending ∧
      g'.wasPermanentDestroyed o.id = g.wasPermanentDestroyed o.id := by
  dsimp only
  have hloop :
      g.destroyPermanentsLoop #[o.id] logMsgAfter preBattlefield cause cantBeRegenerated =
        let g1 := g.logMsg s!"{g.name o} is indestructible and isn't destroyed"
        match logMsgAfter with
        | some msg => g1.logMsg msg
        | none => g1 := by
    unfold destroyPermanentsLoop
    simp only [hnotPaused, Bool.false_eq_true, ↓reduceIte, Array.size_singleton, Nat.lt_irrefl]
    have hdest := destroyPermanent_of_indestructible g o cause (some (preBattlefield.getD g.battlefield))
      none cantBeRegenerated hnotPaused hnoBatch hind
    have hnotPaused1 :
        (g.logMsg s!"{g.name o} is indestructible and isn't destroyed").sbaPaused = false := by
      rw [logMsg_sbaPaused, hnotPaused]
    simp [hfind, hbf, hdest, hnotPaused1, auraDestroyedByUmbraInOpenBatch, hnoBatch]
    cases logMsgAfter <;> rfl
  rw [hloop]
  cases logMsgAfter with
  | none =>
    refine ⟨logMsg_objects g _, logMsg_battlefield g _, ?_, logMsg_pending g _,
      wasPermanentDestroyed_logMsg g _ o.id⟩
    rw [logMsg_findObject?, hfind]
  | some msg =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [logMsg_objects, logMsg_objects]
    · rw [logMsg_battlefield, logMsg_battlefield]
    · rw [logMsg_findObject?, logMsg_findObject?, hfind]
    · rw [logMsg_pending, logMsg_pending]
    · rw [wasPermanentDestroyed_logMsg, wasPermanentDestroyed_logMsg]

/-! ### 6. CR 702.12b / CR 704.3 / CR 704.5f–h — State-Based Action Victim Selection (`Game.runSingleSbaPassWith`) -/

/-- Exact CR 704.5f–h / CR 702.12b specification of the creature-victim move list `victims`
computed against the pre-pass battlefield state `g` inside `Game.runSingleSbaPassWith`:
1. **Soundness**: every `m ∈ victims` corresponds to a battlefield creature `o ∈ g.battlefield`
   satisfying exactly one of CR 704.5f (toughness ≤ 0, `verb = some .put`), CR 704.5g (positive
   toughness, marked damage ≥ toughness, **not indestructible**, `verb = some .destroy`), or
   CR 704.5h (positive toughness, damage < toughness, dealt deathtouch damage since last SBA,
   **not indestructible**, `verb = some .destroy`).
2. **CR 704.5f completeness (indestructible-independent)**: every battlefield creature with
   toughness ≤ 0 produces a `.zeroOrLessToughness` move with `verb = some .put`, even if
   `g.hasIndestructible o = true`.
3. **CR 704.5g completeness (non-indestructible lethal damage)**: every non-indestructible
   battlefield creature with positive toughness and marked damage ≥ toughness produces a
   `.lethalDamage` move with `verb = some .destroy`.
4. **CR 704.5h completeness (non-indestructible deathtouch damage)**: every non-indestructible
   battlefield creature with positive toughness, marked damage < toughness, and
   `g.deathtouchDealtSinceLastSba o.id = true` produces a `.deathtouchDamage` move with
   `verb = some .destroy`.
5. **CR 702.12b / 704.5g–h indestructible exemption**: no `.lethalDamage` or `.deathtouchDamage`
   move in `victims` is ever emitted for an indestructible creature (every such move's witness
   `o ∈ g.battlefield` satisfies `g.hasIndestructible o = false`), and whenever every
   battlefield object matching `oid` has positive toughness and indestructible, `oid` does not
   appear in `victims` at all. -/
structure SbaCreatureVictimsSpec (g : Game) (victims : Array SbaGraveyardMove) : Prop where
  sound : ∀ m ∈ victims,
    ∃ o ∈ g.battlefield,
      o.id = m.objectId ∧
      g.isCreature o = true ∧
      ((g.toughness o ≤ 0 ∧ m.sba = .zeroOrLessToughness ∧ m.verb = some .put) ∨
       (0 < g.toughness o ∧ o.status.damage > 0 ∧ o.status.damage ≥ g.lethalDamageStat o ∧
         g.hasIndestructible o = false ∧
         m.sba = .lethalDamage ∧ m.verb = some .destroy) ∨
       (0 < g.toughness o ∧ ¬(o.status.damage > 0 ∧ o.status.damage ≥ g.lethalDamageStat o) ∧
         g.deathtouchDealtSinceLastSba o.id = true ∧
         g.hasIndestructible o = false ∧
         m.sba = .deathtouchDamage ∧ m.verb = some .destroy))
  zeroToughness_included : ∀ o ∈ g.battlefield,
    g.isCreature o = true → g.toughness o ≤ 0 →
    ∃ m ∈ victims,
      m.objectId = o.id ∧ m.sba = .zeroOrLessToughness ∧ m.verb = some .put
  lethalDamage_included : ∀ o ∈ g.battlefield,
    g.isCreature o = true → 0 < g.toughness o →
    o.status.damage > 0 → o.status.damage ≥ g.lethalDamageStat o →
    g.hasIndestructible o = false →
    ∃ m ∈ victims,
      m.objectId = o.id ∧ m.sba = .lethalDamage ∧ m.verb = some .destroy
  deathtouchDamage_included : ∀ o ∈ g.battlefield,
    g.isCreature o = true → 0 < g.toughness o →
    ¬(o.status.damage > 0 ∧ o.status.damage ≥ g.lethalDamageStat o) →
    g.deathtouchDealtSinceLastSba o.id = true → g.hasIndestructible o = false →
    ∃ m ∈ victims,
      m.objectId = o.id ∧ m.sba = .deathtouchDamage ∧ m.verb = some .destroy

/-- CR 702.12b / 704.5g–h: Every `.lethalDamage` or `.deathtouchDamage` move in a valid SBA
victim list has a non-indestructible, positive-toughness battlefield creature witness and uses
`verb = some .destroy`. -/
theorem SbaCreatureVictimsSpec.destroy_sba_requires_not_indestructible {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    {m : SbaGraveyardMove} (hm : m ∈ victims)
    (hkind : m.sba = .lethalDamage ∨ m.sba = .deathtouchDamage) :
    ∃ o ∈ g.battlefield,
      o.id = m.objectId ∧ g.isCreature o = true ∧ 0 < g.toughness o ∧
      g.hasIndestructible o = false ∧ m.verb = some .destroy := by
  rcases hspec.sound m hm with ⟨o, hbf, hid, hcr, hcase⟩
  rcases hcase with ⟨_, hz, _⟩ | ⟨ht, _, _, hind, _, hverb⟩ | ⟨ht, _, _, hind, _, hverb⟩
  · rcases hkind with hl | hd
    · rw [hz] at hl; exact StateBasedAction.noConfusion hl
    · rw [hz] at hd; exact StateBasedAction.noConfusion hd
  · exact ⟨o, hbf, hid, hcr, ht, hind, hverb⟩
  · exact ⟨o, hbf, hid, hcr, ht, hind, hverb⟩

/-- CR 702.12b / 704.5g–h: If every battlefield object with ID `oid` is indestructible (or not
a positive-toughness creature) with positive toughness when a creature, then `oid` is absent
from `victims` altogether—ignoring both CR 704.5g lethal damage and CR 704.5h deathtouch
damage. -/
theorem SbaCreatureVictimsSpec.indestructible_pos_toughness_not_mem {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (oid : ObjectId)
    (hall : ∀ o ∈ g.battlefield, o.id = oid →
      g.isCreature o = true → 0 < g.toughness o ∧ g.hasIndestructible o = true) :
    ∀ m ∈ victims, m.objectId ≠ oid := by
  intro m hm heq
  rcases hspec.sound m hm with ⟨o, hbf, hid, hcr, hcase⟩
  have hoid : o.id = oid := hid.trans heq
  rcases hall o hbf hoid hcr with ⟨htpos, hind⟩
  rcases hcase with ⟨htle, _, _⟩ | ⟨_, _, _, hnoInd, _, _⟩ | ⟨_, _, _, hnoInd, _, _⟩
  · omega
  · exact Bool.noConfusion (hnoInd.symm.trans hind)
  · exact Bool.noConfusion (hnoInd.symm.trans hind)

/-- CR 702.12b / 704.5g–h (under `Game.DistinctObjectIds`): An indestructible battlefield
creature `o` with `0 < g.toughness o` is never included in `victims`, regardless of how much
damage is marked on it (`o.status.damage ≥ g.toughness o`) and regardless of whether a source
with deathtouch dealt damage to it (`g.deathtouchDealtSinceLastSba o.id = true`). -/
theorem SbaCreatureVictimsSpec.indestructible_creature_excluded_of_distinctIds {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (hdist : DistinctObjectIds g.objects)
    (o : GameObject) (hbf : o ∈ g.battlefield)
    (htpos : 0 < g.toughness o) (hind : g.hasIndestructible o = true)
    (hbfSub : ∀ x ∈ g.battlefield, x ∈ g.objects) :
    ∀ m ∈ victims, m.objectId ≠ o.id := by
  apply hspec.indestructible_pos_toughness_not_mem o.id
  intro x hxbf hxid _
  have hxeq : x = o := by
    rcases Array.mem_iff_getElem.mp (hbfSub x hxbf) with ⟨i, hi, rfl⟩
    rcases Array.mem_iff_getElem.mp (hbfSub o hbf) with ⟨j, hj, rfl⟩
    have hij : i = j := hdist i j hi hj hxid
    subst hij
    rfl
  subst hxeq
  exact ⟨htpos, hind⟩

/-- CR 704.5f / 702.12b: An indestructible battlefield creature with toughness `≤ 0` is STILL
included in `victims` with `sba = .zeroOrLessToughness` and `verb = some .put` (not
destruction). -/
theorem SbaCreatureVictimsSpec.indestructible_zero_toughness_still_dies {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (o : GameObject) (hbf : o ∈ g.battlefield)
    (hcr : g.isCreature o = true) (htle : g.toughness o ≤ 0)
    (_hind : g.hasIndestructible o = true) :
    ∃ m ∈ victims,
      m.objectId = o.id ∧ m.sba = .zeroOrLessToughness ∧ m.verb = some .put :=
  hspec.zeroToughness_included o hbf hcr htle

private theorem sbaCreatureVictimsSpec_filterMap (g : Game) :
    SbaCreatureVictimsSpec g
      (g.battlefield.filterMap (fun o =>
        if !g.isCreature o then none
        else
          let t := g.toughness o
          let lethalStat := g.lethalDamageStat o
          if t ≤ 0 then
            some {
              objectId := o.id
              reason := s!"{g.name o} dies (toughness {t})"
              verb := some .put
              sba := .zeroOrLessToughness
            }
          else if o.status.damage > 0 && o.status.damage ≥ lethalStat && !g.hasIndestructible o then
            some {
              objectId := o.id
              reason := s!"{g.name o} dies from lethal damage"
              verb := some .destroy
              sba := .lethalDamage
            }
          else if g.deathtouchDealtSinceLastSba o.id && !g.hasIndestructible o then
            some {
              objectId := o.id
              reason := s!"{g.name o} dies from deathtouch"
              verb := some .destroy
              sba := .deathtouchDamage
            }
          else none)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    rw [← Array.mem_toList_iff, Array.toList_filterMap, List.mem_filterMap] at hm
    rcases hm with ⟨o, hoMem, hfo⟩
    have hoBf : o ∈ g.battlefield := Array.mem_toList_iff.mp hoMem
    cases hcr : g.isCreature o with
    | false =>
      simp [hcr] at hfo
    | true =>
      simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfo
      by_cases htle : g.toughness o ≤ 0
      · simp only [htle, ↓reduceIte, Option.some.injEq] at hfo
        subst hfo
        exact ⟨o, hoBf, rfl, hcr, Or.inl ⟨htle, rfl, rfl⟩⟩
      · have htpos : 0 < g.toughness o := by omega
        simp only [htle, ↓reduceIte] at hfo
        by_cases hdmg : o.status.damage > 0 ∧ o.status.damage ≥ g.lethalDamageStat o
        · cases hind : g.hasIndestructible o with
          | true =>
            simp [hdmg.1, hdmg.2, hind] at hfo
          | false =>
            simp only [hdmg.1, hdmg.2, hind, Bool.not_false, Bool.and_true, decide_true, ↓reduceIte,
              Option.some.injEq] at hfo
            subst hfo
            exact ⟨o, hoBf, rfl, hcr, Or.inr (Or.inl ⟨htpos, hdmg.1, hdmg.2, hind, rfl, rfl⟩)⟩
        · have hdmgF : (decide (o.status.damage > 0) && decide (o.status.damage ≥ g.lethalDamageStat o)) = false := by
            by_cases h1 : o.status.damage > 0
            · have h2 : ¬(o.status.damage ≥ g.lethalDamageStat o) := fun h2 => hdmg ⟨h1, h2⟩
              simp [h1, h2]
            · simp [h1]
          simp only [hdmgF, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hfo
          cases hdt : g.deathtouchDealtSinceLastSba o.id with
          | false =>
            simp [hdt] at hfo
          | true =>
            cases hind : g.hasIndestructible o with
            | true =>
              simp [hdt, hind] at hfo
            | false =>
              simp only [hdt, hind, Bool.not_false, Bool.and_self, ↓reduceIte,
                Option.some.injEq] at hfo
              subst hfo
              exact ⟨o, hoBf, rfl, hcr, Or.inr (Or.inr ⟨htpos, hdmg, hdt, hind, rfl, rfl⟩)⟩
  · intro o hbf hcr htle
    refine ⟨{
      objectId := o.id
      reason := s!"{g.name o} dies (toughness {g.toughness o})"
      verb := some .put
      sba := .zeroOrLessToughness
    }, ?_, rfl, rfl, rfl⟩
    rw [← Array.mem_toList_iff, Array.toList_filterMap, List.mem_filterMap]
    refine ⟨o, Array.mem_toList_iff.mpr hbf, ?_⟩
    simp [hcr, htle]
  · intro o hbf hcr htpos hdmgPos hdmg hind
    have hnotle : ¬(g.toughness o ≤ 0) := by omega
    refine ⟨{
      objectId := o.id
      reason := s!"{g.name o} dies from lethal damage"
      verb := some .destroy
      sba := .lethalDamage
    }, ?_, rfl, rfl, rfl⟩
    rw [← Array.mem_toList_iff, Array.toList_filterMap, List.mem_filterMap]
    refine ⟨o, Array.mem_toList_iff.mpr hbf, ?_⟩
    simp [hcr, hnotle, hdmgPos, hdmg, hind]
  · intro o hbf hcr htpos hnodmg hdt hind
    have hnotle : ¬(g.toughness o ≤ 0) := by omega
    have hdmgF : (decide (o.status.damage > 0) && decide (o.status.damage ≥ g.lethalDamageStat o)) = false := by
      by_cases h1 : o.status.damage > 0
      · have h2 : ¬(o.status.damage ≥ g.lethalDamageStat o) := fun h2 => hnodmg ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
    refine ⟨{
      objectId := o.id
      reason := s!"{g.name o} dies from deathtouch"
      verb := some .destroy
      sba := .deathtouchDamage
    }, ?_, rfl, rfl, rfl⟩
    rw [← Array.mem_toList_iff, Array.toList_filterMap, List.mem_filterMap]
    refine ⟨o, Array.mem_toList_iff.mpr hbf, ?_⟩
    simp [hcr, hnotle, hdmgF, hdt, hind]

private theorem ite_else_congr {α : Type} {c : Prop} [Decidable c] {a b1 b2 : α}
    (h : b1 = b2) : (if c then a else b1) = (if c then a else b2) := by
  subst h; rfl

/-- CR 702.12b / 704.3 / 704.5f–h: Direct assumption-guarantee theorem on
`Game.runSingleSbaPassWith` itself: if `runSweep` is replaced by any `runSweep'` that agrees
with `runSweep` whenever `victims` satisfies `SbaCreatureVictimsSpec g0 victims` and
`preBf = g0.battlefield` (for the batch-entry state `g0`), then `runSingleSbaPassWith` produces
the exact same result under `runSweep` and `runSweep'`. In particular, `runSingleSbaPassWith`
never invokes `runSweep` with a `victims` list violating `SbaCreatureVictimsSpec`. -/
theorem runSingleSbaPassWith_congr_of_victims_spec (g : Game)
    (flushLinkedExile : Game → Game)
    (runSweep runSweep' : Game → Array SbaGraveyardMove → Array GameObject →
      Array SbaGraveyardMove → Array SbaGraveyardMove → Array ObjectId →
      Array ObjectId → Array ObjectId → Array (ObjectId × ObjectId) →
      Array (ObjectId × ObjectId) → Array (ObjectId × PlayerId × StateBasedAction) →
      Array (PlayerId × String × Array ObjectId) →
      Array SbaGraveyardMove →
      Bool → Game × (Bool × Bool))
    (hcongr : ∀ (g0 st : Game) victims pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves changed,
      SbaCreatureVictimsSpec g0 victims →
      runSweep st victims g0.battlefield pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves changed =
      runSweep' st victims g0.battlefield pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves changed) :
    g.runSingleSbaPassWith flushLinkedExile runSweep =
      g.runSingleSbaPassWith flushLinkedExile runSweep' := by
  unfold runSingleSbaPassWith
  apply ite_else_congr
  dsimp only
  have hinner : ∀ (f1 f2 : Game → Game × (Bool × Bool)),
      f1 = f2 →
      (let r := g.withBatchCoreReturn none f1
       let g1 := flushLinkedExile r.1
       (g1, r.2.1 || g1.sbaPaused)) =
      (let r := g.withBatchCoreReturn none f2
       let g1 := flushLinkedExile r.1
       (g1, r.2.1 || g1.sbaPaused)) := by
    intro f1 f2 hf; subst hf; rfl
  apply hinner
  funext g0
  apply congrArg
  funext _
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
          (sbaApplySoulbondUnpair g0.battlefield g0 false).2).2).2) = s4
  cases s4.1.decideGameIfFinished with
  | some _ => rfl
  | none =>
    dsimp only
    cases (s4.1.pending != Pending.none) with
    | true => rfl
    | false =>
      exact hcongr g0 _ _ _ _ _ _ _ _ _ _ _ _ _ (sbaCreatureVictimsSpec_filterMap g0)

/-! ### 7. CR 702.12b / CR 120.4a / CR 702.2c / CR 702.19b — Lethal Damage Calculation Independence -/

/-- CR 120.4a / 702.2c / 702.12b: For a non-planeswalker creature with no deathtouch damage
since the last SBA check, `Game.lethalDamageThreshold` depends strictly on remaining toughness
and whether the incoming source has deathtouch—even if the creature has indestructible
(`g.hasIndestructible o` is unconstrained). -/
theorem lethalDamageThreshold_creature_nonPW (g : Game) (o : GameObject) (deathtouch : Bool)
    (hcr : g.isCreature o = true) (hnpw : g.isPlaneswalker o = false)
    (hndt : g.deathtouchDealtSinceLastSba o.id = false) :
    g.lethalDamageThreshold o deathtouch =
      let rem := (g.lethalDamageStat o - o.status.damage).toNat
      if deathtouch then Nat.min rem 1 else rem := by
  unfold lethalDamageThreshold
  simp [hcr, hnpw, hndt]

/-- CR 702.19b / 702.2c / 702.12b: For a blocking creature with remaining lethal stat
`max (g.lethalDamageStat o - o.status.damage - damageAssignedTo already o.id) 0 > 0` and no prior
deathtouch combat damage assigned to it in `already`, `Game.lethalRemaining` returns `1` for a
deathtouch attacker and the remaining lethal stat otherwise—independently of whether the blocker
has indestructible (`g.hasIndestructible o` is unconstrained). -/
theorem lethalRemaining_indestructible_independent (g : Game) (o : GameObject)
    (already : Array CreatureCombatAssignment) (fromDeathtouch : Bool)
    (hpos : 0 < g.lethalDamageStat o - o.status.damage - damageAssignedTo already o.id)
    (hnoDt :
      already.any (fun a =>
        a.toCreatures.any (fun p => p.1 == o.id && p.2 > 0) &&
          match g.findObject? a.source with
          | some src => g.hasDeathtouch src
          | none => false) = false) :
    g.lethalRemaining o already fromDeathtouch =
      if fromDeathtouch then 1
      else g.lethalDamageStat o - o.status.damage - damageAssignedTo already o.id := by
  unfold lethalRemaining
  dsimp only
  have hmax : max (g.lethalDamageStat o - o.status.damage - damageAssignedTo already o.id) 0 =
      g.lethalDamageStat o - o.status.damage - damageAssignedTo already o.id := by
    omega
  have hne : (g.lethalDamageStat o - o.status.damage - damageAssignedTo already o.id == 0) = false :=
    beq_false_of_ne (by omega)
  rw [hmax, hne]
  simp only [Bool.false_or]
  split
  · rename_i h
    exact Bool.noConfusion (hnoDt.symm.trans h)
  · rfl

end Game
end Mtg.Engine
