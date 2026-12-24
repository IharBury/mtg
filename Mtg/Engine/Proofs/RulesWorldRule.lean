import Mtg.Engine.Game.StateBasedActions
import Mtg.Engine.Proofs.LayersLayer13
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.RulesCoreBase

/-!
# CR 205.4f & CR 704.5k World Rule & World Supertype Proofs (`Mtg.Engine.Proofs.RulesWorldRule`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 205.4f**
(*"Any permanent with the supertype 'world' is subject to the state-based action
for world permanents, also called the 'world rule' (see rule 704.5k)."*) and
**CR 704.5k** (*"If two or more permanents have the world supertype, all except
the one that has had the world supertype for the shortest amount of time are put
into their owners' graveyards. In the event of a tie for the shortest amount of
time, all are put into their owners' graveyards. This is called the 'world rule.'"*),
together with their interactions with **CR 110.1** (battlefield permanents only),
**CR 205.4a–b** (supertype independence from card types and subtypes),
**CR 400.7** (new object identity resets world acquisition timestamp on zone change),
**CR 612.2 / 613.1c** (Layer-3 text-change invariance), **CR 613.1d** (Layer-4
`TypeSetMod` supertype additions/removals), **CR 702.26b, d** (phased-out exclusion
and acquisition-timestamp preservation across phasing), **CR 704.3 / 704.7 / 704.8**
(simultaneous pre-pass SBA capture, non-destroy/non-sacrifice `ZoneVerb.put`
moves, and replacement-choice pause safety), **CR 708.2a** (face-down masking),
and **CR 734.1** (proposal reversal identity):

1. **CR 205.4a–b, f — `Supertype.world`, `TypeSetMod.apply`, & Layer-3 `HasTextChange`**:
   - `Supertype.world_englishName`, `Supertype.world_mem_all`, `Supertype.all_complete`
   - `TypeSetMod.applyTextChanges_supertypes_eq`, `TypeSetMod.applyTextChanges_removeSupertypes_eq`
   - `TypeSetMod.apply_set_preserves_supertypes_of_empty`, `TypeSetMod.apply_add_world_mem`,
     `TypeSetMod.apply_addDedup_world_mem`, `TypeSetMod.apply_remove_world_not_mem`
   - `eventCause_worldRule_ne_legendRule`, `eventCause_worldRule_ne_zeroOrLessToughness`,
     `eventCause_worldRule_ne_lethalDamage`, `eventCause_worldRule_ne_deathtouchDamage`
2. **CR 205.4f / 400.7 / 702.26d / 734.1 — Reducers, Zone Reset, Phasing Preservation, & Remap**:
   - `GameObject.applyChange_worldSupertypeSince`, `applyEngineChange_worldSupertypeSince_updates_target`
   - `applyPermanentTapPhaseEvent_phasedOut_preserves_worldSupertypeSince`,
     `applyPermanentTapPhaseEvent_phasedIn_preserves_worldSupertypeSince`
   - `materializeMovedObject_worldSupertypeSince_none`
   - `remapProposalObjectChange_worldSupertypeSince`
3. **CR 205.4f / 704.5k — Acquisition Timestamps & `closeBatchWorldSupertypes`**:
   - `worldSupertypeTimestamp_some`, `worldSupertypeTimestamp_none`,
     `worldSupertypeFallbackTs_batched`, `worldSupertypeFallbackTs_unbatched`
   - `closeBatchWorldSupertype_none_false_noop`, `closeBatchWorldSupertype_some_true_noop`,
     `closeBatchWorldSupertype_some_false_clears`,
     `closeBatchWorldSupertype_none_true_new_stamps_batchId`,
     `closeBatchWorldSupertype_none_true_preExisting_stamps_fallback`,
     `closeBatchWorldSupertypePhasedOut_alreadyStamped_noop`,
     `closeBatchWorldSupertypePhasedOut_fixture_preserves_fallback`
4. **CR 704.5k / 110.1 / 702.26b / 708.2a — `worldPermanents`, `worldRuleVictims`, & `worldRuleMoves`**:
   - `worldPermanents_mem_iff`, `worldPermanents_excludes_nonBattlefield`,
     `worldPermanents_excludes_phasedOut`, `supertypes_faceDown_clean_not_world`
   - `TsLt`, `maxTs_foldl_upper_bound`, `maxTs_foldl_mem_or_init`,
     `worldRuleVictims_empty_of_lt_two`, `worldRuleVictims_unique_newest_mem_iff`,
     `worldRuleVictims_tie_all`
   - `worldRuleVictims_pair_strict`, `worldRuleVictims_pair_strict_rev`,
     `worldRuleVictims_pair_tie`, `worldRuleVictims_triple_older_and_tied_newest`,
     `worldRuleVictims_triple_tied_older_and_unique_newest`
   - `worldRuleMoves_spec`, `worldRuleMoves_empty_of_lt_two`, `worldRuleMoves_nonDestroy_nonSacrifice`
5. **CR 704.3 / 704.5k / 704.7 / 704.8 — `runSingleSbaPassWith` & `finishSbaSweep`**:
   - `SbaWorldRuleSpec`, `sbaWorldRuleSpec_eval`, `runSingleSbaPassWith_congr_of_worldRuleSpec`
   - `finishSbaSweep_worldRule_empty`, `finishSbaSweep_worldRule_single_moves`,
     `finishSbaSweep_worldRule_skips_left_battlefield`,
     `finishSbaSweep_worldRule_pause_chains_remaining`
-/

namespace Mtg.Engine

private local instance instLawfulBEqSupertypeWR : LawfulBEq Supertype where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by
    cases a <;> rfl

private theorem zone_eq_battlefield_of_beq {z : Zone} (h : (z == .battlefield) = true) :
    z = .battlefield := by
  cases z <;> first | rfl | cases h

/-! ### 1. CR 205.4a–b, f — `Supertype.world`, `TypeSetMod.apply`, & Layer-3 `HasTextChange` -/

theorem Supertype.world_englishName : Supertype.world.englishName = "World" := rfl

theorem Supertype.world_mem_all : Supertype.world ∈ Supertype.all := by
  simp [Supertype.all]

theorem Supertype.all_complete (s : Supertype) : s ∈ Supertype.all := by
  cases s <;> simp [Supertype.all]

/-- CR 612.2 / 613.1c: Layer-3 text changes never modify `TypeSetMod.supertypes`. -/
theorem TypeSetMod.applyTextChanges_supertypes_eq (tcs : Array TextChange) (m : TypeSetMod) :
    (HasTextChange.applyTextChanges tcs m).supertypes = m.supertypes := by
  change (if tcs.isEmpty then m else
    { m with
      subtypes := HasTextChange.applyTextChanges tcs m.subtypes
      removeSubtypes := HasTextChange.applyTextChanges tcs m.removeSubtypes }).supertypes = m.supertypes
  split <;> rfl

/-- CR 612.2 / 613.1c: Layer-3 text changes never modify `TypeSetMod.removeSupertypes`. -/
theorem TypeSetMod.applyTextChanges_removeSupertypes_eq (tcs : Array TextChange) (m : TypeSetMod) :
    (HasTextChange.applyTextChanges tcs m).removeSupertypes = m.removeSupertypes := by
  change (if tcs.isEmpty then m else
    { m with
      subtypes := HasTextChange.applyTextChanges tcs m.subtypes
      removeSubtypes := HasTextChange.applyTextChanges tcs m.removeSubtypes }).removeSupertypes = m.removeSupertypes
  split <;> rfl

/-- CR 205.4b: Changing an object's card types or subtypes via `TypeSetMod` with
`mode := .set` and empty supertype lists preserves its existing supertypes (including `world`). -/
theorem TypeSetMod.apply_set_preserves_supertypes_of_empty (m : TypeSetMod)
    (hmode : m.mode = .set)
    (hadd : m.supertypes = #[])
    (hrem : m.removeSupertypes = #[])
    (ts : Array CardType) (subs : Array CardSubtype) (sups : Array Supertype) :
    (m.apply ts subs sups).2.2 = sups := by
  unfold TypeSetMod.apply
  rw [hmode, hadd, hrem]
  simp

private theorem foldl_pushDedup_mem_iff_wr {α : Type} [BEq α] [LawfulBEq α]
    (xs ys : Array α) (a : α) :
    a ∈ ys.foldl (fun acc x => if acc.contains x then acc else acc.push x) xs ↔
      a ∈ xs ∨ a ∈ ys := by
  rw [← Array.foldl_toList]
  have hlist : ∀ (ls : List α) (acc : Array α),
      a ∈ ls.foldl (fun acc x => if acc.contains x then acc else acc.push x) acc ↔
        a ∈ acc ∨ a ∈ ls := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      by_cases hcont : acc.contains x = true
      · simp only [hcont, ↓reduceIte]
        have hx : x ∈ acc := Array.contains_iff_mem.mp hcont
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hx
          · exact Or.inr h
      · simp only [hcont, Bool.false_eq_true, ↓reduceIte, Array.mem_push]
        constructor
        · rintro ((h | rfl) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr h
  simpa only [Array.mem_toList_iff] using hlist ys.toList xs

/-- CR 205.4b / 613.1d: Adding `Supertype.world` via `TypeSetMod` (`mode := .add`)
grants `.world` and preserves every other supertype not listed in `removeSupertypes`. -/
theorem TypeSetMod.apply_add_world_mem (m : TypeSetMod)
    (hmode : m.mode = .add)
    (hadd : Supertype.world ∈ m.supertypes)
    (ts : Array CardType) (subs : Array CardSubtype) (sups : Array Supertype) :
    Supertype.world ∈ (m.apply ts subs sups).2.2 := by
  unfold TypeSetMod.apply
  rw [hmode]
  exact (foldl_pushDedup_mem_iff_wr _ m.supertypes .world).mpr (Or.inr hadd)

/-- CR 205.4b / 613.1d: Adding `Supertype.world` via `TypeSetMod` (`mode := .addDedup`)
grants `.world` and preserves every other supertype not listed in `removeSupertypes`. -/
theorem TypeSetMod.apply_addDedup_world_mem (m : TypeSetMod)
    (hmode : m.mode = .addDedup)
    (hadd : Supertype.world ∈ m.supertypes)
    (ts : Array CardType) (subs : Array CardSubtype) (sups : Array Supertype) :
    Supertype.world ∈ (m.apply ts subs sups).2.2 := by
  unfold TypeSetMod.apply
  rw [hmode]
  exact (foldl_pushDedup_mem_iff_wr _ m.supertypes .world).mpr (Or.inr hadd)

/-- CR 205.4b / 613.1d: Removing `Supertype.world` via `removeSupertypes` (without
re-adding `.world`) strips `.world` while preserving all other supertypes. -/
theorem TypeSetMod.apply_remove_world_not_mem (m : TypeSetMod)
    (hmode : m.mode = .add)
    (hrem : Supertype.world ∈ m.removeSupertypes)
    (hnotadd : Supertype.world ∉ m.supertypes)
    (ts : Array CardType) (subs : Array CardSubtype) (sups : Array Supertype) :
    Supertype.world ∉ (m.apply ts subs sups).2.2 := by
  unfold TypeSetMod.apply
  rw [hmode]
  intro hmem
  rcases (foldl_pushDedup_mem_iff_wr _ m.supertypes .world).mp hmem with hleft | hright
  · have hne : m.removeSupertypes.isEmpty = false := by
      cases he : m.removeSupertypes.isEmpty with
      | false => rfl
      | true =>
        have h0 := Array.eq_empty_of_size_eq_zero (Array.isEmpty_iff_size_eq_zero.mp he)
        rw [h0] at hrem; simp at hrem
    rw [hne] at hleft
    simp only [Bool.false_eq_true, ↓reduceIte, Array.mem_filter, Bool.not_eq_true'] at hleft
    have hcont : m.removeSupertypes.contains .world = true := Array.contains_iff_mem.mpr hrem
    rw [hcont] at hleft
    cases hleft.2
  · exact hnotadd hright

/-- CR 704.5k vs CR 704.5j: `StateBasedAction.worldRule` has a distinct event cause
from `StateBasedAction.legendRule`. -/
theorem eventCause_worldRule_ne_legendRule :
    EventCause.stateBased .worldRule ≠ EventCause.stateBased .legendRule := by decide

/-- CR 704.5k vs CR 704.5f: `StateBasedAction.worldRule` has a distinct event cause
from `StateBasedAction.zeroOrLessToughness`. -/
theorem eventCause_worldRule_ne_zeroOrLessToughness :
    EventCause.stateBased .worldRule ≠ EventCause.stateBased .zeroOrLessToughness := by decide

/-- CR 704.5k vs CR 704.5g: `StateBasedAction.worldRule` has a distinct event cause
from `StateBasedAction.lethalDamage`. -/
theorem eventCause_worldRule_ne_lethalDamage :
    EventCause.stateBased .worldRule ≠ EventCause.stateBased .lethalDamage := by decide

/-- CR 704.5k vs CR 704.5h: `StateBasedAction.worldRule` has a distinct event cause
from `StateBasedAction.deathtouchDamage`. -/
theorem eventCause_worldRule_ne_deathtouchDamage :
    EventCause.stateBased .worldRule ≠ EventCause.stateBased .deathtouchDamage := by decide

namespace Game

/-! ### 2. CR 205.4f / 400.7 / 702.26d / 734.1 — Reducers, Zone Reset, Phasing, & Remap -/

/-- `GameObject.applyChange (.worldSupertypeSince v)` updates solely
`status.worldSupertypeSince` to `v`, preserving `id`, `zone`, `owner`, `printed`,
and all other status flags. -/
theorem GameObject.applyChange_worldSupertypeSince (o : GameObject) (v : Option (Nat × Nat)) :
    (o.applyChange (.worldSupertypeSince v)).status.worldSupertypeSince = v ∧
    (o.applyChange (.worldSupertypeSince v)).id = o.id ∧
    (o.applyChange (.worldSupertypeSince v)).zone = o.zone ∧
    (o.applyChange (.worldSupertypeSince v)).owner = o.owner ∧
    (o.applyChange (.worldSupertypeSince v)).printed = o.printed ∧
    (o.applyChange (.worldSupertypeSince v)).status.phasedOut = o.status.phasedOut ∧
    (o.applyChange (.worldSupertypeSince v)).status.faceDown = o.status.faceDown :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Applying `EngineChange.object oid (.worldSupertypeSince v)` to a game where
`g.findObjectIdx? oid = some i` sets `objects[i].status.worldSupertypeSince = v`,
leaves every other object entry untouched, and preserves `players`, `activeEffects`,
and `waitingTriggers`. -/
theorem applyEngineChange_worldSupertypeSince_updates_target (g : Game)
    (oid : ObjectId) (v : Option (Nat × Nat)) (i : Nat) (evIdx? : Option Nat)
    (hfind : g.findObjectIdx? oid = some i) :
    let g' := g.applyEngineChange (.object oid (.worldSupertypeSince v)) evIdx?
    ∃ hi : i < g'.objects.size,
      (g'.objects[i]'hi).status.worldSupertypeSince = v ∧
      (∀ (j : Nat) (hj : j < g.objects.size) (hj' : j < g'.objects.size),
        j ≠ i → g'.objects[j]'hj' = g.objects[j]'hj) ∧
      g'.players = g.players ∧
      g'.activeEffects = g.activeEffects ∧
      g'.waitingTriggers = g.waitingTriggers := by
  dsimp only [applyEngineChange, applyObjectOrStackChange]
  split
  · rename_i i' hEq
    have hieq : i' = i := by
      have h := hEq.symm.trans hfind
      injection h
    subst hieq
    have hi : i' < g.objects.size := g.findObjectIdx?_lt oid i' hfind
    refine ⟨by simp [Game.setObjectAt, hi], ?_, ?_, rfl, rfl, rfl⟩
    · simp [Game.setObjectAt, GameObject.applyChange]
    · intro j hj _ hne
      simp only [Game.setObjectAt]
      exact Array.getElem_set_ne hi hj (Ne.symm hne)
  · rename_i hEq
    exact absurd (hEq.symm.trans hfind) (by simp)

/-- CR 702.26d / 704.5k: Phasing a permanent out does not change how long it has
had the `world` supertype — `applyPermanentTapPhaseEvent (.phasedOut ..)` preserves
`status.worldSupertypeSince` identically across all objects. -/
theorem applyPermanentTapPhaseEvent_phasedOut_preserves_worldSupertypeSince (g : Game)
    (eo : EventObject) (indirectly : Bool) :
    let g' := g.applyPermanentTapPhaseEvent (.phasedOut eo indirectly)
    ∃ hsz : g'.objects.size = g.objects.size,
      ∀ (k : Nat) (hk : k < g.objects.size),
        (g'.objects[k]'(hsz ▸ hk)).status.worldSupertypeSince =
          (g.objects[k]'hk).status.worldSupertypeSince := by
  dsimp only [applyPermanentTapPhaseEvent]
  split
  · refine ⟨by simp [Game.setObjectAt], ?_⟩
    intro k hk
    simp only [Game.setObjectAt, Array.getElem_set]
    split
    · rename_i heq; subst heq; rfl
    · rfl
  · exact ⟨rfl, fun _ _ => rfl⟩

/-- CR 702.26d / 704.5k: Phasing a permanent back in does not reset how long it has
had the `world` supertype — `applyPermanentTapPhaseEvent (.phasedIn ..)` preserves
`status.worldSupertypeSince` identically across all objects. -/
theorem applyPermanentTapPhaseEvent_phasedIn_preserves_worldSupertypeSince (g : Game)
    (eo : EventObject) (indirectly : Bool) :
    let g' := g.applyPermanentTapPhaseEvent (.phasedIn eo indirectly)
    ∃ hsz : g'.objects.size = g.objects.size,
      ∀ (k : Nat) (hk : k < g.objects.size),
        (g'.objects[k]'(hsz ▸ hk)).status.worldSupertypeSince =
          (g.objects[k]'hk).status.worldSupertypeSince := by
  dsimp only [applyPermanentTapPhaseEvent]
  split
  · refine ⟨by simp [Game.setObjectAt], ?_⟩
    intro k hk
    simp only [Game.setObjectAt, Array.getElem_set]
    split
    · rename_i heq; subst heq; rfl
    · rfl
  · exact ⟨rfl, fun _ _ => rfl⟩

/-- CR 400.7 / 704.5k: Moving an object to any zone creates a new object with fresh
`status.worldSupertypeSince = none`, so a world permanent that leaves and re-enters
the battlefield starts a brand-new world-supertype acquisition time. -/
theorem materializeMovedObject_worldSupertypeSince_none (before after : EventObject)
    (toZone : Zone) (entersWith : CounterBag) (evIdx? : Option Nat)
    (newId : ObjectId) (ts : Nat) (printed : CardDef) (existing? : Option GameObject) :
    (materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).status.worldSupertypeSince =
      none := by
  unfold materializeMovedObject
  dsimp only
  have hwc : ∀ (s : Status) (cb : CounterBag),
      (if cb.isEmpty then s else s.withCounterBag cb).worldSupertypeSince = s.worldSupertypeSince := by
    intro s cb; split <;> rfl
  rw [hwc]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- CR 734.1: Reversal ID remapping leaves `ObjectChange.worldSupertypeSince` unchanged. -/
theorem remapProposalObjectChange_worldSupertypeSince (ro : ObjectId → ObjectId)
    (v : Option (Nat × Nat)) :
    remapProposalObjectChange ro (.worldSupertypeSince v) = .worldSupertypeSince v := rfl

/-! ### 3. CR 205.4f / 704.5k — Acquisition Timestamps & `closeBatchWorldSupertypes` -/

/-- When `Status.worldSupertypeSince = some ts`, `worldSupertypeTimestamp` returns `ts` directly. -/
theorem worldSupertypeTimestamp_some (g : Game) (o : GameObject) (ts : Nat × Nat)
    (h : o.status.worldSupertypeSince = some ts) :
    g.worldSupertypeTimestamp o = ts := by
  unfold worldSupertypeTimestamp; rw [h]

/-- When `Status.worldSupertypeSince = none`, `worldSupertypeTimestamp` falls back to
`worldSupertypeFallbackTs`. -/
theorem worldSupertypeTimestamp_none (g : Game) (o : GameObject)
    (h : o.status.worldSupertypeSince = none) :
    g.worldSupertypeTimestamp o = g.worldSupertypeFallbackTs o := by
  unfold worldSupertypeTimestamp; rw [h]

/-- When `o.entryEventIdx` points to a rules event tagged with `batch = some bid`,
`worldSupertypeFallbackTs` returns `(1, bid.raw)`, so simultaneously entering permanents
in the same batch receive equal timestamps and tie under CR 704.5k. -/
theorem worldSupertypeFallbackTs_batched (g : Game) (o : GameObject) (idx : Nat)
    (ev : GameEvent) (bid : BatchId)
    (hidx : o.entryEventIdx = some idx)
    (hev : g.events[idx]? = some ev)
    (hbid : ev.batch = some bid) :
    g.worldSupertypeFallbackTs o = (1, bid.raw) := by
  unfold worldSupertypeFallbackTs
  rw [hidx]
  simp only [hev, hbid]

/-- For an unbatched/direct-fixture object (`entryEventIdx = none`),
`worldSupertypeFallbackTs` falls back to `(0, o.timestamp)`. -/
theorem worldSupertypeFallbackTs_unbatched (g : Game) (o : GameObject)
    (hidx : o.entryEventIdx = none) :
    g.worldSupertypeFallbackTs o = (0, o.timestamp) := by
  unfold worldSupertypeFallbackTs
  rw [hidx]

/-- `closeBatchWorldSupertype` is a zero-event no-op on a non-world permanent with
no existing `worldSupertypeSince` stamp. -/
theorem closeBatchWorldSupertype_none_false_noop (pre : GameSnapshot) (batchId : BatchId)
    (acc : Game) (o : GameObject)
    (hnone : o.status.worldSupertypeSince = none)
    (hnotw : acc.hasSupertype o .world = false) :
    closeBatchWorldSupertype pre batchId acc o = acc := by
  unfold closeBatchWorldSupertype; rw [hnone, hnotw]

/-- `closeBatchWorldSupertype` is a zero-event no-op on a permanent that already had a
`worldSupertypeSince` stamp and still has the `world` supertype (preserving its earlier
acquisition timestamp). -/
theorem closeBatchWorldSupertype_some_true_noop (pre : GameSnapshot) (batchId : BatchId)
    (acc : Game) (o : GameObject) (ts : Nat × Nat)
    (hsome : o.status.worldSupertypeSince = some ts)
    (hw : acc.hasSupertype o .world = true) :
    closeBatchWorldSupertype pre batchId acc o = acc := by
  unfold closeBatchWorldSupertype; rw [hsome, hw]

/-- `closeBatchWorldSupertype` clears `worldSupertypeSince` to `none` when a previously
world permanent loses the `world` supertype (e.g. turned face down, transformed, copy
change, or Layer-4 supertype removal). -/
theorem closeBatchWorldSupertype_some_false_clears (pre : GameSnapshot) (batchId : BatchId)
    (acc : Game) (o : GameObject) (ts : Nat × Nat)
    (hsome : o.status.worldSupertypeSince = some ts)
    (hnotw : acc.hasSupertype o .world = false) :
    closeBatchWorldSupertype pre batchId acc o =
      pushInBatch batchId acc
        (GameEvent.engine acc.turnNumber (.object o.id (.worldSupertypeSince none))) := by
  unfold closeBatchWorldSupertype; rw [hsome, hnotw]

/-- `closeBatchWorldSupertype` stamps `(1, batchId.raw)` when a permanent newly enters
with or newly gains the `world` supertype during `batchId` (either absent from `pre` or
not a phased-in `world` permanent in `pre`). -/
theorem closeBatchWorldSupertype_none_true_new_stamps_batchId (pre : GameSnapshot)
    (batchId : BatchId) (acc : Game) (o : GameObject)
    (hnone : o.status.worldSupertypeSince = none)
    (hw : acc.hasSupertype o .world = true)
    (hnew : match pre.findObject? o.id with
      | some prev => (prev.isOnBattlefield && pre.hasSupertype prev .world) = false
      | none => True) :
    closeBatchWorldSupertype pre batchId acc o =
      pushInBatch batchId acc
        (GameEvent.engine acc.turnNumber (.object o.id (.worldSupertypeSince (some (1, batchId.raw))))) := by
  unfold closeBatchWorldSupertype
  rw [hnone, hw]
  dsimp only
  cases hpre : pre.findObject? o.id with
  | none => rfl
  | some prev =>
    rw [hpre] at hnew
    simp [hnew]

/-- `closeBatchWorldSupertype` stamps `pre.worldSupertypeFallbackTs prev` on an unstamped
permanent that was ALREADY phased in with `Supertype.world` in `pre`, preventing a
pre-existing direct-fixture world permanent from falsely tying with a world permanent
entering in `batchId`. -/
theorem closeBatchWorldSupertype_none_true_preExisting_stamps_fallback (pre : GameSnapshot)
    (batchId : BatchId) (acc : Game) (o prev : GameObject)
    (hnone : o.status.worldSupertypeSince = none)
    (hw : acc.hasSupertype o .world = true)
    (hpre : pre.findObject? o.id = some prev)
    (hbf : prev.isOnBattlefield = true)
    (hpw : pre.hasSupertype prev .world = true) :
    closeBatchWorldSupertype pre batchId acc o =
      pushInBatch batchId acc
        (GameEvent.engine acc.turnNumber
          (.object o.id (.worldSupertypeSince (some (pre.worldSupertypeFallbackTs prev))))) := by
  unfold closeBatchWorldSupertype
  rw [hnone, hw]
  dsimp only
  rw [hpre]
  simp only [hbf, hpw, Bool.and_self, ↓reduceIte]

/-- `closeBatchWorldSupertypePhasedOut` is a no-op when `prev` was already stamped. -/
theorem closeBatchWorldSupertypePhasedOut_alreadyStamped_noop (pre : GameSnapshot)
    (batchId : BatchId) (acc : Game) (prev : GameObject) (ts : Nat × Nat)
    (hsome : prev.status.worldSupertypeSince = some ts) :
    closeBatchWorldSupertypePhasedOut pre batchId acc prev = acc := by
  unfold closeBatchWorldSupertypePhasedOut
  rw [hsome]
  rfl

/-- CR 702.26d / 704.5k: When an unstamped direct-fixture world permanent phases out
during `batchId`, `closeBatchWorldSupertypePhasedOut` stamps its pre-batch fallback
timestamp so phasing back in later preserves its original earlier acquisition time. -/
theorem closeBatchWorldSupertypePhasedOut_fixture_preserves_fallback (pre : GameSnapshot)
    (batchId : BatchId) (acc : Game) (prev cur : GameObject)
    (hnonePrev : prev.status.worldSupertypeSince = none)
    (hfind : acc.findObject? prev.id = some cur)
    (hbfObj : cur.isBattlefieldObject = true)
    (hphasedOut : cur.isOnBattlefield = false)
    (hnoneCur : cur.status.worldSupertypeSince = none)
    (hpw : pre.hasSupertype prev .world = true) :
    closeBatchWorldSupertypePhasedOut pre batchId acc prev =
      pushInBatch batchId acc
        (GameEvent.engine acc.turnNumber
          (.object prev.id (.worldSupertypeSince (some (pre.worldSupertypeFallbackTs prev))))) := by
  unfold closeBatchWorldSupertypePhasedOut
  rw [hnonePrev]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hfind, hbfObj, hphasedOut,
    hnoneCur, hpw, Bool.not_false, Option.isNone_none, Bool.and_self]

/-! ### 4. CR 704.5k / 110.1 / 702.26b / 708.2a — `worldPermanents`, `worldRuleVictims`, & `worldRuleMoves` -/

/-- Exact membership characterization of `Game.worldPermanents`: a permanent in `preBf`
is a candidate world permanent iff it is phased in on the battlefield and has
`Supertype.world` after Layer 4 evaluation. -/
theorem worldPermanents_mem_iff (g : Game) (preBf : Array GameObject) (o : GameObject) :
    o ∈ g.worldPermanents preBf ↔
      o ∈ preBf ∧ o.isOnBattlefield = true ∧ g.hasSupertype o .world = true := by
  unfold worldPermanents
  rw [Array.mem_filter]
  simp only [Bool.and_eq_true]

/-- CR 110.1 / 704.5k: Objects not on the battlefield (hand, graveyard, exile, library,
stack, command) are never world-rule candidates. -/
theorem worldPermanents_excludes_nonBattlefield (g : Game) (preBf : Array GameObject)
    (o : GameObject) (hz : o.zone ≠ .battlefield) :
    o ∉ g.worldPermanents preBf := by
  rw [worldPermanents_mem_iff]
  rintro ⟨_, hbf, _⟩
  unfold GameObject.isOnBattlefield at hbf
  simp only [Bool.and_eq_true] at hbf
  exact hz (zone_eq_battlefield_of_beq hbf.1)

/-- CR 702.26b / 704.5k: Phased-out permanents are treated as though they do not exist
and are never world-rule candidates. -/
theorem worldPermanents_excludes_phasedOut (g : Game) (preBf : Array GameObject)
    (o : GameObject) (hpo : o.status.phasedOut = true) :
    o ∉ g.worldPermanents preBf := by
  rw [worldPermanents_mem_iff]
  rintro ⟨_, hbf, _⟩
  unfold GameObject.isOnBattlefield at hbf
  simp only [hpo, Bool.not_true, Bool.and_false] at hbf
  cases hbf

/-- CR 708.2a / 205.4f: On a clean battlefield without active Layer-4 type-changing
effects or Layer-4 supertype-modifying static abilities, a face-down permanent is masked
as a supertype-free 2/2 creature and does not have `Supertype.world`. -/
theorem supertypes_faceDown_clean_not_world (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = true)
    (hnf : o.status.faceDownForest = false)
    (hnc : o.status.faceDownCyberman = false := by rfl)
    (hnw : o.status.faceDownWard = false)
    (hnoEff : g.activeEffects = #[])
    (hnoStat : ∀ f : ContinuousModification → Bool,
      g.hasAnyL4StaticMatching o f false = false) :
    g.hasSupertype o .world = false := by
  unfold hasSupertype supertypes
  have hzone : o.zone = .battlefield := by
    unfold GameObject.isOnBattlefield at hbf
    simp only [Bool.and_eq_true] at hbf
    exact zone_eq_battlefield_of_beq hbf.1
  have hcopy : g.layerSummary.hasCopy = false := by
    unfold layerSummary; rw [hnoEff]; rfl
  have hbase : g.fastBaseCard false o =
      { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) } := by
    unfold fastBaseCard baseCard
    simp only [hfd, Bool.true_or, Bool.or_true, Bool.not_true, Bool.and_false, ↓reduceIte]
    exact copiableValues_faceDown g o hfd hnf hnc hnw (Or.inl hzone)
  simp only [hlki, hbf, hnoEff, Array.any_empty, Bool.and_false, Bool.false_eq_true,
    Bool.not_true, Bool.not_false, ↓reduceIte, hcopy, hnoStat, hbase]
  split
  · rw [← Array.contains_toList]; simp
  · rw [← Array.contains_toList]; simp

/-- Strict lexicographic order `<` on `(tier, key)` world-supertype timestamps:
`TsLt a b` means `a` acquired the world supertype strictly earlier than `b`
(so `b` has had it for a strictly shorter amount of time). -/
def TsLt (a b : Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

private theorem tsLt_ne {a b : Nat × Nat} (h : TsLt a b) : a ≠ b := by
  intro heq; subst heq; unfold TsLt at h; omega

private theorem maxTs_of_tsLt {a b : Nat × Nat} (h : TsLt a b) : maxTs a b = b := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  unfold TsLt at h
  unfold maxTs
  rcases h with h1 | ⟨h1, h2⟩
  · have hne : (a1 != b1) = true := bne_iff_ne.mpr (by omega)
    have hgt : ¬(a1 > b1) := by omega
    simp [hne, hgt]
  · subst h1
    have hge : ¬(a2 ≥ b2) := by omega
    simp [hge]

private theorem maxTs_of_tsLt_rev {a b : Nat × Nat} (h : TsLt b a) : maxTs a b = a := by
  rw [maxTs_comm]; exact maxTs_of_tsLt h

private theorem tsLe_trans_wr {a b c : Nat × Nat} (hab : TsLe a b) (hbc : TsLe b c) : TsLe a c := by
  unfold TsLe at *; omega

/-- `maxTs` folded over an array is an upper bound (in `TsLe`) for both the initial
accumulator and every element's timestamp. -/
theorem maxTs_foldl_upper_bound (g : Game) (xs : Array GameObject) (init : Nat × Nat) :
    let m := xs.foldl (fun acc o => Game.maxTs acc (g.worldSupertypeTimestamp o)) init
    TsLe init m ∧ ∀ o ∈ xs, TsLe (g.worldSupertypeTimestamp o) m := by
  dsimp only
  rw [← Array.foldl_toList]
  have hlist : ∀ (ls : List GameObject) (acc : Nat × Nat),
      let m := ls.foldl (fun a o => Game.maxTs a (g.worldSupertypeTimestamp o)) acc
      TsLe acc m ∧ ∀ o ∈ ls, TsLe (g.worldSupertypeTimestamp o) m := by
    intro ls
    induction ls with
    | nil =>
      intro acc
      exact ⟨Or.inr ⟨rfl, Nat.le_refl _⟩, fun _ h => nomatch h⟩
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons]
      have hrec := ih (Game.maxTs acc (g.worldSupertypeTimestamp x))
      refine ⟨tsLe_trans_wr (maxTs_le_left _ _) hrec.1, ?_⟩
      intro o ho
      rcases List.mem_cons.mp ho with rfl | hrest
      · exact tsLe_trans_wr (maxTs_le_right _ _) hrec.1
      · exact hrec.2 o hrest
  simpa only [Array.mem_toList_iff] using hlist xs.toList init

/-- `maxTs` folded over an array equals either `init` or the timestamp of some element
in `xs`. -/
theorem maxTs_foldl_mem_or_init (g : Game) (xs : Array GameObject) (init : Nat × Nat) :
    let m := xs.foldl (fun acc o => Game.maxTs acc (g.worldSupertypeTimestamp o)) init
    m = init ∨ ∃ o ∈ xs, g.worldSupertypeTimestamp o = m := by
  dsimp only
  rw [← Array.foldl_toList]
  have hlist : ∀ (ls : List GameObject) (acc : Nat × Nat),
      let m := ls.foldl (fun a o => Game.maxTs a (g.worldSupertypeTimestamp o)) acc
      m = acc ∨ ∃ o ∈ ls, g.worldSupertypeTimestamp o = m := by
    intro ls
    induction ls with
    | nil => intro acc; exact Or.inl rfl
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rcases ih (Game.maxTs acc (g.worldSupertypeTimestamp x)) with h | ⟨o, ho, heq⟩
      · have hlr : Game.maxTs acc (g.worldSupertypeTimestamp x) = acc ∨
            Game.maxTs acc (g.worldSupertypeTimestamp x) = g.worldSupertypeTimestamp x := by
          unfold Game.maxTs
          split <;> split <;> simp
        rcases hlr with hl | hr
        · exact Or.inl (h.trans hl)
        · exact Or.inr ⟨x, List.mem_cons_self, (h.trans hr).symm⟩
      · exact Or.inr ⟨o, List.mem_cons_of_mem x ho, heq⟩
  simpa only [Array.mem_toList_iff] using hlist xs.toList init

/-- CR 704.5k: When fewer than two permanents have the `world` supertype (0 or 1),
the world rule selects no victims. -/
theorem worldRuleVictims_empty_of_lt_two (g : Game) (worlds : Array GameObject)
    (hlt : worlds.size < 2) :
    g.worldRuleVictims worlds = #[] := by
  unfold worldRuleVictims
  simp [hlt]

/-- CR 704.5k (unique shortest-time survivor): When two or more permanents have the
`world` supertype and exactly one permanent attains the maximum acquisition timestamp
`maxTs`, `worldRuleVictims` selects every permanent in `worlds` EXCEPT that unique
newest permanent (regardless of controller). -/
theorem worldRuleVictims_unique_newest_mem_iff (g : Game) (worlds : Array GameObject)
    (hge : ¬(worlds.size < 2))
    (huniq :
      let firstTs := g.worldSupertypeTimestamp (worlds[0]'(by omega))
      let maxTs := worlds.foldl (fun acc o => Game.maxTs acc (g.worldSupertypeTimestamp o)) firstTs
      worlds.foldl (fun acc o => if g.worldSupertypeTimestamp o == maxTs then acc + 1 else acc) 0 = 1)
    (o : GameObject) :
    let firstTs := g.worldSupertypeTimestamp (worlds[0]'(by omega))
    let maxTs := worlds.foldl (fun acc o => Game.maxTs acc (g.worldSupertypeTimestamp o)) firstTs
    o ∈ g.worldRuleVictims worlds ↔ o ∈ worlds ∧ g.worldSupertypeTimestamp o ≠ maxTs := by
  dsimp only at huniq ⊢
  unfold worldRuleVictims
  simp only [hge, ↓reduceDIte, huniq, beq_self_eq_true, ↓reduceIte, Array.mem_filter, bne_iff_ne]

/-- CR 704.5k (tie for shortest time): When two or more permanents have the `world`
supertype and `newestCount ≠ 1` (i.e. two or more permanents tie for the maximum
acquisition timestamp `maxTs`), `worldRuleVictims` selects ALL permanents in `worlds`. -/
theorem worldRuleVictims_tie_all (g : Game) (worlds : Array GameObject)
    (hge : ¬(worlds.size < 2))
    (htie :
      let firstTs := g.worldSupertypeTimestamp (worlds[0]'(by omega))
      let maxTs := worlds.foldl (fun acc o => Game.maxTs acc (g.worldSupertypeTimestamp o)) firstTs
      worlds.foldl (fun acc o => if g.worldSupertypeTimestamp o == maxTs then acc + 1 else acc) 0 ≠ 1) :
    g.worldRuleVictims worlds = worlds := by
  dsimp only at htie
  unfold worldRuleVictims
  have hbeq :
      (worlds.foldl (fun acc o =>
        if g.worldSupertypeTimestamp o ==
            worlds.foldl (fun acc o => Game.maxTs acc (g.worldSupertypeTimestamp o))
              (g.worldSupertypeTimestamp (worlds[0]'(by omega)))
        then acc + 1 else acc) 0 == 1) = false := beq_false_of_ne htie
  simp only [hge, ↓reduceDIte, hbeq, Bool.false_eq_true, ↓reduceIte]

/-- CR 704.5k (2 world permanents, `w1` strictly older than `w2`): `w1` is put into
its owner's graveyard and `w2` survives. -/
theorem worldRuleVictims_pair_strict (g : Game) (w1 w2 : GameObject)
    (hlt : TsLt (g.worldSupertypeTimestamp w1) (g.worldSupertypeTimestamp w2)) :
    g.worldRuleVictims #[w1, w2] = #[w1] := by
  unfold worldRuleVictims
  have hne : g.worldSupertypeTimestamp w1 ≠ g.worldSupertypeTimestamp w2 := tsLt_ne hlt
  simp [maxTs_idem, maxTs_of_tsLt hlt, hne]

/-- CR 704.5k (2 world permanents, `w2` strictly older than `w1`): `w2` is put into
its owner's graveyard and `w1` survives. -/
theorem worldRuleVictims_pair_strict_rev (g : Game) (w1 w2 : GameObject)
    (hlt : TsLt (g.worldSupertypeTimestamp w2) (g.worldSupertypeTimestamp w1)) :
    g.worldRuleVictims #[w1, w2] = #[w2] := by
  unfold worldRuleVictims
  have hne : g.worldSupertypeTimestamp w2 ≠ g.worldSupertypeTimestamp w1 := tsLt_ne hlt
  simp [maxTs_idem, maxTs_of_tsLt_rev hlt, hne]

/-- CR 704.5k (2 world permanents tied for shortest time, e.g. simultaneous entry):
BOTH `w1` and `w2` are put into their owners' graveyards. -/
theorem worldRuleVictims_pair_tie (g : Game) (w1 w2 : GameObject)
    (heq : g.worldSupertypeTimestamp w1 = g.worldSupertypeTimestamp w2) :
    g.worldRuleVictims #[w1, w2] = #[w1, w2] := by
  unfold worldRuleVictims
  simp [heq, maxTs_idem]

/-- CR 704.5k (3 world permanents: 1 older `w1`, 2 simultaneously entered newer `w2 = w3`):
because `w2` and `w3` tie for the shortest amount of time, ALL THREE (`#[w1, w2, w3]`)
are put into their owners' graveyards. -/
theorem worldRuleVictims_triple_older_and_tied_newest (g : Game) (w1 w2 w3 : GameObject)
    (hlt : TsLt (g.worldSupertypeTimestamp w1) (g.worldSupertypeTimestamp w2))
    (htie : g.worldSupertypeTimestamp w2 = g.worldSupertypeTimestamp w3) :
    g.worldRuleVictims #[w1, w2, w3] = #[w1, w2, w3] := by
  unfold worldRuleVictims
  have hne : g.worldSupertypeTimestamp w1 ≠ g.worldSupertypeTimestamp w2 := tsLt_ne hlt
  simp [maxTs_idem, maxTs_of_tsLt hlt, ← htie, hne]

/-- CR 704.5k (3 world permanents: 2 tied older `w1 = w2`, 1 strictly newer `w3`):
both older permanents `#[w1, w2]` are put into their owners' graveyards and the
unique newest `w3` survives. -/
theorem worldRuleVictims_triple_tied_older_and_unique_newest (g : Game) (w1 w2 w3 : GameObject)
    (htie : g.worldSupertypeTimestamp w1 = g.worldSupertypeTimestamp w2)
    (hlt : TsLt (g.worldSupertypeTimestamp w2) (g.worldSupertypeTimestamp w3)) :
    g.worldRuleVictims #[w1, w2, w3] = #[w1, w2] := by
  unfold worldRuleVictims
  have hne : g.worldSupertypeTimestamp w2 ≠ g.worldSupertypeTimestamp w3 := tsLt_ne hlt
  simp [htie, maxTs_idem, maxTs_of_tsLt hlt, hne]

/-- Every `SbaGraveyardMove` produced by `Game.worldRuleMoves` corresponds to a victim in
`worldRuleVictims (worldPermanents preBf)`, is attributed to `StateBasedAction.worldRule`,
has `actor = none`, and uses `verb = none` (default `ZoneVerb.put`, NOT `.destroy` or
`.sacrifice`, so Indestructible, Regeneration, Shield counters, and "can't be sacrificed"
never prevent it per CR 701.8 / 701.21 / 704.5k). -/
theorem worldRuleMoves_spec (g : Game) (preBf : Array GameObject) (m : SbaGraveyardMove)
    (hm : m ∈ g.worldRuleMoves preBf) :
    m.sba = .worldRule ∧
    m.verb = none ∧
    m.actor = none ∧
    ∃ o ∈ g.worldRuleVictims (g.worldPermanents preBf), m.objectId = o.id := by
  unfold worldRuleMoves at hm
  rw [Array.mem_map] at hm
  rcases hm with ⟨o, ho, rfl⟩
  exact ⟨rfl, rfl, rfl, o, ho, rfl⟩

/-- CR 704.5k: `worldRuleMoves` is empty whenever fewer than two permanents in `preBf`
have the `world` supertype. -/
theorem worldRuleMoves_empty_of_lt_two (g : Game) (preBf : Array GameObject)
    (hlt : (g.worldPermanents preBf).size < 2) :
    g.worldRuleMoves preBf = #[] := by
  unfold worldRuleMoves
  rw [worldRuleVictims_empty_of_lt_two g (g.worldPermanents preBf) hlt]
  simp

/-- CR 704.5k / 701.8 / 701.21: No world-rule SBA move is ever a destruction or
sacrifice move. -/
theorem worldRuleMoves_nonDestroy_nonSacrifice (g : Game) (preBf : Array GameObject)
    (m : SbaGraveyardMove) (hm : m ∈ g.worldRuleMoves preBf) :
    m.verb ≠ some .destroy ∧ m.verb ≠ some .sacrifice := by
  have h := (worldRuleMoves_spec g preBf m hm).2.1
  rw [h]
  exact ⟨by decide, by decide⟩

/-! ### 5. CR 704.3 / 704.5k / 704.7 / 704.8 — `runSingleSbaPassWith` & `finishSbaSweep` -/

/-- Exact pre-pass CR 704.5k specification satisfied by the `worldMoves` argument
passed from `Game.runSingleSbaPassWith` into `runSweep`: evaluated against the
start-of-pass battlefield `g0.battlefield` before player losses, counter annihilation,
or other SBA removals mutate the battlefield (CR 704.3 / 704.8). -/
def SbaWorldRuleSpec (g0 : Game) (worldMoves : Array SbaGraveyardMove) : Prop :=
  worldMoves = g0.worldRuleMoves g0.battlefield

theorem sbaWorldRuleSpec_eval (g0 : Game) :
    SbaWorldRuleSpec g0 (g0.worldRuleMoves g0.battlefield) := rfl

private theorem ite_else_congr_wr {α : Type} {c : Bool} {t e1 e2 : α}
    (h : e1 = e2) :
    (if c then t else e1) = (if c then t else e2) := by
  cases c <;> simp [h]

/-- CR 704.3 / 704.5k / 704.8: Direct assumption-guarantee theorem on
`Game.runSingleSbaPassWith` itself: `runSingleSbaPassWith` unconditionally passes
`worldMoves = g0.worldRuleMoves g0.battlefield` (satisfying `SbaWorldRuleSpec g0 worldMoves`)
into `runSweep`. -/
theorem runSingleSbaPassWith_congr_of_worldRuleSpec (g : Game)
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
      SbaWorldRuleSpec g0 worldMoves →
      runSweep st victims g0.battlefield pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves changed =
      runSweep' st victims g0.battlefield pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves changed) :
    g.runSingleSbaPassWith flushLinkedExile runSweep =
      g.runSingleSbaPassWith flushLinkedExile runSweep' := by
  unfold runSingleSbaPassWith
  apply ite_else_congr_wr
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
      exact hcongr g0 _ _ _ _ _ _ _ _ _ _ _ _ _ (sbaWorldRuleSpec_eval g0)

/-- CR 704.3 / 704.5k: Resuming `finishSbaSweep` at `.worldRule` with empty remaining
work and an unfinished game returns `(g, (changedIn, false))`. -/
theorem finishSbaSweep_worldRule_empty (g : Game) (preBf : Array GameObject) (changedIn : Bool)
    (hnotFin : g.decideGameIfFinished = none) :
    g.finishSbaSweep #[] preBf .worldRule #[] #[] #[] #[] #[] #[] #[] #[] #[] #[] changedIn =
      (g, (changedIn, false)) := by
  have h1 : (SbaSweepStage.worldRule == .dyingCreatures) = false := rfl
  have h2 : (SbaSweepStage.worldRule == .planeswalkersAndLegend) = false := rfl
  have h3 : (SbaSweepStage.worldRule == .worldRule) = true := rfl
  have h4 : (SbaSweepStage.worldRule == .tokensOutside) = false := rfl
  have h5 : (SbaSweepStage.worldRule == .copiesOutside) = false := rfl
  have h6 : (SbaSweepStage.worldRule == .finalChapterSagas) = false := rfl
  have h7 : (SbaSweepStage.worldRule == .illegalAttachments) = false := rfl
  unfold finishSbaSweep
  simp [h1, h2, h3, h4, h5, h6, h7, hnotFin]

/-- CR 704.5k / 400.3 / 704.8: Executing `finishSbaSweep` at `.worldRule` on a single
live battlefield victim `m` moves `o` into its owner's graveyard via `moveToOwnerGraveyard`
using the pre-pass snapshot `preBf`, `verb := m.verb` (`none` → `ZoneVerb.put`),
`actor := m.actor`, and `cause := some (.stateBased m.sba)`. -/
theorem finishSbaSweep_worldRule_single_moves (g : Game) (preBf : Array GameObject)
    (m : SbaGraveyardMove) (o : GameObject)
    (hfind : g.findObject? m.objectId = some o)
    (hbf : o.isOnBattlefield = true)
    (hnoPause :
      (match (g.moveToOwnerGraveyard o m.reason (verb := m.verb) (actor := m.actor)
          (preBattlefield := some preBf) (cause := some (.stateBased m.sba))).pending with
      | .chooseReplacement _ _ => true
      | _ => false) = false)
    (hnotFin :
      (g.moveToOwnerGraveyard o m.reason (verb := m.verb) (actor := m.actor)
        (preBattlefield := some preBf) (cause := some (.stateBased m.sba))).decideGameIfFinished = none) :
    g.finishSbaSweep #[m] preBf .worldRule #[] #[] #[] #[] #[] #[] #[] #[] #[] #[] false =
      (g.moveToOwnerGraveyard o m.reason (verb := m.verb) (actor := m.actor)
        (preBattlefield := some preBf) (cause := some (.stateBased m.sba)), (true, false)) := by
  have h1 : (SbaSweepStage.worldRule == .dyingCreatures) = false := rfl
  have h2 : (SbaSweepStage.worldRule == .planeswalkersAndLegend) = false := rfl
  have h3 : (SbaSweepStage.worldRule == .worldRule) = true := rfl
  have h4 : (SbaSweepStage.worldRule == .tokensOutside) = false := rfl
  have h5 : (SbaSweepStage.worldRule == .copiesOutside) = false := rfl
  have h6 : (SbaSweepStage.worldRule == .finalChapterSagas) = false := rfl
  have h7 : (SbaSweepStage.worldRule == .illegalAttachments) = false := rfl
  unfold finishSbaSweep
  simp [h1, h2, h3, h4, h5, h6, h7, List.range'_succ, List.range'_zero, hfind, hbf]
  generalize hmv : g.moveToOwnerGraveyard o m.reason (verb := m.verb) (actor := m.actor)
      (preBattlefield := some preBf) (cause := some (.stateBased m.sba)) = g1 at hnoPause hnotFin ⊢
  clear hfind hbf h1 h2 h3 h4 h5 h6 h7 hmv
  cases hp : g1.pending <;> first
    | (rw [hp] at hnoPause; exact Bool.noConfusion hnoPause)
    | simp [hnotFin]

/-- CR 704.3 / 704.5k: If a world-rule victim `m` already left the battlefield earlier
in the same simultaneous SBA pass (e.g., via CR 704.5f or the legend rule CR 704.5j),
`finishSbaSweep` at `.worldRule` skips it cleanly without double-moving. -/
theorem finishSbaSweep_worldRule_skips_left_battlefield (g : Game) (preBf : Array GameObject)
    (m : SbaGraveyardMove) (o : GameObject)
    (hfind : g.findObject? m.objectId = some o)
    (hnotBf : o.isOnBattlefield = false)
    (hnotFin : g.decideGameIfFinished = none) :
    g.finishSbaSweep #[m] preBf .worldRule #[] #[] #[] #[] #[] #[] #[] #[] #[] #[] false =
      (g, (false, false)) := by
  have h1 : (SbaSweepStage.worldRule == .dyingCreatures) = false := rfl
  have h2 : (SbaSweepStage.worldRule == .planeswalkersAndLegend) = false := rfl
  have h3 : (SbaSweepStage.worldRule == .worldRule) = true := rfl
  have h4 : (SbaSweepStage.worldRule == .tokensOutside) = false := rfl
  have h5 : (SbaSweepStage.worldRule == .copiesOutside) = false := rfl
  have h6 : (SbaSweepStage.worldRule == .finalChapterSagas) = false := rfl
  have h7 : (SbaSweepStage.worldRule == .illegalAttachments) = false := rfl
  unfold finishSbaSweep
  simp [h1, h2, h3, h4, h5, h6, h7, hfind, hnotBf, hnotFin]

/-- CR 704.7 / 616.1 / 704.5k: If moving a world-rule victim opens a competing
replacement-effect choice (`Pending.chooseReplacement`), `finishSbaSweep` immediately
pauses and chains `WorkStep.finishSbaSweep rem preBf .worldRule ...` carrying all
remaining world-rule victims and subsequent SBA stages. -/
theorem finishSbaSweep_worldRule_pause_chains_remaining (g : Game) (preBf : Array GameObject)
    (m1 m2 : SbaGraveyardMove) (o : GameObject)
    (chooser : PlayerId) (choices : Array ReplacementId)
    (hfind : g.findObject? m1.objectId = some o)
    (hbf : o.isOnBattlefield = true)
    (hpause :
      (g.moveToOwnerGraveyard o m1.reason (verb := m1.verb) (actor := m1.actor)
        (preBattlefield := some preBf) (cause := some (.stateBased m1.sba))).pending =
      .chooseReplacement chooser choices) :
    let g1 := g.moveToOwnerGraveyard o m1.reason (verb := m1.verb) (actor := m1.actor)
      (preBattlefield := some preBf) (cause := some (.stateBased m1.sba))
    g.finishSbaSweep #[m1, m2] preBf .worldRule #[] #[] #[] #[] #[] #[] #[] #[] #[] #[] false =
      (g1.chainWork (.finishSbaSweep #[m2] preBf .worldRule #[] #[] #[] #[] #[] #[] #[] #[] #[]),
        (true, true)) := by
  have h1 : (SbaSweepStage.worldRule == .dyingCreatures) = false := rfl
  have h2 : (SbaSweepStage.worldRule == .planeswalkersAndLegend) = false := rfl
  have h3 : (SbaSweepStage.worldRule == .worldRule) = true := rfl
  have h4 : (SbaSweepStage.worldRule == .tokensOutside) = false := rfl
  have h5 : (SbaSweepStage.worldRule == .copiesOutside) = false := rfl
  have h6 : (SbaSweepStage.worldRule == .finalChapterSagas) = false := rfl
  have h7 : (SbaSweepStage.worldRule == .illegalAttachments) = false := rfl
  unfold finishSbaSweep
  simp [h1, h2, h3, h4, h5, h6, h7, List.range'_succ, List.range'_zero, hfind, hbf, hpause]

end Game
end Mtg.Engine
