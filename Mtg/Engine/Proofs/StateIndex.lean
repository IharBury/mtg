import Mtg.Engine.Proofs.StateIndexObjects
import Mtg.Engine.Proofs.StateIndexEvents

/-!
# `StateIndex` & Core Game-State Invariant Proofs (`Mtg.Engine.Proofs.StateIndex`)

Thin lifted `Game` lookup and mutator contract suite over the parallel
`Mtg.Engine.Proofs.StateIndexObjects` and `Mtg.Engine.Proofs.StateIndexEvents`
suites:
- `StateIndex.empty_valid`
- Lifted `Game` lookup and mutator contracts (`findObjectIdx?_eq_linear`,
  `putObject_hasObject`, `putObject_preserves_hasObject`, `removeObjectById_not_hasObject`,
  `zoneObjects_mem_iff`, `turnEventRange_covers`, `setObjectAt_preserves_indexValid`,
  `withObjects_indexValid`, `putObject_preserves_indexValid`,
  `removeObjectById_preserves_indexValid`, `replaceObjectMoved_preserves_indexValid`,
  `swapObjectById_preserves_indexValid`, `pushEvent_preserves_indexValid`,
  `Game.empty_coreInv`).
-/

namespace Mtg.Engine

/-! ### Local Lawful `BEq` / `Hashable` Instances -/

private local instance instLawfulBEqObjectId : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulHashableObjectId : LawfulHashable ObjectId where
  hash_eq {a b} h := by
    rw [eq_of_beq h]

private local instance instLawfulBEqPlayerId : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqZone : LawfulBEq Zone where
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

private local instance instLawfulBEqZoneKind : LawfulBEq ZoneKind where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by
    cases a <;> rfl

namespace StateIndex

theorem empty_valid : ({} : StateIndex).Valid #[] #[] :=
  ⟨empty_objectsValid, empty_eventsValid⟩

end StateIndex

/-! ### Lifted `Game` Lookup & Mutator Contracts -/

namespace Game

theorem findObjectIdx?_eq_linear {g : Game}
    (hobj : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects)
    (id : ObjectId) :
    g.findObjectIdx? id = g.objects.findIdx? (·.id == id) := by
  obtain ⟨hcnt, hfind, _⟩ := hobj
  unfold findObjectIdx?
  dsimp only
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hcnt
  simp only [hcntB, ↓reduceIte, hfind id]
  cases hf : g.objects.findIdx? (·.id == id) with
  | none => rfl
  | some idx =>
    obtain ⟨hidx, hid⟩ := (hdist.findIdx?_eq_some_iff id idx).mp hf
    simp [hidx, hid]

theorem findObject?_eq_linear {g : Game}
    (hobj : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects)
    (id : ObjectId) :
    g.findObject? id = (g.objects.findIdx? (·.id == id)).bind (fun i => g.objects[i]?) := by
  unfold findObject?
  rw [findObjectIdx?_eq_linear hobj hdist id]
  cases g.objects.findIdx? (·.id == id) <;> rfl

theorem hasObject_iff_mem {g : Game}
    (hobj : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects)
    (id : ObjectId) :
    g.HasObject id ↔ ∃ o ∈ g.objects, o.id = id := by
  unfold HasObject
  rw [findObject?_some_iff_findObjectIdx?_some, findObjectIdx?_eq_linear hobj hdist id]
  cases hf : g.objects.findIdx? (·.id == id) with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    exact (hdist.findIdx?_eq_none_iff id).mp hf
  | some i =>
    obtain ⟨hi, hid⟩ := (hdist.findIdx?_eq_some_iff id i).mp hf
    simp only [Option.isSome_some, true_iff]
    exact ⟨g.objects[i], Array.getElem_mem hi, hid⟩

theorem setObjectAt_preserves_distinctIds {g : Game} {i : Nat} {o : GameObject}
    (hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone)
    (hdist : DistinctObjectIds g.objects) :
    DistinctObjectIds (g.setObjectAt i o hi hid hzone).objects := by
  unfold setObjectAt
  exact hdist.set hi (fun j hj hne heq => hne (hdist j i hj hi (heq.trans hid.symm)))

theorem setObjectAt_preserves_objectsValid {g : Game} {i : Nat} {o : GameObject}
    (hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone)
    (hval : g.stateIndex.ObjectsValid g.objects) :
    (g.setObjectAt i o hi hid hzone).stateIndex.ObjectsValid
      (g.setObjectAt i o hi hid hzone).objects :=
  StateIndex.objectsValid_of_set_same_id_zone hval hi hid hzone

theorem setObjectAt_preserves_eventsValid (g : Game) (i : Nat) (o : GameObject)
    (hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone) :
    (g.setObjectAt i o hi hid hzone).stateIndex.EventsValid
      (g.setObjectAt i o hi hid hzone).events ↔ g.stateIndex.EventsValid g.events :=
  Iff.rfl

theorem setObjectAt_preserves_indexValid {g : Game} {i : Nat} {o : GameObject}
    (hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone)
    (hval : g.stateIndex.Valid g.objects g.events) :
    (g.setObjectAt i o hi hid hzone).stateIndex.Valid
      (g.setObjectAt i o hi hid hzone).objects
      (g.setObjectAt i o hi hid hzone).events :=
  ⟨setObjectAt_preserves_objectsValid hi hid hzone hval.1, hval.2⟩

theorem withObjects_objectsValid (g : Game) (objs : Array GameObject)
    (hdist : DistinctObjectIds objs) :
    (g.withObjects objs).stateIndex.ObjectsValid (g.withObjects objs).objects :=
  StateIndex.rebuildObjects_valid g.stateIndex objs hdist

theorem withObjects_preserves_eventsValid (g : Game) (objs : Array GameObject) :
    (g.withObjects objs).stateIndex.EventsValid (g.withObjects objs).events ↔
      g.stateIndex.EventsValid g.events :=
  StateIndex.rebuildObjects_preserves_eventsValid g.stateIndex objs g.events

theorem withObjects_indexValid {g : Game} {objs : Array GameObject}
    (hdist : DistinctObjectIds objs) (hev : g.stateIndex.EventsValid g.events) :
    (g.withObjects objs).stateIndex.Valid (g.withObjects objs).objects (g.withObjects objs).events :=
  ⟨withObjects_objectsValid g objs hdist, (withObjects_preserves_eventsValid g objs).mpr hev⟩

theorem putObject_preserves_distinctIds {g : Game} (o : GameObject)
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects) :
    DistinctObjectIds (g.putObject o).objects := by
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hval.1
  unfold putObject
  dsimp only
  simp only [hcntB, ↓reduceIte]
  split
  · rename_i i hfind
    simp only [hcntB, ↓reduceIte] at hfind
    have hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hfind
    have hid : g.objects[i].id = o.id := g.findObjectIdx?_get_id o.id i hfind
    exact hdist.set hi (fun j hj hne heq => hne (hdist j i hj hi (heq.trans hid.symm)))
  · rename_i hnone
    simp only [hcntB, ↓reduceIte] at hnone
    rw [findObjectIdx?_eq_linear hval hdist o.id] at hnone
    exact hdist.push ((hdist.findIdx?_eq_none_iff o.id).mp hnone)

theorem putObject_preserves_objectsValid {g : Game} (o : GameObject)
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects) :
    (g.putObject o).stateIndex.ObjectsValid (g.putObject o).objects := by
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hval.1
  unfold putObject
  dsimp only
  simp only [hcntB, ↓reduceIte]
  split
  · rename_i i hfind
    simp only [hcntB, ↓reduceIte] at hfind
    have hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hfind
    have hid : g.objects[i].id = o.id := g.findObjectIdx?_get_id o.id i hfind
    exact StateIndex.recordReplace_valid hval hdist hi rfl
      (fun j hj hne heq => hne (hdist j i hj hi (heq.trans hid.symm)))
  · rename_i hnone
    simp only [hcntB, ↓reduceIte] at hnone
    rw [findObjectIdx?_eq_linear hval hdist o.id] at hnone
    exact StateIndex.recordInsert_valid hval hdist
      ((hdist.findIdx?_eq_none_iff o.id).mp hnone) hval.1.symm

theorem putObject_preserves_eventsValid (g : Game) (o : GameObject) :
    (g.putObject o).stateIndex.EventsValid (g.putObject o).events ↔
      g.stateIndex.EventsValid g.events := by
  unfold putObject
  let g0 :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  have hg0 : g0.stateIndex.EventsValid g0.events ↔ g.stateIndex.EventsValid g.events := by
    dsimp only [g0]; split
    · exact Iff.rfl
    · exact StateIndex.rebuildObjects_preserves_eventsValid g.stateIndex g.objects g.events
  dsimp only
  split
  · rw [StateIndex.recordReplace_preserves_eventsValid]; exact hg0
  · rw [StateIndex.recordInsert_preserves_eventsValid]; exact hg0

theorem putObject_preserves_indexValid {g : Game} (o : GameObject)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.putObject o).stateIndex.Valid (g.putObject o).objects (g.putObject o).events :=
  ⟨putObject_preserves_objectsValid o hval.1 hdist,
   (putObject_preserves_eventsValid g o).mpr hval.2⟩

theorem putObject_hasObject (g : Game) (o : GameObject) :
    (g.putObject o).HasObject o.id := by
  unfold HasObject
  rw [findObject?_some_iff_findObjectIdx?_some]
  unfold putObject
  let g0 :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  have hcnt : g0.stateIndex.objCount = g0.objects.size := by
    dsimp only [g0]; split
    · rename_i h; exact beq_iff_eq.mp h
    · exact StateIndex.rebuildObjects_objCount _ _
  have hcntB : (g0.stateIndex.objCount == g0.objects.size) = true := beq_iff_eq.mpr hcnt
  dsimp only
  split
  · rename_i i hfind
    have hi : i < g0.objects.size := g0.findObjectIdx?_lt o.id i hfind
    have hid : g0.objects[i].id = o.id := g0.findObjectIdx?_get_id o.id i hfind
    have hidxNotNone : g0.stateIndex.findObjIdx? o.id ≠ none := by
      intro hnone
      unfold findObjectIdx? at hfind
      dsimp only at hfind
      change (if (g0.stateIndex.objCount == g0.objects.size) = true then
        match g0.stateIndex.findObjIdx? o.id with
        | some idx =>
          if h : idx < g0.objects.size then
            if (g0.objects[idx].id == o.id) = true then some idx
            else g0.objects.findIdx? (fun x => x.id == o.id)
          else g0.objects.findIdx? (fun x => x.id == o.id)
        | none => none
      else g0.objects.findIdx? (fun x => x.id == o.id)) = some i at hfind
      rw [hcntB, hnone] at hfind
      cases hfind
    let g1 : Game :=
      { g0 with
        objects := g0.objects.set i o hi
        stateIndex := g0.stateIndex.recordReplace g0.objects[i] o i }
    have hg1Cnt : g1.stateIndex.objCount = g1.objects.size := by
      dsimp only [g1]
      simp only [Array.size_set, ← hcnt]
      unfold StateIndex.recordReplace
      dsimp only
      simp only [hid, beq_self_eq_true, ↓reduceIte, Bool.true_and]
      split
      · rfl
      · cases g0.objects[i].zone <;> cases o.zone <;> rfl
    have hg1Find : g1.stateIndex.findObjIdx? o.id = g0.stateIndex.findObjIdx? o.id := by
      dsimp only [g1]
      unfold StateIndex.recordReplace
      dsimp only
      simp only [hid, beq_self_eq_true, ↓reduceIte, Bool.true_and]
      split
      · rfl
      · rw [StateIndex.addZoneId_findObjIdx?, StateIndex.removeZoneId_findObjIdx?]
    have hlinSome : ((g0.objects.set i o hi).findIdx? (·.id == o.id)).isSome = true := by
      cases hf : (g0.objects.set i o hi).findIdx? (·.id == o.id) with
      | some _ => rfl
      | none =>
        have hfalse := Array.findIdx?_eq_none_iff.mp hf o (by
          rw [Array.mem_iff_getElem]
          exact ⟨i, by simp [hi], by simp⟩)
        simp at hfalse
    change (g1.findObjectIdx? o.id).isSome = true
    unfold findObjectIdx?
    dsimp only
    simp only [beq_iff_eq.mpr hg1Cnt, ↓reduceIte, hg1Find]
    cases h0 : g0.stateIndex.findObjIdx? o.id with
    | none => exact absurd h0 hidxNotNone
    | some j =>
      dsimp only
      split
      · split
        · rfl
        · exact hlinSome
      · exact hlinSome
  · rename_i hnone
    let idx := g0.objects.size
    let g1 : Game :=
      { g0 with
        objects := g0.objects.push o
        stateIndex := g0.stateIndex.recordInsert o idx hcnt.symm }
    have hg1Cnt : (g1.stateIndex.objCount == g1.objects.size) = true := by
      simp [g1, StateIndex.recordInsert, idx]
    have hg1Find : g1.stateIndex.findObjIdx? o.id = some idx := by
      change ((g0.stateIndex.setObjIdx o.id (some idx)).addZoneId o.id o.zone).findObjIdx? o.id = some idx
      rw [StateIndex.addZoneId_findObjIdx?, StateIndex.setObjIdx_findObjIdx?]
      simp
    have hltIdx : idx < g1.objects.size := by simp [g1, idx]
    have hgetIdx : (g1.objects[idx]'hltIdx).id = o.id := by simp [g1, idx]
    change (g1.findObjectIdx? o.id).isSome = true
    unfold findObjectIdx?
    dsimp only
    simp only [hg1Cnt, ↓reduceIte, hg1Find, hltIdx, ↓reduceDIte, hgetIdx, beq_self_eq_true, Option.isSome_some]

theorem putObject_preserves_hasObject {g : Game} (o : GameObject) {id : ObjectId}
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects)
    (h : g.HasObject id) :
    (g.putObject o).HasObject id := by
  by_cases heq : id = o.id
  · subst heq; exact putObject_hasObject g o
  · rw [hasObject_iff_mem (putObject_preserves_objectsValid o hval hdist)
      (putObject_preserves_distinctIds o hval hdist)]
    obtain ⟨x, hx, hxid⟩ := (hasObject_iff_mem hval hdist id).mp h
    have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hval.1
    unfold putObject
    dsimp only
    simp only [hcntB, ↓reduceIte]
    split
    · rename_i i hfind
      simp only [hcntB, ↓reduceIte] at hfind
      have hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hfind
      have hid : g.objects[i].id = o.id := g.findObjectIdx?_get_id o.id i hfind
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
      have hne : i ≠ j := fun hji => heq (by subst hji; rw [← hxid, hid])
      refine ⟨g.objects[j], ?_, hxid⟩
      rw [Array.mem_iff_getElem]
      exact ⟨j, by simp [hj], by simp [Array.getElem_set, hne, ↓reduceIte]⟩
    · exact ⟨x, Array.mem_push_of_mem o hx, hxid⟩

theorem removeObjectById_preserves_distinctIds {g : Game} (id : ObjectId)
    (hdist : DistinctObjectIds g.objects) :
    DistinctObjectIds (g.removeObjectById id).objects := by
  unfold removeObjectById
  let g0 :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  have hobjs0 : g0.objects = g.objects := by dsimp only [g0]; split <;> rfl
  dsimp only
  split
  · rename_i k hfind
    have hk : k < g0.objects.size := g0.findObjectIdx?_lt id k hfind
    exact (hobjs0 ▸ hdist).eraseIdx hk
  · change DistinctObjectIds g0.objects
    exact hobjs0 ▸ hdist

theorem removeObjectById_preserves_objectsValid {g : Game} (id : ObjectId)
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects) :
    (g.removeObjectById id).stateIndex.ObjectsValid (g.removeObjectById id).objects := by
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hval.1
  unfold removeObjectById
  dsimp only
  simp only [hcntB, ↓reduceIte]
  split
  · rename_i k hfind
    simp only [hcntB, ↓reduceIte] at hfind
    have hk : k < g.objects.size := g.findObjectIdx?_lt id k hfind
    exact StateIndex.recordRemove_valid hval hdist hk rfl
  · exact hval

theorem removeObjectById_preserves_eventsValid (g : Game) (id : ObjectId) :
    (g.removeObjectById id).stateIndex.EventsValid (g.removeObjectById id).events ↔
      g.stateIndex.EventsValid g.events := by
  unfold removeObjectById
  let g0 :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  have hg0 : g0.stateIndex.EventsValid g0.events ↔ g.stateIndex.EventsValid g.events := by
    dsimp only [g0]; split
    · exact Iff.rfl
    · exact StateIndex.rebuildObjects_preserves_eventsValid g.stateIndex g.objects g.events
  dsimp only
  split
  · rw [StateIndex.recordRemove_preserves_eventsValid]; exact hg0
  · exact hg0

theorem removeObjectById_preserves_indexValid {g : Game} (id : ObjectId)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.removeObjectById id).stateIndex.Valid
      (g.removeObjectById id).objects (g.removeObjectById id).events :=
  ⟨removeObjectById_preserves_objectsValid id hval.1 hdist,
   (removeObjectById_preserves_eventsValid g id).mpr hval.2⟩

theorem removeObjectById_not_hasObject {g : Game} (id : ObjectId)
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects) :
    ¬ (g.removeObjectById id).HasObject id := by
  rw [hasObject_iff_mem (removeObjectById_preserves_objectsValid id hval hdist)
    (removeObjectById_preserves_distinctIds id hdist)]
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hval.1
  unfold removeObjectById
  dsimp only
  simp only [hcntB, ↓reduceIte]
  split
  · rename_i k hfind
    simp only [hcntB, ↓reduceIte] at hfind
    have hk : k < g.objects.size := g.findObjectIdx?_lt id k hfind
    have hid : g.objects[k].id = id := g.findObjectIdx?_get_id id k hfind
    rintro ⟨x, hx, hxid⟩
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
    simp only [Array.size_eraseIdx] at hj
    rw [Array.getElem_eraseIdx] at hxid
    split at hxid
    · have := hdist j k (by omega) hk (hxid.trans hid.symm); omega
    · have := hdist (j + 1) k (by omega) hk (hxid.trans hid.symm); omega
  · rename_i hnone
    simp only [hcntB, ↓reduceIte] at hnone
    rw [findObjectIdx?_eq_linear hval hdist id] at hnone
    rintro ⟨x, hx, hxid⟩
    exact (hdist.findIdx?_eq_none_iff id).mp hnone x hx hxid

theorem replaceObjectMoved_preserves_distinctIds {g : Game} (oldId : ObjectId) (fresh : GameObject)
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects) :
    DistinctObjectIds (g.replaceObjectMoved oldId fresh).objects :=
  putObject_preserves_distinctIds fresh
    (removeObjectById_preserves_objectsValid oldId hval hdist)
    (removeObjectById_preserves_distinctIds oldId hdist)

theorem replaceObjectMoved_preserves_objectsValid {g : Game} (oldId : ObjectId) (fresh : GameObject)
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects) :
    (g.replaceObjectMoved oldId fresh).stateIndex.ObjectsValid
      (g.replaceObjectMoved oldId fresh).objects :=
  putObject_preserves_objectsValid fresh
    (removeObjectById_preserves_objectsValid oldId hval hdist)
    (removeObjectById_preserves_distinctIds oldId hdist)

theorem replaceObjectMoved_preserves_eventsValid (g : Game) (oldId : ObjectId) (fresh : GameObject) :
    (g.replaceObjectMoved oldId fresh).stateIndex.EventsValid
      (g.replaceObjectMoved oldId fresh).events ↔ g.stateIndex.EventsValid g.events := by
  unfold replaceObjectMoved
  rw [putObject_preserves_eventsValid, removeObjectById_preserves_eventsValid]

theorem replaceObjectMoved_preserves_indexValid {g : Game} (oldId : ObjectId) (fresh : GameObject)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.replaceObjectMoved oldId fresh).stateIndex.Valid
      (g.replaceObjectMoved oldId fresh).objects
      (g.replaceObjectMoved oldId fresh).events :=
  ⟨replaceObjectMoved_preserves_objectsValid oldId fresh hval.1 hdist,
   (replaceObjectMoved_preserves_eventsValid g oldId fresh).mpr hval.2⟩

theorem swapObjectById_preserves_distinctIds {g : Game} (oldId : ObjectId) (fresh : GameObject)
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects)
    (hfresh : ∀ o ∈ g.objects, o.id ≠ oldId → o.id ≠ fresh.id) :
    DistinctObjectIds (g.swapObjectById oldId fresh).objects := by
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hval.1
  unfold swapObjectById
  dsimp only
  simp only [hcntB, ↓reduceIte]
  split
  · rename_i i hfind
    simp only [hcntB, ↓reduceIte] at hfind
    have hi : i < g.objects.size := g.findObjectIdx?_lt oldId i hfind
    have hid : g.objects[i].id = oldId := g.findObjectIdx?_get_id oldId i hfind
    exact hdist.set hi (fun j hj hne =>
      hfresh g.objects[j] (Array.getElem_mem hj) (fun heq => hne (hdist j i hj hi (heq.trans hid.symm))))
  · exact putObject_preserves_distinctIds fresh hval hdist

theorem swapObjectById_preserves_objectsValid {g : Game} (oldId : ObjectId) (fresh : GameObject)
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects)
    (hfresh : ∀ o ∈ g.objects, o.id ≠ oldId → o.id ≠ fresh.id) :
    (g.swapObjectById oldId fresh).stateIndex.ObjectsValid
      (g.swapObjectById oldId fresh).objects := by
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hval.1
  unfold swapObjectById
  dsimp only
  simp only [hcntB, ↓reduceIte]
  split
  · rename_i i hfind
    simp only [hcntB, ↓reduceIte] at hfind
    have hi : i < g.objects.size := g.findObjectIdx?_lt oldId i hfind
    have hid : g.objects[i].id = oldId := g.findObjectIdx?_get_id oldId i hfind
    exact StateIndex.recordReplace_valid hval hdist hi rfl (fun j hj hne =>
      hfresh g.objects[j] (Array.getElem_mem hj) (fun heq => hne (hdist j i hj hi (heq.trans hid.symm))))
  · exact putObject_preserves_objectsValid fresh hval hdist

theorem swapObjectById_preserves_eventsValid (g : Game) (oldId : ObjectId) (fresh : GameObject) :
    (g.swapObjectById oldId fresh).stateIndex.EventsValid
      (g.swapObjectById oldId fresh).events ↔ g.stateIndex.EventsValid g.events := by
  unfold swapObjectById
  let g0 :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  have hg0 : g0.stateIndex.EventsValid g0.events ↔ g.stateIndex.EventsValid g.events := by
    dsimp only [g0]; split
    · exact Iff.rfl
    · exact StateIndex.rebuildObjects_preserves_eventsValid g.stateIndex g.objects g.events
  dsimp only
  split
  · rw [StateIndex.recordReplace_preserves_eventsValid]; exact hg0
  · rw [putObject_preserves_eventsValid]; exact hg0

theorem swapObjectById_preserves_indexValid {g : Game} (oldId : ObjectId) (fresh : GameObject)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects)
    (hfresh : ∀ o ∈ g.objects, o.id ≠ oldId → o.id ≠ fresh.id) :
    (g.swapObjectById oldId fresh).stateIndex.Valid
      (g.swapObjectById oldId fresh).objects
      (g.swapObjectById oldId fresh).events :=
  ⟨swapObjectById_preserves_objectsValid oldId fresh hval.1 hdist hfresh,
   (swapObjectById_preserves_eventsValid g oldId fresh).mpr hval.2⟩

theorem pushEvent_preserves_distinctIds (g : Game) (e : GameEvent) :
    DistinctObjectIds (g.pushEvent e).objects ↔ DistinctObjectIds g.objects :=
  Iff.rfl

theorem pushEvent_preserves_objectsValid (g : Game) (e : GameEvent) :
    (g.pushEvent e).stateIndex.ObjectsValid (g.pushEvent e).objects ↔
      g.stateIndex.ObjectsValid g.objects := by
  unfold pushEvent
  dsimp only
  split
  · exact StateIndex.recordEvent_preserves_objectsValid g.stateIndex e g.events.size g.objects
  · exact StateIndex.rebuildEvents_preserves_objectsValid g.stateIndex (g.events.push e) g.objects

theorem pushEvent_preserves_eventsValid {g : Game} (e : GameEvent)
    (hev : g.stateIndex.EventsValid g.events) :
    (g.pushEvent e).stateIndex.EventsValid (g.pushEvent e).events := by
  unfold pushEvent
  dsimp only
  split
  · exact StateIndex.recordEvent_valid hev
  · exact StateIndex.rebuildEvents_valid g.stateIndex (g.events.push e)

theorem pushEvent_preserves_indexValid {g : Game} (e : GameEvent)
    (hval : g.stateIndex.Valid g.objects g.events) :
    (g.pushEvent e).stateIndex.Valid (g.pushEvent e).objects (g.pushEvent e).events :=
  ⟨(pushEvent_preserves_objectsValid g e).mpr hval.1,
   pushEvent_preserves_eventsValid e hval.2⟩

theorem zoneObjects_mem_iff {g : Game}
    (hobj : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects)
    (zk : ZoneKind) (o : GameObject) :
    o ∈ g.zoneObjects zk ↔ o ∈ g.objects ∧ o.zone.kind = zk := by
  have ⟨hcnt, _, hzones⟩ := hobj
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hcnt
  unfold zoneObjects
  dsimp only
  simp only [hcntB, ↓reduceIte]
  cases hzk : g.stateIndex.zoneIds? zk with
  | none =>
    simp [Array.mem_filter]
  | some ids =>
    obtain ⟨_, hmem⟩ := hzones zk ids hzk
    rw [Array.mem_filterMap]
    constructor
    · rintro ⟨id, _, hres⟩
      cases hf : g.findObject? id with
      | none => simp [hf] at hres
      | some o' =>
        simp only [hf] at hres
        split at hres
        · rename_i hkind
          simp only [Option.some.injEq] at hres
          subst hres
          rw [findObject?_eq_linear hobj hdist id] at hf
          cases hfi : g.objects.findIdx? (·.id == id) with
          | none => simp [hfi] at hf
          | some idx =>
            obtain ⟨hidx, _⟩ := (hdist.findIdx?_eq_some_iff id idx).mp hfi
            simp only [hfi, Option.bind_some, Array.getElem?_eq_getElem hidx, Option.some.injEq] at hf
            subst hf
            exact ⟨Array.getElem_mem hidx, beq_iff_eq.mp hkind⟩
        · cases hres
    · rintro ⟨hmo, hkind⟩
      obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.mp hmo
      refine ⟨g.objects[idx].id, (hmem _).mpr ⟨g.objects[idx], Array.getElem_mem hidx, rfl, hkind⟩, ?_⟩
      have hfi : g.objects.findIdx? (·.id == g.objects[idx].id) = some idx :=
        (hdist.findIdx?_eq_some_iff g.objects[idx].id idx).mpr ⟨hidx, rfl⟩
      have hf : g.findObject? g.objects[idx].id = some g.objects[idx] := by
        rw [findObject?_eq_linear hobj hdist, hfi]
        simp [Array.getElem?_eq_getElem hidx]
      simp [hf, hkind]

theorem turnEventRange_covers {g : Game}
    (hev : g.stateIndex.EventsValid g.events) (targetTurn : Nat) :
    let (lo, hi) := g.turnEventRange targetTurn
    lo ≤ hi ∧ hi ≤ g.events.size ∧
    ∀ (i : Nat) (h : i < g.events.size), g.events[i].turn = targetTurn → lo ≤ i ∧ i < hi := by
  obtain ⟨hsz, _, hmono⟩ := hev
  unfold turnEventRange
  dsimp only
  have hszB : (g.stateIndex.indexedEventsSize == g.events.size) = true := beq_iff_eq.mpr hsz
  simp only [hszB, Bool.true_and]
  cases htm : g.stateIndex.turnsMonotonic with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨Nat.zero_le _, Nat.le_refl _, fun i hi _ => ⟨Nat.zero_le _, hi⟩⟩
  | true =>
    simp only [↓reduceIte]
    have htr := (hmono htm).2.2.2 targetTurn
    rcases hpair : g.stateIndex.turnRangeFor targetTurn with ⟨lo, hi⟩
    rw [hpair] at htr
    exact ⟨htr.1, htr.2.1, fun i hiLt hturn => (htr.2.2.2 i).mpr ⟨hiLt, hturn⟩⟩

theorem empty_coreInv : ({} : Game).CoreInv :=
  { seatsAligned := fun _ h => by cases h
    distinctIds := fun _ _ hi => by cases hi
    indexValid := StateIndex.empty_valid
    objIdBounds := fun _ h => by simp at h
    effectIdBounds := fun _ h => by simp at h
    ownedZonesIntegrity := fun _ h => by simp at h
    stackIntegrity := fun _ h => by simp at h
    proposalScopePairing := ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩ }

end Game
end Mtg.Engine
