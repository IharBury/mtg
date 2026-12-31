import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Layers.ApplyChange
import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.LayersEvalExprCore
import Mtg.Engine.Proofs.LayersLayer6Clean
import Mtg.Engine.Proofs.RulesMenace

/-!
# CR 701.60 Suspect Core, Layer & Combat Proofs (`Mtg.Engine.Proofs.RulesSuspectCore`)

Non-precompiled `Mtg.Engine.GameCore`-tier Tier-B formal proof suite (compiling off
`Mtg.Engine.Game:shared` and `Mtg.Engine.OracleParser`) covering **CR 701.60 (Suspect)**
(subrules **CR 701.60a–c** on the 6 November 2026 Comprehensive Rules; see
`Mtg.Engine.Proofs.RulesSuspect` for **CR 701.60d** and execution/trigger proofs) and its
interactions with CR 101.2, CR 110.1, CR 113.7a, CR 400.7, CR 509.1b, CR 612.2 / 613.1c,
CR 613.1a–b,d,f, CR 613.2, CR 613.7, CR 701.27c / 701.28c / 712.15, CR 702.26b,d,
CR 702.111b, CR 707.2, CR 707.10, and CR 708.2:

- **CR 701.60a–b / CR 612.2 / CR 613.1c** (AST, designation tagging, default unsuspected
  status and `suspectedEventIdx = none`, `AstFold`, `AstTransform`, `ExprTransform`, and
  Layer-3 `HasTextChange` functoriality for `PermanentOp.setDesignation _ .suspected _`
  and empty-change invariance for `ObjectPred.hasDesignation .suspected`)
- **CR 701.60b / CR 113.7a / CR 613.7** (designation marker identification and LKI
  consistency across `Game.snapshot`, `Game.lkiEventObjectAsGameObject`,
  `EvalExpr.evalObjectPredWith`, and `Game.evalObjPredL4`, plus `Game.suspectedTimestamp`
  Layer-6 timestamp characterizations under **CR 613.7** and its `(0, 1)` fallback when no
  suspected-event index is stored)
- **CR 701.60a / CR 613.7** (designation state reducer `applyPermanentDesignationEvent`
  and `Game.applyChange` for `PermanentDesignation.suspected`: setting `status.suspected := true`
  with its event-index timestamp, clearing `status.suspected := false` and
  `status.suspectedEventIdx := none` when made no longer suspected, preserving all other
  object fields and all other objects, and returning unchanged state when absent)
- **CR 701.60a** (persistence of `status.suspected` and `status.suspectedEventIdx` until
  leaving the battlefield or being made no longer suspected across every non-leaving permanent
  event—tapping/untapping, turning face up/down, noting a mana type, choosing a copy name,
  exert, regeneration shields, counters, attachments, pairing, protector changes, and every
  non-`.suspected` designation—plus phasing out/in alongside **CR 702.26d**,
  transforming/converting on `.transformed` alongside **CR 701.27c / CR 701.28c / CR 712.15**,
  combat events, damage events, life events, player events, turn/phase/step/cleanup events,
  continuous-effect creation/expiry including Layer 1a copy effects, Layer 2 control changes,
  and Layer 6 ability removals—with **CR 701.60b / CR 613.1f** keeping the designation itself
  across ability loss—delayed triggers, `GameObject.applyChange`, and full `Game.applyChange`
  post-processing)
- **CR 701.60a / CR 400.7** (with **CR 701.60b** for the new non-battlefield object not being
  a permanent) and **CR 701.60b / CR 707.10** (reset to `status.suspected = false` and
  `status.suspectedEventIdx = none` upon leaving the battlefield or moving to any zone as a
  new object in `materializeMovedObject` and `applyZoneMovedEvent`; `status.suspected = false`
  on newly created objects in `applyZoneCreatedEvent` under **CR 701.60b**; and
  `status.suspected = false` on stack copies in `applyStackObjectEvent` under
  **CR 701.60b / CR 707.10**, even when the source `EventObject` carries `suspected = true`)
- **CR 701.60b / CR 613.1a–d,f / CR 613.2 / CR 707.2 / CR 708.2** (non-copiability and
  non-ability designation semantics: toggling `o.status.suspected` and
  `o.status.suspectedEventIdx` leaves Layer 1 copiable values `unmaskedCopiableValues*` /
  `copiableValues*` / `baseCard*` / `activeLayer1CopyChain` / `isCopyObject` /
  `isFaceDownMasked`, Layer 2 `effectiveControllerWithApplied` / `controllerOf`, Layer 3
  `evalLayer3`, clean Layer 4 `evalLayer4Full` / `evalLayer4`, and `evalLayer6LkiSnapshot`
  completely invariant; Layer 6 ability removal never clears `status.suspected`)
- **CR 701.60c / CR 101.2 / CR 509.1b / CR 613.1f / CR 613.7 / CR 702.111b** (plus
  **CR 702.26b** for phased-out suppression and **CR 701.60b / CR 110.1** for non-battlefield
  objects): Layer 6 grants of `Keyword.menace` and `"This creature can't block"` at
  `suspectedTimestamp` (**CR 613.7**) for as long as the permanent is phased in on the
  battlefield and suspected—both face-up and face-down, creature and noncreature permanents—and
  absence when unsuspected (**CR 701.60c / CR 613.1f**), phased out (**CR 702.26b**), or in a
  non-battlefield zone (**CR 701.60b / CR 110.1**); **CR 701.60c / CR 613.1f / CR 613.7**
  timestamp ordering against `AbilityRemoval.all` both before and after becoming suspected (while
  **CR 701.60b / CR 613.1f** preserves `status.suspected` itself via
  `applyChange_loseAllAbilities_preserves_suspected`); **CR 101.2** `cantHaveKeywords`
  forbidding menace while preserving `"This creature can't block"`; and end-to-end combat
  enforcement in `Game.mayDeclareAsBlocker`, `Game.canBlock`, `Game.minBlockersRequired`, and
  `Game.legalBlockerCount` (**CR 701.60c / CR 509.1b / CR 702.111b**).
-/

namespace Mtg.Engine

/-! ### 1. AST, Tagging, `AstFold`, `AstTransform`, & Layer-3 `HasTextChange` (CR 701.60a–b / CR 612.2 / CR 613.1c) -/

theorem PermanentDesignation.suspected_tag :
    PermanentDesignation.suspected.tag = .suspected := rfl

theorem PermanentDesignation.tag_eq_suspected_iff (d : PermanentDesignation) :
    d.tag = .suspected ↔ d = .suspected := by
  cases d <;> simp [PermanentDesignation.tag]

theorem Status.default_suspected :
    ({} : Status).suspected = false := rfl

theorem Status.default_suspectedEventIdx :
    ({} : Status).suspectedEventIdx = none := rfl

theorem Status.withCounterBag_suspected (s : Status) (bag : CounterBag) :
    (s.withCounterBag bag).suspected = s.suspected := rfl

theorem Status.withCounterBag_suspectedEventIdx (s : Status) (bag : CounterBag) :
    (s.withCounterBag bag).suspectedEventIdx = s.suspectedEventIdx := rfl

theorem EventObject.default_suspected :
    ({} : EventObject).suspected = false := rfl

/-- CR 701.60a / CR 612.2 / CR 613.1c: Layer-3 text changes map functorially into the
target object expression of `PermanentOp.setDesignation objs .suspected value`, preserving
the `.suspected` tag and boolean flag. -/
theorem setDesignation_suspected_applyTextChanges (tcs : Array TextChange)
    (objs : ObjectExpr) (value : Bool) :
    HasTextChange.applyTextChanges tcs (PermanentOp.setDesignation objs .suspected value) =
      PermanentOp.setDesignation (HasTextChange.applyTextChanges tcs objs) .suspected value := by
  change (if tcs.isEmpty then PermanentOp.setDesignation objs .suspected value
          else PermanentOp.setDesignation (HasTextChange.applyTextChanges tcs objs) .suspected value) = _
  split
  · rename_i hemp
    have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst htcs
    rfl
  · rfl

theorem setDesignation_suspected_applyTextChanges_empty (objs : ObjectExpr) (value : Bool) :
    HasTextChange.applyTextChanges #[] (PermanentOp.setDesignation objs .suspected value) =
      PermanentOp.setDesignation objs .suspected value := rfl

/-- CR 701.60b / CR 612.2 / CR 613.1c: Empty Layer-3 text changes leave
`ObjectPred.hasDesignation .suspected` unchanged. -/
theorem hasDesignation_suspected_applyTextChanges_empty :
    HasTextChange.applyTextChanges #[] (ObjectPred.hasDesignation .suspected) =
      ObjectPred.hasDesignation .suspected := rfl

theorem mapPermanentOp_setDesignation_suspected (tr : AstTransform)
    (objs : ObjectExpr) (value : Bool) :
    tr.mapPermanentOp (.setDesignation objs .suspected value) =
      .setDesignation (tr.expr.mapObjectExpr objs) .suspected value := rfl

theorem foldPermanentOp_setDesignation_suspected {α : Type} (f : AstFold α) (acc : α)
    (objs : ObjectExpr) (value : Bool) :
    f.foldPermanentOp acc (.setDesignation objs .suspected value) =
      f.expr.foldObjectExpr acc objs := rfl

theorem mapObjectPred_hasDesignation_suspected (tr : ExprTransform) :
    tr.mapObjectPred (.hasDesignation .suspected) =
      tr.onObjectPred (.hasDesignation .suspected) := by
  rw [ExprTransform.mapObjectPred.eq_def]
  rfl

/-! ### 2. Marker Identification, Snapshot, LKI & `suspectedTimestamp` Consistency (CR 701.60b / CR 113.7a / CR 613.7) -/

namespace Game

/-- CR 701.60b / CR 113.7a: `Game.snapshot` preserves `status.suspected` verbatim in
`EventObject.suspected`. -/
theorem snapshot_suspected (g : Game) (o : GameObject) :
    (g.snapshot o).suspected = o.status.suspected := rfl

/-- CR 701.60b / CR 113.7a: Reconstructing an LKI `GameObject` from an `EventObject`
preserves `suspected`. -/
theorem lkiEventObjectAsGameObject_suspected (eo : EventObject) (prepared : Option Bool := none) :
    (Game.lkiEventObjectAsGameObject eo prepared).status.suspected = eo.suspected := rfl

/-- CR 701.60b / CR 113.7a: Round-tripping through `Game.snapshot` and
`Game.lkiEventObjectAsGameObject` preserves `status.suspected`. -/
theorem lkiEventObjectAsGameObject_snapshot_suspected (g : Game) (o : GameObject)
    (prepared : Option Bool := none) :
    (Game.lkiEventObjectAsGameObject (g.snapshot o) prepared).status.suspected =
      o.status.suspected := rfl

/-- CR 701.60b: In Layer 4 static-predicate evaluation, `ObjectPred.hasDesignation .suspected`
identifies a candidate permanent strictly by `cand.status.suspected`. -/
theorem evalObjPredL4_hasDesignation_suspected (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype) :
    g.evalObjPredL4 src srcCtrl cand candL4 (.hasDesignation .suspected) =
      cand.status.suspected := by
  unfold evalObjPredL4 evalObjPredL4With
  rfl

/-- CR 613.7: When `oid` is found in `g` with `status.suspectedEventIdx = some idx`
and `idx < g.events.size`, `Game.suspectedTimestamp g oid` returns `(1, idx)`. -/
theorem suspectedTimestamp_some_lt (g : Game) (oid : ObjectId) (o : GameObject) (idx : Nat)
    (hfind : g.findObject? oid = some o)
    (heidx : o.status.suspectedEventIdx = some idx)
    (hlt : idx < g.events.size) :
    g.suspectedTimestamp oid = (1, idx) := by
  unfold suspectedTimestamp
  rw [hfind]
  dsimp only
  rw [heidx]
  simp [hlt]

/-- CR 613.7 (engine fallback): When `oid` has `status.suspectedEventIdx = none`,
`Game.suspectedTimestamp g oid` returns the fallback timestamp `(0, 1)`. -/
theorem suspectedTimestamp_none_idx (g : Game) (oid : ObjectId) (o : GameObject)
    (hfind : g.findObject? oid = some o)
    (heidx : o.status.suspectedEventIdx = none) :
    g.suspectedTimestamp oid = (0, 1) := by
  unfold suspectedTimestamp
  rw [hfind]
  dsimp only
  rw [heidx]

/-- CR 613.7 (engine fallback): When `oid` is absent from `g`, `Game.suspectedTimestamp g oid`
returns the fallback timestamp `(0, 1)`. -/
theorem suspectedTimestamp_missing (g : Game) (oid : ObjectId)
    (hfind : g.findObject? oid = none) :
    g.suspectedTimestamp oid = (0, 1) := by
  unfold suspectedTimestamp
  rw [hfind]

end Game

namespace EvalExpr

/-- CR 701.60b: On a live object view, `ObjectPred.hasDesignation .suspected` evaluates to
`o.status.suspected`. -/
theorem evalObjectPredWith_hasDesignation_suspected_live (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.live o) (.hasDesignation .suspected) hoist =
      o.status.suspected :=
  evalObjectPredWith_hasDesignation_suspected ops g env (.live o) hoist

/-- CR 701.60b / CR 113.7a: On an LKI snapshot view, `ObjectPred.hasDesignation .suspected`
evaluates to `eo.suspected`. -/
theorem evalObjectPredWith_hasDesignation_suspected_lki (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (eo : EventObject) (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.lki eo) (.hasDesignation .suspected) hoist =
      eo.suspected :=
  evalObjectPredWith_hasDesignation_suspected ops g env (.lki eo) hoist

/-- CR 701.60b / CR 113.7a: Evaluating `.hasDesignation .suspected` on `g.snapshot o` agrees
with live `o.status.suspected`. -/
theorem evalObjectPredWith_hasDesignation_suspected_snapshot (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.lki (g.snapshot o)) (.hasDesignation .suspected) hoist =
      o.status.suspected :=
  evalObjectPredWith_hasDesignation_suspected ops g env (.lki (g.snapshot o)) hoist

end EvalExpr

namespace Game

/-! ### 3. Designation State Reducer (`applyPermanentDesignationEvent` & `applyChange`) (CR 701.60a / CR 613.7) -/

/-- CR 701.60a: When `object.id` is not present in `g`, applying a `.suspected`
designation event leaves `g` unchanged. -/
theorem applyPermanentDesignationEvent_suspected_none (g : Game) (eo : EventObject)
    (gained : Bool) (evIdx? : Option Nat)
    (hnone : findEventObjectIdx? g eo.id = none) :
    g.applyPermanentDesignationEvent eo .suspected gained evIdx? = g := by
  rw [applyPermanentDesignationEvent_suspected]
  split
  · rename_i i h
    rw [hnone] at h
    cases h
  · rfl

/-- CR 701.60a / CR 613.7: When `findEventObjectIdx? g eo.id = some i`, applying a
`.suspected` designation event preserves `g.objects.size`, sets `status.suspected := gained`
and `status.suspectedEventIdx := if gained then evIdx?.orElse (fun _ => o.status.suspectedEventIdx) else none`
at index `i` without changing any other field of `g.objects[i]`, and leaves every other
object `k ≠ i` unchanged. -/
theorem applyPermanentDesignationEvent_suspected_some (g : Game) (eo : EventObject)
    (gained : Bool) (evIdx? : Option Nat) (i : Nat)
    (hidx : findEventObjectIdx? g eo.id = some i) :
    let g' := g.applyPermanentDesignationEvent eo .suspected gained evIdx?
    have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
    let evIdx := if gained then evIdx?.orElse (fun _ => (g.objects[i]'hi).status.suspectedEventIdx) else none
    g'.objects.size = g.objects.size ∧
    (∃ (hi' : i < g'.objects.size),
      g'.objects[i]'hi' =
        { g.objects[i]'hi with
          status := { (g.objects[i]'hi).status with suspected := gained, suspectedEventIdx := evIdx } }) ∧
    (∀ (k : Nat) (hk : k < g.objects.size) (hk' : k < g'.objects.size),
      k ≠ i → g'.objects[k]'hk' = g.objects[k]'hk) := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
  let evIdx := if gained then evIdx?.orElse (fun _ => (g.objects[i]'hi).status.suspectedEventIdx) else none
  have heq : g.applyPermanentDesignationEvent eo .suspected gained evIdx? =
      g.setObjectAt i
        { g.objects[i]'hi with
          status := { (g.objects[i]'hi).status with suspected := gained, suspectedEventIdx := evIdx } }
        hi rfl rfl := by
    rw [applyPermanentDesignationEvent_suspected]
    split
    · rename_i j h
      rw [hidx] at h
      cases h
      rfl
    · rename_i h
      rw [hidx] at h
      cases h
  dsimp only
  rw [heq]
  have hsz : (g.setObjectAt i
      { g.objects[i]'hi with
        status := { (g.objects[i]'hi).status with suspected := gained, suspectedEventIdx := evIdx } }
      hi rfl rfl).objects.size = g.objects.size := by
    simp [setObjectAt]
  refine ⟨hsz, ⟨by omega, ?_⟩, fun k hk hk' hne => ?_⟩
  · simp [setObjectAt, evIdx]
  · simp [setObjectAt, Array.getElem_set, Ne.symm hne]

/-- CR 701.60a / CR 613.7: Setting `status.suspected := true` with event index `some idx` via
`applyPermanentDesignationEvent` sets `(g'.objects[i]).status.suspected = true` and
`(g'.objects[i]).status.suspectedEventIdx = some idx`. -/
theorem applyPermanentDesignationEvent_suspected_sets_true (g : Game) (eo : EventObject)
    (idx : Nat) (i : Nat) (hidx : findEventObjectIdx? g eo.id = some i) :
    let g' := g.applyPermanentDesignationEvent eo .suspected true (some idx)
    ∃ (hi' : i < g'.objects.size),
      (g'.objects[i]'hi').status.suspected = true ∧
      (g'.objects[i]'hi').status.suspectedEventIdx = some idx := by
  rcases applyPermanentDesignationEvent_suspected_some g eo true (some idx) i hidx with ⟨_, ⟨hi', hoi⟩, _⟩
  exact ⟨hi', by simp [hoi], by simp [hoi]⟩

/-- CR 701.60a: Clearing `status.suspected := false` (a spell or ability causing a permanent
to no longer be suspected) sets `(g'.objects[i]).status.suspected = false` and clears
`(g'.objects[i]).status.suspectedEventIdx = none`. -/
theorem applyPermanentDesignationEvent_suspected_clears_false (g : Game) (eo : EventObject)
    (evIdx? : Option Nat) (i : Nat) (hidx : findEventObjectIdx? g eo.id = some i) :
    let g' := g.applyPermanentDesignationEvent eo .suspected false evIdx?
    ∃ (hi' : i < g'.objects.size),
      (g'.objects[i]'hi').status.suspected = false ∧
      (g'.objects[i]'hi').status.suspectedEventIdx = none := by
  rcases applyPermanentDesignationEvent_suspected_some g eo false evIdx? i hidx with ⟨_, ⟨hi', hoi⟩, _⟩
  exact ⟨hi', by simp [hoi], by simp [hoi]⟩

/-- CR 701.60a / CR 613.7: Through full `Game.applyChange`, recording a `.suspected`
designation event updates solely `status.suspected` and `status.suspectedEventIdx` at
index `i`, preserves `objects.size`, and leaves every other object `k ≠ i` unchanged. -/
theorem applyChange_permanent_designation_suspected_some (g : Game) (eo : EventObject)
    (gained : Bool) (evIdx? : Option Nat) (i : Nat)
    (hidx : findEventObjectIdx? g eo.id = some i) :
    let g' := g.applyChange (.rules (.permanent (.designation eo .suspected gained))) evIdx?
    have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
    let evIdx := if gained then evIdx?.orElse (fun _ => (g.objects[i]'hi).status.suspectedEventIdx) else none
    g'.objects.size = g.objects.size ∧
    (∃ (hi' : i < g'.objects.size),
      g'.objects[i]'hi' =
        { g.objects[i]'hi with
          status := { (g.objects[i]'hi).status with suspected := gained, suspectedEventIdx := evIdx } }) ∧
    (∀ (k : Nat) (hk : k < g.objects.size) (hk' : k < g'.objects.size),
      k ≠ i → g'.objects[k]'hk' = g.objects[k]'hk) := by
  simpa only [applyChange_permanent_designation_suspected] using
    applyPermanentDesignationEvent_suspected_some g eo gained evIdx? i hidx

theorem applyChange_permanent_designation_suspected_none (g : Game) (eo : EventObject)
    (gained : Bool) (evIdx? : Option Nat) (hnone : findEventObjectIdx? g eo.id = none) :
    g.applyChange (.rules (.permanent (.designation eo .suspected gained))) evIdx? = g := by
  rw [applyChange_permanent_designation_suspected]
  exact applyPermanentDesignationEvent_suspected_none g eo gained evIdx? hnone

/-! ### 4. Persistence Until Leaving the Battlefield or Unsuspecting (CR 701.60a; with CR 702.26d on phasing, CR 701.27c / CR 701.28c / CR 712.15 on transforming/converting, & CR 701.60b / CR 613.1f on ability removal) -/

/-- Helper predicate: `g2` has the same `objects.size` as `g1` and preserves every object's
`id`, `zone`, `status.suspected`, and `status.suspectedEventIdx`. -/
def PreservesSuspected (g1 g2 : Game) : Prop :=
  g2.objects.size = g1.objects.size ∧
  ∀ (k : Nat) (hk1 : k < g1.objects.size) (hk2 : k < g2.objects.size),
    (g2.objects[k]'hk2).id = (g1.objects[k]'hk1).id ∧
    (g2.objects[k]'hk2).zone = (g1.objects[k]'hk1).zone ∧
    (g2.objects[k]'hk2).status.suspected = (g1.objects[k]'hk1).status.suspected ∧
    (g2.objects[k]'hk2).status.suspectedEventIdx = (g1.objects[k]'hk1).status.suspectedEventIdx

theorem PreservesSuspected.refl (g : Game) : PreservesSuspected g g :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

theorem PreservesSuspected.trans {g1 g2 g3 : Game}
    (h12 : PreservesSuspected g1 g2) (h23 : PreservesSuspected g2 g3) :
    PreservesSuspected g1 g3 := by
  refine ⟨h23.1.trans h12.1, fun k hk1 hk3 => ?_⟩
  have hk2 : k < g2.objects.size := by rw [h12.1]; exact hk1
  rcases h12.2 k hk1 hk2 with ⟨hi1, hz1, hs1, he1⟩
  rcases h23.2 k hk2 hk3 with ⟨hi2, hz2, hs2, he2⟩
  exact ⟨hi2.trans hi1, hz2.trans hz1, hs2.trans hs1, he2.trans he1⟩

theorem PreservesSuspected.of_objects_eq {g1 g2 : Game} (h : g2.objects = g1.objects) :
    PreservesSuspected g1 g2 := by
  refine ⟨by rw [h], fun k hk1 hk2 => ?_⟩
  simp only [h]
  exact ⟨trivial, trivial, trivial, trivial⟩

private theorem preservesSuspected_setObjectAt {g : Game} {i : Nat} {o' : GameObject}
    {hi : i < g.objects.size} {hid : g.objects[i].id = o'.id}
    {hzone : g.objects[i].zone = o'.zone}
    (hsus : o'.status.suspected = g.objects[i].status.suspected)
    (heidx : o'.status.suspectedEventIdx = g.objects[i].status.suspectedEventIdx) :
    PreservesSuspected g (g.setObjectAt i o' hi hid hzone) := by
  refine ⟨by simp [setObjectAt], fun k hk1 hk2 => ?_⟩
  simp only [setObjectAt, Array.getElem_set]
  split
  · rename_i heq
    subst heq
    exact ⟨hid.symm, hzone.symm, hsus, heidx⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

private theorem preservesSuspected_foldl {α : Type} (xs : List α) (f : Game → α → Game)
    (hf : ∀ (acc : Game) (x : α), PreservesSuspected acc (f acc x)) (init : Game) :
    PreservesSuspected init (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact PreservesSuspected.refl init
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact (hf init x).trans (ih (f init x))

/-- CR 701.60a (and CR 702.26d on `.phasedOut` / `.phasedIn`, since phasing does not
change zones): Tapping/untapping (CR 701.60a) and phasing out/in (CR 701.60a / CR 702.26d)
preserve `status.suspected` and `status.suspectedEventIdx` on every object. -/
theorem applyPermanentTapPhaseEvent_preserves_suspected (g : Game) (e : PermanentEvent) :
    PreservesSuspected g (g.applyPermanentTapPhaseEvent e) := by
  unfold applyPermanentTapPhaseEvent
  cases e with
  | tapped _ _ _ | untapped _ | phasedOut _ _ | phasedIn _ _ =>
    dsimp only
    split
    · exact preservesSuspected_setObjectAt rfl rfl
    · exact PreservesSuspected.refl g
  | _ => exact PreservesSuspected.refl g

/-- CR 701.60a (and CR 701.27c / CR 701.28c / CR 712.15 on `.transformed` only, since
transforming/converting does not make the permanent a new object): Turning face up or face
down, noting a mana type, and choosing a copy name (CR 701.60a) as well as
transforming/converting (CR 701.60a / CR 701.27c / CR 701.28c / CR 712.15) preserve
`status.suspected` and `status.suspectedEventIdx` on every object because the permanent has
not left the battlefield. -/
theorem applyPermanentFaceEvent_preserves_suspected (g : Game) (e : PermanentEvent) :
    PreservesSuspected g (g.applyPermanentFaceEvent e) := by
  unfold applyPermanentFaceEvent
  cases e with
  | transformed _ _ | turnedFaceUp _ | turnedFaceDown _ | notedManaType _ _ | chosenCopyName _ _ =>
    dsimp only
    split
    · exact preservesSuspected_setObjectAt rfl rfl
    · exact PreservesSuspected.refl g
  | _ => exact PreservesSuspected.refl g

/-- CR 701.60a: Exerting, clearing exert, and adding/consuming/clearing regeneration shields
preserve `status.suspected` and `status.suspectedEventIdx` on every object. -/
theorem applyPermanentExertRegenEvent_preserves_suspected (g : Game) (e : PermanentEvent) :
    PreservesSuspected g (g.applyPermanentExertRegenEvent e) := by
  unfold applyPermanentExertRegenEvent
  cases e with
  | exerted _ _ | exertCleared _ _ | regenerationShieldAdded _ | regenerationShieldConsumed _ =>
    dsimp only
    split
    · exact preservesSuspected_setObjectAt rfl rfl
    · exact PreservesSuspected.refl g
  | regenerationShieldsCleared ids =>
    dsimp only
    rw [← Array.foldl_toList]
    refine preservesSuspected_foldl ids.toList _ (fun acc id => ?_) g
    split
    · exact preservesSuspected_setObjectAt rfl rfl
    · exact PreservesSuspected.refl acc
  | _ => exact PreservesSuspected.refl g

theorem applyPermanentFaceExertEvent_preserves_suspected (g : Game) (e : PermanentEvent) :
    PreservesSuspected g (g.applyPermanentFaceExertEvent e) := by
  unfold applyPermanentFaceExertEvent
  cases e with
  | transformed _ _ | turnedFaceUp _ | turnedFaceDown _ | notedManaType _ _ | chosenCopyName _ _ =>
    exact applyPermanentFaceEvent_preserves_suspected g _
  | exerted _ _ | exertCleared _ _
  | regenerationShieldAdded _ | regenerationShieldConsumed _ | regenerationShieldsCleared _ =>
    exact applyPermanentExertRegenEvent_preserves_suspected g _
  | _ => exact PreservesSuspected.refl g

/-- CR 701.60a: Adding or removing counters on permanents or players preserves
`status.suspected` and `status.suspectedEventIdx` on every object. -/
theorem applyPermanentCounterEvent_preserves_suspected (g : Game) (target : CounterTarget)
    (kind : CounterKind) (delta : CounterDelta) (evIdx? : Option Nat) :
    PreservesSuspected g (g.applyPermanentCounterEvent target kind delta evIdx?) := by
  unfold applyPermanentCounterEvent
  cases target with
  | player p =>
    apply PreservesSuspected.of_objects_eq
    have hpl : ∀ (f : (h : p.idx < g.players.size) → Array Player),
        (if h : p.idx < g.players.size then { g with players := f h } else g).objects = g.objects := by
      intro f
      by_cases h : p.idx < g.players.size <;> simp only [h, ↓reduceDIte]
    cases delta with
    | put n =>
      cases kind <;> exact hpl _
    | removed n =>
      cases kind with
      | poison =>
        dsimp only
        by_cases h : p.idx < g.players.size
        · simp only [h, ↓reduceDIte]
          split <;> rfl
        · simp only [h, ↓reduceDIte]
      | _ => exact hpl _
  | object eo =>
    dsimp only
    split
    · have hcnt : ∀ (st : Status),
          (st.applyCounterDelta kind delta).suspected = st.suspected ∧
          (st.applyCounterDelta kind delta).suspectedEventIdx = st.suspectedEventIdx := by
        intro st
        cases delta <;> exact ⟨rfl, rfl⟩
      have hset : ∀ (o : GameObject) (k : CounterKind) (idx : Nat),
          (o.setCounterEventIdx k idx).status.suspected = o.status.suspected ∧
          (o.setCounterEventIdx k idx).status.suspectedEventIdx = o.status.suspectedEventIdx := by
        intro o k idx; unfold GameObject.setCounterEventIdx; split <;> exact ⟨rfl, rfl⟩
      have herase : ∀ (o : GameObject) (k : CounterKind),
          (o.eraseCounterEventIdx k).status.suspected = o.status.suspected ∧
          (o.eraseCounterEventIdx k).status.suspectedEventIdx = o.status.suspectedEventIdx := by
        intro o k; unfold GameObject.eraseCounterEventIdx; split <;> exact ⟨rfl, rfl⟩
      refine preservesSuspected_setObjectAt ?_ ?_
      · split
        · split
          · rw [(hset _ _ _).1]; exact (hcnt _).1
          · exact (hcnt _).1
        · split
          · rw [(herase _ _).1]; exact (hcnt _).1
          · exact (hcnt _).1
        · exact (hcnt _).1
      · split
        · split
          · rw [(hset _ _ _).2]; exact (hcnt _).2
          · exact (hcnt _).2
        · split
          · rw [(herase _ _).2]; exact (hcnt _).2
          · exact (hcnt _).2
        · exact (hcnt _).2
    · exact PreservesSuspected.refl g

private theorem preservesSuspected_setObjectAt_ts {g : Game} {i : Nat} {o' : GameObject}
    {hi : i < g.objects.size} {hid : g.objects[i].id = o'.id}
    {hzone : g.objects[i].zone = o'.zone} (ts : Nat)
    (hsus : o'.status.suspected = g.objects[i].status.suspected)
    (heidx : o'.status.suspectedEventIdx = g.objects[i].status.suspectedEventIdx) :
    PreservesSuspected g { g.setObjectAt i o' hi hid hzone with timestamp := ts } :=
  PreservesSuspected.trans
    (preservesSuspected_setObjectAt (hid := hid) (hzone := hzone) hsus heidx)
    (PreservesSuspected.of_objects_eq (g1 := g.setObjectAt i o' hi hid hzone) rfl)

/-- CR 701.60a: Attaching and unattaching permanents (to permanents or players) preserves
`status.suspected` and `status.suspectedEventIdx` on every object. -/
theorem applyPermanentAttachEvent_preserves_suspected (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat) :
    PreservesSuspected g (g.applyPermanentAttachEvent e evIdx?) := by
  unfold applyPermanentAttachEvent
  cases e with
  | attached _ _ _ | attachedToPlayer _ _ _ _ =>
    dsimp only
    split
    · exact preservesSuspected_setObjectAt_ts _ rfl rfl
    · exact PreservesSuspected.refl g
  | unattached _ _ =>
    dsimp only
    split
    · refine preservesSuspected_setObjectAt ?_ ?_
      · dsimp only; split <;> rfl
      · dsimp only; split <;> rfl
    · exact PreservesSuspected.refl g
  | unattachedFromPlayer _ _ =>
    dsimp only
    split
    · exact preservesSuspected_setObjectAt rfl rfl
    · exact PreservesSuspected.refl g
  | _ => exact PreservesSuspected.refl g

/-- CR 701.60a: Every `PermanentEvent` other than `.designation _ .suspected _` preserves
`status.suspected` and `status.suspectedEventIdx` on every object. -/
theorem applyPermanentEvent_preserves_suspected (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat)
    (hne : ∀ (eo : EventObject) (v : Bool), e ≠ .designation eo .suspected v) :
    PreservesSuspected g (g.applyPermanentEvent e evIdx?) := by
  unfold applyPermanentEvent
  cases e with
  | tapped _ _ _ | untapped _ | phasedOut _ _ | phasedIn _ _ =>
    exact applyPermanentTapPhaseEvent_preserves_suspected g _
  | transformed _ _ | turnedFaceUp _ | turnedFaceDown _ | notedManaType _ _
  | exerted _ _ | exertCleared _ _ | chosenCopyName _ _
  | regenerationShieldAdded _ | regenerationShieldConsumed _ | regenerationShieldsCleared _ =>
    exact applyPermanentFaceExertEvent_preserves_suspected g _
  | connived _ _ | explored _ _ _ | exiledWhileActivating _ _ _ _
  | evolved _ _ | trained _ _ | mentored _ _ | exploited _ _ _ | mutated _ _ =>
    exact PreservesSuspected.refl g
  | doorChanged _ rightDoor _ _ _ =>
    dsimp only
    split
    · exact preservesSuspected_setObjectAt (by cases rightDoor <;> rfl) (by cases rightDoor <;> rfl)
    · exact PreservesSuspected.refl g
  | paired a b ctrl =>
    dsimp only
    have hstep : ∀ (st : Game) (oid partner : ObjectId),
        PreservesSuspected st
          (match h : st.findObjectIdx? oid with
           | some i =>
             have hi : i < st.objects.size := st.findObjectIdx?_lt oid i h
             let o := st.objects[i]
             st.setObjectAt i
               { o with status := { o.status with pairedWith := some partner, pairedController := some ctrl } } hi rfl rfl
           | none => st) := fun st oid partner => by
      split
      · exact preservesSuspected_setObjectAt rfl rfl
      · exact PreservesSuspected.refl st
    exact (hstep g a b).trans (hstep _ b a)
  | unpaired a b =>
    dsimp only
    have hstep : ∀ (st : Game) (oid partner : ObjectId),
        PreservesSuspected st
          (match h : st.findObjectIdx? oid with
           | some i =>
             have hi : i < st.objects.size := st.findObjectIdx?_lt oid i h
             let o := st.objects[i]
             if o.status.pairedWith == some partner then
               st.setObjectAt i
                 { o with status := { o.status with pairedWith := none, pairedController := none } } hi rfl rfl
             else st
           | none => st) := fun st oid partner => by
      split
      · dsimp only
        split
        · exact preservesSuspected_setObjectAt rfl rfl
        · exact PreservesSuspected.refl st
      · exact PreservesSuspected.refl st
    exact (hstep g a b).trans (hstep _ b a)
  | protectorChanged battle prot? =>
    dsimp only
    split
    · exact preservesSuspected_setObjectAt rfl rfl
    · exact PreservesSuspected.refl g
  | becamePlotted _ _ =>
    dsimp only
    split
    · exact preservesSuspected_setObjectAt rfl rfl
    · exact PreservesSuspected.refl g
  | counters target kind delta _ =>
    exact applyPermanentCounterEvent_preserves_suspected g target kind delta evIdx?
  | attached _ _ _ | unattached _ _ | attachedToPlayer _ _ _ _ | unattachedFromPlayer _ _ =>
    exact applyPermanentAttachEvent_preserves_suspected g _ evIdx?
  | designation eo d gained =>
    have hd : d ≠ .suspected := fun h => hne eo gained (by rw [h])
    rcases applyPermanentDesignationEvent_other_preserves_suspected g eo d hd gained evIdx? with ⟨hsz, hp⟩
    exact ⟨hsz, fun k hk1 hk2 => hp k hk1 hk2⟩

/-- CR 701.60a: Once a permanent has `status.suspected = true`, no `PermanentEvent` other than
an explicit `.designation _ .suspected false` (causing it to no longer be suspected) ever
clears `status.suspected`. -/
theorem applyPermanentEvent_monotone_suspected (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat) (hnotFalse : ∀ (eo : EventObject), e ≠ .designation eo .suspected false) :
    (g.applyPermanentEvent e evIdx?).objects.size = g.objects.size ∧
    ∀ (k : Nat) (hk : k < g.objects.size) (hk' : k < (g.applyPermanentEvent e evIdx?).objects.size),
      (g.objects[k]'hk).status.suspected = true →
      ((g.applyPermanentEvent e evIdx?).objects[k]'hk').status.suspected = true := by
  by_cases hsus : ∃ eo, e = .designation eo .suspected true
  · rcases hsus with ⟨eo, rfl⟩
    unfold applyPermanentEvent
    dsimp only
    cases hidx : findEventObjectIdx? g eo.id with
    | none =>
      rw [applyPermanentDesignationEvent_suspected_none g eo true evIdx? hidx]
      exact ⟨rfl, fun _ _ _ h => h⟩
    | some i =>
      rcases applyPermanentDesignationEvent_suspected_some g eo true evIdx? i hidx with ⟨hsz, ⟨hi', hoi⟩, hother⟩
      refine ⟨hsz, fun k hk hk' htrue => ?_⟩
      by_cases hki : k = i
      · subst hki
        simp [hoi]
      · rw [hother k hk hk' hki]
        exact htrue
  · have hne : ∀ (eo : EventObject) (v : Bool), e ≠ .designation eo .suspected v := by
      intro eo v heq
      cases v with
      | false => exact hnotFalse eo heq
      | true => exact hsus ⟨eo, heq⟩
    rcases applyPermanentEvent_preserves_suspected g e evIdx? hne with ⟨hsz, hp⟩
    exact ⟨hsz, fun k hk hk' htrue => by rw [(hp k hk hk').2.2.1]; exact htrue⟩

/-- CR 701.60a: Every `CombatEvent` (attacking, blocking, becameBlocked, damage assignment,
removal from combat) preserves `status.suspected` and `status.suspectedEventIdx`. -/
theorem applyCombatEvent_preserves_suspected (g : Game) (e : CombatEvent) :
    PreservesSuspected g (g.applyCombatEvent e) := by
  unfold applyCombatEvent
  cases e with
  | attackersDeclared _ decls =>
    dsimp only
    rw [← Array.foldl_toList]
    refine preservesSuspected_foldl decls.toList _ (fun acc pair => ?_) g
    split
    · exact preservesSuspected_setObjectAt rfl rfl
    · exact PreservesSuspected.refl acc
  | becameAttacking _ _ | becameBlocked _ _ | removedFromCombat _ =>
    dsimp only
    split
    · exact preservesSuspected_setObjectAt rfl rfl
    · exact PreservesSuspected.refl g
  | blockersDeclared _ decls =>
    dsimp only
    rw [← Array.foldl_toList]
    refine preservesSuspected_foldl decls.toList _ (fun acc pair => ?_) g
    split
    · exact preservesSuspected_setObjectAt rfl rfl
    · exact PreservesSuspected.refl acc
  | addedBlockers _ _ _ _ | remainedUnblocked _ =>
    exact PreservesSuspected.refl g
  | damageAssigned _ forAtk _ =>
    cases forAtk <;> exact PreservesSuspected.of_objects_eq rfl

/-- CR 701.60a: Every `DamageEvent` (including marking damage and clearing marked damage at
cleanup) preserves `status.suspected` and `status.suspectedEventIdx`. -/
theorem applyDamageEvent_preserves_suspected (g : Game) (e : DamageEvent) :
    PreservesSuspected g (g.applyDamageEvent e) := by
  unfold applyDamageEvent
  cases e with
  | dealt _ | prevented _ _ _ => exact PreservesSuspected.refl g
  | marked _ _ | markedRemoved _ _ =>
    dsimp only
    split
    · exact preservesSuspected_setObjectAt rfl rfl
    · exact PreservesSuspected.refl g
  | markedCleared ids =>
    dsimp only
    rw [← Array.foldl_toList]
    refine preservesSuspected_foldl ids.toList _ (fun acc id => ?_) g
    split
    · exact preservesSuspected_setObjectAt rfl rfl
    · exact PreservesSuspected.refl acc

/-- CR 701.60a: Every `LifeEvent` leaves `g.objects` unchanged and preserves `status.suspected`. -/
theorem applyLifeEvent_preserves_suspected (g : Game) (e : LifeEvent) :
    PreservesSuspected g (g.applyLifeEvent e) := by
  apply PreservesSuspected.of_objects_eq
  unfold applyLifeEvent
  cases e <;> (dsimp only; first | rfl | (split <;> first | rfl | (split <;> rfl)))

private theorem applyPlayerManaEvent_objects_sus (g : Game) (e : PlayerEvent) :
    (g.applyPlayerManaEvent e).objects = g.objects := by
  unfold applyPlayerManaEvent
  cases e with
  | manaAdded _ _ | manaSpent _ _ _ | manaEmptied _ _ _ _ => dsimp only; split <;> rfl
  | _ => rfl

private theorem applyPlayerLibraryEvent_objects_sus (g : Game) (e : PlayerEvent) :
    (g.applyPlayerLibraryEvent e).objects = g.objects := by
  unfold applyPlayerLibraryEvent
  cases e with
  | scried _ _ _ _ _ | surveilled _ _ _ _ _ | fatesealed _ _ _ _ _ _ => dsimp only; split <;> first | rfl | (split <;> rfl)
  | shuffled _ _ => dsimp only; split <;> rfl
  | _ => rfl

private theorem applyPlayerRingMonarchDesignationEvent_objects_sus (g : Game) (e : PlayerEvent) :
    (g.applyPlayerRingMonarchDesignationEvent e).objects = g.objects := by
  unfold applyPlayerRingMonarchDesignationEvent
  cases e with
  | ringTempted _ _ _ | gainedDesignation _ _ => dsimp only; split <;> rfl
  | becameMonarch _ _ => rfl
  | _ => rfl

private theorem applyPlayerLifecycleEvent_objects_sus (g : Game) (e : PlayerEvent) :
    (g.applyPlayerLifecycleEvent e).objects = g.objects := by
  unfold applyPlayerLifecycleEvent
  cases e with
  | lost _ _ | leftGame _ | speedSet _ _ => dsimp only; split <;> rfl
  | gameEnded _ => rfl
  | _ => rfl

private theorem applyPlayerStatusEvent_objects_sus (g : Game) (e : PlayerEvent) :
    (g.applyPlayerStatusEvent e).objects = g.objects := by
  unfold applyPlayerStatusEvent
  cases e with
  | ringTempted _ _ _ | becameMonarch _ _ | gainedDesignation _ _ =>
    exact applyPlayerRingMonarchDesignationEvent_objects_sus g _
  | _ => exact applyPlayerLifecycleEvent_objects_sus g _

/-- CR 701.60a: Every `PlayerEvent` leaves `g.objects` unchanged and preserves `status.suspected`. -/
theorem applyPlayerEvent_preserves_suspected (g : Game) (e : PlayerEvent) :
    PreservesSuspected g (g.applyPlayerEvent e) := by
  apply PreservesSuspected.of_objects_eq
  unfold applyPlayerEvent
  cases e with
  | manaAdded _ _ | manaSpent _ _ _ | manaEmptied _ _ _ _ =>
    exact applyPlayerManaEvent_objects_sus g _
  | scried _ _ _ _ _ | surveilled _ _ _ _ _ | fatesealed _ _ _ _ _ _ | shuffled _ _ =>
    exact applyPlayerLibraryEvent_objects_sus g _
  | ringTempted _ _ _ | becameMonarch _ _ | gainedDesignation _ _
  | lost _ _ | leftGame _ | speedSet _ _ | gameEnded _ =>
    exact applyPlayerStatusEvent_objects_sus g _
  | _ => rfl

/-- CR 701.60a / CR 613.1a–b,f: Every `ContinuousEffectEvent` (creating or expiring Layer 1a
copy effects, Layer 2 control changes, Layer 4 type changes, Layer 6 ability removals, or
cleanup expirations) leaves `g.objects` completely unchanged and preserves `status.suspected`
and `status.suspectedEventIdx`. -/
theorem applyContinuousEffectEvent_preserves_suspected (g : Game) (e : ContinuousEffectEvent) :
    PreservesSuspected g (g.applyContinuousEffectEvent e) := by
  apply PreservesSuspected.of_objects_eq
  unfold applyContinuousEffectEvent
  cases e with
  | created _ _ => rfl
  | expired _ _ => dsimp only; split <;> rfl

/-- CR 701.60a: Clearing summoning sickness at turn start preserves `status.suspected` and
`status.suspectedEventIdx` on every object. -/
theorem clearSummoningSickFor_preserves_suspected (g : Game) (ap : PlayerId) :
    PreservesSuspected g (g.clearSummoningSickFor ap) := by
  unfold clearSummoningSickFor
  refine ⟨by simp, fun k hk1 hk2 => ?_⟩
  simp only [Array.getElem_map]
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem clearSummoningSickFor_preserves_suspected_of_eq {g g0 : Game}
    (h : g0.objects = g.objects) (ap : PlayerId) :
    PreservesSuspected g (g0.clearSummoningSickFor ap) :=
  (PreservesSuspected.of_objects_eq h).trans (clearSummoningSickFor_preserves_suspected g0 ap)

private theorem if_sameShared_preserves_suspected (b : Bool) (g g0 : Game) (p : PlayerId)
    (h : g0.objects = g.objects) :
    PreservesSuspected g (if b then g0 else g0.clearSummoningSickFor p) := by
  cases b
  · exact clearSummoningSickFor_preserves_suspected_of_eq h p
  · exact PreservesSuspected.of_objects_eq h

private theorem applyTurnBeganEvent_preserves_suspected (g : Game) (priorLimit : Nat)
    (p : PlayerId) (extra : Bool) :
    PreservesSuspected g (g.applyTurnBeganEvent priorLimit p extra) := by
  unfold applyTurnBeganEvent
  exact if_sameShared_preserves_suspected _ g _ p rfl

private theorem applyTurnStepPhaseEvent_objects_sus (g : Game) (e : TurnEvent) :
    (g.applyTurnStepPhaseEvent e).objects = g.objects := by
  unfold applyTurnStepPhaseEvent
  cases e <;> first
    | rfl
    | (dsimp only; split <;> first | rfl | (split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))))

private theorem applyTurnExtraAndDayNightEvent_objects_sus (g : Game) (e : TurnEvent) :
    (g.applyTurnExtraAndDayNightEvent e).objects = g.objects := by
  unfold applyTurnExtraAndDayNightEvent
  cases e with
  | extraStepAdded _ _ => dsimp only; split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
  | dayNightChanged _ => rfl
  | extraPhaseAdded _ afterPhase _ _ _ _ _ =>
    dsimp only
    split
    · cases afterPhase with
      | after ph => cases ph <;> first | rfl | (dsimp only; split <;> rfl)
      | current => dsimp only; split <;> rfl
    · split <;> rfl
  | _ => rfl

/-- CR 701.60a: Every `TurnEvent` (turns, phases, steps, extra turns/phases/steps, day/night)
preserves `status.suspected` and `status.suspectedEventIdx` on every object. -/
theorem applyTurnEvent_preserves_suspected (g : Game) (e : TurnEvent) :
    PreservesSuspected g (g.applyTurnEvent e) := by
  unfold applyTurnEvent
  dsimp only
  cases e with
  | turnBegan p extra =>
    exact applyTurnBeganEvent_preserves_suspected g _ p extra
  | phaseBegan ph =>
    apply PreservesSuspected.of_objects_eq
    unfold applyPhaseBeganEvent
    dsimp only
    (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try rfl)
  | extraTurnAdded _ _ _ =>
    apply PreservesSuspected.of_objects_eq
    unfold applyExtraTurnAddedEvent
    rfl
  | turnEnded _ | departedTurnSkipped _ | turnOrderReversed =>
    exact PreservesSuspected.refl g
  | stepBegan _ _ | stepEnded _ | phaseEnded _ =>
    apply PreservesSuspected.of_objects_eq
    unfold applyTurnStepPhaseMiscEvent
    exact applyTurnStepPhaseEvent_objects_sus g _
  | extraStepAdded _ _ | dayNightChanged _ | extraPhaseAdded _ _ _ _ _ _ _ =>
    apply PreservesSuspected.of_objects_eq
    unfold applyTurnStepPhaseMiscEvent
    exact applyTurnExtraAndDayNightEvent_objects_sus g _

/-- CR 701.60a: Every `DelayedTriggerEvent` leaves `g.objects` unchanged and preserves
`status.suspected` and `status.suspectedEventIdx`. -/
theorem applyDelayedTriggerEvent_preserves_suspected (g : Game) (e : DelayedTriggerEvent) :
    PreservesSuspected g (g.applyDelayedTriggerEvent e) := by
  apply PreservesSuspected.of_objects_eq
  unfold applyDelayedTriggerEvent
  cases e <;> first | rfl | (dsimp only; split <;> rfl)

/-- CR 701.60a: Every `ObjectChange` preserves `o.status.suspected` and
`o.status.suspectedEventIdx`. -/
theorem objectChange_applyChange_preserves_suspected (o : GameObject) (c : ObjectChange) :
    (o.applyChange c).status.suspected = o.status.suspected ∧
    (o.applyChange c).status.suspectedEventIdx = o.status.suspectedEventIdx := by
  cases c with
  | pushLinkedObject _ =>
    unfold GameObject.applyChange
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  | addNotedCreatureType _ =>
    unfold GameObject.applyChange
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

/-- CR 701.60a: Full `Game.applyChange` preserves `status.suspected` and
`status.suspectedEventIdx` across every non-leaving rules event (permanent events other than
`.suspected` designations, combat, damage, life, player, turn, continuous-effect
creation/expiry, and delayed-trigger events), including through `captureExilePermsOnMove`,
`updatePhasedOutTracking`, and `syncBattlefieldControlChanges`. -/
theorem applyChange_preserves_suspected_of_rules (g : Game) (r : RulesEvent)
    (evIdx? : Option Nat) (hr : PreservesSuspected g (g.applyRulesEvent r evIdx?)) :
    PreservesSuspected g (g.applyChange (.rules r) evIdx?) := by
  rcases applyChange_objects_suspected_step g (.rules r) evIdx? with ⟨hsz, hp⟩
  exact hr.trans ⟨hsz, fun k hk1 hk2 => hp k hk1 hk2⟩

theorem applyChange_continuousEffect_preserves_suspected (g : Game) (e : ContinuousEffectEvent)
    (evIdx? : Option Nat) :
    PreservesSuspected g (g.applyChange (.rules (.continuousEffect e)) evIdx?) :=
  applyChange_preserves_suspected_of_rules g (.continuousEffect e) evIdx?
    (applyContinuousEffectEvent_preserves_suspected g e)

theorem applyChange_permanent_preserves_suspected (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat)
    (hne : ∀ (eo : EventObject) (v : Bool), e ≠ .designation eo .suspected v) :
    PreservesSuspected g (g.applyChange (.rules (.permanent e)) evIdx?) :=
  applyChange_preserves_suspected_of_rules g (.permanent e) evIdx?
    (applyPermanentEvent_preserves_suspected g e evIdx? hne)

theorem applyChange_combat_preserves_suspected (g : Game) (e : CombatEvent)
    (evIdx? : Option Nat) :
    PreservesSuspected g (g.applyChange (.rules (.combat e)) evIdx?) :=
  applyChange_preserves_suspected_of_rules g (.combat e) evIdx?
    (applyCombatEvent_preserves_suspected g e)

theorem applyChange_turn_preserves_suspected (g : Game) (e : TurnEvent)
    (evIdx? : Option Nat) :
    PreservesSuspected g (g.applyChange (.rules (.turn e)) evIdx?) :=
  applyChange_preserves_suspected_of_rules g (.turn e) evIdx?
    (applyTurnEvent_preserves_suspected g e)

/-- CR 701.60b / CR 613.1f: Installing a Layer 6 ability-removal continuous effect
(`AbilityRemoval.all` or `AbilityRemoval.loseKeywords`) via `Game.applyChange` preserves
`status.suspected` and `status.suspectedEventIdx` on every object—losing all abilities never
removes the suspected designation. -/
theorem applyChange_loseAllAbilities_preserves_suspected (g : Game) (eid : EffectId)
    (sc : ObjectScope) (rem : AbilityRemoval) (dur : EffectDuration) (evIdx? : Option Nat) :
    PreservesSuspected g
      (g.applyChange (.rules (.continuousEffect (.created eid (.layered sc (.abilities {} rem) dur)))) evIdx?) :=
  applyChange_continuousEffect_preserves_suspected g
    (.created eid (.layered sc (.abilities {} rem) dur)) evIdx?

/-! ### 5. Reset on Leaving the Battlefield & Fresh/Copied Objects (CR 701.60a / CR 400.7 on zone changes, with CR 701.60b for non-battlefield & fresh objects, & CR 701.60b / CR 707.10 on stack copies) -/

/-- CR 701.60a / CR 400.7 (with CR 701.60b for a new non-battlefield object not being a
permanent): Moving an object to any zone—whether leaving the battlefield to
graveyard/exile/hand/library/stack/command/ante/outside, entering the battlefield, or
blinking back onto the battlefield as a new object—always materializes a fresh object with
`status.suspected = false` and `status.suspectedEventIdx = none`, even when
`before.suspected = true` or `after.suspected = true`. -/
theorem materializeMovedObject_suspected_false (before after : EventObject)
    (toZone : Zone) (entersWith : CounterBag) (evIdx? : Option Nat)
    (newId : ObjectId) (ts : Nat) (printed : CardDef) (existing? : Option GameObject) :
    (materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).status.suspected =
      false ∧
    (materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).status.suspectedEventIdx =
      none := by
  have hite : ∀ (c : Bool) (s : Status) (bag : CounterBag),
      (if c then s else s.withCounterBag bag).suspected = s.suspected ∧
      (if c then s else s.withCounterBag bag).suspectedEventIdx = s.suspectedEventIdx := fun c s bag => by
    cases c <;> exact ⟨rfl, rfl⟩
  unfold materializeMovedObject
  dsimp only
  rw [(hite _ _ _).1, (hite _ _ _).2]
  cases toZone <;> exact ⟨rfl, rfl⟩

private theorem putObject_mem_suspected (g : Game) (fresh : GameObject) :
    ∃ (idx : Nat) (h : idx < (g.putObject fresh).objects.size),
      ((g.putObject fresh).objects[idx]'h).id = fresh.id ∧
      ((g.putObject fresh).objects[idx]'h).status.suspected = fresh.status.suspected ∧
      ((g.putObject fresh).objects[idx]'h).status.suspectedEventIdx = fresh.status.suspectedEventIdx := by
  unfold putObject
  dsimp only
  split
  · rename_i idx h
    have hlt := Game.findObjectIdx?_lt _ fresh.id idx h
    refine ⟨idx, ?_, ?_, ?_, ?_⟩
    · simp only [Array.size_set]; exact hlt
    · simp only [Array.getElem_set_self]
    · simp only [Array.getElem_set_self]
    · simp only [Array.getElem_set_self]
  · refine ⟨(if g.stateIndex.objCount == g.objects.size then g
        else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }).objects.size,
        ?_, ?_, ?_, ?_⟩
    · simp only [Array.size_push]; exact Nat.lt_succ_self _
    · simp only [Array.getElem_push_eq]
    · simp only [Array.getElem_push_eq]
    · simp only [Array.getElem_push_eq]

private theorem insertIntoZoneList_objects_sus (st : Game) (oid : ObjectId) (dest : Zone)
    (lp : Option LibraryPosition) :
    (st.insertIntoZoneList oid dest lp).objects = st.objects := by
  unfold insertIntoZoneList
  cases dest with
  | library _ | hand _ | graveyard _ =>
    unfold modifyPlayer
    dsimp only
    split <;> rfl
  | _ => rfl

private theorem remapPerpetualEffects_objects_sus (st : Game) (oldId nid : ObjectId) :
    (st.remapPerpetualEffects oldId nid).objects = st.objects := by
  unfold remapPerpetualEffects
  dsimp only
  split
  · rfl
  · split <;> rfl

private theorem zoneMovedTail_objects_sus (g : Game) (existing : GameObject)
    (before after : EventObject) (toZone : Zone) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (evIdx? : Option Nat) (printed : CardDef) :
    let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
    let fresh := materializeMovedObject before after toZone entersWith evIdx? newId (g.timestamp + 1) printed (some existing)
    let g1 := ((g.stripFromZoneList existing.id .battlefield).replaceObjectMoved existing.id fresh).remapPerpetualEffects existing.id newId
    let g' := ({ g1 with
        nextObjectId := max g1.nextObjectId (newId.raw + 1)
        timestamp := max g1.timestamp (g.timestamp + 1) }).insertIntoZoneList newId toZone libPos
    g'.objects =
      (((g.stripFromZoneList existing.id .battlefield).removeObjectById existing.id).putObject fresh).objects := by
  intro newId fresh g1 g'
  dsimp only [g', g1]
  rw [insertIntoZoneList_objects_sus]
  exact remapPerpetualEffects_objects_sus _ existing.id newId

private theorem array_exists_suspected_false_of_eq {xs ys : Array GameObject} (h : xs = ys)
    {newId : ObjectId}
    (hex : ∃ (idx : Nat) (hlt : idx < ys.size),
      (ys[idx]'hlt).id = newId ∧ (ys[idx]'hlt).status.suspected = false ∧
      (ys[idx]'hlt).status.suspectedEventIdx = none) :
    ∃ (idx : Nat) (hlt : idx < xs.size),
      (xs[idx]'hlt).id = newId ∧ (xs[idx]'hlt).status.suspected = false ∧
      (xs[idx]'hlt).status.suspectedEventIdx = none :=
  h.symm ▸ hex

private theorem zoneMovedTail_suspected_false (g : Game) (existing : GameObject)
    (before after : EventObject) (toZone : Zone) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (evIdx? : Option Nat) (printed : CardDef) :
    let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
    let fresh := materializeMovedObject before after toZone entersWith evIdx? newId (g.timestamp + 1) printed (some existing)
    let g1 := ((g.stripFromZoneList existing.id .battlefield).replaceObjectMoved existing.id fresh).remapPerpetualEffects existing.id newId
    let g' := ({ g1 with
        nextObjectId := max g1.nextObjectId (newId.raw + 1)
        timestamp := max g1.timestamp (g.timestamp + 1) }).insertIntoZoneList newId toZone libPos
    ∃ (idx : Nat) (h : idx < g'.objects.size),
      (GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
        (valid := fun xs idx => idx < xs.size) g'.objects idx h).id = newId ∧
      (GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
        (valid := fun xs idx => idx < xs.size) g'.objects idx h).status.suspected = false ∧
      (GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
        (valid := fun xs idx => idx < xs.size) g'.objects idx h).status.suspectedEventIdx = none := by
  intro newId fresh g1 g'
  have hobjEq : g'.objects =
      (((g.stripFromZoneList existing.id .battlefield).removeObjectById existing.id).putObject fresh).objects :=
    zoneMovedTail_objects_sus g existing before after toZone entersWith libPos evIdx? printed
  rcases putObject_mem_suspected
    ((g.stripFromZoneList existing.id .battlefield).removeObjectById existing.id) fresh with ⟨idx, hlt, hid, hsus, heidx⟩
  rcases materializeMovedObject_suspected_false before after toZone entersWith evIdx?
    newId (g.timestamp + 1) printed (some existing) with ⟨hsus0, heidx0⟩
  exact array_exists_suspected_false_of_eq hobjEq
    ⟨idx, hlt, hid, hsus.trans hsus0, heidx.trans heidx0⟩

/-- CR 701.60a / CR 400.7 (with CR 701.60b when `toZone ≠ .battlefield` since only permanents
can have the suspected designation): Whenever a battlefield permanent `existing` leaves the battlefield
via `applyZoneMovedEvent` to any zone `toZone` (graveyard, exile, hand, library, stack,
command, ante, outside, or blinking back to the battlefield as a new object), the resulting
object at `newId` in `g'.objects` has `status.suspected = false` and
`status.suspectedEventIdx = none`, even when `existing.status.suspected = true`,
`before.suspected = true`, and `after.suspected = true`. -/
theorem applyZoneMovedEvent_leaves_battlefield_suspected_false (g : Game)
    (before after : EventObject) (toZone : Zone) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (evIdx? : Option Nat)
    (existing : GameObject)
    (hexist : before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == .battlefield)) = some existing) :
    let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
    let g' := g.applyZoneMovedEvent before after .battlefield toZone entersWith libPos evIdx?
    ∃ (idx : Nat) (h : idx < g'.objects.size),
      (GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
        (valid := fun xs idx => idx < xs.size) g'.objects idx h).id = newId ∧
      (GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
        (valid := fun xs idx => idx < xs.size) g'.objects idx h).status.suspected = false ∧
      (GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
        (valid := fun xs idx => idx < xs.size) g'.objects idx h).status.suspectedEventIdx = none := by
  dsimp only
  unfold applyZoneMovedEvent
  dsimp only
  rw [hexist]
  have hneq : (Zone.battlefield == Zone.stack) = false := rfl
  simp only [hneq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact zoneMovedTail_suspected_false g existing before after (toZone.toOwnerZone after.owner) entersWith libPos evIdx? _

/-- CR 701.60b: Creating any new object via `applyZoneCreatedEvent` (tokens, emblems,
conjured cards, in any zone) always produces an object with `status.suspected = false` and
`status.suspectedEventIdx = none`, even when `object.suspected = true`. -/
theorem applyZoneCreatedEvent_fresh_suspected_false (g : Game) (object : EventObject)
    (controller : PlayerId) (evIdx? : Option Nat) :
    let newId : ObjectId := object.id.getD ⟨g.nextObjectId⟩
    let g' := g.applyZoneCreatedEvent object controller evIdx?
    ∃ (idx : Nat) (h : idx < g'.objects.size),
      (g'.objects[idx]'h).id = newId ∧
      (g'.objects[idx]'h).status.suspected = false ∧
      (g'.objects[idx]'h).status.suspectedEventIdx = none := by
  dsimp only
  unfold applyZoneCreatedEvent
  dsimp only
  let effZone := object.zone.toOwnerZone object.owner
  let newId : ObjectId := object.id.getD ⟨g.nextObjectId⟩
  let baseStatus : Status :=
    if effZone == Zone.battlefield then
      let faceDown := object.faceDown
      let printed := adjustTokenCardDef object.token object.toCardDef
      let prepared :=
        !faceDown &&
          if object.copiable.isSome then object.prepared
          else object.prepared || printed.entersPrepared
      let echoUnpaid :=
        !faceDown &&
          (object.echoUnpaid || printed.hasEcho || object.keywords.any (fun | .echo _ => true | _ => false))
      let bestowed := object.attachedTo.isSome && object.bestowed
      { tapped := object.tapped
        summoningSick := true
        attackingTarget := object.attackingTarget
        phasedOut := object.phasedOut
        faceDown := faceDown
        chosenOdd := if !faceDown then object.chosenOdd else none
        chosenCreatureType := if !faceDown then object.chosenCreatureType else none
        chosenPlaneswalkerType := if !faceDown then object.chosenPlaneswalkerType else none
        chosenColor := if !faceDown then object.chosenColor else none
        chosenColors := if !faceDown then object.chosenColors else ColorSet.empty
        chosenName := if !faceDown then object.chosenName else none
        chosenCardType := if !faceDown then object.chosenCardType else none
        chosenBasicLandType := if !faceDown then object.chosenBasicLandType else none
        chosenAnchor := if !faceDown then object.chosenAnchor else none
        chosenNumber := if !faceDown then object.chosenNumber else none
        etbLifePaid := if !faceDown then object.etbLifePaid else none
        chosenPlayer := if !faceDown then object.chosenPlayer else none
        secondChosenPlayer := if !faceDown then object.secondChosenPlayer else none
        protector := if !faceDown then object.protector else none
        prepared := prepared
        transformed := object.transformed
        classLevel := object.classLevel
        echoUnpaid := echoUnpaid
        echoControlEventIdx := if echoUnpaid then evIdx? else none
        bestowed := bestowed
        leftDoorUnlocked := !faceDown && object.leftDoorUnlocked
        rightDoorUnlocked := !faceDown && object.rightDoorUnlocked
        leftDoorUnlockedEventIdx := if !faceDown && object.leftDoorUnlocked then evIdx? else none
        rightDoorUnlockedEventIdx := if !faceDown && object.rightDoorUnlocked then evIdx? else none }
    else if effZone == Zone.stack || effZone == Zone.exile then
      { faceDown := object.faceDown, bestowed := effZone == .stack && object.bestowed }
    else {}
  have hbase : baseStatus.suspected = false ∧ baseStatus.suspectedEventIdx = none := by
    dsimp only [baseStatus]
    split
    · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩
  have hst : (if object.counters.isEmpty then baseStatus else baseStatus.withCounterBag object.counters).suspected = false ∧
      (if object.counters.isEmpty then baseStatus else baseStatus.withCounterBag object.counters).suspectedEventIdx = none := by
    split
    · exact hbase
    · rw [Status.withCounterBag_suspected, Status.withCounterBag_suspectedEventIdx]; exact hbase
  let fresh : GameObject :=
    { id := newId
      printed := adjustTokenCardDef object.token object.toCardDef
      owner := object.owner
      controller := if effZone == Zone.battlefield || effZone == Zone.stack then
          object.controller.orElse (fun _ => some controller) else object.controller
      defaultController := if effZone == Zone.battlefield then
          object.defaultController.orElse (fun _ =>
            if effZone == Zone.battlefield || effZone == Zone.stack then
              object.controller.orElse (fun _ => some controller) else object.controller)
        else none
      zone := effZone
      status := if object.counters.isEmpty then baseStatus else baseStatus.withCounterBag object.counters
      timestamp := g.timestamp + 1
      entryEventIdx := evIdx?
      attachedEventIdx := if effZone == Zone.battlefield then
          evIdx?.bind (fun idx => (if effZone == Zone.battlefield then object.attachedTo else none).map (·, idx))
        else none
      counterEventIdx := match evIdx? with
        | some idx => GameObject.initCounterEventIdx
            (if object.counters.isEmpty then baseStatus else baseStatus.withCounterBag object.counters).counters idx
        | none => #[]
      attachedTo := if effZone == Zone.battlefield then object.attachedTo else none
      attachedToPlayer := if effZone == Zone.battlefield then object.attachedToPlayer else none
      adventurerCard := object.adventurerCard
      isCopy := object.isCopy
      isCommander := object.isCommander
      chosenX := if effZone == Zone.stack then object.chosenX else none }
  rcases putObject_mem_suspected g fresh with ⟨idx, hlt, hid, hsus, heidx⟩
  refine ⟨idx, ?_, ?_, ?_, ?_⟩
  · rw [insertIntoZoneList_objects_sus]; exact hlt
  · simp only [insertIntoZoneList_objects_sus]; exact hid
  · simp only [insertIntoZoneList_objects_sus]; exact hsus.trans hst.1
  · simp only [insertIntoZoneList_objects_sus]; exact heidx.trans hst.2

private theorem putObject_mem_suspected_false (g : Game) (fresh : GameObject)
    (nid : ObjectId) (hid : fresh.id = nid)
    (hsus : fresh.status.suspected = false) (heidx : fresh.status.suspectedEventIdx = none) :
    ∃ (idx : Nat) (h : idx < (g.putObject fresh).objects.size),
      ((g.putObject fresh).objects[idx]'h).id = nid ∧
      ((g.putObject fresh).objects[idx]'h).status.suspected = false ∧
      ((g.putObject fresh).objects[idx]'h).status.suspectedEventIdx = none := by
  rcases putObject_mem_suspected g fresh with ⟨idx, hlt, hi, hs, he⟩
  exact ⟨idx, hlt, hi.trans hid, hs.trans hsus, he.trans heidx⟩

/-- CR 701.60b / CR 707.10: Creating a copy on the stack via `StackObjectEvent.copied` always
produces a stack object with `status.suspected = false` and `status.suspectedEventIdx = none`,
even if `copy.suspected = true`. -/
theorem applyStackObjectEvent_copied_suspected_false (g : Game) (original : ObjectId)
    (copy : EventObject) (controller : PlayerId) (evIdx? : Option Nat) :
    let newId : ObjectId := copy.id.getD ⟨g.nextObjectId⟩
    let g' := g.applyStackObjectEvent (.copied original copy controller) evIdx?
    ∃ (idx : Nat) (h : idx < g'.objects.size),
      (g'.objects[idx]'h).id = newId ∧
      (g'.objects[idx]'h).status.suspected = false ∧
      (g'.objects[idx]'h).status.suspectedEventIdx = none := by
  dsimp only
  unfold applyStackObjectEvent
  dsimp only
  apply putObject_mem_suspected_false
  · split <;> rfl
  · split <;> (dsimp only; split <;> first | rfl | (split <;> rfl))
  · split <;> (dsimp only; split <;> first | rfl | (split <;> rfl))

/-! ### 6. Non-Copiability Across Layers 1–4 & LKI Snapshot Independence (CR 701.60b / CR 613.1a–d,f / CR 613.2 / CR 707.2 / CR 708.2) -/

/-- CR 701.60b / CR 708.2: Toggling `o.status.suspected` and `o.status.suspectedEventIdx` does
not affect face-down masking. -/
theorem isFaceDownMasked_suspected_indep (o : GameObject) (b : Bool) (evIdx? : Option Nat) :
    isFaceDownMasked { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      isFaceDownMasked o := rfl

/-- CR 701.60b / CR 613.1a / CR 613.2 / CR 707.2: Toggling `o.status.suspected` and
`o.status.suspectedEventIdx` leaves Layer 1 `baseCard`, `baseCardWithTs`, and `fastBaseCard`
completely unchanged. -/
theorem baseCard_suspected_indep (g : Game) (o : GameObject) (b : Bool) (evIdx? : Option Nat) :
    g.baseCard { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      g.baseCard o := by
  unfold baseCard; rw [copiableValues_suspected_indep g o b evIdx?]

theorem baseCardWithTs_suspected_indep (g : Game) (o : GameObject) (b : Bool) (evIdx? : Option Nat) :
    g.baseCardWithTs { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      g.baseCardWithTs o := by
  unfold baseCardWithTs; rw [copiableValuesWithTs_suspected_indep g o b evIdx?]

theorem fastBaseCard_suspected_indep (g : Game) (hasCopy : Bool) (o : GameObject)
    (b : Bool) (evIdx? : Option Nat) :
    g.fastBaseCard hasCopy
        { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      g.fastBaseCard hasCopy o := by
  unfold fastBaseCard; rw [baseCard_suspected_indep g o b evIdx?]

/-- CR 701.60b / CR 613.1b: Toggling `o.status.suspected` and `o.status.suspectedEventIdx`
leaves Layer 2 `effectiveControllerWithApplied` and `controllerOf` unchanged. -/
theorem effectiveControllerWithApplied_suspected_indep (g : Game) (o : GameObject)
    (b : Bool) (evIdx? : Option Nat) :
    g.effectiveControllerWithApplied
        { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      g.effectiveControllerWithApplied o := by
  unfold effectiveControllerWithApplied
  have hbc := baseCard_suspected_indep g o b evIdx?
  dsimp only
  rw [hbc]
  rfl

theorem controllerOf_suspected_indep (g : Game) (o : GameObject)
    (b : Bool) (evIdx? : Option Nat) :
    g.controllerOf { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      g.controllerOf o := by
  unfold controllerOf effectiveController?
  rw [effectiveControllerWithApplied_suspected_indep]

/-- CR 701.60b / CR 613.1c: Toggling `o.status.suspected` and `o.status.suspectedEventIdx`
leaves Layer 3 `evalLayer3` unchanged. -/
theorem evalLayer3_suspected_indep (g : Game) (o : GameObject)
    (b : Bool) (evIdx? : Option Nat) :
    g.evalLayer3 { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      g.evalLayer3 o := by
  unfold evalLayer3
  have hbc := baseCard_suspected_indep g o b evIdx?
  have hctrl : ∀ p, g.controlledBy
        { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } p =
      g.controlledBy o p := fun p => by
    unfold controlledBy; rw [controllerOf_suspected_indep]
  dsimp only
  simp only [hbc, hctrl]
  rfl

private theorem forIn_list_noop_sus {α β : Type} (xs : List α) (init : β)
    (f : α → β → Id (ForInStep β))
    (h : ∀ x ∈ xs, f x init = pure (ForInStep.yield init)) :
    (ForIn.forIn (m := Id) xs init f) = init := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.forIn_cons]
    simp only [h a List.mem_cons_self, Bind.bind, Pure.pure]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem forIn_array_noop_sus {α β : Type} (arr : Array α) (init : β)
    (f : α → β → Id (ForInStep β))
    (h : ∀ x ∈ arr, f x init = pure (ForInStep.yield init)) :
    (ForIn.forIn (m := Id) arr init f) = init := by
  rw [← Array.forIn_toList]
  exact forIn_list_noop_sus arr.toList init f (fun x hx => h x (Array.mem_def.mpr hx))

private theorem evalLayer4NonBattlefield_congr_sus (g : Game) (o1 o2 : GameObject)
    (hbc : g.baseCard o1 = g.baseCard o2)
    (hl3 : g.evalLayer3 o1 = g.evalLayer3 o2)
    (hfd : isFaceDownMasked o1 = isFaceDownMasked o2)
    (hbe : isBestowAura o1 = isBestowAura o2)
    (hzk : o1.zone.kind = o2.zone.kind) :
    g.evalLayer4NonBattlefield o1 = g.evalLayer4NonBattlefield o2 := by
  unfold evalLayer4NonBattlefield
  dsimp only
  rw [hbc, hl3, hfd, hbe, hzk]

/-- CR 701.60b / CR 613.1d: Toggling `o.status.suspected` and `o.status.suspectedEventIdx`
unconditionally leaves non-battlefield Layer 4 evaluation (`evalLayer4NonBattlefield` and
`evalLayer4NonBattlefieldWithPeers`) unchanged. -/
theorem evalLayer4NonBattlefield_suspected_indep (g : Game) (o : GameObject)
    (b : Bool) (evIdx? : Option Nat) :
    g.evalLayer4NonBattlefield
        { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      g.evalLayer4NonBattlefield o :=
  evalLayer4NonBattlefield_congr_sus g _ o
    (baseCard_suspected_indep g o b evIdx?) (evalLayer3_suspected_indep g o b evIdx?) rfl rfl rfl

theorem evalLayer4NonBattlefieldWithPeers_suspected_indep (g : Game) (o : GameObject)
    (b : Bool) (evIdx? : Option Nat) :
    g.evalLayer4NonBattlefieldWithPeers
        { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      g.evalLayer4NonBattlefieldWithPeers o := by
  unfold evalLayer4NonBattlefieldWithPeers
  dsimp only
  rw [evalLayer4NonBattlefield_suspected_indep g o b evIdx?]
  rfl

private theorem hasActiveBasicLandSetEffect_clean_false_sus (g : Game)
    (hbf : ∀ src ∈ g.battlefield, src.printed.staticAbilities = #[] ∧ src.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    g.hasActiveBasicLandSetEffect (some {}) = false := by
  unfold hasActiveBasicLandSetEffect
  simp only [Option.getD_some, hcmd, heff, Bool.false_and, Bool.false_or, Array.any_empty,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [Array.any_eq_false]
  intro i hi
  have ⟨hst, hnr⟩ := hbf g.battlefield[i] (Array.getElem_mem hi)
  cases hfd : g.battlefield[i].status.faceDown
  · simp [fastBaseCard, hfd, hnr, hst]
  · simp

private theorem evalLayer4Prepare_clean_pending_empty_sus (g : Game) (o : GameObject)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (holm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (horec : o.printed.hasReconfigure = false)
    (hbf : ∀ src ∈ g.battlefield,
      src.printed.staticAbilities = #[] ∧ src.printed.hasSimpleKeyword (.mechanic .livingMetal) = false ∧
      src.printed.hasReconfigure = false ∧ src.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    (g.evalLayer4Prepare o (some g.layerSummary)).pending = #[] := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hbasic := hasActiveBasicLandSetEffect_clean_false_sus g (fun src h => ⟨(hbf src h).1, (hbf src h).2.2.2⟩) hcmd heff
  unfold evalLayer4Prepare evalLayer4PrepareWith
  dsimp only
  rw [hls, hcmd]
  simp only [Option.getD_some, hbasic, Bool.or_false, Bool.not_false, Bool.true_or, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte, Id.run, Bind.bind, Pure.pure]
  rw [forIn_array_noop_sus g.battlefield #[]]
  · have hempty : ∀ (f : GameObject → Array (L4TsSource × Layer4Entry) → Id (ForInStep (Array (L4TsSource × Layer4Entry)))),
        ForIn.forIn (m := Id) (#[] : Array GameObject) #[] f = #[] := fun f => by
      rw [← Array.forIn_toList]; rfl
    cases hfd : o.status.faceDown
    · simp only [fastBaseCard, hfd, hnotRoom, hostat, holm, Bool.false_or, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, Array.isEmpty_empty, Bool.not_true, hempty]
      rw [show (o.printed.keywords.any _) = false from by
        rw [Array.any_eq_false]; intro i hi
        have h := Array.any_eq_false.mp horec i hi
        cases hk : o.printed.keywords[i] <;> (rw [hk] at h; exact h)]
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hempty, ite_self]
    · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hempty]
  · intro src hsrc
    rcases hbf src hsrc with ⟨hsSt, hsLm, hsRec, hsNr⟩
    cases hfd : src.status.faceDown
    · simp only [fastBaseCard, hfd, hsNr, hsSt, hsLm, Bool.false_or, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, Array.isEmpty_empty, Bool.not_true]
      rw [show (src.printed.keywords.any _) = false from by
        rw [Array.any_eq_false]; intro i hi
        have h := Array.any_eq_false.mp hsRec i hi
        cases hk : src.printed.keywords[i] <;> (rw [hk] at h; exact h)]
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, ite_self]
      rfl
    · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rfl

private theorem evalLayer4Prepare_init_congr_sus (g : Game) (o1 o2 : GameObject)
    (ls? : Option LayerSummary)
    (hfbc : g.fastBaseCard (ls?.getD g.layerSummary).hasCopy o1 = g.fastBaseCard (ls?.getD g.layerSummary).hasCopy o2)
    (hl3 : g.evalLayer3 o1 = g.evalLayer3 o2)
    (hbe : isBestowAura o1 = isBestowAura o2)
    (hfd : o1.status.faceDown = o2.status.faceDown)
    (hcct : o1.status.chosenCardType = o2.status.chosenCardType)
    (hrb : g.isLegendaryRingBearer o1 = g.isLegendaryRingBearer o2) :
    (g.evalLayer4Prepare o1 ls?).initTypes = (g.evalLayer4Prepare o2 ls?).initTypes ∧
    (g.evalLayer4Prepare o1 ls?).initSubs = (g.evalLayer4Prepare o2 ls?).initSubs ∧
    (g.evalLayer4Prepare o1 ls?).initSups = (g.evalLayer4Prepare o2 ls?).initSups := by
  unfold evalLayer4Prepare evalLayer4PrepareWith
  dsimp only
  rw [hfbc, hl3, hbe, hfd, hcct, hrb]
  exact ⟨rfl, rfl, rfl⟩

/-- CR 701.60b / CR 613.1d: On a clean board with no static abilities or living metal on
`o`, battlefield permanents, command-zone objects, or active continuous effects, toggling
`o.status.suspected` and `o.status.suspectedEventIdx` leaves Layer 4 `evalLayer4Full` and
`evalLayer4` unchanged. -/
theorem evalLayer4Full_clean_suspected_indep (g : Game) (o : GameObject)
    (b : Bool) (evIdx? : Option Nat)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (holm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (horec : o.printed.hasReconfigure = false)
    (hbf : ∀ src ∈ g.battlefield,
      src.printed.staticAbilities = #[] ∧ src.printed.hasSimpleKeyword (.mechanic .livingMetal) = false ∧
      src.printed.hasReconfigure = false ∧ src.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    g.evalLayer4Full
        { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } }
        (some g.layerSummary) =
      g.evalLayer4Full o (some g.layerSummary) := by
  let o' : GameObject := { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } }
  change g.evalLayer4Full o' (some g.layerSummary) = g.evalLayer4Full o (some g.layerSummary)
  unfold evalLayer4Full
  change (if o.isLkiSnapshot = true then _ else if (!o.isOnBattlefield) = true then _ else _) =
    (if o.isLkiSnapshot = true then _ else if (!o.isOnBattlefield) = true then _ else _)
  by_cases hlki : o.isLkiSnapshot = true
  · simp only [hlki, ↓reduceIte]; rfl
  · simp only [hlki]
    by_cases hbfOn : (!o.isOnBattlefield) = true
    · simp only [hbfOn, ↓reduceIte]
      exact evalLayer4NonBattlefieldWithPeers_suspected_indep g o b evIdx?
    · simp only [hbfOn]
      have hp' := evalLayer4Prepare_clean_pending_empty_sus g o' hostat hnotRoom holm horec hbf hcmd heff
      have hp := evalLayer4Prepare_clean_pending_empty_sus g o hostat hnotRoom holm horec hbf hcmd heff
      rcases evalLayer4Prepare_init_congr_sus g o' o (some g.layerSummary)
          (fastBaseCard_suspected_indep g _ o b evIdx?) (evalLayer3_suspected_indep g o b evIdx?)
          rfl rfl rfl rfl with ⟨ht, hsub, hsup⟩
      unfold evalLayer4Finish evalLayer4FinishWith
      change (if (g.evalLayer4Prepare o' (some g.layerSummary)).pending.isEmpty then _ else _) =
        (if (g.evalLayer4Prepare o (some g.layerSummary)).pending.isEmpty then _ else _)
      rw [hp', hp]
      simp only [Array.isEmpty_empty, ↓reduceIte]
      rw [ht, hsub, hsup]

theorem evalLayer4_clean_suspected_indep (g : Game) (o : GameObject)
    (b : Bool) (evIdx? : Option Nat)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (holm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (horec : o.printed.hasReconfigure = false)
    (hbf : ∀ src ∈ g.battlefield,
      src.printed.staticAbilities = #[] ∧ src.printed.hasSimpleKeyword (.mechanic .livingMetal) = false ∧
      src.printed.hasReconfigure = false ∧ src.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    g.evalLayer4 { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      g.evalLayer4 o := by
  unfold evalLayer4
  have h1 := evalLayer4Full_clean_suspected_indep g o b evIdx? hostat hnotRoom holm horec hbf hcmd heff
  have h2 : g.evalLayer4Full
      { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } none =
      g.evalLayer4Full
      { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } }
      (some g.layerSummary) := by
    unfold evalLayer4Full
    cases o.isLkiSnapshot with
    | false => cases o.isOnBattlefield <;> rfl
    | true => rfl
  have h3 : g.evalLayer4Full o none = g.evalLayer4Full o (some g.layerSummary) := by
    unfold evalLayer4Full
    cases o.isLkiSnapshot with
    | false => cases o.isOnBattlefield <;> rfl
    | true => rfl
  rw [h2, h3, h1]

private theorem objectEntryTimestamp_suspected_indep_l6 (g : Game) (o : GameObject)
    (b : Bool) (evIdx? : Option Nat) :
    g.objectEntryTimestamp { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      g.objectEntryTimestamp o := by
  unfold objectEntryTimestamp
  cases o.isLkiSnapshot
  · cases g.findObject? o.id <;> rfl
  · trivial

/-- CR 701.60b / CR 613.1f: On an LKI snapshot object (which already stores its pre-departure
evaluated keywords and static abilities), toggling `status.suspected` and
`status.suspectedEventIdx` leaves `evalLayer6LkiSnapshot` unchanged. -/
theorem evalLayer6LkiSnapshot_suspected_indep (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (o : GameObject) (b : Bool) (evIdx? : Option Nat) :
    evalLayer6LkiSnapshot g needStaticsTs mode
        { o with status := { o.status with suspected := b, suspectedEventIdx := evIdx? } } =
      evalLayer6LkiSnapshot g needStaticsTs mode o := by
  unfold evalLayer6LkiSnapshot
  rw [objectEntryTimestamp_suspected_indep_l6]
  rfl

/-! ### 7. Layer-6 Grants (`menace` & `"This creature can't block"`), CR 613.7 Timestamps, CR 101.2 `cantHaveKeywords`, & Combat Enforcement (CR 701.60c / CR 101.2 / CR 509.1b / CR 613.1f / CR 613.7 / CR 702.111b; plus CR 702.26b for phased-out & CR 701.60b / CR 110.1 for non-battlefield objects) -/

/-- The exact static ability `"This creature can't block"` granted in Layer 6 by the suspected
designation (CR 701.60c). -/
abbrev suspectedCantBlockStatic : StaticAbility :=
  .ruleModifying none (.combat (.cantBlock .self none))

/-- The exact Layer-6 unified entry constructed by `evalLayer6SelfPending` for a suspected
battlefield permanent `o` (CR 701.60c). -/
abbrev suspectedL6Entry (idx : Nat) (oid : ObjectId) (trackKw isKwMode : Bool) : Layer6UnifiedEntry :=
  { idx := idx
    scope := .objects #[oid]
    addKw := if trackKw then #[Keyword.menace] else #[]
    addStaticsRaw := if !isKwMode then #[suspectedCantBlockStatic] else #[] }

/-- Timestamp ordering predicate matching `runLayer6Entries`'s Layer 6 comparator (CR 613.7). -/
abbrev l6TsLt (a b : Nat × Nat) : Bool :=
  if a.1 != b.1 then a.1 < b.1 else a.2 < b.2

private theorem objectId_beq_self_sus (id : ObjectId) : (id == id) = true := by
  cases id with
  | mk n => exact Nat.beq_refl n

/-- CR 613.7: Layer 6 resolves `L6TsSource.suspected` directly to
`g.suspectedTimestamp o.id`. -/
theorem resolveL6Ts_suspected (g : Game) (o : GameObject) (oObjTs baseTs : Nat × Nat) :
    resolveL6Ts g o oObjTs baseTs .suspected = g.suspectedTimestamp o.id := rfl

private theorem castForBlitzFast_false_of (g : Game) (id : ObjectId)
    (h : GameEvent.castForBlitz g.events id = false) :
    castForBlitzFast g id = false := by
  unfold castForBlitzFast
  rw [h]
  simp

private theorem castForDashFast_false_of (g : Game) (id : ObjectId)
    (h : GameEvent.castForDash g.events id = false) :
    castForDashFast g id = false := by
  unfold castForDashFast
  rw [h]
  simp

/-- CR 701.60c / CR 613.1f / CR 613.7: For a phased-in battlefield permanent with
`o.status.suspected = true`, no counters, and no Blitz/Dash cast records,
`evalLayer6SelfPending` appends solely the `.suspected` Layer-6 entry granting `Keyword.menace`
(when `trackKw = true`) and `suspectedCantBlockStatic` (when `isKwMode = false`)—regardless of
whether the permanent is face-up, face-down (`isMaskedOrStripped = true`), creature, or
noncreature. -/
theorem evalLayer6SelfPending_suspected_true (g : Game) (o : GameObject)
    (isFull isKwMode trackKw isStackAb isMaskedOrStripped : Bool)
    (hbf : o.isOnBattlefield = true)
    (hsus : o.status.suspected = true)
    (hnoWard : o.status.faceDownWard = false)
    (hcnts : o.status.counters = #[])
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false) :
    evalLayer6SelfPending g o isFull isKwMode trackKw isStackAb isMaskedOrStripped #[] =
      #[(.suspected, suspectedL6Entry 0 o.id trackKw isKwMode)] := by
  unfold evalLayer6SelfPending
  rw [castForBlitzFast_false_of g o.id hblitz, castForDashFast_false_of g o.id hdash]
  simp [hbf, hsus, hnoWard, hcnts, suspectedL6Entry, suspectedCantBlockStatic]

/-- CR 701.60c / CR 613.1f: When `o.status.suspected = false` (and `o` has no counters or
Blitz/Dash cast records or face-down ward), `evalLayer6SelfPending` emits `#[]`. -/
theorem evalLayer6SelfPending_suspected_false (g : Game) (o : GameObject)
    (isFull isKwMode trackKw isStackAb isMaskedOrStripped : Bool)
    (hsus : o.status.suspected = false)
    (hnoWard : o.status.faceDownWard = false)
    (hcnts : o.status.counters = #[])
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false) :
    evalLayer6SelfPending g o isFull isKwMode trackKw isStackAb isMaskedOrStripped #[] = #[] := by
  unfold evalLayer6SelfPending
  rw [castForBlitzFast_false_of g o.id hblitz, castForDashFast_false_of g o.id hdash]
  simp [hsus, hnoWard, hcnts]

/-- CR 702.26b / CR 613.1f (for a phased-out permanent, treated as though it does not exist)
and CR 701.60b / CR 110.1 / CR 613.1f (for an object in a non-battlefield zone, since only
permanents can have the suspected designation): When `o` is not phased in on the battlefield
(`o.isOnBattlefield = false`) and has no counters, `evalLayer6SelfPending` emits `#[]` even
if `o.status.suspected = true`. -/
theorem evalLayer6SelfPending_suspected_notOnBattlefield (g : Game) (o : GameObject)
    (isFull isKwMode trackKw isStackAb isMaskedOrStripped : Bool)
    (hnonBf : o.isOnBattlefield = false)
    (hcnts : o.status.counters = #[]) :
    evalLayer6SelfPending g o isFull isKwMode trackKw isStackAb isMaskedOrStripped #[] = #[] := by
  unfold evalLayer6SelfPending
  simp [hnonBf, hcnts]

/-- CR 701.60c / CR 613.1f: Applying the suspected Layer-6 entry adds `Keyword.menace` when
`trackKw = true` and adds `suspectedCantBlockStatic` (with timestamp `tsOf e`) when
`isKwMode = false` and `mode ≠ .keywords`. -/
theorem applyLayer6Entry_suspected_grants (mode : Layer6Mode) (trackKw isKwMode isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (idx : Nat) (oid : ObjectId) :
    let e := suspectedL6Entry idx oid trackKw isKwMode
    let res := applyLayer6Entry mode trackKw isOnBf tsOf cur e
    (trackKw = true → KeywordAbility.hasMenace res.kw = true) ∧
    (isKwMode = false → mode ≠ .keywords →
      (suspectedCantBlockStatic, tsOf e) ∈ res.staticsWithTs ∧
      suspectedCantBlockStatic ∈ res.staticsWithTs.map Prod.fst) := by
  constructor
  · intro htk
    subst htk
    exact applyLayer6Entry_suspected_hasMenace mode isOnBf tsOf cur idx oid _
  · intro hik hmode
    subst hik
    unfold applyLayer6Entry
    cases mode with
    | keywords => exact absurd rfl hmode
    | statics =>
      have hne : (#[suspectedCantBlockStatic]).isEmpty = false := rfl
      have hsk : (Layer6Mode.statics == .keywords) = false := rfl
      have hss : (Layer6Mode.statics == .statics) = true := rfl
      simp only [suspectedL6Entry, suspectedCantBlockStatic, applyLayer6Removal,
        Bool.not_false, ↓reduceIte, hne, hsk, hss, Bool.or_false, Bool.false_eq_true,
        Array.map_singleton, Array.mem_append, Array.mem_singleton, Array.map_append]
      exact ⟨Or.inr trivial, Or.inr trivial⟩
    | full =>
      have hne : (#[suspectedCantBlockStatic]).isEmpty = false := rfl
      have hfk : (Layer6Mode.full == .keywords) = false := rfl
      have hfs : (Layer6Mode.full == .statics) = false := rfl
      simp only [suspectedL6Entry, suspectedCantBlockStatic, applyLayer6Removal,
        Bool.not_false, ↓reduceIte, hne, hfk, hfs, Bool.or_false, Bool.false_eq_true,
        Array.map_singleton, Array.mem_append, Array.mem_singleton, Array.map_append]
      exact ⟨Or.inr trivial, Or.inr trivial⟩

/-- CR 701.60c / CR 613.1f: Applying `AbilityRemoval.all` removes both `Keyword.menace` and
`suspectedCantBlockStatic` from the Layer-6 state (`kw = #[]`, `staticsWithTs = #[]`). -/
theorem applyLayer6Entry_loseAll_strips_suspected (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (idx : Nat) (oid : ObjectId) :
    let eRem : Layer6UnifiedEntry := { idx := idx, scope := .objects #[oid], rem := .all }
    let res := applyLayer6Entry mode trackKw isOnBf tsOf cur eRem
    (trackKw = true → res.kw = #[]) ∧ res.staticsWithTs = #[] := by
  unfold applyLayer6Entry applyLayer6Removal
  cases trackKw <;> cases isOnBf <;> cases mode <;>
    exact ⟨fun h => by first | rfl | exact Bool.noConfusion h, rfl⟩

private theorem evalLayer6Loop_pair_independent
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (applyStep : Layer6State → Layer6UnifiedEntry → Layer6State)
    (e1 e2 : Layer6UnifiedEntry) (s : Layer6State)
    (hne : e1.idx ≠ e2.idx)
    (h1 : ∀ st, entryApplies st e1 = true)
    (h2 : ∀ st, entryApplies st e2 = true) :
    evalLayer6Loop entryApplies applyStep 2 #[e1, e2] s =
      applyStep (applyStep s e1) e2 := by
  have h21 : (e2.idx != e1.idx) = true := by simp [Ne.symm hne]
  have h11 : (e1.idx != e1.idx) = false := by simp
  have hfilt2 : (#[e1, e2].filter (fun e => entryApplies s e)) = #[e1, e2] := by
    simp [h1, h2]
  have hfind : (#[e1, e2].find? (fun a => !#[e1, e2].any (fun b =>
      a.idx != b.idx && (entryApplies s a != entryApplies (applyStep s b) a)))) = some e1 := by
    simp [h1]
  have hrem1 : (#[e1, e2].filter (fun e => e.idx != e1.idx)) = #[e2] := by
    simp [h21]
  unfold evalLayer6Loop
  rw [hfilt2]
  change evalLayer6Loop entryApplies applyStep 1
      (#[e1, e2].filter (fun e => e.idx != ((#[e1, e2].find? (fun a => !#[e1, e2].any (fun b =>
        a.idx != b.idx && (entryApplies s a != entryApplies (applyStep s b) a)))).getD e1).idx))
      (applyStep s ((#[e1, e2].find? (fun a => !#[e1, e2].any (fun b =>
        a.idx != b.idx && (entryApplies s a != entryApplies (applyStep s b) a)))).getD e1)) = _
  rw [hfind]
  dsimp only [Option.getD]
  rw [hrem1]
  unfold evalLayer6Loop
  have hfilt1 : (#[e2].filter (fun e => entryApplies (applyStep s e1) e)) = #[e2] := by
    simp [h2]
  have hfind2 : (#[e2].find? (fun a => !#[e2].any (fun b =>
      a.idx != b.idx && (entryApplies (applyStep s e1) a != entryApplies (applyStep (applyStep s e1) b) a)))) = some e2 := by
    simp
  rw [hfilt1]
  change evalLayer6Loop entryApplies applyStep 0
      (#[e2].filter (fun e => e.idx != ((#[e2].find? (fun a => !#[e2].any (fun b =>
        a.idx != b.idx && (entryApplies (applyStep s e1) a != entryApplies (applyStep (applyStep s e1) b) a)))).getD e2).idx))
      (applyStep (applyStep s e1) ((#[e2].find? (fun a => !#[e2].any (fun b =>
        a.idx != b.idx && (entryApplies (applyStep s e1) a != entryApplies (applyStep (applyStep s e1) b) a)))).getD e2)) = _
  rw [hfind2]
  rfl

/-- CR 701.60c / CR 613.1f / CR 613.7: When the suspected entry precedes a later-timestamp
`AbilityRemoval.all` entry in `evalLayer6Loop`, the later removal strips both `Keyword.menace`
and `suspectedCantBlockStatic` (leaving `kw = #[]` and `staticsWithTs = #[]`). -/
theorem evalLayer6Loop_suspected_before_loseAll (g : Game) (o : GameObject)
    (oIsCr : Bool) (l4Subs : Array CardSubtype) (mode : Layer6Mode)
    (trackKw isKwMode isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (s : Layer6State) (idxSus idxRem : Nat) (hne : idxSus ≠ idxRem) :
    let eSus := suspectedL6Entry idxSus o.id trackKw isKwMode
    let eRem : Layer6UnifiedEntry := { idx := idxRem, scope := .objects #[o.id], rem := .all }
    let res := evalLayer6Loop (layer6EntryApplies g o oIsCr l4Subs)
      (applyLayer6Entry mode trackKw isOnBf tsOf) 2 #[eSus, eRem] s
    (trackKw = true → res.kw = #[]) ∧ res.staticsWithTs = #[] := by
  intro eSus eRem res
  have h1 : ∀ st, layer6EntryApplies g o oIsCr l4Subs st eSus = true := fun st => by
    simp [layer6EntryApplies, eSus, objectId_beq_self_sus]
  have h2 : ∀ st, layer6EntryApplies g o oIsCr l4Subs st eRem = true := fun st => by
    simp [layer6EntryApplies, eRem, objectId_beq_self_sus]
  have hloop : res = applyLayer6Entry mode trackKw isOnBf tsOf
      (applyLayer6Entry mode trackKw isOnBf tsOf s eSus) eRem :=
    evalLayer6Loop_pair_independent _ _ eSus eRem s hne h1 h2
  rw [hloop]
  exact applyLayer6Entry_loseAll_strips_suspected mode trackKw isOnBf tsOf _ idxRem o.id

/-- CR 701.60c / CR 613.1f / CR 613.7: When an earlier-timestamp `AbilityRemoval.all` entry
precedes the suspected entry in `evalLayer6Loop` (e.g. a permanent loses all abilities and
subsequently becomes suspected), the suspected entry applies second and grants both
`Keyword.menace` (when `trackKw = true`) and `suspectedCantBlockStatic` (when `isKwMode = false`
and `mode ≠ .keywords`). -/
theorem evalLayer6Loop_loseAll_before_suspected (g : Game) (o : GameObject)
    (oIsCr : Bool) (l4Subs : Array CardSubtype) (mode : Layer6Mode)
    (trackKw isKwMode isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (s : Layer6State) (idxSus idxRem : Nat) (hne : idxRem ≠ idxSus) :
    let eSus := suspectedL6Entry idxSus o.id trackKw isKwMode
    let eRem : Layer6UnifiedEntry := { idx := idxRem, scope := .objects #[o.id], rem := .all }
    let res := evalLayer6Loop (layer6EntryApplies g o oIsCr l4Subs)
      (applyLayer6Entry mode trackKw isOnBf tsOf) 2 #[eRem, eSus] s
    (trackKw = true → KeywordAbility.hasMenace res.kw = true) ∧
    (isKwMode = false → mode ≠ .keywords →
      (suspectedCantBlockStatic, tsOf eSus) ∈ res.staticsWithTs ∧
      suspectedCantBlockStatic ∈ res.staticsWithTs.map Prod.fst) := by
  intro eSus eRem res
  have h1 : ∀ st, layer6EntryApplies g o oIsCr l4Subs st eRem = true := fun st => by
    simp [layer6EntryApplies, eRem, objectId_beq_self_sus]
  have h2 : ∀ st, layer6EntryApplies g o oIsCr l4Subs st eSus = true := fun st => by
    simp [layer6EntryApplies, eSus, objectId_beq_self_sus]
  have hloop : res = applyLayer6Entry mode trackKw isOnBf tsOf
      (applyLayer6Entry mode trackKw isOnBf tsOf s eRem) eSus :=
    evalLayer6Loop_pair_independent _ _ eRem eSus s hne h1 h2
  rw [hloop]
  exact applyLayer6Entry_suspected_grants mode trackKw isKwMode isOnBf tsOf _ idxSus o.id

/-- CR 101.2 / CR 701.60c / CR 613.1f: When a `"can't have menace"` rule forbids
`Keyword.menace` in `cantHaveForbiddenKeywords`, `finalizeLayer6State` removes `Keyword.menace`
from `st.kw` while leaving `st.staticsWithTs` (including `suspectedCantBlockStatic`) completely
intact. -/
theorem finalizeLayer6State_cantHaveMenace_keeps_statics (g : Game) (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State)
    (hbf : o.isOnBattlefield = true)
    (hforb : Keyword.menace ∈ cantHaveForbiddenKeywords g peerStaticsOf? o) :
    KeywordAbility.hasMenace
      (finalizeLayer6State g mode true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw = false ∧
    (finalizeLayer6State g mode true o bc oTcs intrinsicLandMana peerStaticsOf? st).staticsWithTs =
      st.staticsWithTs := by
  have hforbNe : (cantHaveForbiddenKeywords g peerStaticsOf? o).isEmpty = false := by
    cases h : (cantHaveForbiddenKeywords g peerStaticsOf? o).isEmpty with
    | false => rfl
    | true =>
      have hemp := Array.isEmpty_iff.mp h
      rw [hemp] at hforb
      simp at hforb
  unfold finalizeLayer6State
  dsimp only
  simp only [hbf, Bool.true_and, hforbNe, Bool.false_eq_true, ↓reduceIte]
  cases hemp : st.kw.isEmpty with
  | true =>
    have hkw0 : st.kw = #[] := Array.isEmpty_iff.mp hemp
    have hmen0 : KeywordAbility.hasMenace st.kw = false := by
      rw [hkw0]; simp [KeywordAbility.hasMenace, KeywordAbility.hasSimple]
    cases mode <;> exact ⟨hmen0, rfl⟩
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    have hremMen := applyLayer6Removal_loseMenace_hasMenace true
      (cantHaveForbiddenKeywords g peerStaticsOf? o) st hforb
    have hremStat :
        (applyLayer6Removal true true
          (.loseKeywords (cantHaveForbiddenKeywords g peerStaticsOf? o)) st).staticsWithTs =
          st.staticsWithTs := rfl
    cases mode <;> exact ⟨hremMen, hremStat⟩

/-! #### End-to-End Vanilla-Battlefield Layer 6 Proofs (Non-Empty Battlefield Supported) -/

private theorem forIn_list_inv_sus {α σ : Type} (xs : List α) (P : σ → Prop)
    (f : α → σ → Id (ForInStep σ))
    (hf : ∀ x ∈ xs, ∀ s, P s → ∃ s', f x s = pure (ForInStep.yield s') ∧ P s')
    (s0 : σ) (h0 : P s0) :
    P (ForIn.forIn (m := Id) xs s0 f) := by
  induction xs generalizing s0 with
  | nil => exact h0
  | cons a rest ih =>
    rw [List.forIn_cons]
    rcases hf a List.mem_cons_self s0 h0 with ⟨s1, hstep, hs1⟩
    simp only [hstep, Bind.bind, Pure.pure]
    exact ih (fun x hx => hf x (List.mem_cons_of_mem a hx)) s1 hs1

private theorem forIn_array_inv_sus {α σ : Type} (arr : Array α) (P : σ → Prop)
    (f : α → σ → Id (ForInStep σ))
    (hf : ∀ x ∈ arr, ∀ s, P s → ∃ s', f x s = pure (ForInStep.yield s') ∧ P s')
    (s0 : σ) (h0 : P s0) :
    P (ForIn.forIn (m := Id) arr s0 f) := by
  rw [← Array.forIn_toList]
  exact forIn_list_inv_sus arr.toList P f (fun x hx => hf x (Array.mem_def.mpr hx)) s0 h0

private theorem forIn_empty_sus {α σ : Type} (s0 : σ) (f : α → σ → Id (ForInStep σ)) :
    ForIn.forIn (m := Id) (#[] : Array α) s0 f = s0 := by
  rw [← Array.forIn_toList]; rfl

private theorem cantHaveForbiddenKeywords_vanilla_empty (g : Game)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (o : GameObject)
    (hbf : ∀ p ∈ g.battlefield, p.printed.staticAbilities = #[] ∧ p.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (hlsCopy : g.layerSummary.hasCopy = false)
    (hlsGrant : g.layerSummary.hasGrantedStaticAbilities = false)
    (hlsCant : g.layerSummary.hasCantHaveKeywords = false) :
    cantHaveForbiddenKeywords g peerStaticsOf? o = #[] := by
  unfold cantHaveForbiddenKeywords
  cases hbfOn : o.isOnBattlefield with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlsCant, hlsGrant, hlsCopy, hcmd,
      Id.run, Bind.bind, Pure.pure, forIn_empty_sus]
    rw [forIn_array_noop_sus g.battlefield (false, (#[] : Array GameObject))]
    · simp only [Bool.false_eq_true, ↓reduceIte, forIn_empty_sus]
    · intro p hp
      have ⟨hst, hnr⟩ := hbf p hp
      cases hfd : p.status.faceDown with
      | false =>
        simp only [fastBaseCard, hfd, hnr, hst, Bool.false_or, Bool.and_false, Bool.not_false,
          Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rfl

private theorem scanLayer6Board_vanilla_clean (g : Game) (mode : Layer6Mode)
    (o : GameObject) (isStackAb : Bool)
    (hbf : ∀ p ∈ g.battlefield, p.printed.staticAbilities = #[] ∧ p.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (hlsCopy : g.layerSummary.hasCopy = false)
    (hlsBasic : g.layerSummary.hasBasicLandSet = false)
    (hlsGrant : g.layerSummary.hasGrantedStaticAbilities = false)
    (hlsCw : g.layerSummary.hasCwAbilities = false) :
    let sc := scanLayer6Board g g.layerSummary g.battlefield (g.zoneObjects .command) mode o isStackAb
    sc.hasBoardBasicLandSet = false ∧ sc.hasBoardStaticGrant = false ∧
    sc.hasBoardStripOrGrant = false ∧ sc.hasBoardKwDepL6 = false ∧
    sc.hasBoardAnyL6 = false ∧ sc.hasBoardKwL6 = false := by
  unfold scanLayer6Board
  cases isStackAb with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hlsCopy, hlsBasic, hlsGrant, hlsCw, hcmd,
      Bool.not_false, Bool.and_false, Id.run, Bind.bind, Pure.pure, forIn_empty_sus]
    have hfinish : ∀ (st : Array ObjectId × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Array GameObject),
        (st.2.1 = false ∧ st.2.2.1 = false ∧ st.2.2.2.1 = false ∧ st.2.2.2.2.1 = false ∧
          st.2.2.2.2.2.1 = false ∧ st.2.2.2.2.2.2.1 = false ∧ st.2.2.2.2.2.2.2.1 = false) →
        st.2.1 = false ∧ st.2.2.1 = false ∧ st.2.2.2.2.1 = false ∧
          st.2.2.2.2.2.1 = false ∧ st.2.2.2.2.2.2.1 = false ∧ st.2.2.2.2.2.2.2.1 = false := by
      rintro st ⟨h1, h2, _, h4, h5, h6, h7⟩
      exact ⟨h1, h2, h4, h5, h6, h7⟩
    cases hbfOn : o.isOnBattlefield with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply hfinish
      refine forIn_array_inv_sus g.battlefield
        (fun (s : Array ObjectId × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Array GameObject) =>
          s.2.1 = false ∧ s.2.2.1 = false ∧ s.2.2.2.1 = false ∧ s.2.2.2.2.1 = false ∧
          s.2.2.2.2.2.1 = false ∧ s.2.2.2.2.2.2.1 = false ∧ s.2.2.2.2.2.2.2.1 = false)
        _ ?_ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rintro src hsrc ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ hs
      have ⟨hst, hnr⟩ := hbf src hsrc
      cases hfd : src.status.faceDown <;> cases src.attachedTo
      · simp only [fastBaseCard, hfd, hnr, hst, Bool.false_or, Bool.and_false, Bool.not_false,
          Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl, hs⟩
      · simp only [fastBaseCard, hfd, hnr, hst, Bool.false_or, Bool.and_false, Bool.not_false,
          Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
        split <;> exact ⟨_, rfl, hs⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl, hs⟩
      · simp only [Bool.not_true, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
        split <;> exact ⟨_, rfl, hs⟩
    | true =>
      simp only [↓reduceIte]
      rw [forIn_array_noop_sus g.players]
      · apply hfinish
        refine forIn_array_inv_sus g.battlefield
          (fun (s : Array ObjectId × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Array GameObject) =>
            s.2.1 = false ∧ s.2.2.1 = false ∧ s.2.2.2.1 = false ∧ s.2.2.2.2.1 = false ∧
            s.2.2.2.2.2.1 = false ∧ s.2.2.2.2.2.2.1 = false ∧ s.2.2.2.2.2.2.2.1 = false)
          _ ?_ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rintro src hsrc ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ hs
        have ⟨hst, hnr⟩ := hbf src hsrc
        cases hfd : src.status.faceDown <;> cases src.attachedTo
        · simp only [fastBaseCard, hfd, hnr, hst, Bool.false_or, Bool.and_false, Bool.not_false,
            Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, hs⟩
        · simp only [fastBaseCard, hfd, hnr, hst, Bool.false_or, Bool.and_false, Bool.not_false,
            Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
          split <;> split <;> exact ⟨_, rfl, hs⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, hs⟩
        · simp only [Bool.not_true, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
          split <;> split <;> exact ⟨_, rfl, hs⟩
      · intro pl hpl
        rw [hgy pl hpl]
        simp only [forIn_empty_sus]
        rfl

private theorem evalLayer6Prepare_vanilla_pending (g : Game) (mode : Layer6Mode)
    (evalPeer? : Option (Bool → Layer6Mode → GameObject → Layer6State))
    (o : GameObject) (bc : CardDef)
    (hbcStat : bc.staticAbilities = #[])
    (hbf : ∀ p ∈ g.battlefield, p.printed.staticAbilities = #[] ∧ p.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    let prep := evalLayer6Prepare g mode evalPeer? o bc
    prep.trackKw = (mode != .statics) ∧
    prep.isMaskedOrStripped = isFaceDownMasked o ∧
    prep.mappedOwnStatics = #[] ∧
    prep.pending = evalLayer6SelfPending g o (mode == .full) (mode == .keywords)
      (mode != .statics) (isStackAbilityObj o) (isFaceDownMasked o) #[] := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hsc := scanLayer6Board_vanilla_clean g mode o (isStackAbilityObj o) hbf hcmd hgy
    (by simp [hls]) (by simp [hls]) (by simp [hls]) (by simp [hls])
  rcases hsc with ⟨hbasic, hgrant, hstrip, hkwdep, hany, hkw⟩
  rw [hls] at hbasic hgrant hstrip hkwdep hany hkw
  unfold evalLayer6Prepare evalLayer6PrepareCore
  dsimp only
  simp only [hls, hbasic, hgrant, hstrip, hkwdep, hany, hkw, hbcStat,
    Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
    Array.isEmpty_empty, Bool.or_true, ↓reduceIte, Array.foldl_empty]
  cases mode <;> simp

private theorem finalizeLayer6State_noForbidden_kw_statics (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State)
    (hforb : cantHaveForbiddenKeywords g peerStaticsOf? o = #[]) :
    (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw = st.kw ∧
    (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).staticsWithTs =
      st.staticsWithTs := by
  unfold finalizeLayer6State
  simp only [hforb, Array.isEmpty_empty, ↓reduceIte, ite_self]
  cases mode <;> cases trackKw <;> exact ⟨rfl, rfl⟩

private theorem evalLayer6Aux_vanilla_suspected_core (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hsus : o.status.suspected = true)
    (hnoWard : o.status.faceDownWard = false)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (hcnts : o.status.counters = #[])
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : ∀ p ∈ g.battlefield, p.printed.staticAbilities = #[] ∧ p.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    let st := g.evalLayer6Aux needStaticsTs mode fuel o
    (mode ≠ .statics → KeywordAbility.hasMenace st.kw = true) ∧
    (mode ≠ .keywords → suspectedCantBlockStatic ∈ st.staticsWithTs.map Prod.fst) ∧
    (needStaticsTs = true → mode ≠ .keywords →
      (suspectedCantBlockStatic, maxTs (g.objectEntryTimestamp o) (g.suspectedTimestamp o.id)) ∈
        st.staticsWithTs) := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hcvNotRoom : (g.copiableValues o).isRoomCard = false := by
    unfold copiableValues unmaskedCopiableValues
    simp only [hlki, hls, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.or_true]
    split
    · cases o.status.faceDownForest <;> cases o.status.faceDownCyberman <;> simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
    · split
      · simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
      · exact hnotRoom
  have hbcStat : (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1.staticAbilities = #[] := by
    cases needStaticsTs with
    | false =>
      unfold baseCard copiableValues unmaskedCopiableValues
      simp only [hlki, hls, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.or_true]
      split
      · cases o.status.faceDownForest <;> cases o.status.faceDownCyberman <;> simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
      · split
        · simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
        · simp only [hnotRoom, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hostat]
    | true =>
      unfold baseCardWithTs copiableValuesWithTs unmaskedCopiableValuesWithTs
      simp only [hlki, hls, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.or_true]
      split
      · cases o.status.faceDownForest <;> cases o.status.faceDownCyberman <;> simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
      · split
        · simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
        · simp only [hnotRoom, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hostat]
  have hne1 : ∀ {α : Type} (x : α), (#[x]).isEmpty = false := fun _ => rfl
  have hstep : ∀ evalPeer?,
      let st := evalLayer6Step g needStaticsTs mode evalPeer? o
      (mode ≠ .statics → KeywordAbility.hasMenace st.kw = true) ∧
      (mode ≠ .keywords → suspectedCantBlockStatic ∈ st.staticsWithTs.map Prod.fst) ∧
      (needStaticsTs = true → mode ≠ .keywords →
        (suspectedCantBlockStatic, maxTs (g.objectEntryTimestamp o) (g.suspectedTimestamp o.id)) ∈
          st.staticsWithTs) := by
    intro evalPeer?
    unfold evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, ↓reduceIte]
    let bc := (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1
    let prep := evalLayer6Prepare g mode evalPeer? o bc
    have hprep := evalLayer6Prepare_vanilla_pending g mode evalPeer? o bc hbcStat hbf hcmd hgy heff
    rcases hprep with ⟨htrk, _, _, hpend0⟩
    have hpend : prep.pending =
        #[(.suspected, suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords))] := by
      rw [hpend0]
      exact evalLayer6SelfPending_suspected_true g o _ _ _ _ _ hbfOn hsus hnoWard hcnts hblitz hdash
    have hforb := cantHaveForbiddenKeywords_vanilla_empty g (some prep.peerStaticsOf) o
      hbf hcmd (by simp [hls]) (by simp [hls]) (by simp [hls])
    have hfin := fun st => finalizeLayer6State_noForbidden_kw_statics g mode prep.trackKw
      o bc prep.oTcs prep.intrinsicLandMana (some prep.peerStaticsOf) st hforb
    cases needStaticsTs with
    | false =>
      simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]
      dsimp only [prep, bc] at hfin
      simp only [Bool.false_eq_true, ↓reduceIte] at hfin
      have hpend' : (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).pending =
          #[(.suspected, suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords))] := hpend
      have htrk' : (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).trackKw = (mode != .statics) := htrk
      rw [hpend']
      unfold runLayer6Entries
      dsimp only
      simp only [hne1, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, Array.size_singleton,
        beq_self_eq_true, Bool.not_false, Bool.and_self, Array.getElem_singleton]
      have happ : layer6EntryApplies g o
          (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).oIsCreature
          (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).l4Subtypes
          (mkLayer6InitState mode (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).trackKw
            o (g.baseCard o) (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).oTcs
            (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).intrinsicLandMana
            (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).mappedOwnStatics
            (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).isMaskedOrStripped (0, 0))
          (suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords)) = true := by
        simp [layer6EntryApplies, objectId_beq_self_sus]
      rw [happ]
      simp only [↓reduceIte]
      have hfin' := hfin (applyLayer6Entry mode (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).trackKw
        o.isOnBattlefield (fun _ => (0, 0))
        (mkLayer6InitState mode (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).trackKw
          o (g.baseCard o) (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).oTcs
          (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).intrinsicLandMana
          (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).mappedOwnStatics
          (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).isMaskedOrStripped (0, 0))
        (suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords)))
      rw [hfin'.1, hfin'.2, htrk']
      have hgr := applyLayer6Entry_suspected_grants mode (mode != .statics) (mode == .keywords)
        o.isOnBattlefield (fun _ => (0, 0))
        (mkLayer6InitState mode (mode != .statics) o (g.baseCard o)
          (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).oTcs
          (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).intrinsicLandMana
          (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).mappedOwnStatics
          (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).isMaskedOrStripped (0, 0))
        0 o.id
      refine ⟨fun hms => hgr.1 (by cases mode <;> first | exact absurd rfl hms | rfl),
        fun hmk => (hgr.2 (by cases mode <;> first | exact absurd rfl hmk | rfl) hmk).2,
        fun h => h.elim⟩
    | true =>
      simp only [hcvNotRoom, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hpend' : (evalLayer6Prepare g mode evalPeer? o (g.baseCardWithTs o).1).pending =
          #[(.suspected, suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords))] := hpend
      have htrk' : (evalLayer6Prepare g mode evalPeer? o (g.baseCardWithTs o).1).trackKw = (mode != .statics) := htrk
      rw [hpend']
      unfold runLayer6Entries
      dsimp only
      simp only [hne1, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, Array.size_singleton,
        Bool.not_true, Bool.and_false, Array.map_singleton, Nat.reduceLT]
      have happ : layer6EntryApplies g o
          (evalLayer6Prepare g mode evalPeer? o (g.baseCardWithTs o).1).oIsCreature
          (evalLayer6Prepare g mode evalPeer? o (g.baseCardWithTs o).1).l4Subtypes
          (mkLayer6InitState mode (evalLayer6Prepare g mode evalPeer? o (g.baseCardWithTs o).1).trackKw
            o (g.baseCardWithTs o).1 (evalLayer6Prepare g mode evalPeer? o (g.baseCardWithTs o).1).oTcs
            (evalLayer6Prepare g mode evalPeer? o (g.baseCardWithTs o).1).intrinsicLandMana
            (evalLayer6Prepare g mode evalPeer? o (g.baseCardWithTs o).1).mappedOwnStatics
            (evalLayer6Prepare g mode evalPeer? o (g.baseCardWithTs o).1).isMaskedOrStripped
            (g.baseCardWithTs o).2)
          { suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords) with
            ts := resolveL6Ts g o (g.objectEntryTimestamp o) (g.baseCardWithTs o).2 .suspected } = true := by
        simp [layer6EntryApplies, objectId_beq_self_sus]
      have hloop1 : ∀ (ap : Layer6State → Layer6UnifiedEntry → Bool)
          (f : Layer6State → Layer6UnifiedEntry → Layer6State)
          (e : Layer6UnifiedEntry) (s : Layer6State),
          ap s e = true → evalLayer6Loop ap f 1 #[e] s = f s e := by
        intro ap f e s ha
        unfold evalLayer6Loop
        have hflt : (#[e].filter (fun x => ap s x)) = #[e] := by simp [ha]
        rw [hflt]
        have hfnd : (#[e].find? (fun a => !#[e].any (fun b =>
            a.idx != b.idx && (ap s a != ap (f s b) a)))) = some e := by simp
        have hpos : (0 : Nat) < (#[e]).size := by simp
        simp only [hpos, ↓reduceDIte, hfnd, Option.getD_some]
        rfl
      rw [hloop1 _ _ _ _ happ]
      dsimp only [prep, bc] at hfin
      simp only [↓reduceIte] at hfin
      rw [(hfin _).1, (hfin _).2, htrk', resolveL6Ts_suspected]
      have htsEq : ∀ (f : Layer6UnifiedEntry → Nat × Nat) (t : Nat × Nat) (s : Layer6State),
          applyLayer6Entry mode (mode != .statics) o.isOnBattlefield f s
            { suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords) with ts := t } =
          applyLayer6Entry mode (mode != .statics) o.isOnBattlefield
            (fun e => f { e with ts := t }) s
            (suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords)) := fun f t s => by
        unfold applyLayer6Entry; rfl
      rw [htsEq]
      have hgr' := applyLayer6Entry_suspected_grants mode (mode != .statics) (mode == .keywords)
        o.isOnBattlefield (fun e => maxTs (g.objectEntryTimestamp o) ({ e with ts := g.suspectedTimestamp o.id }).ts)
        (mkLayer6InitState mode (mode != .statics) o (g.baseCardWithTs o).1
          (evalLayer6Prepare g mode evalPeer? o (g.baseCardWithTs o).1).oTcs
          (evalLayer6Prepare g mode evalPeer? o (g.baseCardWithTs o).1).intrinsicLandMana
          (evalLayer6Prepare g mode evalPeer? o (g.baseCardWithTs o).1).mappedOwnStatics
          (evalLayer6Prepare g mode evalPeer? o (g.baseCardWithTs o).1).isMaskedOrStripped
          (g.baseCardWithTs o).2)
        0 o.id
      refine ⟨fun hms => hgr'.1 (by cases mode <;> first | exact absurd rfl hms | rfl),
        fun hmk => (hgr'.2 (by cases mode <;> first | exact absurd rfl hmk | rfl) hmk).2,
        fun _ hmk => (hgr'.2 (by cases mode <;> first | exact absurd rfl hmk | rfl) hmk).1⟩
  cases fuel with
  | zero => exact hstep none
  | succ fuel' => exact hstep _

/-- CR 701.60c / CR 613.1f: On a vanilla battlefield (no static abilities on battlefield
permanents, command zone, or graveyards, and no active continuous effects), any phased-in
suspected battlefield permanent `o` (face-up or face-down, creature or noncreature) has
`Game.hasMenace g o = true`. -/
theorem hasMenace_vanilla_suspected (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hsus : o.status.suspected = true)
    (hnoWard : o.status.faceDownWard = false)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (hcnts : o.status.counters = #[])
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : ∀ p ∈ g.battlefield, p.printed.staticAbilities = #[] ∧ p.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    g.hasMenace o = true := by
  unfold hasMenace hasSimpleKeyword currentKeywords
  exact (evalLayer6Aux_vanilla_suspected_core g false .keywords 2 o
    hlki hbfOn hsus hnoWard hostat hnotRoom hcnts hblitz hdash hbf hcmd hgy heff).1 (fun h => by cases h)

/-- CR 701.60c / CR 613.1f: On a vanilla battlefield, any phased-in suspected battlefield
permanent `o` (face-up or face-down, creature or noncreature) has `"This creature can't block"`
(`suspectedCantBlockStatic`) in `Game.staticAbilities g o`. -/
theorem staticAbilities_vanilla_suspected_contains_cantBlock (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hsus : o.status.suspected = true)
    (hnoWard : o.status.faceDownWard = false)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (hcnts : o.status.counters = #[])
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : ∀ p ∈ g.battlefield, p.printed.staticAbilities = #[] ∧ p.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    suspectedCantBlockStatic ∈ g.staticAbilities o := by
  unfold staticAbilities
  exact (evalLayer6Aux_vanilla_suspected_core g false .statics 2 o
    hlki hbfOn hsus hnoWard hostat hnotRoom hcnts hblitz hdash hbf hcmd hgy heff).2.1 (fun h => by cases h)

/-- CR 701.60c / CR 613.1f / CR 613.7: In full Layer-6 evaluation (`evalLayer6Fast` and
`evalLayer6`), any phased-in suspected battlefield permanent `o` on a vanilla battlefield has
both `Keyword.menace` and `suspectedCantBlockStatic` (stamped at
`maxTs (g.objectEntryTimestamp o) (g.suspectedTimestamp o.id)` in `evalLayer6`). -/
theorem evalLayer6_vanilla_suspected (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hsus : o.status.suspected = true)
    (hnoWard : o.status.faceDownWard = false)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (hcnts : o.status.counters = #[])
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : ∀ p ∈ g.battlefield, p.printed.staticAbilities = #[] ∧ p.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    KeywordAbility.hasMenace (g.evalLayer6Fast o).kw = true ∧
    suspectedCantBlockStatic ∈ (g.evalLayer6Fast o).staticsWithTs.map Prod.fst ∧
    KeywordAbility.hasMenace (g.evalLayer6 o).kw = true ∧
    (suspectedCantBlockStatic, maxTs (g.objectEntryTimestamp o) (g.suspectedTimestamp o.id)) ∈
      (g.evalLayer6 o).staticsWithTs := by
  have hfast := evalLayer6Aux_vanilla_suspected_core g false .full 2 o
    hlki hbfOn hsus hnoWard hostat hnotRoom hcnts hblitz hdash hbf hcmd hgy heff
  have hfull := evalLayer6Aux_vanilla_suspected_core g true .full 2 o
    hlki hbfOn hsus hnoWard hostat hnotRoom hcnts hblitz hdash hbf hcmd hgy heff
  exact ⟨hfast.1 (fun h => by cases h), hfast.2.1 (fun h => by cases h),
    hfull.1 (fun h => by cases h), hfull.2.2 rfl (fun h => by cases h)⟩

private theorem evalLayer6_vanilla_emptyPending (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (hbf : ∀ p ∈ g.battlefield, p.printed.staticAbilities = #[] ∧ p.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[])
    (hselfEmpty : ∀ isFull isKwMode trackKw isStackAb isMaskedOrStripped,
      evalLayer6SelfPending g o isFull isKwMode trackKw isStackAb isMaskedOrStripped #[] = #[]) :
    g.staticAbilities o = #[] ∧
    (isFaceDownMasked o = true ∨ KeywordAbility.hasMenace o.printed.keywords = false →
      g.hasMenace o = false) := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hbc : g.baseCard o =
      if isFaceDownMasked o then
        if o.status.faceDownForest then { name := "", types := #[.land], subtypes := #[.forest] }
        else if o.status.faceDownCyberman then
          { name := "", types := #[.artifact, .creature], subtypes := #[CardSubtype.ofName "Cyberman"],
            power := some (.fixed 2), toughness := some (.fixed 2) }
        else { name := "", types := #[.creature],
               keywords := if o.status.faceDownWard then #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))] else #[],
               power := some (.fixed 2), toughness := some (.fixed 2) }
      else if isFaceDownExiled o then { name := "" }
      else o.printed := by
    unfold baseCard copiableValues unmaskedCopiableValues
    simp only [hlki, hls, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.or_true]
    split
    · cases o.status.faceDownForest <;> cases o.status.faceDownCyberman <;> simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
    · split
      · simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
      · simp [hnotRoom]
  have hbcStat : (g.baseCard o).staticAbilities = #[] := by
    rw [hbc]; split
    · split
      · rfl
      · split <;> rfl
    · split
      · rfl
      · exact hostat
  have hpend : ∀ mode evalPeer?,
      (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).pending = #[] := fun mode evalPeer? => by
    have hp := (evalLayer6Prepare_vanilla_pending g mode evalPeer? o (g.baseCard o)
      hbcStat hbf hcmd hgy heff).2.2.2
    rw [hp]
    exact hselfEmpty ..
  have hforb : ∀ mode evalPeer?,
      cantHaveForbiddenKeywords g
        (some (evalLayer6Prepare g mode evalPeer? o (g.baseCard o)).peerStaticsOf) o = #[] :=
    fun mode evalPeer? =>
      cantHaveForbiddenKeywords_vanilla_empty g _ o hbf hcmd
        (by simp [hls]) (by simp [hls]) (by simp [hls])
  constructor
  · unfold staticAbilities evalLayer6Aux evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
    unfold runLayer6Entries
    rw [hpend .statics _]
    simp only [Array.isEmpty_empty, ↓reduceIte]
    rw [(finalizeLayer6State_noForbidden_kw_statics g .statics _ o _ _ _ _ _ (hforb .statics _)).2]
    have hms := (evalLayer6Prepare_vanilla_pending g .statics
      (some (fun need m x => evalLayer6Aux g need m 1 x)) o (g.baseCard o)
      hbcStat hbf hcmd hgy heff).2.2.1
    rw [hms]
    unfold mkLayer6InitState
    simp only [Array.isEmpty_empty, Bool.or_true, ↓reduceIte]
    split
    · simp
    · split <;> simp
  · intro hnoMen
    unfold hasMenace hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
    unfold runLayer6Entries
    rw [hpend .keywords _]
    simp only [Array.isEmpty_empty, ↓reduceIte]
    rw [(finalizeLayer6State_noForbidden_kw_statics g .keywords _ o _ _ _ _ _ (hforb .keywords _)).1]
    have hprep := evalLayer6Prepare_vanilla_pending g .keywords
      (some (fun need m x => evalLayer6Aux g need m 1 x)) o (g.baseCard o)
      hbcStat hbf hcmd hgy heff
    rcases hprep with ⟨_, hmask, _, _⟩
    have hoTcs : (evalLayer6Prepare g .keywords
      (some (fun need m x => evalLayer6Aux g need m 1 x)) o (g.baseCard o)).oTcs = #[] := by
      unfold evalLayer6Prepare evalLayer6PrepareCore evalLayer3; rw [hls]; simp
    rw [hmask, hoTcs]
    unfold mkLayer6InitState
    cases hfd : isFaceDownMasked o with
    | true =>
      simp only [↓reduceIte]
      split
      · simp [KeywordAbility.hasSimple]; rfl
      · simp [KeywordAbility.hasSimple]
    | false =>
      cases hfe : isFaceDownExiled o with
      | true =>
        have hbcO : g.baseCard o = { name := "" } := by rw [hbc, hfd, hfe]; rfl
        simp only [Bool.false_eq_true, ↓reduceIte, Array.isEmpty_empty, hbcO]
        exact (resolveProtectionKeywords_hasSimple .menace o #[] false).trans (by simp [KeywordAbility.hasSimple])
      | false =>
        have hprintedNo : KeywordAbility.hasMenace o.printed.keywords = false := by
          rcases hnoMen with h1 | h2
          · rw [hfd] at h1; cases h1
          · exact h2
        have hbcO : g.baseCard o = o.printed := by rw [hbc, hfd, hfe]; rfl
        simp only [Bool.false_eq_true, ↓reduceIte, Array.isEmpty_empty, hbcO]
        exact (resolveProtectionKeywords_hasSimple .menace o o.printed.keywords false).trans hprintedNo

/-- CR 701.60c / CR 613.1f: When `o.status.suspected = false` on a vanilla battlefield (with
no printed static abilities, counters, or Blitz/Dash), `o` has empty `Game.staticAbilities g o`
(so suspected's `"This creature can't block"` ends as soon as the permanent is no longer
suspected), and if `o` has no printed menace (or is face-down masked), `Game.hasMenace g o = false`. -/
theorem evalLayer6_vanilla_unsuspected (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hsus : o.status.suspected = false)
    (hnoWard : o.status.faceDownWard = false)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (hcnts : o.status.counters = #[])
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : ∀ p ∈ g.battlefield, p.printed.staticAbilities = #[] ∧ p.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    g.staticAbilities o = #[] ∧
    (isFaceDownMasked o = true ∨ KeywordAbility.hasMenace o.printed.keywords = false →
      g.hasMenace o = false) :=
  evalLayer6_vanilla_emptyPending g o hlki hostat hnotRoom hbf hcmd hgy heff
    (fun isFull isKwMode trackKw isStackAb isMaskedOrStripped =>
      evalLayer6SelfPending_suspected_false g o isFull isKwMode trackKw isStackAb isMaskedOrStripped
        hsus hnoWard hcnts hblitz hdash)

/-- CR 702.26b / CR 613.1f (for a phased-out permanent) and CR 701.60b / CR 110.1 / CR 613.1f
(for a non-battlefield object): When `o.isOnBattlefield = false` on a vanilla battlefield,
`o.status.suspected = true` confers neither `suspectedCantBlockStatic` nor `Keyword.menace`
in Layer 6. -/
theorem evalLayer6_vanilla_suspected_notOnBattlefield (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hnonBf : o.isOnBattlefield = false)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (hcnts : o.status.counters = #[])
    (hbf : ∀ p ∈ g.battlefield, p.printed.staticAbilities = #[] ∧ p.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    g.staticAbilities o = #[] ∧
    (isFaceDownMasked o = true ∨ KeywordAbility.hasMenace o.printed.keywords = false →
      g.hasMenace o = false) :=
  evalLayer6_vanilla_emptyPending g o hlki hostat hnotRoom hbf hcmd hgy heff
    (fun isFull isKwMode trackKw isStackAb isMaskedOrStripped =>
      evalLayer6SelfPending_suspected_notOnBattlefield g o isFull isKwMode trackKw isStackAb isMaskedOrStripped
        hnonBf hcnts)

/-! #### End-to-End CR 613.7 Timestamp Interaction Between Suspected and `AbilityRemoval.all` -/

private theorem layerSummary_single_loseAll (g : Game) (eid : EffectId) (oid : ObjectId)
    (dur : EffectDuration)
    (heff : g.activeEffects = #[(eid, .layered (.objects #[oid]) (.abilities {} .all) dur)]) :
    g.layerSummary.hasCopy = false ∧
    g.layerSummary.hasBasicLandSet = false ∧
    g.layerSummary.hasGrantedStaticAbilities = false ∧
    g.layerSummary.hasCwAbilities = false ∧
    g.layerSummary.hasCantHaveKeywords = false ∧
    g.layerSummary.hasAbilities = true ∧
    g.layerSummary.hasAbilityRemovalAll = true ∧
    g.layerSummary.hasColorlessGrant = false := by
  unfold layerSummary
  rw [heff]
  simp
  rfl

private theorem range_forIn'_size_one_sus {σ : Type} (n : Nat) (hn : n = 1) (s0 r : σ)
    (f : (a : Nat) → a ∈ [0:n] → σ → Id (ForInStep σ))
    (h0 : 0 ∈ [0:n])
    (hf : f 0 h0 s0 = pure (ForInStep.yield r)) :
    (ForIn'.forIn' (m := Id) [0:n] s0 f).run = r := by
  subst hn
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  change (ForIn'.forIn' (m := Id) [0] s0 (fun a ha s => f a _ s)).run = r
  simp only [List.forIn'_cons, List.forIn'_nil, Bind.bind, Pure.pure]
  rw [hf]
  rfl

private theorem appendLayer6EffectsPending_single_loseAll (g : Game) (o : GameObject)
    (oCtrl : PlayerId) (ctrl? : Option PlayerId) (mode : Layer6Mode)
    (srcRelPred : StaticAbility → Bool)
    (peerKwOf : GameObject → Array KeywordAbility)
    (peerHasKwExtra : GameObject → KeywordTag → Bool)
    (peerStaticsOf : GameObject → Array StaticAbility)
    (grantedColorlessTwoAct : ActivatedAbility)
    (pushDeltaGranted : Array (L6TsSource × Layer6UnifiedEntry) → L6TsSource → Layer6Delta → Nat → Array (L6TsSource × Layer6UnifiedEntry))
    (eid : EffectId) (dur : EffectDuration)
    (heff : g.activeEffects = #[(eid, .layered (.objects #[o.id]) (.abilities {} .all) dur)])
    (hdur : g.durationActive dur = true)
    (hph : g.effectPhasingAllows o eid (.objects #[o.id]) dur = true)
    (p0 : L6TsSource × Layer6UnifiedEntry)
    (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility) := none)
    (skipLoyaltyCopy : Bool := false) :
    appendLayer6EffectsPending g o oCtrl ctrl? mode (mode == .full) (mode == .keywords)
      (mode != .statics) (isStackAbilityObj o) srcRelPred peerKwOf peerHasKwExtra
      peerStaticsOf grantedColorlessTwoAct pushDeltaGranted #[p0]
      peerLoyaltyActsOf? skipLoyaltyCopy =
    #[p0, (.eff eid 0, { idx := 1, scope := .objects #[o.id], rem := .all })] := by
  have hsz : g.activeEffects.size = 1 := by rw [heff]; rfl
  have h0 : ∀ (h : 0 < g.activeEffects.size),
      g.activeEffects[0]'h = (eid, .layered (.objects #[o.id]) (.abilities {} .all) dur) := by
    intro h
    simp [heff]
  have h0mem : 0 ∈ [0:g.activeEffects.size] := by
    refine ⟨Nat.zero_le 0, ?_, Nat.mod_one 0⟩
    show 0 < g.activeEffects.size
    omega
  unfold appendLayer6EffectsPending
  simp only [Id.run, Bind.bind, Pure.pure]
  refine range_forIn'_size_one_sus g.activeEffects.size hsz #[p0] _ _ h0mem ?_
  rw [h0]
  have hall : (AbilityRemoval.all == AbilityRemoval.all) = true := rfl
  have hne : (AbilityRemoval.all != AbilityRemoval.none) = true := rfl
  simp only [hdur, hph, hall, Bool.and_true, Bool.or_true, Bool.true_or,
    Array.isEmpty_empty, ↓reduceIte, Array.filter_empty, Array.size_singleton,
    extractManaTypesFromActivated, Array.foldl_empty]
  cases mode <;> (simp only [hne, KeywordAbility.merge, Bool.and_false, Bool.false_and,
    Bool.not_true, Bool.true_or, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, Option.isSome_none, Option.map_none, ite_self]; rfl)

private theorem evalLayer6Prepare_vanilla_suspected_loseAll (g : Game) (mode : Layer6Mode)
    (evalPeer? : Option (Bool → Layer6Mode → GameObject → Layer6State))
    (o : GameObject) (bc : CardDef) (eid : EffectId) (dur : EffectDuration)
    (hbfOn : o.isOnBattlefield = true)
    (hsus : o.status.suspected = true)
    (hnoWard : o.status.faceDownWard = false)
    (hbcStat : bc.staticAbilities = #[])
    (hcnts : o.status.counters = #[])
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : ∀ p ∈ g.battlefield, p.printed.staticAbilities = #[] ∧ p.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[(eid, .layered (.objects #[o.id]) (.abilities {} .all) dur)])
    (hdur : g.durationActive dur = true)
    (hph : g.effectPhasingAllows o eid (.objects #[o.id]) dur = true) :
    let prep := evalLayer6Prepare g mode evalPeer? o bc
    prep.trackKw = (mode != .statics) ∧
    prep.pending =
      #[(.suspected, suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords)),
        (.eff eid 0, { idx := 1, scope := .objects #[o.id], rem := .all })] := by
  rcases layerSummary_single_loseAll g eid o.id dur heff with
    ⟨hlsCopy, hlsBasic, hlsGrant, hlsCw, _, hlsAb, _, hlsCol⟩
  have hsc := scanLayer6Board_vanilla_clean g mode o (isStackAbilityObj o) hbf hcmd hgy
    hlsCopy hlsBasic hlsGrant hlsCw
  rcases hsc with ⟨hbasic, hgrant, hstrip, hkwdep, hany, hkw⟩
  have hpend1 :
      evalLayer6SelfPending g o (mode == .full) (mode == .keywords) (mode != .statics)
        (isStackAbilityObj o) (isFaceDownMasked o) #[] =
      #[(.suspected, suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords))] :=
    evalLayer6SelfPending_suspected_true g o _ _ _ _ _ hbfOn hsus hnoWard hcnts hblitz hdash
  unfold evalLayer6Prepare evalLayer6PrepareCore
  dsimp only
  simp only [hlsGrant, hlsAb, hlsCol,
    hbasic, hgrant, hstrip, hkwdep, hany, hkw, hbcStat,
    ite_self, Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or,
    Bool.false_eq_true, Array.isEmpty_empty, Bool.or_true, ↓reduceIte, Array.foldl_empty]
  constructor
  · trivial
  · rw [hpend1]
    exact appendLayer6EffectsPending_single_loseAll g o _ _ mode _ _ _ _ _ _ eid dur heff hdur hph _ _ _

private theorem l6EntryLt_of_tsLt (a b : Layer6UnifiedEntry) (h : l6TsLt a.ts b.ts = true) :
    (if a.ts.1 != b.ts.1 then decide (a.ts.1 < b.ts.1)
      else if a.ts.2 != b.ts.2 then decide (a.ts.2 < b.ts.2)
      else decide (a.idx < b.idx)) = true ∧
    (if b.ts.1 != a.ts.1 then decide (b.ts.1 < a.ts.1)
      else if b.ts.2 != a.ts.2 then decide (b.ts.2 < a.ts.2)
      else decide (b.idx < a.idx)) = false := by
  unfold l6TsLt at h
  by_cases h1 : a.ts.1 = b.ts.1
  · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
    have h2ne : (a.ts.2 != b.ts.2) = true := by simp; omega
    have h2ne' : (b.ts.2 != a.ts.2) = true := by simp; omega
    simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h2ne, h2ne']
    exact ⟨by simp [h], by simp; omega⟩
  · have h1ne : (a.ts.1 != b.ts.1) = true := by simp [h1]
    have h1ne' : (b.ts.1 != a.ts.1) = true := by simp [Ne.symm h1]
    simp only [h1ne, ↓reduceIte, decide_eq_true_eq] at h
    simp only [h1ne, h1ne', ↓reduceIte]
    exact ⟨by simp [h], by simp; omega⟩

/-- CR 701.60c / CR 613.1f / CR 613.7: When a suspected permanent `o` is affected by an
active `AbilityRemoval.all` effect whose timestamp is **later** than `g.suspectedTimestamp o.id`
(`l6TsLt (g.suspectedTimestamp o.id) (g.effectTimestamp eid 0) = true`), Layer 6 strips both
`Keyword.menace` and `suspectedCantBlockStatic` (`g.hasMenace o = false`,
`g.staticAbilities o = #[]`). (Preservation of the designation itself under CR 701.60b is
proved separately by `applyChange_loseAllAbilities_preserves_suspected`.) -/
theorem evalLayer6_suspected_before_loseAll (g : Game) (o : GameObject)
    (eid : EffectId) (dur : EffectDuration)
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hsus : o.status.suspected = true)
    (hnoWard : o.status.faceDownWard = false)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (hcnts : o.status.counters = #[])
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : ∀ p ∈ g.battlefield, p.printed.staticAbilities = #[] ∧ p.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[(eid, .layered (.objects #[o.id]) (.abilities {} .all) dur)])
    (hdur : g.durationActive dur = true)
    (hph : g.effectPhasingAllows o eid (.objects #[o.id]) dur = true)
    (hts : l6TsLt (g.suspectedTimestamp o.id) (g.effectTimestamp eid 0) = true) :
    g.hasMenace o = false ∧ g.staticAbilities o = #[] := by
  rcases layerSummary_single_loseAll g eid o.id dur heff with
    ⟨hlsCopy, hlsBasic, hlsGrant, hlsCw, hlsCant, _, _, _⟩
  have hbcStat : (g.baseCard o).staticAbilities = #[] := by
    unfold baseCard copiableValues unmaskedCopiableValues
    simp only [hlki, hlsCopy, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.or_true]
    split
    · cases o.status.faceDownForest <;> cases o.status.faceDownCyberman <;> simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
    · split
      · simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
      · simp only [hnotRoom, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hostat]
  have hmode : ∀ (mode : Layer6Mode),
      let st := g.evalLayer6Aux false mode 2 o
      (mode = .keywords → st.kw = #[]) ∧ (mode = .statics → st.staticsWithTs = #[]) := by
    intro mode
    unfold evalLayer6Aux evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
    let evalP := some (fun need m x => evalLayer6Aux g need m 1 x)
    let prep := evalLayer6Prepare g mode evalP o (g.baseCard o)
    have hprep := evalLayer6Prepare_vanilla_suspected_loseAll g mode evalP o (g.baseCard o)
      eid dur hbfOn hsus hnoWard hbcStat hcnts hblitz hdash hbf hcmd hgy heff hdur hph
    rcases hprep with ⟨htrk, hpend⟩
    have hforb := cantHaveForbiddenKeywords_vanilla_empty g (some prep.peerStaticsOf) o
      hbf hcmd hlsCopy hlsGrant hlsCant
    have hfin := fun st => finalizeLayer6State_noForbidden_kw_statics g mode prep.trackKw
      o (g.baseCard o) prep.oTcs prep.intrinsicLandMana (some prep.peerStaticsOf) st hforb
    unfold runLayer6Entries
    dsimp only
    have hpend' : prep.pending =
        #[(.suspected, suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords)),
          (.eff eid 0, { idx := 1, scope := .objects #[o.id], rem := .all })] := hpend
    have hne2 : (#[(.suspected, suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords)),
        (.eff eid 0, { idx := 1, scope := .objects #[o.id], rem := .all })] : Array (L6TsSource × Layer6UnifiedEntry)).isEmpty = false := rfl
    have hsz2 : (#[(.suspected, suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords)),
        (.eff eid 0, { idx := 1, scope := .objects #[o.id], rem := .all })] : Array (L6TsSource × Layer6UnifiedEntry)).size = 2 := rfl
    have h21 : ((2 : Nat) == 1 && !false) = false := rfl
    rw [show (evalLayer6Prepare g mode evalP o (g.baseCard o)).pending = prep.pending from rfl, hpend']
    simp only [hne2, hsz2, h21, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    let eSusT : Layer6UnifiedEntry :=
      { suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords) with
        ts := g.suspectedTimestamp o.id }
    let eRemT : Layer6UnifiedEntry :=
      { idx := 1, scope := .objects #[o.id], rem := .all, ts := g.effectTimestamp eid 0 }
    have hlt := l6EntryLt_of_tsLt eSusT eRemT hts
    have hmap : (#[(.suspected, suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords)),
        (.eff eid 0, { idx := 1, scope := .objects #[o.id], rem := .all })].map fun (src, e) =>
          { e with ts := resolveL6Ts g o (g.objectEntryTimestamp o) (g.baseCardWithTs o).2 src }) =
        #[eSusT, eRemT] := by
      simp [eSusT, eRemT, resolveL6Ts]
    have hsz2' : (#[eSusT, eRemT]).size = 2 := rfl
    have h2eq : ((2 : Nat) == 2) = true := rfl
    have h0? : (#[eSusT, eRemT])[0]? = some eSusT := rfl
    have h1? : (#[eSusT, eRemT])[1]? = some eRemT := rfl
    rw [hmap]
    simp only [hsz2', Nat.lt_irrefl, h2eq, ↓reduceIte, h0?, h1?, hlt.2, Bool.false_eq_true]
    dsimp only [prep, evalP] at hfin
    rw [(hfin _).1, (hfin _).2, htrk]
    have hpair := evalLayer6Loop_pair_independent
      (layer6EntryApplies g o prep.oIsCreature prep.l4Subtypes)
      (applyLayer6Entry mode (mode != .statics) o.isOnBattlefield (fun _ => (0, 0)))
      eSusT eRemT
      (mkLayer6InitState mode (mode != .statics) o (g.baseCard o) prep.oTcs
        prep.intrinsicLandMana prep.mappedOwnStatics prep.isMaskedOrStripped (0, 0))
      Nat.zero_ne_one
      (fun st => by simp [layer6EntryApplies, eSusT, objectId_beq_self_sus])
      (fun st => by simp [layer6EntryApplies, eRemT, objectId_beq_self_sus])
    rw [hpair]
    have hremEq : ∀ s, applyLayer6Entry mode (mode != .statics) o.isOnBattlefield (fun _ => (0, 0)) s eRemT =
        applyLayer6Entry mode (mode != .statics) o.isOnBattlefield (fun _ => (0, 0)) s
          { idx := 1, scope := .objects #[o.id], rem := .all } := fun s => by
      unfold applyLayer6Entry; rfl
    rw [hremEq]
    exact ⟨fun hmk =>
        (applyLayer6Entry_loseAll_strips_suspected mode (mode != .statics) o.isOnBattlefield
          (fun _ => (0, 0)) _ 1 o.id).1 (by rw [hmk]; rfl),
      fun _ =>
        (applyLayer6Entry_loseAll_strips_suspected mode (mode != .statics) o.isOnBattlefield
          (fun _ => (0, 0)) _ 1 o.id).2⟩
  constructor
  · unfold hasMenace hasSimpleKeyword currentKeywords
    have hkw := (hmode .keywords).1 rfl
    rw [hkw]
    simp [KeywordAbility.hasSimple]
  · unfold staticAbilities
    have hst := (hmode .statics).2 rfl
    rw [hst]
    simp

/-- CR 701.60c / CR 613.1f / CR 613.7: When a permanent `o` is affected by an earlier-timestamp
`AbilityRemoval.all` effect and subsequently becomes suspected
(`l6TsLt (g.effectTimestamp eid 0) (g.suspectedTimestamp o.id) = true`), Layer 6 applies the
ability removal first and the `.suspected` grant second, so `o` still has `g.hasMenace o = true`
and `suspectedCantBlockStatic ∈ g.staticAbilities o`. -/
theorem evalLayer6_loseAll_before_suspected (g : Game) (o : GameObject)
    (eid : EffectId) (dur : EffectDuration)
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hsus : o.status.suspected = true)
    (hnoWard : o.status.faceDownWard = false)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (hcnts : o.status.counters = #[])
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : ∀ p ∈ g.battlefield, p.printed.staticAbilities = #[] ∧ p.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[(eid, .layered (.objects #[o.id]) (.abilities {} .all) dur)])
    (hdur : g.durationActive dur = true)
    (hph : g.effectPhasingAllows o eid (.objects #[o.id]) dur = true)
    (hts : l6TsLt (g.effectTimestamp eid 0) (g.suspectedTimestamp o.id) = true) :
    g.hasMenace o = true ∧ suspectedCantBlockStatic ∈ g.staticAbilities o := by
  rcases layerSummary_single_loseAll g eid o.id dur heff with
    ⟨hlsCopy, hlsBasic, hlsGrant, hlsCw, hlsCant, _, _, _⟩
  have hbcStat : (g.baseCard o).staticAbilities = #[] := by
    unfold baseCard copiableValues unmaskedCopiableValues
    simp only [hlki, hlsCopy, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.or_true]
    split
    · cases o.status.faceDownForest <;> cases o.status.faceDownCyberman <;> simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
    · split
      · simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
      · simp only [hnotRoom, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hostat]
  have hmode : ∀ (mode : Layer6Mode),
      let st := g.evalLayer6Aux false mode 2 o
      (mode = .keywords → KeywordAbility.hasMenace st.kw = true) ∧
      (mode = .statics → suspectedCantBlockStatic ∈ st.staticsWithTs.map Prod.fst) := by
    intro mode
    unfold evalLayer6Aux evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
    let evalP := some (fun need m x => evalLayer6Aux g need m 1 x)
    let prep := evalLayer6Prepare g mode evalP o (g.baseCard o)
    have hprep := evalLayer6Prepare_vanilla_suspected_loseAll g mode evalP o (g.baseCard o)
      eid dur hbfOn hsus hnoWard hbcStat hcnts hblitz hdash hbf hcmd hgy heff hdur hph
    rcases hprep with ⟨htrk, hpend⟩
    have hforb := cantHaveForbiddenKeywords_vanilla_empty g (some prep.peerStaticsOf) o
      hbf hcmd hlsCopy hlsGrant hlsCant
    have hfin := fun st => finalizeLayer6State_noForbidden_kw_statics g mode prep.trackKw
      o (g.baseCard o) prep.oTcs prep.intrinsicLandMana (some prep.peerStaticsOf) st hforb
    unfold runLayer6Entries
    dsimp only
    have hpend' : prep.pending =
        #[(.suspected, suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords)),
          (.eff eid 0, { idx := 1, scope := .objects #[o.id], rem := .all })] := hpend
    have hne2 : (#[(.suspected, suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords)),
        (.eff eid 0, { idx := 1, scope := .objects #[o.id], rem := .all })] : Array (L6TsSource × Layer6UnifiedEntry)).isEmpty = false := rfl
    have hsz2 : (#[(.suspected, suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords)),
        (.eff eid 0, { idx := 1, scope := .objects #[o.id], rem := .all })] : Array (L6TsSource × Layer6UnifiedEntry)).size = 2 := rfl
    have h21 : ((2 : Nat) == 1 && !false) = false := rfl
    rw [show (evalLayer6Prepare g mode evalP o (g.baseCard o)).pending = prep.pending from rfl, hpend']
    simp only [hne2, hsz2, h21, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    let eSusT : Layer6UnifiedEntry :=
      { suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords) with
        ts := g.suspectedTimestamp o.id }
    let eRemT : Layer6UnifiedEntry :=
      { idx := 1, scope := .objects #[o.id], rem := .all, ts := g.effectTimestamp eid 0 }
    have hlt := l6EntryLt_of_tsLt eRemT eSusT hts
    have hmap : (#[(.suspected, suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords)),
        (.eff eid 0, { idx := 1, scope := .objects #[o.id], rem := .all })].map fun (src, e) =>
          { e with ts := resolveL6Ts g o (g.objectEntryTimestamp o) (g.baseCardWithTs o).2 src }) =
        #[eSusT, eRemT] := by
      simp [eSusT, eRemT, resolveL6Ts]
    have hsz2' : (#[eSusT, eRemT]).size = 2 := rfl
    have hsz2'' : (#[eRemT, eSusT]).size = 2 := rfl
    have h2eq : ((2 : Nat) == 2) = true := rfl
    have h0? : (#[eSusT, eRemT])[0]? = some eSusT := rfl
    have h1? : (#[eSusT, eRemT])[1]? = some eRemT := rfl
    rw [hmap]
    simp only [hsz2', hsz2'', Nat.lt_irrefl, h2eq, ↓reduceIte, h0?, h1?, hlt.1]
    dsimp only [prep, evalP] at hfin
    rw [(hfin _).1, (hfin _).2, htrk]
    have hpair := evalLayer6Loop_pair_independent
      (layer6EntryApplies g o prep.oIsCreature prep.l4Subtypes)
      (applyLayer6Entry mode (mode != .statics) o.isOnBattlefield (fun _ => (0, 0)))
      eRemT eSusT
      (mkLayer6InitState mode (mode != .statics) o (g.baseCard o) prep.oTcs
        prep.intrinsicLandMana prep.mappedOwnStatics prep.isMaskedOrStripped (0, 0))
      Nat.one_ne_zero
      (fun st => by simp [layer6EntryApplies, eRemT, objectId_beq_self_sus])
      (fun st => by simp [layer6EntryApplies, eSusT, objectId_beq_self_sus])
    rw [hpair]
    have hsusEq : ∀ s, applyLayer6Entry mode (mode != .statics) o.isOnBattlefield (fun _ => (0, 0)) s eSusT =
        applyLayer6Entry mode (mode != .statics) o.isOnBattlefield (fun _ => (0, 0)) s
          (suspectedL6Entry 0 o.id (mode != .statics) (mode == .keywords)) := fun s => by
      unfold applyLayer6Entry; rfl
    rw [hsusEq]
    exact ⟨fun hmk =>
        (applyLayer6Entry_suspected_grants mode (mode != .statics) (mode == .keywords)
          o.isOnBattlefield (fun _ => (0, 0)) _ 0 o.id).1 (by rw [hmk]; rfl),
      fun hms =>
        ((applyLayer6Entry_suspected_grants mode (mode != .statics) (mode == .keywords)
          o.isOnBattlefield (fun _ => (0, 0)) _ 0 o.id).2 (by rw [hms]; rfl)
          (by rw [hms]; intro h; cases h)).2⟩
  constructor
  · unfold hasMenace hasSimpleKeyword currentKeywords
    exact (hmode .keywords).1 rfl
  · unfold staticAbilities
    exact (hmode .statics).2 rfl

/-! #### Combat Enforcement: `"This creature can't block"` & Menace (CR 701.60c / CR 509.1b / CR 702.111b) -/

private theorem mem_battlefieldAndEmblems_of_mem_battlefield_sus (g : Game) (src : GameObject)
    (hbf : src ∈ g.battlefield) : src ∈ g.battlefieldAndEmblems := by
  unfold Game.battlefieldAndEmblems
  by_cases hemp : (g.zoneObjects .command).isEmpty = true
  · simp [hemp, hbf]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    suffices ∀ (xs : List GameObject) (acc : Array GameObject),
        src ∈ acc →
        src ∈ xs.foldl (fun acc o => if Game.isCommandActiveCard o (g.baseCard o) then acc.push o else acc) acc from
      this (g.zoneObjects .command).toList g.battlefield hbf
    intro xs
    induction xs with
    | nil => intro _ h; exact h
    | cons x rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split
      · exact Array.mem_push.mpr (Or.inl hacc)
      · exact hacc

/-- CR 701.60c / CR 509.1b: Whenever a battlefield permanent `o ∈ g.battlefield` has
`suspectedCantBlockStatic` in `g.staticAbilities o`, `Game.mayDeclareAsBlocker g o = false`. -/
theorem mayDeclareAsBlocker_false_of_cantBlock_self (g : Game) (o : GameObject)
    (hmem : o ∈ g.battlefield)
    (hab : suspectedCantBlockStatic ∈ g.staticAbilities o) :
    g.mayDeclareAsBlocker o = false := by
  unfold mayDeclareAsBlocker anyBattlefieldStaticRule
  dsimp only
  have hmemBE : o ∈ g.battlefieldAndEmblems := mem_battlefieldAndEmblems_of_mem_battlefield_sus g o hmem
  have hany :
      (g.battlefieldAndEmblems.any fun src =>
        let srcCtrl := g.controllerOf src |>.getD src.owner
        (g.staticAbilities src).any fun ab =>
          ab.anyRuleWithScope fun cond? outerScope? r =>
            cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
              match r with
              | .combat (.cantBlock rs none) => g.ruleScopeMatches src srcCtrl o outerScope? rs
              | .combat (.cantBlock rs (some u)) =>
                g.ruleScopeMatches src srcCtrl o outerScope? rs && !(g.evalStaticCondFull src srcCtrl u)
              | _ => false) = true := by
    rw [Array.any_eq_true]
    rcases Array.mem_iff_getElem.mp hmemBE with ⟨i, hi, rfl⟩
    refine ⟨i, hi, ?_⟩
    rw [Array.any_eq_true]
    rcases Array.mem_iff_getElem.mp hab with ⟨j, hj, hjeq⟩
    refine ⟨j, hj, ?_⟩
    rw [hjeq]
    simp [StaticAbility.anyRuleWithScope, RuleModification.flatten,
      ruleScopeMatches, objectId_beq_self_sus]
  exact congrArg (!·) hany

/-- CR 509.1b: Whenever `Game.mayDeclareAsBlocker g blocker = false`, `Game.canBlock g blocker attacker = false`
for every attacker. -/
theorem canBlock_false_of_mayDeclareAsBlocker_false (g : Game) (blocker attacker : GameObject)
    (hmay : g.mayDeclareAsBlocker blocker = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hmay]

/-- CR 701.60c / CR 509.1b: Any battlefield permanent `blocker ∈ g.battlefield` carrying
`suspectedCantBlockStatic` in `g.staticAbilities blocker` cannot block any attacker. -/
theorem canBlock_false_of_cantBlock_self (g : Game) (blocker attacker : GameObject)
    (hmem : blocker ∈ g.battlefield)
    (hab : suspectedCantBlockStatic ∈ g.staticAbilities blocker) :
    g.canBlock blocker attacker = false :=
  canBlock_false_of_mayDeclareAsBlocker_false g blocker attacker
    (mayDeclareAsBlocker_false_of_cantBlock_self g blocker hmem hab)

/-- CR 701.60c / CR 509.1b: End-to-end clean-board blocking restriction — a suspected
battlefield permanent `o ∈ g.battlefield` on a vanilla battlefield satisfies
`g.mayDeclareAsBlocker o = false` and `g.canBlock o attacker = false` for every `attacker`. -/
theorem suspected_vanilla_cannot_block (g : Game) (o attacker : GameObject)
    (hmem : o ∈ g.battlefield)
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hsus : o.status.suspected = true)
    (hnoWard : o.status.faceDownWard = false)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (hcnts : o.status.counters = #[])
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : ∀ p ∈ g.battlefield, p.printed.staticAbilities = #[] ∧ p.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    g.mayDeclareAsBlocker o = false ∧ g.canBlock o attacker = false := by
  have hab := staticAbilities_vanilla_suspected_contains_cantBlock g o
    hlki hbfOn hsus hnoWard hostat hnotRoom hcnts hblitz hdash hbf hcmd hgy heff
  have hmay := mayDeclareAsBlocker_false_of_cantBlock_self g o hmem hab
  exact ⟨hmay, canBlock_false_of_mayDeclareAsBlocker_false g o attacker hmay⟩

/-- CR 701.60c / CR 702.111b / CR 509.1b: End-to-end clean-board menace evasion — a suspected
battlefield permanent `o` on a vanilla battlefield has `g.hasMenace o = true`, requires at
least `2` blockers (`2 ≤ g.minBlockersRequired o`), rejects a single blocker
(`g.legalBlockerCount o 1 = false`), accepts being unblocked (`g.legalBlockerCount o 0 = true`),
and constrains every legal blocker count to `n = 0 ∨ 2 ≤ n`. -/
theorem suspected_vanilla_menace_blocking (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hsus : o.status.suspected = true)
    (hnoWard : o.status.faceDownWard = false)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (hcnts : o.status.counters = #[])
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : ∀ p ∈ g.battlefield, p.printed.staticAbilities = #[] ∧ p.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    g.hasMenace o = true ∧
    2 ≤ g.minBlockersRequired o ∧
    g.legalBlockerCount o 1 = false ∧
    g.legalBlockerCount o 0 = true ∧
    (∀ n, g.legalBlockerCount o n = true → n = 0 ∨ 2 ≤ n) := by
  have hmen := hasMenace_vanilla_suspected g o
    hlki hbfOn hsus hnoWard hostat hnotRoom hcnts hblitz hdash hbf hcmd hgy heff
  exact ⟨hmen,
    minBlockersRequired_ge_two_of_menace g o hmen,
    legalBlockerCount_one_false_of_menace g o hmen,
    legalBlockerCount_zero g o,
    fun n hn => legalBlockerCount_menace_requires_zero_or_ge_two g o n hn hmen⟩

/-- CR 701.60c / CR 613.1f / CR 613.7 / CR 702.111b / CR 509.1b: When a permanent `o` becomes
suspected AFTER an `AbilityRemoval.all` effect (`l6TsLt (g.effectTimestamp eid 0) (g.suspectedTimestamp o.id) = true`),
`o` still enforces both menace (`g.legalBlockerCount o 1 = false`) and `"This creature can't block"`
(`g.mayDeclareAsBlocker o = false`, `g.canBlock o attacker = false`). -/
theorem suspected_after_loseAll_combat (g : Game) (o attacker : GameObject)
    (eid : EffectId) (dur : EffectDuration)
    (hmem : o ∈ g.battlefield)
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hsus : o.status.suspected = true)
    (hnoWard : o.status.faceDownWard = false)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (hcnts : o.status.counters = #[])
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : ∀ p ∈ g.battlefield, p.printed.staticAbilities = #[] ∧ p.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[(eid, .layered (.objects #[o.id]) (.abilities {} .all) dur)])
    (hdur : g.durationActive dur = true)
    (hph : g.effectPhasingAllows o eid (.objects #[o.id]) dur = true)
    (hts : l6TsLt (g.effectTimestamp eid 0) (g.suspectedTimestamp o.id) = true) :
    g.hasMenace o = true ∧
    g.legalBlockerCount o 1 = false ∧
    g.mayDeclareAsBlocker o = false ∧
    g.canBlock o attacker = false := by
  rcases evalLayer6_loseAll_before_suspected g o eid dur
      hlki hbfOn hsus hnoWard hostat hnotRoom hcnts hblitz hdash hbf hcmd hgy heff hdur hph hts with ⟨hmen, hab⟩
  have hmay := mayDeclareAsBlocker_false_of_cantBlock_self g o hmem hab
  exact ⟨hmen, legalBlockerCount_one_false_of_menace g o hmen, hmay,
    canBlock_false_of_mayDeclareAsBlocker_false g o attacker hmay⟩

/-- CR 701.60c / CR 613.1f / CR 613.7 / CR 509.1b: When a suspected permanent `o` is stripped
by a later-timestamp `AbilityRemoval.all` effect on a board where no other battlefield permanent
has static abilities, `o` has `g.hasMenace o = false` and `g.mayDeclareAsBlocker o = true`. -/
theorem suspected_before_loseAll_mayDeclareAsBlocker (g : Game) (o : GameObject)
    (eid : EffectId) (dur : EffectDuration)
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hsus : o.status.suspected = true)
    (hnoWard : o.status.faceDownWard = false)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (hcnts : o.status.counters = #[])
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : ∀ p ∈ g.battlefield, p.printed.staticAbilities = #[] ∧ p.printed.isRoomCard = false)
    (hbfOther : ∀ p ∈ g.battlefield, p.id ≠ o.id → g.staticAbilities p = #[])
    (hbfEq : ∀ p ∈ g.battlefield, p.id = o.id → p = o)
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[(eid, .layered (.objects #[o.id]) (.abilities {} .all) dur)])
    (hdur : g.durationActive dur = true)
    (hph : g.effectPhasingAllows o eid (.objects #[o.id]) dur = true)
    (hts : l6TsLt (g.suspectedTimestamp o.id) (g.effectTimestamp eid 0) = true) :
    g.hasMenace o = false ∧ g.mayDeclareAsBlocker o = true := by
  rcases evalLayer6_suspected_before_loseAll g o eid dur
      hlki hbfOn hsus hnoWard hostat hnotRoom hcnts hblitz hdash hbf hcmd hgy heff hdur hph hts with ⟨hmen, hst⟩
  refine ⟨hmen, ?_⟩
  unfold mayDeclareAsBlocker anyBattlefieldStaticRule
  have hbe : g.battlefieldAndEmblems = g.battlefield := by
    unfold battlefieldAndEmblems; simp [hcmd]
  rw [hbe]
  dsimp only
  have hany :
      (g.battlefield.any fun src =>
        let srcCtrl := g.controllerOf src |>.getD src.owner
        (g.staticAbilities src).any fun ab =>
          ab.anyRuleWithScope fun cond? outerScope? r =>
            cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
              match r with
              | .combat (.cantBlock rs none) => g.ruleScopeMatches src srcCtrl o outerScope? rs
              | .combat (.cantBlock rs (some u)) =>
                g.ruleScopeMatches src srcCtrl o outerScope? rs && !(g.evalStaticCondFull src srcCtrl u)
              | _ => false) = false := by
    rw [Array.any_eq_false]
    intro i hi
    have hmem := Array.getElem_mem hi
    by_cases hid : g.battlefield[i].id = o.id
    · rw [hbfEq _ hmem hid, hst]; simp
    · rw [hbfOther _ hmem hid]; simp
  exact congrArg (!·) hany

end Game
end Mtg.Engine
