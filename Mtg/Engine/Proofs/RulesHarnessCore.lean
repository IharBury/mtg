import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Layers.ApplyChange
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.LayersEvalExprCore
import Mtg.Engine.Proofs.LayersLayer6Clean

/-!
# CR 701.64 Harness Core & Layer Proofs (`Mtg.Engine.Proofs.RulesHarnessCore`)

Non-precompiled `Mtg.Engine.GameCore`-tier Tier-B formal proof suite (compiling off
`Mtg.Engine.Game:shared` and `Mtg.Engine.OracleParser`) covering **CR 701.64 (Harness)**
(subrules **CR 701.64a–b** on the 6 November 2026 Comprehensive Rules) and its
interactions with CR 113.7a, CR 400.7, CR 612.2 / 613.1c, CR 613.1a–b,d,f, CR 613.2,
CR 701.27c / 701.28c / 712.15, CR 702.26d, CR 707.2, CR 707.10, and CR 708.2:

- **CR 701.64a–b / CR 612.2 / CR 613.1c** (AST, designation tagging, default unharnessed
  status, `AstFold`, `AstTransform`, `ExprTransform`, and Layer-3 `HasTextChange`
  functoriality for `PermanentOp.setDesignation _ .harnessed _` and empty-change
  invariance for `ObjectPred.hasDesignation .harnessed` and
  `TriggeredAbility.condSourceHarnessed`)
- **CR 701.64b / CR 113.7a** (designation marker identification and LKI consistency across
  `Game.snapshot`, `Game.lkiEventObjectAsGameObject`, `EvalExpr.evalObjectPredWith`,
  `Game.evalObjPredL4`, and `EvalExpr.evalConditionWith` for
  `TriggeredAbility.condSourceHarnessed`)
- **CR 701.64a–b** (designation state reducer `applyPermanentDesignationEvent`,
  `applyPermanentEvent`, and `Game.applyChange` for `PermanentDesignation.harnessed`:
  updating solely `status.harnessed`, idempotence when already harnessed, preserving all
  other object fields and all other objects, and returning unchanged state when absent)
- **CR 701.64b** (persistence of `status.harnessed` until leaving the battlefield
  across every non-leaving permanent event—tapping/untapping, turning face up/down,
  noting a mana type, choosing a copy name, exert, regeneration shields, counters,
  attachments, pairing, protector changes, and every non-`.harnessed` designation—plus
  phasing out/in alongside **CR 702.26d**, transforming/converting alongside
  **CR 701.27c / CR 701.28c / CR 712.15**, combat events, damage events, life events,
  player events, turn/phase/step/cleanup events, continuous-effect creation/expiry
  including Layer 1a copy effects, Layer 2 control changes, and Layer 6 ability
  removals, delayed triggers, `GameObject.applyChange`, and full `Game.applyChange`
  post-processing)
- **CR 701.64b** (reset to `status.harnessed = false` upon leaving the battlefield or
  moving to any zone as a new object in `materializeMovedObject` and
  `applyZoneMovedEvent` alongside **CR 400.7**; `status.harnessed = false` on newly
  created objects in `applyZoneCreatedEvent`; and `status.harnessed = false` on stack
  copies in `applyStackObjectEvent` alongside **CR 707.10**, even when the source
  `EventObject` carries `harnessed = true`)
- **CR 701.64b / CR 613.1a–c,d,f / CR 613.2 / CR 707.2 / CR 708.2** (non-copiability and
  non-ability semantics: toggling `o.status.harnessed` leaves Layer 1 copiable values
  `unmaskedCopiableValues*` / `copiableValues*` / `baseCard*` / `activeLayer1CopyChain` /
  `isCopyObject` / `isFaceDownMasked`, Layer 2 `effectiveControllerWithApplied` /
  `controllerOf`, Layer 3 `evalLayer3`, clean Layer 4 `evalLayer4Full` / `evalLayer4`,
  and Layer 6 `evalLayer6LkiSnapshot` / clean `evalLayer6Aux` / `evalLayer6Fast` /
  `evalLayer6` completely invariant; Layer 6 ability removal never clears `status.harnessed`).
-/

namespace Mtg.Engine

/-! ### 1. AST, Tagging, `AstFold`, `AstTransform`, & Layer-3 `HasTextChange` (CR 701.64a–b / CR 612.2 / CR 613.1c) -/

theorem PermanentDesignation.harnessed_tag :
    PermanentDesignation.harnessed.tag = .harnessed := rfl

theorem PermanentDesignation.tag_eq_harnessed_iff (d : PermanentDesignation) :
    d.tag = .harnessed ↔ d = .harnessed := by
  cases d <;> simp [PermanentDesignation.tag]

theorem Status.default_harnessed :
    ({} : Status).harnessed = false := rfl

theorem Status.withCounterBag_harnessed (s : Status) (bag : CounterBag) :
    (s.withCounterBag bag).harnessed = s.harnessed := rfl

theorem EventObject.default_harnessed :
    ({} : EventObject).harnessed = false := rfl

/-- CR 701.64a / CR 612.2 / CR 613.1c: Layer-3 text changes map functorially into the
target object expression of `PermanentOp.setDesignation objs .harnessed value`, preserving
the `.harnessed` tag and boolean flag. -/
theorem setDesignation_harnessed_applyTextChanges (tcs : Array TextChange)
    (objs : ObjectExpr) (value : Bool) :
    HasTextChange.applyTextChanges tcs (PermanentOp.setDesignation objs .harnessed value) =
      PermanentOp.setDesignation (HasTextChange.applyTextChanges tcs objs) .harnessed value := by
  change (if tcs.isEmpty then PermanentOp.setDesignation objs .harnessed value
          else PermanentOp.setDesignation (HasTextChange.applyTextChanges tcs objs) .harnessed value) = _
  split
  · rename_i hemp
    have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst htcs
    rfl
  · rfl

theorem setDesignation_harnessed_applyTextChanges_empty (objs : ObjectExpr) (value : Bool) :
    HasTextChange.applyTextChanges #[] (PermanentOp.setDesignation objs .harnessed value) =
      PermanentOp.setDesignation objs .harnessed value := rfl

/-- CR 701.64b / CR 612.2 / CR 613.1c: Empty Layer-3 text changes leave
`ObjectPred.hasDesignation .harnessed` and `TriggeredAbility.condSourceHarnessed` unchanged. -/
theorem hasDesignation_harnessed_applyTextChanges_empty :
    HasTextChange.applyTextChanges #[] (ObjectPred.hasDesignation .harnessed) =
      ObjectPred.hasDesignation .harnessed := rfl

theorem condSourceHarnessed_applyTextChanges_empty :
    HasTextChange.applyTextChanges #[] TriggeredAbility.condSourceHarnessed =
      TriggeredAbility.condSourceHarnessed := rfl

theorem mapPermanentOp_setDesignation_harnessed (tr : AstTransform)
    (objs : ObjectExpr) (value : Bool) :
    tr.mapPermanentOp (.setDesignation objs .harnessed value) =
      .setDesignation (tr.expr.mapObjectExpr objs) .harnessed value := rfl

theorem foldPermanentOp_setDesignation_harnessed {α : Type} (f : AstFold α) (acc : α)
    (objs : ObjectExpr) (value : Bool) :
    f.foldPermanentOp acc (.setDesignation objs .harnessed value) =
      f.expr.foldObjectExpr acc objs := rfl

theorem mapObjectPred_hasDesignation_harnessed (tr : ExprTransform) :
    tr.mapObjectPred (.hasDesignation .harnessed) =
      tr.onObjectPred (.hasDesignation .harnessed) := by
  rw [ExprTransform.mapObjectPred.eq_def]
  rfl

/-! ### 2. Marker Identification, Snapshot & LKI Consistency (CR 701.64b / CR 113.7a) -/

namespace Game

/-- CR 701.64b / CR 113.7a: `Game.snapshot` preserves `status.harnessed` verbatim in
`EventObject.harnessed`. -/
theorem snapshot_harnessed (g : Game) (o : GameObject) :
    (g.snapshot o).harnessed = o.status.harnessed := rfl

/-- CR 701.64b / CR 113.7a: Reconstructing an LKI `GameObject` from an `EventObject`
preserves `harnessed`. -/
theorem lkiEventObjectAsGameObject_harnessed (eo : EventObject) (prepared : Option Bool := none) :
    (Game.lkiEventObjectAsGameObject eo prepared).status.harnessed = eo.harnessed := rfl

/-- CR 701.64b / CR 113.7a: Round-tripping through `Game.snapshot` and
`Game.lkiEventObjectAsGameObject` preserves `status.harnessed`. -/
theorem lkiEventObjectAsGameObject_snapshot_harnessed (g : Game) (o : GameObject)
    (prepared : Option Bool := none) :
    (Game.lkiEventObjectAsGameObject (g.snapshot o) prepared).status.harnessed =
      o.status.harnessed := rfl

/-- CR 701.64b: In Layer 4 static-predicate evaluation, `ObjectPred.hasDesignation .harnessed`
identifies a candidate permanent strictly by `cand.status.harnessed`. -/
theorem evalObjPredL4_hasDesignation_harnessed (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype) :
    g.evalObjPredL4 src srcCtrl cand candL4 (.hasDesignation .harnessed) =
      cand.status.harnessed := by
  unfold evalObjPredL4 evalObjPredL4With
  rfl

end Game

namespace EvalExpr

/-- CR 701.64b: On a live object view, `ObjectPred.hasDesignation .harnessed` evaluates to
`o.status.harnessed`. -/
theorem evalObjectPredWith_hasDesignation_harnessed_live (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.live o) (.hasDesignation .harnessed) hoist =
      o.status.harnessed :=
  evalObjectPredWith_hasDesignation_harnessed ops g env (.live o) hoist

/-- CR 701.64b / CR 113.7a: On an LKI snapshot view, `ObjectPred.hasDesignation .harnessed`
evaluates to `eo.harnessed`. -/
theorem evalObjectPredWith_hasDesignation_harnessed_lki (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (eo : EventObject) (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.lki eo) (.hasDesignation .harnessed) hoist =
      eo.harnessed :=
  evalObjectPredWith_hasDesignation_harnessed ops g env (.lki eo) hoist

/-- CR 701.64b / CR 113.7a: Evaluating `.hasDesignation .harnessed` on `g.snapshot o` agrees
with live `o.status.harnessed`. -/
theorem evalObjectPredWith_hasDesignation_harnessed_snapshot (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.lki (g.snapshot o)) (.hasDesignation .harnessed) hoist =
      o.status.harnessed :=
  evalObjectPredWith_hasDesignation_harnessed ops g env (.lki (g.snapshot o)) hoist

private theorem array_attach_all_pair {α : Type} (a b : α) (f : { x : α // x ∈ #[a, b] } → Bool) :
    #[a, b].attach.all f = (f ⟨a, by simp⟩ && f ⟨b, by simp⟩) := by
  simp [Array.attach, Array.attachWith]

/-- CR 701.64b: When `.this` resolves to no view, `TriggeredAbility.condSourceHarnessed`
evaluates to `false`. -/
theorem evalConditionWith_condSourceHarnessed_empty (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (hthis : resolveRefViewsWith ops g env .this = #[]) :
    evalConditionWith ops g env TriggeredAbility.condSourceHarnessed = false := by
  unfold TriggeredAbility.condSourceHarnessed Condition.thisMatches
  rw [evalConditionWith.eq_def]
  dsimp only
  rw [array_attach_all_pair]
  have h1 : evalConditionWith ops g env (.exists .this) = false := by
    rw [evalConditionWith.eq_def]
    simp [evalObjectsWith_this, hthis]
  simp [h1]

/-- CR 701.64b: When `.this` resolves to a live object `o`,
`TriggeredAbility.condSourceHarnessed` evaluates to `o.status.harnessed`. -/
theorem evalConditionWith_condSourceHarnessed_live (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (hthis : resolveRefViewsWith ops g env .this = #[.live o]) :
    evalConditionWith ops g env TriggeredAbility.condSourceHarnessed = o.status.harnessed := by
  unfold TriggeredAbility.condSourceHarnessed Condition.thisMatches
  rw [evalConditionWith.eq_def]
  dsimp only
  rw [array_attach_all_pair]
  have h1 : evalConditionWith ops g env (.exists .this) = true := by
    rw [evalConditionWith.eq_def]
    simp [evalObjectsWith_this, hthis]
  have h2 : evalConditionWith ops g env (.forAll .this (.hasDesignation .harnessed)) =
      o.status.harnessed := by
    rw [evalConditionWith.eq_def]
    simp only [evalObjectsWith_this, hthis]
    have hem : (#[ObjectView.live o]).isEmpty = false := rfl
    have hall : ∀ (p : ObjectView → Bool), (#[ObjectView.live o]).all p = p (.live o) := fun p => by
      simp
    rw [hem, hall]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact evalObjectPredWith_hasDesignation_harnessed_live ops g env o _
  rw [h1, h2]
  simp

/-- CR 701.64b / CR 113.7a: When `.this` resolves to an LKI snapshot `eo`,
`TriggeredAbility.condSourceHarnessed` evaluates to `eo.harnessed`. -/
theorem evalConditionWith_condSourceHarnessed_lki (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (eo : EventObject) (hthis : resolveRefViewsWith ops g env .this = #[.lki eo]) :
    evalConditionWith ops g env TriggeredAbility.condSourceHarnessed = eo.harnessed := by
  unfold TriggeredAbility.condSourceHarnessed Condition.thisMatches
  rw [evalConditionWith.eq_def]
  dsimp only
  rw [array_attach_all_pair]
  have h1 : evalConditionWith ops g env (.exists .this) = true := by
    rw [evalConditionWith.eq_def]
    simp [evalObjectsWith_this, hthis]
  have h2 : evalConditionWith ops g env (.forAll .this (.hasDesignation .harnessed)) =
      eo.harnessed := by
    rw [evalConditionWith.eq_def]
    simp only [evalObjectsWith_this, hthis]
    have hem : (#[ObjectView.lki eo]).isEmpty = false := rfl
    have hall : ∀ (p : ObjectView → Bool), (#[ObjectView.lki eo]).all p = p (.lki eo) := fun p => by
      simp
    rw [hem, hall]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact evalObjectPredWith_hasDesignation_harnessed_lki ops g env eo _
  rw [h1, h2]
  simp

end EvalExpr

namespace Game

/-! ### 3. Designation State Reducer (`applyPermanentDesignationEvent` & `applyChange`) (CR 701.64a–b) -/

/-- CR 701.64a–b: When `object.id` is not present in `g`, applying a `.harnessed`
designation event leaves `g` unchanged. -/
theorem applyPermanentDesignationEvent_harnessed_none (g : Game) (eo : EventObject)
    (gained : Bool) (evIdx? : Option Nat)
    (hnone : findEventObjectIdx? g eo.id = none) :
    g.applyPermanentDesignationEvent eo .harnessed gained evIdx? = g := by
  rw [applyPermanentDesignationEvent_harnessed]
  split
  · rename_i i h
    rw [hnone] at h
    cases h
  · rfl

/-- CR 701.64a–b: When `findEventObjectIdx? g eo.id = some i`, applying a `.harnessed`
designation event preserves `g.objects.size`, sets `status.harnessed := gained` at index `i`
without changing any other field of `g.objects[i]`, and leaves every other object `k ≠ i`
unchanged. -/
theorem applyPermanentDesignationEvent_harnessed_some (g : Game) (eo : EventObject)
    (gained : Bool) (evIdx? : Option Nat) (i : Nat)
    (hidx : findEventObjectIdx? g eo.id = some i) :
    let g' := g.applyPermanentDesignationEvent eo .harnessed gained evIdx?
    have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
    g'.objects.size = g.objects.size ∧
    (∃ (hi' : i < g'.objects.size),
      g'.objects[i]'hi' =
        { g.objects[i]'hi with status := { (g.objects[i]'hi).status with harnessed := gained } }) ∧
    (∀ (k : Nat) (hk : k < g.objects.size) (hk' : k < g'.objects.size),
      k ≠ i → g'.objects[k]'hk' = g.objects[k]'hk) := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
  have heq : g.applyPermanentDesignationEvent eo .harnessed gained evIdx? =
      g.setObjectAt i
        { g.objects[i]'hi with status := { (g.objects[i]'hi).status with harnessed := gained } }
        hi rfl rfl := by
    rw [applyPermanentDesignationEvent_harnessed]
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
      { g.objects[i]'hi with status := { (g.objects[i]'hi).status with harnessed := gained } }
      hi rfl rfl).objects.size = g.objects.size := by
    simp [setObjectAt]
  refine ⟨hsz, ⟨by omega, ?_⟩, fun k hk hk' hne => ?_⟩
  · simp [setObjectAt]
  · simp [setObjectAt, Array.getElem_set, Ne.symm hne]

/-- CR 701.64a: Setting `status.harnessed := true` via `applyPermanentDesignationEvent`
sets `(g'.objects[i]).status.harnessed = true`. -/
theorem applyPermanentDesignationEvent_harnessed_sets_true (g : Game) (eo : EventObject)
    (evIdx? : Option Nat) (i : Nat) (hidx : findEventObjectIdx? g eo.id = some i) :
    let g' := g.applyPermanentDesignationEvent eo .harnessed true evIdx?
    ∃ (hi' : i < g'.objects.size), (g'.objects[i]'hi').status.harnessed = true := by
  rcases applyPermanentDesignationEvent_harnessed_some g eo true evIdx? i hidx with ⟨_, ⟨hi', hoi⟩, _⟩
  exact ⟨hi', by simp [hoi]⟩

/-- CR 701.64a: Applying `PermanentEvent.designation eo .harnessed true` to an object that is
already harnessed leaves its `GameObject` record identical (idempotence of harnessing). -/
theorem applyPermanentDesignationEvent_harnessed_already_true (g : Game) (eo : EventObject)
    (evIdx? : Option Nat) (i : Nat) (hidx : findEventObjectIdx? g eo.id = some i)
    (halready : (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hidx)).status.harnessed = true) :
    (g.applyPermanentDesignationEvent eo .harnessed true evIdx?).objects = g.objects := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
  have heq : g.applyPermanentDesignationEvent eo .harnessed true evIdx? =
      g.setObjectAt i
        { g.objects[i]'hi with status := { (g.objects[i]'hi).status with harnessed := true } }
        hi rfl rfl := by
    rw [applyPermanentDesignationEvent_harnessed]
    split
    · rename_i j h
      rw [hidx] at h
      cases h
      rfl
    · rename_i h
      rw [hidx] at h
      cases h
  rw [heq]
  have hobj : ({ g.objects[i]'hi with status := { (g.objects[i]'hi).status with harnessed := true } } : GameObject) =
      g.objects[i]'hi := by
    cases h : g.objects[i]'hi with
    | mk id printed owner ctrl defCtrl zone status ts eidx aidx cidx att attP adv lEx rZ ltEx lObj exB cX ctMP aE tA iR sId gId tcId tcIds tcCtrl tcPl tcPw tcSt tcCnt iC iCm iLki lki6 stc mld exP sCEM =>
      simp only [h] at halready
      cases status with
      | mk tapped ss atk blk bkd ph pw phC phI fd mn tr pr ha sd so su mo mX re cl eu ec be wt cO cCT cC cN cTy cBL cA cNu cPl gB gU exU rS cn pW pC pt =>
        simp only at halready
        subst halready
        rfl
  simp only [setObjectAt, hobj, Array.set_getElem_self]

/-- CR 701.64a–b: Through full `Game.applyChange`, recording a `.harnessed` designation
event (`gained = true`) updates `status.harnessed := true` at index `i`, preserves
`objects.size`, and leaves every other object `k ≠ i` unchanged. -/
theorem applyChange_permanent_designation_harnessed_some (g : Game) (eo : EventObject)
    (gained : Bool) (evIdx? : Option Nat) (i : Nat)
    (hidx : findEventObjectIdx? g eo.id = some i) :
    let g' := g.applyChange (.rules (.permanent (.designation eo .harnessed gained))) evIdx?
    have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
    g'.objects.size = g.objects.size ∧
    (∃ (hi' : i < g'.objects.size),
      g'.objects[i]'hi' =
        { g.objects[i]'hi with status := { (g.objects[i]'hi).status with harnessed := gained } }) ∧
    (∀ (k : Nat) (hk : k < g.objects.size) (hk' : k < g'.objects.size),
      k ≠ i → g'.objects[k]'hk' = g.objects[k]'hk) := by
  simpa only [applyChange_permanent_designation_harnessed] using
    applyPermanentDesignationEvent_harnessed_some g eo gained evIdx? i hidx

theorem applyChange_permanent_designation_harnessed_none (g : Game) (eo : EventObject)
    (gained : Bool) (evIdx? : Option Nat) (hnone : findEventObjectIdx? g eo.id = none) :
    g.applyChange (.rules (.permanent (.designation eo .harnessed gained))) evIdx? = g := by
  rw [applyChange_permanent_designation_harnessed]
  exact applyPermanentDesignationEvent_harnessed_none g eo gained evIdx? hnone

/-! ### 4. Persistence Until Leaving the Battlefield (CR 701.64b; with CR 702.26d on phasing & CR 701.27c / CR 701.28c / CR 712.15 on transforming/converting) -/

/-- Helper predicate: `g2` has the same `objects.size` as `g1` and preserves every object's
`id`, `zone`, and `status.harnessed`. -/
def PreservesHarnessed (g1 g2 : Game) : Prop :=
  g2.objects.size = g1.objects.size ∧
  ∀ (k : Nat) (hk1 : k < g1.objects.size) (hk2 : k < g2.objects.size),
    (g2.objects[k]'hk2).id = (g1.objects[k]'hk1).id ∧
    (g2.objects[k]'hk2).zone = (g1.objects[k]'hk1).zone ∧
    (g2.objects[k]'hk2).status.harnessed = (g1.objects[k]'hk1).status.harnessed

theorem PreservesHarnessed.refl (g : Game) : PreservesHarnessed g g :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem PreservesHarnessed.trans {g1 g2 g3 : Game}
    (h12 : PreservesHarnessed g1 g2) (h23 : PreservesHarnessed g2 g3) :
    PreservesHarnessed g1 g3 := by
  refine ⟨h23.1.trans h12.1, fun k hk1 hk3 => ?_⟩
  have hk2 : k < g2.objects.size := by rw [h12.1]; exact hk1
  rcases h12.2 k hk1 hk2 with ⟨hi1, hz1, hh1⟩
  rcases h23.2 k hk2 hk3 with ⟨hi2, hz2, hh2⟩
  exact ⟨hi2.trans hi1, hz2.trans hz1, hh2.trans hh1⟩

theorem PreservesHarnessed.of_objects_eq {g1 g2 : Game} (h : g2.objects = g1.objects) :
    PreservesHarnessed g1 g2 := by
  refine ⟨by rw [h], fun k hk1 hk2 => ?_⟩
  simp only [h]
  exact ⟨trivial, trivial, trivial⟩

private theorem preservesHarnessed_setObjectAt {g : Game} {i : Nat} {o' : GameObject}
    {hi : i < g.objects.size} {hid : g.objects[i].id = o'.id}
    {hzone : g.objects[i].zone = o'.zone}
    (hhar : o'.status.harnessed = g.objects[i].status.harnessed) :
    PreservesHarnessed g (g.setObjectAt i o' hi hid hzone) := by
  refine ⟨by simp [setObjectAt], fun k hk1 hk2 => ?_⟩
  simp only [setObjectAt, Array.getElem_set]
  split
  · rename_i heq
    subst heq
    exact ⟨hid.symm, hzone.symm, hhar⟩
  · exact ⟨rfl, rfl, rfl⟩

private theorem preservesHarnessed_foldl {α : Type} (xs : List α) (f : Game → α → Game)
    (hf : ∀ (acc : Game) (x : α), PreservesHarnessed acc (f acc x)) (init : Game) :
    PreservesHarnessed init (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact PreservesHarnessed.refl init
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact (hf init x).trans (ih (f init x))

/-- CR 701.64b (and CR 702.26d on `.phasedOut` / `.phasedIn`, since phasing does not
change zones): Tapping/untapping (CR 701.64b) and phasing out/in (CR 701.64b / CR 702.26d)
preserve `status.harnessed` on every object. -/
theorem applyPermanentTapPhaseEvent_preserves_harnessed (g : Game) (e : PermanentEvent) :
    PreservesHarnessed g (g.applyPermanentTapPhaseEvent e) := by
  unfold applyPermanentTapPhaseEvent
  cases e with
  | tapped _ _ _ | untapped _ | phasedOut _ _ | phasedIn _ _ =>
    dsimp only
    split
    · exact preservesHarnessed_setObjectAt rfl
    · exact PreservesHarnessed.refl g
  | _ => exact PreservesHarnessed.refl g

/-- CR 701.64b (and CR 701.27c / CR 701.28c / CR 712.15 on `.transformed`, since
transforming/converting does not make the permanent a new object): Transforming/converting,
turning face up or face down, noting a mana type, and choosing a copy name all preserve
`status.harnessed` on every object because the permanent has not left the battlefield. -/
theorem applyPermanentFaceEvent_preserves_harnessed (g : Game) (e : PermanentEvent) :
    PreservesHarnessed g (g.applyPermanentFaceEvent e) := by
  unfold applyPermanentFaceEvent
  cases e with
  | transformed _ _ | turnedFaceUp _ | turnedFaceDown _ | notedManaType _ _ | chosenCopyName _ _ =>
    dsimp only
    split
    · exact preservesHarnessed_setObjectAt rfl
    · exact PreservesHarnessed.refl g
  | _ => exact PreservesHarnessed.refl g

/-- CR 701.64b: Exerting, clearing exert, and adding/consuming/clearing regeneration shields
preserve `status.harnessed` on every object. -/
theorem applyPermanentExertRegenEvent_preserves_harnessed (g : Game) (e : PermanentEvent) :
    PreservesHarnessed g (g.applyPermanentExertRegenEvent e) := by
  unfold applyPermanentExertRegenEvent
  cases e with
  | exerted _ _ | exertCleared _ _ | regenerationShieldAdded _ | regenerationShieldConsumed _ =>
    dsimp only
    split
    · exact preservesHarnessed_setObjectAt rfl
    · exact PreservesHarnessed.refl g
  | regenerationShieldsCleared ids =>
    dsimp only
    rw [← Array.foldl_toList]
    refine preservesHarnessed_foldl ids.toList _ (fun acc id => ?_) g
    split
    · exact preservesHarnessed_setObjectAt rfl
    · exact PreservesHarnessed.refl acc
  | _ => exact PreservesHarnessed.refl g

theorem applyPermanentFaceExertEvent_preserves_harnessed (g : Game) (e : PermanentEvent) :
    PreservesHarnessed g (g.applyPermanentFaceExertEvent e) := by
  unfold applyPermanentFaceExertEvent
  cases e with
  | transformed _ _ | turnedFaceUp _ | turnedFaceDown _ | notedManaType _ _ | chosenCopyName _ _ =>
    exact applyPermanentFaceEvent_preserves_harnessed g _
  | exerted _ _ | exertCleared _ _
  | regenerationShieldAdded _ | regenerationShieldConsumed _ | regenerationShieldsCleared _ =>
    exact applyPermanentExertRegenEvent_preserves_harnessed g _
  | _ => exact PreservesHarnessed.refl g

/-- CR 701.64b: Adding or removing counters on permanents or players preserves
`status.harnessed` on every object. -/
theorem applyPermanentCounterEvent_preserves_harnessed (g : Game) (target : CounterTarget)
    (kind : CounterKind) (delta : CounterDelta) (evIdx? : Option Nat) :
    PreservesHarnessed g (g.applyPermanentCounterEvent target kind delta evIdx?) := by
  unfold applyPermanentCounterEvent
  cases target with
  | player p =>
    apply PreservesHarnessed.of_objects_eq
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
    · refine preservesHarnessed_setObjectAt ?_
      have hcnt : ∀ (st : Status), (st.applyCounterDelta kind delta).harnessed = st.harnessed := by
        intro st
        cases delta <;> rfl
      have hset : ∀ (o : GameObject) (k : CounterKind) (idx : Nat),
          (o.setCounterEventIdx k idx).status.harnessed = o.status.harnessed := by
        intro o k idx; unfold GameObject.setCounterEventIdx; split <;> rfl
      have herase : ∀ (o : GameObject) (k : CounterKind),
          (o.eraseCounterEventIdx k).status.harnessed = o.status.harnessed := by
        intro o k; unfold GameObject.eraseCounterEventIdx; split <;> rfl
      split
      · split
        · rw [hset]; exact hcnt _
        · exact hcnt _
      · split
        · rw [herase]; exact hcnt _
        · exact hcnt _
      · exact hcnt _
    · exact PreservesHarnessed.refl g

private theorem preservesHarnessed_setObjectAt_ts {g : Game} {i : Nat} {o' : GameObject}
    {hi : i < g.objects.size} {hid : g.objects[i].id = o'.id}
    {hzone : g.objects[i].zone = o'.zone} (ts : Nat)
    (hhar : o'.status.harnessed = g.objects[i].status.harnessed) :
    PreservesHarnessed g { g.setObjectAt i o' hi hid hzone with timestamp := ts } :=
  PreservesHarnessed.trans
    (preservesHarnessed_setObjectAt (hid := hid) (hzone := hzone) hhar)
    (PreservesHarnessed.of_objects_eq (g1 := g.setObjectAt i o' hi hid hzone) rfl)

/-- CR 701.64b: Attaching and unattaching permanents (to permanents or players) preserves
`status.harnessed` on every object. -/
theorem applyPermanentAttachEvent_preserves_harnessed (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat) :
    PreservesHarnessed g (g.applyPermanentAttachEvent e evIdx?) := by
  unfold applyPermanentAttachEvent
  cases e with
  | attached _ _ _ | attachedToPlayer _ _ _ _ =>
    dsimp only
    split
    · exact preservesHarnessed_setObjectAt_ts _ rfl
    · exact PreservesHarnessed.refl g
  | unattached _ _ =>
    dsimp only
    split
    · refine preservesHarnessed_setObjectAt ?_
      dsimp only
      split <;> rfl
    · exact PreservesHarnessed.refl g
  | unattachedFromPlayer _ _ =>
    dsimp only
    split
    · exact preservesHarnessed_setObjectAt rfl
    · exact PreservesHarnessed.refl g
  | _ => exact PreservesHarnessed.refl g

/-- CR 701.64b: Every `PermanentEvent` other than `.designation _ .harnessed _` preserves
`status.harnessed` on every object. -/
theorem applyPermanentEvent_preserves_harnessed (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat)
    (hne : ∀ (eo : EventObject) (v : Bool), e ≠ .designation eo .harnessed v) :
    PreservesHarnessed g (g.applyPermanentEvent e evIdx?) := by
  unfold applyPermanentEvent
  cases e with
  | tapped _ _ _ | untapped _ | phasedOut _ _ | phasedIn _ _ =>
    exact applyPermanentTapPhaseEvent_preserves_harnessed g _
  | transformed _ _ | turnedFaceUp _ | turnedFaceDown _ | notedManaType _ _
  | exerted _ _ | exertCleared _ _ | chosenCopyName _ _
  | regenerationShieldAdded _ | regenerationShieldConsumed _ | regenerationShieldsCleared _ =>
    exact applyPermanentFaceExertEvent_preserves_harnessed g _
  | connived _ _ | explored _ _ _ | exiledWhileActivating _ _ _ _
  | evolved _ _ | trained _ _ | mentored _ _ | exploited _ _ _ | mutated _ _ =>
    exact PreservesHarnessed.refl g
  | doorChanged _ rightDoor _ _ _ =>
    dsimp only
    split
    · exact preservesHarnessed_setObjectAt (by cases rightDoor <;> rfl)
    · exact PreservesHarnessed.refl g
  | paired a b ctrl =>
    dsimp only
    have hstep : ∀ (st : Game) (oid partner : ObjectId),
        PreservesHarnessed st
          (match h : st.findObjectIdx? oid with
           | some i =>
             have hi : i < st.objects.size := st.findObjectIdx?_lt oid i h
             let o := st.objects[i]
             st.setObjectAt i
               { o with status := { o.status with pairedWith := some partner, pairedController := some ctrl } } hi rfl rfl
           | none => st) := fun st oid partner => by
      split
      · exact preservesHarnessed_setObjectAt rfl
      · exact PreservesHarnessed.refl st
    exact (hstep g a b).trans (hstep _ b a)
  | unpaired a b =>
    dsimp only
    have hstep : ∀ (st : Game) (oid partner : ObjectId),
        PreservesHarnessed st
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
        · exact preservesHarnessed_setObjectAt rfl
        · exact PreservesHarnessed.refl st
      · exact PreservesHarnessed.refl st
    exact (hstep g a b).trans (hstep _ b a)
  | protectorChanged battle prot? =>
    dsimp only
    split
    · exact preservesHarnessed_setObjectAt rfl
    · exact PreservesHarnessed.refl g
  | becamePlotted _ _ =>
    dsimp only
    split
    · exact preservesHarnessed_setObjectAt rfl
    · exact PreservesHarnessed.refl g
  | counters target kind delta _ =>
    exact applyPermanentCounterEvent_preserves_harnessed g target kind delta evIdx?
  | attached _ _ _ | unattached _ _ | attachedToPlayer _ _ _ _ | unattachedFromPlayer _ _ =>
    exact applyPermanentAttachEvent_preserves_harnessed g _ evIdx?
  | designation eo d gained =>
    have hd : d ≠ .harnessed := fun h => hne eo gained (by rw [h])
    rcases applyPermanentDesignationEvent_other_preserves_harnessed g eo d hd gained evIdx? with ⟨hsz, hp⟩
    exact ⟨hsz, fun k hk1 hk2 => hp k hk1 hk2⟩

/-- CR 701.64b: Once a permanent has `status.harnessed = true`, no `PermanentEvent` other than
an explicit `.designation _ .harnessed false` ever clears `status.harnessed`. -/
theorem applyPermanentEvent_monotone_harnessed (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat) (hnotFalse : ∀ (eo : EventObject), e ≠ .designation eo .harnessed false) :
    (g.applyPermanentEvent e evIdx?).objects.size = g.objects.size ∧
    ∀ (k : Nat) (hk : k < g.objects.size) (hk' : k < (g.applyPermanentEvent e evIdx?).objects.size),
      (g.objects[k]'hk).status.harnessed = true →
      ((g.applyPermanentEvent e evIdx?).objects[k]'hk').status.harnessed = true := by
  by_cases hhar : ∃ eo, e = .designation eo .harnessed true
  · rcases hhar with ⟨eo, rfl⟩
    unfold applyPermanentEvent
    dsimp only
    cases hidx : findEventObjectIdx? g eo.id with
    | none =>
      rw [applyPermanentDesignationEvent_harnessed_none g eo true evIdx? hidx]
      exact ⟨rfl, fun _ _ _ h => h⟩
    | some i =>
      rcases applyPermanentDesignationEvent_harnessed_some g eo true evIdx? i hidx with ⟨hsz, ⟨hi', hoi⟩, hother⟩
      refine ⟨hsz, fun k hk hk' htrue => ?_⟩
      by_cases hki : k = i
      · subst hki
        simp [hoi]
      · rw [hother k hk hk' hki]
        exact htrue
  · have hne : ∀ (eo : EventObject) (v : Bool), e ≠ .designation eo .harnessed v := by
      intro eo v heq
      cases v with
      | false => exact hnotFalse eo heq
      | true => exact hhar ⟨eo, heq⟩
    rcases applyPermanentEvent_preserves_harnessed g e evIdx? hne with ⟨hsz, hp⟩
    exact ⟨hsz, fun k hk hk' htrue => by rw [(hp k hk hk').2.2]; exact htrue⟩

/-- CR 701.64b: Every `CombatEvent` (attacking, blocking, becameBlocked, damage assignment,
removal from combat) preserves `status.harnessed` on every object. -/
theorem applyCombatEvent_preserves_harnessed (g : Game) (e : CombatEvent) :
    PreservesHarnessed g (g.applyCombatEvent e) := by
  unfold applyCombatEvent
  cases e with
  | attackersDeclared _ decls =>
    dsimp only
    rw [← Array.foldl_toList]
    refine preservesHarnessed_foldl decls.toList _ (fun acc pair => ?_) g
    split
    · exact preservesHarnessed_setObjectAt rfl
    · exact PreservesHarnessed.refl acc
  | becameAttacking _ _ | becameBlocked _ _ | removedFromCombat _ =>
    dsimp only
    split
    · exact preservesHarnessed_setObjectAt rfl
    · exact PreservesHarnessed.refl g
  | blockersDeclared _ decls =>
    dsimp only
    rw [← Array.foldl_toList]
    refine preservesHarnessed_foldl decls.toList _ (fun acc pair => ?_) g
    split
    · exact preservesHarnessed_setObjectAt rfl
    · exact PreservesHarnessed.refl acc
  | addedBlockers _ _ _ _ | remainedUnblocked _ =>
    exact PreservesHarnessed.refl g
  | damageAssigned _ forAtk _ =>
    cases forAtk <;> exact PreservesHarnessed.of_objects_eq rfl

/-- CR 701.64b: Every `DamageEvent` (including marking damage and clearing marked damage at
cleanup) preserves `status.harnessed` on every object. -/
theorem applyDamageEvent_preserves_harnessed (g : Game) (e : DamageEvent) :
    PreservesHarnessed g (g.applyDamageEvent e) := by
  unfold applyDamageEvent
  cases e with
  | dealt _ | prevented _ _ _ => exact PreservesHarnessed.refl g
  | marked _ _ | markedRemoved _ _ =>
    dsimp only
    split
    · exact preservesHarnessed_setObjectAt rfl
    · exact PreservesHarnessed.refl g
  | markedCleared ids =>
    dsimp only
    rw [← Array.foldl_toList]
    refine preservesHarnessed_foldl ids.toList _ (fun acc id => ?_) g
    split
    · exact preservesHarnessed_setObjectAt rfl
    · exact PreservesHarnessed.refl acc

/-- CR 701.64b: Every `LifeEvent` leaves `g.objects` unchanged and preserves `status.harnessed`. -/
theorem applyLifeEvent_preserves_harnessed (g : Game) (e : LifeEvent) :
    PreservesHarnessed g (g.applyLifeEvent e) := by
  apply PreservesHarnessed.of_objects_eq
  unfold applyLifeEvent
  cases e <;> (dsimp only; first | rfl | (split <;> first | rfl | (split <;> rfl)))

private theorem applyPlayerManaEvent_objects (g : Game) (e : PlayerEvent) :
    (g.applyPlayerManaEvent e).objects = g.objects := by
  unfold applyPlayerManaEvent
  cases e with
  | manaAdded _ _ | manaSpent _ _ _ | manaEmptied _ _ _ _ => dsimp only; split <;> rfl
  | _ => rfl

private theorem applyPlayerLibraryEvent_objects (g : Game) (e : PlayerEvent) :
    (g.applyPlayerLibraryEvent e).objects = g.objects := by
  unfold applyPlayerLibraryEvent
  cases e with
  | scried _ _ _ _ _ | surveilled _ _ _ _ _ | fatesealed _ _ _ _ _ _ => dsimp only; split <;> first | rfl | (split <;> rfl)
  | shuffled _ _ => dsimp only; split <;> rfl
  | _ => rfl

private theorem applyPlayerRingMonarchDesignationEvent_objects (g : Game) (e : PlayerEvent) :
    (g.applyPlayerRingMonarchDesignationEvent e).objects = g.objects := by
  unfold applyPlayerRingMonarchDesignationEvent
  cases e with
  | ringTempted _ _ _ | gainedDesignation _ _ => dsimp only; split <;> rfl
  | becameMonarch _ _ => rfl
  | _ => rfl

private theorem applyPlayerLifecycleEvent_objects (g : Game) (e : PlayerEvent) :
    (g.applyPlayerLifecycleEvent e).objects = g.objects := by
  unfold applyPlayerLifecycleEvent
  cases e with
  | lost _ _ | leftGame _ | speedSet _ _ => dsimp only; split <;> rfl
  | gameEnded _ => rfl
  | _ => rfl

private theorem applyPlayerStatusEvent_objects (g : Game) (e : PlayerEvent) :
    (g.applyPlayerStatusEvent e).objects = g.objects := by
  unfold applyPlayerStatusEvent
  cases e with
  | ringTempted _ _ _ | becameMonarch _ _ | gainedDesignation _ _ =>
    exact applyPlayerRingMonarchDesignationEvent_objects g _
  | _ => exact applyPlayerLifecycleEvent_objects g _

/-- CR 701.64b: Every `PlayerEvent` leaves `g.objects` unchanged and preserves `status.harnessed`. -/
theorem applyPlayerEvent_preserves_harnessed (g : Game) (e : PlayerEvent) :
    PreservesHarnessed g (g.applyPlayerEvent e) := by
  apply PreservesHarnessed.of_objects_eq
  unfold applyPlayerEvent
  cases e with
  | manaAdded _ _ | manaSpent _ _ _ | manaEmptied _ _ _ _ =>
    exact applyPlayerManaEvent_objects g _
  | scried _ _ _ _ _ | surveilled _ _ _ _ _ | fatesealed _ _ _ _ _ _ | shuffled _ _ =>
    exact applyPlayerLibraryEvent_objects g _
  | ringTempted _ _ _ | becameMonarch _ _ | gainedDesignation _ _
  | lost _ _ | leftGame _ | speedSet _ _ | gameEnded _ =>
    exact applyPlayerStatusEvent_objects g _
  | _ => rfl

/-- CR 701.64b / CR 613.1a–b,f: Every `ContinuousEffectEvent` (creating or expiring Layer 1a
copy effects, Layer 2 control changes, Layer 4 type changes, Layer 6 ability removals, or
cleanup expirations) leaves `g.objects` completely unchanged and preserves `status.harnessed`. -/
theorem applyContinuousEffectEvent_objects (g : Game) (e : ContinuousEffectEvent) :
    (g.applyContinuousEffectEvent e).objects = g.objects := by
  unfold applyContinuousEffectEvent
  cases e with
  | created _ _ => rfl
  | expired _ _ => dsimp only; split <;> rfl

theorem applyContinuousEffectEvent_preserves_harnessed (g : Game) (e : ContinuousEffectEvent) :
    PreservesHarnessed g (g.applyContinuousEffectEvent e) :=
  PreservesHarnessed.of_objects_eq (applyContinuousEffectEvent_objects g e)

/-- CR 701.64b: Clearing summoning sickness at turn start preserves `status.harnessed` on every object. -/
theorem clearSummoningSickFor_preserves_harnessed (g : Game) (ap : PlayerId) :
    PreservesHarnessed g (g.clearSummoningSickFor ap) := by
  unfold clearSummoningSickFor
  refine ⟨by simp, fun k hk1 hk2 => ?_⟩
  simp only [Array.getElem_map]
  split <;> exact ⟨rfl, rfl, rfl⟩

private theorem clearSummoningSickFor_preserves_harnessed_of_eq {g g0 : Game}
    (h : g0.objects = g.objects) (ap : PlayerId) :
    PreservesHarnessed g (g0.clearSummoningSickFor ap) :=
  (PreservesHarnessed.of_objects_eq h).trans (clearSummoningSickFor_preserves_harnessed g0 ap)

private theorem if_sameShared_preserves_harnessed (b : Bool) (g g0 : Game) (p : PlayerId)
    (h : g0.objects = g.objects) :
    PreservesHarnessed g (if b then g0 else g0.clearSummoningSickFor p) := by
  cases b
  · exact clearSummoningSickFor_preserves_harnessed_of_eq h p
  · exact PreservesHarnessed.of_objects_eq h

private theorem applyTurnBeganEvent_preserves_harnessed (g : Game) (priorLimit : Nat)
    (p : PlayerId) (extra : Bool) :
    PreservesHarnessed g (g.applyTurnBeganEvent priorLimit p extra) := by
  unfold applyTurnBeganEvent
  exact if_sameShared_preserves_harnessed _ g _ p rfl

private theorem applyTurnStepPhaseEvent_objects (g : Game) (e : TurnEvent) :
    (g.applyTurnStepPhaseEvent e).objects = g.objects := by
  unfold applyTurnStepPhaseEvent
  cases e <;> first
    | rfl
    | (dsimp only; (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> rfl)

private theorem applyTurnExtraAndDayNightEvent_objects (g : Game) (e : TurnEvent) :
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
    · (try split) <;> (try split) <;> rfl
  | _ => rfl

/-- CR 701.64b: Every `TurnEvent` (turns, phases, steps, extra turns/phases/steps, day/night)
preserves `status.harnessed` on every object. -/
theorem applyTurnEvent_preserves_harnessed (g : Game) (e : TurnEvent) :
    PreservesHarnessed g (g.applyTurnEvent e) := by
  unfold applyTurnEvent
  dsimp only
  cases e with
  | turnBegan p extra =>
    exact applyTurnBeganEvent_preserves_harnessed g _ p extra
  | phaseBegan ph =>
    apply PreservesHarnessed.of_objects_eq
    unfold applyPhaseBeganEvent
    dsimp only
    (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try rfl)
  | extraTurnAdded _ _ _ =>
    apply PreservesHarnessed.of_objects_eq
    unfold applyExtraTurnAddedEvent
    rfl
  | turnEnded _ | departedTurnSkipped _ | turnOrderReversed =>
    exact PreservesHarnessed.refl g
  | stepBegan _ _ | stepEnded _ | phaseEnded _ =>
    apply PreservesHarnessed.of_objects_eq
    unfold applyTurnStepPhaseMiscEvent
    exact applyTurnStepPhaseEvent_objects g _
  | extraStepAdded _ _ | dayNightChanged _ | extraPhaseAdded _ _ _ _ _ _ _ =>
    apply PreservesHarnessed.of_objects_eq
    unfold applyTurnStepPhaseMiscEvent
    exact applyTurnExtraAndDayNightEvent_objects g _

/-- CR 701.64b: Every `DelayedTriggerEvent` leaves `g.objects` unchanged and preserves
`status.harnessed`. -/
theorem applyDelayedTriggerEvent_preserves_harnessed (g : Game) (e : DelayedTriggerEvent) :
    PreservesHarnessed g (g.applyDelayedTriggerEvent e) := by
  apply PreservesHarnessed.of_objects_eq
  unfold applyDelayedTriggerEvent
  cases e <;> first | rfl | (dsimp only; split <;> rfl)

/-- CR 701.64b: Every `ObjectChange` preserves `o.status.harnessed`. -/
theorem objectChange_applyChange_preserves_harnessed (o : GameObject) (c : ObjectChange) :
    (o.applyChange c).status.harnessed = o.status.harnessed := by
  cases c with
  | pushLinkedObject _ =>
    unfold GameObject.applyChange
    dsimp only
    split <;> rfl
  | addNotedCreatureType _ =>
    unfold GameObject.applyChange
    dsimp only
    split <;> rfl
  | _ => rfl

/-- CR 701.64b: Full `Game.applyChange` preserves `status.harnessed` across every non-leaving
rules event (permanent events other than unharnessing, combat, damage, life, player, turn,
continuous-effect creation/expiry, and delayed-trigger events), including through
`captureExilePermsOnMove`, `updatePhasedOutTracking`, and `syncBattlefieldControlChanges`. -/
theorem applyChange_preserves_harnessed_of_rules (g : Game) (r : RulesEvent)
    (evIdx? : Option Nat) (hr : PreservesHarnessed g (g.applyRulesEvent r evIdx?)) :
    PreservesHarnessed g (g.applyChange (.rules r) evIdx?) := by
  rcases applyChange_objects_harnessed_step g (.rules r) evIdx? with ⟨hsz, hp⟩
  exact hr.trans ⟨hsz, fun k hk1 hk2 => hp k hk1 hk2⟩

theorem applyChange_continuousEffect_preserves_harnessed (g : Game) (e : ContinuousEffectEvent)
    (evIdx? : Option Nat) :
    PreservesHarnessed g (g.applyChange (.rules (.continuousEffect e)) evIdx?) :=
  applyChange_preserves_harnessed_of_rules g (.continuousEffect e) evIdx?
    (applyContinuousEffectEvent_preserves_harnessed g e)

theorem applyChange_permanent_preserves_harnessed (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat)
    (hne : ∀ (eo : EventObject) (v : Bool), e ≠ .designation eo .harnessed v) :
    PreservesHarnessed g (g.applyChange (.rules (.permanent e)) evIdx?) :=
  applyChange_preserves_harnessed_of_rules g (.permanent e) evIdx?
    (applyPermanentEvent_preserves_harnessed g e evIdx? hne)

theorem applyChange_combat_preserves_harnessed (g : Game) (e : CombatEvent)
    (evIdx? : Option Nat) :
    PreservesHarnessed g (g.applyChange (.rules (.combat e)) evIdx?) :=
  applyChange_preserves_harnessed_of_rules g (.combat e) evIdx?
    (applyCombatEvent_preserves_harnessed g e)

theorem applyChange_turn_preserves_harnessed (g : Game) (e : TurnEvent)
    (evIdx? : Option Nat) :
    PreservesHarnessed g (g.applyChange (.rules (.turn e)) evIdx?) :=
  applyChange_preserves_harnessed_of_rules g (.turn e) evIdx?
    (applyTurnEvent_preserves_harnessed g e)

/-! ### 5. Reset on Leaving the Battlefield & Fresh/Copied Objects (CR 701.64b; with CR 400.7 on zone changes & CR 707.10 on stack copies) -/

/-- CR 701.64b / CR 400.7: Moving an object to any zone—whether leaving the battlefield to
graveyard/exile/hand/library/stack/command/ante/outside, entering the battlefield, or
blinking back onto the battlefield as a new object—always materializes a fresh object with
`status.harnessed = false`, even when `before.harnessed = true` or `after.harnessed = true`. -/
theorem materializeMovedObject_harnessed_false (before after : EventObject)
    (toZone : Zone) (entersWith : CounterBag) (evIdx? : Option Nat)
    (newId : ObjectId) (ts : Nat) (printed : CardDef) (existing? : Option GameObject) :
    (materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).status.harnessed =
      false := by
  have hite : ∀ (c : Bool) (s : Status) (bag : CounterBag),
      (if c then s else s.withCounterBag bag).harnessed = s.harnessed := fun c s bag => by
    cases c <;> rfl
  unfold materializeMovedObject
  dsimp only
  rw [hite]
  cases toZone <;> rfl

private theorem putObject_mem_harnessed (g : Game) (fresh : GameObject) :
    ∃ (idx : Nat) (h : idx < (g.putObject fresh).objects.size),
      ((g.putObject fresh).objects[idx]'h).id = fresh.id ∧
      ((g.putObject fresh).objects[idx]'h).status.harnessed = fresh.status.harnessed := by
  unfold putObject
  dsimp only
  split
  · rename_i idx h
    have hlt := Game.findObjectIdx?_lt _ fresh.id idx h
    refine ⟨idx, ?_, ?_, ?_⟩
    · simp only [Array.size_set]; exact hlt
    · simp only [Array.getElem_set_self]
    · simp only [Array.getElem_set_self]
  · refine ⟨(if g.stateIndex.objCount == g.objects.size then g
        else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }).objects.size,
        ?_, ?_, ?_⟩
    · simp only [Array.size_push]; exact Nat.lt_succ_self _
    · simp only [Array.getElem_push_eq]
    · simp only [Array.getElem_push_eq]

private theorem insertIntoZoneList_objects (st : Game) (oid : ObjectId) (dest : Zone)
    (lp : Option LibraryPosition) :
    (st.insertIntoZoneList oid dest lp).objects = st.objects := by
  unfold insertIntoZoneList
  cases dest with
  | library _ | hand _ | graveyard _ =>
    unfold modifyPlayer
    dsimp only
    split <;> rfl
  | _ => rfl

private theorem remapPerpetualEffects_objects (st : Game) (oldId nid : ObjectId) :
    (st.remapPerpetualEffects oldId nid).objects = st.objects := by
  unfold remapPerpetualEffects
  dsimp only
  split
  · rfl
  · split <;> rfl

private theorem zoneMovedTail_objects (g : Game) (existing : GameObject)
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
  rw [insertIntoZoneList_objects]
  exact remapPerpetualEffects_objects _ existing.id newId

private theorem array_exists_harnessed_false_of_eq {xs ys : Array GameObject} (h : xs = ys)
    {newId : ObjectId}
    (hex : ∃ (idx : Nat) (hlt : idx < ys.size),
      (ys[idx]'hlt).id = newId ∧ (ys[idx]'hlt).status.harnessed = false) :
    ∃ (idx : Nat) (hlt : idx < xs.size),
      (xs[idx]'hlt).id = newId ∧ (xs[idx]'hlt).status.harnessed = false :=
  h.symm ▸ hex

private theorem zoneMovedTail_harnessed_false (g : Game) (existing : GameObject)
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
        (valid := fun xs idx => idx < xs.size) g'.objects idx h).status.harnessed = false := by
  intro newId fresh g1 g'
  have hobjEq : g'.objects =
      (((g.stripFromZoneList existing.id .battlefield).removeObjectById existing.id).putObject fresh).objects :=
    zoneMovedTail_objects g existing before after toZone entersWith libPos evIdx? printed
  rcases putObject_mem_harnessed
    ((g.stripFromZoneList existing.id .battlefield).removeObjectById existing.id) fresh with ⟨idx, hlt, hid, hhar⟩
  exact array_exists_harnessed_false_of_eq hobjEq
    ⟨idx, hlt, hid, hhar.trans (materializeMovedObject_harnessed_false before after toZone entersWith evIdx?
      newId (g.timestamp + 1) printed (some existing))⟩

/-- CR 701.64b / CR 400.7: Whenever a battlefield permanent `existing` leaves the battlefield
via `applyZoneMovedEvent` to any zone `toZone` (graveyard, exile, hand, library, stack,
command, ante, outside, or blinking back to the battlefield as a new object), the resulting
object at `newId` in `g'.objects` has `status.harnessed = false`, even when
`existing.status.harnessed = true`, `before.harnessed = true`, and `after.harnessed = true`. -/
theorem applyZoneMovedEvent_leaves_battlefield_harnessed_false (g : Game)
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
        (valid := fun xs idx => idx < xs.size) g'.objects idx h).status.harnessed = false := by
  dsimp only
  unfold applyZoneMovedEvent
  dsimp only
  rw [hexist]
  have hneq : (Zone.battlefield == Zone.stack) = false := rfl
  simp only [hneq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact zoneMovedTail_harnessed_false g existing before after (toZone.toOwnerZone after.owner) entersWith libPos evIdx? _

/-- CR 701.64b: Creating any new object via `applyZoneCreatedEvent` (tokens, emblems,
conjured cards, in any zone) always produces an object with `status.harnessed = false`,
even when `object.harnessed = true`. -/
theorem applyZoneCreatedEvent_fresh_harnessed_false (g : Game) (object : EventObject)
    (controller : PlayerId) (evIdx? : Option Nat) :
    let newId : ObjectId := object.id.getD ⟨g.nextObjectId⟩
    let g' := g.applyZoneCreatedEvent object controller evIdx?
    ∃ (idx : Nat) (h : idx < g'.objects.size),
      (g'.objects[idx]'h).id = newId ∧ (g'.objects[idx]'h).status.harnessed = false := by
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
  have hbase : baseStatus.harnessed = false := by
    dsimp only [baseStatus]
    split
    · rfl
    · split <;> rfl
  have hst : (if object.counters.isEmpty then baseStatus else baseStatus.withCounterBag object.counters).harnessed = false := by
    split
    · exact hbase
    · rw [Status.withCounterBag_harnessed]; exact hbase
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
  rcases putObject_mem_harnessed g fresh with ⟨idx, hlt, hid, hhar⟩
  refine ⟨idx, ?_, ?_, ?_⟩
  · rw [insertIntoZoneList_objects]; exact hlt
  · simp only [insertIntoZoneList_objects]; exact hid
  · simp only [insertIntoZoneList_objects]; exact hhar.trans hst

private theorem putObject_mem_harnessed_false (g : Game) (fresh : GameObject)
    (nid : ObjectId) (hid : fresh.id = nid) (hhar : fresh.status.harnessed = false) :
    ∃ (idx : Nat) (h : idx < (g.putObject fresh).objects.size),
      ((g.putObject fresh).objects[idx]'h).id = nid ∧
      ((g.putObject fresh).objects[idx]'h).status.harnessed = false := by
  rcases putObject_mem_harnessed g fresh with ⟨idx, hlt, hi, hh⟩
  exact ⟨idx, hlt, hi.trans hid, hh.trans hhar⟩

/-- CR 701.64b / CR 707.10: Creating a copy on the stack via `StackObjectEvent.copied` always
produces a stack object with `status.harnessed = false`, even if `copy.harnessed = true`. -/
theorem applyStackObjectEvent_copied_harnessed_false (g : Game) (original : ObjectId)
    (copy : EventObject) (controller : PlayerId) (evIdx? : Option Nat) :
    let newId : ObjectId := copy.id.getD ⟨g.nextObjectId⟩
    let g' := g.applyStackObjectEvent (.copied original copy controller) evIdx?
    ∃ (idx : Nat) (h : idx < g'.objects.size),
      (g'.objects[idx]'h).id = newId ∧ (g'.objects[idx]'h).status.harnessed = false := by
  dsimp only
  unfold applyStackObjectEvent
  dsimp only
  apply putObject_mem_harnessed_false
  · split <;> rfl
  · split <;> (dsimp only; split <;> first | rfl | (split <;> rfl))

/-! ### 6. Non-Copiability & Non-Ability Semantics (CR 701.64b / CR 613.1a–c,d,f / CR 613.2 / CR 707.2) -/

/-- CR 701.64b / CR 708.2: Toggling `o.status.harnessed` does not affect face-down masking. -/
theorem isFaceDownMasked_harnessed_indep (o : GameObject) (b : Bool) :
    isFaceDownMasked { o with status := { o.status with harnessed := b } } =
      isFaceDownMasked o := rfl

/-- CR 701.64b / CR 613.1a / CR 613.2 / CR 707.2: Toggling `o.status.harnessed` leaves
Layer 1 `baseCard` and `baseCardWithTs` completely unchanged. -/
theorem baseCard_harnessed_indep (g : Game) (o : GameObject) (b : Bool) :
    g.baseCard { o with status := { o.status with harnessed := b } } = g.baseCard o := by
  unfold baseCard; rw [copiableValues_harnessed_indep g o b]

theorem baseCardWithTs_harnessed_indep (g : Game) (o : GameObject) (b : Bool) :
    g.baseCardWithTs { o with status := { o.status with harnessed := b } } = g.baseCardWithTs o := by
  unfold baseCardWithTs; rw [copiableValuesWithTs_harnessed_indep g o b]

theorem fastBaseCard_harnessed_indep (g : Game) (hasCopy : Bool) (o : GameObject) (b : Bool) :
    g.fastBaseCard hasCopy { o with status := { o.status with harnessed := b } } = g.fastBaseCard hasCopy o := by
  unfold fastBaseCard; rw [baseCard_harnessed_indep g o b]

/-- CR 701.64b / CR 613.1b: Toggling `o.status.harnessed` leaves Layer 2
`effectiveControllerWithApplied` and `controllerOf` unchanged. -/
theorem effectiveControllerWithApplied_harnessed_indep (g : Game) (o : GameObject) (b : Bool) :
    g.effectiveControllerWithApplied { o with status := { o.status with harnessed := b } } =
      g.effectiveControllerWithApplied o := by
  unfold effectiveControllerWithApplied
  have hbc : g.baseCard { o with status := { o.status with harnessed := b } } = g.baseCard o :=
    baseCard_harnessed_indep g o b
  dsimp only
  rw [hbc]
  rfl

theorem controllerOf_harnessed_indep (g : Game) (o : GameObject) (b : Bool) :
    g.controllerOf { o with status := { o.status with harnessed := b } } = g.controllerOf o := by
  unfold controllerOf effectiveController?
  rw [effectiveControllerWithApplied_harnessed_indep]

/-- CR 701.64b / CR 613.1c: Toggling `o.status.harnessed` leaves Layer 3 `evalLayer3`
unchanged. -/
theorem evalLayer3_harnessed_indep (g : Game) (o : GameObject) (b : Bool) :
    g.evalLayer3 { o with status := { o.status with harnessed := b } } = g.evalLayer3 o := by
  unfold evalLayer3
  have hbc : g.baseCard { o with status := { o.status with harnessed := b } } = g.baseCard o :=
    baseCard_harnessed_indep g o b
  have hctrl : ∀ p, g.controlledBy { o with status := { o.status with harnessed := b } } p =
      g.controlledBy o p := fun p => by
    unfold controlledBy; rw [controllerOf_harnessed_indep]
  dsimp only
  simp only [hbc, hctrl]
  rfl

private theorem forIn_list_noop_hr {α β : Type} (xs : List α) (init : β)
    (f : α → β → Id (ForInStep β))
    (h : ∀ x ∈ xs, f x init = pure (ForInStep.yield init)) :
    (ForIn.forIn (m := Id) xs init f) = init := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.forIn_cons]
    simp only [h a List.mem_cons_self, Bind.bind, Pure.pure]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem forIn_array_noop_hr {α β : Type} (arr : Array α) (init : β)
    (f : α → β → Id (ForInStep β))
    (h : ∀ x ∈ arr, f x init = pure (ForInStep.yield init)) :
    (ForIn.forIn (m := Id) arr init f) = init := by
  rw [← Array.forIn_toList]
  exact forIn_list_noop_hr arr.toList init f (fun x hx => h x (Array.mem_def.mpr hx))

private theorem evalLayer4NonBattlefield_congr (g : Game) (o1 o2 : GameObject)
    (hbc : g.baseCard o1 = g.baseCard o2)
    (hl3 : g.evalLayer3 o1 = g.evalLayer3 o2)
    (hfd : isFaceDownMasked o1 = isFaceDownMasked o2)
    (hbe : isBestowAura o1 = isBestowAura o2)
    (hzk : o1.zone.kind = o2.zone.kind) :
    g.evalLayer4NonBattlefield o1 = g.evalLayer4NonBattlefield o2 := by
  unfold evalLayer4NonBattlefield
  dsimp only
  rw [hbc, hl3, hfd, hbe, hzk]

/-- CR 701.64b / CR 613.1d: Toggling `o.status.harnessed` unconditionally leaves
non-battlefield Layer 4 evaluation (`evalLayer4NonBattlefield` and
`evalLayer4NonBattlefieldWithPeers`) unchanged. -/
theorem evalLayer4NonBattlefield_harnessed_indep (g : Game) (o : GameObject) (b : Bool) :
    g.evalLayer4NonBattlefield { o with status := { o.status with harnessed := b } } =
      g.evalLayer4NonBattlefield o :=
  evalLayer4NonBattlefield_congr g _ o
    (baseCard_harnessed_indep g o b) (evalLayer3_harnessed_indep g o b) rfl rfl rfl

theorem evalLayer4NonBattlefieldWithPeers_harnessed_indep (g : Game) (o : GameObject) (b : Bool) :
    g.evalLayer4NonBattlefieldWithPeers { o with status := { o.status with harnessed := b } } =
      g.evalLayer4NonBattlefieldWithPeers o := by
  unfold evalLayer4NonBattlefieldWithPeers
  dsimp only
  rw [evalLayer4NonBattlefield_harnessed_indep g o b]
  rfl

private theorem hasActiveBasicLandSetEffect_clean_false (g : Game)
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

private theorem evalLayer4Prepare_clean_pending_empty (g : Game) (o : GameObject)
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
  have hbasic : g.hasActiveBasicLandSetEffect (some {}) = false :=
    hasActiveBasicLandSetEffect_clean_false g (fun src h => ⟨(hbf src h).1, (hbf src h).2.2.2⟩) hcmd heff
  unfold evalLayer4Prepare evalLayer4PrepareWith
  dsimp only
  rw [hls, hcmd]
  simp only [Option.getD_some, hbasic, Bool.or_false, Bool.not_false, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte, Id.run, Bind.bind, Pure.pure]
  rw [forIn_array_noop_hr g.battlefield #[]]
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

private theorem evalLayer4Prepare_init_congr (g : Game) (o1 o2 : GameObject)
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

/-- CR 701.64b / CR 613.1d: On a clean board with no static abilities or living metal on
`o`, battlefield permanents, command-zone objects, or active continuous effects, toggling
`o.status.harnessed` leaves Layer 4 `evalLayer4Full` and `evalLayer4` unchanged. -/
theorem evalLayer4Full_clean_harnessed_indep (g : Game) (o : GameObject) (b : Bool)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (holm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (horec : o.printed.hasReconfigure = false)
    (hbf : ∀ src ∈ g.battlefield,
      src.printed.staticAbilities = #[] ∧ src.printed.hasSimpleKeyword (.mechanic .livingMetal) = false ∧
      src.printed.hasReconfigure = false ∧ src.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    g.evalLayer4Full { o with status := { o.status with harnessed := b } } (some g.layerSummary) =
      g.evalLayer4Full o (some g.layerSummary) := by
  let o' : GameObject := { o with status := { o.status with harnessed := b } }
  change g.evalLayer4Full o' (some g.layerSummary) = g.evalLayer4Full o (some g.layerSummary)
  unfold evalLayer4Full
  change (if o.isLkiSnapshot = true then _ else if (!o.isOnBattlefield) = true then _ else _) =
    (if o.isLkiSnapshot = true then _ else if (!o.isOnBattlefield) = true then _ else _)
  by_cases hlki : o.isLkiSnapshot = true
  · simp only [hlki, ↓reduceIte]; rfl
  · simp only [hlki]
    by_cases hbfOn : (!o.isOnBattlefield) = true
    · simp only [hbfOn, ↓reduceIte]
      exact evalLayer4NonBattlefieldWithPeers_harnessed_indep g o b
    · simp only [hbfOn]
      have hp' : (g.evalLayer4Prepare o' (some g.layerSummary)).pending = #[] :=
        evalLayer4Prepare_clean_pending_empty g o' hostat hnotRoom holm horec hbf hcmd heff
      have hp : (g.evalLayer4Prepare o (some g.layerSummary)).pending = #[] :=
        evalLayer4Prepare_clean_pending_empty g o hostat hnotRoom holm horec hbf hcmd heff
      rcases evalLayer4Prepare_init_congr g o' o (some g.layerSummary)
          (fastBaseCard_harnessed_indep g _ o b) (evalLayer3_harnessed_indep g o b) rfl rfl rfl rfl with ⟨ht, hsub, hsup⟩
      unfold evalLayer4Finish evalLayer4FinishWith
      change (if (g.evalLayer4Prepare o' (some g.layerSummary)).pending.isEmpty then _ else _) =
        (if (g.evalLayer4Prepare o (some g.layerSummary)).pending.isEmpty then _ else _)
      rw [hp', hp]
      simp only [Array.isEmpty_empty, ↓reduceIte]
      rw [ht, hsub, hsup]

theorem evalLayer4_clean_harnessed_indep (g : Game) (o : GameObject) (b : Bool)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (holm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (horec : o.printed.hasReconfigure = false)
    (hbf : ∀ src ∈ g.battlefield,
      src.printed.staticAbilities = #[] ∧ src.printed.hasSimpleKeyword (.mechanic .livingMetal) = false ∧
      src.printed.hasReconfigure = false ∧ src.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    g.evalLayer4 { o with status := { o.status with harnessed := b } } = g.evalLayer4 o := by
  unfold evalLayer4
  have h1 := evalLayer4Full_clean_harnessed_indep g o b hostat hnotRoom holm horec hbf hcmd heff
  have h2 : g.evalLayer4Full { o with status := { o.status with harnessed := b } } none =
      g.evalLayer4Full { o with status := { o.status with harnessed := b } } (some g.layerSummary) := by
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

/-- CR 701.64b / CR 613.1f: On a clean board (`battlefield = #[]`, empty command zone,
empty graveyards, empty `activeEffects`) with no static abilities, living metal, or reconfigure on
`o`, toggling `o.status.harnessed` leaves `evalLayer6Fast` and `evalLayer6` (keywords, static
abilities, triggered abilities, activated abilities, ward costs, and mana grants) completely
unchanged—including for phased-in battlefield permanents. -/
theorem evalLayer6Fast_clean_harnessed_indep (g : Game) (o : GameObject) (b : Bool)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (holm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (horec : o.printed.hasReconfigure = false)
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    g.evalLayer6Fast { o with status := { o.status with harnessed := b } } = g.evalLayer6Fast o := by
  have hbfAll : ∀ src ∈ g.battlefield,
      src.printed.staticAbilities = #[] ∧ src.printed.hasSimpleKeyword (.mechanic .livingMetal) = false ∧
      src.printed.hasReconfigure = false ∧ src.printed.isRoomCard = false := by
    intro src hsrc; rw [hbf] at hsrc; simp at hsrc
  exact evalLayer6Aux_clean_harnessed_indep g false .full 2 o b hostat hnotRoom hbf hcmd hgy heff
    (evalLayer4Full_clean_harnessed_indep g o b hostat hnotRoom holm horec hbfAll hcmd heff)

theorem evalLayer6_clean_harnessed_indep (g : Game) (o : GameObject) (b : Bool)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (holm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (horec : o.printed.hasReconfigure = false)
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    g.evalLayer6 { o with status := { o.status with harnessed := b } } = g.evalLayer6 o := by
  have hbfAll : ∀ src ∈ g.battlefield,
      src.printed.staticAbilities = #[] ∧ src.printed.hasSimpleKeyword (.mechanic .livingMetal) = false ∧
      src.printed.hasReconfigure = false ∧ src.printed.isRoomCard = false := by
    intro src hsrc; rw [hbf] at hsrc; simp at hsrc
  exact evalLayer6Aux_clean_harnessed_indep g true .full 2 o b hostat hnotRoom hbf hcmd hgy heff
    (evalLayer4Full_clean_harnessed_indep g o b hostat hnotRoom holm horec hbfAll hcmd heff)

/-- CR 701.64b / CR 613.1f: Installing a Layer 6 ability-removal continuous effect
(`AbilityRemoval.all` or `AbilityRemoval.loseKeywords`) via `Game.applyChange` preserves
`status.harnessed` on every object—losing all abilities never unharnesses a permanent. -/
theorem applyChange_loseAllAbilities_preserves_harnessed (g : Game) (eid : EffectId)
    (sc : ObjectScope) (rem : AbilityRemoval) (dur : EffectDuration) (evIdx? : Option Nat) :
    PreservesHarnessed g
      (g.applyChange (.rules (.continuousEffect (.created eid (.layered sc (.abilities {} rem) dur)))) evIdx?) :=
  applyChange_continuousEffect_preserves_harnessed g
    (.created eid (.layered sc (.abilities {} rem) dur)) evIdx?

end Game
end Mtg.Engine
