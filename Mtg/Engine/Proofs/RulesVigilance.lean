import Mtg.Engine.Game.Combat
import Mtg.Engine.Proofs.RulesVigilanceLayer6

/-!
# CR 702.20 Vigilance Declare-Attackers Tapping, Exertion & Zone-Entry Proofs (`Mtg.Engine.Proofs.RulesVigilance`)

Re-exports `Mtg.Engine.Proofs.RulesVigilanceLayer6` (CR 702.20a AST/parsing/tag-matching/Layer 3/LKI,
CR 702.20c redundancy, CR 122.1b vigilance keyword counters, CR 613.1f Layer 6, and `canAttack`/
`canBlock` tapped-status boundaries) and proves the full CR 702.20b declare-attackers runtime
semantics plus scoped combat and zone-entry boundaries in `Game/Combat.lean` and `Game/State/`:

- **CR 702.20b / CR 508.1f tapping predicate (`Game.attackerTapsOnDeclare`)**:
  declaring a creature as an attacker taps it if and only if it does not have vigilance.
- **CR 508.1f / CR 603.2e single-object tapping (`Game.becomeTapped`)**:
  tapping an untapped permanent sets `status.tapped = true`, leaves every other object's
  `status.tapped` untouched, records a `PermanentEvent.tapped` event with turn-based cause
  `.turnBased .declareAttackers` (not a `.costPayment`, matching CR 508.1f sentence 2), and
  emits zero tap events when already tapped.
- **CR 702.20b / CR 508.1f single attacker step (`Game.applyDeclaredAttackerStep`)
  and full multi-attacker batch (`Game.applyDeclaredAttackerSteps`)**:
  - For arbitrary attacker batches `steps` and exertion sets `exertAttackers`, any attacker
    having vigilance in the shared pre-tap state `gPreTap` does **not** become tapped
    (`status.tapped` preserved, staying `false` when untapped) and emits **zero**
    `PermanentEvent.tapped` events (so CR 603.2e becomes-tapped triggers have no tap event for it),
    regardless of whether it attacks a player or planeswalker, whether other attackers in the
    same batch lack vigilance and become tapped, or whether it is exerted.
  - Exerting a vigilant attacker still records a `PermanentEvent.exerted` event
    with cause `.turnBased .declareAttackers` without tapping it (CR 701.43 / CR 702.20b).
  - Conversely, any untapped declared attacker lacking vigilance in `gPreTap` **does** become
    tapped (`status.tapped = true`) and records a `PermanentEvent.tapped` event with cause
    `.turnBased .declareAttackers`.
  - Non-attacking permanents are untouched (`status.tapped` preserved and zero tap events).
- **Scoped combat & zone-entry boundaries**:
  - `applyCombatEvent g (.attackersDeclared ...)` sets `attackingTarget` while preserving
    `status.tapped` on every object (CR 508.1k).
  - `materializeMovedObject` and `applyZoneCreatedEvent` copy `EventObject.tapped` directly onto
    the new battlefield permanent's `status.tapped` without consulting vigilance, reflecting that
    CR 702.20a–b only modify declaring attackers and do not strip the tapped status specified by
    moving/creating effects (such as Ninjutsu 702.49a, Myriad 702.116a, or Sneak 702.190b).
  - Singleton `declareAttackersWith` rejects an already-tapped creature even if it has vigilance
    (CR 508.1a).
-/

namespace Mtg.Engine
namespace Game

/-! ### Public Event-Log Predicates for CR 508.1f / 603.2e / 701.43 -/

/-- Whether `e` is a `PermanentEvent.tapped` rules event for object `id` (CR 603.2e / 508.1f). -/
def isTappedEventFor (id : ObjectId) (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.permanent (.tapped eo _ _)) => eo.id == some id
  | _ => false

/-- Whether `e` is a declare-attackers turn-based `PermanentEvent.tapped` rules event for `id`
(CR 508.1f: cause is `.turnBased .declareAttackers`, never a `.costPayment`). -/
def isDeclareAttackersTapEventFor (id : ObjectId) (e : GameEvent) : Bool :=
  match e with
  | .rules _ (.permanent (.tapped eo _ _)) (.turnBased .declareAttackers) _ => eo.id == some id
  | _ => false

/-- Whether `e` is a declare-attackers `PermanentEvent.exerted` rules event for `id`
(CR 701.43). -/
def isDeclareAttackersExertEventFor (id : ObjectId) (e : GameEvent) : Bool :=
  match e with
  | .rules _ (.permanent (.exerted eo _)) (.turnBased .declareAttackers) _ => eo.id == some id
  | _ => false

/-! ### Private Structural Layout, `tapped` & Event-Prefix Helpers -/

private theorem objectId_beq_iff_vig (a b : ObjectId) :
    (a == b) = true ↔ a = b := by
  cases a; cases b
  rename_i r1 r2
  change (r1 == r2) = true ↔ ObjectId.mk r1 = ObjectId.mk r2
  rw [beq_iff_eq]
  exact ⟨fun h => congrArg ObjectId.mk h, fun h => ObjectId.mk.inj h⟩

private theorem option_objectId_beq_some_iff_vig (a b : ObjectId) :
    ((some a : Option ObjectId) == some b) = true ↔ a = b := by
  change (a == b) = true ↔ a = b
  exact objectId_beq_iff_vig a b

/-- `SameObjLayout g1 g2` asserts that `g1` and `g2` have identical object array length,
object IDs at every index, and `StateIndex` object-lookup fields — sufficient for
`g1.findObjectIdx? id = g2.findObjectIdx? id` across all `id`. -/
private structure SameObjLayout (g1 g2 : Game) : Prop where
  size : g1.objects.size = g2.objects.size
  idAt : ∀ (k : Nat) (hk : k < g1.objects.size),
    g1.objects[k].id = (g2.objects[k]'(size ▸ hk)).id
  objCount : g1.stateIndex.objCount = g2.stateIndex.objCount
  objSlots : g1.stateIndex.objSlots = g2.stateIndex.objSlots
  objOverflow : g1.stateIndex.objOverflow = g2.stateIndex.objOverflow

private theorem SameObjLayout.refl (g : Game) : SameObjLayout g g :=
  ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl⟩

private theorem SameObjLayout.trans {g1 g2 g3 : Game}
    (h12 : SameObjLayout g1 g2) (h23 : SameObjLayout g2 g3) : SameObjLayout g1 g3 where
  size := h12.size.trans h23.size
  idAt k hk := (h12.idAt k hk).trans (h23.idAt k (h12.size ▸ hk))
  objCount := h12.objCount.trans h23.objCount
  objSlots := h12.objSlots.trans h23.objSlots
  objOverflow := h12.objOverflow.trans h23.objOverflow

private theorem SameObjLayout.findObjectIdx?_eq {g1 g2 : Game}
    (h : SameObjLayout g1 g2) (id : ObjectId) :
    g1.findObjectIdx? id = g2.findObjectIdx? id :=
  findObjectIdx?_eq_of_sameObjIds h.size h.idAt h.objCount h.objSlots h.objOverflow id

/-- `EventsPrefix g1 g2` asserts that `g2.events` extends `g1.events` by appending events at the
end (`g1.events.size ≤ g2.events.size` and identical elements on `0 .. g1.events.size - 1`). -/
private structure EventsPrefix (g1 g2 : Game) : Prop where
  le : g1.events.size ≤ g2.events.size
  getEq : ∀ (i : Nat) (hi : i < g1.events.size),
    g2.events[i]'(Nat.lt_of_lt_of_le hi le) = g1.events[i]

private theorem EventsPrefix.refl (g : Game) : EventsPrefix g g :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem EventsPrefix.trans {g1 g2 g3 : Game}
    (h12 : EventsPrefix g1 g2) (h23 : EventsPrefix g2 g3) : EventsPrefix g1 g3 where
  le := Nat.le_trans h12.le h23.le
  getEq i hi := (h23.getEq i (Nat.lt_of_lt_of_le hi h12.le)).trans (h12.getEq i hi)

private theorem EventsPrefix.of_events_eq {g1 g2 : Game} (h : g2.events = g1.events) :
    EventsPrefix g1 g2 where
  le := by rw [h]; exact Nat.le_refl _
  getEq i hi := by simp [h]

private theorem pushEvent_eventsPrefix (g : Game) (e : GameEvent) :
    EventsPrefix g (g.pushEvent e) where
  le := by
    unfold pushEvent
    simp
  getEq i hi := by
    unfold pushEvent
    simp [Array.getElem_push_lt hi]

private theorem pushEvent_events_eq (g : Game) (e : GameEvent) :
    (g.pushEvent e).events = g.events.push e := rfl

private theorem pushEvent_currentBatch (g : Game) (e : GameEvent) :
    (g.pushEvent e).currentBatch = g.currentBatch := rfl

private theorem pushEvent_sameObjLayout (g : Game) (e : GameEvent) :
    SameObjLayout g (g.pushEvent e) := by
  unfold pushEvent
  dsimp only
  split
  · have h := StateIndex.recordEvent_objFields g.stateIndex e g.events.size
    exact ⟨rfl, fun _ _ => rfl, h.1.symm, h.2.1.symm, h.2.2.symm⟩
  · have h := StateIndex.rebuildEvents_objFields g.stateIndex (g.events.push e)
    exact ⟨rfl, fun _ _ => rfl, h.1.symm, h.2.1.symm, h.2.2.symm⟩

private theorem setObjectAt_sameObjLayout (g : Game) (i : Nat) (o : GameObject)
    (hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone) :
    SameObjLayout g (g.setObjectAt i o hi hid hzone) where
  size := by simp [setObjectAt]
  idAt k hk := by
    simp only [setObjectAt]
    by_cases hki : i = k
    · subst hki; simp [hid]
    · rw [Array.getElem_set_ne hi _ hki]
  objCount := rfl
  objSlots := rfl
  objOverflow := rfl

private theorem setObjectAt_tapped_same (g : Game) (i : Nat) (o : GameObject)
    (hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone)
    (htap : o.status.tapped = g.objects[i].status.tapped) :
    ∀ (k : Nat) (hk : k < g.objects.size),
      ((g.setObjectAt i o hi hid hzone).objects[k]'(by simp [setObjectAt, hk])).status.tapped =
        g.objects[k].status.tapped := by
  intro k hk
  simp only [setObjectAt]
  by_cases hki : i = k
  · subst hki; simp [htap]
  · rw [Array.getElem_set_ne hi _ hki]

private def PreservesTappedAndEvents (g g' : Game) : Prop :=
  ∃ hlay : SameObjLayout g g',
    g'.events = g.events ∧
    g'.currentBatch = g.currentBatch ∧
    ∀ (k : Nat) (hk : k < g.objects.size),
      (g'.objects[k]'(hlay.size ▸ hk)).status.tapped = g.objects[k].status.tapped

private theorem PreservesTappedAndEvents.refl (g : Game) : PreservesTappedAndEvents g g :=
  ⟨SameObjLayout.refl g, rfl, rfl, fun _ _ => rfl⟩

private theorem PreservesTappedAndEvents.trans {g1 g2 g3 : Game}
    (h1 : PreservesTappedAndEvents g1 g2) (h2 : PreservesTappedAndEvents g2 g3) :
    PreservesTappedAndEvents g1 g3 := by
  obtain ⟨hl1, hev1, hcb1, htap1⟩ := h1
  obtain ⟨hl2, hev2, hcb2, htap2⟩ := h2
  exact ⟨hl1.trans hl2, hev2.trans hev1, hcb2.trans hcb1,
    fun k hk => (htap2 k (hl1.size ▸ hk)).trans (htap1 k hk)⟩

private theorem setObjectAt_tapped_props {g : Game} {i : Nat} {o : GameObject}
    {hi : i < g.objects.size} {hid : g.objects[i].id = o.id} {hzone : g.objects[i].zone = o.zone}
    (htap : o.status.tapped = g.objects[i].status.tapped) :
    PreservesTappedAndEvents g (g.setObjectAt i o hi hid hzone) :=
  ⟨setObjectAt_sameObjLayout g i o hi hid hzone, rfl, rfl,
    setObjectAt_tapped_same g i o hi hid hzone htap⟩

private theorem findObject?_tapped_eq_of_sameObjLayout_tapped {g1 g2 : Game}
    (hlay : SameObjLayout g1 g2)
    (htap : ∀ (k : Nat) (hk : k < g1.objects.size),
      (g2.objects[k]'(hlay.size ▸ hk)).status.tapped = g1.objects[k].status.tapped)
    (id : ObjectId) :
    (g2.findObject? id).map (·.status.tapped) = (g1.findObject? id).map (·.status.tapped) := by
  unfold findObject?
  rw [← hlay.findObjectIdx?_eq id]
  cases hidx : g1.findObjectIdx? id with
  | none => rfl
  | some idx =>
    have hlt1 : idx < g1.objects.size := g1.findObjectIdx?_lt id idx hidx
    have hlt2 : idx < g2.objects.size := hlay.size ▸ hlt1
    simp only [Array.getElem?_eq_getElem hlt1, Array.getElem?_eq_getElem hlt2,
      Option.map_some, Option.some.injEq]
    exact htap idx hlt1

private theorem findObject?_tapped_eq_of_sameObjLayout_id {g1 g2 : Game}
    (hlay : SameObjLayout g1 g2) (id : ObjectId)
    (htap : ∀ (k : Nat) (hk : k < g1.objects.size), g1.objects[k].id = id →
      (g2.objects[k]'(hlay.size ▸ hk)).status.tapped = g1.objects[k].status.tapped) :
    (g2.findObject? id).map (·.status.tapped) = (g1.findObject? id).map (·.status.tapped) := by
  unfold findObject?
  rw [← hlay.findObjectIdx?_eq id]
  cases hidx : g1.findObjectIdx? id with
  | none => rfl
  | some idx =>
    have hlt1 : idx < g1.objects.size := g1.findObjectIdx?_lt id idx hidx
    have hlt2 : idx < g2.objects.size := hlay.size ▸ hlt1
    have hid1 : g1.objects[idx].id = id := g1.findObjectIdx?_get_id id idx hidx
    simp only [Array.getElem?_eq_getElem hlt1, Array.getElem?_eq_getElem hlt2,
      Option.map_some, Option.some.injEq]
    exact htap idx hlt1 hid1

private theorem setPhasedFields_props (st : Game) (oid : ObjectId)
    (pIdx? : Option Nat) (pCtrl? : Option PlayerId) :
    PreservesTappedAndEvents st (setPhasedFields st oid pIdx? pCtrl?) := by
  unfold setPhasedFields
  split
  · exact setObjectAt_tapped_props rfl
  · exact PreservesTappedAndEvents.refl st

private theorem syncBattlefieldControlChangesStep_props (g2 : Game)
    (nonInitMatId? : Option ObjectId) (preBf : Array (ObjectId × Option PlayerId))
    (evIdx? : Option Nat) (gOut : Game) (o' : GameObject) :
    PreservesTappedAndEvents gOut
      (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o') := by
  unfold syncBattlefieldControlChangesStep
  dsimp only
  split
  · split
    · exact setObjectAt_tapped_props rfl
    · exact PreservesTappedAndEvents.refl gOut
  · exact PreservesTappedAndEvents.refl gOut

private theorem syncBattlefieldControlChanges_props (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat) :
    PreservesTappedAndEvents g2 (syncBattlefieldControlChanges g2 c preBf evIdx?) := by
  unfold syncBattlefieldControlChanges
  dsimp only
  rw [← Array.foldl_toList]
  let stepFn := syncBattlefieldControlChangesStep g2
    (match c with | .engine (.materializeObject obj _ false) => some obj.id | _ => none)
    preBf evIdx?
  suffices ∀ (xs : List GameObject) (acc : Game),
      PreservesTappedAndEvents acc (xs.foldl stepFn acc) by
    exact this (g2.zoneObjects .battlefield).toList g2
  intro xs
  induction xs with
  | nil =>
    intro acc
    exact PreservesTappedAndEvents.refl acc
  | cons o' rest ih =>
    intro acc
    simp only [List.foldl_cons]
    exact (syncBattlefieldControlChangesStep_props g2 _ preBf evIdx? acc o').trans
      (ih (stepFn acc o'))

private theorem updatePhasedOutTracking_props (g st : Game) (c : GameChange)
    (evIdx? : Option Nat) :
    PreservesTappedAndEvents st (updatePhasedOutTracking g st c evIdx?) := by
  unfold updatePhasedOutTracking
  cases c with
  | rules re =>
    cases re with
    | permanent pe =>
      cases pe with
      | phasedOut object _ =>
        dsimp only
        split
        · exact setPhasedFields_props st _ _ _
        · exact PreservesTappedAndEvents.refl st
      | _ => exact PreservesTappedAndEvents.refl st
    | zone ze =>
      cases ze with
      | moved before after fromZone toZone verb actor entersWith libPos meldSec =>
        cases toZone with
        | battlefield =>
          dsimp only
          split
          · exact PreservesTappedAndEvents.refl st
          · split
            · split
              · exact setPhasedFields_props st _ _ _
              · exact (setPhasedFields_props st _ _ _).trans (setPhasedFields_props _ _ _ _)
            · exact (setPhasedFields_props st _ _ _).trans (setPhasedFields_props _ _ _ _)
        | _ => exact PreservesTappedAndEvents.refl st
      | created object controller =>
        dsimp only
        split
        · exact PreservesTappedAndEvents.refl st
        · exact (setPhasedFields_props st _ _ _).trans (setPhasedFields_props _ _ _ _)
      | ceasedToExist _ => exact PreservesTappedAndEvents.refl st
    | _ => exact PreservesTappedAndEvents.refl st
  | engine ec =>
    cases ec with
    | materializeObject obj _ isInitial =>
      dsimp only
      split
      · split
        · exact setPhasedFields_props st _ _ _
        · exact (setPhasedFields_props st _ _ _).trans (setPhasedFields_props _ _ _ _)
      · split
        · exact setPhasedFields_props st _ _ _
        · exact PreservesTappedAndEvents.refl st
    | _ => exact PreservesTappedAndEvents.refl st

private theorem applyChange_tail_props (g : Game) (c : GameChange) (evIdx? : Option Nat) :
    let g1 :=
      match c with
      | .rules r => g.applyRulesEvent r evIdx?
      | .engine e => g.applyEngineChange e evIdx?
    PreservesTappedAndEvents g1 (g.applyChange c evIdx?) := by
  intro g1
  unfold applyChange
  dsimp only
  have h1 : ∀ (opt : Option (ObjectId × Array PlayPermission)),
      PreservesTappedAndEvents g1
        (match opt with
         | some (newId, perms) =>
           match h : g1.findObjectIdx? newId with
           | some i =>
             have hi : i < g1.objects.size := g1.findObjectIdx?_lt newId i h
             let o := g1.objects[i]
             g1.setObjectAt i { o with exilePlayPermissions := some perms } hi rfl rfl
           | none => g1
         | none => g1) := by
    intro opt
    cases opt with
    | none => exact PreservesTappedAndEvents.refl g1
    | some p =>
      rcases p with ⟨newId, perms⟩
      dsimp only
      split
      · exact setObjectAt_tapped_props rfl
      · exact PreservesTappedAndEvents.refl g1
  split
  · exact (h1 _).trans (updatePhasedOutTracking_props g _ c evIdx?)
  · exact ((h1 _).trans (updatePhasedOutTracking_props g _ c evIdx?)).trans
      (syncBattlefieldControlChanges_props _ c _ evIdx?)

private theorem logMsg_props (g : Game) (msg : String) :
    ∃ hlay : SameObjLayout g (g.logMsg msg),
      EventsPrefix g (g.logMsg msg) ∧
      (g.logMsg msg).currentBatch = g.currentBatch ∧
      (∀ (k : Nat) (hk : k < g.objects.size),
        ((g.logMsg msg).objects[k]'(hlay.size ▸ hk)).status.tapped = g.objects[k].status.tapped) ∧
      (∀ (i : Nat) (hi : i < (g.logMsg msg).events.size), g.events.size ≤ i →
        ∀ id, isTappedEventFor id (g.logMsg msg).events[i] = false) := by
  let ev := GameEvent.engine g.turnNumber (.logMsg msg)
  have heq : g.logMsg msg = { g.pushEvent ev with log := g.log.push msg } := by
    unfold logMsg change applyEngineEvent applyChange
    rfl
  rw [heq]
  have hlay := pushEvent_sameObjLayout g ev
  have hpre := pushEvent_eventsPrefix g ev
  refine ⟨⟨hlay.size, hlay.idAt, hlay.objCount, hlay.objSlots, hlay.objOverflow⟩,
    ⟨hpre.le, hpre.getEq⟩, pushEvent_currentBatch g ev, fun _ _ => rfl, ?_⟩
  intro i hi hge id
  dsimp only at hi ⊢
  have hsz : (g.pushEvent ev).events.size = g.events.size + 1 := by simp [pushEvent_events_eq]
  have hieq : i = g.events.size := by omega
  subst hieq
  have hget : (g.pushEvent ev).events[g.events.size]'hi = ev := by simp [pushEvent_events_eq]
  rw [hget]
  rfl

private theorem record_exerted_openBatch_props (g : Game) (eo : EventObject) (actor : PlayerId)
    (bid : BatchId) (bc? : Option EventCause) (hbatch : g.currentBatch = some (bid, bc?)) :
    let e := GameEvent.exerted g.turnNumber eo actor (cause := .turnBased .declareAttackers)
    ∃ hlay : SameObjLayout g (g.record e),
      EventsPrefix g (g.record e) ∧
      (g.record e).currentBatch = some (bid, bc?) ∧
      (g.record e).events.size = g.events.size + 1 ∧
      (∀ (hi : g.events.size < (g.record e).events.size),
        (g.record e).events[g.events.size]'hi =
          GameEvent.rules g.turnNumber (.permanent (.exerted eo actor))
            (.turnBased .declareAttackers) (some bid)) ∧
      (∀ (k : Nat) (hk : k < g.objects.size),
        ((g.record e).objects[k]'(hlay.size ▸ hk)).status.tapped = g.objects[k].status.tapped) ∧
      (∀ (i : Nat) (hi : i < (g.record e).events.size), g.events.size ≤ i →
        ∀ id, isTappedEventFor id (g.record e).events[i] = false) := by
  intro e
  let e' : GameEvent := GameEvent.rules g.turnNumber (.permanent (.exerted eo actor))
    (.turnBased .declareAttackers) (some bid)
  let g0 : Game :=
    { g.pushEvent e' with
      nextBatchId := max g.nextBatchId (bid.raw + 1)
      currentBatch := some (bid, bc?) }
  have hrec : g.record e = g0.applyChange e'.change (some g.events.size) := by
    unfold record applyEvent
    change (match g.currentBatch with
      | some (batchId, _) => (g.applySingleRulesEventInBatch batchId e).1
      | none => _) = _
    rw [hbatch]
    unfold applySingleRulesEventInBatch
    dsimp only [e, e', g0, GameEvent.exerted]
    rw [hbatch]
    dsimp only [resolveCauseInBatch, resolveOneShotCause, pushEvent_currentBatch]
    rw [hbatch]
    rfl
  rw [hrec]
  have hlay0 : SameObjLayout g g0 := by
    have h := pushEvent_sameObjLayout g e'
    exact ⟨h.size, h.idAt, h.objCount, h.objSlots, h.objOverflow⟩
  have hpre0 : EventsPrefix g g0 := by
    have h := pushEvent_eventsPrefix g e'
    exact ⟨h.le, h.getEq⟩
  have hevs0 : g0.events = g.events.push e' := rfl
  have hcb0 : g0.currentBatch = some (bid, bc?) := rfl
  let g1 : Game := g0.applyRulesEvent (.permanent (.exerted eo actor)) (some g.events.size)
  have hg1_props : PreservesTappedAndEvents g0 g1 := by
    dsimp only [g1]
    unfold applyRulesEvent applyPermanentEvent applyPermanentFaceExertEvent
      applyPermanentExertRegenEvent
    dsimp only
    split
    · exact setObjectAt_tapped_props rfl
    · exact PreservesTappedAndEvents.refl g0
  obtain ⟨hlay1, hev1, hcb1, htap1⟩ := hg1_props
  obtain ⟨hlay2, hev2, hcb2, htap2⟩ := applyChange_tail_props g0 e'.change (some g.events.size)
  have hlay : SameObjLayout g (g0.applyChange e'.change (some g.events.size)) :=
    (hlay0.trans hlay1).trans hlay2
  have hevEq : (g0.applyChange e'.change (some g.events.size)).events = g.events.push e' :=
    (hev2.trans hev1).trans hevs0
  refine ⟨hlay, EventsPrefix.trans hpre0 (EventsPrefix.of_events_eq (hev2.trans hev1)),
    (hcb2.trans hcb1).trans hcb0, ?_, ?_, ?_, ?_⟩
  · rw [hevEq, Array.size_push]
  · intro hi
    simp [hevEq, e']
  · intro k hk
    exact (htap2 k ((hlay0.trans hlay1).size ▸ hk)).trans
      (htap1 k (hlay0.size ▸ hk))
  · intro i hi hge id
    have hsz : (g0.applyChange e'.change (some g.events.size)).events.size = g.events.size + 1 := by
      rw [hevEq, Array.size_push]
    have hieq : i = g.events.size := by omega
    subst hieq
    have hget : (g0.applyChange e'.change (some g.events.size)).events[g.events.size]'hi = e' := by
      simp [hevEq]
    rw [hget]
    rfl

private def TappedStepOk (g g0 g1 : Game) (o : GameObject)
    (hlay0 : SameObjLayout g g0) : Prop :=
  ∃ hlay1 : SameObjLayout g0 g1,
    g1.events = g0.events ∧
    g1.currentBatch = g0.currentBatch ∧
    (∀ (idx : Nat) (hidx : g.findObjectIdx? o.id = some idx),
      (g1.objects[idx]'(hlay1.size ▸ hlay0.size ▸ g.findObjectIdx?_lt o.id idx hidx)).status.tapped =
        true) ∧
    (∀ (k : Nat) (hk : k < g0.objects.size), g0.objects[k].id ≠ o.id →
      (g1.objects[k]'(hlay1.size ▸ hk)).status.tapped = g0.objects[k].status.tapped) ∧
    (∀ (k : Nat) (hk : k < g0.objects.size), g0.objects[k].status.tapped = true →
      (g1.objects[k]'(hlay1.size ▸ hk)).status.tapped = true)

private theorem record_tapped_openBatch_props (g : Game) (o : GameObject) (during : Bool)
    (bid : BatchId) (bc? : Option EventCause) (hbatch : g.currentBatch = some (bid, bc?))
    (actor : Option PlayerId := none) :
    let e := GameEvent.tapped g.turnNumber (g.snapshot o) true during
      (cause := .turnBased .declareAttackers) (actor := actor)
    ∃ hlay : SameObjLayout g (g.record e),
      EventsPrefix g (g.record e) ∧
      (g.record e).currentBatch = some (bid, bc?) ∧
      (g.record e).events.size = g.events.size + 1 ∧
      (∀ (hi : g.events.size < (g.record e).events.size),
        (g.record e).events[g.events.size]'hi =
          GameEvent.rules g.turnNumber (.permanent (.tapped (g.snapshot o) during actor))
            (.turnBased .declareAttackers) (some bid)) ∧
      (∀ (idx : Nat) (hidx : g.findObjectIdx? o.id = some idx),
        ((g.record e).objects[idx]'(hlay.size ▸ g.findObjectIdx?_lt o.id idx hidx)).status.tapped =
          true) ∧
      (∀ (k : Nat) (hk : k < g.objects.size), g.objects[k].id ≠ o.id →
        ((g.record e).objects[k]'(hlay.size ▸ hk)).status.tapped = g.objects[k].status.tapped) ∧
      (∀ (k : Nat) (hk : k < g.objects.size), g.objects[k].status.tapped = true →
        ((g.record e).objects[k]'(hlay.size ▸ hk)).status.tapped = true) := by
  intro e
  let e' : GameEvent := GameEvent.rules g.turnNumber (.permanent (.tapped (g.snapshot o) during actor))
    (.turnBased .declareAttackers) (some bid)
  let g0 : Game :=
    { g.pushEvent e' with
      nextBatchId := max g.nextBatchId (bid.raw + 1)
      currentBatch := some (bid, bc?) }
  have hrec : g.record e = g0.applyChange e'.change (some g.events.size) := by
    unfold record applyEvent
    change (match g.currentBatch with
      | some (batchId, _) => (g.applySingleRulesEventInBatch batchId e).1
      | none => _) = _
    rw [hbatch]
    unfold applySingleRulesEventInBatch
    dsimp only [e, e', g0, GameEvent.tapped]
    rw [hbatch]
    dsimp only [resolveCauseInBatch, resolveOneShotCause, pushEvent_currentBatch]
    rw [hbatch]
    rfl
  rw [hrec]
  have hlay0 : SameObjLayout g g0 := by
    have h := pushEvent_sameObjLayout g e'
    exact ⟨h.size, h.idAt, h.objCount, h.objSlots, h.objOverflow⟩
  have hpre0 : EventsPrefix g g0 := by
    have h := pushEvent_eventsPrefix g e'
    exact ⟨h.le, h.getEq⟩
  have hevs0 : g0.events = g.events.push e' := rfl
  have hcb0 : g0.currentBatch = some (bid, bc?) := rfl
  let g1 : Game :=
    g0.applyRulesEvent (.permanent (.tapped (g.snapshot o) during actor)) (some g.events.size)
  have hsnapId : (g.snapshot o).id = some o.id := rfl
  have hfind0 : findEventObjectIdx? g0 (g.snapshot o).id = g.findObjectIdx? o.id := by
    unfold findEventObjectIdx?
    rw [hsnapId]
    exact (hlay0.findObjectIdx?_eq o.id).symm
  have hg1_props : TappedStepOk g g0 g1 o hlay0 := by
    dsimp only [g1]
    unfold applyRulesEvent applyPermanentEvent applyPermanentTapPhaseEvent
    dsimp only
    split
    · rename_i i h
      have hi : i < g0.objects.size := g0.option_bind_findObjectIdx?_lt (g.snapshot o).id i h
      refine ⟨setObjectAt_sameObjLayout g0 i
        { g0.objects[i] with status := { g0.objects[i].status with tapped := true } } hi rfl rfl,
        rfl, rfl, ?_, ?_, ?_⟩
      · intro idx hidx
        have hEq : i = idx := Option.some.inj (h.symm.trans (hfind0.trans hidx))
        subst hEq
        simp [setObjectAt]
      · intro k hk hne
        have hid_i : g0.objects[i].id = o.id := by
          have hf0 : g0.findObjectIdx? o.id = some i := by
            unfold findEventObjectIdx? at h
            rw [hsnapId] at h
            exact h
          exact g0.findObjectIdx?_get_id o.id i hf0
        have hik : i ≠ k := fun heq => hne (heq ▸ hid_i)
        simp only [setObjectAt]
        rw [Array.getElem_set_ne hi _ hik]
      · intro k hk hkt
        simp only [setObjectAt]
        by_cases hik : i = k
        · subst hik; simp
        · rw [Array.getElem_set_ne hi _ hik]; exact hkt
    · rename_i h
      refine ⟨SameObjLayout.refl g0, rfl, rfl, ?_, fun _ _ _ => rfl, fun _ _ hkt => hkt⟩
      intro idx hidx
      have hcontra : none = some idx := h.symm.trans (hfind0.trans hidx)
      cases hcontra
  obtain ⟨hlay1, hev1, hcb1, htapTarget1, htapOther1, htapMono1⟩ := hg1_props
  obtain ⟨hlay2, hev2, hcb2, htap2⟩ := applyChange_tail_props g0 e'.change (some g.events.size)
  have hlay : SameObjLayout g (g0.applyChange e'.change (some g.events.size)) :=
    (hlay0.trans hlay1).trans hlay2
  have hevEq : (g0.applyChange e'.change (some g.events.size)).events = g.events.push e' :=
    (hev2.trans hev1).trans hevs0
  refine ⟨hlay, EventsPrefix.trans hpre0 (EventsPrefix.of_events_eq (hev2.trans hev1)),
    (hcb2.trans hcb1).trans hcb0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hevEq, Array.size_push]
  · intro hi
    simp [hevEq, e']
  · intro idx hidx
    exact (htap2 idx ((hlay0.trans hlay1).size ▸ g.findObjectIdx?_lt o.id idx hidx)).trans
      (htapTarget1 idx hidx)
  · intro k hk hne
    have hne0 : (g0.objects[k]'(hlay0.size ▸ hk)).id ≠ o.id := by
      rw [← hlay0.idAt k hk]; exact hne
    exact (htap2 k ((hlay0.trans hlay1).size ▸ hk)).trans
      (htapOther1 k (hlay0.size ▸ hk) hne0)
  · intro k hk hkt
    exact (htap2 k ((hlay0.trans hlay1).size ▸ hk)).trans
      (htapMono1 k (hlay0.size ▸ hk) hkt)

/-! ### 1. CR 702.20b / CR 508.1f — Declare-Attackers Tapping Predicate (`Game.attackerTapsOnDeclare`) -/

/-- CR 702.20b / 508.1f: A creature with vigilance does not tap when declared as an attacker. -/
theorem attackerTapsOnDeclare_false_of_hasVigilance (g : Game) (o : GameObject)
    (hv : g.hasVigilance o = true) :
    g.attackerTapsOnDeclare o = false := by
  unfold attackerTapsOnDeclare
  simp [hv]

/-- CR 508.1f / 702.20b: A creature without vigilance taps when declared as an attacker. -/
theorem attackerTapsOnDeclare_true_of_not_hasVigilance (g : Game) (o : GameObject)
    (hno : g.hasVigilance o = false) :
    g.attackerTapsOnDeclare o = true := by
  unfold attackerTapsOnDeclare
  simp [hno]

/-- CR 702.20b / 508.1f: Exact characterization of `Game.attackerTapsOnDeclare`: declaring `o`
as an attacker taps it if and only if `o` does not have vigilance. -/
theorem attackerTapsOnDeclare_iff (g : Game) (o : GameObject) :
    g.attackerTapsOnDeclare o = true ↔ g.hasVigilance o = false := by
  unfold attackerTapsOnDeclare
  cases g.hasVigilance o <;> simp

/-- CR 702.20b / 508.1f: `Game.attackerTapsOnDeclare g o = false` if and only if
`g.hasVigilance o = true`. -/
theorem attackerTapsOnDeclare_false_iff (g : Game) (o : GameObject) :
    g.attackerTapsOnDeclare o = false ↔ g.hasVigilance o = true := by
  unfold attackerTapsOnDeclare
  cases g.hasVigilance o <;> simp

/-! ### 2. CR 508.1f / CR 603.2e — Single-Object Tapping (`Game.becomeTapped`) -/

private theorem becomeTapped_openBatch_props (g : Game) (o : GameObject)
    (bid : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (bid, bc?))
    (huntapped : o.status.tapped = false) :
    let g' := g.becomeTapped o (cause := some (.turnBased .declareAttackers))
    ∃ hlay : SameObjLayout g g',
      EventsPrefix g g' ∧
      g'.currentBatch = some (bid, bc?) ∧
      (∀ (idx : Nat) (hidx : g.findObjectIdx? o.id = some idx),
        (g'.objects[idx]'(hlay.size ▸ g.findObjectIdx?_lt o.id idx hidx)).status.tapped = true) ∧
      (∀ (k : Nat) (hk : k < g.objects.size), g.objects[k].id ≠ o.id →
        (g'.objects[k]'(hlay.size ▸ hk)).status.tapped = g.objects[k].status.tapped) ∧
      (∀ (k : Nat) (hk : k < g.objects.size), g.objects[k].status.tapped = true →
        (g'.objects[k]'(hlay.size ▸ hk)).status.tapped = true) ∧
      (∃ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i ∧
        isDeclareAttackersTapEventFor o.id g'.events[i] = true) ∧
      (∀ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i →
        ∀ otherId, otherId ≠ o.id → isTappedEventFor otherId g'.events[i] = false) := by
  intro g'
  have hbt : g' =
      (g.record (GameEvent.tapped g.turnNumber (g.snapshot o) true
          ((g.controllerOf o).any g.isOnActiveTeam)
          (cause := .turnBased .declareAttackers) (actor := g.controllerOf o))).logMsg s!"{g.name o} becomes tapped" := by
    dsimp only [g']
    unfold becomeTapped
    simp only [huntapped, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hbt]
  obtain ⟨hlay1, hpre1, hcb1, hsz1, hget1, htapTarget1, htapOther1, htapMono1⟩ :=
    record_tapped_openBatch_props g o ((g.controllerOf o).any g.isOnActiveTeam) bid bc? hbatch (actor := g.controllerOf o)
  obtain ⟨hlay2, hpre2, hcb2, htap2, hnoTap2⟩ :=
    logMsg_props _ s!"{g.name o} becomes tapped"
  refine ⟨hlay1.trans hlay2, hpre1.trans hpre2, hcb2.trans hcb1, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx hidx
    exact (htap2 idx (hlay1.size ▸ g.findObjectIdx?_lt o.id idx hidx)).trans
      (htapTarget1 idx hidx)
  · intro k hk hne
    exact (htap2 k (hlay1.size ▸ hk)).trans (htapOther1 k hk hne)
  · intro k hk hkt
    exact (htap2 k (hlay1.size ▸ hk)).trans (htapMono1 k hk hkt)
  · have hlt1 : g.events.size <
        (g.record (GameEvent.tapped g.turnNumber (g.snapshot o) true
          ((g.controllerOf o).any g.isOnActiveTeam)
          (cause := .turnBased .declareAttackers) (actor := g.controllerOf o))).events.size := by omega
    have hlt2 : g.events.size < _ := Nat.lt_of_lt_of_le hlt1 hpre2.le
    refine ⟨g.events.size, hlt2, Nat.le_refl _, ?_⟩
    rw [hpre2.getEq g.events.size hlt1, hget1 hlt1]
    change ((g.snapshot o).id == some o.id) = true
    exact (option_objectId_beq_some_iff_vig o.id o.id).mpr rfl
  · intro i hi hge otherId hne
    by_cases hlt1 : i <
        (g.record (GameEvent.tapped g.turnNumber (g.snapshot o) true
          ((g.controllerOf o).any g.isOnActiveTeam)
          (cause := .turnBased .declareAttackers) (actor := g.controllerOf o))).events.size
    · have hieq : i = g.events.size := by omega
      subst hieq
      rw [hpre2.getEq g.events.size hlt1, hget1 hlt1]
      change ((g.snapshot o).id == some otherId) = false
      exact Bool.eq_false_iff.mpr fun hbeq =>
        hne ((option_objectId_beq_some_iff_vig o.id otherId).mp hbeq).symm
    · exact hnoTap2 i hi (Nat.le_of_not_lt hlt1) otherId

/-- CR 508.1f: Inside an open declare-attackers batch, `Game.becomeTapped` on an untapped
object `o` sets `o.status.tapped = true`. -/
theorem becomeTapped_tapped_of_untapped (g : Game) (o : GameObject)
    (bid : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (bid, bc?))
    (hfind : g.findObject? o.id = some o)
    (huntapped : o.status.tapped = false) :
    let g' := g.becomeTapped o (cause := some (.turnBased .declareAttackers))
    (g'.findObject? o.id).map (·.status.tapped) = some true := by
  intro g'
  obtain ⟨hlay, _, _, htapTarget, _, _, _, _⟩ :=
    becomeTapped_openBatch_props g o bid bc? hbatch huntapped
  unfold findObject? at hfind ⊢
  rw [← hlay.findObjectIdx?_eq o.id]
  cases hidx : g.findObjectIdx? o.id with
  | none => simp [hidx] at hfind
  | some idx =>
    have hlt' : idx < g'.objects.size := hlay.size ▸ g.findObjectIdx?_lt o.id idx hidx
    simp only [Array.getElem?_eq_getElem hlt', Option.map_some, Option.some.injEq]
    exact htapTarget idx hidx

/-- CR 508.1f: Inside an open declare-attackers batch, `Game.becomeTapped` on an untapped
object `o` records a turn-based `.turnBased .declareAttackers` tap event for `o.id`
(tapping an attacker is a turn-based action, not a `.costPayment`). -/
theorem becomeTapped_records_declareAttackers_tap_event (g : Game) (o : GameObject)
    (bid : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (bid, bc?))
    (huntapped : o.status.tapped = false) :
    let g' := g.becomeTapped o (cause := some (.turnBased .declareAttackers))
    ∃ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i ∧
      isDeclareAttackersTapEventFor o.id g'.events[i] = true := by
  obtain ⟨_, _, _, _, _, _, hrec, _⟩ :=
    becomeTapped_openBatch_props g o bid bc? hbatch huntapped
  exact hrec

/-- CR 603.2e: `Game.becomeTapped` on an already-tapped object only logs a message and
emits zero `PermanentEvent.tapped` events for any object. -/
theorem becomeTapped_already_tapped_no_tap_event (g : Game) (o : GameObject)
    (cause : Option EventCause := none) (htap : o.status.tapped = true) :
    let g' := g.becomeTapped o cause
    (∀ id, (g'.findObject? id).map (·.status.tapped) = (g.findObject? id).map (·.status.tapped)) ∧
    (∀ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i →
      ∀ id, isTappedEventFor id g'.events[i] = false) := by
  intro g'
  have hbt : g' = g.logMsg s!"{g.name o} is already tapped" := by
    dsimp only [g']
    unfold becomeTapped
    simp [htap]
  rw [hbt]
  obtain ⟨hlay, _, _, htapEq, hnoTap⟩ := logMsg_props g s!"{g.name o} is already tapped"
  exact ⟨fun id => findObject?_tapped_eq_of_sameObjLayout_tapped hlay htapEq id, hnoTap⟩

/-! ### 3. CR 702.20b / CR 508.1f / CR 701.43 — Single Declared-Attacker Step (`Game.applyDeclaredAttackerStep`) -/

private theorem applyDeclaredAttackerStep_openBatch_props (gPreTap g g' : Game) (p : PlayerId)
    (id : ObjectId) (dest : PlayerId) (pw? : Option GameObject)
    (exertAttackers : Array ObjectId)
    (bid : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (bid, bc?))
    (hok : applyDeclaredAttackerStep gPreTap g p id dest pw? exertAttackers = .ok g') :
    ∃ (oPre o : GameObject) (hlay : SameObjLayout g g'),
      gPreTap.findObject? id = some oPre ∧
      g.findObject? id = some o ∧
      EventsPrefix g g' ∧
      g'.currentBatch = some (bid, bc?) ∧
      (∀ (k : Nat) (hk : k < g.objects.size), g.objects[k].id ≠ id →
        (g'.objects[k]'(hlay.size ▸ hk)).status.tapped = g.objects[k].status.tapped) ∧
      (∀ (k : Nat) (hk : k < g.objects.size), g.objects[k].status.tapped = true →
        (g'.objects[k]'(hlay.size ▸ hk)).status.tapped = true) ∧
      (∀ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i →
        ∀ otherId, otherId ≠ id → isTappedEventFor otherId g'.events[i] = false) ∧
      (gPreTap.hasVigilance oPre = true →
        (∀ (k : Nat) (hk : k < g.objects.size),
          (g'.objects[k]'(hlay.size ▸ hk)).status.tapped = g.objects[k].status.tapped) ∧
        (∀ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i →
          ∀ x, isTappedEventFor x g'.events[i] = false)) ∧
      (gPreTap.hasVigilance oPre = false → o.status.tapped = false →
        (∀ (idx : Nat) (hidx : g.findObjectIdx? id = some idx),
          (g'.objects[idx]'(hlay.size ▸ g.findObjectIdx?_lt id idx hidx)).status.tapped = true) ∧
        (∃ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i ∧
          isDeclareAttackersTapEventFor id g'.events[i] = true)) ∧
      (exertAttackers.contains id = true →
        ∃ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i ∧
          isDeclareAttackersExertEventFor id g'.events[i] = true) := by
  unfold applyDeclaredAttackerStep at hok
  cases hpreFind : gPreTap.findObject? id with
  | none => simp [hpreFind] at hok
  | some oPre =>
    cases hcurFind : g.findObject? id with
    | none => simp [hpreFind, hcurFind] at hok
    | some o =>
      have hoid : o.id = id := g.findObject?_get_id id o hcurFind
      simp only [hpreFind, hcurFind, bind, Except.bind, pure, Except.pure] at hok
      generalize hgTapDef :
        (if gPreTap.attackerTapsOnDeclare oPre = true then
          g.becomeTapped o (cause := some (.turnBased .declareAttackers))
         else g) = gTap at hok
      have htapPhase :
          ∃ hlayT : SameObjLayout g gTap,
            EventsPrefix g gTap ∧
            gTap.currentBatch = some (bid, bc?) ∧
            (∀ (k : Nat) (hk : k < g.objects.size), g.objects[k].id ≠ id →
              (gTap.objects[k]'(hlayT.size ▸ hk)).status.tapped = g.objects[k].status.tapped) ∧
            (∀ (k : Nat) (hk : k < g.objects.size), g.objects[k].status.tapped = true →
              (gTap.objects[k]'(hlayT.size ▸ hk)).status.tapped = true) ∧
            (∀ (i : Nat) (hi : i < gTap.events.size), g.events.size ≤ i →
              ∀ otherId, otherId ≠ id → isTappedEventFor otherId gTap.events[i] = false) ∧
            (gPreTap.hasVigilance oPre = true →
              (∀ (k : Nat) (hk : k < g.objects.size),
                (gTap.objects[k]'(hlayT.size ▸ hk)).status.tapped = g.objects[k].status.tapped) ∧
              (∀ (i : Nat) (hi : i < gTap.events.size), g.events.size ≤ i →
                ∀ x, isTappedEventFor x gTap.events[i] = false)) ∧
            (gPreTap.hasVigilance oPre = false → o.status.tapped = false →
              (∀ (idx : Nat) (hidx : g.findObjectIdx? id = some idx),
                (gTap.objects[idx]'(hlayT.size ▸ g.findObjectIdx?_lt id idx hidx)).status.tapped =
                  true) ∧
              (∃ (i : Nat) (hi : i < gTap.events.size), g.events.size ≤ i ∧
                isDeclareAttackersTapEventFor id gTap.events[i] = true)) := by
        rw [← hgTapDef]
        cases hv : gPreTap.hasVigilance oPre with
        | true =>
          have hnoTap : gPreTap.attackerTapsOnDeclare oPre = false :=
            attackerTapsOnDeclare_false_of_hasVigilance gPreTap oPre hv
          have hiteEq : (if gPreTap.attackerTapsOnDeclare oPre = true then
              g.becomeTapped o (cause := some (.turnBased .declareAttackers))
            else g) = g := by simp [hnoTap]
          rw [hiteEq]
          exact ⟨SameObjLayout.refl g, EventsPrefix.refl g, hbatch,
            fun _ _ _ => rfl,
            fun _ _ hkt => hkt,
            fun _ hi hge _ _ => by omega,
            fun _ => ⟨fun _ _ => rfl, fun _ hi hge _ => by omega⟩,
            fun hfalse => absurd hfalse Bool.noConfusion⟩
        | false =>
          have hdoTap : gPreTap.attackerTapsOnDeclare oPre = true :=
            attackerTapsOnDeclare_true_of_not_hasVigilance gPreTap oPre hv
          simp only [hdoTap, ↓reduceIte]
          cases hot : o.status.tapped with
          | true =>
            have hbt : g.becomeTapped o (cause := some (.turnBased .declareAttackers)) =
                g.logMsg s!"{g.name o} is already tapped" := by
              unfold becomeTapped; simp [hot]
            rw [hbt]
            obtain ⟨hlayL, hpreL, hcbL, htapL, hnoTapL⟩ :=
              logMsg_props g s!"{g.name o} is already tapped"
            exact ⟨hlayL, hpreL, hcbL.trans hbatch,
              fun k hk _ => htapL k hk,
              fun k hk hkt => (htapL k hk).trans hkt,
              fun i hi hge otherId _ => hnoTapL i hi hge otherId,
              fun htrue => absurd htrue Bool.noConfusion,
              fun _ hfalse => absurd hfalse Bool.noConfusion⟩
          | false =>
            obtain ⟨hlayB, hpreB, hcbB, htapTargetB, htapOtherB, htapMonoB, hrecB, hnoOtherB⟩ :=
              becomeTapped_openBatch_props g o bid bc? hbatch hot
            refine ⟨hlayB, hpreB, hcbB, ?_, htapMonoB, ?_,
              fun htrue => absurd htrue Bool.noConfusion, ?_⟩
            · intro k hk hne
              exact htapOtherB k hk (hoid ▸ hne)
            · intro i hi hge otherId hne
              exact hnoOtherB i hi hge otherId (hoid ▸ hne)
            · intro _ _
              refine ⟨?_, ?_⟩
              · intro idx hidx
                have hidx' : g.findObjectIdx? o.id = some idx := hoid.symm ▸ hidx
                exact htapTargetB idx hidx'
              · simpa [hoid] using hrecB
      obtain ⟨hlayT, hpreT, hcbT, hotherT, hmonoT, hnoOtherEvT, hvigT, hnoVigT⟩ := htapPhase
      have finishFromEx : ∀ (gEx : Game)
          (hlayE : SameObjLayout gTap gEx)
          (hpreE : EventsPrefix gTap gEx)
          (hcbE : gEx.currentBatch = some (bid, bc?))
          (htapE : ∀ (k : Nat) (hk : k < gTap.objects.size),
            (gEx.objects[k]'(hlayE.size ▸ hk)).status.tapped = gTap.objects[k].status.tapped)
          (hnoTapE : ∀ (i : Nat) (hi : i < gEx.events.size), gTap.events.size ≤ i →
            ∀ x, isTappedEventFor x gEx.events[i] = false)
          (hexEv : exertAttackers.contains id = true →
            ∃ (i : Nat) (hi : i < gEx.events.size), g.events.size ≤ i ∧
              isDeclareAttackersExertEventFor id gEx.events[i] = true)
          (hg'Eq : gEx.logMsg
            (match pw? with
             | some pw => s!"{gEx.playerName p} attacks {gEx.name pw} with {gEx.name o}"
             | none => s!"{gEx.playerName p} attacks {gEx.playerName dest} with {gEx.name o}") = g'),
          ∃ (oPre o : GameObject) (hlay : SameObjLayout g g'),
            gPreTap.findObject? id = some oPre ∧
            g.findObject? id = some o ∧
            EventsPrefix g g' ∧
            g'.currentBatch = some (bid, bc?) ∧
            (∀ (k : Nat) (hk : k < g.objects.size), g.objects[k].id ≠ id →
              (g'.objects[k]'(hlay.size ▸ hk)).status.tapped = g.objects[k].status.tapped) ∧
            (∀ (k : Nat) (hk : k < g.objects.size), g.objects[k].status.tapped = true →
              (g'.objects[k]'(hlay.size ▸ hk)).status.tapped = true) ∧
            (∀ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i →
              ∀ otherId, otherId ≠ id → isTappedEventFor otherId g'.events[i] = false) ∧
            (gPreTap.hasVigilance oPre = true →
              (∀ (k : Nat) (hk : k < g.objects.size),
                (g'.objects[k]'(hlay.size ▸ hk)).status.tapped = g.objects[k].status.tapped) ∧
              (∀ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i →
                ∀ x, isTappedEventFor x g'.events[i] = false)) ∧
            (gPreTap.hasVigilance oPre = false → o.status.tapped = false →
              (∀ (idx : Nat) (hidx : g.findObjectIdx? id = some idx),
                (g'.objects[idx]'(hlay.size ▸ g.findObjectIdx?_lt id idx hidx)).status.tapped = true) ∧
              (∃ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i ∧
                isDeclareAttackersTapEventFor id g'.events[i] = true)) ∧
            (exertAttackers.contains id = true →
              ∃ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i ∧
                isDeclareAttackersExertEventFor id g'.events[i] = true) := by
        intro gEx hlayE hpreE hcbE htapE hnoTapE hexEv hg'Eq
        subst hg'Eq
        let atkMsg :=
          match pw? with
          | some pw => s!"{gEx.playerName p} attacks {gEx.name pw} with {gEx.name o}"
          | none => s!"{gEx.playerName p} attacks {gEx.playerName dest} with {gEx.name o}"
        obtain ⟨hlayL, hpreL, hcbL, htapL, hnoTapL⟩ := logMsg_props gEx atkMsg
        have hlayEL : SameObjLayout gTap (gEx.logMsg atkMsg) := hlayE.trans hlayL
        have hpreEL : EventsPrefix gTap (gEx.logMsg atkMsg) := hpreE.trans hpreL
        have htapEL : ∀ (k : Nat) (hk : k < gTap.objects.size),
            ((gEx.logMsg atkMsg).objects[k]'(hlayEL.size ▸ hk)).status.tapped =
              gTap.objects[k].status.tapped :=
          fun k hk => (htapL k (hlayE.size ▸ hk)).trans (htapE k hk)
        have hnoTapEL : ∀ (i : Nat) (hi : i < (gEx.logMsg atkMsg).events.size),
            gTap.events.size ≤ i →
            ∀ x, isTappedEventFor x (gEx.logMsg atkMsg).events[i] = false := by
          intro i hi hge x
          by_cases hlt : i < gEx.events.size
          · rw [hpreL.getEq i hlt]
            exact hnoTapE i hlt hge x
          · exact hnoTapL i hi (Nat.le_of_not_lt hlt) x
        refine ⟨oPre, o, hlayT.trans hlayEL, hpreFind, hcurFind, hpreT.trans hpreEL,
          hcbL.trans hcbE, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro k hk hne
          exact (htapEL k (hlayT.size ▸ hk)).trans (hotherT k hk hne)
        · intro k hk hkt
          exact (htapEL k (hlayT.size ▸ hk)).trans (hmonoT k hk hkt)
        · intro i hi hge otherId hne
          by_cases hlt : i < gTap.events.size
          · rw [hpreEL.getEq i hlt]
            exact hnoOtherEvT i hlt hge otherId hne
          · exact hnoTapEL i hi (Nat.le_of_not_lt hlt) otherId
        · intro hv
          obtain ⟨htapV, hnoEvV⟩ := hvigT hv
          refine ⟨fun k hk => (htapEL k (hlayT.size ▸ hk)).trans (htapV k hk), ?_⟩
          intro i hi hge x
          by_cases hlt : i < gTap.events.size
          · rw [hpreEL.getEq i hlt]
            exact hnoEvV i hlt hge x
          · exact hnoTapEL i hi (Nat.le_of_not_lt hlt) x
        · intro hnoV huntap
          obtain ⟨htapNV, i, hi, hge, hisTap⟩ := hnoVigT hnoV huntap
          refine ⟨fun idx hidx =>
            (htapEL idx (hlayT.size ▸ g.findObjectIdx?_lt id idx hidx)).trans (htapNV idx hidx), ?_⟩
          refine ⟨i, Nat.lt_of_lt_of_le hi hpreEL.le, hge, ?_⟩
          rw [hpreEL.getEq i hi]
          exact hisTap
        · intro hex
          obtain ⟨i, hi, hge, hisEx⟩ := hexEv hex
          refine ⟨i, Nat.lt_of_lt_of_le hi hpreL.le, hge, ?_⟩
          rw [hpreL.getEq i hi]
          exact hisEx
      cases hex : exertAttackers.contains id with
      | false =>
        simp only [hex, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
        have hfin := finishFromEx gTap (SameObjLayout.refl gTap) (EventsPrefix.refl gTap) hcbT
          (fun _ _ => rfl) (fun _ hi hge _ => by omega)
          (fun htrue => absurd htrue (by simp [hex])) hok
        simpa [hpreFind, hcurFind, hex] using hfin
      | true =>
        simp only [hex, ↓reduceIte] at hok
        cases hnowFind : gTap.findObject? id with
        | none => simp [hnowFind] at hok
        | some oNow =>
          have hnowId : oNow.id = id := gTap.findObject?_get_id id oNow hnowFind
          simp only [hnowFind, Except.ok.injEq] at hok
          let gRec := gTap.record (GameEvent.exerted gTap.turnNumber (gTap.snapshot oNow) p
            (cause := .turnBased .declareAttackers))
          obtain ⟨hlayR, hpreR, hcbR, hszR, hgetR, htapR, hnoTapR⟩ :=
            record_exerted_openBatch_props gTap (gTap.snapshot oNow) p bid bc? hcbT
          obtain ⟨hlayELog, hpreELog, hcbELog, htapELog, hnoTapELog⟩ :=
            logMsg_props gRec s!"{gRec.playerName p} exerts {gRec.name oNow}"
          have hltR : gTap.events.size < gRec.events.size := by dsimp only [gRec]; omega
          have hfin := finishFromEx (gRec.logMsg s!"{gRec.playerName p} exerts {gRec.name oNow}")
            (hlayR.trans hlayELog) (hpreR.trans hpreELog) (hcbELog.trans hcbR)
            (fun k hk => (htapELog k (hlayR.size ▸ hk)).trans (htapR k hk))
            (fun i hi hge x => by
              by_cases hlt : i < gRec.events.size
              · rw [hpreELog.getEq i hlt]
                exact hnoTapR i hlt hge x
              · exact hnoTapELog i hi (Nat.le_of_not_lt hlt) x)
            (fun _ => by
              refine ⟨gTap.events.size, Nat.lt_of_lt_of_le hltR hpreELog.le, hpreT.le, ?_⟩
              rw [hpreELog.getEq gTap.events.size hltR, hgetR hltR]
              change ((gTap.snapshot oNow).id == some id) = true
              exact (option_objectId_beq_some_iff_vig oNow.id id).mpr hnowId)
            hok
          simpa [hpreFind, hcurFind, hex] using hfin

/-- CR 702.20b / 508.1f / 603.2e: In a single declared-attacker step, if `id` has vigilance in
the pre-tap state `gPreTap`, declaring `id` as an attacker (against a player or planeswalker,
exerted or not) leaves `status.tapped` unchanged on every object and appends zero
`PermanentEvent.tapped` events for any object. -/
theorem applyDeclaredAttackerStep_vigilance_preserves_tapped
    (gPreTap g g' : Game) (p : PlayerId) (id : ObjectId) (dest : PlayerId)
    (pw? : Option GameObject) (exertAttackers : Array ObjectId)
    (bid : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (bid, bc?))
    (oPre : GameObject) (hpre : gPreTap.findObject? id = some oPre)
    (hv : gPreTap.hasVigilance oPre = true)
    (hok : applyDeclaredAttackerStep gPreTap g p id dest pw? exertAttackers = .ok g') :
    (∀ x, (g'.findObject? x).map (·.status.tapped) = (g.findObject? x).map (·.status.tapped)) ∧
    (∀ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i →
      ∀ x, isTappedEventFor x g'.events[i] = false) := by
  obtain ⟨oPre', _, hlay, hpre', _, _, _, _, _, _, hvig, _, _⟩ :=
    applyDeclaredAttackerStep_openBatch_props gPreTap g g' p id dest pw? exertAttackers
      bid bc? hbatch hok
  have heq : oPre' = oPre := Option.some.inj (hpre'.symm.trans hpre)
  subst heq
  obtain ⟨htapAll, hnoTapAll⟩ := hvig hv
  exact ⟨fun x => findObject?_tapped_eq_of_sameObjLayout_tapped hlay htapAll x, hnoTapAll⟩

/-- CR 701.43 / 702.20b: Exerting a vigilant attacker in `applyDeclaredAttackerStep` still
records a `PermanentEvent.exerted` event for `id` while keeping `id` untapped and emitting zero
`PermanentEvent.tapped` events. -/
theorem applyDeclaredAttackerStep_vigilance_exert_records_exerted_without_tapping
    (gPreTap g g' : Game) (p : PlayerId) (id : ObjectId) (dest : PlayerId)
    (pw? : Option GameObject) (exertAttackers : Array ObjectId)
    (bid : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (bid, bc?))
    (oPre : GameObject) (hpre : gPreTap.findObject? id = some oPre)
    (hv : gPreTap.hasVigilance oPre = true)
    (hex : exertAttackers.contains id = true)
    (hok : applyDeclaredAttackerStep gPreTap g p id dest pw? exertAttackers = .ok g') :
    (∀ x, (g'.findObject? x).map (·.status.tapped) = (g.findObject? x).map (·.status.tapped)) ∧
    (∀ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i →
      ∀ x, isTappedEventFor x g'.events[i] = false) ∧
    (∃ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i ∧
      isDeclareAttackersExertEventFor id g'.events[i] = true) := by
  obtain ⟨oPre', _, hlay, hpre', _, _, _, _, _, _, hvig, _, hexEv⟩ :=
    applyDeclaredAttackerStep_openBatch_props gPreTap g g' p id dest pw? exertAttackers
      bid bc? hbatch hok
  have heq : oPre' = oPre := Option.some.inj (hpre'.symm.trans hpre)
  subst heq
  obtain ⟨htapAll, hnoTapAll⟩ := hvig hv
  exact ⟨fun x => findObject?_tapped_eq_of_sameObjLayout_tapped hlay htapAll x,
    hnoTapAll, hexEv hex⟩

/-- CR 508.1f / 702.20b (converse): In a single declared-attacker step, if `id` lacks vigilance
in `gPreTap` and is currently untapped, declaring `id` as an attacker sets `status.tapped = true`
and records a turn-based `.turnBased .declareAttackers` `PermanentEvent.tapped` event for `id`. -/
theorem applyDeclaredAttackerStep_no_vigilance_taps
    (gPreTap g g' : Game) (p : PlayerId) (id : ObjectId) (dest : PlayerId)
    (pw? : Option GameObject) (exertAttackers : Array ObjectId)
    (bid : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (bid, bc?))
    (oPre o : GameObject) (hpre : gPreTap.findObject? id = some oPre)
    (hcur : g.findObject? id = some o)
    (hnoV : gPreTap.hasVigilance oPre = false)
    (huntapped : o.status.tapped = false)
    (hok : applyDeclaredAttackerStep gPreTap g p id dest pw? exertAttackers = .ok g') :
    (g'.findObject? id).map (·.status.tapped) = some true ∧
    (∃ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i ∧
      isDeclareAttackersTapEventFor id g'.events[i] = true) := by
  obtain ⟨oPre', o', hlay, hpre', hcur', _, _, _, _, _, _, hnoVig, _⟩ :=
    applyDeclaredAttackerStep_openBatch_props gPreTap g g' p id dest pw? exertAttackers
      bid bc? hbatch hok
  have heqPre : oPre' = oPre := Option.some.inj (hpre'.symm.trans hpre)
  have heqCur : o' = o := Option.some.inj (hcur'.symm.trans hcur)
  subst heqPre; subst heqCur
  obtain ⟨htapId, hrecTap⟩ := hnoVig hnoV huntapped
  refine ⟨?_, hrecTap⟩
  unfold findObject? at hcur ⊢
  rw [← hlay.findObjectIdx?_eq id]
  cases hidx : g.findObjectIdx? id with
  | none => simp [hidx] at hcur
  | some idx =>
    have hlt' : idx < g'.objects.size := hlay.size ▸ g.findObjectIdx?_lt id idx hidx
    simp only [Array.getElem?_eq_getElem hlt', Option.map_some, Option.some.injEq]
    exact htapId idx hidx

/-! ### 4. CR 702.20b / CR 508.1f — Full Multi-Attacker Batch (`Game.applyDeclaredAttackerSteps`) -/

private theorem foldlM_declaredAttackerSteps_props (gPreTap : Game) (p : PlayerId)
    (exertAttackers : Array ObjectId) (bid : BatchId) (bc? : Option EventCause)
    (xs : List (ObjectId × PlayerId × Option GameObject)) :
    ∀ (g g' : Game),
      g.currentBatch = some (bid, bc?) →
      xs.foldlM (fun acc (id, dest, pw?) =>
        applyDeclaredAttackerStep gPreTap acc p id dest pw? exertAttackers) g = .ok g' →
      ∃ hlay : SameObjLayout g g',
        EventsPrefix g g' ∧
        g'.currentBatch = some (bid, bc?) ∧
        (∀ (k : Nat) (hk : k < g.objects.size), g.objects[k].status.tapped = true →
          (g'.objects[k]'(hlay.size ▸ hk)).status.tapped = true) ∧
        (∀ (k : Nat) (hk : k < g.objects.size),
          (∀ step ∈ xs, step.1 ≠ g.objects[k].id) →
          (g'.objects[k]'(hlay.size ▸ hk)).status.tapped = g.objects[k].status.tapped) ∧
        (∀ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i →
          ∀ x, (∀ step ∈ xs, step.1 ≠ x) → isTappedEventFor x g'.events[i] = false) ∧
        (∀ (targetId : ObjectId) (oPre : GameObject),
          gPreTap.findObject? targetId = some oPre →
          gPreTap.hasVigilance oPre = true →
          (∀ (k : Nat) (hk : k < g.objects.size), g.objects[k].id = targetId →
            (g'.objects[k]'(hlay.size ▸ hk)).status.tapped = g.objects[k].status.tapped) ∧
          (∀ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i →
            isTappedEventFor targetId g'.events[i] = false)) ∧
        (∀ (targetId : ObjectId) (dest : PlayerId) (pw? : Option GameObject)
            (oPre : GameObject),
          (targetId, dest, pw?) ∈ xs →
          gPreTap.findObject? targetId = some oPre →
          gPreTap.hasVigilance oPre = false →
          (∀ (idx : Nat) (hidx : g.findObjectIdx? targetId = some idx),
            (g.objects[idx]'(g.findObjectIdx?_lt targetId idx hidx)).status.tapped = false →
            (g'.objects[idx]'(hlay.size ▸ g.findObjectIdx?_lt targetId idx hidx)).status.tapped =
              true ∧
            (∃ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i ∧
              isDeclareAttackersTapEventFor targetId g'.events[i] = true))) ∧
        (∀ (targetId : ObjectId) (dest : PlayerId) (pw? : Option GameObject),
          (targetId, dest, pw?) ∈ xs →
          exertAttackers.contains targetId = true →
          ∃ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i ∧
            isDeclareAttackersExertEventFor targetId g'.events[i] = true) := by
  induction xs with
  | nil =>
    intro g g' hbatch hok
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hok
    subst hok
    exact ⟨SameObjLayout.refl g, EventsPrefix.refl g, hbatch,
      fun _ _ hkt => hkt,
      fun _ _ _ => rfl,
      fun _ hi hge _ _ => by omega,
      fun _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ hi hge => by omega⟩,
      fun _ _ _ _ hmem => absurd hmem List.not_mem_nil,
      fun _ _ _ hmem => absurd hmem List.not_mem_nil⟩
  | cons hd rest ih =>
    rcases hd with ⟨stepId, stepDest, stepPw?⟩
    intro g g' hbatch hok
    simp only [List.foldlM_cons, bind, Except.bind] at hok
    cases hstep : applyDeclaredAttackerStep gPreTap g p stepId stepDest stepPw? exertAttackers with
    | error err => simp [hstep] at hok
    | ok gMid =>
      simp only [hstep] at hok
      obtain ⟨oPreStep, oStep, hlay1, hpre1, hcur1, hpreEv1, hcb1, hother1, hmono1, hnoOther1,
        hvig1, hnoVig1, hex1⟩ :=
        applyDeclaredAttackerStep_openBatch_props gPreTap g gMid p stepId stepDest stepPw?
          exertAttackers bid bc? hbatch hstep
      obtain ⟨hlay2, hpreEv2, hcb2, hmono2, hother2, hnoOther2, hvig2, hnoVig2, hex2⟩ :=
        ih gMid g' hcb1 hok
      refine ⟨hlay1.trans hlay2, hpreEv1.trans hpreEv2, hcb2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      -- 1. Tapped monotonicity.
      · intro k hk hkt
        exact hmono2 k (hlay1.size ▸ hk) (hmono1 k hk hkt)
      -- 2. Non-attackers' `tapped` preserved.
      · intro k hk hnotMem
        have hneHead : g.objects[k].id ≠ stepId :=
          fun heq => hnotMem (stepId, stepDest, stepPw?) List.mem_cons_self heq.symm
        have hnotRest : ∀ step ∈ rest, step.1 ≠ (gMid.objects[k]'(hlay1.size ▸ hk)).id := by
          intro step hmem
          rw [← hlay1.idAt k hk]
          exact hnotMem step (List.mem_cons_of_mem _ hmem)
        exact (hother2 k (hlay1.size ▸ hk) hnotRest).trans (hother1 k hk hneHead)
      -- 3. Non-attackers emit zero tap events.
      · intro i hi hge x hnotMem
        by_cases hlt : i < gMid.events.size
        · rw [hpreEv2.getEq i hlt]
          have hneHead : x ≠ stepId :=
            fun heq => hnotMem (stepId, stepDest, stepPw?) List.mem_cons_self heq.symm
          exact hnoOther1 i hlt hge x hneHead
        · exact hnoOther2 i hi (Nat.le_of_not_lt hlt) x
            (fun step hmem => hnotMem step (List.mem_cons_of_mem _ hmem))
      -- 4. Vigilant attacker stays at its exact `tapped` status with zero tap events.
      · intro targetId oPre hpreT hvT
        obtain ⟨htap2, hnoEv2⟩ := hvig2 targetId oPre hpreT hvT
        constructor
        · intro k hk hidk
          have hidMid : (gMid.objects[k]'(hlay1.size ▸ hk)).id = targetId :=
            (hlay1.idAt k hk).symm.trans hidk
          have hstep2 := htap2 k (hlay1.size ▸ hk) hidMid
          by_cases hEqId : stepId = targetId
          · subst hEqId
            have heqO : oPreStep = oPre := Option.some.inj (hpre1.symm.trans hpreT)
            subst heqO
            exact hstep2.trans ((hvig1 hvT).1 k hk)
          · have hne : g.objects[k].id ≠ stepId := fun heq => hEqId (heq.symm.trans hidk)
            exact hstep2.trans (hother1 k hk hne)
        · intro i hi hge
          by_cases hlt : i < gMid.events.size
          · rw [hpreEv2.getEq i hlt]
            by_cases hEqId : stepId = targetId
            · subst hEqId
              have heqO : oPreStep = oPre := Option.some.inj (hpre1.symm.trans hpreT)
              subst heqO
              exact (hvig1 hvT).2 i hlt hge stepId
            · exact hnoOther1 i hlt hge targetId (Ne.symm hEqId)
          · exact hnoEv2 i hi (Nat.le_of_not_lt hlt)
      -- 5. Non-vigilant untapped attacker in `steps` becomes tapped and records a tap event.
      · intro targetId dest pw? oPre hmem hpreT hnoVT idx hidx huntap
        rcases List.mem_cons.mp hmem with hhead | htail
        · injection hhead with hIdEq _
          subst hIdEq
          have heqO : oPreStep = oPre := Option.some.inj (hpre1.symm.trans hpreT)
          subst heqO
          have hoStepEq : oStep = g.objects[idx]'(g.findObjectIdx?_lt targetId idx hidx) := by
            unfold findObject? at hcur1
            have hlt : idx < g.objects.size := g.findObjectIdx?_lt targetId idx hidx
            simp only [hidx, Array.getElem?_eq_getElem hlt, Option.some.injEq] at hcur1
            exact hcur1.symm
          have hoStepUntap : oStep.status.tapped = false := hoStepEq ▸ huntap
          obtain ⟨htapMid, i, hi, hge, hisTap⟩ := hnoVig1 hnoVT hoStepUntap
          refine ⟨hmono2 idx (hlay1.size ▸ g.findObjectIdx?_lt targetId idx hidx) (htapMid idx hidx),
            i, Nat.lt_of_lt_of_le hi hpreEv2.le, hge, ?_⟩
          rw [hpreEv2.getEq i hi]
          exact hisTap
        · have hidxMid : gMid.findObjectIdx? targetId = some idx :=
            (hlay1.findObjectIdx?_eq targetId).symm.trans hidx
          have hltIdx : idx < g.objects.size := g.findObjectIdx?_lt targetId idx hidx
          cases hmidTap : (gMid.objects[idx]'(hlay1.size ▸ hltIdx)).status.tapped with
          | false =>
            obtain ⟨htapEnd, i, hi, hge, hisTap⟩ :=
              hnoVig2 targetId dest pw? oPre htail hpreT hnoVT idx hidxMid hmidTap
            exact ⟨htapEnd, i, hi, Nat.le_trans hpreEv1.le hge, hisTap⟩
          | true =>
            have hEqId : stepId = targetId := by
              by_cases h : stepId = targetId
              · exact h
              · have hidIdx : (g.objects[idx]'hltIdx).id = targetId :=
                  g.findObjectIdx?_get_id targetId idx hidx
                have hneIdx : (g.objects[idx]'hltIdx).id ≠ stepId :=
                  fun heq => h (heq.symm.trans hidIdx)
                have hsame := hother1 idx hltIdx hneIdx
                rw [huntap] at hsame
                exact absurd (hmidTap.symm.trans hsame) Bool.noConfusion
            subst hEqId
            have heqO : oPreStep = oPre := Option.some.inj (hpre1.symm.trans hpreT)
            subst heqO
            have hoStepEq : oStep = g.objects[idx]'hltIdx := by
              unfold findObject? at hcur1
              simp only [hidx, Array.getElem?_eq_getElem hltIdx, Option.some.injEq] at hcur1
              exact hcur1.symm
            have hoStepUntap : oStep.status.tapped = false := hoStepEq ▸ huntap
            obtain ⟨htapMid, i, hi, hge, hisTap⟩ := hnoVig1 hnoVT hoStepUntap
            refine ⟨hmono2 idx (hlay1.size ▸ hltIdx) (htapMid idx hidx),
              i, Nat.lt_of_lt_of_le hi hpreEv2.le, hge, ?_⟩
            rw [hpreEv2.getEq i hi]
            exact hisTap
      -- 6. Exerted attackers record `PermanentEvent.exerted`.
      · intro targetId dest pw? hmem hex
        rcases List.mem_cons.mp hmem with hhead | htail
        · injection hhead with hIdEq _
          subst hIdEq
          obtain ⟨i, hi, hge, hisEx⟩ := hex1 hex
          refine ⟨i, Nat.lt_of_lt_of_le hi hpreEv2.le, hge, ?_⟩
          rw [hpreEv2.getEq i hi]
          exact hisEx
        · obtain ⟨i, hi, hge, hisEx⟩ := hex2 targetId dest pw? htail hex
          exact ⟨i, hi, Nat.le_trans hpreEv1.le hge, hisEx⟩

/-- CR 702.20b / 508.1f / 603.2e: Across any multi-attacker declaration batch
`applyDeclaredAttackerSteps gPreTap g p steps exertAttackers = .ok g'`, every creature
`targetId` that has vigilance in the shared pre-tap snapshot `gPreTap` preserves its exact
`status.tapped` value and produces zero `PermanentEvent.tapped` events — even when declared
alongside non-vigilant attackers that tap, when attacking a planeswalker, or when exerted. -/
theorem applyDeclaredAttackerSteps_vigilance_preserves_tapped
    (gPreTap g g' : Game) (p : PlayerId)
    (steps : Array (ObjectId × PlayerId × Option GameObject))
    (exertAttackers : Array ObjectId)
    (bid : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (bid, bc?))
    (targetId : ObjectId) (oPre : GameObject)
    (hpre : gPreTap.findObject? targetId = some oPre)
    (hv : gPreTap.hasVigilance oPre = true)
    (hok : applyDeclaredAttackerSteps gPreTap g p steps exertAttackers = .ok g') :
    (g'.findObject? targetId).map (·.status.tapped) =
      (g.findObject? targetId).map (·.status.tapped) ∧
    (∀ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i →
      isTappedEventFor targetId g'.events[i] = false) := by
  unfold applyDeclaredAttackerSteps at hok
  rw [← Array.foldlM_toList] at hok
  obtain ⟨hlay, _, _, _, _, _, hvig, _, _⟩ :=
    foldlM_declaredAttackerSteps_props gPreTap p exertAttackers bid bc? steps.toList g g' hbatch hok
  obtain ⟨htap, hnoEv⟩ := hvig targetId oPre hpre hv
  exact ⟨findObject?_tapped_eq_of_sameObjLayout_id hlay targetId htap, hnoEv⟩

/-- CR 702.20b / 508.1f: Corollary for an untapped vigilant creature `targetId`: after
`applyDeclaredAttackerSteps` succeeds across any attacker batch `steps`, `targetId` remains
present and untapped (`status.tapped = false`). -/
theorem applyDeclaredAttackerSteps_vigilance_stays_untapped
    (gPreTap g g' : Game) (p : PlayerId)
    (steps : Array (ObjectId × PlayerId × Option GameObject))
    (exertAttackers : Array ObjectId)
    (bid : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (bid, bc?))
    (targetId : ObjectId) (oPre o : GameObject)
    (hpre : gPreTap.findObject? targetId = some oPre)
    (hcur : g.findObject? targetId = some o)
    (hv : gPreTap.hasVigilance oPre = true)
    (huntapped : o.status.tapped = false)
    (hok : applyDeclaredAttackerSteps gPreTap g p steps exertAttackers = .ok g') :
    (g'.findObject? targetId).map (·.status.tapped) = some false := by
  have h := (applyDeclaredAttackerSteps_vigilance_preserves_tapped
    gPreTap g g' p steps exertAttackers bid bc? hbatch targetId oPre hpre hv hok).1
  simpa [hcur, huntapped] using h

/-- CR 508.1f / 702.20b: Non-attacking objects (not present in `steps`) keep their exact
`status.tapped` value and receive zero `PermanentEvent.tapped` events during
`applyDeclaredAttackerSteps`. -/
theorem applyDeclaredAttackerSteps_non_attacker_unchanged
    (gPreTap g g' : Game) (p : PlayerId)
    (steps : Array (ObjectId × PlayerId × Option GameObject))
    (exertAttackers : Array ObjectId)
    (bid : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (bid, bc?))
    (otherId : ObjectId)
    (hnotAtk : ∀ step ∈ steps, step.1 ≠ otherId)
    (hok : applyDeclaredAttackerSteps gPreTap g p steps exertAttackers = .ok g') :
    (g'.findObject? otherId).map (·.status.tapped) =
      (g.findObject? otherId).map (·.status.tapped) ∧
    (∀ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i →
      isTappedEventFor otherId g'.events[i] = false) := by
  unfold applyDeclaredAttackerSteps at hok
  rw [← Array.foldlM_toList] at hok
  obtain ⟨hlay, _, _, _, hother, hnoOther, _, _, _⟩ :=
    foldlM_declaredAttackerSteps_props gPreTap p exertAttackers bid bc? steps.toList g g' hbatch hok
  have hnotList : ∀ step ∈ steps.toList, step.1 ≠ otherId :=
    fun step hmem => hnotAtk step (Array.mem_toList_iff.mp hmem)
  refine ⟨findObject?_tapped_eq_of_sameObjLayout_id hlay otherId ?_, ?_⟩
  · intro k hk hidk
    exact hother k hk (fun step hmem => hidk.symm ▸ hnotList step hmem)
  · intro i hi hge
    exact hnoOther i hi hge otherId hnotList

/-- CR 508.1f / 702.20b (converse): Across any multi-attacker batch `steps`, any untapped
declared attacker `(targetId, dest, pw?) ∈ steps` that lacks vigilance in `gPreTap` becomes
tapped (`status.tapped = true`) and records a turn-based `.turnBased .declareAttackers`
`PermanentEvent.tapped` event. -/
theorem applyDeclaredAttackerSteps_no_vigilance_taps
    (gPreTap g g' : Game) (p : PlayerId)
    (steps : Array (ObjectId × PlayerId × Option GameObject))
    (exertAttackers : Array ObjectId)
    (bid : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (bid, bc?))
    (targetId : ObjectId) (dest : PlayerId) (pw? : Option GameObject)
    (hmem : (targetId, dest, pw?) ∈ steps)
    (oPre o : GameObject)
    (hpre : gPreTap.findObject? targetId = some oPre)
    (hcur : g.findObject? targetId = some o)
    (hnoV : gPreTap.hasVigilance oPre = false)
    (huntapped : o.status.tapped = false)
    (hok : applyDeclaredAttackerSteps gPreTap g p steps exertAttackers = .ok g') :
    (g'.findObject? targetId).map (·.status.tapped) = some true ∧
    (∃ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i ∧
      isDeclareAttackersTapEventFor targetId g'.events[i] = true) := by
  unfold applyDeclaredAttackerSteps at hok
  rw [← Array.foldlM_toList] at hok
  obtain ⟨hlay, _, _, _, _, _, _, hnoVig, _⟩ :=
    foldlM_declaredAttackerSteps_props gPreTap p exertAttackers bid bc? steps.toList g g' hbatch hok
  unfold findObject? at hcur ⊢
  rw [← hlay.findObjectIdx?_eq targetId]
  cases hidx : g.findObjectIdx? targetId with
  | none => simp [hidx] at hcur
  | some idx =>
    have hlt : idx < g.objects.size := g.findObjectIdx?_lt targetId idx hidx
    have hlt' : idx < g'.objects.size := hlay.size ▸ hlt
    simp only [hidx, Array.getElem?_eq_getElem hlt, Option.some.injEq] at hcur
    have huntapIdx : g.objects[idx].status.tapped = false := hcur ▸ huntapped
    obtain ⟨htapEnd, hrecTap⟩ :=
      hnoVig targetId dest pw? oPre (Array.mem_toList_iff.mpr hmem) hpre hnoV idx hidx huntapIdx
    simp only [Array.getElem?_eq_getElem hlt', Option.map_some, Option.some.injEq]
    exact ⟨htapEnd, hrecTap⟩

/-- CR 701.43 / 702.20b: Across any multi-attacker batch `steps`, exerting a vigilant declared
attacker `(targetId, dest, pw?) ∈ steps` records a `PermanentEvent.exerted` event for `targetId`
while keeping `targetId` untapped and emitting zero `PermanentEvent.tapped` events for it. -/
theorem applyDeclaredAttackerSteps_vigilance_exert_records_exerted_without_tapping
    (gPreTap g g' : Game) (p : PlayerId)
    (steps : Array (ObjectId × PlayerId × Option GameObject))
    (exertAttackers : Array ObjectId)
    (bid : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (bid, bc?))
    (targetId : ObjectId) (dest : PlayerId) (pw? : Option GameObject)
    (hmem : (targetId, dest, pw?) ∈ steps)
    (oPre o : GameObject)
    (hpre : gPreTap.findObject? targetId = some oPre)
    (hcur : g.findObject? targetId = some o)
    (hv : gPreTap.hasVigilance oPre = true)
    (huntapped : o.status.tapped = false)
    (hex : exertAttackers.contains targetId = true)
    (hok : applyDeclaredAttackerSteps gPreTap g p steps exertAttackers = .ok g') :
    (g'.findObject? targetId).map (·.status.tapped) = some false ∧
    (∀ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i →
      isTappedEventFor targetId g'.events[i] = false) ∧
    (∃ (i : Nat) (hi : i < g'.events.size), g.events.size ≤ i ∧
      isDeclareAttackersExertEventFor targetId g'.events[i] = true) := by
  unfold applyDeclaredAttackerSteps at hok
  rw [← Array.foldlM_toList] at hok
  obtain ⟨hlay, _, _, _, _, _, hvig, _, hexEv⟩ :=
    foldlM_declaredAttackerSteps_props gPreTap p exertAttackers bid bc? steps.toList g g' hbatch hok
  obtain ⟨htap, hnoEv⟩ := hvig targetId oPre hpre hv
  have hstay := findObject?_tapped_eq_of_sameObjLayout_id hlay targetId htap
  refine ⟨by simpa [hcur, huntapped] using hstay, hnoEv,
    hexEv targetId dest pw? (Array.mem_toList_iff.mpr hmem) hex⟩

/-! ### 5. Scoped Combat & Zone-Entry Tapped-Status Boundaries -/

private def PreservesTapped (g g' : Game) : Prop :=
  ∃ hlay : SameObjLayout g g',
    ∀ (k : Nat) (hk : k < g.objects.size),
      (g'.objects[k]'(hlay.size ▸ hk)).status.tapped = g.objects[k].status.tapped

private theorem PreservesTappedAndEvents.toPreservesTapped {g g' : Game}
    (h : PreservesTappedAndEvents g g') : PreservesTapped g g' := by
  obtain ⟨hl, _, _, htap⟩ := h
  exact ⟨hl, htap⟩

/-- CR 508.1k: Applying `CombatEvent.attackersDeclared` updates only `attackingTarget` and
preserves `status.tapped` on every object in `g`. -/
theorem applyCombatEvent_attackersDeclared_preserves_tapped (g : Game) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (id : ObjectId) :
    ((g.applyCombatEvent (.attackersDeclared p decls)).findObject? id).map (·.status.tapped) =
      (g.findObject? id).map (·.status.tapped) := by
  let stepFn : Game → (EventObject × AttackTarget) → Game := fun acc (attacker, target) =>
    match h : attacker.id.bind acc.findObjectIdx? with
    | some i =>
      have hi : i < acc.objects.size := acc.option_bind_findObjectIdx?_lt attacker.id i h
      let o := acc.objects[i]
      acc.setObjectAt i { o with status :=
        { o.status with attackingTarget := some target } } hi rfl rfl
    | none => acc
  have hfold : ∀ (xs : List (EventObject × AttackTarget)) (acc : Game),
      PreservesTapped acc (xs.foldl stepFn acc) := by
    intro xs
    induction xs with
    | nil => intro acc; exact ⟨SameObjLayout.refl acc, fun _ _ => rfl⟩
    | cons d rest ih =>
      intro acc
      rcases d with ⟨attacker, target⟩
      simp only [List.foldl_cons]
      have h1 : PreservesTapped acc (stepFn acc (attacker, target)) := by
        dsimp only [stepFn]
        split
        · apply PreservesTappedAndEvents.toPreservesTapped
          exact setObjectAt_tapped_props rfl
        · exact ⟨SameObjLayout.refl acc, fun _ _ => rfl⟩
      obtain ⟨hlay1, htap1⟩ := h1
      obtain ⟨hlay2, htap2⟩ := ih (stepFn acc (attacker, target))
      exact ⟨hlay1.trans hlay2, fun k hk => (htap2 k (hlay1.size ▸ hk)).trans (htap1 k hk)⟩
  unfold applyCombatEvent
  dsimp only
  rw [← Array.foldl_toList]
  obtain ⟨hlay, htap⟩ := hfold decls.toList g
  exact findObject?_tapped_eq_of_sameObjLayout_tapped hlay htap id

private theorem status_withCounterBag_tapped (base : Status) (bag : CounterBag) :
    (base.withCounterBag bag).tapped = base.tapped := rfl

private theorem status_ite_withCounterBag_tapped (b : Bool) (base : Status) (bag : CounterBag) :
    (if b = true then base else base.withCounterBag bag).tapped = base.tapped := by
  cases b <;> rfl

/-- CR 702.20a–b (zone-entry boundary): Materializing a moved permanent onto the battlefield via
`materializeMovedObject` copies `after.tapped` directly onto `status.tapped` without consulting
vigilance. Vigilance only modifies the declare attackers step (CR 702.20a–b), so it does not strip
the tapped status specified by moving effects that put a permanent onto the battlefield tapped and
attacking (such as Ninjutsu 702.49a or Sneak 702.190b). -/
theorem materializeMovedObject_battlefield_tapped (before after : EventObject)
    (entersWith : CounterBag) (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat)
    (printed : CardDef) (existing? : Option GameObject) :
    (materializeMovedObject before after .battlefield entersWith evIdx? newId ts printed
      existing?).status.tapped = after.tapped := by
  unfold materializeMovedObject
  dsimp only
  rw [status_ite_withCounterBag_tapped]
  rfl

private def HasObjWithTapped (g : Game) (fresh : GameObject) : Prop :=
  ∃ (idx : Nat) (hi : idx < g.objects.size),
    g.objects[idx].id = fresh.id ∧
    g.objects[idx].status.tapped = fresh.status.tapped

private theorem putObject_mem_tapped (g : Game) (fresh : GameObject) :
    HasObjWithTapped (g.putObject fresh) fresh := by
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

private theorem putObject_upd_insert_bf_mem_tapped (g : Game) (fresh : GameObject)
    (n ts : Nat) (id : ObjectId) :
    HasObjWithTapped
      (({ g.putObject fresh with nextObjectId := n, timestamp := ts }).insertIntoZoneList
        id .battlefield)
      fresh :=
  putObject_mem_tapped g fresh

/-- CR 702.20a–b (zone-entry boundary): Creating a battlefield permanent via
`applyZoneCreatedEvent` places a permanent with `id = object.id.getD ⟨g.nextObjectId⟩` and copies
`object.tapped` directly onto `status.tapped` without consulting vigilance. Vigilance only modifies
the declare attackers step (CR 702.20a–b), so it does not strip the tapped status specified by
creation effects that put a permanent onto the battlefield tapped and attacking (such as Myriad
702.116a). -/
theorem applyZoneCreatedEvent_battlefield_tapped (g : Game) (object : EventObject)
    (controller : PlayerId) (evIdx? : Option Nat)
    (hbf : object.zone = .battlefield) :
    let g' := g.applyZoneCreatedEvent object controller evIdx?
    ∃ (idx : Nat) (hi : idx < g'.objects.size),
      g'.objects[idx].id = object.id.getD ⟨g.nextObjectId⟩ ∧
      g'.objects[idx].status.tapped = object.tapped := by
  intro g'
  dsimp only [g']
  unfold applyZoneCreatedEvent
  dsimp only
  rw [hbf]
  obtain ⟨idx, hi, hid, htap⟩ := putObject_upd_insert_bf_mem_tapped g _ _ _ _
  refine ⟨idx, hi, hid, htap.trans ?_⟩
  dsimp only
  rw [status_ite_withCounterBag_tapped]
  rfl

private theorem ite_pair_snd {β γ : Type} (c : Bool) (a b : β) (r : γ) :
    (if c = true then (a, r) else (b, r)).2 = r := by
  cases c <;> rfl

private theorem withBatchCoreReturn_snd_isOk_false {ε α : Type}
    (g : Game) (cause : Option EventCause) (f : Game → Game × Except ε α)
    (suppressInteractive : Bool := false)
    (hf : ∀ g0 : Game,
      g0.objects = g.objects → g0.stateIndex = g.stateIndex →
      (f g0).2.isOk = false) :
    (g.withBatchCoreReturn cause f suppressInteractive).2.isOk = false := by
  unfold withBatchCoreReturn
  dsimp only
  cases g.currentBatch with
  | some pair =>
    dsimp only
    exact hf _ rfl rfl
  | none =>
    dsimp only
    rw [ite_pair_snd]
    exact hf _ rfl rfl

private theorem withBatchM_isOk_false_of_err {ε : Type}
    (g : Game) (cause : Option EventCause) (f : Game → Except ε Game)
    (hf : ∀ g0 : Game,
      g0.objects = g.objects → g0.stateIndex = g.stateIndex →
      (f g0).isOk = false) :
    (g.withBatchM cause f).isOk = false := by
  unfold withBatchM withBatchExcept withBatchReturn
  dsimp only
  have hmap : ∀ (res : Except ε Unit) (g' : Game),
      res.isOk = false →
      ((res.map fun a => (g', a)).map Prod.fst).isOk = false := by
    intro res g' hres
    cases res with
    | error _ => rfl
    | ok _ => exact Bool.noConfusion hres
  apply hmap
  apply withBatchCoreReturn_snd_isOk_false
  intro g0 hobj hix
  have hfg := hf g0 hobj hix
  cases hres : f g0 with
  | ok _ => rw [hres] at hfg; exact Bool.noConfusion hfg
  | error _ => rfl

private theorem except_ite_isOk_false_vig {ε β : Type}
    (c : Bool) (t e : Except ε β)
    (ht : t.isOk = false) (he : e.isOk = false) :
    (if c = true then t else e).isOk = false := by
  cases c with
  | true => exact ht
  | false => exact he

private theorem except_throw_bind_isOk_false_vig {ε α β : Type}
    (msg : ε) (f : α → Except ε β) :
    ((throw msg : Except ε α) >>= f).isOk = false := rfl

private theorem except_bind_isOk_false_of_cont_vig {ε α β : Type}
    (x : Except ε α) (f : α → Except ε β)
    (hf : ∀ a, (f a).isOk = false) :
    (x >>= f).isOk = false := by
  cases x with
  | error _ => rfl
  | ok a => exact hf a

private theorem except_bind_isOk_false_of_first_vig {ε α β : Type}
    (x : Except ε α) (f : α → Except ε β)
    (hx : x.isOk = false) :
    (x >>= f).isOk = false := by
  cases x with
  | error _ => rfl
  | ok _ => exact Bool.noConfusion hx

private theorem commitDeclaredAttackersWith_not_ok_of_tapped_singleton (g : Game)
    (drain : TrampolineDrain) (p : PlayerId) (id : ObjectId) (o : GameObject)
    (hfind : g.findObject? id = some o)
    (htap : o.status.tapped = true)
    (defender : Option PlayerId := none) (each : Array (Option PlayerId) := #[])
    (planeswalkers : Array (Option ObjectId) := #[])
    (exertAttackers : Array ObjectId := #[])
    (enlistedPairs : Array (ObjectId × ObjectId) := #[]) :
    (g.commitDeclaredAttackersWith drain p #[id] defender each planeswalkers exertAttackers
      enlistedPairs).isOk = false := by
  delta commitDeclaredAttackersWith
  dsimp only
  apply except_ite_isOk_false_vig _ _ _ (except_throw_bind_isOk_false_vig _ _)
  apply except_bind_isOk_false_of_cont_vig
  intro _
  apply except_bind_isOk_false_of_first_vig
  apply withBatchM_isOk_false_of_err
  intro g0 hobj hix
  have hfind0 : g0.findObject? id = some o := by
    unfold findObject? findObjectIdx? at hfind ⊢
    rw [hobj, hix]
    exact hfind
  have hcant : g0.canAttack o = false := canAttack_false_of_tapped g0 o htap
  apply except_bind_isOk_false_of_first_vig
  unfold collectDeclaredAttackers collectDeclaredAttackerOne
  have hget0 : (#[id] : Array ObjectId)[0]? = some id := rfl
  have hfr : (Array.finRange (#[id] : Array ObjectId).size).toList = [⟨0, Nat.zero_lt_one⟩] := rfl
  rw [← Array.foldlM_toList, hfr]
  simp only [List.foldlM_cons, hget0, hfind0, hcant, Bool.not_false, ↓reduceIte]
  rfl

/-- CR 508.1a / 702.20b: `Game.declareAttackersWith` rejects declaring an already-tapped
creature `#[id]` as an attacker, even if that creature has vigilance. -/
theorem declareAttackersWith_not_ok_of_tapped_singleton (g : Game) (drain : TrampolineDrain)
    (p : PlayerId) (id : ObjectId) (o : GameObject)
    (hfind : g.findObject? id = some o)
    (htap : o.status.tapped = true)
    (defender : Option PlayerId := none) (each : Array (Option PlayerId) := #[])
    (planeswalkers : Array (Option ObjectId) := #[])
    (exertAttackers : Array ObjectId := #[]) :
    (g.declareAttackersWith drain p #[id] defender each planeswalkers exertAttackers).isOk =
      false := by
  delta declareAttackersWith
  dsimp only
  split
  · split
    · exact except_bind_isOk_false_of_first_vig _ _
        (commitDeclaredAttackersWith_not_ok_of_tapped_singleton g (fun g _ => g) p id o hfind htap
          defender each planeswalkers exertAttackers #[])
    · exact commitDeclaredAttackersWith_not_ok_of_tapped_singleton g drain p id o hfind htap
        defender each planeswalkers exertAttackers #[]
  · exact commitDeclaredAttackersWith_not_ok_of_tapped_singleton g drain p id o hfind htap
      defender each planeswalkers exertAttackers #[]

end Game
end Mtg.Engine
