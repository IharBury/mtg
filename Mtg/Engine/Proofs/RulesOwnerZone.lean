import Mtg.Engine.Zone
import Mtg.Engine.Game.State.ZoneReducers
import Mtg.Engine.Game.Movement
import Mtg.Engine.Game.Costs
import Mtg.Engine.Game.Library
import Mtg.Engine.Game.Interpreter.MoveZoneHelpers
import Mtg.Engine.Game.Interpreter.Player
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.RulesCoreBase

/-!
# CR 400.3 Owner-Zone Redirection Proofs (`Mtg.Engine.Proofs.RulesOwnerZone`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 400.3**
(*"If an object would go to any library, graveyard, or hand other than its
owner's, it goes to its owner's corresponding zone."*), together with its
interactions with **CR 400.1–400.2** (owned vs. shared zones and public/hidden
visibility), **CR 400.7** (new object identity on zone change), **CR 400.11**
(outside-the-game non-zone preservation), **CR 614.1 / 614.6 / 616.1** (clamping
before and after zone-move replacement evaluation), **CR 810.5** (Two-Headed
Giant per-player library/hand/graveyard isolation), and event-reducer replay:

1. **CR 400.1–400.3 — `Zone.toOwnerZone` Algebraic & Classification Laws**:
   - `Zone.isOwned_iff`, `Zone.toOwnerZone_eq_iff`,
     `Zone.toOwnerZone_eq_battlefield_iff`, `Zone.toOwnerZone_eq_stack_iff`,
     `Zone.toOwnerZone_eq_exile_iff`, `Zone.toOwnerZone_eq_command_iff`,
     `Zone.toOwnerZone_eq_ante_iff`, `Zone.toOwnerZone_eq_outside_iff`,
     `Zone.toOwnerZone_ne_library_of_ne`, `Zone.toOwnerZone_ne_hand_of_ne`,
     `Zone.toOwnerZone_ne_graveyard_of_ne`, `Zone.toOwnerZone_idempotent`.
2. **CR 400.3 / 400.7 — `materializeMovedObject` Zone-Owner Invariants**:
   - `materializeMovedObject_zone`, `materializeMovedObject_owner`,
     `materializeMovedObject_id`, `materializeMovedObject_owned_zone_owner`,
     `materializeMovedObject_library_redirect`,
     `materializeMovedObject_hand_redirect`,
     `materializeMovedObject_graveyard_redirect`,
     `materializeMovedObject_shared_zone_preserved`.
3. **CR 400.3 / 401 / 402 / 404 / 810.5 — `insertIntoZoneList` Seat Isolation**:
   - `insertIntoZoneList_preserves_objects`,
     `insertIntoZoneList_preserves_events`,
     `insertIntoZoneList_preserves_players_size`,
     `insertIntoZoneList_other_player_unchanged`,
     `insertIntoZoneList_hand_updates_owner_only`,
     `insertIntoZoneList_graveyard_updates_owner_only`,
     `insertIntoZoneList_library_updates_owner_only`.
4. **CR 400.3 / 400.7 — `applyZoneMovedEvent` & `applyZoneEvent` Enforcement**:
   - `applyZoneMovedEvent_existing_zone_eq_toOwnerZone`,
     `applyZoneMovedEvent_existing_owned_zone_owner`,
     `applyZoneMovedEvent_existing_from_shared_hand_redirect_isolation`,
     `applyZoneMovedEvent_existing_from_shared_graveyard_redirect_isolation`,
     `applyZoneMovedEvent_existing_from_shared_library_redirect_isolation`,
     `applyZoneMovedEvent_fresh_zone_eq_toOwnerZone`,
     `applyZoneEvent_moved_existing_toOwnerZone`.
5. **CR 400.3 / 111 / 405 — `applyZoneCreatedEvent` Enforcement**:
   - `applyZoneCreatedEvent_zone_eq_toOwnerZone`,
     `applyZoneCreatedEvent_owned_zone_owner`,
     `applyZoneCreatedEvent_hand_redirect_isolation`,
     `applyZoneCreatedEvent_graveyard_redirect_isolation`,
     `applyZoneCreatedEvent_library_redirect_isolation`.
6. **CR 400.3 / 614.6 / 616.1 — High-Level Replacement, Return-to-Hand, & Interpreter Contracts**:
   - `replaceZoneMove_dest_toOwnerZone`,
     `replaceZoneMove_owned_dest_owner`,
     `replaceZoneMove_clamps_initialDest`,
     `replaceZoneMove_hand_independent_of_dest_player`,
     `replaceZoneMove_library_independent_of_dest_player`,
     `replaceZoneMove_graveyard_independent_of_dest_player`,
     `returnToHand_independent_of_to`,
     `returnToHand_eq_owner`,
     `finishLibraryPlacement_independent_of_whose`,
     `moveOneObject_hand_independent_of_toWho`,
     `moveOneObject_hand_nonStack_eq_returnToHand`,
     `moveOneObject_hand_stack_eq_returnStackSpell`,
     `moveOneObject_library_nonBottomChoice_independent_of_whose`,
     `stepTakeOnePerCardType_move_hand_independent_of_toWho`,
     `stepTakeOnePerCardType_move_library_independent_of_whose`,
     `stepTakeOnePerExactColorPair_move_hand_independent_of_toWho`,
     `stepTakeOnePerExactColorPair_move_library_independent_of_whose`,
     `ownerPlacedCount_primary`,
     `bumpOwnerPlacedCount_primary`,
     `bumpOwnerPlacedCount_other_preserves_primary`,
     `bumpOwnerPlacedCount_other_empty`,
     `ownerPlacedCount_bump_other_empty`,
     `moveIdsInOrderLoop_paused_preserves_extraPlaced`.
-/

namespace Mtg.Engine

/-! ### 1. CR 400.1–400.3 — `Zone.toOwnerZone` Algebraic & Classification Laws -/

/-- CR 400.1 / 400.3: A zone is player-owned (`Zone.isOwned`) if and only if it
is a player's library, hand, or graveyard. -/
theorem Zone.isOwned_iff (z : Zone) :
    z.isOwned = true ↔
      (∃ p, z = .library p) ∨ (∃ p, z = .hand p) ∨ (∃ p, z = .graveyard p) := by
  cases z with
  | library p => exact ⟨fun _ => Or.inl ⟨p, rfl⟩, fun _ => rfl⟩
  | hand p => exact ⟨fun _ => Or.inr (Or.inl ⟨p, rfl⟩), fun _ => rfl⟩
  | graveyard p => exact ⟨fun _ => Or.inr (Or.inr ⟨p, rfl⟩), fun _ => rfl⟩
  | battlefield | stack | exile | command | ante | outside _ =>
    constructor
    · intro h; cases h
    · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> cases h

/-- CR 400.3: `z.toOwnerZone owner = z` if and only if `z` is not an owned zone
(shared zone or `outside`) or `z` already belongs to `owner`. -/
theorem Zone.toOwnerZone_eq_iff (z : Zone) (owner : PlayerId) :
    z.toOwnerZone owner = z ↔ z.isOwned = false ∨ z.owner? = some owner := by
  cases z with
  | library p =>
    simp only [toOwnerZone_library, isOwned, Bool.true_eq_false, false_or, owner?,
      Option.some.injEq, Zone.library.injEq]
    exact eq_comm
  | hand p =>
    simp only [toOwnerZone_hand, isOwned, Bool.true_eq_false, false_or, owner?,
      Option.some.injEq, Zone.hand.injEq]
    exact eq_comm
  | graveyard p =>
    simp only [toOwnerZone_graveyard, isOwned, Bool.true_eq_false, false_or, owner?,
      Option.some.injEq, Zone.graveyard.injEq]
    exact eq_comm
  | battlefield | stack | exile | command | ante | outside _ =>
    simp [toOwnerZone, isOwned]

theorem Zone.toOwnerZone_idempotent (z : Zone) (owner : PlayerId) :
    (z.toOwnerZone owner).toOwnerZone owner = z.toOwnerZone owner :=
  Zone.toOwnerZone_idem z owner owner

theorem Zone.toOwnerZone_eq_battlefield_iff (z : Zone) (owner : PlayerId) :
    z.toOwnerZone owner = .battlefield ↔ z = .battlefield := by
  cases z <;> simp [toOwnerZone]

theorem Zone.toOwnerZone_eq_stack_iff (z : Zone) (owner : PlayerId) :
    z.toOwnerZone owner = .stack ↔ z = .stack := by
  cases z <;> simp [toOwnerZone]

theorem Zone.toOwnerZone_eq_exile_iff (z : Zone) (owner : PlayerId) :
    z.toOwnerZone owner = .exile ↔ z = .exile := by
  cases z <;> simp [toOwnerZone]

theorem Zone.toOwnerZone_eq_command_iff (z : Zone) (owner : PlayerId) :
    z.toOwnerZone owner = .command ↔ z = .command := by
  cases z <;> simp [toOwnerZone]

theorem Zone.toOwnerZone_eq_ante_iff (z : Zone) (owner : PlayerId) :
    z.toOwnerZone owner = .ante ↔ z = .ante := by
  cases z <;> simp [toOwnerZone]

theorem Zone.toOwnerZone_eq_outside_iff (z : Zone) (p owner : PlayerId) :
    z.toOwnerZone owner = .outside p ↔ z = .outside p := by
  cases z <;> simp [toOwnerZone]

/-- CR 400.3: Whenever `p ≠ owner`, redirecting `.library p` never lands in `p`'s library. -/
theorem Zone.toOwnerZone_ne_library_of_ne (p owner : PlayerId) (hne : p ≠ owner) :
    (Zone.library p).toOwnerZone owner ≠ .library p := by
  intro h
  exact hne (Zone.library.inj h).symm

/-- CR 400.3: Whenever `p ≠ owner`, redirecting `.hand p` never lands in `p`'s hand. -/
theorem Zone.toOwnerZone_ne_hand_of_ne (p owner : PlayerId) (hne : p ≠ owner) :
    (Zone.hand p).toOwnerZone owner ≠ .hand p := by
  intro h
  exact hne (Zone.hand.inj h).symm

/-- CR 400.3: Whenever `p ≠ owner`, redirecting `.graveyard p` never lands in `p`'s graveyard. -/
theorem Zone.toOwnerZone_ne_graveyard_of_ne (p owner : PlayerId) (hne : p ≠ owner) :
    (Zone.graveyard p).toOwnerZone owner ≠ .graveyard p := by
  intro h
  exact hne (Zone.graveyard.inj h).symm

namespace Game

/-! ### 2. CR 400.3 / 400.7 — `materializeMovedObject` Zone-Owner Invariants -/

/-- CR 400.3: `materializeMovedObject` always assigns `zone := toZone.toOwnerZone after.owner`. -/
theorem materializeMovedObject_zone (before after : EventObject) (toZone : Zone)
    (entersWith : CounterBag) (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat)
    (printed : CardDef) (existing? : Option GameObject) :
    (materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).zone =
      toZone.toOwnerZone after.owner := by
  unfold materializeMovedObject
  rfl

/-- `materializeMovedObject` preserves `after.owner`. -/
theorem materializeMovedObject_owner (before after : EventObject) (toZone : Zone)
    (entersWith : CounterBag) (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat)
    (printed : CardDef) (existing? : Option GameObject) :
    (materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).owner =
      after.owner := by
  unfold materializeMovedObject
  rfl

/-- `materializeMovedObject` assigns `id := newId`. -/
theorem materializeMovedObject_id (before after : EventObject) (toZone : Zone)
    (entersWith : CounterBag) (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat)
    (printed : CardDef) (existing? : Option GameObject) :
    (materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).id =
      newId := by
  unfold materializeMovedObject
  rfl

/-- CR 400.3: For any owned destination zone (library, hand, or graveyard),
`materializeMovedObject` guarantees the materialized object's zone belongs to its owner. -/
theorem materializeMovedObject_owned_zone_owner (before after : EventObject) (toZone : Zone)
    (entersWith : CounterBag) (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat)
    (printed : CardDef) (existing? : Option GameObject)
    (howned : toZone.isOwned = true) :
    let fresh := materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?
    fresh.zone.owner? = some fresh.owner := by
  dsimp only
  rw [materializeMovedObject_zone, materializeMovedObject_owner]
  exact Zone.toOwnerZone_owner_of_isOwned toZone after.owner howned

/-- CR 400.3: Moving to any player `p`'s library materializes the object in `after.owner`'s library. -/
theorem materializeMovedObject_library_redirect (before after : EventObject) (p : PlayerId)
    (entersWith : CounterBag) (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat)
    (printed : CardDef) (existing? : Option GameObject) :
    (materializeMovedObject before after (.library p) entersWith evIdx? newId ts printed existing?).zone =
      .library after.owner :=
  materializeMovedObject_zone before after (.library p) entersWith evIdx? newId ts printed existing?

/-- CR 400.3: Moving to any player `p`'s hand materializes the object in `after.owner`'s hand. -/
theorem materializeMovedObject_hand_redirect (before after : EventObject) (p : PlayerId)
    (entersWith : CounterBag) (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat)
    (printed : CardDef) (existing? : Option GameObject) :
    (materializeMovedObject before after (.hand p) entersWith evIdx? newId ts printed existing?).zone =
      .hand after.owner :=
  materializeMovedObject_zone before after (.hand p) entersWith evIdx? newId ts printed existing?

/-- CR 400.3: Moving to any player `p`'s graveyard materializes the object in `after.owner`'s graveyard. -/
theorem materializeMovedObject_graveyard_redirect (before after : EventObject) (p : PlayerId)
    (entersWith : CounterBag) (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat)
    (printed : CardDef) (existing? : Option GameObject) :
    (materializeMovedObject before after (.graveyard p) entersWith evIdx? newId ts printed existing?).zone =
      .graveyard after.owner :=
  materializeMovedObject_zone before after (.graveyard p) entersWith evIdx? newId ts printed existing?

/-- CR 400.1 / 400.3: Shared zones and `outside` are preserved unchanged by `materializeMovedObject`. -/
theorem materializeMovedObject_shared_zone_preserved (before after : EventObject) (toZone : Zone)
    (entersWith : CounterBag) (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat)
    (printed : CardDef) (existing? : Option GameObject)
    (hnotOwned : toZone.isOwned = false) :
    (materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).zone =
      toZone := by
  rw [materializeMovedObject_zone]
  exact Zone.toOwnerZone_eq_self_of_not_isOwned toZone after.owner hnotOwned

/-! ### 3. CR 400.3 / 401 / 402 / 404 / 810.5 — `insertIntoZoneList` Seat Isolation -/

private theorem modifyPlayer_objects_oz (g : Game) (p : PlayerId) (f : Player → Player) :
    (g.modifyPlayer p f).objects = g.objects := by
  unfold modifyPlayer
  split <;> rfl

private theorem modifyPlayer_events_oz (g : Game) (p : PlayerId) (f : Player → Player) :
    (g.modifyPlayer p f).events = g.events := by
  unfold modifyPlayer
  split <;> rfl

private theorem modifyPlayer_players_size_oz (g : Game) (p : PlayerId) (f : Player → Player) :
    (g.modifyPlayer p f).players.size = g.players.size := by
  unfold modifyPlayer
  split
  · simp
  · rfl

private theorem modifyPlayer_other_seat_oz (g : Game) (p : PlayerId) (f : Player → Player)
    (j : Nat) (hj : j < g.players.size) (hne : j ≠ p.idx) :
    (g.modifyPlayer p f).players[j]'(by rw [modifyPlayer_players_size_oz]; exact hj) =
      g.players[j]'hj := by
  unfold modifyPlayer
  split
  · next hlt =>
    simp only [Array.getElem_set_ne hlt hj (Ne.symm hne)]
  · rfl

private theorem modifyPlayer_self_seat_oz (g : Game) (p : PlayerId) (f : Player → Player)
    (hp : p.idx < g.players.size) :
    (g.modifyPlayer p f).players[p.idx]'(by rw [modifyPlayer_players_size_oz]; exact hp) =
      f (g.players[p.idx]'hp) := by
  unfold modifyPlayer
  split
  · next hlt => simp
  · next hge => exact absurd hp hge

private theorem putObject_mem_objects_oz (g : Game) (o : GameObject) :
    o ∈ (g.putObject o).objects := by
  unfold Game.putObject
  dsimp only
  split
  · next i h =>
    let g0 : Game :=
      if g.stateIndex.objCount == g.objects.size then g
      else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
    have hi : i < g0.objects.size := g0.findObjectIdx?_lt o.id i h
    have hlt : i < (g0.objects.set i o hi).size := by rw [Array.size_set]; exact hi
    have hmem : (g0.objects.set i o hi)[i]'hlt ∈ g0.objects.set i o hi := Array.getElem_mem hlt
    simpa only [Array.getElem_set_self] using hmem
  · simp [Array.mem_push]

private theorem putObject_players_oz (g : Game) (o : GameObject) :
    (g.putObject o).players = g.players := by
  unfold Game.putObject
  have hg0 :
      (if g.stateIndex.objCount == g.objects.size then g
       else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }).players = g.players := by
    split <;> rfl
  dsimp only
  split <;> exact hg0

private theorem removeObjectById_players_oz (g : Game) (id : ObjectId) :
    (g.removeObjectById id).players = g.players := by
  unfold Game.removeObjectById
  have hg0 :
      (if g.stateIndex.objCount == g.objects.size then g
       else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }).players = g.players := by
    split <;> rfl
  dsimp only
  split <;> exact hg0

private theorem replaceObjectMoved_players_oz (g : Game) (oldId : ObjectId) (fresh : GameObject) :
    (g.replaceObjectMoved oldId fresh).players = g.players := by
  unfold Game.replaceObjectMoved
  exact (putObject_players_oz _ fresh).trans (removeObjectById_players_oz g oldId)

private theorem replaceObjectMoved_mem_objects_oz (g : Game) (oldId : ObjectId) (fresh : GameObject) :
    fresh ∈ (g.replaceObjectMoved oldId fresh).objects := by
  unfold Game.replaceObjectMoved
  exact putObject_mem_objects_oz _ fresh

private theorem remapPerpetualEffects_objects_oz (g : Game) (oldId newId : ObjectId) :
    (g.remapPerpetualEffects oldId newId).objects = g.objects := by
  unfold remapPerpetualEffects
  split
  · rfl
  · split <;> rfl

private theorem remapPerpetualEffects_players_oz (g : Game) (oldId newId : ObjectId) :
    (g.remapPerpetualEffects oldId newId).players = g.players := by
  unfold remapPerpetualEffects
  split
  · rfl
  · split <;> rfl

private theorem stripFromZoneList_players_of_not_isOwned_oz (g : Game) (id : ObjectId) (z : Zone)
    (hnot : z.isOwned = false) :
    (g.stripFromZoneList id z).players = g.players := by
  unfold stripFromZoneList
  cases z with
  | library _ | hand _ | graveyard _ => simp [Zone.isOwned] at hnot
  | battlefield | stack | exile | command | ante | outside _ => rfl

private theorem zone_eq_exile_of_beq_oz {z : Zone} (h : (z == Zone.exile) = true) :
    z = .exile := by
  cases z <;> first | rfl | cases h

private theorem zone_eq_battlefield_of_beq_oz {z : Zone} (h : (z == Zone.battlefield) = true) :
    z = .battlefield := by
  cases z <;> first | rfl | cases h

private theorem foldl_exiledBy_preserves_players_oz (g : Game) (oldId newId : ObjectId)
    (eids : Array ObjectId) :
    (eids.foldl (fun g eid =>
      match h : g.findObjectIdx? eid with
      | some i =>
        have hi : i < g.objects.size := g.findObjectIdx?_lt eid i h
        let ex := g.objects[i]
        if ex.zone == .exile && ex.exiledBy == some oldId then
          g.setObjectAt i { ex with exiledBy := some newId } hi rfl rfl
        else g
      | none => g) g).players = g.players := by
  rw [← Array.foldl_toList]
  have hlist : ∀ (ls : List ObjectId) (acc : Game),
      (ls.foldl (fun g eid =>
        match h : g.findObjectIdx? eid with
        | some i =>
          have hi : i < g.objects.size := g.findObjectIdx?_lt eid i h
          let ex := g.objects[i]
          if ex.zone == .exile && ex.exiledBy == some oldId then
            g.setObjectAt i { ex with exiledBy := some newId } hi rfl rfl
          else g
        | none => g) acc).players = acc.players := by
    intro ls
    induction ls with
    | nil => intro acc; rfl
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      split
      · split
        · rfl
        · rfl
      · rfl
  exact hlist eids.toList g

private theorem foldl_exiledBy_mem_objects_oz (g : Game) (oldId newId : ObjectId)
    (eids : Array ObjectId) (fresh : GameObject)
    (hmem : fresh ∈ g.objects) (hne : fresh.zone ≠ .exile) :
    fresh ∈ (eids.foldl (fun g eid =>
      match h : g.findObjectIdx? eid with
      | some i =>
        have hi : i < g.objects.size := g.findObjectIdx?_lt eid i h
        let ex := g.objects[i]
        if ex.zone == .exile && ex.exiledBy == some oldId then
          g.setObjectAt i { ex with exiledBy := some newId } hi rfl rfl
        else g
      | none => g) g).objects := by
  rw [← Array.foldl_toList]
  have hlist : ∀ (ls : List ObjectId) (acc : Game),
      fresh ∈ acc.objects →
      fresh ∈ (ls.foldl (fun g eid =>
        match h : g.findObjectIdx? eid with
        | some i =>
          have hi : i < g.objects.size := g.findObjectIdx?_lt eid i h
          let ex := g.objects[i]
          if ex.zone == .exile && ex.exiledBy == some oldId then
            g.setObjectAt i { ex with exiledBy := some newId } hi rfl rfl
          else g
        | none => g) acc).objects := by
    intro ls
    induction ls with
    | nil => intro acc h; exact h
    | cons x rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split
      · next i hfind =>
        split
        · next hex =>
          have hi : i < acc.objects.size := acc.findObjectIdx?_lt x i hfind
          rcases Array.mem_iff_getElem.mp hacc with ⟨k, hk, hget⟩
          have hneIdx : k ≠ i := by
            intro heq
            subst heq
            have hzeq : (acc.objects[k]'hi).zone = .exile :=
              zone_eq_exile_of_beq_oz (Bool.and_eq_true _ _ |>.mp hex).1
            rw [hget] at hzeq
            exact hne hzeq
          unfold Game.setObjectAt
          dsimp only
          have hk' : k < (acc.objects.set i { acc.objects[i] with exiledBy := some newId } hi).size := by
            simpa using hk
          have hmem' : (acc.objects.set i { acc.objects[i] with exiledBy := some newId } hi)[k]'hk' ∈
              acc.objects.set i { acc.objects[i] with exiledBy := some newId } hi :=
            Array.getElem_mem hk'
          simpa [Array.getElem_set_ne hi hk (Ne.symm hneIdx), hget] using hmem'
        · exact hacc
      · exact hacc
  exact hlist eids.toList g hmem

theorem insertIntoZoneList_preserves_objects (g : Game) (id : ObjectId) (z : Zone)
    (lp : Option LibraryPosition) :
    (g.insertIntoZoneList id z lp).objects = g.objects := by
  unfold insertIntoZoneList
  cases z <;> first | rfl | exact modifyPlayer_objects_oz g _ _

theorem insertIntoZoneList_preserves_events (g : Game) (id : ObjectId) (z : Zone)
    (lp : Option LibraryPosition) :
    (g.insertIntoZoneList id z lp).events = g.events := by
  unfold insertIntoZoneList
  cases z <;> first | rfl | exact modifyPlayer_events_oz g _ _

theorem insertIntoZoneList_preserves_players_size (g : Game) (id : ObjectId) (z : Zone)
    (lp : Option LibraryPosition) :
    (g.insertIntoZoneList id z lp).players.size = g.players.size := by
  unfold insertIntoZoneList
  cases z <;> first | rfl | exact modifyPlayer_players_size_oz g _ _

private theorem modifyPlayer_players_congr_oz (g1 g2 : Game) (p : PlayerId) (f : Player → Player)
    (hpl : g1.players = g2.players) :
    (g1.modifyPlayer p f).players = (g2.modifyPlayer p f).players := by
  have haux : ∀ (ps1 ps2 : Array Player), ps1 = ps2 →
      (if h : p.idx < ps1.size then ps1.set p.idx (f (ps1[p.idx]'h)) h else ps1) =
      (if h : p.idx < ps2.size then ps2.set p.idx (f (ps2[p.idx]'h)) h else ps2) := by
    rintro _ _ rfl; rfl
  have h1 : (g1.modifyPlayer p f).players =
      if h : p.idx < g1.players.size then g1.players.set p.idx (f (g1.players[p.idx]'h)) h else g1.players := by
    unfold modifyPlayer; split <;> rfl
  have h2 : (g2.modifyPlayer p f).players =
      if h : p.idx < g2.players.size then g2.players.set p.idx (f (g2.players[p.idx]'h)) h else g2.players := by
    unfold modifyPlayer; split <;> rfl
  rw [h1, h2]
  exact haux g1.players g2.players hpl

private theorem insertIntoZoneList_players_congr_oz (g1 g2 : Game) (id : ObjectId) (z : Zone)
    (lp : Option LibraryPosition) (hpl : g1.players = g2.players) :
    (g1.insertIntoZoneList id z lp).players = (g2.insertIntoZoneList id z lp).players := by
  cases z with
  | library p | hand p | graveyard p =>
    unfold insertIntoZoneList
    exact modifyPlayer_players_congr_oz g1 g2 p _ hpl
  | battlefield | stack | exile | command | ante | outside _ =>
    exact hpl

/-- CR 400.3 / 810.5: Inserting an object into player `owner`'s owned zone
(library, hand, or graveyard) never modifies any other player's seat (including
opponents and Two-Headed Giant teammates). -/
theorem insertIntoZoneList_other_player_unchanged (g : Game) (id : ObjectId)
    (z : Zone) (owner : PlayerId) (lp : Option LibraryPosition)
    (howner : z.owner? = some owner)
    (j : Nat) (hj : j < g.players.size) (hne : j ≠ owner.idx) :
    (g.insertIntoZoneList id z lp).players[j]'(by
        rw [insertIntoZoneList_preserves_players_size]; exact hj) =
      g.players[j]'hj := by
  cases z with
  | library p | hand p | graveyard p =>
    simp only [Zone.owner?, Option.some.injEq] at howner
    subst howner
    unfold insertIntoZoneList
    exact modifyPlayer_other_seat_oz g p _ j hj hne
  | outside p =>
    rfl
  | battlefield | stack | exile | command | ante =>
    simp [Zone.owner?] at howner

/-- CR 400.3 / 402.1: Inserting `id` into `owner`'s hand places `id` in `owner`'s
hand while leaving `owner`'s library, graveyard, and every other player's seat unchanged. -/
theorem insertIntoZoneList_hand_updates_owner_only (g : Game) (id : ObjectId)
    (owner : PlayerId) (lp : Option LibraryPosition := none)
    (howner : owner.idx < g.players.size) :
    let g' := g.insertIntoZoneList id (.hand owner) lp
    ∃ hsz : g'.players.size = g.players.size,
      (g'.players[owner.idx]'(hsz ▸ howner)).hand =
        ((g.players[owner.idx]'howner).hand.filter (· != id)).push id ∧
      id ∈ (g'.players[owner.idx]'(hsz ▸ howner)).hand ∧
      (g'.players[owner.idx]'(hsz ▸ howner)).library = (g.players[owner.idx]'howner).library ∧
      (g'.players[owner.idx]'(hsz ▸ howner)).graveyard = (g.players[owner.idx]'howner).graveyard ∧
      (∀ (j : Nat) (hj : j < g.players.size), j ≠ owner.idx →
        g'.players[j]'(hsz ▸ hj) = g.players[j]'hj) := by
  have hseat :
      (g.insertIntoZoneList id (.hand owner) lp).players[owner.idx]'(by
          rw [insertIntoZoneList_preserves_players_size]; exact howner) =
        { g.players[owner.idx]'howner with
            hand := ((g.players[owner.idx]'howner).hand.filter (· != id)).push id } := by
    unfold insertIntoZoneList
    exact modifyPlayer_self_seat_oz g owner _ howner
  refine ⟨insertIntoZoneList_preserves_players_size g id (.hand owner) lp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hseat]
  · rw [hseat]; simp [Array.mem_push]
  · rw [hseat]
  · rw [hseat]
  · intro j hj hne
    exact insertIntoZoneList_other_player_unchanged g id (.hand owner) owner lp rfl j hj hne

/-- CR 400.3 / 404.1: Inserting `id` into `owner`'s graveyard places `id` in
`owner`'s graveyard while leaving `owner`'s library, hand, and every other player's seat unchanged. -/
theorem insertIntoZoneList_graveyard_updates_owner_only (g : Game) (id : ObjectId)
    (owner : PlayerId) (lp : Option LibraryPosition := none)
    (howner : owner.idx < g.players.size) :
    let g' := g.insertIntoZoneList id (.graveyard owner) lp
    ∃ hsz : g'.players.size = g.players.size,
      (g'.players[owner.idx]'(hsz ▸ howner)).graveyard =
        ((g.players[owner.idx]'howner).graveyard.filter (· != id)).push id ∧
      id ∈ (g'.players[owner.idx]'(hsz ▸ howner)).graveyard ∧
      (g'.players[owner.idx]'(hsz ▸ howner)).library = (g.players[owner.idx]'howner).library ∧
      (g'.players[owner.idx]'(hsz ▸ howner)).hand = (g.players[owner.idx]'howner).hand ∧
      (∀ (j : Nat) (hj : j < g.players.size), j ≠ owner.idx →
        g'.players[j]'(hsz ▸ hj) = g.players[j]'hj) := by
  have hseat :
      (g.insertIntoZoneList id (.graveyard owner) lp).players[owner.idx]'(by
          rw [insertIntoZoneList_preserves_players_size]; exact howner) =
        { g.players[owner.idx]'howner with
            graveyard := ((g.players[owner.idx]'howner).graveyard.filter (· != id)).push id } := by
    unfold insertIntoZoneList
    exact modifyPlayer_self_seat_oz g owner _ howner
  refine ⟨insertIntoZoneList_preserves_players_size g id (.graveyard owner) lp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hseat]
  · rw [hseat]; simp [Array.mem_push]
  · rw [hseat]
  · rw [hseat]
  · intro j hj hne
    exact insertIntoZoneList_other_player_unchanged g id (.graveyard owner) owner lp rfl j hj hne

/-- CR 400.3 / 401.1: Inserting `id` into `owner`'s library adds `id` to `owner`'s
library (at the requested `LibraryPosition`) while leaving `owner`'s hand, graveyard,
and every other player's seat unchanged. -/
theorem insertIntoZoneList_library_updates_owner_only (g : Game) (id : ObjectId)
    (owner : PlayerId) (lp : Option LibraryPosition := none)
    (howner : owner.idx < g.players.size) :
    let g' := g.insertIntoZoneList id (.library owner) lp
    ∃ hsz : g'.players.size = g.players.size,
      id ∈ (g'.players[owner.idx]'(hsz ▸ howner)).library ∧
      (g'.players[owner.idx]'(hsz ▸ howner)).hand = (g.players[owner.idx]'howner).hand ∧
      (g'.players[owner.idx]'(hsz ▸ howner)).graveyard = (g.players[owner.idx]'howner).graveyard ∧
      (∀ (j : Nat) (hj : j < g.players.size), j ≠ owner.idx →
        g'.players[j]'(hsz ▸ hj) = g.players[j]'hj) := by
  have hseat :
      (g.insertIntoZoneList id (.library owner) lp).players[owner.idx]'(by
          rw [insertIntoZoneList_preserves_players_size]; exact howner) =
        (let pl := g.players[owner.idx]'howner
         let lib := pl.library.filter (· != id)
         let lib' :=
           match lp with
           | some .bottom => #[id] ++ lib
           | some (.fromTop offset) =>
             let split := lib.size - Nat.min offset lib.size
             lib.extract 0 split ++ #[id] ++ lib.extract split lib.size
           | some .top | some .shuffledIn | none => lib.push id
         { pl with library := lib' }) := by
    unfold insertIntoZoneList
    exact modifyPlayer_self_seat_oz g owner _ howner
  refine ⟨insertIntoZoneList_preserves_players_size g id (.library owner) lp, ?_, ?_, ?_, ?_⟩
  · rw [hseat]
    dsimp only
    cases lp with
    | none => simp [Array.mem_push]
    | some pos =>
      cases pos with
      | top => simp [Array.mem_push]
      | bottom => simp [Array.mem_append]
      | shuffledIn => simp [Array.mem_push]
      | fromTop n => simp [Array.mem_append]
  · rw [hseat]
  · rw [hseat]
  · intro j hj hne
    exact insertIntoZoneList_other_player_unchanged g id (.library owner) owner lp rfl j hj hne

/-! ### 4. CR 400.3 / 400.7 — `applyZoneMovedEvent` & `applyZoneEvent` Enforcement -/

private theorem zoneMovedExistingTail_oz (g : Game) (existing : GameObject)
    (before after : EventObject) (fromZone effToZone : Zone)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (evIdx? : Option Nat)
    (printed : CardDef) :
    let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
    let ts : Nat := g.timestamp + 1
    let fresh := materializeMovedObject before after effToZone entersWith evIdx? newId ts printed (some existing)
    let g1 := (g.stripFromZoneList existing.id fromZone).replaceObjectMoved existing.id fresh
    let g2 :=
      if fromZone == .stack && effToZone == .battlefield && !existing.leaveTriggerExile.isEmpty then
        existing.leaveTriggerExile.foldl (fun g eid =>
          match h : g.findObjectIdx? eid with
          | some i =>
            have hi : i < g.objects.size := g.findObjectIdx?_lt eid i h
            let ex := g.objects[i]
            if ex.zone == .exile && ex.exiledBy == some existing.id then
              g.setObjectAt i { ex with exiledBy := some newId } hi rfl rfl
            else g
          | none => g) g1
      else g1
    let g3 := g2.remapPerpetualEffects existing.id newId
    let g' := ({ g3 with
        nextObjectId := max g3.nextObjectId (newId.raw + 1)
        timestamp := max g3.timestamp ts }).insertIntoZoneList newId effToZone libPos
    fresh ∈ g'.objects := by
  intro newId ts fresh g1 g2 g3 g'
  dsimp only [g', g3]
  rw [insertIntoZoneList_preserves_objects]
  dsimp only
  rw [remapPerpetualEffects_objects_oz]
  have hbaseMem : fresh ∈ g1.objects := replaceObjectMoved_mem_objects_oz _ existing.id fresh
  dsimp only [g2]
  split
  · next hcond =>
    have hbf : effToZone = .battlefield :=
      zone_eq_battlefield_of_beq_oz (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hcond).1).2
    have hneExile : fresh.zone ≠ .exile := by
      rw [materializeMovedObject_zone, hbf, Zone.toOwnerZone_battlefield]
      decide
    exact foldl_exiledBy_mem_objects_oz g1 existing.id newId existing.leaveTriggerExile fresh hbaseMem hneExile
  · exact hbaseMem

/-- CR 400.3 / 400.7: When an existing object `existing` moves from `fromZone` to
any destination `toZone` via `applyZoneMovedEvent`, the resulting materialized
object `fresh ∈ g'.objects` has `id = after.id.getD ⟨g.nextObjectId⟩`,
`owner = after.owner`, and `zone = toZone.toOwnerZone after.owner`. -/
theorem applyZoneMovedEvent_existing_zone_eq_toOwnerZone (g : Game)
    (before after : EventObject) (fromZone toZone : Zone)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (evIdx? : Option Nat)
    (existing : GameObject)
    (hexist : before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == fromZone)) = some existing) :
    let g' := g.applyZoneMovedEvent before after fromZone toZone entersWith libPos evIdx?
    ∃ fresh ∈ g'.objects,
      fresh.id = after.id.getD ⟨g.nextObjectId⟩ ∧
      fresh.owner = after.owner ∧
      fresh.zone = toZone.toOwnerZone after.owner := by
  intro g'
  dsimp only [g']
  unfold applyZoneMovedEvent
  dsimp only
  rw [hexist]
  dsimp only
  let effToZone := toZone.toOwnerZone after.owner
  let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
  let ts : Nat := g.timestamp + 1
  refine ⟨_,
    zoneMovedExistingTail_oz g existing before after fromZone effToZone entersWith libPos evIdx? _,
    materializeMovedObject_id before after effToZone entersWith evIdx? newId ts _ (some existing),
    materializeMovedObject_owner before after effToZone entersWith evIdx? newId ts _ (some existing),
    (materializeMovedObject_zone before after effToZone entersWith evIdx? newId ts _ (some existing)).trans
      (Zone.toOwnerZone_idempotent toZone after.owner)⟩

/-- CR 400.3: Whenever an existing object moves to any owned zone (library, hand,
or graveyard), the materialized object's zone is owned by that object's owner. -/
theorem applyZoneMovedEvent_existing_owned_zone_owner (g : Game)
    (before after : EventObject) (fromZone toZone : Zone)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (evIdx? : Option Nat)
    (existing : GameObject)
    (hexist : before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == fromZone)) = some existing)
    (howned : toZone.isOwned = true) :
    let g' := g.applyZoneMovedEvent before after fromZone toZone entersWith libPos evIdx?
    ∃ fresh ∈ g'.objects,
      fresh.id = after.id.getD ⟨g.nextObjectId⟩ ∧
      fresh.zone.owner? = some fresh.owner := by
  rcases applyZoneMovedEvent_existing_zone_eq_toOwnerZone g before after fromZone toZone
      entersWith libPos evIdx? existing hexist with ⟨fresh, hmem, hid, howner, hzone⟩
  refine ⟨fresh, hmem, hid, ?_⟩
  rw [hzone, howner]
  exact Zone.toOwnerZone_owner_of_isOwned toZone after.owner howned

private theorem zoneMovedExistingTail_players_oz (g : Game) (existing : GameObject)
    (before after : EventObject) (fromZone effToZone : Zone)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (evIdx? : Option Nat)
    (printed : CardDef) (hfromShared : fromZone.isOwned = false) :
    let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
    let ts : Nat := g.timestamp + 1
    let fresh := materializeMovedObject before after effToZone entersWith evIdx? newId ts printed (some existing)
    let g1 := (g.stripFromZoneList existing.id fromZone).replaceObjectMoved existing.id fresh
    let g2 :=
      if fromZone == .stack && effToZone == .battlefield && !existing.leaveTriggerExile.isEmpty then
        existing.leaveTriggerExile.foldl (fun g eid =>
          match h : g.findObjectIdx? eid with
          | some i =>
            have hi : i < g.objects.size := g.findObjectIdx?_lt eid i h
            let ex := g.objects[i]
            if ex.zone == .exile && ex.exiledBy == some existing.id then
              g.setObjectAt i { ex with exiledBy := some newId } hi rfl rfl
            else g
          | none => g) g1
      else g1
    let g3 := g2.remapPerpetualEffects existing.id newId
    let g' := ({ g3 with
        nextObjectId := max g3.nextObjectId (newId.raw + 1)
        timestamp := max g3.timestamp ts }).insertIntoZoneList newId effToZone libPos
    g'.players = (g.insertIntoZoneList newId effToZone libPos).players := by
  intro newId ts fresh g1 g2 g3 g'
  apply insertIntoZoneList_players_congr_oz
  dsimp only [g3]
  rw [remapPerpetualEffects_players_oz]
  have hg2 : g2.players = g1.players := by
    dsimp only [g2]
    split
    · exact foldl_exiledBy_preserves_players_oz g1 existing.id newId existing.leaveTriggerExile
    · rfl
  rw [hg2]
  dsimp only [g1]
  rw [replaceObjectMoved_players_oz, stripFromZoneList_players_of_not_isOwned_oz g existing.id fromZone hfromShared]

private theorem applyZoneMovedEvent_existing_from_shared_players_eq (g : Game)
    (before after : EventObject) (fromZone toZone : Zone)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (evIdx? : Option Nat)
    (existing : GameObject)
    (hexist : before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == fromZone)) = some existing)
    (hfromShared : fromZone.isOwned = false) :
    let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
    let effToZone := toZone.toOwnerZone after.owner
    (g.applyZoneMovedEvent before after fromZone toZone entersWith libPos evIdx?).players =
      (g.insertIntoZoneList newId effToZone libPos).players := by
  dsimp only
  unfold applyZoneMovedEvent
  dsimp only
  rw [hexist]
  dsimp only
  exact zoneMovedExistingTail_players_oz g existing before after fromZone
    (toZone.toOwnerZone after.owner) entersWith libPos evIdx? _ hfromShared

/-- CR 400.3 / 402.1 / 810.5: Moving an existing object from any shared zone
(such as `.battlefield`, `.stack`, `.exile`, or `.command`) toward ANY player
`targetP`'s hand puts the fresh object into `after.owner`'s hand and leaves
every other player's seat (including `targetP` whenever `targetP ≠ after.owner`,
and including Two-Headed Giant teammates) completely untouched. -/
theorem applyZoneMovedEvent_existing_from_shared_hand_redirect_isolation (g : Game)
    (before after : EventObject) (fromZone : Zone) (targetP : PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (evIdx? : Option Nat)
    (existing : GameObject)
    (hexist : before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == fromZone)) = some existing)
    (hfromShared : fromZone.isOwned = false)
    (howner : after.owner.idx < g.players.size) :
    let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
    let g' := g.applyZoneMovedEvent before after fromZone (.hand targetP) entersWith libPos evIdx?
    ∃ hsz : g'.players.size = g.players.size,
      newId ∈ (g'.players[after.owner.idx]'(hsz ▸ howner)).hand ∧
      (∀ (j : Nat) (hj : j < g.players.size), j ≠ after.owner.idx →
        g'.players[j]'(hsz ▸ hj) = g.players[j]'hj) := by
  have hplEq := applyZoneMovedEvent_existing_from_shared_players_eq g before after fromZone
    (.hand targetP) entersWith libPos evIdx? existing hexist hfromShared
  simp only [Zone.toOwnerZone_hand] at hplEq
  rcases insertIntoZoneList_hand_updates_owner_only g (after.id.getD ⟨g.nextObjectId⟩)
      after.owner libPos howner with ⟨hsz, _, hhand, _, _, hother⟩
  refine ⟨by rw [hplEq]; exact hsz, ?_, ?_⟩
  · simp only [hplEq]; exact hhand
  · intro j hj hne; simp only [hplEq]; exact hother j hj hne

/-- CR 400.3 / 404.1 / 810.5: Moving an existing object from any shared zone
toward ANY player `targetP`'s graveyard puts the fresh object into `after.owner`'s
graveyard and leaves every other player's seat completely untouched. -/
theorem applyZoneMovedEvent_existing_from_shared_graveyard_redirect_isolation (g : Game)
    (before after : EventObject) (fromZone : Zone) (targetP : PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (evIdx? : Option Nat)
    (existing : GameObject)
    (hexist : before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == fromZone)) = some existing)
    (hfromShared : fromZone.isOwned = false)
    (howner : after.owner.idx < g.players.size) :
    let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
    let g' := g.applyZoneMovedEvent before after fromZone (.graveyard targetP) entersWith libPos evIdx?
    ∃ hsz : g'.players.size = g.players.size,
      newId ∈ (g'.players[after.owner.idx]'(hsz ▸ howner)).graveyard ∧
      (∀ (j : Nat) (hj : j < g.players.size), j ≠ after.owner.idx →
        g'.players[j]'(hsz ▸ hj) = g.players[j]'hj) := by
  have hplEq := applyZoneMovedEvent_existing_from_shared_players_eq g before after fromZone
    (.graveyard targetP) entersWith libPos evIdx? existing hexist hfromShared
  simp only [Zone.toOwnerZone_graveyard] at hplEq
  rcases insertIntoZoneList_graveyard_updates_owner_only g (after.id.getD ⟨g.nextObjectId⟩)
      after.owner libPos howner with ⟨hsz, _, hgy, _, _, hother⟩
  refine ⟨by rw [hplEq]; exact hsz, ?_, ?_⟩
  · simp only [hplEq]; exact hgy
  · intro j hj hne; simp only [hplEq]; exact hother j hj hne

/-- CR 400.3 / 401.1 / 810.5: Moving an existing object from any shared zone
toward ANY player `targetP`'s library places the fresh object in `after.owner`'s
library and leaves every other player's seat completely untouched. -/
theorem applyZoneMovedEvent_existing_from_shared_library_redirect_isolation (g : Game)
    (before after : EventObject) (fromZone : Zone) (targetP : PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (evIdx? : Option Nat)
    (existing : GameObject)
    (hexist : before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == fromZone)) = some existing)
    (hfromShared : fromZone.isOwned = false)
    (howner : after.owner.idx < g.players.size) :
    let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
    let g' := g.applyZoneMovedEvent before after fromZone (.library targetP) entersWith libPos evIdx?
    ∃ hsz : g'.players.size = g.players.size,
      newId ∈ (g'.players[after.owner.idx]'(hsz ▸ howner)).library ∧
      (∀ (j : Nat) (hj : j < g.players.size), j ≠ after.owner.idx →
        g'.players[j]'(hsz ▸ hj) = g.players[j]'hj) := by
  have hplEq := applyZoneMovedEvent_existing_from_shared_players_eq g before after fromZone
    (.library targetP) entersWith libPos evIdx? existing hexist hfromShared
  simp only [Zone.toOwnerZone_library] at hplEq
  rcases insertIntoZoneList_library_updates_owner_only g (after.id.getD ⟨g.nextObjectId⟩)
      after.owner libPos howner with ⟨hsz, hlib, _, _, hother⟩
  refine ⟨by rw [hplEq]; exact hsz, ?_, ?_⟩
  · simp only [hplEq]; exact hlib
  · intro j hj hne; simp only [hplEq]; exact hother j hj hne

private theorem zoneMovedFreshTail_oz (g : Game) (before after : EventObject)
    (fromZone effToZone : Zone) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (evIdx? : Option Nat) (printed : CardDef) :
    let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
    let ts : Nat := g.timestamp + 1
    let g0 :=
      match before.id with
      | some bid => g.stripFromZoneList bid fromZone
      | none => g
    let fresh := materializeMovedObject before after effToZone entersWith evIdx? newId ts printed none
    let g1 := g0.putObject fresh
    let g2 :=
      match before.id with
      | some bid => g1.remapPerpetualEffects bid newId
      | none => g1
    let g' := ({ g2 with
        nextObjectId := max g2.nextObjectId (newId.raw + 1)
        timestamp := max g2.timestamp ts }).insertIntoZoneList newId effToZone libPos
    fresh ∈ g'.objects := by
  intro newId ts g0 fresh g1 g2 g'
  dsimp only [g', g2]
  rw [insertIntoZoneList_preserves_objects]
  dsimp only
  have hrem :
      (match before.id with
       | some bid => g1.remapPerpetualEffects bid newId
       | none => g1).objects = g1.objects := by
    cases before.id with
    | none => rfl
    | some bid => exact remapPerpetualEffects_objects_oz g1 bid newId
  rw [hrem]
  exact putObject_mem_objects_oz g0 fresh

/-- CR 400.3 / 713.8 / 731.3: The `existing? = none` branch of `applyZoneMovedEvent`
(used for meld secondary cards, merged-permanent components, and replay reconstruction)
also clamps `toZone` to `toZone.toOwnerZone after.owner`. -/
theorem applyZoneMovedEvent_fresh_zone_eq_toOwnerZone (g : Game)
    (before after : EventObject) (fromZone toZone : Zone)
    (entersWith : CounterBag) (libPos : Option LibraryPosition) (evIdx? : Option Nat)
    (hnone : before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == fromZone)) = none)
    (hcond : (before.id != after.id || !after.name.isEmpty || !after.types.isEmpty) = true) :
    let g' := g.applyZoneMovedEvent before after fromZone toZone entersWith libPos evIdx?
    ∃ fresh ∈ g'.objects,
      fresh.id = after.id.getD ⟨g.nextObjectId⟩ ∧
      fresh.owner = after.owner ∧
      fresh.zone = toZone.toOwnerZone after.owner := by
  intro g'
  dsimp only [g']
  unfold applyZoneMovedEvent
  dsimp only
  rw [hnone]
  simp only [hcond, ↓reduceIte]
  let effToZone := toZone.toOwnerZone after.owner
  let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
  let ts : Nat := g.timestamp + 1
  refine ⟨_,
    zoneMovedFreshTail_oz g before after fromZone effToZone entersWith libPos evIdx? _,
    materializeMovedObject_id before after effToZone entersWith evIdx? newId ts _ none,
    materializeMovedObject_owner before after effToZone entersWith evIdx? newId ts _ none,
    (materializeMovedObject_zone before after effToZone entersWith evIdx? newId ts _ none).trans
      (Zone.toOwnerZone_idempotent toZone after.owner)⟩

/-- CR 400.3: `applyZoneEvent` on `ZoneEvent.moved` enforces `toOwnerZone` on
every existing object move. -/
theorem applyZoneEvent_moved_existing_toOwnerZone (g : Game)
    (before after : EventObject) (fromZone toZone : Zone)
    (verb : ZoneVerb) (actor : Option PlayerId)
    (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSplit : Bool) (evIdx? : Option Nat) (existing : GameObject)
    (hexist : before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == fromZone)) = some existing) :
    let g' := g.applyZoneEvent (.moved before after fromZone toZone verb actor entersWith libPos meldSplit) evIdx?
    ∃ fresh ∈ g'.objects,
      fresh.id = after.id.getD ⟨g.nextObjectId⟩ ∧
      fresh.owner = after.owner ∧
      fresh.zone = toZone.toOwnerZone after.owner :=
  applyZoneMovedEvent_existing_zone_eq_toOwnerZone g before after fromZone toZone
    entersWith libPos evIdx? existing hexist

/-! ### 5. CR 400.3 / 111 / 405 — `applyZoneCreatedEvent` Enforcement -/

private theorem zoneCreatedTail_oz (g : Game) (fresh : GameObject) (newId : ObjectId) (ts : Nat) :
    let g1 := g.putObject fresh
    let g' := ({ g1 with
        nextObjectId := max g1.nextObjectId (newId.raw + 1)
        timestamp := max g1.timestamp ts }).insertIntoZoneList newId fresh.zone
    fresh ∈ g'.objects := by
  intro g1 g'
  dsimp only [g']
  rw [insertIntoZoneList_preserves_objects]
  exact putObject_mem_objects_oz g fresh

/-- CR 400.3: `applyZoneCreatedEvent` always creates `fresh ∈ g'.objects` with
`zone = object.zone.toOwnerZone object.owner` and `owner = object.owner`. -/
theorem applyZoneCreatedEvent_zone_eq_toOwnerZone (g : Game) (object : EventObject)
    (controller : PlayerId) (evIdx? : Option Nat) :
    let g' := g.applyZoneCreatedEvent object controller evIdx?
    ∃ fresh ∈ g'.objects,
      fresh.id = object.id.getD ⟨g.nextObjectId⟩ ∧
      fresh.owner = object.owner ∧
      fresh.zone = object.zone.toOwnerZone object.owner := by
  intro g'
  dsimp only [g']
  unfold applyZoneCreatedEvent
  dsimp only
  exact ⟨_, zoneCreatedTail_oz g _ (object.id.getD ⟨g.nextObjectId⟩) (g.timestamp + 1), rfl, rfl, rfl⟩

/-- CR 400.3: Whenever `object.zone` is an owned zone (library, hand, or graveyard),
`applyZoneCreatedEvent` places the created object in `object.owner`'s zone. -/
theorem applyZoneCreatedEvent_owned_zone_owner (g : Game) (object : EventObject)
    (controller : PlayerId) (evIdx? : Option Nat)
    (howned : object.zone.isOwned = true) :
    let g' := g.applyZoneCreatedEvent object controller evIdx?
    ∃ fresh ∈ g'.objects,
      fresh.id = object.id.getD ⟨g.nextObjectId⟩ ∧
      fresh.zone.owner? = some fresh.owner := by
  rcases applyZoneCreatedEvent_zone_eq_toOwnerZone g object controller evIdx? with
    ⟨fresh, hmem, hid, howner, hzone⟩
  refine ⟨fresh, hmem, hid, ?_⟩
  rw [hzone, howner]
  exact Zone.toOwnerZone_owner_of_isOwned object.zone object.owner howned

private theorem applyZoneCreatedEvent_players_eq (g : Game) (object : EventObject)
    (controller : PlayerId) (evIdx? : Option Nat) :
    (g.applyZoneCreatedEvent object controller evIdx?).players =
      (g.insertIntoZoneList (object.id.getD ⟨g.nextObjectId⟩)
        (object.zone.toOwnerZone object.owner)).players := by
  unfold applyZoneCreatedEvent
  dsimp only
  apply insertIntoZoneList_players_congr_oz
  exact putObject_players_oz g _

/-- CR 400.3 / 810.5: Creating an object whose snapshot targets `.hand targetP`
inserts it into `object.owner`'s hand and leaves every other seat unchanged. -/
theorem applyZoneCreatedEvent_hand_redirect_isolation (g : Game) (object : EventObject)
    (targetP controller : PlayerId) (evIdx? : Option Nat)
    (hz : object.zone = .hand targetP)
    (howner : object.owner.idx < g.players.size) :
    let newId : ObjectId := object.id.getD ⟨g.nextObjectId⟩
    let g' := g.applyZoneCreatedEvent object controller evIdx?
    ∃ hsz : g'.players.size = g.players.size,
      newId ∈ (g'.players[object.owner.idx]'(hsz ▸ howner)).hand ∧
      (∀ (j : Nat) (hj : j < g.players.size), j ≠ object.owner.idx →
        g'.players[j]'(hsz ▸ hj) = g.players[j]'hj) := by
  have hplEq := applyZoneCreatedEvent_players_eq g object controller evIdx?
  rw [hz, Zone.toOwnerZone_hand] at hplEq
  rcases insertIntoZoneList_hand_updates_owner_only g (object.id.getD ⟨g.nextObjectId⟩)
      object.owner none howner with ⟨hsz, _, hhand, _, _, hother⟩
  refine ⟨by rw [hplEq]; exact hsz, ?_, ?_⟩
  · simp only [hplEq]; exact hhand
  · intro j hj hne; simp only [hplEq]; exact hother j hj hne

/-- CR 400.3 / 810.5: Creating an object whose snapshot targets `.graveyard targetP`
inserts it into `object.owner`'s graveyard and leaves every other seat unchanged. -/
theorem applyZoneCreatedEvent_graveyard_redirect_isolation (g : Game) (object : EventObject)
    (targetP controller : PlayerId) (evIdx? : Option Nat)
    (hz : object.zone = .graveyard targetP)
    (howner : object.owner.idx < g.players.size) :
    let newId : ObjectId := object.id.getD ⟨g.nextObjectId⟩
    let g' := g.applyZoneCreatedEvent object controller evIdx?
    ∃ hsz : g'.players.size = g.players.size,
      newId ∈ (g'.players[object.owner.idx]'(hsz ▸ howner)).graveyard ∧
      (∀ (j : Nat) (hj : j < g.players.size), j ≠ object.owner.idx →
        g'.players[j]'(hsz ▸ hj) = g.players[j]'hj) := by
  have hplEq := applyZoneCreatedEvent_players_eq g object controller evIdx?
  rw [hz, Zone.toOwnerZone_graveyard] at hplEq
  rcases insertIntoZoneList_graveyard_updates_owner_only g (object.id.getD ⟨g.nextObjectId⟩)
      object.owner none howner with ⟨hsz, _, hgy, _, _, hother⟩
  refine ⟨by rw [hplEq]; exact hsz, ?_, ?_⟩
  · simp only [hplEq]; exact hgy
  · intro j hj hne; simp only [hplEq]; exact hother j hj hne

/-- CR 400.3 / 810.5: Creating an object whose snapshot targets `.library targetP`
inserts it into `object.owner`'s library and leaves every other seat unchanged. -/
theorem applyZoneCreatedEvent_library_redirect_isolation (g : Game) (object : EventObject)
    (targetP controller : PlayerId) (evIdx? : Option Nat)
    (hz : object.zone = .library targetP)
    (howner : object.owner.idx < g.players.size) :
    let newId : ObjectId := object.id.getD ⟨g.nextObjectId⟩
    let g' := g.applyZoneCreatedEvent object controller evIdx?
    ∃ hsz : g'.players.size = g.players.size,
      newId ∈ (g'.players[object.owner.idx]'(hsz ▸ howner)).library ∧
      (∀ (j : Nat) (hj : j < g.players.size), j ≠ object.owner.idx →
        g'.players[j]'(hsz ▸ hj) = g.players[j]'hj) := by
  have hplEq := applyZoneCreatedEvent_players_eq g object controller evIdx?
  rw [hz, Zone.toOwnerZone_library] at hplEq
  rcases insertIntoZoneList_library_updates_owner_only g (object.id.getD ⟨g.nextObjectId⟩)
      object.owner none howner with ⟨hsz, hlib, _, _, hother⟩
  refine ⟨by rw [hplEq]; exact hsz, ?_, ?_⟩
  · simp only [hplEq]; exact hlib
  · intro j hj hne; simp only [hplEq]; exact hother j hj hne

/-! ### 6. CR 400.3 / 614.6 / 616.1 — High-Level Replacement, Return-to-Hand, & Interpreter Contracts -/

/-- CR 400.3 / 614.6: `Game.replaceZoneMove` always returns an owner-clamped
destination (`dest.toOwnerZone old.owner = dest`), so no replacement effect can
ever produce a non-owner library, hand, or graveyard destination. -/
theorem replaceZoneMove_dest_toOwnerZone (g : Game) (old : GameObject) (beforeSnap : EventObject)
    (initialDest : Zone) (verb : Option ZoneVerb := none)
    (actor : Option PlayerId := none)
    (libraryPosition : Option LibraryPosition := none)
    (preBattlefield : Option (Array GameObject) := none)
    (applied : Array ReplacementId := #[])
    (cause : Option EventCause := none)
    (lkiController? : Option PlayerId := none) :
    let res := g.replaceZoneMove old beforeSnap initialDest verb actor libraryPosition
      preBattlefield applied cause lkiController?
    res.dest.toOwnerZone old.owner = res.dest := by
  unfold replaceZoneMove
  exact Zone.toOwnerZone_idempotent _ old.owner

/-- CR 400.3 / 614.6: Whenever `Game.replaceZoneMove` produces an owned destination
zone (library, hand, or graveyard), that zone is owned by `old.owner`. -/
theorem replaceZoneMove_owned_dest_owner (g : Game) (old : GameObject) (beforeSnap : EventObject)
    (initialDest : Zone) (verb : Option ZoneVerb := none)
    (actor : Option PlayerId := none)
    (libraryPosition : Option LibraryPosition := none)
    (preBattlefield : Option (Array GameObject) := none)
    (applied : Array ReplacementId := #[])
    (cause : Option EventCause := none)
    (lkiController? : Option PlayerId := none)
    (howned : (g.replaceZoneMove old beforeSnap initialDest verb actor libraryPosition
      preBattlefield applied cause lkiController?).dest.isOwned = true) :
    (g.replaceZoneMove old beforeSnap initialDest verb actor libraryPosition
      preBattlefield applied cause lkiController?).dest.owner? = some old.owner := by
  have hidem := replaceZoneMove_dest_toOwnerZone g old beforeSnap initialDest verb actor
    libraryPosition preBattlefield applied cause lkiController?
  dsimp only at hidem
  rw [← hidem]
  exact Zone.toOwnerZone_owner_of_isOwned _ old.owner howned

/-- CR 400.3 / 614.6: `Game.replaceZoneMove` clamps `initialDest` to `old.owner`
*before* running the CR 616.1 replacement loop, so evaluating replacements for
any non-owner library, hand, or graveyard produces the exact same result as
evaluating replacements for `initialDest.toOwnerZone old.owner`. -/
theorem replaceZoneMove_clamps_initialDest (g : Game) (old : GameObject) (beforeSnap : EventObject)
    (initialDest : Zone) (verb : Option ZoneVerb := none)
    (actor : Option PlayerId := none)
    (libraryPosition : Option LibraryPosition := none)
    (preBattlefield : Option (Array GameObject) := none)
    (applied : Array ReplacementId := #[])
    (cause : Option EventCause := none)
    (lkiController? : Option PlayerId := none) :
    g.replaceZoneMove old beforeSnap initialDest verb actor libraryPosition
        preBattlefield applied cause lkiController? =
      g.replaceZoneMove old beforeSnap (initialDest.toOwnerZone old.owner) verb actor
        libraryPosition preBattlefield applied cause lkiController? := by
  unfold replaceZoneMove
  rw [Zone.toOwnerZone_idempotent]

/-- CR 400.3: Replacement evaluation for moving `old` to any player's hand is
identical to evaluating for `old.owner`'s hand. -/
theorem replaceZoneMove_hand_independent_of_dest_player (g : Game) (old : GameObject)
    (beforeSnap : EventObject) (p : PlayerId) (verb : Option ZoneVerb := none)
    (actor : Option PlayerId := none) (libraryPosition : Option LibraryPosition := none)
    (preBattlefield : Option (Array GameObject) := none)
    (applied : Array ReplacementId := #[]) (cause : Option EventCause := none)
    (lkiController? : Option PlayerId := none) :
    g.replaceZoneMove old beforeSnap (.hand p) verb actor libraryPosition
        preBattlefield applied cause lkiController? =
      g.replaceZoneMove old beforeSnap (.hand old.owner) verb actor libraryPosition
        preBattlefield applied cause lkiController? :=
  replaceZoneMove_clamps_initialDest g old beforeSnap (.hand p) verb actor libraryPosition
    preBattlefield applied cause lkiController?

/-- CR 400.3: Replacement evaluation for moving `old` to any player's library is
identical to evaluating for `old.owner`'s library. -/
theorem replaceZoneMove_library_independent_of_dest_player (g : Game) (old : GameObject)
    (beforeSnap : EventObject) (p : PlayerId) (verb : Option ZoneVerb := none)
    (actor : Option PlayerId := none) (libraryPosition : Option LibraryPosition := none)
    (preBattlefield : Option (Array GameObject) := none)
    (applied : Array ReplacementId := #[]) (cause : Option EventCause := none)
    (lkiController? : Option PlayerId := none) :
    g.replaceZoneMove old beforeSnap (.library p) verb actor libraryPosition
        preBattlefield applied cause lkiController? =
      g.replaceZoneMove old beforeSnap (.library old.owner) verb actor libraryPosition
        preBattlefield applied cause lkiController? :=
  replaceZoneMove_clamps_initialDest g old beforeSnap (.library p) verb actor libraryPosition
    preBattlefield applied cause lkiController?

/-- CR 400.3: Replacement evaluation for moving `old` to any player's graveyard is
identical to evaluating for `old.owner`'s graveyard (so owner-scoped graveyard
replacements like *Wheel of Sun and Moon* or opponent-graveyard replacements
check `old.owner`, not a non-owner controller). -/
theorem replaceZoneMove_graveyard_independent_of_dest_player (g : Game) (old : GameObject)
    (beforeSnap : EventObject) (p : PlayerId) (verb : Option ZoneVerb := none)
    (actor : Option PlayerId := none) (libraryPosition : Option LibraryPosition := none)
    (preBattlefield : Option (Array GameObject) := none)
    (applied : Array ReplacementId := #[]) (cause : Option EventCause := none)
    (lkiController? : Option PlayerId := none) :
    g.replaceZoneMove old beforeSnap (.graveyard p) verb actor libraryPosition
        preBattlefield applied cause lkiController? =
      g.replaceZoneMove old beforeSnap (.graveyard old.owner) verb actor libraryPosition
        preBattlefield applied cause lkiController? :=
  replaceZoneMove_clamps_initialDest g old beforeSnap (.graveyard p) verb actor libraryPosition
    preBattlefield applied cause lkiController?

/-- CR 400.3: `Game.returnToHand` ignores any caller-supplied destination player
`to` and always returns `id` to its owner's hand. -/
theorem returnToHand_independent_of_to (g : Game) (id : ObjectId) (to1 to2 : PlayerId)
    (cause : Option EventCause := none) :
    g.returnToHand id to1 cause = g.returnToHand id to2 cause := by
  unfold returnToHand
  rfl

/-- CR 400.3: When `g.findObject? id = some o`, `Game.returnToHand id to cause`
equals `Game.returnToHand id o.owner cause`. -/
theorem returnToHand_eq_owner (g : Game) (id : ObjectId) (to : PlayerId) (o : GameObject)
    (_hfind : g.findObject? id = some o) (cause : Option EventCause := none) :
    g.returnToHand id to cause = g.returnToHand id o.owner cause :=
  returnToHand_independent_of_to g id to o.owner cause

/-- CR 400.3: `finishLibraryPlacement` always places `o` into `o.owner`'s library
(and shuffles `o.owner`'s library when applicable), regardless of `whose`. -/
theorem finishLibraryPlacement_independent_of_whose (g : Game) (env : EvalEnv) (o : GameObject)
    (whose1 whose2 : DestOwnerSpec) (pos : LibraryPosSpec) (verb : ZoneVerb)
    (mods : MoveMods) (cause : EventCause) :
    finishLibraryPlacement g env o whose1 pos verb mods cause =
      finishLibraryPlacement g env o whose2 pos verb mods cause := by
  unfold finishLibraryPlacement
  rfl

/-- CR 400.3: `moveOneObject` to any `.hand toWho` destination is independent of
`toWho`, always sending `o` to `o.owner`'s hand. -/
theorem moveOneObject_hand_independent_of_toWho (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (o : GameObject) (toWho1 toWho2 : DestOwnerSpec) (verb : ZoneVerb)
    (mods : MoveMods) (cause : EventCause)
    (discardChooser? : Option PlayerId := none) (coEnteringIds : Array ObjectId := #[]) :
    moveOneObject g env ctx o (.hand toWho1) verb mods cause discardChooser? coEnteringIds =
      moveOneObject g env ctx o (.hand toWho2) verb mods cause discardChooser? coEnteringIds := by
  unfold moveOneObject
  rfl

/-- CR 400.3: On any non-stack object `o`, `moveOneObject` to `.hand toWho`
delegates directly to `g.returnToHand o.id o.owner`. -/
theorem moveOneObject_hand_nonStack_eq_returnToHand (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (o : GameObject) (toWho : DestOwnerSpec) (verb : ZoneVerb)
    (mods : MoveMods) (cause : EventCause)
    (discardChooser? : Option PlayerId := none) (coEnteringIds : Array ObjectId := #[])
    (hns : o.zone ≠ .stack) :
    moveOneObject g env ctx o (.hand toWho) verb mods cause discardChooser? coEnteringIds =
      (g.returnToHand o.id o.owner (cause := some cause), none) := by
  unfold moveOneObject
  have hbeq : (o.zone == .stack) = false := by
    cases hz : o.zone with
    | stack => exact absurd hz hns
    | library _ | hand _ | battlefield | graveyard _ | exile | command | ante | outside _ => rfl
  simp [hbeq]

/-- CR 400.3: On a stack object `o`, `moveOneObject` to `.hand toWho` delegates
directly to `g.returnStackSpell o.id` (which returns the spell to `o.owner`'s hand). -/
theorem moveOneObject_hand_stack_eq_returnStackSpell (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (o : GameObject) (toWho : DestOwnerSpec) (verb : ZoneVerb)
    (mods : MoveMods) (cause : EventCause)
    (discardChooser? : Option PlayerId := none) (coEnteringIds : Array ObjectId := #[])
    (hstk : o.zone = .stack) :
    moveOneObject g env ctx o (.hand toWho) verb mods cause discardChooser? coEnteringIds =
      (g.returnStackSpell o.id, none) := by
  unfold moveOneObject
  have hbeq : (Zone.stack == Zone.stack) = true := rfl
  simp [hstk, hbeq]

/-- CR 400.3: `moveOneObject` to `.library whose pos false` (non-top/bottom-choice
library placement) is independent of `whose`, always placing `o` into `o.owner`'s library. -/
theorem moveOneObject_library_nonBottomChoice_independent_of_whose (g : Game) (env : EvalEnv)
    (ctx : InterpCtx) (o : GameObject) (whose1 whose2 : DestOwnerSpec) (pos : LibraryPosSpec)
    (verb : ZoneVerb) (mods : MoveMods) (cause : EventCause)
    (discardChooser? : Option PlayerId := none) (coEnteringIds : Array ObjectId := #[]) :
    moveOneObject g env ctx o (.library whose1 pos false) verb mods cause discardChooser? coEnteringIds =
      moveOneObject g env ctx o (.library whose2 pos false) verb mods cause discardChooser? coEnteringIds := by
  unfold moveOneObject
  simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [finishLibraryPlacement_independent_of_whose g env o whose1 whose2 pos verb mods cause]

/-- CR 400.3: In its final move phase (`remainingTypes = #[]`), `stepTakeOnePerCardType`
moving chosen cards to `.hand toWho` is completely independent of `toWho` (both destination
zone and log message always use `o.owner`). -/
theorem stepTakeOnePerCardType_move_hand_independent_of_toWho (g : Game) (p : PlayerId)
    (revealedIds takenIds : Array ObjectId) (toWho1 toWho2 : DestOwnerSpec)
    (rest : RestPlacement) (cause : EventCause) :
    g.stepTakeOnePerCardType p #[] revealedIds takenIds (.hand toWho1) rest cause =
      g.stepTakeOnePerCardType p #[] revealedIds takenIds (.hand toWho2) rest cause := by
  unfold stepTakeOnePerCardType
  rfl

/-- CR 400.3: In its final move phase (`remainingTypes = #[]`), `stepTakeOnePerCardType`
moving chosen cards to `.library whose pos opt` is completely independent of `whose`
(both destination zone and log message always use `o.owner`). -/
theorem stepTakeOnePerCardType_move_library_independent_of_whose (g : Game) (p : PlayerId)
    (revealedIds takenIds : Array ObjectId) (whose1 whose2 : DestOwnerSpec)
    (pos1 pos2 : LibraryPosSpec) (opt1 opt2 : Bool)
    (rest : RestPlacement) (cause : EventCause) :
    g.stepTakeOnePerCardType p #[] revealedIds takenIds (.library whose1 pos1 opt1) rest cause =
      g.stepTakeOnePerCardType p #[] revealedIds takenIds (.library whose2 pos2 opt2) rest cause := by
  unfold stepTakeOnePerCardType
  rfl

/-- CR 400.3: In its final move phase (`remainingPairs = #[]`), `stepTakeOnePerExactColorPair`
moving chosen cards to `.hand toWho` is completely independent of `toWho` (both destination
zone and log message always use `o.owner`). -/
theorem stepTakeOnePerExactColorPair_move_hand_independent_of_toWho (g : Game) (p : PlayerId)
    (revealedIds takenIds : Array ObjectId) (toWho1 toWho2 : DestOwnerSpec)
    (rest : RestPlacement) (cause : EventCause) :
    g.stepTakeOnePerExactColorPair p #[] revealedIds takenIds (.hand toWho1) rest cause =
      g.stepTakeOnePerExactColorPair p #[] revealedIds takenIds (.hand toWho2) rest cause := by
  unfold stepTakeOnePerExactColorPair
  rfl

/-- CR 400.3: In its final move phase (`remainingPairs = #[]`), `stepTakeOnePerExactColorPair`
moving chosen cards to `.library whose pos opt` is completely independent of `whose`
(both destination zone and log message always use `o.owner`). -/
theorem stepTakeOnePerExactColorPair_move_library_independent_of_whose (g : Game) (p : PlayerId)
    (revealedIds takenIds : Array ObjectId) (whose1 whose2 : DestOwnerSpec)
    (pos1 pos2 : LibraryPosSpec) (opt1 opt2 : Bool)
    (rest : RestPlacement) (cause : EventCause) :
    g.stepTakeOnePerExactColorPair p #[] revealedIds takenIds (.library whose1 pos1 opt1) rest cause =
      g.stepTakeOnePerExactColorPair p #[] revealedIds takenIds (.library whose2 pos2 opt2) rest cause := by
  unfold stepTakeOnePerExactColorPair
  rfl

private theorem playerId_beq_self_oz (p : PlayerId) : (p == p) = true := by
  cases p with
  | mk i => exact Nat.beq_refl i

private theorem playerId_beq_false_of_ne_oz {q p : PlayerId} (hne : q ≠ p) :
    (q == p) = false := by
  cases q with
  | mk iq =>
    cases p with
    | mk ip =>
      have hnat : iq ≠ ip := fun h => hne (congrArg PlayerId.mk h)
      exact show (iq == ip) = false from beq_false_of_ne hnat

/-- CR 400.3 / 401.4: Looking up the primary player's placed count returns `placedCount`. -/
theorem ownerPlacedCount_primary (p : PlayerId) (placedCount : Nat)
    (extraPlaced : Array (PlayerId × Nat)) :
    ownerPlacedCount p p placedCount extraPlaced = placedCount := by
  unfold ownerPlacedCount
  simp [playerId_beq_self_oz]

/-- CR 400.3 / 401.4: Incrementing the primary player's placed count increments
`placedCount` and leaves `extraPlaced` untouched. -/
theorem bumpOwnerPlacedCount_primary (p : PlayerId) (placedCount : Nat)
    (extraPlaced : Array (PlayerId × Nat)) :
    bumpOwnerPlacedCount (some p) (some p) placedCount extraPlaced =
      (placedCount + 1, extraPlaced) := by
  unfold bumpOwnerPlacedCount
  simp [playerId_beq_self_oz]

/-- CR 400.3 / 401.4: Incrementing a non-primary owner `q ≠ p`'s placed count
never modifies `p`'s primary `placedCount`. -/
theorem bumpOwnerPlacedCount_other_preserves_primary (p q : PlayerId) (hne : q ≠ p)
    (placedCount : Nat) (extraPlaced : Array (PlayerId × Nat)) :
    (bumpOwnerPlacedCount (some p) (some q) placedCount extraPlaced).1 = placedCount := by
  unfold bumpOwnerPlacedCount
  have hbeq : (q == p) = false := playerId_beq_false_of_ne_oz hne
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-- CR 400.3 / 401.4: Bumping a non-primary owner `q ≠ p` from empty `extraPlaced`
records `#[(q, 1)]` without altering `placedCount`. -/
theorem bumpOwnerPlacedCount_other_empty (p q : PlayerId) (hne : q ≠ p)
    (placedCount : Nat) :
    bumpOwnerPlacedCount (some p) (some q) placedCount #[] = (placedCount, #[(q, 1)]) := by
  unfold bumpOwnerPlacedCount
  have hbeq : (q == p) = false := playerId_beq_false_of_ne_oz hne
  simp [hbeq]

/-- CR 400.3 / 401.4: After bumping a non-primary owner `q ≠ p` once from empty
`extraPlaced`, querying `q`'s offset yields `1` while `p`'s offset stays `placedCount`. -/
theorem ownerPlacedCount_bump_other_empty (p q : PlayerId) (hne : q ≠ p)
    (placedCount : Nat) :
    let res := bumpOwnerPlacedCount (some p) (some q) placedCount #[]
    ownerPlacedCount p q res.1 res.2 = 1 ∧ ownerPlacedCount p p res.1 res.2 = placedCount := by
  rw [bumpOwnerPlacedCount_other_empty p q hne placedCount]
  dsimp only
  have hbeq : (q == p) = false := playerId_beq_false_of_ne_oz hne
  refine ⟨?_, ownerPlacedCount_primary p placedCount #[(q, 1)]⟩
  unfold ownerPlacedCount
  simp [hbeq, playerId_beq_self_oz]

/-- CR 400.3 / 616.1: When `moveIdsInOrderLoop` is invoked while already paused on
`Pending.chooseReplacement`, it chains a `PostStep.moveIdsInOrderLoop` preserving
both `placedCount` and per-owner `extraPlaced` verbatim. -/
theorem moveIdsInOrderLoop_paused_preserves_extraPlaced (g : Game)
    (ids : Array ObjectId) (dest : Zone) (log : String) (cause : Option EventCause)
    (placedCount : Nat) (prevMoved : Option (ObjectId × Zone))
    (extraPlaced : Array (PlayerId × Nat))
    (chooser : PlayerId) (choices : Array ReplacementId)
    (hpaused : g.pending = .chooseReplacement chooser choices) :
    g.moveIdsInOrderLoop ids dest log cause placedCount prevMoved extraPlaced =
      g.chainWork (.finishPostStep (.moveIdsInOrderLoop ids dest log cause placedCount prevMoved extraPlaced)) := by
  unfold moveIdsInOrderLoop
  simp [hpaused]

end Game
end Mtg.Engine
