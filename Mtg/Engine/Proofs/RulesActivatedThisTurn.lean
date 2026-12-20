import Mtg.Engine.Card.ExprTraverse
import Mtg.Engine.Game.Layers.EvalExpr
import Mtg.Engine.Proofs.CardAstExprFold
import Mtg.Engine.Proofs.CardAstExprTransform

/-!
# CR 700.10 "Activated This Turn" Contracts (`Mtg.Engine.Proofs.RulesActivatedThisTurn`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 700.10**
(*"Some cards refer to a permanent 'that was activated this turn.' This means
that the permanent was the source of an ability that was activated this turn,
regardless of whether that permanent still has that activated ability or the
player who activated it is still in the game."*):

- **Card AST, `ExprFold`, `ExprTransform`, & Layer-3 `HasTextChange` (CR 612.2 / 613.1c)**:
  - `activatedThisTurn_applyTextChanges_empty`, `history_activatedThisTurn_applyTextChanges_empty`,
    `not_history_activatedThisTurn_applyTextChanges_empty`,
    `foldObjectHistoryPred_activatedThisTurn`, `mapObjectHistoryPred_activatedThisTurn`,
    `id_mapObjectHistoryPred_activatedThisTurn`.
- **CR 700.10 / 110.1 / 114.5 / 602.2 / 605.3b Single-Event Characterizations (`GameEvent.isPermanentAbilityActivated`)**:
  - `isPermanentAbilityActivated_iff`, `isPermanentAbilityActivated_of_nonMana`,
    `isPermanentAbilityActivated_of_mana`, `isPermanentAbilityActivated_player_indep`,
    `isPermanentAbilityActivated_false_of_other_id`,
    `isPermanentAbilityActivated_false_of_none_id`,
    `isPermanentAbilityActivated_false_of_nonBattlefield`,
    `isPermanentAbilityActivated_false_of_spellCast`,
    `isPermanentAbilityActivated_false_of_triggered`,
    `isPermanentAbilityActivated_false_of_triggerPutOnStack`,
    `isPermanentAbilityActivated_false_of_stackCopy`,
    `isPermanentAbilityActivated_false_of_turnedFaceUp`,
    `isPermanentAbilityActivated_false_of_doorChanged`,
    `isPermanentAbilityActivated_false_of_moved`,
    `isPermanentAbilityActivated_false_of_engine`.
- **Universal Turn-Range Recurrences, Persistence, & Isolation (`GameEvent.permanentWasActivatedThisTurn`)**:
  - `permanentWasActivatedThisTurn_empty`, `permanentWasActivatedThisTurn_iff_exists`,
    `permanentWasActivatedThisTurn_push`, `permanentWasActivatedThisTurn_mono_push`,
    `permanentWasActivatedThisTurn_push_non_activation_eq`,
    `permanentWasActivatedThisTurn_push_continuous_effect_eq` (CR 700.10 ability-loss persistence),
    `permanentWasActivatedThisTurn_push_player_left_eq` (CR 700.10 / 800.4a departed-activator persistence),
    `permanentWasActivatedThisTurn_push_stack_resolved_eq` (resolved-ability persistence),
    `permanentWasActivatedThisTurn_push_stack_removed_eq` (fizzled/removed-ability persistence),
    `permanentWasActivatedThisTurn_singleton_activated`,
    `permanentWasActivatedThisTurn_other_turn_false`,
    `permanentWasActivatedThisTurn_other_id_false`.
- **Runtime `Game`, `EvalExpr`, & Layer 4 Evaluation Contracts**:
  - `Game.wasActivatedThisTurn_eq`, `evalObjectPredWith_activatedThisTurn`,
    `evalObjectPredWith_live_activatedThisTurn`,
    `evalObjectPredWith_live_nonBattlefield_activatedThisTurn`,
    `evalObjectPredWith_lki_activatedThisTurn`,
    `evalObjectPredWith_not_activatedThisTurn`,
    `evalObjPredL4_activatedThisTurn`, `evalObjPredL4_not_activatedThisTurn`,
    `evalCondL4_this_activatedThisTurn`, `evalCondL4_not_this_activatedThisTurn`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdAct : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqPlayerIdAct : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqZoneAct : LawfulBEq Zone where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl
      | (rename_i x y; change (x == y) = true at h; exact congrArg _ (beq_iff_eq.mp h))
      | (change false = true at h; cases h)
  rfl {a} := by
    cases a <;> first | rfl | (rename_i x; exact beq_self_eq_true x)

/-! ### 1. Card AST, `ExprFold`, `ExprTransform`, & Layer-3 `HasTextChange` (CR 612.2 / 613.1c) -/

/-- CR 612.2 / 613.1c: Empty Layer-3 text-change list leaves `ObjectHistoryPred.activatedThisTurn`
unchanged. -/
theorem activatedThisTurn_applyTextChanges_empty :
    HasTextChange.applyTextChanges #[] ObjectHistoryPred.activatedThisTurn =
      .activatedThisTurn := rfl

/-- CR 612.2 / 613.1c: Empty Layer-3 text-change list leaves `ObjectPred.history .activatedThisTurn`
unchanged. -/
theorem history_activatedThisTurn_applyTextChanges_empty :
    HasTextChange.applyTextChanges #[] (ObjectPred.history .activatedThisTurn) =
      .history .activatedThisTurn := rfl

/-- CR 612.2 / 613.1c: Empty Layer-3 text-change list leaves
`ObjectPred.not (.history .activatedThisTurn)` unchanged. -/
theorem not_history_activatedThisTurn_applyTextChanges_empty :
    HasTextChange.applyTextChanges #[] (ObjectPred.not (.history .activatedThisTurn)) =
      .not (.history .activatedThisTurn) := rfl

theorem foldObjectHistoryPred_activatedThisTurn {α : Type} (f : ExprFold α) (acc : α) :
    f.foldObjectHistoryPred acc .activatedThisTurn =
      f.foldObjectHistoryPredLeaf acc .activatedThisTurn := by
  unfold ExprFold.foldObjectHistoryPred; rfl

theorem mapObjectHistoryPred_activatedThisTurn (tr : ExprTransform) :
    tr.mapObjectHistoryPred .activatedThisTurn = .activatedThisTurn := by
  unfold ExprTransform.mapObjectHistoryPred; rfl

theorem id_mapObjectHistoryPred_activatedThisTurn :
    ({} : ExprTransform).mapObjectHistoryPred .activatedThisTurn = .activatedThisTurn := by
  unfold ExprTransform.mapObjectHistoryPred; rfl

/-! ### 2. CR 700.10 / 110.1 / 114.5 / 602.2 / 605.3b `GameEvent.isPermanentAbilityActivated` -/

namespace GameEvent

/-- Exact single-event characterization of CR 700.10: `e` records that permanent `id`
on the battlefield was the source of an activated ability (non-mana, loyalty, or mana). -/
theorem isPermanentAbilityActivated_iff (id : ObjectId) (e : GameEvent) :
    e.isPermanentAbilityActivated id = true ↔
      ∃ ab src p kind,
        e.change = .rules (.cast (.abilityActivated ab src p kind)) ∧
          src.id = some id ∧
          src.zone = .battlefield := by
  unfold isPermanentAbilityActivated
  cases hch : e.change with
  | engine _ => simp
  | rules rc =>
    cases rc with
    | cast cc =>
      cases cc with
      | abilityActivated ab src p kind =>
        simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨hid, hzone⟩
          exact ⟨ab, src, p, kind, rfl, hid, hzone⟩
        · rintro ⟨_, _, _, _, hEq, hid, hzone⟩
          cases hEq
          exact ⟨hid, hzone⟩
      | proposed _ _ _ _ | announced _ _ _ _ | targeted _ _ _ _ | spellCast _ _ _ => simp
    | zone _ | permanent _ | player _ | combat _ | damage _ | life _ | stackObject _
    | continuousEffect _ | delayedTrigger _ | triggerQueue _ | turn _ => simp

/-- CR 700.10 / 602.2 / 606: Any non-mana activated ability (including a planeswalker
loyalty ability) whose source was `id` on the battlefield satisfies
`isPermanentAbilityActivated id`. -/
theorem isPermanentAbilityActivated_of_nonMana (turn : Nat) (id ab : ObjectId)
    (src : EventObject) (p : PlayerId)
    (loyalty : Option Int) (isEquip isPowerUp isBoast : Bool) (abilityIdx : Option Nat)
    (isExhaust hasXInManaCost : Bool) (cause : EventCause) (bid : Option BatchId)
    (hid : src.id = some id) (hzone : src.zone = .battlefield) :
    isPermanentAbilityActivated id
      (.rules turn (.cast (.abilityActivated ab src p
        (.nonMana loyalty isEquip isPowerUp isBoast abilityIdx isExhaust hasXInManaCost)))
        cause bid) = true := by
  rw [isPermanentAbilityActivated_iff]
  exact ⟨ab, src, p,
    .nonMana loyalty isEquip isPowerUp isBoast abilityIdx isExhaust hasXInManaCost,
    rfl, hid, hzone⟩

/-- CR 700.10 / 605.1a / 605.3b: Any activated mana ability whose source was `id` on
the battlefield satisfies `isPermanentAbilityActivated id`. -/
theorem isPermanentAbilityActivated_of_mana (turn : Nat) (id ab : ObjectId)
    (src : EventObject) (p : PlayerId) (abilityIdx : Option Nat)
    (isPowerUp isExhaust isTapped : Bool) (cause : EventCause) (bid : Option BatchId)
    (hid : src.id = some id) (hzone : src.zone = .battlefield) :
    isPermanentAbilityActivated id
      (.rules turn (.cast (.abilityActivated ab src p (.mana abilityIdx isPowerUp isExhaust isTapped)))
        cause bid) = true := by
  rw [isPermanentAbilityActivated_iff]
  exact ⟨ab, src, p, .mana abilityIdx isPowerUp isExhaust isTapped, rfl, hid, hzone⟩

/-- CR 700.10: Whether permanent `id` was activated is independent of which player
activated the ability. -/
theorem isPermanentAbilityActivated_player_indep (turn : Nat) (id ab : ObjectId)
    (src : EventObject) (p q : PlayerId) (kind : ActivationKind)
    (cause : EventCause) (bid : Option BatchId) :
    isPermanentAbilityActivated id
        (.rules turn (.cast (.abilityActivated ab src p kind)) cause bid) =
      isPermanentAbilityActivated id
        (.rules turn (.cast (.abilityActivated ab src q kind)) cause bid) := rfl

/-- CR 700.10 / 114.5 / 400.7: An activated ability of a different object (such as an
emblem created by a planeswalker or a prior-zone object before a zone change) does not
count as activating `id`. -/
theorem isPermanentAbilityActivated_false_of_other_id (turn : Nat) (id other : ObjectId)
    (hne : other ≠ id) (ab : ObjectId) (src : EventObject) (p : PlayerId)
    (kind : ActivationKind) (cause : EventCause) (bid : Option BatchId)
    (hid : src.id = some other) :
    isPermanentAbilityActivated id
      (.rules turn (.cast (.abilityActivated ab src p kind)) cause bid) = false := by
  have hbeq : (some other == some id) = false := by
    apply beq_false_of_ne
    intro h
    exact hne (Option.some.inj h)
  simp [isPermanentAbilityActivated, GameEvent.change, hid, hbeq]

theorem isPermanentAbilityActivated_false_of_none_id (turn : Nat) (id ab : ObjectId)
    (src : EventObject) (p : PlayerId) (kind : ActivationKind)
    (cause : EventCause) (bid : Option BatchId) (hid : src.id = none) :
    isPermanentAbilityActivated id
      (.rules turn (.cast (.abilityActivated ab src p kind)) cause bid) = false := by
  simp [isPermanentAbilityActivated, GameEvent.change, hid]

/-- CR 700.10 / 110.1 / 114.5: Abilities activated from non-battlefield zones (hand,
graveyard, exile, stack, or command-zone emblems) are not permanent activations. -/
theorem isPermanentAbilityActivated_false_of_nonBattlefield (turn : Nat) (id ab : ObjectId)
    (src : EventObject) (p : PlayerId) (kind : ActivationKind)
    (cause : EventCause) (bid : Option BatchId) (hzone : src.zone ≠ .battlefield) :
    isPermanentAbilityActivated id
      (.rules turn (.cast (.abilityActivated ab src p kind)) cause bid) = false := by
  have hbeq : (src.zone == .battlefield) = false := beq_false_of_ne hzone
  simp [isPermanentAbilityActivated, GameEvent.change, hbeq]

/-- CR 601.2: Casting a spell does not satisfy `isPermanentAbilityActivated`. -/
theorem isPermanentAbilityActivated_false_of_spellCast (turn : Nat) (id : ObjectId)
    (spell : EventObject) (p : PlayerId) (fromZone : Zone)
    (cause : EventCause) (bid : Option BatchId) :
    isPermanentAbilityActivated id
      (.rules turn (.cast (.spellCast spell p fromZone)) cause bid) = false := rfl

/-- CR 603: Triggered abilities firing or going on the stack do not satisfy
`isPermanentAbilityActivated`. -/
theorem isPermanentAbilityActivated_false_of_triggered (turn : Nat) (id : ObjectId)
    (src : EventObject) (ctrl : PlayerId) (ability : TriggeredAbility) (origin : BatchId)
    (causedByAttack : Bool) (cause : EventCause) (bid : Option BatchId) :
    isPermanentAbilityActivated id
      (.rules turn (.triggerQueue (.triggered src ctrl ability origin causedByAttack)) cause bid) = false := rfl

theorem isPermanentAbilityActivated_false_of_triggerPutOnStack (turn : Nat) (id stObj : ObjectId)
    (src : EventObject) (ctrl : PlayerId) (spec : StackTriggerSpec)
    (cause : EventCause) (bid : Option BatchId) :
    isPermanentAbilityActivated id
      (.rules turn (.triggerQueue (.putOnStack stObj src ctrl spec)) cause bid) = false := rfl

/-- CR 707.10: Copying a spell or activated ability on the stack does not activate a
permanent's ability. -/
theorem isPermanentAbilityActivated_false_of_stackCopy (turn : Nat) (id orig : ObjectId)
    (copy : EventObject) (p : PlayerId) (cause : EventCause) (bid : Option BatchId) :
    isPermanentAbilityActivated id
      (.rules turn (.stackObject (.copied orig copy p)) cause bid) = false := rfl

/-- CR 116.2b: Turning a face-down permanent face up is a special action, not an
activated ability. -/
theorem isPermanentAbilityActivated_false_of_turnedFaceUp (turn : Nat) (id : ObjectId)
    (obj : EventObject) (cause : EventCause) (bid : Option BatchId) :
    isPermanentAbilityActivated id
      (.rules turn (.permanent (.turnedFaceUp obj)) cause bid) = false := rfl

/-- CR 116.2m / 709.5e: Unlocking a Room door is a special action, not an activated ability. -/
theorem isPermanentAbilityActivated_false_of_doorChanged (turn : Nat) (id : ObjectId)
    (obj : EventObject) (rightDoor unlocked fullyUnlocked : Bool) (actor : Option PlayerId)
    (cause : EventCause) (bid : Option BatchId) :
    isPermanentAbilityActivated id
      (.rules turn (.permanent (.doorChanged obj rightDoor unlocked fullyUnlocked actor))
        cause bid) = false := rfl

/-- CR 305.1 / 400.7: Zone transitions (including playing a land or blinking) do not
satisfy `isPermanentAbilityActivated`. -/
theorem isPermanentAbilityActivated_false_of_moved (turn : Nat) (id : ObjectId)
    (before after : EventObject) (fromZone toZone : Zone) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId) :
    isPermanentAbilityActivated id
      (.rules turn (.zone (.moved before after fromZone toZone verb actor entersWith libPos meldSec))
        cause bid) = false := rfl

theorem isPermanentAbilityActivated_false_of_engine (turn : Nat) (id : ObjectId)
    (ec : EngineChange) (bid : Option BatchId) :
    isPermanentAbilityActivated id (.engine turn ec bid) = false := rfl

/-! ### 3. Universal Turn-Range Recurrences, Persistence, & Isolation -/

private def anyList (l : List Nat) (f : (i : Nat) → i ∈ l → Bool) : Bool :=
  match Id.run (forIn' l ((none : Option Bool), ()) fun i hi _ =>
    if f i hi then pure (ForInStep.done (some true, ()))
    else pure (ForInStep.yield (none, ()))) |>.1 with
  | some r => r
  | none => false

private theorem anyList_nil (f : (i : Nat) → i ∈ [] → Bool) : anyList [] f = false := rfl

private theorem anyList_cons (a : Nat) (t : List Nat) (f : (i : Nat) → i ∈ a :: t → Bool) :
    anyList (a :: t) f =
      if f a List.mem_cons_self then true
      else anyList t (fun i hi => f i (List.mem_cons_of_mem a hi)) := by
  unfold anyList
  simp only [List.forIn'_cons]
  cases h : f a List.mem_cons_self <;> rfl

private theorem anyList_iff_exists (l : List Nat) (f : (i : Nat) → i ∈ l → Bool) :
    anyList l f = true ↔ ∃ i, ∃ (hi : i ∈ l), f i hi = true := by
  induction l with
  | nil => simp [anyList_nil]
  | cons a t ih =>
    rw [anyList_cons]
    cases h : f a List.mem_cons_self
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun i hi => f i (List.mem_cons_of_mem a hi))]
      constructor
      · rintro ⟨i, hi, hfi⟩
        exact ⟨i, List.mem_cons_of_mem a hi, hfi⟩
      · rintro ⟨i, hi, hfi⟩
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact absurd hfi (by rw [h]; decide)
        · exact ⟨i, hmem, hfi⟩
    · simp only [↓reduceIte, true_iff]
      exact ⟨a, List.mem_cons_self, h⟩

private theorem anyList_append (l1 l2 : List Nat) (f : (i : Nat) → i ∈ l1 ++ l2 → Bool) :
    anyList (l1 ++ l2) f =
      (anyList l1 (fun i hi => f i (List.mem_append_left l2 hi)) ||
        anyList l2 (fun i hi => f i (List.mem_append_right l1 hi))) := by
  apply Bool.eq_iff_iff.mpr
  rw [anyList_iff_exists, Bool.or_eq_true, anyList_iff_exists, anyList_iff_exists]
  constructor
  · rintro ⟨i, hi, hfi⟩
    rcases List.mem_append.mp hi with h1 | h2
    · exact Or.inl ⟨i, h1, hfi⟩
    · exact Or.inr ⟨i, h2, hfi⟩
  · rintro (⟨i, h1, hfi⟩ | ⟨i, h2, hfi⟩)
    · exact ⟨i, List.mem_append_left l2 h1, hfi⟩
    · exact ⟨i, List.mem_append_right l1 h2, hfi⟩

private theorem range_size_eq (lo stop : Nat) : [lo:stop].size = stop - lo := by
  simp [Std.Legacy.Range.size]

private theorem forIn'_id_congr {α : Type} (l : List Nat) (init : α)
    (f g : (i : Nat) → i ∈ l → α → Id (ForInStep α))
    (h : ∀ i (hi : i ∈ l) acc, f i hi acc = g i hi acc) :
    Id.run (forIn' l init f) = Id.run (forIn' l init g) := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.forIn'_cons]
    rw [h a List.mem_cons_self init]
    cases g a List.mem_cons_self init with
    | done b => rfl
    | yield b =>
      exact ih b
        (fun i hi acc => f i (List.mem_cons_of_mem a hi) acc)
        (fun i hi acc => g i (List.mem_cons_of_mem a hi) acc)
        (fun i hi acc => h i (List.mem_cons_of_mem a hi) acc)

private theorem anyList_cast (l1 l2 : List Nat) (hl : l1 = l2)
    (f : (i : Nat) → i ∈ l1 → Bool) (g : (i : Nat) → i ∈ l2 → Bool)
    (hfg : ∀ i (h1 : i ∈ l1) (h2 : i ∈ l2), f i h1 = g i h2) :
    anyList l1 f = anyList l2 g := by
  subst hl
  unfold anyList
  congr 1
  congr 1
  apply forIn'_id_congr
  intro i hi acc
  rw [hfg i hi hi]

private theorem permanentWasActivatedThisTurn_eq_anyList (events : Array GameEvent)
    (turn : Nat) (id : ObjectId) (lo hi : Nat) :
    permanentWasActivatedThisTurn events turn id lo hi =
      anyList (List.range' lo (min hi events.size - lo)) (fun i hiMem =>
        have hlt : i < events.size := by
          have hmem := List.mem_range'.mp hiMem
          omega
        (events[i]'hlt).turn == turn && (events[i]'hlt).isPermanentAbilityActivated id) := by
  unfold permanentWasActivatedThisTurn anyTurnRange
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  refine Eq.trans (b := anyList (List.range' lo [lo:min hi events.size].size) (fun i hiMem =>
      have hlt : i < events.size := by
        have hmem := List.mem_range'.mp hiMem
        have hsz := range_size_eq lo (min hi events.size)
        omega
      (events[i]'hlt).turn == turn && (events[i]'hlt).isPermanentAbilityActivated id)) ?_ ?_
  · unfold anyList
    dsimp only [Id.run, Pure.pure]
    split <;> simp_all
  · apply anyList_cast _ _ (by rw [range_size_eq])
    intro i _ _
    rfl

/-- CR 700.10: On an empty event log, no permanent was activated this turn. -/
theorem permanentWasActivatedThisTurn_empty (turn : Nat) (id : ObjectId) :
    permanentWasActivatedThisTurn #[] turn id = false := by
  simp [permanentWasActivatedThisTurn, anyTurnRange]

/-- CR 700.10: Exact existence characterization of `permanentWasActivatedThisTurn` over
the turn-range slice `[lo, min hi events.size)`. -/
theorem permanentWasActivatedThisTurn_iff_exists (events : Array GameEvent) (turn : Nat)
    (id : ObjectId) (lo : Nat := 0) (hi : Nat := events.size) :
    permanentWasActivatedThisTurn events turn id lo hi = true ↔
      ∃ i, lo ≤ i ∧ ∃ (hlt : i < min hi events.size),
        let hEv : i < events.size := Nat.lt_of_lt_of_le hlt (Nat.min_le_right hi events.size)
        (events[i]'hEv).turn = turn ∧ (events[i]'hEv).isPermanentAbilityActivated id = true := by
  rw [permanentWasActivatedThisTurn_eq_anyList, anyList_iff_exists]
  constructor
  · rintro ⟨i, hiMem, hcond⟩
    have hmem := List.mem_range'.mp hiMem
    have hlt : i < min hi events.size := by omega
    have hEv : i < events.size := Nat.lt_of_lt_of_le hlt (Nat.min_le_right hi events.size)
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨i, by omega, hlt, hcond.1, hcond.2⟩
  · rintro ⟨i, hlo, hlt, hturn, hact⟩
    have hiMem : i ∈ List.range' lo (min hi events.size - lo) := by
      rw [List.mem_range']
      refine ⟨i - lo, by omega, by omega⟩
    refine ⟨i, hiMem, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨hturn, hact⟩

/-- CR 700.10: Appending event `e` to `events` sets `permanentWasActivatedThisTurn` to
`true` iff it was already `true` or `e` is a permanent activation of `id` on `turn`. -/
theorem permanentWasActivatedThisTurn_push (events : Array GameEvent) (e : GameEvent)
    (turn : Nat) (id : ObjectId) :
    permanentWasActivatedThisTurn (events.push e) turn id =
      (permanentWasActivatedThisTurn events turn id ||
        (e.turn == turn && e.isPermanentAbilityActivated id)) := by
  rw [permanentWasActivatedThisTurn_eq_anyList, permanentWasActivatedThisTurn_eq_anyList]
  have hpushL : List.range' 0 (min (events.push e).size (events.push e).size - 0) =
      List.range' 0 events.size ++ [events.size] := by
    simp only [Array.size_push, Nat.min_self, Nat.sub_zero]
    simpa [List.range'_one] using
      (List.range'_append (s := 0) (m := events.size) (n := 1) (step := 1)).symm
  have hselfL : List.range' 0 (min events.size events.size - 0) = List.range' 0 events.size := by
    simp only [Nat.min_self, Nat.sub_zero]
  have hcast1 := anyList_cast _ _ hpushL
    (fun i hiMem =>
      have hlt : i < (events.push e).size := by
        have hmem := List.mem_range'.mp hiMem; omega
      ((events.push e)[i]'hlt).turn == turn && ((events.push e)[i]'hlt).isPermanentAbilityActivated id)
    (fun i hiMem =>
      have hlt : i < (events.push e).size := by
        rcases List.mem_append.mp hiMem with h1 | h2
        · have hmem := List.mem_range'.mp h1; simp only [Array.size_push]; omega
        · simp only [List.mem_singleton] at h2; subst h2; simp only [Array.size_push]; omega
      ((events.push e)[i]'hlt).turn == turn && ((events.push e)[i]'hlt).isPermanentAbilityActivated id)
    (fun i _ _ => rfl)
  rw [hcast1, anyList_append]
  have hleft :
      anyList (List.range' 0 events.size) (fun i hiMem =>
        have hlt : i < (events.push e).size := by
          have hmem := List.mem_range'.mp hiMem; simp only [Array.size_push]; omega
        ((events.push e)[i]'hlt).turn == turn && ((events.push e)[i]'hlt).isPermanentAbilityActivated id) =
      anyList (List.range' 0 (min events.size events.size - 0)) (fun i hiMem =>
        have hlt : i < events.size := by
          have hmem := List.mem_range'.mp hiMem; omega
        (events[i]'hlt).turn == turn && (events[i]'hlt).isPermanentAbilityActivated id) := by
    apply anyList_cast _ _ hselfL.symm
    intro i h1 h2
    have hlt : i < events.size := by
      have hmem := List.mem_range'.mp h1; omega
    simp only [Array.getElem_push_lt hlt]
  rw [hleft]
  have hright :
      anyList [events.size] (fun i hiMem =>
        have hlt : i < (events.push e).size := by
          simp only [List.mem_singleton] at hiMem; subst hiMem; simp only [Array.size_push]; omega
        ((events.push e)[i]'hlt).turn == turn && ((events.push e)[i]'hlt).isPermanentAbilityActivated id) =
      (e.turn == turn && e.isPermanentAbilityActivated id) := by
    rw [anyList_cons, anyList_nil]
    simp only [Array.getElem_push_eq]
    cases (e.turn == turn && e.isPermanentAbilityActivated id) <;> rfl
  rw [hright]

/-- CR 700.10: Once permanent `id` has been activated on `turn`, appending any subsequent
event preserves `permanentWasActivatedThisTurn`. -/
theorem permanentWasActivatedThisTurn_mono_push (events : Array GameEvent) (e : GameEvent)
    (turn : Nat) (id : ObjectId)
    (h : permanentWasActivatedThisTurn events turn id = true) :
    permanentWasActivatedThisTurn (events.push e) turn id = true := by
  rw [permanentWasActivatedThisTurn_push, h]
  rfl

/-- Appending any event that is not a permanent activation of `id` leaves
`permanentWasActivatedThisTurn` unchanged. -/
theorem permanentWasActivatedThisTurn_push_non_activation_eq (events : Array GameEvent)
    (e : GameEvent) (turn : Nat) (id : ObjectId)
    (hnot : e.isPermanentAbilityActivated id = false) :
    permanentWasActivatedThisTurn (events.push e) turn id =
      permanentWasActivatedThisTurn events turn id := by
  rw [permanentWasActivatedThisTurn_push, hnot, Bool.and_false, Bool.or_false]

/-- CR 700.10 / 613.1f: Creating a continuous effect (such as Layer-6 ability removal)
preserves `permanentWasActivatedThisTurn` — *"regardless of whether that permanent still
has that activated ability"*. -/
theorem permanentWasActivatedThisTurn_push_continuous_effect_eq (events : Array GameEvent)
    (turn evTurn : Nat) (id : ObjectId) (effId : EffectId) (spec : ContinuousEffectSpec)
    (cause : EventCause) (bid : Option BatchId) :
    permanentWasActivatedThisTurn
        (events.push (.rules evTurn (.continuousEffect (.created effId spec)) cause bid)) turn id =
      permanentWasActivatedThisTurn events turn id :=
  permanentWasActivatedThisTurn_push_non_activation_eq events _ turn id rfl

/-- CR 700.10 / 800.4a: A player leaving the game preserves `permanentWasActivatedThisTurn`
— *"regardless of whether ... the player who activated it is still in the game"*. -/
theorem permanentWasActivatedThisTurn_push_player_left_eq (events : Array GameEvent)
    (turn evTurn : Nat) (id : ObjectId) (departed : PlayerId)
    (cause : EventCause) (bid : Option BatchId) :
    permanentWasActivatedThisTurn
        (events.push (.rules evTurn (.player (.leftGame departed)) cause bid)) turn id =
      permanentWasActivatedThisTurn events turn id :=
  permanentWasActivatedThisTurn_push_non_activation_eq events _ turn id rfl

/-- CR 700.10 / 608.2: Resolving the activated ability on the stack preserves
`permanentWasActivatedThisTurn`. -/
theorem permanentWasActivatedThisTurn_push_stack_resolved_eq (events : Array GameEvent)
    (turn evTurn : Nat) (id : ObjectId) (abObj : EventObject) (nth : Nat)
    (sourceId : Option ObjectId) (ability : Option TriggeredAbility)
    (cause : EventCause) (bid : Option BatchId) :
    permanentWasActivatedThisTurn
        (events.push (.rules evTurn (.stackObject (.resolved abObj nth sourceId ability)) cause bid)) turn id =
      permanentWasActivatedThisTurn events turn id :=
  permanentWasActivatedThisTurn_push_non_activation_eq events _ turn id rfl

/-- CR 700.10 / 608.2b: Removing an activated ability from the stack (fizzle /
intervening-if failure) preserves `permanentWasActivatedThisTurn`. -/
theorem permanentWasActivatedThisTurn_push_stack_removed_eq (events : Array GameEvent)
    (turn evTurn : Nat) (id : ObjectId) (abObj : EventObject)
    (cause : EventCause) (bid : Option BatchId) :
    permanentWasActivatedThisTurn
        (events.push (.rules evTurn (.stackObject (.removedOnResolution abObj)) cause bid)) turn id =
      permanentWasActivatedThisTurn events turn id :=
  permanentWasActivatedThisTurn_push_non_activation_eq events _ turn id rfl

/-- CR 700.10: A singleton battlefield activation of `id` on `turn` makes
`permanentWasActivatedThisTurn` equal `true`. -/
theorem permanentWasActivatedThisTurn_singleton_activated (turn : Nat) (id ab : ObjectId)
    (src : EventObject) (p : PlayerId) (kind : ActivationKind)
    (cause : EventCause) (bid : Option BatchId)
    (hid : src.id = some id) (hzone : src.zone = .battlefield) :
    permanentWasActivatedThisTurn
        #[.rules turn (.cast (.abilityActivated ab src p kind)) cause bid] turn id = true := by
  have hpush := permanentWasActivatedThisTurn_push #[]
    (.rules turn (.cast (.abilityActivated ab src p kind)) cause bid) turn id
  rw [permanentWasActivatedThisTurn_empty] at hpush
  have hact : isPermanentAbilityActivated id
      (.rules turn (.cast (.abilityActivated ab src p kind)) cause bid) = true :=
    (isPermanentAbilityActivated_iff id _).2 ⟨ab, src, p, kind, rfl, hid, hzone⟩
  simpa [GameEvent.turn, hact] using hpush

/-- CR 700.10: An activation recorded on a different turn (`evTurn ≠ turn`) does not satisfy
`permanentWasActivatedThisTurn` for `turn`. -/
theorem permanentWasActivatedThisTurn_other_turn_false (turn evTurn : Nat) (hne : evTurn ≠ turn)
    (id ab : ObjectId) (src : EventObject) (p : PlayerId) (kind : ActivationKind)
    (cause : EventCause) (bid : Option BatchId) :
    permanentWasActivatedThisTurn
        #[.rules evTurn (.cast (.abilityActivated ab src p kind)) cause bid] turn id = false := by
  have hpush := permanentWasActivatedThisTurn_push #[]
    (.rules evTurn (.cast (.abilityActivated ab src p kind)) cause bid) turn id
  rw [permanentWasActivatedThisTurn_empty] at hpush
  have ht : (evTurn == turn) = false := beq_false_of_ne hne
  simpa [GameEvent.turn, ht] using hpush

/-- CR 700.10 / 400.7 / 114.5: An activation of a different object (`other ≠ id`) does not
satisfy `permanentWasActivatedThisTurn` for `id`. -/
theorem permanentWasActivatedThisTurn_other_id_false (turn : Nat) (id other ab : ObjectId)
    (hne : other ≠ id) (src : EventObject) (p : PlayerId) (kind : ActivationKind)
    (cause : EventCause) (bid : Option BatchId) (hid : src.id = some other) :
    permanentWasActivatedThisTurn
        #[.rules turn (.cast (.abilityActivated ab src p kind)) cause bid] turn id = false := by
  have hpush := permanentWasActivatedThisTurn_push #[]
    (.rules turn (.cast (.abilityActivated ab src p kind)) cause bid) turn id
  rw [permanentWasActivatedThisTurn_empty] at hpush
  have hnot := isPermanentAbilityActivated_false_of_other_id turn id other hne ab src p kind cause bid hid
  simpa [hnot] using hpush

end GameEvent

/-! ### 4. Runtime `Game`, `EvalExpr`, & Layer 4 Evaluation Contracts -/

/-- Unfolding of `Game.wasActivatedThisTurn` to `GameEvent.permanentWasActivatedThisTurn`
over `g.turnEventRange g.turnNumber`. -/
theorem Game.wasActivatedThisTurn_eq (g : Game) (id : ObjectId) :
    g.wasActivatedThisTurn id =
      let (lo, hi) := g.turnEventRange g.turnNumber
      GameEvent.permanentWasActivatedThisTurn g.events g.turnNumber id lo hi := rfl

/-- CR 700.10: Evaluating `ObjectPred.history .activatedThisTurn` via
`EvalExpr.evalObjectPredWith` checks that `v` is on `.battlefield` with an `ObjectId`
satisfying `(boardState g env).wasActivatedThisTurn`. -/
theorem evalObjectPredWith_activatedThisTurn (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (v : ObjectView) (hoist : EvalExpr.HoistedPredCtx) :
    EvalExpr.evalObjectPredWith ops g env v (.history .activatedThisTurn) hoist =
      match v.id? with
      | some oid => v.zone == .battlefield && (EvalExpr.boardState g env).wasActivatedThisTurn oid
      | none => false := by
  unfold EvalExpr.evalObjectPredWith EvalExpr.defaultEvalFuel
  exact EvalExpr.evalObjectPredFuel_activatedThisTurn ops g env v hoist 4094

/-- CR 700.10: On a live permanent on the battlefield, `evalObjectPredWith` for
`.history .activatedThisTurn` agrees identically with `(boardState g env).wasActivatedThisTurn o.id`. -/
theorem evalObjectPredWith_live_activatedThisTurn (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (o : GameObject) (hoist : EvalExpr.HoistedPredCtx)
    (hzone : o.zone = .battlefield) :
    EvalExpr.evalObjectPredWith ops g env (.live o) (.history .activatedThisTurn) hoist =
      (EvalExpr.boardState g env).wasActivatedThisTurn o.id := by
  rw [evalObjectPredWith_activatedThisTurn]
  simp [ObjectView.id?, ObjectView.zone, hzone]

/-- CR 700.10 / 110.1 / 114.5: On any non-battlefield object (hand, graveyard, exile,
stack, library, or command-zone emblem), `evalObjectPredWith` for
`.history .activatedThisTurn` returns `false`. -/
theorem evalObjectPredWith_live_nonBattlefield_activatedThisTurn (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (o : GameObject) (hoist : EvalExpr.HoistedPredCtx)
    (hzone : o.zone ≠ .battlefield) :
    EvalExpr.evalObjectPredWith ops g env (.live o) (.history .activatedThisTurn) hoist = false := by
  rw [evalObjectPredWith_activatedThisTurn]
  have hbeq : (o.zone == .battlefield) = false := beq_false_of_ne hzone
  simp [ObjectView.id?, ObjectView.zone, hbeq]

/-- CR 700.10 / 608.2h: On an LKI snapshot `eo`, `evalObjectPredWith` for
`.history .activatedThisTurn` returns `true` iff `eo` was on `.battlefield` with
`eo.id = some oid` satisfying `(boardState g env).wasActivatedThisTurn oid`. -/
theorem evalObjectPredWith_lki_activatedThisTurn (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (eo : EventObject) (hoist : EvalExpr.HoistedPredCtx) :
    EvalExpr.evalObjectPredWith ops g env (.lki eo) (.history .activatedThisTurn) hoist =
      match eo.id with
      | some oid => eo.zone == .battlefield && (EvalExpr.boardState g env).wasActivatedThisTurn oid
      | none => false := by
  rw [evalObjectPredWith_activatedThisTurn]
  rfl

/-- CR 700.10: Negated `ObjectPred.not (.history .activatedThisTurn)` under
`evalObjectPredWith` is the exact Boolean negation of `.history .activatedThisTurn`. -/
theorem evalObjectPredWith_not_activatedThisTurn (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (v : ObjectView) (hoist : EvalExpr.HoistedPredCtx) :
    EvalExpr.evalObjectPredWith ops g env v (.not (.history .activatedThisTurn)) hoist =
      !EvalExpr.evalObjectPredWith ops g env v (.history .activatedThisTurn) hoist := by
  unfold EvalExpr.evalObjectPredWith EvalExpr.defaultEvalFuel
  change (!EvalExpr.evalObjectPredFuel ops g env v (.history .activatedThisTurn) hoist 4095) =
    (!EvalExpr.evalObjectPredFuel ops g env v (.history .activatedThisTurn) hoist 4096)
  rw [EvalExpr.evalObjectPredFuel_activatedThisTurn ops g env v hoist 4093,
      EvalExpr.evalObjectPredFuel_activatedThisTurn ops g env v hoist 4094]

/-- CR 700.10: Layer-4 object-predicate evaluation on `.history .activatedThisTurn`
checks `cand.zone == .battlefield && g.wasActivatedThisTurn cand.id`. -/
theorem evalObjPredL4_activatedThisTurn (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype) :
    g.evalObjPredL4 src srcCtrl cand candL4 (.history .activatedThisTurn) =
      (cand.zone == .battlefield && g.wasActivatedThisTurn cand.id) := by
  unfold Game.evalObjPredL4 Game.evalObjPredL4With
  rfl

/-- CR 700.10: Negated Layer-4 object-predicate evaluation on
`.not (.history .activatedThisTurn)` is the exact negation of
`cand.zone == .battlefield && g.wasActivatedThisTurn cand.id`. -/
theorem evalObjPredL4_not_activatedThisTurn (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype) :
    g.evalObjPredL4 src srcCtrl cand candL4 (.not (.history .activatedThisTurn)) =
      !(cand.zone == .battlefield && g.wasActivatedThisTurn cand.id) := by
  unfold Game.evalObjPredL4
  rw [Game.evalObjPredL4With]
  exact congrArg (!·) (evalObjPredL4_activatedThisTurn g src srcCtrl cand candL4)

/-- CR 700.10: Layer-4 condition evaluation on `"this permanent was activated this turn"`
(`.all #[.exists .this, .forAll .this (.history .activatedThisTurn)]`) agrees identically
with `src.zone == .battlefield && g.wasActivatedThisTurn src.id`. -/
theorem evalCondL4_this_activatedThisTurn (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (o : GameObject) (cur : Array CardType × Array CardSubtype × Array Supertype) :
    g.evalCondL4 src srcCtrl o cur
        (.all #[.exists .this, .forAll .this (.history .activatedThisTurn)]) =
      (src.zone == .battlefield && g.wasActivatedThisTurn src.id) := by
  have h0 : g.evalCondL4With (fun p cur? => g.partySizeL4 p cur?) src srcCtrl o cur (.exists .this) = true := by
    simp only [Game.evalCondL4With, Game.evalCondL4AtomWith]
  have h1 : g.evalCondL4With (fun p cur? => g.partySizeL4 p cur?) src srcCtrl o cur
      (.forAll .this (.history .activatedThisTurn)) =
      (src.zone == .battlefield && g.wasActivatedThisTurn src.id) := by
    simp only [Game.evalCondL4With, Game.evalCondL4AtomWith]
    unfold Game.evalObjPredL4With
    rfl
  unfold Game.evalCondL4
  rw [Game.evalCondL4With]
  dsimp only
  apply Bool.eq_iff_iff.mpr
  rw [Array.all_eq_true]
  constructor
  · intro hall
    have ha := hall 1 (by decide)
    simpa [h1] using ha
  · intro h i hi
    have hi' : i = 0 ∨ i = 1 := by simp only [Array.size_attach] at hi; change i < 2 at hi; omega
    rcases hi' with rfl | rfl
    · simp [h0]
    · simp [h1, h]

/-- CR 700.10: Negated Layer-4 condition evaluation on `"this permanent wasn't activated this turn"`
agrees identically with `!(src.zone == .battlefield && g.wasActivatedThisTurn src.id)`. -/
theorem evalCondL4_not_this_activatedThisTurn (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (o : GameObject) (cur : Array CardType × Array CardSubtype × Array Supertype) :
    g.evalCondL4 src srcCtrl o cur
        (.not (.all #[.exists .this, .forAll .this (.history .activatedThisTurn)])) =
      !(src.zone == .battlefield && g.wasActivatedThisTurn src.id) := by
  unfold Game.evalCondL4
  rw [Game.evalCondL4With]
  exact congrArg (!·) (evalCondL4_this_activatedThisTurn g src srcCtrl o cur)

end Mtg.Engine
