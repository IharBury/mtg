import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Card.Effect
import Mtg.Engine.Game.Decisions
import Mtg.Engine.Game.Interpreter.Player
import Mtg.Engine.Proofs.CardAstExprFold
import Mtg.Engine.Proofs.RulesDecisions

/-!
# CR 701.56 Time Travel Contracts (`Mtg.Engine.Proofs.RulesTimeTravel`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 701.56**
(sole subrule **CR 701.56a**: *"To time travel means to choose any number of
permanents you control with one or more time counters on them and/or suspended
cards you own in exile with one or more time counters on them and, for each of
those objects, put a time counter on it or remove a time counter from it. See
rule 702.62, 'Suspend.'"*):

- **Card AST, `AstTransform`, Layer-3 `HasTextChange`, & CR 605.1a**:
  - `timeTravel_applyTextChanges`, `timeTravel_applyTextChanges_empty`: functorial
    Layer-3 text-change propagation into `who` and `times` (CR 612.2 / 613.1c).
  - `mapPlayerOp_timeTravel`, `substX_mapPlayerOp_timeTravel`: functorial AST
    transformation and `ValueExpr.chosenX` substitution.
  - `movesToOrFromLibrary_timeTravel`: `Instruction.movesToOrFromLibrary` returns
    `false` because time travel never moves cards to or from a library (CR 605.1a).
  - `timeTravel_doesNothing_false`: `Instruction.doesNothing` returns `false`.
- **CR 702.62b Suspended Card & CR 701.56a Eligibility Contracts**:
  - `isSuspendedCard_iff`, `isSuspendedCard_false_of_zero_time`,
    `isSuspendedCard_false_of_non_exile`, `isSuspendedCard_false_of_faceDown`,
    `isSuspendedCard_false_of_token`, `isSuspendedCard_false_of_copy`.
  - `isTimeTravelEligible_iff`, `isTimeTravelEligible_false_of_zero_time`,
    `isTimeTravelEligible_false_of_phasedOut`,
    `isTimeTravelEligible_false_of_not_controlled_battlefield`,
    `isTimeTravelEligible_false_of_not_owned_exile`,
    `isTimeTravelEligible_of_controlled_battlefield_time`,
    `isTimeTravelEligible_of_owned_suspended`.
  - `canTimeTravelAdd_iff`, `canTimeTravelAdd_false_of_cantPut`,
    `canTimeTravelRemove_iff`, `canTimeTravelRemove_false_of_cantRemove`.
- **CR 701.56a `checkTimeTravelSelection` & `finishTimeTravel` Validation Contracts**:
  - `checkTimeTravelSelection_empty_ok`, `checkTimeTravelSelection_err_of_wrong_player`,
    `checkTimeTravelSelection_err_of_dup_add`, `checkTimeTravelSelection_err_of_dup_remove`,
    `checkTimeTravelSelection_err_of_overlap`, `checkTimeTravelSelection_ok_iff`.
  - `finishTimeTravel_err_of_pending_none`, `finishTimeTravel_err_of_pending_proliferate`,
    `finishTimeTravel_err_of_wrong_player`.
- **CR 701.56a `continueTimeTravel`, `finishTimeTravelLoop`, APNAP Loop, & Trampoline Contracts**:
  - `continueTimeTravel_zero`, `continueTimeTravel_over`,
    `continueTimeTravel_not_stillInGame`, `continueTimeTravel_nonempty_prompts`.
  - `finishTimeTravelLoop_empty_objects`, `finishTimeTravelLoop_empty_players`.
  - `execTimeTravelLoopStep_empty`, `execTimeTravelLoopStep_zero_times`,
    `execTimeTravelLoopStep_skips_departed`.
  - `stepWorkStepWith_finishTimeTravelLoop`, `stepWorkStepWith_continueTimeTravel`.
- **CR 701.56a Event Reducer, History Query, & Action Separation**:
  - `applyPlayerEvent_timeTraveled`, `applyPlayerEvent_timeTraveled_objects_unchanged`,
    `applyPlayerEvent_timeTraveled_players_unchanged`.
  - `timeTraveledThisTurn_singleton`, `timeTraveledThisTurn_other_player_false`,
    `timeTraveledThisTurn_other_turn_false`,
    `scried_ignores_timeTraveled`, `surveilled_ignores_timeTraveled`,
    `fatesealedThisTurn_ignores_timeTraveled`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdTT : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqPlayerIdTT : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqZoneTT : LawfulBEq Zone where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl
      | (rename_i x y; change (x == y) = true at h; exact congrArg _ (beq_iff_eq.mp h))
      | (change false = true at h; cases h)
  rfl {a} := by
    cases a <;> first | rfl | (rename_i x; exact beq_self_eq_true x)

/-! ### 1. Card AST, `AstTransform`, Layer-3 `HasTextChange`, & CR 605.1a -/

/-- CR 612.2 / 613.1c: Layer-3 `HasTextChange` propagates functorially into `who`
and `times` of `PlayerOp.timeTravel`. -/
theorem timeTravel_applyTextChanges (tcs : Array TextChange) (who : PlayerExpr) (amt : ValueExpr) :
    HasTextChange.applyTextChanges tcs (PlayerOp.timeTravel who amt) =
      PlayerOp.timeTravel (HasTextChange.applyTextChanges tcs who)
        (HasTextChange.applyTextChanges tcs amt) := by
  change (if tcs.isEmpty then PlayerOp.timeTravel who amt
          else PlayerOp.timeTravel (HasTextChange.applyTextChanges tcs who)
            (HasTextChange.applyTextChanges tcs amt)) = _
  split
  · rename_i hemp
    simp [HasTextChange.applyTextChanges, hemp]
  · rfl

theorem timeTravel_applyTextChanges_empty (who : PlayerExpr) (amt : ValueExpr) :
    HasTextChange.applyTextChanges #[] (PlayerOp.timeTravel who amt) =
      PlayerOp.timeTravel who amt := rfl

theorem mapPlayerOp_timeTravel (tr : AstTransform) (who : PlayerExpr) (amt : ValueExpr) :
    tr.mapPlayerOp (.timeTravel who amt) =
      .timeTravel (tr.expr.mapPlayerExpr who) (tr.expr.mapValueExpr amt) := rfl

theorem substX_mapPlayerOp_timeTravel (xVal : ValueExpr) :
    ({ expr := { onValueExpr := fun | .chosenX => xVal | v => v } } : AstTransform).mapPlayerOp
        (.timeTravel .you .chosenX) =
      .timeTravel .you xVal := by
  simp [AstTransform.mapPlayerOp, ExprTransform.mapPlayerExpr, ExprTransform.mapValueExpr,
    ExprTransform.mapPlayerExprLeaf, ExprTransform.mapValueExprLeaf, ExprFold.valueExprSingleObj?]

/-- CR 605.1a / 701.56a: Time travel modifies time counters on battlefield permanents and
exiled suspended cards without moving any card to or from a library, so
`Instruction.movesToOrFromLibrary` is `false`. -/
theorem movesToOrFromLibrary_timeTravel (who : PlayerExpr) (amt : ValueExpr) :
    Instruction.movesToOrFromLibrary (.player (.timeTravel who amt)) = false := by
  have hpres : Instruction.movesToOrFromLibraryFold.expr.Preserves Eq :=
    { refl := fun _ => rfl
      trans := fun _ _ _ h1 h2 => h1.trans h2
      onVar := fun _ _ => rfl
      onObjectRef := fun _ _ => rfl
      onPlayerExpr := fun _ _ => rfl
      onObjectPred := fun _ _ => rfl
      onObjectExpr := fun _ _ => rfl
      onValueExpr := fun _ _ => rfl
      onManaSpentPred := fun _ _ => rfl
      onEventHistoryPred := fun _ _ => rfl
      onCondition := fun _ _ => rfl }
  unfold Instruction.movesToOrFromLibrary
  simp only [AstFold.foldInstruction, AstFold.foldInstructionLeaf,
    Instruction.movesToOrFromLibraryFold, AstFold.foldPlayerOp, Bool.false_or]
  have hw : false = ({ shortCircuit := id } : ExprFold Bool).foldPlayerExpr false who :=
    ExprFold.foldPlayerExpr_rel hpres false who
  rw [← hw]
  change (if false then false else ({ shortCircuit := id } : ExprFold Bool).foldValueExpr false amt) = false
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact (ExprFold.foldValueExpr_rel hpres false amt).symm

theorem timeTravel_doesNothing_false (who : PlayerExpr) (amt : ValueExpr) :
    Instruction.doesNothing (.player (.timeTravel who amt)) = false := by
  simp [Instruction.doesNothing]

namespace Game

/-! ### 2. CR 702.62b Suspended Card & CR 701.56a Eligibility Contracts -/

/-- Exact characterization of `Game.isSuspendedCard` (CR 702.62b / 406.3a / 111.6 / 108.2b / 707.10a). -/
theorem isSuspendedCard_iff (g : Game) (o : GameObject) :
    g.isSuspendedCard o = true ↔
      o.zone = .exile ∧ o.status.faceDown = false ∧ o.printed.isToken = false ∧
      o.isCopy = false ∧ o.abilityEffect = none ∧ o.triggeredAbility = none ∧
      0 < o.status.time ∧
      (g.evalLayer6Fast o).kw.any (fun | .suspend _ _ => true | _ => false) = true := by
  unfold isSuspendedCard
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    decide_eq_true_eq, and_assoc]
  rfl

/-- CR 702.62b: A card with zero time counters is not a suspended card. -/
theorem isSuspendedCard_false_of_zero_time (g : Game) (o : GameObject) (hz : o.status.time = 0) :
    g.isSuspendedCard o = false := by
  unfold isSuspendedCard
  simp [hz]

/-- CR 702.62b: A card outside the exile zone is not a suspended card. -/
theorem isSuspendedCard_false_of_non_exile (g : Game) (o : GameObject) (hz : o.zone ≠ .exile) :
    g.isSuspendedCard o = false := by
  unfold isSuspendedCard
  have hne : (o.zone == .exile) = false := by
    cases h : (o.zone == .exile)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hz
  simp [hne]

/-- CR 406.3a / 702.62b: A face-down exiled card has no characteristics (so it does not have suspend)
and is not a suspended card. -/
theorem isSuspendedCard_false_of_faceDown (g : Game) (o : GameObject)
    (hfd : o.status.faceDown = true) :
    g.isSuspendedCard o = false := by
  unfold isSuspendedCard
  simp [hfd]

/-- CR 111.6 / 108.2b / 702.62b: A token is not a card and therefore is not a suspended card. -/
theorem isSuspendedCard_false_of_token (g : Game) (o : GameObject)
    (htok : o.printed.isToken = true) :
    g.isSuspendedCard o = false := by
  unfold isSuspendedCard
  simp [htok]

/-- CR 707.10a / 702.62b: A copy of a card in any zone other than the stack or the battlefield
ceases to exist and cannot be a suspended card in exile. -/
theorem isSuspendedCard_false_of_copy (g : Game) (o : GameObject)
    (hcp : o.isCopy = true) :
    g.isSuspendedCard o = false := by
  unfold isSuspendedCard
  simp [hcp]

/-- Exact biconditional for CR 701.56a eligibility: either a phased-in permanent
controlled by `p` with at least one time counter, or a suspended card owned by `p` in exile. -/
theorem isTimeTravelEligible_iff (g : Game) (p : PlayerId) (o : GameObject) :
    g.isTimeTravelEligible p o = true ↔
      (o.isOnBattlefield = true ∧ g.controlledBy o p = true ∧ 0 < o.status.time) ∨
      (o.owner = p ∧ g.isSuspendedCard o = true) := by
  unfold isTimeTravelEligible
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

/-- CR 701.56a: An object with zero time counters can never be chosen for time travel. -/
theorem isTimeTravelEligible_false_of_zero_time (g : Game) (p : PlayerId) (o : GameObject)
    (hz : o.status.time = 0) :
    g.isTimeTravelEligible p o = false := by
  unfold isTimeTravelEligible
  simp [hz, isSuspendedCard_false_of_zero_time g o hz]

/-- CR 702.26b / 701.56a: A phased-out permanent on the battlefield is treated as though it
does not exist and cannot be chosen for time travel. -/
theorem isTimeTravelEligible_false_of_phasedOut (g : Game) (p : PlayerId) (o : GameObject)
    (hbf : o.zone = .battlefield) (hpo : o.status.phasedOut = true) :
    g.isTimeTravelEligible p o = false := by
  unfold isTimeTravelEligible GameObject.isOnBattlefield
  have hne : o.zone ≠ .exile := by rw [hbf]; decide
  simp [hbf, hpo, isSuspendedCard_false_of_non_exile g o hne]

/-- CR 701.56a / 810.5: A battlefield permanent not controlled by `p` (such as an opponent's
or Two-Headed Giant teammate's permanent) cannot be chosen by `p` for time travel. -/
theorem isTimeTravelEligible_false_of_not_controlled_battlefield (g : Game) (p : PlayerId)
    (o : GameObject) (hbf : o.zone = .battlefield) (hnc : g.controlledBy o p = false) :
    g.isTimeTravelEligible p o = false := by
  unfold isTimeTravelEligible
  have hne : o.zone ≠ .exile := by rw [hbf]; decide
  simp [hnc, isSuspendedCard_false_of_non_exile g o hne]

/-- CR 701.56a / 810.5: An exiled card not owned by `p` cannot be chosen by `p` for time travel. -/
theorem isTimeTravelEligible_false_of_not_owned_exile (g : Game) (p : PlayerId)
    (o : GameObject) (hex : o.zone = .exile) (hno : o.owner ≠ p) :
    g.isTimeTravelEligible p o = false := by
  unfold isTimeTravelEligible GameObject.isOnBattlefield
  have hne : (o.owner == p) = false := by
    cases h : (o.owner == p)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hno
  simp [hex, hne]

/-- CR 701.56a: Any phased-in permanent `p` controls with at least one time counter is eligible. -/
theorem isTimeTravelEligible_of_controlled_battlefield_time (g : Game) (p : PlayerId)
    (o : GameObject) (hbf : o.isOnBattlefield = true) (hc : g.controlledBy o p = true)
    (ht : 0 < o.status.time) :
    g.isTimeTravelEligible p o = true :=
  (isTimeTravelEligible_iff g p o).mpr (Or.inl ⟨hbf, hc, ht⟩)

/-- CR 701.56a / 702.62b: Any suspended card `p` owns in exile is eligible. -/
theorem isTimeTravelEligible_of_owned_suspended (g : Game) (p : PlayerId) (o : GameObject)
    (ho : o.owner = p) (hs : g.isSuspendedCard o = true) :
    g.isTimeTravelEligible p o = true :=
  (isTimeTravelEligible_iff g p o).mpr (Or.inr ⟨ho, hs⟩)

/-- CR 701.56a / 101.2 / 122.4 / 608.2d: Adding a time counter requires eligibility and no
counter-placement prohibition or counter-limit cap (e.g. *Solemnity* or CR 122.4). -/
theorem canTimeTravelAdd_iff (g : Game) (p : PlayerId) (o : GameObject) :
    g.canTimeTravelAdd p o = true ↔
      g.isTimeTravelEligible p o = true ∧ g.cantPutCountersOn o .time 1 = false := by
  unfold canTimeTravelAdd
  simp [Bool.and_eq_true]

theorem canTimeTravelAdd_false_of_cantPut (g : Game) (p : PlayerId) (o : GameObject)
    (hcant : g.cantHaveCountersPutOn o .time = true) :
    g.canTimeTravelAdd p o = false := by
  unfold canTimeTravelAdd cantPutCountersOn
  simp [hcant]

/-- CR 701.56a / 101.2 / 608.2d: Removing a time counter requires eligibility and no
counter-removal prohibition (e.g. *Fear of Sleep Paralysis*). -/
theorem canTimeTravelRemove_iff (g : Game) (p : PlayerId) (o : GameObject) :
    g.canTimeTravelRemove p o = true ↔
      g.isTimeTravelEligible p o = true ∧ g.cantRemoveCounterFrom o .time = false := by
  unfold canTimeTravelRemove
  simp [Bool.and_eq_true]

theorem canTimeTravelRemove_false_of_cantRemove (g : Game) (p : PlayerId) (o : GameObject)
    (hcant : g.cantRemoveCounterFrom o .time = true) :
    g.canTimeTravelRemove p o = false := by
  unfold canTimeTravelRemove
  simp [hcant]

/-! ### 3. CR 701.56a `checkTimeTravelSelection` & `finishTimeTravel` Validation Contracts -/

theorem checkTimeTravelAddIds_ok_iff (g : Game) (p : PlayerId) (xs : List ObjectId) :
    g.checkTimeTravelAddIds p xs = .ok () ↔
      ∀ id ∈ xs, ∃ o, g.findObject? id = some o ∧ g.canTimeTravelAdd p o = true := by
  induction xs with
  | nil => simp [checkTimeTravelAddIds, pure, Except.pure]
  | cons id rest ih =>
    unfold checkTimeTravelAddIds
    cases hf : g.findObject? id with
    | none =>
      simp [hf, throw, throwThe, MonadExceptOf.throw]
    | some o =>
      dsimp only
      by_cases he : g.isTimeTravelEligible p o = true
      · by_cases hc : g.cantPutCountersOn o .time 1 = true
        · simp [hf, he, hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, canTimeTravelAdd]
        · have hcf : g.cantPutCountersOn o .time 1 = false := Bool.eq_false_iff.mpr hc
          simp only [hf, he, hcf, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, forall_eq_or_imp, ih, Option.some.injEq, exists_eq_left',
            canTimeTravelAdd, Bool.not_false, Bool.and_self, true_and]
      · have hef : g.isTimeTravelEligible p o = false := Bool.eq_false_iff.mpr he
        simp [hf, hef, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, canTimeTravelAdd]

theorem checkTimeTravelRemoveIds_ok_iff (g : Game) (p : PlayerId) (xs : List ObjectId) :
    g.checkTimeTravelRemoveIds p xs = .ok () ↔
      ∀ id ∈ xs, ∃ o, g.findObject? id = some o ∧ g.canTimeTravelRemove p o = true := by
  induction xs with
  | nil => simp [checkTimeTravelRemoveIds, pure, Except.pure]
  | cons id rest ih =>
    unfold checkTimeTravelRemoveIds
    cases hf : g.findObject? id with
    | none =>
      simp [hf, throw, throwThe, MonadExceptOf.throw]
    | some o =>
      dsimp only
      by_cases he : g.isTimeTravelEligible p o = true
      · by_cases hc : g.cantRemoveCounterFrom o .time = true
        · simp [hf, he, hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, canTimeTravelRemove]
        · have hcf : g.cantRemoveCounterFrom o .time = false := Bool.eq_false_iff.mpr hc
          simp only [hf, he, hcf, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, forall_eq_or_imp, ih, Option.some.injEq, exists_eq_left',
            canTimeTravelRemove, Bool.not_false, Bool.and_self, true_and]
      · have hef : g.isTimeTravelEligible p o = false := Bool.eq_false_iff.mpr he
        simp [hf, hef, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, canTimeTravelRemove]

/-- Exact complete biconditional characterizing `Game.checkTimeTravelSelection`
(CR 701.56a / 101.2 / 608.2d): accepts iff the acting player matches, both lists are
duplicate-free and disjoint, every `addIds` entry satisfies `canTimeTravelAdd`, and
every `removeIds` entry satisfies `canTimeTravelRemove`. -/
theorem checkTimeTravelSelection_ok_iff (g : Game) (p q : PlayerId)
    (addIds removeIds : Array ObjectId) :
    g.checkTimeTravelSelection p q addIds removeIds = .ok () ↔
      p = q ∧
      uniqueObjectIds addIds = true ∧
      uniqueObjectIds removeIds = true ∧
      addIds.any (removeIds.contains ·) = false ∧
      (∀ id ∈ addIds.toList, ∃ o, g.findObject? id = some o ∧ g.canTimeTravelAdd p o = true) ∧
      (∀ id ∈ removeIds.toList, ∃ o, g.findObject? id = some o ∧ g.canTimeTravelRemove p o = true) := by
  unfold checkTimeTravelSelection
  by_cases hpq : p = q
  · subst hpq
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hua : uniqueObjectIds addIds = true
    · by_cases hur : uniqueObjectIds removeIds = true
      · simp only [hua, hur, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, true_and]
        by_cases hov : addIds.any (removeIds.contains ·) = true
        · simp only [hov, ↓reduceIte, Bool.true_eq_false, false_and, iff_false]
          change (throw _ >>= _) ≠ Except.ok ()
          simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
        · have hovf : addIds.any (removeIds.contains ·) = false := Bool.eq_false_iff.mpr hov
          simp only [hovf, Bool.false_eq_true, ↓reduceIte, true_and]
          cases h1 : g.checkTimeTravelAddIds p addIds.toList with
          | error e =>
            have h1f : ¬ (∀ id ∈ addIds.toList, ∃ o, g.findObject? id = some o ∧ g.canTimeTravelAdd p o = true) := by
              intro hgood
              have hok := (checkTimeTravelAddIds_ok_iff g p addIds.toList).mpr hgood
              rw [h1] at hok; cases hok
            simp only [bind, Except.bind, h1f, false_and, iff_false]
            intro hc; cases hc
          | ok u =>
            cases u
            have h1t := (checkTimeTravelAddIds_ok_iff g p addIds.toList).mp h1
            simp only [bind, Except.bind]
            rw [checkTimeTravelRemoveIds_ok_iff]
            exact ⟨fun h2 => ⟨h1t, h2⟩, fun h => h.2⟩
      · have hurf : uniqueObjectIds removeIds = false := Bool.eq_false_iff.mpr hur
        simp only [hua, hurf, Bool.not_false, Bool.or_true, ↓reduceIte, Bool.false_eq_true, false_and, and_false, iff_false]
        change (throw _ >>= _) ≠ Except.ok ()
        simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · have huaf : uniqueObjectIds addIds = false := Bool.eq_false_iff.mpr hua
      simp only [huaf, Bool.not_false, Bool.true_or, ↓reduceIte, Bool.false_eq_true, false_and, iff_false]
      change (throw _ >>= _) ≠ Except.ok ()
      simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · have hne : (p != q) = true := bne_iff_ne.mpr hpq
    simp only [hne, ↓reduceIte, hpq, false_and, iff_false]
    change (throw _ >>= _) ≠ Except.ok ()
    simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- CR 701.56a ("choose any number"): choosing zero objects (`#[]`, `#[]`) is always valid
for the prompted player. -/
theorem checkTimeTravelSelection_empty_ok (g : Game) (p : PlayerId) :
    g.checkTimeTravelSelection p p #[] #[] = .ok () := by
  rw [checkTimeTravelSelection_ok_iff]
  refine ⟨rfl, by decide, by decide, by simp, by simp, by simp⟩

theorem checkTimeTravelSelection_err_of_wrong_player (g : Game) (p q : PlayerId)
    (addIds removeIds : Array ObjectId) (hne : p ≠ q) :
    ∃ msg, g.checkTimeTravelSelection p q addIds removeIds = .error msg := by
  cases h : g.checkTimeTravelSelection p q addIds removeIds with
  | error e => exact ⟨e, rfl⟩
  | ok u =>
    cases u
    exact absurd ((checkTimeTravelSelection_ok_iff g p q addIds removeIds).mp h).1 hne

theorem checkTimeTravelSelection_err_of_dup_add (g : Game) (p q : PlayerId)
    (addIds removeIds : Array ObjectId) (hdup : uniqueObjectIds addIds = false) :
    ∃ msg, g.checkTimeTravelSelection p q addIds removeIds = .error msg := by
  cases h : g.checkTimeTravelSelection p q addIds removeIds with
  | error e => exact ⟨e, rfl⟩
  | ok u =>
    cases u
    have hok := ((checkTimeTravelSelection_ok_iff g p q addIds removeIds).mp h).2.1
    rw [hdup] at hok; cases hok

theorem checkTimeTravelSelection_err_of_dup_remove (g : Game) (p q : PlayerId)
    (addIds removeIds : Array ObjectId) (hdup : uniqueObjectIds removeIds = false) :
    ∃ msg, g.checkTimeTravelSelection p q addIds removeIds = .error msg := by
  cases h : g.checkTimeTravelSelection p q addIds removeIds with
  | error e => exact ⟨e, rfl⟩
  | ok u =>
    cases u
    have hok := ((checkTimeTravelSelection_ok_iff g p q addIds removeIds).mp h).2.2.1
    rw [hdup] at hok; cases hok

theorem checkTimeTravelSelection_err_of_overlap (g : Game) (p q : PlayerId)
    (addIds removeIds : Array ObjectId) (hov : addIds.any (removeIds.contains ·) = true) :
    ∃ msg, g.checkTimeTravelSelection p q addIds removeIds = .error msg := by
  cases h : g.checkTimeTravelSelection p q addIds removeIds with
  | error e => exact ⟨e, rfl⟩
  | ok u =>
    cases u
    have hok := ((checkTimeTravelSelection_ok_iff g p q addIds removeIds).mp h).2.2.2.1
    rw [hov] at hok; cases hok

theorem finishTimeTravel_err_of_pending_none (g : Game) (p : PlayerId)
    (addIds removeIds : Array ObjectId) (hp : g.pending = .none) :
    ∃ msg, g.finishTimeTravel p addIds removeIds = .error msg := by
  unfold finishTimeTravel
  rw [hp]
  exact ⟨_, rfl⟩

theorem finishTimeTravel_err_of_pending_proliferate (g : Game) (p q : PlayerId) (n : Nat)
    (addIds removeIds : Array ObjectId) (hp : g.pending = .chooseProliferate q n) :
    ∃ msg, g.finishTimeTravel p addIds removeIds = .error msg := by
  unfold finishTimeTravel
  rw [hp]
  exact ⟨_, rfl⟩

theorem finishTimeTravel_err_of_wrong_player (g : Game) (p q : PlayerId) (n : Nat)
    (addIds removeIds : Array ObjectId) (hp : g.pending = .chooseTimeTravel q n) (hne : p ≠ q) :
    ∃ msg, g.finishTimeTravel p addIds removeIds = .error msg := by
  unfold finishTimeTravel
  rw [hp]
  obtain ⟨msg, herr⟩ := checkTimeTravelSelection_err_of_wrong_player g p q addIds removeIds hne
  simp [herr, bind, Except.bind]

/-! ### 4. CR 701.56a `continueTimeTravel`, `finishTimeTravelLoop`, APNAP Loop, & Trampoline -/

/-- CR 107.1b / 701.56a: Time traveling `0` times is an exact no-op. -/
theorem continueTimeTravel_zero (g : Game) (p : PlayerId) (cause : Option EventCause) :
    g.continueTimeTravel p 0 cause = g := rfl

theorem continueTimeTravel_over (g : Game) (p : PlayerId) (n : Nat) (cause : Option EventCause)
    (hover : g.over = true) :
    g.continueTimeTravel p (n + 1) cause = g := by
  unfold continueTimeTravel
  simp [hover]

/-- CR 800.4a: A departed player does not time travel. -/
theorem continueTimeTravel_not_stillInGame (g : Game) (p : PlayerId) (n : Nat)
    (cause : Option EventCause) (hdead : g.stillInGame p = false) :
    g.continueTimeTravel p (n + 1) cause = g := by
  unfold continueTimeTravel
  simp [hdead]

/-- CR 701.56a: When a living player in an active game has at least one actionable
permanent or suspended card, `continueTimeTravel` prompts `Pending.chooseTimeTravel`. -/
theorem continueTimeTravel_nonempty_prompts (g : Game) (p : PlayerId) (n : Nat)
    (cause : Option EventCause)
    (hnover : g.over = false) (hlive : g.stillInGame p = true)
    (hnonemp : (g.timeTravelActionableIds p).isEmpty = false) :
    (g.continueTimeTravel p (n + 1) cause).pending = .chooseTimeTravel p (n + 1) := by
  unfold continueTimeTravel
  simp only [hnover, hlive, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hnonemp]
  rfl

/-- CR 701.56a: Inside an open simultaneous batch, choosing zero objects in
`finishTimeTravelLoop` leaves all objects and players completely unchanged while
recording `PlayerEvent.timeTraveled`. -/
theorem finishTimeTravelLoop_empty_objects (g : Game) (p : PlayerId) (cause : Option EventCause)
    (bid : BatchId) (bc : Option EventCause) (hb : g.currentBatch = some (bid, bc)) :
    (g.finishTimeTravelLoop p #[] #[] #[] #[] true cause).objects = g.objects := by
  unfold finishTimeTravelLoop
  simp only [Array.foldl_empty]
  simp only [Array.size_empty, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
  unfold Game.logMsg Game.change Game.record Game.applyEvent Game.applyEngineEvent
  dsimp only [GameEvent.timeTraveled, GameEvent.change]
  rw [hb]
  unfold Game.applySingleRulesEventInBatch
  dsimp only [GameEvent.change]
  split <;> rfl

theorem finishTimeTravelLoop_empty_players (g : Game) (p : PlayerId) (cause : Option EventCause)
    (bid : BatchId) (bc : Option EventCause) (hb : g.currentBatch = some (bid, bc)) :
    (g.finishTimeTravelLoop p #[] #[] #[] #[] true cause).players = g.players := by
  unfold finishTimeTravelLoop
  simp only [Array.foldl_empty]
  simp only [Array.size_empty, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
  unfold Game.logMsg Game.change Game.record Game.applyEvent Game.applyEngineEvent
  dsimp only [GameEvent.timeTraveled, GameEvent.change]
  rw [hb]
  unfold Game.applySingleRulesEventInBatch
  dsimp only [GameEvent.change]
  split <;> rfl

theorem execTimeTravelLoopStep_empty (g : Game) (times : Nat) (cause : Option EventCause) :
    execTimeTravelLoopStep g #[] times cause = (g, #[]) := by
  simp [execTimeTravelLoopStep]

theorem execTimeTravelLoopStep_zero_times (g : Game) (p : PlayerId) (cause : Option EventCause) :
    execTimeTravelLoopStep g #[p] 0 cause = (g, #[]) := by
  simp [execTimeTravelLoopStep]

/-- CR 800.4a: `execTimeTravelLoopStep` skips a departed player. -/
theorem execTimeTravelLoopStep_skips_departed (g : Game) (p : PlayerId) (times : Nat)
    (cause : Option EventCause) (hdead : g.stillInGame p = false) :
    execTimeTravelLoopStep g #[p] times cause = (g, #[]) := by
  simp [execTimeTravelLoopStep, hdead]

/-- Trampoline dispatch for `WorkStep.finishTimeTravelLoop` invokes `Game.finishTimeTravelLoop`. -/
theorem stepWorkStepWith_finishTimeTravelLoop (g : Game) (drain : TrampolineDrain)
    (p : PlayerId) (remainingAdd remainingRemove addedIds removedIds : Array ObjectId)
    (chosenEmpty : Bool) (cause : Option EventCause) :
    g.stepWorkStepWith drain
        (.finishTimeTravelLoop p remainingAdd remainingRemove addedIds removedIds chosenEmpty cause) =
      g.finishTimeTravelLoop p remainingAdd remainingRemove addedIds removedIds chosenEmpty cause := rfl

/-- Trampoline dispatch for `WorkStep.continueTimeTravel` invokes `Game.continueTimeTravel`. -/
theorem stepWorkStepWith_continueTimeTravel (g : Game) (drain : TrampolineDrain)
    (p : PlayerId) (remaining : Nat) (cause : Option EventCause) :
    g.stepWorkStepWith drain (.continueTimeTravel p remaining cause) =
      g.continueTimeTravel p remaining cause := rfl

/-! ### 5. CR 701.56a Event Reducer, History Query, & Action Separation -/

/-- `PlayerEvent.timeTraveled` is a pure marker/history event (individual counter additions
and removals are reduced via their own `PermanentEvent.counters` events). -/
theorem applyPlayerEvent_timeTraveled (g : Game) (p : PlayerId)
    (added removed : Array ObjectId) :
    g.applyPlayerEvent (.timeTraveled p added removed) = g := rfl

theorem applyPlayerEvent_timeTraveled_objects_unchanged (g : Game) (p : PlayerId)
    (added removed : Array ObjectId) :
    (g.applyPlayerEvent (.timeTraveled p added removed)).objects = g.objects := rfl

theorem applyPlayerEvent_timeTraveled_players_unchanged (g : Game) (p : PlayerId)
    (added removed : Array ObjectId) :
    (g.applyPlayerEvent (.timeTraveled p added removed)).players = g.players := rfl

theorem timeTraveledThisTurn_singleton (turn : Nat) (p : PlayerId)
    (added removed : Array ObjectId) :
    GameEvent.timeTraveledThisTurn
        #[GameEvent.timeTraveled turn p (added := added) (removed := removed)] turn p = true := by
  simp [GameEvent.timeTraveledThisTurn, GameEvent.anyTurnRange, GameEvent.timeTraveled,
    GameEvent.turn, GameEvent.change]

theorem timeTraveledThisTurn_other_player_false (turn : Nat) (p q : PlayerId)
    (added removed : Array ObjectId) (hne : p ≠ q) :
    GameEvent.timeTraveledThisTurn
        #[GameEvent.timeTraveled turn p (added := added) (removed := removed)] turn q = false := by
  have hbeq : (p == q) = false := by
    cases h : (p == q)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hne
  simp [GameEvent.timeTraveledThisTurn, GameEvent.anyTurnRange, GameEvent.timeTraveled,
    GameEvent.turn, GameEvent.change, hbeq]

theorem timeTraveledThisTurn_other_turn_false (t1 t2 : Nat) (p : PlayerId)
    (added removed : Array ObjectId) (hne : t1 ≠ t2) :
    GameEvent.timeTraveledThisTurn
        #[GameEvent.timeTraveled t1 p (added := added) (removed := removed)] t2 p = false := by
  simp [GameEvent.timeTraveledThisTurn, GameEvent.anyTurnRange, GameEvent.timeTraveled,
    GameEvent.turn, GameEvent.change, hne]

/-- CR 701.22a / 701.56a: Time travel never satisfies `GameEvent.scried`. -/
theorem scried_ignores_timeTraveled (turn : Nat) (p q : PlayerId)
    (added removed : Array ObjectId) :
    GameEvent.scried
        #[GameEvent.timeTraveled turn p (added := added) (removed := removed)] turn q = false := by
  simp [GameEvent.scried, GameEvent.anyTurnRange, GameEvent.timeTraveled,
    GameEvent.turn, GameEvent.change]

/-- CR 701.25a / 701.56a: Time travel never satisfies `GameEvent.surveilled`. -/
theorem surveilled_ignores_timeTraveled (turn : Nat) (p q : PlayerId)
    (added removed : Array ObjectId) :
    GameEvent.surveilled
        #[GameEvent.timeTraveled turn p (added := added) (removed := removed)] turn q = false := by
  simp [GameEvent.surveilled, GameEvent.anyTurnRange, GameEvent.timeTraveled,
    GameEvent.turn, GameEvent.change]

/-- CR 701.29a / 701.56a: Time travel never satisfies `GameEvent.fatesealedThisTurn`. -/
theorem fatesealedThisTurn_ignores_timeTraveled (turn : Nat) (p q : PlayerId)
    (added removed : Array ObjectId) :
    GameEvent.fatesealedThisTurn
        #[GameEvent.timeTraveled turn p (added := added) (removed := removed)] turn q = false := by
  simp [GameEvent.fatesealedThisTurn, GameEvent.anyTurnRange, GameEvent.timeTraveled,
    GameEvent.turn, GameEvent.change]

end Game
end Mtg.Engine
