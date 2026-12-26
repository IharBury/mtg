import Mtg.Engine.Proofs.RulesNoAttackersSkip

/-!
# Concrete End-to-End CR 508.8 Witnesses & Clean-Board SBA/Trigger Lemmas (`Mtg.Engine.Proofs.RulesNoAttackersSkipConcrete`)

Companion non-precompiled Tier-B proof module for `Mtg.Engine.Proofs.RulesNoAttackersSkip`.
Demonstrates non-vacuity of the tightened reachable-step end-to-end CR 508.8 compositions
on ordinary game states without extra axioms, `sorry`, `admit`, or `native_decide`:

1. **Reusable Clean-Board State-Trigger & SBA No-Op Lemmas**:
   - `Game.queueStateTriggers_of_no_bf_triggers`: proves `queueStateTriggers` is a no-op
     when no battlefield permanent has state-triggered abilities and `nextObjectId` is sane.
   - `Game.runSingleSbaPass_eq_sbaCheckedNoopState_of_clean`: proves `runSingleSbaPass`
     equals `(g.sbaCheckedNoopState, false)` on clean boards with no active SBAs, accounting
     for the `.sbaChecked` event recorded and batch-closed by `runSingleSbaPass`.

2. **Concrete End-to-End CR 508.8 Instantiations**:
   - `Game.concrete_empty_declareAttackers_skips`: instantiates
     `declareAttackers_empty_ok_advanceStep_skips` on `concreteEmptyDeclGame`, showing
     `declareAttackers` with an empty declaration succeeds and `stepTurnMachineWith .advanceStep`
     skips directly to `.beginStepCont .endOfCombat`.
   - `Game.concrete_nonempty_declareAttackers_noSkip`: instantiates
     `declareAttackers_nonempty_ok_noEnlist_advanceStep_noSkip` on `concreteNonemptyDeclGame`,
     showing a non-empty non-Enlist attack succeeds and advances to `.beginStepCont .declareBlockers`.
   - `Game.concrete_soleEnlist_declareAttackers_noSkip`: instantiates
     `answerChooseObjects_enlistCreature_final_pick_soleEnlist_advanceStep_noSkip` on
     `concreteSoleEnlistStartGame`, showing `declareAttackers` opens the CR 702.154a Enlist
     prompt, picking the helper creature resolves the prompt and drains the sole Enlist
     reflexive trigger without `hterm`, and `stepTurnMachineWith .advanceStep` advances to
     `.beginStepCont .declareBlockers`.
-/

namespace Mtg.Engine
namespace Game

private theorem array_forIn_id_const {α β : Type} (xs : Array α) (b : β)
    (f : α → β → Id (ForInStep β))
    (hf : ∀ x ∈ xs, f x b = ForInStep.yield b) :
    forIn (m := Id) xs b f = b := by
  rw [← Array.forIn_toList]
  have h : ∀ (ls : List α), (∀ x ∈ ls, f x b = ForInStep.yield b) →
      forIn (m := Id) ls b f = b := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hls
      simp only [List.forIn_cons, hls x (List.mem_cons_self ..), Bind.bind]
      exact ih (fun y hy => hls y (List.mem_cons_of_mem x hy))
  exact h xs.toList (fun x hx => hf x (Array.mem_toList_iff.mp hx))

private theorem range_forIn_id_const {β : Type} (n : Nat) (b : β)
    (f : Nat → β → Id (ForInStep β))
    (hf : ∀ i, i < n → f i b = ForInStep.yield b) :
    forIn (m := Id) ([0:n] : Std.Legacy.Range) b f = b := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([0:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
  simp only [hsz]
  have haux : ∀ (s len : Nat),
      (∀ i, s ≤ i → i < s + len → f i b = ForInStep.yield b) →
      forIn (m := Id) (List.range' s len 1) b f = b := by
    intro s len
    induction len generalizing s with
    | zero => intro _; rfl
    | succ len ih =>
      intro h
      simp only [List.range'_succ, List.forIn_cons, h s (Nat.le_refl _) (by omega), Bind.bind]
      exact ih (s + 1) (fun i h1 h2 => h i (by omega) (by omega))
  exact haux 0 n (fun i _ hi => hf i (by omega))

private theorem array_foldl_const {α β : Type} (xs : Array α) (b : β) (f : β → α → β)
    (hf : ∀ x ∈ xs, f b x = b) : xs.foldl f b = b := by
  rw [← Array.foldl_toList]
  have h : ∀ (ls : List α), (∀ x ∈ ls, f b x = b) → ls.foldl f b = b := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hls; simp only [List.foldl_cons, hls x (List.mem_cons_self ..)]
      exact ih (fun y hy => hls y (List.mem_cons_of_mem x hy))
  exact h xs.toList (fun x hx => hf x (Array.mem_toList_iff.mp hx))

private theorem array_filterMap_eq_empty {α β : Type} (xs : Array α) (f : α → Option β)
    (hf : ∀ x ∈ xs, f x = none) : xs.filterMap f = #[] := by
  apply Array.eq_empty_of_size_eq_zero
  cases h : (xs.filterMap f).isEmpty with
  | true => exact Array.isEmpty_iff_size_eq_zero.mp h
  | false =>
    exfalso
    have hpos : 0 < (xs.filterMap f).size := by
      cases hs : (xs.filterMap f).size with
      | zero => rw [Array.isEmpty_iff_size_eq_zero.mpr hs] at h; cases h
      | succ n => exact Nat.zero_lt_succ n
    have hmem : (xs.filterMap f)[0]'hpos ∈ xs.filterMap f := Array.getElem_mem hpos
    rcases Array.mem_filterMap.mp hmem with ⟨x, hx, hfx⟩
    rw [hf x hx] at hfx; cases hfx

theorem queueStateTriggers_of_no_bf_triggers (g : Game)
    (h : g.battlefield.all (fun o => (g.triggeredAbilities o).isEmpty) = true) :
    g.queueStateTriggers = g := by
  have hmem : ∀ o ∈ g.battlefield, g.triggeredAbilities o = #[] := by
    intro o ho
    have hall := Array.all_eq_true.mp h
    rcases Array.mem_iff_getElem.mp ho with ⟨i, hi, rfl⟩
    exact Array.eq_empty_of_size_eq_zero (Array.isEmpty_iff_size_eq_zero.mp (hall i hi))
  unfold queueStateTriggers
  dsimp only [Id.run, Bind.bind, Pure.pure, Id.instMonad]
  apply array_forIn_id_const
  intro o ho
  cases g.controllerOf o with
  | none => rfl
  | some ctrl =>
    dsimp only
    cases g.stillInGame ctrl with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      congr 1
      rw [hmem o ho]
      exact array_forIn_id_const #[] g _ (fun _ hx => absurd hx (Array.not_mem_empty _))

private theorem array_filterMap_map_eq_empty {α β γ : Type} (xs : Array α) (m : α → β) (f : β → Option γ)
    (hf : ∀ x ∈ xs, f (m x) = none) : (xs.map m).filterMap f = #[] :=
  array_filterMap_eq_empty (xs.map m) f fun b hb => by
    rcases Array.mem_map.mp hb with ⟨x, hx, rfl⟩
    exact hf x hx

private theorem array_filter_contains_false {α : Type} [BEq α] (xs : Array α) (p : α → Bool) (a : α)
    (h : xs.contains a = false) : (xs.filter p).contains a = false := by
  cases hc : (xs.filter p).contains a with
  | false => rfl
  | true =>
    exfalso
    rw [← Array.contains_toList, List.contains_iff_exists_mem_beq] at hc
    rcases hc with ⟨x, hx, heq⟩
    have hx' : x ∈ xs := (Array.mem_filter.mp (Array.mem_toList_iff.mp hx)).1
    have htrue : xs.contains a = true := by
      rw [← Array.contains_toList, List.contains_iff_exists_mem_beq]
      exact ⟨x, Array.mem_toList_iff.mpr hx', heq⟩
    rw [h] at htrue; cases htrue

private theorem range_forIn_id_zero {β : Type} (b : β)
    (f : Nat → β → Id (ForInStep β)) :
    forIn (m := Id) ([0:0] : Std.Legacy.Range) b f = b :=
  range_forIn_id_const 0 b f (fun _ hi => absurd hi (Nat.not_lt_zero _))

private theorem array_forIn_id_empty {α β : Type} (b : β)
    (f : α → β → Id (ForInStep β)) :
    forIn (m := Id) (#[] : Array α) b f = b :=
  array_forIn_id_const #[] b f (fun _ hx => absurd hx (Array.not_mem_empty _))

private theorem change_sbaChecked_eq_pushEvent (g : Game) :
    g.change .sbaChecked = g.pushEvent (GameEvent.engine g.turnNumber .sbaChecked) := by
  unfold Game.change Game.applyEngineEvent Game.applyChange Game.applyEngineChange
  rfl

private theorem bind_id_step {α β : Type} {x y : α} {k : α → β} {rhs : β}
    (h1 : x = y) (h2 : k y = rhs) : Bind.bind (m := Id) x k = rhs := by
  rw [h1]; exact h2

private theorem decideGameIfFinished_change_sbaChecked_none (g : Game)
    (h : g.decideGameIfFinished = none) :
    (g.change .sbaChecked).decideGameIfFinished = none := by
  rw [change_sbaChecked_eq_pushEvent]
  let g1 : Game := g.pushEvent (GameEvent.engine g.turnNumber .sbaChecked)
  change g1.decideGameIfFinished = none
  unfold decideGameIfFinished at h ⊢
  dsimp only at h ⊢
  have hover : g1.over = g.over := rfl
  have hliv : g1.livingPlayers = g.livingPlayers := rfl
  have hpl : g1.players = g.players := rfl
  have hopp : ∀ p, g1.livingOpponents p = g.livingOpponents p := fun _ => rfl
  split at h
  · rename_i ho
    have ho' : g1.over = true := hover.trans ho
    simp only [ho', ↓reduceIte]
  · rename_i ho
    have ho' : g1.over = false := by
      rw [hover]; cases hb : g.over with | false => rfl | true => exact absurd hb ho
    simp only [ho', Bool.false_eq_true, ↓reduceIte]
    split at h
    · cases h
    · rename_i h0
      have h0' : (g1.livingPlayers.size == 0) = false := by
        rw [hliv]; cases hb : (g.livingPlayers.size == 0) with | false => rfl | true => exact absurd hb h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i h1
        have h1' : ((g1.livingPlayers.size == 1 || decide (g1.livingPlayers.size < g1.players.size)) &&
            g1.livingPlayers.all (fun pl => (g1.livingOpponents pl.id).isEmpty)) = true := by
          simpa only [hliv, hpl, hopp] using h1
        simp only [h1', ↓reduceIte]
        cases hget : g.livingPlayers[0]? with
        | none =>
          have hget' : g1.livingPlayers[0]? = none := hget
          rw [hget']
        | some w => rw [hget] at h; cases h
      · rename_i h1
        have h1' : ((g1.livingPlayers.size == 1 || decide (g1.livingPlayers.size < g1.players.size)) &&
            g1.livingPlayers.all (fun pl => (g1.livingOpponents pl.id).isEmpty)) = false := by
          cases hb : ((g1.livingPlayers.size == 1 || decide (g1.livingPlayers.size < g1.players.size)) &&
            g1.livingPlayers.all (fun pl => (g1.livingOpponents pl.id).isEmpty)) with
          | false => rfl
          | true =>
            exfalso; apply h1
            simpa only [hliv, hpl, hopp] using hb
        simp only [h1', Bool.false_eq_true, ↓reduceIte]

private theorem finishSbaSweep_empty_noop (g : Game) (preBf : Array GameObject)
    (hnoCounters : preBf.all (fun o =>
      match g.findObject? o.id with
      | some cur => !cur.isOnBattlefield ||
          (Nat.min cur.status.plusOnePlusOne cur.status.minusOneMinusOne == 0 &&
            (g.counterLimitRemovalsOf cur).isEmpty)
      | none => true) = true)
    (hnotFin : (g.change .sbaChecked).decideGameIfFinished = none) :
    g.finishSbaSweep #[] preBf (.counterAnnihilation 0) #[] #[] #[] #[] #[] #[] #[] #[] #[] #[] (changedIn := false) =
      (g.change .sbaChecked, (false, false)) := by
  have hall : ∀ (i : Nat), (hi : i < preBf.size) →
      match g.findObject? (preBf[i]'hi).id with
      | some cur => cur.isOnBattlefield = false ∨
          (Nat.min cur.status.plusOnePlusOne cur.status.minusOneMinusOne = 0 ∧
            (g.counterLimitRemovalsOf cur).isEmpty = true)
      | none => True := by
    intro i hi
    have h := Array.all_eq_true.mp hnoCounters i hi
    cases hf : g.findObject? (preBf[i]'hi).id with
    | none => trivial
    | some cur =>
      rw [hf] at h
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at h
      exact h
  unfold finishSbaSweep
  dsimp only [Id.run, Pure.pure]
  refine bind_id_step (range_forIn_id_const preBf.size (none, g, false) _ fun i hi => ?_) ?_
  · simp only [Array.getElem?_eq_getElem hi]
    have hci := hall i hi
    cases hf : g.findObject? (preBf[i]'hi).id with
    | none => rfl
    | some cur =>
      rw [hf] at hci; dsimp only
      rcases hci with hbf | ⟨hk, _⟩
      · simp [hbf]
      · cases cur.isOnBattlefield <;> simp [hk]
  · dsimp only
    refine bind_id_step (range_forIn_id_const preBf.size (none, g, false) _ fun i hi => ?_) ?_
    · simp only [Array.getElem?_eq_getElem hi]
      have hci := hall i hi
      cases hf : g.findObject? (preBf[i]'hi).id with
      | none => rfl
      | some cur =>
        rw [hf] at hci; dsimp only
        rcases hci with hbf | ⟨_, hrem⟩
        · simp [hbf]
        · cases cur.isOnBattlefield <;> simp [hrem]
    · dsimp only
      refine bind_id_step (range_forIn_id_zero (none, g, false) _) ?_
      dsimp only
      refine bind_id_step (range_forIn_id_zero (none, g.change .sbaChecked, false) _) ?_
      dsimp only
      refine bind_id_step (range_forIn_id_zero (none, g.change .sbaChecked, false) _) ?_
      dsimp only
      refine bind_id_step (range_forIn_id_zero (none, g.change .sbaChecked, false) _) ?_
      dsimp only
      refine bind_id_step (range_forIn_id_zero (none, g.change .sbaChecked, false) _) ?_
      dsimp only
      refine bind_id_step (range_forIn_id_zero (none, g.change .sbaChecked, false) _) ?_
      dsimp only
      refine bind_id_step (range_forIn_id_zero (none, g.change .sbaChecked, false) _) ?_
      dsimp only
      refine bind_id_step (range_forIn_id_zero (none, g.change .sbaChecked, false) _) ?_
      dsimp only
      refine bind_id_step (array_forIn_id_empty (g.change .sbaChecked, false) _) ?_
      dsimp only
      refine bind_id_step (array_forIn_id_empty (g.change .sbaChecked, false) _) ?_
      dsimp only
      refine bind_id_step (array_forIn_id_empty (g.change .sbaChecked, false) _) ?_
      dsimp only
      simp only [Array.isEmpty_empty, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hnotFin]

private theorem findObject?_mem_objects_aux {g : Game} {id : ObjectId} {o : GameObject}
    (h : g.findObject? id = some o) : o ∈ g.objects := by
  unfold findObject? at h
  cases hi : g.findObjectIdx? id with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    dsimp only [Option.bind_some] at h
    cases hget : g.objects[i]? with
    | none => rw [hget] at h; cases h
    | some o' =>
      rw [hget] at h; injection h with heq; subst heq
      have hlt : i < g.objects.size := by
        cases Nat.lt_or_ge i g.objects.size with
        | inl hlt => exact hlt
        | inr hge => rw [Array.getElem?_eq_none hge] at hget; cases hget
      rw [Array.getElem?_eq_getElem hlt] at hget
      injection hget with hget; subst hget
      exact Array.getElem_mem hlt

private theorem zoneObjects_mem_aux (g : Game) (zk : ZoneKind) (o : GameObject)
    (hzo : o ∈ g.zoneObjects zk) : o ∈ g.objects ∧ (o.zone.kind == zk) = true := by
  unfold zoneObjects at hzo
  dsimp only at hzo
  by_cases hc : (g.stateIndex.objCount == g.objects.size) = true
  · simp only [hc, ↓reduceIte] at hzo
    cases hz : g.stateIndex.zoneIds? zk with
    | none =>
      rw [hz] at hzo
      exact Array.mem_filter.mp hzo
    | some ids =>
      rw [hz] at hzo
      rcases Array.mem_filterMap.mp hzo with ⟨id, _, hfm⟩
      cases hf : g.findObject? id with
      | none => rw [hf] at hfm; cases hfm
      | some o' =>
        rw [hf] at hfm
        by_cases hzk : (o'.zone.kind == zk) = true
        · simp only [hzk, ↓reduceIte, Option.some.injEq] at hfm
          subst hfm
          exact ⟨findObject?_mem_objects_aux hf, hzk⟩
        · simp only [hzk, Bool.false_eq_true, ↓reduceIte] at hfm; cases hfm
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hzo
    exact Array.mem_filter.mp hzo

private theorem battlefield_mem_aux (g : Game) (o : GameObject) (ho : o ∈ g.battlefield) :
    o ∈ g.objects ∧ o.isOnBattlefield = true := by
  have hfilt := Array.mem_filter.mp ho
  have hm := zoneObjects_mem_aux g .battlefield o hfilt.1
  refine ⟨hm.1, ?_⟩
  unfold GameObject.isOnBattlefield
  have hzk := hm.2
  have hph : (!o.status.phasedOut) = true := hfilt.2
  cases hz : o.zone with
  | battlefield => simp only [hph, Bool.and_true]; rfl
  | _ => rw [hz] at hzk; cases hzk

private theorem sbaApplyPlayerLosses_noop (g : Game)
    (hnoLoss : g.players.all (fun pl =>
      match g.findPlayer? pl.id with
      | none => true
      | some curPl =>
        !g.stillInGame pl.id ||
          (curPl.life > 0 && !g.drewFromEmpty pl.id &&
            !(g.teamPoison pl.id ≥ (let team := g.teamMembers pl.id; if team.size ≤ 1 then 10 else 10 + 5 * (team.size - 1))))) = true) :
    sbaApplyPlayerLosses g false = (g, false) := by
  unfold sbaApplyPlayerLosses
  apply array_foldl_const
  intro pl hpl
  rcases Array.mem_iff_getElem.mp hpl with ⟨i, hi, rfl⟩
  have h := Array.all_eq_true.mp hnoLoss i hi
  dsimp only
  cases hf : g.findPlayer? (g.players[i]'hi).id with
  | none => rfl
  | some curPl =>
    rw [hf] at h; dsimp only at h ⊢
    cases hst : g.stillInGame (g.players[i]'hi).id with
    | false => rfl
    | true =>
      rw [hst] at h
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      have hnotle : decide (curPl.life ≤ 0) = false := decide_eq_false (by omega)
      have hnotPoi : ¬(g.teamPoison (g.players[i]'hi).id ≥
          if (g.teamMembers (g.players[i]'hi).id).size ≤ 1 then 10
          else 10 + 5 * ((g.teamMembers (g.players[i]'hi).id).size - 1)) :=
        of_decide_eq_false h.2
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotle, Bool.false_and, h.1.2, hnotPoi]

private def cleanZeroSbaObjectsBool (g : Game) : Bool :=
  (g.zoneObjects .command).isEmpty &&
  g.objects.all (fun o =>
    !o.printed.isToken && !o.isCopy && !o.isLkiSnapshot &&
    !o.status.faceDown && !isBestowAura o && o.status.chosenCardType.isNone &&
    !o.printed.hasSimpleKeyword .changeling &&
    !o.printed.hasSimpleKeyword (.mechanic .livingMetal) &&
    !o.printed.hasReconfigure &&
    !o.printed.keywords.contains .startYourEngines &&
    o.printed.staticAbilities.isEmpty &&
    !o.printed.types.contains .planeswalker &&
    !o.printed.types.contains .battle &&
    !o.printed.subtypes.contains .saga &&
    !o.printed.subtypes.contains .aura &&
    o.attachedTo.isNone && o.attachedToPlayer.isNone && o.status.pairedWith.isNone &&
    o.status.plusOnePlusOne == 0 && o.status.minusOneMinusOne == 0 &&
    o.status.damage == 0 &&
    (!o.isOnBattlefield || !g.isCreature o ||
      (g.toughness o > 0 && !g.deathtouchDealtSinceLastSba o.id)))

private def CleanZeroSbaObjects (g : Game) : Prop :=
  cleanZeroSbaObjectsBool g = true

private theorem cleanZeroSbaObjects_cmd_empty {g : Game} (hnoObjSba : CleanZeroSbaObjects g) :
    (g.zoneObjects .command).isEmpty = true :=
  (Bool.and_eq_true _ _ |>.mp hnoObjSba).1

private theorem cleanZeroSbaObjects_proj {g : Game} (hnoObjSba : CleanZeroSbaObjects g) :
    ∀ o ∈ g.objects,
      o.printed.isToken = false ∧ o.isCopy = false ∧ o.isLkiSnapshot = false ∧
      o.status.faceDown = false ∧ isBestowAura o = false ∧ o.status.chosenCardType.isNone = true ∧
      o.printed.hasSimpleKeyword .changeling = false ∧
      o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false ∧
      o.printed.hasReconfigure = false ∧
      o.printed.keywords.contains .startYourEngines = false ∧
      o.printed.staticAbilities.isEmpty = true ∧
      o.printed.types.contains .planeswalker = false ∧
      o.printed.types.contains .battle = false ∧
      o.printed.subtypes.contains .saga = false ∧
      o.printed.subtypes.contains .aura = false ∧
      o.attachedTo.isNone = true ∧ o.attachedToPlayer.isNone = true ∧ o.status.pairedWith.isNone = true ∧
      o.status.plusOnePlusOne = 0 ∧ o.status.minusOneMinusOne = 0 ∧
      o.status.damage = 0 ∧
      ((o.isOnBattlefield = false ∨ g.isCreature o = false) ∨
        (g.toughness o > 0 ∧ g.deathtouchDealtSinceLastSba o.id = false)) := by
  intro o ho
  rcases Array.mem_iff_getElem.mp ho with ⟨i, hi, rfl⟩
  have hall := (Bool.and_eq_true _ _ |>.mp hnoObjSba).2
  have h := Array.all_eq_true.mp hall i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.2,
    h.1.1.1.1.1.2,
    h.1.1.1.1.2,
    h.1.1.1.2,
    h.1.1.2,
    h.1.2,
    h.2⟩

private theorem sbaPrePasses_noop (g0 : Game)
    (heff : g0.activeEffects = #[])
    (hnoObjSba : CleanZeroSbaObjects g0)
    (hnoLoss : g0.players.all (fun pl =>
      pl.graveyard.isEmpty &&
      match g0.findPlayer? pl.id with
      | none => true
      | some curPl =>
        !g0.stillInGame pl.id ||
          (curPl.life > 0 && !g0.drewFromEmpty pl.id &&
            !(g0.teamPoison pl.id ≥ (let team := g0.teamMembers pl.id; if team.size ≤ 1 then 10 else 10 + 5 * (team.size - 1))))) = true) :
    g0.layerSummary = {} ∧
    sbaApplySoulbondUnpair g0.battlefield g0 false = (g0, false) ∧
    sbaApplySiegeProtectors g0.battlefield g0 false = (g0, false) ∧
    sbaApplyStartYourEngines g0.battlefield g0 false = (g0, false) ∧
    sbaApplyPlayerLosses g0 false = (g0, false) := by
  have hobjProp := cleanZeroSbaObjects_proj hnoObjSba
  have hbfMem := battlefield_mem_aux g0
  have hcmdMem : ∀ o ∈ g0.zoneObjects .command, o ∈ g0.objects := fun o ho => (zoneObjects_mem_aux g0 .command o ho).1
  have hls : g0.layerSummary = {} := by unfold layerSummary; rw [heff]; rfl
  refine ⟨hls, ?_, ?_, ?_, ?_⟩
  · unfold sbaApplySoulbondUnpair
    apply array_foldl_const; intro o ho
    have hp := (hobjProp o (hbfMem o ho).1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cases hpw : o.status.pairedWith with
    | none => rfl | some _ => rw [hpw] at hp; cases hp
  · unfold sbaApplySiegeProtectors
    have hnoBat : g0.battlefield.any (fun o => o.printed.types.contains .battle) = false := by
      rw [Array.any_eq_false]; intro i hi
      rw [(hobjProp _ (hbfMem _ (Array.getElem_mem hi)).1).2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact Bool.false_ne_true
    dsimp only; rw [hls, hnoBat]; rfl
  · unfold sbaApplyStartYourEngines
    have h1 : ∀ f : StaticAbility → Bool, g0.battlefield.any (fun o =>
        (o.isLkiSnapshot || !o.status.faceDown) &&
          (o.printed.keywords.contains .startYourEngines ||
            (!o.printed.staticAbilities.isEmpty &&
              o.printed.staticAbilities.any (staticDirectlyOrTransitivelyMatches f 4)))) = false := by
      intro f; rw [Array.any_eq_false]; intro i hi
      have hp := hobjProp _ (hbfMem _ (Array.getElem_mem hi)).1
      simp [hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1]
    have h2 : ∀ f : StaticAbility → Bool, g0.battlefield.any (fun src =>
        !src.status.faceDown && !src.printed.staticAbilities.isEmpty &&
          src.printed.staticAbilities.any (staticDirectlyOrTransitivelyMatches f 4)) = false := by
      intro f; rw [Array.any_eq_false]; intro i hi
      have hp := hobjProp _ (hbfMem _ (Array.getElem_mem hi)).1
      simp [hp.2.2.2.2.2.2.2.2.2.2.1]
    have h3 : ∀ f : StaticAbility → Bool, (g0.zoneObjects .command).any (fun emb =>
        !emb.printed.staticAbilities.isEmpty && emb.printed.types.isEmpty &&
          emb.printed.staticAbilities.any (staticDirectlyOrTransitivelyMatches f 4)) = false := by
      intro f; rw [Array.any_eq_false]; intro i hi
      have hp := hobjProp _ (hcmdMem _ (Array.getElem_mem hi))
      simp [hp.2.2.2.2.2.2.2.2.2.2.1]
    have h4 : ∀ p : ObjectId → Bool, g0.players.any (fun pl => pl.graveyard.any p) = false := by
      intro p; rw [Array.any_eq_false]; intro i hi
      have hpl := Array.all_eq_true.mp hnoLoss i hi
      have hgy : (g0.players[i]'hi).graveyard = #[] :=
        Array.eq_empty_of_size_eq_zero (Array.isEmpty_iff_size_eq_zero.mp (Bool.and_eq_true _ _ |>.mp hpl).1)
      rw [hgy, Array.any_empty]; exact Bool.false_ne_true
    have hcopy : ({} : LayerSummary).hasCopy = false := rfl
    have hab : ({} : LayerSummary).hasAbilities = false := rfl
    simp only [hls, hcopy, hab, h1, h2, h3, h4, Bool.false_and, Bool.or_self, Bool.not_false, ↓reduceIte]
  · exact sbaApplyPlayerLosses_noop g0 (by
      rw [Array.all_eq_true]; intro i hi
      exact (Bool.and_eq_true _ _ |>.mp (Array.all_eq_true.mp hnoLoss i hi)).2)

private theorem flushPendingPfeCheck_empty (g : Game) (h : g.pendingPfeCheck = #[]) (k : Bool) :
    g.flushPendingPfeCheck k = g := by
  unfold flushPendingPfeCheck
  simp only [h, Array.isEmpty_empty, Bool.true_or, ↓reduceIte]

private theorem finishOpenBatchSync_sbaChecked (g g0 : Game) (sup : Bool)
    (hg2Eq : ({ g0.change .sbaChecked with currentBatch := none, openBatch := {}, openBatchSuppressInteractive := false } : Game) =
      { g.change .sbaChecked with currentBatch := none, openBatch := {}, openBatchSuppressInteractive := false })
    (hsupEq : sup = (g.openBatchSuppressInteractive || g.suppressInteractiveReplay)) :
    (g0.change .sbaChecked).finishOpenBatchSync ⟨g.nextBatchId⟩ g.events.size sup = sbaCheckedNoopState g := by
  let g2 : Game := { g.change .sbaChecked with currentBatch := none, openBatch := {}, openBatchSuppressInteractive := false }
  have hg2Eq' : ({ g0.change .sbaChecked with currentBatch := none, openBatch := {}, openBatchSuppressInteractive := false } : Game) = g2 := hg2Eq
  have hevSlice : g2.events.extract (min g.events.size g2.events.size) g2.events.size =
      #[GameEvent.engine g.turnNumber .sbaChecked] := by
    have hev : g2.events = g.events.push (GameEvent.engine g.turnNumber .sbaChecked) := by
      dsimp only [g2]; rw [change_sbaChecked_eq_pushEvent]; rfl
    rw [hev, Array.size_push]
    have hmin : min g.events.size (g.events.size + 1) = g.events.size := by omega
    rw [hmin]
    apply Array.ext
    · simp
    · intro k hk1 hk2
      simp only [Array.size_extract, Array.size_push] at hk1
      have hk0 : k = 0 := by omega
      subst hk0
      simp [Array.getElem_extract, Array.getElem_push]
  have hfiltEmpty : (#[GameEvent.engine g.turnNumber .sbaChecked].filter (fun ev =>
      match ev.change with | .rules _ => ev.batch == some ⟨g.nextBatchId⟩ | .engine _ => false)) = #[] := rfl
  have hsup2 : (g.openBatchSuppressInteractive || g.suppressInteractiveReplay || g2.suppressInteractiveReplay) =
      (g.openBatchSuppressInteractive || g.suppressInteractiveReplay) := by
    have hs : g2.suppressInteractiveReplay = g.suppressInteractiveReplay := by
      dsimp only [g2]; rw [change_sbaChecked_eq_pushEvent]; rfl
    rw [hs]; cases g.openBatchSuppressInteractive <;> cases g.suppressInteractiveReplay <;> rfl
  have hev0 : (g0.change .sbaChecked).events = g2.events := by
    have h := congrArg Game.events hg2Eq'
    exact h
  unfold finishOpenBatchSync sbaCheckedNoopState
  change (let g2' := { g0.change .sbaChecked with currentBatch := none, openBatch := {}, openBatchSuppressInteractive := false }
    let slice := g2'.events.extract (min g.events.size g2'.events.size) g2'.events.size
    let batchEvents := slice.filter (fun ev => match ev.change with | .rules _ => ev.batch == some ⟨g.nextBatchId⟩ | .engine _ => false)
    let g3 := if sup || g2'.over || g2'.suppressInteractiveReplay || batchEvents.isEmpty then g2' else _
    if sup || g3.suppressInteractiveReplay then g3 else g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork)) =
    (if g.openBatchSuppressInteractive || g.suppressInteractiveReplay then g2
      else g2.flushPendingPfeCheck (keepStillPlayable := g2.hasPendingPfeWork))
  dsimp only
  have hcond : (sup || { g0.change .sbaChecked with currentBatch := none, openBatch := {}, openBatchSuppressInteractive := false }.over ||
      { g0.change .sbaChecked with currentBatch := none, openBatch := {}, openBatchSuppressInteractive := false }.suppressInteractiveReplay ||
      (((g0.change .sbaChecked).events.extract (min g.events.size (g0.change .sbaChecked).events.size) (g0.change .sbaChecked).events.size).filter
        (fun ev => match ev.change with | .rules _ => ev.batch == some ⟨g.nextBatchId⟩ | .engine _ => false)).isEmpty) = true := by
    rw [hev0, hevSlice, hfiltEmpty]; simp
  simp only [hcond, ↓reduceIte]
  rw [hg2Eq', hsupEq, hsup2]

def sbaPassBatchState (g : Game) : Game :=
  { g with
    currentBatch := some (⟨g.nextBatchId⟩, none)
    openBatch := g.captureOpenBatchSnapshot
    openBatchSuppressInteractive :=
      false || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }

private theorem withBatchCoreReturn_none_sbaChecked {α : Type} (g : Game)
    (f : Game → Game × α) (res : α)
    (hcb : g.currentBatch = none)
    (hpend : g.pending = .none)
    (hf : ∀ g0 : Game, g0 = sbaPassBatchState g → f g0 = (g0.change .sbaChecked, res)) :
    g.withBatchCoreReturn none f false = (sbaCheckedNoopState g, res) := by
  let g0 : Game := sbaPassBatchState g
  have hfg0 : f { g with
      currentBatch := some (⟨g.nextBatchId⟩, none)
      openBatch := g.captureOpenBatchSnapshot
      openBatchSuppressInteractive :=
        false || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay } =
      (g0.change .sbaChecked, res) := hf g0 rfl
  unfold withBatchCoreReturn
  rw [hcb]
  dsimp only
  rw [hfg0]
  dsimp only
  have hpend1 : (g0.change .sbaChecked).pending = .none := by
    rw [change_sbaChecked_eq_pushEvent]; exact hpend
  rw [hpend1]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  congr 1
  exact finishOpenBatchSync_sbaChecked g g0
    (false || g.openBatchSuppressInteractive || (g0.change .sbaChecked).suppressInteractiveReplay)
    (by rw [change_sbaChecked_eq_pushEvent, change_sbaChecked_eq_pushEvent]; rfl)
    (by
      rw [change_sbaChecked_eq_pushEvent]
      have hs : (g0.pushEvent (GameEvent.engine g0.turnNumber .sbaChecked)).suppressInteractiveReplay =
          g.suppressInteractiveReplay := rfl
      rw [hs]; rfl)

theorem runSingleSbaPass_eq_sbaCheckedNoopState_of_clean (g : Game)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hcb : g.currentBatch = none)
    (hqle : g.queuedLinkedExile = #[])
    (hpfe : g.pendingPfeCheck = #[])
    (heff : g.activeEffects = #[])
    (hnoObjSba : CleanZeroSbaObjects (sbaPassBatchState g))
    (hnoLeg : ((sbaPassBatchState g).legendRuleGroups (some ((sbaPassBatchState g).battlefield.map (·.id)))).isEmpty = true)
    (hnoWorld : ((sbaPassBatchState g).worldRuleMoves (sbaPassBatchState g).battlefield).isEmpty = true)
    (hnoCtrs : (sbaPassBatchState g).battlefield.all (fun o =>
      match (sbaPassBatchState g).findObject? o.id with
      | some cur => !cur.isOnBattlefield ||
          (Nat.min cur.status.plusOnePlusOne cur.status.minusOneMinusOne == 0 &&
            ((sbaPassBatchState g).counterLimitRemovalsOf cur).isEmpty)
      | none => true) = true)
    (hnoLoss : (sbaPassBatchState g).players.all (fun pl =>
      pl.graveyard.isEmpty &&
      match (sbaPassBatchState g).findPlayer? pl.id with
      | none => true
      | some curPl =>
        !(sbaPassBatchState g).stillInGame pl.id ||
          (curPl.life > 0 && !(sbaPassBatchState g).drewFromEmpty pl.id &&
            !((sbaPassBatchState g).teamPoison pl.id ≥
              (let team := (sbaPassBatchState g).teamMembers pl.id; if team.size ≤ 1 then 10 else 10 + 5 * (team.size - 1))))) = true)
    (hnotFin : (sbaPassBatchState g).decideGameIfFinished.isNone = true) :
    g.runSingleSbaPass = (sbaCheckedNoopState g, false) := by
  have hsbaPaused : g.sbaPaused = false := by unfold sbaPaused; rw [hpend]
  unfold runSingleSbaPass runSingleSbaPassWith
  simp only [hover, hsbaPaused, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [withBatchCoreReturn_none_sbaChecked g _ (false, false) hcb hpend]
  · dsimp only
    have hnoopEq : sbaCheckedNoopState g =
        { g.change .sbaChecked with currentBatch := none, openBatch := {}, openBatchSuppressInteractive := false } := by
      unfold sbaCheckedNoopState
      dsimp only
      split
      · rfl
      · exact flushPendingPfeCheck_empty _ (by rw [change_sbaChecked_eq_pushEvent]; exact hpfe) _
    have hnoopCb : (sbaCheckedNoopState g).currentBatch = none := by rw [hnoopEq]
    have hnoopQle : (sbaCheckedNoopState g).queuedLinkedExile = #[] := by
      rw [hnoopEq, change_sbaChecked_eq_pushEvent]; exact hqle
    have hnoopPaused : (sbaCheckedNoopState g).sbaPaused = false := by
      rw [hnoopEq]; unfold sbaPaused; rw [change_sbaChecked_eq_pushEvent]
      have hp' : ({ g.pushEvent (GameEvent.engine g.turnNumber .sbaChecked) with
          currentBatch := none, openBatch := {}, openBatchSuppressInteractive := false } : Game).pending = .none := hpend
      rw [hp']
    simp only [hnoopCb, hnoopQle, Option.isSome_none, Array.isEmpty_empty, Bool.false_or, ↓reduceIte, hnoopPaused]
  · intro g0 hg0
    have hg0Pend : g0.pending = .none := by rw [hg0]; exact hpend
    have hg0Eff : g0.activeEffects = #[] := by rw [hg0]; exact heff
    have hg0Obj : CleanZeroSbaObjects g0 := by rw [hg0]; exact hnoObjSba
    have hg0Leg : (g0.legendRuleGroups (some (g0.battlefield.map (·.id)))).isEmpty = true := by rw [hg0]; exact hnoLeg
    have hg0World : (g0.worldRuleMoves g0.battlefield).isEmpty = true := by rw [hg0]; exact hnoWorld
    have hg0Ctrs : g0.battlefield.all (fun o =>
        match g0.findObject? o.id with
        | some cur => !cur.isOnBattlefield ||
            (Nat.min cur.status.plusOnePlusOne cur.status.minusOneMinusOne == 0 &&
              (g0.counterLimitRemovalsOf cur).isEmpty)
        | none => true) = true := by rw [hg0]; exact hnoCtrs
    have hg0Loss : g0.players.all (fun pl =>
        pl.graveyard.isEmpty &&
        match g0.findPlayer? pl.id with
        | none => true
        | some curPl =>
          !g0.stillInGame pl.id ||
            (curPl.life > 0 && !g0.drewFromEmpty pl.id &&
              !(g0.teamPoison pl.id ≥ (let team := g0.teamMembers pl.id; if team.size ≤ 1 then 10 else 10 + 5 * (team.size - 1))))) = true := by rw [hg0]; exact hnoLoss
    have hg0Fin : g0.decideGameIfFinished = none := by rw [hg0]; exact Option.isNone_iff_eq_none.mp hnotFin
    have hobjProp := cleanZeroSbaObjects_proj hg0Obj
    have hbfMem := battlefield_mem_aux g0
    have hcmdMem : ∀ o ∈ g0.zoneObjects .command, o ∈ g0.objects := fun o ho => (zoneObjects_mem_aux g0 .command o ho).1
    rcases sbaPrePasses_noop g0 hg0Eff hg0Obj hg0Loss with ⟨hls, hsoul, hsiege, hsye, hloss⟩
    have hfin1 : (g0.change .sbaChecked).decideGameIfFinished = none :=
      decideGameIfFinished_change_sbaChecked_none g0 hg0Fin
    have hleg0 : g0.legendRuleGroups (some (g0.battlefield.map (·.id))) = #[] :=
      Array.eq_empty_of_size_eq_zero (Array.isEmpty_iff_size_eq_zero.mp hg0Leg)
    have hworld0 : g0.worldRuleMoves g0.battlefield = #[] :=
      Array.eq_empty_of_size_eq_zero (Array.isEmpty_iff_size_eq_zero.mp hg0World)
    have htokCopy : g0.objects.foldl (fun (toks, copies) o =>
        let toks' := if o.printed.isToken && o.zone != .battlefield then toks.push o.id else toks
        let copies' := if o.isCopy && !o.printed.isToken && o.zone != .stack && o.zone != .battlefield &&
            !(o.zone == .exile && (g0.playPermissionEntriesOf o.id).any (fun (_, _, perm, _) => perm.prepareSource.isSome)) then
          copies.push o.id else copies
        (toks', copies')) (#[], #[]) = (#[], #[]) := by
      apply array_foldl_const; intro o ho; have hp := hobjProp o ho; simp [hp.1, hp.2.1]
    have hvictims : g0.battlefield.filterMap (fun o =>
        if !g0.isCreature o then none
        else
          let t := g0.toughness o
          let lethalStat := g0.lethalDamageStat o
          if t ≤ 0 then some ({ objectId := o.id, reason := s!"{g0.name o} dies (toughness {t})", verb := some .put, sba := .zeroOrLessToughness } : SbaGraveyardMove)
          else if o.status.damage > 0 && o.status.damage ≥ lethalStat && !g0.hasIndestructible o then some ({ objectId := o.id, reason := s!"{g0.name o} dies from lethal damage", verb := some .destroy, sba := .lethalDamage } : SbaGraveyardMove)
          else if g0.deathtouchDealtSinceLastSba o.id && !g0.hasIndestructible o then some ({ objectId := o.id, reason := s!"{g0.name o} dies from deathtouch", verb := some .destroy, sba := .deathtouchDamage } : SbaGraveyardMove)
          else none) = #[] := by
      apply array_filterMap_eq_empty; intro o ho
      have hm := hbfMem o ho; have hp := hobjProp o hm.1
      rcases hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with (hbfF | hnc) | ⟨ht, hdt⟩
      · rw [hm.2] at hbfF; cases hbfF
      · simp [hnc]
      · have hnotle : ¬(g0.toughness o ≤ 0) := by omega
        have hd0 : o.status.damage = 0 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        cases g0.isCreature o <;> simp [hnotle, hd0, hdt]
    rw [hg0Pend]
    dsimp only
    rw [hsoul, hsiege, hsye, hloss, hg0Fin, hvictims, hleg0, hworld0, htokCopy]
    have hbfSt : ∀ f : StaticAbility → Bool, g0.battlefield.any (fun src => !src.status.faceDown && !src.printed.staticAbilities.isEmpty &&
        src.printed.staticAbilities.any f) = false := by
      intro f; rw [Array.any_eq_false]; intro i hi
      have hpi := hobjProp _ (hbfMem _ (Array.getElem_mem hi)).1; simp [hpi.2.2.2.2.2.2.2.2.2.2.1]
    have hcmdSt : ∀ f : StaticAbility → Bool, (g0.zoneObjects .command).any (fun emb => !emb.printed.staticAbilities.isEmpty &&
        emb.printed.types.isEmpty && emb.printed.staticAbilities.any f) = false := by
      intro f; rw [Array.any_eq_false]; intro i hi
      have hpi := hobjProp _ (hcmdMem _ (Array.getElem_mem hi)); simp [hpi.2.2.2.2.2.2.2.2.2.2.1]
    have hlsType : ({} : LayerSummary).hasType = false := rfl
    have hlsGrant : ({} : LayerSummary).hasGrantedStaticAbilities = false := rfl
    have hlsCopy : ({} : LayerSummary).hasCopy = false := rfl
    have hlsText : ({} : LayerSummary).hasText = false := rfl
    have hl4Obj : ∀ o ∈ g0.battlefield,
        o.isOnBattlefield = true ∧
        o.isLkiSnapshot = false ∧
        o.status.faceDown = false ∧
        isBestowAura o = false ∧
        o.status.chosenCardType.isNone = true ∧
        o.printed.hasSimpleKeyword .changeling = false ∧
        o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false ∧
        o.printed.hasReconfigure = false ∧
        o.printed.staticAbilities = #[] ∧
        o.printed.types.contains .planeswalker = false ∧
        o.printed.types.contains .battle = false ∧
        (if (o.printed.types.contains .creature || o.printed.types.contains .kindred) = true
          then o.printed.subtypes else o.printed.subtypes.filter CardSubtype.isNoncreature).contains .saga = false ∧
        (if (o.printed.types.contains .creature || o.printed.types.contains .kindred) = true
          then o.printed.subtypes else o.printed.subtypes.filter CardSubtype.isNoncreature).contains .aura = false ∧
        o.attachedTo = none ∧
        o.attachedToPlayer = none := by
      intro o ho; have hm := hbfMem o ho; have hp := hobjProp o hm.1
      have hsa0 : o.printed.staticAbilities = #[] :=
        Array.eq_empty_of_size_eq_zero (Array.isEmpty_iff_size_eq_zero.mp hp.2.2.2.2.2.2.2.2.2.2.1)
      have hsaga : (if (o.printed.types.contains .creature || o.printed.types.contains .kindred) = true
          then o.printed.subtypes else o.printed.subtypes.filter CardSubtype.isNoncreature).contains .saga = false := by
        split
        · exact hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        · exact array_filter_contains_false _ _ _ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have haura : (if (o.printed.types.contains .creature || o.printed.types.contains .kindred) = true
          then o.printed.subtypes else o.printed.subtypes.filter CardSubtype.isNoncreature).contains .aura = false := by
        split
        · exact hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        · exact array_filter_contains_false _ _ _ hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨hm.2, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hsa0, hp.2.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.2.1, hsaga, haura,
        Option.isNone_iff_eq_none.mp hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        Option.isNone_iff_eq_none.mp hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    rw [array_filterMap_map_eq_empty g0.battlefield _ _ (fun o ho => by
      rcases hl4Obj o ho with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hpw, hbat, _, _, _, _⟩
      simp only [hls, hlsType, hlsGrant, hlsCopy, hlsText, hbfSt, hcmdSt, h1, h2, h3, h4, h5, h6, h7, h8, h9,
        Array.any_empty, Bool.false_and, Bool.and_false, Bool.or_self, Bool.not_false, Bool.and_true, ↓reduceIte,
        hpw, hbat, Bool.false_eq_true])]
    rw [array_filterMap_map_eq_empty g0.battlefield _ _ (fun o ho => by
      rcases hl4Obj o ho with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, hsaga, _, _, _⟩
      simp only [hls, hlsType, hlsGrant, hlsCopy, hlsText, hbfSt, hcmdSt, h1, h2, h3, h4, h5, h6, h7, h8, h9,
        Array.any_empty, Bool.false_and, Bool.and_false, Bool.or_self, Bool.not_false, Bool.and_true, ↓reduceIte,
        hsaga, Bool.false_eq_true])]
    rw [array_filterMap_map_eq_empty g0.battlefield _ _ (fun o ho => by
      rcases hl4Obj o ho with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, haura, _, _⟩
      simp only [hls, hlsType, hlsGrant, hlsCopy, hlsText, hbfSt, hcmdSt, h1, h2, h3, h4, h5, h6, h7, h8, h9,
        Array.any_empty, Bool.false_and, Bool.and_false, Bool.or_self, Bool.not_false, Bool.and_true, ↓reduceIte,
        haura])]
    rw [array_filterMap_map_eq_empty g0.battlefield _ _ (fun o ho => by
      rcases hl4Obj o ho with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, haura, _, _⟩
      simp only [hls, hlsType, hlsGrant, hlsCopy, hlsText, hbfSt, hcmdSt, h1, h2, h3, h4, h5, h6, h7, h8, h9,
        Array.any_empty, Bool.false_and, Bool.and_false, Bool.or_self, Bool.not_false, Bool.and_true, ↓reduceIte,
        haura, Bool.false_eq_true])]
    rw [array_filterMap_map_eq_empty g0.battlefield _ _ (fun o ho => by
      rcases hl4Obj o ho with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, hat, _⟩
      simp only [hls, hlsType, hlsGrant, hlsCopy, hlsText, hbfSt, hcmdSt, h1, h2, h3, h4, h5, h6, h7, h8, h9,
        Array.any_empty, Bool.false_and, Bool.and_false, Bool.or_self, Bool.not_false, Bool.and_true, ↓reduceIte, hat]
      split <;> simp only [ite_self])]
    rw [array_filterMap_map_eq_empty g0.battlefield _ _ (fun o ho => by
      rcases hl4Obj o ho with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, hat, _⟩
      simp only [hls, hlsType, hlsGrant, hlsCopy, hlsText, hbfSt, hcmdSt, h1, h2, h3, h4, h5, h6, h7, h8, h9,
        Array.any_empty, Bool.false_and, Bool.and_false, Bool.or_self, Bool.not_false, Bool.and_true, ↓reduceIte, hat])]
    rw [array_filterMap_map_eq_empty g0.battlefield _ _ (fun o ho => by
      rcases hl4Obj o ho with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, hap⟩
      simp only [hls, hlsType, hlsGrant, hlsCopy, hlsText, hbfSt, hcmdSt, h1, h2, h3, h4, h5, h6, h7, h8, h9,
        Array.any_empty, Bool.false_and, Bool.and_false, Bool.or_self, Bool.not_false, Bool.and_true, ↓reduceIte, hap])]
    dsimp only [Id.run, Bind.bind, Pure.pure, Id.instMonad]
    rw [array_forIn_id_empty #[] _]
    have hcmdEmpty := cleanZeroSbaObjects_cmd_empty hg0Obj
    simp only [Array.append_empty, hg0Pend, hcmdEmpty, show (Pending.none != Pending.none) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    exact finishSbaSweep_empty_noop g0 g0.battlefield hg0Ctrs hfin1

/-! ## Concrete End-to-End CR 508.8 Instantiations (Empty, Non-Empty, Sole-Enlist) -/

private def exceptGet {ε α : Type} (e : Except ε α) (h : e.isOk = true) : α :=
  match e, h with | Except.ok a, _ => a

private theorem except_eq_ok_get {ε α : Type} (e : Except ε α) (h : e.isOk = true) :
    e = Except.ok (exceptGet e h) := by
  cases e with
  | error _ => cases h
  | ok _ => rfl

private theorem eq_pending_none (p : Pending)
    (h : (match p with | .none => true | _ => false) = true) : p = .none := by
  cases p <;> first | rfl | cases h

private theorem eq_afterRandom_none (r : AfterRandom)
    (h : (match r with | .none => true | _ => false) = true) : r = .none := by
  cases r <;> first | rfl | cases h

private theorem eq_option_none {α : Type} (o : Option α) (h : o.isNone = true) : o = none :=
  Option.isNone_iff_eq_none.mp h

private theorem eq_array_empty {α : Type} (xs : Array α) (h : xs.isEmpty = true) : xs = #[] :=
  Array.eq_empty_of_size_eq_zero (Array.isEmpty_iff_size_eq_zero.mp h)

private theorem eq_taskBack_sbaFixpoint (t : Option TaskFrame)
    (h : (match t with | some (.sbaFixpoint ⟨false, none, dep, false, false, false⟩) => dep.isEmpty | _ => false) = true) :
    t = some (.sbaFixpoint {}) := by
  cases t with
  | none => cases h
  | some tf =>
    cases tf with
    | sbaFixpoint st =>
      rcases st with ⟨a, b, c, d, e, f⟩
      cases a <;> cases b <;> cases d <;> cases e <;> cases f <;> try cases h
      have hc : c = #[] := eq_array_empty c h
      subst hc; rfl
    | _ => cases h

private theorem eq_taskBack_receivePriority (t : Option TaskFrame) (p : PlayerId) (stage : PriorityStage)
    (h : (match t with | some (.driver (.receivePriority q st)) => q == p && st == stage | _ => false) = true) :
    t = some (.driver (.receivePriority p stage)) := by
  cases t with
  | none => cases h
  | some tf =>
    cases tf with
    | driver d =>
      cases d with
      | receivePriority q st =>
        cases q with | mk qi =>
        cases p with | mk pi =>
        simp only [Bool.and_eq_true] at h
        have hqp : qi = pi := Nat.eq_of_beq_eq_true h.1
        subst hqp
        cases st <;> cases stage <;> first | rfl | cases h.2
      | _ => cases h
    | _ => cases h

private theorem eq_tasks_singleton_receivePriority (ts : Array TaskFrame) (p : PlayerId) (stage : PriorityStage)
    (hsz : ts.size = 1) (hb : ts.back? = some (.driver (.receivePriority p stage))) :
    ts = #[.driver (.receivePriority p stage)] := by
  apply Array.ext
  · simp [hsz]
  · intro i hi1 hi2
    have hi0 : i = 0 := by omega
    subst hi0
    have hback : ts.back? = some (ts[0]'(by omega)) := by
      unfold Array.back?; simp [hsz]
    rw [hback] at hb; injection hb

private def isEnlistReflexivePattern : TriggerPattern → Bool
  | .attacks (.sameAs .this) .any false minAtk none false none false none => decide (minAtk = 1)
  | _ => false

private theorem eq_enlistReflexivePattern (p : TriggerPattern)
    (h : isEnlistReflexivePattern p = true) :
    p = enlistReflexiveAbility.pattern := by
  cases p with
  | attacks f d alone minAtk minPow mustSelf exactAtk firstTime otherAtt =>
    cases f with
    | sameAs o =>
      cases o <;> cases d <;> cases alone <;> cases minPow <;> cases mustSelf <;> cases exactAtk <;> cases firstTime <;> cases otherAtt <;> try cases h
      have hm : minAtk = 1 := of_decide_eq_true h
      subst hm; rfl
    | _ => cases h
  | _ => cases h

private def isEnlistReflexiveBody : Instruction → Bool
  | .installEffect (.applyContinuous .untilEndOfTurn .this
      (.modifyPT (.objectStat .power .triggerSubject) (.const n))) => decide (n = 0)
  | _ => false

private theorem eq_enlistReflexiveBody (b : Instruction)
    (h : isEnlistReflexiveBody b = true) :
    b = enlistReflexiveAbility.effect.body := by
  cases b with
  | installEffect op =>
    cases op with
    | applyContinuous dur aff mod =>
      cases dur <;> try cases h
      cases aff <;> try cases h
      cases mod with
      | modifyPT pv tv =>
        cases pv with
        | objectStat st oe =>
          cases st <;> try cases h
          cases oe <;> try cases h
          cases tv with
          | const n =>
            have hn : n = 0 := of_decide_eq_true h
            subst hn; rfl
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

private def isEnlistReflexiveAbility (ab : TriggeredAbility) : Bool :=
  (match ab.word with | .whenever => true | _ => false) &&
  isEnlistReflexivePattern ab.pattern &&
  (match ab.grouping with | .perOccurrence => true | _ => false) &&
  ab.interveningIf?.isNone &&
  decide (ab.activeZones.size = 1) &&
  (match ab.activeZones[0]? with | some ZoneKind.battlefield => true | _ => false) &&
  (match ab.limit with | .unlimited => true | _ => false) &&
  ab.effect.targets.slots.isEmpty &&
  ab.effect.targets.crossSlotConstraints.isEmpty &&
  isEnlistReflexiveBody ab.effect.body &&
  !ab.isBackup

private theorem eq_enlistReflexiveAbility (ab : TriggeredAbility)
    (h : isEnlistReflexiveAbility ab = true) :
    ab = enlistReflexiveAbility := by
  rcases ab with ⟨word, pat, grp, iif, az, lim, ⟨⟨slots, xcons⟩, body⟩, isBak⟩
  unfold isEnlistReflexiveAbility at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hword, hpat⟩, hgrp⟩, hiif⟩, hsz⟩, haz0⟩, hlim⟩, hslots⟩, hxcons⟩, hbody⟩, hisBak⟩
  have hwordEq : word = .whenever := by cases word <;> first | rfl | cases hword
  have hpatEq : pat = enlistReflexiveAbility.pattern := eq_enlistReflexivePattern pat hpat
  have hgrpEq : grp = .perOccurrence := by cases grp <;> first | rfl | cases hgrp
  have hiifEq : iif = none := eq_option_none iif hiif
  have hszEq : az.size = 1 := of_decide_eq_true hsz
  have hazEq : az = #[.battlefield] := by
    apply Array.ext
    · simp [hszEq]
    · intro i hi1 hi2
      have hi0 : i = 0 := by omega
      subst hi0
      have hget : az[0]? = some (az[0]'(by omega)) := Array.getElem?_eq_getElem (by omega)
      rw [hget] at haz0
      cases hazv : az[0]'(by omega) <;> rw [hazv] at haz0 <;> first | rfl | cases haz0
  have hlimEq : lim = .unlimited := by cases lim <;> first | rfl | cases hlim
  have hslotsEq : slots = #[] := eq_array_empty slots hslots
  have hxconsEq : xcons = #[] := eq_array_empty xcons hxcons
  have hbodyEq : body = enlistReflexiveAbility.effect.body := eq_enlistReflexiveBody body hbody
  have hisBakEq : isBak = false := by cases isBak <;> first | rfl | cases hisBak
  subst hwordEq; subst hpatEq; subst hgrpEq; subst hiifEq; subst hazEq; subst hlimEq
  subst hslotsEq; subst hxconsEq; subst hbodyEq; subst hisBakEq; rfl

private theorem allObjectIdsBelow_of_all (g : Game) (bound : Nat)
    (h : g.objects.all (fun o => decide (o.id.raw < bound)) = true) :
    g.AllObjectIdsBelow bound := by
  intro o ho
  rcases Array.mem_iff_getElem.mp ho with ⟨i, hi, rfl⟩
  exact of_decide_eq_true (Array.all_eq_true.mp h i hi)

private theorem ensureControlOwner_pending (g : Game) (p : PlayerId) :
    (g.ensureControlOwner p).pending = g.pending := by
  unfold ensureControlOwner
  split
  · rfl
  · unfold insertBottomDriver
    dsimp only
    split
    · unfold Game.change Game.applyEngineEvent Game.applyChange Game.applyEngineChange; rfl
    · unfold Game.change Game.applyEngineEvent Game.applyChange Game.applyEngineChange; rfl

private theorem except_bind_congr_ok {ε α β : Type} {m : Except ε α}
    {f g : α → Except ε β} {b1 b2 : β}
    (hf : (m >>= f) = Except.ok b1)
    (hfg : ∀ a, f a = Except.ok b1 → g a = Except.ok b2) :
    (m >>= g) = Except.ok b2 := by
  cases m with
  | error _ => cases hf
  | ok a => exact hfg a hf

private theorem if_congr_ok {α : Type} {c : Prop} [Decidable c]
    {a1 a2 b1 b2 : Except String α} {x1 x2 : α}
    (hf : (if c then a1 else b1) = Except.ok x1)
    (ht : c → a1 = Except.ok x1 → a2 = Except.ok x2)
    (he : ¬c → b1 = Except.ok x1 → b2 = Except.ok x2) :
    (if c then a2 else b2) = Except.ok x2 := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at hf ⊢; exact ht hc hf
  · simp only [hc, ↓reduceIte] at hf ⊢; exact he hc hf

private theorem commitDeclaredAttackersWith_eq_of_preDrain
    (g : Game) (drain : TrampolineDrain) (p : PlayerId) (ids : Array ObjectId)
    (defender : Option PlayerId) (each : Array (Option PlayerId))
    (planeswalkers : Array (Option ObjectId)) (exertAttackers : Array ObjectId)
    (enlistedPairs : Array (ObjectId × ObjectId)) (gPre : Game)
    (hpre : g.commitDeclaredAttackersPreDrain p ids defender each planeswalkers exertAttackers enlistedPairs = Except.ok gPre)
    (hpend : gPre.pending = .none) :
    g.commitDeclaredAttackersWith drain p ids defender each planeswalkers exertAttackers enlistedPairs =
      Except.ok (drain gPre 0) := by
  have htail : ∀ (g2 : Game),
      (let g3 := g2.fireNoctisDeclareAttackersTriggers.change (.pending .none)
       if g3.tasks.isEmpty then
         let g3' := g3.promptTriggerTargetsIfNeeded
         if g3'.pending != .none then (Except.ok (g3'.ensureControlOwner p) : Except String Game)
         else Except.ok (idDrain (g3'.ensureControlOwner p) 0)
       else Except.ok (idDrain (g3.ensureControlOwner p) 0)) = Except.ok gPre →
      (let g3 := g2.fireNoctisDeclareAttackersTriggers.change (.pending .none)
       if g3.tasks.isEmpty then
         let g3' := g3.promptTriggerTargetsIfNeeded
         if g3'.pending != .none then (Except.ok (g3'.ensureControlOwner p) : Except String Game)
         else Except.ok (drain (g3'.ensureControlOwner p) 0)
       else Except.ok (drain (g3.ensureControlOwner p) 0)) = Except.ok (drain gPre 0) := by
    intro g2 hp
    dsimp only [idDrain] at hp ⊢
    split at hp
    · rename_i hts
      simp only [hts, ↓reduceIte]
      split at hp
      · rename_i hne
        injection hp with heq; subst heq
        rw [ensureControlOwner_pending] at hpend
        rw [hpend] at hne; cases hne
      · rename_i hne
        simp only [hne]
        injection hp with heq; subst heq; rfl
    · rename_i hts
      simp only [hts]
      injection hp with heq; subst heq; rfl
  unfold commitDeclaredAttackersPreDrain at hpre
  unfold commitDeclaredAttackersWith at hpre ⊢
  refine if_congr_ok hpre (fun _ hp => by cases hp) (fun _ hpre => ?_)
  refine except_bind_congr_ok hpre (fun _ hpre => ?_)
  refine except_bind_congr_ok hpre (fun g1 hpre => ?_)
  refine except_bind_congr_ok hpre (fun _ hpre => ?_)
  refine if_congr_ok hpre (fun _ hpre => ?_) (fun _ hpre => ?_)
  · refine if_congr_ok hpre (fun _ hp => by cases hp) (fun _ hpre => ?_)
    refine except_bind_congr_ok hpre (fun gPaid hpre => ?_)
    exact if_congr_ok hpre (fun _ hp => htail _ hp) (fun _ hp => htail _ hp)
  · exact if_congr_ok hpre (fun _ hp => htail _ hp) (fun _ hp => htail _ hp)

private theorem popEmptyTopContinuationFrames_empty_aux (s : Game)
    (hcont : s.continuations = #[]) :
    s.popEmptyTopContinuationFrames = s := by
  unfold popEmptyTopContinuationFrames popEmptyTopContinuationFramesAux
  simp [hcont]

private theorem stepTrampolineOnceWith_sbaFixpoint_eq (s : Game)
    (hover : s.over = false)
    (hpend : s.pending = .none)
    (hrand : s.afterRandom = .none)
    (hcont : s.continuations = #[])
    (htib : s.taskInsertBase = none)
    (hstop : s.activeStopDepth < s.tasks.size)
    (hback : s.tasks.back? = some (.sbaFixpoint {}))
    (hcb : (scopedTaskState s).currentBatch = none)
    (hpfe : (scopedTaskState s).pendingPfeCheck = #[])
    (hnoLost : (scopedTaskState s).players.any (·.lost) = false)
    (hnoLeft : (scopedTaskState s).players.all (!·.leftTheGame) = true)
    (hnoSba : (scopedTaskState s).runSingleSbaPass = (sbaCheckedNoopState (scopedTaskState s), false)) :
    s.stepTrampolineOnceWith idDrain =
      ({ sbaCheckedNoopState (scopedTaskState s) with taskInsertBase := s.taskInsertBase }, false) := by
  let sc := scopedTaskState s
  have hcb' : sc.currentBatch = none := hcb
  have hpfe' : sc.pendingPfeCheck = #[] := hpfe
  have hnoLost' : sc.players.any (·.lost) = false := hnoLost
  have hnoLeft' : sc.players.all (!·.leftTheGame) = true := hnoLeft
  have hnoSba' : sc.runSingleSbaPass = (sbaCheckedNoopState sc, false) := hnoSba
  have hnoopEq : sbaCheckedNoopState sc =
      { sc.change .sbaChecked with currentBatch := none, openBatch := {}, openBatchSuppressInteractive := false } := by
    unfold sbaCheckedNoopState; dsimp only; split
    · rfl
    · exact flushPendingPfeCheck_empty _ (by rw [change_sbaChecked_eq_pushEvent]; exact hpfe') _
  have hscOver : sc.over = false := hover
  have hscPend : sc.pending = .none := hpend
  have hscPaused : sc.sbaPaused = false := by unfold sbaPaused; rw [hscPend]
  have hscNorm : sc.normalizePendingLegendChoice = (sc, false, false) := by
    unfold normalizePendingLegendChoice; rw [hscPend]
  have hscFlush : sc.flushDismissedPausedBatchWith idDrain none false = sc := by
    unfold flushDismissedPausedBatchWith; rw [hcb']; simp only [ite_self]
  have hscNoPendingLosers : sc.players.any (fun r => r.lost && !r.leftTheGame) = false := by
    rw [Array.any_eq_false] at hnoLost' ⊢
    intro i hi; have hli := hnoLost' i hi
    cases hl : (sc.players[i]'hi).lost with
    | false => exact Bool.false_ne_true
    | true => exact absurd hl hli
  have hnoopOver : (sbaCheckedNoopState sc).over = false := by
    rw [hnoopEq, change_sbaChecked_eq_pushEvent]; exact hscOver
  have hnoopPend : (sbaCheckedNoopState sc).pending = .none := by
    rw [hnoopEq, change_sbaChecked_eq_pushEvent]; exact hscPend
  have hnoopPaused : (sbaCheckedNoopState sc).sbaPaused = false := by
    unfold sbaPaused; rw [hnoopPend]
  have hnoopPfe : (sbaCheckedNoopState sc).pendingPfeCheck = #[] := by
    rw [hnoopEq, change_sbaChecked_eq_pushEvent]; exact hpfe'
  have hnoopPl : (sbaCheckedNoopState sc).players = sc.players := by
    rw [hnoopEq, change_sbaChecked_eq_pushEvent]; rfl
  have hnoopNoLost : (sbaCheckedNoopState sc).players.any (·.lost) = false := by
    rw [hnoopPl]; exact hnoLost'
  have hnoopLeave : (sbaCheckedNoopState sc).leavePlayersWhoLostCoreWith idDrain none #[] false false =
      (sbaCheckedNoopState sc, none, #[], false) := by
    unfold leavePlayersWhoLostCoreWith
    simp only [hnoopOver, hnoopPaused, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      hnoopNoLost, hnoopPend, show (Pending.none == Pending.none) = true from rfl, Bool.and_true]
    rw [flushPendingPfeCheck_empty _ hnoopPfe]
  have hstepSba : sc.stepSbaFixpointWith idDrain {} = sbaCheckedNoopState sc := by
    unfold stepSbaFixpointWith runSbaFixpointCoreWith runSbaFixpointStepWith
    simp only [hscOver, Bool.false_eq_true, ↓reduceIte, hscNorm, Bool.or_self, hscPaused,
      hscFlush, hcb', Option.isSome_none, bne_self_eq_false, hscPend,
      show (Pending.none != Pending.none) = false from rfl, hscNoPendingLosers, Bool.false_and,
      hnoSba', hnoopOver, hnoopPaused, hnoopPend, hnoopLeave, Nat.lt_irrefl, decide_false,
      Bool.false_or]
    unfold restoreSavedPostLeaveWith
    have hnoopCb : (sbaCheckedNoopState sc).currentBatch = none := by rw [hnoopEq]
    have hnoopFlush : (sbaCheckedNoopState sc).flushDismissedPausedBatchWith idDrain none = sbaCheckedNoopState sc := by
      unfold flushDismissedPausedBatchWith; rw [hnoopCb]; simp only [ite_self]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false, hnoopFlush]
    split
    · cases (sbaCheckedNoopState sc).tasks.back? with
      | none => rfl
      | some tf =>
        cases tf with
        | work w => cases w <;> rfl
        | _ => rfl
    · rfl
  have hnoDep : ({ sbaCheckedNoopState sc with taskInsertBase := s.taskInsertBase } : Game).players.foldl (fun acc pl =>
      if pl.leftTheGame && !(s.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
        acc.push pl.id
      else acc) #[] = #[] := by
    apply array_foldl_const
    intro pl hpl
    have hpl' : pl ∈ sc.players := by
      change pl ∈ (sbaCheckedNoopState sc).players at hpl
      rw [hnoopPl] at hpl; exact hpl
    rcases Array.mem_iff_getElem.mp hpl' with ⟨i, hi, rfl⟩
    have hnl := Array.all_eq_true.mp hnoLeft' i hi
    simp only [Bool.not_eq_true'] at hnl
    simp [hnl]
  have hpopTib : (s.change .popTask).taskInsertBase = none := by
    change s.taskInsertBase.map _ = none; rw [htib]; rfl
  have hle : ¬(s.tasks.size ≤ s.activeStopDepth) := by omega
  have hpne : (s.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (s.afterRandom != .none) = false := by rw [hrand]; rfl
  unfold stepTrampolineOnceWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and, Bool.false_or,
    hle, decide_false, hback]
  rw [popEmptyTopContinuationFrames_empty_aux s hcont]
  simp only [withFreshTaskScope, stepTaskFrameWith, hpopTib, Option.map_none]
  rw [← htib]
  rw [show ({ s.change .popTask with taskInsertBase := some (s.change .popTask).tasks.size } : Game).stepSbaFixpointWith idDrain {} = sbaCheckedNoopState sc from hstepSba]
  rw [hnoDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  rfl

private theorem stepTrampolineOnceWith_afterSba_empty_eq (s : Game) (p : PlayerId)
    (hover : s.over = false)
    (hpend : s.pending = .none)
    (hrand : s.afterRandom = .none)
    (hcont : s.continuations = #[])
    (htib : s.taskInsertBase = none)
    (hstop : s.activeStopDepth < s.tasks.size)
    (hback : s.tasks.back? = some (.driver (.receivePriority p .afterSba)))
    (hqst : (scopedTaskState s).queueStateTriggers = scopedTaskState s)
    (htnt : (scopedTaskState s).triggerNeedingTargets = none)
    (hnext : (scopedTaskState s).nextTriggerStackingPlayer? = none)
    (hwt : (scopedTaskState s).waitingTriggers = #[])
    (hnoLeft : ((scopedTaskState s).changes #[.priority ((scopedTaskState s).priorityInstead p), .consecutivePasses 0]).players.all (!·.leftTheGame) = true) :
    s.stepTrampolineOnceWith idDrain =
      ({ (scopedTaskState s).changes #[.priority ((scopedTaskState s).priorityInstead p), .consecutivePasses 0] with
          taskInsertBase := s.taskInsertBase }, false) := by
  let sc := scopedTaskState s
  have hqst' : sc.queueStateTriggers = sc := hqst
  have htnt' : sc.triggerNeedingTargets = none := htnt
  have hnext' : sc.nextTriggerStackingPlayer? = none := hnext
  have hwt' : sc.waitingTriggers = #[] := hwt
  have hnoLeft' : (sc.changes #[.priority (sc.priorityInstead p), .consecutivePasses 0]).players.all (!·.leftTheGame) = true := hnoLeft
  have hscOver : sc.over = false := hover
  have hscPend : sc.pending = .none := hpend
  have hscRand : sc.afterRandom = .none := hrand
  have hstepRp : sc.stepReceivePriority p .afterSba =
      sc.changes #[.priority (sc.priorityInstead p), .consecutivePasses 0] := by
    unfold stepReceivePriority
    simp only [hscOver, Bool.false_eq_true, ↓reduceIte, hscPend, hscRand,
      show (Pending.none != Pending.none) = false from rfl,
      show (AfterRandom.none != AfterRandom.none) = false from rfl, Bool.or_self,
      hqst', htnt', Option.isSome_none, hnext', hwt', Array.isEmpty_empty,
      show (PriorityStage.afterSba == .afterSba) = true from rfl]
  have hnoDep : ({ sc.changes #[.priority (sc.priorityInstead p), .consecutivePasses 0] with
      taskInsertBase := s.taskInsertBase } : Game).players.foldl (fun acc pl =>
      if pl.leftTheGame && !(s.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
        acc.push pl.id
      else acc) #[] = #[] := by
    apply array_foldl_const
    intro pl hpl
    rcases Array.mem_iff_getElem.mp hpl with ⟨i, hi, rfl⟩
    have hnl := Array.all_eq_true.mp hnoLeft' i hi
    simp only [Bool.not_eq_true'] at hnl
    simp [hnl]
  have hpopTib : (s.change .popTask).taskInsertBase = none := by
    change s.taskInsertBase.map _ = none; rw [htib]; rfl
  have hle : ¬(s.tasks.size ≤ s.activeStopDepth) := by omega
  have hpne : (s.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (s.afterRandom != .none) = false := by rw [hrand]; rfl
  unfold stepTrampolineOnceWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and, Bool.false_or,
    hle, decide_false, hback]
  rw [popEmptyTopContinuationFrames_empty_aux s hcont]
  simp only [withFreshTaskScope, stepTaskFrameWith, hpopTib, Option.map_none]
  rw [← htib]
  rw [show ({ s.change .popTask with taskInsertBase := some (s.change .popTask).tasks.size } : Game).stepReceivePriority p .afterSba = sc.changes #[.priority (sc.priorityInstead p), .consecutivePasses 0] from hstepRp]
  rw [hnoDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  rfl

private theorem putTriggerBatch_singleton_clean (g : Game) (wt : WaitingTrigger)
    (hwt : g.waitingTriggers = #[wt])
    (hsame : waitingTriggerSame wt wt = true)
    (hpend : ((g.change (.waitingTriggers #[])).putWaitingTrigger wt wt.pattern).pending = .none) :
    g.putTriggerBatch #[wt] =
      ((g.change (.waitingTriggers #[])).putWaitingTrigger wt wt.pattern).promptTriggerTargetsIfNeeded := by
  have hrem : g.removeWaitingTrigger wt = g.change (.waitingTriggers #[]) := by
    unfold removeWaitingTrigger
    have hfind : g.waitingTriggers.findIdx? (waitingTriggerSame · wt) = some 0 := by
      rw [hwt]; simp [Array.findIdx?, Array.findIdx?.loop, hsame]
    split
    · rename_i hnone; rw [hfind] at hnone; cases hnone
    · rename_i i hi
      rw [hfind] at hi; injection hi with hi0; subst hi0
      dsimp only
      have h0lt : 0 < g.waitingTriggers.size := by rw [hwt]; exact Nat.zero_lt_one
      have her : g.waitingTriggers.eraseIdx 0 h0lt = #[] := by simp [hwt]
      rw [her]
  have hne : (#[wt] : Array WaitingTrigger).isEmpty = false := rfl
  unfold putTriggerBatch
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Array.size_singleton]
  dsimp only [Id.run, Pure.pure]
  refine bind_id_step (y := (none, (g.change (.waitingTriggers #[])).putWaitingTrigger wt wt.pattern)) ?_ rfl
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([0:1] : Std.Legacy.Range).size = 1 := by simp [Std.Legacy.Range.size]
  simp only [hsz, List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure]
  have hget0 : (#[wt] : Array WaitingTrigger)[0]? = some wt := rfl
  simp only [hget0, hrem, hpend, show (Pending.none != Pending.none) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]

private theorem departedPlayers_foldl_empty (s g : Game)
    (hnoLeft : g.players.all (!·.leftTheGame) = true) :
    g.players.foldl (fun acc pl =>
      if pl.leftTheGame && !(s.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
        acc.push pl.id
      else acc) #[] = #[] := by
  apply array_foldl_const
  intro pl hpl
  rcases Array.mem_iff_getElem.mp hpl with ⟨i, hi, rfl⟩
  have hnl := Array.all_eq_true.mp hnoLeft i hi
  simp only [Bool.not_eq_true'] at hnl
  simp [hnl]

private theorem stepTrampolineOnceWith_afterSba_singleton_eq (s : Game) (p q : PlayerId) (wt : WaitingTrigger)
    (hover : s.over = false)
    (hpend : s.pending = .none)
    (hrand : s.afterRandom = .none)
    (hcont : s.continuations = #[])
    (htib : s.taskInsertBase = none)
    (hstop : s.activeStopDepth < s.tasks.size)
    (hback : s.tasks.back? = some (.driver (.receivePriority p .afterSba)))
    (hqst : (scopedTaskState s).queueStateTriggers = scopedTaskState s)
    (htnt : (scopedTaskState s).triggerNeedingTargets = none)
    (hnext : (scopedTaskState s).nextTriggerStackingPlayer? = some q)
    (hwt : (scopedTaskState s).waitingTriggers = #[wt])
    (hmine : (scopedTaskState s).waitingTriggersOf q = #[wt])
    (hsame : waitingTriggerSame wt wt = true)
    (hputPend : (((scopedTaskState s).change (.waitingTriggers #[])).putWaitingTrigger wt wt.pattern).pending = .none)
    (hputOver : (((scopedTaskState s).change (.waitingTriggers #[])).putWaitingTrigger wt wt.pattern).promptTriggerTargetsIfNeeded.over = false)
    (hnoLeft : (let sc := scopedTaskState s
       let gPut := ((sc.change (.waitingTriggers #[])).putWaitingTrigger wt wt.pattern).promptTriggerTargetsIfNeeded
       let p' := gPut.priorityInstead (sc.priorityInstead p)
       (gPut.chainTask (.driver (.receivePriority p' .stackingTriggers))).players.all (!·.leftTheGame)) = true) :
    s.stepTrampolineOnceWith idDrain =
      (let sc := scopedTaskState s
       let gPut := ((sc.change (.waitingTriggers #[])).putWaitingTrigger wt wt.pattern).promptTriggerTargetsIfNeeded
       let p' := gPut.priorityInstead (sc.priorityInstead p)
       ({ gPut.chainTask (.driver (.receivePriority p' .stackingTriggers)) with taskInsertBase := s.taskInsertBase }, false)) := by
  let sc := scopedTaskState s
  have hqst' : sc.queueStateTriggers = sc := hqst
  have htnt' : sc.triggerNeedingTargets = none := htnt
  have hnext' : sc.nextTriggerStackingPlayer? = some q := hnext
  have hmine' : sc.waitingTriggersOf q = #[wt] := hmine
  have hscOver : sc.over = false := hover
  have hscPend : sc.pending = .none := hpend
  have hscRand : sc.afterRandom = .none := hrand
  let gPut := ((sc.change (.waitingTriggers #[])).putWaitingTrigger wt wt.pattern).promptTriggerTargetsIfNeeded
  let gCh := gPut.chainTask (.driver (.receivePriority (gPut.priorityInstead (sc.priorityInstead p)) .stackingTriggers))
  have hstepRp : sc.stepReceivePriority p .afterSba = gCh := by
    unfold stepReceivePriority
    simp only [hscOver, Bool.false_eq_true, ↓reduceIte, hscPend, hscRand,
      show (Pending.none != Pending.none) = false from rfl,
      show (AfterRandom.none != AfterRandom.none) = false from rfl, Bool.or_self,
      hqst', htnt', Option.isSome_none, hnext', hmine']
    have hget0 : (#[wt] : Array WaitingTrigger)[0]? = some wt := rfl
    have hle1 : decide ((#[wt] : Array WaitingTrigger).size ≤ 1) = true := rfl
    simp only [hget0, hle1, Bool.true_or, ↓reduceIte]
    rw [putTriggerBatch_singleton_clean sc wt hwt hsame hputPend]
    change (if gPut.over = true then _ else _) = _
    simp only [show gPut.over = false from hputOver, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hnoDep : ({ gCh with taskInsertBase := s.taskInsertBase } : Game).players.foldl (fun acc pl =>
      if pl.leftTheGame && !(s.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
        acc.push pl.id
      else acc) #[] = #[] :=
    departedPlayers_foldl_empty s { gCh with taskInsertBase := s.taskInsertBase } hnoLeft
  have hpopTib : (s.change .popTask).taskInsertBase = none := by
    change s.taskInsertBase.map _ = none; rw [htib]; rfl
  have hle : ¬(s.tasks.size ≤ s.activeStopDepth) := by omega
  have hpne : (s.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (s.afterRandom != .none) = false := by rw [hrand]; rfl
  unfold stepTrampolineOnceWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and, Bool.false_or,
    hle, decide_false, hback]
  rw [popEmptyTopContinuationFrames_empty_aux s hcont]
  simp only [withFreshTaskScope, stepTaskFrameWith, hpopTib, Option.map_none]
  rw [← htib]
  rw [show ({ s.change .popTask with taskInsertBase := some (s.change .popTask).tasks.size } : Game).stepReceivePriority p .afterSba = gCh from hstepRp]
  rw [hnoDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  rfl

private theorem stepTrampolineOnceWith_stackingTriggers_empty_eq (s : Game) (p : PlayerId)
    (hover : s.over = false)
    (hpend : s.pending = .none)
    (hrand : s.afterRandom = .none)
    (hcont : s.continuations = #[])
    (htib : s.taskInsertBase = none)
    (hstop : s.activeStopDepth < s.tasks.size)
    (hback : s.tasks.back? = some (.driver (.receivePriority p .stackingTriggers)))
    (hqst : (scopedTaskState s).queueStateTriggers = scopedTaskState s)
    (htnt : (scopedTaskState s).triggerNeedingTargets = none)
    (hnext : (scopedTaskState s).nextTriggerStackingPlayer? = none)
    (hwt : (scopedTaskState s).waitingTriggers = #[])
    (hnoLeft : ((scopedTaskState s).chainTask (.driver (.receivePriority ((scopedTaskState s).priorityInstead p) .full))).players.all (!·.leftTheGame) = true) :
    s.stepTrampolineOnceWith idDrain =
      ({ (scopedTaskState s).chainTask (.driver (.receivePriority ((scopedTaskState s).priorityInstead p) .full)) with
          taskInsertBase := s.taskInsertBase }, false) := by
  let sc := scopedTaskState s
  have hqst' : sc.queueStateTriggers = sc := hqst
  have htnt' : sc.triggerNeedingTargets = none := htnt
  have hnext' : sc.nextTriggerStackingPlayer? = none := hnext
  have hwt' : sc.waitingTriggers = #[] := hwt
  have hnoLeft' : (sc.chainTask (.driver (.receivePriority (sc.priorityInstead p) .full))).players.all (!·.leftTheGame) = true := hnoLeft
  have hscOver : sc.over = false := hover
  have hscPend : sc.pending = .none := hpend
  have hscRand : sc.afterRandom = .none := hrand
  have hstepRp : sc.stepReceivePriority p .stackingTriggers =
      sc.chainTask (.driver (.receivePriority (sc.priorityInstead p) .full)) := by
    unfold stepReceivePriority
    simp only [hscOver, Bool.false_eq_true, ↓reduceIte, hscPend, hscRand,
      show (Pending.none != Pending.none) = false from rfl,
      show (AfterRandom.none != AfterRandom.none) = false from rfl, Bool.or_self,
      hqst', htnt', Option.isSome_none, hnext', hwt', Array.isEmpty_empty,
      show (PriorityStage.stackingTriggers == .afterSba) = false from rfl]
  have hnoDep : ({ sc.chainTask (.driver (.receivePriority (sc.priorityInstead p) .full)) with
      taskInsertBase := s.taskInsertBase } : Game).players.foldl (fun acc pl =>
      if pl.leftTheGame && !(s.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
        acc.push pl.id
      else acc) #[] = #[] := by
    apply array_foldl_const
    intro pl hpl
    rcases Array.mem_iff_getElem.mp hpl with ⟨i, hi, rfl⟩
    have hnl := Array.all_eq_true.mp hnoLeft' i hi
    simp only [Bool.not_eq_true'] at hnl
    simp [hnl]
  have hpopTib : (s.change .popTask).taskInsertBase = none := by
    change s.taskInsertBase.map _ = none; rw [htib]; rfl
  have hle : ¬(s.tasks.size ≤ s.activeStopDepth) := by omega
  have hpne : (s.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (s.afterRandom != .none) = false := by rw [hrand]; rfl
  unfold stepTrampolineOnceWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and, Bool.false_or,
    hle, decide_false, hback]
  rw [popEmptyTopContinuationFrames_empty_aux s hcont]
  simp only [withFreshTaskScope, stepTaskFrameWith, hpopTib, Option.map_none]
  rw [← htib]
  rw [show ({ s.change .popTask with taskInsertBase := some (s.change .popTask).tasks.size } : Game).stepReceivePriority p .stackingTriggers = sc.chainTask (.driver (.receivePriority (sc.priorityInstead p) .full)) from hstepRp]
  rw [hnoDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  rfl

private theorem stepTrampolineOnceWith_idle_eq (s : Game)
    (hover : s.over = false) (htasks : s.tasks = #[]) :
    s.stepTrampolineOnceWith idDrain = (s, true) := by
  unfold stepTrampolineOnceWith
  simp [hover, htasks]

private theorem trampolineStateAt_step_succ {g0 s s' : Game} {k : Nat}
    (h : trampolineStateAt g0 k = some s)
    (hstep : s.stepTrampolineOnceWith idDrain = (s', false)) :
    trampolineStateAt g0 (k + 1) = some s' := by
  simp only [trampolineStateAt, h, hstep, Bool.false_eq_true, ↓reduceIte]

private theorem trampolineStateAt_step_stop {g0 s s' : Game} {k : Nat}
    (h : trampolineStateAt g0 k = some s)
    (hstep : s.stepTrampolineOnceWith idDrain = (s', true)) :
    ∀ m, k < m → trampolineStateAt g0 m = none := by
  intro m hlt
  induction m with
  | zero => omega
  | succ n ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
    | inl heq =>
      subst heq
      simp only [trampolineStateAt, h, hstep, ↓reduceIte]
    | inr hlt' =>
      simp only [trampolineStateAt, ih hlt']

private theorem bool_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · cases h

private def checkSbaFixpointStep (s : Game) : Bool :=
  let sc := scopedTaskState s
  let sb := sbaPassBatchState sc
  (!s.over) &&
  (match s.pending with | .none => true | _ => false) &&
  (match s.afterRandom with | .none => true | _ => false) &&
  s.continuations.isEmpty &&
  s.taskInsertBase.isNone &&
  decide (s.activeStopDepth < s.tasks.size) &&
  (match s.tasks.back? with | some (.sbaFixpoint ⟨false, none, dep, false, false, false⟩) => dep.isEmpty | _ => false) &&
  (!sc.over) &&
  (match sc.pending with | .none => true | _ => false) &&
  sc.currentBatch.isNone &&
  sc.queuedLinkedExile.isEmpty &&
  sc.pendingPfeCheck.isEmpty &&
  sc.activeEffects.isEmpty &&
  cleanZeroSbaObjectsBool sb &&
  (sb.legendRuleGroups (some (sb.battlefield.map (·.id)))).isEmpty &&
  (sb.worldRuleMoves sb.battlefield).isEmpty &&
  sb.battlefield.all (fun o =>
    match sb.findObject? o.id with
    | some cur => !cur.isOnBattlefield ||
        (Nat.min cur.status.plusOnePlusOne cur.status.minusOneMinusOne == 0 &&
          (sb.counterLimitRemovalsOf cur).isEmpty)
    | none => true) &&
  sb.players.all (fun pl =>
    pl.graveyard.isEmpty &&
    match sb.findPlayer? pl.id with
    | none => true
    | some curPl =>
      !sb.stillInGame pl.id ||
        (curPl.life > 0 && !sb.drewFromEmpty pl.id &&
          !(sb.teamPoison pl.id ≥
            (let team := sb.teamMembers pl.id; if team.size ≤ 1 then 10 else 10 + 5 * (team.size - 1))))) &&
  sb.decideGameIfFinished.isNone &&
  (!sc.players.any (·.lost)) &&
  sc.players.all (!·.leftTheGame)

private abbrev SbaFixpointStepResult (s : Game) : Prop :=
  (scopedTaskState s).runSingleSbaPass = (sbaCheckedNoopState (scopedTaskState s), false) ∧
  s.stepTrampolineOnceWith idDrain =
    ({ sbaCheckedNoopState (scopedTaskState s) with taskInsertBase := s.taskInsertBase }, false) ∧
  s.tasks.back? = some (.sbaFixpoint {})

private theorem sbaFixpointStep_bundle (s : Game) (h : checkSbaFixpointStep s = true) :
    SbaFixpointStepResult s := by
  unfold checkSbaFixpointStep at h
  dsimp only at h
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h20⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h19⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h18⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h17⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h16⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h15w⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h15⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h14⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h13⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h12⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h11⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h10⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h9⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h8⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h7⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h6⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h5⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, h2⟩
  have hback := eq_taskBack_sbaFixpoint _ h7
  have hsba := runSingleSbaPass_eq_sbaCheckedNoopState_of_clean (scopedTaskState s)
    (bool_not_eq_true h8) (eq_pending_none _ h9) (eq_option_none _ h10)
    (eq_array_empty _ h11) (eq_array_empty _ h12) (eq_array_empty _ h13)
    h14 h15 h15w h16 h17 h18
  have hstep := stepTrampolineOnceWith_sbaFixpoint_eq s
    (bool_not_eq_true h1) (eq_pending_none _ h2) (eq_afterRandom_none _ h3)
    (eq_array_empty _ h4) (eq_option_none _ h5) (of_decide_eq_true h6) hback
    (eq_option_none _ h10) (eq_array_empty _ h12) (bool_not_eq_true h19) h20 hsba
  exact ⟨hsba, hstep, hback⟩

private def checkAfterSbaEmptyStep (s : Game) (p : PlayerId) : Bool :=
  let sc := scopedTaskState s
  (!s.over) &&
  (match s.pending with | .none => true | _ => false) &&
  (match s.afterRandom with | .none => true | _ => false) &&
  s.continuations.isEmpty &&
  s.taskInsertBase.isNone &&
  decide (s.activeStopDepth < s.tasks.size) &&
  (match s.tasks.back? with | some (.driver (.receivePriority q st)) => q == p && st == .afterSba | _ => false) &&
  sc.battlefield.all (fun o => (sc.triggeredAbilities o).isEmpty) &&
  sc.triggerNeedingTargets.isNone &&
  sc.nextTriggerStackingPlayer?.isNone &&
  sc.waitingTriggers.isEmpty &&
  (sc.changes #[.priority (sc.priorityInstead p), .consecutivePasses 0]).players.all (!·.leftTheGame)

private abbrev AfterSbaEmptyStepResult (s : Game) (p : PlayerId) : Prop :=
  (scopedTaskState s).queueStateTriggers = scopedTaskState s ∧
  s.stepTrampolineOnceWith idDrain =
    ({ (scopedTaskState s).changes #[.priority ((scopedTaskState s).priorityInstead p), .consecutivePasses 0] with
        taskInsertBase := s.taskInsertBase }, false) ∧
  s.tasks.back? = some (.driver (.receivePriority p .afterSba))

private theorem afterSbaEmptyStep_bundle (s : Game) (p : PlayerId) (h : checkAfterSbaEmptyStep s p = true) :
    AfterSbaEmptyStepResult s p := by
  unfold checkAfterSbaEmptyStep at h
  dsimp only at h
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h12⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h11⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h10⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h9⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h8⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h7⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h6⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h5⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, h2⟩
  have hback := eq_taskBack_receivePriority _ p .afterSba h7
  have hqst := queueStateTriggers_of_no_bf_triggers (scopedTaskState s) h8
  have hstep := stepTrampolineOnceWith_afterSba_empty_eq s p
    (bool_not_eq_true h1) (eq_pending_none _ h2) (eq_afterRandom_none _ h3)
    (eq_array_empty _ h4) (eq_option_none _ h5) (of_decide_eq_true h6) hback
    hqst (eq_option_none _ h9) (eq_option_none _ h10) (eq_array_empty _ h11) h12
  exact ⟨hqst, hstep, hback⟩

private def checkStackingTriggersEmptyStep (s : Game) (p : PlayerId) : Bool :=
  let sc := scopedTaskState s
  (!s.over) &&
  (match s.pending with | .none => true | _ => false) &&
  (match s.afterRandom with | .none => true | _ => false) &&
  s.continuations.isEmpty &&
  s.taskInsertBase.isNone &&
  decide (s.activeStopDepth < s.tasks.size) &&
  (match s.tasks.back? with | some (.driver (.receivePriority q st)) => q == p && st == .stackingTriggers | _ => false) &&
  sc.battlefield.all (fun o => (sc.triggeredAbilities o).isEmpty) &&
  sc.triggerNeedingTargets.isNone &&
  sc.nextTriggerStackingPlayer?.isNone &&
  sc.waitingTriggers.isEmpty &&
  (sc.chainTask (.driver (.receivePriority (sc.priorityInstead p) .full))).players.all (!·.leftTheGame)

private abbrev StackingTriggersEmptyStepResult (s : Game) (p : PlayerId) : Prop :=
  (scopedTaskState s).queueStateTriggers = scopedTaskState s ∧
  s.stepTrampolineOnceWith idDrain =
    ({ (scopedTaskState s).chainTask (.driver (.receivePriority ((scopedTaskState s).priorityInstead p) .full)) with
        taskInsertBase := s.taskInsertBase }, false) ∧
  s.tasks.back? = some (.driver (.receivePriority p .stackingTriggers))

private theorem stackingTriggersEmptyStep_bundle (s : Game) (p : PlayerId)
    (h : checkStackingTriggersEmptyStep s p = true) :
    StackingTriggersEmptyStepResult s p := by
  unfold checkStackingTriggersEmptyStep at h
  dsimp only at h
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h12⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h11⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h10⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h9⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h8⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h7⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h6⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h5⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, h2⟩
  have hback := eq_taskBack_receivePriority _ p .stackingTriggers h7
  have hqst := queueStateTriggers_of_no_bf_triggers (scopedTaskState s) h8
  have hstep := stepTrampolineOnceWith_stackingTriggers_empty_eq s p
    (bool_not_eq_true h1) (eq_pending_none _ h2) (eq_afterRandom_none _ h3)
    (eq_array_empty _ h4) (eq_option_none _ h5) (of_decide_eq_true h6) hback
    hqst (eq_option_none _ h9) (eq_option_none _ h10) (eq_array_empty _ h11) h12
  exact ⟨hqst, hstep, hback⟩

private def checkAfterSbaSingletonStep (s : Game) (p q : PlayerId) (wt : WaitingTrigger) : Bool :=
  let sc := scopedTaskState s
  let gPut0 := (sc.change (.waitingTriggers #[])).putWaitingTrigger wt wt.pattern
  let gPut := gPut0.promptTriggerTargetsIfNeeded
  let p' := gPut.priorityInstead (sc.priorityInstead p)
  (!s.over) &&
  (match s.pending with | .none => true | _ => false) &&
  (match s.afterRandom with | .none => true | _ => false) &&
  s.continuations.isEmpty &&
  s.taskInsertBase.isNone &&
  decide (s.activeStopDepth < s.tasks.size) &&
  (match s.tasks.back? with | some (.driver (.receivePriority r st)) => r == p && st == .afterSba | _ => false) &&
  sc.battlefield.all (fun o => (sc.triggeredAbilities o).isEmpty) &&
  sc.triggerNeedingTargets.isNone &&
  (sc.nextTriggerStackingPlayer? == some q) &&
  (match gPut0.pending with | .none => true | _ => false) &&
  (!gPut.over) &&
  (gPut.chainTask (.driver (.receivePriority p' .stackingTriggers))).players.all (!·.leftTheGame)

private abbrev AfterSbaSingletonStepResult (s : Game) (p : PlayerId) (wt : WaitingTrigger) : Prop :=
  (scopedTaskState s).queueStateTriggers = scopedTaskState s ∧
  s.stepTrampolineOnceWith idDrain =
    (let sc := scopedTaskState s
     let gPut := ((sc.change (.waitingTriggers #[])).putWaitingTrigger wt wt.pattern).promptTriggerTargetsIfNeeded
     let p' := gPut.priorityInstead (sc.priorityInstead p)
     ({ gPut.chainTask (.driver (.receivePriority p' .stackingTriggers)) with taskInsertBase := s.taskInsertBase }, false)) ∧
  s.tasks.back? = some (.driver (.receivePriority p .afterSba))

private theorem afterSbaSingletonStep_bundle (s : Game) (p q : PlayerId) (wt : WaitingTrigger)
    (h : checkAfterSbaSingletonStep s p q wt = true)
    (hwt : (scopedTaskState s).waitingTriggers = #[wt])
    (hmine : (scopedTaskState s).waitingTriggersOf q = #[wt])
    (hsame : waitingTriggerSame wt wt = true) :
    AfterSbaSingletonStepResult s p wt := by
  unfold checkAfterSbaSingletonStep at h
  dsimp only at h
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h13⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h12⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h11⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h10⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h9⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h8⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h7⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h6⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h5⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, h2⟩
  have hback := eq_taskBack_receivePriority _ p .afterSba h7
  have hqst := queueStateTriggers_of_no_bf_triggers (scopedTaskState s) h8
  have hnext : (scopedTaskState s).nextTriggerStackingPlayer? = some q := by
    cases hn : (scopedTaskState s).nextTriggerStackingPlayer? with
    | none => rw [hn] at h10; cases h10
    | some r =>
      rw [hn] at h10
      have hr : r = q := by
        cases r; cases q
        exact congrArg PlayerId.mk (Nat.eq_of_beq_eq_true h10)
      rw [hr]
  have hstep := stepTrampolineOnceWith_afterSba_singleton_eq s p q wt
    (bool_not_eq_true h1) (eq_pending_none _ h2) (eq_afterRandom_none _ h3)
    (eq_array_empty _ h4) (eq_option_none _ h5) (of_decide_eq_true h6) hback
    hqst (eq_option_none _ h9) hnext hwt hmine hsame
    (eq_pending_none _ h11) (bool_not_eq_true h12) h13
  exact ⟨hqst, hstep, hback⟩

private abbrev IdleStepResult (s : Game) : Prop :=
  s.stepTrampolineOnceWith idDrain = (s, true) ∧ s.tasks.back? = none

private theorem idleStep_bundle (s : Game) (h : ((!s.over) && s.tasks.isEmpty) = true) :
    IdleStepResult s := by
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, h2⟩
  have hts := eq_array_empty _ h2
  exact ⟨stepTrampolineOnceWith_idle_eq s (bool_not_eq_true h1) hts, by rw [hts]; rfl⟩

private def checkTwoPlayersAligned (g : Game) : Bool :=
  (g.players.size == 2) &&
  (match g.players[0]? with | some pl => pl.id.idx == 0 | none => false) &&
  (match g.players[1]? with | some pl => pl.id.idx == 1 | none => false)

private theorem playerSeatsAligned_of_two (g : Game) (h : checkTwoPlayersAligned g = true) :
    PlayerSeatsAligned g.players := by
  unfold checkTwoPlayersAligned at h
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h1⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨hsz, h0⟩
  have hsz2 : g.players.size = 2 := Nat.eq_of_beq_eq_true hsz
  intro i hi
  match i with
  | 0 =>
    have hg0 : g.players[0]? = some (g.players[0]'hi) := Array.getElem?_eq_getElem hi
    rw [hg0] at h0; exact Nat.eq_of_beq_eq_true h0
  | 1 =>
    have hg1 : g.players[1]? = some (g.players[1]'hi) := Array.getElem?_eq_getElem hi
    rw [hg1] at h1; exact Nat.eq_of_beq_eq_true h1
  | _ + 2 => omega

private def checkEmptyPreState (g : Game) (p : PlayerId) : Bool :=
  checkTwoPlayersAligned g &&
  (!g.over) &&
  (match g.pending with | .none => true | _ => false) &&
  (match g.afterRandom with | .none => true | _ => false) &&
  g.currentBatch.isNone &&
  g.stack.isEmpty &&
  g.continuations.isEmpty &&
  g.waitingTriggers.isEmpty &&
  g.proposedSpell.isNone &&
  (!g.players.any (·.lost)) &&
  g.taskStopDepths.isEmpty &&
  (g.tasks.size == 1) &&
  (match g.tasks.back? with | some (.driver (.receivePriority q st)) => q == p && st == .full | _ => false)

private theorem emptyPreState_props (g : Game) (p : PlayerId)
    (h : checkEmptyPreState g p = true) :
    PlayerSeatsAligned g.players ∧
    g.over = false ∧
    g.pending = .none ∧
    g.afterRandom = .none ∧
    g.currentBatch = none ∧
    g.stack = #[] ∧
    g.continuations = #[] ∧
    g.waitingTriggers = #[] ∧
    g.proposedSpell = none ∧
    g.players.any (·.lost) = false ∧
    g.taskStopDepths = #[] ∧
    g.tasks = #[.driver (.receivePriority p .full)] := by
  unfold checkEmptyPreState at h
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h13⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h12⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h11⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h10⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h9⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h8⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h7⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h6⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h5⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, h2⟩
  have hback := eq_taskBack_receivePriority _ p .full h13
  exact ⟨playerSeatsAligned_of_two g h1, bool_not_eq_true h2, eq_pending_none _ h3,
    eq_afterRandom_none _ h4, eq_option_none _ h5, eq_array_empty _ h6, eq_array_empty _ h7,
    eq_array_empty _ h8, eq_option_none _ h9, bool_not_eq_true h10, eq_array_empty _ h11,
    eq_tasks_singleton_receivePriority _ p .full (Nat.eq_of_beq_eq_true h12) hback⟩

private def checkPostDeclPreState (g : Game) (p : PlayerId) : Bool :=
  (!g.over) &&
  (match g.pending with | .none => true | _ => false) &&
  g.currentBatch.isNone &&
  g.stack.isEmpty &&
  g.proposedSpell.isNone &&
  g.players.all (fun pl => !pl.lost && !pl.leftTheGame) &&
  g.activeEffects.isEmpty &&
  g.objects.all (fun o => decide (o.id.raw < g.nextObjectId)) &&
  g.taskStopDepths.isEmpty &&
  (g.tasks.size == 1) &&
  (match g.tasks.back? with | some (.driver (.receivePriority q st)) => q == p && st == .full | _ => false)

private theorem noWhileControlledBy_of_empty (g : Game) (h : g.activeEffects = #[]) :
    g.NoWhileControlledByEffects := by
  unfold NoWhileControlledByEffects; simp [h]

private theorem activeEffectIdsBelow_of_empty (g : Game) (b : Nat) (h : g.activeEffects = #[]) :
    g.ActiveEffectIdsBelow b := by
  unfold ActiveEffectIdsBelow; simp [h]

private theorem postDeclPreState_props (g : Game) (p : PlayerId) (h : checkPostDeclPreState g p = true) :
    g.over = false ∧
    g.pending = .none ∧
    g.currentBatch = none ∧
    g.stack = #[] ∧
    g.proposedSpell = none ∧
    g.players.all (fun pl => !pl.lost && !pl.leftTheGame) = true ∧
    g.NoWhileControlledByEffects ∧
    g.ActiveEffectIdsBelow g.nextObjectId ∧
    g.AllObjectIdsBelow g.nextObjectId ∧
    g.taskStopDepths = #[] ∧
    g.tasks = #[.driver (.receivePriority p .full)] := by
  unfold checkPostDeclPreState at h
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h11⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h10⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h9⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h8⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h7⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h6⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h5⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, h2⟩
  have hae := eq_array_empty _ h7
  have hback := eq_taskBack_receivePriority _ p .full h11
  exact ⟨bool_not_eq_true h1, eq_pending_none _ h2, eq_option_none _ h3, eq_array_empty _ h4,
    eq_option_none _ h5, h6, noWhileControlledBy_of_empty g hae,
    activeEffectIdsBelow_of_empty g g.nextObjectId hae, allObjectIdsBelow_of_all g g.nextObjectId h8,
    eq_array_empty _ h9, eq_tasks_singleton_receivePriority _ p .full (Nat.eq_of_beq_eq_true h10) hback⟩

private def checkCleanCommitStart (g : Game) : Bool :=
  (!g.over) &&
  g.currentBatch.isNone &&
  g.queuedLinkedExile.isEmpty &&
  g.stack.isEmpty &&
  g.proposedSpell.isNone &&
  g.players.all (fun pl => !pl.lost && !pl.leftTheGame) &&
  g.activeEffects.isEmpty &&
  g.objects.all (fun o => decide (o.id.raw < g.nextObjectId)) &&
  g.taskStopDepths.isEmpty &&
  g.tasks.isEmpty

private theorem cleanCommitStart_props (g : Game) (h : checkCleanCommitStart g = true) :
    g.over = false ∧
    g.currentBatch = none ∧
    g.queuedLinkedExile = #[] ∧
    g.stack = #[] ∧
    g.proposedSpell = none ∧
    g.players.all (fun pl => !pl.lost && !pl.leftTheGame) = true ∧
    g.NoWhileControlledByEffects ∧
    g.ActiveEffectIdsBelow g.nextObjectId ∧
    g.AllObjectIdsBelow g.nextObjectId ∧
    g.taskStopDepths = #[] ∧
    g.tasks = #[] := by
  unfold checkCleanCommitStart at h
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h10⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h9⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h8⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h7⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h6⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h5⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, h2⟩
  have hae := eq_array_empty _ h7
  exact ⟨bool_not_eq_true h1, eq_option_none _ h2, eq_array_empty _ h3, eq_array_empty _ h4,
    eq_option_none _ h5, h6, noWhileControlledBy_of_empty g hae,
    activeEffectIdsBelow_of_empty g g.nextObjectId hae, allObjectIdsBelow_of_all g g.nextObjectId h8,
    eq_array_empty _ h9, eq_array_empty _ h10⟩

private def checkGOutClean (g : Game) : Bool :=
  (!g.over) && !g.players.any (fun pl => g.stillInGame pl.id && !pl.manaPool.isEmpty)

private theorem gOutClean_props (g : Game) (h : checkGOutClean g = true) :
    g.over = false ∧ g.players.any (fun pl => g.stillInGame pl.id && !pl.manaPool.isEmpty) = false := by
  unfold checkGOutClean at h
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, h2⟩
  exact ⟨bool_not_eq_true h1, bool_not_eq_true h2⟩

private def concreteAlice : Player :=
  { id := ⟨0⟩, name := "Alice", life := 20 }

private def concreteBob : Player :=
  { id := ⟨1⟩, name := "Bob", life := 20 }

private def concreteBaseDeclareAttackersGame (objs : Array GameObject) (nextObjId : Nat) : Game :=
  { players := #[concreteAlice, concreteBob]
    objects := objs
    stateIndex := ({} : StateIndex).rebuildObjects objs
    activePlayer := ⟨0⟩
    priority := ⟨0⟩
    step := .declareAttackers
    turnNumber := 1
    startingPlayer := ⟨0⟩
    isFirstTurn := true
    pending := .declareAttackers
    nextObjectId := nextObjId }

/-! ### Concrete Instantiation 1: Empty Attacker Declaration (CR 508.8 Skip) -/

def concreteEmptyDeclGame : Game :=
  concreteBaseDeclareAttackersGame #[] 1

private theorem concreteEmptyPre_isOk :
    (concreteEmptyDeclGame.commitDeclaredAttackersPreDrain ⟨0⟩ #[] none #[] #[] #[] #[]).isOk = true := by
  decide +kernel

private def concreteEmptyPre : Game :=
  exceptGet _ concreteEmptyPre_isOk

private theorem concreteEmptyPre_eq :
    concreteEmptyDeclGame.commitDeclaredAttackersPreDrain ⟨0⟩ #[] none #[] #[] #[] #[] =
      Except.ok concreteEmptyPre :=
  except_eq_ok_get _ concreteEmptyPre_isOk

private def concreteEmptyS0 : Game := trampolineEntryState concreteEmptyPre
private def concreteEmptyS1 : Game := (concreteEmptyS0.stepTrampolineOnceWith idDrain).1
private def concreteEmptyS2 : Game := { sbaCheckedNoopState (scopedTaskState concreteEmptyS1) with taskInsertBase := concreteEmptyS1.taskInsertBase }
private def concreteEmptyS3 : Game :=
  { (scopedTaskState concreteEmptyS2).changes #[.priority ((scopedTaskState concreteEmptyS2).priorityInstead ⟨0⟩), .consecutivePasses 0] with
    taskInsertBase := concreteEmptyS2.taskInsertBase }

private theorem concreteEmpty_s0_step : concreteEmptyS0.stepTrampolineOnceWith idDrain = (concreteEmptyS1, false) :=
  Prod.ext rfl (by decide +kernel)

private theorem concreteEmpty_s1_bundle : SbaFixpointStepResult concreteEmptyS1 :=
  sbaFixpointStep_bundle concreteEmptyS1 (by decide +kernel)

private theorem concreteEmpty_s1_sba :
    (scopedTaskState concreteEmptyS1).runSingleSbaPass = (sbaCheckedNoopState (scopedTaskState concreteEmptyS1), false) :=
  concreteEmpty_s1_bundle.1

private theorem concreteEmpty_s1_step : concreteEmptyS1.stepTrampolineOnceWith idDrain = (concreteEmptyS2, false) :=
  concreteEmpty_s1_bundle.2.1

private theorem concreteEmpty_s2_bundle : AfterSbaEmptyStepResult concreteEmptyS2 ⟨0⟩ :=
  afterSbaEmptyStep_bundle concreteEmptyS2 ⟨0⟩ (by decide +kernel)

private theorem concreteEmpty_s2_qst :
    (scopedTaskState concreteEmptyS2).queueStateTriggers = scopedTaskState concreteEmptyS2 :=
  concreteEmpty_s2_bundle.1

private theorem concreteEmpty_s2_step : concreteEmptyS2.stepTrampolineOnceWith idDrain = (concreteEmptyS3, false) :=
  concreteEmpty_s2_bundle.2.1

private theorem concreteEmpty_s3_bundle : IdleStepResult concreteEmptyS3 :=
  idleStep_bundle concreteEmptyS3 (by decide +kernel)

private theorem concreteEmpty_s3_step : concreteEmptyS3.stepTrampolineOnceWith idDrain = (concreteEmptyS3, true) :=
  concreteEmpty_s3_bundle.1

private theorem concreteEmptyPre_check : checkEmptyPreState concreteEmptyPre ⟨0⟩ = true := by
  decide +kernel

private theorem concreteEmpty_s0_back :
    concreteEmptyS0.tasks.back? = some (.driver (.receivePriority ⟨0⟩ .full)) := by
  change concreteEmptyPre.tasks.back? = _
  rw [(emptyPreState_props concreteEmptyPre ⟨0⟩ concreteEmptyPre_check).2.2.2.2.2.2.2.2.2.2.2]
  rfl

private theorem concreteEmpty_noSba : DrainHasNoSba concreteEmptyS0 4 := by
  intro k st hk hAt hback
  have h1 : trampolineStateAt concreteEmptyS0 1 = some concreteEmptyS1 := trampolineStateAt_step_succ rfl concreteEmpty_s0_step
  have h2 : trampolineStateAt concreteEmptyS0 2 = some concreteEmptyS2 := trampolineStateAt_step_succ h1 concreteEmpty_s1_step
  have h3 : trampolineStateAt concreteEmptyS0 3 = some concreteEmptyS3 := trampolineStateAt_step_succ h2 concreteEmpty_s2_step
  match k with
  | 0 =>
    have hst : st = concreteEmptyS0 := (Option.some.inj hAt).symm; subst hst
    rw [concreteEmpty_s0_back] at hback; cases hback
  | 1 =>
    have hst : st = concreteEmptyS1 := (Option.some.inj (h1.symm.trans hAt)).symm; subst hst
    exact concreteEmpty_s1_sba
  | 2 =>
    have hst : st = concreteEmptyS2 := (Option.some.inj (h2.symm.trans hAt)).symm; subst hst
    rw [concreteEmpty_s2_bundle.2.2] at hback; cases hback
  | 3 =>
    have hst : st = concreteEmptyS3 := (Option.some.inj (h3.symm.trans hAt)).symm; subst hst
    rw [concreteEmpty_s3_bundle.2] at hback; cases hback
  | _ + 4 => omega

private theorem concreteEmpty_noStateTrig : DrainHasNoStateTriggers concreteEmptyS0 4 := by
  intro k st hk hAt hback
  have h1 : trampolineStateAt concreteEmptyS0 1 = some concreteEmptyS1 := trampolineStateAt_step_succ rfl concreteEmpty_s0_step
  have h2 : trampolineStateAt concreteEmptyS0 2 = some concreteEmptyS2 := trampolineStateAt_step_succ h1 concreteEmpty_s1_step
  have h3 : trampolineStateAt concreteEmptyS0 3 = some concreteEmptyS3 := trampolineStateAt_step_succ h2 concreteEmpty_s2_step
  match k with
  | 0 =>
    have hst : st = concreteEmptyS0 := (Option.some.inj hAt).symm; subst hst
    rcases hback with ⟨p, stage, hst' | hst', hb⟩ <;> subst hst' <;> (rw [concreteEmpty_s0_back] at hb; cases hb)
  | 1 =>
    have hst : st = concreteEmptyS1 := (Option.some.inj (h1.symm.trans hAt)).symm; subst hst
    rcases hback with ⟨p, stage, _, hb⟩; rw [concreteEmpty_s1_bundle.2.2] at hb; cases hb
  | 2 =>
    have hst : st = concreteEmptyS2 := (Option.some.inj (h2.symm.trans hAt)).symm; subst hst
    exact concreteEmpty_s2_qst
  | 3 =>
    have hst : st = concreteEmptyS3 := (Option.some.inj (h3.symm.trans hAt)).symm; subst hst
    rcases hback with ⟨p, stage, _, hb⟩; rw [concreteEmpty_s3_bundle.2] at hb; cases hb
  | _ + 4 => omega

private theorem concreteEmpty_trampoline_eq :
    trampolineDrain concreteEmptyPre 0 = (concreteEmptyPre.runUntilIdleOrPromptFuelWith idDrain 0 4).1 := by
  have hp := emptyPreState_props concreteEmptyPre ⟨0⟩ concreteEmptyPre_check
  exact trampolineDrain_receivePriority_clean_eq_fuelDrain concreteEmptyPre ⟨0⟩
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2
    concreteEmpty_noSba concreteEmpty_noStateTrig

private theorem concreteEmpty_loop4 :
    concreteEmptyS0.runTrampolineLoopFuelWith idDrain 4 = (concreteEmptyS3, true) := by
  unfold runTrampolineLoopFuelWith; rw [concreteEmpty_s0_step]; dsimp only
  unfold runTrampolineLoopFuelWith; rw [concreteEmpty_s1_step]; dsimp only
  unfold runTrampolineLoopFuelWith; rw [concreteEmpty_s2_step]; dsimp only
  unfold runTrampolineLoopFuelWith; rw [concreteEmpty_s3_step]; rfl

theorem concrete_empty_declareAttackers_skips (stepDrain : TrampolineDrain) :
    ∃ gOut : Game,
      concreteEmptyDeclGame.declareAttackers ⟨0⟩ #[] = Except.ok gOut ∧
      gOut.over = false ∧
      let g2 := gOut.recordStepEnded .declareAttackers
      gOut.stepTurnMachineWith stepDrain .advanceStep =
        if g2.over then g2
        else g2.chainTask (.driver (.turnStep (.beginStepCont .endOfCombat))) := by
  let gOut : Game := concreteEmptyS3.finishRunUntilIdleOrPromptWith idDrain concreteEmptyPre.taskInsertBase concreteEmptyPre.tasks
  have hp := emptyPreState_props concreteEmptyPre ⟨0⟩ concreteEmptyPre_check
  have hok : concreteEmptyDeclGame.declareAttackers ⟨0⟩ #[] = Except.ok gOut := by
    unfold declareAttackers
    rw [declareAttackersWith_empty_eq_commit]
    have hcommit := commitDeclaredAttackersWith_eq_of_preDrain concreteEmptyDeclGame trampolineDrain
      ⟨0⟩ #[] none #[] #[] #[] #[] concreteEmptyPre concreteEmptyPre_eq hp.2.2.1
    rw [hcommit, concreteEmpty_trampoline_eq]
    unfold runUntilIdleOrPromptFuelWith
    change Except.ok (let (g, _) := concreteEmptyS0.runTrampolineLoopFuelWith idDrain 4; g.finishRunUntilIdleOrPromptWith idDrain concreteEmptyPre.taskInsertBase concreteEmptyPre.tasks) = _
    rw [concreteEmpty_loop4]
  have hclean := gOutClean_props gOut (by decide +kernel)
  have hover : gOut.over = false := hclean.1
  have hmana : gOut.players.any (fun pl => gOut.stillInGame pl.id && !pl.manaPool.isEmpty) = false := hclean.2
  have hskip := declareAttackers_empty_ok_advanceStep_skips concreteEmptyDeclGame stepDrain ⟨0⟩ none #[] #[] gOut
    (by intro i hi; match i with | 0 => rfl | 1 => rfl | _ + 2 => simp [concreteEmptyDeclGame, concreteBaseDeclareAttackersGame] at hi; omega)
    rfl rfl (by decide +kernel) rfl rfl rfl rfl rfl rfl rfl (by decide +kernel) rfl rfl (by decide +kernel)
    (fun gPre hPre => by rw [concreteEmptyPre_eq] at hPre; injection hPre with h; subst h; exact concreteEmpty_noSba)
    (fun gPre hPre => by rw [concreteEmptyPre_eq] at hPre; injection hPre with h; subst h; exact concreteEmpty_noStateTrig)
    hok hover hmana
  exact ⟨gOut, hok, hover, hskip⟩

/-! ### Concrete Instantiation 2: Non-Empty Vanilla Attacker Declaration (CR 508.8 Non-Skip) -/

private def concreteBearCard : CardDef :=
  { name := "Grizzly Bears"
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2) }

private def concreteBearObj : GameObject :=
  { id := ⟨1⟩
    printed := concreteBearCard
    owner := ⟨0⟩
    controller := some ⟨0⟩
    defaultController := some ⟨0⟩
    zone := .battlefield
    status := { summoningSick := false } }

def concreteNonemptyDeclGame : Game :=
  concreteBaseDeclareAttackersGame #[concreteBearObj] 2

private theorem concreteNonemptyPre_isOk :
    (concreteNonemptyDeclGame.commitDeclaredAttackersPreDrain ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] #[]).isOk = true := by
  decide +kernel

private def concreteNonemptyPre : Game :=
  exceptGet _ concreteNonemptyPre_isOk

private theorem concreteNonemptyPre_eq :
    concreteNonemptyDeclGame.commitDeclaredAttackersPreDrain ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] #[] =
      Except.ok concreteNonemptyPre :=
  except_eq_ok_get _ concreteNonemptyPre_isOk

private def concreteNonemptyS0 : Game := trampolineEntryState concreteNonemptyPre
private def concreteNonemptyS1 : Game := (concreteNonemptyS0.stepTrampolineOnceWith idDrain).1
private def concreteNonemptyS2 : Game := { sbaCheckedNoopState (scopedTaskState concreteNonemptyS1) with taskInsertBase := concreteNonemptyS1.taskInsertBase }
private def concreteNonemptyS3 : Game :=
  { (scopedTaskState concreteNonemptyS2).changes #[.priority ((scopedTaskState concreteNonemptyS2).priorityInstead ⟨0⟩), .consecutivePasses 0] with
    taskInsertBase := concreteNonemptyS2.taskInsertBase }

private theorem concreteNonempty_s0_step : concreteNonemptyS0.stepTrampolineOnceWith idDrain = (concreteNonemptyS1, false) :=
  Prod.ext rfl (by decide +kernel)

private theorem concreteNonempty_s1_bundle : SbaFixpointStepResult concreteNonemptyS1 :=
  sbaFixpointStep_bundle concreteNonemptyS1 (by decide +kernel)

private theorem concreteNonempty_s1_sba :
    (scopedTaskState concreteNonemptyS1).runSingleSbaPass = (sbaCheckedNoopState (scopedTaskState concreteNonemptyS1), false) :=
  concreteNonempty_s1_bundle.1

private theorem concreteNonempty_s1_step : concreteNonemptyS1.stepTrampolineOnceWith idDrain = (concreteNonemptyS2, false) :=
  concreteNonempty_s1_bundle.2.1

private theorem concreteNonempty_s2_bundle : AfterSbaEmptyStepResult concreteNonemptyS2 ⟨0⟩ :=
  afterSbaEmptyStep_bundle concreteNonemptyS2 ⟨0⟩ (by decide +kernel)

private theorem concreteNonempty_s2_qst :
    (scopedTaskState concreteNonemptyS2).queueStateTriggers = scopedTaskState concreteNonemptyS2 :=
  concreteNonempty_s2_bundle.1

private theorem concreteNonempty_s2_step : concreteNonemptyS2.stepTrampolineOnceWith idDrain = (concreteNonemptyS3, false) :=
  concreteNonempty_s2_bundle.2.1

private theorem concreteNonempty_s3_bundle : IdleStepResult concreteNonemptyS3 :=
  idleStep_bundle concreteNonemptyS3 (by decide +kernel)

private theorem concreteNonempty_s3_step : concreteNonemptyS3.stepTrampolineOnceWith idDrain = (concreteNonemptyS3, true) :=
  concreteNonempty_s3_bundle.1

private theorem concreteNonemptyPre_check :
    (checkPostDeclPreState concreteNonemptyPre ⟨0⟩ && concreteNonemptyPre.continuations.isEmpty) = true := by
  decide +kernel

private theorem concreteNonempty_s0_back :
    concreteNonemptyS0.tasks.back? = some (.driver (.receivePriority ⟨0⟩ .full)) := by
  have hp := postDeclPreState_props concreteNonemptyPre ⟨0⟩ (Bool.and_eq_true _ _ |>.mp concreteNonemptyPre_check).1
  change concreteNonemptyPre.tasks.back? = _
  rw [hp.2.2.2.2.2.2.2.2.2.2]
  rfl

private theorem concreteNonempty_noSba : DrainHasNoSba concreteNonemptyS0 24 := by
  intro k st hk hAt hback
  have h1 : trampolineStateAt concreteNonemptyS0 1 = some concreteNonemptyS1 := trampolineStateAt_step_succ rfl concreteNonempty_s0_step
  have h2 : trampolineStateAt concreteNonemptyS0 2 = some concreteNonemptyS2 := trampolineStateAt_step_succ h1 concreteNonempty_s1_step
  have h3 : trampolineStateAt concreteNonemptyS0 3 = some concreteNonemptyS3 := trampolineStateAt_step_succ h2 concreteNonempty_s2_step
  have hge4 := trampolineStateAt_step_stop h3 concreteNonempty_s3_step
  match k with
  | 0 =>
    have hst : st = concreteNonemptyS0 := (Option.some.inj hAt).symm; subst hst
    rw [concreteNonempty_s0_back] at hback; cases hback
  | 1 =>
    have hst : st = concreteNonemptyS1 := (Option.some.inj (h1.symm.trans hAt)).symm; subst hst
    exact concreteNonempty_s1_sba
  | 2 =>
    have hst : st = concreteNonemptyS2 := (Option.some.inj (h2.symm.trans hAt)).symm; subst hst
    rw [concreteNonempty_s2_bundle.2.2] at hback; cases hback
  | 3 =>
    have hst : st = concreteNonemptyS3 := (Option.some.inj (h3.symm.trans hAt)).symm; subst hst
    rw [concreteNonempty_s3_bundle.2] at hback; cases hback
  | n + 4 => rw [hge4 (n + 4) (by omega)] at hAt; cases hAt

private theorem concreteNonempty_noStateTrig : DrainHasNoStateTriggers concreteNonemptyS0 24 := by
  intro k st hk hAt hback
  have h1 : trampolineStateAt concreteNonemptyS0 1 = some concreteNonemptyS1 := trampolineStateAt_step_succ rfl concreteNonempty_s0_step
  have h2 : trampolineStateAt concreteNonemptyS0 2 = some concreteNonemptyS2 := trampolineStateAt_step_succ h1 concreteNonempty_s1_step
  have h3 : trampolineStateAt concreteNonemptyS0 3 = some concreteNonemptyS3 := trampolineStateAt_step_succ h2 concreteNonempty_s2_step
  have hge4 := trampolineStateAt_step_stop h3 concreteNonempty_s3_step
  match k with
  | 0 =>
    have hst : st = concreteNonemptyS0 := (Option.some.inj hAt).symm; subst hst
    rcases hback with ⟨p, stage, hst' | hst', hb⟩ <;> subst hst' <;> (rw [concreteNonempty_s0_back] at hb; cases hb)
  | 1 =>
    have hst : st = concreteNonemptyS1 := (Option.some.inj (h1.symm.trans hAt)).symm; subst hst
    rcases hback with ⟨p, stage, _, hb⟩; rw [concreteNonempty_s1_bundle.2.2] at hb; cases hb
  | 2 =>
    have hst : st = concreteNonemptyS2 := (Option.some.inj (h2.symm.trans hAt)).symm; subst hst
    exact concreteNonempty_s2_qst
  | 3 =>
    have hst : st = concreteNonemptyS3 := (Option.some.inj (h3.symm.trans hAt)).symm; subst hst
    rcases hback with ⟨p, stage, _, hb⟩; rw [concreteNonempty_s3_bundle.2] at hb; cases hb
  | n + 4 => rw [hge4 (n + 4) (by omega)] at hAt; cases hAt

private theorem concreteNonempty_loop24 :
    concreteNonemptyS0.runTrampolineLoopFuelWith idDrain 24 = (concreteNonemptyS3, true) := by
  unfold runTrampolineLoopFuelWith; rw [concreteNonempty_s0_step]; dsimp only
  unfold runTrampolineLoopFuelWith; rw [concreteNonempty_s1_step]; dsimp only
  unfold runTrampolineLoopFuelWith; rw [concreteNonempty_s2_step]; dsimp only
  unfold runTrampolineLoopFuelWith; rw [concreteNonempty_s3_step]; rfl

private theorem concreteNonempty_trampoline_eq :
    trampolineDrain concreteNonemptyPre 0 = (concreteNonemptyPre.runUntilIdleOrPromptFuelWith idDrain 0 24).1 := by
  rcases Bool.and_eq_true _ _ |>.mp concreteNonemptyPre_check with ⟨hchk, hcont⟩
  have hp := postDeclPreState_props concreteNonemptyPre ⟨0⟩ hchk
  exact trampolineDrain_postDeclDrain_eq_fuelDrain concreteNonemptyPre ⟨0⟩
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 (Or.inl (eq_array_empty _ hcont)) hp.2.2.2.2.1
    hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2
    concreteNonempty_noSba concreteNonempty_noStateTrig
    (by change (concreteNonemptyS0.runTrampolineLoopFuelWith idDrain 24).2 = true; rw [concreteNonempty_loop24])

theorem concrete_nonempty_declareAttackers_noSkip (stepDrain : TrampolineDrain) :
    ∃ gOut : Game,
      concreteNonemptyDeclGame.declareAttackers ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) = Except.ok gOut ∧
      gOut.over = false ∧
      let g2 := gOut.recordStepEnded .declareAttackers
      gOut.stepTurnMachineWith stepDrain .advanceStep =
        if g2.over then g2
        else g2.chainTask (.driver (.turnStep (.beginStepCont .declareBlockers))) := by
  let gOut : Game := concreteNonemptyS3.finishRunUntilIdleOrPromptWith idDrain concreteNonemptyPre.taskInsertBase concreteNonemptyPre.tasks
  have hp := postDeclPreState_props concreteNonemptyPre ⟨0⟩ (Bool.and_eq_true _ _ |>.mp concreteNonemptyPre_check).1
  have hok : concreteNonemptyDeclGame.declareAttackers ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) = Except.ok gOut := by
    unfold declareAttackers declareAttackersWith
    let slots := (#[⟨1⟩] : Array ObjectId).foldl (fun acc id =>
      match concreteNonemptyDeclGame.findObject? id with
      | some o =>
        let cnt := ((concreteNonemptyDeclGame.currentKeywords o).filter (· == .simple (.mechanic .enlist))).size
        acc ++ Array.replicate cnt id
      | none => acc) #[]
    have hnoSlots : (!slots.isEmpty) = false := by decide +kernel
    change (do
      if !slots.isEmpty then
        let cands := concreteNonemptyDeclGame.legalEnlistCandidates ⟨0⟩ #[⟨1⟩] #[]
        if !cands.isEmpty then
          let _ ← concreteNonemptyDeclGame.commitDeclaredAttackersWith (fun g _ => g) ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] #[]
          match slots[0]? with
          | some firstAtk =>
            let restSlots := slots.extract 1 slots.size
            let atkName := (concreteNonemptyDeclGame.findObject? firstAtk).map concreteNonemptyDeclGame.name |>.getD "attacking creature"
            return concreteNonemptyDeclGame.beginResolutionChoice ⟨0⟩
              (.chooseObjects {
                candidates := cands
                prompt := s!"may tap a creature to enlist with {atkName} (choose <id>), or decline"
                policy := .range 0 1 true
                defaultPick := .decline
                action := .enlistCreature firstAtk restSlots #[] ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[]
                liveZone? := some .battlefield
                requireUntapped := true
              })
              s!"{concreteNonemptyDeclGame.playerName ⟨0⟩} may enlist a creature with {atkName} (CR 702.154a)"
          | none => pure ()
      concreteNonemptyDeclGame.commitDeclaredAttackersWith trampolineDrain ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] #[]) = Except.ok gOut
    simp only [hnoSlots, Bool.false_eq_true, ↓reduceIte]
    have hcommit := commitDeclaredAttackersWith_eq_of_preDrain concreteNonemptyDeclGame trampolineDrain
      ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] #[] concreteNonemptyPre concreteNonemptyPre_eq hp.2.1
    rw [hcommit, concreteNonempty_trampoline_eq]
    unfold runUntilIdleOrPromptFuelWith
    change Except.ok (let (g, _) := concreteNonemptyS0.runTrampolineLoopFuelWith idDrain 24; g.finishRunUntilIdleOrPromptWith idDrain concreteNonemptyPre.taskInsertBase concreteNonemptyPre.tasks) = _
    rw [concreteNonempty_loop24]
  have hclean := gOutClean_props gOut (by decide +kernel)
  have hover : gOut.over = false := hclean.1
  have hmana : gOut.players.any (fun pl => gOut.stillInGame pl.id && !pl.manaPool.isEmpty) = false := hclean.2
  have hstart := cleanCommitStart_props concreteNonemptyDeclGame (by decide +kernel)
  have hnoSkip := declareAttackers_nonempty_ok_noEnlist_advanceStep_noSkip concreteNonemptyDeclGame stepDrain
    ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] gOut
    hstart.1 rfl rfl rfl
    (Or.inl (by decide +kernel))
    hstart.2.1 hstart.2.2.1 hstart.2.2.2.1 (Or.inl rfl) hstart.2.2.2.2.1 hstart.2.2.2.2.2.1
    hstart.2.2.2.2.2.2.1 hstart.2.2.2.2.2.2.2.1 hstart.2.2.2.2.2.2.2.2.1
    hstart.2.2.2.2.2.2.2.2.2.1 hstart.2.2.2.2.2.2.2.2.2.2
    (fun gPre hPre => by rw [concreteNonemptyPre_eq] at hPre; injection hPre with h; subst h; exact concreteNonempty_noSba)
    (fun gPre hPre => by rw [concreteNonemptyPre_eq] at hPre; injection hPre with h; subst h; exact concreteNonempty_noStateTrig)
    (fun gPre hPre => by rw [concreteNonemptyPre_eq] at hPre; injection hPre with h; subst h; change (concreteNonemptyS0.runTrampolineLoopFuelWith idDrain 24).2 = true; rw [concreteNonempty_loop24])
    hok hover hmana
  exact ⟨gOut, hok, hover, hnoSkip⟩

/-! ### Concrete Instantiation 3: Full 2-Action Sole-Enlist Declaration (CR 508.8 Non-Skip + CR 702.154a) -/

private def concreteEnlistCard : CardDef :=
  { name := "Benalish Sleeper"
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    keywords := #[.simple (.mechanic .enlist)] }

private def concreteHelperCard : CardDef :=
  { name := "Centaur Courser"
    types := #[.creature]
    power := some (.fixed 3)
    toughness := some (.fixed 3) }

private def concreteEnlistObj : GameObject :=
  { id := ⟨1⟩
    printed := concreteEnlistCard
    owner := ⟨0⟩
    controller := some ⟨0⟩
    defaultController := some ⟨0⟩
    zone := .battlefield
    status := { summoningSick := false } }

private def concreteHelperObj : GameObject :=
  { id := ⟨2⟩
    printed := concreteHelperCard
    owner := ⟨0⟩
    controller := some ⟨0⟩
    defaultController := some ⟨0⟩
    zone := .battlefield
    status := { summoningSick := false } }

def concreteSoleEnlistStartGame : Game :=
  concreteBaseDeclareAttackersGame #[concreteEnlistObj, concreteHelperObj] 3

private def concreteSoleEnlistSpec : ObjectChoiceSpec :=
  { candidates := #[⟨2⟩]
    prompt := "may tap a creature to enlist with Benalish Sleeper (choose <id>), or decline"
    policy := .range 0 1 true
    defaultPick := .decline
    action := .enlistCreature ⟨1⟩ #[] #[] ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[]
    liveZone? := some .battlefield
    requireUntapped := true }

private def concreteSoleEnlistPromptGame : Game :=
  concreteSoleEnlistStartGame.beginResolutionChoice ⟨0⟩ (.chooseObjects concreteSoleEnlistSpec)
    "Alice may enlist a creature with Benalish Sleeper (CR 702.154a)"

private theorem concreteSoleEnlist_declare_opens_prompt :
    concreteSoleEnlistStartGame.declareAttackers ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) =
      Except.ok concreteSoleEnlistPromptGame := by
  unfold declareAttackers declareAttackersWith
  let slots := (#[⟨1⟩] : Array ObjectId).foldl (fun acc id =>
    match concreteSoleEnlistStartGame.findObject? id with
    | some o =>
      let cnt := ((concreteSoleEnlistStartGame.currentKeywords o).filter (· == .simple (.mechanic .enlist))).size
      acc ++ Array.replicate cnt id
    | none => acc) #[]
  have hslots : slots = #[⟨1⟩] := by decide +kernel
  have hcands : concreteSoleEnlistStartGame.legalEnlistCandidates ⟨0⟩ #[⟨1⟩] #[] = #[⟨2⟩] := by decide +kernel
  have hdry : (concreteSoleEnlistStartGame.commitDeclaredAttackersWith (fun g _ => g) ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] #[]).isOk = true := by
    decide +kernel
  have hname : ((concreteSoleEnlistStartGame.findObject? ⟨1⟩).map concreteSoleEnlistStartGame.name |>.getD "attacking creature") = "Benalish Sleeper" := by
    decide +kernel
  have hplName : concreteSoleEnlistStartGame.playerName ⟨0⟩ = "Alice" := by decide +kernel
  change (do
    if !slots.isEmpty then
      let cands := concreteSoleEnlistStartGame.legalEnlistCandidates ⟨0⟩ #[⟨1⟩] #[]
      if !cands.isEmpty then
        let _ ← concreteSoleEnlistStartGame.commitDeclaredAttackersWith (fun g _ => g) ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] #[]
        match slots[0]? with
        | some firstAtk =>
          let restSlots := slots.extract 1 slots.size
          let atkName := (concreteSoleEnlistStartGame.findObject? firstAtk).map concreteSoleEnlistStartGame.name |>.getD "attacking creature"
          return concreteSoleEnlistStartGame.beginResolutionChoice ⟨0⟩
            (.chooseObjects {
              candidates := cands
              prompt := s!"may tap a creature to enlist with {atkName} (choose <id>), or decline"
              policy := .range 0 1 true
              defaultPick := .decline
              action := .enlistCreature firstAtk restSlots #[] ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[]
              liveZone? := some .battlefield
              requireUntapped := true
            })
            s!"{concreteSoleEnlistStartGame.playerName ⟨0⟩} may enlist a creature with {atkName} (CR 702.154a)"
        | none => pure ()
    concreteSoleEnlistStartGame.commitDeclaredAttackersWith trampolineDrain ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] #[]) = _
  rw [hslots, hcands]
  have hne1 : (#[⟨1⟩] : Array ObjectId).isEmpty = false := rfl
  have hne2 : (#[⟨2⟩] : Array ObjectId).isEmpty = false := rfl
  simp only [hne1, hne2, Bool.not_false, ↓reduceIte]
  rw [except_eq_ok_get _ hdry]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hget0 : (#[⟨1⟩] : Array ObjectId)[0]? = some ⟨1⟩ := rfl
  have hext : (#[⟨1⟩] : Array ObjectId).extract 1 (#[⟨1⟩] : Array ObjectId).size = #[] := rfl
  simp only [hget0, hext]
  rw [hname, hplName]
  rfl

private def concreteSoleEnlistCommitStart : Game :=
  concreteSoleEnlistPromptGame.change (.pending .declareAttackers)

private theorem concreteSoleEnlistPre_isOk :
    (concreteSoleEnlistCommitStart.commitDeclaredAttackersPreDrain ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] #[(⟨1⟩, ⟨2⟩)]).isOk = true := by
  decide +kernel

private def concreteSoleEnlistPre : Game :=
  exceptGet _ concreteSoleEnlistPre_isOk

private theorem concreteSoleEnlistPre_eq :
    concreteSoleEnlistCommitStart.commitDeclaredAttackersPreDrain ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] #[(⟨1⟩, ⟨2⟩)] =
      Except.ok concreteSoleEnlistPre :=
  except_eq_ok_get _ concreteSoleEnlistPre_isOk

private theorem concreteSoleEnlistPre_check :
    (checkPostDeclPreState concreteSoleEnlistPre ⟨0⟩ &&
      (match concreteSoleEnlistPre.afterRandom with | .none => true | _ => false) &&
      (concreteSoleEnlistPre.waitingTriggers.size == 1) &&
      (concreteSoleEnlistPre.nextTriggerStackingPlayer? == some ⟨0⟩)) = true := by
  decide +kernel

private theorem concreteSoleEnlistPre_wt_size :
    concreteSoleEnlistPre.waitingTriggers.size = 1 :=
  Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp concreteSoleEnlistPre_check).1).2

private def concreteSoleEnlistWt : WaitingTrigger :=
  concreteSoleEnlistPre.waitingTriggers[0]'(by rw [concreteSoleEnlistPre_wt_size]; omega)

private theorem concreteSoleEnlistPre_wt_eq :
    concreteSoleEnlistPre.waitingTriggers = #[concreteSoleEnlistWt] := by
  apply Array.ext
  · simp [concreteSoleEnlistPre_wt_size]
  · intro i hi1 hi2
    have hi0 : i = 0 := by rw [concreteSoleEnlistPre_wt_size] at hi1; omega
    subst hi0; rfl

private theorem concreteSoleEnlist_isSoleWt :
    IsSoleEnlistReflexiveTrigger concreteSoleEnlistPre ⟨0⟩ concreteSoleEnlistWt := by
  have hcheck :
      ((concreteSoleEnlistWt.controller == ⟨0⟩) &&
        concreteSoleEnlistWt.checked &&
        isEnlistReflexiveAbility concreteSoleEnlistWt.ability &&
        concreteSoleEnlistWt.abilityEffect.isNone &&
        concreteSoleEnlistWt.queueId?.isSome) = true := by
    decide +kernel
  rcases Bool.and_eq_true _ _ |>.mp hcheck with ⟨hcheck, hq⟩
  rcases Bool.and_eq_true _ _ |>.mp hcheck with ⟨hcheck, heff⟩
  rcases Bool.and_eq_true _ _ |>.mp hcheck with ⟨hcheck, hab⟩
  rcases Bool.and_eq_true _ _ |>.mp hcheck with ⟨hctrl, hchk⟩
  refine ⟨concreteSoleEnlistPre_wt_eq, ?_, hchk, eq_enlistReflexiveAbility _ hab, eq_option_none _ heff, hq⟩
  cases hc : concreteSoleEnlistWt.controller with
  | mk idx => rw [hc] at hctrl; exact congrArg PlayerId.mk (Nat.eq_of_beq_eq_true hctrl)

private def concreteEnlistS0 : Game := trampolineEntryState concreteSoleEnlistPre
private def concreteEnlistS1 : Game := (concreteEnlistS0.stepTrampolineOnceWith idDrain).1
private def concreteEnlistS2 : Game := { sbaCheckedNoopState (scopedTaskState concreteEnlistS1) with taskInsertBase := concreteEnlistS1.taskInsertBase }
private def concreteEnlistS3 : Game :=
  let sc := scopedTaskState concreteEnlistS2
  let gPut := ((sc.change (.waitingTriggers #[])).putWaitingTrigger concreteSoleEnlistWt concreteSoleEnlistWt.pattern).promptTriggerTargetsIfNeeded
  let p' := gPut.priorityInstead (sc.priorityInstead ⟨0⟩)
  { gPut.chainTask (.driver (.receivePriority p' .stackingTriggers)) with taskInsertBase := concreteEnlistS2.taskInsertBase }
private def concreteEnlistS4 : Game :=
  { (scopedTaskState concreteEnlistS3).chainTask (.driver (.receivePriority ((scopedTaskState concreteEnlistS3).priorityInstead ⟨0⟩) .full)) with
    taskInsertBase := concreteEnlistS3.taskInsertBase }
private def concreteEnlistS5 : Game := (concreteEnlistS4.stepTrampolineOnceWith idDrain).1
private def concreteEnlistS6 : Game := { sbaCheckedNoopState (scopedTaskState concreteEnlistS5) with taskInsertBase := concreteEnlistS5.taskInsertBase }
private def concreteEnlistS7 : Game :=
  { (scopedTaskState concreteEnlistS6).changes #[.priority ((scopedTaskState concreteEnlistS6).priorityInstead ⟨0⟩), .consecutivePasses 0] with
    taskInsertBase := concreteEnlistS6.taskInsertBase }

private theorem concreteEnlist_s0_step : concreteEnlistS0.stepTrampolineOnceWith idDrain = (concreteEnlistS1, false) :=
  Prod.ext rfl (by decide +kernel)

private theorem concreteEnlist_s1_bundle : SbaFixpointStepResult concreteEnlistS1 :=
  sbaFixpointStep_bundle concreteEnlistS1 (by decide +kernel)

private theorem concreteEnlist_s1_sba :
    (scopedTaskState concreteEnlistS1).runSingleSbaPass = (sbaCheckedNoopState (scopedTaskState concreteEnlistS1), false) :=
  concreteEnlist_s1_bundle.1

private theorem concreteEnlist_s1_step : concreteEnlistS1.stepTrampolineOnceWith idDrain = (concreteEnlistS2, false) :=
  concreteEnlist_s1_bundle.2.1

private theorem concreteEnlist_s2_noPutTrig :
    NoPutOnStackBatchTriggers (scopedTaskState concreteEnlistS2) concreteSoleEnlistWt := by
  unfold NoPutOnStackBatchTriggers
  exact eq_array_empty _ (by decide +kernel)

private theorem scopedTaskState_waitingTriggers (s : Game) :
    (scopedTaskState s).waitingTriggers = s.waitingTriggers := rfl

private theorem stepTrampolineOnceWith_full_waitingTriggers (s : Game) (p : PlayerId)
    (hover : s.over = false)
    (hpend : s.pending = .none)
    (hrand : s.afterRandom = .none)
    (hcont : s.HasNoActiveContinuations)
    (hprop : s.proposedSpell = none)
    (hstk : s.stack = #[])
    (htib : s.taskInsertBase = none)
    (hstop : s.activeStopDepth < s.tasks.size)
    (hback : s.tasks.back? = some (.driver (.receivePriority p .full)))
    (hnoInterp : ∀ t ∈ s.tasks, ∀ st, t ≠ .interp st)
    (hnoDep :
      (let s1 := if s.continuations.isEmpty then s else s.change .popContinuationFrame
       let sc := scopedTaskState s1
       let p1 := sc.priorityInstead (sc.priorityInstead p)
       let gStep := (sc.chainTask (.sbaFixpoint {})).chainTask (.driver (.receivePriority p1 .afterSba))
       gStep.players.all (!·.leftTheGame)) = true) :
    (s.stepTrampolineOnceWith idDrain).1.waitingTriggers = s.waitingTriggers := by
  have hpopEq : s.popEmptyTopContinuationFrames =
      if s.continuations.isEmpty then s else s.change .popContinuationFrame := by
    rcases hcont with hEmpty | hSingle
    · rw [hEmpty]; simp only [Array.isEmpty_empty, ↓reduceIte]
      exact popEmptyTopContinuationFrames_empty_aux s hEmpty
    · rw [hSingle]
      have hne : (#[({} : ContinuationFrame)] : Array ContinuationFrame).isEmpty = false := rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      unfold popEmptyTopContinuationFrames
      dsimp only
      have hfiltZero : ∀ (q : TaskFrame → Bool), (∀ t ∈ s.tasks, q t = false) → (s.tasks.filter q).size = 0 := by
        intro q hq
        cases hsz : (s.tasks.filter q).size with
        | zero => rfl
        | succ n =>
          have hmem : (s.tasks.filter q)[0]'(by rw [hsz]; omega) ∈ s.tasks.filter q := Array.getElem_mem ..
          have hm := Array.mem_filter.mp hmem
          have hf := hq _ hm.1
          rw [hf] at hm; exact absurd hm.2 Bool.false_ne_true
      rw [hfiltZero _ (fun t ht => by
        cases t with
        | interp st => exact absurd rfl (hnoInterp _ ht st)
        | _ => rfl), hSingle]
      rw [Array.size_singleton]
      unfold popEmptyTopContinuationFramesAux
      have hbackCf : (#[({} : ContinuationFrame)].back? == some {}) = true := by decide +kernel
      simp only [hSingle, Array.size_singleton, hbackCf, Nat.zero_lt_one, decide_true, Bool.and_true, ↓reduceIte]
      unfold popEmptyTopContinuationFramesAux
      rfl
  let s1 := if s.continuations.isEmpty then s else s.change .popContinuationFrame
  have hs1Pop : s.popEmptyTopContinuationFrames = s1 := hpopEq
  have hs1Wt : s1.waitingTriggers = s.waitingTriggers := by dsimp only [s1]; split <;> rfl
  have hs1Cont : s1.continuations = #[] := by
    rcases hcont with hEmpty | hSingle
    · dsimp only [s1]; simp [hEmpty]
    · dsimp only [s1]
      have hne : s.continuations.isEmpty = false := by rw [hSingle]; rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      change s.continuations.pop = #[]; rw [hSingle]; rfl
  have hs1Over : s1.over = false := by
    unfold Game.over at hover ⊢
    have hres : s1.result = s.result := by dsimp only [s1]; split <;> rfl
    rw [hres]; exact hover
  have hs1Pend : s1.pending = .none := by
    have hp : s1.pending = s.pending := by dsimp only [s1]; split <;> rfl
    rw [hp]; exact hpend
  have hs1Rand : s1.afterRandom = .none := by
    unfold afterRandom topFrame; rw [hs1Cont]; rfl
  have hs1Prop : s1.proposedSpell = none := by
    have hp : s1.proposedSpell = s.proposedSpell := by dsimp only [s1]; split <;> rfl
    rw [hp]; exact hprop
  have hs1Tib : (s1.change .popTask).taskInsertBase = none := by
    have ht1 : s1.taskInsertBase = none := by dsimp only [s1]; split <;> exact htib
    change s1.taskInsertBase.map _ = none; rw [ht1]; rfl
  let sc := scopedTaskState s1
  have hnoDep' : ((sc.chainTask (.sbaFixpoint {})).chainTask (.driver (.receivePriority (sc.priorityInstead (sc.priorityInstead p)) .afterSba))).players.all (!·.leftTheGame) = true := hnoDep
  have hscOver : sc.over = false := hs1Over
  have hscPend : sc.pending = .none := hs1Pend
  have hscRand : sc.afterRandom = .none := hs1Rand
  have hscCont : sc.continuations = #[] := hs1Cont
  have hscProp : sc.proposedSpell = none := hs1Prop
  have hscNoCast : sc.pendingMayCastFromExile = none := by
    unfold pendingMayCastFromExile topFrame; rw [hscCont]; rfl
  have hscNoCopies : sc.pendingFreeCopies = none := by
    unfold pendingFreeCopies topFrame; rw [hscCont]; rfl
  have hscStk : sc.stack = #[] := by
    have h1 : sc.stack = s.stack := by dsimp only [sc, scopedTaskState, s1]; split <;> rfl
    rw [h1]; exact hstk
  have hscTnt : sc.triggerNeedingTargets = none := by
    unfold triggerNeedingTargets; rw [hscStk]; rfl
  have hscPrompt : sc.promptTriggerTargetsIfNeeded = sc := by
    unfold promptTriggerTargetsIfNeeded; rw [hscStk]
    change promptTriggerTargetsLoop 1 sc = sc
    unfold promptTriggerTargetsLoop; dsimp only; rw [hscTnt]
  have hscComplete : sc.completeActiveResolutions = sc := by
    unfold completeActiveResolutions
    split
    · rfl
    · simp only [hscCont, hscOver, Bool.false_eq_true, ↓reduceIte]
      exact hscPrompt
  have hstepRp : sc.stepReceivePriority p .full =
      (sc.chainTask (.sbaFixpoint {})).chainTask (.driver (.receivePriority (sc.priorityInstead (sc.priorityInstead p)) .afterSba)) := by
    unfold stepReceivePriority
    simp only [hscOver, Bool.false_eq_true, ↓reduceIte, hscPend, hscRand,
      show (Pending.none != Pending.none) = false from rfl,
      show (AfterRandom.none != AfterRandom.none) = false from rfl, Bool.or_self,
      hscProp, Option.isNone_none, hscNoCast, hscNoCopies, Option.isSome_none, Bool.and_false,
      hscComplete, hscCont, Array.isEmpty_empty, Bool.not_true, hscTnt]
  have hchainWt : ∀ (g : Game) (t : TaskFrame), (g.chainTask t).waitingTriggers = g.waitingTriggers := by
    intro g t; unfold chainTask; dsimp only; split <;> split <;> rfl
  have hle : ¬(s.tasks.size ≤ s.activeStopDepth) := by omega
  have hpne : (s.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (s.afterRandom != .none) = false := by rw [hrand]; rfl
  have hdep : ({ (sc.chainTask (.sbaFixpoint {})).chainTask (.driver (.receivePriority (sc.priorityInstead (sc.priorityInstead p)) .afterSba)) with
      taskInsertBase := none } : Game).players.foldl (fun acc pl =>
      if pl.leftTheGame && !(s.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
        acc.push pl.id
      else acc) #[] = #[] := by
    apply array_foldl_const
    intro pl hpl
    rcases Array.mem_iff_getElem.mp hpl with ⟨i, hi, rfl⟩
    have hnl := Array.all_eq_true.mp hnoDep' i hi
    simp only [Bool.not_eq_true'] at hnl; simp [hnl]
  unfold stepTrampolineOnceWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and, Bool.false_or,
    hle, decide_false, hback]
  rw [hs1Pop]
  simp only [withFreshTaskScope, stepTaskFrameWith, hs1Tib, Option.map_none,
    show ({ s1.change .popTask with taskInsertBase := some (s1.change .popTask).tasks.size } : Game).stepReceivePriority p .full = (sc.chainTask (.sbaFixpoint {})).chainTask (.driver (.receivePriority (sc.priorityInstead (sc.priorityInstead p)) .afterSba)) from hstepRp]
  rw [hdep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  rw [hchainWt, hchainWt, scopedTaskState_waitingTriggers, hs1Wt]

private theorem concreteSoleEnlistCommitStart_check :
    checkCleanCommitStart concreteSoleEnlistCommitStart = true := by
  decide +kernel

private theorem concreteSoleEnlistPre_hasNoActiveCont :
    concreteSoleEnlistPre.HasNoActiveContinuations := by
  have hs := cleanCommitStart_props concreteSoleEnlistCommitStart concreteSoleEnlistCommitStart_check
  have h := commitDeclaredAttackersWith_nonempty_ok_derives_preDrain
    concreteSoleEnlistCommitStart idDrain ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] #[(⟨1⟩, ⟨2⟩)]
    concreteSoleEnlistPre
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 (Or.inr rfl) hs.2.2.2.2.1 hs.2.2.2.2.2.1
    hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1
    hs.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2
    rfl concreteSoleEnlistPre_eq
  rcases h with ⟨gPre, hEq, _, _, _, _, _, _, _, _, _, hContPre, _⟩
  change concreteSoleEnlistPre = gPre at hEq
  rw [hEq]; exact hContPre

private theorem concreteEnlist_s2_bundle :
    AfterSbaSingletonStepResult concreteEnlistS2 ⟨0⟩ concreteSoleEnlistWt := by
  have hsole := concreteSoleEnlist_isSoleWt
  have hsame : waitingTriggerSame concreteSoleEnlistWt concreteSoleEnlistWt = true :=
    waitingTriggerSame_self_of_queueId concreteSoleEnlistWt hsole.2.2.2.2.2
  have hwt2 : (scopedTaskState concreteEnlistS2).waitingTriggers = #[concreteSoleEnlistWt] := by
    have hnoopEq : sbaCheckedNoopState (scopedTaskState concreteEnlistS1) =
        { (scopedTaskState concreteEnlistS1).change .sbaChecked with
          currentBatch := none, openBatch := {}, openBatchSuppressInteractive := false } := by
      unfold sbaCheckedNoopState; dsimp only; split
      · rfl
      · exact flushPendingPfeCheck_empty _ (by rw [change_sbaChecked_eq_pushEvent]; exact eq_array_empty _ (by decide +kernel)) _
    have hwtSc2 : (scopedTaskState concreteEnlistS2).waitingTriggers = concreteEnlistS2.waitingTriggers :=
      scopedTaskState_waitingTriggers concreteEnlistS2
    have hwt21 : concreteEnlistS2.waitingTriggers = (scopedTaskState concreteEnlistS1).waitingTriggers := by
      change (sbaCheckedNoopState (scopedTaskState concreteEnlistS1)).waitingTriggers = _
      rw [hnoopEq, change_sbaChecked_eq_pushEvent]; rfl
    have hwt10 : (scopedTaskState concreteEnlistS1).waitingTriggers = concreteSoleEnlistPre.waitingTriggers := by
      rw [scopedTaskState_waitingTriggers]
      rcases Bool.and_eq_true _ _ |>.mp concreteSoleEnlistPre_check with ⟨hchk, _⟩
      rcases Bool.and_eq_true _ _ |>.mp hchk with ⟨hchk, _⟩
      rcases Bool.and_eq_true _ _ |>.mp hchk with ⟨hpost, hrand⟩
      have hp := postDeclPreState_props concreteSoleEnlistPre ⟨0⟩ hpost
      have hts0 : concreteEnlistS0.tasks = #[.driver (.receivePriority ⟨0⟩ .full)] := hp.2.2.2.2.2.2.2.2.2.2
      have hback0 : concreteEnlistS0.tasks.back? = some (.driver (.receivePriority ⟨0⟩ .full)) := by
        rw [hts0]; rfl
      have hstop0 : concreteEnlistS0.activeStopDepth < concreteEnlistS0.tasks.size := by
        have hsd : concreteEnlistS0.taskStopDepths = #[0] := by
          unfold concreteEnlistS0 trampolineEntryState pushStopDepth activeStopDepth
          rw [hp.2.2.2.2.2.2.2.2.2.1]; rfl
        unfold activeStopDepth; rw [hsd, hts0]; decide
      exact stepTrampolineOnceWith_full_waitingTriggers concreteEnlistS0 ⟨0⟩
        hp.1 hp.2.1 (eq_afterRandom_none _ hrand) concreteSoleEnlistPre_hasNoActiveCont
        hp.2.2.2.2.1 hp.2.2.2.1 rfl hstop0 hback0
        (by rw [hts0]; intro t ht st heq; simp at ht; rw [ht] at heq; cases heq)
        (by decide +kernel)
    rw [hwtSc2, hwt21, hwt10, concreteSoleEnlistPre_wt_eq]
  have hmine2 : (scopedTaskState concreteEnlistS2).waitingTriggersOf ⟨0⟩ = #[concreteSoleEnlistWt] := by
    unfold waitingTriggersOf currentTriggerBatch waitingTriggersPart
    rw [hwt2]
    have hctrl : concreteSoleEnlistWt.controller = ⟨0⟩ := hsole.2.1
    have his : concreteSoleEnlistWt.pattern.isAnotherAbilityTriggering = false := by decide +kernel
    simp [hctrl, his, show ((⟨0⟩ : PlayerId) == ⟨0⟩) = true from rfl]
  exact afterSbaSingletonStep_bundle concreteEnlistS2 ⟨0⟩ ⟨0⟩ concreteSoleEnlistWt
    (by decide +kernel) hwt2 hmine2 hsame

private theorem concreteEnlist_s2_qst :
    (scopedTaskState concreteEnlistS2).queueStateTriggers = scopedTaskState concreteEnlistS2 :=
  concreteEnlist_s2_bundle.1

private theorem concreteEnlist_s2_step :
    concreteEnlistS2.stepTrampolineOnceWith idDrain = (concreteEnlistS3, false) :=
  concreteEnlist_s2_bundle.2.1

private theorem concreteEnlist_s3_bundle : StackingTriggersEmptyStepResult concreteEnlistS3 ⟨0⟩ :=
  stackingTriggersEmptyStep_bundle concreteEnlistS3 ⟨0⟩ (by decide +kernel)

private theorem concreteEnlist_s3_qst :
    (scopedTaskState concreteEnlistS3).queueStateTriggers = scopedTaskState concreteEnlistS3 :=
  concreteEnlist_s3_bundle.1

private theorem concreteEnlist_s3_step : concreteEnlistS3.stepTrampolineOnceWith idDrain = (concreteEnlistS4, false) :=
  concreteEnlist_s3_bundle.2.1

private theorem concreteEnlist_s4_step : concreteEnlistS4.stepTrampolineOnceWith idDrain = (concreteEnlistS5, false) :=
  Prod.ext rfl (by decide +kernel)

private theorem concreteEnlist_s5_bundle : SbaFixpointStepResult concreteEnlistS5 :=
  sbaFixpointStep_bundle concreteEnlistS5 (by decide +kernel)

private theorem concreteEnlist_s5_sba :
    (scopedTaskState concreteEnlistS5).runSingleSbaPass = (sbaCheckedNoopState (scopedTaskState concreteEnlistS5), false) :=
  concreteEnlist_s5_bundle.1

private theorem concreteEnlist_s5_step : concreteEnlistS5.stepTrampolineOnceWith idDrain = (concreteEnlistS6, false) :=
  concreteEnlist_s5_bundle.2.1

private theorem concreteEnlist_s6_bundle : AfterSbaEmptyStepResult concreteEnlistS6 ⟨0⟩ :=
  afterSbaEmptyStep_bundle concreteEnlistS6 ⟨0⟩ (by decide +kernel)

private theorem concreteEnlist_s6_qst :
    (scopedTaskState concreteEnlistS6).queueStateTriggers = scopedTaskState concreteEnlistS6 :=
  concreteEnlist_s6_bundle.1

private theorem concreteEnlist_s6_step : concreteEnlistS6.stepTrampolineOnceWith idDrain = (concreteEnlistS7, false) :=
  concreteEnlist_s6_bundle.2.1

private theorem concreteEnlist_s7_bundle : IdleStepResult concreteEnlistS7 :=
  idleStep_bundle concreteEnlistS7 (by decide +kernel)

private theorem concreteEnlist_s7_step : concreteEnlistS7.stepTrampolineOnceWith idDrain = (concreteEnlistS7, true) :=
  concreteEnlist_s7_bundle.1

private theorem concreteEnlist_s0_back :
    concreteEnlistS0.tasks.back? = some (.driver (.receivePriority ⟨0⟩ .full)) := by
  have hpost := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp concreteSoleEnlistPre_check).1).1).1
  have hp := postDeclPreState_props concreteSoleEnlistPre ⟨0⟩ hpost
  change concreteSoleEnlistPre.tasks.back? = _
  rw [hp.2.2.2.2.2.2.2.2.2.2]
  rfl

private theorem concreteEnlist_s4_back :
    concreteEnlistS4.tasks.back? = some (.driver (.receivePriority ⟨0⟩ .full)) :=
  eq_taskBack_receivePriority _ ⟨0⟩ .full (by decide +kernel)

private theorem concreteEnlist_noSba :
    DrainHasNoSba concreteEnlistS0 8 := by
  intro k st hk hAt hback
  have h1 : trampolineStateAt concreteEnlistS0 1 = some concreteEnlistS1 := trampolineStateAt_step_succ rfl concreteEnlist_s0_step
  have h2 : trampolineStateAt concreteEnlistS0 2 = some concreteEnlistS2 := trampolineStateAt_step_succ h1 concreteEnlist_s1_step
  have h3 : trampolineStateAt concreteEnlistS0 3 = some concreteEnlistS3 := trampolineStateAt_step_succ h2 concreteEnlist_s2_step
  have h4 : trampolineStateAt concreteEnlistS0 4 = some concreteEnlistS4 := trampolineStateAt_step_succ h3 concreteEnlist_s3_step
  have h5 : trampolineStateAt concreteEnlistS0 5 = some concreteEnlistS5 := trampolineStateAt_step_succ h4 concreteEnlist_s4_step
  have h6 : trampolineStateAt concreteEnlistS0 6 = some concreteEnlistS6 := trampolineStateAt_step_succ h5 concreteEnlist_s5_step
  have h7 : trampolineStateAt concreteEnlistS0 7 = some concreteEnlistS7 := trampolineStateAt_step_succ h6 concreteEnlist_s6_step
  match k with
  | 0 =>
    have hst : st = concreteEnlistS0 := (Option.some.inj hAt).symm; subst hst
    rw [concreteEnlist_s0_back] at hback; cases hback
  | 1 =>
    have hst : st = concreteEnlistS1 := (Option.some.inj (h1.symm.trans hAt)).symm; subst hst
    exact concreteEnlist_s1_sba
  | 2 =>
    have hst : st = concreteEnlistS2 := (Option.some.inj (h2.symm.trans hAt)).symm; subst hst
    rw [concreteEnlist_s2_bundle.2.2] at hback; cases hback
  | 3 =>
    have hst : st = concreteEnlistS3 := (Option.some.inj (h3.symm.trans hAt)).symm; subst hst
    rw [concreteEnlist_s3_bundle.2.2] at hback; cases hback
  | 4 =>
    have hst : st = concreteEnlistS4 := (Option.some.inj (h4.symm.trans hAt)).symm; subst hst
    rw [concreteEnlist_s4_back] at hback; cases hback
  | 5 =>
    have hst : st = concreteEnlistS5 := (Option.some.inj (h5.symm.trans hAt)).symm; subst hst
    exact concreteEnlist_s5_sba
  | 6 =>
    have hst : st = concreteEnlistS6 := (Option.some.inj (h6.symm.trans hAt)).symm; subst hst
    rw [concreteEnlist_s6_bundle.2.2] at hback; cases hback
  | 7 =>
    have hst : st = concreteEnlistS7 := (Option.some.inj (h7.symm.trans hAt)).symm; subst hst
    rw [concreteEnlist_s7_bundle.2] at hback; cases hback
  | _ + 8 => omega

private theorem concreteEnlist_noStateTrig :
    DrainHasNoStateTriggers concreteEnlistS0 8 := by
  intro k st hk hAt hback
  have h1 : trampolineStateAt concreteEnlistS0 1 = some concreteEnlistS1 := trampolineStateAt_step_succ rfl concreteEnlist_s0_step
  have h2 : trampolineStateAt concreteEnlistS0 2 = some concreteEnlistS2 := trampolineStateAt_step_succ h1 concreteEnlist_s1_step
  have h3 : trampolineStateAt concreteEnlistS0 3 = some concreteEnlistS3 := trampolineStateAt_step_succ h2 concreteEnlist_s2_step
  have h4 : trampolineStateAt concreteEnlistS0 4 = some concreteEnlistS4 := trampolineStateAt_step_succ h3 concreteEnlist_s3_step
  have h5 : trampolineStateAt concreteEnlistS0 5 = some concreteEnlistS5 := trampolineStateAt_step_succ h4 concreteEnlist_s4_step
  have h6 : trampolineStateAt concreteEnlistS0 6 = some concreteEnlistS6 := trampolineStateAt_step_succ h5 concreteEnlist_s5_step
  have h7 : trampolineStateAt concreteEnlistS0 7 = some concreteEnlistS7 := trampolineStateAt_step_succ h6 concreteEnlist_s6_step
  match k with
  | 0 =>
    have hst : st = concreteEnlistS0 := (Option.some.inj hAt).symm; subst hst
    rcases hback with ⟨p, stage, hst' | hst', hb⟩ <;> subst hst' <;> (rw [concreteEnlist_s0_back] at hb; cases hb)
  | 1 =>
    have hst : st = concreteEnlistS1 := (Option.some.inj (h1.symm.trans hAt)).symm; subst hst
    rcases hback with ⟨p, stage, _, hb⟩; rw [concreteEnlist_s1_bundle.2.2] at hb; cases hb
  | 2 =>
    have hst : st = concreteEnlistS2 := (Option.some.inj (h2.symm.trans hAt)).symm; subst hst
    exact concreteEnlist_s2_qst
  | 3 =>
    have hst : st = concreteEnlistS3 := (Option.some.inj (h3.symm.trans hAt)).symm; subst hst
    exact concreteEnlist_s3_qst
  | 4 =>
    have hst : st = concreteEnlistS4 := (Option.some.inj (h4.symm.trans hAt)).symm; subst hst
    rcases hback with ⟨p, stage, hst' | hst', hb⟩ <;> subst hst' <;> (rw [concreteEnlist_s4_back] at hb; cases hb)
  | 5 =>
    have hst : st = concreteEnlistS5 := (Option.some.inj (h5.symm.trans hAt)).symm; subst hst
    rcases hback with ⟨p, stage, _, hb⟩; rw [concreteEnlist_s5_bundle.2.2] at hb; cases hb
  | 6 =>
    have hst : st = concreteEnlistS6 := (Option.some.inj (h6.symm.trans hAt)).symm; subst hst
    exact concreteEnlist_s6_qst
  | 7 =>
    have hst : st = concreteEnlistS7 := (Option.some.inj (h7.symm.trans hAt)).symm; subst hst
    rcases hback with ⟨p, stage, _, hb⟩; rw [concreteEnlist_s7_bundle.2] at hb; cases hb
  | _ + 8 => omega

private theorem concreteEnlist_loop24 :
    concreteEnlistS0.runTrampolineLoopFuelWith idDrain 24 = (concreteEnlistS7, true) := by
  unfold runTrampolineLoopFuelWith; rw [concreteEnlist_s0_step]; dsimp only
  unfold runTrampolineLoopFuelWith; rw [concreteEnlist_s1_step]; dsimp only
  unfold runTrampolineLoopFuelWith; rw [concreteEnlist_s2_step]; dsimp only
  unfold runTrampolineLoopFuelWith; rw [concreteEnlist_s3_step]; dsimp only
  unfold runTrampolineLoopFuelWith; rw [concreteEnlist_s4_step]; dsimp only
  unfold runTrampolineLoopFuelWith; rw [concreteEnlist_s5_step]; dsimp only
  unfold runTrampolineLoopFuelWith; rw [concreteEnlist_s6_step]; dsimp only
  unfold runTrampolineLoopFuelWith; rw [concreteEnlist_s7_step]; rfl

private theorem concreteSoleEnlistHelper_isSome :
    (concreteSoleEnlistPromptGame.findObject? ⟨2⟩).isSome = true := by
  decide +kernel

private def concreteSoleEnlistHelperObj : GameObject :=
  (concreteSoleEnlistPromptGame.findObject? ⟨2⟩).get concreteSoleEnlistHelper_isSome

theorem concrete_soleEnlist_declareAttackers_noSkip (stepDrain : TrampolineDrain) :
    ∃ (gPrompt gOut : Game) (spec : ObjectChoiceSpec),
      concreteSoleEnlistStartGame.declareAttackers ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) = Except.ok gPrompt ∧
      gPrompt.pending = .resolutionChoice ⟨0⟩ (.chooseObjects spec) ∧
      gPrompt.answerChooseObjects ⟨0⟩ none spec (.objects #[⟨2⟩]) = Except.ok gOut ∧
      gOut.over = false ∧
      let g2 := gOut.recordStepEnded .declareAttackers
      gOut.stepTurnMachineWith stepDrain .advanceStep =
        if g2.over then g2
        else g2.chainTask (.driver (.turnStep (.beginStepCont .declareBlockers))) := by
  let gOut : Game := concreteEnlistS7.finishRunUntilIdleOrPromptWith idDrain concreteSoleEnlistPre.taskInsertBase concreteSoleEnlistPre.tasks
  have hsole := concreteSoleEnlist_isSoleWt
  have hAt2 : trampolineStateAt concreteEnlistS0 2 = some concreteEnlistS2 :=
    trampolineStateAt_step_succ (trampolineStateAt_step_succ rfl concreteEnlist_s0_step) concreteEnlist_s1_step
  rcases Bool.and_eq_true _ _ |>.mp concreteSoleEnlistPre_check with ⟨hchkPre, hnextPre⟩
  have hpostPre := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hchkPre).1).1
  have hpPre := postDeclPreState_props concreteSoleEnlistPre ⟨0⟩ hpostPre
  have hnextEq : concreteSoleEnlistPre.nextTriggerStackingPlayer? = some concreteSoleEnlistWt.controller := by
    rw [hsole.2.1]
    cases hn : concreteSoleEnlistPre.nextTriggerStackingPlayer? with
    | none => rw [hn] at hnextPre; cases hnextPre
    | some r =>
      rw [hn] at hnextPre
      cases r with
      | mk idx => exact congrArg (fun k => some (PlayerId.mk k)) (Nat.eq_of_beq_eq_true hnextPre)
  have htrEq : trampolineDrain concreteSoleEnlistPre 0 = (concreteSoleEnlistPre.runUntilIdleOrPromptFuelWith idDrain 0 24).1 :=
    trampolineDrain_enlistReflexive_sole_eq_fuelDrain concreteSoleEnlistPre ⟨0⟩ concreteSoleEnlistWt
      hpPre.1 hpPre.2.1 hpPre.2.2.1 hpPre.2.2.2.1
      concreteSoleEnlistPre_hasNoActiveCont
      hpPre.2.2.2.2.1 hpPre.2.2.2.2.2.1 hpPre.2.2.2.2.2.2.1 hpPre.2.2.2.2.2.2.2.1
      hpPre.2.2.2.2.2.2.2.2.1 hpPre.2.2.2.2.2.2.2.2.2.1 hpPre.2.2.2.2.2.2.2.2.2.2
      hsole.1 hnextEq
      (waitingTriggerSame_self_of_queueId concreteSoleEnlistWt hsole.2.2.2.2.2)
      hsole.2.2.1 hsole.2.2.2.2.1 hsole.2.2.2.1
      (fun st hAt => by
        have hst : st = concreteEnlistS2 := (Option.some.inj (hAt2.symm.trans hAt)).symm; subst hst
        exact concreteEnlist_s2_noPutTrig)
      concreteEnlist_noSba concreteEnlist_noStateTrig
  let enlObj : GameObject := concreteSoleEnlistHelperObj
  have henlFind : concreteSoleEnlistPromptGame.findObject? ⟨2⟩ = some enlObj :=
    (Option.some_get concreteSoleEnlistHelper_isSome).symm
  have henlCheck : (enlObj.isOnBattlefield && !enlObj.status.tapped) = true := by decide +kernel
  have henlBf : enlObj.isOnBattlefield = true := (Bool.and_eq_true _ _ |>.mp henlCheck).1
  have henlTap : enlObj.status.tapped = false := bool_not_eq_true (Bool.and_eq_true _ _ |>.mp henlCheck).2
  have hokAns : concreteSoleEnlistPromptGame.answerChooseObjects ⟨0⟩ none concreteSoleEnlistSpec (.objects #[⟨2⟩]) =
      Except.ok gOut := by
    rw [answerChooseObjects_enlistCreature_final_pick concreteSoleEnlistPromptGame ⟨0⟩ none concreteSoleEnlistSpec
      ⟨1⟩ #[] #[] ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] ⟨2⟩ enlObj
      rfl rfl rfl rfl rfl rfl rfl rfl (by decide +kernel) henlFind henlBf henlTap (Or.inl rfl)]
    have hpush : (#[] : Array (ObjectId × ObjectId)).push (⟨1⟩, ⟨2⟩) = #[(⟨1⟩, ⟨2⟩)] := rfl
    rw [hpush]
    have hcommit := commitDeclaredAttackersWith_eq_of_preDrain concreteSoleEnlistCommitStart trampolineDrain
      ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] #[(⟨1⟩, ⟨2⟩)] concreteSoleEnlistPre concreteSoleEnlistPre_eq
      hpPre.2.1
    change concreteSoleEnlistCommitStart.commitDeclaredAttackersWith trampolineDrain ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] #[(⟨1⟩, ⟨2⟩)] = _
    rw [hcommit, htrEq]
    unfold runUntilIdleOrPromptFuelWith
    change Except.ok (let (g, _) := concreteEnlistS0.runTrampolineLoopFuelWith idDrain 24; g.finishRunUntilIdleOrPromptWith idDrain concreteSoleEnlistPre.taskInsertBase concreteSoleEnlistPre.tasks) = _
    rw [concreteEnlist_loop24]
  have hclean := gOutClean_props gOut (by decide +kernel)
  have hover : gOut.over = false := hclean.1
  have hmana : gOut.players.any (fun pl => gOut.stillInGame pl.id && !pl.manaPool.isEmpty) = false := hclean.2
  have hpromptStart := cleanCommitStart_props concreteSoleEnlistPromptGame (by decide +kernel)
  have hpromptExtra :
      ((concreteSoleEnlistPromptGame.step == .declareAttackers) &&
        concreteSoleEnlistPromptGame.pendingExtraSteps.isEmpty &&
        (concreteSoleEnlistPromptGame.apnapPlayers.size == 2 &&
          (match concreteSoleEnlistPromptGame.apnapPlayers[0]? with | some r => r == ⟨0⟩ | none => false))) = true := by
    decide +kernel
  rcases Bool.and_eq_true _ _ |>.mp hpromptExtra with ⟨hpe1, hapPrompt⟩
  rcases Bool.and_eq_true _ _ |>.mp hpe1 with ⟨hstepPrompt, hextraPrompt⟩
  have hstepEq : concreteSoleEnlistPromptGame.step = .declareAttackers := by
    cases hs : concreteSoleEnlistPromptGame.step <;> rw [hs] at hstepPrompt <;> first | rfl | cases hstepPrompt
  have hapnap : ⟨0⟩ ∈ concreteSoleEnlistPromptGame.apnapPlayers := by
    rcases Bool.and_eq_true _ _ |>.mp hapPrompt with ⟨hsz, h0⟩
    have hsz2 : concreteSoleEnlistPromptGame.apnapPlayers.size = 2 := Nat.eq_of_beq_eq_true hsz
    have hlt : 0 < concreteSoleEnlistPromptGame.apnapPlayers.size := by omega
    have hg0 : concreteSoleEnlistPromptGame.apnapPlayers[0]? = some (concreteSoleEnlistPromptGame.apnapPlayers[0]'hlt) :=
      Array.getElem?_eq_getElem hlt
    rw [hg0] at h0
    refine Array.mem_iff_getElem.mpr ⟨0, hlt, ?_⟩
    cases hr : concreteSoleEnlistPromptGame.apnapPlayers[0]'hlt with
    | mk idx => rw [hr] at h0; exact congrArg PlayerId.mk (Nat.eq_of_beq_eq_true h0)
  have hnoSkip := answerChooseObjects_enlistCreature_final_pick_soleEnlist_advanceStep_noSkip
    concreteSoleEnlistPromptGame stepDrain ⟨0⟩ none concreteSoleEnlistSpec
    ⟨1⟩ #[] ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] ⟨2⟩ enlObj gOut
    hpromptStart.1 hstepEq (eq_array_empty _ hextraPrompt)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide +kernel) henlFind henlBf henlTap (Or.inl rfl)
    hpromptStart.1 hpromptStart.2.1 hpromptStart.2.2.1 hpromptStart.2.2.2.1
    (Or.inr rfl)
    hpromptStart.2.2.2.2.1 hpromptStart.2.2.2.2.2.1 hpromptStart.2.2.2.2.2.2.1
    hpromptStart.2.2.2.2.2.2.2.1 hpromptStart.2.2.2.2.2.2.2.2.1
    hpromptStart.2.2.2.2.2.2.2.2.2.1 hpromptStart.2.2.2.2.2.2.2.2.2.2
    hapnap
    (fun gPre hPre => by
      change concreteSoleEnlistCommitStart.commitDeclaredAttackersPreDrain ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] #[(⟨1⟩, ⟨2⟩)] = Except.ok gPre at hPre
      rw [concreteSoleEnlistPre_eq] at hPre; injection hPre with h; subst h
      exact ⟨concreteSoleEnlistWt, concreteSoleEnlist_isSoleWt,
        fun st hAt => by
          have hst : st = concreteEnlistS2 := (Option.some.inj (hAt2.symm.trans hAt)).symm; subst hst
          exact concreteEnlist_s2_noPutTrig⟩)
    (fun gPre hPre => by
      change concreteSoleEnlistCommitStart.commitDeclaredAttackersPreDrain ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] #[(⟨1⟩, ⟨2⟩)] = Except.ok gPre at hPre
      rw [concreteSoleEnlistPre_eq] at hPre; injection hPre with h; subst h
      exact concreteEnlist_noSba)
    (fun gPre hPre => by
      change concreteSoleEnlistCommitStart.commitDeclaredAttackersPreDrain ⟨0⟩ #[⟨1⟩] (some ⟨1⟩) #[] #[] #[] #[(⟨1⟩, ⟨2⟩)] = Except.ok gPre at hPre
      rw [concreteSoleEnlistPre_eq] at hPre; injection hPre with h; subst h
      exact concreteEnlist_noStateTrig)
    hokAns hover hmana
  exact ⟨concreteSoleEnlistPromptGame, gOut, concreteSoleEnlistSpec,
    concreteSoleEnlist_declare_opens_prompt, rfl, hokAns, hover, hnoSkip⟩

end Game
end Mtg.Engine
