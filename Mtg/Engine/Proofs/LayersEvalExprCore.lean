import Mtg.Engine.Game.Layers.EvalExprCore

/-!
# EvalExprCore Tier-B Behavioral Contract Proofs (`Mtg.Engine.Proofs.LayersEvalExprCore`)

Non-precompiled Tier-B kernel-checked evaluation theorems for
`Mtg.Engine.Game.Layers.EvalExprCore` (aggregate counts, player metrics,
defending-player resolution, harness designations, Battle cry affected-creature
selection, and Rampage bonus evaluation), evicted from precompiled
`Mtg.Engine.GameCore` so expression proof elaboration runs in parallel off the
`GameCore` critical path.
-/

namespace Mtg.Engine
namespace EvalExpr

/-- CR 702.125a–b / CR 102.2–3: Evaluating `ValueExpr.playerMetric .opponentsCount .you`
without a look-back state override yields `Int.ofNat (g.livingOpponents env.controller).size`
when `env.controller` is still in the game, and `0` otherwise. -/
theorem evalValueWith_playerMetric_opponentsCount_you (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (hlb : env.lookBackState? = none) :
    evalValueWith ops g env (.playerMetric .opponentsCount .you) =
      if g.stillInGame env.controller then Int.ofNat (g.livingOpponents env.controller).size
      else 0 := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change (evalPlayerFuel ops g env .you 4095).foldl
      (fun acc p => acc + evalPlayerMetricSingleWith ops g env .opponentsCount p) 0 = _
  rw [evalPlayerFuel.eq_def]
  change (evalPlayerLeaf ops g env (boardState g env) .you).foldl
      (fun acc p => acc + evalPlayerMetricSingleWith ops g env .opponentsCount p) 0 = _
  have hst : boardState g env = g := by simp [boardState, hlb]
  rw [hst]
  unfold evalPlayerLeaf
  dsimp only
  cases hlive : g.stillInGame env.controller with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    rw [← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil, Int.zero_add]
    unfold evalPlayerMetricSingleWith
    simp [hst]

/-- CR 702.121a / CR 109.5: Evaluating `ValueExpr.playerMetric .opponentsAttackedThisCombat .you`
without a look-back state override yields `Int.ofNat (g.opponentsAttackedThisCombat env.controller)`
when `env.controller` is still in the game, and `0` otherwise, independently of `ops`. -/
theorem evalValueWith_playerMetric_opponentsAttackedThisCombat_you (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (hlb : env.lookBackState? = none) :
    evalValueWith ops g env (.playerMetric .opponentsAttackedThisCombat .you) =
      if g.stillInGame env.controller then Int.ofNat (g.opponentsAttackedThisCombat env.controller)
      else 0 := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change (evalPlayerFuel ops g env .you 4095).foldl
      (fun acc p => acc + evalPlayerMetricSingleWith ops g env .opponentsAttackedThisCombat p) 0 = _
  rw [evalPlayerFuel.eq_def]
  change (evalPlayerLeaf ops g env (boardState g env) .you).foldl
      (fun acc p => acc + evalPlayerMetricSingleWith ops g env .opponentsAttackedThisCombat p) 0 = _
  have hst : boardState g env = g := by simp [boardState, hlb]
  rw [hst]
  unfold evalPlayerLeaf
  dsimp only
  cases hlive : g.stillInGame env.controller with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    rw [← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil, Int.zero_add]
    unfold evalPlayerMetricSingleWith
    simp [hst]

/-- CR 702.41a: Evaluating `ValueExpr.aggregate .count .one objExpr` always produces a
non-negative integer count `Int.ofNat n`. -/
theorem evalValueWith_aggregate_count_nonneg (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (objExpr : ObjectExpr) :
    0 ≤ evalValueWith ops g env (.aggregate .count .one objExpr) := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change 0 ≤ evalValueFromObjViews ops (boardState g env) env
    (.aggregate .count .one objExpr) (evalObjectsFuel ops g env objExpr 4095)
  unfold evalValueFromObjViews evalAggregateViews
  exact Int.natCast_nonneg _

private theorem array_forIn_push_live (bf : Array GameObject) (init : Array ObjectView) :
    (ForIn.forIn (m := Id) bf init fun o acc =>
      pure (ForInStep.yield (acc.push (ObjectView.live o)))) =
      init ++ bf.map ObjectView.live := by
  have h : ∀ (xs : List GameObject) (acc : Array ObjectView),
      (ForIn.forIn (m := Id) xs acc fun o a =>
        pure (ForInStep.yield (a.push (ObjectView.live o)))) =
        acc ++ (xs.map ObjectView.live).toArray := by
    intro xs
    induction xs with
    | nil => intro acc; simp [ForIn.forIn, Pure.pure]
    | cons x rest ih =>
      intro acc
      rw [List.forIn_cons]
      change (ForIn.forIn (m := Id) rest (acc.push (ObjectView.live x)) fun o a =>
        pure (ForInStep.yield (a.push (ObjectView.live o)))) = _
      rw [ih]
      apply Array.ext'
      simp
  rw [← Array.forIn_toList]
  have h0 := h bf.toList init
  rw [h0]
  apply Array.ext'
  simp

private theorem collectInZonesCandidates_battlefield_clean (ops : CharacteristicOps)
    (st : Game) (env : EvalEnv) (owners : Array PlayerId)
    (hlki : env.lkiObjects = #[]) (hok : ∀ o, ops.ok o = true) :
    collectInZonesCandidates ops st env #[.battlefield] false owners false #[] #[] =
      (st.battlefield.map ObjectView.live, false) := by
  unfold collectInZonesCandidates
  rw [hlki]
  have hflt : ((#[] : Array (ObjectId × EventObject)).filter fun x =>
      x.2.zone == .battlefield && (!x.2.phasedOut || false) &&
        (!false || owners.contains x.2.owner) &&
        ops.ok (Game.lkiEventObjectAsGameObject x.2)) = #[] := rfl
  simp only [Id.run, Bool.not_false, Bool.true_or, Bool.false_eq_true,
    ↓reduceIte, Array.isEmpty_empty, Bool.not_true]
  rw [← Array.forIn_toList, List.toList_toArray, List.forIn_cons]
  dsimp only [Bind.bind, Pure.pure]
  have hbody : ∀ (o : GameObject) (acc : Array ObjectView),
      (if (ops.ok o && !(o.attachedTo.isNone && (#[] : Array ObjectId).contains o.id) &&
          !((#[] : Array (ObjectId × EventObject)).filter fun x =>
            x.2.zone == .battlefield && (!x.2.phasedOut || false) &&
              (!false || owners.contains x.2.owner) &&
              ops.ok (Game.lkiEventObjectAsGameObject x.2)).any (·.1 == o.id)) = true then
        pure (ForInStep.yield (acc.push (ObjectView.live o)))
      else pure (ForInStep.yield acc) : Id (ForInStep (Array ObjectView))) =
      pure (ForInStep.yield (acc.push (ObjectView.live o))) := fun o acc => by
    have hc : (#[] : Array ObjectId).contains o.id = false := by simp
    rw [hflt]
    simp [hok o, hc]
  have hloop : (ForIn.forIn (m := Id) st.battlefield (#[] : Array ObjectView) fun o acc =>
      if (ops.ok o && !(o.attachedTo.isNone && (#[] : Array ObjectId).contains o.id) &&
          !((#[] : Array (ObjectId × EventObject)).filter fun x =>
            x.2.zone == .battlefield && (!x.2.phasedOut || false) &&
              (!false || owners.contains x.2.owner) &&
              ops.ok (Game.lkiEventObjectAsGameObject x.2)).any (·.1 == o.id)) = true then
        pure (ForInStep.yield (acc.push (ObjectView.live o)))
      else pure (ForInStep.yield acc)) =
      st.battlefield.map ObjectView.live := by
    have hfun : (fun (o : GameObject) (acc : Array ObjectView) =>
        (if (ops.ok o && !(o.attachedTo.isNone && (#[] : Array ObjectId).contains o.id) &&
            !((#[] : Array (ObjectId × EventObject)).filter fun x =>
              x.2.zone == .battlefield && (!x.2.phasedOut || false) &&
                (!false || owners.contains x.2.owner) &&
                ops.ok (Game.lkiEventObjectAsGameObject x.2)).any (·.1 == o.id)) = true then
          pure (ForInStep.yield (acc.push (ObjectView.live o)))
        else pure (ForInStep.yield acc) : Id (ForInStep (Array ObjectView)))) =
        (fun o acc => pure (ForInStep.yield (acc.push (ObjectView.live o)))) := by
      funext o acc; exact hbody o acc
    rw [hfun, array_forIn_push_live]
    simp
  simp only [Bool.and_true, List.forIn_nil]
  have hloop2 : (ForIn.forIn (m := Id) st.battlefield (#[] : Array ObjectView) fun o acc =>
      if (ops.ok o && !(o.attachedTo.isNone && (#[] : Array ObjectId).contains o.id) &&
          !(#[] : Array (ObjectId × EventObject)).any (·.1 == o.id)) = true then
        pure (ForInStep.yield (acc.push (ObjectView.live o)))
      else pure (ForInStep.yield acc)) =
      st.battlefield.map ObjectView.live := by
    rw [hflt] at hloop
    exact hloop
  change ((ForIn.forIn (m := Id) st.battlefield (#[] : Array ObjectView) fun o acc =>
      if (ops.ok o && !(o.attachedTo.isNone && (#[] : Array ObjectId).contains o.id) &&
          !(#[] : Array (ObjectId × EventObject)).any (·.1 == o.id)) = true then
        pure (ForInStep.yield (acc.push (ObjectView.live o)))
      else pure (ForInStep.yield acc)), false) = _
  rw [hloop2]

private theorem evalValueWith_aggregate_count_battlefield_pred (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (pred : ObjectPred)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true)
    (hph : predMentionsPhasedOut pred = false)
    (hatt : attachedToHostExprs pred = #[])
    (hhoist : predHasHoistableRefs pred = false) :
    evalValueWith ops g env (.aggregate .count .one (.inZones .battlefield pred)) =
      Int.ofNat (g.battlefield.filter (fun o =>
        evalObjectPredFuel ops g env (.live o) pred {} 4093)).size := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change evalValueFromObjViews ops (boardState g env) env
      (.aggregate .count .one (.inZones .battlefield pred))
      (evalObjectsFuel ops g env (.inZones .battlefield pred) 4095) = _
  unfold evalValueFromObjViews evalAggregateViews
  dsimp only
  have hst : boardState g env = g := by simp [boardState, hlb]
  rw [evalObjectsFuel.eq_def]
  change Int.ofNat (evalInZonesFuel ops g env #[.battlefield] false
    ((boardState g env).players.map (·.id)) pred (fun _ => true) 4094).size = _
  rw [evalInZonesFuel.eq_def]
  dsimp only
  have hcb : (#[ZoneKind.battlefield].contains ZoneKind.battlefield) = true := by simp; rfl
  rw [hst, hph, hcb, hatt, hhoist]
  simp only [Bool.not_false, Bool.true_and, ↓reduceIte, Array.isEmpty_empty,
    collectInZonesCandidates_battlefield_clean ops g env _ hlki hok,
    Bool.and_false, Bool.false_eq_true]
  cases hbf : (g.battlefield.map ObjectView.live).isEmpty with
  | true =>
    have hempty : g.battlefield.map ObjectView.live = #[] := Array.isEmpty_iff.mp hbf
    have hsz0 : g.battlefield.size = 0 := by
      have h1 := congrArg Array.size hempty
      simpa using h1
    have hbf0 : g.battlefield = #[] := Array.eq_empty_of_size_eq_zero hsz0
    simp [hbf0]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.true_or, Bool.not_true]
    have hsz : (#[ZoneKind.battlefield].size == 1) = true := rfl
    simp only [hsz, ↓reduceIte]
    congr 1
    rw [Array.filter_map, Array.size_map]
    rfl

private theorem playerId_beq_self_ev (p : PlayerId) : (p == p) = true := by
  cases p; rename_i i; change (i == i) = true; exact beq_self_eq_true i

private theorem playerId_beq_false_of_ne_ev {a b : PlayerId} (h : a ≠ b) : (a == b) = false := by
  cases a; cases b; rename_i i j
  have hij : i ≠ j := fun heq => h (congrArg PlayerId.mk heq)
  change (i == j) = false
  exact beq_false_of_ne hij

private theorem evalObjectPredFuel_controlledBy_you (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (o : GameObject) (hoist : HoistedPredCtx) (fuel : Nat)
    (hlb : env.lookBackState? = none) :
    evalObjectPredFuel ops g env (.live o) (.controlledBy .you) hoist (fuel + 3) =
      (g.stillInGame env.controller && g.controllerOf o == some env.controller) := by
  have hst : boardState g env = g := by simp [boardState, hlb]
  rw [evalObjectPredFuel.eq_def]
  dsimp only [viewController?]
  rw [hst]
  cases hc : g.controllerOf o with
  | none =>
    have hnone : ((none : Option PlayerId) == some env.controller) = false := rfl
    simp [hnone]
  | some ctrl =>
    dsimp only
    rw [matchesPlayerFilterFuel.eq_def]
    dsimp only [ObjectView.isLive, Bool.not_true, Bool.false_or, PlayerFilter.you]
    rw [hst]
    rw [evalPlayerPredFuel.eq_def]
    dsimp only
    rw [hst]
    have hleaf : evalPlayerPredLeaf ops g env g ctrl PlayerPred.any = true := rfl
    rw [hleaf]
    unfold matchesPlayerRelation
    cases hctrl : g.stillInGame ctrl with
    | false =>
      by_cases heq : ctrl = env.controller
      · subst heq; simp [hctrl]
      · have hne : (some ctrl == some env.controller) = false := by
          change (ctrl == env.controller) = false
          exact playerId_beq_false_of_ne_ev heq
        simp [hne]
    | true =>
      by_cases heq : ctrl = env.controller
      · subst heq
        have hself : (env.controller == env.controller) = true := playerId_beq_self_ev env.controller
        have hsomeself : (some env.controller == some env.controller) = true := hself
        simp [hself, hsomeself, hctrl]
      · have hne1 : (ctrl == env.controller) = false := playerId_beq_false_of_ne_ev heq
        have hne2 : (some ctrl == some env.controller) = false := hne1
        simp [hne1, hne2]

private theorem evalObjectPredFuel_all_two (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (v : ObjectView) (p1 p2 : ObjectPred)
    (hoist : HoistedPredCtx) (fuel : Nat) :
    evalObjectPredFuel ops g env v (.all #[p1, p2]) hoist (fuel + 1) =
      (evalObjectPredFuel ops g env v p1 hoist fuel &&
        evalObjectPredFuel ops g env v p2 hoist fuel) := by
  rw [evalObjectPredFuel.eq_def]
  simp only [← Array.all_toList, List.all_cons, List.all_nil, Bool.and_true]

private theorem evalObjectPredFuel_all_three (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (v : ObjectView) (p1 p2 p3 : ObjectPred)
    (hoist : HoistedPredCtx) (fuel : Nat) :
    evalObjectPredFuel ops g env v (.all #[p1, p2, p3]) hoist (fuel + 1) =
      (evalObjectPredFuel ops g env v p1 hoist fuel &&
        evalObjectPredFuel ops g env v p2 hoist fuel &&
        evalObjectPredFuel ops g env v p3 hoist fuel) := by
  rw [evalObjectPredFuel.eq_def]
  simp only [← Array.all_toList, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

private theorem predMentionsPhasedOut_all_two (p1 p2 : ObjectPred)
    (h1 : predMentionsPhasedOut p1 = false) (h2 : predMentionsPhasedOut p2 = false) :
    predMentionsPhasedOut (.all #[p1, p2]) = false := by
  rw [predMentionsPhasedOut]
  simp [h1, h2]

private theorem attachedToHostExprs_all_two (p1 p2 : ObjectPred)
    (h1 : attachedToHostExprs p1 = #[]) (h2 : attachedToHostExprs p2 = #[]) :
    attachedToHostExprs (.all #[p1, p2]) = #[] := by
  rw [attachedToHostExprs]
  simp [h1, h2]

private theorem predHasHoistableRefs_all_two (p1 p2 : ObjectPred)
    (h1 : predHasHoistableRefs p1 = false) (h2 : predHasHoistableRefs p2 = false) :
    predHasHoistableRefs (.all #[p1, p2]) = false := by
  rw [predHasHoistableRefs]
  simp [h1, h2]

private theorem predMentionsPhasedOut_controlledBy_you :
    predMentionsPhasedOut (.controlledBy .you) = false := by
  rw [predMentionsPhasedOut.eq_def]

private theorem attachedToHostExprs_controlledBy_you :
    attachedToHostExprs (.controlledBy .you) = #[] := by
  rw [attachedToHostExprs.eq_def]

private theorem predHasHoistableRefs_controlledBy_you :
    predHasHoistableRefs (.controlledBy .you) = false := by
  rw [predHasHoistableRefs.eq_def]

/-- CR 702.41a: Evaluating `Affinity for [card type]` (e.g., artifacts, creatures, planeswalkers)
counts the exact number of phased-in battlefield permanents of type `ct` controlled by the
living caster `env.controller`. -/
theorem evalValueWith_aggregate_count_battlefield_hasType_you (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (ct : CardType)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) :
    evalValueWith ops g env
        (.aggregate .count .one (.inZones .battlefield (.all #[.hasType ct, .controlledBy .you]))) =
      Int.ofNat (g.battlefield.filter (fun o =>
        (g.types o).contains ct &&
          (g.stillInGame env.controller && g.controllerOf o == some env.controller))).size := by
  have hph : predMentionsPhasedOut (.all #[.hasType ct, .controlledBy .you]) = false :=
    predMentionsPhasedOut_all_two _ _ (by rw [predMentionsPhasedOut.eq_def])
      predMentionsPhasedOut_controlledBy_you
  have hatt : attachedToHostExprs (.all #[.hasType ct, .controlledBy .you]) = #[] :=
    attachedToHostExprs_all_two _ _ (by rw [attachedToHostExprs.eq_def])
      attachedToHostExprs_controlledBy_you
  have hhoist : predHasHoistableRefs (.all #[.hasType ct, .controlledBy .you]) = false :=
    predHasHoistableRefs_all_two _ _ (by rw [predHasHoistableRefs.eq_def])
      predHasHoistableRefs_controlledBy_you
  rw [evalValueWith_aggregate_count_battlefield_pred ops g env _ hlb hlki hok hph hatt hhoist]
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hfn : (fun o => evalObjectPredFuel ops g env (.live o)
      (.all #[.hasType ct, .controlledBy .you]) {} 4093) =
      (fun o => (g.types o).contains ct &&
        (g.stillInGame env.controller && g.controllerOf o == some env.controller)) := by
    funext o
    rw [evalObjectPredFuel_all_two ops g env (.live o) (.hasType ct) (.controlledBy .you) {} 4092,
      evalObjectPredFuel_controlledBy_you ops g env o {} 4089 hlb]
    rw [evalObjectPredFuel.eq_def]
    simp [evalObjectPredLeaf, viewTypes, hst]
  rw [hfn]

/-- CR 702.41a: Evaluating `Affinity for [subtype]` (e.g., Islands, Plains, Elves, Birds, Towns,
Auras) counts the exact number of phased-in battlefield permanents with subtype `sub` controlled
by the living caster `env.controller`. -/
theorem evalValueWith_aggregate_count_battlefield_hasSubtype_you (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (sub : CardSubtype)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) :
    evalValueWith ops g env
        (.aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal sub), .controlledBy .you]))) =
      Int.ofNat (g.battlefield.filter (fun o =>
        g.hasSubtype o sub &&
          (g.stillInGame env.controller && g.controllerOf o == some env.controller))).size := by
  have hph : predMentionsPhasedOut (.all #[.hasSubtype (.literal sub), .controlledBy .you]) = false :=
    predMentionsPhasedOut_all_two _ _ (by rw [predMentionsPhasedOut.eq_def])
      predMentionsPhasedOut_controlledBy_you
  have hatt : attachedToHostExprs (.all #[.hasSubtype (.literal sub), .controlledBy .you]) = #[] :=
    attachedToHostExprs_all_two _ _ (by rw [attachedToHostExprs.eq_def])
      attachedToHostExprs_controlledBy_you
  have hhoist : predHasHoistableRefs (.all #[.hasSubtype (.literal sub), .controlledBy .you]) = false :=
    predHasHoistableRefs_all_two _ _ (by rw [predHasHoistableRefs.eq_def])
      predHasHoistableRefs_controlledBy_you
  rw [evalValueWith_aggregate_count_battlefield_pred ops g env _ hlb hlki hok hph hatt hhoist]
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hfn : (fun o => evalObjectPredFuel ops g env (.live o)
      (.all #[.hasSubtype (.literal sub), .controlledBy .you]) {} 4093) =
      (fun o => g.hasSubtype o sub &&
        (g.stillInGame env.controller && g.controllerOf o == some env.controller)) := by
    funext o
    rw [evalObjectPredFuel_all_two ops g env (.live o) (.hasSubtype (.literal sub)) (.controlledBy .you) {} 4092,
      evalObjectPredFuel_controlledBy_you ops g env o {} 4089 hlb]
    rw [evalObjectPredFuel.eq_def]
    simp [evalObjectPredLeaf, viewHasSubtype, hst]
  rw [hfn]

/-- CR 702.41a: Evaluating compound two-type Affinity (e.g., `Affinity for artifact creatures`)
counts the exact number of phased-in battlefield permanents having both `ct1` and `ct2`
controlled by the living caster `env.controller`. -/
theorem evalValueWith_aggregate_count_battlefield_twoTypes_you (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (ct1 ct2 : CardType)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) :
    evalValueWith ops g env
        (.aggregate .count .one (.inZones .battlefield (.all #[.hasType ct1, .hasType ct2, .controlledBy .you]))) =
      Int.ofNat (g.battlefield.filter (fun o =>
        (g.types o).contains ct1 && (g.types o).contains ct2 &&
          (g.stillInGame env.controller && g.controllerOf o == some env.controller))).size := by
  have hph : predMentionsPhasedOut (.all #[.hasType ct1, .hasType ct2, .controlledBy .you]) = false := by
    rw [predMentionsPhasedOut]
    have h1 : predMentionsPhasedOut (.hasType ct1) = false := by rw [predMentionsPhasedOut.eq_def]
    have h2 : predMentionsPhasedOut (.hasType ct2) = false := by rw [predMentionsPhasedOut.eq_def]
    simp [h1, h2, predMentionsPhasedOut_controlledBy_you]
  have hatt : attachedToHostExprs (.all #[.hasType ct1, .hasType ct2, .controlledBy .you]) = #[] := by
    rw [attachedToHostExprs]
    have h1 : attachedToHostExprs (.hasType ct1) = #[] := by rw [attachedToHostExprs.eq_def]
    have h2 : attachedToHostExprs (.hasType ct2) = #[] := by rw [attachedToHostExprs.eq_def]
    simp [h1, h2, attachedToHostExprs_controlledBy_you]
  have hhoist : predHasHoistableRefs (.all #[.hasType ct1, .hasType ct2, .controlledBy .you]) = false := by
    rw [predHasHoistableRefs]
    have h1 : predHasHoistableRefs (.hasType ct1) = false := by rw [predHasHoistableRefs.eq_def]
    have h2 : predHasHoistableRefs (.hasType ct2) = false := by rw [predHasHoistableRefs.eq_def]
    simp [h1, h2, predHasHoistableRefs_controlledBy_you]
  rw [evalValueWith_aggregate_count_battlefield_pred ops g env _ hlb hlki hok hph hatt hhoist]
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hfn : (fun o => evalObjectPredFuel ops g env (.live o)
      (.all #[.hasType ct1, .hasType ct2, .controlledBy .you]) {} 4093) =
      (fun o => (g.types o).contains ct1 && (g.types o).contains ct2 &&
        (g.stillInGame env.controller && g.controllerOf o == some env.controller)) := by
    funext o
    rw [evalObjectPredFuel_all_three ops g env (.live o) (.hasType ct1) (.hasType ct2) (.controlledBy .you) {} 4092,
      evalObjectPredFuel_controlledBy_you ops g env o {} 4089 hlb]
    have ht1 : evalObjectPredFuel ops g env (.live o) (.hasType ct1) {} 4092 = (g.types o).contains ct1 := by
      rw [evalObjectPredFuel.eq_def]; simp [evalObjectPredLeaf, viewTypes, hst]
    have ht2 : evalObjectPredFuel ops g env (.live o) (.hasType ct2) {} 4092 = (g.types o).contains ct2 := by
      rw [evalObjectPredFuel.eq_def]; simp [evalObjectPredLeaf, viewTypes, hst]
    rw [ht1, ht2]
  rw [hfn]

/-- CR 702.41a: Evaluating `Affinity for [supertype]` counts the exact number of phased-in
battlefield permanents with supertype `sup` controlled by the living caster `env.controller`. -/
theorem evalValueWith_aggregate_count_battlefield_hasSupertype_you (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (sup : Supertype)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) :
    evalValueWith ops g env
        (.aggregate .count .one (.inZones .battlefield (.all #[.hasSupertype sup, .controlledBy .you]))) =
      Int.ofNat (g.battlefield.filter (fun o =>
        (g.supertypes o).contains sup &&
          (g.stillInGame env.controller && g.controllerOf o == some env.controller))).size := by
  have hph : predMentionsPhasedOut (.all #[.hasSupertype sup, .controlledBy .you]) = false :=
    predMentionsPhasedOut_all_two _ _ (by rw [predMentionsPhasedOut.eq_def])
      predMentionsPhasedOut_controlledBy_you
  have hatt : attachedToHostExprs (.all #[.hasSupertype sup, .controlledBy .you]) = #[] :=
    attachedToHostExprs_all_two _ _ (by rw [attachedToHostExprs.eq_def])
      attachedToHostExprs_controlledBy_you
  have hhoist : predHasHoistableRefs (.all #[.hasSupertype sup, .controlledBy .you]) = false :=
    predHasHoistableRefs_all_two _ _ (by rw [predHasHoistableRefs.eq_def])
      predHasHoistableRefs_controlledBy_you
  rw [evalValueWith_aggregate_count_battlefield_pred ops g env _ hlb hlki hok hph hatt hhoist]
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hfn : (fun o => evalObjectPredFuel ops g env (.live o)
      (.all #[.hasSupertype sup, .controlledBy .you]) {} 4093) =
      (fun o => (g.supertypes o).contains sup &&
        (g.stillInGame env.controller && g.controllerOf o == some env.controller)) := by
    funext o
    rw [evalObjectPredFuel_all_two ops g env (.live o) (.hasSupertype sup) (.controlledBy .you) {} 4092,
      evalObjectPredFuel_controlledBy_you ops g env o {} 4089 hlb]
    rw [evalObjectPredFuel.eq_def]
    simp [evalObjectPredLeaf, viewSupertypes, hst]
  rw [hfn]

/-- CR 702.41a: Evaluating `Affinity for [color]` counts the exact number of phased-in
battlefield permanents of color `c` controlled by the living caster `env.controller`. -/
theorem evalValueWith_aggregate_count_battlefield_hasColor_you (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (c : Color)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) :
    evalValueWith ops g env
        (.aggregate .count .one (.inZones .battlefield (.all #[.hasColor (.literal c), .controlledBy .you]))) =
      Int.ofNat (g.battlefield.filter (fun o =>
        (viewColorsWith ops g (.live o)).contains c &&
          (g.stillInGame env.controller && g.controllerOf o == some env.controller))).size := by
  have hph : predMentionsPhasedOut (.all #[.hasColor (.literal c), .controlledBy .you]) = false :=
    predMentionsPhasedOut_all_two _ _ (by rw [predMentionsPhasedOut.eq_def])
      predMentionsPhasedOut_controlledBy_you
  have hatt : attachedToHostExprs (.all #[.hasColor (.literal c), .controlledBy .you]) = #[] :=
    attachedToHostExprs_all_two _ _ (by rw [attachedToHostExprs.eq_def])
      attachedToHostExprs_controlledBy_you
  have hhoist : predHasHoistableRefs (.all #[.hasColor (.literal c), .controlledBy .you]) = false :=
    predHasHoistableRefs_all_two _ _ (by rw [predHasHoistableRefs.eq_def])
      predHasHoistableRefs_controlledBy_you
  rw [evalValueWith_aggregate_count_battlefield_pred ops g env _ hlb hlki hok hph hatt hhoist]
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hfn : (fun o => evalObjectPredFuel ops g env (.live o)
      (.all #[.hasColor (.literal c), .controlledBy .you]) {} 4093) =
      (fun o => (viewColorsWith ops g (.live o)).contains c &&
        (g.stillInGame env.controller && g.controllerOf o == some env.controller)) := by
    funext o
    rw [evalObjectPredFuel_all_two ops g env (.live o) (.hasColor (.literal c)) (.controlledBy .you) {} 4092,
      evalObjectPredFuel_controlledBy_you ops g env o {} 4089 hlb]
    rw [evalObjectPredFuel.eq_def]
    simp [evalObjectPredLeaf, hst]
  rw [hfn]

private theorem array_filter_size_le_of_imp {α : Type} (xs : Array α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) :
    (xs.filter p).size ≤ (xs.filter q).size := by
  rw [← Array.length_toList, Array.toList_filter, ← Array.length_toList, Array.toList_filter]
  induction xs.toList with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons]
    cases hp : p x with
    | false =>
      cases q x <;> simp <;> omega
    | true =>
      have hq : q x = true := h x hp
      simp [hq]
      omega

/-- CR 702.41a / CR 109.5 / CR 110.1 / CR 702.26b: For any non-phased, non-hoistable battlefield
predicate `basePred`, evaluating `Affinity for [basePred]` counts at most the phased-in
battlefield permanents controlled by the living caster `env.controller` (so non-battlefield
cards, phased-out permanents, and opponents' or teammates' permanents are never counted). -/
theorem evalValueWith_aggregate_count_battlefield_controlledBy_you_le (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (basePred : ObjectPred)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true)
    (hph : predMentionsPhasedOut basePred = false)
    (hatt : attachedToHostExprs basePred = #[])
    (hhoist : predHasHoistableRefs basePred = false) :
    (evalValueWith ops g env
        (.aggregate .count .one (.inZones .battlefield (.all #[basePred, .controlledBy .you])))).toNat ≤
      (g.battlefield.filter (fun o =>
        g.stillInGame env.controller && g.controllerOf o == some env.controller)).size := by
  have hph' := predMentionsPhasedOut_all_two basePred (.controlledBy .you) hph
    predMentionsPhasedOut_controlledBy_you
  have hatt' := attachedToHostExprs_all_two basePred (.controlledBy .you) hatt
    attachedToHostExprs_controlledBy_you
  have hhoist' := predHasHoistableRefs_all_two basePred (.controlledBy .you) hhoist
    predHasHoistableRefs_controlledBy_you
  rw [evalValueWith_aggregate_count_battlefield_pred ops g env _ hlb hlki hok hph' hatt' hhoist']
  change (g.battlefield.filter (fun o =>
      evalObjectPredFuel ops g env (.live o) (.all #[basePred, .controlledBy .you]) {} 4093)).size ≤ _
  apply array_filter_size_le_of_imp
  intro o ho
  rw [evalObjectPredFuel_all_two ops g env (.live o) basePred (.controlledBy .you) {} 4092,
    evalObjectPredFuel_controlledBy_you ops g env o {} 4089 hlb] at ho
  exact (Bool.and_eq_true _ _).mp ho |>.2

/-- CR 702.41a / CR 110.1: On an empty battlefield (`g.battlefield = #[]`), any non-phased
non-attached battlefield Affinity count evaluates to `0` (regardless of cards in hands,
libraries, graveyards, exile, stack, or command zone). -/
theorem evalValueWith_aggregate_count_battlefield_empty (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (pred : ObjectPred)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true)
    (hph : predMentionsPhasedOut pred = false)
    (hatt : attachedToHostExprs pred = #[])
    (hbf : g.battlefield = #[]) :
    evalValueWith ops g env (.aggregate .count .one (.inZones .battlefield pred)) = 0 := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change evalValueFromObjViews ops (boardState g env) env
      (.aggregate .count .one (.inZones .battlefield pred))
      (evalObjectsFuel ops g env (.inZones .battlefield pred) 4095) = 0
  unfold evalValueFromObjViews evalAggregateViews
  dsimp only
  have hst : boardState g env = g := by simp [boardState, hlb]
  rw [evalObjectsFuel.eq_def]
  change Int.ofNat (evalInZonesFuel ops g env #[.battlefield] false
    ((boardState g env).players.map (·.id)) pred (fun _ => true) 4094).size = 0
  rw [evalInZonesFuel.eq_def]
  dsimp only
  have hcb : (#[ZoneKind.battlefield].contains ZoneKind.battlefield) = true := by simp; rfl
  rw [hst, hph, hcb, hatt]
  simp only [Bool.not_false, Bool.true_and, ↓reduceIte, Array.isEmpty_empty,
    collectInZonesCandidates_battlefield_clean ops g env _ hlki hok, hbf]
  simp

/-- CR 702.70a: Evaluating `PlayerExpr.triggerPlayer .damagedPlayer` returns the
deduplicated list of players recorded under role `.damagedPlayer` in `env.triggerPlayers` (and `#[]`
when none are recorded). -/
theorem evalPlayerWith_triggerPlayer_damagedPlayer (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) :
    evalPlayerWith ops g env (.triggerPlayer .damagedPlayer) =
      env.triggerPlayers.foldl (fun acc (r, p) =>
        if r == .damagedPlayer then pushUnique acc p else acc) #[] := by
  unfold evalPlayerWith defaultEvalFuel
  rw [evalPlayerFuel.eq_def]
  change evalPlayerLeaf ops g env (boardState g env) (.triggerPlayer .damagedPlayer) = _
  unfold evalPlayerLeaf
  dsimp only
  split
  · rfl
  · rename_i h
    have hemp : (env.triggerPlayers.foldl (fun acc (r, p) =>
        if r == .damagedPlayer then pushUnique acc p else acc) #[]).isEmpty = true := by
      cases hc : (env.triggerPlayers.foldl (fun acc (r, p) =>
          if r == .damagedPlayer then pushUnique acc p else acc) #[]).isEmpty with
      | true => rfl
      | false => simp [hc] at h
    exact (Array.isEmpty_iff.mp hemp).symm

/-- CR 702.70a: Matching `PlayerFilter.any` (`{ relation := .anyPlayer, pred := .any }`)
reduces directly to `allowLost || (boardState g env).stillInGame p`. -/
theorem matchesPlayerFilterWith_any (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (p : PlayerId) (allowLost : Bool := false) :
    matchesPlayerFilterWith ops g env .any p allowLost =
      (allowLost || (boardState g env).stillInGame p) := by
  unfold matchesPlayerFilterWith defaultEvalFuel
  rw [matchesPlayerFilterFuel.eq_def]
  change ((allowLost || (boardState g env).stillInGame p) &&
    matchesPlayerRelation (boardState g env) env .anyPlayer p allowLost &&
    evalPlayerPredFuel ops g env p .any allowLost 4095) = _
  have hpred : evalPlayerPredFuel ops g env p .any allowLost 4095 =
      (if !allowLost && !(boardState g env).stillInGame p then false else true) := by
    rw [evalPlayerPredFuel.eq_def]
    rfl
  rw [hpred]
  unfold matchesPlayerRelation
  cases allowLost <;> cases h : (boardState g env).stillInGame p <;> simp

/-- CR 701.64b: Evaluating `ObjectPred.hasDesignation .harnessed` reads the permanent's
`status.harnessed` flag on live objects and `eo.harnessed` on LKI snapshots, letting other
spells and abilities identify harnessed permanents. -/
theorem evalObjectPredWith_hasDesignation_harnessed (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env v (.hasDesignation .harnessed) hoist =
      match v with
      | .live o => o.status.harnessed
      | .lki eo => eo.harnessed := by
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  change evalObjectPredLeaf ops g env (boardState g env) v hoist (.hasDesignation .harnessed) = _
  unfold evalObjectPredLeaf viewHasDesignation
  cases v <;> rfl

/-- CR 701.60b: Evaluating `ObjectPred.hasDesignation .suspected` reads the permanent's
`status.suspected` flag on live objects and `eo.suspected` on LKI snapshots, letting other
spells and abilities identify suspected permanents. -/
theorem evalObjectPredWith_hasDesignation_suspected (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env v (.hasDesignation .suspected) hoist =
      match v with
      | .live o => o.status.suspected
      | .lki eo => eo.suspected := by
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  change evalObjectPredLeaf ops g env (boardState g env) v hoist (.hasDesignation .suspected) = _
  unfold evalObjectPredLeaf viewHasDesignation
  cases v <;> rfl

/-- CR 702.112b: Evaluating `ObjectPred.hasDesignation .renowned` reads the permanent's
`status.renowned` flag on live objects and `eo.renowned` on LKI snapshots, letting the renown
ability and other spells and abilities identify renowned permanents. -/
theorem evalObjectPredWith_hasDesignation_renowned (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env v (.hasDesignation .renowned) hoist =
      match v with
      | .live o => o.status.renowned
      | .lki eo => eo.renowned := by
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  change evalObjectPredLeaf ops g env (boardState g env) v hoist (.hasDesignation .renowned) = _
  unfold evalObjectPredLeaf viewHasDesignation
  cases v <;> rfl

/-- Evaluating `ObjectExpr.this` under `evalObjectsWith` delegates directly to
`resolveRefViewsWith ops g env .this`. -/
theorem evalObjectsWith_this (ops : CharacteristicOps) (g : Game) (env : EvalEnv) :
    evalObjectsWith ops g env .this = resolveRefViewsWith ops g env .this := by
  unfold evalObjectsWith defaultEvalFuel
  rw [evalObjectsFuel.eq_def]
  rfl

private theorem findAttackStartThisCombatBefore_go_lt (evs : Array GameEvent) (aid : ObjectId) :
    ∀ (idx : Nat) (h : idx ≤ evs.size) (s : Nat),
      findAttackStartThisCombatBefore.go evs aid idx h = some s → s < idx := by
  intro idx
  induction idx with
  | zero => intro _ _ hs; cases hs
  | succ idx' ih =>
    intro h s hs
    rw [findAttackStartThisCombatBefore.go.eq_def] at hs
    dsimp only at hs
    split at hs
    · split at hs
      · cases hs
      · split at hs
        · split at hs
          · injection hs with hEq; subst hEq; omega
          · exact Nat.lt_trans (ih (by omega) s hs) (Nat.lt_succ_self idx')
        · split at hs
          · injection hs with hEq; subst hEq; omega
          · exact Nat.lt_trans (ih (by omega) s hs) (Nat.lt_succ_self idx')
        · exact Nat.lt_trans (ih (by omega) s hs) (Nat.lt_succ_self idx')
    · exact Nat.lt_trans (ih (by omega) s hs) (Nat.lt_succ_self idx')

private theorem findAttackStartThisCombatBefore_push_removedFromCombat_lt
    (evs : Array GameEvent) (turn : Nat) (snap : EventObject) (cause : EventCause)
    (batch : Option BatchId) (aid : ObjectId) (s : Nat)
    (hs : findAttackStartThisCombatBefore
        (evs.push (.rules turn (.combat (.removedFromCombat snap)) cause batch))
        aid (evs.size + 1) = some s) :
    s < evs.size := by
  unfold findAttackStartThisCombatBefore at hs
  have hmin : min (evs.size + 1) (evs.push (.rules turn (.combat (.removedFromCombat snap)) cause batch)).size =
      evs.size + 1 := by simp
  have hgo : findAttackStartThisCombatBefore.go
      (evs.push (.rules turn (.combat (.removedFromCombat snap)) cause batch))
      aid (evs.size + 1) (by simp) = some s := by
    simpa [hmin] using hs
  rw [findAttackStartThisCombatBefore.go.eq_def] at hgo
  have hlast : (evs.push (.rules turn (.combat (.removedFromCombat snap)) cause batch))[evs.size]'(by simp) =
      .rules turn (.combat (.removedFromCombat snap)) cause batch := by
    simp
  simp only [hlast, isCombatBoundary, Bool.false_eq_true, ↓reduceIte] at hgo
  exact findAttackStartThisCombatBefore_go_lt _ aid evs.size (by simp) s hgo

private theorem leftCombatInWindow_push_removedFromCombat (evs : Array GameEvent)
    (turn : Nat) (snap : EventObject) (cause : EventCause) (batch : Option BatchId)
    (id : ObjectId) (atkStart? : Option Nat)
    (hsnap : snap.id = some id)
    (hlt : ∀ s, atkStart? = some s → s < evs.size) :
    leftCombatInWindow
      (evs.push (.rules turn (.combat (.removedFromCombat snap)) cause batch))
      id atkStart? (evs.size + 1) none = true := by
  unfold leftCombatInWindow
  have hmin : min (evs.size + 1) (evs.push (.rules turn (.combat (.removedFromCombat snap)) cause batch)).size =
      evs.size + 1 := by simp
  change leftCombatInWindow.go _ id atkStart? none _ _ = true
  have hgo : leftCombatInWindow.go
      (evs.push (.rules turn (.combat (.removedFromCombat snap)) cause batch))
      id atkStart? none (evs.size + 1) (by simp) = true := by
    rw [leftCombatInWindow.go.eq_def]
    have hany : atkStart?.any (fun s => decide (evs.size ≤ s)) = false := by
      cases hatk : atkStart? with
      | none => rfl
      | some s =>
        have hs := hlt s hatk
        simp only [Option.any_some, decide_eq_false_iff_not]
        omega
    have hlast : (evs.push (.rules turn (.combat (.removedFromCombat snap)) cause batch))[evs.size]'(by simp) =
        .rules turn (.combat (.removedFromCombat snap)) cause batch := by
      simp
    have hbeq : (snap.id == some id) = true := by
      rw [hsnap]
      cases id with
      | mk raw => exact Nat.beq_refl raw
    simp only [hany, Bool.false_eq_true, ↓reduceIte, hlast, isCombatBoundary, hbeq,
      Option.all_none, Bool.and_self]
  simpa [hmin] using hgo

private theorem findLastAttackDepartureThisCombat_push_removedFromCombat
    (evs : Array GameEvent) (turn : Nat) (atkSnap : EventObject) (cause : EventCause)
    (batch : Option BatchId) (aid : ObjectId)
    (hid : atkSnap.id = some aid) (hatk : atkSnap.attacking = true) :
    findLastAttackDepartureThisCombat
      (evs.push (.rules turn (.combat (.removedFromCombat atkSnap)) cause batch)) aid =
      some (evs.size, batch, atkSnap) := by
  unfold findLastAttackDepartureThisCombat
  have hgo : findLastAttackDepartureThisCombat.go
      (evs.push (.rules turn (.combat (.removedFromCombat atkSnap)) cause batch))
      aid (evs.size + 1) (by simp) = some (evs.size, batch, atkSnap) := by
    rw [findLastAttackDepartureThisCombat.go.eq_def]
    have hlast : (evs.push (.rules turn (.combat (.removedFromCombat atkSnap)) cause batch))[evs.size]'(by simp) =
        .rules turn (.combat (.removedFromCombat atkSnap)) cause batch := by
      simp
    have hbeq : (atkSnap.id == some aid) = true := by
      rw [hid]
      cases aid with
      | mk raw => exact Nat.beq_refl raw
    simp only [hlast, isCombatBoundary, Bool.false_eq_true, ↓reduceIte, hbeq, hatk, Bool.and_self]
  simpa [Array.size_push] using hgo

private theorem findLastAttackDepartureThisCombat_push_leftBattlefield
    (evs : Array GameEvent) (turn : Nat) (atkSnap after : EventObject) (toZ : Zone)
    (verb : ZoneVerb) (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition)
    (cause : EventCause) (batch : Option BatchId) (aid : ObjectId)
    (hid : atkSnap.id = some aid) (hatk : atkSnap.attacking = true) (hne : toZ ≠ .battlefield) :
    findLastAttackDepartureThisCombat
      (evs.push (.rules turn (.zone (.moved atkSnap after .battlefield toZ verb actor entersWith libPos false)) cause batch)) aid =
      some (evs.size, batch, atkSnap) := by
  unfold findLastAttackDepartureThisCombat
  have hgo : findLastAttackDepartureThisCombat.go
      (evs.push (.rules turn (.zone (.moved atkSnap after .battlefield toZ verb actor entersWith libPos false)) cause batch))
      aid (evs.size + 1) (by simp) = some (evs.size, batch, atkSnap) := by
    rw [findLastAttackDepartureThisCombat.go.eq_def]
    have hlast : (evs.push (.rules turn (.zone (.moved atkSnap after .battlefield toZ verb actor entersWith libPos false)) cause batch))[evs.size]'(by simp) =
        .rules turn (.zone (.moved atkSnap after .battlefield toZ verb actor entersWith libPos false)) cause batch := by
      simp
    have hbeq : (atkSnap.id == some aid) = true := by
      rw [hid]
      cases aid with
      | mk raw => exact Nat.beq_refl raw
    have htoZ : (toZ != Zone.battlefield) = true := by
      cases toZ <;> first | exact absurd rfl hne | rfl
    simp only [hlast, isCombatBoundary, Bool.false_eq_true, ↓reduceIte, hbeq, htoZ, hatk, Bool.and_self]
  simpa [Array.size_push] using hgo

/-- CR 506.2 / CR 508.5 / CR 800.4a: For an unattached live creature on the battlefield currently
attacking player `d`, `evalPlayerWith ops g env .defendingPlayer` evaluates to `#[d]` when `d` is
still in the game, and to `#[]` when `d` has left the game. -/
theorem evalPlayerWith_defendingPlayer_live_player (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid : ObjectId) (src : GameObject) (d : PlayerId)
    (hsrcObj : ops.sourceObj? = none)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none) (htgt : src.status.attackingTarget = some (.player d)) :
    evalPlayerWith ops g env .defendingPlayer =
      if g.stillInGame d then #[d] else #[] := by
  unfold evalPlayerWith defaultEvalFuel
  rw [evalPlayerFuel.eq_def]
  change evalPlayerLeaf ops g env (boardState g env) .defendingPlayer = _
  unfold evalPlayerLeaf evalDefendingPlayer sourceViewWith? resolveObjectView? boardState
  simp only [hsrcObj, hlki, hlb, hsid, hlive, Option.getD_none, Array.find?_empty, Option.map_none,
    viewAttachedTo?, hunatt, Option.bind_none, defOfObjectView, hbf, hatk, Bool.and_self,
    ↓reduceIte, htgt, liveAttackTargetDefending]
  cases hliveD : g.stillInGame d <;> simp [hliveD]

/-- CR 506.2 / CR 508.5: For an unattached live creature on the battlefield attacking a live
battlefield planeswalker `pw` (with no prior combat departures in `g.events = #[]`) controlled by
a living opponent `dp`, `evalPlayerWith ops g env .defendingPlayer` evaluates to `#[dp]`. -/
theorem evalPlayerWith_defendingPlayer_live_planeswalker (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid pwId : ObjectId) (src pw : GameObject) (dp : PlayerId)
    (hsrcObj : ops.sourceObj? = none)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none)
    (htgt : src.status.attackingTarget = some (.planeswalker pwId))
    (hevs : g.events = #[])
    (hpwFind : g.findObject? pwId = some pw) (hpwBf : pw.isOnBattlefield = true)
    (hpwType : g.isPlaneswalker pw = true) (hpwCtrl : g.controllerOf pw = some dp)
    (hopp : g.isLivingOpponentOf ((g.controllerOf src).getD src.owner) dp = true)
    (hdpLive : g.stillInGame dp = true) :
    evalPlayerWith ops g env .defendingPlayer = #[dp] := by
  unfold evalPlayerWith defaultEvalFuel
  rw [evalPlayerFuel.eq_def]
  change evalPlayerLeaf ops g env (boardState g env) .defendingPlayer = _
  unfold evalPlayerLeaf evalDefendingPlayer sourceViewWith? resolveObjectView? boardState
  simp only [hsrcObj, hlki, hlb, hsid, hlive, Option.getD_none, Array.find?_empty, Option.map_none,
    viewAttachedTo?, hunatt, Option.bind_none, defOfObjectView, hbf, hatk, Bool.and_self,
    ↓reduceIte, htgt, liveAttackTargetDefending, hevs, Array.size_empty]
  have hlc : leftCombatInWindow #[] pwId
      ((some src.id).bind (findAttackStartThisCombatBefore #[] · 0)) 0 = false := rfl
  simp only [hlc, Bool.false_eq_true, ↓reduceIte, hpwFind, hpwBf, hpwType, Bool.and_self,
    hpwCtrl, hopp, hdpLive]

/-- CR 506.4c / CR 508.5: When the planeswalker being attacked by a live creature on the
battlefield is removed from combat (recorded as `.removedFromCombat pwSnap` at the end of
`g.events`) while the attacker remains in combat, there is no defending player (`#[]`). -/
theorem evalPlayerWith_defendingPlayer_live_planeswalker_removed (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid pwId : ObjectId) (src : GameObject)
    (evs : Array GameEvent) (turn : Nat) (pwSnap : EventObject)
    (cause : EventCause) (batch : Option BatchId)
    (hsrcObj : ops.sourceObj? = none)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none)
    (htgt : src.status.attackingTarget = some (.planeswalker pwId))
    (hevs : g.events = evs.push (.rules turn (.combat (.removedFromCombat pwSnap)) cause batch))
    (hpwSnap : pwSnap.id = some pwId) :
    evalPlayerWith ops g env .defendingPlayer = #[] := by
  unfold evalPlayerWith defaultEvalFuel
  rw [evalPlayerFuel.eq_def]
  change evalPlayerLeaf ops g env (boardState g env) .defendingPlayer = _
  unfold evalPlayerLeaf evalDefendingPlayer sourceViewWith? resolveObjectView? boardState
  simp only [hsrcObj, hlki, hlb, hsid, hlive, Option.getD_none, Array.find?_empty, Option.map_none,
    viewAttachedTo?, hunatt, Option.bind_none, defOfObjectView, hbf, hatk, Bool.and_self,
    ↓reduceIte, htgt, liveAttackTargetDefending, hevs, Array.size_push]
  have hlc : leftCombatInWindow
      (evs.push (.rules turn (.combat (.removedFromCombat pwSnap)) cause batch))
      pwId
      ((some src.id).bind (findAttackStartThisCombatBefore
        (evs.push (.rules turn (.combat (.removedFromCombat pwSnap)) cause batch)) · (evs.size + 1)))
      (evs.size + 1) none = true :=
    leftCombatInWindow_push_removedFromCombat evs turn pwSnap cause batch pwId _ hpwSnap
      (fun s hs => findAttackStartThisCombatBefore_push_removedFromCombat_lt
        evs turn pwSnap cause batch src.id s hs)
  simp only [hlc, ↓reduceIte]

/-- CR 310.9d / CR 506.2 / CR 508.5: For an unattached live creature on the battlefield attacking a
live battlefield battle `b` (with no prior combat departures in `g.events = #[]`) whose protector
(or controller fallback) is living opponent `dp`, `evalPlayerWith ops g env .defendingPlayer`
evaluates to `#[dp]`. -/
theorem evalPlayerWith_defendingPlayer_live_battle (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid bId : ObjectId) (src b : GameObject) (dp : PlayerId)
    (hsrcObj : ops.sourceObj? = none)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none)
    (htgt : src.status.attackingTarget = some (.battle bId))
    (hevs : g.events = #[])
    (hbFind : g.findObject? bId = some b) (hbBf : b.isOnBattlefield = true)
    (hbType : g.isBattle b = true)
    (hbProt : b.status.protector.orElse (fun _ => g.controllerOf b) = some dp)
    (hopp : g.isLivingOpponentOf ((g.controllerOf src).getD src.owner) dp = true)
    (hdpLive : g.stillInGame dp = true) :
    evalPlayerWith ops g env .defendingPlayer = #[dp] := by
  unfold evalPlayerWith defaultEvalFuel
  rw [evalPlayerFuel.eq_def]
  change evalPlayerLeaf ops g env (boardState g env) .defendingPlayer = _
  unfold evalPlayerLeaf evalDefendingPlayer sourceViewWith? resolveObjectView? boardState
  simp only [hsrcObj, hlki, hlb, hsid, hlive, Option.getD_none, Array.find?_empty, Option.map_none,
    viewAttachedTo?, hunatt, Option.bind_none, defOfObjectView, hbf, hatk, Bool.and_self,
    ↓reduceIte, htgt, liveAttackTargetDefending, hevs, Array.size_empty]
  have hlc : leftCombatInWindow #[] bId
      ((some src.id).bind (findAttackStartThisCombatBefore #[] · 0)) 0 = false := rfl
  simp only [hlc, Bool.false_eq_true, ↓reduceIte, hbFind, hbBf, hbType, Bool.and_self,
    hbProt, hopp, hdpLive]

/-- CR 310.9d / CR 506.4c / CR 508.5: When the battle being attacked by a live creature on the
battlefield is removed from combat (recorded as `.removedFromCombat bSnap` at the end of
`g.events`) while the attacker remains in combat, there is no defending player (`#[]`). -/
theorem evalPlayerWith_defendingPlayer_live_battle_removed (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid bId : ObjectId) (src : GameObject)
    (evs : Array GameEvent) (turn : Nat) (bSnap : EventObject)
    (cause : EventCause) (batch : Option BatchId)
    (hsrcObj : ops.sourceObj? = none)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none)
    (htgt : src.status.attackingTarget = some (.battle bId))
    (hevs : g.events = evs.push (.rules turn (.combat (.removedFromCombat bSnap)) cause batch))
    (hbSnap : bSnap.id = some bId) :
    evalPlayerWith ops g env .defendingPlayer = #[] := by
  unfold evalPlayerWith defaultEvalFuel
  rw [evalPlayerFuel.eq_def]
  change evalPlayerLeaf ops g env (boardState g env) .defendingPlayer = _
  unfold evalPlayerLeaf evalDefendingPlayer sourceViewWith? resolveObjectView? boardState
  simp only [hsrcObj, hlki, hlb, hsid, hlive, Option.getD_none, Array.find?_empty, Option.map_none,
    viewAttachedTo?, hunatt, Option.bind_none, defOfObjectView, hbf, hatk, Bool.and_self,
    ↓reduceIte, htgt, liveAttackTargetDefending, hevs, Array.size_push]
  have hlc : leftCombatInWindow
      (evs.push (.rules turn (.combat (.removedFromCombat bSnap)) cause batch))
      bId
      ((some src.id).bind (findAttackStartThisCombatBefore
        (evs.push (.rules turn (.combat (.removedFromCombat bSnap)) cause batch)) · (evs.size + 1)))
      (evs.size + 1) none = true :=
    leftCombatInWindow_push_removedFromCombat evs turn bSnap cause batch bId _ hbSnap
      (fun s hs => findAttackStartThisCombatBefore_push_removedFromCombat_lt
        evs turn bSnap cause batch src.id s hs)
  simp only [hlc, ↓reduceIte]

/-- CR 113.7a / CR 506.4 / CR 508.5 (second sentence) / CR 800.4a: When an unattached attacking
creature was removed from combat (`src.status.attacking = false`, with `.removedFromCombat atkSnap`
recorded at the end of `g.events` carrying `atkSnap.attackingTarget = some (.player d)`),
`evalPlayerWith ops g env .defendingPlayer` still resolves to `#[d]` if `d` is still in the game
(and `#[]` if `d` has left the game). -/
theorem evalPlayerWith_defendingPlayer_removedFromCombat_player (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid : ObjectId) (src : GameObject) (d : PlayerId)
    (evs : Array GameEvent) (turn : Nat) (atkSnap : EventObject)
    (cause : EventCause) (batch : Option BatchId)
    (hsrcObj : ops.sourceObj? = none)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hsrcId : src.id = sid) (hnotAtk : src.status.attacking = false)
    (hnotLki : src.isLkiSnapshot = false) (hunatt : src.attachedTo = none)
    (hevs : g.events = evs.push (.rules turn (.combat (.removedFromCombat atkSnap)) cause batch))
    (hsnapId : atkSnap.id = some sid) (hsnapAtk : atkSnap.attacking = true)
    (hsnapTgt : atkSnap.attackingTarget = some (.player d)) :
    evalPlayerWith ops g env .defendingPlayer =
      if g.stillInGame d then #[d] else #[] := by
  unfold evalPlayerWith defaultEvalFuel
  rw [evalPlayerFuel.eq_def]
  change evalPlayerLeaf ops g env (boardState g env) .defendingPlayer = _
  unfold evalPlayerLeaf evalDefendingPlayer sourceViewWith? resolveObjectView? boardState
  simp only [hsrcObj, hlki, hlb, hsid, hlive, Option.getD_none, Array.find?_empty, Option.map_none,
    viewAttachedTo?, hunatt, Option.bind_none, defOfObjectView, hnotAtk, Bool.and_false,
    hnotLki, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsrcId, hevs,
    findLastAttackDepartureThisCombat_push_removedFromCombat evs turn atkSnap cause batch sid hsnapId hsnapAtk,
    departedAttackTargetDefending, hsnapTgt]
  cases hliveD : g.stillInGame d <;> simp [hliveD]

/-- CR 113.7a / CR 400.7 / CR 508.5 (second sentence) / CR 608.2h / CR 800.4a: When an attacking
creature left the battlefield before resolution (`g.findLiveSourceObject? sid = none`, with a
primary battlefield-leaving `ZoneEvent.moved atkSnap ... .battlefield toZ ...` at the end of
`g.events` carrying `atkSnap.attackingTarget = some (.player d)`, and any LKI view preserving
`id = some sid` and `attachedTo = none`), `evalPlayerWith ops g env .defendingPlayer` still
resolves to `#[d]` if `d` is still in the game (and `#[]` if `d` has left the game). -/
theorem evalPlayerWith_defendingPlayer_leftBattlefield_player (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid : ObjectId) (d : PlayerId)
    (evs : Array GameEvent) (turn : Nat) (atkSnap after : EventObject) (toZ : Zone)
    (verb : ZoneVerb) (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition)
    (cause : EventCause) (batch : Option BatchId)
    (hsrcObj : ops.sourceObj? = none)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hnone : g.findLiveSourceObject? sid = none)
    (hlkiSnap : ∀ eo, env.lkiOf? sid = some eo ∨ g.lastKnownBefore? sid = some eo →
      eo.id = some sid ∧ eo.attachedTo = none)
    (hevs : g.events = evs.push
      (.rules turn (.zone (.moved atkSnap after .battlefield toZ verb actor entersWith libPos false)) cause batch))
    (hsnapId : atkSnap.id = some sid) (hsnapAtk : atkSnap.attacking = true)
    (htoZ : toZ ≠ .battlefield)
    (hsnapTgt : atkSnap.attackingTarget = some (.player d)) :
    evalPlayerWith ops g env .defendingPlayer =
      if g.stillInGame d then #[d] else #[] := by
  have hdep := findLastAttackDepartureThisCombat_push_leftBattlefield
    evs turn atkSnap after toZ verb actor entersWith libPos cause batch sid hsnapId hsnapAtk htoZ
  unfold evalPlayerWith defaultEvalFuel
  rw [evalPlayerFuel.eq_def]
  change evalPlayerLeaf ops g env (boardState g env) .defendingPlayer = _
  unfold evalPlayerLeaf evalDefendingPlayer sourceViewWith? resolveObjectView? boardState
  simp only [hsrcObj, hlki, hlb, hsid, hnone, Option.getD_none, Array.find?_empty, Option.map_none]
  cases hlki1 : env.lkiOf? sid with
  | some eo =>
    rcases hlkiSnap eo (Or.inl hlki1) with ⟨heoId, heoAtt⟩
    simp only [viewAttachedTo?, heoAtt, Option.bind_none, defOfObjectView, heoId, Option.bind_some,
      hevs, hdep, Option.map_some, departedAttackTargetDefending, hsnapTgt]
    cases hliveD : g.stillInGame d <;> simp [hliveD]
  | none =>
    cases hlki2 : g.lastKnownBefore? sid with
    | some eo =>
      rcases hlkiSnap eo (Or.inr hlki2) with ⟨heoId, heoAtt⟩
      simp only [Option.map_some, viewAttachedTo?, heoAtt, Option.bind_none, defOfObjectView,
        heoId, Option.bind_some, hevs, hdep, departedAttackTargetDefending, hsnapTgt]
      cases hliveD : g.stillInGame d <;> simp [hliveD]
    | none =>
      simp only [Option.map_none, Option.bind_some, hevs, hdep, Option.map_some,
        departedAttackTargetDefending, hsnapTgt]
      cases hliveD : g.stillInGame d <;> simp [hliveD]

private theorem evalValueFuel_aggregate_count_battlefield_pred (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (pred : ObjectPred) (fuel : Nat)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true)
    (hph : predMentionsPhasedOut pred = false)
    (hatt : attachedToHostExprs pred = #[])
    (hhoist : predHasHoistableRefs pred = false) :
    evalValueFuel ops g env (.aggregate .count .one (.inZones .battlefield pred)) (fuel + 3) =
      Int.ofNat (g.battlefield.filter (fun o =>
        evalObjectPredFuel ops g env (.live o) pred {} fuel)).size := by
  rw [evalValueFuel.eq_def]
  change evalValueFromObjViews ops (boardState g env) env
      (.aggregate .count .one (.inZones .battlefield pred))
      (evalObjectsFuel ops g env (.inZones .battlefield pred) (fuel + 2)) = _
  unfold evalValueFromObjViews evalAggregateViews
  dsimp only
  have hst : boardState g env = g := by simp [boardState, hlb]
  rw [evalObjectsFuel.eq_def]
  change Int.ofNat (evalInZonesFuel ops g env #[.battlefield] false
    ((boardState g env).players.map (·.id)) pred (fun _ => true) (fuel + 1)).size = _
  rw [evalInZonesFuel.eq_def]
  dsimp only
  have hcb : (#[ZoneKind.battlefield].contains ZoneKind.battlefield) = true := by simp; rfl
  rw [hst, hph, hcb, hatt, hhoist]
  simp only [Bool.not_false, Bool.true_and, ↓reduceIte, Array.isEmpty_empty,
    collectInZonesCandidates_battlefield_clean ops g env _ hlki hok,
    Bool.and_false, Bool.false_eq_true]
  cases hbf : (g.battlefield.map ObjectView.live).isEmpty with
  | true =>
    have hempty : g.battlefield.map ObjectView.live = #[] := Array.isEmpty_iff.mp hbf
    have hsz0 : g.battlefield.size = 0 := by
      have h1 := congrArg Array.size hempty
      simpa using h1
    have hbf0 : g.battlefield = #[] := Array.eq_empty_of_size_eq_zero hsz0
    simp [hbf0]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.true_or, Bool.not_true]
    have hsz : (#[ZoneKind.battlefield].size == 1) = true := rfl
    simp only [hsz, ↓reduceIte]
    congr 1
    rw [Array.filter_map, Array.size_map]
    rfl

private theorem predMentionsPhasedOut_rampage_pred :
    predMentionsPhasedOut (.all #[.hasType .creature, .combatRole (.blockingObject .this)]) = false :=
  predMentionsPhasedOut_all_two _ _
    (by rw [predMentionsPhasedOut.eq_def])
    (by rw [predMentionsPhasedOut.eq_def])

private theorem attachedToHostExprs_rampage_pred :
    attachedToHostExprs (.all #[.hasType .creature, .combatRole (.blockingObject .this)]) = #[] :=
  attachedToHostExprs_all_two _ _
    (by rw [attachedToHostExprs.eq_def])
    (by rw [attachedToHostExprs.eq_def])

private theorem predHasHoistableRefs_rampage_pred :
    predHasHoistableRefs (.all #[.hasType .creature, .combatRole (.blockingObject .this)]) = false :=
  predHasHoistableRefs_all_two _ _
    (by rw [predHasHoistableRefs.eq_def])
    (by rw [predHasHoistableRefs.eq_def])

private theorem evalValueWith_rampage_bonus_unfold (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (n : Nat) :
    evalValueWith ops g env
      (.binary .mul (.const (Int.ofNat n))
        (.binary .max (.const 0)
          (.binary .sub
            (.aggregate .count .one
              (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
            (.const 1)))) =
      Int.ofNat n * Max.max (0 : Int)
        (evalValueFuel ops g env
          (.aggregate .count .one
            (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)]))) 4093 - 1) := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change ArithOp.mul.eval
    (evalValueFuel ops g env (.const (Int.ofNat n)) 4095)
    (evalValueFuel ops g env
      (.binary .max (.const 0)
        (.binary .sub
          (.aggregate .count .one
            (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
          (.const 1))) 4095) = _
  have hcN : evalValueFuel ops g env (.const (Int.ofNat n)) 4095 = Int.ofNat n := by
    rw [evalValueFuel.eq_def]; rfl
  rw [hcN, evalValueFuel.eq_def]
  change ArithOp.mul.eval (Int.ofNat n)
    (ArithOp.max.eval
      (evalValueFuel ops g env (.const 0) 4094)
      (evalValueFuel ops g env
        (.binary .sub
          (.aggregate .count .one
            (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
          (.const 1)) 4094)) = _
  have hc0 : evalValueFuel ops g env (.const 0) 4094 = 0 := by
    rw [evalValueFuel.eq_def]; rfl
  rw [hc0, evalValueFuel.eq_def]
  change ArithOp.mul.eval (Int.ofNat n)
    (ArithOp.max.eval 0
      (ArithOp.sub.eval
        (evalValueFuel ops g env
          (.aggregate .count .one
            (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)]))) 4093)
        (evalValueFuel ops g env (.const 1) 4093))) = _
  have hc1 : evalValueFuel ops g env (.const 1) 4093 = 1 := by
    rw [evalValueFuel.eq_def]; rfl
  rw [hc1]
  rfl

private theorem objectId_beq_comm_ev (a b : ObjectId) : (a == b) = (b == a) := by
  cases a; cases b; rename_i i j
  change (i == j) = (j == i)
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun heq => h heq.symm
    simp [beq_false_of_ne h, beq_false_of_ne h']

private theorem viewBlockingAnyIn_singleton_ev (o : GameObject) (aid : ObjectId) :
    viewBlockingAnyIn (.live o) #[aid] = o.status.blocking.contains aid := by
  unfold viewBlockingAnyIn Array.contains
  dsimp only
  have hfn : (fun a => (#[aid] : Array ObjectId).any (fun x => a == x)) = (fun a => aid == a) := by
    funext a
    rw [← Array.any_toList]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    exact objectId_beq_comm_ev a aid
  change o.status.blocking.any (fun a => (#[aid] : Array ObjectId).any (fun x => a == x)) =
    o.status.blocking.any (fun x => aid == x)
  rw [hfn]

private theorem viewBlockingAnyIn_empty_ev (o : GameObject) :
    viewBlockingAnyIn (.live o) #[] = false := by
  unfold viewBlockingAnyIn
  dsimp only
  have hfn : (#[] : Array ObjectId).contains = (fun _ => false) := by
    funext x
    simp [Array.contains]
  rw [hfn]
  simp only [← Array.any_toList]
  induction o.status.blocking.toList with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- CR 702.23a: `Rampage 0` unconditionally evaluates its P/T bonus to `0` regardless of game state
or blocker count. -/
theorem evalValueWith_rampage_bonus_zero (ops : CharacteristicOps) (g : Game) (env : EvalEnv) :
    evalValueWith ops g env
      (.binary .mul (.const (Int.ofNat 0))
        (.binary .max (.const 0)
          (.binary .sub
            (.aggregate .count .one
              (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
            (.const 1)))) = 0 := by
  rw [evalValueWith_rampage_bonus_unfold]
  simp

/-- CR 702.23a–b: A Rampage `N` bonus is always non-negative (`≥ 0`), clamping at `0` whenever fewer
than two creatures are blocking `this`. -/
theorem evalValueWith_rampage_bonus_nonneg (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (n : Nat) :
    0 ≤ evalValueWith ops g env
      (.binary .mul (.const (Int.ofNat n))
        (.binary .max (.const 0)
          (.binary .sub
            (.aggregate .count .one
              (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
            (.const 1)))) := by
  rw [evalValueWith_rampage_bonus_unfold]
  exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.le_max_left 0 _)

/-- CR 702.23a–b / CR 110.1 / CR 509.1g / CR 702.26b: When the Rampage source `src` is live and
attacking on the battlefield, evaluating the Rampage `N` bonus counts the exact number of phased-in
battlefield creatures blocking `src.id` (`(g.types o).contains .creature && o.status.blocking.contains src.id`)
and computes `Int.ofNat n * Max.max 0 (Int.ofNat count - 1)`. -/
theorem evalValueWith_rampage_bonus_live_attacking (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid : ObjectId) (src : GameObject) (n : Nat)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) (hsrcObj : ops.sourceObj? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true) :
    evalValueWith ops g env
      (.binary .mul (.const (Int.ofNat n))
        (.binary .max (.const 0)
          (.binary .sub
            (.aggregate .count .one
              (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
            (.const 1)))) =
      Int.ofNat n * Max.max (0 : Int)
        (Int.ofNat (g.battlefield.filter (fun o =>
          (g.types o).contains .creature && o.status.blocking.contains src.id)).size - 1) := by
  rw [evalValueWith_rampage_bonus_unfold]
  rw [evalValueFuel_aggregate_count_battlefield_pred ops g env _ 4090 hlb hlki hok
    predMentionsPhasedOut_rampage_pred attachedToHostExprs_rampage_pred
    predHasHoistableRefs_rampage_pred]
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hthis : evalObjectsFuel ops g env .this 4087 = #[.live src] := by
    rw [evalObjectsFuel.eq_def]
    change resolveRefViewsWith ops g env .this = #[.live src]
    unfold resolveRefViewsWith resolveObjectView?
    simp [hsrcObj, hsid, hst, hlive, hlki]
  have hfn : (fun o => evalObjectPredFuel ops g env (.live o)
      (.all #[.hasType .creature, .combatRole (.blockingObject .this)]) {} 4090) =
      (fun o => (g.types o).contains .creature && o.status.blocking.contains src.id) := by
    funext o
    rw [evalObjectPredFuel_all_two ops g env (.live o)
      (.hasType .creature) (.combatRole (.blockingObject .this)) {} 4089]
    have ht : evalObjectPredFuel ops g env (.live o) (.hasType .creature) {} 4089 =
        (g.types o).contains .creature := by
      rw [evalObjectPredFuel.eq_def]; simp [evalObjectPredLeaf, viewTypes, hst]
    have hblk : evalObjectPredFuel ops g env (.live o)
        (.combatRole (.blockingObject .this)) {} 4089 =
        o.status.blocking.contains src.id := by
      rw [evalObjectPredFuel.eq_def]
      change evalCombatRoleFuel ops g env (boardState g env) (.live o) (.blockingObject .this) 4088 = _
      rw [hst, evalCombatRoleFuel.eq_def]
      dsimp only
      rw [hthis]
      simp [evalCombatRoleLeaf, hatk, hbf, viewBlockingAnyIn_singleton_ev]
    rw [ht, hblk]
  rw [hfn]

/-- CR 702.23a–b / CR 506.4 / CR 509.1g: When the Rampage source `src` has been removed from combat
(`src.status.attacking = false`, `src.lkiLayer6 = none`) while remaining on the battlefield, no
creature counts as blocking `src` even if blockers still retain `src.id` in `status.blocking`, so
the Rampage `N` bonus evaluates to `0`. -/
theorem evalValueWith_rampage_bonus_not_attacking (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid : ObjectId) (src : GameObject) (n : Nat)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) (hsrcObj : ops.sourceObj? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hnotAtk : src.status.attacking = false) (hnoLki : src.lkiLayer6 = none) :
    evalValueWith ops g env
      (.binary .mul (.const (Int.ofNat n))
        (.binary .max (.const 0)
          (.binary .sub
            (.aggregate .count .one
              (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
            (.const 1)))) = 0 := by
  rw [evalValueWith_rampage_bonus_unfold]
  rw [evalValueFuel_aggregate_count_battlefield_pred ops g env _ 4090 hlb hlki hok
    predMentionsPhasedOut_rampage_pred attachedToHostExprs_rampage_pred
    predHasHoistableRefs_rampage_pred]
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hthis : evalObjectsFuel ops g env .this 4087 = #[.live src] := by
    rw [evalObjectsFuel.eq_def]
    change resolveRefViewsWith ops g env .this = #[.live src]
    unfold resolveRefViewsWith resolveObjectView?
    simp [hsrcObj, hsid, hst, hlive, hlki]
  have hfn : (fun o => evalObjectPredFuel ops g env (.live o)
      (.all #[.hasType .creature, .combatRole (.blockingObject .this)]) {} 4090) =
      (fun _ => false) := by
    funext o
    rw [evalObjectPredFuel_all_two ops g env (.live o)
      (.hasType .creature) (.combatRole (.blockingObject .this)) {} 4089]
    have hblk : evalObjectPredFuel ops g env (.live o)
        (.combatRole (.blockingObject .this)) {} 4089 = false := by
      rw [evalObjectPredFuel.eq_def]
      change evalCombatRoleFuel ops g env (boardState g env) (.live o) (.blockingObject .this) 4088 = false
      rw [hst, evalCombatRoleFuel.eq_def]
      dsimp only
      rw [hthis]
      simp [evalCombatRoleLeaf, hnotAtk, hnoLki, viewBlockingAnyIn_empty_ev]
    rw [hblk, Bool.and_false]
  rw [hfn]
  have hflt : (g.battlefield.filter (fun _ => false)).size = 0 := by
    rw [← Array.length_toList, Array.toList_filter]
    induction g.battlefield.toList with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [hflt]
  have hmax : Max.max (0 : Int) ((Int.ofNat 0) - 1) = 0 := by decide
  rw [hmax, Int.mul_zero]

/-- CR 702.23a–b / CR 702.26b / CR 400.7: When `src` is not on the battlefield (e.g., phased out or
in another zone with `src.isLkiSnapshot = false`), no creature counts as blocking `src`, so the
Rampage `N` bonus evaluates to `0`. -/
theorem evalValueWith_rampage_bonus_not_on_battlefield (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid : ObjectId) (src : GameObject) (n : Nat)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) (hsrcObj : ops.sourceObj? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hnotBf : src.isOnBattlefield = false) (hnotLki : src.isLkiSnapshot = false) :
    evalValueWith ops g env
      (.binary .mul (.const (Int.ofNat n))
        (.binary .max (.const 0)
          (.binary .sub
            (.aggregate .count .one
              (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
            (.const 1)))) = 0 := by
  rw [evalValueWith_rampage_bonus_unfold]
  rw [evalValueFuel_aggregate_count_battlefield_pred ops g env _ 4090 hlb hlki hok
    predMentionsPhasedOut_rampage_pred attachedToHostExprs_rampage_pred
    predHasHoistableRefs_rampage_pred]
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hthis : evalObjectsFuel ops g env .this 4087 = #[.live src] := by
    rw [evalObjectsFuel.eq_def]
    change resolveRefViewsWith ops g env .this = #[.live src]
    unfold resolveRefViewsWith resolveObjectView?
    simp [hsrcObj, hsid, hst, hlive, hlki]
  have hfn : (fun o => evalObjectPredFuel ops g env (.live o)
      (.all #[.hasType .creature, .combatRole (.blockingObject .this)]) {} 4090) =
      (fun _ => false) := by
    funext o
    rw [evalObjectPredFuel_all_two ops g env (.live o)
      (.hasType .creature) (.combatRole (.blockingObject .this)) {} 4089]
    have hblk : evalObjectPredFuel ops g env (.live o)
        (.combatRole (.blockingObject .this)) {} 4089 = false := by
      rw [evalObjectPredFuel.eq_def]
      change evalCombatRoleFuel ops g env (boardState g env) (.live o) (.blockingObject .this) 4088 = false
      rw [hst, evalCombatRoleFuel.eq_def]
      dsimp only
      rw [hthis]
      cases h : evalCombatRoleLeaf g (.live src) .attacking <;>
        simp [h, hnotBf, hnotLki, viewBlockingAnyIn_empty_ev]
    rw [hblk, Bool.and_false]
  rw [hfn]
  have hflt : (g.battlefield.filter (fun _ => false)).size = 0 := by
    rw [← Array.length_toList, Array.toList_filter]
    induction g.battlefield.toList with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [hflt]
  have hmax : Max.max (0 : Int) ((Int.ofNat 0) - 1) = 0 := by decide
  rw [hmax, Int.mul_zero]

/-- `candidateView?` has no effect on Rampage's blocking-creature bonus expression (which uses
only `.this`, never `.candidate`). -/
theorem evalValueWith_rampage_bonus_candidateView (ops : CharacteristicOps)
    (cv : Option ObjectView) (g : Game) (env : EvalEnv) (n : Nat)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) :
    evalValueWith { ops with candidateView? := cv } g env
      (.binary .mul (.const (Int.ofNat n))
        (.binary .max (.const 0)
          (.binary .sub
            (.aggregate .count .one
              (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
            (.const 1)))) =
    evalValueWith ops g env
      (.binary .mul (.const (Int.ofNat n))
        (.binary .max (.const 0)
          (.binary .sub
            (.aggregate .count .one
              (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
            (.const 1)))) := by
  rw [evalValueWith_rampage_bonus_unfold, evalValueWith_rampage_bonus_unfold]
  rw [evalValueFuel_aggregate_count_battlefield_pred { ops with candidateView? := cv } g env _ 4090 hlb hlki hok
    predMentionsPhasedOut_rampage_pred attachedToHostExprs_rampage_pred predHasHoistableRefs_rampage_pred]
  rw [evalValueFuel_aggregate_count_battlefield_pred ops g env _ 4090 hlb hlki hok
    predMentionsPhasedOut_rampage_pred attachedToHostExprs_rampage_pred predHasHoistableRefs_rampage_pred]
  have hfn :
      (fun o => evalObjectPredFuel { ops with candidateView? := cv } g env (.live o)
        (.all #[.hasType .creature, .combatRole (.blockingObject .this)]) {} 4090) =
      (fun o => evalObjectPredFuel ops g env (.live o)
        (.all #[.hasType .creature, .combatRole (.blockingObject .this)]) {} 4090) := by
    funext o
    rw [evalObjectPredFuel_all_two, evalObjectPredFuel_all_two]
    have ht : evalObjectPredFuel { ops with candidateView? := cv } g env (.live o) (.hasType .creature) {} 4089 =
        evalObjectPredFuel ops g env (.live o) (.hasType .creature) {} 4089 := by
      rw [evalObjectPredFuel.eq_def, evalObjectPredFuel.eq_def]; rfl
    have hblk : evalObjectPredFuel { ops with candidateView? := cv } g env (.live o) (.combatRole (.blockingObject .this)) {} 4089 =
        evalObjectPredFuel ops g env (.live o) (.combatRole (.blockingObject .this)) {} 4089 := by
      rw [evalObjectPredFuel.eq_def, evalObjectPredFuel.eq_def]
      change evalCombatRoleFuel { ops with candidateView? := cv } g env (boardState g env) (.live o) (.blockingObject .this) 4088 =
        evalCombatRoleFuel ops g env (boardState g env) (.live o) (.blockingObject .this) 4088
      rw [evalCombatRoleFuel.eq_def, evalCombatRoleFuel.eq_def]
      dsimp only
      have hthis : evalObjectsFuel { ops with candidateView? := cv } g env .this 4087 =
          evalObjectsFuel ops g env .this 4087 := by
        rw [evalObjectsFuel.eq_def, evalObjectsFuel.eq_def]; rfl
      rw [hthis]
    rw [ht, hblk]
  rw [hfn]

private theorem predMentionsPhasedOut_battleCry_pred :
    predMentionsPhasedOut
      (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking]) = false := by
  rw [predMentionsPhasedOut]
  have h1 : predMentionsPhasedOut (.otherThan .this) = false := by rw [predMentionsPhasedOut.eq_def]
  have h2 : predMentionsPhasedOut (.hasType .creature) = false := by rw [predMentionsPhasedOut.eq_def]
  have h3 : predMentionsPhasedOut (.combatRole .attacking) = false := by rw [predMentionsPhasedOut.eq_def]
  simp [h1, h2, h3]

private theorem attachedToHostExprs_battleCry_pred :
    attachedToHostExprs
      (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking]) = #[] := by
  rw [attachedToHostExprs]
  have h1 : attachedToHostExprs (.otherThan .this) = #[] := by rw [attachedToHostExprs.eq_def]
  have h2 : attachedToHostExprs (.hasType .creature) = #[] := by rw [attachedToHostExprs.eq_def]
  have h3 : attachedToHostExprs (.combatRole .attacking) = #[] := by rw [attachedToHostExprs.eq_def]
  simp [h1, h2, h3]

private theorem collectHoistableRefs_battleCry_pred :
    collectHoistableRefs
      (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking]) #[] #[] =
      (#[.this], #[]) := by
  rw [collectHoistableRefs]
  have h1 : collectHoistableRefs (.otherThan .this) #[] #[] = (#[.this], #[]) := by
    rw [collectHoistableRefs]; simp [pushUnique]
  have h2 : collectHoistableRefs (.hasType .creature) #[.this] #[] = (#[.this], #[]) := by
    rw [collectHoistableRefs.eq_def]
  have h3 : collectHoistableRefs (.combatRole .attacking) #[.this] #[] = (#[.this], #[]) := by
    rw [collectHoistableRefs.eq_def]
  simp [h1, h2, h3]

private theorem evalObjectPredFuel_battleCry_pred_hoist (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (o : GameObject) (hoist : HoistedPredCtx) (fuel : Nat)
    (hlb : env.lookBackState? = none)
    (hcache : ∀ k cached, hoist.sameAsRefs.find? (·.1 == .this) = some (k, cached) →
      cached = resolveRefIdsWith ops g env .this) :
    evalObjectPredFuel ops g env (.live o)
      (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking]) hoist (fuel + 3) =
      (!(resolveRefIdsWith ops g env .this).contains o.id &&
        (g.types o).contains .creature &&
        (o.status.attacking || o.lkiLayer6.any (·.attacking))) := by
  have hst : boardState g env = g := by simp [boardState, hlb]
  rw [evalObjectPredFuel_all_three ops g env (.live o)
    (.otherThan .this) (.hasType .creature) (.combatRole .attacking) hoist (fuel + 2)]
  have h1 : evalObjectPredFuel ops g env (.live o) (.otherThan .this) hoist (fuel + 2) =
      !(resolveRefIdsWith ops g env .this).contains o.id := by
    rw [evalObjectPredFuel.eq_def]
    change evalObjectPredLeaf ops g env (boardState g env) (.live o) hoist (.otherThan .this) = _
    unfold evalObjectPredLeaf
    dsimp only [ObjectView.id?]
    cases hf : hoist.sameAsRefs.find? (·.1 == .this) with
    | none => simp only [Bool.not_false, Bool.and_true]
    | some p =>
      rcases p with ⟨k, cached⟩
      simp only [hcache k cached hf, Bool.not_false, Bool.and_true]
  have h2 : evalObjectPredFuel ops g env (.live o) (.hasType .creature) hoist (fuel + 2) =
      (g.types o).contains .creature := by
    rw [evalObjectPredFuel.eq_def]
    simp [evalObjectPredLeaf, viewTypes, hst]
  have h3 : evalObjectPredFuel ops g env (.live o) (.combatRole .attacking) hoist (fuel + 2) =
      (o.status.attacking || o.lkiLayer6.any (·.attacking)) := by
    rw [evalObjectPredFuel.eq_def]
    change evalCombatRoleFuel ops g env (boardState g env) (.live o) .attacking (fuel + 1) = _
    rw [evalCombatRoleFuel.eq_def]
    rfl
  rw [h1, h2, h3]

/-- CR 702.91a / CR 110.1 / CR 611.2c / CR 702.26b: Evaluating Battle cry's affected-creature
expression `.inZones .battlefield (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking])`
returns the exact array of phased-in battlefield creatures currently attacking whose `ObjectId` is
not in `resolveRefIdsWith ops g env .this` (independent of whether `hoist` is populated). -/
theorem evalObjectsWith_battleCry_affected (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) :
    evalObjectsWith ops g env
        (.inZones .battlefield (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking])) =
      (g.battlefield.filter (fun o =>
        !(resolveRefIdsWith ops g env .this).contains o.id &&
          (g.types o).contains .creature &&
          (o.status.attacking || o.lkiLayer6.any (·.attacking)))).map ObjectView.live := by
  unfold evalObjectsWith defaultEvalFuel
  have hst : boardState g env = g := by simp [boardState, hlb]
  rw [evalObjectsFuel.eq_def]
  change evalInZonesFuel ops g env #[.battlefield] false ((boardState g env).players.map (·.id))
    (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking]) (fun _ => true) 4095 = _
  rw [evalInZonesFuel.eq_def]
  dsimp only
  have hcb : (#[ZoneKind.battlefield].contains ZoneKind.battlefield) = true := by simp; rfl
  rw [hst, predMentionsPhasedOut_battleCry_pred, hcb, attachedToHostExprs_battleCry_pred]
  simp only [Bool.not_false, Bool.true_and, ↓reduceIte, Array.isEmpty_empty,
    collectInZonesCandidates_battlefield_clean ops g env _ hlki hok]
  cases hbf : (g.battlefield.map ObjectView.live).isEmpty with
  | true =>
    have hempty : g.battlefield.map ObjectView.live = #[] := Array.isEmpty_iff.mp hbf
    have hsz0 : g.battlefield.size = 0 := by
      have h1 := congrArg Array.size hempty
      simpa using h1
    have hbf0 : g.battlefield = #[] := Array.eq_empty_of_size_eq_zero hsz0
    simp [hbf0]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.true_or, Bool.not_true]
    have hsz : (#[ZoneKind.battlefield].size == 1) = true := rfl
    simp only [hsz, ↓reduceIte]
    rw [Array.filter_map]
    congr 1
    congr 1
    funext o
    split
    · apply evalObjectPredFuel_battleCry_pred_hoist ops g env o _ 4091 hlb
      intro k cached hf
      rw [buildHoistedPredCtxFuel.eq_def] at hf
      dsimp only at hf
      rw [collectHoistableRefs_battleCry_pred] at hf
      have hbeq : (ObjectRef.this == ObjectRef.this) = true := rfl
      have hmap : Array.map (fun r => (r, resolveRefIdsWith ops g env r)) #[ObjectRef.this] =
          #[(ObjectRef.this, resolveRefIdsWith ops g env ObjectRef.this)] := by
        simp
      have hfind : (#[(ObjectRef.this, resolveRefIdsWith ops g env .this)].find?
          (fun x => x.1 == ObjectRef.this)) =
          some (.this, resolveRefIdsWith ops g env .this) := by
        simp [Array.find?, hbeq]
      dsimp only at hf
      rw [hmap, hfind] at hf
      injection hf with hp
      exact (Prod.mk.inj hp).2.symm
    · apply evalObjectPredFuel_battleCry_pred_hoist ops g env o {} 4091 hlb
      intro k cached hf
      simp [Array.find?] at hf

/-- CR 702.91a / CR 110.1 / CR 113.7a / CR 400.7 / CR 611.2c / CR 702.26b: When `ops.sourceObj? = none`
and `env.sourceId = some sid` (as in trigger-resolution `interpEnv`), Battle cry's affected-creature
expression evaluates to every phased-in battlefield creature currently attacking with `o.id != sid`,
whether `sid` is still on the battlefield, removed from combat, phased out, or has departed. -/
theorem evalObjectsWith_battleCry_affected_sourceId (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid : ObjectId)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true)
    (hsrcObj : ops.sourceObj? = none) (hsid : env.sourceId = some sid) :
    evalObjectsWith ops g env
        (.inZones .battlefield (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking])) =
      (g.battlefield.filter (fun o =>
        o.id != sid &&
          (g.types o).contains .creature &&
          (o.status.attacking || o.lkiLayer6.any (·.attacking)))).map ObjectView.live := by
  rw [evalObjectsWith_battleCry_affected ops g env hlb hlki hok]
  have href : resolveRefIdsWith ops g env .this = #[sid] := by
    unfold resolveRefIdsWith
    simp [hsrcObj, hsid]
  rw [href]
  congr 1
  congr 1
  funext o
  have hmem : (!((#[sid] : Array ObjectId).contains o.id)) = (o.id != sid) := by
    simp only [Array.contains, ← Array.any_toList, List.any_cons, List.any_nil, Bool.or_false, bne]
  rw [hmem]

private theorem forIn_list_foldl_id_topLib {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

private theorem forIn'_range_zero_id {β : Type} (stop : Nat) (init : β)
    (f : (a : Nat) → a ∈ [0:stop] → β → Id (ForInStep β)) (h0 : stop = 0) :
    forIn' [0:stop] init f = pure init := by
  subst h0
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  rfl

private theorem forIn'_range_one_id {β : Type} (stop : Nat) (init : β)
    (f : (a : Nat) → a ∈ [0:stop] → β → Id (ForInStep β)) (h1 : stop = 1) :
    forIn' [0:stop] init f =
      (match (f 0 (by subst h1; exact ⟨Nat.le_refl 0, Nat.zero_lt_one, Nat.mod_one 0⟩) init).run with
       | .done r => pure r
       | .yield r => pure r) := by
  subst h1
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  change (match f 0 ⟨Nat.le_refl 0, Nat.zero_lt_one, Nat.mod_one 0⟩ init with
    | .done r => pure r
    | .yield r => pure r) = _
  cases f 0 ⟨Nat.le_refl 0, Nat.zero_lt_one, Nat.mod_one 0⟩ init <;> rfl

private theorem collectTopOfLibrary_one (st : Game) (owners : Array PlayerId) :
    collectTopOfLibrary st owners 1 =
      owners.foldl (fun acc p =>
        match st.findPlayer? p with
        | some pl =>
          match pl.library.back? with
          | some topId =>
            match st.findObject? topId with
            | some o => acc.push (.live o)
            | none => acc
          | none => acc
        | none => acc) #[] := by
  unfold collectTopOfLibrary
  rw [← Array.foldl_toList]
  change (forIn (m := Id) owners (#[] : Array ObjectView) _).run = _
  rw [← Array.forIn_toList]
  refine (congrArg Id.run ?_).trans (congrArg Id.run (forIn_list_foldl_id_topLib owners.toList #[] _))
  congr 1
  funext p acc
  dsimp only
  cases hpl : st.findPlayer? p with
  | none => rfl
  | some pl =>
    dsimp only
    by_cases hemp : pl.library.size = 0
    · have hmin : min 1 pl.library.size = 0 := by rw [hemp]; rfl
      have hback : pl.library.back? = none := by simp [Array.back?, hemp]
      rw [hback, forIn'_range_zero_id _ _ _ hmin]
      rfl
    · have hmin : min 1 pl.library.size = 1 := by omega
      have hlt : pl.library.size - 1 < pl.library.size := by omega
      have hback : pl.library.back? = some (pl.library[pl.library.size - 1]'hlt) := by
        simp [Array.back?, hlt]
      rw [hback, forIn'_range_one_id _ _ _ hmin]
      dsimp only
      have hidx : pl.library.size - 1 - 0 = pl.library.size - 1 := by omega
      simp only [hidx]
      cases st.findObject? (pl.library[pl.library.size - 1]'hlt) <;> rfl

/-- CR 702.115a: Evaluating `ObjectExpr.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)`
returns at most the single top card (`pl.library.back?`) of each recorded damaged player's library
on `boardState g env` (returning `#[]` when that player is missing or has an empty library). -/
theorem evalObjectsWith_topOfLibrary_damagedPlayer_one (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) :
    evalObjectsWith ops g env (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) =
      let st := boardState g env
      (evalPlayerWith ops g env (.triggerPlayer .damagedPlayer)).foldl (fun acc p =>
        match st.findPlayer? p with
        | some pl =>
          match pl.library.back? with
          | some topId =>
            match st.findObject? topId with
            | some o => acc.push (.live o)
            | none => acc
          | none => acc
        | none => acc) #[] := by
  have hval : evalValueFuel ops g env (.const 1) 4095 = 1 := by
    rw [evalValueFuel.eq_def]
    rfl
  have hpl : evalPlayerFuel ops g env (.triggerPlayer .damagedPlayer) 4095 =
      evalPlayerWith ops g env (.triggerPlayer .damagedPlayer) := by
    unfold evalPlayerWith defaultEvalFuel
    rw [evalPlayerFuel.eq_def, evalPlayerFuel.eq_def]
  unfold evalObjectsWith defaultEvalFuel
  rw [evalObjectsFuel.eq_def]
  change (let n := (evalValueFuel ops g env (.const 1) 4095).toNat
    if n == 0 then #[]
    else collectTopOfLibrary (boardState g env)
      (evalPlayerFuel ops g env (.triggerPlayer .damagedPlayer) 4095) n) = _
  rw [hval, hpl]
  exact collectTopOfLibrary_one (boardState g env) _

end EvalExpr
end Mtg.Engine
