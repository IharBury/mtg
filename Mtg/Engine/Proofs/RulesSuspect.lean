import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Game.TriggerMatch.Patterns
import Mtg.Engine.Proofs.RulesSuspectCore

/-!
# CR 701.60 Suspect Execution, Idempotence & Trigger Proofs (`Mtg.Engine.Proofs.RulesSuspect`)

Non-precompiled higher-tier Tier-B formal proof suite (compiling off
`Mtg.Engine.CardPrint` and `Mtg.Engine.OracleParser`, re-exporting
`Mtg.Engine.Proofs.RulesSuspectCore`) covering **CR 701.60 (Suspect)**
(subrules **CR 701.60a–d** on the 6 November 2026 Comprehensive Rules) and its
interactions with CR 110.1, CR 113.7a, CR 400.7, CR 603.2, CR 613.7, and
CR 702.26b:

- **CR 701.60a–b,d / CR 110.1 / CR 400.7 / CR 613.7 / CR 702.26b** (`resolveLiveObjects` for
  `ObjectExpr.this` and `Game.execPermanent` on
  `PermanentOp.setDesignation objs .suspected value`):
  - Battlefield-only permanent guard (**CR 701.60b / CR 110.1** for non-battlefield objects,
    **CR 702.26b** for phased-out permanents, plus **CR 400.7** for departed sources): only live
    phased-in battlefield permanents can become suspected or no longer suspected; empty
    resolution, non-battlefield objects, phased-out permanents, missing sources, sources that
    left the battlefield before resolution (even with LKI snapshots present), and multi-object
    batches where every resolved object is not a phased-in battlefield permanent produce
    `(g, none, #[])` with zero events emitted.
  - Strict **CR 701.60d** idempotence: attempting to suspect an already-suspected
    permanent (`value = true` with `o.status.suspected = true`) produces `(g, none, #[])`
    with zero state change, zero designation events, zero log messages, and unchanged
    `status.suspectedEventIdx` / `suspectedTimestamp`.
  - Unsuspecting: executing `value = false` on a suspected battlefield permanent clears
    `status.suspected := false` and `status.suspectedEventIdx := none` and records the
    `.rules (.permanent (.designation (g.snapshot o) .suspected false))` event plus log
    (**CR 701.60a**); executing `value = false` on an already-unsuspected permanent is an
    engine no-op emitting zero events.
  - End-to-end open-batch execution (`execPermanent_suspect_unsuspected_inBatch` and
    `execPermanent_suspect_this_unsuspected_inBatch` (**CR 701.60a / CR 613.7**),
    `execPermanent_unsuspect_suspected_inBatch` (**CR 701.60a**), and their
    `suspectedTimestamp` corollaries `execPermanent_suspect_unsuspected_inBatch_timestamp`
    (**CR 613.7**) and `execPermanent_unsuspect_suspected_inBatch_timestamp`
    (**CR 701.60a / CR 613.7**)): suspecting an unsuspected battlefield
    permanent sets solely `status.suspected := true` and
    `status.suspectedEventIdx := some g.events.size` on its slot, leaves every other
    object unchanged, records the `.rules`
    `.permanent (.designation (g.snapshot o) .suspected true)` event stamped with the
    current batch id plus the suspect log message, makes any immediate second suspect on
    the resulting state a strict no-op (`execPermanent_suspect_twice_idempotent`,
    **CR 701.60d**), and allows re-suspecting with a fresh timestamp after being made no
    longer suspected (`execPermanent_unsuspect_then_resuspect_inBatch`,
    **CR 701.60a / CR 613.7**).
- **CR 603.2 / CR 701.60a–b,d / CR 702.26b** (trigger-pattern matching under **CR 603.2** and
  designation-predicate reads under **CR 701.60b**):
  - `TriggerPattern.becomesDesignation subj .suspected` metadata
    (`flattenDisjuncts`, `usesLookBack`, `isAttackTrigger`, `outerWhenConds`,
    `defaultWord`, `label`) and `BatchEventMask` / `patternCouldMatchMask`
    soundness (**CR 603.2**)—including proving that an empty rules-event batch (as
    produced by a redundant **CR 701.60d** suspect) can never match `.becomesDesignation`.
  - Exact singleton-batch evaluation of `matchPermanentStatePattern` and
    `matchAtomicPattern` for `.becomesDesignation subj .suspected` (**CR 603.2**:
    firing on phased-in `gained = true` `.suspected` designation events whose
    post-event object satisfies `subj`, and rejecting empty batches, `gained = false`,
    non-`.suspected` designations, and phased-out snapshots).
  - Designation marker reads in `Game.evalTriggerPred` (`ObjectPred.hasDesignation .suspected`,
    **CR 701.60b**).
-/

namespace Mtg.Engine
namespace Game

/-! ### 8. `execPermanent` Execution, Non-Permanent Guard, Unsuspecting & Strict Idempotence (CR 701.60a–b,d / CR 110.1 / CR 400.7 / CR 613.7 / CR 702.26b) -/

private theorem findObjectIdx?_pushEvent_sus (g : Game) (e : GameEvent) (id : ObjectId) :
    (g.pushEvent e).findObjectIdx? id = g.findObjectIdx? id := by
  have hobj : (g.pushEvent e).stateIndex.objCount = g.stateIndex.objCount ∧
      (g.pushEvent e).stateIndex.objSlots = g.stateIndex.objSlots ∧
      (g.pushEvent e).stateIndex.objOverflow = g.stateIndex.objOverflow := by
    unfold pushEvent
    dsimp only
    split
    · exact StateIndex.recordEvent_objFields g.stateIndex e g.events.size
    · exact StateIndex.rebuildEvents_objFields g.stateIndex (g.events.push e)
  exact findObjectIdx?_eq_of_sameObjIds (g1 := g.pushEvent e) (g2 := g)
    rfl (fun _ _ => rfl) hobj.1 hobj.2.1 hobj.2.2 id

private theorem foldl_suspect_all_skipped (xs : Array GameObject) (g : Game)
    (value : Bool) (cause : EventCause)
    (hskip : ∀ o ∈ xs, o.isOnBattlefield = false ∨ o.status.suspected = value) :
    ((xs.filter (·.isOnBattlefield)).foldl (fun g o =>
      if value == o.status.suspected || (value && g.cantBecomeSuspected o) then g
      else
        let g := g.record (GameEvent.designation g.turnNumber (g.snapshot o) .suspected value (cause := cause))
        if value then g.logMsg s!"{g.name o} becomes suspected"
        else g.logMsg s!"{g.name o} is no longer suspected") g) = g := by
  have hlist : ∀ (ys : List GameObject) (acc : Game),
      (∀ o ∈ ys, o.isOnBattlefield = false ∨ o.status.suspected = value) →
      (ys.filter (·.isOnBattlefield)).foldl (fun g o =>
        if value == o.status.suspected || (value && g.cantBecomeSuspected o) then g
        else
          let g := g.record (GameEvent.designation g.turnNumber (g.snapshot o) .suspected value (cause := cause))
          if value then g.logMsg s!"{g.name o} becomes suspected"
          else g.logMsg s!"{g.name o} is no longer suspected") acc = acc := by
    intro ys
    induction ys with
    | nil => intro acc _; rfl
    | cons o rest ih =>
      intro acc h
      have ho := h o (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, x.isOnBattlefield = false ∨ x.status.suspected = value :=
        fun x hx => h x (List.mem_cons_of_mem _ hx)
      cases hbf : o.isOnBattlefield with
      | false =>
        simp only [List.filter_cons, hbf, Bool.false_eq_true, ↓reduceIte]
        exact ih acc hrest
      | true =>
        have hval : o.status.suspected = value := by
          rcases ho with h1 | h2
          · rw [hbf] at h1; cases h1
          · exact h2
        have hbeq : (value == o.status.suspected) = true := beq_iff_eq.mpr hval.symm
        simp only [List.filter_cons, hbf, ↓reduceIte, List.foldl_cons, hbeq, Bool.true_or]
        exact ih acc hrest
  rw [← Array.foldl_toList, Array.toList_filter]
  exact hlist xs.toList g (fun o ho => hskip o (Array.mem_def.mpr ho))

/-- CR 701.60b / CR 110.1: When `objs` resolves to no live objects, executing
`PermanentOp.setDesignation objs .suspected value` leaves `g` completely unchanged and
produces no output or continuations. -/
theorem execPermanent_suspect_empty (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (value : Bool)
    (hempty : resolveLiveObjects g (interpEnv g ctx) objs = #[]) :
    g.execPermanent ctx (.setDesignation objs .suspected value) = (g, none, #[]) := by
  rw [execPermanent_setDesignation_suspected]
  dsimp only
  rw [hempty]
  rfl

/-- CR 701.60b / CR 110.1 (for non-battlefield objects) and CR 702.26b (for phased-out
permanents): Only phased-in battlefield permanents can have the suspected designation updated.
When `objs` resolves to a single non-battlefield object or phased-out permanent
(`o.isOnBattlefield = false`), `execPermanent` leaves `g` completely unchanged and emits zero
events. -/
theorem execPermanent_suspect_nonBattlefield (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (value : Bool) (o : GameObject)
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hnotbf : o.isOnBattlefield = false) :
    g.execPermanent ctx (.setDesignation objs .suspected value) = (g, none, #[]) := by
  rw [execPermanent_setDesignation_suspected]
  dsimp only
  rw [hres]
  have hfilt : (#[o].filter (·.isOnBattlefield)) = #[] := by
    simp [Array.filter, hnotbf]
  rw [hfilt]
  rfl

/-- CR 701.60d: A suspected permanent can't become suspected again — when `objs` resolves to a
permanent that is already suspected (`o.status.suspected = true`), executing
`PermanentOp.setDesignation objs .suspected true` leaves `g` completely unchanged (zero
designation events, zero log messages, and unchanged `status.suspectedEventIdx` /
`suspectedTimestamp`). -/
theorem execPermanent_suspect_already_suspected (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o : GameObject)
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hsus : o.status.suspected = true) :
    g.execPermanent ctx (.setDesignation objs .suspected true) = (g, none, #[]) := by
  rw [execPermanent_setDesignation_suspected]
  dsimp only
  rw [hres]
  cases hbf : o.isOnBattlefield with
  | false =>
    have hfilt : (#[o].filter (·.isOnBattlefield)) = #[] := by
      simp [Array.filter, hbf]
    rw [hfilt]
    rfl
  | true =>
    have hfilt : (#[o].filter (·.isOnBattlefield)) = #[o] := by
      simp [Array.filter, hbf]
    rw [hfilt]
    simp [hsus]

/-- Engine no-op: When `objs` resolves to a permanent that is already not suspected
(`o.status.suspected = false`), executing `PermanentOp.setDesignation objs .suspected false`
leaves `g` completely unchanged and emits zero events. -/
theorem execPermanent_unsuspect_already_unsuspected (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o : GameObject)
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hunsus : o.status.suspected = false) :
    g.execPermanent ctx (.setDesignation objs .suspected false) = (g, none, #[]) := by
  rw [execPermanent_setDesignation_suspected]
  dsimp only
  rw [hres]
  cases hbf : o.isOnBattlefield with
  | false =>
    have hfilt : (#[o].filter (·.isOnBattlefield)) = #[] := by
      simp [Array.filter, hbf]
    rw [hfilt]
    rfl
  | true =>
    have hfilt : (#[o].filter (·.isOnBattlefield)) = #[o] := by
      simp [Array.filter, hbf]
    rw [hfilt]
    simp [hunsus]

/-- CR 701.60b / CR 110.1 (for non-battlefield objects), CR 702.26b (for phased-out
permanents), CR 701.60d (for `value = true` on already-suspected permanents), and an engine
no-op (for `value = false` on already-unsuspected permanents): Multi-object skip theorem — if
every resolved live object is either not a phased-in battlefield permanent or already has
`status.suspected = value`, `execPermanent` leaves `g` completely unchanged and emits zero
events. -/
theorem execPermanent_suspect_all_skipped (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (value : Bool)
    (hskip : ∀ o ∈ resolveLiveObjects g (interpEnv g ctx) objs,
      o.isOnBattlefield = false ∨ o.status.suspected = value) :
    g.execPermanent ctx (.setDesignation objs .suspected value) = (g, none, #[]) := by
  rw [execPermanent_setDesignation_suspected]
  dsimp only
  rw [foldl_suspect_all_skipped _ g value (interpCause g ctx) hskip]

/-- CR 701.60b / CR 110.1: With no `sourceId`, `resolveLiveObjects` on `.this` returns `#[]`
(even if `ctx.sourceSnapshot` is populated with an LKI snapshot). -/
theorem resolveLiveObjects_this_noSource_suspect (g : Game) (ctx : InterpCtx)
    (hsrc : ctx.sourceId = none) :
    resolveLiveObjects g (interpEnv g ctx) .this = #[] := by
  unfold resolveLiveObjects EvalExpr.evalObjects
  rw [EvalExpr.evalObjectsWith_this]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps interpEnv EvalEnv.ofInterpCtx
  dsimp only
  rw [hsrc]
  cases ctx.sourceSnapshot with
  | none =>
    cases ctx.lastKnownPower <;> cases ctx.lastKnownToughness <;> rfl
  | some eo =>
    cases ctx.lastKnownPower <;> cases ctx.lastKnownToughness <;> rfl

/-- CR 701.60b / CR 110.1 / CR 113.7a / CR 400.7: When the ability's source permanent has
already left the battlefield before resolution (`g.findLiveSourceObject? sid = none`),
`resolveLiveObjects` on `.this` returns `#[]` regardless of any LKI snapshots in
`g.currentTriggerLkiObjects`, `ctx.sourceSnapshot`, or `g.lastKnownBefore?`. -/
theorem resolveLiveObjects_this_departed_suspect (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (hsrc : ctx.sourceId = some sid)
    (hgone : g.findLiveSourceObject? sid = none) :
    resolveLiveObjects g (interpEnv g ctx) .this = #[] := by
  unfold resolveLiveObjects EvalExpr.evalObjects
  rw [EvalExpr.evalObjectsWith_this]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps
  dsimp only
  have hsid : (interpEnv g ctx).sourceId = some sid := by
    unfold interpEnv EvalEnv.ofInterpCtx; dsimp only; exact hsrc
  have hlb : (interpEnv g ctx).lookBackState? = none := by
    unfold interpEnv EvalEnv.ofInterpCtx; rfl
  rw [hsid]
  dsimp only
  unfold EvalExpr.resolveObjectView? EvalExpr.boardState
  rw [hlb]
  dsimp only [Option.getD]
  cases h1 : Option.map Prod.snd ((interpEnv g ctx).lkiObjects.find? (fun x => x.1 == sid)) with
  | some eo => rfl
  | none =>
    rw [hgone]
    dsimp only
    cases h2 : (interpEnv g ctx).lkiOf? sid with
    | some eo => rfl
    | none =>
      cases h3 : Option.map ObjectView.lki (g.lastKnownBefore? sid) with
      | some v =>
        cases hv : g.lastKnownBefore? sid with
        | none => rw [hv] at h3; cases h3
        | some eo =>
          rw [hv] at h3
          simp only [Option.map_some, Option.some.injEq] at h3
          subst h3
          rfl
      | none =>
        cases (interpEnv g ctx).sourceSnapshot <;> rfl

/-- When the source permanent is still live (`g.findLiveSourceObject? sid = some o`) and not
overridden by a trigger LKI entry, `resolveLiveObjects` on `.this` resolves to `#[o]`. -/
theorem resolveLiveObjects_this_live_suspect (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (o : GameObject)
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some o) :
    resolveLiveObjects g (interpEnv g ctx) .this = #[o] := by
  unfold resolveLiveObjects EvalExpr.evalObjects
  rw [EvalExpr.evalObjectsWith_this]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps
  dsimp only
  have hsid : (interpEnv g ctx).sourceId = some sid := by
    unfold interpEnv EvalEnv.ofInterpCtx; dsimp only; exact hsrc
  have hlb : (interpEnv g ctx).lookBackState? = none := by
    unfold interpEnv EvalEnv.ofInterpCtx; rfl
  have hlki' : (interpEnv g ctx).lkiObjects = g.currentTriggerLkiObjects := by
    unfold interpEnv EvalEnv.ofInterpCtx; rfl
  rw [hsid]
  dsimp only
  unfold EvalExpr.resolveObjectView? EvalExpr.boardState
  rw [hlb, hlki', hlki]
  dsimp only [Option.getD, Option.map]
  rw [hlive]
  rfl

/-- CR 701.60b / CR 110.1: Executing `"Suspect [this permanent]"` when `ctx.sourceId = none`
leaves `g` completely unchanged and emits zero events. -/
theorem execPermanent_suspect_this_noSource (g : Game) (ctx : InterpCtx)
    (hsrc : ctx.sourceId = none) :
    g.execPermanent ctx (.setDesignation .this .suspected true) = (g, none, #[]) :=
  execPermanent_suspect_empty g ctx .this true (resolveLiveObjects_this_noSource_suspect g ctx hsrc)

/-- CR 701.60b / CR 110.1 / CR 400.7: Executing `"Suspect [this permanent]"` after the source
permanent has left the battlefield before resolution (`g.findLiveSourceObject? sid = none`)
leaves `g` completely unchanged and emits zero events. -/
theorem execPermanent_suspect_this_departed (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (hsrc : ctx.sourceId = some sid)
    (hgone : g.findLiveSourceObject? sid = none) :
    g.execPermanent ctx (.setDesignation .this .suspected true) = (g, none, #[]) :=
  execPermanent_suspect_empty g ctx .this true
    (resolveLiveObjects_this_departed_suspect g ctx sid hsrc hgone)

/-- CR 701.60b / CR 110.1 (for non-battlefield objects) and CR 702.26b (for phased-out
permanents): Executing `"Suspect [this permanent]"` when the live source object is not on the
battlefield (or is phased out) leaves `g` completely unchanged. -/
theorem execPermanent_suspect_this_nonBattlefield (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (o : GameObject)
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some o)
    (hnotbf : o.isOnBattlefield = false) :
    g.execPermanent ctx (.setDesignation .this .suspected true) = (g, none, #[]) :=
  execPermanent_suspect_nonBattlefield g ctx .this true o
    (resolveLiveObjects_this_live_suspect g ctx sid o hsrc hlki hlive) hnotbf

/-- CR 701.60d: Executing `"Suspect [this permanent]"` when the live source permanent is
already suspected leaves `g` completely unchanged. -/
theorem execPermanent_suspect_this_already_suspected (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (o : GameObject)
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some o)
    (hsus : o.status.suspected = true) :
    g.execPermanent ctx (.setDesignation .this .suspected true) = (g, none, #[]) :=
  execPermanent_suspect_already_suspected g ctx .this o
    (resolveLiveObjects_this_live_suspect g ctx sid o hsrc hlki hlive) hsus

/-- CR 701.60a / CR 613.7: End-to-end open-batch execution of
`PermanentOp.setDesignation objs .suspected true` on a single unsuspected phased-in
battlefield permanent `o` at slot `i`:
1. Returns `(g', none, #[])` with no continuations.
2. Preserves `g.objects.size`, sets solely `status.suspected := true` and
   `status.suspectedEventIdx := some g.events.size` on slot `i`, and leaves every other object
   slot `k ≠ i` bit-for-bit identical.
3. Appends exactly two events: at `g.events.size`, the `.rules`
   `PermanentEvent.designation (g.snapshot o) .suspected true` event stamped with the open
   `batchId`, followed at `g.events.size + 1` by the `.logMsg` event. -/
theorem execPermanent_suspect_unsuspected_inBatch (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o : GameObject) (i : Nat)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hbf : o.isOnBattlefield = true)
    (hunsus : o.status.suspected = false)
    (hallowed : g.cantBecomeSuspected o = false)
    (hidx : g.findObjectIdx? o.id = some i) :
    let res := g.execPermanent ctx (.setDesignation objs .suspected true)
    let g' := res.1
    let hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hidx
    res.2.1 = none ∧
    res.2.2 = #[] ∧
    g'.objects.size = g.objects.size ∧
    (∃ (hi' : i < g'.objects.size),
      GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
          (valid := fun xs idx => idx < xs.size) g'.objects i hi' =
        { g.objects[i]'hi with
          status := { (g.objects[i]'hi).status with
            suspected := true, suspectedEventIdx := some g.events.size } }) ∧
    (∀ (k : Nat) (hk : k < g.objects.size) (hk' : k < g'.objects.size),
      k ≠ i →
        GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
          (valid := fun xs idx => idx < xs.size) g'.objects k hk' = g.objects[k]'hk) ∧
    g'.events.size = g.events.size + 2 ∧
    (∃ (hev : g.events.size < g'.events.size),
      (GetElem.getElem (coll := Array GameEvent) (idx := Nat) (elem := GameEvent)
          (valid := fun xs idx => idx < xs.size) g'.events g.events.size hev).change =
        .rules (.permanent (.designation (g.snapshot o) .suspected true)) ∧
      (GetElem.getElem (coll := Array GameEvent) (idx := Nat) (elem := GameEvent)
          (valid := fun xs idx => idx < xs.size) g'.events g.events.size hev).batch = some batchId) := by
  have hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hidx
  have hfilt : (#[o].filter (·.isOnBattlefield)) = #[o] := by
    simp [Array.filter, hbf]
  have hexec :
      g.execPermanent ctx (.setDesignation objs .suspected true) =
        (let g1 := g.record (GameEvent.designation g.turnNumber (g.snapshot o) .suspected true
            (cause := interpCause g ctx))
         g1.logMsg s!"{g1.name o} becomes suspected", none, #[]) := by
    rw [execPermanent_setDesignation_suspected]
    dsimp only
    rw [hres, hfilt]
    simp [hunsus, hallowed]
  let cause := interpCause g ctx
  let snap := g.snapshot o
  have hsnapId : snap.id = some o.id := rfl
  let ev0 : GameEvent := GameEvent.designation g.turnNumber snap .suspected true (cause := cause)
  let rc := g.resolveCauseInBatch bc? cause
  let e' : GameEvent := .rules g.turnNumber (.permanent (.designation snap .suspected true)) rc.1 (some batchId)
  let evIdx := g.events.size
  let gPush := g.pushEvent e'
  let gMeta : Game :=
    { gPush with
      nextBatchId := max gPush.nextBatchId (batchId.raw + 1)
      currentBatch := gPush.currentBatch.map (fun (bid, _) => (bid, rc.2.2)) }
  let gApplied := gMeta.applyChange (.rules (.permanent (.designation snap .suspected true))) (some evIdx)
  let g1 : Game :=
    match rc.2.1 with
    | some actualId => { gApplied with nextEffectId := max gApplied.nextEffectId (actualId.raw + 1) }
    | none => gApplied
  have hrec : g.record ev0 = g1 := by
    unfold record applyEvent
    dsimp only [ev0, GameEvent.designation]
    rw [hbatch]
    unfold applySingleRulesEventInBatch
    simp only [hbatch, Option.map_some, Option.join_some]
    rfl
  have hidxMeta : gMeta.findObjectIdx? o.id = some i := by
    have h1 : gMeta.findObjectIdx? o.id = gPush.findObjectIdx? o.id :=
      findObjectIdx?_eq_of_sameObjIds (g1 := gMeta) (g2 := gPush) rfl (fun _ _ => rfl) rfl rfl rfl o.id
    rw [h1, findObjectIdx?_pushEvent_sus, hidx]
  have hidxMetaEv : findEventObjectIdx? gMeta snap.id = some i := by
    unfold findEventObjectIdx?
    rw [hsnapId]
    exact hidxMeta
  have hdesig :
      gApplied = gMeta.applyPermanentDesignationEvent snap .suspected true (some evIdx) :=
    applyChange_permanent_designation_suspected gMeta snap true (some evIdx)
  have happliedStep :=
    applyPermanentDesignationEvent_suspected_some gMeta snap true (some evIdx) i hidxMetaEv
  have h1Sz : g1.objects.size = g.objects.size := by
    have h1eq : g1.objects = gApplied.objects := by
      dsimp only [g1]; cases rc.2.1 <;> rfl
    rw [h1eq, hdesig]
    exact happliedStep.1
  let g2 := g1.logMsg s!"{g1.name o} becomes suspected"
  have hlogObj : g2.objects = g1.objects := by
    dsimp only [g2]
    unfold logMsg change applyEngineEvent
    dsimp only [GameEvent.engine, GameEvent.change]
    exact applyChange_logMsg_objects
      (g1.pushEvent (GameEvent.engine g1.turnNumber (.logMsg s!"{g1.name o} becomes suspected")))
      s!"{g1.name o} becomes suspected" (some g1.events.size)
  have h2Sz : g2.objects.size = g.objects.size := by
    rw [hlogObj, h1Sz]
  have hevApplied : gApplied.events = gPush.events := by
    rw [hdesig, applyPermanentDesignationEvent_suspected]
    split <;> rfl
  have hev1 : g1.events = g.events.push e' := by
    have h1e : g1.events = gApplied.events := by
      dsimp only [g1]; cases rc.2.1 <;> rfl
    rw [h1e, hevApplied]
    rfl
  let logEv : GameEvent := GameEvent.engine g1.turnNumber (.logMsg s!"{g1.name o} becomes suspected")
  have hev2 : g2.events = (g.events.push e').push logEv := by
    have hlogEv : g2.events = g1.events.push logEv := by
      dsimp only [g2]
      unfold logMsg change applyEngineEvent
      dsimp only [logEv, GameEvent.engine, GameEvent.change]
      unfold applyChange
      rfl
    rw [hlogEv, hev1]
  dsimp only
  rw [hexec]
  dsimp only
  rw [show g.record (GameEvent.designation g.turnNumber (g.snapshot o) .suspected true (cause := interpCause g ctx)) = g1 from hrec]
  refine ⟨rfl, rfl, h2Sz, ?_, ?_, ?_, ?_⟩
  · refine ⟨h2Sz ▸ hi, ?_⟩
    have h1eq : g1.objects = gApplied.objects := by
      dsimp only [g1]; cases rc.2.1 <;> rfl
    have hiA : i < gApplied.objects.size := by rw [← h1eq, ← hlogObj]; exact h2Sz ▸ hi
    have hget : g2.objects[i]'(h2Sz ▸ hi) = gApplied.objects[i]'hiA := by
      simp only [hlogObj, h1eq]
    rw [hget]
    rcases happliedStep.2.1 with ⟨hiS, hslot⟩
    have hslot' : gApplied.objects[i]'hiA =
        { gMeta.objects[i]'(gMeta.findObjectIdx?_lt o.id i hidxMeta) with
          status := { (gMeta.objects[i]'(gMeta.findObjectIdx?_lt o.id i hidxMeta)).status with
            suspected := true, suspectedEventIdx := some evIdx } } := by
      simpa [hdesig] using hslot
    exact hslot'
  · intro k hk hk' hne
    have h1eq : g1.objects = gApplied.objects := by
      dsimp only [g1]; cases rc.2.1 <;> rfl
    have hkA : k < gApplied.objects.size := by rw [← h1eq, ← hlogObj]; exact hk'
    have hget : g2.objects[k]'hk' = gApplied.objects[k]'hkA := by
      simp only [hlogObj, h1eq]
    rw [hget]
    have hoth := happliedStep.2.2 k hk (by simpa [hdesig] using hkA) hne
    have hoth' : gApplied.objects[k]'hkA = gMeta.objects[k]'hk := by
      simpa [hdesig] using hoth
    exact hoth'
  · change g2.events.size = g.events.size + 2
    simp [hev2]
  · have hlt : g.events.size < g2.events.size := by rw [hev2]; simp; omega
    change ∃ (hev : g.events.size < g2.events.size),
      (g2.events[g.events.size]'hev).change =
        .rules (.permanent (.designation (g.snapshot o) .suspected true)) ∧
      (g2.events[g.events.size]'hev).batch = some batchId
    refine ⟨hlt, ?_, ?_⟩
    · have hget : g2.events[g.events.size]'hlt = e' := by
        simp [hev2, Array.getElem_push]
      rw [hget]
      rfl
    · have hget : g2.events[g.events.size]'hlt = e' := by
        simp [hev2, Array.getElem_push]
      rw [hget]
      rfl

/-- CR 701.60a: End-to-end open-batch execution of
`PermanentOp.setDesignation objs .suspected false` (a spell or ability causing a suspected
permanent `o` at slot `i` to no longer be suspected):
1. Returns `(g', none, #[])` with no continuations.
2. Preserves `g.objects.size`, clears solely `status.suspected := false` and
   `status.suspectedEventIdx := none` on slot `i`, and leaves every other object slot `k ≠ i`
   bit-for-bit identical.
3. Appends exactly two events: at `g.events.size`, the `.rules`
   `PermanentEvent.designation (g.snapshot o) .suspected false` event stamped with `batchId`,
   followed at `g.events.size + 1` by the `.logMsg` event. -/
theorem execPermanent_unsuspect_suspected_inBatch (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o : GameObject) (i : Nat)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hbf : o.isOnBattlefield = true)
    (hsus : o.status.suspected = true)
    (hidx : g.findObjectIdx? o.id = some i) :
    let res := g.execPermanent ctx (.setDesignation objs .suspected false)
    let g' := res.1
    let hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hidx
    res.2.1 = none ∧
    res.2.2 = #[] ∧
    g'.objects.size = g.objects.size ∧
    (∃ (hi' : i < g'.objects.size),
      GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
          (valid := fun xs idx => idx < xs.size) g'.objects i hi' =
        { g.objects[i]'hi with
          status := { (g.objects[i]'hi).status with
            suspected := false, suspectedEventIdx := none } }) ∧
    (∀ (k : Nat) (hk : k < g.objects.size) (hk' : k < g'.objects.size),
      k ≠ i →
        GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
          (valid := fun xs idx => idx < xs.size) g'.objects k hk' = g.objects[k]'hk) ∧
    g'.events.size = g.events.size + 2 ∧
    (∃ (hev : g.events.size < g'.events.size),
      (GetElem.getElem (coll := Array GameEvent) (idx := Nat) (elem := GameEvent)
          (valid := fun xs idx => idx < xs.size) g'.events g.events.size hev).change =
        .rules (.permanent (.designation (g.snapshot o) .suspected false)) ∧
      (GetElem.getElem (coll := Array GameEvent) (idx := Nat) (elem := GameEvent)
          (valid := fun xs idx => idx < xs.size) g'.events g.events.size hev).batch = some batchId) := by
  have hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hidx
  have hfilt : (#[o].filter (·.isOnBattlefield)) = #[o] := by
    simp [Array.filter, hbf]
  have hexec :
      g.execPermanent ctx (.setDesignation objs .suspected false) =
        (let g1 := g.record (GameEvent.designation g.turnNumber (g.snapshot o) .suspected false
            (cause := interpCause g ctx))
         g1.logMsg s!"{g1.name o} is no longer suspected", none, #[]) := by
    rw [execPermanent_setDesignation_suspected]
    dsimp only
    rw [hres, hfilt]
    simp [hsus]
  let cause := interpCause g ctx
  let snap := g.snapshot o
  have hsnapId : snap.id = some o.id := rfl
  let ev0 : GameEvent := GameEvent.designation g.turnNumber snap .suspected false (cause := cause)
  let rc := g.resolveCauseInBatch bc? cause
  let e' : GameEvent := .rules g.turnNumber (.permanent (.designation snap .suspected false)) rc.1 (some batchId)
  let evIdx := g.events.size
  let gPush := g.pushEvent e'
  let gMeta : Game :=
    { gPush with
      nextBatchId := max gPush.nextBatchId (batchId.raw + 1)
      currentBatch := gPush.currentBatch.map (fun (bid, _) => (bid, rc.2.2)) }
  let gApplied := gMeta.applyChange (.rules (.permanent (.designation snap .suspected false))) (some evIdx)
  let g1 : Game :=
    match rc.2.1 with
    | some actualId => { gApplied with nextEffectId := max gApplied.nextEffectId (actualId.raw + 1) }
    | none => gApplied
  have hrec : g.record ev0 = g1 := by
    unfold record applyEvent
    dsimp only [ev0, GameEvent.designation]
    rw [hbatch]
    unfold applySingleRulesEventInBatch
    simp only [hbatch, Option.map_some, Option.join_some]
    rfl
  have hidxMeta : gMeta.findObjectIdx? o.id = some i := by
    have h1 : gMeta.findObjectIdx? o.id = gPush.findObjectIdx? o.id :=
      findObjectIdx?_eq_of_sameObjIds (g1 := gMeta) (g2 := gPush) rfl (fun _ _ => rfl) rfl rfl rfl o.id
    rw [h1, findObjectIdx?_pushEvent_sus, hidx]
  have hidxMetaEv : findEventObjectIdx? gMeta snap.id = some i := by
    unfold findEventObjectIdx?
    rw [hsnapId]
    exact hidxMeta
  have hdesig :
      gApplied = gMeta.applyPermanentDesignationEvent snap .suspected false (some evIdx) :=
    applyChange_permanent_designation_suspected gMeta snap false (some evIdx)
  have happliedStep :=
    applyPermanentDesignationEvent_suspected_some gMeta snap false (some evIdx) i hidxMetaEv
  have h1Sz : g1.objects.size = g.objects.size := by
    have h1eq : g1.objects = gApplied.objects := by
      dsimp only [g1]; cases rc.2.1 <;> rfl
    rw [h1eq, hdesig]
    exact happliedStep.1
  let g2 := g1.logMsg s!"{g1.name o} is no longer suspected"
  have hlogObj : g2.objects = g1.objects := by
    dsimp only [g2]
    unfold logMsg change applyEngineEvent
    dsimp only [GameEvent.engine, GameEvent.change]
    exact applyChange_logMsg_objects
      (g1.pushEvent (GameEvent.engine g1.turnNumber (.logMsg s!"{g1.name o} is no longer suspected")))
      s!"{g1.name o} is no longer suspected" (some g1.events.size)
  have h2Sz : g2.objects.size = g.objects.size := by
    rw [hlogObj, h1Sz]
  have hevApplied : gApplied.events = gPush.events := by
    rw [hdesig, applyPermanentDesignationEvent_suspected]
    split <;> rfl
  have hev1 : g1.events = g.events.push e' := by
    have h1e : g1.events = gApplied.events := by
      dsimp only [g1]; cases rc.2.1 <;> rfl
    rw [h1e, hevApplied]
    rfl
  let logEv : GameEvent := GameEvent.engine g1.turnNumber (.logMsg s!"{g1.name o} is no longer suspected")
  have hev2 : g2.events = (g.events.push e').push logEv := by
    have hlogEv : g2.events = g1.events.push logEv := by
      dsimp only [g2]
      unfold logMsg change applyEngineEvent
      dsimp only [logEv, GameEvent.engine, GameEvent.change]
      unfold applyChange
      rfl
    rw [hlogEv, hev1]
  dsimp only
  rw [hexec]
  dsimp only
  rw [show g.record (GameEvent.designation g.turnNumber (g.snapshot o) .suspected false (cause := interpCause g ctx)) = g1 from hrec]
  refine ⟨rfl, rfl, h2Sz, ?_, ?_, ?_, ?_⟩
  · refine ⟨h2Sz ▸ hi, ?_⟩
    have h1eq : g1.objects = gApplied.objects := by
      dsimp only [g1]; cases rc.2.1 <;> rfl
    have hiA : i < gApplied.objects.size := by rw [← h1eq, ← hlogObj]; exact h2Sz ▸ hi
    have hget : g2.objects[i]'(h2Sz ▸ hi) = gApplied.objects[i]'hiA := by
      simp only [hlogObj, h1eq]
    rw [hget]
    rcases happliedStep.2.1 with ⟨hiS, hslot⟩
    have hslot' : gApplied.objects[i]'hiA =
        { gMeta.objects[i]'(gMeta.findObjectIdx?_lt o.id i hidxMeta) with
          status := { (gMeta.objects[i]'(gMeta.findObjectIdx?_lt o.id i hidxMeta)).status with
            suspected := false, suspectedEventIdx := none } } := by
      simpa [hdesig] using hslot
    exact hslot'
  · intro k hk hk' hne
    have h1eq : g1.objects = gApplied.objects := by
      dsimp only [g1]; cases rc.2.1 <;> rfl
    have hkA : k < gApplied.objects.size := by rw [← h1eq, ← hlogObj]; exact hk'
    have hget : g2.objects[k]'hk' = gApplied.objects[k]'hkA := by
      simp only [hlogObj, h1eq]
    rw [hget]
    have hoth := happliedStep.2.2 k hk (by simpa [hdesig] using hkA) hne
    have hoth' : gApplied.objects[k]'hkA = gMeta.objects[k]'hk := by
      simpa [hdesig] using hoth
    exact hoth'
  · change g2.events.size = g.events.size + 2
    simp [hev2]
  · have hlt : g.events.size < g2.events.size := by rw [hev2]; simp; omega
    change ∃ (hev : g.events.size < g2.events.size),
      (g2.events[g.events.size]'hev).change =
        .rules (.permanent (.designation (g.snapshot o) .suspected false)) ∧
      (g2.events[g.events.size]'hev).batch = some batchId
    refine ⟨hlt, ?_, ?_⟩
    · have hget : g2.events[g.events.size]'hlt = e' := by
        simp [hev2, Array.getElem_push]
      rw [hget]
      rfl
    · have hget : g2.events[g.events.size]'hlt = e' := by
        simp [hev2, Array.getElem_push]
      rw [hget]
      rfl

/-- CR 701.60a / CR 613.7: Canonical `"Suspect [this permanent]"` specialization of
`execPermanent_suspect_unsuspected_inBatch` for `ObjectExpr.this`. -/
theorem execPermanent_suspect_this_unsuspected_inBatch (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (o : GameObject) (i : Nat)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some o)
    (hbf : o.isOnBattlefield = true)
    (hunsus : o.status.suspected = false)
    (hallowed : g.cantBecomeSuspected o = false)
    (hidx : g.findObjectIdx? o.id = some i) :
    let res := g.execPermanent ctx (.setDesignation .this .suspected true)
    let g' := res.1
    let hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hidx
    res.2.1 = none ∧
    res.2.2 = #[] ∧
    g'.objects.size = g.objects.size ∧
    (∃ (hi' : i < g'.objects.size),
      GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
          (valid := fun xs idx => idx < xs.size) g'.objects i hi' =
        { g.objects[i]'hi with
          status := { (g.objects[i]'hi).status with
            suspected := true, suspectedEventIdx := some g.events.size } }) ∧
    (∀ (k : Nat) (hk : k < g.objects.size) (hk' : k < g'.objects.size),
      k ≠ i →
        GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
          (valid := fun xs idx => idx < xs.size) g'.objects k hk' = g.objects[k]'hk) ∧
    g'.events.size = g.events.size + 2 ∧
    (∃ (hev : g.events.size < g'.events.size),
      (GetElem.getElem (coll := Array GameEvent) (idx := Nat) (elem := GameEvent)
          (valid := fun xs idx => idx < xs.size) g'.events g.events.size hev).change =
        .rules (.permanent (.designation (g.snapshot o) .suspected true)) ∧
      (GetElem.getElem (coll := Array GameEvent) (idx := Nat) (elem := GameEvent)
          (valid := fun xs idx => idx < xs.size) g'.events g.events.size hev).batch = some batchId) :=
  execPermanent_suspect_unsuspected_inBatch g ctx .this o i batchId bc? hbatch
    (resolveLiveObjects_this_live_suspect g ctx sid o hsrc hlki hlive) hbf hunsus hallowed hidx

/-- CR 701.60d: Two-step idempotence — after `execPermanent` suspects an unsuspected permanent
`o` at slot `i` to produce `g'`, suspecting that updated permanent again returns
`(g', none, #[])` with zero further events and preserves `status.suspectedEventIdx` (and hence
its Layer 6 `suspectedTimestamp`). -/
theorem execPermanent_suspect_twice_idempotent (g : Game) (ctx ctx' : InterpCtx)
    (objs objs' : ObjectExpr) (o : GameObject) (i : Nat)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hbf : o.isOnBattlefield = true)
    (hunsus : o.status.suspected = false)
    (hallowed : g.cantBecomeSuspected o = false)
    (hidx : g.findObjectIdx? o.id = some i) :
    let g' := (g.execPermanent ctx (.setDesignation objs .suspected true)).1
    ∀ (hi' : i < g'.objects.size),
      resolveLiveObjects g' (interpEnv g' ctx') objs' =
        #[GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
            (valid := fun xs idx => idx < xs.size) g'.objects i hi'] →
      g'.execPermanent ctx' (.setDesignation objs' .suspected true) = (g', none, #[]) := by
  intro g' hi' hres'
  have h1 := execPermanent_suspect_unsuspected_inBatch g ctx objs o i batchId bc? hbatch hres hbf hunsus hallowed hidx
  rcases h1.2.2.2.1 with ⟨hi'', hslot⟩
  let o' := GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
    (valid := fun xs idx => idx < xs.size) g'.objects i hi'
  have hsus' : o'.status.suspected = true := by
    dsimp only [o']
    rw [hslot]
  exact execPermanent_suspect_already_suspected g' ctx' objs' o' hres' hsus'

/-- CR 701.60a / CR 613.7: Once a suspected permanent `o` at slot `i` is made no longer
suspected (`value = false`, producing `g'`), it can become suspected again (`value = true`),
setting `status.suspected := true` and stamping a fresh `status.suspectedEventIdx = some (g.events.size + 2)`. -/
theorem execPermanent_unsuspect_then_resuspect_inBatch (g : Game) (ctx ctx' : InterpCtx)
    (objs objs' : ObjectExpr) (o : GameObject) (i : Nat)
    (batchId batchId' : BatchId) (bc? bc'? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hbf : o.isOnBattlefield = true)
    (hsus : o.status.suspected = true)
    (hidx : g.findObjectIdx? o.id = some i)
    (hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hidx)
    (hslotBf : (g.objects[i]'hi).isOnBattlefield = true) :
    let g' := (g.execPermanent ctx (.setDesignation objs .suspected false)).1
    ∀ (hi' : i < g'.objects.size),
      let o' := GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
        (valid := fun xs idx => idx < xs.size) g'.objects i hi'
      g'.currentBatch = some (batchId', bc'?) →
      resolveLiveObjects g' (interpEnv g' ctx') objs' = #[o'] →
      g'.cantBecomeSuspected o' = false →
      g'.findObjectIdx? o'.id = some i →
      let g'' := (g'.execPermanent ctx' (.setDesignation objs' .suspected true)).1
      ∃ (hi'' : i < g''.objects.size),
        (GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
          (valid := fun xs idx => idx < xs.size) g''.objects i hi'').status.suspected = true ∧
        (GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
          (valid := fun xs idx => idx < xs.size) g''.objects i hi'').status.suspectedEventIdx =
            some (g.events.size + 2) := by
  intro g' hi' o' hbatch' hres' hallowed' hidx' g''
  have h1 := execPermanent_unsuspect_suspected_inBatch g ctx objs o i batchId bc? hbatch hres hbf hsus hidx
  rcases h1.2.2.2.1 with ⟨_, hslot⟩
  have hbf' : o'.isOnBattlefield = true := by
    dsimp only [o']
    rw [hslot]
    unfold GameObject.isOnBattlefield at hslotBf ⊢
    exact hslotBf
  have hunsus' : o'.status.suspected = false := by
    dsimp only [o']
    rw [hslot]
  have h2 := execPermanent_suspect_unsuspected_inBatch g' ctx' objs' o' i batchId' bc'?
    hbatch' hres' hbf' hunsus' hallowed' hidx'
  rcases h2.2.2.2.1 with ⟨hi'', hslot''⟩
  have hevSz' : g'.events.size = g.events.size + 2 := h1.2.2.2.2.2.1
  refine ⟨hi'', ?_, ?_⟩
  · rw [hslot'']
  · rw [hslot'', hevSz']

/-- CR 613.7: Immediately after `execPermanent` suspects an unsuspected
battlefield permanent `o` in an open batch, `g'.suspectedTimestamp o.id` equals
`(1, g.events.size)`—the exact Layer 6 timestamp of the `.suspected` designation event. -/
theorem execPermanent_suspect_unsuspected_inBatch_timestamp (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o : GameObject) (i : Nat)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hbf : o.isOnBattlefield = true)
    (hunsus : o.status.suspected = false)
    (hallowed : g.cantBecomeSuspected o = false)
    (hidx : g.findObjectIdx? o.id = some i) :
    let g' := (g.execPermanent ctx (.setDesignation objs .suspected true)).1
    g'.findObjectIdx? o.id = some i →
    g'.suspectedTimestamp o.id = (1, g.events.size) := by
  intro g' hidx'
  have h1 := execPermanent_suspect_unsuspected_inBatch g ctx objs o i batchId bc? hbatch hres hbf hunsus hallowed hidx
  rcases h1.2.2.2.1 with ⟨hi', hslot⟩
  have hevSz : g'.events.size = g.events.size + 2 := h1.2.2.2.2.2.1
  have hfind' : g'.findObject? o.id = some (g'.objects[i]'hi') := by
    unfold findObject?
    rw [hidx']
    exact Array.getElem?_eq_getElem hi'
  refine suspectedTimestamp_some_lt g' o.id (g'.objects[i]'hi') g.events.size hfind' ?_ (by omega)
  rw [hslot]

/-- CR 701.60a / CR 613.7: Immediately after `execPermanent` causes a suspected battlefield
permanent `o` to no longer be suspected in an open batch, `g'.suspectedTimestamp o.id` resets
to `(0, 1)`. -/
theorem execPermanent_unsuspect_suspected_inBatch_timestamp (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o : GameObject) (i : Nat)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hbf : o.isOnBattlefield = true)
    (hsus : o.status.suspected = true)
    (hidx : g.findObjectIdx? o.id = some i) :
    let g' := (g.execPermanent ctx (.setDesignation objs .suspected false)).1
    g'.findObjectIdx? o.id = some i →
    g'.suspectedTimestamp o.id = (0, 1) := by
  intro g' hidx'
  have h1 := execPermanent_unsuspect_suspected_inBatch g ctx objs o i batchId bc? hbatch hres hbf hsus hidx
  rcases h1.2.2.2.1 with ⟨hi', hslot⟩
  have hfind' : g'.findObject? o.id = some (g'.objects[i]'hi') := by
    unfold findObject?
    rw [hidx']
    exact Array.getElem?_eq_getElem hi'
  refine suspectedTimestamp_none_idx g' o.id (g'.objects[i]'hi') hfind' ?_
  rw [hslot]

/-! ### 9. Trigger Matching (CR 603.2) & Trigger-Predicate Identification (CR 701.60a–b,d) -/

theorem TriggerPattern.becomesDesignation_suspected_flattenDisjuncts (subj : ObjectPred) :
    (TriggerPattern.becomesDesignation subj .suspected).flattenDisjuncts =
      #[(TriggerPattern.becomesDesignation subj .suspected, #[])] := rfl

theorem TriggerPattern.becomesDesignation_suspected_usesLookBack_false (subj : ObjectPred) :
    (TriggerPattern.becomesDesignation subj .suspected).usesLookBack = false := rfl

theorem TriggerPattern.becomesDesignation_suspected_isAttackTrigger_false (subj : ObjectPred) :
    (TriggerPattern.becomesDesignation subj .suspected).isAttackTrigger = false := rfl

theorem TriggerPattern.becomesDesignation_suspected_outerWhenConds_empty (subj : ObjectPred) :
    (TriggerPattern.becomesDesignation subj .suspected).outerWhenConds = #[] := rfl

theorem TriggerPattern.becomesDesignation_suspected_defaultWord_this :
    (TriggerPattern.becomesDesignation (.sameAs .this) .suspected).defaultWord = .when := rfl

theorem TriggerPattern.becomesDesignation_suspected_label (subj : ObjectPred) :
    (TriggerPattern.becomesDesignation subj .suspected).label = "designation trigger" := rfl

/-- CR 701.60b / CR 603.2: `patternCouldMatchMask` for `.becomesDesignation subj .suspected`
is controlled solely by `m.hasDesignation`. -/
theorem patternCouldMatchMask_becomesDesignation_suspected (m : BatchEventMask)
    (subj : ObjectPred) :
    patternCouldMatchMask m (.becomesDesignation subj .suspected) = m.hasDesignation := rfl

/-- CR 701.60d / CR 603.2: An empty event batch (such as when attempting to suspect an
already-suspected permanent or non-permanent emits zero rules events) has
`hasDesignation = false`, so `patternCouldMatchMask` rejects
`.becomesDesignation subj .suspected` in O(1). -/
theorem patternCouldMatchMask_empty_becomesDesignation_suspected
    (hasControlLost : Bool) (subj : ObjectPred) :
    patternCouldMatchMask (BatchEventMask.ofBatch #[] hasControlLost)
      (.becomesDesignation subj .suspected) = false := rfl

/-- CR 701.60b / CR 603.2: A singleton batch containing a `.suspected` designation rules
event sets `hasDesignation = true` and passes the O(1) `patternCouldMatchMask` pre-filter for
`.becomesDesignation subj .suspected`. -/
theorem batchEventMask_ofBatch_designation_suspected (turn : Nat) (eo : EventObject)
    (gained : Bool) (cause : EventCause) (bid? : Option BatchId) (hasControlLost : Bool) :
    (BatchEventMask.ofBatch
      #[GameEvent.rules turn (.permanent (.designation eo .suspected gained)) cause bid?]
      hasControlLost).hasDesignation = true := rfl

theorem patternCouldMatchMask_designation_suspected (turn : Nat) (eo : EventObject)
    (gained : Bool) (cause : EventCause) (bid? : Option BatchId)
    (hasControlLost : Bool) (subj : ObjectPred) :
    patternCouldMatchMask
      (BatchEventMask.ofBatch
        #[GameEvent.rules turn (.permanent (.designation eo .suspected gained)) cause bid?]
        hasControlLost)
      (.becomesDesignation subj .suspected) = true := rfl

private theorem forIn_list_foldl_id_sus {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

private theorem foldl_fst_const_rest_sus {α β γ : Type} (l : List α) (a : β) (c : γ) (f : β → α → β) :
    (l.foldl (fun (st : β × γ) x => (f st.1 x, st.2)) (a, c)).1 = l.foldl f a := by
  induction l generalizing a with
  | nil => rfl
  | cons x rest ih => exact ih (f a x)

private def suspectDesignationEventStep (post : Game) (src : GameObject) (srcCtrl : PlayerId)
    (subj : ObjectPred) (matchCtx? : Option TriggerMatchCtx)
    (batch : Array GameEvent) (hits : Array TriggerMatchPayload) (eIdx : Nat) :
    Array TriggerMatchPayload :=
  match batch[eIdx]? with
  | none => hits
  | some e =>
    match e.change with
    | .rules (.permanent (.designation eo d true)) =>
      if !eo.phasedOut && d.tag == .suspected then
        let dObj := findTriggerEventObj post eo
        if post.evalTriggerPred src srcCtrl dObj subj (matchCtx? := matchCtx?) then
          hits.push {
            eventIdx := eIdx
            cause := some dObj
            causeController := (post.controllerOf dObj).orElse (fun _ => eo.controller)
            groupPlayer? := (post.controllerOf dObj).orElse (fun _ => eo.controller)
            groupSourceId? := some dObj.id }
        else hits
      else hits
    | _ => hits

private theorem matchPermanentStatePattern_becomesDesignation_suspected_eq_foldl
    (pre : GameSnapshot) (post board : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (ab : TriggeredAbility) (subj : ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post batch board src srcCtrl ab
      (.becomesDesignation subj .suspected) controlLostList countIntoLk matchCtx? =
      (List.range' 0 batch.size 1).foldl
        (suspectDesignationEventStep post src srcCtrl subj matchCtx? batch) #[] := by
  unfold matchPermanentStatePattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrange0 : List.range' [0:batch.size].start [0:batch.size].size [0:batch.size].step =
      List.range' 0 batch.size 1 := by
    simp [Std.Legacy.Range.size]
  rw [hrange0]
  let step3 := fun (st : Array TriggerMatchPayload × Array ObjectId × Array ObjectId) (eIdx : Nat) =>
    (suspectDesignationEventStep post src srcCtrl subj matchCtx? batch st.1 eIdx, st.2)
  have hbind : ∀ {α β : Type} (m : Id α) (a : α) (k : α → Id β),
      m = pure a → (Bind.bind m k).run = (k a).run := fun _ _ _ hm => by
    rw [hm]; rfl
  refine (hbind _ ((List.range' 0 batch.size 1).foldl step3 (#[], #[], #[])) _ ?_).trans
    (foldl_fst_const_rest_sus _ #[] (#[], #[]) _)
  rw [← forIn_list_foldl_id_sus]
  congr 1
  funext eIdx st
  rcases st with ⟨hits, tapped, counterPut⟩
  dsimp only [step3, suspectDesignationEventStep]
  cases batch[eIdx]? with
  | none => rfl
  | some e =>
    dsimp only
    cases e.change with
    | engine _ => rfl
    | rules r =>
      cases r with
      | permanent pe =>
        cases pe with
        | designation eo d gained =>
          cases gained with
          | false => rfl
          | true =>
            dsimp only
            split
            · simp only [Bool.not_false, ↓reduceIte, Bool.true_and]
              split <;> rfl
            · rfl
        | _ => rfl
      | _ => rfl

/-- CR 701.60d / CR 603.2: On an empty batch, `matchPermanentStatePattern` and
`matchAtomicPattern` for `.becomesDesignation subj .suspected` return `#[]`. -/
theorem matchPermanentStatePattern_becomesDesignation_suspected_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post #[] board src srcCtrl ab
      (.becomesDesignation subj .suspected) controlLostList countIntoLk matchCtx? = #[] := by
  rw [matchPermanentStatePattern_becomesDesignation_suspected_eq_foldl]
  rfl

theorem matchAtomicPattern_becomesDesignation_suspected_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post #[] board src srcCtrl ab
      (.becomesDesignation subj .suspected) controlLostList matchCtx? = #[] := by
  unfold matchAtomicPattern
  dsimp only
  rw [matchPermanentStatePattern_becomesDesignation_suspected_empty]
  rfl

private theorem matchPermanentStatePattern_becomesDesignation_suspected_singleton
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (e : GameEvent)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post #[e] board src srcCtrl ab
      (.becomesDesignation subj .suspected) controlLostList countIntoLk matchCtx? =
      suspectDesignationEventStep post src srcCtrl subj matchCtx? #[e] #[] 0 := by
  rw [matchPermanentStatePattern_becomesDesignation_suspected_eq_foldl]
  rfl

/-- CR 701.60a / CR 603.2: On a singleton batch recording a phased-in `.suspected`
designation gain (`gained = true`, `eo.phasedOut = false`), `matchPermanentStatePattern` for
`.becomesDesignation subj .suspected` yields exactly one trigger payload pointing to
`findTriggerEventObj post eo` when `subj` holds. -/
theorem matchPermanentStatePattern_becomesDesignation_suspected_singleton_hit
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (eo : EventObject) (cause : EventCause) (bid? : Option BatchId)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hphased : eo.phasedOut = false)
    (hpred : post.evalTriggerPred src srcCtrl (findTriggerEventObj post eo) subj
      (matchCtx? := matchCtx?) = true) :
    let dObj := findTriggerEventObj post eo
    matchPermanentStatePattern pre post
      #[GameEvent.rules turn (.permanent (.designation eo .suspected true)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .suspected)
      controlLostList countIntoLk matchCtx? =
      #[{ eventIdx := 0
          cause := some dObj
          causeController := (post.controllerOf dObj).orElse (fun _ => eo.controller)
          groupPlayer? := (post.controllerOf dObj).orElse (fun _ => eo.controller)
          groupSourceId? := some dObj.id }] := by
  rw [matchPermanentStatePattern_becomesDesignation_suspected_singleton]
  unfold suspectDesignationEventStep
  have h0 : (#[GameEvent.rules turn (.permanent (.designation eo .suspected true)) cause bid?])[0]? =
      some (GameEvent.rules turn (.permanent (.designation eo .suspected true)) cause bid?) := rfl
  rw [h0]
  dsimp only [GameEvent.change, PermanentDesignation.tag]
  have htag : (PermanentDesignationTag.suspected == PermanentDesignationTag.suspected) = true := rfl
  simp only [hphased, Bool.not_false, Bool.true_and, htag, ↓reduceIte, hpred]
  rfl

/-- CR 701.60a / CR 603.2: When the subject predicate `subj` fails on the post-event object,
a `.suspected` designation gain produces `#[]`. -/
theorem matchPermanentStatePattern_becomesDesignation_suspected_singleton_miss
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (eo : EventObject) (cause : EventCause) (bid? : Option BatchId)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hpred : post.evalTriggerPred src srcCtrl (findTriggerEventObj post eo) subj
      (matchCtx? := matchCtx?) = false) :
    matchPermanentStatePattern pre post
      #[GameEvent.rules turn (.permanent (.designation eo .suspected true)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .suspected)
      controlLostList countIntoLk matchCtx? = #[] := by
  rw [matchPermanentStatePattern_becomesDesignation_suspected_singleton]
  unfold suspectDesignationEventStep
  have h0 : (#[GameEvent.rules turn (.permanent (.designation eo .suspected true)) cause bid?])[0]? =
      some (GameEvent.rules turn (.permanent (.designation eo .suspected true)) cause bid?) := rfl
  rw [h0]
  dsimp only [GameEvent.change, PermanentDesignation.tag]
  have htag : (PermanentDesignationTag.suspected == PermanentDesignationTag.suspected) = true := rfl
  cases hph : eo.phasedOut with
  | true => rfl
  | false =>
    simp only [Bool.not_false, Bool.true_and, htag, ↓reduceIte, hpred, Bool.false_eq_true]

/-- CR 701.60a / CR 603.2: A `gained = false` designation event (causing a permanent to no
longer be suspected) never matches `.becomesDesignation subj .suspected`. -/
theorem matchPermanentStatePattern_becomesDesignation_suspected_false_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (eo : EventObject) (cause : EventCause) (bid? : Option BatchId)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post
      #[GameEvent.rules turn (.permanent (.designation eo .suspected false)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .suspected)
      controlLostList countIntoLk matchCtx? = #[] := by
  rw [matchPermanentStatePattern_becomesDesignation_suspected_singleton]
  rfl

/-- CR 701.60b / CR 603.2: A non-`.suspected` designation event (`d ≠ .suspected`) never
matches `.becomesDesignation subj .suspected`. -/
theorem matchPermanentStatePattern_becomesDesignation_suspected_other_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (eo : EventObject) (d : PermanentDesignation) (hd : d ≠ .suspected)
    (gained : Bool) (cause : EventCause) (bid? : Option BatchId)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post
      #[GameEvent.rules turn (.permanent (.designation eo d gained)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .suspected)
      controlLostList countIntoLk matchCtx? = #[] := by
  have htag : (d.tag == .suspected) = false := by
    cases d <;> first | exact absurd rfl hd | rfl
  rw [matchPermanentStatePattern_becomesDesignation_suspected_singleton]
  cases gained with
  | false => rfl
  | true =>
    unfold suspectDesignationEventStep
    have h0 : (#[GameEvent.rules turn (.permanent (.designation eo d true)) cause bid?])[0]? =
        some (GameEvent.rules turn (.permanent (.designation eo d true)) cause bid?) := rfl
    rw [h0]
    dsimp only [GameEvent.change]
    simp only [htag, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- CR 702.26b / CR 603.2: A phased-out snapshot (`eo.phasedOut = true`) never
matches `.becomesDesignation subj .suspected`. -/
theorem matchPermanentStatePattern_becomesDesignation_suspected_phasedOut_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (eo : EventObject) (cause : EventCause) (bid? : Option BatchId)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hphased : eo.phasedOut = true) :
    matchPermanentStatePattern pre post
      #[GameEvent.rules turn (.permanent (.designation eo .suspected true)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .suspected)
      controlLostList countIntoLk matchCtx? = #[] := by
  rw [matchPermanentStatePattern_becomesDesignation_suspected_singleton]
  unfold suspectDesignationEventStep
  have h0 : (#[GameEvent.rules turn (.permanent (.designation eo .suspected true)) cause bid?])[0]? =
      some (GameEvent.rules turn (.permanent (.designation eo .suspected true)) cause bid?) := rfl
  rw [h0]
  dsimp only [GameEvent.change]
  simp only [hphased, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- CR 701.60a / CR 603.2: Under `.perOccurrence` grouping, `matchAtomicPattern` for
`.becomesDesignation subj .suspected` on a matching singleton `.suspected` gain batch returns
the exact singleton `TriggerMatchPayload`. -/
theorem matchAtomicPattern_becomesDesignation_suspected_singleton_perOccurrence
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (hgrp : ab.grouping = .perOccurrence)
    (turn : Nat) (eo : EventObject) (cause : EventCause) (bid? : Option BatchId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx)
    (hphased : eo.phasedOut = false)
    (hpred : post.evalTriggerPred src srcCtrl (findTriggerEventObj post eo) subj
      (matchCtx? := matchCtx?) = true) :
    let dObj := findTriggerEventObj post eo
    matchAtomicPattern pre post
      #[GameEvent.rules turn (.permanent (.designation eo .suspected true)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .suspected)
      controlLostList matchCtx? =
      #[{ eventIdx := 0
          cause := some dObj
          causeController := (post.controllerOf dObj).orElse (fun _ => eo.controller)
          groupPlayer? := (post.controllerOf dObj).orElse (fun _ => eo.controller)
          groupSourceId? := some dObj.id }] := by
  unfold matchAtomicPattern
  dsimp only
  rw [matchPermanentStatePattern_becomesDesignation_suspected_singleton_hit
    pre post board src srcCtrl ab subj turn eo cause bid? controlLostList _ matchCtx? hphased hpred]
  rw [hgrp]
  rfl

/-- CR 701.60b: Evaluating `ObjectPred.hasDesignation .suspected` in `Game.evalTriggerPred`
reads solely `target.status.suspected`, regardless of whether `matchCtx?` is `none` or
`some mc`. -/
theorem evalTriggerPred_hasDesignation_suspected (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (target : GameObject)
    (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.hasDesignation .suspected)
      triggerSubject? matchCtx? = target.status.suspected := by
  unfold evalTriggerPred
  cases matchCtx? with
  | none =>
    unfold evalStaticPredL5 evalStaticPredCore
    exact EvalExpr.evalObjectPredWith_hasDesignation_suspected _ g _ (.live target) {}
  | some mc =>
    exact EvalExpr.evalObjectPredWith_hasDesignation_suspected _ g _ (.live target) {}

end Game
end Mtg.Engine
