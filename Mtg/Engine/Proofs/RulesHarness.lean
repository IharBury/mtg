import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Game.TriggerMatch.Patterns
import Mtg.Engine.Proofs.RulesHarnessCore

/-!
# CR 701.64 Harness Execution & Trigger Proofs (`Mtg.Engine.Proofs.RulesHarness`)

Non-precompiled higher-tier Tier-B formal proof suite (compiling off
`Mtg.Engine.CardPrint` and `Mtg.Engine.OracleParser`, re-exporting
`Mtg.Engine.Proofs.RulesHarnessCore`) covering **CR 701.64 (Harness)**
(subrules **CR 701.64a–b** on the 6 November 2026 Comprehensive Rules) and its
interactions with CR 110.1, CR 113.7a, CR 400.7, CR 603.2 / 603.4, and
CR 702.26b:

- **CR 701.64a–b / CR 110.1 / CR 400.7 / CR 702.26b** (`resolveLiveObjects` for
  `ObjectExpr.this` and `Game.execPermanent` on
  `PermanentOp.setDesignation objs .harnessed value`):
  - Battlefield-only permanent guard (**CR 701.64b / CR 110.1 / CR 702.26b**, plus
    **CR 400.7** for departed sources): only live phased-in battlefield permanents can
    become harnessed; empty resolution, non-battlefield objects, phased-out permanents,
    missing sources, sources that left the battlefield before resolution (even with LKI
    snapshots present), and multi-object batches where every resolved object is not a
    phased-in battlefield permanent produce `(g, none, #[])` with zero events emitted.
  - Strict **CR 701.64a** idempotence: attempting to harness an already-harnessed
    permanent (`value = true` with `o.status.harnessed = true`) produces `(g, none, #[])`
    with zero state change, zero designation events, and zero log messages.
  - End-to-end open-batch execution (`execPermanent_harness_unharnessed_inBatch`
    and `execPermanent_harness_this_unharnessed_inBatch`): harnessing an
    unharnessed battlefield permanent sets solely `status.harnessed := true` on
    its slot, leaves every other object unchanged, records the `.rules`
    `.permanent (.designation (g.snapshot o) .harnessed true)` event stamped
    with the current batch id plus the harness log message, and makes any
    immediate second harness on the resulting state a strict no-op
    (`execPermanent_harness_twice_idempotent`).
- **CR 701.64a–b / CR 603.2 / CR 603.4** (trigger-pattern matching, designation
  reads, and trigger-condition evaluation):
  - `TriggerPattern.becomesDesignation subj .harnessed` metadata
    (`flattenDisjuncts`, `usesLookBack`, `isAttackTrigger`, `outerWhenConds`,
    `defaultWord`, `label`) and `BatchEventMask` / `patternCouldMatchMask`
    soundness (**CR 603.2**)—including proving that an empty rules-event batch (as
    produced by a redundant CR 701.64a harness) can never match `.becomesDesignation`.
  - Exact singleton-batch evaluation of `matchPermanentStatePattern` and
    `matchAtomicPattern` for `.becomesDesignation subj .harnessed` (**CR 603.2**:
    firing on phased-in `gained = true` `.harnessed` designation events whose
    post-event object satisfies `subj`, and rejecting empty batches, `gained = false`,
    non-`.harnessed` designations, and phased-out snapshots).
  - Designation marker reads in `Game.evalTriggerPred` (`ObjectPred.hasDesignation .harnessed`,
    **CR 701.64b**) and `Game.evalTriggerCond` (`TriggeredAbility.condSourceHarnessed`:
    live source **CR 701.64b**, LKI snapshot **CR 701.64b / CR 113.7a**, departed-source
    LKI **CR 701.64b / CR 113.7a / CR 400.7**), and `Game.triggerConditionHolds` for
    `.whenCond` (**CR 701.64b / CR 603.2**) and intervening-`"if"` (**CR 701.64b /
    CR 603.4**) clauses checking whether the source permanent is harnessed.
-/

namespace Mtg.Engine
namespace Game

/-! ### 7. `execPermanent` Execution, Non-Permanent Guard & Strict Idempotence (CR 701.64a–b / CR 110.1 / CR 400.7 / CR 702.26b) -/

private theorem findObjectIdx?_pushEvent (g : Game) (e : GameEvent) (id : ObjectId) :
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

private theorem foldl_harness_all_skipped (xs : Array GameObject) (g : Game)
    (value : Bool) (cause : EventCause)
    (hskip : ∀ o ∈ xs, o.isOnBattlefield = false ∨ o.status.harnessed = value) :
    ((xs.filter (·.isOnBattlefield)).foldl (fun g o =>
      if value == o.status.harnessed then g
      else
        let g := g.record (GameEvent.designation g.turnNumber (g.snapshot o) .harnessed value (cause := cause))
        if value then g.logMsg s!"{g.name o} is harnessed" else g) g) = g := by
  have hlist : ∀ (ys : List GameObject) (acc : Game),
      (∀ o ∈ ys, o.isOnBattlefield = false ∨ o.status.harnessed = value) →
      (ys.filter (·.isOnBattlefield)).foldl (fun g o =>
        if value == o.status.harnessed then g
        else
          let g := g.record (GameEvent.designation g.turnNumber (g.snapshot o) .harnessed value (cause := cause))
          if value then g.logMsg s!"{g.name o} is harnessed" else g) acc = acc := by
    intro ys
    induction ys with
    | nil => intro acc _; rfl
    | cons o rest ih =>
      intro acc h
      have ho := h o (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, x.isOnBattlefield = false ∨ x.status.harnessed = value :=
        fun x hx => h x (List.mem_cons_of_mem _ hx)
      cases hbf : o.isOnBattlefield with
      | false =>
        simp only [List.filter_cons, hbf, Bool.false_eq_true, ↓reduceIte]
        exact ih acc hrest
      | true =>
        have hval : o.status.harnessed = value := by
          rcases ho with h1 | h2
          · rw [hbf] at h1; cases h1
          · exact h2
        have hbeq : (value == o.status.harnessed) = true := beq_iff_eq.mpr hval.symm
        simp only [List.filter_cons, hbf, ↓reduceIte, List.foldl_cons, hbeq]
        exact ih acc hrest
  rw [← Array.foldl_toList, Array.toList_filter]
  exact hlist xs.toList g (fun o ho => hskip o (Array.mem_def.mpr ho))

/-- CR 701.64b / CR 110.1: When `objs` resolves to no live objects, executing
`PermanentOp.setDesignation objs .harnessed value` leaves `g` completely
unchanged and produces no output or continuations. -/
theorem execPermanent_harness_empty (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (value : Bool)
    (hempty : resolveLiveObjects g (interpEnv g ctx) objs = #[]) :
    g.execPermanent ctx (.setDesignation objs .harnessed value) = (g, none, #[]) := by
  rw [execPermanent_setDesignation_harnessed]
  dsimp only
  rw [hempty]
  rfl

/-- CR 701.64b / CR 110.1 / CR 702.26b: Only phased-in battlefield permanents
can be or become harnessed. When `objs` resolves to a single non-battlefield
object or phased-out permanent (`o.isOnBattlefield = false`), `execPermanent`
leaves `g` completely unchanged and emits zero events. -/
theorem execPermanent_harness_nonBattlefield (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (value : Bool) (o : GameObject)
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hnotbf : o.isOnBattlefield = false) :
    g.execPermanent ctx (.setDesignation objs .harnessed value) = (g, none, #[]) := by
  rw [execPermanent_setDesignation_harnessed]
  dsimp only
  rw [hres]
  have hfilt : (#[o].filter (·.isOnBattlefield)) = #[] := by
    simp [Array.filter, hnotbf]
  rw [hfilt]
  rfl

/-- CR 701.64a: Strict idempotence of harnessing — when `objs` resolves to a
permanent that is already harnessed (`o.status.harnessed = true`), executing
`PermanentOp.setDesignation objs .harnessed true` leaves `g` completely
unchanged (zero designation events, zero log messages). -/
theorem execPermanent_harness_already_harnessed (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o : GameObject)
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hhar : o.status.harnessed = true) :
    g.execPermanent ctx (.setDesignation objs .harnessed true) = (g, none, #[]) := by
  rw [execPermanent_setDesignation_harnessed]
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
    simp [hhar]

/-- CR 701.64b / CR 110.1 / CR 702.26b (for the non-battlefield / phased-out
disjunct): Multi-object skip theorem — if every resolved live object is either
not a phased-in battlefield permanent or already has `status.harnessed = value`,
`execPermanent` leaves `g` completely unchanged and emits zero events. -/
theorem execPermanent_harness_all_skipped (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (value : Bool)
    (hskip : ∀ o ∈ resolveLiveObjects g (interpEnv g ctx) objs,
      o.isOnBattlefield = false ∨ o.status.harnessed = value) :
    g.execPermanent ctx (.setDesignation objs .harnessed value) = (g, none, #[]) := by
  rw [execPermanent_setDesignation_harnessed]
  dsimp only
  rw [foldl_harness_all_skipped _ g value (interpCause g ctx) hskip]

/-- CR 701.64b / CR 110.1: With no `sourceId`, `resolveLiveObjects` on `.this`
returns `#[]` (even if `ctx.sourceSnapshot` is populated with an LKI snapshot). -/
theorem resolveLiveObjects_this_noSource_harness (g : Game) (ctx : InterpCtx)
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

/-- CR 701.64b / CR 110.1 / CR 113.7a / CR 400.7: When the ability's source
permanent has already left the battlefield before resolution
(`g.findLiveSourceObject? sid = none`), `resolveLiveObjects` on `.this` returns
`#[]` regardless of any LKI snapshots in `g.currentTriggerLkiObjects`,
`ctx.sourceSnapshot`, or `g.lastKnownBefore?`. -/
theorem resolveLiveObjects_this_departed_harness (g : Game) (ctx : InterpCtx) (sid : ObjectId)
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

/-- When the source permanent is still live (`g.findLiveSourceObject? sid = some o`)
and not overridden by a trigger LKI entry, `resolveLiveObjects` on `.this`
resolves to `#[o]`. -/
theorem resolveLiveObjects_this_live_harness (g : Game) (ctx : InterpCtx) (sid : ObjectId)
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

/-- CR 701.64b / CR 110.1: Executing `"Harness [this permanent]"` when
`ctx.sourceId = none` leaves `g` completely unchanged and emits zero events. -/
theorem execPermanent_harness_this_noSource (g : Game) (ctx : InterpCtx)
    (hsrc : ctx.sourceId = none) :
    g.execPermanent ctx (.setDesignation .this .harnessed true) = (g, none, #[]) :=
  execPermanent_harness_empty g ctx .this true (resolveLiveObjects_this_noSource_harness g ctx hsrc)

/-- CR 701.64b / CR 110.1 / CR 400.7: Executing `"Harness [this permanent]"`
after the source permanent has left the battlefield before resolution
(`g.findLiveSourceObject? sid = none`) leaves `g` completely unchanged and
emits zero events. -/
theorem execPermanent_harness_this_departed (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (hsrc : ctx.sourceId = some sid)
    (hgone : g.findLiveSourceObject? sid = none) :
    g.execPermanent ctx (.setDesignation .this .harnessed true) = (g, none, #[]) :=
  execPermanent_harness_empty g ctx .this true
    (resolveLiveObjects_this_departed_harness g ctx sid hsrc hgone)

/-- CR 701.64b / CR 110.1 / CR 702.26b: Executing `"Harness [this permanent]"`
when the live source object is not on the battlefield (or is phased out) leaves
`g` completely unchanged. -/
theorem execPermanent_harness_this_nonBattlefield (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (o : GameObject)
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some o)
    (hnotbf : o.isOnBattlefield = false) :
    g.execPermanent ctx (.setDesignation .this .harnessed true) = (g, none, #[]) :=
  execPermanent_harness_nonBattlefield g ctx .this true o
    (resolveLiveObjects_this_live_harness g ctx sid o hsrc hlki hlive) hnotbf

/-- CR 701.64a: Executing `"Harness [this permanent]"` when the live source
permanent is already harnessed leaves `g` completely unchanged. -/
theorem execPermanent_harness_this_already_harnessed (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (o : GameObject)
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some o)
    (hhar : o.status.harnessed = true) :
    g.execPermanent ctx (.setDesignation .this .harnessed true) = (g, none, #[]) :=
  execPermanent_harness_already_harnessed g ctx .this o
    (resolveLiveObjects_this_live_harness g ctx sid o hsrc hlki hlive) hhar

/-- CR 701.64a–b: End-to-end open-batch execution of
`PermanentOp.setDesignation objs .harnessed true` on a single unharnessed
phased-in battlefield permanent `o` at slot `i`:
1. Returns `(g', none, #[])` with no continuations.
2. Preserves `g.objects.size`, sets solely `status.harnessed := true` on slot `i`,
   and leaves every other object slot `k ≠ i` bit-for-bit identical.
3. Appends exactly two events: at `g.events.size`, the `.rules`
   `PermanentEvent.designation (g.snapshot o) .harnessed true` event stamped with
   the open `batchId`, followed at `g.events.size + 1` by the `.logMsg` event. -/
theorem execPermanent_harness_unharnessed_inBatch (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o : GameObject) (i : Nat)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hbf : o.isOnBattlefield = true)
    (hunhar : o.status.harnessed = false)
    (hidx : g.findObjectIdx? o.id = some i) :
    let res := g.execPermanent ctx (.setDesignation objs .harnessed true)
    let g' := res.1
    let hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hidx
    res.2.1 = none ∧
    res.2.2 = #[] ∧
    g'.objects.size = g.objects.size ∧
    (∃ (hi' : i < g'.objects.size),
      GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
          (valid := fun xs idx => idx < xs.size) g'.objects i hi' =
        { g.objects[i]'hi with status := { (g.objects[i]'hi).status with harnessed := true } }) ∧
    (∀ (k : Nat) (hk : k < g.objects.size) (hk' : k < g'.objects.size),
      k ≠ i →
        GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
          (valid := fun xs idx => idx < xs.size) g'.objects k hk' = g.objects[k]'hk) ∧
    g'.events.size = g.events.size + 2 ∧
    (∃ (hev : g.events.size < g'.events.size),
      (GetElem.getElem (coll := Array GameEvent) (idx := Nat) (elem := GameEvent)
          (valid := fun xs idx => idx < xs.size) g'.events g.events.size hev).change =
        .rules (.permanent (.designation (g.snapshot o) .harnessed true)) ∧
      (GetElem.getElem (coll := Array GameEvent) (idx := Nat) (elem := GameEvent)
          (valid := fun xs idx => idx < xs.size) g'.events g.events.size hev).batch = some batchId) := by
  have hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hidx
  have hfilt : (#[o].filter (·.isOnBattlefield)) = #[o] := by
    simp [Array.filter, hbf]
  -- Simplify `execPermanent` down to `logMsg (record ...)`.
  have hexec :
      g.execPermanent ctx (.setDesignation objs .harnessed true) =
        (let g1 := g.record (GameEvent.designation g.turnNumber (g.snapshot o) .harnessed true
            (cause := interpCause g ctx))
         g1.logMsg s!"{g1.name o} is harnessed", none, #[]) := by
    rw [execPermanent_setDesignation_harnessed]
    dsimp only
    rw [hres, hfilt]
    simp [hunhar]
  -- Unfold `record` inside the open batch `some (batchId, bc?)`.
  let cause := interpCause g ctx
  let snap := g.snapshot o
  have hsnapId : snap.id = some o.id := rfl
  let ev0 : GameEvent := GameEvent.designation g.turnNumber snap .harnessed true (cause := cause)
  let rc := g.resolveCauseInBatch bc? cause
  let e' : GameEvent := .rules g.turnNumber (.permanent (.designation snap .harnessed true)) rc.1 (some batchId)
  let evIdx := g.events.size
  let gPush := g.pushEvent e'
  let gMeta : Game :=
    { gPush with
      nextBatchId := max gPush.nextBatchId (batchId.raw + 1)
      currentBatch := gPush.currentBatch.map (fun (bid, _) => (bid, rc.2.2)) }
  let gApplied := gMeta.applyChange (.rules (.permanent (.designation snap .harnessed true))) (some evIdx)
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
  -- Index lookup on `gMeta` matches `g`.
  have hidxMeta : gMeta.findObjectIdx? o.id = some i := by
    have h1 : gMeta.findObjectIdx? o.id = gPush.findObjectIdx? o.id :=
      findObjectIdx?_eq_of_sameObjIds (g1 := gMeta) (g2 := gPush) rfl (fun _ _ => rfl) rfl rfl rfl o.id
    rw [h1, findObjectIdx?_pushEvent, hidx]
  have hidxMetaEv : findEventObjectIdx? gMeta snap.id = some i := by
    unfold findEventObjectIdx?
    rw [hsnapId]
    exact hidxMeta
  have hdesig :
      gApplied = gMeta.applyPermanentDesignationEvent snap .harnessed true (some evIdx) :=
    applyChange_permanent_designation_harnessed gMeta snap true (some evIdx)
  have happliedStep :=
    applyPermanentDesignationEvent_harnessed_some gMeta snap true (some evIdx) i hidxMetaEv
  -- `gApplied` objects equal `gMeta.objects.set i ...`.
  have h1Sz : g1.objects.size = g.objects.size := by
    have h1eq : g1.objects = gApplied.objects := by
      dsimp only [g1]; cases rc.2.1 <;> rfl
    rw [h1eq, hdesig]
    exact happliedStep.1
  -- `logMsg` preserves `objects` identically.
  let g2 := g1.logMsg s!"{g1.name o} is harnessed"
  have hlogObj : g2.objects = g1.objects := by
    dsimp only [g2]
    unfold logMsg change applyEngineEvent
    dsimp only [GameEvent.engine, GameEvent.change]
    exact applyChange_logMsg_objects (g1.pushEvent (GameEvent.engine g1.turnNumber (.logMsg s!"{g1.name o} is harnessed")))
      s!"{g1.name o} is harnessed" (some g1.events.size)
  have h2Sz : g2.objects.size = g.objects.size := by
    rw [hlogObj, h1Sz]
  -- Event array tracking through `gPush` → `gApplied` → `g1` → `g2`.
  have hevApplied : gApplied.events = gPush.events := by
    rw [hdesig, applyPermanentDesignationEvent_harnessed]
    split <;> rfl
  have hev1 : g1.events = g.events.push e' := by
    have h1e : g1.events = gApplied.events := by
      dsimp only [g1]; cases rc.2.1 <;> rfl
    rw [h1e, hevApplied]
    rfl
  let logEv : GameEvent := GameEvent.engine g1.turnNumber (.logMsg s!"{g1.name o} is harnessed")
  have hev2 : g2.events = (g.events.push e').push logEv := by
    have hlogEv : g2.events = g1.events.push logEv := by
      dsimp only [g2]
      unfold logMsg change applyEngineEvent
      dsimp only [logEv, GameEvent.engine, GameEvent.change]
      unfold applyChange
      rfl
    rw [hlogEv, hev1]
  -- Assemble all conclusions cleanly.
  dsimp only
  rw [hexec]
  dsimp only
  rw [show g.record (GameEvent.designation g.turnNumber (g.snapshot o) .harnessed true (cause := interpCause g ctx)) = g1 from hrec]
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
          status := { (gMeta.objects[i]'(gMeta.findObjectIdx?_lt o.id i hidxMeta)).status with harnessed := true } } := by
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
        .rules (.permanent (.designation (g.snapshot o) .harnessed true)) ∧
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

/-- CR 701.64a–b: Canonical `"Harness [this permanent]"` specialization of
`execPermanent_harness_unharnessed_inBatch` for `ObjectExpr.this`. -/
theorem execPermanent_harness_this_unharnessed_inBatch (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (o : GameObject) (i : Nat)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some o)
    (hbf : o.isOnBattlefield = true)
    (hunhar : o.status.harnessed = false)
    (hidx : g.findObjectIdx? o.id = some i) :
    let res := g.execPermanent ctx (.setDesignation .this .harnessed true)
    let g' := res.1
    let hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hidx
    res.2.1 = none ∧
    res.2.2 = #[] ∧
    g'.objects.size = g.objects.size ∧
    (∃ (hi' : i < g'.objects.size),
      GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
          (valid := fun xs idx => idx < xs.size) g'.objects i hi' =
        { g.objects[i]'hi with status := { (g.objects[i]'hi).status with harnessed := true } }) ∧
    (∀ (k : Nat) (hk : k < g.objects.size) (hk' : k < g'.objects.size),
      k ≠ i →
        GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
          (valid := fun xs idx => idx < xs.size) g'.objects k hk' = g.objects[k]'hk) ∧
    g'.events.size = g.events.size + 2 ∧
    (∃ (hev : g.events.size < g'.events.size),
      (GetElem.getElem (coll := Array GameEvent) (idx := Nat) (elem := GameEvent)
          (valid := fun xs idx => idx < xs.size) g'.events g.events.size hev).change =
        .rules (.permanent (.designation (g.snapshot o) .harnessed true)) ∧
      (GetElem.getElem (coll := Array GameEvent) (idx := Nat) (elem := GameEvent)
          (valid := fun xs idx => idx < xs.size) g'.events g.events.size hev).batch = some batchId) :=
  execPermanent_harness_unharnessed_inBatch g ctx .this o i batchId bc? hbatch
    (resolveLiveObjects_this_live_harness g ctx sid o hsrc hlki hlive) hbf hunhar hidx

/-- CR 701.64a: Two-step idempotence — after `execPermanent` harnesses an
unharnessed permanent `o` at slot `i` to produce `g'`, harnessing that updated
permanent again returns `(g', none, #[])` with zero further events. -/
theorem execPermanent_harness_twice_idempotent (g : Game) (ctx ctx' : InterpCtx)
    (objs objs' : ObjectExpr) (o : GameObject) (i : Nat)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hbf : o.isOnBattlefield = true)
    (hunhar : o.status.harnessed = false)
    (hidx : g.findObjectIdx? o.id = some i) :
    let g' := (g.execPermanent ctx (.setDesignation objs .harnessed true)).1
    ∀ (hi' : i < g'.objects.size),
      resolveLiveObjects g' (interpEnv g' ctx') objs' =
        #[GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
            (valid := fun xs idx => idx < xs.size) g'.objects i hi'] →
      g'.execPermanent ctx' (.setDesignation objs' .harnessed true) = (g', none, #[]) := by
  intro g' hi' hres'
  have h1 := execPermanent_harness_unharnessed_inBatch g ctx objs o i batchId bc? hbatch hres hbf hunhar hidx
  rcases h1.2.2.2.1 with ⟨hi'', hslot⟩
  let o' := GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
    (valid := fun xs idx => idx < xs.size) g'.objects i hi'
  have hhar' : o'.status.harnessed = true := by
    dsimp only [o']
    rw [hslot]
  exact execPermanent_harness_already_harnessed g' ctx' objs' o' hres' hhar'

/-! ### 8. Trigger Matching, `BatchEventMask` & Intervening-If Identification (CR 701.64a–b / CR 603.2 / CR 603.4) -/

theorem TriggerPattern.becomesDesignation_harnessed_flattenDisjuncts (subj : ObjectPred) :
    (TriggerPattern.becomesDesignation subj .harnessed).flattenDisjuncts =
      #[(TriggerPattern.becomesDesignation subj .harnessed, #[])] := rfl

theorem TriggerPattern.becomesDesignation_harnessed_usesLookBack_false (subj : ObjectPred) :
    (TriggerPattern.becomesDesignation subj .harnessed).usesLookBack = false := rfl

theorem TriggerPattern.becomesDesignation_harnessed_isAttackTrigger_false (subj : ObjectPred) :
    (TriggerPattern.becomesDesignation subj .harnessed).isAttackTrigger = false := rfl

theorem TriggerPattern.becomesDesignation_harnessed_outerWhenConds_empty (subj : ObjectPred) :
    (TriggerPattern.becomesDesignation subj .harnessed).outerWhenConds = #[] := rfl

theorem TriggerPattern.becomesDesignation_harnessed_defaultWord_this :
    (TriggerPattern.becomesDesignation (.sameAs .this) .harnessed).defaultWord = .when := rfl

theorem TriggerPattern.becomesDesignation_harnessed_label (subj : ObjectPred) :
    (TriggerPattern.becomesDesignation subj .harnessed).label = "designation trigger" := rfl

/-- CR 701.64b / CR 603.2: `patternCouldMatchMask` for `.becomesDesignation subj .harnessed`
is controlled solely by `m.hasDesignation`. -/
theorem patternCouldMatchMask_becomesDesignation_harnessed (m : BatchEventMask)
    (subj : ObjectPred) :
    patternCouldMatchMask m (.becomesDesignation subj .harnessed) = m.hasDesignation := rfl

/-- CR 701.64a / CR 603.2: An empty event batch (such as when harnessing an
already-harnessed permanent or non-permanent emits zero rules events) has
`hasDesignation = false`, so `patternCouldMatchMask` rejects
`.becomesDesignation subj .harnessed` in O(1). -/
theorem batchEventMask_ofBatch_empty_hasDesignation_false (hasControlLost : Bool) :
    (BatchEventMask.ofBatch #[] hasControlLost).hasDesignation = false := rfl

theorem patternCouldMatchMask_empty_becomesDesignation_harnessed
    (hasControlLost : Bool) (subj : ObjectPred) :
    patternCouldMatchMask (BatchEventMask.ofBatch #[] hasControlLost)
      (.becomesDesignation subj .harnessed) = false := rfl

/-- CR 701.64a–b / CR 603.2: A singleton batch containing a `.harnessed`
designation rules event sets `hasDesignation = true` and passes
`patternCouldMatchMask` for `.becomesDesignation subj .harnessed`. -/
theorem batchEventMask_ofBatch_designation_harnessed (turn : Nat) (eo : EventObject)
    (gained : Bool) (cause : EventCause) (bid? : Option BatchId) (hasControlLost : Bool) :
    (BatchEventMask.ofBatch
      #[GameEvent.rules turn (.permanent (.designation eo .harnessed gained)) cause bid?]
      hasControlLost).hasDesignation = true := rfl

theorem patternCouldMatchMask_designation_harnessed (turn : Nat) (eo : EventObject)
    (gained : Bool) (cause : EventCause) (bid? : Option BatchId)
    (hasControlLost : Bool) (subj : ObjectPred) :
    patternCouldMatchMask
      (BatchEventMask.ofBatch
        #[GameEvent.rules turn (.permanent (.designation eo .harnessed gained)) cause bid?]
        hasControlLost)
      (.becomesDesignation subj .harnessed) = true := rfl

private theorem forIn_list_foldl_id_har {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

private theorem foldl_fst_const_rest {α β γ : Type} (l : List α) (a : β) (c : γ) (f : β → α → β) :
    (l.foldl (fun (st : β × γ) x => (f st.1 x, st.2)) (a, c)).1 = l.foldl f a := by
  induction l generalizing a with
  | nil => rfl
  | cons x rest ih => exact ih (f a x)

private def harnessDesignationEventStep (post : Game) (src : GameObject) (srcCtrl : PlayerId)
    (subj : ObjectPred) (matchCtx? : Option TriggerMatchCtx)
    (batch : Array GameEvent) (hits : Array TriggerMatchPayload) (eIdx : Nat) :
    Array TriggerMatchPayload :=
  match batch[eIdx]? with
  | none => hits
  | some e =>
    match e.change with
    | .rules (.permanent (.designation eo d true)) =>
      if !eo.phasedOut && d.tag == .harnessed then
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

private theorem matchPermanentStatePattern_becomesDesignation_harnessed_eq_foldl
    (pre : GameSnapshot) (post board : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (ab : TriggeredAbility) (subj : ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post batch board src srcCtrl ab
      (.becomesDesignation subj .harnessed) controlLostList countIntoLk matchCtx? =
      (List.range' 0 batch.size 1).foldl
        (harnessDesignationEventStep post src srcCtrl subj matchCtx? batch) #[] := by
  unfold matchPermanentStatePattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrange0 : List.range' [0:batch.size].start [0:batch.size].size [0:batch.size].step =
      List.range' 0 batch.size 1 := by
    simp [Std.Legacy.Range.size]
  rw [hrange0]
  let step3 := fun (st : Array TriggerMatchPayload × Array ObjectId × Array ObjectId) (eIdx : Nat) =>
    (harnessDesignationEventStep post src srcCtrl subj matchCtx? batch st.1 eIdx, st.2)
  have hbind : ∀ {α β : Type} (m : Id α) (a : α) (k : α → Id β),
      m = pure a → (Bind.bind m k).run = (k a).run := fun _ _ _ hm => by
    rw [hm]; rfl
  refine (hbind _ ((List.range' 0 batch.size 1).foldl step3 (#[], #[], #[])) _ ?_).trans
    (foldl_fst_const_rest _ #[] (#[], #[]) _)
  rw [← forIn_list_foldl_id_har]
  congr 1
  funext eIdx st
  rcases st with ⟨hits, tapped, counterPut⟩
  dsimp only [step3, harnessDesignationEventStep]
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

/-- CR 701.64a / CR 603.2: On an empty batch, `matchPermanentStatePattern` and
`matchAtomicPattern` for `.becomesDesignation subj .harnessed` return `#[]`. -/
theorem matchPermanentStatePattern_becomesDesignation_harnessed_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post #[] board src srcCtrl ab
      (.becomesDesignation subj .harnessed) controlLostList countIntoLk matchCtx? = #[] := by
  rw [matchPermanentStatePattern_becomesDesignation_harnessed_eq_foldl]
  rfl

theorem matchAtomicPattern_becomesDesignation_harnessed_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post #[] board src srcCtrl ab
      (.becomesDesignation subj .harnessed) controlLostList matchCtx? = #[] := by
  unfold matchAtomicPattern
  dsimp only
  rw [matchPermanentStatePattern_becomesDesignation_harnessed_empty]
  rfl

private theorem matchPermanentStatePattern_becomesDesignation_harnessed_singleton
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (e : GameEvent)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post #[e] board src srcCtrl ab
      (.becomesDesignation subj .harnessed) controlLostList countIntoLk matchCtx? =
      harnessDesignationEventStep post src srcCtrl subj matchCtx? #[e] #[] 0 := by
  rw [matchPermanentStatePattern_becomesDesignation_harnessed_eq_foldl]
  rfl

/-- CR 701.64a–b / CR 603.2: On a singleton batch recording a phased-in
`.harnessed` designation gain (`gained = true`, `eo.phasedOut = false`),
`matchPermanentStatePattern` for `.becomesDesignation subj .harnessed` yields
exactly one trigger payload pointing to `findTriggerEventObj post eo` when
`subj` holds. -/
theorem matchPermanentStatePattern_becomesDesignation_harnessed_singleton_hit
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
      #[GameEvent.rules turn (.permanent (.designation eo .harnessed true)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .harnessed)
      controlLostList countIntoLk matchCtx? =
      #[{ eventIdx := 0
          cause := some dObj
          causeController := (post.controllerOf dObj).orElse (fun _ => eo.controller)
          groupPlayer? := (post.controllerOf dObj).orElse (fun _ => eo.controller)
          groupSourceId? := some dObj.id }] := by
  rw [matchPermanentStatePattern_becomesDesignation_harnessed_singleton]
  unfold harnessDesignationEventStep
  have h0 : (#[GameEvent.rules turn (.permanent (.designation eo .harnessed true)) cause bid?])[0]? =
      some (GameEvent.rules turn (.permanent (.designation eo .harnessed true)) cause bid?) := rfl
  rw [h0]
  dsimp only [GameEvent.change, PermanentDesignation.tag]
  have htag : (PermanentDesignationTag.harnessed == PermanentDesignationTag.harnessed) = true := rfl
  simp only [hphased, Bool.not_false, Bool.true_and, htag, ↓reduceIte, hpred]
  rfl

/-- CR 701.64a–b / CR 603.2: When the subject predicate `subj` fails on the
post-event object, a `.harnessed` designation gain produces `#[]`. -/
theorem matchPermanentStatePattern_becomesDesignation_harnessed_singleton_miss
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (eo : EventObject) (cause : EventCause) (bid? : Option BatchId)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hpred : post.evalTriggerPred src srcCtrl (findTriggerEventObj post eo) subj
      (matchCtx? := matchCtx?) = false) :
    matchPermanentStatePattern pre post
      #[GameEvent.rules turn (.permanent (.designation eo .harnessed true)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .harnessed)
      controlLostList countIntoLk matchCtx? = #[] := by
  rw [matchPermanentStatePattern_becomesDesignation_harnessed_singleton]
  unfold harnessDesignationEventStep
  have h0 : (#[GameEvent.rules turn (.permanent (.designation eo .harnessed true)) cause bid?])[0]? =
      some (GameEvent.rules turn (.permanent (.designation eo .harnessed true)) cause bid?) := rfl
  rw [h0]
  dsimp only [GameEvent.change, PermanentDesignation.tag]
  have htag : (PermanentDesignationTag.harnessed == PermanentDesignationTag.harnessed) = true := rfl
  cases hph : eo.phasedOut with
  | true => rfl
  | false =>
    simp only [Bool.not_false, Bool.true_and, htag, ↓reduceIte, hpred, Bool.false_eq_true]

/-- CR 701.64a–b / CR 603.2: A `gained = false` designation event never matches
`.becomesDesignation subj .harnessed`. -/
theorem matchPermanentStatePattern_becomesDesignation_harnessed_false_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (eo : EventObject) (cause : EventCause) (bid? : Option BatchId)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post
      #[GameEvent.rules turn (.permanent (.designation eo .harnessed false)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .harnessed)
      controlLostList countIntoLk matchCtx? = #[] := by
  rw [matchPermanentStatePattern_becomesDesignation_harnessed_singleton]
  rfl

/-- CR 701.64b / CR 603.2: A non-`.harnessed` designation event (`d ≠ .harnessed`)
never matches `.becomesDesignation subj .harnessed`. -/
theorem matchPermanentStatePattern_becomesDesignation_harnessed_other_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (eo : EventObject) (d : PermanentDesignation) (hd : d ≠ .harnessed)
    (gained : Bool) (cause : EventCause) (bid? : Option BatchId)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post
      #[GameEvent.rules turn (.permanent (.designation eo d gained)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .harnessed)
      controlLostList countIntoLk matchCtx? = #[] := by
  have htag : (d.tag == .harnessed) = false := by
    cases d <;> first | exact absurd rfl hd | rfl
  rw [matchPermanentStatePattern_becomesDesignation_harnessed_singleton]
  cases gained with
  | false => rfl
  | true =>
    unfold harnessDesignationEventStep
    have h0 : (#[GameEvent.rules turn (.permanent (.designation eo d true)) cause bid?])[0]? =
        some (GameEvent.rules turn (.permanent (.designation eo d true)) cause bid?) := rfl
    rw [h0]
    dsimp only [GameEvent.change]
    simp only [htag, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- CR 701.64b / CR 702.26b / CR 603.2: A phased-out snapshot (`eo.phasedOut = true`)
never matches `.becomesDesignation subj .harnessed`. -/
theorem matchPermanentStatePattern_becomesDesignation_harnessed_phasedOut_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (eo : EventObject) (cause : EventCause) (bid? : Option BatchId)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hphased : eo.phasedOut = true) :
    matchPermanentStatePattern pre post
      #[GameEvent.rules turn (.permanent (.designation eo .harnessed true)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .harnessed)
      controlLostList countIntoLk matchCtx? = #[] := by
  rw [matchPermanentStatePattern_becomesDesignation_harnessed_singleton]
  unfold harnessDesignationEventStep
  have h0 : (#[GameEvent.rules turn (.permanent (.designation eo .harnessed true)) cause bid?])[0]? =
      some (GameEvent.rules turn (.permanent (.designation eo .harnessed true)) cause bid?) := rfl
  rw [h0]
  dsimp only [GameEvent.change]
  simp only [hphased, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- CR 701.64a–b / CR 603.2: Under `.perOccurrence` grouping, `matchAtomicPattern`
for `.becomesDesignation subj .harnessed` on a matching singleton `.harnessed`
gain batch returns the exact singleton `TriggerMatchPayload`. -/
theorem matchAtomicPattern_becomesDesignation_harnessed_singleton_perOccurrence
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
      #[GameEvent.rules turn (.permanent (.designation eo .harnessed true)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .harnessed)
      controlLostList matchCtx? =
      #[{ eventIdx := 0
          cause := some dObj
          causeController := (post.controllerOf dObj).orElse (fun _ => eo.controller)
          groupPlayer? := (post.controllerOf dObj).orElse (fun _ => eo.controller)
          groupSourceId? := some dObj.id }] := by
  unfold matchAtomicPattern
  dsimp only
  rw [matchPermanentStatePattern_becomesDesignation_harnessed_singleton_hit
    pre post board src srcCtrl ab subj turn eo cause bid? controlLostList _ matchCtx? hphased hpred]
  rw [hgrp]
  rfl

/-- CR 701.64b: Evaluating `ObjectPred.hasDesignation .harnessed` in
`Game.evalTriggerPred` reads solely `target.status.harnessed`, regardless of
whether `matchCtx?` is `none` or `some mc`. -/
theorem evalTriggerPred_hasDesignation_harnessed (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (target : GameObject)
    (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.hasDesignation .harnessed)
      triggerSubject? matchCtx? = target.status.harnessed := by
  unfold evalTriggerPred
  cases matchCtx? with
  | none =>
    unfold evalStaticPredL5 evalStaticPredCore
    exact EvalExpr.evalObjectPredWith_hasDesignation_harnessed _ g _ (.live target) {}
  | some mc =>
    exact EvalExpr.evalObjectPredWith_hasDesignation_harnessed _ g _ (.live target) {}

private theorem evalTriggerCond_condSourceHarnessed_core (g : Game) (controller : PlayerId)
    (source : Option GameObject) (cause : Option GameObject)
    (matchCtx? : Option TriggerMatchCtx) (causeController : Option PlayerId) :
    let srcObj : GameObject :=
      match source with
      | some o =>
        if o.isLkiSnapshot then o
        else
          match g.findLiveSourceObject? o.id with
          | some cur => cur
          | none =>
            ((g.lastKnownBefore? o.id).map (fun eo =>
              lkiEventObjectAsGameObject eo
                (prepared := if eo.copiable.isSome then none else g.wasPreparedAtDeparture? o.id))).getD o
      | none =>
        { printed := { name := "", types := #[] }, id := noSourceSentinelId, owner := controller,
          controller := some controller, zone := .command }
    g.evalTriggerCond controller source cause TriggeredAbility.condSourceHarnessed
      matchCtx? causeController = srcObj.status.harnessed := by
  dsimp only
  unfold evalTriggerCond
  cases matchCtx? with
  | none =>
    cases causeController with
    | some actor =>
      exact EvalExpr.evalConditionWith_condSourceHarnessed_live _ g _ _ rfl
    | none =>
      unfold evalStaticCondL5 evalStaticCondCore
      exact EvalExpr.evalConditionWith_condSourceHarnessed_live _ g _ _ rfl
  | some mc =>
    exact EvalExpr.evalConditionWith_condSourceHarnessed_live _ g _ _ rfl

/-- CR 701.64b / CR 113.7a: Evaluating `TriggeredAbility.condSourceHarnessed` in
`Game.evalTriggerCond` on an explicit LKI snapshot `o` (`o.isLkiSnapshot = true`)
yields `o.status.harnessed`. -/
theorem evalTriggerCond_condSourceHarnessed_lkiSnapshot (g : Game) (controller : PlayerId)
    (o : GameObject) (cause : Option GameObject)
    (matchCtx? : Option TriggerMatchCtx := none)
    (causeController : Option PlayerId := none)
    (hlki : o.isLkiSnapshot = true) :
    g.evalTriggerCond controller (some o) cause TriggeredAbility.condSourceHarnessed
      matchCtx? causeController = o.status.harnessed := by
  rw [evalTriggerCond_condSourceHarnessed_core]
  simp [hlki]

/-- CR 701.64b: Evaluating `TriggeredAbility.condSourceHarnessed` in
`Game.evalTriggerCond` for a live source permanent (`o.isLkiSnapshot = false`,
`g.findLiveSourceObject? o.id = some cur`) yields `cur.status.harnessed`. -/
theorem evalTriggerCond_condSourceHarnessed_live (g : Game) (controller : PlayerId)
    (o cur : GameObject) (cause : Option GameObject)
    (matchCtx? : Option TriggerMatchCtx := none)
    (causeController : Option PlayerId := none)
    (hlki : o.isLkiSnapshot = false)
    (hlive : g.findLiveSourceObject? o.id = some cur) :
    g.evalTriggerCond controller (some o) cause TriggeredAbility.condSourceHarnessed
      matchCtx? causeController = cur.status.harnessed := by
  rw [evalTriggerCond_condSourceHarnessed_core]
  simp [hlki, hlive]

/-- CR 701.64b / CR 113.7a / CR 400.7: Evaluating
`TriggeredAbility.condSourceHarnessed` in `Game.evalTriggerCond` when the source
permanent has departed (`g.findLiveSourceObject? o.id = none`) with last-known
information `g.lastKnownBefore? o.id = some eo` reads `eo.harnessed`. -/
theorem evalTriggerCond_condSourceHarnessed_departed (g : Game) (controller : PlayerId)
    (o : GameObject) (eo : EventObject) (cause : Option GameObject)
    (matchCtx? : Option TriggerMatchCtx := none)
    (causeController : Option PlayerId := none)
    (hlki : o.isLkiSnapshot = false)
    (hgone : g.findLiveSourceObject? o.id = none)
    (hlast : g.lastKnownBefore? o.id = some eo) :
    g.evalTriggerCond controller (some o) cause TriggeredAbility.condSourceHarnessed
      matchCtx? causeController = eo.harnessed := by
  rw [evalTriggerCond_condSourceHarnessed_core]
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hgone, hlast, Option.map_some, Option.getD_some]
  exact lkiEventObjectAsGameObject_harnessed eo _

/-- CR 701.64b / CR 603.4: `triggerConditionHolds` for an intervening-`"if"`
clause `ab.interveningIf? = some TriggeredAbility.condSourceHarnessed` (with no
once-per-turn cap or outer `.whenCond`) holds if and only if the live source
permanent is harnessed. -/
theorem triggerConditionHolds_interveningIf_harnessed_live (g : Game) (controller : PlayerId)
    (ab : TriggeredAbility) (o cur : GameObject)
    (cause : Option GameObject := none)
    (causeController : Option PlayerId := none)
    (honce : ab.optionalOnceEachTurn = false)
    (hwhen : ab.pattern.outerWhenConds = #[])
    (hif : ab.interveningIf? = some TriggeredAbility.condSourceHarnessed)
    (hlki : o.isLkiSnapshot = false)
    (hlive : g.findLiveSourceObject? o.id = some cur) :
    g.triggerConditionHolds controller ab cause (some o) causeController = cur.status.harnessed := by
  unfold triggerConditionHolds
  rw [honce, hwhen, hif]
  simp only [Bool.not_false, Bool.true_or, Array.all_empty, Option.all_some, Bool.true_and]
  exact evalTriggerCond_condSourceHarnessed_live g controller o cur cause none causeController hlki hlive

/-- CR 701.64b / CR 603.2: `triggerConditionHolds` for a trigger wrapped in
`TriggerPattern.whenCond inner TriggeredAbility.condSourceHarnessed` (with no
other outer `.whenCond`, no once-per-turn cap, and no separate `interveningIf?`)
holds if and only if the live source permanent is harnessed. -/
theorem triggerConditionHolds_whenCond_harnessed_live (g : Game) (controller : PlayerId)
    (ab : TriggeredAbility) (inner : TriggerPattern) (o cur : GameObject)
    (cause : Option GameObject := none)
    (causeController : Option PlayerId := none)
    (honce : ab.optionalOnceEachTurn = false)
    (hpat : ab.pattern = .whenCond inner TriggeredAbility.condSourceHarnessed)
    (hinner : inner.outerWhenConds = #[])
    (hif : ab.interveningIf? = none)
    (hlki : o.isLkiSnapshot = false)
    (hlive : g.findLiveSourceObject? o.id = some cur) :
    g.triggerConditionHolds controller ab cause (some o) causeController = cur.status.harnessed := by
  unfold triggerConditionHolds
  rw [honce, hpat, TriggerPattern.outerWhenConds, hinner, hif]
  have hall1 : ∀ (f : Condition → Bool) (c : Condition), (#[c]).all f = f c := fun f c => by simp
  simp only [Bool.not_false, Bool.true_or, Array.push_empty, Option.all_none, Bool.true_and,
    Bool.and_true, hall1]
  exact evalTriggerCond_condSourceHarnessed_live g controller o cur cause none causeController hlki hlive

end Game
end Mtg.Engine
