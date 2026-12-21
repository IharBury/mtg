import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.InstallEffect
import Mtg.Engine.Game.Turns
import Mtg.Engine.Proofs.RulesFrenzyLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.68 Frenzy Trigger-Matching, Combat, Layer-7 & Cleanup Proofs (`Mtg.Engine.Proofs.RulesFrenzy`)

Re-exports `Mtg.Engine.Proofs.RulesFrenzyLayer6` (CR 702.68a AST / `CountedKeyword.frenzy` &
`ParamKeywordTag.counted .frenzy` metadata & parsing / `KeywordTag` matching / `KeywordAbility.expand`
producing `frenzyTrigger n` / Layer-3 text-change invariance, CR 702.68b cumulative keyword
multiplicity & `expandedKeywordTriggers` bijection with `frenzyValues`, CR 122.1b absence of frenzy
keyword counters, and CR 613.1f Layer-6 / LKI / face-down / snapshot consistency) and proves the full
CR 702.68a–b runtime trigger, combat, resolution, Layer 7c–7d P/T, and cleanup semantics
(`Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`, `Game/Combat.lean`,
`Game/Turns.lean`, `Game/State/ZoneReducers.lean`, `Game/Interpreter/InstallEffect.lean`,
`Game/Pumps.lean`, `Game/Layers/Layer7.lean`, `Game/Layers/Layer13.lean`, `Game/Event/Specs.lean`):

- **CR 702.68a / CR 508.3f / CR 508.4 / CR 509.1h / CR 509.3g / CR 603.2 / CR 603.2c
  (Trigger pattern matching, `BatchEventMask`, and non-attack exclusion)**:
  - `patternCouldMatchMask` for `(frenzyTrigger n).pattern` equals `mask.hasRemainedUnblocked`.
  - Exact iff characterization of `(BatchEventMask.ofBatch batch hcl).hasRemainedUnblocked`: true iff
    `batch` contains a `.rules (.combat (.remainedUnblocked _))` event—so `attackersDeclared`
    (CR 508.3f), `blockersDeclared` (CR 509.1h), `becameBlocked` (CR 509.1h), `becameAttacking`
    (CR 508.4 / 509.3g), and `removedFromCombat` (CR 509.1h) never activate the Frenzy mask.
  - Exact `evalTriggerPred` evaluation of `.sameAs .this` to `src.id == target.id` (for both
    `matchCtx? = none` and `some mc`), `applyBatchGrouping .perOccurrence` identity (CR 603.2c), and
    `matchAtomicPattern` reduction to `matchCombatPattern`.
  - Exact `matchCombatPattern` characterizations on singleton and arbitrary batches: a
    `.remainedUnblocked eo` event produces exactly one hit iff the resolved attacker's `ObjectId`
    equals `src.id` (uniformly whether `attackingTarget` is a player, a planeswalker, or a battle
    per CR 702.68a / 509.1h / 509.3g); any other creature remaining unblocked or any
    non-`remainedUnblocked` event produces zero hits; and across an arbitrary batch, the hit count
    equals the exact count of matching `remainedUnblocked` events for `src.id`.
- **CR 702.68a–b / CR 113.6 / CR 508.3f / CR 509.3g / CR 603.2d / CR 603.4 / CR 800.4d
  (Zone scope, unconditional firing, trigger doubling, and departed-player filtering)**:
  - `(frenzyTrigger n).activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6), atomic single
    disjunct `flattenDisjuncts`, and unconditional `triggerConditionHolds = true` (CR 603.4).
  - CR 508.3f / 509.3g / 603.2d `extraTriggerCopies` theorems: non-battlefield non-emblem sources
    receive `0` extra copies; attack-trigger-only doublers (`.attackedWith ..`) contribute `0` extra
    copies on `remainedUnblocked` (Frenzy is NOT an attack trigger); event-agnostic permanent trigger
    doublers (`evPat? = none`) and active `.gameRule (.extraTrigger source.id extra) d` effects DO
    add `extra` copies on `remainedUnblocked`.
  - CR 800.4d `enqueueWaitingTriggers` drops any waiting trigger whose controller is no longer in the
    game (`!g.stillInGame wt.controller`).
- **CR 509.1h / CR 509.3g / CR 506.3 / CR 506.4 / CR 702.26b (Declare Blockers unblocked-attacker
  eligibility & `remainedUnblocked` reducer invariance)**:
  - `mem_battlefield_iff_fr` and `not_mem_battlefield_of_phasedOut_fr` (phased-out attackers are
    excluded from `g.battlefield` per CR 702.26b).
  - Exact characterization of `o.status.attacking && !o.status.blocked` (used identically in
    `Combat.declareBlockersWith` and `Turns.stepTurnMachineWith`'s all-defenders-departed path):
    holds iff `o.status.attackingTarget.isSome ∧ o.status.blocked = false`, independent of target
    kind (player, planeswalker, or battle), false for blocked creatures (CR 509.1h), and false for
    non-attacking/blocking creatures.
  - `applyCombatEvent` / `applyRulesEvent` on `.remainedUnblocked` is the identity on `Game`, while
    `.becameBlocked` sets `blocked = true` and `.removedFromCombat` clears `attackingTarget = none`.
- **CR 702.68a–b / CR 113.7a / CR 400.7 / CR 514.2 / CR 611.2a,c / CR 613.4c–d / CR 702.26b
  (Resolution effect installation, Layer 7c `+N/+0`, Layer 7d P/T switch & cleanup expiry)**:
  - Exact `execInstallEffect` reduction on `(frenzyTrigger n).effect.body`: when `src` is live on the
    battlefield (`src.isOnBattlefield = true`), runs `pumpPermanent cur (Int.ofNat n) 0` installing
    `ContinuousEffectSpec.pump cur.id (Int.ofNat n) 0` regardless of whether `src` still has Frenzy
    or any abilities (CR 113.7a); when `src` has left the battlefield (CR 400.7) or phased out
    (CR 702.26b), installs no continuous effect and leaves `activeEffects` unchanged.
  - `layerSummary` preservation: pushing `(eid, .pump oid (Int.ofNat n) 0)` sets `hasPtModify = true`
    while preserving every other `LayerSummary` flag (`hasCopy`, `hasControl`, `hasText`, `hasType`,
    `hasAbilities`, `hasPtSet`, `hasPtSwitch`, etc.).
  - Exact Layer 7c `Game.pumpOf` theorems: `+Int.ofNat n` power and `+0` toughness on `o.id = oid`,
    `(0, 0)` on `o'.id ≠ oid`, `(0, 0)` for `Frenzy 0`, additive accumulation across multiple
    resolved Frenzy triggers `es` (CR 702.68b), and incremental additivity when pushing onto existing
    `.objects`-scoped `.untilEndOfTurn` pump/switch effects.
  - Exact Layer 7c + Layer 7d `snapshotPT` / `snapshotPower` / `snapshotToughness` / `power` /
    `toughness` theorems: without a Layer 7d switch (or even switch count), Frenzy adds `+N` solely
    to power while leaving toughness unchanged; under an odd Layer 7d P/T switch (CR 613.4c before
    CR 613.4d), the `+N` bonus shifts to toughness while switched power equals pre-switch toughness.
  - CR 514.2 cleanup expiry: `(ContinuousEffectSpec.pump oid (Int.ofNat n) 0).duration = .untilEndOfTurn`,
    `EffectDuration.untilEndOfTurn.endsAtCleanup = true`, `effectEndsAtCleanup` and `effectObject?`
    match both `expireObjectUntilEotEffects` and `Turns.clearEOT`'s cleanup predicate, and expiring
    `eid` removes the pump from `activeEffects` restoring `pumpOf` to `(0, 0)`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdFr : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdFr : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqEffectIdFr : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

namespace Game

/-! ### 5. CR 702.68a / CR 508.3f / CR 508.4 / CR 509.1h / CR 509.3g / CR 603.2 — Trigger Pattern Matching & Batch Mask -/

/-- CR 702.68a / CR 509.1h / CR 509.3g: `patternCouldMatchMask` tests `m.hasRemainedUnblocked`
for `Frenzy N`'s trigger pattern. -/
theorem patternCouldMatchMask_frenzy (m : BatchEventMask) (n : Nat) :
    patternCouldMatchMask m (KeywordAbility.frenzyTrigger n).pattern = m.hasRemainedUnblocked := rfl

/-- CR 702.68a / CR 509.1h / CR 509.3g: A singleton `remainedUnblocked` batch activates
`BatchEventMask.hasRemainedUnblocked` and therefore satisfies `patternCouldMatchMask` for
`frenzyTrigger n`, while leaving `hasAttack`, `hasBlock`, `hasBecameBlocked`, `hasDamage`,
`hasLifeLoss`, `hasCast`, `hasZoneEnter`, and `hasZoneLeave` all `false`. -/
theorem batchEventMask_ofBatch_remainedUnblocked (turn : Nat) (eo : EventObject)
    (cause : Option EventCause) (hcl : Bool) (n : Nat) :
    let m := BatchEventMask.ofBatch #[GameEvent.remainedUnblocked turn eo cause] hcl
    m.hasRemainedUnblocked = true ∧
    patternCouldMatchMask m (KeywordAbility.frenzyTrigger n).pattern = true ∧
    m.hasAttack = false ∧
    m.hasBlock = false ∧
    m.hasBecameBlocked = false ∧
    m.hasDamage = false ∧
    m.hasLifeLoss = false ∧
    m.hasCast = false ∧
    m.hasZoneEnter = false ∧
    m.hasZoneLeave = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 508.3f / CR 702.68a: Declaring attackers (`attackersDeclared`) does NOT set
`hasRemainedUnblocked`, so `patternCouldMatchMask` rejects `frenzyTrigger n` at attacker
declaration time. -/
theorem batchEventMask_ofBatch_attackersDeclared_no_frenzy (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : EventCause) (hcl : Bool) (n : Nat) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.attackersDeclared p decls)) cause] hcl
    m.hasRemainedUnblocked = false ∧
    patternCouldMatchMask m (KeywordAbility.frenzyTrigger n).pattern = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1h / CR 702.68a: Declaring blockers (`blockersDeclared`) does NOT set
`hasRemainedUnblocked`, so `patternCouldMatchMask` rejects `frenzyTrigger n`. -/
theorem batchEventMask_ofBatch_blockersDeclared_no_frenzy (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (cause : EventCause) (hcl : Bool) (n : Nat) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.blockersDeclared p decls)) cause] hcl
    m.hasRemainedUnblocked = false ∧
    patternCouldMatchMask m (KeywordAbility.frenzyTrigger n).pattern = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1h / CR 702.68a: Becoming blocked (`becameBlocked`) does NOT set
`hasRemainedUnblocked`, so `patternCouldMatchMask` rejects `frenzyTrigger n`. -/
theorem batchEventMask_ofBatch_becameBlocked_no_frenzy (turn : Nat) (eo : EventObject)
    (blockers : Array ObjectId) (cause : Option EventCause) (hcl : Bool) (n : Nat) :
    let m := BatchEventMask.ofBatch #[GameEvent.becameBlocked turn eo blockers cause] hcl
    m.hasRemainedUnblocked = false ∧
    patternCouldMatchMask m (KeywordAbility.frenzyTrigger n).pattern = false :=
  ⟨rfl, rfl⟩

/-- CR 508.4 / CR 509.3g / CR 702.68a: Entering the battlefield attacking (`becameAttacking`,
such as via Sneak after blockers are declared) does NOT set `hasRemainedUnblocked`, so
`patternCouldMatchMask` rejects `frenzyTrigger n`. -/
theorem batchEventMask_ofBatch_becameAttacking_no_frenzy (turn : Nat) (eo : EventObject)
    (tgt : AttackTarget) (cause : EventCause) (hcl : Bool) (n : Nat) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.becameAttacking eo tgt)) cause] hcl
    m.hasRemainedUnblocked = false ∧
    patternCouldMatchMask m (KeywordAbility.frenzyTrigger n).pattern = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1h / CR 702.68a: Being removed from combat (`removedFromCombat`) does NOT set
`hasRemainedUnblocked`, so `patternCouldMatchMask` rejects `frenzyTrigger n`. -/
theorem batchEventMask_ofBatch_removedFromCombat_no_frenzy (turn : Nat) (eo : EventObject)
    (cause : EventCause) (hcl : Bool) (n : Nat) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.removedFromCombat eo)) cause] hcl
    m.hasRemainedUnblocked = false ∧
    patternCouldMatchMask m (KeywordAbility.frenzyTrigger n).pattern = false :=
  ⟨rfl, rfl⟩

/-- CR 702.68a / CR 508.3f / CR 508.4 / CR 509.1h / CR 509.3g: Across ANY simultaneous batch of
events, `(BatchEventMask.ofBatch batch hcl).hasRemainedUnblocked = true` (equivalently
`patternCouldMatchMask ... (frenzyTrigger n).pattern = true`) if and only if `batch` contains at
least one `.rules (.combat (.remainedUnblocked _))` event. -/
theorem batchEventMask_ofBatch_hasRemainedUnblocked_iff (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasRemainedUnblocked = true ↔
      ∃ e ∈ batch, ∃ eo, e.change = .rules (.combat (.remainedUnblocked eo)) :=
  TriggerCombatShared.batchEventMask_ofBatch_hasRemainedUnblocked_iff batch hcl

private theorem array_singleton_contains_objId (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
  exact eq_comm

/-- CR 702.68a: Evaluating Frenzy's trigger subject predicate `.sameAs .this` in `evalTriggerPred`
checks `src.id == target.id` for both `matchCtx? = none` and `matchCtx? = some mc`. -/
theorem evalTriggerPred_frenzy_sameAs_this (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId src.id target.id

/-- CR 603.2c / CR 702.68a: `applyBatchGrouping .perOccurrence` leaves trigger hits unchanged. -/
theorem applyBatchGrouping_perOccurrence (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.68a: `matchAtomicPattern` on `frenzyTrigger n` delegates directly to
`matchCombatPattern` with `.perOccurrence` grouping (no batch-level collapsing). -/
theorem matchAtomicPattern_frenzy_eq_matchCombatPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (n : Nat) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl
        (KeywordAbility.frenzyTrigger n) (KeywordAbility.frenzyTrigger n).pattern
        controlLostList matchCtx? =
      matchCombatPattern post batch src srcCtrl .perOccurrence
        (KeywordAbility.frenzyTrigger n).pattern (matchCtx? := matchCtx?) := by
  unfold matchAtomicPattern
  dsimp only [KeywordAbility.frenzyTrigger]
  exact applyBatchGrouping_perOccurrence _

/-- Step function for a single event index in `matchCombatPattern` for `frenzyTrigger n`. -/
private def frenzyCombatHitAt (post : Game) (src : GameObject) (eIdx : Nat) (e : GameEvent) :
    Option TriggerMatchPayload :=
  match e.change with
  | .rules (.combat (.remainedUnblocked eo)) =>
    let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
    if src.id == aObj.id then
      let atkCtrl? := (post.controllerOf aObj).orElse (fun _ => eo.controller)
      let defPs : Array PlayerId :=
        match aObj.status.attackingTarget with
        | some (.player d) => #[d]
        | _ => #[]
      some { eventIdx := eIdx, cause := some aObj, causeIds := #[aObj.id],
             causeController := atkCtrl?, causePlayers := defPs, groupPlayer? := atkCtrl?,
             groupSourceId? := some aObj.id }
    else none
  | _ => none

private theorem forIn_list_foldl_id {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

private theorem matchCombatPattern_frenzy_eq_foldl (post : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping) (n : Nat)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchCombatPattern post batch src srcCtrl grouping
        (KeywordAbility.frenzyTrigger n).pattern countIntoLk matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]?.bind (frenzyCombatHitAt post src i) with
        | some h => hits.push h
        | none => hits) #[] := by
  unfold matchCombatPattern
  dsimp only [KeywordAbility.frenzyTrigger, Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]?.bind (frenzyCombatHitAt post src i) with
      | some h => hits.push h
      | none => hits)
  dsimp only [pure, bind] at hfold ⊢
  rw [← hfold]
  congr 1
  · simp [Std.Legacy.Range.size]
  · funext eIdx hits
    cases batch[eIdx]? with
    | none => rfl
    | some e =>
      rw [Option.bind_some]
      dsimp only [frenzyCombatHitAt]
      cases hch : e.change with
      | engine _ => rfl
      | rules r =>
        cases r with
        | combat c =>
          cases c with
          | remainedUnblocked eo =>
            dsimp only
            cases ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)).status.attackingTarget
            · have hbeq : (AttackTargetFilter.any == AttackTargetFilter.any) = true := rfl
              rw [hbeq, Bool.true_and, evalTriggerPred_frenzy_sameAs_this (matchCtx? := matchCtx?)]
              cases (src.id == ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)).id) <;> rfl
            · rw [Bool.true_and, evalTriggerPred_frenzy_sameAs_this (matchCtx? := matchCtx?)]
              cases (src.id == ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)).id) <;> rfl
          | _ => rfl
        | _ => rfl

/-- CR 702.68a / CR 509.1h / CR 509.3g: On a singleton `remainedUnblocked eo` batch,
`matchCombatPattern` for `(frenzyTrigger n).pattern` produces exactly one hit iff the resolved
unblocked attacker `aObj` has `aObj.id = src.id`—uniformly whether `aObj.status.attackingTarget`
is a player, a planeswalker, or a battle—and produces `#[]` otherwise. -/
theorem matchCombatPattern_frenzy_singleton_remainedUnblocked (post : Game) (turn : Nat)
    (eo : EventObject) (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId)
    (grouping : BatchGrouping) (n : Nat) (countIntoLk : Bool)
    (matchCtx? : Option TriggerMatchCtx) :
    let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
    let atkCtrl? := (post.controllerOf aObj).orElse (fun _ => eo.controller)
    let defPs : Array PlayerId :=
      match aObj.status.attackingTarget with
      | some (.player d) => #[d]
      | _ => #[]
    matchCombatPattern post #[GameEvent.remainedUnblocked turn eo cause] src srcCtrl grouping
        (KeywordAbility.frenzyTrigger n).pattern countIntoLk matchCtx? =
      if src.id == aObj.id then
        #[{ eventIdx := 0, cause := some aObj, causeIds := #[aObj.id],
            causeController := atkCtrl?, causePlayers := defPs, groupPlayer? := atkCtrl?,
            groupSourceId? := some aObj.id }]
      else #[] := by
  rw [matchCombatPattern_frenzy_eq_foldl]
  have hget : (#[GameEvent.remainedUnblocked turn eo cause] : Array GameEvent)[0]? =
      some (GameEvent.remainedUnblocked turn eo cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold frenzyCombatHitAt
  dsimp only [GameEvent.remainedUnblocked, GameEvent.change]
  cases (src.id == ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)).id) <;> rfl

/-- CR 702.68a / CR 509.1h / CR 509.3g: Corollary for a live unblocked attacker
`src` on `post` (`post.findLiveSourceObject? src.id = some src`, `eo.id = some src.id`):
`matchAtomicPattern` for `frenzyTrigger n` produces exactly one hit with `cause = some src`. -/
theorem matchAtomicPattern_frenzy_singleton_self (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (eo : EventObject) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (heo : eo.id = some src.id) (hlive : post.findLiveSourceObject? src.id = some src) :
    let atkCtrl? := (post.controllerOf src).orElse (fun _ => eo.controller)
    let defPs : Array PlayerId :=
      match src.status.attackingTarget with
      | some (.player d) => #[d]
      | _ => #[]
    matchAtomicPattern pre post #[GameEvent.remainedUnblocked turn eo cause] board src srcCtrl
        (KeywordAbility.frenzyTrigger n) (KeywordAbility.frenzyTrigger n).pattern
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some src, causeIds := #[src.id],
          causeController := atkCtrl?, causePlayers := defPs, groupPlayer? := atkCtrl?,
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_frenzy_eq_matchCombatPattern,
    matchCombatPattern_frenzy_singleton_remainedUnblocked]
  simp [heo, hlive]

/-- CR 702.68a: Another creature (`aObj.id ≠ src.id`) remaining unblocked never matches
`src`'s `frenzyTrigger n`. -/
theorem matchAtomicPattern_frenzy_singleton_other (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (eo : EventObject) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hne : ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)).id ≠ src.id) :
    matchAtomicPattern pre post #[GameEvent.remainedUnblocked turn eo cause] board src srcCtrl
        (KeywordAbility.frenzyTrigger n) (KeywordAbility.frenzyTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_frenzy_eq_matchCombatPattern,
    matchCombatPattern_frenzy_singleton_remainedUnblocked]
  have hbeq : (src.id == ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)).id) = false := by
    apply beq_false_of_ne
    exact Ne.symm hne
  simp [hbeq]

/-- CR 702.68a / CR 508.3f / CR 508.4 / CR 509.1h / CR 509.3g: On any singleton batch whose event
is NOT `.rules (.combat (.remainedUnblocked _))` (including `attackersDeclared`, `blockersDeclared`,
`becameBlocked`, `becameAttacking`, and `removedFromCombat`), `matchCombatPattern` and
`matchAtomicPattern` for `frenzyTrigger n` return `#[]`. -/
theorem matchCombatPattern_frenzy_singleton_non_remainedUnblocked (post : Game) (e : GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping) (n : Nat)
    (countIntoLk : Bool := false) (matchCtx? : Option TriggerMatchCtx := none)
    (hnot : ∀ eo, e.change ≠ .rules (.combat (.remainedUnblocked eo))) :
    matchCombatPattern post #[e] src srcCtrl grouping
        (KeywordAbility.frenzyTrigger n).pattern countIntoLk matchCtx? = #[] := by
  rw [matchCombatPattern_frenzy_eq_foldl]
  have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold frenzyCombatHitAt
  cases hch : e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | combat c =>
      cases c with
      | remainedUnblocked eo => exact absurd hch (hnot eo)
      | _ => rfl
    | _ => rfl

/-- CR 702.68a / CR 509.1h / CR 509.3g: Across ANY simultaneous `batch : Array GameEvent`
(e.g. a full Declare Blockers batch containing multiple `blockersDeclared`, `becameBlocked`,
and `remainedUnblocked` events for multiple attackers), `matchCombatPattern` on
`(frenzyTrigger n).pattern` produces exactly one hit for each `.rules (.combat (.remainedUnblocked eo))`
event in `batch` whose resolved attacker has `id = src.id`, and zero hits for all other events. -/
theorem matchCombatPattern_frenzy_batch_size (post : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping) (n : Nat)
    (countIntoLk : Bool := false) (matchCtx? : Option TriggerMatchCtx := none) :
    (matchCombatPattern post batch src srcCtrl grouping
        (KeywordAbility.frenzyTrigger n).pattern countIntoLk matchCtx?).size =
      (batch.filter fun e =>
        match e.change with
        | .rules (.combat (.remainedUnblocked eo)) =>
          src.id == ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)).id
        | _ => false).size := by
  rw [matchCombatPattern_frenzy_eq_foldl]
  have hcount : ∀ (k start : Nat) (acc : Array TriggerMatchPayload),
      batch.size - start = k →
      ((List.range' start k 1).foldl (fun hits i =>
          match batch[i]?.bind (frenzyCombatHitAt post src i) with
          | some h => hits.push h
          | none => hits) acc).size =
        acc.size + ((batch.toList.drop start).filter fun e =>
          match e.change with
          | .rules (.combat (.remainedUnblocked eo)) =>
            src.id == ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)).id
          | _ => false).length := by
    intro k
    induction k with
    | zero =>
      intro start acc hk
      have hge : batch.toList.length ≤ start := by
        simp only [Array.length_toList]; omega
      rw [List.drop_eq_nil_of_le hge]
      simp
    | succ m ih =>
      intro start acc hk
      have hlt : start < batch.size := by omega
      have hltL : start < batch.toList.length := by simpa using hlt
      simp only [List.range', List.foldl_cons]
      rw [ih (start + 1) _ (by omega)]
      have hdrop : batch.toList.drop start = batch.toList[start]'hltL :: batch.toList.drop (start + 1) :=
        List.drop_eq_getElem_cons hltL
      rw [hdrop, List.filter_cons]
      have hget : batch[start]? = some (batch.toList[start]'hltL) := by
        rw [Array.getElem?_eq_getElem hlt]; rfl
      rw [hget, Option.bind_some]
      unfold frenzyCombatHitAt
      dsimp only
      cases hch : (batch.toList[start]'hltL).change with
      | engine _ => simp
      | rules r =>
        cases r with
        | combat c =>
          cases c with
          | remainedUnblocked eo =>
            dsimp only
            by_cases hb : (src.id == ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)).id) = true
            · simp only [hb, ↓reduceIte, Array.size_push, List.length_cons]
              omega
            · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          | _ => simp
        | _ => simp
  have h0 := hcount batch.size 0 #[] (Nat.sub_zero batch.size)
  simp only [Array.size_empty, Nat.zero_add, List.drop_zero] at h0
  rw [h0]
  rw [← Array.length_toList, Array.toList_filter]

/-! ### 6. CR 702.68a–b / CR 113.6 / CR 508.3f / CR 509.3g / CR 603.2d / CR 603.4 / CR 800.4d — Zone Scope, Unconditional Firing, Doubling & Departed Players -/

/-- CR 113.6 / CR 702.68a: `frenzyTrigger n` is active exclusively on the battlefield. -/
theorem frenzyTrigger_activeZones_contains_iff (n : Nat) (zk : ZoneKind) :
    (KeywordAbility.frenzyTrigger n).activeZones.contains zk = true ↔ zk = .battlefield := by
  change (#[ZoneKind.battlefield]).contains zk = true ↔ zk = .battlefield
  cases zk <;> (simp [Array.contains]; rfl)

/-- CR 702.68a: `frenzyTrigger n` has a single atomic disjunct with no outer `whenCond`, so
multi-disjunct `.or` deduplication never suppresses separate Frenzy instances. -/
theorem frenzyTrigger_flattenDisjuncts (n : Nat) :
    (KeywordAbility.frenzyTrigger n).pattern.flattenDisjuncts =
      #[(.attackersUnblocked (.sameAs .this) .any, #[])] := rfl

/-- CR 702.68a / CR 603.4: `frenzyTrigger n` has no intervening-`"if"` condition, no outer `when`
conditions, and no optional-once-each-turn guard, so `triggerConditionHolds` is unconditionally
`true` (both on triggering and on resolution). -/
theorem triggerConditionHolds_frenzy (g : Game) (controller : PlayerId) (n : Nat)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller (KeywordAbility.frenzyTrigger n) cause source causeController = true := by
  unfold triggerConditionHolds
  simp [KeywordAbility.frenzyTrigger, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.26b: A non-battlefield (or phased-out) non-emblem permanent receives `0`
extra trigger copies from `Game.extraTriggerCopies`. -/
theorem extraTriggerCopies_nonBattlefield_nonEmblem (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hnotSpell : (source.zone == .stack && source.abilityEffect.isNone && source.triggeredAbility.isNone) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 :=
  TriggerCombatShared.extraTriggerCopies_nonBattlefield_nonEmblem g controller source
    causeEv? matchedPat? hnotBf hnotEmb hnotSpell

/-- CR 508.3f / CR 509.3g / CR 603.2d / CR 702.68a: An attack-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount thisCombatOnly)) incEmb)`)
contributes `0` extra trigger copies when the triggering event is `GameEvent.remainedUnblocked`—
because Frenzy triggers when a creature attacks and isn't blocked (CR 509.1h / 509.3g), NOT when
attackers are declared (CR 508.3f). -/
theorem extraTriggerCopies_remainedUnblocked_attackDoubler_zero (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (eo : EventObject) (cause : Option EventCause)
    (n : Nat) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred) (minCount : Nat)
    (thisCombatOnly : Bool) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.attackedWith pred minCount thisCombatOnly)) incEmb))])
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.remainedUnblocked turn eo cause))
      (matchedPat? := some (KeywordAbility.frenzyTrigger n).pattern) = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some (GameEvent.remainedUnblocked turn eo cause))
    (some (KeywordAbility.frenzyTrigger n).pattern)
    sc extra (some (.attackedWith pred minCount thisCombatOnly)) incEmb hsrcBf hperms hstat
    (TriggerCombatShared.extraTriggerEvOk_attackedWith_remainedUnblocked g doubler controller
      pred minCount thisCombatOnly turn eo cause
      (some (KeywordAbility.frenzyTrigger n).pattern)) hnoEff

/-- CR 603.2d / CR 702.68a: An event-agnostic permanent trigger doubler static
(`.trigger (.extraTrigger sc extra none incEmb)`) whose scope matches the battlefield source
`source` adds at least `extra` extra trigger copies on `GameEvent.remainedUnblocked`. -/
theorem extraTriggerCopies_remainedUnblocked_unfilteredDoubler_adds (g : Game)
    (controller : PlayerId) (source doubler : GameObject) (turn : Nat) (eo : EventObject)
    (cause : Option EventCause) (n : Nat) (sc : ObjectFilter) (extra : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra none incEmb))])
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.remainedUnblocked turn eo cause))
      (matchedPat? := some (KeywordAbility.frenzyTrigger n).pattern) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_unfilteredDoubler_adds g controller source doubler
    (some (GameEvent.remainedUnblocked turn eo cause))
    (some (KeywordAbility.frenzyTrigger n).pattern)
    sc extra incEmb hsrcBf hnotEmb hperms hstat hscope

/-- CR 603.2d / CR 702.68a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies to `g.extraTriggerCopies`
for a battlefield permanent `source`. -/
theorem extraTriggerCopies_remainedUnblocked_activeEffect_adds (g : Game)
    (controller : PlayerId) (source : GameObject) (turn : Nat) (eo : EventObject)
    (cause : Option EventCause) (n : Nat) (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.remainedUnblocked turn eo cause))
      (matchedPat? := some (KeywordAbility.frenzyTrigger n).pattern) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_activeEffect_adds g controller source
    (some (GameEvent.remainedUnblocked turn eo cause))
    (some (KeywordAbility.frenzyTrigger n).pattern) eid extra d hsrcBf heff hdur

/-- CR 800.4d / CR 702.68a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when
all candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop (g : Game) (wts : Array WaitingTrigger)
    (hdep : ∀ wt ∈ wts, g.stillInGame wt.controller = false) :
    g.enqueueWaitingTriggers wts = g := by
  unfold enqueueWaitingTriggers
  have hemp : (wts.filter (fun wt => g.stillInGame wt.controller)).isEmpty = true := by
    rw [Array.isEmpty_iff]
    apply Array.ext'
    rw [Array.toList_filter]
    exact List.filter_eq_nil_iff.mpr fun wt hwt => by
      simp [hdep wt (Array.mem_toList_iff.mp hwt)]
  simp [hemp]

/-! ### 7. CR 509.1h / CR 509.3g / CR 506.3 / CR 506.4 / CR 702.26b — Declare Blockers Eligibility & `remainedUnblocked` Invariance -/

/-- CR 110.1 / CR 702.26b: An object belongs to `g.battlefield` iff it belongs to
`g.zoneObjects .battlefield` and is not phased out. -/
theorem mem_battlefield_iff_fr (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 702.26b / CR 509.1h: Phased-out permanents are excluded from `g.battlefield` and
therefore never emit `remainedUnblocked` events during Declare Blockers. -/
theorem not_mem_battlefield_of_phasedOut_fr (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_fr]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

/-- CR 509.1h / CR 509.3g / CR 506.3: Exact characterization of the unblocked-attacker predicate
`o.status.attacking && !o.status.blocked` used in both `Combat.declareBlockersWith` and
`Turns.stepTurnMachineWith` (all-defenders-departed path): it holds iff `o` has an
`attackingTarget` (`isSome = true`—player, planeswalker, or battle) and `o.status.blocked = false`. -/
theorem unblockedAttacker_pred_iff (o : GameObject) :
    (o.status.attacking && !o.status.blocked) = true ↔
      o.status.attackingTarget.isSome = true ∧ o.status.blocked = false := by
  simp [Status.attacking]

/-- CR 509.1h / CR 702.68a: A creature marked `blocked = true` (even if all of its blockers
subsequently leave combat) NEVER satisfies the `remainedUnblocked` emission predicate. -/
theorem unblockedAttacker_pred_false_of_blocked (o : GameObject)
    (hblk : o.status.blocked = true) :
    (o.status.attacking && !o.status.blocked) = false := by
  simp [hblk]

/-- CR 506.3 / CR 509.1h / CR 702.68a: A non-attacking creature (including a blocking creature
with `attackingTarget = none`) NEVER satisfies the `remainedUnblocked` emission predicate. -/
theorem unblockedAttacker_pred_false_of_not_attacking (o : GameObject)
    (hnotAtk : o.status.attackingTarget = none) :
    (o.status.attacking && !o.status.blocked) = false := by
  simp [Status.attacking, hnotAtk]

/-- CR 506.3 / CR 509.1h / CR 702.68a: An unblocked creature attacking any target `tgt` (a
player, a planeswalker, or a battle) satisfies the `remainedUnblocked` emission predicate. -/
theorem unblockedAttacker_pred_true_of_attacking_unblocked (o : GameObject) (tgt : AttackTarget)
    (hatk : o.status.attackingTarget = some tgt) (hunblk : o.status.blocked = false) :
    (o.status.attacking && !o.status.blocked) = true := by
  simp [Status.attacking, hatk, hunblk]

/-- CR 509.1h: `applyCombatEvent` on `.remainedUnblocked` leaves the `Game` state unchanged
(the event records the unblocked-attacker trigger hook without mutating battlefield objects,
players, or active effects). -/
theorem applyCombatEvent_remainedUnblocked (g : Game) (eo : EventObject) :
    g.applyCombatEvent (.remainedUnblocked eo) = g := rfl

/-- CR 509.1h: `applyRulesEvent` on `.combat (.remainedUnblocked eo)` leaves `Game` unchanged. -/
theorem applyRulesEvent_remainedUnblocked (g : Game) (eo : EventObject)
    (evIdx? : Option Nat := none) :
    g.applyRulesEvent (.combat (.remainedUnblocked eo)) evIdx? = g := rfl

/-- CR 509.1h / CR 702.68a: Applying `CombatEvent.becameBlocked` to an attacker found at index `i`
in `g.objects` sets its `status.blocked` to `true`, so it fails the `remainedUnblocked` emission
predicate even if its blockers later leave combat. -/
theorem applyCombatEvent_becameBlocked_sets_blocked (g : Game) (eo : EventObject)
    (blockers : Array ObjectId) (i : Nat) (hfind : eo.id.bind g.findObjectIdx? = some i) :
    let g' := g.applyCombatEvent (.becameBlocked eo blockers)
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.blocked = true ∧
      ((g'.objects[i]'hi').status.attacking && !(g'.objects[i]'hi').status.blocked) = false := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hfind
  unfold applyCombatEvent
  dsimp only
  split
  next i' h' =>
    have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
    subst heq
    have hi' : i' < (g.setObjectAt i'
        { g.objects[i']'hi with status := { (g.objects[i']'hi).status with blocked := true } }
        hi rfl rfl).objects.size := by
      simp [Game.setObjectAt, hi]
    refine ⟨hi', ?_, ?_⟩
    · simp [Game.setObjectAt]
    · simp [Game.setObjectAt]
  next h' =>
    exact absurd (h'.symm.trans hfind) (by simp)

/-- CR 506.4 / CR 509.1h / CR 702.68a: Applying `CombatEvent.removedFromCombat` to an object at
index `i` in `g.objects` clears `attackingTarget` to `none` (and `blocking = #[]`,
`blocked = false`), so it fails the `remainedUnblocked` emission predicate. -/
theorem applyCombatEvent_removedFromCombat_clears_attacking (g : Game) (eo : EventObject)
    (i : Nat) (hfind : eo.id.bind g.findObjectIdx? = some i) :
    let g' := g.applyCombatEvent (.removedFromCombat eo)
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.attackingTarget = none ∧
      ((g'.objects[i]'hi').status.attacking && !(g'.objects[i]'hi').status.blocked) = false := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hfind
  unfold applyCombatEvent
  dsimp only
  split
  next i' h' =>
    have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
    subst heq
    have hi' : i' < (g.setObjectAt i'
        { g.objects[i']'hi with status :=
          { (g.objects[i']'hi).status with
            attackingTarget := none, blocking := #[], blocked := false } }
        hi rfl rfl).objects.size := by
      simp [Game.setObjectAt, hi]
    refine ⟨hi', ?_, ?_⟩
    · simp [Game.setObjectAt]
    · simp [Game.setObjectAt, Status.attacking]
  next h' =>
    exact absurd (h'.symm.trans hfind) (by simp)

/-! ### 8. CR 702.68a–b / CR 113.7a / CR 400.7 / CR 514.2 / CR 611.2a,c / CR 613.4c–d / CR 702.26b — Resolution, Layer 7c–7d & Cleanup Expiry -/

/-- CR 702.68a / CR 611.2a: Evaluating `DurationExpr.untilEndOfTurn` always produces
`some .untilEndOfTurn`. -/
theorem evalDuration_untilEndOfTurn_fr (g : Game) (env : EvalEnv) :
    EvalExpr.evalDuration g env .untilEndOfTurn = some .untilEndOfTurn := rfl

/-- CR 702.68a: Evaluating a constant integer `ValueExpr.const z` yields `z`. -/
theorem evalValue_const_fr (g : Game) (env : EvalEnv) (z : Int) :
    EvalExpr.evalValue g env (.const z) = z := rfl

/-- CR 702.68a / CR 611.2c / CR 613.4c: `ContinuousEffectSpec.pump oid (Int.ofNat n) 0` is the
exact object-locked `.layered (.objects #[oid]) (.ptModify (Int.ofNat n) 0) .untilEndOfTurn`
continuous effect. -/
theorem pump_frenzy_spec (oid : ObjectId) (n : Nat) :
    ContinuousEffectSpec.pump oid (Int.ofNat n) 0 =
      .layered (.objects #[oid]) (.ptModify (Int.ofNat n) 0) .untilEndOfTurn := rfl

/-- CR 702.68a / CR 113.7a: When `env.lkiObjects = #[]`, `env.lookBackState? = none`,
`env.sourceId = some sid`, and `g.findLiveSourceObject? sid = some src`, resolving `.this` via
`resolveLiveObjects` yields `#[src]`. -/
theorem resolveLiveObjects_this_live (g : Game) (env : EvalEnv) (sid : ObjectId)
    (src : GameObject)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src) :
    resolveLiveObjects g env .this = #[src] := by
  unfold resolveLiveObjects EvalExpr.evalObjects EvalExpr.evalObjectsWith
  change (EvalExpr.resolveRefViewsWith EvalExpr.fullOps g env .this).filterMap ObjectView.live? = #[src]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps EvalExpr.resolveObjectView? EvalExpr.boardState
  simp [hlki, hlb, hsid, hlive, ObjectView.live?]

/-- CR 400.7 / CR 702.68a: When `env.lkiObjects = #[]`, `env.lookBackState? = none`,
`env.sourceId = some sid`, and `g.findLiveSourceObject? sid = none` (the creature has left the
game/zone so only LKI exists), `resolveLiveObjects g env .this = #[]`. -/
theorem resolveLiveObjects_this_departed (g : Game) (env : EvalEnv) (sid : ObjectId)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hnone : g.findLiveSourceObject? sid = none) :
    resolveLiveObjects g env .this = #[] := by
  unfold resolveLiveObjects EvalExpr.evalObjects EvalExpr.evalObjectsWith
  change (EvalExpr.resolveRefViewsWith EvalExpr.fullOps g env .this).filterMap ObjectView.live? = #[]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps EvalExpr.resolveObjectView? EvalExpr.boardState
  simp only [hlki, hlb, hsid, hnone, Option.getD_none, Array.find?_empty, Option.map_none]
  cases env.lkiOf? sid with
  | some _ => rfl
  | none =>
    cases g.lastKnownBefore? sid with
    | some _ => rfl
    | none =>
      cases env.sourceSnapshot with
      | some _ => rfl
      | none => rfl

/-- CR 702.68a: The instruction body of `frenzyTrigger n` is `.installEffect (.applyContinuous .untilEndOfTurn .this (.modifyPT (.const (Int.ofNat n)) (.const 0)))`. -/
theorem frenzyTrigger_body_eq (n : Nat) :
    (KeywordAbility.frenzyTrigger n).effect.body =
      .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT (.const (Int.ofNat n)) (.const 0))) := rfl

/-- CR 702.68a / CR 113.7a / CR 611.2a,c: Resolving `frenzyTrigger n`'s `InstallEffectOp` when
the source creature `src` is live on the battlefield (`src.isOnBattlefield = true`, with no
trigger-LKI override for `sid`) executes `pumpPermanent cur (Int.ofNat n) 0` inside a single batch
and returns `succeeded = true`—with NO check that `src` still has Frenzy or any abilities on
resolution (CR 113.7a). -/
theorem execInstallEffect_frenzy_live (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (src : GameObject) (n : Nat)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this (.modifyPT (.const (Int.ofNat n)) (.const 0))) =
      (g.withBatch (some (interpCause g ctx)) (fun g' =>
        match g'.findObject? src.id with
        | some cur =>
          if cur.isOnBattlefield then g'.pumpPermanent cur (Int.ofNat n) 0 else g'
        | none => g'),
       some { objects := #[src.id], movedCount := 1, succeeded := true }) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvSid : (interpEnv g ctx).sourceId = some sid := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsid]
  have hres : resolveLiveObjects g (interpEnv g ctx) .this = #[src] :=
    resolveLiveObjects_this_live g (interpEnv g ctx) sid src hEnvLki hEnvLb hEnvSid hlive
  have hfilt : (#[src] : Array GameObject).filter (·.isOnBattlefield) = #[src] := by
    simp [hbf]
  rw [execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_this g ctx (Int.ofNat n) 0 (by omega)]
  dsimp only
  rw [hres, hfilt]
  have hemp : (#[src] : Array GameObject).isEmpty = false := rfl
  have hsz : (#[src] : Array GameObject).size = 1 := rfl
  have hmap : (#[src] : Array GameObject).map (·.id) = #[src.id] := by simp
  rw [hemp, hsz, hmap]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  rfl

/-- CR 400.7 / CR 702.68a: Resolving `frenzyTrigger n`'s `InstallEffectOp` when the source
creature has left the battlefield (`g.findLiveSourceObject? sid = none`) installs NO continuous
effect (`activeEffects` unchanged) and logs `"The source is no longer in play"`. -/
theorem execInstallEffect_frenzy_departed (g : Game) (ctx : InterpCtx) (sid : ObjectId) (n : Nat)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hnone : g.findLiveSourceObject? sid = none) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this (.modifyPT (.const (Int.ofNat n)) (.const 0))) =
      (g.logMsg "The source is no longer in play", none) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvSid : (interpEnv g ctx).sourceId = some sid := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsid]
  have hres : resolveLiveObjects g (interpEnv g ctx) .this = #[] :=
    resolveLiveObjects_this_departed g (interpEnv g ctx) sid hEnvLki hEnvLb hEnvSid hnone
  rw [execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_this g ctx (Int.ofNat n) 0 (by omega)]
  simp [hres]

/-- CR 400.7 / CR 702.26b / CR 702.68a: Resolving `frenzyTrigger n`'s `InstallEffectOp` when the
source creature is no longer phased in on the battlefield (`src.isOnBattlefield = false`, covering
both non-battlefield zones per CR 400.7 and phased-out permanents per CR 702.26b) installs NO
continuous effect and logs `"The source is no longer in play"`. -/
theorem execInstallEffect_frenzy_not_on_battlefield (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (src : GameObject) (n : Nat)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hnotBf : src.isOnBattlefield = false) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this (.modifyPT (.const (Int.ofNat n)) (.const 0))) =
      (g.logMsg "The source is no longer in play", none) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvSid : (interpEnv g ctx).sourceId = some sid := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsid]
  have hres : resolveLiveObjects g (interpEnv g ctx) .this = #[src] :=
    resolveLiveObjects_this_live g (interpEnv g ctx) sid src hEnvLki hEnvLb hEnvSid hlive
  rw [execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_this g ctx (Int.ofNat n) 0 (by omega)]
  simp [hres, hnotBf]

/-- CR 702.68a / CR 611.2a / CR 613.4c: `Game.pumpPermanent o (Int.ofNat n) 0` (with default
`trample := false`) creates `ContinuousEffectSpec.pump o.id (Int.ofNat n) 0` and logs the
`+N/+0 until end of turn` message. -/
theorem pumpPermanent_frenzy_eq (g : Game) (o : GameObject) (n : Nat) :
    g.pumpPermanent o (Int.ofNat n) 0 =
      let g1 := g.createEffect (.pump o.id (Int.ofNat n) 0)
      g1.logMsg s!"{g1.name o} gets {signedStat (Int.ofNat n)}/{signedStat 0} until end of turn" := by
  unfold pumpPermanent
  simp [toString]

/-- CR 702.68a / CR 611.2a: Applying `ContinuousEffectEvent.created eid (.pump oid (Int.ofNat n) 0)`
pushes `(eid, .pump oid (Int.ofNat n) 0)` onto `g.activeEffects`. -/
theorem applyContinuousEffectEvent_created_frenzyPump (g : Game) (eid : EffectId)
    (oid : ObjectId) (n : Nat) :
    (g.applyContinuousEffectEvent (.created eid (.pump oid (Int.ofNat n) 0))).activeEffects =
      g.activeEffects.push (eid, .pump oid (Int.ofNat n) 0) := rfl

/-- CR 611.2c / CR 702.68a: An `.objects #[oid]` continuous effect scope matches `o` iff
`oid == o.id` (completely independent of controller, creature type, keywords, or phasing lock). -/
theorem scopeMatches_objects_singleton_fr (g : Game) (oid : ObjectId) (o : GameObject)
    (eid? : Option EffectId := none) (dur? : Option EffectDuration := none) :
    g.scopeMatches (.objects #[oid]) o eid? dur? = (oid == o.id) := by
  unfold scopeMatches
  exact array_singleton_contains_objId oid o.id

/-- CR 611.2a / CR 702.68a: `EffectDuration.untilEndOfTurn` is always active while present in
`g.activeEffects`. -/
theorem durationActive_untilEndOfTurn_fr (g : Game) :
    g.durationActive .untilEndOfTurn = true := rfl

/-- CR 702.68a / CR 613.4c: Pushing a Frenzy `+N/+0` pump effect onto `g.activeEffects` sets
`layerSummary.hasPtModify := true` and leaves every other `LayerSummary` flag unchanged. -/
theorem layerSummary_push_frenzyPump (g : Game) (eid : EffectId) (oid : ObjectId) (n : Nat) :
    ({ g with activeEffects := g.activeEffects.push (eid, .pump oid (Int.ofNat n) 0) }).layerSummary =
      { g.layerSummary with hasPtModify := true } :=
  TriggerCombatShared.layerSummary_push_pump g eid oid (Int.ofNat n) 0

/-- CR 613.4c: LKI snapshots always have `pumpOf = (0, 0)`. -/
theorem pumpOf_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.pumpOf o = (0, 0) := by
  unfold pumpOf
  simp [hlki]

private theorem layerSummary_hasPtModify_of_mem_frenzyPump (g : Game) (eid : EffectId)
    (oid : ObjectId) (n : Nat)
    (hmem : (eid, ContinuousEffectSpec.pump oid (Int.ofNat n) 0) ∈ g.activeEffects) :
    g.layerSummary.hasPtModify = true := by
  rw [TriggerCombatShared.layerSummary_eq_foldl, ← Array.foldl_toList]
  have hmemL := Array.mem_toList_iff.mpr hmem
  suffices ∀ (xs : List (EffectId × ContinuousEffect)) (ls : LayerSummary),
      (eid, ContinuousEffectSpec.pump oid (Int.ofNat n) 0) ∈ xs →
      (xs.foldl (fun acc (_, s) => TriggerCombatShared.layerSummaryStep acc s) ls).hasPtModify = true from
    this g.activeEffects.toList {} hmemL
  have hkeep : ∀ (xs : List (EffectId × ContinuousEffect)) (ls : LayerSummary),
      ls.hasPtModify = true →
      (xs.foldl (fun acc (_, s) => TriggerCombatShared.layerSummaryStep acc s) ls).hasPtModify = true := by
    intro xs
    induction xs with
    | nil => intro ls h; exact h
    | cons p rest ih =>
      intro ls h
      simp only [List.foldl_cons]
      exact ih _ (TriggerCombatShared.layerSummaryStep_hasPtModify_mono ls p.2 h)
  intro xs
  induction xs with
  | nil => intro _ h; cases h
  | cons p rest ih =>
    intro ls h
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact hkeep rest _ rfl
    · exact ih _ hrest

/-- CR 702.68a / CR 613.4c: A single active Frenzy `+N/+0` pump on `o.id` contributes exactly
`(Int.ofNat n, 0)` to `g.pumpOf o` (power increases by `N`; toughness is unchanged). -/
theorem pumpOf_singleton_frenzy_self (g : Game) (eid : EffectId) (o : GameObject) (n : Nat)
    (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = #[(eid, .pump o.id (Int.ofNat n) 0)]) :
    g.pumpOf o = (Int.ofNat n, 0) := by
  have hpt : g.layerSummary.hasPtModify = true :=
    layerSummary_hasPtModify_of_mem_frenzyPump g eid o.id n (by simp [heff])
  unfold pumpOf
  simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, heff]
  rw [← Array.foldl_toList]
  simp [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_fr, durationActive_untilEndOfTurn_fr]

/-- CR 702.68a / CR 613.4c: A single active Frenzy `+N/+0` pump on `oid` contributes `(0, 0)` to
any other creature `o'` with `o'.id ≠ oid`. -/
theorem pumpOf_singleton_frenzy_other (g : Game) (eid : EffectId) (oid : ObjectId)
    (o' : GameObject) (n : Nat) (hne : oid ≠ o'.id)
    (heff : g.activeEffects = #[(eid, .pump oid (Int.ofNat n) 0)]) :
    g.pumpOf o' = (0, 0) := by
  unfold pumpOf
  by_cases hskip : (o'.isLkiSnapshot || !g.layerSummary.hasPtModify) = true
  · simp [hskip]
  · simp only [hskip, heff]
    rw [← Array.foldl_toList]
    simp [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_fr,
      durationActive_untilEndOfTurn_fr, beq_false_of_ne hne]

/-- CR 702.68a / CR 613.4c: `Frenzy 0` resolves its pump effect with `(0, 0)` P/T delta. -/
theorem pumpOf_singleton_frenzy_zero (g : Game) (eid : EffectId) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = #[(eid, .pump o.id 0 0)]) :
    g.pumpOf o = (0, 0) := by
  simpa using pumpOf_singleton_frenzy_self g eid o 0 hnotLki heff

/-- CR 702.68b / CR 613.4c: Multiple resolved Frenzy triggers `es : Array (EffectId × Nat)` on
`oid` (from multiple identical or distinct instances of Frenzy, including `Frenzy 0`) accumulate
additively into power `(Int.ofNat (es.foldl (fun acc (_, n) => acc + n) 0), 0)` on `o` when
`o.id = oid`, leaving toughness completely unchanged (`+0`), and `(0, 0)` on any other object
`o'` with `o'.id ≠ oid`. -/
theorem pumpOf_frenzy_multi (g : Game) (oid : ObjectId) (o : GameObject)
    (es : Array (EffectId × Nat)) (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = es.map fun (eid, n) => (eid, ContinuousEffectSpec.pump oid (Int.ofNat n) 0)) :
    g.pumpOf o =
      if oid == o.id then
        (Int.ofNat (es.foldl (fun acc (_, n) => acc + n) 0), 0)
      else (0, 0) := by
  by_cases hemp : es.isEmpty = true
  · have hnil : es = #[] := Array.isEmpty_iff.mp hemp
    have hact : g.activeEffects = #[] := by simp [heff, hnil]
    have hnoPt : g.layerSummary.hasPtModify = false := by
      rw [TriggerCombatShared.layerSummary_eq_foldl, hact]; rfl
    unfold pumpOf
    simp [hnotLki, hnoPt, hnil]
  · have hne : es.size > 0 := by
      cases hsz : es.size with
      | zero => exact absurd (Array.isEmpty_iff_size_eq_zero.mpr hsz) hemp
      | succ _ => exact Nat.zero_lt_succ _
    have hmem0 : (es[0].1, ContinuousEffectSpec.pump oid (Int.ofNat es[0].2) 0) ∈ g.activeEffects := by
      rw [heff]
      exact Array.mem_map.mpr ⟨es[0], Array.getElem_mem hne, rfl⟩
    have hpt : g.layerSummary.hasPtModify = true :=
      layerSummary_hasPtModify_of_mem_frenzyPump g es[0].1 oid es[0].2 hmem0
    unfold pumpOf
    simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, heff]
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    suffices ∀ (xs : List (EffectId × Nat)) (ap atg : Int) (accN : Nat),
        xs.foldl (fun (acc : Int × Int) (p : EffectId × Nat) =>
          if g.scopeMatches (.objects #[oid]) o (eid? := some p.1) (dur? := some .untilEndOfTurn) &&
              g.durationActive .untilEndOfTurn then
            (acc.1 + Int.ofNat p.2, acc.2 + 0)
          else acc) (ap, atg) =
        if oid == o.id then
          (ap + Int.ofNat (xs.foldl (fun a (_, n) => a + n) accN) - Int.ofNat accN, atg)
        else (ap, atg) by
      have h := this es.toList 0 0 0
      simpa [ContinuousEffectSpec.pump] using h
    intro xs
    induction xs with
    | nil =>
      intro ap atg accN
      split <;> simp
    | cons p rest ih =>
      intro ap atg accN
      rw [List.foldl_cons, List.foldl_cons]
      have hstep :
          (if g.scopeMatches (.objects #[oid]) o (eid? := some p.1) (dur? := some .untilEndOfTurn) &&
              g.durationActive .untilEndOfTurn then
            (ap + Int.ofNat p.2, atg + 0)
           else (ap, atg)) =
          if oid == o.id then (ap + Int.ofNat p.2, atg) else (ap, atg) := by
        simp [scopeMatches_objects_singleton_fr, durationActive_untilEndOfTurn_fr]
      rw [hstep]
      cases hEq : (oid == o.id) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hrec := ih ap atg (accN + p.2)
        simpa [hEq] using hrec
      | true =>
        simp only [↓reduceIte]
        have hrec := ih (ap + Int.ofNat p.2) atg (accN + p.2)
        simp only [hEq, ↓reduceIte] at hrec
        rw [hrec]
        congr 1
        have hadd : Int.ofNat (accN + p.2) = Int.ofNat accN + Int.ofNat p.2 := Int.natCast_add accN p.2
        rw [hadd]
        omega

/-- Predicate for active effects whose `scopeMatches` and `durationActive` are purely object-locked
and `.untilEndOfTurn` (covering `.pump` and `.ptSwitch` effects), so appending a Frenzy pump
effect leaves their `pumpOf` and `switchCnt` evaluations unchanged. -/
def isEotObjectPtOrSwitchEffect : ContinuousEffectSpec → Bool :=
  TriggerCombatShared.isEotObjectPtOrSwitchEffect

/-- CR 702.68a–b / CR 613.4c: Pushing a Frenzy `+N/+0` pump onto any `g` whose existing active
effects are object-locked until-end-of-turn P/T-modify or P/T-switch effects adds exactly
`(Int.ofNat n, 0)` to `g.pumpOf o` when `o.id = oid` and `(0, 0)` otherwise, leaving toughness
unchanged. -/
theorem pumpOf_push_frenzy_of_ptOrSwitch (g : Game) (eid : EffectId) (oid : ObjectId)
    (o : GameObject) (n : Nat) (hnotLki : o.isLkiSnapshot = false)
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffect p.2 = true) :
    let g' := { g with activeEffects := g.activeEffects.push (eid, .pump oid (Int.ofNat n) 0) }
    g'.pumpOf o =
      if oid == o.id then ((g.pumpOf o).1 + Int.ofNat n, (g.pumpOf o).2) else g.pumpOf o := by
  simpa [Int.add_zero] using
    TriggerCombatShared.pumpOf_push_eotPump_of_ptOrSwitch g eid oid o (Int.ofNat n) 0 hnotLki honly

/-- CR 702.68a–b / CR 613.4c–d: Full Layer 7a–7d P/T evaluation (`snapshotPT`, `power`, `toughness`)
on a clean face-up creature `o` (no printed P/T CDA, no Layer 7b base-setting effects, no
battlefield/emblem static P/T-modifying abilities, no `.ptCda .pumpPerArtifact` effects) under
any combination of object-locked until-end-of-turn Frenzy pumps and `switchCnt` Layer 7d
`.ptSwitch` effects on `o.id`:
- Layer 7c adds `g.pumpOf o` BEFORE Layer 7d switches P/T.
- When `switchCnt % 2 = 0` (including no switches), `g.power o` increases by `(g.pumpOf o).1`
  while `g.toughness o` is unaffected by Frenzy's `+0` toughness component.
- When `switchCnt % 2 = 1` (odd Layer 7d P/T switch), Frenzy's `+N` bonus shifts to `g.toughness o`
  while `g.power o` equals pre-switch toughness (CR 613.4c before CR 613.4d). -/
theorem snapshotPT_frenzy_layer7c_7d (g : Game) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (hfaceUp : o.status.faceDown = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPtSet : g.layerSummary.hasPtSet = false)
    (hnoGrantStat : g.layerSummary.hasGrantedStaticAbilities = false)
    (hnoCda : o.printed.staticAbilities.any StaticAbility.isPTDefiningCDA = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hnoOffBfPt : o.isOnBattlefield = true ∨ o.printed.staticAbilities = #[])
    (hnoBfStatic : ∀ src ∈ g.battlefieldAndEmblems,
      src.printed.staticAbilities = #[] ∧ g.staticAbilities src = #[] ∧
      (src.attachedTo == some o.id → src.status.hone = 0) ∧
      src.printed.isRoomCard = false)
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffect p.2 = true) :
    let baseP := o.printed.powerValue.getD 0
    let baseT := o.printed.toughnessValue.getD 0
    let cN : Int := (o.status.plusOnePlusOne : Int) - (o.status.minusOneMinusOne : Int)
    let m01 : Int := (o.status.counters.count .minusZeroMinusOne : Int)
    let preP := baseP + (g.pumpOf o).1 + cN
    let preT := baseT + (g.pumpOf o).2 + (cN - m01)
    let switchCnt :=
      g.activeEffects.foldl (fun cnt (_, s) =>
        match s with
        | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
          if ids.contains o.id then cnt + 1 else cnt
        | _ => cnt) 0
    g.snapshotPT o = (if switchCnt % 2 == 1 then (preT, preP) else (preP, preT)) ∧
    g.power o = (if switchCnt % 2 == 1 then preT else preP) ∧
    g.toughness o = (if switchCnt % 2 == 1 then preP else preT) :=
  TriggerCombatShared.snapshotPT_eotObjectPtOrSwitch_layer7c_7d g o hnotLki hfaceUp hnoCopy
    hnoPtSet hnoGrantStat hnoCda hnotRoom hnoOffBfPt hnoBfStatic honly

/-- CR 702.68a / CR 514.2: A Frenzy pump's duration is `.untilEndOfTurn`. -/
theorem duration_pump_frenzy (oid : ObjectId) (n : Nat) :
    (ContinuousEffectSpec.pump oid (Int.ofNat n) 0).duration = .untilEndOfTurn := rfl

/-- CR 514.2 / CR 702.68a: `EffectDuration.untilEndOfTurn.endsAtCleanup = true`. -/
theorem endsAtCleanup_untilEndOfTurn_fr :
    EffectDuration.untilEndOfTurn.endsAtCleanup = true := rfl

/-- CR 514.2 / CR 702.68a: `effectEndsAtCleanup` classifies every Frenzy pump as expiring during
the cleanup step. -/
theorem effectEndsAtCleanup_frenzyPump (oid : ObjectId) (n : Nat) :
    effectEndsAtCleanup (.pump oid (Int.ofNat n) 0) = true := rfl

/-- CR 514.2 / CR 702.68a: `effectObject?` recovers `some oid` for every Frenzy pump on `oid`. -/
theorem effectObject?_frenzyPump (oid : ObjectId) (n : Nat) :
    effectObject? (.pump oid (Int.ofNat n) 0) = some oid := rfl

/-- CR 514.2 / CR 702.68a: Every Frenzy pump satisfies BOTH cleanup expiry predicates used in
`Turns.clearEOT`: per-object `expireObjectUntilEotEffects` (`effectEndsAtCleanup e && effectObject? e == some o.id`)
and global `expireMatching` (`| .layered _ (.copy ..) _ | .layered _ (.control _) _ => false | .layered _ _ d | .gameRule _ d => d.endsAtCleanup | _ => false`). -/
theorem cleanupExpirePreds_frenzyPump (o : GameObject) (n : Nat) :
    let e := ContinuousEffectSpec.pump o.id (Int.ofNat n) 0
    (effectEndsAtCleanup e && effectObject? e == some o.id) = true ∧
    (match e with
     | .layered _ (.copy ..) _ | .layered _ (.control _) _ => false
     | .layered _ _ d | .gameRule _ d => d.endsAtCleanup
     | _ => false) = true := by
  dsimp only
  rw [effectEndsAtCleanup_frenzyPump, effectObject?_frenzyPump]
  simp [ContinuousEffectSpec.pump, EffectDuration.endsAtCleanup]

/-- CR 514.2 / CR 702.68a: Expiring `eid` on a state whose sole active effect is a Frenzy pump
`(eid, .pump o.id (Int.ofNat n) 0)` empties `activeEffects` and restores `pumpOf o` to `(0, 0)`. -/
theorem applyContinuousEffectEvent_expired_frenzyPump_restores (g : Game) (eid : EffectId)
    (o : GameObject) (n : Nat)
    (heff : g.activeEffects = #[(eid, .pump o.id (Int.ofNat n) 0)]) :
    let g' := g.applyContinuousEffectEvent (.expired eid (some (.pump o.id (Int.ofNat n) 0)))
    g'.activeEffects = #[] ∧ g'.pumpOf o = (0, 0) := by
  have hfind : g.activeEffects.findIdx? (·.1 == eid) = some 0 := by
    simp [heff]
  have hact : (g.applyContinuousEffectEvent (.expired eid (some (.pump o.id (Int.ofNat n) 0)))).activeEffects = #[] := by
    unfold applyContinuousEffectEvent
    dsimp only
    split
    next hnone => exact absurd (hnone.symm.trans hfind) (by simp)
    next idx hsome =>
      have hidx : idx = 0 := Option.some.inj (hsome.symm.trans hfind)
      subst hidx
      simp [heff]
  refine ⟨hact, ?_⟩
  have hnoPt : (g.applyContinuousEffectEvent (.expired eid (some (.pump o.id (Int.ofNat n) 0)))).layerSummary.hasPtModify = false := by
    rw [TriggerCombatShared.layerSummary_eq_foldl, hact]
    rfl
  unfold pumpOf
  rw [hnoPt]
  simp

end Game
end Mtg.Engine
