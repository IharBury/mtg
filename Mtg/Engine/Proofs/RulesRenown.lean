import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Game.Interpreter.InstrStep
import Mtg.Engine.Game.TriggeredAbilities
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.LayersEvalExprCore
import Mtg.Engine.Proofs.RulesRenownLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.112 Renown Trigger-Matching, Intervening-If, Resolution, Designation Watchers, Layer-7, Cleanup & SBA Proofs (`Mtg.Engine.Proofs.RulesRenown`)

Re-exports `Mtg.Engine.Proofs.RulesRenownLayer6` (CR 702.112a AST / `CountedKeyword.renown` &
`ParamKeywordTag.counted .renown` metadata & parsing / `KeywordTag` matching /
`KeywordAbility.expand` producing `renownTrigger n` with `renownInterveningIf` / Layer-3
text-change invariance, CR 702.112c cumulative keyword multiplicity & `expandedKeywordTriggers`
bijection with `renownValues`, CR 122.1b absence of renown keyword counters, CR 613.1f Layer-6 /
LKI / face-down / snapshot consistency, and CR 702.112b `renowned` designation marker
identification, reducers, persistence across non-leaving events, zone-change / fresh-object /
stack-copy reset, and non-copiable / non-ability Layer 1–6 invariance) and proves the full
CR 702.112a–c runtime combat-damage trigger, CR 603.4 / CR 608.2a intervening-`"if"` checks (at
trigger time and resolution time), stack queueing, two-step `.seq` resolution (`+1/+1` counters
and `.setDesignation .this .renowned true`), CR 702.112c sequential multi-instance suppression,
`"becomes renowned"` watcher trigger matching, Layer 7c–7d P/T, CR 514.2 cleanup persistence,
and CR 704.5q `+1/+1` / `-1 / -1` counter annihilation preserving `status.renowned`:

- **CR 702.112a / CR 120.8 / CR 508.3a / CR 510.2 / CR 603.2 / CR 603.2c / CR 603.2g / CR 603.10
  (Disjunct flattening, `BatchEventMask`, trigger predicates & combat-damage pattern matching)**:
  - `(renownTrigger n).pattern.flattenDisjuncts` yields the single unconditional (`whenConds = #[]`),
    non-look-back (`usesLookBack = false`, CR 603.10), non-attack (`isAttackTrigger = false`,
    CR 508.3a) atomic pattern `.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)`
    with `triggerUsesEventAmount = false`.
  - `patternCouldMatchMask` tests `m.hasDamage`, and `(BatchEventMask.ofBatch batch hcl).hasDamage = true`
    iff `batch` contains at least one `.rules (.damage (.dealt _))` event—so `attackersDeclared`,
    `blockersDeclared`, `becameBlocked`, `remainedUnblocked`, life loss, and fully prevented damage
    (`.damage (.prevented _ _ _)`, CR 603.2g) never pass the batch mask.
  - Exact `matchAtomicPattern` / `matchDamageAndLifePattern` characterizations under
    `.perPlayerInBatch`: positive combat damage (`amt > 0`, amount-independent) from `src` to a
    living player `d` produces one trigger hit; `0`-amount damage (CR 120.8), noncombat damage,
    permanent/planeswalker/battle recipients, departed players, other sources, and non-damage events
    produce `#[]`; simultaneous multi-packet combat damage to the same player coalesces into one
    trigger hit (CR 510.2 / CR 603.2c), distinct living players yield one hit per player, and
    general batch soundness holds across arbitrary batches.
- **CR 702.112a,c / CR 603.3 / CR 603.4 / CR 608.2a / CR 113.7a / CR 700.7
  (CR 603.4 / CR 608.2a intervening-`"if"` at trigger time & resolution time, stack queueing &
  `applyTriggeredAbility` dispatch)**:
  - Trigger-time `triggerConditionHolds` on `renownTrigger n` for live non-LKI `src` evaluates to
    `!src.status.renowned` (triggers when not renowned; suppressed once renowned even after `+1/+1`
    counters are removed).
  - Stack queueing via `applyTriggerQueueEvent` records `sourceId` and
    `triggeredAbility = some (renownTrigger n)`.
  - Resolution-time `triggerInterveningHolds` on `renownTrigger n` evaluates to
    `!src.status.renowned` on a live non-LKI source (independent of losing Renown/abilities per
    CR 113.7a, ceasing to be a creature per CR 700.7 / CR 702.112b, or changing controllers per
    CR 702.112b) and to `!eo.renowned` on a departed LKI snapshot `eo`.
  - `applyTriggeredAbility` skips `applyUnifiedAbility`, emits zero counter/designation events, and
    logs `"{srcName}'s ability has no effect"` when `triggerInterveningHolds = false` (CR 603.4 /
    CR 608.2a / CR 702.112c), and dispatches directly to `applyUnifiedAbility` when `true`.
- **CR 702.112a,c / CR 110.1 / CR 113.6 / CR 508.3a / CR 603.2d / CR 702.26b / CR 800.4d
  (Zone scope, trigger doubling, departed-controller suppression & phased-out exclusion)**:
  - `(renownTrigger n).activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6).
  - CR 603.2d `extraTriggerCopies` on `damagedPlayer ... true`: non-battlefield non-emblem sources
    receive `0`; attack-only and noncombat-damage-only doublers add `0`; combat-damage doublers,
    event-agnostic permanent doublers, and active `.gameRule (.extraTrigger source.id extra) d`
    effects add `≥ extra`.
  - CR 800.4d `enqueueWaitingTriggers` drops departed controllers; `battlefield` excludes phased-out
    permanents (CR 110.1 / CR 702.26b).
- **CR 702.112a–c / CR 101.2 / CR 101.3 / CR 110.1 / CR 113.7a / CR 115.10a / CR 122.1 / CR 400.7 /
  CR 616.1 / CR 700.7 / CR 702.26b
  (Two-step `.seq` resolution, `+1/+1` counter placement, `.setDesignation .this .renowned true`,
  and CR 702.112c sequential multi-instance suppression)**:
  - `stepInterpInstr` on `(renownTrigger n).effect.body` queues the counter-placement step first
    and `.permanent (.setDesignation .this .renowned true)` second.
  - Counter-placement step: departed, missing, or phased-out sources no-op with zero counter events
    (CR 400.7 / CR 702.26b; Step 2 also no-ops on those sources per CR 400.7 / CR 702.26b /
    CR 702.112b); for `Renown 0` (`n = 0`, CR 702.112a) on a live phased-in battlefield permanent,
    `execCounterOpStep` places zero counters and returns cleanly so Step 2 proceeds; for `n > 0` on
    a live phased-in battlefield permanent, invokes `addPlusOnePlusOneTo src n`, which leaves `g`
    unchanged under CR 101.2 `cantHaveCountersPutOn` while allowing Step 2 to still make the
    permanent renowned per CR 101.3, and otherwise honors CR 616.1 replacement scaling and
    interactive pauses without re-checking Renown (CR 113.7a), targeting (CR 115.10a), or creature
    type (CR 700.7).
  - Designation step: no-ops cleanly with zero events when `sourceId = none`, departed (CR 400.7),
    non-battlefield/phased-out (CR 702.112b / CR 110.1 / CR 702.26b), or already renowned; on a
    live phased-in unrenowned battlefield permanent in an open batch, sets solely
    `status.renowned := true` and records `PermanentEvent.designation ... .renowned true` followed
    by `"{name} becomes renowned"`.
  - End-to-end CR 702.112c sequential second-instance theorem: after the first Renown instance sets
    `status.renowned := true` on a live phased-in battlefield permanent, `triggerInterveningHolds`
    on any stacked second `renownTrigger m` evaluates to `false` and `applyTriggeredAbility` is a
    log-only no-op leaving `objects` unchanged.
- **CR 702.112b / CR 603.2 (`"becomes renowned"` watcher trigger matching)**:
  - `TriggerPattern.becomesDesignation subj .renowned` batch mask (`hasDesignation`, rejecting bare
    counter-placement events), `matchPermanentStatePattern`, `matchAtomicPattern`, and
    `evalTriggerPred` for `.hasDesignation .renowned`.
- **CR 702.112a–b / CR 122.1a / CR 514.2 / CR 613.4c–d / CR 704.5q
  (Permanent counter reducers, Layer 7c–7d P/T, cleanup persistence & `+1/+1` / `-1 / -1` counter
  annihilation preserving `status.renowned`)**.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdRn : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdRn : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqEffectIdRn : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

namespace Game

/-! ### 6. CR 702.112a / CR 120.8 / CR 508.3a / CR 510.2 / CR 603.2 / CR 603.2c / CR 603.2g / CR 603.10 — Disjunct Flattening, `BatchEventMask` & Combat-Damage Pattern Matching -/

/-- CR 702.112a: Flattening `renownTrigger n`'s pattern produces the single unconditional atomic
pattern `.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)` with no outer
`whenCond`s. -/
theorem renownTrigger_flattenDisjuncts (n : Nat) :
    (KeywordAbility.renownTrigger n).pattern.flattenDisjuncts =
      #[(.damageDealt (.sameAs .this) (.player .any) (combatOnly := true), #[])] := rfl

/-- CR 702.112a: `flattenOr` leaves `renownTrigger n`'s atomic combat-damage pattern as a
singleton array. -/
theorem renownTrigger_flattenOr (n : Nat) :
    (KeywordAbility.renownTrigger n).pattern.flattenOr =
      #[.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)] := rfl

/-- CR 702.112a / CR 603.10 / CR 508.3a: Renown's combat-damage trigger pattern is neither a
look-back trigger (`usesLookBack = false`, CR 603.10) nor an attack trigger
(`isAttackTrigger = false`, CR 508.3a). -/
theorem renown_pattern_flags :
    (TriggerPattern.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)).usesLookBack = false ∧
    (TriggerPattern.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)).isAttackTrigger = false :=
  ⟨rfl, rfl⟩

private theorem foldArrayAttach_eq_init_rn {α β : Type} (f : ExprFold α)
    (xs : Array β) (acc : α) (step : α → (x : β) → x ∈ xs → α)
    (hstep : ∀ a x hx, step a x hx = a) :
    f.foldArrayAttach xs acc step = acc :=
  (ExprFold.foldArrayAttach_rel f (· = ·) (fun _ => rfl)
    (fun _ _ _ h1 h2 => h1.trans h2) xs acc step (fun a x hx => (hstep a x hx).symm)).symm

/-- CR 702.112a: `renownTrigger n` does not read `eventAmount` (`N` is fixed by the keyword). -/
theorem triggerUsesEventAmount_renown (n : Nat) :
    triggerUsesEventAmount (KeywordAbility.renownTrigger n) = false := by
  unfold triggerUsesEventAmount KeywordAbility.renownTrigger KeywordAbility.renownInterveningIf
  dsimp only [AstFold.foldOption, ExprFold.foldOption]
  let ef : ExprFold Bool := {
    shortCircuit := id
    onValueExpr := fun v acc =>
      match v with
      | .eventAmount => true
      | _ => acc
  }
  let f : AstFold Bool := {
    expr := ef
    skipActivated := fun _ => true
    skipTriggered := fun _ => true
    skipDelayed := fun _ => true
  }
  have hthis : ef.foldObjectExpr false .this = false := by
    rw [ExprFold.foldObjectExpr.eq_def]; rfl
  have hpred : ef.foldObjectPred false (.hasDesignation .renowned) = false := by
    rw [ExprFold.foldObjectPred.eq_def]; rfl
  have hcEx : ef.foldCondition false (.exists .this) = false := by
    rw [ExprFold.foldCondition.eq_def]; exact hthis
  have hcForAll : ∀ a : Bool, ef.foldCondition a (.forAll .this (.hasDesignation .renowned)) = a := by
    intro a
    cases a with
    | true => rw [ExprFold.foldCondition.eq_def]; rfl
    | false =>
      rw [ExprFold.foldCondition.eq_def]
      change (let acc := ef.foldObjectExpr false .this
        if acc = true then acc else ef.foldObjectPred acc (.hasDesignation .renowned)) = false
      rw [hthis]; exact hpred
  have hcAll : ef.foldCondition false (Condition.thisMatches (.hasDesignation .renowned)) = false := by
    unfold Condition.thisMatches
    rw [ExprFold.foldCondition.eq_def]
    change ef.foldArrayAttach #[.exists .this, .forAll .this (.hasDesignation .renowned)] false
      (fun a c' _ => ef.foldCondition a c') = false
    exact foldArrayAttach_eq_init_rn ef _ false _ fun a x hx => by
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · cases a with
        | true => rw [ExprFold.foldCondition.eq_def]; rfl
        | false => exact hcEx
      · exact hcForAll a
  have hcond : ef.foldCondition false (.not (Condition.thisMatches (.hasDesignation .renowned))) = false := by
    rw [ExprFold.foldCondition.eq_def]
    exact hcAll
  have hslots : ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x) = false :=
    foldArrayAttach_eq_init_rn ef TargetSpec.none.slots false _ (fun _ _ hx => by simp [TargetSpec.none] at hx)
  have hcsc : ef.foldArrayAttach TargetSpec.none.crossSlotConstraints false
      (fun a x _ => f.foldCrossSlotConstraint a x) = false :=
    foldArrayAttach_eq_init_rn ef TargetSpec.none.crossSlotConstraints false _
      (fun _ _ hx => by simp [TargetSpec.none] at hx)
  have hts : f.foldTargetSpec false TargetSpec.none = false := by
    unfold AstFold.foldTargetSpec AstFold.foldArray ExprFold.foldArray
    change (if ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x) = true
      then ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x)
      else ef.foldArrayAttach TargetSpec.none.crossSlotConstraints
        (ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x))
        (fun a x _ => f.foldCrossSlotConstraint a x)) = false
    rw [hslots]
    simpa using hcsc
  have hvN : ef.foldValueExpr false (.const (Int.ofNat n)) = false := by
    rw [ExprFold.foldValueExpr.eq_def]; rfl
  have hmode : f.foldCounterModifyMode false (.put .plusOnePlusOne (.const (Int.ofNat n)) false) = false := by
    unfold AstFold.foldCounterModifyMode
    exact hvN
  have hperm1 : f.foldPermanentOp false
      (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat n)) false) .this none) = false := by
    unfold AstFold.foldPermanentOp AstFold.foldOption ExprFold.foldOption
    dsimp only
    rw [hmode]
    change (if false = true then false else ef.foldObjectExpr false .this) = false
    exact hthis
  have hperm2 : f.foldPermanentOp false (.setDesignation .this .renowned true) = false := by
    unfold AstFold.foldPermanentOp
    exact hthis
  have hi1 : ∀ a : Bool, f.foldInstruction a
      (.permanent (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat n)) false) .this none)) = a := by
    intro a
    cases a with
    | true => rw [AstFold.foldInstruction.eq_def]; rfl
    | false => rw [AstFold.foldInstruction.eq_def]; exact hperm1
  have hi2 : ∀ a : Bool, f.foldInstruction a (.permanent (.setDesignation .this .renowned true)) = a := by
    intro a
    cases a with
    | true => rw [AstFold.foldInstruction.eq_def]; rfl
    | false => rw [AstFold.foldInstruction.eq_def]; exact hperm2
  have hinstr : f.foldInstruction false (.seq #[
      .permanent (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat n)) false) .this none),
      .permanent (.setDesignation .this .renowned true)]) = false := by
    rw [AstFold.foldInstruction.eq_def]
    change ef.foldArrayAttach #[
      .permanent (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat n)) false) .this none),
      .permanent (.setDesignation .this .renowned true)] false
      (fun a s _ => f.foldInstruction a s) = false
    exact foldArrayAttach_eq_init_rn ef _ false _ fun a x hx => by
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hi1 a
      · exact hi2 a
  have heff : f.foldEffect false { body := .seq #[
      .permanent (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat n)) false) .this none),
      .permanent (.setDesignation .this .renowned true)] } = false := by
    unfold AstFold.foldEffect
    change (if f.foldTargetSpec false TargetSpec.none = true then f.foldTargetSpec false TargetSpec.none
      else f.foldInstruction (f.foldTargetSpec false TargetSpec.none) _) = false
    rw [hts]
    simpa using hinstr
  change (ef.foldCondition false _ || f.foldEffect false _) = false
  rw [hcond, heff]
  rfl

/-- CR 702.112a / CR 603.2: `patternCouldMatchMask` tests `m.hasDamage` for Renown's
combat-damage-to-a-player trigger pattern. -/
theorem patternCouldMatchMask_renown (m : BatchEventMask) :
    patternCouldMatchMask m
      (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)) = m.hasDamage := rfl

/-- CR 702.112a / CR 603.2: A singleton `GameEvent.damagedPlayer` batch activates
`BatchEventMask.hasDamage` (matching Renown's pattern), while leaving `hasAttack`, `hasBlock`,
`hasBecameBlocked`, `hasRemainedUnblocked`, `hasLifeLoss`, `hasCast`, `hasZoneEnter`, and
`hasZoneLeave` all `false`. -/
theorem batchEventMask_ofBatch_damagedPlayer_rn (turn : Nat) (srcEo : EventObject)
    (d : PlayerId) (amt : Nat) (combat : Bool) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.damagedPlayer turn srcEo d amt combat cause] hcl
    m.hasDamage = true ∧
    patternCouldMatchMask m
      (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)) = true ∧
    m.hasAttack = false ∧
    m.hasBlock = false ∧
    m.hasBecameBlocked = false ∧
    m.hasRemainedUnblocked = false ∧
    m.hasLifeLoss = false ∧
    m.hasCast = false ∧
    m.hasZoneEnter = false ∧
    m.hasZoneLeave = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 508.1m / CR 508.3a / CR 702.112a: Declaring attackers (`attackersDeclared`) does not set
`hasDamage`, so `patternCouldMatchMask` rejects Renown at attacker declaration time. -/
theorem batchEventMask_ofBatch_attackersDeclared_no_renown (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.attackersDeclared p decls)) cause] hcl
    m.hasDamage = false ∧
    patternCouldMatchMask m
      (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1g–h / CR 702.112a: Declaring blockers (`blockersDeclared`), becoming blocked
(`becameBlocked`), and remaining unblocked (`remainedUnblocked`) do not set `hasDamage`, so
`patternCouldMatchMask` rejects Renown before combat damage is dealt. -/
theorem batchEventMask_ofBatch_declareBlockers_no_renown (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (eo : EventObject) (blks : Array ObjectId)
    (cause : Option EventCause) (hcl : Bool) :
    (BatchEventMask.ofBatch #[GameEvent.blockersDeclared turn p decls cause] hcl).hasDamage = false ∧
    (BatchEventMask.ofBatch #[GameEvent.becameBlocked turn eo blks cause] hcl).hasDamage = false ∧
    (BatchEventMask.ofBatch #[GameEvent.remainedUnblocked turn eo cause] hcl).hasDamage = false :=
  ⟨rfl, rfl, rfl⟩

/-- CR 119.3 / CR 120.3 / CR 702.112a: Non-damage life loss (`LifeEvent.lost`) does not set
`hasDamage`, so `patternCouldMatchMask` rejects Renown on loss of life. -/
theorem batchEventMask_ofBatch_lifeLost_no_renown (turn : Nat) (p : PlayerId)
    (amt : Nat) (isCombat isDmg : Bool) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.life (.lost p amt isCombat isDmg)) cause] hcl
    m.hasDamage = false ∧
    patternCouldMatchMask m
      (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)) = false :=
  ⟨rfl, rfl⟩

/-- CR 603.2g / CR 702.112a: Prevented damage (`DamageEvent.prevented`) does not set
`hasDamage`, so `patternCouldMatchMask` rejects Renown when combat damage is fully prevented. -/
theorem batchEventMask_ofBatch_damagePrevented_no_renown (turn : Nat) (srcEo : EventObject)
    (rec : DamageRecipient) (amt : Nat) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.damage (.prevented srcEo rec amt)) cause] hcl
    m.hasDamage = false ∧
    patternCouldMatchMask m
      (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)) = false :=
  ⟨rfl, rfl⟩

/-- CR 702.112a / CR 603.2: Across ANY batch of events,
`(BatchEventMask.ofBatch batch hcl).hasDamage = true` iff `batch` contains at least one
`.rules (.damage (.dealt pkts))` event. -/
theorem batchEventMask_ofBatch_hasDamage_iff_rn (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasDamage = true ↔
      ∃ e ∈ batch, ∃ pkts, e.change = .rules (.damage (.dealt pkts)) :=
  TriggerCombatShared.batchEventMask_ofBatch_hasDamage_iff batch hcl

private theorem array_singleton_contains_objId_rn (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
  exact eq_comm

/-- CR 702.112a: Evaluating Renown's damage-source predicate `.sameAs .this` in `evalTriggerPred`
checks `src.id == target.id` for both `matchCtx? = none` and `matchCtx? = some mc`. -/
theorem evalTriggerPred_renown_sameAs_this (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_rn src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_rn src.id target.id

/-- CR 702.112a: Evaluating Renown's recipient player filter `PlayerFilter.any` in
`matchTriggerPlayerFilter` checks `g.stillInGame d` (live-player guard, `allowLost = false`)
for both `matchCtx? = none` and `matchCtx? = some mc`. -/
theorem matchTriggerPlayerFilter_renown_any (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (d : PlayerId) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.matchTriggerPlayerFilter src srcCtrl .any d triggerSubject? matchCtx? =
      g.stillInGame d := by
  cases matchCtx? with
  | none =>
    unfold matchTriggerPlayerFilter matchStaticPlayerFilterL5 matchStaticPlayerFilterCore
    rw [EvalExpr.matchesPlayerFilterWith_any]
    rfl
  | some mc =>
    unfold matchTriggerPlayerFilter
    dsimp only
    rw [EvalExpr.matchesPlayerFilterWith_any]
    rfl

/-- CR 702.112a: When `eo.id = some src.id`, `post.findObject? src.id = some src`, and
`src.isOnBattlefield = true`, `resolveTriggerDamageSrc pre post eo` resolves directly to `src`. -/
theorem resolveTriggerDamageSrc_live_on_battlefield_rn (pre : GameSnapshot) (post : Game)
    (eo : EventObject) (src : GameObject) (heo : eo.id = some src.id)
    (hfind : post.findObject? src.id = some src) (hbf : src.isOnBattlefield = true) :
    resolveTriggerDamageSrc pre post eo = src := by
  have hph : src.status.phasedOut = false := by
    unfold GameObject.isOnBattlefield at hbf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbf
    exact hbf.2
  unfold resolveTriggerDamageSrc
  simp [heo, hfind, hbf, hph, Option.filter]

/-- CR 702.112a / CR 113.7a: When `eo` is a full event snapshot with `eo.id = some sid` and `sid`
is no longer present in `post`, `resolveTriggerDamageSrc pre post eo` falls back to
`damageSourceObjectFromLki eo` whose `.id = sid`. -/
theorem resolveTriggerDamageSrc_departed_lki_id_rn (pre : GameSnapshot) (post : Game)
    (eo : EventObject) (sid : ObjectId) (heo : eo.id = some sid)
    (hfull : isFullEventSnapshot eo = true) (hnone : post.findObject? sid = none) :
    (resolveTriggerDamageSrc pre post eo).id = sid := by
  unfold resolveTriggerDamageSrc
  simp [heo, hnone, hfull, damageSourceObjectFromLki, lkiEventObjectAsGameObject]

/-- CR 702.112a / CR 510.2 / CR 603.2c: `matchAtomicPattern` on `renownTrigger n` delegates
directly to `matchDamageAndLifePattern` with `.perPlayerInBatch` grouping. -/
theorem matchAtomicPattern_renown_eq_matchDamageAndLifePattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (n : Nat) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl
        (KeywordAbility.renownTrigger n) (KeywordAbility.renownTrigger n).pattern
        controlLostList matchCtx? =
      matchDamageAndLifePattern pre post batch src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        .unlimited matchCtx? := rfl

private theorem forIn_list_foldl_id_rn {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

private theorem forIn_array_foldl_id_rn {α β : Type} (xs : Array α) (init : β) (f : β → α → β) :
    (forIn xs init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (xs.foldl f init) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact forIn_list_foldl_id_rn xs.toList init f

private abbrev RnMatchedRow := Nat × GameObject × Option GameObject × Option PlayerId × DamagePacket

private def renownPktStep (pre : GameSnapshot) (post : Game) (src : GameObject) (eIdx : Nat)
    (matched : Array RnMatchedRow) (pkt : DamagePacket) : Array RnMatchedRow :=
  if pkt.amount > 0 && pkt.combat then
    let dmgSrc := resolveTriggerDamageSrc pre post pkt.source
    if src.id == dmgSrc.id then
      match pkt.recipient with
      | .player d =>
        if post.stillInGame d then matched.push (eIdx, dmgSrc, none, some d, pkt)
        else matched
      | _ => matched
    else matched
  else matched

private def renownEventStep (pre : GameSnapshot) (post : Game) (src : GameObject) (eIdx : Nat)
    (matched : Array RnMatchedRow) (e : GameEvent) : Array RnMatchedRow :=
  match e.change with
  | .rules (.damage (.dealt pkts)) => pkts.foldl (renownPktStep pre post src eIdx) matched
  | _ => matched

private def renownCollectMatches (pre : GameSnapshot) (post : Game) (batch : Array GameEvent)
    (src : GameObject) : Array RnMatchedRow :=
  (List.range' 0 batch.size 1).foldl (fun matched i =>
    match batch[i]? with
    | some e => renownEventStep pre post src i matched e
    | none => matched) #[]

private def renownGroupStep (matched : Array RnMatchedRow)
    (st : Array PlayerId × Array TriggerMatchPayload) (row : RnMatchedRow) :
    Array PlayerId × Array TriggerMatchPayload :=
  match row.2.2.2.1 with
  | some d =>
    if !st.1.contains d then
      let players' := st.1.push d
      let grp := matched.filter (fun (_, _, _, p?, _) => p? == some d)
      let tot := grp.foldl (fun a (_, _, _, _, pkt) => a + pkt.amount) 0
      let grpIds := grp.foldl (fun acc (_, ds, _, _, _) =>
        if acc.contains ds.id then acc else acc.push ds.id) #[]
      let out' :=
        match grp[0]? with
        | some (eIdx0, ds0, _, _, _) =>
          st.2.push {
            eventIdx := eIdx0, cause := some ds0, causeIds := grpIds,
            causeController := some d,
            lastKnownPower := some (Int.ofNat tot), groupPlayer? := some d,
            matchedDamagePackets := grp.map (·.2.2.2.2) }
        | none => st.2
      (players', out')
    else st
  | none => st

private def renownGroupPerPlayer (matched : Array RnMatchedRow) : Array TriggerMatchPayload :=
  if matched.isEmpty then #[]
  else (matched.foldl (renownGroupStep matched) (#[], #[])).2

private theorem matchDamageAndLifePattern_renown_eq_spec (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) :
    matchDamageAndLifePattern pre post batch src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? =
      renownGroupPerPlayer (renownCollectMatches pre post batch src) := by
  have hpredEq : ∀ (dmgSrc : GameObject),
      post.evalTriggerPred src srcCtrl dmgSrc (.sameAs .this) none matchCtx? =
        (src.id == dmgSrc.id) := fun dmgSrc =>
    evalTriggerPred_renown_sameAs_this post src srcCtrl dmgSrc none matchCtx?
  have hpfEq : ∀ (d : PlayerId),
      (post.stillInGame d && post.matchTriggerPlayerFilter src srcCtrl .any d none matchCtx?) =
        post.stillInGame d := fun d => by
    rw [matchTriggerPlayerFilter_renown_any post src srcCtrl d none matchCtx?]
    exact Bool.and_self _
  have hpktBody : ∀ (eIdx : Nat) (pkts : Array DamagePacket) (acc : Array RnMatchedRow),
      (forIn (m := Id) pkts acc fun pkt matched =>
        if (decide (pkt.amount > 0) && (none : Option Nat).all (· == pkt.amount) &&
            (!true || pkt.combat) && (!false || !pkt.combat)) = true then
          let dmgSrc := resolveTriggerDamageSrc pre post pkt.source
          if ((match ObjectPred.sameAs .this with | .all ps => ps.isEmpty | _ => false) ||
              post.evalTriggerPred src srcCtrl dmgSrc (.sameAs .this) none matchCtx?) = true then
            let recVal :=
              match RecipientFilter.player PlayerFilter.any, pkt.recipient with
              | .any, .player d => (post.stillInGame d, none, some d)
              | .any, .permanent eo | .any, .battle eo =>
                (true, some (findTriggerEventObj post eo), none)
              | .player pf, .player d =>
                (post.stillInGame d && post.matchTriggerPlayerFilter src srcCtrl pf d none matchCtx?, none, some d)
              | .object f, .permanent eo | .object f, .battle eo =>
                let ro := findTriggerEventObj post eo
                (post.evalTriggerPred src srcCtrl ro f.pred none matchCtx?, some ro, none)
              | .playerOrObject pf _, .player d =>
                (post.stillInGame d && post.matchTriggerPlayerFilter src srcCtrl pf d none matchCtx?, none, some d)
              | .playerOrObject _ f, .permanent eo | .playerOrObject _ f, .battle eo =>
                let ro := findTriggerEventObj post eo
                (post.evalTriggerPred src srcCtrl ro f.pred none matchCtx?, some ro, none)
              | .ownerOfSource, .player d =>
                (post.stillInGame d && d == pkt.source.owner, none, some d)
              | _, _ => (false, none, none)
            if (recVal.1 && true && true && true) = true then pure (ForInStep.yield (matched.push (eIdx, dmgSrc, recVal.2.1, recVal.2.2, pkt)))
            else pure (ForInStep.yield matched)
          else pure (ForInStep.yield matched)
        else pure (ForInStep.yield matched)) =
        pure (pkts.foldl (renownPktStep pre post src eIdx) acc) := by
    intro eIdx pkts acc
    rw [← forIn_array_foldl_id_rn pkts acc (renownPktStep pre post src eIdx)]
    congr 1
    funext pkt matched
    simp only [Option.all_none, Bool.and_true, Bool.not_true, Bool.false_or, Bool.not_false,
      hpredEq]
    unfold renownPktStep
    cases h1 : (decide (pkt.amount > 0) && pkt.combat) with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      cases h2 : (src.id == (resolveTriggerDamageSrc pre post pkt.source).id) with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        cases hrec : pkt.recipient with
        | player d =>
          dsimp only
          simp only [hpfEq d]
          cases hlive : post.stillInGame d <;> simp
        | permanent eo => simp
        | battle eo => simp
  have houter :
      (forIn (m := Id) (List.range' 0 batch.size 1) (#[] : Array RnMatchedRow) fun eIdx matched =>
        match batch[eIdx]? with
        | some e =>
          match e.change with
          | .rules (.damage (.dealt pkts)) =>
            do
              let matched ← forIn (m := Id) pkts matched fun pkt matched =>
                if (decide (pkt.amount > 0) && (none : Option Nat).all (· == pkt.amount) &&
                    (!true || pkt.combat) && (!false || !pkt.combat)) = true then
                  let dmgSrc := resolveTriggerDamageSrc pre post pkt.source
                  if ((match ObjectPred.sameAs .this with | .all ps => ps.isEmpty | _ => false) ||
                      post.evalTriggerPred src srcCtrl dmgSrc (.sameAs .this) none matchCtx?) = true then
                    let recVal :=
                      match RecipientFilter.player PlayerFilter.any, pkt.recipient with
                      | .any, .player d => (post.stillInGame d, none, some d)
                      | .any, .permanent eo | .any, .battle eo =>
                        (true, some (findTriggerEventObj post eo), none)
                      | .player pf, .player d =>
                        (post.stillInGame d && post.matchTriggerPlayerFilter src srcCtrl pf d none matchCtx?, none, some d)
                      | .object f, .permanent eo | .object f, .battle eo =>
                        let ro := findTriggerEventObj post eo
                        (post.evalTriggerPred src srcCtrl ro f.pred none matchCtx?, some ro, none)
                      | .playerOrObject pf _, .player d =>
                        (post.stillInGame d && post.matchTriggerPlayerFilter src srcCtrl pf d none matchCtx?, none, some d)
                      | .playerOrObject _ f, .permanent eo | .playerOrObject _ f, .battle eo =>
                        let ro := findTriggerEventObj post eo
                        (post.evalTriggerPred src srcCtrl ro f.pred none matchCtx?, some ro, none)
                      | .ownerOfSource, .player d =>
                        (post.stillInGame d && d == pkt.source.owner, none, some d)
                      | _, _ => (false, none, none)
                    if (recVal.1 && true && true && true) = true then pure (ForInStep.yield (matched.push (eIdx, dmgSrc, recVal.2.1, recVal.2.2, pkt)))
                    else pure (ForInStep.yield matched)
                  else pure (ForInStep.yield matched)
                else pure (ForInStep.yield matched)
              pure (ForInStep.yield matched)
          | _ => pure (ForInStep.yield matched)
        | _ => pure (ForInStep.yield matched)) =
        pure (renownCollectMatches pre post batch src) := by
    unfold renownCollectMatches
    rw [← forIn_list_foldl_id_rn]
    congr 1
    funext eIdx matched
    cases hbe : batch[eIdx]? with
    | none => rfl
    | some e =>
      dsimp only [renownEventStep]
      cases hch : e.change with
      | rules r =>
        cases r with
        | damage d =>
          cases d with
          | dealt pkts =>
            dsimp only
            rw [hpktBody eIdx pkts matched]
            rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
  have hnoRo : ∀ row ∈ renownCollectMatches pre post batch src, row.2.2.1 = none := by
    have hpkt : ∀ eIdx (pkts : Array DamagePacket) (acc : Array RnMatchedRow),
        (∀ r ∈ acc, r.2.2.1 = none) →
        ∀ r ∈ pkts.foldl (renownPktStep pre post src eIdx) acc, r.2.2.1 = none := by
      intro eIdx pkts acc hacc
      rw [← Array.foldl_toList]
      induction pkts.toList generalizing acc with
      | nil => exact hacc
      | cons pkt rest ih =>
        apply ih
        intro r hr
        unfold renownPktStep at hr
        cases h1 : (decide (pkt.amount > 0) && pkt.combat) with
        | false =>
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at hr
          exact hacc r hr
        | true =>
          simp only [h1, ↓reduceIte] at hr
          cases h2 : (src.id == (resolveTriggerDamageSrc pre post pkt.source).id) with
          | false =>
            simp only [h2, Bool.false_eq_true, ↓reduceIte] at hr
            exact hacc r hr
          | true =>
            simp only [h2, ↓reduceIte] at hr
            cases hrec : pkt.recipient with
            | player d =>
              simp only [hrec] at hr
              cases h3 : post.stillInGame d with
              | false =>
                simp only [h3, Bool.false_eq_true, ↓reduceIte] at hr
                exact hacc r hr
              | true =>
                simp only [h3, ↓reduceIte] at hr
                rcases Array.mem_push.mp hr with hr | rfl
                · exact hacc r hr
                · rfl
            | permanent _ =>
              simp only [hrec] at hr
              exact hacc r hr
            | battle _ =>
              simp only [hrec] at hr
              exact hacc r hr
    unfold renownCollectMatches
    suffices ∀ (idxs : List Nat) (acc : Array RnMatchedRow),
        (∀ r ∈ acc, r.2.2.1 = none) →
        ∀ r ∈ idxs.foldl (fun matched i =>
          match batch[i]? with
          | some e => renownEventStep pre post src i matched e
          | none => matched) acc, r.2.2.1 = none by
      exact this (List.range' 0 batch.size 1) #[] (fun _ h => nomatch h)
    intro idxs
    induction idxs with
    | nil => intro acc hacc; exact hacc
    | cons i rest ih =>
      intro acc hacc
      apply ih
      dsimp only
      cases batch[i]? with
      | none => exact hacc
      | some e =>
        unfold renownEventStep
        dsimp only
        cases e.change with
        | rules r =>
          cases r with
          | damage d =>
            cases d with
            | dealt pkts => exact hpkt i pkts acc hacc
            | _ => exact hacc
          | _ => exact hacc
        | _ => exact hacc
  have hgroup : ∀ (matched : Array RnMatchedRow),
      (∀ row ∈ matched, row.2.2.1 = none) →
      (forIn (m := Id) matched ((#[] : Array PlayerId), (#[] : Array ObjectId), (#[] : Array TriggerMatchPayload))
        fun row st =>
          match row.2.2.2.1, row.2.2.1 with
          | some d, _ =>
            if (!st.1.contains d) = true then
              let players := st.1.push d
              let grp := matched.filter (fun (_, _, _, p?, _) => p? == some d)
              let tot := grp.foldl (fun a (_, _, _, _, pkt) => a + pkt.amount) 0
              if (none : Option Nat).all (· ≤ tot) = true then
                let grpIds := grp.foldl (fun acc (_, ds, _, _, _) =>
                  if acc.contains ds.id then acc else acc.push ds.id) #[]
                match grp[0]? with
                | some (eIdx0, ds0, _, _, _) =>
                  pure (ForInStep.yield (players, st.2.1, st.2.2.push {
                    eventIdx := eIdx0, cause := some ds0, causeIds := grpIds,
                    causeController := some d,
                    lastKnownPower := some (Int.ofNat tot), groupPlayer? := some d,
                    matchedDamagePackets := grp.map (·.2.2.2.2) }))
                | _ => pure (ForInStep.yield (players, st.2.1, st.2.2))
              else pure (ForInStep.yield (players, st.2.1, st.2.2))
            else pure (ForInStep.yield (st.1, st.2.1, st.2.2))
          | none, some ro =>
            if (!st.2.1.contains ro.id) = true then
              let permRecs := st.2.1.push ro.id
              let grp := matched.filter (fun (_, _, r?, p?, _) => p?.isNone && r?.any (·.id == ro.id))
              let tot := grp.foldl (fun a (_, _, _, _, pkt) => a + pkt.amount) 0
              if (none : Option Nat).all (· ≤ tot) = true then
                let grpIds := grp.foldl (fun acc (_, ds, _, _, _) =>
                  if acc.contains ds.id then acc else acc.push ds.id) #[]
                match grp[0]? with
                | some (eIdx0, ds0, _, _, _) =>
                  pure (ForInStep.yield (st.1, permRecs, st.2.2.push {
                    eventIdx := eIdx0, cause := some ds0, causeIds := grpIds,
                    causeController := ro.status.protector.orElse (fun _ => post.controllerOf ro),
                    lastKnownPower := some (Int.ofNat tot), groupSourceId? := some ro.id,
                    matchedDamagePackets := grp.map (·.2.2.2.2) }))
                | _ => pure (ForInStep.yield (st.1, permRecs, st.2.2))
              else pure (ForInStep.yield (st.1, permRecs, st.2.2))
            else pure (ForInStep.yield (st.1, st.2.1, st.2.2))
          | none, none => pure (ForInStep.yield (st.1, st.2.1, st.2.2))) =
        pure (let r := matched.foldl (renownGroupStep matched) (#[], #[]); (r.1, #[], r.2)) := by
    intro matched hmr
    rw [← Array.forIn_toList, ← Array.foldl_toList]
    suffices ∀ (xs : List RnMatchedRow) (st2 : Array PlayerId × Array TriggerMatchPayload),
        (∀ row ∈ xs, row.2.2.1 = none) →
        (forIn (m := Id) xs (st2.1, (#[] : Array ObjectId), st2.2)
          fun row st =>
            match row.2.2.2.1, row.2.2.1 with
            | some d, _ =>
              if (!st.1.contains d) = true then
                let players := st.1.push d
                let grp := matched.filter (fun (_, _, _, p?, _) => p? == some d)
                let tot := grp.foldl (fun a (_, _, _, _, pkt) => a + pkt.amount) 0
                if (none : Option Nat).all (· ≤ tot) = true then
                  let grpIds := grp.foldl (fun acc (_, ds, _, _, _) =>
                    if acc.contains ds.id then acc else acc.push ds.id) #[]
                  match grp[0]? with
                  | some (eIdx0, ds0, _, _, _) =>
                    pure (ForInStep.yield (players, st.2.1, st.2.2.push {
                      eventIdx := eIdx0, cause := some ds0, causeIds := grpIds,
                      causeController := some d,
                      lastKnownPower := some (Int.ofNat tot), groupPlayer? := some d,
                      matchedDamagePackets := grp.map (·.2.2.2.2) }))
                  | _ => pure (ForInStep.yield (players, st.2.1, st.2.2))
                else pure (ForInStep.yield (players, st.2.1, st.2.2))
              else pure (ForInStep.yield (st.1, st.2.1, st.2.2))
            | none, some ro =>
              if (!st.2.1.contains ro.id) = true then
                let permRecs := st.2.1.push ro.id
                let grp := matched.filter (fun (_, _, r?, p?, _) => p?.isNone && r?.any (·.id == ro.id))
                let tot := grp.foldl (fun a (_, _, _, _, pkt) => a + pkt.amount) 0
                if (none : Option Nat).all (· ≤ tot) = true then
                  let grpIds := grp.foldl (fun acc (_, ds, _, _, _) =>
                    if acc.contains ds.id then acc else acc.push ds.id) #[]
                  match grp[0]? with
                  | some (eIdx0, ds0, _, _, _) =>
                    pure (ForInStep.yield (st.1, permRecs, st.2.2.push {
                      eventIdx := eIdx0, cause := some ds0, causeIds := grpIds,
                      causeController := ro.status.protector.orElse (fun _ => post.controllerOf ro),
                      lastKnownPower := some (Int.ofNat tot), groupSourceId? := some ro.id,
                      matchedDamagePackets := grp.map (·.2.2.2.2) }))
                  | _ => pure (ForInStep.yield (st.1, permRecs, st.2.2))
                else pure (ForInStep.yield (st.1, permRecs, st.2.2))
              else pure (ForInStep.yield (st.1, st.2.1, st.2.2))
            | none, none => pure (ForInStep.yield (st.1, st.2.1, st.2.2))) =
          pure (let r := xs.foldl (renownGroupStep matched) st2; (r.1, #[], r.2)) by
      exact this matched.toList (#[], #[]) (fun row hr => hmr row (Array.mem_toList_iff.mp hr))
    intro xs
    induction xs with
    | nil => intro st2 _; rfl
    | cons row rest ih =>
      intro st2 hxs
      have hrow : row.2.2.1 = none := hxs row (List.mem_cons_self ..)
      have hrest : ∀ r ∈ rest, r.2.2.1 = none := fun r hr => hxs r (List.mem_cons_of_mem row hr)
      simp only [List.forIn_cons, List.foldl_cons]
      have hstep :
          (match row.2.2.2.1, row.2.2.1 with
            | some d, _ =>
              if (!st2.1.contains d) = true then
                let players := st2.1.push d
                let grp := matched.filter (fun (_, _, _, p?, _) => p? == some d)
                let tot := grp.foldl (fun a (_, _, _, _, pkt) => a + pkt.amount) 0
                if (none : Option Nat).all (· ≤ tot) = true then
                  let grpIds := grp.foldl (fun acc (_, ds, _, _, _) =>
                    if acc.contains ds.id then acc else acc.push ds.id) #[]
                  match grp[0]? with
                  | some (eIdx0, ds0, _, _, _) =>
                    pure (ForInStep.yield (players, (#[] : Array ObjectId), st2.2.push {
                      eventIdx := eIdx0, cause := some ds0, causeIds := grpIds,
                      causeController := some d,
                      lastKnownPower := some (Int.ofNat tot), groupPlayer? := some d,
                      matchedDamagePackets := grp.map (·.2.2.2.2) }))
                  | _ => pure (ForInStep.yield (players, #[], st2.2))
                else pure (ForInStep.yield (players, #[], st2.2))
              else pure (ForInStep.yield (st2.1, #[], st2.2))
            | none, some ro =>
              if (!(#[] : Array ObjectId).contains ro.id) = true then
                let permRecs := (#[] : Array ObjectId).push ro.id
                let grp := matched.filter (fun (_, _, r?, p?, _) => p?.isNone && r?.any (·.id == ro.id))
                let tot := grp.foldl (fun a (_, _, _, _, pkt) => a + pkt.amount) 0
                if (none : Option Nat).all (· ≤ tot) = true then
                  let grpIds := grp.foldl (fun acc (_, ds, _, _, _) =>
                    if acc.contains ds.id then acc else acc.push ds.id) #[]
                  match grp[0]? with
                  | some (eIdx0, ds0, _, _, _) =>
                    pure (ForInStep.yield (st2.1, permRecs, st2.2.push {
                      eventIdx := eIdx0, cause := some ds0, causeIds := grpIds,
                      causeController := ro.status.protector.orElse (fun _ => post.controllerOf ro),
                      lastKnownPower := some (Int.ofNat tot), groupSourceId? := some ro.id,
                      matchedDamagePackets := grp.map (·.2.2.2.2) }))
                  | _ => pure (ForInStep.yield (st2.1, permRecs, st2.2))
                else pure (ForInStep.yield (st2.1, permRecs, st2.2))
              else pure (ForInStep.yield (st2.1, #[], st2.2))
            | none, none => pure (ForInStep.yield (st2.1, #[], st2.2)) :
            Id (ForInStep (Array PlayerId × Array ObjectId × Array TriggerMatchPayload))) =
          pure (ForInStep.yield (let r := renownGroupStep matched st2 row; (r.1, #[], r.2))) := by
        unfold renownGroupStep
        rw [hrow]
        cases row.2.2.2.1 with
        | none => rfl
        | some d =>
          dsimp only
          by_cases hcont : st2.1.contains d = true
          · simp only [hcont, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          · simp only [hcont, Bool.not_false, ↓reduceIte, Option.all_none]
            cases h0 : (matched.filter (fun (_, _, _, p?, _) => p? == some d))[0]? with
            | none => rfl
            | some x =>
              rcases x with ⟨eIdx0, ds0, a, b, c⟩
              rfl
      change Bind.bind _ _ = _
      rw [hstep]
      exact ih (renownGroupStep matched st2 row) hrest
  unfold matchDamageAndLifePattern
  simp only [Bool.false_and, Bool.false_eq_true, Bool.not_false, Bool.true_or, ↓reduceIte]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrange0 : List.range' [:batch.size].start [:batch.size].size [:batch.size].step =
      List.range' 0 batch.size 1 := by
    simp [Std.Legacy.Range.size]
  rw [hrange0]
  have hbind : ∀ {α β : Type} (m : Id α) (a : α) (k : α → Id β),
      m = pure a → (Bind.bind m k).run = (k a).run := fun _ _ _ hm => by
    rw [hm]; rfl
  refine (hbind _ _ _ houter).trans ?_
  unfold renownGroupPerPlayer
  cases hemp : (renownCollectMatches pre post batch src).isEmpty with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hbind _ _ _ (hgroup _ hnoRo)

private theorem renownCollectMatches_singleton_damagedPlayer (pre : GameSnapshot) (post : Game)
    (src : GameObject) (turn : Nat) (eo : EventObject) (d : PlayerId) (amt : Nat)
    (combat : Bool) (cause : EventCause) :
    renownCollectMatches pre post #[GameEvent.damagedPlayer turn eo d amt combat cause] src =
      let dmgSrc := resolveTriggerDamageSrc pre post eo
      if amt > 0 && combat && (src.id == dmgSrc.id) && post.stillInGame d then
        #[(0, dmgSrc, none, some d,
          { source := eo, recipient := .player d, amount := amt, combat := combat })]
      else #[] := by
  unfold renownCollectMatches renownEventStep renownPktStep
  have hrange : List.range' 0 (#[GameEvent.damagedPlayer turn eo d amt combat cause]).size 1 = [0] := rfl
  rw [hrange]
  simp only [List.foldl_cons, List.foldl_nil]
  have hget : (#[GameEvent.damagedPlayer turn eo d amt combat cause] : Array GameEvent)[0]? =
      some (GameEvent.damagedPlayer turn eo d amt combat cause) := rfl
  rw [hget]
  simp only [GameEvent.damagedPlayer, GameEvent.change]
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil]
  cases h1 : (decide (amt > 0) && combat) with
  | false => simp
  | true =>
    cases h2 : (src.id == (resolveTriggerDamageSrc pre post eo).id) with
    | false => simp
    | true =>
      cases h3 : post.stillInGame d <;> simp

/-- CR 702.112a / CR 603.2: When `src` deals ANY positive amount (`amt > 0`) of combat damage
(`combat = true`) to a living player `d`, `matchDamageAndLifePattern` for Renown produces exactly
one trigger payload with `causeController = some d` and `groupPlayer? = some d`. -/
theorem matchDamageAndLifePattern_renown_singleton_combat_hit (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject) (d : PlayerId)
    (amt : Nat) (cause : EventCause) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx)
    (hamt : amt > 0)
    (hsrc : (resolveTriggerDamageSrc pre post eo).id = src.id)
    (hlive : post.stillInGame d = true) :
    matchDamageAndLifePattern pre post #[GameEvent.damagedPlayer turn eo d amt true cause]
        src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? =
      #[{ eventIdx := 0
          cause := some (resolveTriggerDamageSrc pre post eo)
          causeIds := #[(resolveTriggerDamageSrc pre post eo).id]
          causeController := some d
          lastKnownPower := some (Int.ofNat amt)
          groupPlayer? := some d
          matchedDamagePackets := #[{ source := eo, recipient := .player d, amount := amt, combat := true }] }] := by
  rw [matchDamageAndLifePattern_renown_eq_spec, renownCollectMatches_singleton_damagedPlayer]
  have hcond : (decide (amt > 0) && true &&
      (src.id == (resolveTriggerDamageSrc pre post eo).id) && post.stillInGame d) = true := by
    simp [hamt, hsrc, hlive]
  dsimp only
  rw [hcond]
  simp only [↓reduceIte]
  unfold renownGroupPerPlayer
  have hemp : (#[(0, resolveTriggerDamageSrc pre post eo, (none : Option GameObject), some d,
      ({ source := eo, recipient := .player d, amount := amt, combat := true } : DamagePacket))]).isEmpty = false := rfl
  rw [hemp]
  simp only [Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil]
  unfold renownGroupStep
  simp

/-- CR 120.8 / CR 702.112a: Zero-amount combat damage (`amt = 0`) does NOT trigger Renown. -/
theorem matchDamageAndLifePattern_renown_zero_damage_empty (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject) (d : PlayerId)
    (cause : EventCause) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) :
    matchDamageAndLifePattern pre post #[GameEvent.damagedPlayer turn eo d 0 true cause]
        src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  rw [matchDamageAndLifePattern_renown_eq_spec, renownCollectMatches_singleton_damagedPlayer]
  rfl

/-- CR 702.112a: Noncombat damage (`combat = false`) dealt by `src` to a player does NOT trigger
Renown. -/
theorem matchDamageAndLifePattern_renown_noncombat_empty (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject) (d : PlayerId)
    (amt : Nat) (cause : EventCause) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) :
    matchDamageAndLifePattern pre post #[GameEvent.damagedPlayer turn eo d amt false cause]
        src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  rw [matchDamageAndLifePattern_renown_eq_spec, renownCollectMatches_singleton_damagedPlayer]
  simp [renownGroupPerPlayer]

/-- CR 702.112a: Under the live-player filter (`allowLost = false`), combat damage to a player no
longer in the game (`post.stillInGame d = false`) does NOT trigger Renown. -/
theorem matchDamageAndLifePattern_renown_departed_player_empty (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject) (d : PlayerId)
    (amt : Nat) (cause : EventCause) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx)
    (hdead : post.stillInGame d = false) :
    matchDamageAndLifePattern pre post #[GameEvent.damagedPlayer turn eo d amt true cause]
        src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  rw [matchDamageAndLifePattern_renown_eq_spec, renownCollectMatches_singleton_damagedPlayer]
  simp [hdead, renownGroupPerPlayer]

/-- CR 702.112a: Combat damage dealt by a DIFFERENT creature (`dmgSrc.id ≠ src.id`) does NOT
trigger `src`'s Renown. -/
theorem matchDamageAndLifePattern_renown_other_source_empty (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject) (d : PlayerId)
    (amt : Nat) (cause : EventCause) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx)
    (hne : (resolveTriggerDamageSrc pre post eo).id ≠ src.id) :
    matchDamageAndLifePattern pre post #[GameEvent.damagedPlayer turn eo d amt true cause]
        src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  have hbeq : (src.id == (resolveTriggerDamageSrc pre post eo).id) = false :=
    beq_false_of_ne (Ne.symm hne)
  rw [matchDamageAndLifePattern_renown_eq_spec, renownCollectMatches_singleton_damagedPlayer]
  simp [hbeq, renownGroupPerPlayer]

/-- CR 702.112a: Combat damage dealt to a permanent (a blocking creature or attacked planeswalker)
does NOT trigger Renown. -/
theorem matchDamageAndLifePattern_renown_permanent_recipient_empty (pre : GameSnapshot)
    (post : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (srcEo permEo : EventObject)
    (amt : Nat) (combat : Bool) (cause : EventCause) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx) :
    matchDamageAndLifePattern pre post #[GameEvent.damaged turn srcEo permEo amt combat cause]
        src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  rw [matchDamageAndLifePattern_renown_eq_spec]
  unfold renownCollectMatches renownEventStep renownPktStep
  have hrange : List.range' 0 (#[GameEvent.damaged turn srcEo permEo amt combat cause]).size 1 = [0] := rfl
  rw [hrange]
  simp only [List.foldl_cons, List.foldl_nil]
  have hget : (#[GameEvent.damaged turn srcEo permEo amt combat cause] : Array GameEvent)[0]? =
      some (GameEvent.damaged turn srcEo permEo amt combat cause) := rfl
  rw [hget]
  simp only [GameEvent.damaged, GameEvent.change]
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil]
  cases h1 : (decide (amt > 0) && combat) <;>
    cases h2 : (src.id == (resolveTriggerDamageSrc pre post srcEo).id) <;>
    simp [renownGroupPerPlayer]

/-- CR 702.112a: Combat damage dealt to a battle (`.battle eo`) does NOT trigger Renown. -/
theorem matchDamageAndLifePattern_renown_battle_recipient_empty (pre : GameSnapshot)
    (post : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (srcEo battleEo : EventObject)
    (amt : Nat) (combat : Bool) (cause : EventCause) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx) :
    let ev := GameEvent.rules turn
      (.damage (.dealt #[{ source := srcEo, recipient := .battle battleEo, amount := amt, combat }]))
      cause
    matchDamageAndLifePattern pre post #[ev] src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  intro ev
  rw [matchDamageAndLifePattern_renown_eq_spec]
  unfold renownCollectMatches renownEventStep renownPktStep
  have hrange : List.range' 0 (#[ev]).size 1 = [0] := rfl
  rw [hrange]
  simp only [List.foldl_cons, List.foldl_nil]
  have hget : (#[ev] : Array GameEvent)[0]? = some ev := rfl
  rw [hget]
  dsimp only [ev, GameEvent.change]
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil]
  cases h1 : (decide (amt > 0) && combat) <;>
    cases h2 : (src.id == (resolveTriggerDamageSrc pre post srcEo).id) <;>
    simp [renownGroupPerPlayer]

/-- CR 702.112a: Any non-`DamageEvent.dealt` event (such as `DamageEvent.prevented`, `LifeEvent.lost`,
or combat declarations) produces `#[]` for Renown. -/
theorem matchDamageAndLifePattern_renown_nonDamage_empty (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (ev : GameEvent) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx)
    (hnot : ∀ pkts, ev.change ≠ .rules (.damage (.dealt pkts))) :
    matchDamageAndLifePattern pre post #[ev] src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  rw [matchDamageAndLifePattern_renown_eq_spec]
  have hemp : renownCollectMatches pre post #[ev] src = #[] := by
    unfold renownCollectMatches renownEventStep
    have hrange : List.range' 0 (#[ev]).size 1 = [0] := rfl
    rw [hrange]
    simp only [List.foldl_cons, List.foldl_nil]
    have hget : (#[ev] : Array GameEvent)[0]? = some ev := rfl
    rw [hget]
    dsimp only
    cases hch : ev.change with
    | engine _ => rfl
    | rules r =>
      cases r with
      | damage dg =>
        cases dg with
        | dealt pkts => exact absurd hch (hnot pkts)
        | _ => rfl
      | _ => rfl
  rw [hemp]
  rfl

/-- CR 510.2 / CR 603.2c / CR 702.112a: Multiple simultaneous combat-damage packets from `src` to
the SAME living player `d` in one batch coalesce under `.perPlayerInBatch` into a SINGLE trigger
payload for `d`. -/
theorem matchDamageAndLifePattern_renown_two_packets_same_player_coalesce (pre : GameSnapshot)
    (post : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo1 eo2 : EventObject)
    (d : PlayerId) (a1 a2 : Nat) (cause : EventCause) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx)
    (ha1 : a1 > 0) (ha2 : a2 > 0)
    (hsrc1 : (resolveTriggerDamageSrc pre post eo1).id = src.id)
    (hsrc2 : (resolveTriggerDamageSrc pre post eo2).id = src.id)
    (hlive : post.stillInGame d = true) :
    let ev := GameEvent.rules turn
      (.damage (.dealt #[
        { source := eo1, recipient := .player d, amount := a1, combat := true },
        { source := eo2, recipient := .player d, amount := a2, combat := true }])) cause
    (matchDamageAndLifePattern pre post #[ev] src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx?).size = 1 := by
  intro ev
  rw [matchDamageAndLifePattern_renown_eq_spec]
  let p1 : DamagePacket := { source := eo1, recipient := .player d, amount := a1, combat := true }
  let p2 : DamagePacket := { source := eo2, recipient := .player d, amount := a2, combat := true }
  have hcol : renownCollectMatches pre post #[ev] src =
      #[(0, resolveTriggerDamageSrc pre post eo1, none, some d, p1),
        (0, resolveTriggerDamageSrc pre post eo2, none, some d, p2)] := by
    unfold renownCollectMatches renownEventStep renownPktStep
    have hrange : List.range' 0 (#[ev]).size 1 = [0] := rfl
    rw [hrange]
    simp only [List.foldl_cons, List.foldl_nil]
    have hget : (#[ev] : Array GameEvent)[0]? = some ev := rfl
    rw [hget]
    dsimp only [ev, GameEvent.change]
    rw [← Array.foldl_toList]
    simp [p1, p2, ha1, ha2, hsrc1, hsrc2, hlive]
  rw [hcol]
  unfold renownGroupPerPlayer
  let r1 : RnMatchedRow := (0, resolveTriggerDamageSrc pre post eo1, none, some d, p1)
  let r2 : RnMatchedRow := (0, resolveTriggerDamageSrc pre post eo2, none, some d, p2)
  have hemp : (#[r1, r2]).isEmpty = false := rfl
  rw [hemp]
  simp only [Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil]
  unfold renownGroupStep
  simp

/-- CR 702.112a / CR 603.2c: When `src` simultaneously deals combat damage to two DISTINCT living
players `d1 ≠ d2` in one batch, `matchDamageAndLifePattern` emits one trigger payload per player
(`size = 2`, first for `d1`, second for `d2`). -/
theorem matchDamageAndLifePattern_renown_two_players_distinct (pre : GameSnapshot)
    (post : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo1 eo2 : EventObject)
    (d1 d2 : PlayerId) (a1 a2 : Nat) (cause : EventCause) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx)
    (ha1 : a1 > 0) (ha2 : a2 > 0)
    (hsrc1 : (resolveTriggerDamageSrc pre post eo1).id = src.id)
    (hsrc2 : (resolveTriggerDamageSrc pre post eo2).id = src.id)
    (hlive1 : post.stillInGame d1 = true) (hlive2 : post.stillInGame d2 = true)
    (hne : d1 ≠ d2) :
    let ev := GameEvent.rules turn
      (.damage (.dealt #[
        { source := eo1, recipient := .player d1, amount := a1, combat := true },
        { source := eo2, recipient := .player d2, amount := a2, combat := true }])) cause
    let res := matchDamageAndLifePattern pre post #[ev] src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx?
    res.size = 2 ∧
    (res[0]?.bind (·.causeController)) = some d1 ∧
    (res[1]?.bind (·.causeController)) = some d2 := by
  intro ev res
  dsimp only [res]
  rw [matchDamageAndLifePattern_renown_eq_spec]
  let p1 : DamagePacket := { source := eo1, recipient := .player d1, amount := a1, combat := true }
  let p2 : DamagePacket := { source := eo2, recipient := .player d2, amount := a2, combat := true }
  have hcol : renownCollectMatches pre post #[ev] src =
      #[(0, resolveTriggerDamageSrc pre post eo1, none, some d1, p1),
        (0, resolveTriggerDamageSrc pre post eo2, none, some d2, p2)] := by
    unfold renownCollectMatches renownEventStep renownPktStep
    have hrange : List.range' 0 (#[ev]).size 1 = [0] := rfl
    rw [hrange]
    simp only [List.foldl_cons, List.foldl_nil]
    have hget : (#[ev] : Array GameEvent)[0]? = some ev := rfl
    rw [hget]
    dsimp only [ev, GameEvent.change]
    rw [← Array.foldl_toList]
    simp [p1, p2, ha1, ha2, hsrc1, hsrc2, hlive1, hlive2]
  rw [hcol]
  unfold renownGroupPerPlayer
  let r1 : RnMatchedRow := (0, resolveTriggerDamageSrc pre post eo1, none, some d1, p1)
  let r2 : RnMatchedRow := (0, resolveTriggerDamageSrc pre post eo2, none, some d2, p2)
  have hemp : (#[r1, r2]).isEmpty = false := rfl
  rw [hemp]
  simp only [Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil]
  unfold renownGroupStep
  simp [hne, Ne.symm hne]

private theorem mem_renownPktStep_sound (pre : GameSnapshot) (post : Game) (src : GameObject)
    (eIdx : Nat) (pkts : Array DamagePacket) (init : Array RnMatchedRow) (row : RnMatchedRow)
    (hmem : row ∈ pkts.foldl (renownPktStep pre post src eIdx) init) :
    row ∈ init ∨
      ∃ pkt ∈ pkts,
        pkt.amount > 0 ∧ pkt.combat = true ∧
        (resolveTriggerDamageSrc pre post pkt.source).id = src.id ∧
        ∃ d, pkt.recipient = .player d ∧ post.stillInGame d = true ∧
          row.2.2.2.1 = some d := by
  rw [← Array.foldl_toList] at hmem
  suffices ∀ (xs : List DamagePacket) (acc : Array RnMatchedRow),
      row ∈ xs.foldl (renownPktStep pre post src eIdx) acc →
        row ∈ acc ∨
          ∃ pkt ∈ xs,
            pkt.amount > 0 ∧ pkt.combat = true ∧
            (resolveTriggerDamageSrc pre post pkt.source).id = src.id ∧
            ∃ d, pkt.recipient = .player d ∧ post.stillInGame d = true ∧
              row.2.2.2.1 = some d by
    rcases this pkts.toList init hmem with h | ⟨pkt, hpkt, hrest⟩
    · exact Or.inl h
    · exact Or.inr ⟨pkt, Array.mem_toList_iff.mp hpkt, hrest⟩
  intro xs
  induction xs with
  | nil => intro acc h; exact Or.inl h
  | cons pkt rest ih =>
    intro acc h
    simp only [List.foldl_cons] at h
    rcases ih _ h with hstep | ⟨q, hq, hrest⟩
    · unfold renownPktStep at hstep
      by_cases h1 : (decide (pkt.amount > 0) && pkt.combat) = true
      · simp only [h1, ↓reduceIte] at hstep
        have ⟨hamt, hcmb⟩ : pkt.amount > 0 ∧ pkt.combat = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
        by_cases h2 : (src.id == (resolveTriggerDamageSrc pre post pkt.source).id) = true
        · simp only [h2, ↓reduceIte] at hstep
          have hsid : (resolveTriggerDamageSrc pre post pkt.source).id = src.id :=
            (beq_iff_eq.mp h2).symm
          cases hrec : pkt.recipient with
          | player d =>
            rw [hrec] at hstep
            by_cases hlive : post.stillInGame d = true
            · simp only [hlive, ↓reduceIte] at hstep
              rcases Array.mem_push.mp hstep with hold | hnew
              · exact Or.inl hold
              · exact Or.inr ⟨pkt, List.mem_cons_self, hamt, hcmb, hsid, d, hrec, hlive, by rw [hnew]⟩
            · simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hstep
              exact Or.inl hstep
          | permanent _ => rw [hrec] at hstep; exact Or.inl hstep
          | battle _ => rw [hrec] at hstep; exact Or.inl hstep
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hstep
          exact Or.inl hstep
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hstep
        exact Or.inl hstep
    · exact Or.inr ⟨q, List.mem_cons_of_mem pkt hq, hrest⟩

private theorem mem_renownCollectMatches_sound (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (src : GameObject) (row : RnMatchedRow)
    (hmem : row ∈ renownCollectMatches pre post batch src) :
    ∃ e ∈ batch, ∃ pkts, e.change = .rules (.damage (.dealt pkts)) ∧
      ∃ pkt ∈ pkts,
        pkt.amount > 0 ∧ pkt.combat = true ∧
        (resolveTriggerDamageSrc pre post pkt.source).id = src.id ∧
        ∃ d, pkt.recipient = .player d ∧ post.stillInGame d = true ∧
          row.2.2.2.1 = some d := by
  unfold renownCollectMatches at hmem
  suffices ∀ (idxs : List Nat) (acc : Array RnMatchedRow),
      row ∈ idxs.foldl (fun matched i =>
        match batch[i]? with
        | some e => renownEventStep pre post src i matched e
        | none => matched) acc →
        row ∈ acc ∨
          ∃ e ∈ batch, ∃ pkts, e.change = .rules (.damage (.dealt pkts)) ∧
            ∃ pkt ∈ pkts,
              pkt.amount > 0 ∧ pkt.combat = true ∧
              (resolveTriggerDamageSrc pre post pkt.source).id = src.id ∧
              ∃ d, pkt.recipient = .player d ∧ post.stillInGame d = true ∧
                row.2.2.2.1 = some d by
    rcases this (List.range' 0 batch.size 1) #[] hmem with h | hfound
    · simp at h
    · exact hfound
  intro idxs
  induction idxs with
  | nil => intro acc h; exact Or.inl h
  | cons i rest ih =>
    intro acc h
    simp only [List.foldl_cons] at h
    rcases ih _ h with hstep | hfound
    · cases hget : batch[i]? with
      | none => rw [hget] at hstep; exact Or.inl hstep
      | some e =>
        rw [hget] at hstep
        dsimp only at hstep
        have heMem : e ∈ batch := by
          have hlt : i < batch.size := by
            by_cases hlt : i < batch.size
            · exact hlt
            · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hget
              cases hget
          rw [Array.getElem?_eq_getElem hlt] at hget
          cases Option.some.inj hget
          exact Array.getElem_mem hlt
        unfold renownEventStep at hstep
        cases hch : e.change with
        | engine _ => rw [hch] at hstep; exact Or.inl hstep
        | rules r =>
          cases r with
          | damage dg =>
            cases dg with
            | dealt pkts =>
              rw [hch] at hstep
              dsimp only at hstep
              rcases mem_renownPktStep_sound pre post src i pkts acc row hstep with hacc | ⟨pkt, hpkt, hamt, hcmb, hsid, d, hrec, hlive, hrow⟩
              · exact Or.inl hacc
              · refine Or.inr ⟨e, heMem, pkts, hch, pkt, hpkt, hamt, hcmb, hsid, d, hrec, hlive, ?_⟩
                rw [hrow]
            | _ => rw [hch] at hstep; exact Or.inl hstep
          | _ => rw [hch] at hstep; exact Or.inl hstep
    · exact Or.inr hfound

/-- CR 702.112a / CR 120.8 / CR 510.2 / CR 603.2c: Soundness across ANY batch: every
`TriggerMatchPayload` produced by `matchDamageAndLifePattern` for Renown carries a living player
`d` (`causeController = some d`, `groupPlayer? = some d`, `post.stillInGame d = true`) who was
dealt positive combat damage (`pkt.amount > 0`, `pkt.combat = true`) by `src` in `batch`. -/
theorem matchDamageAndLifePattern_renown_sound (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx)
    (hit : TriggerMatchPayload)
    (hmem : hit ∈ matchDamageAndLifePattern pre post batch src srcCtrl .perPlayerInBatch
      (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)) limit matchCtx?) :
    ∃ d, hit.causeController = some d ∧ hit.groupPlayer? = some d ∧ post.stillInGame d = true ∧
      ∃ e ∈ batch, ∃ pkts, e.change = .rules (.damage (.dealt pkts)) ∧
        ∃ pkt ∈ pkts,
          pkt.amount > 0 ∧ pkt.combat = true ∧
          (resolveTriggerDamageSrc pre post pkt.source).id = src.id ∧
          pkt.recipient = .player d := by
  rw [matchDamageAndLifePattern_renown_eq_spec] at hmem
  unfold renownGroupPerPlayer at hmem
  let matched := renownCollectMatches pre post batch src
  change hit ∈ (if matched.isEmpty then #[] else (matched.foldl (renownGroupStep matched) (#[], #[])).2) at hmem
  by_cases hemp : matched.isEmpty = true
  · simp [hemp] at hmem
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hmem
    rw [← Array.foldl_toList] at hmem
    suffices ∀ (rows : List RnMatchedRow) (st : Array PlayerId × Array TriggerMatchPayload),
        (∀ r ∈ rows, r ∈ matched) →
        hit ∈ (rows.foldl (renownGroupStep matched) st).2 →
          hit ∈ st.2 ∨
            ∃ d, hit.causeController = some d ∧ hit.groupPlayer? = some d ∧
              ∃ r ∈ matched, r.2.2.2.1 = some d by
      rcases this matched.toList (#[], #[]) (fun r hr => Array.mem_toList_iff.mp hr) hmem with h0 | ⟨d, hcc, hgp, r, hr, hrd⟩
      · simp at h0
      · rcases mem_renownCollectMatches_sound pre post batch src r hr with
          ⟨e, he, pkts, hch, pkt, hpkt, hamt, hcmb, hsid, d', hrec, hlive, hrd'⟩
        have hdd' : d = d' := Option.some.inj (hrd.symm.trans hrd')
        subst hdd'
        exact ⟨d, hcc, hgp, hlive, e, he, pkts, hch, pkt, hpkt, hamt, hcmb, hsid, hrec⟩
    intro rows
    induction rows with
    | nil => intro st _ h; exact Or.inl h
    | cons r rest ih =>
      intro st hsub h
      simp only [List.foldl_cons] at h
      rcases ih _ (fun x hx => hsub x (List.mem_cons_of_mem r hx)) h with hstep | hfound
      · unfold renownGroupStep at hstep
        cases hrd : r.2.2.2.1 with
        | none => rw [hrd] at hstep; exact Or.inl hstep
        | some d =>
          rw [hrd] at hstep
          dsimp only at hstep
          by_cases hcont : st.1.contains d = true
          · simp only [hcont, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            exact Or.inl hstep
          · simp only [hcont, Bool.not_false, ↓reduceIte] at hstep
            cases h0 : (matched.filter (fun (_, _, _, p?, _) => p? == some d))[0]? with
            | none => rw [h0] at hstep; exact Or.inl hstep
            | some head =>
              rw [h0] at hstep
              dsimp only at hstep
              rcases Array.mem_push.mp hstep with hold | hnew
              · exact Or.inl hold
              · refine Or.inr ⟨d, ?_, ?_, r, hsub r List.mem_cons_self, hrd⟩
                · rw [hnew]
                · rw [hnew]
      · exact Or.inr hfound

/-! ### 7. CR 702.112a,c / CR 603.3 / CR 603.4 / CR 608.2a / CR 113.7a / CR 700.7 — Trigger-Time & Resolution-Time Intervening-`"if"`, Stack Queueing & `applyTriggeredAbility` Dispatch -/

private theorem resolveRefViewsWith_this_sourceObj_rn (ops : EvalExpr.CharacteristicOps) (g : Game)
    (env : EvalEnv) (src : GameObject) (hsrc : ops.sourceObj? = some src) :
    EvalExpr.resolveRefViewsWith ops g env .this = #[.live src] := by
  unfold EvalExpr.resolveRefViewsWith
  rw [hsrc]

/-- CR 702.112a–b: Evaluating `renownInterveningIf` in `evalTriggerCond` on a live non-LKI source
`src` (`g.findLiveSourceObject? src.id = some src`, `src.isLkiSnapshot = false`) yields
`!src.status.renowned`, regardless of `cause`, `causeController`, current abilities, or creature
type. -/
theorem evalTriggerCond_renownInterveningIf_live (g : Game) (controller : PlayerId)
    (src : GameObject) (cause : Option GameObject := none)
    (causeController : Option PlayerId := none)
    (hlive : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false) :
    g.evalTriggerCond controller (some src) cause KeywordAbility.renownInterveningIf
      (causeController := causeController) = !src.status.renowned := by
  unfold evalTriggerCond
  simp only [hnotLki, Bool.false_eq_true, ↓reduceIte, hlive]
  cases causeController with
  | none =>
    unfold evalStaticCondL5 evalStaticCondCore
    exact EvalExpr.evalConditionWith_renownInterveningIf_live _ g _ src
      (resolveRefViewsWith_this_sourceObj_rn _ g _ src rfl)
  | some actor =>
    exact EvalExpr.evalConditionWith_renownInterveningIf_live _ g _ src
      (resolveRefViewsWith_this_sourceObj_rn _ g _ src rfl)

/-- CR 702.112a–b / CR 113.7a: Evaluating `renownInterveningIf` in `evalTriggerCond` on an LKI
snapshot `lki` (`lki.isLkiSnapshot = true`) yields `!lki.status.renowned`. -/
theorem evalTriggerCond_renownInterveningIf_lkiSnapshot (g : Game) (controller : PlayerId)
    (lki : GameObject) (cause : Option GameObject := none)
    (causeController : Option PlayerId := none)
    (hlki : lki.isLkiSnapshot = true) :
    g.evalTriggerCond controller (some lki) cause KeywordAbility.renownInterveningIf
      (causeController := causeController) = !lki.status.renowned := by
  unfold evalTriggerCond
  simp only [hlki, ↓reduceIte]
  cases causeController with
  | none =>
    unfold evalStaticCondL5 evalStaticCondCore
    exact EvalExpr.evalConditionWith_renownInterveningIf_live _ g _ lki
      (resolveRefViewsWith_this_sourceObj_rn _ g _ lki rfl)
  | some actor =>
    exact EvalExpr.evalConditionWith_renownInterveningIf_live _ g _ lki
      (resolveRefViewsWith_this_sourceObj_rn _ g _ lki rfl)

/-- CR 702.112a / CR 603.4: Trigger-time intervening-`"if"` characterization for `renownTrigger n`
on a live non-LKI source `src`: `g.triggerConditionHolds` equals `!src.status.renowned`. -/
theorem triggerConditionHolds_renown_live (g : Game) (controller : PlayerId) (n : Nat)
    (src : GameObject) (cause : Option GameObject := none)
    (causeController : Option PlayerId := none)
    (hlive : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false) :
    g.triggerConditionHolds controller (KeywordAbility.renownTrigger n) cause (some src)
      causeController = !src.status.renowned := by
  unfold triggerConditionHolds
  have h1 : (KeywordAbility.renownTrigger n).optionalOnceEachTurn = false := rfl
  have h2 : (KeywordAbility.renownTrigger n).pattern.outerWhenConds = #[] := rfl
  have h3 : (KeywordAbility.renownTrigger n).interveningIf? = some KeywordAbility.renownInterveningIf := rfl
  simp only [h1, Bool.not_false, Bool.true_or, h2, h3, Option.all, Array.all_empty,
    Bool.true_and]
  exact evalTriggerCond_renownInterveningIf_live g controller src cause causeController hlive hnotLki

/-- CR 702.112a / CR 603.4: A non-renowned creature (`src.status.renowned = false`) satisfies
Renown's trigger-time intervening-`"if"` condition. -/
theorem triggerConditionHolds_renown_not_renowned_true (g : Game) (controller : PlayerId)
    (n : Nat) (src : GameObject) (cause : Option GameObject := none)
    (causeController : Option PlayerId := none)
    (hlive : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false)
    (hnotRen : src.status.renowned = false) :
    g.triggerConditionHolds controller (KeywordAbility.renownTrigger n) cause (some src)
      causeController = true := by
  rw [triggerConditionHolds_renown_live g controller n src cause causeController hlive hnotLki,
    hnotRen]
  rfl

/-- CR 702.112a–b / CR 603.4: An already-renowned creature (`src.status.renowned = true`) does
NOT trigger Renown—even if all `+1/+1` counters were subsequently removed from it. -/
theorem triggerConditionHolds_renown_already_renowned_false (g : Game) (controller : PlayerId)
    (n : Nat) (src : GameObject) (cause : Option GameObject := none)
    (causeController : Option PlayerId := none)
    (hlive : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false)
    (hren : src.status.renowned = true) :
    g.triggerConditionHolds controller (KeywordAbility.renownTrigger n) cause (some src)
      causeController = false := by
  rw [triggerConditionHolds_renown_live g controller n src cause causeController hlive hnotLki,
    hren]
  rfl

private theorem mem_putObject_objects_rn (g0 : Game) (o : GameObject) :
    o ∈ (g0.putObject o).objects := by
  unfold Game.putObject
  dsimp only
  split
  · next i h =>
    dsimp only
    have hi := Game.findObjectIdx?_lt _ o.id i h
    exact Array.mem_iff_getElem.mpr ⟨i, by rw [Array.size_set]; exact hi, by simp⟩
  · exact Array.mem_push_self

/-- CR 702.112a / CR 603.3: Putting a Renown triggered ability onto the stack via
`applyTriggerQueueEvent` places a fresh stack object recording `sourceId` and
`triggeredAbility = some (KeywordAbility.renownTrigger n)`. -/
theorem applyTriggerQueueEvent_putOnStack_renown (g : Game) (stackObj : ObjectId)
    (source : EventObject) (controller : PlayerId) (spec : StackTriggerSpec)
    (evIdx? : Option Nat) (srcId : ObjectId) (n : Nat)
    (hfresh : g.findObjectIdx? stackObj = none)
    (hsrc : spec.sourceId = some srcId)
    (hab : spec.triggeredAbility = some (KeywordAbility.renownTrigger n)) :
    let g' := g.applyTriggerQueueEvent (.putOnStack stackObj source controller spec) evIdx?
    ∃ obj ∈ g'.objects,
      obj.id = stackObj ∧ obj.zone = .stack ∧
      obj.sourceId = some srcId ∧
      obj.triggeredAbility = some (KeywordAbility.renownTrigger n) := by
  intro g'
  dsimp only [g']
  unfold applyTriggerQueueEvent
  simp only [hfresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, mem_putObject_objects_rn g _, rfl, rfl, ?_, hab⟩
  simp [hsrc]

/-- CR 702.112a,c / CR 603.4 / CR 608.2a / CR 113.7a / CR 700.7: Resolution-time
`triggerInterveningHolds` characterization for `renownTrigger n` when `src` is live
(`g.findLiveSourceObject? src.id = some src`, `src.isLkiSnapshot = false`): evaluates strictly to
`!src.status.renowned`, regardless of losing Renown or all abilities (CR 113.7a), ceasing to be a
creature (CR 700.7 / CR 702.112b), or changing controllers (CR 702.112b). -/
theorem triggerInterveningHolds_renown_live (g : Game) (controller : PlayerId) (n : Nat)
    (src : GameObject) (targets : Array Target := #[]) (lkp : Option Int := none)
    (causeId : Option ObjectId := none) (causeSt : Option Status := none)
    (hliveSrc : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false) :
    g.triggerInterveningHolds controller (KeywordAbility.renownTrigger n) (some src.id) targets lkp
      causeId causeSt = !src.status.renowned := by
  unfold triggerInterveningHolds
  dsimp only [KeywordAbility.renownTrigger]
  have hdsSrc : g.damageSourceById? src.id = some src := by
    unfold damageSourceById?
    rw [hliveSrc]
    rfl
  simp only [Option.bind_some, hdsSrc]
  exact evalTriggerCond_renownInterveningIf_live g controller src _ none hliveSrc hnotLki

/-- CR 702.112a / CR 603.4 / CR 608.2a: On resolution, if live source `src` is still not renowned
(`src.status.renowned = false`), `triggerInterveningHolds` returns `true`. -/
theorem triggerInterveningHolds_renown_not_renowned_true (g : Game) (controller : PlayerId)
    (n : Nat) (src : GameObject) (targets : Array Target := #[]) (lkp : Option Int := none)
    (causeId : Option ObjectId := none) (causeSt : Option Status := none)
    (hliveSrc : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false)
    (hnotRen : src.status.renowned = false) :
    g.triggerInterveningHolds controller (KeywordAbility.renownTrigger n) (some src.id) targets lkp
      causeId causeSt = true := by
  rw [triggerInterveningHolds_renown_live g controller n src targets lkp causeId causeSt hliveSrc hnotLki,
    hnotRen]
  rfl

/-- CR 702.112c / CR 603.4 / CR 608.2a: On resolution, if live source `src` has already become
renowned (`src.status.renowned = true`, e.g. from an earlier Renown trigger resolving),
`triggerInterveningHolds` returns `false`. -/
theorem triggerInterveningHolds_renown_already_renowned_false (g : Game) (controller : PlayerId)
    (n : Nat) (src : GameObject) (targets : Array Target := #[]) (lkp : Option Int := none)
    (causeId : Option ObjectId := none) (causeSt : Option Status := none)
    (hliveSrc : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false)
    (hren : src.status.renowned = true) :
    g.triggerInterveningHolds controller (KeywordAbility.renownTrigger n) (some src.id) targets lkp
      causeId causeSt = false := by
  rw [triggerInterveningHolds_renown_live g controller n src targets lkp causeId causeSt hliveSrc hnotLki,
    hren]
  rfl

/-- CR 702.112a–b / CR 603.4 / CR 608.2a / CR 113.7a: When the source permanent left the
battlefield before resolution (`g.findLiveSourceObject? sid = none`,
`g.lastKnownBefore? sid = some eo`), `triggerInterveningHolds` checks the LKI snapshot's
`eo.renowned` (`!eo.renowned`), returning `false` when it was already renowned at departure; if
`eo.renowned = false`, the resolution body subsequently no-ops because the source is no longer on
the battlefield (CR 400.7 / CR 702.112b). -/
theorem triggerInterveningHolds_renown_departed_lki (g : Game) (controller : PlayerId) (n : Nat)
    (sid : ObjectId) (eo : EventObject) (targets : Array Target := #[]) (lkp : Option Int := none)
    (causeId : Option ObjectId := none) (causeSt : Option Status := none)
    (hgone : g.findLiveSourceObject? sid = none)
    (hlki : g.lastKnownBefore? sid = some eo) :
    g.triggerInterveningHolds controller (KeywordAbility.renownTrigger n) (some sid) targets lkp
      causeId causeSt = !eo.renowned := by
  unfold triggerInterveningHolds
  dsimp only [KeywordAbility.renownTrigger]
  let lkiObj := damageSourceObjectFromLki eo
    (prepared := if eo.copiable.isSome then none else g.wasPreparedAtDeparture? sid)
  have hdsSrc : g.damageSourceById? sid = some lkiObj := by
    unfold damageSourceById?
    rw [hgone, Option.orElse_none, hlki]
    rfl
  have hlkiFlag : lkiObj.isLkiSnapshot = true := rfl
  have hlkiRen : lkiObj.status.renowned = eo.renowned := rfl
  simp only [Option.bind_some, hdsSrc]
  exact (evalTriggerCond_renownInterveningIf_lkiSnapshot g controller lkiObj _ none hlkiFlag).trans
    (by rw [hlkiRen])

/-- CR 702.112a,c / CR 603.4 / CR 608.2a: When `triggerInterveningHolds` returns `false` on
resolution (e.g., for subsequent Renown instances after the creature became renowned),
`Game.applyTriggeredAbility` skips `applyUnifiedAbility`, emits zero counter/designation events,
leaves `objects`/`players`/`activeEffects` unchanged, and logs `"{srcName}'s ability has no effect"`. -/
theorem applyTriggeredAbility_renown_intervening_false (g : Game) (controller : PlayerId)
    (n : Nat) (sourceId : Option ObjectId) (targets : Array Target := #[])
    (dividedDamage : Array Nat := #[]) (lkp : Option Int := none) (lkt : Option Int := none)
    (sourceName : String := "")
    (hfail : g.triggerInterveningHolds controller (KeywordAbility.renownTrigger n) sourceId targets lkp
      (g.resolvingAbilityObject?.bind (·.triggerCauseId))
      (g.resolvingAbilityObject?.bind (·.triggerCauseStatus)) = false) :
    g.applyTriggeredAbility controller (KeywordAbility.renownTrigger n) sourceId targets
      dividedDamage lkp lkt sourceName =
      g.logMsg s!"{g.effectSourceName sourceId}'s ability has no effect" := by
  unfold applyTriggeredAbility
  have hopt : (KeywordAbility.renownTrigger n).optionalOnceEachTurn = false := rfl
  have hsome : (KeywordAbility.renownTrigger n).interveningIf?.isSome = true := rfl
  rw [hopt, hsome, hfail]
  rfl

/-- CR 702.112a / CR 603.4 / CR 608.2a: When `triggerInterveningHolds` returns `true` on
resolution (with no divided damage), `Game.applyTriggeredAbility` on `renownTrigger n` dispatches
directly to `Game.applyUnifiedAbility` on `(renownTrigger n).effect`. -/
theorem applyTriggeredAbility_renown_intervening_true (g : Game) (controller : PlayerId)
    (n : Nat) (sourceId : Option ObjectId) (targets : Array Target := #[])
    (lkp : Option Int := none) (lkt : Option Int := none) (sourceName : String := "")
    (hhold : g.triggerInterveningHolds controller (KeywordAbility.renownTrigger n) sourceId targets lkp
      (g.resolvingAbilityObject?.bind (·.triggerCauseId))
      (g.resolvingAbilityObject?.bind (·.triggerCauseStatus)) = true) :
    g.applyTriggeredAbility controller (KeywordAbility.renownTrigger n) sourceId targets
      #[] lkp lkt sourceName =
      let chosenX :=
        g.resolvingAbility.bind g.chosenXOf?
          <|> sourceId.bind g.monstrosityXOf?
          <|> sourceId.bind g.chosenXOf?
      g.applyUnifiedAbility controller (KeywordAbility.renownTrigger n).effect targets sourceId lkp
        (chosenX := chosenX) (lastKnownToughness := lkt) := by
  unfold applyTriggeredAbility
  have hopt : (KeywordAbility.renownTrigger n).optionalOnceEachTurn = false := rfl
  have hsome : (KeywordAbility.renownTrigger n).interveningIf?.isSome = true := rfl
  simp only [hopt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsome, hhold, Bool.not_true,
    Bool.and_false, Array.isEmpty_empty]

/-! ### 8. CR 702.112a,c / CR 110.1 / CR 113.6 / CR 508.3a / CR 603.2d / CR 702.26b / CR 800.4d — Zone Scope, Trigger Doubling, Departed-Controller Suppression & Phased-Out Exclusion -/

/-- CR 113.6 / CR 702.112a: `renownTrigger n` is active exclusively on the battlefield. -/
theorem renownTrigger_activeZones_contains_iff (n : Nat) (zk : ZoneKind) :
    (KeywordAbility.renownTrigger n).activeZones.contains zk = true ↔ zk = .battlefield := by
  unfold KeywordAbility.renownTrigger Array.contains
  dsimp only
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases zk <;> decide

/-- CR 603.2d / CR 702.26b: A non-battlefield (or phased-out) non-emblem permanent receives `0`
extra trigger copies from `Game.extraTriggerCopies`. -/
theorem extraTriggerCopies_nonBattlefield_nonEmblem_rn (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hnotSpell : (source.zone == .stack && source.abilityEffect.isNone && source.triggeredAbility.isNone) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 :=
  TriggerCombatShared.extraTriggerCopies_nonBattlefield_nonEmblem g controller source
    causeEv? matchedPat? hnotBf hnotEmb hnotSpell

/-- CR 508.3a / CR 603.2d / CR 702.112a: An attack-trigger-only doubler static contributes `0`
extra trigger copies when the triggering event is combat damage (`GameEvent.damagedPlayer ... true`). -/
theorem extraTriggerCopies_renown_attackDoubler_zero (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (srcEo : EventObject) (d : PlayerId)
    (amt : Nat) (cause : EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (minCount : Nat) (thisCombatOnly : Bool) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.attackedWith pred minCount thisCombatOnly)) incEmb))])
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d', p.2 ≠ .gameRule (.extraTrigger oid ex) d') :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.damagedPlayer turn srcEo d amt true cause))
      (matchedPat? := some (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))) = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some (GameEvent.damagedPlayer turn srcEo d amt true cause))
    (some (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)))
    sc extra (some (.attackedWith pred minCount thisCombatOnly)) incEmb hsrcBf hperms hstat
    (TriggerCombatShared.extraTriggerEvOk_attackedWith_damagedPlayer g doubler controller
      pred minCount thisCombatOnly turn srcEo d amt true cause
      (some (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)))) hnoEff

/-- CR 603.2d / CR 702.112a: A noncombat-damage-only doubler static contributes `0` extra trigger
copies when the triggering event is combat damage (`GameEvent.damagedPlayer ... true`). -/
theorem extraTriggerCopies_renown_noncombatDoubler_zero (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (srcEo : EventObject) (d : PlayerId)
    (amt : Nat) (cause : EventCause) (sc : ObjectFilter) (extra : Nat)
    (minAmt : Nat) (srcPred? : Option ObjectPred) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.dealtDamage false true minAmt srcPred?)) incEmb))])
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d', p.2 ≠ .gameRule (.extraTrigger oid ex) d') :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.damagedPlayer turn srcEo d amt true cause))
      (matchedPat? := some (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))) = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some (GameEvent.damagedPlayer turn srcEo d amt true cause))
    (some (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)))
    sc extra (some (.dealtDamage false true minAmt srcPred?)) incEmb hsrcBf hperms hstat
    (TriggerCombatShared.extraTriggerEvOk_dealtDamage_noncombat_damagedPlayer_combat g doubler controller
      minAmt srcPred? turn srcEo d amt cause
      (some (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)))) hnoEff

/-- CR 603.2d / CR 702.112a: A combat-damage trigger doubler static adds at least `extra` trigger
copies when `source` deals `amt ≥ minAmt` combat damage and matches `sc` and `srcPred?`. -/
theorem extraTriggerCopies_renown_combatDoubler_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (srcEo : EventObject) (d : PlayerId)
    (amt : Nat) (cause : EventCause) (sc : ObjectFilter) (extra : Nat)
    (minAmt : Nat) (srcPred? : Option ObjectPred) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.dealtDamage true false minAmt srcPred?)) incEmb))])
    (hamt : amt ≥ minAmt)
    (hsrcPred : srcPred?.all (fun sp =>
      g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject srcEo) sp) = true)
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.damagedPlayer turn srcEo d amt true cause))
      (matchedPat? := some (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))) ≥
      extra :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source doubler
    (some (GameEvent.damagedPlayer turn srcEo d amt true cause))
    (some (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)))
    sc extra (some (.dealtDamage true false minAmt srcPred?)) incEmb hsrcBf hnotEmb hperms hstat
    (TriggerCombatShared.extraTriggerEvOk_dealtDamage_combat_damagedPlayer_combat g doubler controller
      minAmt srcPred? turn srcEo d amt cause
      (some (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))) hamt hsrcPred) hscope

/-- CR 603.2d / CR 702.112a: An event-agnostic permanent trigger doubler static whose scope matches
battlefield permanent `source` adds at least `extra` copies for Renown. -/
theorem extraTriggerCopies_renown_unfilteredDoubler_adds (g : Game)
    (controller : PlayerId) (source doubler : GameObject)
    (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (sc : ObjectFilter) (extra : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra none incEmb))])
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥
      extra :=
  TriggerCombatShared.extraTriggerCopies_unfilteredDoubler_adds g controller source doubler
    causeEv? matchedPat? sc extra incEmb hsrcBf hnotEmb hperms hstat hscope

/-- CR 603.2d / CR 702.112a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies for Renown. -/
theorem extraTriggerCopies_renown_activeEffect_adds (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥
      extra :=
  TriggerCombatShared.extraTriggerCopies_activeEffect_adds g controller source
    causeEv? matchedPat? eid extra d hsrcBf heff hdur

/-- CR 800.4d / CR 702.112a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when all
candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop_rn (g : Game) (wts : Array WaitingTrigger)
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

/-- CR 110.1 / CR 702.26b: `Game.battlefield` contains exactly phased-in objects in
`g.zoneObjects .battlefield`. -/
theorem mem_battlefield_iff_rn (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 702.26b: A phased-out permanent never appears in `Game.battlefield`, so it cannot trigger
Renown while phased out. -/
theorem not_mem_battlefield_of_phasedOut_rn (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_rn]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

/-! ### 9. CR 702.112a–c / CR 101.2 / CR 101.3 / CR 110.1 / CR 113.7a / CR 115.10a / CR 122.1 / CR 400.7 / CR 616.1 / CR 700.7 / CR 702.26b — Two-Step `.seq` Resolution, Counter Placement, `setDesignation .renowned` & Sequential Multi-Instance Suppression -/

/-- CR 702.112a: Stepping `(renownTrigger n).effect.body` in `stepInterpInstr` queues the two
instructions in printed order: first putting `n` `+1/+1` counters on `.this`, then setting
`.this`'s `.renowned` designation to `true`, while preserving any remaining outer `queue` on
`stack`. -/
theorem stepInterpInstr_renown_seq (g : Game) (ctx : InterpCtx) (queue : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (n : Nat) :
    stepInterpInstr g ctx queue pc stack (KeywordAbility.renownTrigger n).effect.body =
      (g,
       { ctx
         queue := #[
           .permanent (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat n))) .this),
           .permanent (.setDesignation .this .renowned true)
         ]
         pc := 0
         stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack },
       false) := rfl

/-- CR 110.1 / CR 702.112a–b: With no `sourceId`, `resolveLiveObjects` on `.this` returns `#[]`. -/
theorem resolveLiveObjects_this_noSource_rn (g : Game) (ctx : InterpCtx)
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

/-- CR 110.1 / CR 113.7a / CR 400.7 / CR 702.112a–b: When the Renown source permanent has left the
battlefield before resolution (`g.findLiveSourceObject? sid = none`), `resolveLiveObjects` on
`.this` returns `#[]` regardless of any LKI snapshots. -/
theorem resolveLiveObjects_this_departed_rn (g : Game) (ctx : InterpCtx) (sid : ObjectId)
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

/-- CR 110.1 / CR 702.112a–b: When the Renown source permanent is still live
(`g.findLiveSourceObject? sid = some src`) and not overridden by a trigger LKI entry,
`resolveLiveObjects` on `.this` resolves to `#[src]`. -/
theorem resolveLiveObjects_this_live_rn (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (src : GameObject)
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some src) :
    resolveLiveObjects g (interpEnv g ctx) .this = #[src] := by
  unfold resolveLiveObjects EvalExpr.evalObjects
  rw [EvalExpr.evalObjectsWith_this]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps
  dsimp only
  have hsid : (interpEnv g ctx).sourceId = some sid := by
    unfold interpEnv EvalEnv.ofInterpCtx; dsimp only; exact hsrc
  have hlb : (interpEnv g ctx).lookBackState? = none := by
    unfold interpEnv EvalEnv.ofInterpCtx; rfl
  have hlkiEnv : (interpEnv g ctx).lkiObjects.find? (fun x => x.1 == sid) = none := by
    unfold interpEnv EvalEnv.ofInterpCtx; dsimp only; exact hlki
  rw [hsid]
  dsimp only
  unfold EvalExpr.resolveObjectView? EvalExpr.boardState
  rw [hlb, hlkiEnv]
  dsimp only [Option.getD, Option.map_none]
  rw [hlive]
  rfl

private theorem evalValueWith_const_rn (ops : EvalExpr.CharacteristicOps) (g : Game) (env : EvalEnv) (k : Int) :
    EvalExpr.evalValueWith ops g env (.const k) = k := by
  unfold EvalExpr.evalValueWith EvalExpr.defaultEvalFuel
  rw [EvalExpr.evalValueFuel.eq_def]
  rfl

/-- CR 110.1 / CR 702.112a: Resolving Renown's counter-placement step with no `sourceId` logs
`"The triggered ability's source is no longer in play. No counter is put."` and emits zero counter
events. -/
theorem execPermanent_renown_counters_noSource (g : Game) (ctx : InterpCtx) (n : Nat)
    (hsrc : ctx.sourceId = none) :
    execPermanent g ctx (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat n)) false) .this none) =
      (g.logMsg "The triggered ability's source is no longer in play. No counter is put.", none, #[]) := by
  rw [execPermanent_modifyCounters_put_plusOnePlusOne_const_this]
  dsimp only
  rw [resolveLiveObjects_this_noSource_rn g ctx hsrc]
  rfl

/-- CR 400.7 / CR 113.7a / CR 702.112a: Resolving Renown's counter-placement step after the source
permanent has left the battlefield (`findLiveSourceObject? sid = none`) places NO counters and
emits zero counter events. -/
theorem execPermanent_renown_counters_departed (g : Game) (ctx : InterpCtx) (n : Nat)
    (sid : ObjectId)
    (hsrc : ctx.sourceId = some sid)
    (hgone : g.findLiveSourceObject? sid = none) :
    execPermanent g ctx (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat n)) false) .this none) =
      (g.logMsg "The triggered ability's source is no longer in play. No counter is put.", none, #[]) := by
  rw [execPermanent_modifyCounters_put_plusOnePlusOne_const_this]
  dsimp only
  rw [resolveLiveObjects_this_departed_rn g ctx sid hsrc hgone]
  rfl

/-- CR 400.7 / CR 702.26b / CR 702.112a: Resolving Renown's counter-placement step when the source
is not phased in on the battlefield (`src.isOnBattlefield = false`) places NO counters and emits
zero counter events. -/
theorem execPermanent_renown_counters_not_on_battlefield (g : Game) (ctx : InterpCtx) (n : Nat)
    (sid : ObjectId) (src : GameObject)
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hnotBf : src.isOnBattlefield = false) :
    execPermanent g ctx (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat n)) false) .this none) =
      (g.logMsg "The triggered ability's source is no longer in play. No counter is put.", none, #[]) := by
  rw [execPermanent_modifyCounters_put_plusOnePlusOne_const_this]
  dsimp only
  rw [resolveLiveObjects_this_live_rn g ctx sid src hsrc hlki hlive]
  have hfilt : (#[src] : Array GameObject).filter (·.isOnBattlefield) = #[] := by
    apply Array.ext'
    simp [hnotBf]
  rw [hfilt]
  rfl

/-- CR 702.112a / CR 113.7a / CR 115.10a / CR 122.1 / CR 700.7: End-to-end `execPermanent`
reduction for Renown's counter-placement step when `src` is live and phased in on the battlefield:
runs `execCounterOpStep` inside a single `withBatchReturn (some (interpCause g ctx))` batch. -/
theorem execPermanent_renown_counters_live_on_battlefield (g : Game) (ctx : InterpCtx) (n : Nat)
    (sid : ObjectId) (src : GameObject)
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) :
    execPermanent g ctx (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat n)) false) .this none) =
      let cause := interpCause g ctx
      let (g1, cs) := g.withBatchReturn (some cause) fun g' =>
        execCounterOpStep g' ctx #[src.id] (.put .plusOnePlusOne (.const (Int.ofNat n)) false) cause
      (g1, none, cs) := by
  rw [execPermanent_modifyCounters_put_plusOnePlusOne_const_this]
  dsimp only
  rw [resolveLiveObjects_this_live_rn g ctx sid src hsrc hlki hlive]
  have hfilt : (#[src] : Array GameObject).filter (·.isOnBattlefield) = #[src] := by
    apply Array.ext'
    simp [hbf]
  rw [hfilt]
  simp

/-- CR 702.112a: For `Renown 0` (`n = 0`), `execCounterOpStep` places ZERO counters,
emits zero counter events, leaves `g` completely unchanged, and returns no continuations—so
Step 2 immediately proceeds to make the permanent renowned. -/
theorem execCounterOpStep_renown_zero (g : Game) (ctx : InterpCtx)
    (src : GameObject) (cause : EventCause)
    (hfind : g.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true) :
    execCounterOpStep g ctx #[src.id] (.put .plusOnePlusOne (.const (Int.ofNat 0)) false) cause =
      (g, #[]) := by
  unfold execCounterOpStep
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hne : (#[src.id] : Array ObjectId).isEmpty = false := rfl
  have hsz : (#[src.id] : Array ObjectId).size = 1 := rfl
  have hget : (#[src.id] : Array ObjectId)[0]? = some src.id := rfl
  have hnc : (CounterKind.plusOnePlusOne == CounterKind.charge) = false := rfl
  have hval : EvalExpr.evalValue g (interpEnv g ctx) (.const (Int.ofNat 0)) = 0 :=
    evalValueWith_const_rn EvalExpr.fullOps g (interpEnv g ctx) 0
  have hrem : ((#[src.id] : Array ObjectId).extract 1 1).isEmpty = true := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hsz, Std.Legacy.Range.size, Nat.sub_zero,
    Nat.div_one, List.range', List.forIn_cons, List.forIn_nil, hget, hfind,
    hbf, Bool.true_or, hnc, hval, Int.toNat_zero, Nat.lt_irrefl, Bool.false_and,
    hrem, Bool.not_true]
  by_cases hp1 : g.sbaPaused = true
  · simp [hp1, pure, bind]
  · by_cases hp2 :
        ((g.pending != g.pending && g.pending != Pending.none) ||
         (g.afterRandom != g.afterRandom && g.afterRandom != AfterRandom.none)) = true
    · simp [hp1, hp2, pure, bind]
    · simp [hp1, hp2, pure, bind]

/-- CR 702.112a / CR 113.7a / CR 115.10a / CR 122.1 / CR 700.7: For `Renown n` (`n > 0`) on a
singleton phased-in battlefield permanent `src`, `execCounterOpStep` reduces directly to
`(g.addPlusOnePlusOneTo src n (byPlayer := some ctx.controller) (cause := some cause), #[])`—
without re-checking Renown (CR 113.7a), targeting/Shroud/Protection (CR 115.10a), or creature
type (CR 700.7). -/
theorem execCounterOpStep_renown_pos (g : Game) (ctx : InterpCtx)
    (src : GameObject) (n : Nat) (cause : EventCause)
    (hpos : n > 0)
    (hfind : g.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true) :
    execCounterOpStep g ctx #[src.id] (.put .plusOnePlusOne (.const (Int.ofNat n)) false) cause =
      (g.addPlusOnePlusOneTo src n (byPlayer := some ctx.controller) (cause := some cause), #[]) := by
  unfold execCounterOpStep
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hne : (#[src.id] : Array ObjectId).isEmpty = false := rfl
  have hsz : (#[src.id] : Array ObjectId).size = 1 := rfl
  have hget : (#[src.id] : Array ObjectId)[0]? = some src.id := rfl
  have hnc : (CounterKind.plusOnePlusOne == CounterKind.charge) = false := rfl
  have hp : (CounterKind.plusOnePlusOne == CounterKind.plusOnePlusOne) = true := rfl
  have hval : EvalExpr.evalValue g (interpEnv g ctx) (.const (Int.ofNat n)) = Int.ofNat n :=
    evalValueWith_const_rn EvalExpr.fullOps g (interpEnv g ctx) (Int.ofNat n)
  have htoNat : (Int.ofNat n).toNat = n := Int.toNat_natCast n
  have hrem : ((#[src.id] : Array ObjectId).extract 1 1).isEmpty = true := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hsz, Std.Legacy.Range.size, Nat.sub_zero,
    Nat.div_one, List.range', List.forIn_cons, List.forIn_nil, hget, hfind,
    hbf, Bool.true_or, hnc, hp, hval, htoNat, hpos, Bool.false_and,
    hrem, Bool.not_true]
  by_cases hp1 : (g.addPlusOnePlusOneTo src n false (some ctx.controller) (some cause)).sbaPaused = true
  · simp [hp1, pure, bind]
  · by_cases hp2 :
        ((g.addPlusOnePlusOneTo src n false (some ctx.controller) (some cause)).pending != g.pending &&
          (g.addPlusOnePlusOneTo src n false (some ctx.controller) (some cause)).pending != Pending.none ||
         (g.addPlusOnePlusOneTo src n false (some ctx.controller) (some cause)).afterRandom != g.afterRandom &&
          (g.addPlusOnePlusOneTo src n false (some ctx.controller) (some cause)).afterRandom != AfterRandom.none) = true
    · simp [hp1, hp2, pure, bind]
    · simp [hp1, hp2, pure, bind]

/-- CR 101.2 / CR 101.3 / CR 702.112a: When `g.cantHaveCountersPutOn src .plusOnePlusOne = true`
(e.g. *Solemnity*), `addPlusOnePlusOneTo src n` places zero counters and leaves `g` completely
unchanged—allowing Step 2 of Renown to still make the permanent renowned per CR 101.3. -/
theorem addPlusOnePlusOneTo_renown_cantHaveCountersPutOn (g : Game) (src : GameObject)
    (n : Nat) (byPlayer : Option PlayerId) (cause : Option EventCause)
    (hnotPaused : g.sbaPaused = false)
    (hfind : g.findObject? src.id = some src)
    (hcant : g.cantHaveCountersPutOn src .plusOnePlusOne = true) :
    g.addPlusOnePlusOneTo src n (entersWith := false) (byPlayer := byPlayer) (cause := cause) = g := by
  by_cases hn0 : n = 0
  · subst hn0
    unfold addPlusOnePlusOneTo putCountersCore
    simp
  · unfold addPlusOnePlusOneTo putCountersCore
    have hrep : g.replaceCountersPutChoice src .plusOnePlusOne n
        (putter := byPlayer.orElse (fun _ => g.counterPutter (g.controllerOf src)))
        (entersWith := false) (cause := cause) = (0, #[], cause, none, g.replacementOrder) := by
      unfold replaceCountersPutChoice
      simp [hcant]
    simp only [hn0, beq_iff_eq, ↓reduceIte, hnotPaused, Bool.false_eq_true, hfind, Bool.false_and]
    rw [hrep]
    simp [consumeReplacementOrder]

/-- CR 122.1 / CR 616.1 / CR 702.112a: When `n > 0` and `replaceCountersPutChoice` resolves
cleanly to `n' > 0` (either `n' = n` or scaled under CR 616.1 counter replacements),
`addPlusOnePlusOneTo src n` records `n'` `+1/+1` counters via `recordCounterPutAndReconcile` and
logs the placement. -/
theorem addPlusOnePlusOneTo_renown_resolves (g : Game) (src : GameObject)
    (n : Nat) (ctrl : PlayerId) (cause : EventCause)
    (n' : Nat) (applied rem : Array ReplacementId) (cause' : Option EventCause)
    (hnpos : n > 0)
    (hnotPaused : g.sbaPaused = false)
    (hfind : g.findObject? src.id = some src)
    (hrep : g.replaceCountersPutChoice src .plusOnePlusOne n (putter := some ctrl)
      (entersWith := false) (cause := some cause) = (n', applied, cause', none, rem))
    (hpos : n' > 0) :
    g.addPlusOnePlusOneTo src n (entersWith := false) (byPlayer := some ctrl) (cause := some cause) =
      let g1 := g.consumeReplacementOrder applied
      let finalCause := g1.resolveOptionalCause cause' (fallbackCtrl := some ctrl)
      let g2 := g1.recordCounterPutAndReconcile src .plusOnePlusOne n' (some ctrl) finalCause
      let postObj := (g2.findObject? src.id).getD src
      let after :=
        match g2.findObject? src.id with
        | some cur => cur.status.counterCount .plusOnePlusOne
        | none => src.status.counterCount .plusOnePlusOne + n'
      g2.logPutCounters postObj .plusOnePlusOne n' after .gets := by
  unfold addPlusOnePlusOneTo putCountersCore
  have hneN : (n = 0) = False := eq_false (Nat.ne_of_gt hnpos)
  have hne0 : (n' = 0) = False := eq_false (Nat.ne_of_gt hpos)
  simp only [hneN, beq_iff_eq, ↓reduceIte, hnotPaused, Bool.false_eq_true, hfind,
    Bool.false_and, Option.orElse_some]
  rw [hrep]
  simp only [hne0, ↓reduceIte]
  rfl

/-- CR 616.1 / CR 702.112a: When non-commuting CR 616.1 counter replacements cause
`replaceCountersPutChoice` to return `choice? = some (chooser, choices)`, `addPlusOnePlusOneTo src n`
pauses via `promptChooseReplacement` (while Step 2 `.setDesignation .this .renowned true` remains
on the interpreter queue). -/
theorem addPlusOnePlusOneTo_renown_replacement_pause (g : Game) (src : GameObject)
    (n : Nat) (ctrl : PlayerId) (cause : EventCause)
    (n' : Nat) (applied rem : Array ReplacementId) (cause' : Option EventCause)
    (chooser : PlayerId) (choices : Array ReplacementId)
    (hnpos : n > 0)
    (hnotPaused : g.sbaPaused = false)
    (hfind : g.findObject? src.id = some src)
    (hrep : g.replaceCountersPutChoice src .plusOnePlusOne n (putter := some ctrl)
      (entersWith := false) (cause := some cause) =
      (n', applied, cause', some (chooser, choices), rem)) :
    g.addPlusOnePlusOneTo src n (entersWith := false) (byPlayer := some ctrl) (cause := some cause) =
      g.promptChooseReplacement chooser choices
        (.putCounters src.id .plusOnePlusOne n (some ctrl) (some cause) (some .gets) false false) := by
  unfold addPlusOnePlusOneTo putCountersCore
  have hneN : (n = 0) = False := eq_false (Nat.ne_of_gt hnpos)
  simp only [hneN, beq_iff_eq, ↓reduceIte, hnotPaused, Bool.false_eq_true, hfind,
    Bool.false_and, Option.orElse_some]
  rw [hrep]

/-- CR 122.1 / CR 702.112a: When no active `.whileSourceHasCounter` control or copy effect watches
`(src.id, .plusOnePlusOne)`, `recordCounterPutAndReconcile` reduces directly to recording
`GameEvent.counters`. -/
theorem recordCounterPutAndReconcile_plusOnePlusOne_clean_rn (g : Game) (src : GameObject)
    (n' : Nat) (putter : Option PlayerId) (finalCause : EventCause)
    (hnoWatch : ∀ p ∈ g.activeEffects,
      (∀ sc ctrl s k, p.2 ≠ .layered sc (.control ctrl) (.whileSourceHasCounter s k)) ∧
      (∀ sc copyVals s k, p.2 ≠ .layered sc (.copy copyVals) (.whileSourceHasCounter s k))) :
    g.recordCounterPutAndReconcile src .plusOnePlusOne n' putter finalCause =
      g.record (GameEvent.counters g.turnNumber putter (g.snapshot src) .plusOnePlusOne n'
        (cause := finalCause)) := by
  unfold recordCounterPutAndReconcile
  have hnotTime : (CounterKind.plusOnePlusOne == CounterKind.time) = false := rfl
  simp only [hnotTime, Bool.false_eq_true, ↓reduceIte]
  split
  · next hcond =>
    exfalso
    rw [Bool.and_eq_true] at hcond
    have hany := hcond.2
    rw [← Array.any_toList, List.any_eq_true] at hany
    rcases hany with ⟨p, hp, hmatch⟩
    have ⟨hnc, hncp⟩ := hnoWatch p (Array.mem_toList_iff.mp hp)
    cases h2 : p.2 with
    | layered sc le d =>
      rw [h2] at hmatch
      cases le with
      | control ctrl =>
        cases d with
        | whileSourceHasCounter s k => exact hnc sc ctrl s k h2
        | _ => exact Bool.noConfusion hmatch
      | copy vals =>
        cases d with
        | whileSourceHasCounter s k => exact hncp sc vals s k h2
        | _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
    | _ =>
      rw [h2] at hmatch
      exact Bool.noConfusion hmatch
  · rfl

/-! #### Step 2: `PermanentOp.setDesignation _ .renowned true` & CR 702.112c Sequential Second-Instance Suppression -/

/-- CR 702.112b / CR 110.1: When `objs` resolves to no live objects, executing
`PermanentOp.setDesignation objs .renowned value` leaves `g` completely unchanged and produces no
output or continuations. -/
theorem execPermanent_renown_designation_empty (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (value : Bool)
    (hempty : resolveLiveObjects g (interpEnv g ctx) objs = #[]) :
    g.execPermanent ctx (.setDesignation objs .renowned value) = (g, none, #[]) := by
  rw [execPermanent_setDesignation_renowned]
  dsimp only
  rw [hempty]
  rfl

/-- CR 702.112b / CR 110.1 / CR 702.26b: Only phased-in battlefield permanents can be or become
renowned. When `objs` resolves to a single non-battlefield object or phased-out permanent
(`o.isOnBattlefield = false`), `execPermanent` leaves `g` completely unchanged and emits zero
events. -/
theorem execPermanent_renown_designation_nonBattlefield (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (value : Bool) (o : GameObject)
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hnotbf : o.isOnBattlefield = false) :
    g.execPermanent ctx (.setDesignation objs .renowned value) = (g, none, #[]) := by
  rw [execPermanent_setDesignation_renowned]
  dsimp only
  rw [hres]
  have hfilt : (#[o].filter (·.isOnBattlefield)) = #[] := by
    simp [Array.filter, hnotbf]
  rw [hfilt]
  rfl

/-- CR 702.112b: Strict idempotence — when `objs` resolves to a live permanent whose current
`g.findObject? o.id = some cur` already has `cur.status.renowned = true`, executing
`PermanentOp.setDesignation objs .renowned true` leaves `g` completely unchanged (zero events,
zero log messages). -/
theorem execPermanent_renown_designation_already_renowned (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o cur : GameObject)
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hfind : g.findObject? o.id = some cur)
    (hren : cur.status.renowned = true) :
    g.execPermanent ctx (.setDesignation objs .renowned true) = (g, none, #[]) := by
  rw [execPermanent_setDesignation_renowned]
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
    simp [hfind, hren]

/-- CR 702.112b / CR 110.1: Executing Step 2 (`.setDesignation .this .renowned true`) with no
`sourceId` leaves `g` completely unchanged and emits zero events. -/
theorem execPermanent_renown_designation_this_noSource (g : Game) (ctx : InterpCtx)
    (hsrc : ctx.sourceId = none) :
    g.execPermanent ctx (.setDesignation .this .renowned true) = (g, none, #[]) :=
  execPermanent_renown_designation_empty g ctx .this true
    (resolveLiveObjects_this_noSource_rn g ctx hsrc)

/-- CR 702.112b / CR 110.1 / CR 400.7: Executing Step 2 (`.setDesignation .this .renowned true`)
after the source permanent left the battlefield (`g.findLiveSourceObject? sid = none`) leaves `g`
completely unchanged and emits zero events. -/
theorem execPermanent_renown_designation_this_departed (g : Game) (ctx : InterpCtx)
    (sid : ObjectId)
    (hsrc : ctx.sourceId = some sid)
    (hgone : g.findLiveSourceObject? sid = none) :
    g.execPermanent ctx (.setDesignation .this .renowned true) = (g, none, #[]) :=
  execPermanent_renown_designation_empty g ctx .this true
    (resolveLiveObjects_this_departed_rn g ctx sid hsrc hgone)

/-- CR 702.112b / CR 110.1 / CR 702.26b: Executing Step 2 when the live source object is not
phased in on the battlefield (`o.isOnBattlefield = false`) leaves `g` completely unchanged. -/
theorem execPermanent_renown_designation_this_nonBattlefield (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (o : GameObject)
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some o)
    (hnotbf : o.isOnBattlefield = false) :
    g.execPermanent ctx (.setDesignation .this .renowned true) = (g, none, #[]) :=
  execPermanent_renown_designation_nonBattlefield g ctx .this true o
    (resolveLiveObjects_this_live_rn g ctx sid o hsrc hlki hlive) hnotbf

/-- CR 702.112b: Executing Step 2 when the live source permanent is already renowned leaves `g`
completely unchanged. -/
theorem execPermanent_renown_designation_this_already_renowned (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (o cur : GameObject)
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some o)
    (hfind : g.findObject? o.id = some cur)
    (hren : cur.status.renowned = true) :
    g.execPermanent ctx (.setDesignation .this .renowned true) = (g, none, #[]) :=
  execPermanent_renown_designation_already_renowned g ctx .this o cur
    (resolveLiveObjects_this_live_rn g ctx sid o hsrc hlki hlive) hfind hren

/-- CR 702.112a–b / CR 113.7a / CR 700.7: End-to-end open-batch execution of
`PermanentOp.setDesignation objs .renowned true` on a single unrenowned phased-in battlefield
permanent `o` at slot `i` (`g.findObject? o.id = some o`, `o.isOnBattlefield = true`,
`o.status.renowned = false`):
1. Returns `(g', none, #[])` with no continuations.
2. Preserves `g.objects.size`, sets solely `status.renowned := true` on slot `i`, and leaves
   every other object slot `k ≠ i` bit-for-bit identical—regardless of whether Renown or all
   abilities were lost (CR 113.7a) or whether the permanent ceased to be a creature (CR 700.7 /
   CR 702.112b).
3. Appends exactly two events: at `g.events.size`, the `.rules`
   `PermanentEvent.designation { g.snapshot o with renowned := true } .renowned true` stamped with
   `batchId`, followed at `g.events.size + 1` by the `.logMsg` event. -/
theorem execPermanent_renown_designation_unrenowned_inBatch (g : Game) (ctx : InterpCtx)
    (objs : ObjectExpr) (o : GameObject) (i : Nat)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hres : resolveLiveObjects g (interpEnv g ctx) objs = #[o])
    (hfind : g.findObject? o.id = some o)
    (hbf : o.isOnBattlefield = true)
    (hunren : o.status.renowned = false)
    (hidx : g.findObjectIdx? o.id = some i) :
    let res := g.execPermanent ctx (.setDesignation objs .renowned true)
    let g' := res.1
    let hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hidx
    res.2.1 = none ∧
    res.2.2 = #[] ∧
    g'.objects.size = g.objects.size ∧
    (∃ (hi' : i < g'.objects.size),
      GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
          (valid := fun xs idx => idx < xs.size) g'.objects i hi' =
        { g.objects[i]'hi with status := { (g.objects[i]'hi).status with renowned := true } }) ∧
    (∀ (k : Nat) (hk : k < g.objects.size) (hk' : k < g'.objects.size),
      k ≠ i →
        GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
          (valid := fun xs idx => idx < xs.size) g'.objects k hk' = g.objects[k]'hk) ∧
    g'.events.size = g.events.size + 2 ∧
    (∃ (hev : g.events.size < g'.events.size),
      (GetElem.getElem (coll := Array GameEvent) (idx := Nat) (elem := GameEvent)
          (valid := fun xs idx => idx < xs.size) g'.events g.events.size hev).change =
        .rules (.permanent (.designation { g.snapshot o with renowned := true } .renowned true)) ∧
      (GetElem.getElem (coll := Array GameEvent) (idx := Nat) (elem := GameEvent)
          (valid := fun xs idx => idx < xs.size) g'.events g.events.size hev).batch = some batchId) := by
  have hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hidx
  have hfilt : (#[o].filter (·.isOnBattlefield)) = #[o] := by
    simp [Array.filter, hbf]
  have hexec :
      g.execPermanent ctx (.setDesignation objs .renowned true) =
        (let snap := { g.snapshot o with renowned := true }
         let g1 := g.record (GameEvent.designation g.turnNumber snap .renowned true
             (cause := interpCause g ctx))
         g1.logMsg s!"{g1.name o} becomes renowned", none, #[]) := by
    rw [execPermanent_setDesignation_renowned]
    dsimp only
    rw [hres, hfilt]
    simp [hfind, hbf, hunren]
  let cause := interpCause g ctx
  let snap := { g.snapshot o with renowned := true }
  have hsnapId : snap.id = some o.id := rfl
  let ev0 : GameEvent := GameEvent.designation g.turnNumber snap .renowned true (cause := cause)
  let rc := g.resolveCauseInBatch bc? cause
  let e' : GameEvent := .rules g.turnNumber (.permanent (.designation snap .renowned true)) rc.1 (some batchId)
  let evIdx := g.events.size
  let gPush := g.pushEvent e'
  let gMeta : Game :=
    { gPush with
      nextBatchId := max gPush.nextBatchId (batchId.raw + 1)
      currentBatch := gPush.currentBatch.map (fun (bid, _) => (bid, rc.2.2)) }
  let gApplied := gMeta.applyChange (.rules (.permanent (.designation snap .renowned true))) (some evIdx)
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
    have hobj : gPush.stateIndex.objCount = g.stateIndex.objCount ∧
        gPush.stateIndex.objSlots = g.stateIndex.objSlots ∧
        gPush.stateIndex.objOverflow = g.stateIndex.objOverflow := by
      dsimp only [gPush]
      unfold pushEvent
      dsimp only
      split
      · exact StateIndex.recordEvent_objFields g.stateIndex e' g.events.size
      · exact StateIndex.rebuildEvents_objFields g.stateIndex (g.events.push e')
    have h2 : gPush.findObjectIdx? o.id = g.findObjectIdx? o.id :=
      findObjectIdx?_eq_of_sameObjIds (g1 := gPush) (g2 := g)
        rfl (fun _ _ => rfl) hobj.1 hobj.2.1 hobj.2.2 o.id
    rw [h1, h2, hidx]
  have hidxMetaEv : findEventObjectIdx? gMeta snap.id = some i := by
    unfold findEventObjectIdx?
    rw [hsnapId]
    exact hidxMeta
  have hdesig :
      gApplied = gMeta.applyPermanentDesignationEvent snap .renowned true (some evIdx) :=
    applyChange_permanent_designation_renowned gMeta snap true (some evIdx)
  have happliedStep :=
    applyPermanentDesignationEvent_renowned_some gMeta snap true (some evIdx) i hidxMetaEv
  have h1Sz : g1.objects.size = g.objects.size := by
    have h1eq : g1.objects = gApplied.objects := by
      dsimp only [g1]; cases rc.2.1 <;> rfl
    rw [h1eq, hdesig]
    exact happliedStep.1
  let g2 := g1.logMsg s!"{g1.name o} becomes renowned"
  have hlogObj : g2.objects = g1.objects := by
    dsimp only [g2]
    unfold logMsg change applyEngineEvent
    dsimp only [GameEvent.engine, GameEvent.change]
    exact applyChange_logMsg_objects
      (g1.pushEvent (GameEvent.engine g1.turnNumber (.logMsg s!"{g1.name o} becomes renowned")))
      s!"{g1.name o} becomes renowned" (some g1.events.size)
  have h2Sz : g2.objects.size = g.objects.size := by
    rw [hlogObj, h1Sz]
  have hevApplied : gApplied.events = gPush.events := by
    rw [hdesig, applyPermanentDesignationEvent_renowned]
    split <;> rfl
  have hev1 : g1.events = g.events.push e' := by
    have h1e : g1.events = gApplied.events := by
      dsimp only [g1]; cases rc.2.1 <;> rfl
    rw [h1e, hevApplied]
    rfl
  let logEv : GameEvent := GameEvent.engine g1.turnNumber (.logMsg s!"{g1.name o} becomes renowned")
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
  rw [show g.record (GameEvent.designation g.turnNumber { g.snapshot o with renowned := true } .renowned true (cause := interpCause g ctx)) = g1 from hrec]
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
          status := { (gMeta.objects[i]'(gMeta.findObjectIdx?_lt o.id i hidxMeta)).status with renowned := true } } := by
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
        .rules (.permanent (.designation { g.snapshot o with renowned := true } .renowned true)) ∧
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

/-- CR 702.112a–b: Canonical `ObjectExpr.this` specialization of
`execPermanent_renown_designation_unrenowned_inBatch`. -/
theorem execPermanent_renown_designation_this_unrenowned_inBatch (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (o : GameObject) (i : Nat)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some o)
    (hfind : g.findObject? o.id = some o)
    (hbf : o.isOnBattlefield = true)
    (hunren : o.status.renowned = false)
    (hidx : g.findObjectIdx? o.id = some i) :
    let res := g.execPermanent ctx (.setDesignation .this .renowned true)
    let g' := res.1
    let hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hidx
    res.2.1 = none ∧
    res.2.2 = #[] ∧
    g'.objects.size = g.objects.size ∧
    (∃ (hi' : i < g'.objects.size),
      GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
          (valid := fun xs idx => idx < xs.size) g'.objects i hi' =
        { g.objects[i]'hi with status := { (g.objects[i]'hi).status with renowned := true } }) ∧
    (∀ (k : Nat) (hk : k < g.objects.size) (hk' : k < g'.objects.size),
      k ≠ i →
        GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
          (valid := fun xs idx => idx < xs.size) g'.objects k hk' = g.objects[k]'hk) ∧
    g'.events.size = g.events.size + 2 ∧
    (∃ (hev : g.events.size < g'.events.size),
      (GetElem.getElem (coll := Array GameEvent) (idx := Nat) (elem := GameEvent)
          (valid := fun xs idx => idx < xs.size) g'.events g.events.size hev).change =
        .rules (.permanent (.designation { g.snapshot o with renowned := true } .renowned true)) ∧
      (GetElem.getElem (coll := Array GameEvent) (idx := Nat) (elem := GameEvent)
          (valid := fun xs idx => idx < xs.size) g'.events g.events.size hev).batch = some batchId) :=
  execPermanent_renown_designation_unrenowned_inBatch g ctx .this o i batchId bc? hbatch
    (resolveLiveObjects_this_live_rn g ctx sid o hsrc hlki hlive) hfind hbf hunren hidx

/-- CR 702.112c / CR 603.4 / CR 608.2a: End-to-end sequential multi-instance theorem—after the
first Renown trigger's designation step sets `status.renowned := true` on a live non-LKI phased-in
battlefield permanent `o` at slot `i`, in the resulting state `g'`:
1. `g'.findLiveSourceObject? o.id = some o'` where `o'.status.renowned = true` and
   `o'.isLkiSnapshot = false`,
2. `g'.triggerInterveningHolds controller (KeywordAbility.renownTrigger m) (some o.id) ... = false`
   for any subsequent Renown instance `m`, AND
3. `g'.applyTriggeredAbility controller (KeywordAbility.renownTrigger m) (some o.id) ...` skips
   `applyUnifiedAbility`, emits zero counter/designation events, leaves `g'.objects` unchanged, and
   logs `"{srcName}'s ability has no effect"`. -/
theorem renown_second_instance_no_effect_after_first (g : Game) (ctx : InterpCtx)
    (controller : PlayerId) (m : Nat) (o : GameObject) (i : Nat)
    (batchId : BatchId) (bc? : Option EventCause)
    (hbatch : g.currentBatch = some (batchId, bc?))
    (hsrc : ctx.sourceId = some o.id)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == o.id) = none)
    (hlive : g.findLiveSourceObject? o.id = some o)
    (hfind : g.findObject? o.id = some o)
    (hbf : o.isOnBattlefield = true)
    (hnotLki : o.isLkiSnapshot = false)
    (hunren : o.status.renowned = false)
    (hidx : g.findObjectIdx? o.id = some i)
    (hobjAt : g.objects[i]'(g.findObjectIdx?_lt o.id i hidx) = o) :
    let g' := (g.execPermanent ctx (.setDesignation .this .renowned true)).1
    let o' : GameObject := { o with status := { o.status with renowned := true } }
    g'.findLiveSourceObject? o.id = some o' ∧
    g'.triggerInterveningHolds controller (KeywordAbility.renownTrigger m) (some o.id) #[] none
      (g'.resolvingAbilityObject?.bind (·.triggerCauseId))
      (g'.resolvingAbilityObject?.bind (·.triggerCauseStatus)) = false ∧
    g'.applyTriggeredAbility controller (KeywordAbility.renownTrigger m) (some o.id) #[] #[] none none "" =
      g'.logMsg s!"{g'.effectSourceName (some o.id)}'s ability has no effect" := by
  have hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hidx
  have hstep := execPermanent_renown_designation_this_unrenowned_inBatch g ctx o.id o i batchId bc?
    hbatch hsrc hlki hlive hfind hbf hunren hidx
  rcases hstep with ⟨_, _, hsz, ⟨hi', hslot⟩, hother, _, _⟩
  let g' := (g.execPermanent ctx (.setDesignation .this .renowned true)).1
  let o' : GameObject := { o with status := { o.status with renowned := true } }
  have hslot' : g'.objects[i]'hi' = o' := by
    simpa only [g', o', hobjAt] using hslot
  have hidsEq : ∀ (k : Nat) (hk : k < g.objects.size) (hk' : k < g'.objects.size),
      (g'.objects[k]'hk').id = (g.objects[k]'hk).id := by
    intro k hk hk'
    by_cases hki : k = i
    · subst hki
      rw [hslot', hobjAt]
    · rw [hother k hk hk' hki]
  have hidx' : g'.findObjectIdx? o.id = some i := by
    have hsi : g'.stateIndex.objCount = g.stateIndex.objCount ∧
        g'.stateIndex.objSlots = g.stateIndex.objSlots ∧
        g'.stateIndex.objOverflow = g.stateIndex.objOverflow := by
      have hpushObj : ∀ (g0 : Game) (ev : GameEvent),
          (g0.pushEvent ev).stateIndex.objCount = g0.stateIndex.objCount ∧
          (g0.pushEvent ev).stateIndex.objSlots = g0.stateIndex.objSlots ∧
          (g0.pushEvent ev).stateIndex.objOverflow = g0.stateIndex.objOverflow := by
        intro g0 ev
        unfold pushEvent
        dsimp only
        split
        · exact StateIndex.recordEvent_objFields g0.stateIndex ev g0.events.size
        · exact StateIndex.rebuildEvents_objFields g0.stateIndex (g0.events.push ev)
      have hfilt : (#[o].filter (·.isOnBattlefield)) = #[o] := by
        apply Array.ext'
        simp [hbf]
      have hres := resolveLiveObjects_this_live_rn g ctx o.id o hsrc hlki hlive
      let snap : EventObject := { g.snapshot o with renowned := true }
      let ev0 : GameEvent := GameEvent.designation g.turnNumber snap .renowned true (cause := interpCause g ctx)
      let rc := g.resolveCauseInBatch bc? (interpCause g ctx)
      let e' : GameEvent :=
        GameEvent.rules g.turnNumber (.permanent (.designation snap .renowned true)) rc.1 (some batchId)
      let gPush := g.pushEvent e'
      let gMeta : Game :=
        { gPush with
          nextBatchId := max gPush.nextBatchId (batchId.raw + 1)
          currentBatch := gPush.currentBatch.map (fun (bid, _) => (bid, rc.2.2)) }
      let gApplied := gMeta.applyChange (.rules (.permanent (.designation snap .renowned true))) (some g.events.size)
      let g1 : Game :=
        match rc.2.1 with
        | some actualId => { gApplied with nextEffectId := max gApplied.nextEffectId (actualId.raw + 1) }
        | none => gApplied
      have hg' : g' = g1.logMsg s!"{g1.name o} becomes renowned" := by
        dsimp only [g']
        rw [execPermanent_setDesignation_renowned]
        dsimp only
        rw [hres, hfilt, ← Array.foldl_toList]
        simp only [List.foldl_cons, List.foldl_nil, hfind, hbf, hunren,
          Bool.not_true, Bool.false_or, beq_iff_eq, Bool.true_eq_false, ↓reduceIte]
        have hrec : g.record ev0 = g1 := by
          unfold record applyEvent
          dsimp only [ev0, GameEvent.designation]
          rw [hbatch]
          unfold applySingleRulesEventInBatch
          simp only [hbatch, Option.map_some, Option.join_some]
          rfl
        rw [show g.record (GameEvent.designation g.turnNumber { g.snapshot o with renowned := true } .renowned true (cause := interpCause g ctx)) = g1 from hrec]
      have hlogSi : (g1.logMsg s!"{g1.name o} becomes renowned").stateIndex.objCount = g1.stateIndex.objCount ∧
          (g1.logMsg s!"{g1.name o} becomes renowned").stateIndex.objSlots = g1.stateIndex.objSlots ∧
          (g1.logMsg s!"{g1.name o} becomes renowned").stateIndex.objOverflow = g1.stateIndex.objOverflow := by
        unfold logMsg change applyEngineEvent
        dsimp only [GameEvent.engine, GameEvent.change]
        have hlogApp : ∀ (gx : Game) (msg : String) (evI : Option Nat),
            (gx.applyChange (.engine (.logMsg msg)) evI).stateIndex = gx.stateIndex := by
          intro gx msg evI; unfold applyChange; rfl
        rw [hlogApp]
        exact hpushObj g1 _
      have hg1Si : g1.stateIndex = gApplied.stateIndex := by
        dsimp only [g1]; cases rc.2.1 <;> rfl
      have hgAppSi : gApplied.stateIndex = gMeta.stateIndex := by
        dsimp only [gApplied]
        rw [applyChange_permanent_designation_renowned, applyPermanentDesignationEvent_renowned]
        split <;> rfl
      have hgMetaSi : gMeta.stateIndex = gPush.stateIndex := rfl
      have hgPushSi := hpushObj g e'
      rw [hg']
      exact ⟨by rw [hlogSi.1, hg1Si, hgAppSi, hgMetaSi, hgPushSi.1],
             by rw [hlogSi.2.1, hg1Si, hgAppSi, hgMetaSi, hgPushSi.2.1],
             by rw [hlogSi.2.2, hg1Si, hgAppSi, hgMetaSi, hgPushSi.2.2]⟩
    exact (findObjectIdx?_eq_of_sameObjIds (g1 := g') (g2 := g) hsz
      (fun k hk => hidsEq k (hsz ▸ hk) hk) hsi.1 hsi.2.1 hsi.2.2 o.id).trans hidx
  have hfind' : g'.findObject? o.id = some o' := by
    unfold Game.findObject?
    rw [hidx']
    dsimp only
    rw [Array.getElem?_eq_getElem hi', hslot']
  have hnotPhased : o.status.phasedOut = false := by
    unfold GameObject.isOnBattlefield at hbf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbf
    exact hbf.2
  have hlive' : g'.findLiveSourceObject? o.id = some o' := by
    unfold findLiveSourceObject?
    rw [hfind']
    dsimp only [o']
    simp [hnotPhased]
  have hfail :
      g'.triggerInterveningHolds controller (KeywordAbility.renownTrigger m) (some o.id) #[] none
        (g'.resolvingAbilityObject?.bind (·.triggerCauseId))
        (g'.resolvingAbilityObject?.bind (·.triggerCauseStatus)) = false :=
    triggerInterveningHolds_renown_already_renowned_false g' controller m o' #[] none
      (g'.resolvingAbilityObject?.bind (·.triggerCauseId))
      (g'.resolvingAbilityObject?.bind (·.triggerCauseStatus))
      hlive' hnotLki rfl
  refine ⟨hlive', hfail, ?_⟩
  exact applyTriggeredAbility_renown_intervening_false g' controller m (some o.id) #[] #[] none none "" hfail

/-! ### 10. CR 702.112b / CR 603.2 — `"becomes renowned"` Watcher Trigger Matching (`TriggerPattern.becomesDesignation _ .renowned`) -/

theorem TriggerPattern.becomesDesignation_renowned_flattenDisjuncts (subj : ObjectPred) :
    (TriggerPattern.becomesDesignation subj .renowned).flattenDisjuncts =
      #[(TriggerPattern.becomesDesignation subj .renowned, #[])] := rfl

theorem TriggerPattern.becomesDesignation_renowned_usesLookBack_false (subj : ObjectPred) :
    (TriggerPattern.becomesDesignation subj .renowned).usesLookBack = false := rfl

theorem TriggerPattern.becomesDesignation_renowned_isAttackTrigger_false (subj : ObjectPred) :
    (TriggerPattern.becomesDesignation subj .renowned).isAttackTrigger = false := rfl

theorem TriggerPattern.becomesDesignation_renowned_outerWhenConds_empty (subj : ObjectPred) :
    (TriggerPattern.becomesDesignation subj .renowned).outerWhenConds = #[] := rfl

theorem TriggerPattern.becomesDesignation_renowned_defaultWord_this :
    (TriggerPattern.becomesDesignation (.sameAs .this) .renowned).defaultWord = .when := rfl

theorem TriggerPattern.becomesDesignation_renowned_label (subj : ObjectPred) :
    (TriggerPattern.becomesDesignation subj .renowned).label = "becomes-renowned trigger" := rfl

/-- CR 702.112b / CR 603.2: `patternCouldMatchMask` for `.becomesDesignation subj .renowned`
is controlled solely by `m.hasDesignation`. -/
theorem patternCouldMatchMask_becomesDesignation_renowned (m : BatchEventMask)
    (subj : ObjectPred) :
    patternCouldMatchMask m (.becomesDesignation subj .renowned) = m.hasDesignation := rfl

/-- CR 702.112b / CR 603.2: An empty event batch has `hasDesignation = false`. -/
theorem batchEventMask_ofBatch_empty_hasDesignation_false_rn (hasControlLost : Bool) :
    (BatchEventMask.ofBatch #[] hasControlLost).hasDesignation = false := rfl

/-- CR 702.112b / CR 603.2: A singleton batch containing a `.renowned` designation event sets
`hasDesignation = true` and passes `patternCouldMatchMask`. -/
theorem batchEventMask_ofBatch_designation_renowned (turn : Nat) (eo : EventObject)
    (gained : Bool) (cause : EventCause) (bid? : Option BatchId) (hasControlLost : Bool) :
    (BatchEventMask.ofBatch
      #[GameEvent.rules turn (.permanent (.designation eo .renowned gained)) cause bid?]
      hasControlLost).hasDesignation = true := rfl

theorem patternCouldMatchMask_designation_renowned (turn : Nat) (eo : EventObject)
    (gained : Bool) (cause : EventCause) (bid? : Option BatchId)
    (hasControlLost : Bool) (subj : ObjectPred) :
    patternCouldMatchMask
      (BatchEventMask.ofBatch
        #[GameEvent.rules turn (.permanent (.designation eo .renowned gained)) cause bid?]
        hasControlLost)
      (.becomesDesignation subj .renowned) = true := rfl

/-- CR 702.112b / CR 603.2: A bare `+1/+1` counter-placement event (`GameEvent.counters`) does
NOT set `hasDesignation` and never matches `.becomesDesignation subj .renowned` (external `+1/+1`
counters do not make a permanent renowned). -/
theorem batchEventMask_ofBatch_counters_no_designation_rn (turn : Nat) (byPlayer : Option PlayerId)
    (eo : EventObject) (k : CounterKind) (n : Nat) (cause : EventCause)
    (hasControlLost : Bool) (subj : ObjectPred) :
    let m := BatchEventMask.ofBatch #[GameEvent.counters turn byPlayer eo k n (cause := cause)] hasControlLost
    m.hasDesignation = false ∧
    patternCouldMatchMask m (.becomesDesignation subj .renowned) = false := by
  have hm : (BatchEventMask.ofBatch #[GameEvent.counters turn byPlayer eo k n (cause := cause)] hasControlLost).hasDesignation = false := by
    unfold BatchEventMask.ofBatch GameEvent.counters
    rw [← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil, Bool.false_eq_true, ↓reduceIte]
    dsimp only [GameEvent.change]
    split <;> rfl
  exact ⟨hm, hm⟩

private theorem foldl_fst_const_rest_rn {α β γ : Type} (l : List α) (a : β) (c : γ) (f : β → α → β) :
    (l.foldl (fun (st : β × γ) x => (f st.1 x, st.2)) (a, c)).1 = l.foldl f a := by
  induction l generalizing a with
  | nil => rfl
  | cons x rest ih => exact ih (f a x)

private def renownDesignationEventStep (post : Game) (src : GameObject) (srcCtrl : PlayerId)
    (subj : ObjectPred) (matchCtx? : Option TriggerMatchCtx)
    (batch : Array GameEvent) (hits : Array TriggerMatchPayload) (eIdx : Nat) :
    Array TriggerMatchPayload :=
  match batch[eIdx]? with
  | none => hits
  | some e =>
    match e.change with
    | .rules (.permanent (.designation eo d true)) =>
      if !eo.phasedOut && d.tag == .renowned then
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

private theorem matchPermanentStatePattern_becomesDesignation_renowned_eq_foldl
    (pre : GameSnapshot) (post board : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (ab : TriggeredAbility) (subj : ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post batch board src srcCtrl ab
      (.becomesDesignation subj .renowned) controlLostList countIntoLk matchCtx? =
      (List.range' 0 batch.size 1).foldl
        (renownDesignationEventStep post src srcCtrl subj matchCtx? batch) #[] := by
  unfold matchPermanentStatePattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrange0 : List.range' [0:batch.size].start [0:batch.size].size [0:batch.size].step =
      List.range' 0 batch.size 1 := by
    simp [Std.Legacy.Range.size]
  rw [hrange0]
  let step3 := fun (st : Array TriggerMatchPayload × Array ObjectId × Array ObjectId) (eIdx : Nat) =>
    (renownDesignationEventStep post src srcCtrl subj matchCtx? batch st.1 eIdx, st.2)
  have hbind : ∀ {α β : Type} (m : Id α) (a : α) (k : α → Id β),
      m = pure a → (Bind.bind m k).run = (k a).run := fun _ _ _ hm => by
    rw [hm]; rfl
  refine (hbind _ ((List.range' 0 batch.size 1).foldl step3 (#[], #[], #[])) _ ?_).trans
    (foldl_fst_const_rest_rn _ #[] (#[], #[]) _)
  rw [← forIn_list_foldl_id_rn]
  congr 1
  funext eIdx st
  rcases st with ⟨hits, tapped, counterPut⟩
  dsimp only [step3, renownDesignationEventStep]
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

/-- CR 702.112b / CR 603.2: On an empty batch, `matchPermanentStatePattern` and
`matchAtomicPattern` for `.becomesDesignation subj .renowned` return `#[]`. -/
theorem matchPermanentStatePattern_becomesDesignation_renowned_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post #[] board src srcCtrl ab
      (.becomesDesignation subj .renowned) controlLostList countIntoLk matchCtx? = #[] := by
  rw [matchPermanentStatePattern_becomesDesignation_renowned_eq_foldl]
  rfl

theorem matchAtomicPattern_becomesDesignation_renowned_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post #[] board src srcCtrl ab
      (.becomesDesignation subj .renowned) controlLostList matchCtx? = #[] := by
  unfold matchAtomicPattern
  dsimp only
  rw [matchPermanentStatePattern_becomesDesignation_renowned_empty]
  rfl

private theorem matchPermanentStatePattern_becomesDesignation_renowned_singleton
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (e : GameEvent)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post #[e] board src srcCtrl ab
      (.becomesDesignation subj .renowned) controlLostList countIntoLk matchCtx? =
      renownDesignationEventStep post src srcCtrl subj matchCtx? #[e] #[] 0 := by
  rw [matchPermanentStatePattern_becomesDesignation_renowned_eq_foldl]
  rfl

/-- CR 702.112b / CR 603.2: On a singleton batch recording a phased-in `.renowned` designation
gain (`gained = true`, `eo.phasedOut = false`), `matchPermanentStatePattern` for
`.becomesDesignation subj .renowned` yields one trigger payload when `subj` holds. -/
theorem matchPermanentStatePattern_becomesDesignation_renowned_singleton_hit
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
      #[GameEvent.rules turn (.permanent (.designation eo .renowned true)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .renowned)
      controlLostList countIntoLk matchCtx? =
      #[{ eventIdx := 0
          cause := some dObj
          causeController := (post.controllerOf dObj).orElse (fun _ => eo.controller)
          groupPlayer? := (post.controllerOf dObj).orElse (fun _ => eo.controller)
          groupSourceId? := some dObj.id }] := by
  rw [matchPermanentStatePattern_becomesDesignation_renowned_singleton]
  unfold renownDesignationEventStep
  have h0 : (#[GameEvent.rules turn (.permanent (.designation eo .renowned true)) cause bid?])[0]? =
      some (GameEvent.rules turn (.permanent (.designation eo .renowned true)) cause bid?) := rfl
  rw [h0]
  dsimp only [GameEvent.change, PermanentDesignation.tag]
  have htag : (PermanentDesignationTag.renowned == PermanentDesignationTag.renowned) = true := rfl
  simp only [hphased, Bool.not_false, Bool.true_and, htag, ↓reduceIte, hpred]
  rfl

/-- CR 702.112b / CR 603.2: When `subj` fails on the post-event object, a `.renowned` designation
gain produces `#[]`. -/
theorem matchPermanentStatePattern_becomesDesignation_renowned_singleton_miss
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (eo : EventObject) (cause : EventCause) (bid? : Option BatchId)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hpred : post.evalTriggerPred src srcCtrl (findTriggerEventObj post eo) subj
      (matchCtx? := matchCtx?) = false) :
    matchPermanentStatePattern pre post
      #[GameEvent.rules turn (.permanent (.designation eo .renowned true)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .renowned)
      controlLostList countIntoLk matchCtx? = #[] := by
  rw [matchPermanentStatePattern_becomesDesignation_renowned_singleton]
  unfold renownDesignationEventStep
  have h0 : (#[GameEvent.rules turn (.permanent (.designation eo .renowned true)) cause bid?])[0]? =
      some (GameEvent.rules turn (.permanent (.designation eo .renowned true)) cause bid?) := rfl
  rw [h0]
  dsimp only [GameEvent.change, PermanentDesignation.tag]
  have htag : (PermanentDesignationTag.renowned == PermanentDesignationTag.renowned) = true := rfl
  cases hph : eo.phasedOut with
  | true => rfl
  | false =>
    simp only [Bool.not_false, Bool.true_and, htag, ↓reduceIte, hpred, Bool.false_eq_true]

/-- CR 702.112b / CR 603.2: A `gained = false` designation event never matches
`.becomesDesignation subj .renowned`. -/
theorem matchPermanentStatePattern_becomesDesignation_renowned_false_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (eo : EventObject) (cause : EventCause) (bid? : Option BatchId)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post
      #[GameEvent.rules turn (.permanent (.designation eo .renowned false)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .renowned)
      controlLostList countIntoLk matchCtx? = #[] := by
  rw [matchPermanentStatePattern_becomesDesignation_renowned_singleton]
  rfl

/-- CR 702.112b / CR 603.2: A non-`.renowned` designation event (`d ≠ .renowned`) never matches
`.becomesDesignation subj .renowned`. -/
theorem matchPermanentStatePattern_becomesDesignation_renowned_other_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (eo : EventObject) (d : PermanentDesignation) (hd : d ≠ .renowned)
    (gained : Bool) (cause : EventCause) (bid? : Option BatchId)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post
      #[GameEvent.rules turn (.permanent (.designation eo d gained)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .renowned)
      controlLostList countIntoLk matchCtx? = #[] := by
  have htag : (d.tag == .renowned) = false := by
    cases d <;> first | exact absurd rfl hd | rfl
  rw [matchPermanentStatePattern_becomesDesignation_renowned_singleton]
  cases gained with
  | false => rfl
  | true =>
    unfold renownDesignationEventStep
    have h0 : (#[GameEvent.rules turn (.permanent (.designation eo d true)) cause bid?])[0]? =
        some (GameEvent.rules turn (.permanent (.designation eo d true)) cause bid?) := rfl
    rw [h0]
    dsimp only [GameEvent.change]
    simp only [htag, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- CR 702.112b / CR 702.26b / CR 603.2: A phased-out snapshot (`eo.phasedOut = true`) never
matches `.becomesDesignation subj .renowned`. -/
theorem matchPermanentStatePattern_becomesDesignation_renowned_phasedOut_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (eo : EventObject) (cause : EventCause) (bid? : Option BatchId)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hphased : eo.phasedOut = true) :
    matchPermanentStatePattern pre post
      #[GameEvent.rules turn (.permanent (.designation eo .renowned true)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .renowned)
      controlLostList countIntoLk matchCtx? = #[] := by
  rw [matchPermanentStatePattern_becomesDesignation_renowned_singleton]
  unfold renownDesignationEventStep
  have h0 : (#[GameEvent.rules turn (.permanent (.designation eo .renowned true)) cause bid?])[0]? =
      some (GameEvent.rules turn (.permanent (.designation eo .renowned true)) cause bid?) := rfl
  rw [h0]
  dsimp only [GameEvent.change]
  simp only [hphased, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- CR 702.112b / CR 603.2: A bare `+1/+1` counter-placement event never matches
`.becomesDesignation subj .renowned`. -/
theorem matchPermanentStatePattern_becomesDesignation_renowned_counters_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (byPlayer : Option PlayerId) (eo : EventObject) (k : CounterKind) (n : Nat)
    (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post
      #[GameEvent.counters turn byPlayer eo k n (cause := cause)]
      board src srcCtrl ab (.becomesDesignation subj .renowned)
      controlLostList countIntoLk matchCtx? = #[] := by
  rw [matchPermanentStatePattern_becomesDesignation_renowned_singleton]
  rfl

/-- CR 702.112b / CR 603.2: Under `.perOccurrence` grouping, `matchAtomicPattern` for
`.becomesDesignation subj .renowned` on a matching singleton `.renowned` gain batch returns the
exact singleton `TriggerMatchPayload`. -/
theorem matchAtomicPattern_becomesDesignation_renowned_singleton_perOccurrence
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
      #[GameEvent.rules turn (.permanent (.designation eo .renowned true)) cause bid?]
      board src srcCtrl ab (.becomesDesignation subj .renowned)
      controlLostList matchCtx? =
      #[{ eventIdx := 0
          cause := some dObj
          causeController := (post.controllerOf dObj).orElse (fun _ => eo.controller)
          groupPlayer? := (post.controllerOf dObj).orElse (fun _ => eo.controller)
          groupSourceId? := some dObj.id }] := by
  unfold matchAtomicPattern
  dsimp only
  rw [matchPermanentStatePattern_becomesDesignation_renowned_singleton_hit
    pre post board src srcCtrl ab subj turn eo cause bid? controlLostList _ matchCtx? hphased hpred]
  rw [hgrp]
  rfl

/-- CR 702.112b: Evaluating `ObjectPred.hasDesignation .renowned` in `Game.evalTriggerPred` reads
solely `target.status.renowned`, regardless of `matchCtx?`. -/
theorem evalTriggerPred_hasDesignation_renowned (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.hasDesignation .renowned) triggerSubject? matchCtx? =
      target.status.renowned := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore
    exact EvalExpr.evalObjectPredWith_hasDesignation_renowned _ g _ (.live target) {}
  | some mc =>
    unfold evalTriggerPred
    exact EvalExpr.evalObjectPredWith_hasDesignation_renowned _ g _ (.live target) {}

/-! ### 11. CR 702.112a–b / CR 122.1a / CR 514.2 / CR 613.4c–d / CR 704.5q — Counter Reducers, Layer 7c–7d P/T, Cleanup Persistence & Annihilation Preserving `renowned` -/

private theorem setCounterEventIdx_status_rn (o : GameObject) (k : CounterKind) (idx : Nat) :
    (o.setCounterEventIdx k idx).status = o.status := by
  unfold GameObject.setCounterEventIdx
  split <;> rfl

private theorem eraseCounterEventIdx_status_rn (o : GameObject) (k : CounterKind) :
    (o.eraseCounterEventIdx k).status = o.status := by
  unfold GameObject.eraseCounterEventIdx
  split <;> rfl

private theorem findEventObjectIdx?_lt_rn (g : Game) (id? : Option ObjectId) (i : Nat)
    (h : findEventObjectIdx? g id? = some i) : i < g.objects.size :=
  g.option_bind_findObjectIdx?_lt id? i h

/-- CR 122.1 / CR 702.112a–b: Applying `applyPermanentCounterEvent` for
`(.object eo, .plusOnePlusOne, .put n)` when `findEventObjectIdx? g eo.id = some i` increases
`status.plusOnePlusOne` at index `i` by exact `n`, preserves `status.renowned`, preserves every
other counter kind `k ≠ .plusOnePlusOne`, preserves `objects.size`, `players`, `activeEffects`,
and leaves every other object `j ≠ i` unchanged. -/
theorem applyPermanentCounterEvent_put_plusOnePlusOne_rn (g : Game) (eo : EventObject)
    (n : Nat) (evIdx? : Option Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := applyPermanentCounterEvent g (.object eo) .plusOnePlusOne (.put n) evIdx?
    have hi : i < g.objects.size := findEventObjectIdx?_lt_rn g eo.id i hfind
    g'.objects.size = g.objects.size ∧
    g'.players = g.players ∧
    g'.activeEffects = g.activeEffects ∧
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.plusOnePlusOne = (g.objects[i]'hi).status.plusOnePlusOne + n ∧
      (g'.objects[i]'hi').status.renowned = (g.objects[i]'hi).status.renowned ∧
      (∀ k : CounterKind, k ≠ .plusOnePlusOne →
        (g'.objects[i]'hi').status.counterCount k = (g.objects[i]'hi).status.counterCount k) ∧
      (∀ (j : Nat) (hj : j < g.objects.size) (hj' : j < g'.objects.size),
        j ≠ i → g'.objects[j]'hj' = g.objects[j]'hj) := by
  have hi : i < g.objects.size := findEventObjectIdx?_lt_rn g eo.id i hfind
  unfold applyPermanentCounterEvent
  dsimp only
  split
  next i' h' =>
    have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
    subst heq
    dsimp only
    refine ⟨by simp [Game.setObjectAt], rfl, rfl, by simp [Game.setObjectAt, hi], ?_, ?_, ?_, ?_⟩
    · simp only [Game.setObjectAt, Array.getElem_set_self]
      cases evIdx? with
      | none =>
        simp [Status.plusOnePlusOne, Status.applyCounterDelta, CounterBag.add_count]
      | some idx =>
        dsimp only
        split <;>
          simp [setCounterEventIdx_status_rn, Status.plusOnePlusOne, Status.applyCounterDelta, CounterBag.add_count]
    · simp only [Game.setObjectAt, Array.getElem_set_self]
      cases evIdx? with
      | none => rfl
      | some idx =>
        dsimp only
        split <;> simp [setCounterEventIdx_status_rn, Status.applyCounterDelta]
    · intro k hk
      simp only [Game.setObjectAt, Array.getElem_set_self]
      cases evIdx? with
      | none =>
        simp [Status.counterCount, Status.applyCounterDelta, CounterBag.add_count, hk]
      | some idx =>
        dsimp only
        split <;>
          simp [setCounterEventIdx_status_rn, Status.counterCount, Status.applyCounterDelta, CounterBag.add_count, hk]
    · intro j hj hj' hne
      simp only [Game.setObjectAt]
      exact Array.getElem_set_ne hi hj (Ne.symm hne)
  next h' =>
    exact absurd (h'.symm.trans hfind) (by simp)

/-- CR 702.112a / CR 122.1a / CR 613.4c–d: `+1/+1` counters placed by Renown contribute `+1/+1`
each in Layer 7c BEFORE any Layer 7d P/T-switching effect (`snapshotPT`, `power`, `toughness`). -/
theorem snapshotPT_renown_layer7c_7d (g : Game) (o : GameObject)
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
      (src.attachedTo == some o.id → src.status.hone = 0) ∧ src.printed.isRoomCard = false)
    (honly : ∀ p ∈ g.activeEffects, TriggerCombatShared.isEotObjectPtOrSwitchEffect p.2 = true) :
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

/-- CR 514.2 / CR 702.112a–b: Expiring continuous effects at cleanup does not touch `g.objects`,
so both `+1/+1` counters placed by Renown and `status.renowned` persist across turns. -/
theorem applyContinuousEffectEvent_expired_preserves_renown_rn (g : Game) (eid : EffectId) :
    (g.applyContinuousEffectEvent (.expired eid)).objects = g.objects := by
  unfold applyContinuousEffectEvent
  dsimp only
  split <;> rfl

/-- CR 514.2 / CR 702.112a–b: Clearing saddled designations during cleanup preserves both
`status.plusOnePlusOne` and `status.renowned` on every object. -/
theorem applyPermanentEvent_clearSaddled_preserves_renown_rn (g : Game)
    (eo : EventObject) (evIdx? : Option Nat) (j : Nat) (hj : j < g.objects.size) :
    let g' := applyPermanentEvent g (.designation eo .saddled false) evIdx?
    ∃ hj' : j < g'.objects.size,
      (g'.objects[j]'hj').status.plusOnePlusOne = (g.objects[j]'hj).status.plusOnePlusOne ∧
      (g'.objects[j]'hj').status.renowned = (g.objects[j]'hj).status.renowned := by
  unfold applyPermanentEvent applyPermanentDesignationEvent
  dsimp only
  split
  next i h =>
    have hi : i < g.objects.size := findEventObjectIdx?_lt_rn g eo.id i h
    let o := g.objects[i]'hi
    let o' : GameObject := { o with status := { o.status with saddled := false } }
    have hj' : j < (g.setObjectAt i o' hi rfl rfl).objects.size := by
      simp [Game.setObjectAt, hj]
    refine ⟨hj', ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji
        change ((g.setObjectAt j o' hi rfl rfl).objects[j]'hj').status.plusOnePlusOne =
          (g.objects[j]'hj).status.plusOnePlusOne
        simp only [Game.setObjectAt, Array.getElem_set_self]
        rfl
      · change ((g.setObjectAt i o' hi rfl rfl).objects[j]'hj').status.plusOnePlusOne =
          (g.objects[j]'hj).status.plusOnePlusOne
        simp only [Game.setObjectAt]
        rw [Array.getElem_set_ne hi hj (Ne.symm hji)]
    · by_cases hji : j = i
      · subst hji
        change ((g.setObjectAt j o' hi rfl rfl).objects[j]'hj').status.renowned =
          (g.objects[j]'hj).status.renowned
        simp only [Game.setObjectAt, Array.getElem_set_self]
        rfl
      · change ((g.setObjectAt i o' hi rfl rfl).objects[j]'hj').status.renowned =
          (g.objects[j]'hj).status.renowned
        simp only [Game.setObjectAt]
        rw [Array.getElem_set_ne hi hj (Ne.symm hji)]
  next =>
    exact ⟨hj, rfl, rfl⟩

/-- CR 704.5q / CR 122.1a / CR 702.112a–b: Pairwise CR 704.5q annihilation removes
`k = Nat.min s.plusOnePlusOne s.minusOneMinusOne` of both `.plusOnePlusOne` and `.minusOneMinusOne`
counters from `s`, leaving at least one count at `0`, preserving the exact net Layer 7c P/T offset,
preserving every other counter kind, AND preserving `s'.renowned = s.renowned` (removing counters
never clears the renowned designation per CR 702.112b). -/
theorem status_counterAnnihilation_704_5q_rn (s : Status) :
    let k := Nat.min s.plusOnePlusOne s.minusOneMinusOne
    let s' := (s.applyCounterDelta .plusOnePlusOne (.removed k)).applyCounterDelta
      .minusOneMinusOne (.removed k)
    s'.plusOnePlusOne = s.plusOnePlusOne - k ∧
    s'.minusOneMinusOne = s.minusOneMinusOne - k ∧
    (s'.plusOnePlusOne = 0 ∨ s'.minusOneMinusOne = 0) ∧
    (s'.plusOnePlusOne : Int) - (s'.minusOneMinusOne : Int) =
      (s.plusOnePlusOne : Int) - (s.minusOneMinusOne : Int) ∧
    s'.renowned = s.renowned ∧
    (∀ ck : CounterKind, ck ≠ .plusOnePlusOne → ck ≠ .minusOneMinusOne →
      s'.counterCount ck = s.counterCount ck) := by
  intro k s'
  have hne : CounterKind.plusOnePlusOne ≠ CounterKind.minusOneMinusOne := by decide
  have hplus : s'.plusOnePlusOne = s.plusOnePlusOne - k := by
    dsimp only [s', Status.plusOnePlusOne, Status.applyCounterDelta]
    rw [CounterBag.sub_count]
    simp only [hne, ↓reduceIte]
    rw [CounterBag.sub_count]
    simp
  have hminus : s'.minusOneMinusOne = s.minusOneMinusOne - k := by
    dsimp only [s', Status.minusOneMinusOne, Status.applyCounterDelta]
    rw [CounterBag.sub_count]
    simp only [↓reduceIte]
    rw [CounterBag.sub_count]
    simp [Ne.symm hne]
  refine ⟨hplus, hminus, ?_, ?_, rfl, ?_⟩
  · rw [hplus, hminus]
    by_cases hle : s.plusOnePlusOne ≤ s.minusOneMinusOne
    · left
      have hk : k = s.plusOnePlusOne := Nat.min_eq_left hle
      rw [hk, Nat.sub_self]
    · right
      have hk : k = s.minusOneMinusOne := Nat.min_eq_right (Nat.le_of_not_le hle)
      rw [hk, Nat.sub_self]
  · rw [hplus, hminus]
    by_cases hle : s.plusOnePlusOne ≤ s.minusOneMinusOne
    · have hk : k = s.plusOnePlusOne := Nat.min_eq_left hle
      rw [hk]
      omega
    · have hk : k = s.minusOneMinusOne := Nat.min_eq_right (Nat.le_of_not_le hle)
      rw [hk]
      omega
  · intro ck h1 h2
    dsimp only [s', Status.counterCount, Status.applyCounterDelta]
    rw [CounterBag.sub_count]
    simp only [h2, ↓reduceIte]
    rw [CounterBag.sub_count]
    simp [h1]

/-- CR 704.5q / CR 702.112b: Applying pairwise CR 704.5q counter removal (`+1/+1` then `-1 / -1`)
through `applyPermanentCounterEvent` preserves `status.renowned` on every permanent—even when all
`+1/+1` counters are annihilated to `0`, a renowned permanent remains renowned and cannot trigger
Renown again. -/
theorem applyPermanentCounterEvent_annihilate_704_5q_preserves_renowned_rn (g : Game)
    (eo : EventObject) (k : Nat) (evIdx1 evIdx2 : Option Nat) :
    let g1 := applyPermanentCounterEvent g (.object eo) .plusOnePlusOne (.removed k) evIdx1
    let g2 := applyPermanentCounterEvent g1 (.object eo) .minusOneMinusOne (.removed k) evIdx2
    PreservesRenowned g g2 :=
  (applyPermanentCounterEvent_preserves_renowned g (.object eo) .plusOnePlusOne (.removed k) evIdx1).trans
    (applyPermanentCounterEvent_preserves_renowned _ (.object eo) .minusOneMinusOne (.removed k) evIdx2)

end Game
end Mtg.Engine
