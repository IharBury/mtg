import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Turns
import Mtg.Engine.Proofs.LayersEvalExprCore
import Mtg.Engine.Proofs.RulesProvokeLayer6

/-!
# CR 702.39 Provoke Trigger-Matching, Defending-Player Targeting, Blocking-Requirement Multiplicity, End-of-Combat Expiry & Untap Proofs (`Mtg.Engine.Proofs.RulesProvoke`)

Re-exports `Mtg.Engine.Proofs.RulesProvokeLayer6` (CR 702.39a AST / `MechanicKeyword.provoke`
& `SimpleKeyword.mechanic .provoke` metadata & parsing / `KeywordTag` matching /
`KeywordAbility.expand` producing `provokeTrigger` / Layer-3 text-change invariance, CR 702.39b
cumulative keyword multiplicity & `expandedKeywordTriggers` bijection with `provokeCount`,
CR 122.1b absence of provoke keyword counters, and CR 613.1f Layer-6 / LKI / face-down /
snapshot consistency) and proves the CR 702.39a–b runtime trigger, combat, defending-player
targeting, blocking-requirement multiplicity, end-of-combat expiry, and untap semantics
(`Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`,
`Game/State/ZoneReducers.lean`, `Game/Layers/EvalExprCore.lean`,
`Game/Layers/CombatQueries.lean`, `Game/Turns.lean`, `Game/Pumps.lean`):

- **CR 702.39a / CR 506.3 / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 / CR 509.1g–h /
  CR 509.3c / CR 603.2 / CR 603.2c / CR 603.10 (Disjunct flattening, `BatchEventMask`, and
  `"attacks"` pattern matching)**:
  - `provokeTrigger.pattern.flattenDisjuncts` yields the single unconditional (`whenConds = #[]`),
    non-look-back (`usesLookBack = false`, CR 603.10), attack-trigger (`isAttackTrigger = true`,
    CR 508.3a / 603.2d) atomic pattern `.attacks (.sameAs .this)`, with
    `triggerUsesEventAmount = false`.
  - `patternCouldMatchMask` tests `m.hasAttack`, and
    `(BatchEventMask.ofBatch batch hcl).hasAttack = true` iff `batch` contains at least one
    `.rules (.combat (.attackersDeclared _ _))` event—so `becameAttacking` (CR 508.3a / 508.4:
    creatures put onto the battlefield attacking without being declared as attackers never trigger
    Provoke), `blockersDeclared` (CR 509.1g), `becameBlocked` (CR 509.1h), `addedBlockers`
    (CR 509.3c), `remainedUnblocked` (CR 509.1h), and `removedFromCombat` (CR 506.4) never pass
    the batch mask.
  - Exact `evalTriggerPred` evaluation of `.sameAs .this` (`src.id == target.id`),
    `applyBatchGrouping .perOccurrence` identity (CR 603.2c), and exact `matchCombatPattern` /
    `matchAtomicPattern` characterizations for `provokeTrigger`:
    - Fires once on `attackersDeclared` whenever `src` is declared as an attacker—whether
      attacking a player, a planeswalker, or a battle (CR 506.3 / 508.1m / 508.3a), and
      whether attacking alone or alongside any number of other declared attackers.
    - Returns `#[]` when `src.id` is not among the declared attackers, on `becameAttacking`
      (CR 508.3a / 508.4), and on every non-`attackersDeclared` event.
    - Across any batch, hit count equals the exact number of matching declarations across all
      `attackersDeclared` events in `batch`.
- **CR 702.39a–b / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 /
  CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d (Zone scope, unconditional firing, trigger
  doubling, departed-player filtering & combat reducers)**:
  - `provokeTrigger.activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6) and
    unconditional `triggerConditionHolds = true` (CR 603.4).
  - CR 603.2d `extraTriggerCopies` on `attackersDeclared`: non-battlefield non-emblem sources
    receive `0` extra copies; attack-trigger doublers (`.attackedWith ..`, CR 508.3a / 603.2d) DO
    add `≥ extra` copies when a declared attacker matches; damage-only doublers (`.dealtDamage ..`)
    contribute `0` extra copies; event-agnostic permanent doublers (`evPat? = none`) and active
    `.gameRule (.extraTrigger source.id extra) d` effects add `≥ extra` copies.
  - CR 800.4d `enqueueWaitingTriggers` drops waiting triggers whose controller has left the game.
  - CR 110.1 / 702.26b `battlefield` excludes phased-out permanents, and `applyCombatEvent`
    reducers for `.attackersDeclared`, `.becameAttacking`, and `.removedFromCombat`.
- **CR 702.39a / CR 310.9d / CR 506.2 / CR 506.4c / CR 508.5 / CR 805.10e (Defending-player
  evaluation & target-domain player filter)**:
  - `EvalExpr.evalPlayerPredWith` on `.isDefendingPlayer` reduces to
    `(EvalExpr.evalDefendingPlayer ops g env).contains p`, and `matchesPlayerFilterWith` on
    `PlayerFilter.defendingPlayer` holds iff `p` is still in the game and in
    `evalDefendingPlayer`.
  - Exact `evalDefendingPlayer` theorems when a live unattached attacker `src` is attacking a
    living player `d` (`#[d]`, isolating the attacked player in 3P FFA and Two-Headed Giant per
    CR 508.5 / 805.10e), a living opponent's planeswalker (`#[dp]`), or a living opponent's
    protected battle (`#[dp]`, CR 310.9d), as well as departed attacker LKI (`#[p]`, CR 508.5).
- **CR 702.39a–b / CR 509.1c / CR 511.2 / CR 500.5 / CR 122.1d (Blocking-requirement multiplicity,
  end-of-combat expiry & untap guards)**:
  - `Game.mustBlockObjectTargets` preserves exact multiplicity across distinct active
    `.gameRule (.mustBlockObject bid aid) d` effects matching `bid = o.id` (CR 509.1c / 702.39b:
    `k` resolved Provoke requirements targeting `o` for attacker `aid` produce `k` entries in
    `mustBlockObjectTargets`), excludes effects for other blockers (`bid ≠ o.id`), and excludes
    expired/inactive effects (`durationActive d = false`).
  - CR 511.2 / 500.5 end-of-combat expiry predicate of `Game.expireAtPhaseEnd`:
    `.untilEndOfCombat` expires exclusively at `.combat` phase end (not `.beginning`,
    `.precombatMain`, `.postcombatMain`, or `.ending`), and `applyContinuousEffectEvent (.expired ..)`
    removes the expired `mustBlockObject` effect from `activeEffects`.
  - `Game.untapPermanent` and `Game.replaceUntap`: already-untapped permanents, non-battlefield /
    phased-out permanents, and permanents locked by `hostCantBecomeUntapped` are untouched no-ops
    emitting zero untap events, while a tapped permanent with a stun counter replaces the untap
    with removing a stun counter (CR 122.1d).
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdPv : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqEffectIdPv : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private theorem forIn_list_foldl_id_pv {α β : Type} (xs : List α) (init : β) (f : β → α → β) :
    (forIn xs init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init a)

private theorem forIn_array_foldl_id_pv {α β : Type} (arr : Array α) (init : β) (f : β → α → β) :
    (forIn arr init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (arr.foldl f init) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact forIn_list_foldl_id_pv arr.toList init f

private theorem foldArrayAttach_eq_init_pv {α β : Type} (f : ExprFold α)
    (xs : Array β) (acc : α) (step : α → (x : β) → x ∈ xs → α)
    (hstep : ∀ a x hx, step a x hx = a) :
    f.foldArrayAttach xs acc step = acc :=
  (ExprFold.foldArrayAttach_rel f (· = ·) (fun _ => rfl)
    (fun _ _ _ h1 h2 => h1.trans h2) xs acc step (fun a x hx => (hstep a x hx).symm)).symm

namespace Game

/-! ### 5. CR 702.39a / CR 506.3 / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 / CR 509.1g–h / CR 509.3c / CR 603.2 / CR 603.2c / CR 603.10 — Disjunct Flattening, Batch Mask & `"Attacks"` Pattern Matching -/

/-- CR 702.39a / CR 603.2: `provokeTrigger.pattern.flattenDisjuncts` yields the single
unconditional atomic branch `(.attacks (.sameAs .this), #[])`. -/
theorem provokeTrigger_flattenDisjuncts :
    KeywordAbility.provokeTrigger.pattern.flattenDisjuncts =
      #[(.attacks (.sameAs .this), #[])] := rfl

/-- CR 702.39a / CR 603.2: `provokeTrigger.pattern.flattenOr` yields the singleton
`#[.attacks (.sameAs .this)]`. -/
theorem provokeTrigger_flattenOr :
    KeywordAbility.provokeTrigger.pattern.flattenOr =
      #[.attacks (.sameAs .this)] := rfl

/-- CR 702.39a / CR 508.3a / CR 603.2 / CR 603.10: `.attacks (.sameAs .this)` is a non-look-back,
attack-trigger pattern (`usesLookBack = false`, `isAttackTrigger = true`) with no outer `when`
conditions. -/
theorem provoke_pattern_flags :
    (TriggerPattern.attacks (.sameAs .this)).usesLookBack = false ∧
    (TriggerPattern.attacks (.sameAs .this)).isAttackTrigger = true ∧
    (TriggerPattern.attacks (.sameAs .this)).outerWhenConds = #[] :=
  ⟨rfl, rfl, rfl⟩

/-- CR 702.39a: `provokeTrigger` does not reference `ValueExpr.eventAmount`, so
`triggerUsesEventAmount` evaluates to `false`. -/
theorem triggerUsesEventAmount_provoke :
    triggerUsesEventAmount KeywordAbility.provokeTrigger = false := by
  unfold triggerUsesEventAmount KeywordAbility.provokeTrigger KeywordAbility.provokeTargetDomain
  dsimp only [AstFold.foldOption, ExprFold.foldOption, Bool.false_or]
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
  have hzs : ef.foldZoneSetSpec false ZoneSetSpec.battlefield = false := by
    unfold ZoneSetSpec.battlefield
    rw [ExprFold.foldZoneSetSpec.eq_def]
    dsimp only
    rw [ExprFold.foldZoneOwnerSpec.eq_def]
    rfl
  have hdefPf : ef.foldPlayerFilter false PlayerFilter.defendingPlayer = false := by
    unfold PlayerFilter.defendingPlayer
    rw [ExprFold.foldPlayerFilter.eq_def]
    dsimp only [ef, id]
    rw [ExprFold.foldPlayerPred.eq_def]
    rfl
  have hdomPred : ef.foldObjectPred false
      (.all #[.hasType .creature, .controlledBy .defendingPlayer]) = false := by
    rw [ExprFold.foldObjectPred.eq_def]
    dsimp only [ef, id]
    apply foldArrayAttach_eq_init_pv
    intro a x hx
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · cases a <;> rw [ExprFold.foldObjectPred.eq_def] <;> rfl
    · cases a
      · rw [ExprFold.foldObjectPred.eq_def]; exact hdefPf
      · rw [ExprFold.foldObjectPred.eq_def]; rfl
  have hdom : f.foldTargetDomain false
      (.object .battlefield (.all #[.hasType .creature, .controlledBy .defendingPlayer])) = false := by
    rw [AstFold.foldTargetDomain.eq_def]
    change (let acc := ef.foldZoneSetSpec false ZoneSetSpec.battlefield
      if acc = true then acc
      else ef.foldObjectPred acc (.all #[.hasType .creature, .controlledBy .defendingPlayer])) = false
    dsimp only
    rw [hzs]
    simpa using hdomPred
  have hslot : f.foldTargetSlot false
      { domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .defendingPlayer]) } = false := by
    unfold AstFold.foldTargetSlot AstFold.foldOption ExprFold.foldOption
    change f.foldTargetDomain false
      (.object .battlefield (.all #[.hasType .creature, .controlledBy .defendingPlayer])) = false
    exact hdom
  have hts : f.foldTargetSpec false
      (TargetSpec.ofDomain (.object .battlefield (.all #[.hasType .creature, .controlledBy .defendingPlayer]))) = false := by
    unfold TargetSpec.ofDomain AstFold.foldTargetSpec AstFold.foldArray ExprFold.foldArray
    have hslots : ef.foldArrayAttach
        #[{ domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .defendingPlayer]) }]
        false (fun a x _ => f.foldTargetSlot a x) = false := by
      apply foldArrayAttach_eq_init_pv
      intro a x hx
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      cases a
      · exact hslot
      · unfold AstFold.foldTargetSlot AstFold.foldOption ExprFold.foldOption
        rw [AstFold.foldTargetDomain.eq_def]
        have hzsT : ef.foldZoneSetSpec true ZoneSetSpec.battlefield = true := by
          unfold ZoneSetSpec.battlefield
          rw [ExprFold.foldZoneSetSpec.eq_def]
          dsimp only
          rw [ExprFold.foldZoneOwnerSpec.eq_def]
          rfl
        change (let acc := ef.foldZoneSetSpec true ZoneSetSpec.battlefield
          if acc = true then acc else ef.foldObjectPred acc _) = true
        dsimp only
        rw [hzsT]; rfl
    have hcsc : ef.foldArrayAttach (#[] : Array CrossSlotConstraint) false
        (fun a x _ => f.foldCrossSlotConstraint a x) = false :=
      foldArrayAttach_eq_init_pv ef #[] false _ (fun _ _ hx => by simp at hx)
    change (if (ef.foldArrayAttach
        #[{ domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .defendingPlayer]) }]
        false (fun a x _ => f.foldTargetSlot a x)) = true
      then ef.foldArrayAttach
        #[{ domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .defendingPlayer]) }]
        false (fun a x _ => f.foldTargetSlot a x)
      else ef.foldArrayAttach (#[] : Array CrossSlotConstraint)
        (ef.foldArrayAttach
          #[{ domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .defendingPlayer]) }]
          false (fun a x _ => f.foldTargetSlot a x))
        (fun a x _ => f.foldCrossSlotConstraint a x)) = false
    rw [hslots]
    simpa using hcsc
  have hrule : f.foldRuleModification false
      (.combat (.mustBlockObject (.matching { zones := .battlefield, pred := .sameAs (.target 0) }) .this)) = false := by
    rw [AstFold.foldRuleModification.eq_def]
    unfold AstFold.foldStaticCombatRule
    have hsubj : f.foldStaticSubject false
        (.matching { zones := .battlefield, pred := .sameAs (.target 0) }) = false := by
      unfold AstFold.foldStaticSubject ExprFold.foldObjectFilter
      have hsame : ef.foldObjectPred false (.sameAs (.target 0)) = false := by
        rw [ExprFold.foldObjectPred.eq_def]; rfl
      change (if ef.foldZoneSetSpec false ZoneSetSpec.battlefield = true then
        ef.foldZoneSetSpec false ZoneSetSpec.battlefield
        else ef.foldObjectPred (ef.foldZoneSetSpec false ZoneSetSpec.battlefield) (.sameAs (.target 0))) = false
      rw [hzs]
      simpa using hsame
    have hthis : ef.foldObjectExpr false .this = false := by
      rw [ExprFold.foldObjectExpr.eq_def]; rfl
    change (if (f.foldStaticSubject false
          (.matching { zones := .battlefield, pred := .sameAs (.target 0) })) = true
      then f.foldStaticSubject false
          (.matching { zones := .battlefield, pred := .sameAs (.target 0) })
      else ef.foldObjectExpr (f.foldStaticSubject false
          (.matching { zones := .battlefield, pred := .sameAs (.target 0) })) .this) = false
    rw [hsubj]
    simpa using hthis
  have hstep1 : f.foldInstruction false
      (.installEffect (.applyRule .untilEndOfCombat
        (.combat (.mustBlockObject (.matching { zones := .battlefield, pred := .sameAs (.target 0) }) .this)))) = false := by
    rw [AstFold.foldInstruction.eq_def]
    change f.foldInstallEffectOp false (.applyRule .untilEndOfCombat
      (.combat (.mustBlockObject (.matching { zones := .battlefield, pred := .sameAs (.target 0) }) .this))) = false
    rw [AstFold.foldInstallEffectOp.eq_def]
    have hdur : ef.foldDurationExpr false .untilEndOfCombat = false := by
      rw [ExprFold.foldDurationExpr.eq_def]
    change (if ef.foldDurationExpr false .untilEndOfCombat = true then
      ef.foldDurationExpr false .untilEndOfCombat
      else f.foldRuleModification (ef.foldDurationExpr false .untilEndOfCombat)
        (.combat (.mustBlockObject (.matching { zones := .battlefield, pred := .sameAs (.target 0) }) .this))) = false
    rw [hdur]
    simpa using hrule
  have hstep2 : f.foldInstruction false (.permanent (.setTapped (.target 0) false)) = false := by
    rw [AstFold.foldInstruction.eq_def]
    change f.foldPermanentOp false (.setTapped (.target 0) false) = false
    rw [AstFold.foldPermanentOp.eq_def]
    dsimp only [AstFold.foldOption, ExprFold.foldOption]
    rw [ExprFold.foldObjectExpr.eq_def]; rfl
  have hseq : f.foldInstruction false
      (.seq #[
        .installEffect (.applyRule .untilEndOfCombat
          (.combat (.mustBlockObject (.matching { zones := .battlefield, pred := .sameAs (.target 0) }) .this))),
        .permanent (.setTapped (.target 0) false)]) = false := by
    rw [AstFold.foldInstruction.eq_def]
    dsimp only [AstFold.foldArray, ExprFold.foldArray]
    apply foldArrayAttach_eq_init_pv
    intro a x hx
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · cases a
      · exact hstep1
      · rw [AstFold.foldInstruction.eq_def]; rfl
    · cases a
      · exact hstep2
      · rw [AstFold.foldInstruction.eq_def]; rfl
  have hbody : f.foldInstruction false
      (.optional .you none
        (.seq #[
          .installEffect (.applyRule .untilEndOfCombat
            (.combat (.mustBlockObject (.matching { zones := .battlefield, pred := .sameAs (.target 0) }) .this))),
          .permanent (.setTapped (.target 0) false)])
        .noop) = false := by
    rw [AstFold.foldInstruction.eq_def]
    have hyou : ef.foldPlayerExpr false .you = false := by
      rw [ExprFold.foldPlayerExpr.eq_def]; rfl
    have hnoop : f.foldInstruction false .noop = false := by
      rw [AstFold.foldInstruction.eq_def]; rfl
    change (let acc := ef.foldPlayerExpr false .you;
      let acc := f.foldOption f.foldCostSpec acc none;
      let acc := if (acc || false) = true then acc else f.foldInstruction acc
        (.seq #[
          .installEffect (.applyRule .untilEndOfCombat
            (.combat (.mustBlockObject (.matching { zones := .battlefield, pred := .sameAs (.target 0) }) .this))),
          .permanent (.setTapped (.target 0) false)]);
      if acc = true then acc else f.foldInstruction acc .noop) = false
    dsimp only [AstFold.foldOption, ExprFold.foldOption]
    rw [hyou]
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, hseq, hnoop]
  change f.foldEffect false
    { targets := TargetSpec.ofDomain
        (.object .battlefield (.all #[.hasType .creature, .controlledBy .defendingPlayer]))
      body := .optional .you none
        (.seq #[
          .installEffect (.applyRule .untilEndOfCombat
            (.combat (.mustBlockObject (.matching { zones := .battlefield, pred := .sameAs (.target 0) }) .this))),
          .permanent (.setTapped (.target 0) false)])
        .noop } = false
  rw [AstFold.foldEffect.eq_def]
  change (if (f.foldTargetSpec false
        (TargetSpec.ofDomain (.object .battlefield (.all #[.hasType .creature, .controlledBy .defendingPlayer])))) = true
    then f.foldTargetSpec false
        (TargetSpec.ofDomain (.object .battlefield (.all #[.hasType .creature, .controlledBy .defendingPlayer])))
    else f.foldInstruction (f.foldTargetSpec false
        (TargetSpec.ofDomain (.object .battlefield (.all #[.hasType .creature, .controlledBy .defendingPlayer]))))
      (.optional .you none
        (.seq #[
          .installEffect (.applyRule .untilEndOfCombat
            (.combat (.mustBlockObject (.matching { zones := .battlefield, pred := .sameAs (.target 0) }) .this))),
          .permanent (.setTapped (.target 0) false)])
        .noop)) = false
  rw [hts]
  simpa using hbody

/-- CR 702.39a / CR 508.1m: `patternCouldMatchMask` for `.attacks (.sameAs .this)` checks
`m.hasAttack`. -/
theorem patternCouldMatchMask_provoke (m : BatchEventMask) :
    patternCouldMatchMask m (.attacks (.sameAs .this)) = m.hasAttack := rfl

/-- CR 702.39a / CR 508.1m: A singleton `GameEvent.attackersDeclared` batch sets `hasAttack = true`
and passes `patternCouldMatchMask` for Provoke. -/
theorem batchEventMask_ofBatch_attackersDeclared_pv (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.attackersDeclared turn p decls cause] hcl
    m.hasAttack = true ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = true :=
  ⟨rfl, rfl⟩

/-- CR 508.3a / CR 508.4 / CR 702.39a: A singleton `GameEvent.becameAttacking` batch (entering the
battlefield attacking without being declared as an attacker, e.g. via Myriad or Ninjutsu) leaves
`hasAttack = false` and never passes `patternCouldMatchMask` for Provoke. -/
theorem batchEventMask_ofBatch_becameAttacking_no_provoke (turn : Nat) (eo : EventObject)
    (tgt : AttackTarget) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.becameAttacking turn eo tgt cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1g / CR 702.39a: A singleton `GameEvent.blockersDeclared` batch leaves `hasAttack = false`
and never passes `patternCouldMatchMask` for Provoke. -/
theorem batchEventMask_ofBatch_blockersDeclared_no_provoke (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.blockersDeclared turn p decls cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1h / CR 702.39a: A singleton `GameEvent.becameBlocked` batch leaves `hasAttack = false`
and never passes `patternCouldMatchMask` for Provoke. -/
theorem batchEventMask_ofBatch_becameBlocked_no_provoke (turn : Nat) (eo : EventObject)
    (blks : Array ObjectId) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.becameBlocked turn eo blks cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.3c / CR 702.39a: A singleton `addedBlockers` batch leaves `hasAttack = false` and never
passes `patternCouldMatchMask` for Provoke. -/
theorem batchEventMask_ofBatch_addedBlockers_no_provoke (turn : Nat) (eo : EventObject)
    (newBlks : Array ObjectId) (prevCnt totCnt : Nat) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch
      #[GameEvent.rules turn (.combat (.addedBlockers eo newBlks prevCnt totCnt)) cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1h / CR 702.39a: A singleton `GameEvent.remainedUnblocked` batch leaves
`hasAttack = false` and never passes `patternCouldMatchMask` for Provoke. -/
theorem batchEventMask_ofBatch_remainedUnblocked_no_provoke (turn : Nat) (eo : EventObject)
    (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.remainedUnblocked turn eo cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 506.4 / CR 702.39a: A singleton `GameEvent.removedFromCombat` batch leaves
`hasAttack = false` and never passes `patternCouldMatchMask` for Provoke. -/
theorem batchEventMask_ofBatch_removedFromCombat_no_provoke (turn : Nat) (eo : EventObject)
    (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.removedFromCombat turn eo cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

private theorem array_singleton_contains_objId_pv (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases a; cases b; rename_i i j
  change (j == i) = (i == j)
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun heq => h heq.symm
    simp [beq_false_of_ne h, beq_false_of_ne h']

/-- CR 702.39a: Evaluating `ObjectPred.sameAs .this` in `evalTriggerPred` reduces directly to
`src.id == target.id`. -/
theorem evalTriggerPred_provoke_sameAs_this (g : Game) (src target : GameObject)
    (srcCtrl : PlayerId) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_pv src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_pv src.id target.id

/-- CR 603.2c / CR 702.39a: `applyBatchGrouping .perOccurrence` is the identity on any array of
trigger match payloads. -/
theorem applyBatchGrouping_perOccurrence_pv (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.39a: `matchAtomicPattern` for `provokeTrigger` reduces directly to
`matchCombatPattern` on `.attacks (.sameAs .this)` with `grouping = .perOccurrence` and
`countIntoLk = false`. -/
theorem matchAtomicPattern_provoke_eq_matchCombatPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl KeywordAbility.provokeTrigger
        (.attacks (.sameAs .this)) controlLostList matchCtx? =
      matchCombatPattern post batch src srcCtrl .perOccurrence
        (.attacks (.sameAs .this)) false matchCtx? := by
  unfold matchAtomicPattern
  dsimp only
  rw [triggerUsesEventAmount_provoke]
  rfl

private def provokeAttackHitsAt (post : Game) (src : GameObject) (eIdx : Nat) (e : GameEvent) :
    Array TriggerMatchPayload :=
  match e.change with
  | .rules (.combat (.attackersDeclared _ decls)) =>
    let matched : Array (GameObject × AttackTarget) :=
      decls.filterMap fun (eo, tgt) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if src.id == aObj.id then some (aObj, tgt) else none
    matched.map fun (aObj, tgt) =>
      let lkp := if aObj.id == src.id then some (post.snapshotPower aObj) else none
      let lkt := if aObj.id == src.id then some (post.snapshotToughness aObj) else none
      let defP? := match tgt with | .player d => some d | _ => none
      { eventIdx := eIdx, cause := some aObj, causeController := defP?,
        lastKnownPower := lkp, lastKnownToughness := lkt,
        groupSourceId? := some aObj.id }
  | _ => #[]

private theorem foldl_push_eq_append_map_pv {α β : Type} (xs : Array α) (init : Array β)
    (f : α → β) :
    xs.foldl (fun acc x => acc.push (f x)) init = init ++ xs.map f := by
  rw [← Array.foldl_toList]
  apply Array.ext'
  rw [Array.toList_append, Array.toList_map]
  suffices ∀ (ls : List α) (acc : Array β),
      (ls.foldl (fun a x => a.push (f x)) acc).toList = acc.toList ++ ls.map f from
    this xs.toList init
  intro ls
  induction ls with
  | nil => intro acc; simp
  | cons a rest ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons]
    rw [ih (acc.push (f a)), Array.toList_push, List.append_assoc, List.singleton_append]

private theorem matchCombatPattern_provoke_eq_foldl (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx) :
    matchCombatPattern post batch src srcCtrl .perOccurrence
        (.attacks (.sameAs .this)) false matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]? with
        | some e => hits ++ provokeAttackHitsAt post src i e
        | none => hits) #[] := by
  unfold matchCombatPattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_pv (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]? with
      | some e => hits ++ provokeAttackHitsAt post src i e
      | none => hits)
  dsimp only [pure, bind] at hfold ⊢
  rw [← hfold]
  congr 1
  · simp [Std.Legacy.Range.size]
  · funext eIdx hits
    cases batch[eIdx]? with
    | none => rfl
    | some e =>
      dsimp only [provokeAttackHitsAt]
      cases hch : e.change with
      | engine _ => simp
      | rules r =>
        cases r with
        | combat c =>
          cases c with
          | attackersDeclared p decls =>
            dsimp only
            have hpred : ∀ (eo : EventObject),
                post.evalTriggerPred src srcCtrl
                  ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo))
                  (.sameAs .this) none matchCtx? =
                (src.id == ((eo.id.bind post.findLiveSourceObject?).getD
                  (damageSourceObjectFromLki eo)).id) := fun eo =>
              evalTriggerPred_provoke_sameAs_this post src _ srcCtrl none matchCtx?
            have hg1 :
                (BatchGrouping.perOccurrence == BatchGrouping.perPlayerInBatch ||
                  decide (1 ≥ 2) && false) = false := rfl
            have hg2 : (BatchGrouping.perOccurrence == BatchGrouping.oncePerBatch) = false := rfl
            simp only [Bool.not_false, Bool.true_or, Bool.and_true, ↓reduceIte, hpred, hg1, hg2,
              Bool.false_eq_true]
            let m : Array (GameObject × AttackTarget) :=
              decls.filterMap fun (eo, tgt) =>
                let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
                if (src.id == aObj.id) = true then some (aObj, tgt) else none
            change (if (!m.isEmpty) = true then
              if (decide (m.size ≥ 1)) = true then
                ForInStep.yield
                  ((forIn m hits fun (aObj, tgt) h =>
                    pure (ForInStep.yield (h.push {
                      eventIdx := eIdx, cause := some aObj,
                      causeController := match tgt with | .player d => some d | _ => none,
                      lastKnownPower := if aObj.id == src.id then some (post.snapshotPower aObj) else none,
                      lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
                      groupSourceId? := some aObj.id })) : Id (Array TriggerMatchPayload)).run)
              else ForInStep.yield hits
            else ForInStep.yield hits) = ForInStep.yield (hits ++ m.map _)
            cases hemp : m.isEmpty with
            | true =>
              have hnil : m = #[] := Array.isEmpty_iff.mp hemp
              simp [hnil]
            | false =>
              have hge1 : m.size ≥ 1 := by
                cases hsz : m.size with
                | zero => exact absurd (Array.isEmpty_iff_size_eq_zero.mpr hsz) (by simp [hemp])
                | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
              simp only [Bool.not_false, ↓reduceIte, hge1, decide_true]
              congr 1
              have hinner := forIn_array_foldl_id_pv m hits (fun h (aObj, tgt) =>
                h.push {
                  eventIdx := eIdx, cause := some aObj,
                  causeController := match tgt with | .player d => some d | _ => none,
                  lastKnownPower := if aObj.id == src.id then some (post.snapshotPower aObj) else none,
                  lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
                  groupSourceId? := some aObj.id })
              dsimp only [Id.run] at hinner ⊢
              rw [hinner]
              exact foldl_push_eq_append_map_pv m hits _
          | _ => simp
        | _ => simp

/-- CR 702.39a / CR 506.3 / CR 508.1m / CR 508.3a: When `src` is declared as an
attacker in an `attackersDeclared` event (attacking a player, a planeswalker, or a battle, alone
or alongside other attackers), `matchAtomicPattern` for `provokeTrigger` produces exactly one
trigger hit for `src`. -/
theorem matchAtomicPattern_provoke_fires_when_declared (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId)
    (before after : Array (EventObject × AttackTarget))
    (atkSnap : EventObject) (tgt : AttackTarget) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres : (atkSnap.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki atkSnap) = src)
    (hbefore : ∀ x ∈ before,
      ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id)
    (hafter : ∀ x ∈ after,
      ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id) :
    matchAtomicPattern pre post
        #[GameEvent.attackersDeclared turn p (before ++ #[(atkSnap, tgt)] ++ after) cause]
        board src srcCtrl KeywordAbility.provokeTrigger (.attacks (.sameAs .this))
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some src,
          causeController := match tgt with | .player d => some d | _ => none,
          lastKnownPower := some (post.snapshotPower src),
          lastKnownToughness := some (post.snapshotToughness src),
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_provoke_eq_matchCombatPattern, matchCombatPattern_provoke_eq_foldl]
  have hget : (#[GameEvent.attackersDeclared turn p (before ++ #[(atkSnap, tgt)] ++ after) cause] :
      Array GameEvent)[0]? =
      some (GameEvent.attackersDeclared turn p (before ++ #[(atkSnap, tgt)] ++ after) cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Array.empty_append]
  unfold provokeAttackHitsAt GameEvent.attackersDeclared
  dsimp only [GameEvent.change]
  have hnone : ∀ (xs : Array (EventObject × AttackTarget)),
      (∀ x ∈ xs, ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id) →
      (xs.filterMap fun (eo, t) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if src.id == aObj.id then some (aObj, t) else none) = #[] := by
    intro xs hxs
    apply Array.ext'
    rw [Array.toList_filterMap]
    suffices ∀ (ls : List (EventObject × AttackTarget)),
        (∀ x ∈ ls, ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id) →
        ls.filterMap (fun (eo, t) =>
          let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
          if src.id == aObj.id then some (aObj, t) else none) = [] from
      this xs.toList (fun x hx => hxs x (Array.mem_toList_iff.mp hx))
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hls
      have hne := hls x List.mem_cons_self
      have hbeq : (src.id == ((x.1.id.bind post.findLiveSourceObject?).getD
          (damageSourceObjectFromLki x.1)).id) = false := beq_false_of_ne (Ne.symm hne)
      simp only [List.filterMap_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun y hy => hls y (List.mem_cons_of_mem x hy))
  have hfmApp : ∀ (u v : Array (EventObject × AttackTarget))
      (f : EventObject × AttackTarget → Option (GameObject × AttackTarget)),
      (u ++ v).filterMap f = u.filterMap f ++ v.filterMap f := fun u v f => by
    apply Array.ext'; simp
  rw [hfmApp, hfmApp, hnone before hbefore, hnone after hafter]
  have hmid :
      (#[(atkSnap, tgt)].filterMap fun (eo, t) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if src.id == aObj.id then some (aObj, t) else none) = #[(src, tgt)] := by
    apply Array.ext'; simp [hres]
  rw [hmid]
  apply Array.ext'; simp

/-- CR 702.39a / CR 508.3a: When no declared attacker in `decls` resolves to `src.id`, another
creature attacking never triggers `src`'s Provoke (`matchAtomicPattern` returns `#[]`). -/
theorem matchAtomicPattern_provoke_other_only (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hother : ∀ x ∈ decls,
      ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p decls cause]
        board src srcCtrl KeywordAbility.provokeTrigger (.attacks (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_provoke_eq_matchCombatPattern, matchCombatPattern_provoke_eq_foldl]
  have hget : (#[GameEvent.attackersDeclared turn p decls cause] : Array GameEvent)[0]? =
      some (GameEvent.attackersDeclared turn p decls cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Array.empty_append]
  unfold provokeAttackHitsAt GameEvent.attackersDeclared
  dsimp only [GameEvent.change]
  have hfm :
      (decls.filterMap fun (eo, t) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if src.id == aObj.id then some (aObj, t) else none) = #[] := by
    apply Array.ext'
    rw [Array.toList_filterMap]
    suffices ∀ (ls : List (EventObject × AttackTarget)),
        (∀ x ∈ ls, ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id) →
        ls.filterMap (fun (eo, t) =>
          let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
          if src.id == aObj.id then some (aObj, t) else none) = [] from
      this decls.toList (fun x hx => hother x (Array.mem_toList_iff.mp hx))
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hls
      have hne := hls x List.mem_cons_self
      have hbeq : (src.id == ((x.1.id.bind post.findLiveSourceObject?).getD
          (damageSourceObjectFromLki x.1)).id) = false := beq_false_of_ne (Ne.symm hne)
      simp only [List.filterMap_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun y hy => hls y (List.mem_cons_of_mem x hy))
  rw [hfm]; simp

/-- CR 508.3a / CR 508.4 / CR 702.39a: A creature put onto the battlefield attacking
(`GameEvent.becameAttacking`) without being declared as an attacker never triggers Provoke. -/
theorem matchAtomicPattern_provoke_becameAttacking_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (eo : EventObject) (tgt : AttackTarget) (cause : EventCause)
    (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchAtomicPattern pre post #[GameEvent.becameAttacking turn eo tgt cause]
        board src srcCtrl KeywordAbility.provokeTrigger (.attacks (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_provoke_eq_matchCombatPattern, matchCombatPattern_provoke_eq_foldl]
  rfl

/-- CR 702.39a / CR 506.4 / CR 508.3a / CR 509.1g–h / CR 509.3c: Any non-`attackersDeclared`
event never triggers Provoke. -/
theorem matchCombatPattern_provoke_singleton_non_attackersDeclared (post : Game)
    (e : GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx := none)
    (hnot : ∀ p decls, e.change ≠ .rules (.combat (.attackersDeclared p decls))) :
    matchCombatPattern post #[e] src srcCtrl .perOccurrence
        (.attacks (.sameAs .this)) false matchCtx? = #[] := by
  rw [matchCombatPattern_provoke_eq_foldl]
  have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Array.empty_append]
  unfold provokeAttackHitsAt
  cases hch : e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | combat c =>
      cases c with
      | attackersDeclared p decls => exact absurd hch (hnot p decls)
      | _ => rfl
    | _ => rfl

/-! ### 6. CR 702.39a–b / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.1m / CR 508.3a / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d — Zone Scope, Unconditional Firing, Doubling, Departed Players & Combat Reducers -/

/-- CR 113.6 / CR 702.39a: `provokeTrigger` is active exclusively on the battlefield. -/
theorem provokeTrigger_activeZones_contains_iff (zk : ZoneKind) :
    KeywordAbility.provokeTrigger.activeZones.contains zk = true ↔ zk = .battlefield := by
  change (#[ZoneKind.battlefield]).contains zk = true ↔ zk = .battlefield
  cases zk <;> (simp [Array.contains]; rfl)

/-- CR 702.39a / CR 603.4: `provokeTrigger` has no intervening-`"if"` condition, so
`triggerConditionHolds` is unconditionally `true`. -/
theorem triggerConditionHolds_provoke (g : Game) (controller : PlayerId)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller KeywordAbility.provokeTrigger cause source causeController = true := by
  unfold triggerConditionHolds
  simp [KeywordAbility.provokeTrigger, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.26b: A non-battlefield (or phased-out) non-emblem permanent receives `0`
extra trigger copies from `Game.extraTriggerCopies`. -/
theorem extraTriggerCopies_nonBattlefield_nonEmblem_pv (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hnotSpell : (source.zone == .stack && source.abilityEffect.isNone && source.triggeredAbility.isNone) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 := by
  unfold extraTriggerCopies
  simp [hnotBf, hnotEmb, hnotSpell]

/-- CR 508.3a / CR 603.2d / CR 702.39a: Because Provoke IS an attack trigger
(`GameEvent.attackersDeclared`), an attack-trigger doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount false)) incEmb)`)
whose scope matches battlefield permanent `source` adds at least `extra` extra trigger copies
whenever at least one declared attacker in `decls` satisfies `pred`. -/
theorem extraTriggerCopies_provoke_attackDoubler_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (minCount : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.attackedWith pred minCount false)) incEmb))])
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true)
    (hatkMatch : decls.any (fun (eo, _) =>
      g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject eo) pred) = true) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.attackersDeclared turn p decls cause))
      (matchedPat? := some (.attacks (.sameAs .this))) ≥ extra := by
  unfold extraTriggerCopies
  have hnotStack : (source.zone == .stack) = false := by
    cases hz : source.zone <;> simp only [GameObject.isOnBattlefield, hz, Bool.and_eq_true] at hsrcBf <;>
      first | rfl | exact Bool.noConfusion hsrcBf.1
  simp only [hsrcBf, hnotStack, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnotEmb, hperms,
    GameEvent.attackersDeclared]
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  simp only [← Array.foldl_toList]
  simp [hstat, RuleModification.flatten, GameEvent.change, hscope, hatkMatch]

/-- CR 603.2d / CR 702.39a: Event-agnostic permanent trigger doublers (`evPat? = none`) add at
least `extra` extra trigger copies to Provoke. -/
theorem extraTriggerCopies_provoke_permanentDoubler_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (sc : ObjectFilter) (extra : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra none incEmb))])
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source causeEv? matchedPat? ≥ extra := by
  unfold extraTriggerCopies
  have hnotStack : (source.zone == .stack) = false := by
    cases hz : source.zone <;> simp only [GameObject.isOnBattlefield, hz, Bool.and_eq_true] at hsrcBf <;>
      first | rfl | exact Bool.noConfusion hsrcBf.1
  simp only [hsrcBf, hnotStack, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnotEmb, hperms]
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  simp only [← Array.foldl_toList]
  simp [hstat, RuleModification.flatten, hscope]

/-- CR 603.2d / CR 702.39a: An active `.gameRule (.extraTrigger source.id extra) d` effect adds
at least `extra` extra copies to Provoke. -/
theorem extraTriggerCopies_provoke_activeEffect_adds (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heffs : g.activeEffects = #[(eid, .gameRule (.extraTrigger source.id extra) d)])
    (hact : g.durationActive d = true) :
    g.extraTriggerCopies controller source causeEv? matchedPat? ≥ extra := by
  unfold extraTriggerCopies
  simp only [hsrcBf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, heffs]
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  simp [hact]

/-- CR 800.4d: `enqueueWaitingTriggers` drops waiting Provoke triggers whose controller has left
the game (`stillInGame wt.controller = false`). -/
theorem enqueueWaitingTriggers_drops_departed_pv (g : Game) (wt : WaitingTrigger)
    (hdead : g.stillInGame wt.controller = false) :
    g.enqueueWaitingTriggers #[wt] = g := by
  unfold enqueueWaitingTriggers
  simp [hdead]

/-- CR 506.4: Applying `CombatEvent.removedFromCombat` to an object at index `i` in `g.objects`
clears `attackingTarget = none` (`status.attacking = false`), `blocking = #[]`, and
`blocked = false`. -/
theorem applyCombatEvent_removedFromCombat_clears_attacking_pv (g : Game) (eo : EventObject)
    (i : Nat) (hfind : eo.id.bind g.findObjectIdx? = some i) :
    let g' := g.applyCombatEvent (.removedFromCombat eo)
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.attackingTarget = none ∧
      (g'.objects[i]'hi').status.attacking = false ∧
      (g'.objects[i]'hi').status.blocking = #[] ∧
      (g'.objects[i]'hi').status.blocked = false := by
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
    refine ⟨hi', ?_, ?_, ?_, ?_⟩
    · simp [Game.setObjectAt]
    · simp [Game.setObjectAt, Status.attacking]
    · simp [Game.setObjectAt]
    · simp [Game.setObjectAt]
  next h' =>
    exact absurd (h'.symm.trans hfind) (by simp)

/-! ### 7. CR 702.39a / CR 310.9d / CR 506.2 / CR 506.4c / CR 508.5 / CR 805.10e — Defending-Player Evaluation & Target-Domain Filter -/

/-- CR 508.5 / CR 702.39a: Evaluating `PlayerPred.isDefendingPlayer` with `allowLost = false`
reduces directly to `(boardState g env).stillInGame p && (evalDefendingPlayer ops g env).contains p`. -/
theorem evalPlayerPredWith_isDefendingPlayer (ops : EvalExpr.CharacteristicOps) (g : Game)
    (env : EvalEnv) (p : PlayerId) :
    EvalExpr.evalPlayerPredWith ops g env p .isDefendingPlayer false =
      ((EvalExpr.boardState g env).stillInGame p &&
        (EvalExpr.evalDefendingPlayer ops g env).contains p) := by
  unfold EvalExpr.evalPlayerPredWith EvalExpr.defaultEvalFuel
  rw [EvalExpr.evalPlayerPredFuel.eq_def]
  dsimp only
  unfold EvalExpr.evalPlayerPredLeaf
  cases (EvalExpr.boardState g env).stillInGame p <;> simp

/-- CR 508.5 / CR 702.39a: Evaluating `PlayerFilter.defendingPlayer` (`{ relation := .anyPlayer,
pred := .isDefendingPlayer }`) holds iff `p` is still in the game and belongs to
`EvalExpr.evalDefendingPlayer ops g env`. -/
theorem matchesPlayerFilterWith_defendingPlayer (ops : EvalExpr.CharacteristicOps) (g : Game)
    (env : EvalEnv) (p : PlayerId) :
    EvalExpr.matchesPlayerFilterWith ops g env .defendingPlayer p false =
      ((EvalExpr.boardState g env).stillInGame p &&
        (EvalExpr.evalDefendingPlayer ops g env).contains p) := by
  unfold EvalExpr.matchesPlayerFilterWith EvalExpr.defaultEvalFuel
  rw [EvalExpr.matchesPlayerFilterFuel.eq_def]
  dsimp only
  unfold PlayerFilter.defendingPlayer EvalExpr.matchesPlayerRelation
  have hpred : EvalExpr.evalPlayerPredFuel ops g env p .isDefendingPlayer false 4095 =
      ((EvalExpr.boardState g env).stillInGame p &&
        (EvalExpr.evalDefendingPlayer ops g env).contains p) := by
    rw [EvalExpr.evalPlayerPredFuel.eq_def]
    dsimp only
    unfold EvalExpr.evalPlayerPredLeaf
    cases (EvalExpr.boardState g env).stillInGame p <;> simp
  change ((false || (EvalExpr.boardState g env).stillInGame p) &&
      (if (!false && !(EvalExpr.boardState g env).stillInGame p) = true then false else true) &&
      EvalExpr.evalPlayerPredFuel ops g env p .isDefendingPlayer false 4095) = _
  rw [hpred]
  cases (EvalExpr.boardState g env).stillInGame p <;> simp

/-- CR 506.2 / CR 508.5 / CR 702.39a / CR 805.10e: When live unattached attacker `src` is attacking
living player `d`, `evalDefendingPlayer` returns the exact singleton `#[d]`—isolating `d` from
every other opponent in 3-player FFA and from `d`'s teammate in Two-Headed Giant. -/
theorem evalDefendingPlayer_live_attacking_player (ops : EvalExpr.CharacteristicOps) (g : Game)
    (env : EvalEnv) (src : GameObject) (d : PlayerId)
    (hsrc : EvalExpr.sourceViewWith? ops g env = some (.live src))
    (hunatt : src.attachedTo = none)
    (hbf : src.isOnBattlefield = true)
    (hatk : src.status.attacking = true)
    (htgt : src.status.attackingTarget = some (.player d))
    (hlive : (EvalExpr.boardState g env).stillInGame d = true) :
    EvalExpr.evalDefendingPlayer ops g env = #[d] := by
  unfold EvalExpr.evalDefendingPlayer
  simp only [hsrc, EvalExpr.viewAttachedTo?, hunatt, Option.bind_none]
  unfold EvalExpr.defOfObjectView EvalExpr.liveAttackTargetDefending
  simp [hbf, hatk, htgt, hlive]

/-- CR 506.2 / CR 508.5 / CR 702.39a: When live unattached attacker `src` is attacking a planeswalker
`pw` on the battlefield controlled by living opponent `dp` (and `pw` has not left combat),
`evalDefendingPlayer` returns the exact singleton `#[dp]`. -/
theorem evalDefendingPlayer_live_attacking_planeswalker (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (src pw : GameObject) (dp : PlayerId)
    (hsrc : EvalExpr.sourceViewWith? ops g env = some (.live src))
    (hunatt : src.attachedTo = none)
    (hbf : src.isOnBattlefield = true)
    (hatk : src.status.attacking = true)
    (htgt : src.status.attackingTarget = some (.planeswalker pw.id))
    (hnotLeft : EvalExpr.leftCombatInWindow (EvalExpr.boardState g env).events pw.id
      (EvalExpr.findAttackStartThisCombatBefore
        (EvalExpr.boardState g env).events src.id (EvalExpr.boardState g env).events.size)
      (EvalExpr.boardState g env).events.size = false)
    (hfind : (EvalExpr.boardState g env).findObject? pw.id = some pw)
    (hpwBf : pw.isOnBattlefield = true)
    (hpwIs : (EvalExpr.boardState g env).isPlaneswalker pw = true)
    (hctrl : (EvalExpr.boardState g env).controllerOf pw = some dp)
    (hopp : (EvalExpr.boardState g env).isLivingOpponentOf
      (((EvalExpr.boardState g env).controllerOf src).getD src.owner) dp = true)
    (hlive : (EvalExpr.boardState g env).stillInGame dp = true) :
    EvalExpr.evalDefendingPlayer ops g env = #[dp] := by
  unfold EvalExpr.evalDefendingPlayer
  simp only [hsrc, EvalExpr.viewAttachedTo?, hunatt, Option.bind_none]
  unfold EvalExpr.defOfObjectView EvalExpr.liveAttackTargetDefending
  simp [hbf, hatk, htgt, hnotLeft, hfind, hpwBf, hpwIs, hctrl, hopp, hlive]

/-- CR 310.9d / CR 508.5 / CR 702.39a: When live unattached attacker `src` is attacking a battle `b`
on the battlefield protected by living opponent `dp` (and `b` has not left combat),
`evalDefendingPlayer` returns the exact singleton `#[dp]`. -/
theorem evalDefendingPlayer_live_attacking_battle (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (src b : GameObject) (dp : PlayerId)
    (hsrc : EvalExpr.sourceViewWith? ops g env = some (.live src))
    (hunatt : src.attachedTo = none)
    (hbf : src.isOnBattlefield = true)
    (hatk : src.status.attacking = true)
    (htgt : src.status.attackingTarget = some (.battle b.id))
    (hnotLeft : EvalExpr.leftCombatInWindow (EvalExpr.boardState g env).events b.id
      (EvalExpr.findAttackStartThisCombatBefore
        (EvalExpr.boardState g env).events src.id (EvalExpr.boardState g env).events.size)
      (EvalExpr.boardState g env).events.size = false)
    (hfind : (EvalExpr.boardState g env).findObject? b.id = some b)
    (hbBf : b.isOnBattlefield = true)
    (hbIs : (EvalExpr.boardState g env).isBattle b = true)
    (hprot : b.status.protector = some dp)
    (hopp : (EvalExpr.boardState g env).isLivingOpponentOf
      (((EvalExpr.boardState g env).controllerOf src).getD src.owner) dp = true)
    (hlive : (EvalExpr.boardState g env).stillInGame dp = true) :
    EvalExpr.evalDefendingPlayer ops g env = #[dp] := by
  unfold EvalExpr.evalDefendingPlayer
  simp only [hsrc, EvalExpr.viewAttachedTo?, hunatt, Option.bind_none]
  unfold EvalExpr.defOfObjectView EvalExpr.liveAttackTargetDefending
  simp [hbf, hatk, htgt, hnotLeft, hfind, hbBf, hbIs, hprot, hopp, hlive]

/-- CR 508.5 / CR 702.39a: When the attacking creature `aid` has left the battlefield before
Provoke resolves (`sourceViewWith? = none`), `evalDefendingPlayer` recovers the defending player
`p` from `findLastAttackDepartureThisCombat` (last-known information), keeping the target creature
legal on resolution. -/
theorem evalDefendingPlayer_departed_attacker_player_lki (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (aid : ObjectId) (atkEndIdx : Nat) (atkBatch? : Option BatchId)
    (atkSnap : EventObject) (p : PlayerId)
    (hsrcNone : EvalExpr.sourceViewWith? ops g env = none)
    (hsid : env.sourceId = some aid)
    (hdep : EvalExpr.findLastAttackDepartureThisCombat (EvalExpr.boardState g env).events aid =
      some (atkEndIdx, atkBatch?, atkSnap))
    (htgt : atkSnap.attackingTarget = some (.player p))
    (hlive : (EvalExpr.boardState g env).stillInGame p = true) :
    EvalExpr.evalDefendingPlayer ops g env = #[p] := by
  unfold EvalExpr.evalDefendingPlayer
  simp only [hsrcNone, hsid, Option.bind_some, hdep, Option.map_some]
  unfold EvalExpr.departedAttackTargetDefending
  simp [htgt, hlive]

/-! ### 8. CR 702.39a–b / CR 509.1c / CR 511.2 / CR 500.5 / CR 122.1d — Blocking-Requirement Multiplicity, End-of-Combat Expiry & Untap Guards -/

private def activeMustBlockStep (g : Game) (o : GameObject) (acc : Array ObjectId)
    (entry : EffectId × ContinuousEffectSpec) : Array ObjectId :=
  match entry.2 with
  | .gameRule (.mustBlockObject bid aid) d =>
    if bid == o.id && g.durationActive d then acc.push aid else acc
  | _ => acc

/-- CR 509.1c / CR 702.39a–b: When no battlefield permanent has a static `mustBlockObject` rule
(e.g. when `g.battlefield` has no `staticAbilities`), `Game.mustBlockObjectTargets g o` equals the
exact multiplicity-preserving fold of all active `.gameRule (.mustBlockObject bid aid) d` effects
with `bid = o.id`. -/
theorem mustBlockObjectTargets_eq_activeEffects_foldl (g : Game) (o : GameObject)
    (hnoStatic : ∀ src ∈ g.battlefield, g.staticAbilities src = #[]) :
    g.mustBlockObjectTargets o = g.activeEffects.foldl (activeMustBlockStep g o) #[] := by
  have hfirst :
      (forIn g.activeEffects (#[] : Array ObjectId)
        (fun x r =>
          match x.snd with
          | .gameRule (.mustBlockObject bid aid) d =>
            if (bid == o.id && g.durationActive d) = true then
              pure (ForInStep.yield (r.push aid))
            else pure (ForInStep.yield r)
          | _ => pure (ForInStep.yield r)) : Id (Array ObjectId)) =
        pure (g.activeEffects.foldl (activeMustBlockStep g o) #[]) := by
    have hstepEq :
        (fun (x : EffectId × ContinuousEffectSpec) (r : Array ObjectId) =>
          match x.snd with
          | .gameRule (.mustBlockObject bid aid) d =>
            if (bid == o.id && g.durationActive d) = true then
              (pure (ForInStep.yield (r.push aid)) : Id (ForInStep (Array ObjectId)))
            else pure (ForInStep.yield r)
          | _ => pure (ForInStep.yield r)) =
        (fun x r => pure (ForInStep.yield (activeMustBlockStep g o r x))) := by
      funext x r
      rcases x with ⟨eid, s⟩
      cases s with
      | gameRule gr d =>
        cases gr with
        | mustBlockObject bid aid =>
          dsimp only [activeMustBlockStep]
          split <;> rfl
        | _ => rfl
      | _ => rfl
    rw [hstepEq]
    exact forIn_array_foldl_id_pv g.activeEffects #[] (activeMustBlockStep g o)
  have hforInConst : ∀ {α β : Type} (xs : Array α) (init : β)
      (f : α → β → Id (ForInStep β)),
      (∀ x ∈ xs, ∀ acc, f x acc = pure (ForInStep.yield acc)) →
      (forIn xs init f : Id β) = pure init := by
    intro α β xs init f hconst
    rw [← Array.forIn_toList]
    suffices ∀ (ls : List α) (acc : β),
        (∀ x ∈ ls, ∀ b, f x b = pure (ForInStep.yield b)) →
        (forIn ls acc f : Id β) = pure acc from
      this xs.toList init (fun x hx => hconst x (Array.mem_toList_iff.mp hx))
    intro ls
    induction ls with
    | nil => intro acc _; rfl
    | cons a rest ih =>
      intro acc hls
      simp only [List.forIn_cons, hls a List.mem_cons_self acc, pure, bind]
      exact ih acc (fun x hx => hls x (List.mem_cons_of_mem a hx))
  unfold mustBlockObjectTargets
  dsimp only [Id.run, bind, pure]
  refine Eq.trans (hforInConst g.battlefield _ _ (fun src hsrc acc => ?_)) hfirst
  rw [hnoStatic src hsrc]
  change ForInStep.yield (forIn (#[] : Array StaticAbility) acc _ : Id (Array ObjectId)) =
    ForInStep.yield acc
  rw [← Array.forIn_toList]
  rfl

/-- CR 509.1c / CR 702.39b: `k` active Provoke `mustBlockObject` effects on blocker `o` for the
same attacker `aid` (with `duration = .untilEndOfCombat`) produce exact multiplicity `k`
(`Array.replicate k aid`) in `Game.mustBlockObjectTargets g o`, ensuring CR 509.1c counts each
resolved Provoke requirement separately. -/
theorem mustBlockObjectTargets_preserves_multiplicity (g : Game) (o : GameObject)
    (aid : ObjectId) (eids : Array EffectId)
    (hnoStatic : ∀ src ∈ g.battlefield, g.staticAbilities src = #[])
    (heffs : g.activeEffects = eids.map fun eid =>
      (eid, .gameRule (.mustBlockObject o.id aid) .untilEndOfCombat)) :
    g.mustBlockObjectTargets o = Array.replicate eids.size aid := by
  rw [mustBlockObjectTargets_eq_activeEffects_foldl g o hnoStatic, heffs]
  rw [← Array.foldl_toList, Array.toList_map]
  have hdur : g.durationActive .untilEndOfCombat = true := rfl
  suffices ∀ (xs : List EffectId) (acc : Array ObjectId),
      (xs.map fun eid => (eid, ContinuousEffectSpec.gameRule (.mustBlockObject o.id aid) .untilEndOfCombat)).foldl
        (activeMustBlockStep g o) acc = acc ++ Array.replicate xs.length aid by
    have h := this eids.toList #[]
    simpa using h
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons eid rest ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons, List.length_cons]
    have hstep :
        activeMustBlockStep g o acc
          (eid, .gameRule (.mustBlockObject o.id aid) .untilEndOfCombat) = acc.push aid := by
      unfold activeMustBlockStep
      simp [hdur]
    rw [hstep, ih (acc.push aid)]
    apply Array.ext'
    simp [List.replicate_succ]

/-- CR 509.1c / CR 702.39a: A `mustBlockObject` effect targeting a different blocker (`bid ≠ o.id`)
or having an inactive duration (`durationActive d = false`) contributes nothing to
`Game.mustBlockObjectTargets g o`. -/
theorem mustBlockObjectTargets_ignores_other_or_inactive (g : Game) (o : GameObject)
    (eid : EffectId) (bid aid : ObjectId) (d : EffectDuration)
    (hnoStatic : ∀ src ∈ g.battlefield, g.staticAbilities src = #[])
    (heffs : g.activeEffects = #[(eid, .gameRule (.mustBlockObject bid aid) d)])
    (hskip : bid ≠ o.id ∨ g.durationActive d = false) :
    g.mustBlockObjectTargets o = #[] := by
  rw [mustBlockObjectTargets_eq_activeEffects_foldl g o hnoStatic, heffs]
  change activeMustBlockStep g o #[] (eid, .gameRule (.mustBlockObject bid aid) d) = #[]
  unfold activeMustBlockStep
  rcases hskip with hne | hinact
  · have hbeq : (bid == o.id) = false := beq_false_of_ne hne
    simp [hbeq]
  · simp [hinact]

/-- CR 511.2 / CR 500.5 / CR 702.39a: The duration predicate used by `Game.expireAtPhaseEnd g ph`
matches `EffectDuration.untilEndOfCombat` if and only if `ph = .combat`—so Provoke's `"this combat"`
blocking requirement expires at the end of the combat phase (before any additional combat phase)
and never prematurely at non-combat phases. -/
theorem expireAtPhaseEnd_matches_untilEndOfCombat_iff (ph : Phase) :
    (EffectDuration.untilEndOfCombat == .untilEndOfStepOrPhase (.phase ph) ||
      (ph == .combat && EffectDuration.untilEndOfCombat == .untilEndOfCombat)) = true ↔
      ph = .combat := by
  cases ph <;> decide

/-- CR 511.2 / CR 702.39a: Applying `ContinuousEffectEvent.expired eid` removes the expired
`mustBlockObject` effect `eid` from `g.activeEffects`. -/
theorem applyContinuousEffectEvent_expired_removes_mustBlockObject (g : Game) (eid : EffectId)
    (bid aid : ObjectId)
    (heffs : g.activeEffects = #[(eid, .gameRule (.mustBlockObject bid aid) .untilEndOfCombat)]) :
    (g.applyContinuousEffectEvent (.expired eid)).activeEffects = #[] := by
  unfold applyContinuousEffectEvent
  dsimp only
  have hfind : g.activeEffects.findIdx? (fun x => x.1 == eid) = some 0 := by
    rw [heffs]
    simp [Array.findIdx?, Array.findIdx?.loop]
  split
  next hnone => rw [hfind] at hnone; cases hnone
  next idx hsome =>
    have h0 : idx = 0 := Option.some.inj (hsome.symm.trans hfind)
    subst h0
    simp [heffs]

/-- CR 702.39a / CR 701.26b: Attempting to untap an already-untapped creature via
`Game.untapPermanent` (when not SBA-paused) is a complete no-op emitting zero untap events. -/
theorem untapPermanent_already_untapped_noop (g : Game) (o : GameObject)
    (duringUntapStep logUntap : Bool) (cause : Option EventCause)
    (hnotPaused : g.sbaPaused = false) (huntapped : o.status.tapped = false) :
    g.untapPermanent o duringUntapStep logUntap cause = g := by
  unfold untapPermanent
  simp [hnotPaused, huntapped]

/-- CR 110.1 / CR 702.26b / CR 702.39a: `Game.untapPermanent` on a non-battlefield or phased-out
object (when not SBA-paused) is a complete no-op. -/
theorem untapPermanent_not_on_battlefield_noop (g : Game) (o : GameObject)
    (duringUntapStep logUntap : Bool) (cause : Option EventCause)
    (hnotPaused : g.sbaPaused = false) (hnotBf : o.isOnBattlefield = false) :
    g.untapPermanent o duringUntapStep logUntap cause = g := by
  unfold untapPermanent
  simp [hnotPaused, hnotBf]

/-- CR 101.2 / CR 702.39a: `Game.untapPermanent` on a creature locked by `hostCantBecomeUntapped`
(e.g. `"Enchanted creature can't become untapped"`) is a complete no-op. -/
theorem untapPermanent_cantBecomeUntapped_noop (g : Game) (o : GameObject)
    (duringUntapStep logUntap : Bool) (cause : Option EventCause)
    (hnotPaused : g.sbaPaused = false) (hlocked : g.hostCantBecomeUntapped o = true) :
    g.untapPermanent o duringUntapStep logUntap cause = g := by
  unfold untapPermanent
  simp [hnotPaused, hlocked]

/-- CR 122.1d / CR 701.26b: `Game.replaceUntap` on an already-untapped creature returns
`(false, #[], cause, none)` (never removes a stun counter from an untapped permanent). -/
theorem replaceUntap_already_untapped_false (g : Game) (o : GameObject)
    (cause : Option EventCause) (huntapped : o.status.tapped = false) :
    g.replaceUntap o cause = (false, #[], cause, none) := by
  unfold replaceUntap
  simp [huntapped]

end Game
end Mtg.Engine
