import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.Player
import Mtg.Engine.Game.Leaving.Permanent
import Mtg.Engine.Game.Turns
import Mtg.Engine.Proofs.LayersEvalExprCore
import Mtg.Engine.Proofs.ManaPool
import Mtg.Engine.Proofs.RulesFirebendingLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.189 Firebending Trigger-Matching, Resolution, Mana-Retention & Watcher Proofs (`Mtg.Engine.Proofs.RulesFirebending`)

Re-exports `Mtg.Engine.Proofs.RulesFirebendingLayer6` (CR 702.189a AST for both fixed
`Firebending N` via `CountedKeyword.firebending` / `Keyword.firebending n` and dynamic
`Firebending X` via `Keyword.firebendingX amount`, canonical Oracle name `"firebending"` and
`ParamKeywordTag` parsing, `KeywordTag` matching and exact `hasTag` equivalence across both
variants, `KeywordAbility.expand` producing `firebendingTrigger n` and
`firebendingXTrigger amount`, CR 605.1b non-mana-ability classification, Layer-3 text-change
behavior, CR 113.2c cumulative keyword multiplicity and `expandedKeywordTriggers` bijection with
`firebendingTotalCount`, CR 122.1b absence of firebending keyword counters, CR 113.6
battlefield-only zone scope, and CR 613.1f Layer-6 / LKI / face-down / snapshot consistency) and
proves the complete CR 702.189a–b runtime semantics (`Game/TriggerMatch/Patterns.lean`,
`Game/TriggerMatch/Match.lean`, `Game/Turns.lean`, `Game/Layers/EvalExprCore.lean`,
`Game/Layers/EvalExpr.lean`, `Game/ManaAbilities/PlainTap.lean`, `Game/Interpreter/Player.lean`,
`Game/TriggerMatch/Batch.lean`, `Game/State/PlayerReducers.lean`, `Game/Leaving/Permanent.lean`,
`Mana.lean`):

- **CR 702.189a / CR 310.9b / CR 506.3 / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 /
  CR 509.1g–h / CR 509.3d / CR 603.2 / CR 603.2c / CR 603.10 (Disjunct flattening,
  `BatchEventMask`, and `"attacks"` pattern matching)**:
  - Both `(firebendingTrigger n).pattern` and `(firebendingXTrigger amount).pattern` flatten via
    `flattenDisjuncts` to the single unconditional (`whenConds = #[]`), non-look-back
    (`usesLookBack = false`, CR 603.10), attack-trigger (`isAttackTrigger = true`,
    CR 508.3a / 603.2d) atomic pattern `.attacks (.sameAs .this)`, with
    `triggerUsesEventAmount (firebendingTrigger n) = false`.
  - `patternCouldMatchMask` checks `m.hasAttack`, and
    `(BatchEventMask.ofBatch batch hcl).hasAttack = true` iff `batch` contains at least one
    `.rules (.combat (.attackersDeclared _ _))` event—so `becameAttacking` (CR 508.3a / 508.4:
    creatures put onto the battlefield attacking without being declared as attackers never trigger
    Firebending), `blockersDeclared` (CR 509.1g), `becameBlocked` (CR 509.1h), `addedBlockers`
    (CR 509.3d / CR 508.3a), `remainedUnblocked` (CR 509.1h), and `removedFromCombat` (CR 506.4)
    never pass the batch mask.
  - Exact `evalTriggerPred` evaluation of `.sameAs .this` (`src.id == target.id`) and exact
    `matchCombatPattern` / `matchAtomicPattern` characterizations for `.attacks (.sameAs .this)`:
    fires once whenever `src` is declared as an attacker—whether attacking a player, a
    planeswalker, or a battle (CR 310.9b / 506.3 / 508.1m / 508.3a), alone or alongside allies—and
    returns `#[]` when `src` is not among the declared attackers, on `becameAttacking`, or on any
    non-`attackersDeclared` event, with general batch soundness.
- **CR 702.189a / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 /
  CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d (Zone scope, unconditional firing, trigger
  doubling, departed-player filtering & combat reducers)**:
  - `activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6) and unconditional
    `triggerConditionHolds = true` (CR 603.4).
  - CR 603.2d `extraTriggerCopies` on `attackersDeclared`: non-battlefield non-emblem sources
    receive `0` extra copies; attack-trigger doublers (`.attackedWith ..`, CR 508.3a / 603.2d),
    event-agnostic permanent doublers (`evPat? = none`), and active
    `.gameRule (.extraTrigger source.id extra) d` effects add `≥ extra` copies, while damage-only
    doublers (`.dealtDamage ..`) contribute `0`.
  - CR 800.4d `enqueueWaitingTriggers` drops waiting triggers whose controller has left the game;
    CR 110.1 / 702.26b `battlefield` excludes phased-out permanents; and `applyCombatEvent`
    reducers establish/clear `status.attacking`.
- **CR 702.189a–b / CR 106.1 / CR 106.4 / CR 106.6 / CR 107.1b / CR 107.3 / CR 109.5 / CR 113.7a /
  CR 400.7 / CR 608.2h / CR 800.4a (`evalManaSpec`, `execPlayer`, `execAddManaLoop` &
  `addManaUnits` resolution)**:
  - Exact `Game.evalManaSpec` evaluation: `(firebendingManaSpec n).spec` evaluates to
    `.fixed (Array.replicate n (.colored .red))` for every `n : Nat`, and
    `(firebendingXManaSpec amount).spec` evaluates to
    `.fixed (Array.replicate (EvalExpr.evalValue g env amount).toNat (.colored .red))` (clamping
    negative values to `0` per CR 107.1b, and reading LKI `eo.power` when the source left the
    battlefield per CR 608.2h for `.objectStat .power .this`).
  - Exact `Game.execPlayer` resolution on `(firebendingTrigger n).effect.body` and
    `(firebendingXTrigger amount).effect.body`:
    - Departed controller (`g.stillInGame ctx.controller = false`, CR 800.4a): pure no-op
      `(g, none, #[])` with zero mana added and zero `.bent .firebend` recorded.
    - Living controller with `Firebending 0` (`n = 0`) or `Firebending X` evaluating to `≤ 0`
      (CR 107.1b): adds zero mana units AND STILL records
      `GameEvent.bent g.turnNumber ctx.controller .firebend cause` (CR 702.189b).
    - Living controller with `Firebending n` (`n > 0`) or `Firebending X` evaluating to `k > 0`:
      calls `addManaUnits` with `n` / `k` `{R}` `ManaUnit`s (`keepUntilEndOfCombat = true`,
      `keepUntilEndOfTurn = false`, `restriction = none`, `riders = #[]`, `source = ctx.sourceId`),
      logs the mana addition, and records `GameEvent.bent ... ctx.controller .firebend cause`,
      completely independently of whether `ctx.sourceId` is still on the battlefield
      (CR 113.7a / 400.7).
    - Negative control (`isFirebending = false`, CR 702.189b): non-firebending `.addMana` adds
      mana without recording `GameEvent.bent ... .firebend`.
    - `addManaUnits` provenance enrichment preserves `mana`, `source`, `restriction`, `riders`,
      `keepUntilEndOfTurn`, and `keepUntilEndOfCombat`.
- **CR 702.189a / CR 106.4 / CR 106.6 / CR 113.2c / CR 500.5 / CR 500.5a / CR 703.4q /
  CR 725.1–725.2 / CR 810.5 (Mana-pool state reducers, spendability, combat-step retention &
  end-of-combat emptying)**:
  - Adding unrestricted red firebending `ManaUnit`s increases `ManaPool.red`, `total`,
    `unrestricted (.colored .red)`, and `usable (.colored .red) spend` (for arbitrary
    `spend : ManaSpend`, CR 106.6) by exact `units.size`, while preserving `white`, `blue`,
    `black`, `green`, and `colorless`.
  - `applyPlayerManaEvent` on `.manaAdded p units` updates only `p`'s mana pool, leaving every
    other player's mana pool unchanged (including Two-Headed Giant teammates per CR 810.5), and
    accumulates additively to `ns.sum` across multiple resolved firebending triggers (CR 113.2c).
  - `applyPlayerManaEvent` on `.manaEmptied` and end-to-end `Game.emptyManaPools` prove exact
    CR 702.189a / CR 500.5 / CR 500.5a / CR 703.4q / CR 725.1–725.2 persistence boundaries:
    - During `beginningOfCombat`, `declareAttackers`, `declareBlockers`, and `combatDamage`
      (`endingCombat = false`): firebending-only pools run an exact no-op `id` body inside
      `withBatch` (recording zero `.manaEmptied` events), and mixed pools (`ord ++ fb`) empty ONLY
      the ordinary mana `ord` while leaving all firebending units `fb` intact.
    - At `endOfCombat` (the end of the combat phase per CR 500.5a), at every non-combat step
      (`untap`, `upkeep`, `draw`, `precombatMain`, `postcombatMain`, `end`, `cleanup`), or when
      `endingCombat = true` (CR 725.1 / 725.2 early end-of-turn / end-of-combat-phase): unkept
      firebending mana (`keepUntilEndOfTurn = false`) is recorded in `.manaEmptied` and emptied
      completely (`units = #[]`, `red = 0`).
- **CR 702.189b / CR 102.2–102.3 / CR 109.5 / CR 603.2 / CR 603.2c / CR 603.10 / CR 810.5
  (`"Whenever you firebend"` watcher triggers & turn-history queries)**:
  - `applyPlayerEvent` / `applyChange` on `.bent p .firebend` is a pure history/trigger no-op
    preserving all players, mana pools, objects, and continuous effects.
  - `TriggerPattern.bend who kinds` has `usesLookBack = false`, `isAttackTrigger = false`,
    `outerWhenConds = #[]`, and `patternCouldMatchMask = m.hasPlayerAction`; a singleton
    `GameEvent.bent turn p .firebend cause` sets `hasPlayerAction = true` and matches
    `matchAtomicPattern` iff `kinds.contains .firebend` and `matchTriggerPlayerFilter` accepts `p`
    (`matchAtomicPattern_bend_singleton` for arbitrary `who`, instantiating both
    `"whenever a player firebends"` `.bend .any #[.firebend]` firing for any living player `p`
    including opponents under CR 702.189b, and `"whenever you firebend"` `.bend .you #[.firebend]`
    / `"whenever you bend"` firing iff `p == srcCtrl` per CR 109.5 and `post.stillInGame p = true`
    while rejecting opponents per CR 102.2, Two-Headed Giant teammates per CR 102.3 / CR 810.5,
    departed players, other bending kinds, and non-bend events).
  - `EvalExpr.evalEventPatternOnTurnWith` on `.bent .firebend` evaluates to `true` after
    `GameEvent.bent g.turnNumber p .firebend cause` is recorded for `p` on the current turn.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdFb : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdFb : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqEffectIdFb : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqBendingKindFb : LawfulBEq BendingKind where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h
  rfl {a} := by
    cases a <;> rfl

private local instance instLawfulBEqManaTypeFb : LawfulBEq ManaType where
  eq_of_beq {a b} h := by
    cases a with
    | colored c1 =>
      cases b with
      | colored c2 =>
        change (c1 == c2) = true at h
        rw [eq_of_beq h]
      | colorless => cases h
    | colorless =>
      cases b with
      | colored _ => cases h
      | colorless => rfl
  rfl {a} := by
    cases a with
    | colored c =>
      change (c == c) = true
      exact beq_self_eq_true c
    | colorless => rfl

private theorem forIn_list_foldl_id_fb {α β : Type} (xs : List α) (init : β) (f : β → α → β) :
    (forIn xs init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init a)

private theorem forIn_array_foldl_id_fb {α β : Type} (arr : Array α) (init : β) (f : β → α → β) :
    (forIn arr init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (arr.foldl f init) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact forIn_list_foldl_id_fb arr.toList init f

private theorem foldl_push_eq_append_map_fb {α β : Type} (xs : Array α) (init : Array β)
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

private theorem foldArrayAttach_eq_init_fb {α β : Type} (f : ExprFold α)
    (xs : Array β) (acc : α) (step : α → (x : β) → x ∈ xs → α)
    (hstep : ∀ a x hx, step a x hx = a) :
    f.foldArrayAttach xs acc step = acc :=
  (ExprFold.foldArrayAttach_rel f (· = ·) (fun _ => rfl)
    (fun _ _ _ h1 h2 => h1.trans h2) xs acc step (fun a x hx => (hstep a x hx).symm)).symm

private theorem array_singleton_contains_objId_fb (a b : ObjectId) :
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

namespace Game

/-! ### 5. CR 702.189a / CR 310.9b / CR 506.3 / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 / CR 509.1g–h / CR 509.3d / CR 603.2 / CR 603.2c / CR 603.10 — Disjunct Flattening, Batch Mask & `"Attacks"` Pattern Matching -/

/-- CR 702.189a / CR 603.2: `(firebendingTrigger n).pattern.flattenDisjuncts` yields the single
unconditional atomic branch `(.attacks (.sameAs .this), #[])`. -/
theorem firebendingTrigger_flattenDisjuncts (n : Nat) :
    (KeywordAbility.firebendingTrigger n).pattern.flattenDisjuncts =
      #[(.attacks (.sameAs .this), #[])] := rfl

/-- CR 702.189a / CR 107.3 / CR 603.2: `(firebendingXTrigger amount).pattern.flattenDisjuncts`
yields the single unconditional atomic branch `(.attacks (.sameAs .this), #[])`. -/
theorem firebendingXTrigger_flattenDisjuncts (amount : ValueExpr) :
    (KeywordAbility.firebendingXTrigger amount).pattern.flattenDisjuncts =
      #[(.attacks (.sameAs .this), #[])] := rfl

/-- CR 702.189a / CR 603.2: `(firebendingTrigger n).pattern.flattenOr` yields
`#[.attacks (.sameAs .this)]`. -/
theorem firebendingTrigger_flattenOr (n : Nat) :
    (KeywordAbility.firebendingTrigger n).pattern.flattenOr =
      #[.attacks (.sameAs .this)] := rfl

/-- CR 702.189a / CR 107.3 / CR 603.2: `(firebendingXTrigger amount).pattern.flattenOr` yields
`#[.attacks (.sameAs .this)]`. -/
theorem firebendingXTrigger_flattenOr (amount : ValueExpr) :
    (KeywordAbility.firebendingXTrigger amount).pattern.flattenOr =
      #[.attacks (.sameAs .this)] := rfl

/-- CR 702.189a / CR 508.3a / CR 603.2 / CR 603.10: `.attacks (.sameAs .this)` is a non-look-back,
attack-trigger pattern (`usesLookBack = false`, `isAttackTrigger = true`) with no outer `when`
conditions. -/
theorem firebending_pattern_flags :
    (TriggerPattern.attacks (.sameAs .this)).usesLookBack = false ∧
    (TriggerPattern.attacks (.sameAs .this)).isAttackTrigger = true ∧
    (TriggerPattern.attacks (.sameAs .this)).outerWhenConds = #[] :=
  ⟨rfl, rfl, rfl⟩

/-- CR 702.189a: Fixed `firebendingTrigger n` never references `ValueExpr.eventAmount`, so
`triggerUsesEventAmount` evaluates to `false`. -/
theorem triggerUsesEventAmount_firebending (n : Nat) :
    triggerUsesEventAmount (KeywordAbility.firebendingTrigger n) = false := by
  unfold triggerUsesEventAmount KeywordAbility.firebendingTrigger
    KeywordAbility.firebendingManaSpec ManaSpec.fixed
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
  let items := (Array.replicate n (ManaType.colored .red)).map fun t => (t, ValueExpr.const 1)
  let mp : ManaProductionSpec := {
    spec := .sequence items
    dontLoseUntilEndOfCombat := true
    isFirebending := true
  }
  change f.foldEffect false { body := .player (.addMana .you mp) } = false
  have hslots : ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x) = false :=
    foldArrayAttach_eq_init_fb ef TargetSpec.none.slots false _ (fun _ _ hx => by simp [TargetSpec.none] at hx)
  have hcsc : ef.foldArrayAttach TargetSpec.none.crossSlotConstraints false
      (fun a x _ => f.foldCrossSlotConstraint a x) = false :=
    foldArrayAttach_eq_init_fb ef TargetSpec.none.crossSlotConstraints false _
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
  have hitems : ef.foldArrayAttach items false (fun a x _ => ef.foldValueExpr a x.2) = false := by
    apply foldArrayAttach_eq_init_fb
    intro a x hx
    have hx' : x ∈ items.toList := Array.mem_toList_iff.mpr hx
    rw [Array.toList_map, List.mem_map] at hx'
    rcases hx' with ⟨t, _, rfl⟩
    rw [ExprFold.foldValueExpr.eq_def]
    cases a <;> rfl
  have hspec : f.foldManaSpec false (.sequence items) = false := by
    unfold AstFold.foldManaSpec AstFold.foldArray ExprFold.foldArray
    exact hitems
  have hmp : f.foldManaProductionSpec false mp = false := by
    unfold AstFold.foldManaProductionSpec
    exact hspec
  have hwho : ef.foldPlayerExpr false .you = false := by
    rw [ExprFold.foldPlayerExpr.eq_def]
    rfl
  have hinstr : f.foldInstruction false (.player (.addMana .you mp)) = false := by
    rw [AstFold.foldInstruction.eq_def]
    change f.foldPlayerOp false (.addMana .you mp) = false
    rw [AstFold.foldPlayerOp.eq_def]
    change (if ef.foldPlayerExpr false .you = true then ef.foldPlayerExpr false .you
      else f.foldManaProductionSpec (ef.foldPlayerExpr false .you) mp) = false
    rw [hwho]
    simpa using hmp
  rw [AstFold.foldEffect.eq_def]
  change (let acc := f.foldTargetSpec false TargetSpec.none
    if acc = true then acc else f.foldInstruction acc (.player (.addMana .you mp))) = false
  dsimp only
  rw [hts]
  simpa using hinstr

/-- CR 702.189a / CR 508.1m: `patternCouldMatchMask` for `.attacks (.sameAs .this)` checks
`m.hasAttack`. -/
theorem patternCouldMatchMask_firebending (m : BatchEventMask) :
    patternCouldMatchMask m (.attacks (.sameAs .this)) = m.hasAttack := rfl

/-- CR 702.189a / CR 508.1m: A singleton `GameEvent.attackersDeclared` batch sets `hasAttack = true`
and passes `patternCouldMatchMask` for Firebending. -/
theorem batchEventMask_ofBatch_attackersDeclared_fb (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.attackersDeclared turn p decls cause] hcl
    m.hasAttack = true ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = true :=
  ⟨rfl, rfl⟩

/-- CR 508.3a / CR 508.4 / CR 702.189a: A singleton `GameEvent.becameAttacking` batch (entering
the battlefield attacking without being declared as an attacker) leaves `hasAttack = false` and
never passes `patternCouldMatchMask` for Firebending. -/
theorem batchEventMask_ofBatch_becameAttacking_no_firebending (turn : Nat) (eo : EventObject)
    (tgt : AttackTarget) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.becameAttacking turn eo tgt cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1g / CR 702.189a: A singleton `GameEvent.blockersDeclared` batch leaves
`hasAttack = false` and never passes `patternCouldMatchMask` for Firebending. -/
theorem batchEventMask_ofBatch_blockersDeclared_no_firebending (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.blockersDeclared turn p decls cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1h / CR 702.189a: A singleton `GameEvent.becameBlocked` batch leaves `hasAttack = false`
and never passes `patternCouldMatchMask` for Firebending. -/
theorem batchEventMask_ofBatch_becameBlocked_no_firebending (turn : Nat) (eo : EventObject)
    (blks : Array ObjectId) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.becameBlocked turn eo blks cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.3d / CR 508.3a / CR 702.189a: A singleton `addedBlockers` batch (an already-blocked
attacker gaining another blocker) leaves `hasAttack = false` and never passes
`patternCouldMatchMask` for Firebending (only declared attackers trigger Firebending per
CR 508.3a). -/
theorem batchEventMask_ofBatch_addedBlockers_no_firebending (turn : Nat) (eo : EventObject)
    (newBlks : Array ObjectId) (prevCnt totCnt : Nat) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch
      #[GameEvent.rules turn (.combat (.addedBlockers eo newBlks prevCnt totCnt)) cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1h / CR 702.189a: A singleton `GameEvent.remainedUnblocked` batch leaves
`hasAttack = false` and never passes `patternCouldMatchMask` for Firebending. -/
theorem batchEventMask_ofBatch_remainedUnblocked_no_firebending (turn : Nat) (eo : EventObject)
    (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.remainedUnblocked turn eo cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 506.4 / CR 702.189a: A singleton `GameEvent.removedFromCombat` batch leaves
`hasAttack = false` and never passes `patternCouldMatchMask` for Firebending. -/
theorem batchEventMask_ofBatch_removedFromCombat_no_firebending (turn : Nat) (eo : EventObject)
    (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.removedFromCombat turn eo cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

private def maskAddRuleSpecFb (m : BatchEventMask) : RulesEvent → BatchEventMask
  | .zone z =>
    match z with
    | .created obj _ =>
      if obj.zone == .battlefield && !obj.phasedOut then
        { m with hasZoneEnter := true, hasCreate := true, hasZoneMove := true,
                 hasAttach := m.hasAttach || obj.attachedTo.isSome }
      else m
    | .moved before after fromZ toZ verb _ _ _ _ =>
      let isEnter := fromZ != .battlefield && toZ == .battlefield
      let isAttach := isEnter && !after.phasedOut && after.attachedTo.isSome
      let isLeave := fromZ == .battlefield && toZ != .battlefield && !before.phasedOut
      let isSac := isLeave && verb == .sacrifice
      let isDraw := match fromZ, toZ, verb with | .library _, .hand _, .draw _ _ => true | _, _, _ => false
      let isDisc := match fromZ, verb with | .hand p, .discard => toZ != .hand p | _, _ => false
      let isCtr := fromZ == .stack && verb == .counter
      let isPlayLand := isEnter && verb == .playLand
      { m with
        hasZoneMove := true
        hasZoneEnter := m.hasZoneEnter || isEnter
        hasZoneLeave := m.hasZoneLeave || isLeave
        hasAttach := m.hasAttach || isAttach
        hasSacrifice := m.hasSacrifice || isSac
        hasDraw := m.hasDraw || isDraw
        hasDiscard := m.hasDiscard || isDisc
        hasCountered := m.hasCountered || isCtr
        hasPlayLand := m.hasPlayLand || isPlayLand }
    | .ceasedToExist snap =>
      if snap.zone == .battlefield && !snap.phasedOut then
        { m with hasZoneLeave := true, hasZoneMove := true }
      else m
  | .permanent p =>
    match p with
    | .tapped _ _ _ => { m with hasTap := true }
    | .untapped _ => { m with hasUntap := true }
    | .transformed _ _ => { m with hasTransform := true }
    | .exerted _ _ => { m with hasExert := true }
    | .connived _ _ => { m with hasConnive := true }
    | .explored .. => { m with hasExplore := true }
    | .exiledWhileActivating .. => { m with hasExiledWhileActivating := true }
    | .evolved _ _ => { m with hasEvolve := true }
    | .trained _ _ => { m with hasTrain := true }
    | .mentored _ _ _ => { m with hasMentor := true }
    | .exploited _ _ _ => { m with hasExploit := true }
    | .phasedOut _ _ => { m with hasPhaseOut := true }
    | .phasedIn _ _ => { m with hasPhaseIn := true }
    | .unattached _ _ => { m with hasUnattach := true }
    | .attached _ host (some prev) => { m with hasAttach := true, hasUnattach := m.hasUnattach || (prev != host) }
    | .attached _ _ none => { m with hasAttach := true }
    | .becamePlotted .. => { m with hasPlotted := true }
    | .designation .. => { m with hasDesignation := true }
    | .counters .. => { m with hasCounters := true }
    | .turnedFaceUp _ _ => { m with hasTurnedFaceUp := true }
    | .doorChanged .. => { m with hasDoorChange := true }
    | .mutated .. => { m with hasMutate := true }
    | _ => m
  | .combat (.attackersDeclared _ _) => { m with hasAttack := true }
  | .combat (.remainedUnblocked _) => { m with hasRemainedUnblocked := true }
  | .combat (.blockersDeclared _ _) => { m with hasBlock := true }
  | .combat (.becameBlocked _ _ _) => { m with hasBecameBlocked := true }
  | .combat (.addedBlockers _ _ _ _ _) => { m with hasAddedBlockers := true }
  | .combat _ => m
  | .damage (.dealt _) => { m with hasDamage := true }
  | .damage (.prevented _ _ _) => { m with hasDamagePrevented := true }
  | .damage _ => m
  | .life (.gained _ _) => { m with hasLifeGain := true }
  | .life (.lost _ _ _ _) => { m with hasLifeLoss := true }
  | .cast (.spellCast _ _ _) => { m with hasCast := true, hasTarget := true }
  | .cast (.abilityActivated _ _ _ _) => { m with hasActivate := true, hasTarget := true }
  | .cast (.targeted _ _ _ _) => { m with hasTarget := true }
  | .cast _ => m
  | .player (.lost _ _) => { m with hasPlayerLost := true, hasPlayerAction := true }
  | .player (.scried ..) | .player (.surveilled ..) | .player (.proliferated ..)
  | .player (.timeTraveled ..)
  | .player (.ringTempted ..) | .player (.manaAdded ..) | .player (.facedDilemma ..)
  | .player (.randomAction ..) | .player (.searched ..) | .player (.bent ..)
  | .player (.committedCrime ..) | .player (.becameMonarch ..) | .player (.coinFlipped ..)
  | .player (.manifestedDread ..) | .player (.schemeSetInMotion ..) | .player (.schemeAbandoned ..)
  | .player (.expended ..) | .player (.foraged ..) | .player (.collectedEvidence ..) | .player (.gaveGift ..)
  | .player (.investigated ..) | .player (.wonClash ..) | .player (.discovered ..) | .player (.finishedVoting ..)
  | .player (.planeswalked ..) | .player (.chaosEnsued ..)
  | .player (.rolledPlanarDie ..) | .player (.encounteredPhenomenon ..) =>
    { m with hasPlayerAction := true }
  | .player (.manaSpent ..) => { m with hasManaSpent := true }
  | .player (.dieRolled ..) => { m with hasDieRoll := true }
  | .player _ => m
  | .turn (.stepBegan _ _) => { m with hasStep := true }
  | .turn _ => m
  | .stackObject (.resolved ..) => { m with hasStackResolve := true }
  | .stackObject (.copied ..) => { m with hasCopySpell := true }
  | .stackObject _ => m
  | .triggerQueue (.triggered ..) | .triggerQueue (.putOnStack ..) => { m with hasTriggered := true }
  | .triggerQueue _ => m
  | .continuousEffect _ | .delayedTrigger _ => m

private def maskStepSpecFb (m : BatchEventMask) (e : GameEvent) : BatchEventMask :=
  let m := if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then { m with hasCounters := true } else m
  match e.change with
  | .engine _ => m
  | .rules r => maskAddRuleSpecFb m r

private theorem batchEventMask_ofBatch_eq_foldl_fb (batch : Array GameEvent) (hcl : Bool) :
    BatchEventMask.ofBatch batch hcl =
      batch.toList.foldl maskStepSpecFb { hasControlLost := hcl } := by
  unfold BatchEventMask.ofBatch
  rw [← Array.foldl_toList]
  rfl

private theorem maskAddRuleSpecFb_hasAttack (m : BatchEventMask) (r : RulesEvent) :
    (maskAddRuleSpecFb m r).hasAttack = true ↔
      m.hasAttack = true ∨ ∃ p decls, r = .combat (.attackersDeclared p decls) := by
  have hiff : ∀ {b : Bool} {P : Prop}, b = m.hasAttack → ¬P → (b = true ↔ m.hasAttack = true ∨ P) :=
    fun hb hnp => by rw [hb]; exact ⟨Or.inl, fun | Or.inl h => h | Or.inr hp => absurd hp hnp⟩
  cases r with
  | zone z =>
    cases z with
    | created obj _ =>
      dsimp only [maskAddRuleSpecFb]
      split <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
    | moved _ _ _ _ _ _ _ _ _ => exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
    | ceasedToExist snap =>
      dsimp only [maskAddRuleSpecFb]
      split <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | permanent p =>
    cases p with
    | attached _ _ prev =>
      cases prev <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
    | _ => exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | combat c =>
    cases c with
    | attackersDeclared p decls => exact ⟨fun _ => Or.inr ⟨p, decls, rfl⟩, fun _ => rfl⟩
    | _ => exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | damage d => cases d <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | life l => cases l <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | cast c => cases c <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | player p => cases p <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | turn t => cases t <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | stackObject s => cases s <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | triggerQueue tq => cases tq <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | continuousEffect _ => exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | delayedTrigger _ => exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)

/-- CR 702.189a / CR 508.1m / CR 508.3a / CR 603.2: Across ANY batch of events,
`(BatchEventMask.ofBatch batch hcl).hasAttack = true` if and only if `batch` contains at least one
`.rules (.combat (.attackersDeclared _ _))` event. -/
theorem batchEventMask_ofBatch_hasAttack_iff_fb (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasAttack = true ↔
      ∃ e ∈ batch, ∃ p decls, e.change = .rules (.combat (.attackersDeclared p decls)) := by
  rw [batchEventMask_ofBatch_eq_foldl_fb]
  suffices ∀ (xs : List GameEvent) (m : BatchEventMask),
      (xs.foldl maskStepSpecFb m).hasAttack = true ↔
        m.hasAttack = true ∨
          ∃ e ∈ xs, ∃ p decls, e.change = .rules (.combat (.attackersDeclared p decls)) by
    have h := this batch.toList { hasControlLost := hcl }
    simpa [Array.mem_toList_iff] using h
  intro xs
  induction xs with
  | nil => intro m; simp
  | cons e rest ih =>
    intro m
    simp only [List.foldl_cons]
    rw [ih]
    have hstep :
        (maskStepSpecFb m e).hasAttack = true ↔
          m.hasAttack = true ∨
            ∃ p decls, e.change = .rules (.combat (.attackersDeclared p decls)) := by
      unfold maskStepSpecFb
      have hcnt :
          (if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then { m with hasCounters := true } else m).hasAttack =
            m.hasAttack := by
        split <;> rfl
      cases hch : e.change with
      | engine _ =>
        dsimp only
        rw [hcnt]
        simp
      | rules r =>
        dsimp only
        rw [maskAddRuleSpecFb_hasAttack, hcnt]
        simp
    rw [hstep]
    constructor
    · rintro ((hm | ⟨p, decls, heq⟩) | ⟨e', he', p, decls, heq⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨e, List.mem_cons_self, p, decls, heq⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem e he', p, decls, heq⟩
    · rintro (hm | ⟨e', he', p, decls, heq⟩)
      · exact Or.inl (Or.inl hm)
      · rcases List.mem_cons.mp he' with rfl | hmem'
        · exact Or.inl (Or.inr ⟨p, decls, heq⟩)
        · exact Or.inr ⟨e', hmem', p, decls, heq⟩

/-- CR 702.189a: `evalTriggerPred` on `.sameAs .this` reduces identically to
`src.id == target.id` (for both `matchCtx? = none` and `some mc`). -/
theorem evalTriggerPred_firebending_sameAs_this (g : Game) (src target : GameObject)
    (srcCtrl : PlayerId) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_fb src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_fb src.id target.id

/-- CR 702.189a / CR 603.2c: `applyBatchGrouping .perOccurrence` is the identity. -/
theorem applyBatchGrouping_perOccurrence_fb (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.189a: `matchAtomicPattern` for `firebendingTrigger n` reduces directly to
`matchCombatPattern` on `.attacks (.sameAs .this)` with `grouping = .perOccurrence` and
`countIntoLk = false`. -/
theorem matchAtomicPattern_firebending_eq_matchCombatPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl (KeywordAbility.firebendingTrigger n)
        (.attacks (.sameAs .this)) controlLostList matchCtx? =
      matchCombatPattern post batch src srcCtrl .perOccurrence
        (.attacks (.sameAs .this)) false matchCtx? := by
  unfold matchAtomicPattern
  dsimp only
  rw [triggerUsesEventAmount_firebending n]
  rfl

/-- CR 702.189a / CR 107.3: `matchAtomicPattern` for `firebendingXTrigger amount` (whenever
`amount` does not reference `ValueExpr.eventAmount`) reduces directly to `matchCombatPattern` on
`.attacks (.sameAs .this)` with `grouping = .perOccurrence` and `countIntoLk = false`. -/
theorem matchAtomicPattern_firebendingX_eq_matchCombatPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (amount : ValueExpr)
    (hnoEvt : triggerUsesEventAmount (KeywordAbility.firebendingXTrigger amount) = false)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl (KeywordAbility.firebendingXTrigger amount)
        (.attacks (.sameAs .this)) controlLostList matchCtx? =
      matchCombatPattern post batch src srcCtrl .perOccurrence
        (.attacks (.sameAs .this)) false matchCtx? := by
  unfold matchAtomicPattern
  dsimp only
  rw [hnoEvt]
  rfl

/-- Per-event matching payloads produced by `matchCombatPattern` for Firebending's
`.attacks (.sameAs .this)` pattern at event index `eIdx`. -/
private def firebendingAttackHitsAt (post : Game) (src : GameObject) (eIdx : Nat) (e : GameEvent) :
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

private theorem matchCombatPattern_firebending_eq_foldl (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx) :
    matchCombatPattern post batch src srcCtrl .perOccurrence
        (.attacks (.sameAs .this)) false matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]? with
        | some e => hits ++ firebendingAttackHitsAt post src i e
        | none => hits) #[] := by
  unfold matchCombatPattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_fb (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]? with
      | some e => hits ++ firebendingAttackHitsAt post src i e
      | none => hits)
  dsimp only [pure, bind] at hfold ⊢
  rw [← hfold]
  congr 1
  · simp [Std.Legacy.Range.size]
  · funext eIdx hits
    cases batch[eIdx]? with
    | none => rfl
    | some e =>
      dsimp only [firebendingAttackHitsAt]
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
              evalTriggerPred_firebending_sameAs_this post src _ srcCtrl none matchCtx?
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
              have hinner := forIn_array_foldl_id_fb m hits (fun h (aObj, tgt) =>
                h.push {
                  eventIdx := eIdx, cause := some aObj,
                  causeController := match tgt with | .player d => some d | _ => none,
                  lastKnownPower := if aObj.id == src.id then some (post.snapshotPower aObj) else none,
                  lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
                  groupSourceId? := some aObj.id })
              dsimp only [Id.run, pure] at hinner ⊢
              rw [hinner, foldl_push_eq_append_map_fb]
          | _ => simp
        | _ => simp

/-- CR 702.189a / CR 310.9b / CR 506.3 / CR 508.1m / CR 508.3a: Exact characterization of
`matchCombatPattern` on a singleton `GameEvent.attackersDeclared turn p decls cause` batch for
Firebending's `.attacks (.sameAs .this)` pattern: produces one hit for each declaration in `decls`
whose resolved attacker has `id = src.id` (for any `AttackTarget`—player, planeswalker, or
battle). -/
theorem matchCombatPattern_firebending_singleton_event (post : Game) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (matchCtx? : Option TriggerMatchCtx := none) :
    matchCombatPattern post #[GameEvent.attackersDeclared turn p decls cause]
        src srcCtrl .perOccurrence (.attacks (.sameAs .this)) false matchCtx? =
      (decls.filterMap fun (eo, tgt) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if src.id == aObj.id then some (aObj, tgt) else none).map fun (aObj, tgt) =>
        { eventIdx := 0, cause := some aObj,
          causeController := match tgt with | .player d => some d | _ => none,
          lastKnownPower := if aObj.id == src.id then some (post.snapshotPower aObj) else none,
          lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
          groupSourceId? := some aObj.id } := by
  rw [matchCombatPattern_firebending_eq_foldl]
  have hget : (#[GameEvent.attackersDeclared turn p decls cause] : Array GameEvent)[0]? =
      some (GameEvent.attackersDeclared turn p decls cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Array.empty_append]
  rfl

/-- CR 702.189a / CR 310.9b / CR 506.3 / CR 508.1m / CR 508.3a: When `src` is declared as a sole
attacker (whether attacking a player, a planeswalker, or a battle), `matchAtomicPattern` for
`firebendingTrigger n` produces exactly one hit with `cause = some src`. -/
theorem matchAtomicPattern_firebending_singleton_self (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId) (atkSnap : EventObject) (tgt : AttackTarget)
    (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres : (atkSnap.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki atkSnap) = src) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p #[(atkSnap, tgt)] cause]
        board src srcCtrl (KeywordAbility.firebendingTrigger n) (.attacks (.sameAs .this))
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some src,
          causeController := match tgt with | .player d => some d | _ => none,
          lastKnownPower := some (post.snapshotPower src),
          lastKnownToughness := some (post.snapshotToughness src),
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_firebending_eq_matchCombatPattern,
    matchCombatPattern_firebending_singleton_event post turn p #[(atkSnap, tgt)] cause src srcCtrl matchCtx?]
  have hfm :
      (#[(atkSnap, tgt)].filterMap fun (eo, t) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if src.id == aObj.id then some (aObj, t) else none) = #[(src, tgt)] := by
    apply Array.ext'
    simp [hres]
  rw [hfm]
  apply Array.ext'
  simp

/-- CR 702.189a / CR 508.1m / CR 508.3a: When `src` is declared attacking alongside any number of
other creatures (`before` and `after` whose resolved attackers all have `id ≠ src.id`),
`matchAtomicPattern` for `firebendingTrigger n` fires exactly ONCE for `src`. -/
theorem matchAtomicPattern_firebending_with_allies (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId)
    (before after : Array (EventObject × AttackTarget))
    (atkSnap : EventObject) (tgt : AttackTarget) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres : (atkSnap.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki atkSnap) = src)
    (hbefore : ∀ pair ∈ before,
      ((pair.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki pair.1)).id ≠ src.id)
    (hafter : ∀ pair ∈ after,
      ((pair.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki pair.1)).id ≠ src.id) :
    matchAtomicPattern pre post
        #[GameEvent.attackersDeclared turn p (before ++ #[(atkSnap, tgt)] ++ after) cause]
        board src srcCtrl (KeywordAbility.firebendingTrigger n) (.attacks (.sameAs .this))
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some src,
          causeController := match tgt with | .player d => some d | _ => none,
          lastKnownPower := some (post.snapshotPower src),
          lastKnownToughness := some (post.snapshotToughness src),
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_firebending_eq_matchCombatPattern,
    matchCombatPattern_firebending_singleton_event post turn p _ cause src srcCtrl matchCtx?]
  let f : EventObject × AttackTarget → Option (GameObject × AttackTarget) := fun (eo, t) =>
    let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
    if src.id == aObj.id then some (aObj, t) else none
  have hnone : ∀ (xs : Array (EventObject × AttackTarget)),
      (∀ pair ∈ xs,
        ((pair.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki pair.1)).id ≠ src.id) →
      xs.toList.filterMap f = [] := fun xs hxs => by
    apply List.filterMap_eq_nil_iff.mpr
    intro pair hpair
    have hne := hxs pair (Array.mem_toList_iff.mp hpair)
    dsimp only [f]
    have hbeq : (src.id == ((pair.1.id.bind post.findLiveSourceObject?).getD
        (damageSourceObjectFromLki pair.1)).id) = false :=
      beq_false_of_ne hne.symm
    simp [hbeq]
  have hfm : (before ++ #[(atkSnap, tgt)] ++ after).filterMap f = #[(src, tgt)] := by
    apply Array.ext'
    rw [Array.toList_filterMap, Array.toList_append, Array.toList_append,
      List.filterMap_append, List.filterMap_append,
      hnone before hbefore, hnone after hafter]
    simp [f, hres]
  rw [hfm]
  apply Array.ext'
  simp

/-- CR 702.189a / CR 508.3a: When only other creatures (`id ≠ src.id`) are declared as attackers,
`matchAtomicPattern` for `firebendingTrigger n` returns `#[]`. -/
theorem matchAtomicPattern_firebending_other_attackers_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hother : ∀ pair ∈ decls,
      ((pair.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki pair.1)).id ≠ src.id) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p decls cause]
        board src srcCtrl (KeywordAbility.firebendingTrigger n) (.attacks (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_firebending_eq_matchCombatPattern,
    matchCombatPattern_firebending_singleton_event post turn p decls cause src srcCtrl matchCtx?]
  apply Array.ext'
  rw [Array.toList_map, Array.toList_filterMap]
  have hnil : decls.toList.filterMap (fun (eo, tgt) =>
      let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
      if src.id == aObj.id then some (aObj, tgt) else none) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro pair hpair
    have hne := hother pair (Array.mem_toList_iff.mp hpair)
    have hbeq : (src.id == ((pair.1.id.bind post.findLiveSourceObject?).getD
        (damageSourceObjectFromLki pair.1)).id) = false :=
      beq_false_of_ne hne.symm
    simp [hbeq]
  rw [hnil]
  rfl

/-- CR 508.3a / CR 508.4 / CR 702.189a: Entering the battlefield attacking (`becameAttacking`)
produces `#[]` for `firebendingTrigger n`. -/
theorem matchAtomicPattern_firebending_becameAttacking_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (eo : EventObject) (tgt : AttackTarget) (cause : EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchAtomicPattern pre post #[GameEvent.becameAttacking turn eo tgt cause]
        board src srcCtrl (KeywordAbility.firebendingTrigger n) (.attacks (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_firebending_eq_matchCombatPattern,
    matchCombatPattern_firebending_eq_foldl]
  rfl

/-- CR 702.189a / CR 508.3a: Any singleton non-`attackersDeclared` event produces `#[]` for
`firebendingTrigger n`. -/
theorem matchAtomicPattern_firebending_nonAttack_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (e : GameEvent) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hnon : ∀ p decls, e.change ≠ .rules (.combat (.attackersDeclared p decls))) :
    matchAtomicPattern pre post #[e] board src srcCtrl (KeywordAbility.firebendingTrigger n)
        (.attacks (.sameAs .this)) controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_firebending_eq_matchCombatPattern,
    matchCombatPattern_firebending_eq_foldl]
  have hhits : firebendingAttackHitsAt post src 0 e = #[] := by
    unfold firebendingAttackHitsAt
    cases hch : e.change with
    | engine _ => rfl
    | rules r =>
      cases r with
      | combat c =>
        cases c with
        | attackersDeclared p decls => exact absurd hch (hnon p decls)
        | _ => rfl
      | _ => rfl
  have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Array.empty_append, hhits]

/-- CR 702.189a / CR 508.1m / CR 508.3a: General batch soundness for Firebending's
`.attacks (.sameAs .this)` pattern: every emitted payload originates from an `attackersDeclared`
event in `batch` whose resolved attacker has `id = src.id`. -/
theorem matchAtomicPattern_firebending_mem_sound (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hit : TriggerMatchPayload)
    (hmem : hit ∈ matchAtomicPattern pre post batch board src srcCtrl
      (KeywordAbility.firebendingTrigger n) (.attacks (.sameAs .this))
      controlLostList matchCtx?) :
    ∃ (eIdx : Nat) (e : GameEvent) (p : PlayerId) (decls : Array (EventObject × AttackTarget))
      (eo : EventObject) (tgt : AttackTarget),
      batch[eIdx]? = some e ∧
      e.change = .rules (.combat (.attackersDeclared p decls)) ∧
      (eo, tgt) ∈ decls ∧
      ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)).id = src.id ∧
      hit.eventIdx = eIdx ∧
      hit.groupSourceId? = some src.id := by
  rw [matchAtomicPattern_firebending_eq_matchCombatPattern,
    matchCombatPattern_firebending_eq_foldl] at hmem
  suffices ∀ (idxs : List Nat) (acc : Array TriggerMatchPayload),
      (∀ h ∈ acc, ∃ eIdx e p decls eo tgt,
        batch[eIdx]? = some e ∧
        e.change = .rules (.combat (.attackersDeclared p decls)) ∧
        (eo, tgt) ∈ decls ∧
        ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)).id = src.id ∧
        h.eventIdx = eIdx ∧ h.groupSourceId? = some src.id) →
      hit ∈ idxs.foldl (fun hits i =>
        match batch[i]? with
        | some e => hits ++ firebendingAttackHitsAt post src i e
        | none => hits) acc →
      ∃ eIdx e p decls eo tgt,
        batch[eIdx]? = some e ∧
        e.change = .rules (.combat (.attackersDeclared p decls)) ∧
        (eo, tgt) ∈ decls ∧
        ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)).id = src.id ∧
        hit.eventIdx = eIdx ∧ hit.groupSourceId? = some src.id from
    this (List.range' 0 batch.size 1) #[] (fun _ h => by simp at h) hmem
  intro idxs
  induction idxs with
  | nil => intro acc hacc h; exact hacc hit h
  | cons i rest ih =>
    intro acc hacc h
    simp only [List.foldl_cons] at h
    apply ih _ _ h
    intro h0 hh0
    cases hget : batch[i]? with
    | none =>
      simp only [hget] at hh0
      exact hacc h0 hh0
    | some e =>
      simp only [hget, Array.mem_append] at hh0
      rcases hh0 with hold | hnew
      · exact hacc h0 hold
      · unfold firebendingAttackHitsAt at hnew
        cases hch : e.change with
        | engine _ => simp [hch] at hnew
        | rules r =>
          cases r with
          | combat c =>
            cases c with
            | attackersDeclared p decls =>
              simp only [hch] at hnew
              have hml := Array.mem_toList_iff.mpr hnew
              rw [Array.toList_map, List.mem_map] at hml
              rcases hml with ⟨⟨aObj, tgt⟩, hpair, rfl⟩
              rw [Array.toList_filterMap, List.mem_filterMap] at hpair
              rcases hpair with ⟨⟨eo, tgt'⟩, hdecl, hres⟩
              dsimp only at hres
              split at hres
              · rename_i heq
                injection hres with hpairEq
                injection hpairEq with haObj htgt
                subst haObj htgt
                have hid : ((eo.id.bind post.findLiveSourceObject?).getD
                    (damageSourceObjectFromLki eo)).id = src.id := (beq_iff_eq.mp heq).symm
                exact ⟨i, e, p, decls, eo, tgt', hget, hch, Array.mem_toList_iff.mp hdecl,
                  hid, rfl, congrArg some hid⟩
              · cases hres
            | _ => simp [hch] at hnew
          | _ => simp [hch] at hnew

/-! ### 6. CR 702.189a / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d — Zone Scope, Unconditional Firing, Trigger Doubling, Departed-Player Filtering & Combat Reducers -/

/-- CR 113.6 / CR 702.189a: `(firebendingTrigger n).activeZones` contains `zk` iff
`zk = .battlefield`. -/
theorem firebendingTrigger_activeZones_iff (n : Nat) (zk : ZoneKind) :
    (KeywordAbility.firebendingTrigger n).activeZones.contains zk = true ↔ zk = .battlefield := by
  change (#[ZoneKind.battlefield]).contains zk = true ↔ zk = .battlefield
  cases zk <;> (simp [Array.contains]; rfl)

/-- CR 113.6 / CR 702.189a / CR 107.3: `(firebendingXTrigger amount).activeZones` contains `zk`
iff `zk = .battlefield`. -/
theorem firebendingXTrigger_activeZones_iff (amount : ValueExpr) (zk : ZoneKind) :
    (KeywordAbility.firebendingXTrigger amount).activeZones.contains zk = true ↔ zk = .battlefield := by
  change (#[ZoneKind.battlefield]).contains zk = true ↔ zk = .battlefield
  cases zk <;> (simp [Array.contains]; rfl)

/-- CR 603.4 / CR 702.189a: `firebendingTrigger n` has no intervening-`"if"` clause, no outer
`when` conditions, and no optional-once-each-turn guard, so `triggerConditionHolds` is
unconditionally `true`. -/
theorem triggerConditionHolds_firebending (g : Game) (controller : PlayerId) (n : Nat)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller (KeywordAbility.firebendingTrigger n)
      cause source causeController = true := by
  unfold triggerConditionHolds
  simp [KeywordAbility.firebendingTrigger, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.4 / CR 702.189a / CR 107.3: `firebendingXTrigger amount` has no intervening-`"if"`
clause, no outer `when` conditions, and no optional-once-each-turn guard, so
`triggerConditionHolds` is unconditionally `true`. -/
theorem triggerConditionHolds_firebendingX (g : Game) (controller : PlayerId) (amount : ValueExpr)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller (KeywordAbility.firebendingXTrigger amount)
      cause source causeController = true := by
  unfold triggerConditionHolds
  simp [KeywordAbility.firebendingXTrigger, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.26b: A non-battlefield (or phased-out) non-emblem permanent receives `0`
extra trigger copies from `Game.extraTriggerCopies`. -/
theorem extraTriggerCopies_nonBattlefield_nonEmblem_fb (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hnotSpell : (source.zone == .stack && source.abilityEffect.isNone && source.triggeredAbility.isNone) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 :=
  TriggerCombatShared.extraTriggerCopies_nonBattlefield_nonEmblem g controller source causeEv?
    matchedPat? hnotBf hnotEmb hnotSpell

/-- CR 508.3a / CR 603.2d / CR 702.189a: Because Firebending IS an attack trigger
(`GameEvent.attackersDeclared`), an attack-trigger doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount false)) incEmb)`)
whose scope matches battlefield permanent `source` adds at least `extra` extra trigger copies
whenever at least one declared attacker in `decls` satisfies `pred`. -/
theorem extraTriggerCopies_firebending_attackDoubler_adds (g : Game) (controller : PlayerId)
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
      (matchedPat? := some (.attacks (.sameAs .this))) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source doubler
    (some (GameEvent.attackersDeclared turn p decls cause)) (some (.attacks (.sameAs .this)))
    sc extra (some (.attackedWith pred minCount false)) incEmb hsrcBf hnotEmb hperms hstat
    (TriggerCombatShared.extraTriggerEvOk_attackedWith_attackersDeclared g doubler controller pred
      minCount turn p decls cause (some (.attacks (.sameAs .this))) hatkMatch)
    hscope

/-- CR 603.2d / CR 702.189a: A damage-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.dealtDamage ...)) incEmb)`) contributes `0` extra
trigger copies when the triggering event is `GameEvent.attackersDeclared`. -/
theorem extraTriggerCopies_firebending_damageDoubler_zero (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (sc : ObjectFilter) (extra : Nat) (combatOnly noncombatOnly : Bool) (minAmt : Nat)
    (srcPred? : Option ObjectPred) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.dealtDamage combatOnly noncombatOnly minAmt srcPred?)) incEmb))])
    (hnoEff : ∀ q ∈ g.activeEffects, ∀ oid ex d, q.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.attackersDeclared turn p decls cause))
      (matchedPat? := some (.attacks (.sameAs .this))) = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some (GameEvent.attackersDeclared turn p decls cause)) (some (.attacks (.sameAs .this)))
    sc extra (some (.dealtDamage combatOnly noncombatOnly minAmt srcPred?)) incEmb hsrcBf hperms
    hstat
    (TriggerCombatShared.extraTriggerEvOk_dealtDamage_attackersDeclared g doubler controller
      combatOnly noncombatOnly minAmt srcPred? turn p decls cause (some (.attacks (.sameAs .this))))
    hnoEff

/-- CR 603.2d / CR 702.189a: An event-agnostic permanent trigger doubler static
(`.trigger (.extraTrigger sc extra none incEmb)`) whose scope matches battlefield permanent `source`
adds at least `extra` extra trigger copies on `GameEvent.attackersDeclared`. -/
theorem extraTriggerCopies_firebending_unfilteredDoubler_adds (g : Game)
    (controller : PlayerId) (source doubler : GameObject)
    (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (sc : ObjectFilter) (extra : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra none incEmb))])
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_unfilteredDoubler_adds g controller source doubler
    causeEv? matchedPat? sc extra incEmb hsrcBf hnotEmb hperms hstat hscope

/-- CR 603.2d / CR 702.189a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies to `g.extraTriggerCopies`
for a battlefield permanent `source`. -/
theorem extraTriggerCopies_firebending_activeEffect_adds (g : Game)
    (controller : PlayerId) (source : GameObject)
    (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_activeEffect_adds g controller source causeEv?
    matchedPat? eid extra d hsrcBf heff hdur

/-- CR 800.4d / CR 702.189a: `enqueueWaitingTriggers` drops waiting triggers whose controller is
no longer in the game. -/
theorem enqueueWaitingTriggers_departed_noop_fb (g : Game) (wt : WaitingTrigger)
    (hdep : g.stillInGame wt.controller = false) :
    g.enqueueWaitingTriggers #[wt] = g := by
  unfold enqueueWaitingTriggers
  dsimp only
  have hemp : (#[wt].filter (fun w => g.stillInGame w.controller)).isEmpty = true := by
    rw [Array.isEmpty_iff]
    apply Array.ext'
    simp [hdep]
  rw [hemp]
  rfl

/-- CR 110.1 / CR 702.26b: An object belongs to `g.battlefield` if and only if it belongs to
`g.zoneObjects .battlefield` and is not phased out. -/
theorem mem_battlefield_iff_fb (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold battlefield
  rw [Array.mem_filter]
  simp

/-- CR 702.26b: A phased-out permanent (`o.status.phasedOut = true`) is never in `g.battlefield`. -/
theorem not_mem_battlefield_of_phasedOut_fb (g : Game) (o : GameObject)
    (hpo : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_fb]
  intro h
  rw [hpo] at h
  exact Bool.noConfusion h.2

/-- CR 508.1m: `applyCombatEvent` on a singleton `attackersDeclared` sets
`status.attackingTarget = some tgt` (so `status.attacking = true`). -/
theorem applyCombatEvent_attackersDeclared_singleton_sets_attacking_fb (g : Game)
    (p : PlayerId) (eo : EventObject) (tgt : AttackTarget) (oid : ObjectId) (idx : Nat)
    (o : GameObject)
    (hid : eo.id = some oid)
    (hidx : g.findObjectIdx? oid = some idx)
    (hlt : idx < g.objects.size)
    (ho : g.objects[idx]'hlt = o) :
    let g' := applyCombatEvent g (.attackersDeclared p #[(eo, tgt)])
    ∃ hlt' : idx < g'.objects.size,
      (g'.objects[idx]'hlt').status.attacking = true ∧
      (g'.objects[idx]'hlt').status.attackingTarget = some tgt := by
  have hg' : applyCombatEvent g (.attackersDeclared p #[(eo, tgt)]) =
      g.setObjectAt idx { o with status := { o.status with attackingTarget := some tgt } }
        hlt (by simp [ho]) (by simp [ho]) := by
    unfold applyCombatEvent
    dsimp only
    rw [← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil]
    have hbind : eo.id.bind g.findObjectIdx? = some idx := by simp [hid, hidx]
    split
    · rename_i i h
      have hi_eq : i = idx := Option.some.inj (h.symm.trans hbind)
      subst hi_eq
      simp [ho]
    · rename_i h
      exact absurd (h.symm.trans hbind) (by simp)
  dsimp only
  rw [hg']
  refine ⟨by simp [Game.setObjectAt, hlt], ?_, ?_⟩
  · simp [Game.setObjectAt, Status.attacking]
  · simp [Game.setObjectAt]

/-- CR 506.4: `applyCombatEvent` on `.removedFromCombat eo` clears `status.attackingTarget = none`
(so `status.attacking = false`). -/
theorem applyCombatEvent_removedFromCombat_clears_attacking_fb (g : Game)
    (eo : EventObject) (oid : ObjectId) (idx : Nat) (o : GameObject)
    (hid : eo.id = some oid)
    (hidx : g.findObjectIdx? oid = some idx)
    (hlt : idx < g.objects.size)
    (ho : g.objects[idx]'hlt = o) :
    let g' := applyCombatEvent g (.removedFromCombat eo)
    ∃ hlt' : idx < g'.objects.size,
      (g'.objects[idx]'hlt').status.attacking = false ∧
      (g'.objects[idx]'hlt').status.attackingTarget = none := by
  have hg' : applyCombatEvent g (.removedFromCombat eo) =
      g.setObjectAt idx { o with status :=
        { o.status with attackingTarget := none, blocking := #[], blocked := false } }
        hlt (by simp [ho]) (by simp [ho]) := by
    unfold applyCombatEvent
    dsimp only
    have hbind : eo.id.bind g.findObjectIdx? = some idx := by simp [hid, hidx]
    split
    · rename_i i h
      have hi_eq : i = idx := Option.some.inj (h.symm.trans hbind)
      subst hi_eq
      simp [ho]
    · rename_i h
      exact absurd (h.symm.trans hbind) (by simp)
  dsimp only
  rw [hg']
  refine ⟨by simp [Game.setObjectAt, hlt], ?_, ?_⟩
  · simp [Game.setObjectAt, Status.attacking]
  · simp [Game.setObjectAt]

/-! ### 7. CR 702.189a–b / CR 106.1 / CR 106.4 / CR 106.6 / CR 107.1b / CR 107.3 / CR 109.5 / CR 113.7a / CR 400.7 / CR 608.2h / CR 800.4a — `evalManaSpec`, `execPlayer`, `execAddManaLoop` & `addManaUnits` Resolution -/

private theorem evalValueWith_const_fb (ops : EvalExpr.CharacteristicOps) (g : Game) (env : EvalEnv)
    (k : Int) :
    EvalExpr.evalValueWith ops g env (.const k) = k := by
  unfold EvalExpr.evalValueWith EvalExpr.defaultEvalFuel
  rw [EvalExpr.evalValueFuel.eq_def]
  rfl

/-- CR 702.189a / CR 106.1: `evalManaSpecWith` on fixed `Firebending n` yields exact
`ManaOutput.fixed (Array.replicate n (.colored .red))` for every `n : Nat` (including `n = 0`). -/
theorem evalManaSpecWith_firebending (ops : EvalExpr.CharacteristicOps) (g : Game) (env : EvalEnv)
    (landsCouldProduce : Game → Array GameObject → Array ManaType) (n : Nat) :
    EvalExpr.evalManaSpecWith ops g env landsCouldProduce
        (KeywordAbility.firebendingManaSpec n).spec =
      .fixed (Array.replicate n (.colored .red)) := by
  unfold EvalExpr.evalManaSpecWith KeywordAbility.firebendingManaSpec ManaSpec.fixed
  dsimp only
  congr 1
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_replicate]
  suffices ∀ (k : Nat) (acc : Array ManaType),
      ((List.replicate k (ManaType.colored .red)).map fun t => (t, ValueExpr.const 1)).foldl
        (fun a (pair : ManaType × ValueExpr) =>
          a ++ Array.replicate (EvalExpr.evalValueWith ops g env pair.2).toNat pair.1) acc =
        acc ++ Array.replicate k (.colored .red) by
    have h0 := this n #[]
    simpa using h0
  intro k
  induction k with
  | zero => intro acc; simp
  | succ m ih =>
    intro acc
    simp only [List.replicate_succ, List.map_cons, List.foldl_cons]
    rw [ih, evalValueWith_const_fb]
    apply Array.ext'
    simp [Array.toList_append, Array.toList_replicate, List.replicate_succ, List.append_assoc]

/-- CR 702.189a / CR 106.1: `Game.evalManaSpec` on fixed `Firebending n` yields exact
`ManaOutput.fixed (Array.replicate n (.colored .red))` for every `n : Nat`. -/
theorem evalManaSpec_firebending (g : Game) (env : EvalEnv) (n : Nat) :
    g.evalManaSpec env (KeywordAbility.firebendingManaSpec n).spec =
      .fixed (Array.replicate n (.colored .red)) :=
  evalManaSpecWith_firebending EvalExpr.fullOps g env Game.landsCouldProduce n

/-- CR 702.189a / CR 106.1 / CR 107.1b / CR 107.3: `evalManaSpecWith` on dynamic `Firebending X`
(`amount`) yields exact
`ManaOutput.fixed (Array.replicate (evalValueWith ops g env amount).toNat (.colored .red))`,
clamping any negative value of `amount` to `0` per CR 107.1b. -/
theorem evalManaSpecWith_firebendingX (ops : EvalExpr.CharacteristicOps) (g : Game) (env : EvalEnv)
    (landsCouldProduce : Game → Array GameObject → Array ManaType) (amount : ValueExpr) :
    EvalExpr.evalManaSpecWith ops g env landsCouldProduce
        (KeywordAbility.firebendingXManaSpec amount).spec =
      .fixed (Array.replicate (EvalExpr.evalValueWith ops g env amount).toNat (.colored .red)) := by
  unfold EvalExpr.evalManaSpecWith KeywordAbility.firebendingXManaSpec
  dsimp only
  simp [Array.foldl]

/-- CR 702.189a / CR 106.1 / CR 107.1b / CR 107.3: `Game.evalManaSpec` on dynamic `Firebending X`
(`amount`) yields exact
`ManaOutput.fixed (Array.replicate (EvalExpr.evalValue g env amount).toNat (.colored .red))`. -/
theorem evalManaSpec_firebendingX (g : Game) (env : EvalEnv) (amount : ValueExpr) :
    g.evalManaSpec env (KeywordAbility.firebendingXManaSpec amount).spec =
      .fixed (Array.replicate (EvalExpr.evalValue g env amount).toNat (.colored .red)) :=
  evalManaSpecWith_firebendingX EvalExpr.fullOps g env Game.landsCouldProduce amount

/-- CR 702.189a / CR 107.1b / CR 107.3: When `amount` evaluates to a non-positive integer (`≤ 0`,
for example negative power), `Game.evalManaSpec` for `Firebending X` produces `#[]` (zero red mana). -/
theorem evalManaSpec_firebendingX_nonpos (g : Game) (env : EvalEnv) (amount : ValueExpr)
    (hle : EvalExpr.evalValue g env amount ≤ 0) :
    g.evalManaSpec env (KeywordAbility.firebendingXManaSpec amount).spec = .fixed #[] := by
  rw [evalManaSpec_firebendingX]
  have hzero : (EvalExpr.evalValue g env amount).toNat = 0 := by omega
  rw [hzero]
  rfl

/-- CR 608.2h / CR 702.189a: When a creature with `Firebending X, where X is this creature's power`
has left the battlefield before its trigger resolves (`g.findObject? sid = none`,
`env.sourceId = some sid`, `env.sourceSnapshot = some eo`, `env.lookBackState? = none`,
`eo.types.contains .creature = true`), `EvalExpr.evalValue g env (.objectStat .power .this)`
reads its last-known power `eo.power` from `eo`. -/
theorem evalValue_objectStat_power_this_lki_fb (g : Game) (env : EvalEnv)
    (sid : ObjectId) (eo : EventObject)
    (hsid : env.sourceId = some sid)
    (hlb : env.lookBackState? = none)
    (hlki : env.lkiObjects = #[])
    (hgone : g.findObject? sid = none)
    (hsnap : env.sourceSnapshot = some eo)
    (hcrea : eo.hasType .creature = true) :
    EvalExpr.evalValue g env (.objectStat .power .this) = eo.power.getD 0 := by
  unfold EvalExpr.evalValue EvalExpr.evalValueWith EvalExpr.defaultEvalFuel
  rw [EvalExpr.evalValueFuel.eq_def]
  change EvalExpr.evalValueFromObjViews EvalExpr.fullOps (EvalExpr.boardState g env) env
    (.objectStat .power .this) (EvalExpr.evalObjectsFuel EvalExpr.fullOps g env .this 4095) = eo.power.getD 0
  have hst : EvalExpr.boardState g env = g := by simp [EvalExpr.boardState, hlb]
  have hviews : EvalExpr.evalObjectsFuel EvalExpr.fullOps g env .this 4095 = #[.lki eo] := by
    rw [EvalExpr.evalObjectsFuel.eq_def]
    change EvalExpr.resolveRefViewsWith EvalExpr.fullOps g env .this = #[.lki eo]
    have hlive : g.findLiveSourceObject? sid = none := by
      simp [Game.findLiveSourceObject?, hgone]
    have hlkiOf : env.lkiOf? sid = some eo := by
      unfold EvalEnv.lkiOf?
      simp [hsid, hsnap]
    have hres : EvalExpr.resolveObjectView? g env sid = some (.lki eo) := by
      unfold EvalExpr.resolveObjectView?
      simp [hlki, hst, hlive, hlkiOf]
    unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps
    simp [hsid, hres]
  rw [hst, hviews]
  change (EvalExpr.viewStatWith? EvalExpr.fullOps g (.lki eo) .power).getD 0 = eo.power.getD 0
  unfold EvalExpr.viewStatWith?
  simp only [hcrea, ↓reduceIte]

/-- CR 109.5: Evaluating `PlayerExpr.you` when `env.lookBackState? = none` returns
`#[env.controller]` (the controller of the source) when `g.stillInGame env.controller = true`, and
`#[]` otherwise (the shared live-player `stillInGame` guard). -/
theorem evalPlayer_you_fb (g : Game) (env : EvalEnv) (hlb : env.lookBackState? = none) :
    EvalExpr.evalPlayer g env .you =
      if g.stillInGame env.controller then #[env.controller] else #[] := by
  unfold EvalExpr.evalPlayer EvalExpr.evalPlayerWith EvalExpr.defaultEvalFuel
  rw [EvalExpr.evalPlayerFuel.eq_def]
  change EvalExpr.evalPlayerLeaf EvalExpr.fullOps g env (EvalExpr.boardState g env) .you = _
  have hst : EvalExpr.boardState g env = g := by simp [EvalExpr.boardState, hlb]
  rw [hst]
  rfl

/-- Canonical firebending `{R}` `ManaUnit` constructed by `execAddManaLoop` before `addManaUnits`
source-provenance enrichment (CR 702.189a / CR 106.6). -/
def firebendingRawManaUnit (sourceId : Option ObjectId) : ManaUnit :=
  { mana := .colored .red
    source := sourceId
    restriction := none
    riders := #[]
    keepUntilEndOfTurn := false
    keepUntilEndOfCombat := true }

/-- CR 702.189a / CR 106.4: `addManaUnits` preserves `mana`, `source`, `restriction`, `riders`,
`keepUntilEndOfTurn`, and `keepUntilEndOfCombat` on every added `ManaUnit` while enriching
source-provenance flags (`fromTreasure`, `fromArtifact`, `fromSnow`, `fromLegendary`). -/
theorem addManaUnits_preserves_firebending_fields (g : Game) (p : PlayerId)
    (units : Array ManaUnit) (cause : Option EventCause)
    (hliv : g.stillInGame p = true) (hne : units.isEmpty = false) :
    ∃ units' : Array ManaUnit,
      ∃ hsz : units'.size = units.size,
      (∀ (i : Nat) (hi : i < units.size),
        let u := units[i]'hi
        let u' := units'[i]'(hsz ▸ hi)
        u'.mana = u.mana ∧
        u'.source = u.source ∧
        u'.restriction = u.restriction ∧
        u'.riders = u.riders ∧
        u'.keepUntilEndOfTurn = u.keepUntilEndOfTurn ∧
        u'.keepUntilEndOfCombat = u.keepUntilEndOfCombat) ∧
      g.addManaUnits p units cause =
        g.record (GameEvent.manaAdded g.turnNumber p units'
          (cause := cause.orElse (fun _ => g.resolvingOneShotCause p (units'[0]?.bind (·.source))))) := by
  unfold addManaUnits
  simp only [hliv, hne, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  let enrich : ManaUnit → ManaUnit := fun u =>
    let isTreasureSrc : Bool :=
      u.fromTreasure ||
        match u.source with
        | some srcId =>
          match g.findObject? srcId with
          | some src =>
            if src.isOnBattlefield then g.hasSubtype src .treasure
            else GameEvent.isTreasureSourceInLog g.events srcId
          | none => GameEvent.isTreasureSourceInLog g.events srcId
        | none => false
    let isArtifactSrc : Bool :=
      u.fromArtifact ||
        match u.source with
        | some srcId =>
          match g.findObject? srcId with
          | some src =>
            if src.isOnBattlefield then g.hasType src .artifact
            else GameEvent.isArtifactSourceInLog g.events srcId
          | none => GameEvent.isArtifactSourceInLog g.events srcId
        | none => false
    let isSnowSrc : Bool :=
      u.fromSnow ||
        match u.source.bind g.findObject? with
        | some src => g.hasSupertype src .snow
        | none => false
    let isLegendarySrc : Bool :=
      u.fromLegendary ||
        match u.source.bind g.findObject? with
        | some src => g.hasSupertype src .legendary
        | none => false
    let srcSubs : Array CardSubtype :=
      if !u.sourceSubtypes.isEmpty then u.sourceSubtypes
      else
        match u.source with
        | some srcId =>
          match g.findObject? srcId with
          | some src =>
            if src.isOnBattlefield then g.subtypes src
            else
              match g.lastKnownBefore? srcId with
              | some eo => eo.subtypes
              | none => src.printed.subtypes
          | none =>
            match g.lastKnownBefore? srcId with
            | some eo => eo.subtypes
            | none => #[]
        | none => #[]
    let isCreatureSrc :=
      u.fromCreature ||
        match u.source with
        | some srcId =>
          match g.findObject? srcId with
          | some src =>
            if src.isOnBattlefield then g.isCreature src
            else
              match g.lastKnownBefore? srcId with
              | some eo => eo.types.contains .creature
              | none => src.printed.types.contains .creature
          | none =>
            match g.lastKnownBefore? srcId with
            | some eo => eo.types.contains .creature
            | none => false
        | none => false
    { u with fromTreasure := isTreasureSrc, fromArtifact := isArtifactSrc,
             fromCreature := isCreatureSrc,
             fromSnow := isSnowSrc, fromLegendary := isLegendarySrc,
             sourceSubtypes := srcSubs }
  refine ⟨units.map enrich, by simp, ?_, rfl⟩
  intro i hi
  simp [enrich]

/-- CR 702.189a / CR 106.4: `addManaUnits` with `#[]` is a no-op recording zero events. -/
theorem addManaUnits_empty_noop (g : Game) (p : PlayerId) (cause : Option EventCause) :
    g.addManaUnits p #[] cause = g := by
  unfold addManaUnits
  simp

private theorem execAddManaLoop_empty_pids_fb (g : Game) (ctx : InterpCtx)
    (out : ManaOutput) (mp : ManaProductionSpec) (cause : EventCause) :
    execAddManaLoop g ctx #[] out mp cause = (g, #[]) := by
  unfold execAddManaLoop
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]
  rfl

private theorem execAddManaLoop_singleton_fixed_fb (g : Game) (ctx : InterpCtx)
    (p : PlayerId) (ts : Array ManaType) (mp : ManaProductionSpec) (cause : EventCause)
    (hliv : g.stillInGame p = true)
    (hdmg : mp.damageYou = 0)
    (hrest : mp.restriction = none)
    (hriders : mp.riders = #[]) :
    execAddManaLoop g ctx #[p] (.fixed ts) mp cause =
      (let g1 :=
        if ts.isEmpty then g
        else
          let units := ts.map fun t =>
            { mana := t, source := ctx.sourceId, restriction := none,
              riders := #[], keepUntilEndOfTurn := mp.dontLoseUntilEot,
              keepUntilEndOfCombat := mp.dontLoseUntilEndOfCombat : ManaUnit }
          let g0 := g.addManaUnits p units (cause := some cause)
          g0.logMsg s!"{g0.playerName p} adds mana ({String.intercalate "" (ts.toList.map toString)})"
       let g2 :=
        if mp.isFirebending then
          g1.record (GameEvent.bent g1.turnNumber p .firebend cause)
        else g1
       (g2, #[])) := by
  unfold execAddManaLoop
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : Std.Legacy.Range.size
      { start := 0, stop := (#[p] : Array PlayerId).size, step := 1, step_pos := by omega } = 1 := by
    simp [Std.Legacy.Range.size]
  have hget : (#[p] : Array PlayerId)[0]? = some p := rfl
  have hrem : ((#[p] : Array PlayerId).extract 1 (#[p] : Array PlayerId).size).isEmpty = true := rfl
  have hr : mp.allRiders = #[] := by simp [ManaProductionSpec.allRiders, hrest, hriders]
  simp only [hsz, List.range', List.forIn_cons, List.forIn_nil, hget, hliv, hrest, hr, hdmg,
    Option.map_none, Nat.lt_irrefl, ↓reduceIte, hrem, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, bind, pure]
  cases hts : ts.isEmpty <;> cases hfb : mp.isFirebending <;> simp

/-- CR 800.4a / CR 702.189a–b: When `ctx.controller` has left the game
(`g.stillInGame ctx.controller = false`), resolving fixed `Firebending n` is a complete no-op
adding zero mana and recording zero `.bent .firebend` events. -/
theorem execPlayer_firebending_departed (g : Game) (ctx : InterpCtx) (n : Nat)
    (hdep : g.stillInGame ctx.controller = false) :
    execPlayer g ctx (.addMana .you (KeywordAbility.firebendingManaSpec n)) = (g, none, #[]) := by
  unfold execPlayer
  dsimp only
  have hev : EvalExpr.evalPlayer g (interpEnv g ctx) .you = #[] := by
    rw [evalPlayer_you_fb g (interpEnv g ctx) rfl]
    simp [interpEnv, EvalEnv.ofInterpCtx, hdep]
  have hap : (let living := (EvalExpr.evalPlayer g (interpEnv g ctx) .you).filter g.stillInGame
      if living.size > 1 then g.apnapOrder.filter living.contains else living) = #[] := by
    rw [hev]; rfl
  change (let out := g.evalManaSpec (interpEnv g ctx) (KeywordAbility.firebendingManaSpec n).spec
      let pids :=
        let living := (EvalExpr.evalPlayer g (interpEnv g ctx) .you).filter g.stillInGame
        if living.size > 1 then g.apnapOrder.filter living.contains else living
      let (g', cs) := execAddManaLoop g ctx pids out (KeywordAbility.firebendingManaSpec n) (interpCause g ctx)
      (g', none, cs)) = (g, none, #[])
  dsimp only
  rw [hap, execAddManaLoop_empty_pids_fb]

/-- CR 800.4a / CR 702.189a–b / CR 107.3: When `ctx.controller` has left the game
(`g.stillInGame ctx.controller = false`), resolving dynamic `Firebending X` (`amount`) is a
complete no-op adding zero mana and recording zero `.bent .firebend` events. -/
theorem execPlayer_firebendingX_departed (g : Game) (ctx : InterpCtx) (amount : ValueExpr)
    (hdep : g.stillInGame ctx.controller = false) :
    execPlayer g ctx (.addMana .you (KeywordAbility.firebendingXManaSpec amount)) = (g, none, #[]) := by
  unfold execPlayer
  dsimp only
  have hev : EvalExpr.evalPlayer g (interpEnv g ctx) .you = #[] := by
    rw [evalPlayer_you_fb g (interpEnv g ctx) rfl]
    simp [interpEnv, EvalEnv.ofInterpCtx, hdep]
  have hap : (let living := (EvalExpr.evalPlayer g (interpEnv g ctx) .you).filter g.stillInGame
      if living.size > 1 then g.apnapOrder.filter living.contains else living) = #[] := by
    rw [hev]; rfl
  change (let out := g.evalManaSpec (interpEnv g ctx) (KeywordAbility.firebendingXManaSpec amount).spec
      let pids :=
        let living := (EvalExpr.evalPlayer g (interpEnv g ctx) .you).filter g.stillInGame
        if living.size > 1 then g.apnapOrder.filter living.contains else living
      let (g', cs) := execAddManaLoop g ctx pids out (KeywordAbility.firebendingXManaSpec amount) (interpCause g ctx)
      (g', none, cs)) = (g, none, #[])
  dsimp only
  rw [hap, execAddManaLoop_empty_pids_fb]

/-- CR 702.189a–b / CR 113.7a / CR 400.7: Resolving `Firebending 0` for a living controller adds
zero mana units AND STILL records `GameEvent.bent g.turnNumber ctx.controller .firebend` (so
`"whenever you firebend"` abilities trigger per CR 702.189b even when `0` mana is produced). -/
theorem execPlayer_firebending_zero (g : Game) (ctx : InterpCtx)
    (hliv : g.stillInGame ctx.controller = true) :
    execPlayer g ctx (.addMana .you (KeywordAbility.firebendingManaSpec 0)) =
      (g.record (GameEvent.bent g.turnNumber ctx.controller .firebend (interpCause g ctx)), none, #[]) := by
  unfold execPlayer
  dsimp only
  have hev : EvalExpr.evalPlayer g (interpEnv g ctx) .you = #[ctx.controller] := by
    rw [evalPlayer_you_fb g (interpEnv g ctx) rfl]
    simp [interpEnv, EvalEnv.ofInterpCtx, hliv]
  have hfilt : (#[ctx.controller].filter g.stillInGame) = #[ctx.controller] := by
    apply Array.ext'; simp [hliv]
  have hap : (let living := (EvalExpr.evalPlayer g (interpEnv g ctx) .you).filter g.stillInGame
      if living.size > 1 then g.apnapOrder.filter living.contains else living) = #[ctx.controller] := by
    rw [hev, hfilt]; rfl
  change (let out := g.evalManaSpec (interpEnv g ctx) (KeywordAbility.firebendingManaSpec 0).spec
      let pids :=
        let living := (EvalExpr.evalPlayer g (interpEnv g ctx) .you).filter g.stillInGame
        if living.size > 1 then g.apnapOrder.filter living.contains else living
      let (g', cs) := execAddManaLoop g ctx pids out (KeywordAbility.firebendingManaSpec 0) (interpCause g ctx)
      (g', none, cs)) = _
  dsimp only
  rw [hap, evalManaSpec_firebending,
    execAddManaLoop_singleton_fixed_fb g ctx ctx.controller _ (KeywordAbility.firebendingManaSpec 0)
      (interpCause g ctx) hliv rfl rfl rfl]
  rfl

/-- CR 702.189a–b / CR 106.1 / CR 106.4 / CR 106.6 / CR 113.7a / CR 400.7: Resolving fixed
`Firebending n` (`n > 0`) for a living controller adds exact `n` red `firebendingRawManaUnit ctx.sourceId`
units (`keepUntilEndOfCombat = true`, `keepUntilEndOfTurn = false`, `restriction = none`,
`riders = #[]`) via `addManaUnits`, logs the mana addition, and records
`GameEvent.bent ... ctx.controller .firebend cause` with zero continuations—independently of
whether `ctx.sourceId` is still on the battlefield (CR 113.7a / 400.7). -/
theorem execPlayer_firebending_pos (g : Game) (ctx : InterpCtx) (n : Nat) (hn : n > 0)
    (hliv : g.stillInGame ctx.controller = true) :
    let cause := interpCause g ctx
    let units := Array.replicate n (firebendingRawManaUnit ctx.sourceId)
    let ts := Array.replicate n (ManaType.colored .red)
    let g0 := g.addManaUnits ctx.controller units (cause := some cause)
    let g1 := g0.logMsg
      s!"{g0.playerName ctx.controller} adds mana ({String.intercalate "" (ts.toList.map toString)})"
    execPlayer g ctx (.addMana .you (KeywordAbility.firebendingManaSpec n)) =
      (g1.record (GameEvent.bent g1.turnNumber ctx.controller .firebend cause), none, #[]) := by
  unfold execPlayer
  dsimp only
  have hev : EvalExpr.evalPlayer g (interpEnv g ctx) .you = #[ctx.controller] := by
    rw [evalPlayer_you_fb g (interpEnv g ctx) rfl]
    simp [interpEnv, EvalEnv.ofInterpCtx, hliv]
  have hfilt : (#[ctx.controller].filter g.stillInGame) = #[ctx.controller] := by
    apply Array.ext'; simp [hliv]
  have hap : (let living := (EvalExpr.evalPlayer g (interpEnv g ctx) .you).filter g.stillInGame
      if living.size > 1 then g.apnapOrder.filter living.contains else living) = #[ctx.controller] := by
    rw [hev, hfilt]; rfl
  change (let out := g.evalManaSpec (interpEnv g ctx) (KeywordAbility.firebendingManaSpec n).spec
      let pids :=
        let living := (EvalExpr.evalPlayer g (interpEnv g ctx) .you).filter g.stillInGame
        if living.size > 1 then g.apnapOrder.filter living.contains else living
      let (g', cs) := execAddManaLoop g ctx pids out (KeywordAbility.firebendingManaSpec n) (interpCause g ctx)
      (g', none, cs)) = _
  dsimp only
  rw [hap, evalManaSpec_firebending,
    execAddManaLoop_singleton_fixed_fb g ctx ctx.controller _ (KeywordAbility.firebendingManaSpec n)
      (interpCause g ctx) hliv rfl rfl rfl]
  have hne : (Array.replicate n (ManaType.colored .red)).isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    have hsz := Array.isEmpty_iff_size_eq_zero.mp he
    rw [Array.size_replicate] at hsz
    omega
  have hmap : (Array.replicate n (ManaType.colored .red)).map (fun t =>
      ({ mana := t, source := ctx.sourceId, restriction := none, riders := #[],
         keepUntilEndOfTurn := false, keepUntilEndOfCombat := true } : ManaUnit)) =
      Array.replicate n (firebendingRawManaUnit ctx.sourceId) := by
    apply Array.ext'
    simp [Array.toList_replicate, firebendingRawManaUnit]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, KeywordAbility.firebendingManaSpec, hmap]

/-- CR 702.189a–b / CR 107.1b / CR 107.3: Resolving dynamic `Firebending X` (`amount`) when
`EvalExpr.evalValue g (interpEnv g ctx) amount ≤ 0` adds zero mana units AND STILL records
`GameEvent.bent g.turnNumber ctx.controller .firebend` (CR 702.189b). -/
theorem execPlayer_firebendingX_nonpos (g : Game) (ctx : InterpCtx) (amount : ValueExpr)
    (hliv : g.stillInGame ctx.controller = true)
    (hle : EvalExpr.evalValue g (interpEnv g ctx) amount ≤ 0) :
    execPlayer g ctx (.addMana .you (KeywordAbility.firebendingXManaSpec amount)) =
      (g.record (GameEvent.bent g.turnNumber ctx.controller .firebend (interpCause g ctx)), none, #[]) := by
  unfold execPlayer
  dsimp only
  have hev : EvalExpr.evalPlayer g (interpEnv g ctx) .you = #[ctx.controller] := by
    rw [evalPlayer_you_fb g (interpEnv g ctx) rfl]
    simp [interpEnv, EvalEnv.ofInterpCtx, hliv]
  have hfilt : (#[ctx.controller].filter g.stillInGame) = #[ctx.controller] := by
    apply Array.ext'; simp [hliv]
  have hap : (let living := (EvalExpr.evalPlayer g (interpEnv g ctx) .you).filter g.stillInGame
      if living.size > 1 then g.apnapOrder.filter living.contains else living) = #[ctx.controller] := by
    rw [hev, hfilt]; rfl
  change (let out := g.evalManaSpec (interpEnv g ctx) (KeywordAbility.firebendingXManaSpec amount).spec
      let pids :=
        let living := (EvalExpr.evalPlayer g (interpEnv g ctx) .you).filter g.stillInGame
        if living.size > 1 then g.apnapOrder.filter living.contains else living
      let (g', cs) := execAddManaLoop g ctx pids out (KeywordAbility.firebendingXManaSpec amount) (interpCause g ctx)
      (g', none, cs)) = _
  dsimp only
  rw [hap, evalManaSpec_firebendingX_nonpos g (interpEnv g ctx) amount hle,
    execAddManaLoop_singleton_fixed_fb g ctx ctx.controller #[]
      (KeywordAbility.firebendingXManaSpec amount) (interpCause g ctx) hliv rfl rfl rfl]
  rfl

/-- CR 702.189a–b / CR 106.1 / CR 106.4 / CR 107.3: Resolving dynamic `Firebending X` (`amount`)
when `EvalExpr.evalValue g (interpEnv g ctx) amount = Int.ofNat k` with `k > 0` adds exact `k`
red `firebendingRawManaUnit ctx.sourceId` units (`keepUntilEndOfCombat = true`) via `addManaUnits`,
logs the addition, and records `GameEvent.bent ... ctx.controller .firebend cause`. -/
theorem execPlayer_firebendingX_pos (g : Game) (ctx : InterpCtx) (amount : ValueExpr)
    (k : Nat) (hk : k > 0)
    (hliv : g.stillInGame ctx.controller = true)
    (hval : EvalExpr.evalValue g (interpEnv g ctx) amount = Int.ofNat k) :
    let cause := interpCause g ctx
    let units := Array.replicate k (firebendingRawManaUnit ctx.sourceId)
    let ts := Array.replicate k (ManaType.colored .red)
    let g0 := g.addManaUnits ctx.controller units (cause := some cause)
    let g1 := g0.logMsg
      s!"{g0.playerName ctx.controller} adds mana ({String.intercalate "" (ts.toList.map toString)})"
    execPlayer g ctx (.addMana .you (KeywordAbility.firebendingXManaSpec amount)) =
      (g1.record (GameEvent.bent g1.turnNumber ctx.controller .firebend cause), none, #[]) := by
  unfold execPlayer
  dsimp only
  have hev : EvalExpr.evalPlayer g (interpEnv g ctx) .you = #[ctx.controller] := by
    rw [evalPlayer_you_fb g (interpEnv g ctx) rfl]
    simp [interpEnv, EvalEnv.ofInterpCtx, hliv]
  have hfilt : (#[ctx.controller].filter g.stillInGame) = #[ctx.controller] := by
    apply Array.ext'; simp [hliv]
  have hap : (let living := (EvalExpr.evalPlayer g (interpEnv g ctx) .you).filter g.stillInGame
      if living.size > 1 then g.apnapOrder.filter living.contains else living) = #[ctx.controller] := by
    rw [hev, hfilt]; rfl
  change (let out := g.evalManaSpec (interpEnv g ctx) (KeywordAbility.firebendingXManaSpec amount).spec
      let pids :=
        let living := (EvalExpr.evalPlayer g (interpEnv g ctx) .you).filter g.stillInGame
        if living.size > 1 then g.apnapOrder.filter living.contains else living
      let (g', cs) := execAddManaLoop g ctx pids out (KeywordAbility.firebendingXManaSpec amount) (interpCause g ctx)
      (g', none, cs)) = _
  dsimp only
  rw [hap, evalManaSpec_firebendingX, hval]
  have htoNat : (Int.ofNat k).toNat = k := rfl
  rw [htoNat,
    execAddManaLoop_singleton_fixed_fb g ctx ctx.controller _
      (KeywordAbility.firebendingXManaSpec amount) (interpCause g ctx) hliv rfl rfl rfl]
  have hne : (Array.replicate k (ManaType.colored .red)).isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    have hsz := Array.isEmpty_iff_size_eq_zero.mp he
    rw [Array.size_replicate] at hsz
    omega
  have hmap : (Array.replicate k (ManaType.colored .red)).map (fun t =>
      ({ mana := t, source := ctx.sourceId, restriction := none, riders := #[],
         keepUntilEndOfTurn := false, keepUntilEndOfCombat := true } : ManaUnit)) =
      Array.replicate k (firebendingRawManaUnit ctx.sourceId) := by
    apply Array.ext'
    simp [Array.toList_replicate, firebendingRawManaUnit]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, KeywordAbility.firebendingXManaSpec, hmap]

/-- CR 702.189b (Negative control): A non-firebending mana production (`mp.isFirebending = false`,
even with `mp.dontLoseUntilEndOfCombat = true`) resolves without emitting any
`GameEvent.bent ... .firebend` event. -/
theorem execAddManaLoop_nonFirebending_no_bent (g : Game) (ctx : InterpCtx)
    (p : PlayerId) (ts : Array ManaType) (mp : ManaProductionSpec) (cause : EventCause)
    (hliv : g.stillInGame p = true)
    (hnonFb : mp.isFirebending = false)
    (hdmg : mp.damageYou = 0)
    (hrest : mp.restriction = none)
    (hriders : mp.riders = #[]) :
    execAddManaLoop g ctx #[p] (.fixed ts) mp cause =
      (if ts.isEmpty then g
       else
         let units := ts.map fun t =>
           { mana := t, source := ctx.sourceId, restriction := none,
             riders := #[], keepUntilEndOfTurn := mp.dontLoseUntilEot,
             keepUntilEndOfCombat := mp.dontLoseUntilEndOfCombat : ManaUnit }
         let g0 := g.addManaUnits p units (cause := some cause)
         g0.logMsg s!"{g0.playerName p} adds mana ({String.intercalate "" (ts.toList.map toString)})",
       #[]) := by
  rw [execAddManaLoop_singleton_fixed_fb g ctx p ts mp cause hliv hdmg hrest hriders]
  simp [hnonFb]

/-! ### 8. CR 702.189a / CR 106.4 / CR 106.6 / CR 113.2c / CR 500.5 / CR 500.5a / CR 703.4q / CR 725.1–725.2 / CR 810.5 — Mana-Pool Reducers, Spendability, Combat-Step Retention & End-of-Combat Emptying -/

/-- Helper: `ManaPool.addUnits` appends `units` onto `pool.units`. -/
theorem manaPool_addUnits_units (pool : ManaPool) (units : Array ManaUnit) :
    (pool.addUnits units).units = pool.units ++ units := by
  unfold ManaPool.addUnits
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List ManaUnit) (p : ManaPool),
      (xs.foldl ManaPool.addUnit p).units = p.units ++ xs.toArray from this units.toList pool
  intro xs
  induction xs with
  | nil => intro p; simp
  | cons u rest ih =>
    intro p
    simp only [List.foldl_cons]
    rw [ih (p.addUnit u)]
    unfold ManaPool.addUnit
    apply Array.ext'
    simp

private theorem foldl_count_eq_list_filter_length_fb (xs : Array ManaUnit) (pred : ManaUnit → Bool) :
    xs.foldl (fun acc u => if pred u then acc + 1 else acc) 0 =
      (xs.toList.filter pred).length := by
  rw [← Array.foldl_toList]
  suffices ∀ (ls : List ManaUnit) (acc : Nat),
      ls.foldl (fun a u => if pred u = true then a + 1 else a) acc =
        acc + (ls.filter pred).length by
    simpa using this xs.toList 0
  intro ls
  induction ls with
  | nil => intro acc; simp
  | cons u rest ih =>
    intro acc
    simp only [List.foldl_cons, List.filter_cons]
    cases h : pred u with
    | true => simp only [↓reduceIte, List.length_cons]; rw [ih]; omega
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih acc

/-- CR 702.189a / CR 106.4 / CR 106.6: Adding unrestricted red firebending `ManaUnit`s increases
`pool.red`, `pool.total`, `pool.unrestricted (.colored .red)`, and
`pool.usable (.colored .red) spend` (for any `spend : ManaSpend` permitting red mana) by exact
`units.size`, while preserving `white`, `blue`, `black`, `green`, and `colorless`. -/
theorem manaPool_addUnits_red_firebending (pool : ManaPool) (units : Array ManaUnit)
    (spend : ManaSpend)
    (hallow : spend.allowsManaType (.colored .red) = true)
    (hred : ∀ u ∈ units, u.mana = .colored .red)
    (hrest : ∀ u ∈ units, u.restriction = none) :
    (pool.addUnits units).red = pool.red + units.size ∧
    (pool.addUnits units).total = pool.total + units.size ∧
    (pool.addUnits units).unrestricted (.colored .red) = pool.unrestricted (.colored .red) + units.size ∧
    (pool.addUnits units).usable (.colored .red) spend = pool.usable (.colored .red) spend + units.size ∧
    (pool.addUnits units).white = pool.white ∧
    (pool.addUnits units).blue = pool.blue ∧
    (pool.addUnits units).black = pool.black ∧
    (pool.addUnits units).green = pool.green ∧
    (pool.addUnits units).colorless = pool.colorless := by
  have hfold_add : ∀ (pred : ManaUnit → Bool),
      (pool.addUnits units).units.foldl (fun acc u => if pred u then acc + 1 else acc) 0 =
        pool.units.foldl (fun acc u => if pred u then acc + 1 else acc) 0 +
          (units.toList.filter pred).length := fun pred => by
    rw [foldl_count_eq_list_filter_length_fb, foldl_count_eq_list_filter_length_fb,
      manaPool_addUnits_units, Array.toList_append, List.filter_append, List.length_append]
  have hfilter_red : (units.toList.filter (·.mana == .colored .red)).length = units.size := by
    have hall : units.toList.filter (·.mana == .colored .red) = units.toList :=
      List.filter_eq_self.mpr (fun u hu => by rw [hred u (Array.mem_toList_iff.mp hu)]; rfl)
    rw [hall, Array.size_eq_length_toList]
  have hfilter_unr : (units.toList.filter (fun u => u.mana == .colored .red && u.restriction.isNone)).length =
      units.size := by
    have hall : units.toList.filter (fun u => u.mana == .colored .red && u.restriction.isNone) = units.toList :=
      List.filter_eq_self.mpr (fun u hu => by
        rw [hred u (Array.mem_toList_iff.mp hu), hrest u (Array.mem_toList_iff.mp hu)]; rfl)
    rw [hall, Array.size_eq_length_toList]
  let predUsable : ManaUnit → Bool := fun u =>
    u.mana == .colored .red &&
      match u.restriction with
      | none => true
      | some r => r.allows spend
  have hfilter_usable : (units.toList.filter predUsable).length = units.size := by
    have hall : units.toList.filter predUsable = units.toList :=
      List.filter_eq_self.mpr (fun u hu => by
        dsimp only [predUsable]
        rw [hred u (Array.mem_toList_iff.mp hu), hrest u (Array.mem_toList_iff.mp hu)]; rfl)
    rw [hall, Array.size_eq_length_toList]
  have hfilter_ne : ∀ (t : ManaType), t ≠ .colored .red →
      (units.toList.filter (·.mana == t)).length = 0 := fun t ht => by
    have hnil : units.toList.filter (·.mana == t) = [] :=
      List.filter_eq_nil_iff.mpr (fun u hu => by
        rw [hred u (Array.mem_toList_iff.mp hu)]
        have hne : (ManaType.colored .red == t) = false := beq_false_of_ne ht.symm
        simp [hne])
    rw [hnil]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (pool.addUnits units).units.foldl _ 0 = pool.units.foldl _ 0 + units.size
    rw [hfold_add, hfilter_red]
  · unfold ManaPool.total; rw [manaPool_addUnits_units, Array.size_append]
  · change (pool.addUnits units).units.foldl _ 0 = pool.units.foldl _ 0 + units.size
    rw [hfold_add, hfilter_unr]
  · unfold ManaPool.usable
    simp only [hallow, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (pool.addUnits units).units.foldl (fun acc u => if predUsable u then acc + 1 else acc) 0 =
      pool.units.foldl (fun acc u => if predUsable u then acc + 1 else acc) 0 + units.size
    rw [hfold_add predUsable, hfilter_usable]
  · change (pool.addUnits units).units.foldl _ 0 = pool.units.foldl _ 0
    rw [hfold_add, hfilter_ne _ (by decide), Nat.add_zero]
  · change (pool.addUnits units).units.foldl _ 0 = pool.units.foldl _ 0
    rw [hfold_add, hfilter_ne _ (by decide), Nat.add_zero]
  · change (pool.addUnits units).units.foldl _ 0 = pool.units.foldl _ 0
    rw [hfold_add, hfilter_ne _ (by decide), Nat.add_zero]
  · change (pool.addUnits units).units.foldl _ 0 = pool.units.foldl _ 0
    rw [hfold_add, hfilter_ne _ (by decide), Nat.add_zero]
  · change (pool.addUnits units).units.foldl _ 0 = pool.units.foldl _ 0
    rw [hfold_add, hfilter_ne _ (by decide), Nat.add_zero]

/-- CR 702.189a / CR 106.4 / CR 106.6 / CR 810.5: `applyPlayerManaEvent` on `.manaAdded p units`
(where every unit in `units` is unrestricted red firebending mana) increases
`(g.players[p.idx]).manaPool.red`, `total`, and `usable (.colored .red) spend` by exact
`units.size`, leaves every other player `q` (`q.idx ≠ p.idx`, including Two-Headed Giant teammates
per CR 810.5) untouched, and preserves `players.size`, `life`, `poison`, `objects`, and
`activeEffects`. -/
theorem applyPlayerManaEvent_manaAdded_firebending (g : Game) (p : PlayerId)
    (units : Array ManaUnit) (spend : ManaSpend) (hp : p.idx < g.players.size)
    (hallow : spend.allowsManaType (.colored .red) = true)
    (hred : ∀ u ∈ units, u.mana = .colored .red)
    (hrest : ∀ u ∈ units, u.restriction = none) :
    let g' := applyPlayerManaEvent g (.manaAdded p units)
    ∃ hsz : g'.players.size = g.players.size,
      (g'.players[p.idx]'(hsz ▸ hp)).manaPool.units =
        (g.players[p.idx]'hp).manaPool.units ++ units ∧
      (g'.players[p.idx]'(hsz ▸ hp)).manaPool.red =
        (g.players[p.idx]'hp).manaPool.red + units.size ∧
      (g'.players[p.idx]'(hsz ▸ hp)).manaPool.total =
        (g.players[p.idx]'hp).manaPool.total + units.size ∧
      (g'.players[p.idx]'(hsz ▸ hp)).manaPool.usable (.colored .red) spend =
        (g.players[p.idx]'hp).manaPool.usable (.colored .red) spend + units.size ∧
      (g'.players[p.idx]'(hsz ▸ hp)).life = (g.players[p.idx]'hp).life ∧
      (g'.players[p.idx]'(hsz ▸ hp)).poison = (g.players[p.idx]'hp).poison ∧
      (∀ (j : Nat) (hj : j < g.players.size), j ≠ p.idx →
        g'.players[j]'(hsz ▸ hj) = g.players[j]'hj) ∧
      g'.objects = g.objects ∧
      g'.activeEffects = g.activeEffects := by
  have hm := manaPool_addUnits_red_firebending (g.players[p.idx]'hp).manaPool units spend hallow hred hrest
  have hsz : (applyPlayerManaEvent g (.manaAdded p units)).players.size = g.players.size := by
    simp [applyPlayerManaEvent, hp]
  refine ⟨hsz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [applyPlayerManaEvent, hp, manaPool_addUnits_units]
  · simp [applyPlayerManaEvent, hp, hm.1]
  · simp [applyPlayerManaEvent, hp, hm.2.1]
  · simp [applyPlayerManaEvent, hp, hm.2.2.2.1]
  · simp [applyPlayerManaEvent, hp]
  · simp [applyPlayerManaEvent, hp, Player.poison, Player.counterCount]
  · intro j hj hne
    simp only [applyPlayerManaEvent, hp, ↓reduceDIte]
    exact Array.getElem_set_ne hp hj hne.symm
  · simp [applyPlayerManaEvent, hp]
  · simp [applyPlayerManaEvent, hp]

/-- CR 113.2c / CR 702.189a: Folding `k` resolved firebending mana-addition events with red unit
counts `ns : List Nat` against player `p` adds exact `ns.sum` red mana and `ns.sum` total mana to
`p`'s mana pool while preserving `players.size`. -/
theorem foldl_applyPlayerManaEvent_firebending_multi (g : Game) (p : PlayerId)
    (src? : Option ObjectId) (ns : List Nat) (hp : p.idx < g.players.size) :
    let g' := ns.foldl (fun acc n =>
      applyPlayerManaEvent acc (.manaAdded p (Array.replicate n (firebendingRawManaUnit src?)))) g
    ∃ hp' : p.idx < g'.players.size,
      g'.players.size = g.players.size ∧
      (g'.players[p.idx]'hp').manaPool.red = (g.players[p.idx]'hp).manaPool.red + ns.sum ∧
      (g'.players[p.idx]'hp').manaPool.total = (g.players[p.idx]'hp).manaPool.total + ns.sum := by
  induction ns generalizing g with
  | nil => exact ⟨hp, rfl, by simp, by simp⟩
  | cons n rest ih =>
    simp only [List.foldl_cons, List.sum_cons]
    have hred : ∀ u ∈ Array.replicate n (firebendingRawManaUnit src?), u.mana = .colored .red := by
      intro u hu
      have hmem := Array.mem_toList_iff.mpr hu
      rw [Array.toList_replicate] at hmem
      have heq := List.eq_of_mem_replicate hmem
      subst heq
      rfl
    have hrest : ∀ u ∈ Array.replicate n (firebendingRawManaUnit src?), u.restriction = none := by
      intro u hu
      have hmem := Array.mem_toList_iff.mpr hu
      rw [Array.toList_replicate] at hmem
      have heq := List.eq_of_mem_replicate hmem
      subst heq
      rfl
    rcases applyPlayerManaEvent_manaAdded_firebending g p
        (Array.replicate n (firebendingRawManaUnit src?)) {} hp rfl hred hrest with
      ⟨hsz1, _, hred1, htot1, _⟩
    have hp1 : p.idx < (applyPlayerManaEvent g
        (.manaAdded p (Array.replicate n (firebendingRawManaUnit src?)))).players.size :=
      hsz1 ▸ hp
    rcases ih _ hp1 with ⟨hp', hsz', hred', htot'⟩
    refine ⟨hp', hsz'.trans hsz1, ?_, ?_⟩
    · rw [hred', hred1, Array.size_replicate]; omega
    · rw [htot', htot1, Array.size_replicate]; omega

/-- Predicate identifying combat steps strictly before the end of combat step
(`beginningOfCombat`, `declareAttackers`, `declareBlockers`, `combatDamage`), during which
CR 702.189a firebending mana is NOT lost as steps end. -/
def isCombatStepBeforeEnd (st : Step) : Bool :=
  st == .beginningOfCombat || st == .declareAttackers ||
    st == .declareBlockers || st == .combatDamage

/-- CR 702.189a / CR 500.5a: `isCombatStepBeforeEnd` holds for `beginningOfCombat`,
`declareAttackers`, `declareBlockers`, and `combatDamage`, and is `false` for `endOfCombat` and
every non-combat step (`untap`, `upkeep`, `draw`, `precombatMain`, `postcombatMain`, `end`,
`cleanup`). -/
theorem isCombatStepBeforeEnd_iff (st : Step) :
    isCombatStepBeforeEnd st = true ↔
      st = .beginningOfCombat ∨ st = .declareAttackers ∨
      st = .declareBlockers ∨ st = .combatDamage := by
  cases st <;> decide

/-- CR 702.189a / CR 500.5a: At `endOfCombat` (the step whose end concludes the combat phase),
`isCombatStepBeforeEnd .endOfCombat = false`. -/
theorem isCombatStepBeforeEnd_endOfCombat :
    isCombatStepBeforeEnd .endOfCombat = false := rfl

/-- CR 702.189a / CR 500.5: On an unfiltered `.manaEmptied p #[] false none` replay event during
any combat step before `endOfCombat`, `applyPlayerManaEvent` retains every firebending unit
(`u.keepUntilEndOfCombat = true`) in `p`'s mana pool. -/
theorem applyPlayerManaEvent_manaEmptied_combat_retains_firebending (g : Game) (p : PlayerId)
    (hp : p.idx < g.players.size)
    (hstep : isCombatStepBeforeEnd g.step = true)
    (hfb : ∀ u ∈ (g.players[p.idx]'hp).manaPool.units, u.keepUntilEndOfCombat = true) :
    let g' := applyPlayerManaEvent g (.manaEmptied p #[] false none)
    (g'.players[p.idx]'(by simp [g', applyPlayerManaEvent, hp])).manaPool =
      (g.players[p.idx]'hp).manaPool := by
  unfold applyPlayerManaEvent
  simp only [hp, ↓reduceDIte, Array.getElem_set_self, Array.isEmpty_empty, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  have hin : (g.step == .beginningOfCombat || g.step == .declareAttackers ||
      g.step == .declareBlockers || g.step == .combatDamage) = true := hstep
  let retFn : ManaUnit → Bool := fun u =>
    (u.keepUntilEndOfTurn && g.step != .cleanup) ||
    (u.keepUntilEndOfCombat &&
      (g.step == .beginningOfCombat || g.step == .declareAttackers ||
       g.step == .declareBlockers || g.step == .combatDamage)) ||
    g.activeEffects.any (fun (_, s) =>
      match s with
      | .playerRule q (.dontLoseUnspentMana col?) d =>
        q == p && g.durationActive d &&
          match col? with
          | none => true
          | some c => u.mana == .colored c
      | _ => false)
  have hret : ∀ u ∈ (g.players[p.idx]'hp).manaPool.units, retFn u = true := fun u hu => by
    dsimp only [retFn]
    rw [hfb u hu, hin]
    simp
  cases hemp : (g.players[p.idx]'hp).manaPool.units.isEmpty with
  | true =>
    have hnil : (g.players[p.idx]'hp).manaPool.units = #[] := Array.isEmpty_iff.mp hemp
    have hany : (g.players[p.idx]'hp).manaPool.units.any retFn = false := by
      rw [hnil]; simp
    change (if (g.players[p.idx]'hp).manaPool.units.any retFn = true then
      { units := (g.players[p.idx]'hp).manaPool.units.filter retFn } else {}) =
      (g.players[p.idx]'hp).manaPool
    rw [hany]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hmp : (g.players[p.idx]'hp).manaPool with
    | mk us =>
      rw [hmp] at hnil
      dsimp only at hnil
      subst hnil
      rfl
  | false =>
    have hsz : 0 < (g.players[p.idx]'hp).manaPool.units.size := by
      cases h : (g.players[p.idx]'hp).manaPool.units.size with
      | zero => exact absurd (Array.isEmpty_iff_size_eq_zero.mpr h) (by simp [hemp])
      | succ _ => exact Nat.succ_pos _
    have hany : (g.players[p.idx]'hp).manaPool.units.any retFn = true := by
      rw [← Array.any_toList, List.any_eq_true]
      let u0 := (g.players[p.idx]'hp).manaPool.units[0]'hsz
      exact ⟨u0, Array.mem_toList_iff.mpr (Array.getElem_mem hsz),
        hret u0 (Array.getElem_mem hsz)⟩
    have hfilt : (g.players[p.idx]'hp).manaPool.units.filter retFn =
        (g.players[p.idx]'hp).manaPool.units := by
      apply Array.ext'
      rw [Array.toList_filter]
      exact List.filter_eq_self.mpr (fun u hu => hret u (Array.mem_toList_iff.mp hu))
    change (if (g.players[p.idx]'hp).manaPool.units.any retFn = true then
      { units := (g.players[p.idx]'hp).manaPool.units.filter retFn } else {}) =
      (g.players[p.idx]'hp).manaPool
    rw [hany, hfilt]
    rfl

/-- CR 702.189a / CR 500.5 / CR 500.5a: On an unfiltered `.manaEmptied p #[] false none` replay
event at `endOfCombat` or any non-combat step (when no `keepUntilEndOfTurn` flag and no active
`dontLoseUnspentMana` effect retains them), `applyPlayerManaEvent` empties all firebending units
from `p`'s mana pool. -/
theorem applyPlayerManaEvent_manaEmptied_postCombat_clears_firebending (g : Game) (p : PlayerId)
    (hp : p.idx < g.players.size)
    (hstep : isCombatStepBeforeEnd g.step = false)
    (heff : g.activeEffects = #[])
    (hnoEot : ∀ u ∈ (g.players[p.idx]'hp).manaPool.units, u.keepUntilEndOfTurn = false) :
    let g' := applyPlayerManaEvent g (.manaEmptied p #[] false none)
    (g'.players[p.idx]'(by simp [g', applyPlayerManaEvent, hp])).manaPool = {} := by
  unfold applyPlayerManaEvent
  simp only [hp, ↓reduceDIte, Array.getElem_set_self, Array.isEmpty_empty, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, heff]
  have hin : (g.step == .beginningOfCombat || g.step == .declareAttackers ||
      g.step == .declareBlockers || g.step == .combatDamage) = false := hstep
  let retFn : ManaUnit → Bool := fun u =>
    (u.keepUntilEndOfTurn && g.step != .cleanup) ||
    (u.keepUntilEndOfCombat &&
      (g.step == .beginningOfCombat || g.step == .declareAttackers ||
       g.step == .declareBlockers || g.step == .combatDamage)) ||
    (#[] : Array (EffectId × ContinuousEffectSpec)).any (fun (_, s) =>
      match s with
      | .playerRule q (.dontLoseUnspentMana col?) d =>
        q == p && g.durationActive d &&
          match col? with
          | none => true
          | some c => u.mana == .colored c
      | _ => false)
  have hnoRet : (g.players[p.idx]'hp).manaPool.units.any retFn = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [← Array.any_toList, List.any_eq_true] at h
    rcases h with ⟨u, hu, hru⟩
    dsimp only [retFn] at hru
    rw [hnoEot u (Array.mem_toList_iff.mp hu), hin] at hru
    simp at hru
  change (if (g.players[p.idx]'hp).manaPool.units.any retFn = true then
    { units := (g.players[p.idx]'hp).manaPool.units.filter retFn } else ({} : ManaPool)) = {}
  rw [hnoRet]
  rfl

/-- Reflexivity of `BEq` on unrestricted, rider-free `ManaUnit`s (including every firebending
mana unit produced by `execPlayer`). -/
theorem manaUnit_beq_self_unrestricted (u : ManaUnit)
    (hrest : u.restriction = none) (hriders : u.riders = #[]) :
    (u == u) = true := by
  cases u with
  | mk m src rest ft fa fc fs fl srcSubs fll rid keot keoc =>
    dsimp only at hrest hriders
    subst hrest; subst hriders
    have hsrc : (src == src) = true := by
      cases src with
      | none => rfl
      | some oid =>
        cases oid with
        | mk r =>
          unfold BEq.beq instBEqOption instBEqOption.beq
          unfold BEq.beq instBEqObjectId instBEqObjectId.beq
          simp
    have hsubs : (srcSubs == srcSubs) = true := by
      have hsubRefl : ∀ x : CardSubtype, (x == x) = true := fun ⟨i⟩ => beq_self_eq_true i
      have hlistRefl : ∀ xs : List CardSubtype, (xs == xs) = true := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih =>
          change (x == x && xs == xs) = true
          rw [hsubRefl x, ih]; rfl
      cases srcSubs with | mk xs =>
      change (Array.isEqv ⟨xs⟩ ⟨xs⟩ (· == ·)) = true
      rw [Array.isEqv_iff_rel]
      refine ⟨rfl, fun i hi => hsubRefl _⟩
    have hnone : ((none : Option ManaSpendRestriction) == none) = true := rfl
    have hnil : ((#[] : Array SpellRiderSpec) == #[]) = true := by simp [BEq.beq]
    unfold BEq.beq instBEqManaUnit instBEqManaUnit.beq
    simp [hnone, hnil, hsubs]

/-- Removing `pool.units` from `pool` via `ManaPool.removeUnits` empties `pool` completely
(`(pool.removeUnits pool.units).units = #[]`) whenever every unit in `pool.units` is `BEq`-reflexive. -/
theorem manaPool_removeUnits_self (pool : ManaPool)
    (hbeq : ∀ u ∈ pool.units, (u == u) = true) :
    (pool.removeUnits pool.units).units = #[] := by
  unfold ManaPool.removeUnits
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List ManaUnit),
      (∀ u ∈ xs, (u == u) = true) →
      (xs.foldl ManaPool.removeUnit { units := xs.toArray }).units = #[] by
    have h := this pool.units.toList (fun u hu => hbeq u (Array.mem_toList_iff.mp hu))
    simpa using h
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons u rest ih =>
    intro hxs
    simp only [List.foldl_cons]
    have hrm : ManaPool.removeUnit { units := (u :: rest).toArray } u =
        { units := rest.toArray } := by
      have hfind : (u :: rest).toArray.findIdx? (· == u) = some 0 := by
        rw [Array.findIdx?_eq_some_iff_getElem]
        refine ⟨by simp, ?_, fun j hj => by omega⟩
        change (u == u) = true
        exact hxs u List.mem_cons_self
      have herase : ManaPool.eraseFirst? (u :: rest).toArray (· == u) =
          some (((u :: rest).toArray.eraseIdx 0 (by simp)), u) := by
        unfold ManaPool.eraseFirst?
        split
        · rename_i i h
          have hi0 : i = 0 := Option.some.inj (h.symm.trans hfind)
          subst hi0
          rfl
        · rename_i h
          exact absurd (h.symm.trans hfind) (by simp)
      unfold ManaPool.removeUnit
      rw [herase]
      dsimp only
      congr 1
      apply Array.ext'
      rw [Array.toList_eraseIdx]
      rfl
    rw [hrm]
    exact ih (fun v hv => hxs v (List.mem_cons_of_mem u hv))

/-- Removing a `BEq`-reflexive prefix `ord` from `{ units := ord ++ fb }` via `ManaPool.removeUnits`
leaves exact `{ units := fb }` intact (used to show ordinary mana empties at combat step transitions
while firebending mana survives). -/
theorem manaPool_removeUnits_prefix (ord fb : Array ManaUnit)
    (hbeq : ∀ u ∈ ord, (u == u) = true) :
    (ManaPool.removeUnits { units := ord ++ fb } ord).units = fb := by
  unfold ManaPool.removeUnits
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List ManaUnit),
      (∀ u ∈ xs, (u == u) = true) →
      (xs.foldl ManaPool.removeUnit { units := xs.toArray ++ fb }).units = fb by
    have h := this ord.toList (fun u hu => hbeq u (Array.mem_toList_iff.mp hu))
    simpa using h
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons u rest ih =>
    intro hxs
    simp only [List.foldl_cons]
    have hrm : ManaPool.removeUnit { units := (u :: rest).toArray ++ fb } u =
        { units := rest.toArray ++ fb } := by
      have hpos : 0 < ((u :: rest).toArray ++ fb).size := by simp; omega
      have hfind : ((u :: rest).toArray ++ fb).findIdx? (· == u) = some 0 := by
        rw [Array.findIdx?_eq_some_iff_getElem]
        refine ⟨hpos, ?_, fun j hj => by omega⟩
        have h0 : ((u :: rest).toArray ++ fb)[0]'hpos = u := by
          simp [Array.getElem_append_left]
        rw [h0]
        exact hxs u List.mem_cons_self
      have herase : ManaPool.eraseFirst? ((u :: rest).toArray ++ fb) (· == u) =
          some ((((u :: rest).toArray ++ fb).eraseIdx 0 hpos), ((u :: rest).toArray ++ fb)[0]'hpos) := by
        unfold ManaPool.eraseFirst?
        split
        · rename_i i h
          have hi0 : i = 0 := Option.some.inj (h.symm.trans hfind)
          subst hi0
          rfl
        · rename_i h
          exact absurd (h.symm.trans hfind) (by simp)
      unfold ManaPool.removeUnit
      rw [herase]
      dsimp only
      congr 1
      apply Array.ext'
      rw [Array.toList_eraseIdx]
      simp [Array.toList_append]
    rw [hrm]
    exact ih (fun v hv => hxs v (List.mem_cons_of_mem u hv))

/-- CR 702.189a / CR 500.5: Applying `applyPlayerManaEvent` to a targeted `.manaEmptied p ord false none`
event when `p`'s pool holds `ord ++ fb` (with `ord` non-empty and `BEq`-reflexive) removes exact
`ord` and retains exact `fb`. -/
theorem applyPlayerManaEvent_manaEmptied_mixed_preserves_fb (g : Game) (p : PlayerId)
    (ord fb : Array ManaUnit) (hp : p.idx < g.players.size)
    (hordNe : ord.isEmpty = false)
    (hbeq : ∀ u ∈ ord, (u == u) = true)
    (hpool : (g.players[p.idx]'hp).manaPool = { units := ord ++ fb }) :
    let g' := applyPlayerManaEvent g (.manaEmptied p ord false none)
    (g'.players[p.idx]'(by simp [g', applyPlayerManaEvent, hp])).manaPool = { units := fb } := by
  unfold applyPlayerManaEvent
  simp only [hp, ↓reduceDIte, Array.getElem_set_self, hordNe, Bool.not_false, ↓reduceIte, hpool]
  change ManaPool.removeUnits { units := ord ++ fb } ord = { units := fb }
  cases h : ManaPool.removeUnits { units := ord ++ fb } ord with
  | mk us =>
    have hus := manaPool_removeUnits_prefix ord fb hbeq
    rw [h] at hus
    dsimp only at hus
    subst hus
    rfl

/-- CR 702.189a / CR 500.5 / CR 500.5a / CR 725.1–725.2: Applying `applyPlayerManaEvent` to a
targeted `.manaEmptied p units false none` event when `p`'s pool holds non-empty `BEq`-reflexive
`units` (such as unrestricted firebending mana units) empties `p`'s mana pool completely
(`units = #[]`, `red = 0`). -/
theorem applyPlayerManaEvent_manaEmptied_all_clears (g : Game) (p : PlayerId)
    (units : Array ManaUnit) (hp : p.idx < g.players.size)
    (hne : units.isEmpty = false)
    (hbeq : ∀ u ∈ units, (u == u) = true)
    (hpool : (g.players[p.idx]'hp).manaPool = { units := units }) :
    let g' := applyPlayerManaEvent g (.manaEmptied p units false none)
    (g'.players[p.idx]'(by simp [g', applyPlayerManaEvent, hp])).manaPool = {} ∧
    (g'.players[p.idx]'(by simp [g', applyPlayerManaEvent, hp])).manaPool.red = 0 := by
  have hrm : ManaPool.removeUnits { units := units } units = {} := by
    cases h : ManaPool.removeUnits { units := units } units with
    | mk us =>
      have hus := manaPool_removeUnits_self { units := units } hbeq
      rw [h] at hus
      dsimp only at hus
      subst hus
      rfl
  have hmp : (let g' := applyPlayerManaEvent g (.manaEmptied p units false none)
      (g'.players[p.idx]'(by simp [g', applyPlayerManaEvent, hp])).manaPool) = {} := by
    unfold applyPlayerManaEvent
    simp only [hp, ↓reduceDIte, Array.getElem_set_self, hne, Bool.not_false, ↓reduceIte, hpool]
    exact hrm
  exact ⟨hmp, by rw [hmp]; rfl⟩

private theorem withBatch_congr_fb (g : Game) (c : Option EventCause) (f1 f2 : Game → Game)
    (h : ∀ (cb : Option (BatchId × Option EventCause)) (ob : OpenBatchSnapshot) (q : Bool),
      f1 { g with currentBatch := cb, openBatch := ob, openBatchSuppressInteractive := q } =
        f2 { g with currentBatch := cb, openBatch := ob, openBatchSuppressInteractive := q }) :
    g.withBatch c f1 = g.withBatch c f2 := by
  unfold withBatch withBatchReturn withBatchCoreReturn
  cases g.currentBatch with
  | some p =>
    dsimp only
    have h1 :
        { g with
          currentBatch := some (p.1, p.2.orElse fun _ => c)
          openBatchSuppressInteractive :=
            false || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay } =
        { g with
          currentBatch := some (p.1, p.2.orElse fun _ => c)
          openBatch := g.openBatch
          openBatchSuppressInteractive :=
            false || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay } := rfl
    rw [h1, h]
  | none =>
    dsimp only
    rw [h]

private theorem list_forIn_noop_fb {α β : Type} (xs : List α) (s0 : β)
    (f : α → β → Id (ForInStep β))
    (h : ∀ x ∈ xs, f x s0 = pure (.yield s0)) :
    forIn (m := Id) xs s0 f = pure s0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, h x List.mem_cons_self, bind, pure]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem array_forIn_empty_fb {α β : Type} (s0 : β) (f : α → β → Id (ForInStep β)) :
    forIn (m := Id) (#[] : Array α) s0 f = pure s0 := by
  rw [← Array.forIn_toList]; rfl

private theorem filter_isEmpty_of_all_false_fb {α : Type} (xs : Array α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = false) :
    (xs.filter p).isEmpty = true := by
  rw [Array.isEmpty_iff]
  apply Array.ext'
  rw [Array.toList_filter]
  exact List.filter_eq_nil_iff.mpr (fun x hx => by rw [h x (Array.mem_toList_iff.mp hx)]; simp)

/-- CR 702.189a / CR 106.4 / CR 500.5 / CR 703.4q: During any combat step before `endOfCombat`
(`beginningOfCombat`, `declareAttackers`, `declareBlockers`, `combatDamage`) with
`endingCombat = false`, if every living player's mana pool consists solely of firebending
(`keepUntilEndOfCombat = true`) units, `Game.emptyManaPools false` executes a pure no-op `id`
inside `withBatch` (recording zero `.manaEmptied` events and leaving every mana pool untouched). -/
theorem emptyManaPools_combat_only_firebending_noop (g : Game)
    (hstep : isCombatStepBeforeEnd g.step = true)
    (honlyFb : ∀ pl ∈ g.players, g.stillInGame pl.id = true →
      ∀ u ∈ pl.manaPool.units, u.keepUntilEndOfCombat = true) :
    g.emptyManaPools false = g ∨
    g.emptyManaPools false = g.withBatch (some (.turnBased .emptyManaPools)) id := by
  unfold emptyManaPools
  split
  · exact Or.inl rfl
  · right
    apply withBatch_congr_fb
    intro cb ob q
    generalize hg0 : ({ g with currentBatch := cb, openBatch := ob, openBatchSuppressInteractive := q } : Game) = g0
    have hpls0 : g0.players = g.players := by rw [← hg0]
    have hlivEq : ∀ pid, g0.stillInGame pid = g.stillInGame pid := fun pid => by
      rw [← hg0]; rfl
    have hin : (g.step == .beginningOfCombat || g.step == .declareAttackers ||
        g.step == .declareBlockers || g.step == .combatDamage) = true := hstep
    dsimp only [Id.run, id]
    rw [hpls0, ← Array.forIn_toList]
    apply list_forIn_noop_fb
    intro pl hpl
    by_cases hcond : (g0.stillInGame pl.id && !pl.manaPool.isEmpty) = true
    · simp only [hcond, ↓reduceIte, bind, pure]
      have hliv : g.stillInGame pl.id = true := by
        rw [← hlivEq]
        exact (Bool.and_eq_true _ _).mp hcond |>.1
      have hfbPl := honlyFb pl (Array.mem_toList_iff.mp hpl) hliv
      rw [filter_isEmpty_of_all_false_fb pl.manaPool.toUnits _ (fun u hu => by
        have hke := hfbPl u hu
        simp [hke, hin])]
      rfl
    · simp only [hcond]
      rfl

/-- Helper: on a clean board (`g.battlefield = #[]`, `g.activeEffects = #[]`) with a single living
player `pl` whose pool is non-empty, `g.emptyManaPools endingCombat` filters `pl.manaPool.units`
by `!survives u` (where `survives u = (u.keepUntilEndOfTurn && g.step != .cleanup) ||
(u.keepUntilEndOfCombat && !endingCombat && isCombatStepBeforeEnd g.step)`) and records
`GameEvent.manaEmptied g.turnNumber pl.id units false` inside `withBatch` whenever `units` is
non-empty. -/
theorem emptyManaPools_singleton_clean_eq (g : Game) (pl : Player) (endingCombat : Bool)
    (hpls : g.players = #[pl])
    (hbf : g.battlefield = #[])
    (heff : g.activeEffects = #[])
    (hliv : g.stillInGame pl.id = true)
    (hpoolNe : pl.manaPool.isEmpty = false) :
    let survives : ManaUnit → Bool := fun u =>
      (u.keepUntilEndOfTurn && g.step != .cleanup) ||
      (u.keepUntilEndOfCombat && (!endingCombat && isCombatStepBeforeEnd g.step))
    let units := pl.manaPool.units.filter (fun u => !survives u)
    g.emptyManaPools endingCombat =
      g.withBatch (some (.turnBased .emptyManaPools)) fun g0 =>
        if units.isEmpty then g0
        else
          (g0.logMsg s!"{pl.name} empties mana pool ({pl.manaPool})").record
            (GameEvent.manaEmptied g0.turnNumber pl.id units false
              (cause := some (.turnBased .emptyManaPools))) := by
  unfold emptyManaPools
  have hany : g.players.any (fun p => g.stillInGame p.id && !p.manaPool.isEmpty) = true := by
    rw [hpls]
    simp [hliv, hpoolNe]
  simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  apply withBatch_congr_fb
  intro cb ob q
  generalize hg0 : ({ g with currentBatch := cb, openBatch := ob, openBatchSuppressInteractive := q } : Game) = g0
  have hpls0 : g0.players = #[pl] := by rw [← hg0]; exact hpls
  have hbf0 : g0.battlefield = #[] := by rw [← hg0]; exact hbf
  have heff0 : g0.activeEffects = #[] := by rw [← hg0]; exact heff
  have hliv0 : g0.stillInGame pl.id = true := by rw [← hg0]; exact hliv
  dsimp only [Id.run]
  rw [hpls0, ← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil, hliv0, hpoolNe, Bool.not_false, Bool.and_true,
    ↓reduceIte, hbf0, heff0, array_forIn_empty_fb, Array.any_empty, ManaPool.toUnits,
    isCombatStepBeforeEnd, bind, pure]
  by_cases hun : (pl.manaPool.units.filter (fun u =>
      !((u.keepUntilEndOfTurn && g.step != .cleanup) ||
        (u.keepUntilEndOfCombat && (!endingCombat &&
          (g.step == .beginningOfCombat || g.step == .declareAttackers ||
           g.step == .declareBlockers || g.step == .combatDamage)))))).isEmpty = true
  · simp only [hun, ↓reduceIte]
  · simp only [hun, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- CR 702.189a / CR 106.4 / CR 500.5 / CR 703.4q: During any combat step before `endOfCombat`
(`endingCombat = false`), on a clean board where living player `pl` holds ordinary mana `ord`
(`keepUntilEndOfTurn = false`, `keepUntilEndOfCombat = false`, non-empty) alongside firebending
mana `fb` (`keepUntilEndOfCombat = true`), `Game.emptyManaPools false` records
`GameEvent.manaEmptied ... pl.id ord false` ONLY for `ord`—never emptying `fb`—and
`applyPlayerManaEvent` leaves exact `{ units := fb }` in `pl`'s mana pool. -/
theorem emptyManaPools_combat_mixed_preserves_firebending (g : Game) (pl : Player)
    (ord fb : Array ManaUnit)
    (hpls : g.players = #[pl])
    (hbf : g.battlefield = #[])
    (heff : g.activeEffects = #[])
    (hliv : g.stillInGame pl.id = true)
    (hstep : isCombatStepBeforeEnd g.step = true)
    (hpool : pl.manaPool = { units := ord ++ fb })
    (hordNe : ord.isEmpty = false)
    (hord : ∀ u ∈ ord, u.keepUntilEndOfTurn = false ∧ u.keepUntilEndOfCombat = false)
    (hfb : ∀ u ∈ fb, u.keepUntilEndOfCombat = true) :
    g.emptyManaPools false =
      g.withBatch (some (.turnBased .emptyManaPools)) fun g0 =>
        (g0.logMsg s!"{pl.name} empties mana pool ({pl.manaPool})").record
          (GameEvent.manaEmptied g0.turnNumber pl.id ord false
            (cause := some (.turnBased .emptyManaPools))) := by
  have hpoolNe : pl.manaPool.isEmpty = false := by
    rw [hpool]
    unfold ManaPool.isEmpty
    apply Bool.eq_false_iff.mpr
    intro h
    have hsz := Array.isEmpty_iff_size_eq_zero.mp h
    rw [Array.size_append] at hsz
    have hordPos : ord.size ≠ 0 := fun hz =>
      Bool.noConfusion (hordNe.symm.trans (Array.isEmpty_iff_size_eq_zero.mpr hz))
    omega
  rw [emptyManaPools_singleton_clean_eq g pl false hpls hbf heff hliv hpoolNe]
  have hfilt : (pl.manaPool.units.filter (fun u =>
      !((u.keepUntilEndOfTurn && g.step != .cleanup) ||
        (u.keepUntilEndOfCombat && (!false && isCombatStepBeforeEnd g.step))))) = ord := by
    rw [hpool]
    apply Array.ext'
    rw [Array.toList_filter, Array.toList_append, List.filter_append]
    have h1 : ord.toList.filter (fun u =>
        !((u.keepUntilEndOfTurn && g.step != .cleanup) ||
          (u.keepUntilEndOfCombat && (!false && isCombatStepBeforeEnd g.step)))) = ord.toList :=
      List.filter_eq_self.mpr (fun u hu => by
        rcases hord u (Array.mem_toList_iff.mp hu) with ⟨heot, heoc⟩
        simp [heot, heoc])
    have h2 : fb.toList.filter (fun u =>
        !((u.keepUntilEndOfTurn && g.step != .cleanup) ||
          (u.keepUntilEndOfCombat && (!false && isCombatStepBeforeEnd g.step)))) = [] :=
      List.filter_eq_nil_iff.mpr (fun u hu => by
        rw [hfb u (Array.mem_toList_iff.mp hu), hstep]; simp)
    rw [h1, h2, List.append_nil]
  simp only [hfilt, hordNe, Bool.false_eq_true, ↓reduceIte]

/-- CR 702.189a / CR 106.4 / CR 500.5 / CR 500.5a / CR 703.4q: At `endOfCombat` (the end of the
combat phase per CR 500.5a) or any non-combat step (`isCombatStepBeforeEnd g.step = false`), on a
clean board where living player `pl` holds non-empty firebending units `fb` (`keepUntilEndOfTurn = false`),
`Game.emptyManaPools false` records `GameEvent.manaEmptied ... pl.id fb false` covering ALL of `fb`
(which empties `pl`'s mana pool to `{}` per `applyPlayerManaEvent_manaEmptied_all_clears`). -/
theorem emptyManaPools_postCombat_clears_firebending (g : Game) (pl : Player)
    (fb : Array ManaUnit)
    (hpls : g.players = #[pl])
    (hbf : g.battlefield = #[])
    (heff : g.activeEffects = #[])
    (hliv : g.stillInGame pl.id = true)
    (hstep : isCombatStepBeforeEnd g.step = false)
    (hpool : pl.manaPool = { units := fb })
    (hfbNe : fb.isEmpty = false)
    (hnoEot : ∀ u ∈ fb, u.keepUntilEndOfTurn = false) :
    g.emptyManaPools false =
      g.withBatch (some (.turnBased .emptyManaPools)) fun g0 =>
        (g0.logMsg s!"{pl.name} empties mana pool ({pl.manaPool})").record
          (GameEvent.manaEmptied g0.turnNumber pl.id fb false
            (cause := some (.turnBased .emptyManaPools))) := by
  have hpoolNe : pl.manaPool.isEmpty = false := by rw [hpool]; exact hfbNe
  rw [emptyManaPools_singleton_clean_eq g pl false hpls hbf heff hliv hpoolNe]
  have hfilt : (pl.manaPool.units.filter (fun u =>
      !((u.keepUntilEndOfTurn && g.step != .cleanup) ||
        (u.keepUntilEndOfCombat && (!false && isCombatStepBeforeEnd g.step))))) = fb := by
    rw [hpool]
    apply Array.ext'
    rw [Array.toList_filter]
    exact List.filter_eq_self.mpr (fun u hu => by
      rw [hnoEot u (Array.mem_toList_iff.mp hu), hstep]; simp)
  simp only [hfilt, hfbNe, Bool.false_eq_true, ↓reduceIte]

/-- CR 725.1 / CR 725.2 / CR 702.189a: When a combat phase or turn ends early
(`endingCombat = true`, called by `endCombatPhaseAfterCombatExpiry` and `endTurnAfterCombatExpiry`),
even during `declareAttackers`, `declareBlockers`, or `combatDamage`, `Game.emptyManaPools true`
records `GameEvent.manaEmptied ... pl.id fb false` covering ALL firebending units `fb`
(`keepUntilEndOfTurn = false`), emptying them completely. -/
theorem emptyManaPools_endingCombat_clears_firebending (g : Game) (pl : Player)
    (fb : Array ManaUnit)
    (hpls : g.players = #[pl])
    (hbf : g.battlefield = #[])
    (heff : g.activeEffects = #[])
    (hliv : g.stillInGame pl.id = true)
    (hpool : pl.manaPool = { units := fb })
    (hfbNe : fb.isEmpty = false)
    (hnoEot : ∀ u ∈ fb, u.keepUntilEndOfTurn = false) :
    g.emptyManaPools true =
      g.withBatch (some (.turnBased .emptyManaPools)) fun g0 =>
        (g0.logMsg s!"{pl.name} empties mana pool ({pl.manaPool})").record
          (GameEvent.manaEmptied g0.turnNumber pl.id fb false
            (cause := some (.turnBased .emptyManaPools))) := by
  have hpoolNe : pl.manaPool.isEmpty = false := by rw [hpool]; exact hfbNe
  rw [emptyManaPools_singleton_clean_eq g pl true hpls hbf heff hliv hpoolNe]
  have hfilt : (pl.manaPool.units.filter (fun u =>
      !((u.keepUntilEndOfTurn && g.step != .cleanup) ||
        (u.keepUntilEndOfCombat && (!true && isCombatStepBeforeEnd g.step))))) = fb := by
    rw [hpool]
    apply Array.ext'
    rw [Array.toList_filter]
    exact List.filter_eq_self.mpr (fun u hu => by
      rw [hnoEot u (Array.mem_toList_iff.mp hu)]; simp)
  simp only [hfilt, hfbNe, Bool.false_eq_true, ↓reduceIte]

/-! ### 9. CR 702.189b / CR 102.2–102.3 / CR 109.5 / CR 603.2 / CR 603.2c / CR 603.10 / CR 810.5 — `"Whenever You Firebend"` Watcher Triggers & Turn History -/

/-- CR 702.189b: `applyPlayerEvent` on `.bent p k` is a pure history/trigger event leaving `g`
identically unchanged (preserving all players, mana pools, objects, and continuous effects). -/
theorem applyPlayerEvent_bent_noop (g : Game) (p : PlayerId) (k : BendingKind) :
    applyPlayerEvent g (.bent p k) = g := rfl

/-- CR 702.189b: `applyChange` on `.rules (.player (.bent p k))` leaves `g` identically unchanged. -/
theorem applyChange_bent_noop (g : Game) (p : PlayerId) (k : BendingKind) (evIdx? : Option Nat := none) :
    applyChange g (.rules (.player (.bent p k))) evIdx? = g := rfl

/-- CR 702.189b / CR 603.2 / CR 603.10: `TriggerPattern.bend who kinds` is a non-look-back,
non-attack pattern (`usesLookBack = false`, `isAttackTrigger = false`) with no outer `when`
conditions. -/
theorem bend_pattern_flags (who : PlayerFilter) (kinds : Array BendingKind) :
    (TriggerPattern.bend who kinds).usesLookBack = false ∧
    (TriggerPattern.bend who kinds).isAttackTrigger = false ∧
    (TriggerPattern.bend who kinds).outerWhenConds = #[] :=
  ⟨rfl, rfl, rfl⟩

/-- CR 702.189b / CR 603.2: `patternCouldMatchMask` for `TriggerPattern.bend who kinds` checks
`m.hasPlayerAction`. -/
theorem patternCouldMatchMask_bend (m : BatchEventMask) (who : PlayerFilter)
    (kinds : Array BendingKind) :
    patternCouldMatchMask m (.bend who kinds) = m.hasPlayerAction := rfl

/-- CR 702.189b / CR 603.2: A singleton `GameEvent.bent turn p .firebend cause` batch sets
`hasPlayerAction = true` and passes `patternCouldMatchMask` for `TriggerPattern.bend who kinds`. -/
theorem batchEventMask_ofBatch_bent_firebend (turn : Nat) (p : PlayerId) (cause : EventCause)
    (hcl : Bool) (who : PlayerFilter) (kinds : Array BendingKind) :
    let m := BatchEventMask.ofBatch #[GameEvent.bent turn p .firebend cause] hcl
    m.hasPlayerAction = true ∧
    patternCouldMatchMask m (.bend who kinds) = true :=
  ⟨rfl, rfl⟩

/-- CR 702.189b / CR 603.2 / CR 603.2c: Exact `matchAtomicPattern` characterization for
`TriggerPattern.bend who kinds` (with `ab.grouping = .perOccurrence`) on a singleton
`GameEvent.bent turn p k cause` batch: fires once with `causeController = some p`,
`groupPlayer? = some p` iff `kinds.contains k && post.matchTriggerPlayerFilter src srcCtrl who p`. -/
theorem matchAtomicPattern_bend_singleton (pre : GameSnapshot) (post : Game) (board : Game)
    (turn : Nat) (p : PlayerId) (k : BendingKind) (cause : EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (ab : TriggeredAbility)
    (who : PlayerFilter) (kinds : Array BendingKind)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hgrp : ab.grouping = .perOccurrence) :
    matchAtomicPattern pre post #[GameEvent.bent turn p k cause] board src srcCtrl ab
        (.bend who kinds) controlLostList matchCtx? =
      if kinds.contains k && post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) then
        #[{ eventIdx := 0, causeController := some p, groupPlayer? := some p }]
      else #[] := by
  unfold matchAtomicPattern
  dsimp only
  rw [hgrp, applyBatchGrouping_perOccurrence_fb]
  unfold matchStepAndMiscPattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : Std.Legacy.Range.size
      { start := 0, stop := (#[GameEvent.bent turn p k cause] : Array GameEvent).size, step := 1,
        step_pos := by omega } = 1 := by simp [Std.Legacy.Range.size]
  have hget : (#[GameEvent.bent turn p k cause] : Array GameEvent)[0]? =
      some (GameEvent.bent turn p k cause) := rfl
  rw [hsz]
  simp only [List.range', List.forIn_cons, List.forIn_nil, hget, bind, pure]
  simp only [GameEvent.bent, GameEvent.change]
  cases hk : kinds.contains k with
  | false => rfl
  | true =>
    cases hp : post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) <;> rfl

private theorem matchesPlayerFilterWith_you_fb (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (p : PlayerId)
    (hlb : env.lookBackState? = none) :
    EvalExpr.matchesPlayerFilterWith ops g env .you p =
      (g.stillInGame p && (p == env.controller)) := by
  unfold EvalExpr.matchesPlayerFilterWith EvalExpr.defaultEvalFuel
  rw [EvalExpr.matchesPlayerFilterFuel.eq_def]
  change ((false || (EvalExpr.boardState g env).stillInGame p) &&
    EvalExpr.matchesPlayerRelation (EvalExpr.boardState g env) env .you p false &&
    EvalExpr.evalPlayerPredFuel ops g env p .any false 4095) =
    (g.stillInGame p && (p == env.controller))
  have hst : EvalExpr.boardState g env = g := by simp [EvalExpr.boardState, hlb]
  have hpred : EvalExpr.evalPlayerPredFuel ops g env p .any false 4095 = g.stillInGame p := by
    rw [EvalExpr.evalPlayerPredFuel.eq_def]
    change (if (!false && !(EvalExpr.boardState g env).stillInGame p) = true then false
      else true) = g.stillInGame p
    rw [hst]
    cases g.stillInGame p <;> rfl
  rw [hst, hpred]
  unfold EvalExpr.matchesPlayerRelation
  cases hliv : g.stillInGame p <;> simp

private theorem matchTriggerPlayerFilter_you_fb (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (p : PlayerId) (matchCtx? : Option TriggerMatchCtx) :
    g.matchTriggerPlayerFilter src srcCtrl .you p (matchCtx? := matchCtx?) =
      (g.stillInGame p && (p == srcCtrl)) := by
  unfold matchTriggerPlayerFilter
  cases matchCtx? with
  | none =>
    unfold matchStaticPlayerFilterL5 matchStaticPlayerFilterCore
    exact matchesPlayerFilterWith_you_fb _ g _ p rfl
  | some mc =>
    exact matchesPlayerFilterWith_you_fb _ g _ p rfl

private theorem matchesPlayerFilterWith_any_fb (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (p : PlayerId)
    (hlb : env.lookBackState? = none) :
    EvalExpr.matchesPlayerFilterWith ops g env .any p = g.stillInGame p := by
  unfold EvalExpr.matchesPlayerFilterWith EvalExpr.defaultEvalFuel
  rw [EvalExpr.matchesPlayerFilterFuel.eq_def]
  change ((false || (EvalExpr.boardState g env).stillInGame p) &&
    EvalExpr.matchesPlayerRelation (EvalExpr.boardState g env) env .anyPlayer p false &&
    EvalExpr.evalPlayerPredFuel ops g env p .any false 4095) = g.stillInGame p
  have hst : EvalExpr.boardState g env = g := by simp [EvalExpr.boardState, hlb]
  have hpred : EvalExpr.evalPlayerPredFuel ops g env p .any false 4095 = g.stillInGame p := by
    rw [EvalExpr.evalPlayerPredFuel.eq_def]
    change (if (!false && !(EvalExpr.boardState g env).stillInGame p) = true then false
      else true) = g.stillInGame p
    rw [hst]
    cases g.stillInGame p <;> rfl
  rw [hst, hpred]
  unfold EvalExpr.matchesPlayerRelation
  cases hliv : g.stillInGame p <;> simp

private theorem matchTriggerPlayerFilter_any_fb (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (p : PlayerId) (matchCtx? : Option TriggerMatchCtx) :
    g.matchTriggerPlayerFilter src srcCtrl .any p (matchCtx? := matchCtx?) = g.stillInGame p := by
  unfold matchTriggerPlayerFilter
  cases matchCtx? with
  | none =>
    unfold matchStaticPlayerFilterL5 matchStaticPlayerFilterCore
    exact matchesPlayerFilterWith_any_fb _ g _ p rfl
  | some mc =>
    exact matchesPlayerFilterWith_any_fb _ g _ p rfl

/-- CR 702.189b: Exact characterization of `"Whenever a player firebends"`
(`.bend .any #[.firebend]`) on a singleton `GameEvent.bent turn p .firebend cause`:
triggers iff `post.stillInGame p = true` (matching any living player `p` whose firebending ability
resolves, including the source's controller, Two-Headed Giant teammates, and opponents). -/
theorem matchAtomicPattern_bend_any_firebend (pre : GameSnapshot) (post : Game) (board : Game)
    (turn : Nat) (p : PlayerId) (cause : EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (ab : TriggeredAbility)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hgrp : ab.grouping = .perOccurrence) :
    matchAtomicPattern pre post #[GameEvent.bent turn p .firebend cause] board src srcCtrl ab
        (.bend .any #[.firebend]) controlLostList matchCtx? =
      if post.stillInGame p then
        #[{ eventIdx := 0, causeController := some p, groupPlayer? := some p }]
      else #[] := by
  rw [matchAtomicPattern_bend_singleton pre post board turn p .firebend cause src srcCtrl ab
    .any #[.firebend] controlLostList matchCtx? hgrp]
  have hcont : (#[BendingKind.firebend]).contains .firebend = true := by
    rw [Array.contains, ← Array.any_toList]; decide
  rw [hcont, Bool.true_and, matchTriggerPlayerFilter_any_fb]

/-- CR 702.189b / CR 109.5 / CR 102.2 / CR 102.3 / CR 810.5: Exact characterization of `"Whenever you
firebend"` (`.bend .you #[.firebend]`) on a singleton `GameEvent.bent turn p .firebend cause`:
triggers iff `p == srcCtrl` (CR 109.5: `"you"` is the controller of the source when the ability
triggered) and `post.stillInGame p = true` (the shared live-player `stillInGame` guard, excluding
opponents per CR 102.2, Two-Headed Giant teammates per CR 102.3 / CR 810.5, and departed
players). -/
theorem matchAtomicPattern_bend_you_firebend (pre : GameSnapshot) (post : Game) (board : Game)
    (turn : Nat) (p : PlayerId) (cause : EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (ab : TriggeredAbility)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hgrp : ab.grouping = .perOccurrence) :
    matchAtomicPattern pre post #[GameEvent.bent turn p .firebend cause] board src srcCtrl ab
        (.bend .you #[.firebend]) controlLostList matchCtx? =
      if post.stillInGame p && (p == srcCtrl) then
        #[{ eventIdx := 0, causeController := some p, groupPlayer? := some p }]
      else #[] := by
  rw [matchAtomicPattern_bend_singleton pre post board turn p .firebend cause src srcCtrl ab
    .you #[.firebend] controlLostList matchCtx? hgrp]
  have hcont : (#[BendingKind.firebend]).contains .firebend = true := by
    rw [Array.contains, ← Array.any_toList]; decide
  rw [hcont, Bool.true_and, matchTriggerPlayerFilter_you_fb]

/-- CR 702.189b / CR 109.5: `"Whenever you bend"` (`.bend .you #[.waterbend, .earthbend, .firebend, .airbend]`)
also triggers when `srcCtrl` firebends (`post.stillInGame srcCtrl = true`). -/
theorem matchAtomicPattern_bend_you_anyBend_firebend (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (cause : EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (ab : TriggeredAbility)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hgrp : ab.grouping = .perOccurrence)
    (hliv : post.stillInGame srcCtrl = true) :
    matchAtomicPattern pre post #[GameEvent.bent turn srcCtrl .firebend cause] board src srcCtrl ab
        (.bend .you #[.waterbend, .earthbend, .firebend, .airbend]) controlLostList matchCtx? =
      #[{ eventIdx := 0, causeController := some srcCtrl, groupPlayer? := some srcCtrl }] := by
  rw [matchAtomicPattern_bend_singleton pre post board turn srcCtrl .firebend cause src srcCtrl ab
    .you #[.waterbend, .earthbend, .firebend, .airbend] controlLostList matchCtx? hgrp]
  have hcont : (#[BendingKind.waterbend, .earthbend, .firebend, .airbend]).contains .firebend = true := by
    rw [Array.contains, ← Array.any_toList]; decide
  rw [hcont, matchTriggerPlayerFilter_you_fb, hliv]
  have hself : (srcCtrl == srcCtrl) = true := by
    cases srcCtrl with
    | mk idx =>
      unfold BEq.beq instBEqPlayerId instBEqPlayerId.beq
      simp
  rw [hself]
  rfl

/-- CR 702.189b: Non-firebending bend events (`.waterbend`, `.earthbend`, `.airbend`) never
trigger `"Whenever ... firebends"` (`.bend who #[.firebend]`). -/
theorem matchAtomicPattern_bend_firebend_rejects_other_kinds (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId) (k : BendingKind) (cause : EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (ab : TriggeredAbility) (who : PlayerFilter)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hgrp : ab.grouping = .perOccurrence)
    (hne : k ≠ .firebend) :
    matchAtomicPattern pre post #[GameEvent.bent turn p k cause] board src srcCtrl ab
        (.bend who #[.firebend]) controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_bend_singleton pre post board turn p k cause src srcCtrl ab
    who #[.firebend] controlLostList matchCtx? hgrp]
  have hno : (#[BendingKind.firebend]).contains k = false := by
    rw [Array.contains, ← Array.any_toList]
    cases k <;> first | exact absurd rfl hne | decide
  rw [hno]
  rfl

/-- CR 702.189b: Non-bend events (such as `attackersDeclared` before resolution or `manaAdded` from
a non-firebending mana source) never trigger `TriggerPattern.bend who kinds`. -/
theorem matchAtomicPattern_bend_nonBent_empty (pre : GameSnapshot) (post : Game) (board : Game)
    (e : GameEvent) (src : GameObject) (srcCtrl : PlayerId) (ab : TriggeredAbility)
    (who : PlayerFilter) (kinds : Array BendingKind)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hgrp : ab.grouping = .perOccurrence)
    (hnon : ∀ p k, e.change ≠ .rules (.player (.bent p k))) :
    matchAtomicPattern pre post #[e] board src srcCtrl ab (.bend who kinds)
        controlLostList matchCtx? = #[] := by
  unfold matchAtomicPattern
  dsimp only
  rw [hgrp, applyBatchGrouping_perOccurrence_fb]
  unfold matchStepAndMiscPattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : Std.Legacy.Range.size
      { start := 0, stop := (#[e] : Array GameEvent).size, step := 1, step_pos := by omega } = 1 := by
    simp [Std.Legacy.Range.size]
  have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
  simp only [hsz, List.range', List.forIn_cons, List.forIn_nil, hget, bind, pure]
  cases hch : e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | player pe =>
      cases pe with
      | bent p k => exact absurd hch (hnon p k)
      | _ => rfl
    | _ => rfl

private theorem list_forIn'_early_true_fb (xs : List Nat)
    (f : (j : Nat) → j ∈ xs → (Option Bool × Unit) → Id (ForInStep (Option Bool × Unit)))
    (hstep : ∀ (j : Nat) (hj : j ∈ xs),
      f j hj (none, ()) = pure (ForInStep.done (some true, ())) ∨
      f j hj (none, ()) = pure (ForInStep.yield (none, ())))
    (i : Nat) (hiMem : i ∈ xs)
    (hhit : f i hiMem (none, ()) = pure (ForInStep.done (some true, ()))) :
    (forIn' (m := Id) xs ((none : Option Bool), ()) f).1 = some true := by
  induction xs with
  | nil => cases hiMem
  | cons x rest ih =>
    simp only [List.forIn'_cons]
    cases hstep x List.mem_cons_self with
    | inl hdone =>
      rw [hdone]; rfl
    | inr hyield =>
      rw [hyield]
      simp only [bind, pure]
      cases List.mem_cons.mp hiMem with
      | inl heq =>
        subst heq
        rw [hhit] at hyield
        cases hyield
      | inr hrest =>
        exact ih (fun j hj => f j (List.mem_cons_of_mem x hj))
          (fun j hj => hstep j (List.mem_cons_of_mem x hj)) hrest hhit

private theorem forIn'_range_early_true_fb (start hi' i : Nat)
    (f : (j : Nat) → j ∈ [start:hi'] → (Option Bool × Unit) → Id (ForInStep (Option Bool × Unit)))
    (hlo : start ≤ i) (hhi : i < hi')
    (hstep : ∀ (j : Nat) (hj : j ∈ [start:hi']),
      f j hj (none, ()) = pure (ForInStep.done (some true, ())) ∨
      f j hj (none, ()) = pure (ForInStep.yield (none, ())))
    (hhit : ∀ (hi : i ∈ [start:hi']),
      f i hi (none, ()) = pure (ForInStep.done (some true, ()))) :
    (ForIn'.forIn' (m := Id) [start:hi'] ((none : Option Bool), ()) f).1 = some true := by
  have hmem : i ∈ List.range' start ([start:hi'] : Std.Legacy.Range).size 1 := by
    rw [List.mem_range']
    refine ⟨i - start, ?_, by omega⟩
    simp [Std.Legacy.Range.size]
    omega
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  exact list_forIn'_early_true_fb _ _ (fun j hj => hstep j _) i hmem (hhit _)

private theorem list_forIn'_push_mem_preserve_fb {α : Type} (xs : List Nat) (acc : Array α)
    (f : (j : Nat) → j ∈ xs → Array α → Id (ForInStep (Array α)))
    (hmono : ∀ (j : Nat) (hj : j ∈ xs) (a : Array α),
      ∃ a' : Array α, f j hj a = pure (.yield a') ∧ ∀ x ∈ a, x ∈ a')
    (v : α) (hv : v ∈ acc) :
    v ∈ (forIn' (m := Id) xs acc f).run := by
  induction xs generalizing acc with
  | nil => exact hv
  | cons x rest ih =>
    simp only [List.forIn'_cons, Id.run, bind, pure] at *
    rcases hmono x List.mem_cons_self acc with ⟨a', hfx, ha'⟩
    rw [hfx]
    exact ih a' (fun j hj => f j (List.mem_cons_of_mem x hj))
      (fun j hj a => hmono j (List.mem_cons_of_mem x hj) a) (ha' v hv)

private theorem list_forIn'_push_mem_hit_fb {α : Type} (xs : List Nat) (acc : Array α)
    (f : (j : Nat) → j ∈ xs → Array α → Id (ForInStep (Array α)))
    (hmono : ∀ (j : Nat) (hj : j ∈ xs) (a : Array α),
      ∃ a' : Array α, f j hj a = pure (.yield a') ∧ ∀ x ∈ a, x ∈ a')
    (k : Nat) (hk : k ∈ xs) (v : α)
    (hhit : ∀ (a : Array α), ∃ a' : Array α, f k hk a = pure (.yield a') ∧ v ∈ a') :
    v ∈ (forIn' (m := Id) xs acc f).run := by
  induction xs generalizing acc with
  | nil => cases hk
  | cons x rest ih =>
    simp only [List.forIn'_cons, Id.run, bind, pure] at *
    cases List.mem_cons.mp hk with
    | inl heq =>
      subst heq
      rcases hhit acc with ⟨a', hfx, hv'⟩
      rw [hfx]
      exact list_forIn'_push_mem_preserve_fb rest a' (fun j hj => f j (List.mem_cons_of_mem _ hj))
        (fun j hj a => hmono j (List.mem_cons_of_mem _ hj) a) v hv'
    | inr hrest =>
      rcases hmono x List.mem_cons_self acc with ⟨a', hfx, _⟩
      rw [hfx]
      exact ih a' (fun j hj => f j (List.mem_cons_of_mem x hj))
        (fun j hj a => hmono j (List.mem_cons_of_mem x hj) a) hrest hhit

private theorem mem_playersInOrderFrom_fb (g : Game) (start p : PlayerId)
    (eligible : Player → Bool)
    (hp : p.idx < g.players.size)
    (helig : eligible (g.players[p.idx]'hp) = true) :
    p ∈ g.playersInOrderFrom start eligible := by
  unfold playersInOrderFrom
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  let n := g.players.size
  have hnPos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hp
  let k :=
    if g.turnOrderReversed then (start.idx % n + n - p.idx) % n
    else (p.idx + n - start.idx % n) % n
  have hkLt : k < n := by
    dsimp only [k]; split <;> exact Nat.mod_lt _ hnPos
  have hmod : (if g.turnOrderReversed = true then (start.idx + n - k) % n else (start.idx + k) % n) = p.idx := by
    have h1 : start.idx % n < n := Nat.mod_lt _ hnPos
    by_cases hrev : g.turnOrderReversed = true
    · simp only [hrev, ↓reduceIte]
      have hkEq0 : k = (start.idx % n + n - p.idx) % n := by simp [k, hrev]
      have hkLe : k ≤ n := Nat.le_of_lt hkLt
      have hsum : start.idx + n - k = n * (start.idx / n) + (start.idx % n + n - k) := by
        have := Nat.div_add_mod start.idx n; omega
      rw [hsum, Nat.mul_add_mod_self_left]
      by_cases hge : p.idx ≤ start.idx % n
      · have hkEq : k = start.idx % n - p.idx := by
          rw [hkEq0]
          have : start.idx % n + n - p.idx = (start.idx % n - p.idx) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have : start.idx % n + n - k = p.idx + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
      · have hkEq : k = start.idx % n + n - p.idx := by
          rw [hkEq0]
          exact Nat.mod_eq_of_lt (by omega)
        have : start.idx % n + n - k = p.idx := by omega
        rw [this, Nat.mod_eq_of_lt hp]
    · have hrevF : g.turnOrderReversed = false := Bool.eq_false_iff.mpr hrev
      simp only [hrevF, Bool.false_eq_true, ↓reduceIte]
      have hkEq0 : k = (p.idx + n - start.idx % n) % n := by simp [k, hrevF]
      rw [hkEq0, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : start.idx + (p.idx + n - start.idx % n) = p.idx + n + n * (start.idx / n) := by
        have := Nat.div_add_mod start.idx n; omega
      rw [hsum, Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  have hkMem : k ∈ List.range' 0
      (Std.Legacy.Range.size { start := 0, stop := n, step := 1, step_pos := by omega }) 1 := by
    rw [List.mem_range']
    refine ⟨k, ?_, by omega⟩
    simp [Std.Legacy.Range.size]
    exact hkLt
  refine list_forIn'_push_mem_hit_fb _ #[] _ ?_ k hkMem p ?_
  · intro j hj a
    by_cases helj : eligible (g.playerOf
        ⟨if g.turnOrderReversed = true then (start.idx + g.players.size - j) % g.players.size
         else (start.idx + j) % g.players.size⟩
        (by split <;> exact Nat.mod_lt _ hnPos)) = true
    · simp only [helj, ↓reduceIte]
      exact ⟨a.push _, rfl, fun x hx => Array.mem_push.mpr (Or.inl hx)⟩
    · simp only [helj]
      exact ⟨a, rfl, fun x hx => hx⟩
  · intro a
    have hel : eligible (g.playerOf ⟨if g.turnOrderReversed = true then (start.idx + n - k) % n else (start.idx + k) % n⟩
        (by split <;> exact Nat.mod_lt _ hnPos)) = true := by
      unfold Game.playerOf
      simp only [hmod]
      exact helig
    rw [hel]
    simp only [↓reduceIte]
    refine ⟨a.push ⟨if g.turnOrderReversed = true then (start.idx + n - k) % n else (start.idx + k) % n⟩, rfl, ?_⟩
    have hpeq : (⟨if g.turnOrderReversed = true then (start.idx + n - k) % n else (start.idx + k) % n⟩ : PlayerId) = p := by
      cases p with
      | mk idx => simp only [hmod]
    rw [hpeq]
    exact Array.mem_push_self

/-- CR 702.189b: Turn-history query `.bent .firebend` (`"you've firebent this turn"`) evaluates to
`true` on turn `g.turnNumber` whenever a `GameEvent.bent g.turnNumber env.controller .firebend`
event lies inside `g.turnEventRange g.turnNumber` and `env.controller` is a living player at its
slot in `g.players`. -/
theorem evalEventPatternOnTurnWith_bent_firebend (ops : EvalExpr.CharacteristicOps) (g : Game)
    (env : EvalEnv) (i : Nat) (cause : EventCause)
    (hlb : env.lookBackState? = none)
    (hidx : env.controller.idx < g.players.size)
    (hplId : (g.players[env.controller.idx]'hidx).id = env.controller)
    (hliv : g.stillInGame env.controller = true)
    (hlo : (g.turnEventRange g.turnNumber).1 ≤ i)
    (hhi : i < min (g.turnEventRange g.turnNumber).2 g.events.size)
    (hev : g.events[i]'(Nat.lt_of_lt_of_le hhi (Nat.min_le_right _ _)) =
      GameEvent.bent g.turnNumber env.controller .firebend cause) :
    EvalExpr.evalEventPatternOnTurnWith ops g env g.turnNumber .you (.bent .firebend) = true := by
  cases env with
  | mk ctrl srcId srcSnap tSlots trSubjId trSubjIds trSubjSnap trPlayers trVotes cX evAmt cpObjs sEnv lb lkiObjs cPlayers evIdx grantor trigAtt =>
    dsimp only at hlb hidx hplId hliv hev ⊢
    subst hlb
    unfold EvalExpr.evalEventPatternOnTurnWith
    dsimp only [Id.run, bind, pure]
    let env0 : EvalEnv :=
      { controller := ctrl, sourceId := srcId, sourceSnapshot := srcSnap, targetSlots := tSlots,
        triggerSubjectId := trSubjId, triggerSubjectIds := trSubjIds,
        triggerSubjectSnapshot := trSubjSnap, triggerPlayers := trPlayers, triggerVotes := trVotes,
        chosenX := cX,
        eventAmount := evAmt, costPaidObjects := cpObjs, stepEnv := sEnv, lookBackState? := none,
        lkiObjects := lkiObjs, chosenPlayers := cPlayers, eventIdx? := evIdx, grantorId? := grantor,
        triggerAttachmentId? := trigAtt }
    have hpidsMem : ctrl ∈
        g.players.filterMap (fun pl => if pl.id == ctrl then some pl.id else none) := by
      rw [← Array.mem_toList_iff, Array.toList_filterMap, List.mem_filterMap]
      refine ⟨g.players[ctrl.idx]'hidx, Array.mem_toList_iff.mpr (Array.getElem_mem hidx), ?_⟩
      simp [hplId]
    have hne : (g.players.filterMap (fun pl => if pl.id == ctrl then some pl.id else none)).isEmpty = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      rw [Array.isEmpty_iff.mp he] at hpidsMem
      simp at hpidsMem
    have hcont : (g.players.filterMap (fun pl => if pl.id == ctrl then some pl.id else none)).contains ctrl = true :=
      Array.contains_iff_mem.mpr hpidsMem
    split
    · rename_i hEmpty
      change (g.players.filterMap (fun pl => if pl.id == ctrl then some pl.id else none)).isEmpty = true at hEmpty
      rw [hne] at hEmpty
      exact Bool.noConfusion hEmpty
    · have hlo' : ((EvalExpr.boardState g env0).turnEventRange g.turnNumber).1 ≤ i := hlo
      have hhi' : i < min ((EvalExpr.boardState g env0).turnEventRange g.turnNumber).2
          (EvalExpr.boardState g env0).events.size := hhi
      rw [forIn'_range_early_true_fb _ _ i _ hlo' hhi'
        (fun j hj => by
          split
          · exact Or.inl rfl
          · exact Or.inr rfl)
        (fun hi => by
          have hev' : (EvalExpr.boardState g env0).events[i]'(EvalExpr.evalEventPatternOnTurnWith._proof_1 g env0
              ((EvalExpr.boardState g env0).turnEventRange g.turnNumber).1
              ((EvalExpr.boardState g env0).turnEventRange g.turnNumber).2 i hi) =
              GameEvent.bent g.turnNumber ctrl .firebend cause := hev
          split
          · rfl
          · rename_i hneg
            exfalso
            apply hneg
            rw [hev']
            simp only [GameEvent.bent, GameEvent.turn, GameEvent.change]
            have hfbEq : (BendingKind.firebend == .firebend) = true := rfl
            have htn : (g.turnNumber == g.turnNumber) = true := by simp
            change (g.turnNumber == g.turnNumber &&
              (BendingKind.firebend == .firebend && (PlayerFilter.you == .any ||
                (g.players.filterMap (fun pl => if pl.id == ctrl then some pl.id else none)).contains ctrl))) = true
            rw [htn, hfbEq, hcont]
            simp)]

end Game
end Mtg.Engine
