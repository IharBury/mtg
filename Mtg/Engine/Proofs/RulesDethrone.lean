import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Game.StateBasedActions
import Mtg.Engine.Game.Turns
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.LayersEvalExprCore
import Mtg.Engine.Proofs.RulesDethroneLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.105 Dethrone Trigger-Matching, Resolution, Counter, Layer-7, Cleanup & SBA Proofs (`Mtg.Engine.Proofs.RulesDethrone`)

Re-exports `Mtg.Engine.Proofs.RulesDethroneLayer6` (CR 702.105a AST / `MechanicKeyword.dethrone` &
`SimpleKeyword.mechanic .dethrone` metadata & parsing / `KeywordTag` matching /
`KeywordAbility.expand` producing `dethroneTrigger` / Layer-3 text-change invariance, CR 702.105b
cumulative keyword multiplicity & `expandedKeywordTriggers` bijection with `dethroneCount`,
CR 122.1b absence of dethrone keyword counters, and CR 613.1f Layer-6 / LKI / face-down / snapshot
consistency) and proves the full CR 702.105a–b runtime trigger, most-life player predicate,
combat, resolution, counter placement & replacement, Layer 7c–7d P/T, CR 514.2 cleanup
persistence, and CR 704.5q annihilation semantics (`Game/Layers/EvalExprCore.lean`,
`Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`,
`Game/Interpreter/Permanent.lean`, `Game/Expiry.lean`, `Game/Leaving/Permanent.lean`,
`Game/State/PermanentReducers.lean`, `Game/Layers/Layer7.lean`, `Game/Turns.lean`,
`Game/StateBasedActions.lean`):

- **CR 702.105a / CR 104.3a / CR 310.9b / CR 506.4 / CR 508.1m / CR 508.3a /
  CR 509.1g–h / CR 509.3c / CR 603.2 / CR 603.2c / CR 603.10 / CR 800.4a / CR 810.9a
  (Disjunct flattening, `BatchEventMask`, `PlayerPred.mostLife`, and `"attacks"` pattern matching)**:
  - `dethroneTrigger.pattern.flattenDisjuncts` yields the single unconditional (`whenConds = #[]`),
    non-look-back (`usesLookBack = false`, CR 603.10), attack-trigger (`isAttackTrigger = true`,
    CR 508.3a / 603.2d) atomic pattern
    `.attacks (.sameAs .this) (.player { relation := .anyPlayer, pred := .mostLife })`, with
    `triggerUsesEventAmount = false`.
  - `patternCouldMatchMask` tests `m.hasAttack`, and
    `(BatchEventMask.ofBatch batch hcl).hasAttack = true` iff `batch` contains at least one
    `.rules (.combat (.attackersDeclared _ _))` event—so `becameAttacking` (CR 508.3a: creatures
    put onto the battlefield attacking without being declared as attackers never trigger Dethrone),
    `blockersDeclared` (CR 509.1g), `becameBlocked` (CR 509.1h), `addedBlockers` (CR 509.3c),
    `remainedUnblocked` (CR 509.1h), and `removedFromCombat` (CR 506.4) never pass the batch mask.
  - Exact `EvalExpr.evalPlayerPredWith`, `EvalExpr.matchesPlayerFilterWith`, and
    `Game.matchTriggerPlayerFilter` characterizations for `PlayerPred.mostLife` and
    `dethronePlayerFilter` (`Game.hasMostLife`), proving:
    - Holds iff `d` is a living player (`g.stillInGame d = true`) whose life total `pl.life` is
      `≥ q.life` for every living player `q ∈ g.livingPlayers`—covering strict most life, ties
      (including tying with the attacking creature's controller or another opponent), and signed
      negative life totals.
    - Fails whenever any living player (including the attacking creature's controller) has
      strictly more life than `d`, and whenever `d` is missing or has lost/left the game.
    - Excludes lost and departed players from `g.livingPlayers` (CR 104.3a / 800.4a), so a
      departed player with higher life never blocks a living player from having the most life.
    - In Two-Headed Giant (CR 810.9a), teammates sharing the maximum life total both satisfy
      `hasMostLife`.
  - Exact `evalTriggerPred` evaluation of `.sameAs .this` (`src.id == target.id`),
    `applyBatchGrouping .perOccurrence` identity (CR 603.2c), and exact `matchCombatPattern` /
    `matchAtomicPattern` characterizations for `dethronePattern`:
    - Fires once on `attackersDeclared` whenever `src` is declared attacking `.player d` with
      `post.hasMostLife d = true` (whether attacking alone or alongside any number of other
      attackers).
    - Returns `#[]` when `src` attacks a player `d` with `post.hasMostLife d = false`, when `src`
      attacks a planeswalker (CR 508.3a / 702.105a) or a battle (CR 310.9b / 508.3a), when `src`
      is not among the declared attackers, on `becameAttacking` (CR 508.3a), and on every
      non-`attackersDeclared` event.
    - Across any batch, hit count equals the exact number of matching declarations across all
      `attackersDeclared` events in `batch`.
- **CR 702.105a–b / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.1m / CR 508.3a /
  CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d (Zone scope, no intervening-if, trigger doubling,
  departed-player filtering & combat reducers)**:
  - `dethroneTrigger.activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6) and
    unconditional `triggerConditionHolds = true` (CR 603.4: no intervening-if clause, so life
    total changes while the trigger is on the stack never prevent resolution).
  - CR 603.2d `extraTriggerCopies` on `attackersDeclared`: non-battlefield non-emblem sources
    receive `0` extra copies; attack-trigger doublers (`.attackedWith ..`) DO add `≥ extra`
    copies; damage-only doublers (`.dealtDamage ..`) contribute `0`; event-agnostic permanent
    doublers (`evPat? = none`) and active `.gameRule (.extraTrigger source.id extra) d` effects
    add `≥ extra` copies.
  - CR 800.4d `enqueueWaitingTriggers` drops waiting triggers whose controller has left the game.
  - CR 110.1 / 702.26b `battlefield` excludes phased-out permanents, and `applyCombatEvent`
    reducers for `.attackersDeclared` and `.removedFromCombat`.
- **CR 702.105a–b / CR 101.2 / CR 110.1 / CR 113.7a / CR 115.10a / CR 122.1 / CR 400.7 /
  CR 506.4 / CR 603.4 / CR 616.1 / CR 700.7 / CR 702.26b (Resolution `execPermanent`,
  `execCounterOpStep`, `addPlusOnePlusOneTo`, `putCountersCore`, counter prevention & replacements)**:
  - Exact `resolveLiveObjects` on `.this` (no-source, departed regardless of LKI snapshots, and
    live) and `execPermanent` reduction on `dethroneTrigger.effect.body`:
    - When the source has no `sourceId`, has departed (`findLiveSourceObject? sid = none`, CR 400.7),
      or is not phased in on the battlefield (`isOnBattlefield = false`, CR 400.7 / 702.26b),
      logs `"The triggered ability's source is no longer in play. No counter is put."` and emits
      zero events.
    - When the source is phased in on the battlefield, runs `addPlusOnePlusOneTo src 1` inside a
      single `withBatchReturn` batch WITHOUT re-checking Dethrone, life totals, creature type,
      combat status, or controller identity (CR 113.7a / 506.4 / 603.4 / 700.7 / 122.1).
  - `putCountersCore` / `addPlusOnePlusOneTo` contracts:
    - Under CR 101.2 `cantHaveCountersPutOn src .plusOnePlusOne = true`, `replaceCountersPutChoice`
      returns `n' = 0` and `addPlusOnePlusOneTo` leaves `g` completely unchanged.
    - When `replaceCountersPutChoice` resolves cleanly with `n' > 0` (either `n' = 1` with no
      replacements or scaled `n'` under CR 616.1 counter modifiers), `addPlusOnePlusOneTo` records
      `GameEvent.counters g.turnNumber (some ctx.controller) (g.snapshot src) .plusOnePlusOne n'`
      via `recordCounterPutAndReconcile` and logs the counter placement.
    - When `replaceCountersPutChoice` pauses on non-commuting CR 616.1 counter replacements,
      `addPlusOnePlusOneTo` opens `promptChooseReplacement`.
- **CR 702.105a–b / CR 122.1a / CR 514.2 / CR 613.4c–d / CR 704.5q (Permanent counter reducers,
  multi-instance accumulation, Layer 7c–7d P/T, cleanup persistence & counter annihilation)**:
  - `applyPermanentCounterEvent` on `.object eo`, `.plusOnePlusOne`, `.put n` increases
    `status.plusOnePlusOne` by exact `n`, preserves all other counter kinds on `o`, preserves
    `objects.size`, `players`, `activeEffects`, and leaves every other object unchanged.
  - Folding `k` resolved Dethrone triggers (`put 1` repeated `k` times, or arbitrary replacement
    amounts `ns : List Nat`) increases `status.plusOnePlusOne` additively by `k` (or `ns.sum`,
    CR 702.105b).
  - Layer 7c `+1/+1` counter P/T bonus and Layer 7d P/T-switch ordering via `snapshotPT`, `power`,
    and `toughness` (CR 613.4c–d: each Dethrone counter adds `+1/+1` before any Layer 7d switch).
  - CR 514.2 cleanup persistence: `applyContinuousEffectEvent (.expired ..)`,
    `applyPermanentEvent (.regenerationShieldsCleared ..)`, and
    `applyPermanentEvent (.designation _ .saddled false)` all preserve `status.plusOnePlusOne`.
  - CR 704.5q `+1/+1` and `-1 / -1` counter pair annihilation: removing `k = min plus minus` of both
    counter kinds zeros at least one kind (`plus' = 0 ∨ minus' = 0`) while preserving exact net
    Layer 7c P/T offset `(plus' : Int) - (minus' : Int) = (plus : Int) - (minus : Int)` and
    preserving all other counter kinds.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdDt : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdDt : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqEffectIdDt : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private theorem forIn_list_foldl_id_dt {α β : Type} (xs : List α) (init : β) (f : β → α → β) :
    (forIn xs init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init a)

private theorem forIn_array_foldl_id_dt {α β : Type} (arr : Array α) (init : β) (f : β → α → β) :
    (forIn arr init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (arr.foldl f init) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact forIn_list_foldl_id_dt arr.toList init f

private theorem foldl_push_eq_append_map_dt {α β : Type} (xs : Array α) (init : Array β)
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

namespace Game

/-- CR 702.105a: Exact boolean characterization of whether player `d` is a living player with
the most life or tied for most life among all living players in `g`. -/
def hasMostLife (g : Game) (d : PlayerId) : Bool :=
  g.stillInGame d &&
    match g.findPlayer? d with
    | some pl => g.livingPlayers.any (·.id == d) && g.livingPlayers.all (fun q => pl.life ≥ q.life)
    | none => false

end Game

namespace EvalExpr

/-- CR 702.105a: Evaluating `PlayerPred.mostLife` under any `ops` and `env` with `allowLost = false`
equals `(boardState g env).hasMostLife d`. -/
theorem evalPlayerPredWith_mostLife (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (d : PlayerId) :
    evalPlayerPredWith ops g env d .mostLife false = (boardState g env).hasMostLife d := by
  unfold evalPlayerPredWith defaultEvalFuel
  rw [evalPlayerPredFuel.eq_def]
  dsimp only
  unfold evalPlayerPredLeaf Game.hasMostLife
  cases (boardState g env).stillInGame d <;> simp <;> rfl

/-- CR 702.105a: Evaluating `KeywordAbility.dethronePlayerFilter` (`{ relation := .anyPlayer, pred := .mostLife }`)
under any `ops` and `env` with `allowLost = false` equals `(boardState g env).hasMostLife d`. -/
theorem matchesPlayerFilterWith_dethrone (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (d : PlayerId) :
    matchesPlayerFilterWith ops g env KeywordAbility.dethronePlayerFilter d false =
      (boardState g env).hasMostLife d := by
  unfold matchesPlayerFilterWith defaultEvalFuel
  rw [matchesPlayerFilterFuel.eq_def]
  dsimp only
  unfold KeywordAbility.dethronePlayerFilter matchesPlayerRelation
  have hpred : evalPlayerPredFuel ops g env d .mostLife false 4095 =
      (boardState g env).hasMostLife d := by
    rw [evalPlayerPredFuel.eq_def]
    dsimp only
    unfold evalPlayerPredLeaf Game.hasMostLife
    cases (boardState g env).stillInGame d <;> simp <;> rfl
  change ((false || (boardState g env).stillInGame d) &&
      (if (!false && !(boardState g env).stillInGame d) = true then false else true) &&
      evalPlayerPredFuel ops g env d .mostLife false 4095) = (boardState g env).hasMostLife d
  rw [hpred]
  unfold Game.hasMostLife
  cases (boardState g env).stillInGame d <;> simp

/-- Evaluating a constant `ValueExpr.const k` under any `ops`, `g`, `env` returns exact `k`. -/
theorem evalValueWith_const_dt (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (k : Int) :
    evalValueWith ops g env (.const k) = k := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  rfl

end EvalExpr

namespace Game

/-! ### 5. CR 702.105a / CR 104.3a / CR 310.9b / CR 506.4 / CR 508.1m / CR 508.3a / CR 509.1g–h / CR 509.3c / CR 603.2 / CR 603.2c / CR 603.10 / CR 800.4a / CR 810.9a — Disjunct Flattening, Batch Mask, `PlayerPred.mostLife` & `"Attacks"` Pattern Matching -/

/-- CR 702.105a / CR 603.2: `dethroneTrigger.pattern.flattenDisjuncts` yields the single
unconditional atomic branch `(KeywordAbility.dethronePattern, #[])`. -/
theorem dethroneTrigger_flattenDisjuncts :
    KeywordAbility.dethroneTrigger.pattern.flattenDisjuncts =
      #[(KeywordAbility.dethronePattern, #[])] := rfl

/-- CR 702.105a / CR 603.2: `dethroneTrigger.pattern.flattenOr` yields the singleton
`#[KeywordAbility.dethronePattern]`. -/
theorem dethroneTrigger_flattenOr :
    KeywordAbility.dethroneTrigger.pattern.flattenOr =
      #[KeywordAbility.dethronePattern] := rfl

/-- CR 702.105a / CR 508.3a / CR 603.2 / CR 603.10: `dethronePattern` is a non-look-back,
attack-trigger pattern (`usesLookBack = false`, `isAttackTrigger = true`) with no outer `when`
conditions. -/
theorem dethrone_pattern_flags :
    KeywordAbility.dethronePattern.usesLookBack = false ∧
    KeywordAbility.dethronePattern.isAttackTrigger = true ∧
    KeywordAbility.dethronePattern.outerWhenConds = #[] :=
  ⟨rfl, rfl, rfl⟩

private theorem foldArrayAttach_eq_init_dt {α β : Type} (f : ExprFold α)
    (xs : Array β) (acc : α) (step : α → (x : β) → x ∈ xs → α)
    (hstep : ∀ a x hx, step a x hx = a) :
    f.foldArrayAttach xs acc step = acc :=
  (ExprFold.foldArrayAttach_rel f (· = ·) (fun _ => rfl)
    (fun _ _ _ h1 h2 => h1.trans h2) xs acc step (fun a x hx => (hstep a x hx).symm)).symm

/-- CR 702.105a: `dethroneTrigger` does not reference `ValueExpr.eventAmount`, so
`triggerUsesEventAmount` evaluates to `false`. -/
theorem triggerUsesEventAmount_dethrone :
    triggerUsesEventAmount KeywordAbility.dethroneTrigger = false := by
  unfold triggerUsesEventAmount KeywordAbility.dethroneTrigger KeywordAbility.dethroneBody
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
  change f.foldEffect false
    { body := .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none) } = false
  have hslots : ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x) = false :=
    foldArrayAttach_eq_init_dt ef TargetSpec.none.slots false _ (fun _ _ hx => by simp [TargetSpec.none] at hx)
  have hcsc : ef.foldArrayAttach TargetSpec.none.crossSlotConstraints false
      (fun a x _ => f.foldCrossSlotConstraint a x) = false :=
    foldArrayAttach_eq_init_dt ef TargetSpec.none.crossSlotConstraints false _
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
  have hv1 : ef.foldValueExpr false (.const 1) = false := by
    rw [ExprFold.foldValueExpr.eq_def]; rfl
  have hthis : ef.foldObjectExpr false .this = false := by
    rw [ExprFold.foldObjectExpr.eq_def]; rfl
  have hmode : f.foldCounterModifyMode false (.put .plusOnePlusOne (.const 1) false) = false := by
    unfold AstFold.foldCounterModifyMode
    exact hv1
  have hperm : f.foldPermanentOp false
      (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none) = false := by
    unfold AstFold.foldPermanentOp AstFold.foldOption ExprFold.foldOption
    dsimp only
    rw [hmode]
    change (if false = true then false else ef.foldObjectExpr false .this) = false
    exact hthis
  have hinstr : f.foldInstruction false
      (.permanent (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none)) = false := by
    rw [AstFold.foldInstruction.eq_def]
    exact hperm
  unfold AstFold.foldEffect
  change (if f.foldTargetSpec false TargetSpec.none = true then f.foldTargetSpec false TargetSpec.none
    else f.foldInstruction (f.foldTargetSpec false TargetSpec.none)
      (.permanent (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none))) = false
  rw [hts]
  simpa using hinstr

/-- CR 702.105a / CR 603.2: `patternCouldMatchMask` for `dethronePattern` checks `m.hasAttack`. -/
theorem patternCouldMatchMask_dethrone (m : BatchEventMask) :
    patternCouldMatchMask m KeywordAbility.dethronePattern = m.hasAttack := rfl

private def maskAddRuleSpecDt (m : BatchEventMask) : RulesEvent → BatchEventMask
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

private def maskStepSpecDt (m : BatchEventMask) (e : GameEvent) : BatchEventMask :=
  let m := if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then { m with hasCounters := true } else m
  match e.change with
  | .engine _ => m
  | .rules r => maskAddRuleSpecDt m r

private theorem batchEventMask_ofBatch_eq_foldl_dt (batch : Array GameEvent) (hcl : Bool) :
    BatchEventMask.ofBatch batch hcl =
      batch.toList.foldl maskStepSpecDt { hasControlLost := hcl } := by
  unfold BatchEventMask.ofBatch
  rw [← Array.foldl_toList]
  rfl

private theorem maskAddRuleSpecDt_hasAttack (m : BatchEventMask) (r : RulesEvent) :
    (maskAddRuleSpecDt m r).hasAttack = true ↔
      m.hasAttack = true ∨ ∃ p decls, r = .combat (.attackersDeclared p decls) := by
  have hiff : ∀ {b : Bool} {P : Prop}, b = m.hasAttack → ¬P → (b = true ↔ m.hasAttack = true ∨ P) :=
    fun hb hnp => by rw [hb]; exact ⟨Or.inl, fun | Or.inl h => h | Or.inr hp => absurd hp hnp⟩
  cases r with
  | zone z =>
    cases z with
    | created obj _ =>
      dsimp only [maskAddRuleSpecDt]
      split <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
    | moved _ _ _ _ _ _ _ _ _ => exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
    | ceasedToExist snap =>
      dsimp only [maskAddRuleSpecDt]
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

/-- CR 702.105a / CR 508.1m / CR 508.3a / CR 603.2: Across ANY batch of events,
`(BatchEventMask.ofBatch batch hcl).hasAttack = true` if and only if `batch` contains at least one
`.rules (.combat (.attackersDeclared _ _))` event. -/
theorem batchEventMask_ofBatch_hasAttack_iff_dt (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasAttack = true ↔
      ∃ e ∈ batch, ∃ p decls, e.change = .rules (.combat (.attackersDeclared p decls)) := by
  rw [batchEventMask_ofBatch_eq_foldl_dt]
  suffices ∀ (xs : List GameEvent) (m : BatchEventMask),
      (xs.foldl maskStepSpecDt m).hasAttack = true ↔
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
        (maskStepSpecDt m e).hasAttack = true ↔
          m.hasAttack = true ∨
            ∃ p decls, e.change = .rules (.combat (.attackersDeclared p decls)) := by
      unfold maskStepSpecDt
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
        rw [maskAddRuleSpecDt_hasAttack, hcnt]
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

/-- CR 508.3a / CR 702.105a: A batch containing only `GameEvent.becameAttacking` (e.g., Myriad or
Sneak putting a creature onto the battlefield attacking without declaring it) fails
`patternCouldMatchMask` for `dethronePattern`. -/
theorem patternCouldMatchMask_dethrone_becameAttacking_false (turn : Nat) (eo : EventObject)
    (tgt : AttackTarget) (cause : EventCause) (hcl : Bool) :
    patternCouldMatchMask
      (BatchEventMask.ofBatch #[GameEvent.becameAttacking turn eo tgt cause] hcl)
      KeywordAbility.dethronePattern = false := by
  rw [patternCouldMatchMask_dethrone]
  apply Bool.eq_false_iff.mpr
  intro h
  rcases (batchEventMask_ofBatch_hasAttack_iff_dt _ hcl).mp h with ⟨e, he, p, decls, hch⟩
  simp at he
  subst he
  cases hch

/-- CR 702.105a: Evaluating Dethrone's player filter
`{ relation := .anyPlayer, pred := .mostLife }` in `Game.matchTriggerPlayerFilter` reduces
identically to `g.hasMostLife d` (for both `matchCtx? = none` and `matchCtx? = some mc`,
independent of `src`, `srcCtrl`, and `triggerSubject?`). -/
theorem matchTriggerPlayerFilter_dethrone_eq_hasMostLife (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (d : PlayerId) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.matchTriggerPlayerFilter src srcCtrl KeywordAbility.dethronePlayerFilter d
        triggerSubject? matchCtx? = g.hasMostLife d := by
  cases matchCtx? with
  | none =>
    unfold matchTriggerPlayerFilter matchStaticPlayerFilterL5 matchStaticPlayerFilterCore
    rw [EvalExpr.matchesPlayerFilterWith_dethrone]
    rfl
  | some mc =>
    unfold matchTriggerPlayerFilter
    dsimp only
    rw [EvalExpr.matchesPlayerFilterWith_dethrone]
    rfl

/-- CR 702.105a: Exact semantic equivalence for `g.hasMostLife d = true` — `d` is still in the game,
exists as `pl` in `g.findPlayer? d`, appears in `g.livingPlayers`, and has `pl.life ≥ q.life` for
every living player `q ∈ g.livingPlayers` (covering strict maximum, ties, and negative life totals). -/
theorem hasMostLife_iff (g : Game) (d : PlayerId) :
    g.hasMostLife d = true ↔
      g.stillInGame d = true ∧
      ∃ pl : Player,
        g.findPlayer? d = some pl ∧
        (∃ r ∈ g.livingPlayers, r.id = d) ∧
        ∀ q ∈ g.livingPlayers, q.life ≤ pl.life := by
  unfold hasMostLife
  constructor
  · intro h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨hlive, hmatch⟩
    cases hf : g.findPlayer? d with
    | none => rw [hf] at hmatch; exact Bool.noConfusion hmatch
    | some pl =>
      rw [hf] at hmatch
      rw [Bool.and_eq_true] at hmatch
      rcases hmatch with ⟨hany, hall⟩
      rw [← Array.any_toList, List.any_eq_true] at hany
      rcases hany with ⟨r, hr, hrid⟩
      rw [← Array.all_toList, List.all_eq_true] at hall
      refine ⟨hlive, pl, rfl, ⟨r, Array.mem_toList_iff.mp hr, beq_iff_eq.mp hrid⟩, ?_⟩
      intro q hq
      exact decide_eq_true_eq.mp (hall q (Array.mem_toList_iff.mpr hq))
  · rintro ⟨hlive, pl, hf, ⟨r, hr, hrid⟩, hmax⟩
    rw [hlive, hf]
    simp only [Bool.true_and, Bool.and_eq_true]
    constructor
    · rw [← Array.any_toList, List.any_eq_true]
      exact ⟨r, Array.mem_toList_iff.mpr hr, beq_iff_eq.mpr hrid⟩
    · rw [← Array.all_toList, List.all_eq_true]
      intro q hq
      exact decide_eq_true (hmax q (Array.mem_toList_iff.mp hq))

/-- CR 702.105a: Sufficient condition for `g.hasMostLife d = true` (covers strict most life,
ties with opponents or with the attacker's controller, and signed negative life totals). -/
theorem hasMostLife_of_ge_all_living (g : Game) (d : PlayerId) (pl : Player)
    (hlive : g.stillInGame d = true)
    (hfind : g.findPlayer? d = some pl)
    (hmem : pl ∈ g.livingPlayers)
    (hid : pl.id = d)
    (hmax : ∀ q ∈ g.livingPlayers, q.life ≤ pl.life) :
    g.hasMostLife d = true :=
  (hasMostLife_iff g d).mpr ⟨hlive, pl, hfind, ⟨pl, hmem, hid⟩, hmax⟩

/-- CR 702.105a: If any living player `q ∈ g.livingPlayers` (including the attacking creature's
controller) has strictly more life than `pl` (`pl.life < q.life`), then `g.hasMostLife d = false`. -/
theorem hasMostLife_false_of_living_gt (g : Game) (d : PlayerId) (pl q : Player)
    (hfind : g.findPlayer? d = some pl)
    (hq : q ∈ g.livingPlayers)
    (hlt : pl.life < q.life) :
    g.hasMostLife d = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases (hasMostLife_iff g d).mp h with ⟨_, pl', hfind', _, hmax⟩
  have heq : pl' = pl := Option.some.inj (hfind'.symm.trans hfind)
  subst heq
  have hle := hmax q hq
  omega

/-- CR 702.105a / CR 104.3a / CR 800.4a: A player who has lost or left the game
(`g.stillInGame d = false`) never satisfies `g.hasMostLife d`. -/
theorem hasMostLife_false_of_not_stillInGame (g : Game) (d : PlayerId)
    (hdep : g.stillInGame d = false) :
    g.hasMostLife d = false := by
  unfold hasMostLife
  simp [hdep]

/-- CR 702.105a: A missing player (`g.findPlayer? d = none`) never satisfies `g.hasMostLife d`. -/
theorem hasMostLife_false_of_findPlayer_none (g : Game) (d : PlayerId)
    (hnone : g.findPlayer? d = none) :
    g.hasMostLife d = false := by
  unfold hasMostLife
  simp [hnone]

/-- CR 104.3a / CR 800.4a / CR 702.105a: Every player in `g.livingPlayers` satisfies
`q.lost = false ∧ q.leftTheGame = false`—so a departed or lost player with a higher life total
is excluded from `g.livingPlayers` and cannot prevent a living player from satisfying
`g.hasMostLife`. -/
theorem mem_livingPlayers_iff_dt (g : Game) (q : Player) :
    q ∈ g.livingPlayers ↔ q ∈ g.players ∧ q.lost = false ∧ q.leftTheGame = false := by
  unfold livingPlayers
  rw [Array.mem_filter]
  simp [Bool.and_eq_true]

/-- CR 800.4a / CR 104.3a: A player who has lost (`q.lost = true`) or left the game
(`q.leftTheGame = true`) is not in `g.livingPlayers`. -/
theorem not_mem_livingPlayers_of_departed_dt (g : Game) (q : Player)
    (hdep : q.lost = true ∨ q.leftTheGame = true) :
    q ∉ g.livingPlayers := by
  rw [mem_livingPlayers_iff_dt]
  intro ⟨_, hnotLost, hnotLeft⟩
  rcases hdep with h1 | h2
  · rw [h1] at hnotLost; exact Bool.noConfusion hnotLost
  · rw [h2] at hnotLeft; exact Bool.noConfusion hnotLeft

/-- CR 810.9a / CR 702.105a: In Two-Headed Giant, when teammates `d` and `m` share the same life
total (`plD.life = plM.life`) and `d` has the most life (`g.hasMostLife d = true`), living teammate
`m` also satisfies `g.hasMostLife m = true`. -/
theorem hasMostLife_shared_team_life (g : Game) (d m : PlayerId) (plD plM : Player)
    (hfindD : g.findPlayer? d = some plD)
    (hfindM : g.findPlayer? m = some plM)
    (hliveM : g.stillInGame m = true)
    (hmemM : plM ∈ g.livingPlayers)
    (hidM : plM.id = m)
    (hshared : plD.life = plM.life)
    (hmostD : g.hasMostLife d = true) :
    g.hasMostLife m = true := by
  rcases (hasMostLife_iff g d).mp hmostD with ⟨_, plD', hfindD', _, hmaxD⟩
  have heq : plD' = plD := Option.some.inj (hfindD'.symm.trans hfindD)
  subst heq
  apply hasMostLife_of_ge_all_living g m plM hliveM hfindM hmemM hidM
  intro q hq
  have hle := hmaxD q hq
  omega

/-! ### 6. CR 702.105a / CR 310.9b / CR 506.4 / CR 508.1m / CR 508.3a / CR 603.2c — Trigger-Pattern Matching (`matchCombatPattern` / `matchAtomicPattern`) -/

private theorem array_singleton_contains_objId_dt (a b : ObjectId) :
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

/-- CR 702.105a: Evaluating `ObjectPred.sameAs .this` in `evalTriggerPred` reduces directly to
`src.id == target.id` (for both `matchCtx? = none` and `some mc`). -/
theorem evalTriggerPred_dethrone_sameAs_this (g : Game) (src target : GameObject)
    (srcCtrl : PlayerId) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_dt src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_dt src.id target.id

/-- CR 603.2c / CR 702.105a: `applyBatchGrouping .perOccurrence` is the identity on any array of
trigger match payloads. -/
theorem applyBatchGrouping_perOccurrence_dt (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.105a: `matchAtomicPattern` for `dethroneTrigger` reduces directly to
`matchCombatPattern` on `dethronePattern` with `grouping = .perOccurrence` and
`countIntoLk = false`. -/
theorem matchAtomicPattern_dethrone_eq_matchCombatPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl KeywordAbility.dethroneTrigger
        KeywordAbility.dethronePattern controlLostList matchCtx? =
      matchCombatPattern post batch src srcCtrl .perOccurrence
        KeywordAbility.dethronePattern false matchCtx? := by
  unfold matchAtomicPattern
  dsimp only
  rw [triggerUsesEventAmount_dethrone]
  rfl

/-- Per-event matching payloads produced by `matchCombatPattern` for Dethrone's
`.attacks (.sameAs .this) (.player { relation := .anyPlayer, pred := .mostLife })` pattern at
event index `eIdx`. -/
private def dethroneAttackHitsAt (post : Game) (src : GameObject) (eIdx : Nat) (e : GameEvent) :
    Array TriggerMatchPayload :=
  match e.change with
  | .rules (.combat (.attackersDeclared _ decls)) =>
    let matched : Array (GameObject × AttackTarget) :=
      decls.filterMap fun (eo, tgt) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        let tgtOk : Bool :=
          match tgt with
          | .player d => post.hasMostLife d
          | _ => false
        if src.id == aObj.id && tgtOk then some (aObj, tgt) else none
    matched.map fun (aObj, tgt) =>
      let lkp := if aObj.id == src.id then some (post.snapshotPower aObj) else none
      let lkt := if aObj.id == src.id then some (post.snapshotToughness aObj) else none
      let defP? := match tgt with | .player d => some d | _ => none
      { eventIdx := eIdx, cause := some aObj, causeController := defP?,
        lastKnownPower := lkp, lastKnownToughness := lkt,
        groupSourceId? := some aObj.id }
  | _ => #[]

private theorem matchCombatPattern_dethrone_eq_foldl (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx) :
    matchCombatPattern post batch src srcCtrl .perOccurrence
        KeywordAbility.dethronePattern false matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]? with
        | some e => hits ++ dethroneAttackHitsAt post src i e
        | none => hits) #[] := by
  unfold matchCombatPattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_dt (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]? with
      | some e => hits ++ dethroneAttackHitsAt post src i e
      | none => hits)
  dsimp only [pure, bind] at hfold ⊢
  rw [← hfold]
  congr 1
  · simp [Std.Legacy.Range.size]
  · funext eIdx hits
    cases batch[eIdx]? with
    | none => rfl
    | some e =>
      dsimp only [dethroneAttackHitsAt]
      unfold KeywordAbility.dethronePattern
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
              evalTriggerPred_dethrone_sameAs_this post src _ srcCtrl none matchCtx?
            have hg2 : (BatchGrouping.perOccurrence == BatchGrouping.oncePerBatch) = false := rfl
            have hfmEq :
                (decls.filterMap fun (eo, tgt) =>
                  let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
                  if (post.evalTriggerPred src srcCtrl aObj (.sameAs .this) none matchCtx? &&
                      match AttackTargetFilter.player KeywordAbility.dethronePlayerFilter, tgt with
                      | .any, _ => true
                      | .player pf, .player d => post.matchTriggerPlayerFilter src srcCtrl pf d none matchCtx?
                      | .playerOrPlaneswalker pf, .player d => post.matchTriggerPlayerFilter src srcCtrl pf d none matchCtx?
                      | .playerOrPlaneswalker pf, .planeswalker pwId =>
                        (post.damageSourceById? pwId).any fun pw =>
                          (post.controllerOf pw).any fun x => post.matchTriggerPlayerFilter src srcCtrl pf x none matchCtx?
                      | .battle, .battle _ => true
                      | _, _ => false) = true then
                    some (aObj, tgt)
                  else none) =
                (decls.filterMap fun (eo, tgt) =>
                  let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
                  let tgtOk : Bool := match tgt with | .player d => post.hasMostLife d | _ => false
                  if (src.id == aObj.id && tgtOk) = true then some (aObj, tgt) else none) := by
              congr 1
              funext x
              rcases x with ⟨eo, tgt⟩
              dsimp only
              rw [hpred eo]
              cases tgt with
              | player d =>
                dsimp only
                have hmt := matchTriggerPlayerFilter_dethrone_eq_hasMostLife post src srcCtrl d none matchCtx?
                simp only [hmt]
              | planeswalker _ => rfl
              | battle _ => rfl
            simp only [Bool.not_false, Bool.true_or, Bool.and_true, ↓reduceIte, hg2,
              Bool.false_eq_true]
            change (let matched := decls.filterMap fun (eo, tgt) =>
                let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
                if (post.evalTriggerPred src srcCtrl aObj (.sameAs .this) none matchCtx? &&
                    match AttackTargetFilter.player KeywordAbility.dethronePlayerFilter, tgt with
                    | .any, _ => true
                    | .player pf, .player d => post.matchTriggerPlayerFilter src srcCtrl pf d none matchCtx?
                    | .playerOrPlaneswalker pf, .player d => post.matchTriggerPlayerFilter src srcCtrl pf d none matchCtx?
                    | .playerOrPlaneswalker pf, .planeswalker pwId =>
                      (post.damageSourceById? pwId).any fun pw =>
                        (post.controllerOf pw).any fun x => post.matchTriggerPlayerFilter src srcCtrl pf x none matchCtx?
                    | .battle, .battle _ => true
                    | _, _ => false) = true then
                  some (aObj, tgt)
                else none
              if (!matched.isEmpty) = true then
                if (decide (matched.size ≥ 1)) = true then
                  ForInStep.yield
                    ((forIn matched hits fun (aObj, tgt) h =>
                      pure (ForInStep.yield (h.push {
                        eventIdx := eIdx, cause := some aObj,
                        causeController := match tgt with | .player d => some d | _ => none,
                        lastKnownPower := if aObj.id == src.id then some (post.snapshotPower aObj) else none,
                        lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
                        groupSourceId? := some aObj.id })) : Id (Array TriggerMatchPayload)).run)
                else ForInStep.yield hits
              else ForInStep.yield hits) = _
            dsimp only
            rw [hfmEq]
            let m : Array (GameObject × AttackTarget) :=
              decls.filterMap fun (eo, tgt) =>
                let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
                let tgtOk : Bool := match tgt with | .player d => post.hasMostLife d | _ => false
                if (src.id == aObj.id && tgtOk) = true then some (aObj, tgt) else none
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
              have hinner := forIn_array_foldl_id_dt m hits (fun h (aObj, tgt) =>
                h.push {
                  eventIdx := eIdx, cause := some aObj,
                  causeController := match tgt with | .player d => some d | _ => none,
                  lastKnownPower := if aObj.id == src.id then some (post.snapshotPower aObj) else none,
                  lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
                  groupSourceId? := some aObj.id })
              dsimp only [Id.run, pure] at hinner ⊢
              rw [hinner, foldl_push_eq_append_map_dt]
          | _ => simp
        | _ => simp

/-- CR 702.105a / CR 508.1m / CR 508.3a: Exact characterization of `matchCombatPattern` on a
singleton `GameEvent.attackersDeclared turn p decls cause` batch for Dethrone's `dethronePattern`:
produces one hit for each declaration in `decls` whose resolved attacker has `id = src.id` and
whose target is `.player d` with `post.hasMostLife d = true`. -/
theorem matchCombatPattern_dethrone_singleton_event (post : Game) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (matchCtx? : Option TriggerMatchCtx := none) :
    matchCombatPattern post #[GameEvent.attackersDeclared turn p decls cause]
        src srcCtrl .perOccurrence KeywordAbility.dethronePattern false matchCtx? =
      (decls.filterMap fun (eo, tgt) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        let tgtOk : Bool := match tgt with | .player d => post.hasMostLife d | _ => false
        if src.id == aObj.id && tgtOk then some (aObj, tgt) else none).map fun (aObj, tgt) =>
        { eventIdx := 0, cause := some aObj,
          causeController := match tgt with | .player d => some d | _ => none,
          lastKnownPower := if aObj.id == src.id then some (post.snapshotPower aObj) else none,
          lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
          groupSourceId? := some aObj.id } := by
  rw [matchCombatPattern_dethrone_eq_foldl]
  have hget : (#[GameEvent.attackersDeclared turn p decls cause] : Array GameEvent)[0]? =
      some (GameEvent.attackersDeclared turn p decls cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Array.empty_append]
  rfl

/-- CR 702.105a / CR 508.1m / CR 508.3a: When `src` is declared attacking player `d` who has
the most life or is tied for most life (`post.hasMostLife d = true`), `matchAtomicPattern` for
`dethroneTrigger` produces exactly one hit with `cause = some src` and `causeController = some d`. -/
theorem matchAtomicPattern_dethrone_singleton_mostLife (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p d : PlayerId) (atkSnap : EventObject)
    (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres : (atkSnap.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki atkSnap) = src)
    (hmost : post.hasMostLife d = true) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p #[(atkSnap, .player d)] cause]
        board src srcCtrl KeywordAbility.dethroneTrigger KeywordAbility.dethronePattern
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some src,
          causeController := some d,
          lastKnownPower := some (post.snapshotPower src),
          lastKnownToughness := some (post.snapshotToughness src),
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_dethrone_eq_matchCombatPattern,
    matchCombatPattern_dethrone_singleton_event post turn p #[(atkSnap, .player d)] cause src srcCtrl matchCtx?]
  have hfm :
      (#[(atkSnap, AttackTarget.player d)].filterMap fun (eo, t) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        let tgtOk : Bool := match t with | .player d' => post.hasMostLife d' | _ => false
        if src.id == aObj.id && tgtOk then some (aObj, t) else none) = #[(src, .player d)] := by
    apply Array.ext'
    simp [hres, hmost]
  rw [hfm]
  apply Array.ext'
  simp

/-- CR 702.105a / CR 508.1m / CR 508.3a: When `src` attacks player `d` with `post.hasMostLife d = true`
alongside any number of other declared attackers (`before` and `after` whose resolved attackers all
have `id ≠ src.id`), `matchAtomicPattern` for `dethroneTrigger` fires exactly ONCE for `src`. -/
theorem matchAtomicPattern_dethrone_with_allies (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p d : PlayerId)
    (before after : Array (EventObject × AttackTarget))
    (atkSnap : EventObject) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres : (atkSnap.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki atkSnap) = src)
    (hmost : post.hasMostLife d = true)
    (hbefore : ∀ x ∈ before,
      ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id)
    (hafter : ∀ x ∈ after,
      ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id) :
    matchAtomicPattern pre post
        #[GameEvent.attackersDeclared turn p (before ++ #[(atkSnap, .player d)] ++ after) cause]
        board src srcCtrl KeywordAbility.dethroneTrigger KeywordAbility.dethronePattern
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some src,
          causeController := some d,
          lastKnownPower := some (post.snapshotPower src),
          lastKnownToughness := some (post.snapshotToughness src),
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_dethrone_eq_matchCombatPattern,
    matchCombatPattern_dethrone_singleton_event post turn p
      (before ++ #[(atkSnap, AttackTarget.player d)] ++ after) cause src srcCtrl matchCtx?]
  have hnone : ∀ (xs : Array (EventObject × AttackTarget)),
      (∀ x ∈ xs, ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id) →
      (xs.filterMap fun (eo, t) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        let tgtOk : Bool := match t with | .player d' => post.hasMostLife d' | _ => false
        if src.id == aObj.id && tgtOk then some (aObj, t) else none) = #[] := by
    intro xs hxs
    apply Array.ext'
    rw [Array.toList_filterMap]
    suffices ∀ (ls : List (EventObject × AttackTarget)),
        (∀ x ∈ ls, ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id) →
        ls.filterMap (fun (eo, t) =>
          let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
          let tgtOk : Bool := match t with | .player d' => post.hasMostLife d' | _ => false
          if src.id == aObj.id && tgtOk then some (aObj, t) else none) = [] from
      this xs.toList (fun x hx => hxs x (Array.mem_toList_iff.mp hx))
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hls
      have hne := hls x List.mem_cons_self
      have hbeq : (src.id == ((x.1.id.bind post.findLiveSourceObject?).getD
          (damageSourceObjectFromLki x.1)).id) = false := beq_false_of_ne (Ne.symm hne)
      simp only [List.filterMap_cons, hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun y hy => hls y (List.mem_cons_of_mem x hy))
  have hfmApp : ∀ (u v : Array (EventObject × AttackTarget))
      (f : EventObject × AttackTarget → Option (GameObject × AttackTarget)),
      (u ++ v).filterMap f = u.filterMap f ++ v.filterMap f := fun u v f => by
    apply Array.ext'
    simp
  rw [hfmApp, hfmApp, hnone before hbefore, hnone after hafter]
  have hmid :
      (#[(atkSnap, AttackTarget.player d)].filterMap fun (eo, t) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        let tgtOk : Bool := match t with | .player d' => post.hasMostLife d' | _ => false
        if src.id == aObj.id && tgtOk then some (aObj, t) else none) = #[(src, .player d)] := by
    apply Array.ext'
    simp [hres, hmost]
  rw [hmid]
  apply Array.ext'
  simp

/-- CR 702.105a: When `src` attacks player `d` who does NOT have the most life
(`post.hasMostLife d = false`, e.g., another living player—including `src`'s controller—has
strictly more life), `matchAtomicPattern` for `dethroneTrigger` returns `#[]`. -/
theorem matchAtomicPattern_dethrone_singleton_not_mostLife (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p d : PlayerId) (atkSnap : EventObject)
    (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hnot : post.hasMostLife d = false) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p #[(atkSnap, .player d)] cause]
        board src srcCtrl KeywordAbility.dethroneTrigger KeywordAbility.dethronePattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_dethrone_eq_matchCombatPattern,
    matchCombatPattern_dethrone_singleton_event post turn p #[(atkSnap, .player d)] cause src srcCtrl matchCtx?]
  have hfm :
      (#[(atkSnap, AttackTarget.player d)].filterMap fun (eo, t) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        let tgtOk : Bool := match t with | .player d' => post.hasMostLife d' | _ => false
        if src.id == aObj.id && tgtOk then some (aObj, t) else none) = #[] := by
    apply Array.ext'
    simp [hnot]
  rw [hfm]
  simp

/-- CR 508.3a / CR 702.105a: Attacking a planeswalker (even one controlled by the player with the
most life) never triggers Dethrone (`matchAtomicPattern` returns `#[]`). -/
theorem matchAtomicPattern_dethrone_singleton_planeswalker_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId) (atkSnap : EventObject) (pwId : ObjectId)
    (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p #[(atkSnap, .planeswalker pwId)] cause]
        board src srcCtrl KeywordAbility.dethroneTrigger KeywordAbility.dethronePattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_dethrone_eq_matchCombatPattern,
    matchCombatPattern_dethrone_singleton_event post turn p #[(atkSnap, .planeswalker pwId)] cause src srcCtrl matchCtx?]
  simp

/-- CR 310.9b / CR 508.3a / CR 702.105a: Attacking a battle (even one protected by the player with
the most life) never triggers Dethrone (`matchAtomicPattern` returns `#[]`). -/
theorem matchAtomicPattern_dethrone_singleton_battle_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId) (atkSnap : EventObject) (bId : ObjectId)
    (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p #[(atkSnap, .battle bId)] cause]
        board src srcCtrl KeywordAbility.dethroneTrigger KeywordAbility.dethronePattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_dethrone_eq_matchCombatPattern,
    matchCombatPattern_dethrone_singleton_event post turn p #[(atkSnap, .battle bId)] cause src srcCtrl matchCtx?]
  simp

/-- CR 702.105a / CR 508.3a: When no declared attacker in `decls` resolves to `src.id`, another
creature attacking never triggers `src`'s Dethrone (`matchAtomicPattern` returns `#[]`). -/
theorem matchAtomicPattern_dethrone_other_only (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hother : ∀ x ∈ decls,
      ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p decls cause]
        board src srcCtrl KeywordAbility.dethroneTrigger KeywordAbility.dethronePattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_dethrone_eq_matchCombatPattern,
    matchCombatPattern_dethrone_singleton_event post turn p decls cause src srcCtrl matchCtx?]
  have hfm :
      (decls.filterMap fun (eo, t) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        let tgtOk : Bool := match t with | .player d' => post.hasMostLife d' | _ => false
        if src.id == aObj.id && tgtOk then some (aObj, t) else none) = #[] := by
    apply Array.ext'
    rw [Array.toList_filterMap]
    suffices ∀ (ls : List (EventObject × AttackTarget)),
        (∀ x ∈ ls, ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id) →
        ls.filterMap (fun (eo, t) =>
          let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
          let tgtOk : Bool := match t with | .player d' => post.hasMostLife d' | _ => false
          if src.id == aObj.id && tgtOk then some (aObj, t) else none) = [] from
      this decls.toList (fun x hx => hother x (Array.mem_toList_iff.mp hx))
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hls
      have hne := hls x List.mem_cons_self
      have hbeq : (src.id == ((x.1.id.bind post.findLiveSourceObject?).getD
          (damageSourceObjectFromLki x.1)).id) = false := beq_false_of_ne (Ne.symm hne)
      simp only [List.filterMap_cons, hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun y hy => hls y (List.mem_cons_of_mem x hy))
  rw [hfm]
  simp

/-- CR 508.3a / CR 702.105a: A creature entering the battlefield attacking (`GameEvent.becameAttacking`,
without being declared as an attacker) never triggers Dethrone (`matchAtomicPattern` returns `#[]`). -/
theorem matchAtomicPattern_dethrone_becameAttacking_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (eo : EventObject) (tgt : AttackTarget) (cause : EventCause)
    (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchAtomicPattern pre post #[GameEvent.becameAttacking turn eo tgt cause]
        board src srcCtrl KeywordAbility.dethroneTrigger KeywordAbility.dethronePattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_dethrone_eq_matchCombatPattern, matchCombatPattern_dethrone_eq_foldl]
  rfl

/-- CR 702.105a / CR 506.4 / CR 508.3a / CR 509.1g–h / CR 509.3c: On any singleton batch whose event
is NOT `.rules (.combat (.attackersDeclared _ _))` (including `becameAttacking`, `blockersDeclared`,
`becameBlocked`, `addedBlockers`, `remainedUnblocked`, and `removedFromCombat`),
`matchCombatPattern` on `dethronePattern` returns `#[]`. -/
theorem matchCombatPattern_dethrone_singleton_non_attackersDeclared (post : Game)
    (e : GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx := none)
    (hnot : ∀ p decls, e.change ≠ .rules (.combat (.attackersDeclared p decls))) :
    matchCombatPattern post #[e] src srcCtrl .perOccurrence
        KeywordAbility.dethronePattern false matchCtx? = #[] := by
  rw [matchCombatPattern_dethrone_eq_foldl]
  have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Array.empty_append]
  unfold dethroneAttackHitsAt
  cases hch : e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | combat c =>
      cases c with
      | attackersDeclared p decls => exact absurd hch (hnot p decls)
      | _ => rfl
    | _ => rfl

/-- CR 702.105a / CR 508.1m / CR 508.3a: Across ANY simultaneous `batch : Array GameEvent`,
`matchCombatPattern` on `dethronePattern` produces exact hit count equal to the sum of matching
`src.id` most-life player declarations across all `attackersDeclared` events in `batch`. -/
theorem matchCombatPattern_dethrone_batch_size (post : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (matchCtx? : Option TriggerMatchCtx := none) :
    (matchCombatPattern post batch src srcCtrl .perOccurrence
        KeywordAbility.dethronePattern false matchCtx?).size =
      batch.foldl (fun acc e =>
        acc + (dethroneAttackHitsAt post src 0 e).size) 0 := by
  rw [matchCombatPattern_dethrone_eq_foldl]
  have hszIndep : ∀ (i : Nat) (e : GameEvent),
      (dethroneAttackHitsAt post src i e).size = (dethroneAttackHitsAt post src 0 e).size := by
    intro i e
    unfold dethroneAttackHitsAt
    cases e.change with
    | engine _ => rfl
    | rules r =>
      cases r with
      | combat c =>
        cases c with
        | attackersDeclared _ decls => simp
        | _ => rfl
      | _ => rfl
  have hrange : ∀ (k : Nat) (hk : k ≤ batch.size) (init : Array TriggerMatchPayload),
      ((List.range' 0 k 1).foldl (fun hits i =>
        match batch[i]? with
        | some e => hits ++ dethroneAttackHitsAt post src i e
        | none => hits) init).size =
      init.size + ((batch.toList.take k).foldl (fun acc e =>
        acc + (dethroneAttackHitsAt post src 0 e).size) 0) := by
    intro k
    induction k with
    | zero => intro _ init; simp
    | succ m ih =>
      intro hlt init
      have hm : m ≤ batch.size := Nat.le_of_succ_le hlt
      have hmLt : m < batch.size := hlt
      have hrangeStep : List.range' 0 (m + 1) 1 = List.range' 0 m 1 ++ [m] := by
        simpa using (List.range'_concat (s := 0) (n := m) (step := 1))
      rw [hrangeStep, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hget : batch[m]? = some (batch[m]'hmLt) := Array.getElem?_eq_getElem hmLt
      rw [hget, Array.size_append, ih hm init, hszIndep m (batch[m]'hmLt)]
      have htake : batch.toList.take (m + 1) = batch.toList.take m ++ [batch[m]'hmLt] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hmLt)]
        rfl
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      omega
  have h0 := hrange batch.size (Nat.le_refl _) #[]
  have htakeAll : batch.toList.take batch.size = batch.toList := by
    rw [show batch.size = batch.toList.length from rfl, List.take_length]
  rw [Array.size_empty, Nat.zero_add, htakeAll] at h0
  rw [← Array.foldl_toList]
  exact h0

/-! ### 7. CR 702.105a–b / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.1m / CR 508.3a / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d — Zone Scope, Unconditional Firing, Doubling, Departed Players & Combat Reducers -/

/-- CR 113.6 / CR 702.105a: `dethroneTrigger` is active exclusively on the battlefield. -/
theorem dethroneTrigger_activeZones_contains_iff (zk : ZoneKind) :
    KeywordAbility.dethroneTrigger.activeZones.contains zk = true ↔ zk = .battlefield := by
  change (#[ZoneKind.battlefield]).contains zk = true ↔ zk = .battlefield
  cases zk <;> (simp [Array.contains]; rfl)

/-- CR 702.105a / CR 603.4: `dethroneTrigger` has no intervening-`"if"` condition, no outer `when`
conditions, and no optional-once-each-turn guard, so `triggerConditionHolds` is unconditionally
`true` (both on triggering and on resolution—life total changes while the trigger is on the stack
never prevent it from resolving). -/
theorem triggerConditionHolds_dethrone (g : Game) (controller : PlayerId)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller KeywordAbility.dethroneTrigger cause source causeController = true := by
  unfold triggerConditionHolds
  simp [KeywordAbility.dethroneTrigger, KeywordAbility.dethronePattern, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.26b: A non-battlefield (or phased-out) non-emblem permanent receives `0`
extra trigger copies from `Game.extraTriggerCopies`. -/
theorem extraTriggerCopies_nonBattlefield_nonEmblem_dt (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hnotSpell : (source.zone == .stack && source.abilityEffect.isNone && source.triggeredAbility.isNone) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 :=
  TriggerCombatShared.extraTriggerCopies_nonBattlefield_nonEmblem g controller source causeEv?
    matchedPat? hnotBf hnotEmb hnotSpell

/-- CR 508.3a / CR 603.2d / CR 702.105a: Because Dethrone IS an attack trigger
(`GameEvent.attackersDeclared`), an attack-trigger doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount false)) incEmb)`)
whose scope matches battlefield permanent `source` adds at least `extra` extra trigger copies
whenever at least one declared attacker in `decls` satisfies `pred`. -/
theorem extraTriggerCopies_dethrone_attackDoubler_adds (g : Game) (controller : PlayerId)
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
      (matchedPat? := some KeywordAbility.dethronePattern) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source doubler
    (some (GameEvent.attackersDeclared turn p decls cause)) (some KeywordAbility.dethronePattern)
    sc extra (some (.attackedWith pred minCount false)) incEmb hsrcBf hnotEmb hperms hstat
    (TriggerCombatShared.extraTriggerEvOk_attackedWith_attackersDeclared g doubler controller pred
      minCount turn p decls cause (some KeywordAbility.dethronePattern) hatkMatch)
    hscope

/-- CR 603.2d / CR 702.105a: A damage-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.dealtDamage ...)) incEmb)`) contributes `0` extra
trigger copies when the triggering event is `GameEvent.attackersDeclared`. -/
theorem extraTriggerCopies_dethrone_damageDoubler_zero (g : Game) (controller : PlayerId)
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
      (matchedPat? := some KeywordAbility.dethronePattern) = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some (GameEvent.attackersDeclared turn p decls cause)) (some KeywordAbility.dethronePattern)
    sc extra (some (.dealtDamage combatOnly noncombatOnly minAmt srcPred?)) incEmb hsrcBf hperms
    hstat
    (TriggerCombatShared.extraTriggerEvOk_dealtDamage_attackersDeclared g doubler controller
      combatOnly noncombatOnly minAmt srcPred? turn p decls cause (some KeywordAbility.dethronePattern))
    hnoEff

/-- CR 603.2d / CR 702.105a: An event-agnostic permanent trigger doubler static
(`.trigger (.extraTrigger sc extra none incEmb)`) whose scope matches battlefield permanent `source`
adds at least `extra` extra trigger copies on `GameEvent.attackersDeclared`. -/
theorem extraTriggerCopies_dethrone_unfilteredDoubler_adds (g : Game)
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

/-- CR 603.2d / CR 702.105a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies to `g.extraTriggerCopies`
for a battlefield permanent `source`. -/
theorem extraTriggerCopies_dethrone_activeEffect_adds (g : Game)
    (controller : PlayerId) (source : GameObject)
    (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_activeEffect_adds g controller source causeEv?
    matchedPat? eid extra d hsrcBf heff hdur

/-- CR 800.4d / CR 702.105a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when
all candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop_dt (g : Game) (wts : Array WaitingTrigger)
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

/-- CR 110.1 / CR 702.26b: An object belongs to `g.battlefield` iff it belongs to
`g.zoneObjects .battlefield` and is not phased out. -/
theorem mem_battlefield_iff_dt (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 110.1 / CR 702.26b: Phased-out permanents are excluded from `g.battlefield`. -/
theorem not_mem_battlefield_of_phasedOut_dt (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_dt]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

private theorem zoneKind_beq_battlefield_iff_dt (zk : ZoneKind) :
    (zk == ZoneKind.battlefield) = true ↔ zk = .battlefield := by
  cases zk <;> decide

private theorem zone_eq_battlefield_of_mem_zoneObjects_battlefield_dt (g : Game) (o : GameObject)
    (ho : o ∈ g.zoneObjects .battlefield) : o.zone = .battlefield := by
  have hkind : o.zone.kind = .battlefield := by
    dsimp only [Game.zoneObjects] at ho
    split at ho
    · split at ho
      · rcases Array.mem_filterMap.mp ho with ⟨id, _, hmap⟩
        split at hmap
        · split at hmap
          next hk =>
            cases Option.some.inj hmap
            exact (zoneKind_beq_battlefield_iff_dt _).mp hk
          next => cases hmap
        · cases hmap
      · exact (zoneKind_beq_battlefield_iff_dt _).mp (Array.mem_filter.mp ho).2
    · exact (zoneKind_beq_battlefield_iff_dt _).mp (Array.mem_filter.mp ho).2
  cases hz : o.zone <;> simp [hz, Zone.kind] at hkind ⊢

/-- CR 110.1 / CR 702.26b: Every object in `g.battlefield` satisfies `o.isOnBattlefield = true`. -/
theorem isOnBattlefield_of_mem_battlefield_dt (g : Game) (o : GameObject)
    (ho : o ∈ g.battlefield) :
    o.isOnBattlefield = true := by
  rcases (mem_battlefield_iff_dt g o).mp ho with ⟨hz, hph⟩
  have hzone := zone_eq_battlefield_of_mem_zoneObjects_battlefield_dt g o hz
  simp [GameObject.isOnBattlefield, hzone, hph]
  rfl

/-- CR 508.1m / CR 702.105a: Applying a singleton `CombatEvent.attackersDeclared p #[(atk, tgt)]`
to an attacker found at index `i` in `g.objects` sets `status.attackingTarget = some tgt` and
`status.attacking = true`. -/
theorem applyCombatEvent_attackersDeclared_singleton_sets_attacking_dt (g : Game) (p : PlayerId)
    (atk : EventObject) (tgt : AttackTarget) (i : Nat)
    (hfind : atk.id.bind g.findObjectIdx? = some i) :
    let g' := g.applyCombatEvent (.attackersDeclared p #[(atk, tgt)])
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.attackingTarget = some tgt ∧
      (g'.objects[i]'hi').status.attacking = true := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt atk.id i hfind
  have hstep :
      g.applyCombatEvent (.attackersDeclared p #[(atk, tgt)]) =
        g.setObjectAt i
          { g.objects[i]'hi with status :=
            { (g.objects[i]'hi).status with attackingTarget := some tgt } }
          hi rfl rfl := by
    unfold applyCombatEvent
    dsimp only
    rw [← Array.foldl_toList]
    have hlist : (#[(atk, tgt)] : Array (EventObject × AttackTarget)).toList = [(atk, tgt)] := rfl
    rw [hlist, List.foldl_cons, List.foldl_nil]
    split
    next i' h' =>
      have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
      subst heq
      rfl
    next h' =>
      exact absurd (h'.symm.trans hfind) (by simp)
  dsimp only
  rw [hstep]
  have hi' : i < (g.setObjectAt i
      { g.objects[i]'hi with status :=
        { (g.objects[i]'hi).status with attackingTarget := some tgt } }
      hi rfl rfl).objects.size := by
    simp [Game.setObjectAt, hi]
  refine ⟨hi', ?_, ?_⟩
  · simp [Game.setObjectAt]
  · simp [Game.setObjectAt, Status.attacking]

/-- CR 506.4: Applying `CombatEvent.removedFromCombat` to an object at index `i` in `g.objects`
clears `attackingTarget = none` (`status.attacking = false`), `blocking = #[]`, and
`blocked = false`, while leaving `status.plusOnePlusOne` untouched. -/
theorem applyCombatEvent_removedFromCombat_clears_attacking_dt (g : Game) (eo : EventObject)
    (i : Nat) (hfind : eo.id.bind g.findObjectIdx? = some i) :
    let g' := g.applyCombatEvent (.removedFromCombat eo)
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.attackingTarget = none ∧
      (g'.objects[i]'hi').status.attacking = false ∧
      (g'.objects[i]'hi').status.plusOnePlusOne = (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hfind)).status.plusOnePlusOne := by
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
    refine ⟨hi', ?_, ?_, ?_⟩
    · simp [Game.setObjectAt]
    · simp [Game.setObjectAt, Status.attacking]
    · simp [Game.setObjectAt, Status.plusOnePlusOne]
  next h' =>
    exact absurd (h'.symm.trans hfind) (by simp)

/-! ### 8. CR 702.105a–b / CR 101.2 / CR 110.1 / CR 113.7a / CR 115.10a / CR 122.1 / CR 400.7 / CR 506.4 / CR 603.4 / CR 616.1 / CR 700.7 / CR 702.26b — Trigger Resolution, Counter Placement, Prevention & Replacements -/

/-- CR 110.1 / CR 702.105a: With no `sourceId`, `resolveLiveObjects` on `.this` returns `#[]`
(even if `ctx.sourceSnapshot` is populated with an LKI snapshot). -/
theorem resolveLiveObjects_this_noSource_dt (g : Game) (ctx : InterpCtx)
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

/-- CR 110.1 / CR 113.7a / CR 400.7 / CR 702.105a: When the Dethrone source permanent has already
left the battlefield before resolution (`g.findLiveSourceObject? sid = none`), `resolveLiveObjects`
on `.this` returns `#[]` regardless of any LKI snapshots in `g.currentTriggerLkiObjects`,
`ctx.sourceSnapshot`, or `g.lastKnownBefore?`. -/
theorem resolveLiveObjects_this_departed_dt (g : Game) (ctx : InterpCtx) (sid : ObjectId)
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

/-- CR 110.1 / CR 702.105a: When the Dethrone source permanent is still live
(`g.findLiveSourceObject? sid = some src`) and not overridden by a trigger LKI entry,
`resolveLiveObjects` on `.this` resolves to `#[src]`. -/
theorem resolveLiveObjects_this_live_dt (g : Game) (ctx : InterpCtx) (sid : ObjectId)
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

/-- CR 110.1 / CR 702.105a: Resolving `dethroneTrigger`'s `PermanentOp` with no `sourceId`
logs `"The triggered ability's source is no longer in play. No counter is put."` and emits zero
counter events. -/
theorem execPermanent_dethrone_noSource (g : Game) (ctx : InterpCtx)
    (hsrc : ctx.sourceId = none) :
    execPermanent g ctx (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none) =
      (g.logMsg "The triggered ability's source is no longer in play. No counter is put.", none, #[]) := by
  rw [execPermanent_modifyCounters_put_plusOnePlusOne_const_this]
  dsimp only
  rw [resolveLiveObjects_this_noSource_dt g ctx hsrc]
  rfl

/-- CR 400.7 / CR 113.7a / CR 702.105a: Resolving `dethroneTrigger`'s `PermanentOp` after the
source creature has left the battlefield (destroyed, bounced, or blinked—`findLiveSourceObject? sid = none`)
places NO counter and emits zero counter events (regardless of LKI snapshots). -/
theorem execPermanent_dethrone_departed (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (hsrc : ctx.sourceId = some sid)
    (hgone : g.findLiveSourceObject? sid = none) :
    execPermanent g ctx (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none) =
      (g.logMsg "The triggered ability's source is no longer in play. No counter is put.", none, #[]) := by
  rw [execPermanent_modifyCounters_put_plusOnePlusOne_const_this]
  dsimp only
  rw [resolveLiveObjects_this_departed_dt g ctx sid hsrc hgone]
  rfl

/-- CR 400.7 / CR 702.26b / CR 702.105a: Resolving `dethroneTrigger`'s `PermanentOp` when the
source permanent is no longer phased in on the battlefield (`src.isOnBattlefield = false`, covering
both non-battlefield zones per CR 400.7 and phased-out permanents per CR 702.26b) places NO
counter and emits zero counter events. -/
theorem execPermanent_dethrone_not_on_battlefield (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (src : GameObject)
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hnotBf : src.isOnBattlefield = false) :
    execPermanent g ctx (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none) =
      (g.logMsg "The triggered ability's source is no longer in play. No counter is put.", none, #[]) := by
  rw [execPermanent_modifyCounters_put_plusOnePlusOne_const_this]
  dsimp only
  rw [resolveLiveObjects_this_live_dt g ctx sid src hsrc hlki hlive]
  have hfilt : (#[src] : Array GameObject).filter (·.isOnBattlefield) = #[] := by
    apply Array.ext'
    simp [hnotBf]
  rw [hfilt]
  rfl

/-- CR 702.105a / CR 113.7a / CR 122.1 / CR 506.4 / CR 603.4 / CR 700.7: For a singleton phased-in
battlefield permanent `src` (`g.findObject? src.id = some src`, `src.isOnBattlefield = true`),
`execCounterOpStep` for Dethrone's `.put .plusOnePlusOne (.const 1) false` reduces directly to
`(g.addPlusOnePlusOneTo src 1 (byPlayer := some ctx.controller) (cause := some cause), #[])` —
regardless of whether `src` has lost Dethrone (CR 113.7a), was removed from combat (CR 506.4),
stopped being a creature (CR 700.7 / 122.1), changed controllers, or whether life totals changed
(CR 603.4). -/
theorem execCounterOpStep_dethrone_singleton (g : Game) (ctx : InterpCtx)
    (src : GameObject) (cause : EventCause)
    (hfind : g.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true) :
    execCounterOpStep g ctx #[src.id] (.put .plusOnePlusOne (.const 1) false) cause =
      (g.addPlusOnePlusOneTo src 1 (byPlayer := some ctx.controller) (cause := some cause), #[]) := by
  unfold execCounterOpStep
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hne : (#[src.id] : Array ObjectId).isEmpty = false := rfl
  have hsz : (#[src.id] : Array ObjectId).size = 1 := rfl
  have hget : (#[src.id] : Array ObjectId)[0]? = some src.id := rfl
  have hnc : (CounterKind.plusOnePlusOne == CounterKind.charge) = false := rfl
  have hp : (CounterKind.plusOnePlusOne == CounterKind.plusOnePlusOne) = true := rfl
  have hval : EvalExpr.evalValue g (interpEnv g ctx) (.const 1) = 1 :=
    EvalExpr.evalValueWith_const_dt EvalExpr.fullOps g (interpEnv g ctx) 1
  have hrem : ((#[src.id] : Array ObjectId).extract 1 1).isEmpty = true := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hsz, Std.Legacy.Range.size, Nat.sub_zero,
    Nat.div_one, List.range', List.forIn_cons, List.forIn_nil, hget, hfind,
    hbf, Bool.true_or, hnc, hp, hval, Int.toNat_one, Nat.zero_lt_one, Bool.false_and,
    hrem, Bool.not_true]
  by_cases hp1 : (g.addPlusOnePlusOneTo src 1 false (some ctx.controller) (some cause)).sbaPaused = true
  · simp [hp1, pure, bind]
  · by_cases hp2 :
        ((g.addPlusOnePlusOneTo src 1 false (some ctx.controller) (some cause)).pending != g.pending &&
          (g.addPlusOnePlusOneTo src 1 false (some ctx.controller) (some cause)).pending != Pending.none ||
         (g.addPlusOnePlusOneTo src 1 false (some ctx.controller) (some cause)).afterRandom != g.afterRandom &&
          (g.addPlusOnePlusOneTo src 1 false (some ctx.controller) (some cause)).afterRandom != AfterRandom.none) = true
    · simp [hp1, hp2, pure, bind]
    · simp [hp1, hp2, pure, bind]

/-- CR 702.105a / CR 113.7a / CR 115.10a / CR 122.1 / CR 506.4 / CR 603.4 / CR 700.7: Full
end-to-end `execPermanent` reduction for `dethroneTrigger` when the source permanent `src` is live
and phased in on the battlefield: runs `addPlusOnePlusOneTo src 1` inside a single
`withBatchReturn (some (interpCause g ctx))` batch without re-checking Dethrone, life totals,
targeting/Shroud/Protection, creature type, combat status, or controller identity. -/
theorem execPermanent_dethrone_live_on_battlefield (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (src : GameObject)
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) :
    execPermanent g ctx (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none) =
      let cause := interpCause g ctx
      let (g1, cs) := g.withBatchReturn (some cause) fun g' =>
        execCounterOpStep g' ctx #[src.id] (.put .plusOnePlusOne (.const 1) false) cause
      (g1, none, cs) := by
  rw [execPermanent_modifyCounters_put_plusOnePlusOne_const_this]
  dsimp only
  rw [resolveLiveObjects_this_live_dt g ctx sid src hsrc hlki hlive]
  have hfilt : (#[src] : Array GameObject).filter (·.isOnBattlefield) = #[src] := by
    apply Array.ext'
    simp [hbf]
  rw [hfilt]
  simp

/-- CR 702.105a: For any batch-entry state `g'` where `src` is live and phased in on the
battlefield (`g'.findObject? src.id = some src`, `src.isOnBattlefield = true`), the batch body
executed by `execPermanent_dethrone_live_on_battlefield` reduces directly to
`(g'.addPlusOnePlusOneTo src 1 (byPlayer := some ctx.controller) (cause := some (interpCause g ctx)), #[])`. -/
theorem execPermanent_dethrone_live_batch_body (g g' : Game) (ctx : InterpCtx)
    (src : GameObject)
    (hfind : g'.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true) :
    execCounterOpStep g' ctx #[src.id] (.put .plusOnePlusOne (.const 1) false) (interpCause g ctx) =
      (g'.addPlusOnePlusOneTo src 1 (byPlayer := some ctx.controller) (cause := some (interpCause g ctx)), #[]) :=
  execCounterOpStep_dethrone_singleton g' ctx src (interpCause g ctx) hfind hbf

/-- CR 101.2 / CR 702.105a: When `g.cantHaveCountersPutOn target .plusOnePlusOne = true`
(e.g., *Solemnity*), `replaceCountersPutChoice` returns `0` counters and no replacement prompt. -/
theorem replaceCountersPutChoice_cantHaveCountersPutOn_dt (g : Game) (target : GameObject)
    (n : Nat) (putter : Option PlayerId) (entersWith : Bool) (cause : Option EventCause) :
    g.cantHaveCountersPutOn target .plusOnePlusOne = true →
    g.replaceCountersPutChoice target .plusOnePlusOne n (putter := putter)
        (entersWith := entersWith) (cause := cause) =
      (0, #[], cause, none, g.replacementOrder) := by
  intro hcant
  unfold replaceCountersPutChoice
  simp [hcant]

/-- CR 101.2 / CR 702.105a: When `g.cantHaveCountersPutOn src .plusOnePlusOne = true` (and
`g.sbaPaused = false`, `g.findObject? src.id = some src`), `addPlusOnePlusOneTo src 1` (with empty
`g.replacementOrder = #[]`) places zero counters and leaves `g` completely unchanged. -/
theorem addPlusOnePlusOneTo_dethrone_cantHaveCountersPutOn (g : Game) (src : GameObject)
    (byPlayer : Option PlayerId) (cause : Option EventCause)
    (hnotPaused : g.sbaPaused = false)
    (hfind : g.findObject? src.id = some src)
    (hcant : g.cantHaveCountersPutOn src .plusOnePlusOne = true) :
    g.addPlusOnePlusOneTo src 1 (entersWith := false) (byPlayer := byPlayer) (cause := cause) = g := by
  unfold addPlusOnePlusOneTo putCountersCore
  simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, hnotPaused, Bool.false_eq_true, hfind,
    Bool.false_and]
  rw [replaceCountersPutChoice_cantHaveCountersPutOn_dt g src 1 _ false cause hcant]
  simp [consumeReplacementOrder]

/-- CR 122.1 / CR 616.1 / CR 702.105a: When `g.sbaPaused = false`, `g.findObject? src.id = some src`,
and `replaceCountersPutChoice` resolves without opening a choice to `(n', applied, cause', none, rem)`
with `n' > 0` (either `n' = 1` with no replacements or scaled `n'` under CR 616.1 counter
replacements such as *Hardened Scales* or *Doubling Season*), `addPlusOnePlusOneTo src 1`
records `n'` `+1/+1` counters via `recordCounterPutAndReconcile` and logs the placement. -/
theorem addPlusOnePlusOneTo_dethrone_resolves (g : Game) (src : GameObject)
    (ctrl : PlayerId) (cause : EventCause)
    (n' : Nat) (applied rem : Array ReplacementId) (cause' : Option EventCause)
    (hnotPaused : g.sbaPaused = false)
    (hfind : g.findObject? src.id = some src)
    (hrep : g.replaceCountersPutChoice src .plusOnePlusOne 1 (putter := some ctrl)
      (entersWith := false) (cause := some cause) = (n', applied, cause', none, rem))
    (hpos : n' > 0) :
    g.addPlusOnePlusOneTo src 1 (entersWith := false) (byPlayer := some ctrl) (cause := some cause) =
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
  have hne0 : (n' = 0) = False := eq_false (Nat.ne_of_gt hpos)
  simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, hnotPaused, Bool.false_eq_true, hfind,
    Bool.false_and, Option.orElse_some]
  rw [hrep]
  simp only [hne0, ↓reduceIte]
  rfl

/-- CR 616.1 / CR 702.105a: When non-commuting CR 616.1 counter replacements (such as *Hardened
Scales* + *Doubling Season*) cause `replaceCountersPutChoice` to return
`choice? = some (chooser, choices)`, `addPlusOnePlusOneTo src 1` pauses via
`promptChooseReplacement` to let `chooser` order the replacements. -/
theorem addPlusOnePlusOneTo_dethrone_replacement_pause (g : Game) (src : GameObject)
    (ctrl : PlayerId) (cause : EventCause)
    (n' : Nat) (applied rem : Array ReplacementId) (cause' : Option EventCause)
    (chooser : PlayerId) (choices : Array ReplacementId)
    (hnotPaused : g.sbaPaused = false)
    (hfind : g.findObject? src.id = some src)
    (hrep : g.replaceCountersPutChoice src .plusOnePlusOne 1 (putter := some ctrl)
      (entersWith := false) (cause := some cause) =
      (n', applied, cause', some (chooser, choices), rem)) :
    g.addPlusOnePlusOneTo src 1 (entersWith := false) (byPlayer := some ctrl) (cause := some cause) =
      g.promptChooseReplacement chooser choices
        (.putCounters src.id .plusOnePlusOne 1 (some ctrl) (some cause) (some .gets) false false) := by
  unfold addPlusOnePlusOneTo putCountersCore
  simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, hnotPaused, Bool.false_eq_true, hfind,
    Bool.false_and, Option.orElse_some]
  rw [hrep]

/-- CR 122.1 / CR 702.105a: When no active `.whileSourceHasCounter` control or copy effect watches
`(src.id, .plusOnePlusOne)`, `recordCounterPutAndReconcile` for `.plusOnePlusOne` reduces directly
to a single `g.record (GameEvent.counters g.turnNumber putter (g.snapshot src) .plusOnePlusOne n' (cause := finalCause))`. -/
theorem recordCounterPutAndReconcile_plusOnePlusOne_clean (g : Game) (src : GameObject)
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

/-! ### 9. CR 702.105a–b / CR 122.1a / CR 514.2 / CR 613.4c–d / CR 704.5q — Counter Reducers, Multi-Instance Accumulation, Layer 7c–7d P/T, Cleanup Persistence & Annihilation -/

private theorem setCounterEventIdx_status_dt (o : GameObject) (k : CounterKind) (idx : Nat) :
    (o.setCounterEventIdx k idx).status = o.status := by
  unfold GameObject.setCounterEventIdx
  split <;> rfl

private theorem eraseCounterEventIdx_status_dt (o : GameObject) (k : CounterKind) :
    (o.eraseCounterEventIdx k).status = o.status := by
  unfold GameObject.eraseCounterEventIdx
  split <;> rfl

private theorem findEventObjectIdx?_lt_dt (g : Game) (id? : Option ObjectId) (i : Nat)
    (h : findEventObjectIdx? g id? = some i) : i < g.objects.size :=
  g.option_bind_findObjectIdx?_lt id? i h

/-- CR 122.1 / CR 702.105a: Applying `applyPermanentCounterEvent` for
`(.object eo, .plusOnePlusOne, .put n)` when `findEventObjectIdx? g eo.id = some i` increases
`status.plusOnePlusOne` at index `i` by exact `n`, preserves every other counter kind `k ≠ .plusOnePlusOne`
on that permanent, preserves `objects.size`, `players`, `activeEffects`, and leaves every other
object `j ≠ i` completely unchanged. -/
theorem applyPermanentCounterEvent_put_plusOnePlusOne (g : Game) (eo : EventObject)
    (n : Nat) (evIdx? : Option Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := applyPermanentCounterEvent g (.object eo) .plusOnePlusOne (.put n) evIdx?
    have hi : i < g.objects.size := findEventObjectIdx?_lt_dt g eo.id i hfind
    g'.objects.size = g.objects.size ∧
    g'.players = g.players ∧
    g'.activeEffects = g.activeEffects ∧
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.plusOnePlusOne = (g.objects[i]'hi).status.plusOnePlusOne + n ∧
      (∀ k : CounterKind, k ≠ .plusOnePlusOne →
        (g'.objects[i]'hi').status.counterCount k = (g.objects[i]'hi).status.counterCount k) ∧
      (∀ (j : Nat) (hj : j < g.objects.size) (hj' : j < g'.objects.size),
        j ≠ i → g'.objects[j]'hj' = g.objects[j]'hj) := by
  have hi : i < g.objects.size := findEventObjectIdx?_lt_dt g eo.id i hfind
  unfold applyPermanentCounterEvent
  dsimp only
  split
  next i' h' =>
    have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
    subst heq
    dsimp only
    refine ⟨by simp [Game.setObjectAt], rfl, rfl, by simp [Game.setObjectAt, hi], ?_, ?_, ?_⟩
    · simp only [Game.setObjectAt, Array.getElem_set_self]
      cases evIdx? with
      | none =>
        simp [Status.plusOnePlusOne, Status.applyCounterDelta, CounterBag.add_count]
      | some idx =>
        dsimp only
        split <;>
          simp [setCounterEventIdx_status_dt, Status.plusOnePlusOne, Status.applyCounterDelta, CounterBag.add_count]
    · intro k hk
      simp only [Game.setObjectAt, Array.getElem_set_self]
      cases evIdx? with
      | none =>
        simp [Status.counterCount, Status.applyCounterDelta, CounterBag.add_count, hk]
      | some idx =>
        dsimp only
        split <;>
          simp [setCounterEventIdx_status_dt, Status.counterCount, Status.applyCounterDelta, CounterBag.add_count, hk]
    · intro j hj hj' hne
      simp only [Game.setObjectAt]
      exact Array.getElem_set_ne hi hj (Ne.symm hne)
  next h' =>
    exact absurd (h'.symm.trans hfind) (by simp)

/-- CR 702.105b: Folding a list of resolved Dethrone `+1/+1` counter placements `ns : List Nat`
onto permanent `eo` at index `i` (such as `List.replicate k 1` for `k` cumulative Dethrone
instances, or replacement-scaled amounts) adds exact `ns.sum` `+1/+1` counters onto
`(g.objects[i]).status.plusOnePlusOne`. -/
theorem foldl_applyPermanentCounterEvent_dethrone_multi (g : Game) (eo : EventObject)
    (ns : List Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := ns.foldl (fun acc n =>
      applyPermanentCounterEvent acc (.object eo) .plusOnePlusOne (.put n) none) g
    have hi : i < g.objects.size := findEventObjectIdx?_lt_dt g eo.id i hfind
    findEventObjectIdx? g' eo.id = some i ∧
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.plusOnePlusOne = (g.objects[i]'hi).status.plusOnePlusOne + ns.sum := by
  induction ns generalizing g with
  | nil =>
    have hi : i < g.objects.size := findEventObjectIdx?_lt_dt g eo.id i hfind
    exact ⟨hfind, hi, by simp⟩
  | cons n rest ih =>
    have hi : i < g.objects.size := findEventObjectIdx?_lt_dt g eo.id i hfind
    let g1 := applyPermanentCounterEvent g (.object eo) .plusOnePlusOne (.put n) none
    have hstep := applyPermanentCounterEvent_put_plusOnePlusOne g eo n none i hfind
    rcases hstep with ⟨hsz1, _, _, hi1, hplus1, _, _⟩
    have hfind1 : findEventObjectIdx? g1 eo.id = some i := by
      have hidxEq : g1.findObjectIdx? = g.findObjectIdx? := by
        funext oid
        dsimp only [g1]
        unfold applyPermanentCounterEvent
        dsimp only
        split
        next i' h' =>
          have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
          subst heq
          unfold Game.findObjectIdx? Game.setObjectAt
          dsimp only
          let xs := g.objects.set i'
            { g.objects[i']'hi with status := (g.objects[i']'hi).status.applyCounterDelta .plusOnePlusOne (.put n) }
            hi
          have hszSet : xs.size = g.objects.size := Array.size_set ..
          have hidAt : ∀ (j : Nat) (hj1 : j < xs.size) (hj2 : j < g.objects.size),
              (xs[j]'hj1).id = (g.objects[j]'hj2).id := by
            intro j hj1 hj2
            by_cases hji : j = i'
            · subst hji; simp [xs]
            · dsimp only [xs]
              rw [Array.getElem_set_ne hi hj2 (Ne.symm hji)]
          have hrecEq : xs.findIdx? (fun o => o.id == oid) = g.objects.findIdx? (fun o => o.id == oid) := by
            cases hf1 : xs.findIdx? (fun o => o.id == oid) with
            | none =>
              symm
              rw [Array.findIdx?_eq_none_iff] at hf1 ⊢
              intro o ho
              rcases Array.mem_iff_getElem.mp ho with ⟨j, hj2, rfl⟩
              have hj1 : j < xs.size := by omega
              have hmem1 : xs[j]'hj1 ∈ xs := Array.getElem_mem hj1
              have hne1 := hf1 (xs[j]'hj1) hmem1
              simpa [hidAt j hj1 hj2] using hne1
            | some k =>
              symm
              rw [Array.findIdx?_eq_some_iff_getElem] at hf1 ⊢
              rcases hf1 with ⟨hk1, hmatch1, hprev1⟩
              have hk2 : k < g.objects.size := by omega
              refine ⟨hk2, ?_, ?_⟩
              · simpa [hidAt k hk1 hk2] using hmatch1
              · intro m hmk
                have hm1 : m < xs.size := by omega
                have hm2 : m < g.objects.size := by omega
                simpa [hidAt m hm1 hm2] using hprev1 m hmk
          change (if (g.stateIndex.objCount == xs.size) = true then
              match g.stateIndex.findObjIdx? oid with
              | some idx =>
                if hidx : idx < xs.size then
                  if ((xs[idx]'hidx).id == oid) = true then some idx
                  else xs.findIdx? (fun o => o.id == oid)
                else xs.findIdx? (fun o => o.id == oid)
              | none => none
            else xs.findIdx? (fun o => o.id == oid)) = _
          simp only [hszSet]
          split
          · cases g.stateIndex.findObjIdx? oid with
            | none => rfl
            | some idx =>
              dsimp only
              split
              · next hidx =>
                have hidx1 : idx < xs.size := by omega
                rw [hidAt idx hidx1 hidx]
                split
                · rfl
                · exact hrecEq
              · exact hrecEq
          · exact hrecEq
        next h' => exact absurd (h'.symm.trans hfind) (by simp)
      unfold findEventObjectIdx? at hfind ⊢
      rw [hidxEq]
      exact hfind
    have hrec := ih g1 hfind1
    rcases hrec with ⟨hfind2, hi2, hplus2⟩
    refine ⟨hfind2, hi2, ?_⟩
    simp only [List.foldl_cons, List.sum_cons]
    change ((rest.foldl (fun acc m =>
        applyPermanentCounterEvent acc (.object eo) .plusOnePlusOne (.put m) none) g1).objects[i]'hi2).status.plusOnePlusOne =
      (g.objects[i]'hi).status.plusOnePlusOne + (n + rest.sum)
    rw [hplus2, hplus1, Nat.add_assoc]

/-- CR 702.105b: Resolving `k` cumulative Dethrone triggers (`put 1` repeated `k` times) adds
exact `k` `+1/+1` counters to the attacking creature. -/
theorem foldl_applyPermanentCounterEvent_dethrone_replicate (g : Game) (eo : EventObject)
    (k i : Nat) (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := (List.replicate k 1).foldl (fun acc n =>
      applyPermanentCounterEvent acc (.object eo) .plusOnePlusOne (.put n) none) g
    have hi : i < g.objects.size := findEventObjectIdx?_lt_dt g eo.id i hfind
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.plusOnePlusOne = (g.objects[i]'hi).status.plusOnePlusOne + k := by
  have h := foldl_applyPermanentCounterEvent_dethrone_multi g eo (List.replicate k 1) i hfind
  rcases h with ⟨_, hi', hplus⟩
  have hsum : (List.replicate k 1).sum = k := by
    induction k with
    | zero => rfl
    | succ m _ => simp [List.replicate_succ, Nat.add_comm]
  rw [hsum] at hplus
  exact ⟨hi', hplus⟩

/-- CR 702.105a–b / CR 122.1a / CR 613.4c–d: Each `+1/+1` counter placed by Dethrone contributes
`+1/+1` in Layer 7c BEFORE any Layer 7d P/T-switching effect (`snapshotPT`, `power`, `toughness`). -/
theorem snapshotPT_dethrone_layer7c_7d (g : Game) (o : GameObject)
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

/-- CR 514.2 / CR 702.105a: Expiring continuous effects at cleanup
(`applyContinuousEffectEvent (.expired eid)`) does not touch `g.objects`, so `+1/+1` counters
placed by Dethrone persist across turns (unlike until-end-of-turn P/T pumps). -/
theorem applyContinuousEffectEvent_expired_preserves_plusOnePlusOne_dt (g : Game) (eid : EffectId) :
    (g.applyContinuousEffectEvent (.expired eid)).objects = g.objects := by
  unfold applyContinuousEffectEvent
  dsimp only
  split <;> rfl

/-- CR 514.2 / CR 702.105a: Clearing saddled designations during cleanup
(`applyPermanentEvent (.designation eo .saddled false)`) preserves `status.plusOnePlusOne` on
every object in `g.objects`. -/
theorem applyPermanentEvent_clearSaddled_preserves_plusOnePlusOne_dt (g : Game)
    (eo : EventObject) (evIdx? : Option Nat) (j : Nat) (hj : j < g.objects.size) :
    let g' := applyPermanentEvent g (.designation eo .saddled false) evIdx?
    ∃ hj' : j < g'.objects.size,
      (g'.objects[j]'hj').status.plusOnePlusOne = (g.objects[j]'hj).status.plusOnePlusOne := by
  unfold applyPermanentEvent applyPermanentDesignationEvent
  dsimp only
  split
  next i h =>
    have hi : i < g.objects.size := findEventObjectIdx?_lt_dt g eo.id i h
    let o := g.objects[i]'hi
    let o' : GameObject := { o with status := { o.status with saddled := false } }
    have hj' : j < (g.setObjectAt i o' hi rfl rfl).objects.size := by
      simp [Game.setObjectAt, hj]
    refine ⟨hj', ?_⟩
    by_cases hji : j = i
    · subst hji
      change ((g.setObjectAt j o' hi rfl rfl).objects[j]'hj').status.plusOnePlusOne =
        (g.objects[j]'hj).status.plusOnePlusOne
      simp only [Game.setObjectAt, Array.getElem_set_self]
      rfl
    · change ((g.setObjectAt i o' hi rfl rfl).objects[j]'hj').status.plusOnePlusOne =
        (g.objects[j]'hj).status.plusOnePlusOne
      simp only [Game.setObjectAt]
      rw [Array.getElem_set_ne hi hj (Ne.symm hji)]
  next =>
    exact ⟨hj, rfl⟩

private def clearRegenStepDt (acc : Game) (id : ObjectId) : Game :=
  match h : acc.findObjectIdx? id with
  | some i =>
    have hi : i < acc.objects.size := acc.findObjectIdx?_lt id i h
    let o := acc.objects[i]
    acc.setObjectAt i { o with status := { o.status with regenerationShields := 0 } } hi rfl rfl
  | none => acc

private theorem clearRegenStepDt_preserves_plusOnePlusOne (acc : Game) (id : ObjectId)
    (j : Nat) (hj : j < acc.objects.size) :
    ∃ hj' : j < (clearRegenStepDt acc id).objects.size,
      ((clearRegenStepDt acc id).objects[j]'hj').status.plusOnePlusOne =
        (acc.objects[j]'hj).status.plusOnePlusOne := by
  unfold clearRegenStepDt
  split
  next i h =>
    have hi : i < acc.objects.size := acc.findObjectIdx?_lt id i h
    have hj' : j < (acc.setObjectAt i
        { acc.objects[i]'hi with status := { (acc.objects[i]'hi).status with regenerationShields := 0 } }
        hi rfl rfl).objects.size := by
      simp [Game.setObjectAt, hj]
    refine ⟨hj', ?_⟩
    by_cases hji : j = i
    · subst hji
      simp only [Game.setObjectAt, Array.getElem_set_self]
      rfl
    · simp only [Game.setObjectAt]
      rw [Array.getElem_set_ne hi hj (Ne.symm hji)]
  next => exact ⟨hj, rfl⟩

/-- CR 514.2 / CR 702.105a: Clearing unused regeneration shields during cleanup
(`applyPermanentEvent (.regenerationShieldsCleared ids)`) preserves `status.plusOnePlusOne` on
every object in `g.objects`. -/
theorem applyPermanentEvent_clearRegen_preserves_plusOnePlusOne_dt (g : Game)
    (ids : Array ObjectId) (evIdx? : Option Nat) (j : Nat) (hj : j < g.objects.size) :
    let g' := applyPermanentEvent g (.regenerationShieldsCleared ids) evIdx?
    ∃ hj' : j < g'.objects.size,
      (g'.objects[j]'hj').status.plusOnePlusOne = (g.objects[j]'hj).status.plusOnePlusOne := by
  have heq : applyPermanentEvent g (.regenerationShieldsCleared ids) evIdx? =
      ids.toList.foldl clearRegenStepDt g := by
    unfold applyPermanentEvent applyPermanentFaceExertEvent applyPermanentExertRegenEvent
    dsimp only
    rw [← Array.foldl_toList]
    rfl
  dsimp only
  rw [heq]
  suffices ∀ (xs : List ObjectId) (acc : Game) (hjAcc : j < acc.objects.size),
      ∃ hjRes : j < (xs.foldl clearRegenStepDt acc).objects.size,
        ((xs.foldl clearRegenStepDt acc).objects[j]'hjRes).status.plusOnePlusOne =
          (acc.objects[j]'hjAcc).status.plusOnePlusOne from
    this ids.toList g hj
  intro xs
  induction xs with
  | nil => intro acc hjAcc; exact ⟨hjAcc, rfl⟩
  | cons id rest ih =>
    intro acc hjAcc
    simp only [List.foldl_cons]
    rcases clearRegenStepDt_preserves_plusOnePlusOne acc id j hjAcc with ⟨hj1, hsame⟩
    rcases ih (clearRegenStepDt acc id) hj1 with ⟨hjRes, hres⟩
    exact ⟨hjRes, hres.trans hsame⟩

/-- CR 704.5q / CR 122.1a / CR 702.105a: Pairwise CR 704.5q annihilation removes
`k = Nat.min s.plusOnePlusOne s.minusOneMinusOne` of both `.plusOnePlusOne` and `.minusOneMinusOne`
counters from `s`, leaving at least one count at `0`, preserving the exact net Layer 7c P/T offset
`(plus' : Int) - (minus' : Int) = (plus : Int) - (minus : Int)`, and preserving every other counter
kind untouched. -/
theorem status_counterAnnihilation_704_5q (s : Status) :
    let k := Nat.min s.plusOnePlusOne s.minusOneMinusOne
    let s' := (s.applyCounterDelta .plusOnePlusOne (.removed k)).applyCounterDelta
      .minusOneMinusOne (.removed k)
    s'.plusOnePlusOne = s.plusOnePlusOne - k ∧
    s'.minusOneMinusOne = s.minusOneMinusOne - k ∧
    (s'.plusOnePlusOne = 0 ∨ s'.minusOneMinusOne = 0) ∧
    (s'.plusOnePlusOne : Int) - (s'.minusOneMinusOne : Int) =
      (s.plusOnePlusOne : Int) - (s.minusOneMinusOne : Int) ∧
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
  refine ⟨hplus, hminus, ?_, ?_, ?_⟩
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

private theorem findEventObjectIdx?_setObjectAt_same_id_dt (g : Game) (i : Nat)
    (o' : GameObject) (hi : i < g.objects.size)
    (hid : (g.objects[i]'hi).id = o'.id)
    (hzone : (g.objects[i]'hi).zone = o'.zone)
    (oid? : Option ObjectId) :
    findEventObjectIdx? (g.setObjectAt i o' hi hid hzone) oid? = findEventObjectIdx? g oid? := by
  cases oid? with
  | none => rfl
  | some oid =>
    have hidxEq : (g.setObjectAt i o' hi hid hzone).findObjectIdx? oid = g.findObjectIdx? oid := by
      unfold Game.findObjectIdx? Game.setObjectAt
      dsimp only
      let xs := g.objects.set i o' hi
      have hszSet : xs.size = g.objects.size := Array.size_set ..
      have hidAt : ∀ (j : Nat) (hj1 : j < xs.size) (hj2 : j < g.objects.size),
          (xs[j]'hj1).id = (g.objects[j]'hj2).id := by
        intro j hj1 hj2
        by_cases hji : j = i
        · subst hji; simp [xs, hid]
        · dsimp only [xs]; rw [Array.getElem_set_ne hi hj2 (Ne.symm hji)]
      have hrecEq : xs.findIdx? (fun x => x.id == oid) = g.objects.findIdx? (fun x => x.id == oid) := by
        cases hf1 : xs.findIdx? (fun x => x.id == oid) with
        | none =>
          symm
          rw [Array.findIdx?_eq_none_iff] at hf1 ⊢
          intro x hx
          rcases Array.mem_iff_getElem.mp hx with ⟨j, hj2, rfl⟩
          have hj1 : j < xs.size := by omega
          have hne1 := hf1 (xs[j]'hj1) (Array.getElem_mem hj1)
          simpa [hidAt j hj1 hj2] using hne1
        | some j =>
          symm
          rw [Array.findIdx?_eq_some_iff_getElem] at hf1 ⊢
          rcases hf1 with ⟨hj1, hmatch1, hprev1⟩
          have hj2 : j < g.objects.size := by omega
          refine ⟨hj2, ?_, ?_⟩
          · simpa [hidAt j hj1 hj2] using hmatch1
          · intro l hl
            have hl1 : l < xs.size := by omega
            have hl2 : l < g.objects.size := by omega
            simpa [hidAt l hl1 hl2] using hprev1 l hl
      change (if (g.stateIndex.objCount == xs.size) = true then
          match g.stateIndex.findObjIdx? oid with
          | some idx =>
            if hidx : idx < xs.size then
              if ((xs[idx]'hidx).id == oid) = true then some idx
              else xs.findIdx? (fun o => o.id == oid)
            else xs.findIdx? (fun o => o.id == oid)
          | none => none
        else xs.findIdx? (fun o => o.id == oid)) = _
      simp only [hszSet]
      split
      · cases g.stateIndex.findObjIdx? oid with
        | none => rfl
        | some idx =>
          dsimp only
          split
          · next hidx =>
            have hidx1 : idx < xs.size := by omega
            rw [hidAt idx hidx1 hidx]
            split
            · rfl
            · exact hrecEq
          · exact hrecEq
      · exact hrecEq
    simp only [findEventObjectIdx?, Option.bind_some]
    exact hidxEq

private theorem applyPermanentCounterEvent_removed_step_dt (g : Game) (eo : EventObject)
    (kind : CounterKind) (k : Nat) (evIdx? : Option Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := applyPermanentCounterEvent g (.object eo) kind (.removed k) evIdx?
    have hi : i < g.objects.size := findEventObjectIdx?_lt_dt g eo.id i hfind
    g'.objects.size = g.objects.size ∧
    findEventObjectIdx? g' eo.id = some i ∧
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status = (g.objects[i]'hi).status.applyCounterDelta kind (.removed k) ∧
      (∀ (j : Nat) (hj : j < g.objects.size) (hj' : j < g'.objects.size),
        j ≠ i → g'.objects[j]'hj' = g.objects[j]'hj) := by
  have hi : i < g.objects.size := findEventObjectIdx?_lt_dt g eo.id i hfind
  dsimp only
  unfold applyPermanentCounterEvent
  dsimp only
  split
  next i' h' =>
    have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
    subst heq
    dsimp only
    refine ⟨by simp [Game.setObjectAt], ?_, by simp [Game.setObjectAt, hi], ?_, ?_⟩
    · rw [findEventObjectIdx?_setObjectAt_same_id_dt]; exact hfind
    · simp only [Game.setObjectAt, Array.getElem_set_self]
      split <;> simp [eraseCounterEventIdx_status_dt]
    · intro j hj hj' hne
      simp only [Game.setObjectAt]
      exact Array.getElem_set_ne hi hj (Ne.symm hne)
  next h' => exact absurd (h'.symm.trans hfind) (by simp)

/-- CR 704.5q / CR 122.1a / CR 702.105a: Applying the paired CR 704.5q counter-annihilation
permanent reducer events emitted by `StateBasedActions.finishSbaSweep` /
`Game.recordRemoveCountersMulti`—first `(.plusOnePlusOne, .removed k)` and then
`(.minusOneMinusOne, .removed k)` with `k = Nat.min s.plusOnePlusOne s.minusOneMinusOne`—onto
object `eo` at index `i` leaves at least one of `.plusOnePlusOne` / `.minusOneMinusOne` at `0`,
preserves the net Layer 7c offset `(plus' : Int) - (minus' : Int)`, preserves every other counter
kind on `eo`, and leaves every other object untouched. -/
theorem applyPermanentCounterEvent_annihilate_704_5q (g : Game) (eo : EventObject)
    (evIdx1? evIdx2? : Option Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    have hi : i < g.objects.size := findEventObjectIdx?_lt_dt g eo.id i hfind
    let o := g.objects[i]'hi
    let k := Nat.min o.status.plusOnePlusOne o.status.minusOneMinusOne
    let g1 := applyPermanentCounterEvent g (.object eo) .plusOnePlusOne (.removed k) evIdx1?
    let g2 := applyPermanentCounterEvent g1 (.object eo) .minusOneMinusOne (.removed k) evIdx2?
    g2.objects.size = g.objects.size ∧
    ∃ hi2 : i < g2.objects.size,
      let o2 := g2.objects[i]'hi2
      o2.status.plusOnePlusOne = o.status.plusOnePlusOne - k ∧
      o2.status.minusOneMinusOne = o.status.minusOneMinusOne - k ∧
      (o2.status.plusOnePlusOne = 0 ∨ o2.status.minusOneMinusOne = 0) ∧
      (o2.status.plusOnePlusOne : Int) - (o2.status.minusOneMinusOne : Int) =
        (o.status.plusOnePlusOne : Int) - (o.status.minusOneMinusOne : Int) ∧
      (∀ ck : CounterKind, ck ≠ .plusOnePlusOne → ck ≠ .minusOneMinusOne →
        o2.status.counterCount ck = o.status.counterCount ck) ∧
      (∀ (j : Nat) (hj : j < g.objects.size) (hj2 : j < g2.objects.size),
        j ≠ i → g2.objects[j]'hj2 = g.objects[j]'hj) := by
  intro hi o k g1 g2
  rcases applyPermanentCounterEvent_removed_step_dt g eo .plusOnePlusOne k evIdx1? i hfind with
    ⟨hsz1, hfind1, hi1, hst1, hother1⟩
  rcases applyPermanentCounterEvent_removed_step_dt g1 eo .minusOneMinusOne k evIdx2? i hfind1 with
    ⟨hsz2, _, hi2, hst2, hother2⟩
  have hstComb : (g2.objects[i]'hi2).status =
      (o.status.applyCounterDelta .plusOnePlusOne (.removed k)).applyCounterDelta
        .minusOneMinusOne (.removed k) := by
    rw [hst2, hst1]
  rcases status_counterAnnihilation_704_5q o.status with ⟨hpl, hmn, hzero, hnet, hck⟩
  refine ⟨hsz2.trans hsz1, hi2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstComb]; exact hpl
  · rw [hstComb]; exact hmn
  · rw [hstComb]; exact hzero
  · rw [hstComb]; exact hnet
  · intro ck h1 h2; rw [hstComb]; exact hck ck h1 h2
  · intro j hj hj2 hne
    have hj1 : j < g1.objects.size := hsz1.symm ▸ hj
    exact (hother2 j hj1 hj2 hne).trans (hother1 j hj hj1 hne)

end Game
end Mtg.Engine
