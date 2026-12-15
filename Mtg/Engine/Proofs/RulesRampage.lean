import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.InstallEffect
import Mtg.Engine.Game.Turns
import Mtg.Engine.Proofs.RulesRampageLayer6

/-!
# CR 702.23 Rampage Trigger-Matching, Blocker-Count Bonus, Resolution, Layer-7 & Cleanup Proofs (`Mtg.Engine.Proofs.RulesRampage`)

Re-exports `Mtg.Engine.Proofs.RulesRampageLayer6` (CR 702.23a AST / `CountedKeyword.rampage` &
`ParamKeywordTag.counted .rampage` metadata & parsing / `KeywordTag` matching /
`KeywordAbility.expand` producing `rampageTrigger n` / Layer-3 text-change invariance, CR 702.23c
cumulative keyword multiplicity & `expandedKeywordTriggers` bijection with `rampageValues`,
CR 122.1b absence of rampage keyword counters, and CR 613.1f Layer-6 / LKI / face-down / snapshot
consistency) and proves the full CR 702.23a–c runtime trigger, combat, resolution-time blocker-count
bonus evaluation, CR 702.23b / CR 611.2d lock-in, Layer 7c–7d P/T, and cleanup semantics
(`Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`, `Game/Turns.lean`,
`Game/State/ZoneReducers.lean`, `Game/Layers/EvalExprCore.lean`, `Game/Interpreter/InstallEffect.lean`,
`Game/Pumps.lean`, `Game/Layers/Layer7.lean`, `Game/Layers/Layer13.lean`, `Game/Event/Specs.lean`):

- **CR 702.23a / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 / CR 509.1g–h / CR 509.3c /
  CR 603.2 / CR 603.2c / CR 603.10 (Disjunct flattening, `BatchEventMask`, and `"becomes blocked"`
  pattern matching)**:
  - `(rampageTrigger n).pattern.flattenDisjuncts` yields the single unconditional
    (`whenConds = #[]`), non-look-back (`usesLookBack = false`, CR 603.10), non-attack
    (`isAttackTrigger = false`, CR 508.3a / 509.3c) atomic pattern `.becomesBlocked (.sameAs .this)`.
  - `patternCouldMatchMask` tests `m.hasBecameBlocked`, and
    `(BatchEventMask.ofBatch batch hcl).hasBecameBlocked = true` iff `batch` contains at least one
    `.rules (.combat (.becameBlocked _ _))` event—so `attackersDeclared` (CR 508.1m / 508.3a),
    `blockersDeclared` (CR 509.1g: blocking creatures with Rampage do NOT trigger),
    `addedBlockers` (CR 509.3c: already-blocked attacker receiving extra blockers),
    `remainedUnblocked` (CR 509.1h), `becameAttacking` (CR 508.4), and `removedFromCombat`
    (CR 506.4) never pass the batch mask.
  - Exact `evalTriggerPred` evaluation of `.sameAs .this` (`src.id == target.id`),
    `applyBatchGrouping .perOccurrence` identity (CR 603.2c), and exact `matchCombatPattern` /
    `matchAtomicPattern` characterizations for `.becomesBlocked (.sameAs .this)`:
    - On a singleton `becameBlocked attackerSnap blockerIds` event, produces exactly ONE hit iff
      `blockerIds.size ≥ 1` (triggering only once per combat even when blocked by 2, 3, or more
      creatures per CR 702.23a / 509.3c) and the resolved attacker has `id = src.id`.
    - Rejects other attackers, empty `blockerIds = #[]` (shared `minBlockers = 1` guard),
      `addedBlockers` (already-blocked creature per CR 509.3c), and every non-`becameBlocked` event.
    - Across any batch, hit count equals the exact number of matching `becameBlocked` events.
- **CR 702.23a,c / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.3a / CR 509.1g–h / CR 509.3c /
  CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d (Zone scope, unconditional firing, doubling,
  departed-player filtering, and Declare Blockers reducers)**:
  - `(rampageTrigger n).activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6) and
    unconditional `triggerConditionHolds = true` (CR 603.4).
  - CR 603.2d `extraTriggerCopies` on `becameBlocked`: non-battlefield non-emblem sources receive
    `0` extra copies; attack-trigger-only doublers (`.attackedWith ..`, CR 508.3a / 509.3c)
    contribute `0` extra copies; event-agnostic permanent doublers (`evPat? = none`) and active
    `.gameRule (.extraTrigger source.id extra) d` effects add `≥ extra` copies.
  - CR 800.4d `enqueueWaitingTriggers` drops waiting triggers whose controller has left the game.
  - CR 110.1 / 702.26b `battlefield` excludes phased-out permanents, and `applyCombatEvent`
    reducers for `.blockersDeclared` (CR 509.1g), `.becameBlocked` (CR 509.1h),
    `.remainedUnblocked` (CR 509.1h), and `.removedFromCombat` (CR 506.4).
- **CR 702.23a–b / CR 110.1 / CR 506.4 / CR 509.1g / CR 702.26b (Resolution-time
  blocker-beyond-first bonus calculation in `EvalExpr.evalValue`)**:
  - `Rampage 0` unconditionally evaluates its bonus to `0`; any `Rampage n` bonus is always
    non-negative (`≥ 0`, never negative even when `0` blockers remain).
  - For a live attacking permanent `src` on the battlefield, `EvalExpr.evalValue` on
    `rampageBonus n` counts the exact phased-in battlefield creatures blocking `src.id`
    (`g.rampageBlockingCreatures src.id`, excluding non-battlefield cards, phased-out permanents
    per CR 702.26b, noncreature permanents per CR 702.23a, and creatures not blocking `src.id`)
    and computes exact `Int.ofNat (n * (count - 1))`:
    - `0` blockers → `0`, `1` blocker → `0` (`+0/+0` beyond the first), `2` blockers → `Int.ofNat n`,
      `k + 1` blockers → `Int.ofNat (n * k)`.
    - Monotonicity (`k₁ ≤ k₂`) and exact `+n` delta per blocker above the first for the CR 702.23a
      bonus formula.
  - When `src` was removed from combat while staying on the battlefield (`src.status.attacking = false`,
    `src.lkiLayer6 = none`, CR 506.4), no creature counts as blocking `src` even if blockers still
    retain `src.id` in `status.blocking` (CR 509.1g), so the bonus evaluates to `0`.
  - When `src` is not phased in on the battlefield (`src.isOnBattlefield = false`,
    `src.isLkiSnapshot = false`, CR 702.26b / 400.7), the bonus evaluates to `0`.
- **CR 702.23a–c / CR 113.7a / CR 400.7 / CR 514.2 / CR 611.2a,c–d / CR 613.4c–d / CR 700.7 /
  CR 702.26b (Resolution `execInstallEffect`, CR 702.23b lock-in, Layer 7c–7d & cleanup expiry)**:
  - Exact `execInstallEffect` reduction on `(rampageTrigger n).effect.body`: when `src` is live on
    the battlefield (`src.isOnBattlefield = true`), evaluates `rampageBonus n` once on resolution
    (CR 702.23b / CR 611.2d) and installs `ContinuousEffectSpec.pump cur.id val val` inside a single
    batch with `succeeded = true`—with NO check that `src` still has Rampage, any abilities, or
    creature type (CR 113.7a / 700.7); when `src` has departed (CR 400.7) or phased out
    (CR 702.26b), installs NO continuous effect and logs `"The source is no longer in play"`.
  - Explicit **CR 702.23b / CR 611.2d lock-in invariance** (`pumpOf_rampage_locked_in_combat_invariance`):
    once installed in `activeEffects`, adding or removing blockers (or any other changes to
    battlefield/combat state preserving `activeEffects`) NEVER alters `g.pumpOf o`.
  - Exact Layer 7c `Game.pumpOf` theorems: `(Int.ofNat delta, Int.ofNat delta)` on `o.id = oid`,
    `(0, 0)` on `o'.id ≠ oid`, `(0, 0)` when `delta = 0` (`Rampage 0` or `≤ 1` blocker),
    additive multi-instance accumulation across multiple resolved Rampage triggers (CR 702.23c,
    supporting both identical and distinct `N` and independent resolution-time blocker counts),
    and incremental additivity onto existing object-locked until-EOT P/T or switch effects.
  - Exact Layer 7c + Layer 7d `snapshotPT` / `power` / `toughness` theorems (Layer 7c Rampage
    bonus applied BEFORE Layer 7d P/T switch per CR 613.4c–d).
  - CR 514.2 cleanup expiry (`endsAtCleanup`, `effectEndsAtCleanup`, `effectObject?`,
    `cleanupExpirePreds_rampagePump`, and `applyContinuousEffectEvent_expired_rampagePump_restores`).
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdRp : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdRp : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqEffectIdRp : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

namespace Game

/-! ### 5. CR 702.23a / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 / CR 509.1g–h / CR 509.3c / CR 603.2 / CR 603.2c / CR 603.10 — Disjunct Flattening, Batch Mask & `"Becomes Blocked"` Pattern Matching -/

/-- CR 702.23a / CR 509.3c: Flattening `rampageTrigger n`'s pattern produces the single
unconditional atomic pattern `.becomesBlocked (.sameAs .this)` with no outer `whenCond`s. -/
theorem rampageTrigger_flattenDisjuncts (n : Nat) :
    (KeywordAbility.rampageTrigger n).pattern.flattenDisjuncts =
      #[(.becomesBlocked (.sameAs .this), #[])] := rfl

/-- CR 702.23a / CR 509.3c: `flattenOr` preserves `rampageTrigger n`'s single
`.becomesBlocked (.sameAs .this)` pattern. -/
theorem rampageTrigger_flattenOr (n : Nat) :
    (KeywordAbility.rampageTrigger n).pattern.flattenOr =
      #[.becomesBlocked (.sameAs .this)] := rfl

/-- CR 702.23a / CR 508.3a / CR 509.3c / CR 603.10: Rampage's pattern is neither a look-back
trigger nor an attack trigger. -/
theorem rampage_pattern_flags :
    (TriggerPattern.becomesBlocked (.sameAs .this)).usesLookBack = false ∧
    (TriggerPattern.becomesBlocked (.sameAs .this)).isAttackTrigger = false :=
  ⟨rfl, rfl⟩

/-- CR 702.23a / CR 509.1h / CR 509.3c: `patternCouldMatchMask` tests `m.hasBecameBlocked`
(and NOT `m.hasAddedBlockers`, since `minBlockers = 1 < 2`) for Rampage's `"becomes blocked"`
pattern `.becomesBlocked (.sameAs .this)`. -/
theorem patternCouldMatchMask_rampage (m : BatchEventMask) :
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = m.hasBecameBlocked := rfl

/-- CR 702.23a / CR 509.1h / CR 509.3c: A singleton `becameBlocked` batch activates
`BatchEventMask.hasBecameBlocked` (matching Rampage's pattern), while leaving `hasBlock`,
`hasAddedBlockers`, `hasAttack`, `hasRemainedUnblocked`, `hasDamage`, `hasLifeLoss`, `hasCast`,
`hasZoneEnter`, and `hasZoneLeave` all `false`. -/
theorem batchEventMask_ofBatch_becameBlocked_rp (turn : Nat) (eo : EventObject)
    (blockers : Array ObjectId) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.becameBlocked turn eo blockers cause] hcl
    m.hasBecameBlocked = true ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = true ∧
    m.hasBlock = false ∧
    m.hasAddedBlockers = false ∧
    m.hasAttack = false ∧
    m.hasRemainedUnblocked = false ∧
    m.hasDamage = false ∧
    m.hasLifeLoss = false ∧
    m.hasCast = false ∧
    m.hasZoneEnter = false ∧
    m.hasZoneLeave = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 508.1m / CR 508.3a / CR 702.23a: Declaring attackers (`attackersDeclared`) sets
`hasBecameBlocked = false`, so `patternCouldMatchMask` rejects Rampage at attacker declaration. -/
theorem batchEventMask_ofBatch_attackersDeclared_no_rampage (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.attackersDeclared p decls)) cause] hcl
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1g / CR 702.23a: Declaring a blocker (`blockersDeclared`) sets
`hasBecameBlocked = false`, so blocking creatures with Rampage do not match `becameBlocked`
(contrast with Bushido's `.blocks` disjunct). -/
theorem batchEventMask_ofBatch_blockersDeclared_no_rampage (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.blockersDeclared turn p decls cause] hcl
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.3c / CR 702.23a: Adding blockers to an already-blocked creature (`addedBlockers`)
sets `hasAddedBlockers = true` but leaves `hasBecameBlocked = false`, so `patternCouldMatchMask`
rejects Rampage (`minBlockers = 1`). -/
theorem batchEventMask_ofBatch_addedBlockers_no_rampage (turn : Nat) (eo : EventObject)
    (newBlks : Array ObjectId) (prevCnt totCnt : Nat) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch
      #[GameEvent.rules turn (.combat (.addedBlockers eo newBlks prevCnt totCnt)) cause] hcl
    m.hasAddedBlockers = true ∧
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = false :=
  ⟨rfl, rfl, rfl⟩

/-- CR 509.1h / CR 702.23a: Remaining unblocked (`remainedUnblocked`) sets
`hasBecameBlocked = false`, so `patternCouldMatchMask` rejects Rampage for unblocked attackers. -/
theorem batchEventMask_ofBatch_remainedUnblocked_no_rampage (turn : Nat) (eo : EventObject)
    (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.remainedUnblocked turn eo cause] hcl
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 508.4 / CR 702.23a: Entering the battlefield attacking (`becameAttacking`, such as via
Myriad or Sneak) sets `hasBecameBlocked = false`, so `patternCouldMatchMask` rejects Rampage on
attack-entry itself (though if blocked later during Declare Blockers, `becameBlocked` triggers). -/
theorem batchEventMask_ofBatch_becameAttacking_no_rampage (turn : Nat) (eo : EventObject)
    (tgt : AttackTarget) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.becameAttacking eo tgt)) cause] hcl
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 506.4 / CR 702.23a: Being removed from combat (`removedFromCombat`) sets
`hasBecameBlocked = false`, so `patternCouldMatchMask` rejects Rampage. -/
theorem batchEventMask_ofBatch_removedFromCombat_no_rampage (turn : Nat) (eo : EventObject)
    (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.removedFromCombat eo)) cause] hcl
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

private def maskAddRuleSpecRp (m : BatchEventMask) : RulesEvent → BatchEventMask
  | .zone z =>
    match z with
    | .created obj _ =>
      if obj.zone == .battlefield && !obj.phasedOut then
        { m with hasZoneEnter := true, hasCreate := true, hasZoneMove := true }
      else m
    | .moved before _ fromZ toZ verb _ _ _ _ =>
      let isEnter := fromZ != .battlefield && toZ == .battlefield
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
    | .tapped _ _ => { m with hasTap := true }
    | .untapped _ => { m with hasUntap := true }
    | .transformed _ _ => { m with hasTransform := true }
    | .exerted _ _ => { m with hasExert := true }
    | .connived _ _ => { m with hasConnive := true }
    | .evolved _ _ => { m with hasEvolve := true }
    | .trained _ _ => { m with hasTrain := true }
    | .exploited _ _ _ => { m with hasExploit := true }
    | .phasedOut _ _ => { m with hasPhaseOut := true }
    | .unattached _ _ => { m with hasUnattach := true }
    | .attached _ host (some prev) => if prev != host then { m with hasUnattach := true } else m
    | .designation .. => { m with hasDesignation := true }
    | .counters .. => { m with hasCounters := true }
    | .turnedFaceUp _ => { m with hasTurnedFaceUp := true }
    | _ => m
  | .combat (.attackersDeclared _ _) => { m with hasAttack := true }
  | .combat (.remainedUnblocked _) => { m with hasRemainedUnblocked := true }
  | .combat (.blockersDeclared _ _) => { m with hasBlock := true }
  | .combat (.becameBlocked _ _) => { m with hasBecameBlocked := true }
  | .combat (.addedBlockers _ _ _ _) => { m with hasAddedBlockers := true }
  | .combat _ => m
  | .damage (.dealt _) => { m with hasDamage := true }
  | .damage _ => m
  | .life (.gained _ _) => { m with hasLifeGain := true }
  | .life (.lost _ _ _ _) => { m with hasLifeLoss := true }
  | .cast (.spellCast _ _ _) => { m with hasCast := true, hasTarget := true }
  | .cast (.abilityActivated _ _ _ _) => { m with hasActivate := true, hasTarget := true }
  | .cast (.targeted _ _ _ _) => { m with hasTarget := true }
  | .cast _ => m
  | .player (.lost _ _) => { m with hasPlayerLost := true, hasPlayerAction := true }
  | .player (.scried ..) | .player (.surveilled ..) | .player (.proliferated ..)
  | .player (.ringTempted ..) | .player (.manaAdded ..) | .player (.facedDilemma ..)
  | .player (.randomAction ..) | .player (.searched ..) | .player (.bent ..)
  | .player (.committedCrime ..) | .player (.becameMonarch ..) | .player (.coinFlipped ..) =>
    { m with hasPlayerAction := true }
  | .player (.manaSpent ..) => { m with hasManaSpent := true }
  | .player _ => m
  | .turn (.stepBegan _ _) => { m with hasStep := true }
  | .turn _ => m
  | .stackObject (.resolved ..) => { m with hasStackResolve := true }
  | .stackObject (.copied ..) => { m with hasCopySpell := true }
  | .stackObject _ => m
  | .triggerQueue (.triggered ..) | .triggerQueue (.putOnStack ..) => { m with hasTriggered := true }
  | .triggerQueue _ => m
  | .continuousEffect _ | .delayedTrigger _ => m

private def maskStepSpecRp (m : BatchEventMask) (e : GameEvent) : BatchEventMask :=
  let m := if !e.countersPutInEvent.isEmpty then { m with hasCounters := true } else m
  match e.change with
  | .engine _ => m
  | .rules r => maskAddRuleSpecRp m r

private theorem forIn_list_foldl_id_rp {α β : Type} (xs : List α) (init : β) (f : β → α → β) :
    (forIn xs init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

private theorem forIn_array_foldl_id_rp {α β : Type} (xs : Array α) (init : β) (f : β → α → β) :
    (forIn xs init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (xs.foldl f init) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact forIn_list_foldl_id_rp xs.toList init f

private theorem batchEventMask_ofBatch_eq_foldl_rp (batch : Array GameEvent) (hcl : Bool) :
    BatchEventMask.ofBatch batch hcl =
      batch.toList.foldl maskStepSpecRp { hasControlLost := hcl } := by
  unfold BatchEventMask.ofBatch
  rw [← Array.foldl_toList]
  rfl

private theorem maskAddRuleSpecRp_hasBecameBlocked (m : BatchEventMask) (r : RulesEvent) :
    (maskAddRuleSpecRp m r).hasBecameBlocked = true ↔
      m.hasBecameBlocked = true ∨ ∃ eo blks, r = .combat (.becameBlocked eo blks) := by
  cases r with
  | zone z =>
    cases z with
    | created obj _ => dsimp only [maskAddRuleSpecRp]; split <;> simp
    | moved _ _ _ _ _ _ _ _ _ => simp [maskAddRuleSpecRp]
    | ceasedToExist snap => dsimp only [maskAddRuleSpecRp]; split <;> simp
  | permanent p =>
    cases p with
    | attached _ _ prev =>
      cases prev with
      | none => simp [maskAddRuleSpecRp]
      | some _ => dsimp only [maskAddRuleSpecRp]; split <;> simp
    | _ => simp [maskAddRuleSpecRp]
  | combat c =>
    cases c with
    | becameBlocked eo blks => simp [maskAddRuleSpecRp]
    | _ => simp [maskAddRuleSpecRp]
  | damage d => cases d <;> simp [maskAddRuleSpecRp]
  | life l => cases l <;> simp [maskAddRuleSpecRp]
  | cast c => cases c <;> simp [maskAddRuleSpecRp]
  | player p => cases p <;> simp [maskAddRuleSpecRp]
  | turn t => cases t <;> simp [maskAddRuleSpecRp]
  | stackObject s => cases s <;> simp [maskAddRuleSpecRp]
  | triggerQueue tq => cases tq <;> simp [maskAddRuleSpecRp]
  | continuousEffect _ => simp [maskAddRuleSpecRp]
  | delayedTrigger _ => simp [maskAddRuleSpecRp]

/-- CR 702.23a / CR 509.1h / CR 509.3c: `(BatchEventMask.ofBatch batch hcl).hasBecameBlocked = true`
iff `batch` contains at least one `.rules (.combat (.becameBlocked _ _))` event. -/
theorem batchEventMask_ofBatch_hasBecameBlocked_iff_rp (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasBecameBlocked = true ↔
      ∃ e ∈ batch, ∃ eo blks, e.change = .rules (.combat (.becameBlocked eo blks)) := by
  rw [batchEventMask_ofBatch_eq_foldl_rp]
  suffices ∀ (xs : List GameEvent) (m : BatchEventMask),
      (xs.foldl maskStepSpecRp m).hasBecameBlocked = true ↔
        m.hasBecameBlocked = true ∨
          ∃ e ∈ xs, ∃ eo blks, e.change = .rules (.combat (.becameBlocked eo blks)) by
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
        (maskStepSpecRp m e).hasBecameBlocked = true ↔
          m.hasBecameBlocked = true ∨
            ∃ eo blks, e.change = .rules (.combat (.becameBlocked eo blks)) := by
      unfold maskStepSpecRp
      have hcnt : (if !e.countersPutInEvent.isEmpty then { m with hasCounters := true } else m).hasBecameBlocked =
          m.hasBecameBlocked := by
        split <;> rfl
      cases hch : e.change with
      | engine _ =>
        dsimp only
        rw [hcnt]
        simp
      | rules r =>
        dsimp only
        rw [maskAddRuleSpecRp_hasBecameBlocked, hcnt]
        simp
    rw [hstep]
    constructor
    · rintro ((hm | ⟨eo, blks, heo⟩) | ⟨e', he', eo, blks, heo⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨e, List.mem_cons_self, eo, blks, heo⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem e he', eo, blks, heo⟩
    · rintro (hm | ⟨e', he', eo, blks, heo⟩)
      · exact Or.inl (Or.inl hm)
      · rcases List.mem_cons.mp he' with rfl | hmem'
        · exact Or.inl (Or.inr ⟨eo, blks, heo⟩)
        · exact Or.inr ⟨e', hmem', eo, blks, heo⟩

private theorem array_singleton_contains_objId_rp (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
  exact eq_comm

private theorem array_contains_objId_iff_rp (xs : Array ObjectId) (x : ObjectId) :
    xs.contains x = true ↔ x ∈ xs := by
  unfold Array.contains
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨a, ha, hbeq⟩
    rw [← beq_iff_eq.mp hbeq] at ha
    exact Array.mem_toList_iff.mp ha
  · intro hmem
    exact ⟨x, Array.mem_toList_iff.mpr hmem, beq_self_eq_true x⟩

/-- CR 702.23a: Evaluating `ObjectPred.sameAs .this` in `evalTriggerPred` reduces directly to
`src.id == target.id` (for both `matchCtx? = none` and `some mc`). -/
theorem evalTriggerPred_rampage_sameAs_this (g : Game) (src target : GameObject)
    (srcCtrl : PlayerId) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_rp src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_rp src.id target.id

/-- CR 603.2c / CR 702.23a: `applyBatchGrouping .perOccurrence` is the identity on any array of
trigger match payloads. -/
theorem applyBatchGrouping_perOccurrence_rp (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.23a: `matchAtomicPattern` for `rampageTrigger n` reduces directly to
`matchCombatPattern` on `.becomesBlocked (.sameAs .this)`. -/
theorem matchAtomicPattern_rampage_eq_matchCombatPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl (KeywordAbility.rampageTrigger n)
        (.becomesBlocked (.sameAs .this)) controlLostList matchCtx? =
      matchCombatPattern post batch src srcCtrl .perOccurrence
        (.becomesBlocked (.sameAs .this)) false matchCtx? := by
  unfold matchAtomicPattern
  dsimp only [KeywordAbility.rampageTrigger]
  exact applyBatchGrouping_perOccurrence_rp _

/-- Step function for a single event index in `matchCombatPattern` for `.becomesBlocked (.sameAs .this)`. -/
private def rampageBecomesBlockedHitAt (post : Game) (src : GameObject) (eIdx : Nat) (e : GameEvent) :
    Option TriggerMatchPayload :=
  match e.change with
  | .rules (.combat (.becameBlocked attackerSnap blockerIds)) =>
    if blockerIds.size ≥ 1 then
      let a := findTriggerEventObj post attackerSnap
      if src.id == a.id then
        some {
          eventIdx := eIdx, cause := some a,
          causeController := (post.controllerOf a).orElse (fun _ => attackerSnap.controller),
          groupSourceId? := some a.id }
      else none
    else none
  | _ => none

private theorem matchCombatPattern_rampage_eq_foldl (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchCombatPattern post batch src srcCtrl grouping
        (.becomesBlocked (.sameAs .this)) countIntoLk matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]?.bind (rampageBecomesBlockedHitAt post src i) with
        | some h => hits.push h
        | none => hits) #[] := by
  unfold matchCombatPattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_rp (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]?.bind (rampageBecomesBlockedHitAt post src i) with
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
      dsimp only [rampageBecomesBlockedHitAt]
      cases hch : e.change with
      | engine _ => rfl
      | rules r =>
        cases r with
        | combat c =>
          cases c with
          | becameBlocked attackerSnap blockerIds =>
            dsimp only
            by_cases hsz : blockerIds.size ≥ 1
            · simp only [hsz, ↓reduceIte,
                evalTriggerPred_rampage_sameAs_this (triggerSubject? := none) (matchCtx? := matchCtx?)]
              cases (src.id == (findTriggerEventObj post attackerSnap).id) <;> rfl
            · simp only [hsz, ↓reduceIte]
          | addedBlockers _ _ _ _ => rfl
          | _ => rfl
        | _ => rfl

/-- CR 702.23a / CR 509.1h / CR 509.3c: On a singleton `becameBlocked attackerSnap blockerIds` batch,
`matchCombatPattern` for `.becomesBlocked (.sameAs .this)` produces exactly one hit iff
`blockerIds.size ≥ 1` (triggering only once even when blocked by 2, 3, or more creatures per
CR 702.23a / CR 509.3c) and the resolved attacker `a` has `a.id = src.id`, and produces `#[]`
otherwise. -/
theorem matchCombatPattern_rampage_singleton (post : Game) (turn : Nat)
    (attackerSnap : EventObject) (blockerIds : Array ObjectId) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    let a := findTriggerEventObj post attackerSnap
    let atkCtrl? := (post.controllerOf a).orElse (fun _ => attackerSnap.controller)
    matchCombatPattern post #[GameEvent.becameBlocked turn attackerSnap blockerIds cause]
        src srcCtrl grouping (.becomesBlocked (.sameAs .this)) countIntoLk matchCtx? =
      if blockerIds.size ≥ 1 ∧ src.id == a.id then
        #[{ eventIdx := 0, cause := some a,
            causeController := atkCtrl?,
            groupSourceId? := some a.id }]
      else #[] := by
  rw [matchCombatPattern_rampage_eq_foldl]
  have hget : (#[GameEvent.becameBlocked turn attackerSnap blockerIds cause] : Array GameEvent)[0]? =
      some (GameEvent.becameBlocked turn attackerSnap blockerIds cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold rampageBecomesBlockedHitAt
  dsimp only [GameEvent.becameBlocked, GameEvent.change]
  by_cases hsz : blockerIds.size ≥ 1
  · cases hEq : (src.id == (findTriggerEventObj post attackerSnap).id) <;> simp [hsz]
  · simp [hsz]

/-- CR 702.23a / CR 509.1h / CR 509.3c: For a live blocked attacker `src` on `post`
(`findTriggerEventObj post attackerSnap = src`, `blockerIds.size ≥ 1` — whether blocked by 1
creature or multiple creatures): `matchAtomicPattern` for `rampageTrigger n` produces exactly
one hit with `cause = some src`. -/
theorem matchAtomicPattern_rampage_singleton_self (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (attackerSnap : EventObject) (blockerIds : Array ObjectId)
    (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres : findTriggerEventObj post attackerSnap = src) (hblk : blockerIds.size ≥ 1) :
    let atkCtrl? := (post.controllerOf src).orElse (fun _ => attackerSnap.controller)
    matchAtomicPattern pre post #[GameEvent.becameBlocked turn attackerSnap blockerIds cause]
        board src srcCtrl (KeywordAbility.rampageTrigger n) (.becomesBlocked (.sameAs .this))
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some src,
          causeController := atkCtrl?,
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_rampage_eq_matchCombatPattern, matchCombatPattern_rampage_singleton]
  simp [hres, hblk]

/-- CR 702.23a / CR 509.3c: Another attacker (`(findTriggerEventObj post attackerSnap).id ≠ src.id`)
becoming blocked never matches `src`'s `rampageTrigger n`. -/
theorem matchAtomicPattern_rampage_singleton_other (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (attackerSnap : EventObject) (blockerIds : Array ObjectId)
    (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hne : (findTriggerEventObj post attackerSnap).id ≠ src.id) :
    matchAtomicPattern pre post #[GameEvent.becameBlocked turn attackerSnap blockerIds cause]
        board src srcCtrl (KeywordAbility.rampageTrigger n) (.becomesBlocked (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_rampage_eq_matchCombatPattern, matchCombatPattern_rampage_singleton]
  have hbeq : (src.id == (findTriggerEventObj post attackerSnap).id) = false :=
    beq_false_of_ne (Ne.symm hne)
  simp [hbeq]

/-- Shared `minBlockers = 1` guard on `TriggerPattern.becomesBlocked (.sameAs .this)`: a
`becameBlocked` event with empty `blockerIds = #[]` yields `#[]`. (In Declare Blockers,
`Combat.declareBlockersWith` always emits non-empty `blockerIds` for each blocked attacker per
CR 509.1h.) -/
theorem matchAtomicPattern_rampage_empty_blockers (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (attackerSnap : EventObject) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchAtomicPattern pre post #[GameEvent.becameBlocked turn attackerSnap #[] cause]
        board src srcCtrl (KeywordAbility.rampageTrigger n) (.becomesBlocked (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_rampage_eq_matchCombatPattern, matchCombatPattern_rampage_singleton]
  simp

/-- CR 702.23a / CR 509.3c: Adding blockers to an already-blocked creature (`addedBlockers`)
never triggers Rampage again (`matchAtomicPattern` returns `#[]`), matching CR 509.3c ("only if
the attacking creature was an unblocked creature at that time"). -/
theorem matchAtomicPattern_rampage_addedBlockers_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (attackerSnap : EventObject) (newBlks : Array ObjectId)
    (prevCnt totCnt : Nat) (cause : EventCause) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchAtomicPattern pre post
        #[GameEvent.rules turn (.combat (.addedBlockers attackerSnap newBlks prevCnt totCnt)) cause]
        board src srcCtrl (KeywordAbility.rampageTrigger n) (.becomesBlocked (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_rampage_eq_matchCombatPattern, matchCombatPattern_rampage_eq_foldl]
  rfl

/-- CR 702.23a / CR 506.4 / CR 508.1m / CR 508.4 / CR 509.1g–h / CR 509.3c: On any singleton
batch whose event is NOT `.rules (.combat (.becameBlocked _ _))` (including `attackersDeclared`,
`blockersDeclared`, `addedBlockers`, `remainedUnblocked`, `becameAttacking`, and
`removedFromCombat`), `matchCombatPattern` on `.becomesBlocked (.sameAs .this)` returns `#[]`. -/
theorem matchCombatPattern_rampage_singleton_non_becameBlocked (post : Game)
    (e : GameEvent) (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool := false) (matchCtx? : Option TriggerMatchCtx := none)
    (hnot : ∀ eo blks, e.change ≠ .rules (.combat (.becameBlocked eo blks))) :
    matchCombatPattern post #[e] src srcCtrl grouping
        (.becomesBlocked (.sameAs .this)) countIntoLk matchCtx? = #[] := by
  rw [matchCombatPattern_rampage_eq_foldl]
  have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold rampageBecomesBlockedHitAt
  cases hch : e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | combat c =>
      cases c with
      | becameBlocked eo blks => exact absurd hch (hnot eo blks)
      | _ => rfl
    | _ => rfl

/-- CR 702.23a / CR 509.1h / CR 509.3c: Across ANY simultaneous `batch : Array GameEvent`,
`matchCombatPattern` on `.becomesBlocked (.sameAs .this)` produces exactly one hit for each
`.rules (.combat (.becameBlocked eo blks))` event in `batch` with `blks.size ≥ 1` whose resolved
attacker has `id = src.id`, and zero hits for all other events. -/
theorem matchCombatPattern_rampage_batch_size (post : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool := false) (matchCtx? : Option TriggerMatchCtx := none) :
    (matchCombatPattern post batch src srcCtrl grouping
        (.becomesBlocked (.sameAs .this)) countIntoLk matchCtx?).size =
      (batch.filter fun e =>
        match e.change with
        | .rules (.combat (.becameBlocked eo blks)) =>
          decide (blks.size ≥ 1) && (src.id == (findTriggerEventObj post eo).id)
        | _ => false).size := by
  rw [matchCombatPattern_rampage_eq_foldl]
  have hcount : ∀ (k start : Nat) (acc : Array TriggerMatchPayload),
      batch.size - start = k →
      ((List.range' start k 1).foldl (fun hits i =>
          match batch[i]?.bind (rampageBecomesBlockedHitAt post src i) with
          | some h => hits.push h
          | none => hits) acc).size =
        acc.size + ((batch.toList.drop start).filter fun e =>
          match e.change with
          | .rules (.combat (.becameBlocked eo blks)) =>
            decide (blks.size ≥ 1) && (src.id == (findTriggerEventObj post eo).id)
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
      unfold rampageBecomesBlockedHitAt
      dsimp only
      cases hch : (batch.toList[start]'hltL).change with
      | engine _ => simp
      | rules r =>
        cases r with
        | combat c =>
          cases c with
          | becameBlocked eo blks =>
            dsimp only
            by_cases hsz : blks.size ≥ 1
            · by_cases hb : (src.id == (findTriggerEventObj post eo).id) = true
              · simp only [hsz, hb, decide_true, Bool.true_and, ↓reduceIte, Array.size_push,
                  List.length_cons]
                omega
              · simp only [hsz, hb, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
            · simp only [hsz, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          | _ => simp
        | _ => simp
  have h0 := hcount batch.size 0 #[] (Nat.sub_zero batch.size)
  simp only [Array.size_empty, Nat.zero_add, List.drop_zero] at h0
  rw [h0, ← Array.length_toList, Array.toList_filter]

/-! ### 6. CR 702.23a,c / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.3a / CR 509.1g–h / CR 509.3c / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d — Zone Scope, Unconditional Firing, Doubling, Departed Players & Combat Reducers -/

/-- CR 113.6 / CR 702.23a: `rampageTrigger n` is active exclusively on the battlefield. -/
theorem rampageTrigger_activeZones_contains_iff (n : Nat) (zk : ZoneKind) :
    (KeywordAbility.rampageTrigger n).activeZones.contains zk = true ↔ zk = .battlefield := by
  change (#[ZoneKind.battlefield]).contains zk = true ↔ zk = .battlefield
  cases zk <;> (simp [Array.contains]; rfl)

/-- CR 702.23a / CR 603.4: `rampageTrigger n` has no intervening-`"if"` condition, no outer `when`
conditions, and no optional-once-each-turn guard, so `triggerConditionHolds` is unconditionally
`true` (both on triggering and on resolution). -/
theorem triggerConditionHolds_rampage (g : Game) (controller : PlayerId) (n : Nat)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller (KeywordAbility.rampageTrigger n) cause source causeController = true := by
  unfold triggerConditionHolds
  simp [KeywordAbility.rampageTrigger, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.26b: A non-battlefield (or phased-out) non-emblem permanent receives `0`
extra trigger copies from `Game.extraTriggerCopies`. -/
theorem extraTriggerCopies_nonBattlefield_nonEmblem_rp (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 := by
  unfold extraTriggerCopies
  simp [hnotBf, hnotEmb]

private theorem activeEffects_extraTrigger_zero_rp (g : Game) (source : GameObject)
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.activeEffects.foldl (fun acc x =>
      match x.2 with
      | .gameRule (.extraTrigger oid ex) d =>
        if oid == source.id && g.durationActive d then acc + ex else acc
      | _ => acc) 0 = 0 := by
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List (EffectId × ContinuousEffect)),
      (∀ p ∈ xs, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) →
      xs.foldl (fun acc x =>
        match x.2 with
        | .gameRule (.extraTrigger oid ex) d =>
          if oid == source.id && g.durationActive d then acc + ex else acc
        | _ => acc) 0 = 0 by
    exact this g.activeEffects.toList (fun p hp => hnoEff p (Array.mem_toList_iff.mp hp))
  intro xs hxs
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    have hp := hxs p List.mem_cons_self
    have hstep :
        (match p.2 with
         | .gameRule (.extraTrigger oid ex) d =>
           if oid == source.id && g.durationActive d then 0 + ex else 0
         | _ => 0) = 0 := by
      cases h2 : p.2 with
      | gameRule r d =>
        cases r with
        | extraTrigger oid ex => exact absurd h2 (hp oid ex d)
        | _ => rfl
      | _ => rfl
    rw [hstep]
    exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))

/-- CR 508.3a / CR 509.3c / CR 603.2d / CR 702.23a: An attack-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount thisCombatOnly)) incEmb)`)
contributes `0` extra trigger copies when the triggering event is `GameEvent.becameBlocked`—
because Rampage is a Declare Blockers trigger, NOT an attack trigger. -/
theorem extraTriggerCopies_rampage_attackDoubler_zero (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (eo : EventObject) (blockers : Array ObjectId)
    (cause : Option EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (minCount : Nat) (thisCombatOnly : Bool) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.attackedWith pred minCount thisCombatOnly)) incEmb))])
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.becameBlocked turn eo blockers cause))
      (matchedPat? := some (.becomesBlocked (.sameAs .this))) = 0 := by
  unfold extraTriggerCopies
  simp only [hsrcBf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hperms,
    GameEvent.becameBlocked]
  have h2 := activeEffects_extraTrigger_zero_rp g source hnoEff
  have hadd0 : ∀ (a b : Nat), a = 0 → b = 0 → a + b = 0 := by intro a b ha hb; omega
  refine hadd0 _ _ ?_ h2
  simp only [← Array.foldl_toList]
  simp [hstat, RuleModification.flatten, GameEvent.change]

/-- CR 603.2d / CR 702.23a: An event-agnostic permanent trigger doubler static
(`.trigger (.extraTrigger sc extra none incEmb)`) whose scope matches battlefield permanent `source`
adds at least `extra` extra trigger copies on `GameEvent.becameBlocked`. -/
theorem extraTriggerCopies_rampage_unfilteredDoubler_adds (g : Game)
    (controller : PlayerId) (source doubler : GameObject)
    (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (sc : ObjectFilter) (extra : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra none incEmb))])
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥ extra := by
  unfold extraTriggerCopies
  simp only [hsrcBf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnotEmb, hperms]
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  simp only [← Array.foldl_toList]
  simp [hstat, RuleModification.flatten, hscope]

/-- CR 603.2d / CR 702.23a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies to `g.extraTriggerCopies`
for a battlefield permanent `source`. -/
theorem extraTriggerCopies_rampage_activeEffect_adds (g : Game)
    (controller : PlayerId) (source : GameObject)
    (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥ extra := by
  unfold extraTriggerCopies
  simp only [hsrcBf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hge :
      g.activeEffects.foldl (fun acc (_, eff) =>
        match eff with
        | .gameRule (.extraTrigger oid ex) d' =>
          if oid == source.id && g.durationActive d' then acc + ex else acc
        | _ => acc) 0 ≥ extra := by
    rw [← Array.foldl_toList]
    have hmem : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈
        g.activeEffects.toList := Array.mem_toList_iff.mpr heff
    have hmono : ∀ (xs : List (EffectId × ContinuousEffect)) (acc : Nat),
        xs.foldl (fun a (_, eff) =>
          match eff with
          | .gameRule (.extraTrigger oid ex) d' =>
            if oid == source.id && g.durationActive d' then a + ex else a
          | _ => a) acc ≥ acc := by
      intro xs
      induction xs with
      | nil => intro acc; exact Nat.le_refl _
      | cons p rest ih =>
        intro acc
        simp only [List.foldl_cons]
        have hstep :
            (match p.2 with
             | .gameRule (.extraTrigger oid ex) d' =>
               if oid == source.id && g.durationActive d' then acc + ex else acc
             | _ => acc) ≥ acc := by
          cases p.2 with
          | gameRule r d' =>
            cases r with
            | extraTrigger oid ex =>
              by_cases hc : (oid == source.id && g.durationActive d') = true
              · simp [hc]
              · simp [hc]
            | _ => exact Nat.le_refl _
          | _ => exact Nat.le_refl _
        exact Nat.le_trans hstep (ih _)
    suffices haux : ∀ (xs : List (EffectId × ContinuousEffect)) (acc : Nat),
        (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ xs →
        xs.foldl (fun a (_, eff) =>
          match eff with
          | .gameRule (.extraTrigger oid ex) d' =>
            if oid == source.id && g.durationActive d' then a + ex else a
          | _ => a) acc ≥ acc + extra by
      have h0 := haux g.activeEffects.toList 0 hmem
      rw [Nat.zero_add] at h0
      exact h0
    intro xs
    induction xs with
    | nil => intro _ h; cases h
    | cons p rest ih =>
      intro acc hy
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hy with rfl | hrest
      · simp only [beq_self_eq_true, hdur, Bool.and_self, ↓reduceIte]
        exact hmono rest (acc + extra)
      · let acc' : Nat :=
          match p.2 with
          | .gameRule (.extraTrigger oid ex) d' =>
            if oid == source.id && g.durationActive d' then acc + ex else acc
          | _ => acc
        have hstep : acc' ≥ acc := by
          dsimp only [acc']
          cases p.2 with
          | gameRule r d' =>
            cases r with
            | extraTrigger oid ex =>
              by_cases hc : (oid == source.id && g.durationActive d') = true
              · simp [hc]
              · simp [hc]
            | _ => exact Nat.le_refl _
          | _ => exact Nat.le_refl _
        have hrec := ih acc' hrest
        exact Nat.le_trans (Nat.add_le_add_right hstep extra) hrec
  exact Nat.le_trans hge (Nat.le_add_left _ _)

/-- CR 800.4d / CR 702.23a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when
all candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop_rp (g : Game) (wts : Array WaitingTrigger)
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
theorem mem_battlefield_iff_rp (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 110.1 / CR 702.26b: Phased-out permanents are excluded from `g.battlefield`. -/
theorem not_mem_battlefield_of_phasedOut_rp (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_rp]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

/-- CR 509.1g / CR 702.23a: Applying a singleton `CombatEvent.blockersDeclared p #[(blocker, attackerId)]`
to a blocker found at index `i` in `g.objects` records `attackerId` in `status.blocking` (without
duplicating an already-present `attackerId`). -/
theorem applyCombatEvent_blockersDeclared_singleton_records_blocking_rp (g : Game) (p : PlayerId)
    (blocker : EventObject) (attackerId : ObjectId) (i : Nat)
    (hfind : blocker.id.bind g.findObjectIdx? = some i) :
    let g' := g.applyCombatEvent (.blockersDeclared p #[(blocker, attackerId)])
    ∃ hi' : i < g'.objects.size,
      attackerId ∈ (g'.objects[i]'hi').status.blocking := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt blocker.id i hfind
  have hstep :
      g.applyCombatEvent (.blockersDeclared p #[(blocker, attackerId)]) =
        g.setObjectAt i
          { g.objects[i]'hi with status :=
            { (g.objects[i]'hi).status with
              blocking :=
                if (g.objects[i]'hi).status.blocking.contains attackerId then
                  (g.objects[i]'hi).status.blocking
                else (g.objects[i]'hi).status.blocking.push attackerId } }
          hi rfl rfl := by
    unfold applyCombatEvent
    dsimp only
    rw [← Array.foldl_toList]
    have hlist : (#[(blocker, attackerId)] : Array (EventObject × ObjectId)).toList =
        [(blocker, attackerId)] := rfl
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
        { (g.objects[i]'hi).status with
          blocking :=
            if (g.objects[i]'hi).status.blocking.contains attackerId then
              (g.objects[i]'hi).status.blocking
            else (g.objects[i]'hi).status.blocking.push attackerId } }
      hi rfl rfl).objects.size := by
    simp [Game.setObjectAt, hi]
  refine ⟨hi', ?_⟩
  simp only [Game.setObjectAt, Array.getElem_set_self]
  by_cases hcont : (g.objects[i]'hi).status.blocking.contains attackerId = true
  · simp only [hcont, ↓reduceIte]
    exact (array_contains_objId_iff_rp _ attackerId).mp hcont
  · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
    exact Array.mem_push_self

/-- CR 509.1h / CR 702.23a: Applying `CombatEvent.becameBlocked` to an attacker found at index `i`
in `g.objects` sets its `status.blocked` to `true`. -/
theorem applyCombatEvent_becameBlocked_sets_blocked_rp (g : Game) (eo : EventObject)
    (blockers : Array ObjectId) (i : Nat) (hfind : eo.id.bind g.findObjectIdx? = some i) :
    let g' := g.applyCombatEvent (.becameBlocked eo blockers)
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.blocked = true := by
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
    refine ⟨hi', ?_⟩
    simp [Game.setObjectAt]
  next h' =>
    exact absurd (h'.symm.trans hfind) (by simp)

/-- CR 509.1h: `applyCombatEvent` on `.remainedUnblocked` leaves the `Game` state unchanged. -/
theorem applyCombatEvent_remainedUnblocked_rp (g : Game) (eo : EventObject) :
    g.applyCombatEvent (.remainedUnblocked eo) = g := rfl

/-- CR 506.4: Applying `CombatEvent.removedFromCombat` to an object at index `i` in `g.objects`
clears `attackingTarget = none`, `blocking = #[]`, and `blocked = false`. -/
theorem applyCombatEvent_removedFromCombat_clears_combat_rp (g : Game) (eo : EventObject)
    (i : Nat) (hfind : eo.id.bind g.findObjectIdx? = some i) :
    let g' := g.applyCombatEvent (.removedFromCombat eo)
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.attackingTarget = none ∧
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
    refine ⟨hi', ?_, ?_, ?_⟩
    · simp [Game.setObjectAt]
    · simp [Game.setObjectAt]
    · simp [Game.setObjectAt]
  next h' =>
    exact absurd (h'.symm.trans hfind) (by simp)

/-! ### 7. CR 702.23a–b / CR 110.1 / CR 506.4 / CR 509.1g / CR 702.26b — Resolution-Time Blocker-Beyond-First Bonus Calculation -/

/-- Phased-in battlefield creatures currently blocking `atkId` (counted at resolution time for
CR 702.23a–b Rampage). -/
def rampageBlockingCreatures (g : Game) (atkId : ObjectId) : Array GameObject :=
  g.battlefield.filter fun o => (g.types o).contains .creature && o.status.blocking.contains atkId

/-- CR 702.23a / CR 110.1 / CR 509.1g / CR 702.26b: An object belongs to
`g.rampageBlockingCreatures atkId` iff it is a phased-in battlefield permanent (`o ∈ g.battlefield`,
excluding non-battlefield zones and phased-out permanents), currently a creature
(`g.isCreature o = true`), and currently blocking `atkId` (`atkId ∈ o.status.blocking`). -/
theorem mem_rampageBlockingCreatures_iff (g : Game) (atkId : ObjectId) (o : GameObject) :
    o ∈ g.rampageBlockingCreatures atkId ↔
      o ∈ g.battlefield ∧ g.isCreature o = true ∧ atkId ∈ o.status.blocking := by
  unfold rampageBlockingCreatures
  rw [Array.mem_filter, Bool.and_eq_true, array_contains_objId_iff_rp]
  rfl

/-- CR 702.23a / CR 702.26b: Phased-out permanents never count as blockers for Rampage. -/
theorem not_mem_rampageBlockingCreatures_of_phasedOut (g : Game) (atkId : ObjectId) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.rampageBlockingCreatures atkId := by
  rw [mem_rampageBlockingCreatures_iff]
  intro h
  exact not_mem_battlefield_of_phasedOut_rp g o hph h.1

/-- CR 702.23a: Noncreature permanents never count as blockers for Rampage (`"for each creature
blocking it beyond the first"`). -/
theorem not_mem_rampageBlockingCreatures_of_not_creature (g : Game) (atkId : ObjectId) (o : GameObject)
    (hnc : g.isCreature o = false) :
    o ∉ g.rampageBlockingCreatures atkId := by
  rw [mem_rampageBlockingCreatures_iff]
  intro h
  rw [hnc] at h
  exact Bool.noConfusion h.2.1

/-- CR 702.23a: Pure integer identity unifying Rampage's clamped `max(0, k - 1)` arithmetic with
natural saturating subtraction `k - 1`: `Int.ofNat n * max 0 (Int.ofNat k - 1) = Int.ofNat (n * (k - 1))`. -/
theorem int_rampage_formula_eq_nat (n k : Nat) :
    Int.ofNat n * Max.max (0 : Int) (Int.ofNat k - 1) = Int.ofNat (n * (k - 1)) := by
  cases k with
  | zero =>
    have hmax : Max.max (0 : Int) (Int.ofNat 0 - 1) = 0 := by decide
    rw [hmax, Int.mul_zero]
    rfl
  | succ m =>
    have hsub : (Int.ofNat (m + 1) - 1 : Int) = Int.ofNat m := by
      simp only [Int.ofNat_eq_natCast]
      omega
    have hmax : Max.max (0 : Int) (Int.ofNat m) = Int.ofNat m :=
      Int.max_eq_right (Int.natCast_nonneg m)
    rw [hsub, hmax]
    simp

/-- CR 702.23a: `Rampage 0` unconditionally evaluates `rampageBonus 0` to `0`. -/
theorem evalValue_rampageBonus_zero (g : Game) (env : EvalEnv) :
    EvalExpr.evalValue g env (KeywordAbility.rampageBonus 0) = 0 :=
  EvalExpr.evalValueWith_rampage_bonus_zero EvalExpr.fullOps g env

/-- CR 702.23a–b: `rampageBonus n` unconditionally evaluates to a non-negative integer (`≥ 0`),
never yielding a negative P/T modifier even when zero blockers remain at resolution. -/
theorem evalValue_rampageBonus_nonneg (g : Game) (env : EvalEnv) (n : Nat) :
    0 ≤ EvalExpr.evalValue g env (KeywordAbility.rampageBonus n) :=
  EvalExpr.evalValueWith_rampage_bonus_nonneg EvalExpr.fullOps g env n

/-- CR 702.23a–b / CR 110.1 / CR 509.1g / CR 702.26b: When the Rampage source `src` is live and
attacking on the battlefield, `EvalExpr.evalValue g (interpEnv g ctx) (rampageBonus n)` evaluates
to exact `Int.ofNat (n * ((g.rampageBlockingCreatures src.id).size - 1))`. -/
theorem evalValue_rampageBonus_live_attacking (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (src : GameObject) (n : Nat)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true) :
    EvalExpr.evalValue g (interpEnv g ctx) (KeywordAbility.rampageBonus n) =
      Int.ofNat (n * ((g.rampageBlockingCreatures src.id).size - 1)) := by
  unfold EvalExpr.evalValue KeywordAbility.rampageBonus KeywordAbility.rampageBeyondFirst
    KeywordAbility.rampageBlockersCount
  rw [EvalExpr.evalValueWith_rampage_bonus_live_attacking EvalExpr.fullOps g (interpEnv g ctx)
    sid src n (by simp [interpEnv, EvalEnv.ofInterpCtx])
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki]) (fun _ => rfl) rfl
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid]) hlive hbf hatk]
  exact int_rampage_formula_eq_nat n (g.rampageBlockingCreatures src.id).size

/-- CR 702.23a–b: When `0` or `1` creature is blocking a live attacking creature `src` at
resolution time (`(g.rampageBlockingCreatures src.id).size ≤ 1`), the Rampage `N` bonus is `0`
(`+0/+0` beyond the first, never negative). -/
theorem evalValue_rampageBonus_live_le_one_blocker (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (src : GameObject) (n : Nat)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hle : (g.rampageBlockingCreatures src.id).size ≤ 1) :
    EvalExpr.evalValue g (interpEnv g ctx) (KeywordAbility.rampageBonus n) = 0 := by
  rw [evalValue_rampageBonus_live_attacking g ctx sid src n hlki hsid hlive hbf hatk]
  have hsub : (g.rampageBlockingCreatures src.id).size - 1 = 0 := by omega
  rw [hsub, Nat.mul_zero]
  rfl

/-- CR 702.23a–b: When `k + 1` creatures are blocking a live attacking creature `src` at
resolution time (e.g., `2` blockers gives `+N/+N`, `3` blockers gives `+2N/+2N`, `4` blockers gives
`+3N/+3N`), the Rampage `N` bonus is exact `Int.ofNat (n * k)`. -/
theorem evalValue_rampageBonus_live_succ_blockers (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (src : GameObject) (n k : Nat)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hcnt : (g.rampageBlockingCreatures src.id).size = k + 1) :
    EvalExpr.evalValue g (interpEnv g ctx) (KeywordAbility.rampageBonus n) = Int.ofNat (n * k) := by
  rw [evalValue_rampageBonus_live_attacking g ctx sid src n hlki hsid hlive hbf hatk, hcnt,
    Nat.add_sub_cancel]

/-- CR 702.23a: When exactly `2` creatures block `src` at resolution time, `Rampage N` gives
exact `+N/+N` (`Int.ofNat n`). -/
theorem evalValue_rampageBonus_live_two_blockers (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (src : GameObject) (n : Nat)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hcnt : (g.rampageBlockingCreatures src.id).size = 2) :
    EvalExpr.evalValue g (interpEnv g ctx) (KeywordAbility.rampageBonus n) = Int.ofNat n := by
  simpa using evalValue_rampageBonus_live_succ_blockers g ctx sid src n 1 hlki hsid hlive hbf hatk hcnt

/-- CR 702.23a: Bonus-formula monotonicity — having more blocking creatures weakly increases the
Rampage `N` bonus (`k₁ ≤ k₂ → Int.ofNat (n * (k₁ - 1)) ≤ Int.ofNat (n * (k₂ - 1))`). -/
theorem rampageBonus_preResolution_mono (n k₁ k₂ : Nat) (hle : k₁ ≤ k₂) :
    Int.ofNat (n * (k₁ - 1)) ≤ Int.ofNat (n * (k₂ - 1)) :=
  Int.ofNat_le.mpr (Nat.mul_le_mul_left n (Nat.sub_le_sub_right hle 1))

/-- CR 702.23a: Per-blocker bonus increment — each additional blocking creature beyond the first
(`1 ≤ k`) increases the Rampage `N` bonus by exact `Int.ofNat n`. -/
theorem rampageBonus_preResolution_delta (n k : Nat) (hk : 1 ≤ k) :
    Int.ofNat (n * ((k + 1) - 1)) = Int.ofNat (n * (k - 1)) + Int.ofNat n := by
  have h1 : (k + 1) - 1 = (k - 1) + 1 := by omega
  rw [h1, Nat.mul_succ]
  rfl

/-- CR 702.23a–b / CR 506.4 / CR 509.1g: When `src` was removed from combat while staying on the
battlefield (`src.status.attacking = false`, `src.lkiLayer6 = none`), no creature counts as
blocking `src` even if blockers still retain `src.id` in `status.blocking`, so the Rampage `N`
bonus evaluates to `0` (`+0/+0`). -/
theorem evalValue_rampageBonus_not_attacking (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (src : GameObject) (n : Nat)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hnotAtk : src.status.attacking = false) (hnoLki : src.lkiLayer6 = none) :
    EvalExpr.evalValue g (interpEnv g ctx) (KeywordAbility.rampageBonus n) = 0 := by
  unfold EvalExpr.evalValue KeywordAbility.rampageBonus KeywordAbility.rampageBeyondFirst
    KeywordAbility.rampageBlockersCount
  exact EvalExpr.evalValueWith_rampage_bonus_not_attacking EvalExpr.fullOps g (interpEnv g ctx)
    sid src n (by simp [interpEnv, EvalEnv.ofInterpCtx])
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki]) (fun _ => rfl) rfl
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid]) hlive hnotAtk hnoLki

/-- CR 702.23a–b / CR 702.26b / CR 400.7: When `src` is not phased in on the battlefield
(`src.isOnBattlefield = false`, `src.isLkiSnapshot = false`), the Rampage `N` bonus evaluates to
`0`. -/
theorem evalValue_rampageBonus_not_on_battlefield (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (src : GameObject) (n : Nat)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hnotBf : src.isOnBattlefield = false) (hnotLki : src.isLkiSnapshot = false) :
    EvalExpr.evalValue g (interpEnv g ctx) (KeywordAbility.rampageBonus n) = 0 := by
  unfold EvalExpr.evalValue KeywordAbility.rampageBonus KeywordAbility.rampageBeyondFirst
    KeywordAbility.rampageBlockersCount
  exact EvalExpr.evalValueWith_rampage_bonus_not_on_battlefield EvalExpr.fullOps g (interpEnv g ctx)
    sid src n (by simp [interpEnv, EvalEnv.ofInterpCtx])
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki]) (fun _ => rfl) rfl
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid]) hlive hnotBf hnotLki

/-! ### 8. CR 702.23a–c / CR 113.7a / CR 400.7 / CR 514.2 / CR 611.2a,c–d / CR 613.4c–d / CR 700.7 / CR 702.26b — Resolution, Lock-In, Layer 7c–7d & Cleanup Expiry -/

/-- CR 702.23a / CR 611.2a: Evaluating `DurationExpr.untilEndOfTurn` always produces
`some .untilEndOfTurn`. -/
theorem evalDuration_untilEndOfTurn_rp (g : Game) (env : EvalEnv) :
    EvalExpr.evalDuration g env .untilEndOfTurn = some .untilEndOfTurn := rfl

/-- CR 702.23a–b / CR 611.2c–d / CR 613.4c: `ContinuousEffectSpec.pump oid (Int.ofNat delta) (Int.ofNat delta)`
is the exact object-locked `.layered (.objects #[oid]) (.ptModify (Int.ofNat delta) (Int.ofNat delta)) .untilEndOfTurn`
continuous effect holding a frozen numeric P/T delta. -/
theorem pump_rampage_spec (oid : ObjectId) (delta : Nat) :
    ContinuousEffectSpec.pump oid (Int.ofNat delta) (Int.ofNat delta) =
      .layered (.objects #[oid]) (.ptModify (Int.ofNat delta) (Int.ofNat delta)) .untilEndOfTurn := rfl

/-- CR 702.23a / CR 113.7a: When `env.lkiObjects = #[]`, `env.lookBackState? = none`,
`env.sourceId = some sid`, and `g.findLiveSourceObject? sid = some src`, resolving `.this` via
`resolveLiveObjects` yields `#[src]`. -/
theorem resolveLiveObjects_this_live_rp (g : Game) (env : EvalEnv) (sid : ObjectId)
    (src : GameObject)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src) :
    resolveLiveObjects g env .this = #[src] := by
  unfold resolveLiveObjects EvalExpr.evalObjects EvalExpr.evalObjectsWith
  change (EvalExpr.resolveRefViewsWith EvalExpr.fullOps g env .this).filterMap ObjectView.live? = #[src]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps EvalExpr.resolveObjectView? EvalExpr.boardState
  simp [hlki, hlb, hsid, hlive, ObjectView.live?]

/-- CR 400.7 / CR 702.23a: When `env.lkiObjects = #[]`, `env.lookBackState? = none`,
`env.sourceId = some sid`, and `g.findLiveSourceObject? sid = none` (the creature has left the
battlefield so only LKI exists), `resolveLiveObjects g env .this = #[]`. -/
theorem resolveLiveObjects_this_departed_rp (g : Game) (env : EvalEnv) (sid : ObjectId)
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

/-- CR 702.23a: The instruction body of `rampageTrigger n` is
`.installEffect (.applyContinuous .untilEndOfTurn .this (.modifyPT (rampageBonus n) (rampageBonus n)))`. -/
theorem rampageTrigger_body_eq (n : Nat) :
    (KeywordAbility.rampageTrigger n).effect.body =
      .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT (KeywordAbility.rampageBonus n) (KeywordAbility.rampageBonus n))) := rfl

private theorem rampageBonus_ne_const_two (n : Nat) :
    KeywordAbility.rampageBonus n ≠ .const 2 := by
  intro h
  cases h

/-- CR 702.23a–b / CR 113.7a / CR 611.2a,c–d / CR 700.7: Resolving `rampageTrigger n`'s
`InstallEffectOp` when the source creature `src` is live on the battlefield
(`src.isOnBattlefield = true`, with no trigger-LKI override for `sid`) evaluates `rampageBonus n`
once on resolution inside a single batch, executes `pumpPermanent cur val val` (locking the
computed `val` into `ContinuousEffectSpec.pump cur.id val val`), and returns `succeeded = true`—
with NO check that `src` still has Rampage, any abilities, or creature type (CR 113.7a / 700.7). -/
theorem execInstallEffect_rampage_live (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (src : GameObject) (n : Nat)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this
          (.modifyPT (KeywordAbility.rampageBonus n) (KeywordAbility.rampageBonus n))) =
      (g.withBatch (some (interpCause g ctx)) (fun g' =>
        match g'.findObject? src.id with
        | some cur =>
          if cur.isOnBattlefield then
            let val := EvalExpr.evalValue g' (interpEnv g ctx) (KeywordAbility.rampageBonus n)
            g'.pumpPermanent cur val val
          else g'
        | none => g'),
       some { objects := #[src.id], movedCount := 1, succeeded := true }) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvSid : (interpEnv g ctx).sourceId = some sid := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsid]
  have hres : resolveLiveObjects g (interpEnv g ctx) .this = #[src] :=
    resolveLiveObjects_this_live_rp g (interpEnv g ctx) sid src hEnvLki hEnvLb hEnvSid hlive
  have hfilt : (#[src] : Array GameObject).filter (·.isOnBattlefield) = #[src] := by
    simp [hbf]
  rw [execInstallEffect_applyContinuous_modifyPT_untilEndOfTurn_this_expr g ctx
    (KeywordAbility.rampageBonus n) (KeywordAbility.rampageBonus n)
    (Or.inl (rampageBonus_ne_const_two n))]
  dsimp only
  rw [hres, hfilt]
  have hemp : (#[src] : Array GameObject).isEmpty = false := rfl
  have hsz : (#[src] : Array GameObject).size = 1 := rfl
  have hmap : (#[src] : Array GameObject).map (·.id) = #[src.id] := by simp
  have hgt : ¬ (1 > 1) := by decide
  rw [hemp, hsz, hmap]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, hgt]
  have hfn :
      (fun g' : Game =>
        Array.foldl (fun g' o =>
          match g'.findObject? o.id with
          | some cur =>
            if cur.isOnBattlefield = true then
              g'.pumpPermanent cur
                (EvalExpr.evalValueWith { EvalExpr.fullOps with candidateView? := some (.live cur) }
                  g' (interpEnv g ctx) (KeywordAbility.rampageBonus n))
                (EvalExpr.evalValueWith { EvalExpr.fullOps with candidateView? := some (.live cur) }
                  g' (interpEnv g ctx) (KeywordAbility.rampageBonus n))
            else g'
          | none => g') g' #[src] 0 1) =
      (fun g' : Game =>
        match g'.findObject? src.id with
        | some cur =>
          if cur.isOnBattlefield = true then
            g'.pumpPermanent cur
              (EvalExpr.evalValue g' (interpEnv g ctx) (KeywordAbility.rampageBonus n))
              (EvalExpr.evalValue g' (interpEnv g ctx) (KeywordAbility.rampageBonus n))
          else g'
        | none => g') := by
    funext g'
    change (match g'.findObject? src.id with
      | some cur =>
        if cur.isOnBattlefield = true then
          g'.pumpPermanent cur
            (EvalExpr.evalValueWith { EvalExpr.fullOps with candidateView? := some (.live cur) }
              g' (interpEnv g ctx) (KeywordAbility.rampageBonus n))
            (EvalExpr.evalValueWith { EvalExpr.fullOps with candidateView? := some (.live cur) }
              g' (interpEnv g ctx) (KeywordAbility.rampageBonus n))
        else g'
      | none => g') = _
    cases hfind : g'.findObject? src.id with
    | none => rfl
    | some cur =>
      by_cases hcur : cur.isOnBattlefield = true
      · simp only [hcur, ↓reduceIte]
        have hcv :
            EvalExpr.evalValueWith { EvalExpr.fullOps with candidateView? := some (.live cur) } g'
                (interpEnv g ctx) (KeywordAbility.rampageBonus n) =
              EvalExpr.evalValue g' (interpEnv g ctx) (KeywordAbility.rampageBonus n) := by
          unfold EvalExpr.evalValue KeywordAbility.rampageBonus KeywordAbility.rampageBeyondFirst
            KeywordAbility.rampageBlockersCount
          exact EvalExpr.evalValueWith_rampage_bonus_candidateView EvalExpr.fullOps (some (.live cur)) g'
            (interpEnv g ctx) n hEnvLb hEnvLki (fun _ => rfl)
        rw [hcv]
      · simp only [hcur, Bool.false_eq_true, ↓reduceIte]
  exact congrArg (fun f => (g.withBatch (some (interpCause g ctx)) f,
    (some { objects := #[src.id], movedCount := 1, succeeded := true } : Option StepOutcome))) hfn

/-- CR 400.7 / CR 702.23a: Resolving `rampageTrigger n`'s `InstallEffectOp` when the source
creature has left the battlefield (`g.findLiveSourceObject? sid = none`) installs NO continuous
effect (`activeEffects` unchanged) and logs `"The source is no longer in play"`. -/
theorem execInstallEffect_rampage_departed (g : Game) (ctx : InterpCtx) (sid : ObjectId) (n : Nat)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hnone : g.findLiveSourceObject? sid = none) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this
          (.modifyPT (KeywordAbility.rampageBonus n) (KeywordAbility.rampageBonus n))) =
      (g.logMsg "The source is no longer in play", none) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvSid : (interpEnv g ctx).sourceId = some sid := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsid]
  have hres : resolveLiveObjects g (interpEnv g ctx) .this = #[] :=
    resolveLiveObjects_this_departed_rp g (interpEnv g ctx) sid hEnvLki hEnvLb hEnvSid hnone
  rw [execInstallEffect_applyContinuous_modifyPT_untilEndOfTurn_this_expr g ctx
    (KeywordAbility.rampageBonus n) (KeywordAbility.rampageBonus n)
    (Or.inl (rampageBonus_ne_const_two n))]
  simp [hres]

/-- CR 400.7 / CR 702.26b / CR 702.23a: Resolving `rampageTrigger n`'s `InstallEffectOp` when the
source creature is no longer phased in on the battlefield (`src.isOnBattlefield = false`, covering
both non-battlefield zones per CR 400.7 and phased-out permanents per CR 702.26b) installs NO
continuous effect and logs `"The source is no longer in play"`. -/
theorem execInstallEffect_rampage_not_on_battlefield (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (src : GameObject) (n : Nat)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hnotBf : src.isOnBattlefield = false) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this
          (.modifyPT (KeywordAbility.rampageBonus n) (KeywordAbility.rampageBonus n))) =
      (g.logMsg "The source is no longer in play", none) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvSid : (interpEnv g ctx).sourceId = some sid := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsid]
  have hres : resolveLiveObjects g (interpEnv g ctx) .this = #[src] :=
    resolveLiveObjects_this_live_rp g (interpEnv g ctx) sid src hEnvLki hEnvLb hEnvSid hlive
  rw [execInstallEffect_applyContinuous_modifyPT_untilEndOfTurn_this_expr g ctx
    (KeywordAbility.rampageBonus n) (KeywordAbility.rampageBonus n)
    (Or.inl (rampageBonus_ne_const_two n))]
  simp [hres, hnotBf]

/-- CR 702.23a–b / CR 611.2a,d / CR 613.4c: `Game.pumpPermanent o (Int.ofNat delta) (Int.ofNat delta)`
(with default `trample := false`) creates `ContinuousEffectSpec.pump o.id (Int.ofNat delta) (Int.ofNat delta)`
with the concrete resolution-time bonus locked in and logs the `+delta/+delta until end of turn` message. -/
theorem pumpPermanent_rampage_eq (g : Game) (o : GameObject) (delta : Nat) :
    g.pumpPermanent o (Int.ofNat delta) (Int.ofNat delta) =
      let g1 := g.createEffect (.pump o.id (Int.ofNat delta) (Int.ofNat delta))
      g1.logMsg s!"{g1.name o} gets {signedStat (Int.ofNat delta)}/{signedStat (Int.ofNat delta)} until end of turn" := by
  unfold pumpPermanent
  simp [toString]

/-- CR 702.23a–b / CR 611.2a: Applying `ContinuousEffectEvent.created eid (.pump oid (Int.ofNat delta) (Int.ofNat delta))`
pushes `(eid, .pump oid (Int.ofNat delta) (Int.ofNat delta))` onto `g.activeEffects`. -/
theorem applyContinuousEffectEvent_created_rampagePump (g : Game) (eid : EffectId)
    (oid : ObjectId) (delta : Nat) :
    (g.applyContinuousEffectEvent (.created eid (.pump oid (Int.ofNat delta) (Int.ofNat delta)))).activeEffects =
      g.activeEffects.push (eid, .pump oid (Int.ofNat delta) (Int.ofNat delta)) := rfl

/-- CR 611.2c / CR 702.23a: An `.objects #[oid]` continuous effect scope matches `o` iff
`oid == o.id` (completely independent of controller, creature type, keywords, or blockers). -/
theorem scopeMatches_objects_singleton_rp (g : Game) (oid : ObjectId) (o : GameObject)
    (eid? : Option EffectId := none) (dur? : Option EffectDuration := none) :
    g.scopeMatches (.objects #[oid]) o eid? dur? = (oid == o.id) := by
  unfold scopeMatches
  exact array_singleton_contains_objId_rp oid o.id

/-- CR 611.2a / CR 702.23a: `EffectDuration.untilEndOfTurn` is always active while present in
`g.activeEffects`. -/
theorem durationActive_untilEndOfTurn_rp (g : Game) :
    g.durationActive .untilEndOfTurn = true := rfl

private def layerSummaryStepRp (ls : LayerSummary) (s : ContinuousEffectSpec) : LayerSummary :=
  match s with
  | .layered sc eff _ =>
    match eff with
    | .copy _ => { ls with hasCopy := true }
    | .control _ => { ls with hasControl := true }
    | .text _ => { ls with hasText := true }
    | .setName _ => { ls with hasSetName := true }
    | .types mode _ subs _ _ remSubs _ _ _ =>
      let isBasicSet :=
        mode == .set &&
          let landSubs := subs.filter (fun sub => sub.kind == .land && !remSubs.contains sub)
          !landSubs.isEmpty && landSubs.all CardSubtype.isBasicLandType
      { ls with hasType := true, hasBasicLandSet := ls.hasBasicLandSet || isBasicSet }
    | .colors .. => { ls with hasColor := true }
    | .abilities add rem =>
      let hasGrantStat := !add.staticAbilities.isEmpty
      let isRemAll := rem == .all
      let hasStat := isRemAll || hasGrantStat
      let hasBasic := add.staticAbilities.any (staticIsBasicLandSet 3)
      let isCw := match sc with | .creaturesWithout _ => true | _ => false
      { ls with
        hasAbilities := true
        hasAbilityRemovalAll := ls.hasAbilityRemovalAll || isRemAll
        hasStaticAbilities := ls.hasStaticAbilities || hasStat
        hasGrantedStaticAbilities := ls.hasGrantedStaticAbilities || hasGrantStat
        hasCwAbilities := ls.hasCwAbilities || isCw
        hasIronFist := ls.hasIronFist || add.ironFistTapGrants > 0
        hasBasicLandSet := ls.hasBasicLandSet || hasBasic }
    | .ptSet .. | .powerSet _ | .toughnessSet _ | .ptCda .cardsInHandPower =>
      { ls with hasPtSet := true }
    | .ptModify .. | .ptCda .pumpPerArtifact =>
      { ls with hasPtModify := true }
    | .ptSwitch =>
      { ls with hasPtSwitch := true }
  | .permission _ (.colorlessGrant ..) _ =>
    { ls with hasColorlessGrant := true }
  | .gameRule (.cantHaveKeywords _ _ kws) _ =>
    if !kws.isEmpty then { ls with hasCantHaveKeywords := true } else ls
  | _ => ls

private theorem layerSummary_eq_foldl_rp (g : Game) :
    g.layerSummary =
      g.activeEffects.foldl (fun ls (_, s) => layerSummaryStepRp ls s) {} := by
  unfold Game.layerSummary
  by_cases hemp : g.activeEffects.isEmpty = true
  · have hnil : g.activeEffects = #[] := Array.isEmpty_iff.mp hemp
    simp [hnil]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hf : (forIn g.activeEffects ({} : LayerSummary)
        (fun p ls => pure (ForInStep.yield (layerSummaryStepRp ls p.2))) : Id LayerSummary) =
        pure (g.activeEffects.foldl (fun ls (_, s) => layerSummaryStepRp ls s) {}) :=
      forIn_array_foldl_id_rp g.activeEffects {} (fun ls p => layerSummaryStepRp ls p.2)
    have hbody :
        ∀ (p : EffectId × ContinuousEffectSpec) (ls : LayerSummary),
          (match p with
           | (_, s) =>
             match s with
             | .layered sc eff _ =>
               match eff with
               | .copy _ => pure (ForInStep.yield { ls with hasCopy := true })
               | .control _ => pure (ForInStep.yield { ls with hasControl := true })
               | .text _ => pure (ForInStep.yield { ls with hasText := true })
               | .setName _ => pure (ForInStep.yield { ls with hasSetName := true })
               | .types mode _ subs _ _ remSubs _ _ _ =>
                 let isBasicSet :=
                   mode == .set &&
                     let landSubs := subs.filter (fun sub => sub.kind == .land && !remSubs.contains sub)
                     !landSubs.isEmpty && landSubs.all CardSubtype.isBasicLandType
                 pure (ForInStep.yield { ls with hasType := true, hasBasicLandSet := ls.hasBasicLandSet || isBasicSet })
               | .colors .. => pure (ForInStep.yield { ls with hasColor := true })
               | .abilities add rem =>
                 let hasGrantStat := !add.staticAbilities.isEmpty
                 let isRemAll := rem == .all
                 let hasStat := isRemAll || hasGrantStat
                 let hasBasic := add.staticAbilities.any (staticIsBasicLandSet 3)
                 let isCw := match sc with | .creaturesWithout _ => true | _ => false
                 pure (ForInStep.yield { ls with
                   hasAbilities := true
                   hasAbilityRemovalAll := ls.hasAbilityRemovalAll || isRemAll
                   hasStaticAbilities := ls.hasStaticAbilities || hasStat
                   hasGrantedStaticAbilities := ls.hasGrantedStaticAbilities || hasGrantStat
                   hasCwAbilities := ls.hasCwAbilities || isCw
                   hasIronFist := ls.hasIronFist || add.ironFistTapGrants > 0
                   hasBasicLandSet := ls.hasBasicLandSet || hasBasic })
               | .ptSet .. | .powerSet _ | .toughnessSet _ | .ptCda .cardsInHandPower =>
                 pure (ForInStep.yield { ls with hasPtSet := true })
               | .ptModify .. | .ptCda .pumpPerArtifact =>
                 pure (ForInStep.yield { ls with hasPtModify := true })
               | .ptSwitch =>
                 pure (ForInStep.yield { ls with hasPtSwitch := true })
             | .permission _ (.colorlessGrant ..) _ =>
               pure (ForInStep.yield { ls with hasColorlessGrant := true })
             | .gameRule (.cantHaveKeywords _ _ kws) _ =>
               if !kws.isEmpty then pure (ForInStep.yield { ls with hasCantHaveKeywords := true })
               else pure (ForInStep.yield ls)
             | _ => pure (ForInStep.yield ls) : Id _) =
          pure (ForInStep.yield (layerSummaryStepRp ls p.2)) := by
      rintro ⟨_, s⟩ ls
      cases s with
      | layered sc eff d =>
        cases eff with
        | ptCda c => cases c <;> rfl
        | _ => rfl
      | permission _ pr _ =>
        cases pr <;> rfl
      | gameRule gr _ =>
        cases gr with
        | cantHaveKeywords _ _ kws =>
          dsimp only [layerSummaryStepRp]
          split <;> rfl
        | _ => rfl
      | _ => rfl
    dsimp only [Id.run, bind, pure] at hf ⊢
    rw [← hf]
    congr 1
    funext p ls
    exact hbody p ls

/-- CR 702.23a / CR 613.4c: Pushing a Rampage `+delta/+delta` pump effect onto `g.activeEffects`
sets `layerSummary.hasPtModify := true` and leaves every other `LayerSummary` flag unchanged. -/
theorem layerSummary_push_rampagePump (g : Game) (eid : EffectId) (oid : ObjectId) (delta : Nat) :
    ({ g with activeEffects := g.activeEffects.push (eid, .pump oid (Int.ofNat delta) (Int.ofNat delta)) }).layerSummary =
      { g.layerSummary with hasPtModify := true } := by
  rw [layerSummary_eq_foldl_rp, layerSummary_eq_foldl_rp, Array.foldl_push]
  rfl

/-- CR 613.4c: LKI snapshots always have `pumpOf = (0, 0)`. -/
theorem pumpOf_lkiSnapshot_rp (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.pumpOf o = (0, 0) := by
  unfold pumpOf
  simp [hlki]

private theorem layerSummaryStepRp_hasPtModify_mono (ls : LayerSummary) (s : ContinuousEffectSpec)
    (h : ls.hasPtModify = true) :
    (layerSummaryStepRp ls s).hasPtModify = true := by
  cases s with
  | layered sc eff d =>
    cases eff with
    | ptCda c => cases c <;> simp [layerSummaryStepRp, h]
    | _ => simp [layerSummaryStepRp, h]
  | permission _ pr _ =>
    cases pr <;> simp [layerSummaryStepRp, h]
  | gameRule gr _ =>
    cases gr with
    | cantHaveKeywords _ _ kws =>
      dsimp only [layerSummaryStepRp]
      split <;> simp [h]
    | _ => simp [layerSummaryStepRp, h]
  | _ => simp [layerSummaryStepRp, h]

private theorem layerSummary_hasPtModify_of_mem_rampagePump (g : Game) (eid : EffectId)
    (oid : ObjectId) (delta : Nat)
    (hmem : (eid, ContinuousEffectSpec.pump oid (Int.ofNat delta) (Int.ofNat delta)) ∈ g.activeEffects) :
    g.layerSummary.hasPtModify = true := by
  rw [layerSummary_eq_foldl_rp, ← Array.foldl_toList]
  have hmemL := Array.mem_toList_iff.mpr hmem
  suffices ∀ (xs : List (EffectId × ContinuousEffect)) (ls : LayerSummary),
      (eid, ContinuousEffectSpec.pump oid (Int.ofNat delta) (Int.ofNat delta)) ∈ xs →
      (xs.foldl (fun acc (_, s) => layerSummaryStepRp acc s) ls).hasPtModify = true from
    this g.activeEffects.toList {} hmemL
  have hkeep : ∀ (xs : List (EffectId × ContinuousEffect)) (ls : LayerSummary),
      ls.hasPtModify = true →
      (xs.foldl (fun acc (_, s) => layerSummaryStepRp acc s) ls).hasPtModify = true := by
    intro xs
    induction xs with
    | nil => intro ls h; exact h
    | cons p rest ih =>
      intro ls h
      simp only [List.foldl_cons]
      exact ih _ (layerSummaryStepRp_hasPtModify_mono ls p.2 h)
  intro xs
  induction xs with
  | nil => intro _ h; cases h
  | cons p rest ih =>
    intro ls h
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact hkeep rest _ rfl
    · exact ih _ hrest

/-- CR 702.23a–b / CR 613.4c: A single active Rampage `+delta/+delta` pump on `o.id` contributes
exactly `(Int.ofNat delta, Int.ofNat delta)` to `g.pumpOf o`. -/
theorem pumpOf_singleton_rampage_self (g : Game) (eid : EffectId) (o : GameObject) (delta : Nat)
    (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = #[(eid, .pump o.id (Int.ofNat delta) (Int.ofNat delta))]) :
    g.pumpOf o = (Int.ofNat delta, Int.ofNat delta) := by
  have hpt : g.layerSummary.hasPtModify = true :=
    layerSummary_hasPtModify_of_mem_rampagePump g eid o.id delta (by simp [heff])
  unfold pumpOf
  simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, heff]
  rw [← Array.foldl_toList]
  simp [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_rp, durationActive_untilEndOfTurn_rp]

/-- CR 702.23a / CR 613.4c: A single active Rampage `+delta/+delta` pump on `oid` contributes
`(0, 0)` to any other creature `o'` with `o'.id ≠ oid`. -/
theorem pumpOf_singleton_rampage_other (g : Game) (eid : EffectId) (oid : ObjectId)
    (o' : GameObject) (delta : Nat) (hne : oid ≠ o'.id)
    (heff : g.activeEffects = #[(eid, .pump oid (Int.ofNat delta) (Int.ofNat delta))]) :
    g.pumpOf o' = (0, 0) := by
  unfold pumpOf
  by_cases hskip : (o'.isLkiSnapshot || !g.layerSummary.hasPtModify) = true
  · simp [hskip]
  · simp only [hskip, heff]
    rw [← Array.foldl_toList]
    simp [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_rp,
      durationActive_untilEndOfTurn_rp, beq_false_of_ne hne]

/-- CR 702.23a / CR 613.4c: A resolved `Rampage 0` or `≤ 1`-blocker Rampage pump yields `(0, 0)`. -/
theorem pumpOf_singleton_rampage_zero (g : Game) (eid : EffectId) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = #[(eid, .pump o.id 0 0)]) :
    g.pumpOf o = (0, 0) := by
  simpa using pumpOf_singleton_rampage_self g eid o 0 hnotLki heff

/-- CR 702.23c / CR 613.4c: Multiple resolved Rampage triggers `es : Array (EffectId × Nat)` on
`oid` (each storing its own resolution-time bonus `delta_i = n_i * (k_i - 1)`, covering identical
or distinct instances, `Rampage 0`, and intervening mid-stack blocker changes between triggers)
accumulate additively into `(Int.ofNat sum, Int.ofNat sum)` on `o` when `o.id = oid`, and `(0, 0)`
on any other object `o'` with `o'.id ≠ oid`. -/
theorem pumpOf_rampage_multi (g : Game) (oid : ObjectId) (o : GameObject)
    (es : Array (EffectId × Nat)) (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = es.map fun (eid, delta) =>
      (eid, ContinuousEffectSpec.pump oid (Int.ofNat delta) (Int.ofNat delta))) :
    g.pumpOf o =
      if oid == o.id then
        let total := Int.ofNat (es.foldl (fun acc (_, delta) => acc + delta) 0)
        (total, total)
      else (0, 0) := by
  by_cases hemp : es.isEmpty = true
  · have hnil : es = #[] := Array.isEmpty_iff.mp hemp
    have hact : g.activeEffects = #[] := by simp [heff, hnil]
    have hnoPt : g.layerSummary.hasPtModify = false := by
      rw [layerSummary_eq_foldl_rp, hact]; rfl
    unfold pumpOf
    simp [hnotLki, hnoPt, hnil]
  · have hne : es.size > 0 := by
      cases hsz : es.size with
      | zero => exact absurd (Array.isEmpty_iff_size_eq_zero.mpr hsz) hemp
      | succ _ => exact Nat.zero_lt_succ _
    have hmem0 : (es[0].1, ContinuousEffectSpec.pump oid (Int.ofNat es[0].2) (Int.ofNat es[0].2)) ∈
        g.activeEffects := by
      rw [heff]
      exact Array.mem_map.mpr ⟨es[0], Array.getElem_mem hne, rfl⟩
    have hpt : g.layerSummary.hasPtModify = true :=
      layerSummary_hasPtModify_of_mem_rampagePump g es[0].1 oid es[0].2 hmem0
    unfold pumpOf
    simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, heff]
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    suffices ∀ (xs : List (EffectId × Nat)) (ap atg : Int) (accN : Nat),
        xs.foldl (fun (acc : Int × Int) (p : EffectId × Nat) =>
          if g.scopeMatches (.objects #[oid]) o (eid? := some p.1) (dur? := some .untilEndOfTurn) &&
              g.durationActive .untilEndOfTurn then
            (acc.1 + Int.ofNat p.2, acc.2 + Int.ofNat p.2)
          else acc) (ap, atg) =
        if oid == o.id then
          let delta := Int.ofNat (xs.foldl (fun a (_, n) => a + n) accN) - Int.ofNat accN
          (ap + delta, atg + delta)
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
            (ap + Int.ofNat p.2, atg + Int.ofNat p.2)
           else (ap, atg)) =
          if oid == o.id then (ap + Int.ofNat p.2, atg + Int.ofNat p.2) else (ap, atg) := by
        simp [scopeMatches_objects_singleton_rp, durationActive_untilEndOfTurn_rp]
      rw [hstep]
      cases hEq : (oid == o.id) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hrec := ih ap atg (accN + p.2)
        simpa [hEq] using hrec
      | true =>
        simp only [↓reduceIte]
        have hrec := ih (ap + Int.ofNat p.2) (atg + Int.ofNat p.2) (accN + p.2)
        simp only [hEq, ↓reduceIte] at hrec
        rw [hrec]
        have hadd : Int.ofNat (accN + p.2) = Int.ofNat accN + Int.ofNat p.2 := Int.natCast_add accN p.2
        rw [hadd]
        exact Prod.ext (by omega) (by omega)

/-- CR 702.23b / CR 611.2d (Lock-in invariance): Once one or more Rampage triggers have resolved
and installed their frozen `.pump oid (Int.ofNat delta_i) (Int.ofNat delta_i)` effects in
`activeEffects`, ANY subsequent combat or board changes (adding blockers, removing blockers,
phasing blockers out, or removing the attacker from combat — moving from `g₁, o₁` to `g₂, o₂`
with matching `activeEffects` and `o₁.id = o₂.id`) leave the Rampage P/T bonus identically
unchanged (`g₁.pumpOf o₁ = g₂.pumpOf o₂`). -/
theorem pumpOf_rampage_locked_in_combat_invariance (g₁ g₂ : Game) (oid : ObjectId)
    (o₁ o₂ : GameObject) (es : Array (EffectId × Nat))
    (hid : o₁.id = o₂.id)
    (hnotLki1 : o₁.isLkiSnapshot = false) (hnotLki2 : o₂.isLkiSnapshot = false)
    (heff1 : g₁.activeEffects = es.map fun (eid, delta) =>
      (eid, ContinuousEffectSpec.pump oid (Int.ofNat delta) (Int.ofNat delta)))
    (heff2 : g₂.activeEffects = g₁.activeEffects) :
    g₁.pumpOf o₁ = g₂.pumpOf o₂ := by
  rw [pumpOf_rampage_multi g₁ oid o₁ es hnotLki1 heff1,
    pumpOf_rampage_multi g₂ oid o₂ es hnotLki2 (heff2.trans heff1), hid]

/-- Predicate for active effects whose `scopeMatches` and `durationActive` are purely object-locked
and `.untilEndOfTurn` (covering `.pump` and `.ptSwitch` effects), so appending a Rampage pump
effect leaves their `pumpOf` and `switchCnt` evaluations unchanged. -/
def isEotObjectPtOrSwitchEffectRp : ContinuousEffectSpec → Bool
  | .layered (.objects _) (.ptModify _ _) .untilEndOfTurn => true
  | .layered (.objects _) .ptSwitch .untilEndOfTurn => true
  | _ => false

/-- CR 702.23a,c / CR 613.4c: Pushing a Rampage `+delta/+delta` pump onto any `g` whose existing
active effects are object-locked until-end-of-turn P/T-modify or P/T-switch effects adds exactly
`(Int.ofNat delta, Int.ofNat delta)` to `g.pumpOf o` when `o.id = oid` and `(0, 0)` otherwise. -/
theorem pumpOf_push_rampage_of_ptOrSwitch (g : Game) (eid : EffectId) (oid : ObjectId)
    (o : GameObject) (delta : Nat) (hnotLki : o.isLkiSnapshot = false)
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffectRp p.2 = true) :
    let g' := { g with activeEffects := g.activeEffects.push (eid, .pump oid (Int.ofNat delta) (Int.ofNat delta)) }
    g'.pumpOf o =
      if oid == o.id then
        ((g.pumpOf o).1 + Int.ofNat delta, (g.pumpOf o).2 + Int.ofNat delta)
      else g.pumpOf o := by
  dsimp only
  let g' : Game := { g with activeEffects := g.activeEffects.push (eid, .pump oid (Int.ofNat delta) (Int.ofNat delta)) }
  have hpt' : g'.layerSummary.hasPtModify = true := by
    change ({ g with activeEffects := g.activeEffects.push (eid, .pump oid (Int.ofNat delta) (Int.ofNat delta)) }).layerSummary.hasPtModify = true
    rw [layerSummary_push_rampagePump]
  have hstepEq : ∀ (acc : Int × Int) (p : EffectId × ContinuousEffectSpec),
      p ∈ g.activeEffects →
      (match p.2 with
       | .layered scope (.ptModify pw tg) d =>
         let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
         if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
             g'.durationActive d then
           (acc.1 + pw, acc.2 + tg)
         else acc
       | _ => acc) =
      (match p.2 with
       | .layered scope (.ptModify pw tg) d =>
         let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
         if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
             g.durationActive d then
           (acc.1 + pw, acc.2 + tg)
         else acc
       | _ => acc) := by
    intro acc p hp
    have hok := honly p hp
    cases h2 : p.2 with
    | layered sc eff d =>
      cases sc with
      | objects ids =>
        cases eff with
        | ptModify pw tg =>
          cases d with
          | untilEndOfTurn =>
            simp [scopeMatches, durationActive_untilEndOfTurn_rp]
          | _ => simp [h2, isEotObjectPtOrSwitchEffectRp] at hok
        | ptSwitch => rfl
        | _ => simp [h2, isEotObjectPtOrSwitchEffectRp] at hok
      | _ => simp [h2, isEotObjectPtOrSwitchEffectRp] at hok
    | _ => simp [h2, isEotObjectPtOrSwitchEffectRp] at hok
  have hfoldEq :
      g.activeEffects.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
        match p.2 with
        | .layered scope (.ptModify pw tg) d =>
          let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
          if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
              g'.durationActive d then
            (acc.1 + pw, acc.2 + tg)
          else acc
        | _ => acc) (0, 0) = g.pumpOf o := by
    have hfoldSame :
        g.activeEffects.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
          match p.2 with
          | .layered scope (.ptModify pw tg) d =>
            let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
            if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                g'.durationActive d then
              (acc.1 + pw, acc.2 + tg)
            else acc
          | _ => acc) (0, 0) =
        g.activeEffects.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
          match p.2 with
          | .layered scope (.ptModify pw tg) d =>
            let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
            if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                g.durationActive d then
              (acc.1 + pw, acc.2 + tg)
            else acc
          | _ => acc) (0, 0) := by
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (acc : Int × Int),
          (∀ p ∈ xs, p ∈ g.activeEffects) →
          xs.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
            match p.2 with
            | .layered scope (.ptModify pw tg) d =>
              let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
              if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                  g'.durationActive d then
                (acc.1 + pw, acc.2 + tg)
              else acc
            | _ => acc) acc =
          xs.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
            match p.2 with
            | .layered scope (.ptModify pw tg) d =>
              let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
              if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                  g.durationActive d then
                (acc.1 + pw, acc.2 + tg)
              else acc
            | _ => acc) acc by
        exact this g.activeEffects.toList (0, 0) (fun p hp => Array.mem_toList_iff.mp hp)
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons p rest ih =>
        intro acc hxs
        simp only [List.foldl_cons]
        rw [hstepEq acc p (hxs p List.mem_cons_self)]
        exact ih _ (fun q hq => hxs q (List.mem_cons_of_mem p hq))
    rw [hfoldSame]
    by_cases hpt : g.layerSummary.hasPtModify = true
    · unfold pumpOf
      simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rfl
    · have hnoPt : ∀ p ∈ g.activeEffects, ∀ sc pw tg d, p.2 ≠ .layered sc (.ptModify pw tg) d := by
        intro p hp sc pw tg d hEq
        have hhas : g.layerSummary.hasPtModify = true := by
          rw [layerSummary_eq_foldl_rp, ← Array.foldl_toList]
          have hmemL := Array.mem_toList_iff.mpr hp
          suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              p ∈ xs →
              (xs.foldl (fun acc (_, s) => layerSummaryStepRp acc s) ls).hasPtModify = true from
            this g.activeEffects.toList {} hmemL
          have hkeep : ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              ls.hasPtModify = true →
              (xs.foldl (fun acc (_, s) => layerSummaryStepRp acc s) ls).hasPtModify = true := by
            intro xs
            induction xs with
            | nil => intro _ h; exact h
            | cons q rest ih =>
              intro ls h
              simp only [List.foldl_cons]
              exact ih _ (layerSummaryStepRp_hasPtModify_mono ls q.2 h)
          intro xs
          induction xs with
          | nil => intro _ h; cases h
          | cons q rest ih =>
            intro ls h
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp h with rfl | hrest
            · exact hkeep rest _ (by simp [hEq, layerSummaryStepRp])
            · exact ih _ hrest
        exact hpt hhas
      have hzero :
          g.activeEffects.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
            match p.2 with
            | .layered scope (.ptModify pw tg) d =>
              let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
              if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                  g.durationActive d then
                (acc.1 + pw, acc.2 + tg)
              else acc
            | _ => acc) (0, 0) = (0, 0) := by
        rw [← Array.foldl_toList]
        suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)),
            (∀ p ∈ xs, ∀ sc pw tg d, p.2 ≠ .layered sc (.ptModify pw tg) d) →
            xs.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
              match p.2 with
              | .layered scope (.ptModify pw tg) d =>
                let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
                if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                    g.durationActive d then
                  (acc.1 + pw, acc.2 + tg)
                else acc
              | _ => acc) (0, 0) = (0, 0) by
          exact this g.activeEffects.toList (fun p hp => hnoPt p (Array.mem_toList_iff.mp hp))
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons p rest ih =>
          intro hxs
          simp only [List.foldl_cons]
          have hstep :
              (match p.2 with
               | .layered scope (.ptModify pw tg) d =>
                 let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
                 if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                     g.durationActive d then
                   (0 + pw, 0 + tg)
                 else (0, 0)
               | _ => (0, 0)) = (0, 0) := by
            cases h2 : p.2 with
            | layered sc eff d =>
              cases eff with
              | ptModify pw tg => exact absurd h2 (hxs p List.mem_cons_self sc pw tg d)
              | _ => rfl
            | _ => rfl
          rw [hstep]
          exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
      rw [hzero]
      unfold pumpOf
      simp [hnotLki, hpt]
  change g'.pumpOf o = _
  conv => lhs; unfold pumpOf
  simp only [hnotLki, hpt', Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  change (g.activeEffects.push (eid, .pump oid (Int.ofNat delta) (Int.ofNat delta))).foldl
      (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
        match p.2 with
        | .layered scope (.ptModify pw tg) d =>
          let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
          if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
              g'.durationActive d then
            (acc.1 + pw, acc.2 + tg)
          else acc
        | _ => acc) (0, 0) = _
  rw [Array.foldl_push, hfoldEq]
  simp only [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_rp,
    durationActive_untilEndOfTurn_rp, Bool.not_false, Bool.true_and, Bool.and_true]

private theorem mem_battlefieldAndEmblems_of_mem_battlefield_rp (g : Game) (src : GameObject)
    (hbf : src ∈ g.battlefield) : src ∈ g.battlefieldAndEmblems := by
  unfold Game.battlefieldAndEmblems
  by_cases hemp : (g.zoneObjects .command).isEmpty = true
  · simp [hemp, hbf]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    suffices ∀ (xs : List GameObject) (acc : Array GameObject),
        src ∈ acc →
        src ∈ xs.foldl (fun acc o => if (g.baseCard o).types.isEmpty then acc.push o else acc) acc from
      this (g.zoneObjects .command).toList g.battlefield hbf
    intro xs
    induction xs with
    | nil => intro _ h; exact h
    | cons x rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split
      · exact Array.mem_push.mpr (Or.inl hacc)
      · exact hacc

private theorem mem_battlefieldAndEmblems_of_mem_command_emblem_rp (g : Game) (src : GameObject)
    (hcmd : src ∈ g.zoneObjects .command) (hemb : (g.baseCard src).types.isEmpty = true) :
    src ∈ g.battlefieldAndEmblems := by
  unfold Game.battlefieldAndEmblems
  have hne : (g.zoneObjects .command).isEmpty = false := by
    by_cases hemp : (g.zoneObjects .command).isEmpty = true
    · rw [Array.isEmpty_iff.mp hemp] at hcmd
      simp at hcmd
    · exact Bool.eq_false_iff.mpr hemp
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [← Array.foldl_toList]
  have hkeep : ∀ (xs : List GameObject) (acc : Array GameObject),
      src ∈ acc →
      src ∈ xs.foldl (fun acc o => if (g.baseCard o).types.isEmpty then acc.push o else acc) acc := by
    intro xs
    induction xs with
    | nil => intro _ h; exact h
    | cons x rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split
      · exact Array.mem_push.mpr (Or.inl hacc)
      · exact hacc
  suffices ∀ (xs : List GameObject) (acc : Array GameObject),
      src ∈ xs →
      src ∈ xs.foldl (fun acc o => if (g.baseCard o).types.isEmpty then acc.push o else acc) acc from
    this (g.zoneObjects .command).toList g.battlefield (Array.mem_toList_iff.mpr hcmd)
  intro xs
  induction xs with
  | nil => intro _ h; cases h
  | cons x rest ih =>
    intro acc hmem
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp only [hemb, ↓reduceIte]
      exact hkeep rest _ (Array.mem_push_self)
    · exact ih _ hrest

private theorem zoneKind_beq_command_iff_rp (zk : ZoneKind) :
    (zk == ZoneKind.command) = true ↔ zk = .command := by
  cases zk <;> decide

private theorem zone_eq_command_of_mem_zoneObjects_command_rp (g : Game) (src : GameObject)
    (hsrc : src ∈ g.zoneObjects .command) : src.zone = .command := by
  have hkind : src.zone.kind = .command := by
    dsimp only [Game.zoneObjects] at hsrc
    split at hsrc
    · split at hsrc
      · rcases Array.mem_filterMap.mp hsrc with ⟨id, _, hmap⟩
        split at hmap
        · split at hmap
          next hk =>
            cases Option.some.inj hmap
            exact (zoneKind_beq_command_iff_rp _).mp hk
          next => cases hmap
        · cases hmap
      · exact (zoneKind_beq_command_iff_rp _).mp (Array.mem_filter.mp hsrc).2
    · exact (zoneKind_beq_command_iff_rp _).mp (Array.mem_filter.mp hsrc).2
  cases hz : src.zone <;> simp [hz, Zone.kind] at hkind ⊢

/-- CR 702.23a–c / CR 613.4c–d: Full Layer 7a–7d P/T evaluation (`snapshotPT`, `power`, `toughness`)
on a clean face-up creature `o` (no printed P/T CDA, no Layer 7b base-setting effects, no
battlefield/emblem static P/T-modifying abilities, no `.ptCda .pumpPerArtifact` effects) under
any combination of object-locked until-end-of-turn Rampage pumps and `switchCnt` Layer 7d
`.ptSwitch` effects on `o.id`:
- Layer 7c adds `g.pumpOf o` (`+delta/+delta` per resolved Rampage instance) BEFORE Layer 7d
  switches P/T.
- When `switchCnt % 2 = 0` (including no switches), `g.snapshotPT o = (preP, preT)`.
- When `switchCnt % 2 = 1` (odd Layer 7d P/T switch), `g.snapshotPT o = (preT, preP)` (CR 613.4c
  before CR 613.4d). -/
theorem snapshotPT_rampage_layer7c_7d (g : Game) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (hfaceUp : o.status.faceDown = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPtSet : g.layerSummary.hasPtSet = false)
    (hnoGrantStat : g.layerSummary.hasGrantedStaticAbilities = false)
    (hnoCda : o.printed.staticAbilities.any StaticAbility.isPTDefiningCDA = false)
    (hnoBfStatic : ∀ src ∈ g.battlefieldAndEmblems,
      src.printed.staticAbilities = #[] ∧ g.staticAbilities src = #[] ∧
      (src.attachedTo == some o.id → src.status.hone = 0))
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffectRp p.2 = true) :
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
    g.toughness o = (if switchCnt % 2 == 1 then preP else preT) := by
  have hnoPeerBase : ∀ (pred : StaticAbility → Bool),
      g.hasPeerOrEmblemStaticLayer6 o pred (some false) = false := by
    intro pred
    unfold Game.hasPeerOrEmblemStaticLayer6
    by_cases hst : isStackAbilityObj o = true
    · simp [hst]
    · simp only [hst, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
      have hbf : g.battlefield.any (fun src =>
          !src.status.faceDown &&
            (!src.printed.staticAbilities.isEmpty &&
              src.printed.staticAbilities.any (staticMayAffectTargetLayer6 src o pred))) = false := by
        rw [← Array.any_toList]
        simp only [List.any_eq_false]
        intro src hsrc
        have hmem := mem_battlefieldAndEmblems_of_mem_battlefield_rp g src (Array.mem_toList_iff.mp hsrc)
        have ⟨hpr, _, _⟩ := hnoBfStatic src hmem
        simp [hpr]
      have hcmd : (g.zoneObjects .command).any (fun src =>
          !src.printed.staticAbilities.isEmpty &&
            src.printed.types.isEmpty &&
            src.printed.staticAbilities.any fun ab =>
              if o.isOnBattlefield then
                pred ab || staticTransitivelyGrants pred 3 ab
              else
                (staticMayAffectZone o.zone.kind ab && pred ab) ||
                  staticTransitivelyGrants (fun s => staticMayAffectZone o.zone.kind s && pred s) 3 ab) = false := by
        rw [← Array.any_toList]
        simp only [List.any_eq_false]
        intro src hsrc
        by_cases hty : src.printed.types.isEmpty = true
        · have hsrcCmd : src ∈ g.zoneObjects .command := Array.mem_toList_iff.mp hsrc
          have hbcSrc : (g.baseCard src).types.isEmpty = true := by
            unfold Game.baseCard Game.copiableValues Game.unmaskedCopiableValues Game.isFaceDownMasked
            have hz := zone_eq_command_of_mem_zoneObjects_command_rp g src hsrcCmd
            have hnotFd : (src.status.faceDown && (src.zone == .battlefield || src.zone == .stack)) = false := by
              rw [hz]
              cases src.status.faceDown <;> rfl
            simp only [hnotFd, Bool.false_eq_true, ↓reduceIte]
            cases src.isLkiSnapshot <;> simp [hnoCopy, hty]
          have hmem := mem_battlefieldAndEmblems_of_mem_command_emblem_rp g src hsrcCmd hbcSrc
          have ⟨hpr, _, _⟩ := hnoBfStatic src hmem
          simp [hpr]
        · simp [hty]
      have hor0 : ∀ (a b : Bool), a = false → b = false → (a || b) = false := by
        intro a b ha hb; simp [ha, hb]
      exact hor0 _ _ hbf hcmd
  have hart : g.artifactCountPump o = (0, 0) := by
    unfold artifactCountPump
    by_cases hskip : (!o.isOnBattlefield || o.isLkiSnapshot || !g.layerSummary.hasPtModify) = true
    · simp [hskip]
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      have hmult : g.activeEffects.foldl (fun cnt x =>
          match x.2 with
          | .layered sc (.ptCda .pumpPerArtifact) d =>
            if g.scopeMatches sc o (eid? := some x.1) (dur? := some d) && g.durationActive d then
              cnt + 1
            else cnt
          | _ => cnt) 0 = 0 := by
        rw [← Array.foldl_toList]
        suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)),
            (∀ p ∈ xs, isEotObjectPtOrSwitchEffectRp p.2 = true) →
            xs.foldl (fun cnt x =>
              match x.2 with
              | .layered sc (.ptCda .pumpPerArtifact) d =>
                if g.scopeMatches sc o (eid? := some x.1) (dur? := some d) && g.durationActive d then
                  cnt + 1
                else cnt
              | _ => cnt) 0 = 0 by
          exact this g.activeEffects.toList (fun p hp => honly p (Array.mem_toList_iff.mp hp))
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons p rest ih =>
          intro hxs
          simp only [List.foldl_cons]
          have hok := hxs p List.mem_cons_self
          have hstep :
              (match p.2 with
               | .layered sc (.ptCda .pumpPerArtifact) d =>
                 if g.scopeMatches sc o (eid? := some p.1) (dur? := some d) && g.durationActive d then
                   0 + 1
                 else 0
               | _ => 0) = 0 := by
            cases h2 : p.2 with
            | layered sc eff d =>
              cases eff with
              | ptCda _ => simp [h2, isEotObjectPtOrSwitchEffectRp] at hok
              | _ => rfl
            | _ => rfl
          rw [hstep]
          exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
      have hite : ∀ (k : Nat) (b : Int × Int), k = 0 →
          (if (k == 0) = true then ((0 : Int), (0 : Int)) else b) = (0, 0) := by
        intro k b hk; subst hk; rfl
      exact hite _ _ hmult
  have huntilTurn : g.activeEffects.foldl (fun acc (eid, s) =>
      match s with
      | .layered scope (.ptModify pw tg) (.untilNextTurnOf p) =>
        if g.scopeMatches scope o (eid? := some eid) (dur? := some (.untilNextTurnOf p)) then
          addStats acc (pw, tg)
        else acc
      | _ => acc) (0, 0) = (0, 0) := by
    rw [← Array.foldl_toList]
    suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)),
        (∀ p ∈ xs, isEotObjectPtOrSwitchEffectRp p.2 = true) →
        xs.foldl (fun acc (eid, s) =>
          match s with
          | .layered scope (.ptModify pw tg) (.untilNextTurnOf p) =>
            if g.scopeMatches scope o (eid? := some eid) (dur? := some (.untilNextTurnOf p)) then
              addStats acc (pw, tg)
            else acc
          | _ => acc) (0, 0) = (0, 0) by
      exact this g.activeEffects.toList (fun p hp => honly p (Array.mem_toList_iff.mp hp))
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro hxs
      simp only [List.foldl_cons]
      have hok := hxs p List.mem_cons_self
      have hstep :
          (match p.2 with
           | .layered scope (.ptModify pw tg) (.untilNextTurnOf q) =>
             if g.scopeMatches scope o (eid? := some p.1) (dur? := some (.untilNextTurnOf q)) then
               addStats (0, 0) (pw, tg)
             else (0, 0)
           | _ => (0, 0)) = (0, 0) := by
        cases h2 : p.2 with
        | layered sc eff d =>
          cases eff with
          | ptModify _ _ =>
            cases d with
            | untilNextTurnOf _ => simp [h2, isEotObjectPtOrSwitchEffectRp] at hok
            | _ => rfl
          | _ => rfl
        | _ => rfl
      rw [hstep]
      exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
  have hswitchEq :
      (if !g.layerSummary.hasPtSwitch then 0
       else
         g.activeEffects.foldl (fun cnt (eid, s) =>
           match s with
           | .layered scope .ptSwitch d =>
             if g.scopeMatches scope o (eid? := some eid) (dur? := some d) && g.durationActive d then
               cnt + 1
             else cnt
           | _ => cnt) 0) =
      g.activeEffects.foldl (fun cnt (_, s) =>
        match s with
        | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
          if ids.contains o.id then cnt + 1 else cnt
        | _ => cnt) 0 := by
    have hfoldSame :
        g.activeEffects.foldl (fun cnt (eid, s) =>
          match s with
          | .layered scope .ptSwitch d =>
            if g.scopeMatches scope o (eid? := some eid) (dur? := some d) && g.durationActive d then
              cnt + 1
            else cnt
          | _ => cnt) 0 =
        g.activeEffects.foldl (fun cnt (_, s) =>
          match s with
          | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
            if ids.contains o.id then cnt + 1 else cnt
          | _ => cnt) 0 := by
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (acc : Nat),
          (∀ p ∈ xs, isEotObjectPtOrSwitchEffectRp p.2 = true) →
          xs.foldl (fun cnt (eid, s) =>
            match s with
            | .layered scope .ptSwitch d =>
              if g.scopeMatches scope o (eid? := some eid) (dur? := some d) && g.durationActive d then
                cnt + 1
              else cnt
            | _ => cnt) acc =
          xs.foldl (fun cnt (_, s) =>
            match s with
            | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
              if ids.contains o.id then cnt + 1 else cnt
            | _ => cnt) acc by
        exact this g.activeEffects.toList 0 (fun p hp => honly p (Array.mem_toList_iff.mp hp))
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons p rest ih =>
        intro acc hxs
        simp only [List.foldl_cons]
        have hok := hxs p List.mem_cons_self
        have hstep :
            (match p.2 with
             | .layered scope .ptSwitch d =>
               if g.scopeMatches scope o (eid? := some p.1) (dur? := some d) && g.durationActive d then
                 acc + 1
               else acc
             | _ => acc) =
            (match p.2 with
             | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
               if ids.contains o.id then acc + 1 else acc
             | _ => acc) := by
          cases h2 : p.2 with
          | layered sc eff d =>
            cases eff with
            | ptSwitch =>
              cases sc with
              | objects ids =>
                cases d with
                | untilEndOfTurn =>
                  simp [scopeMatches, durationActive_untilEndOfTurn_rp]
                | _ => simp [h2, isEotObjectPtOrSwitchEffectRp] at hok
              | _ => simp [h2, isEotObjectPtOrSwitchEffectRp] at hok
            | _ => cases sc <;> rfl
          | _ => rfl
        rw [hstep]
        exact ih _ (fun q hq => hxs q (List.mem_cons_of_mem p hq))
    by_cases hsw : g.layerSummary.hasPtSwitch = true
    · simp only [hsw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hfoldSame
    · simp only [hsw, Bool.not_false, ↓reduceIte]
      have hnoSw : ∀ p ∈ g.activeEffects, ∀ ids, p.2 ≠ .layered (.objects ids) .ptSwitch .untilEndOfTurn := by
        intro p hp ids hEq
        have hhas : g.layerSummary.hasPtSwitch = true := by
          rw [layerSummary_eq_foldl_rp, ← Array.foldl_toList]
          have hmemL := Array.mem_toList_iff.mpr hp
          have hmonoSw : ∀ (ls : LayerSummary) (s : ContinuousEffectSpec),
              ls.hasPtSwitch = true → (layerSummaryStepRp ls s).hasPtSwitch = true := by
            intro ls s h
            cases s with
            | layered _ eff _ =>
              cases eff with
              | ptCda c => cases c <;> simp [layerSummaryStepRp, h]
              | _ => simp [layerSummaryStepRp, h]
            | permission _ pr _ => cases pr <;> simp [layerSummaryStepRp, h]
            | gameRule gr _ =>
              cases gr with
              | cantHaveKeywords _ _ _ => dsimp only [layerSummaryStepRp]; split <;> simp [h]
              | _ => simp [layerSummaryStepRp, h]
            | _ => simp [layerSummaryStepRp, h]
          have hkeepSw : ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              ls.hasPtSwitch = true →
              (xs.foldl (fun acc (_, s) => layerSummaryStepRp acc s) ls).hasPtSwitch = true := by
            intro xs
            induction xs with
            | nil => intro _ h; exact h
            | cons q rest ih =>
              intro ls h
              simp only [List.foldl_cons]
              exact ih _ (hmonoSw ls q.2 h)
          suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              p ∈ xs →
              (xs.foldl (fun acc (_, s) => layerSummaryStepRp acc s) ls).hasPtSwitch = true from
            this g.activeEffects.toList {} hmemL
          intro xs
          induction xs with
          | nil => intro _ h; cases h
          | cons q rest ih =>
            intro ls h
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp h with rfl | hrest
            · exact hkeepSw rest _ (by simp [hEq, layerSummaryStepRp])
            · exact ih _ hrest
        exact hsw hhas
      symm
      rw [← Array.foldl_toList]
      suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)),
          (∀ p ∈ xs, ∀ ids, p.2 ≠ .layered (.objects ids) .ptSwitch .untilEndOfTurn) →
          xs.foldl (fun cnt (_, s) =>
            match s with
            | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
              if ids.contains o.id then cnt + 1 else cnt
            | _ => cnt) 0 = 0 by
        exact this g.activeEffects.toList (fun p hp => hnoSw p (Array.mem_toList_iff.mp hp))
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons p rest ih =>
        intro hxs
        simp only [List.foldl_cons]
        have hstep :
            (match p.2 with
             | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
               if ids.contains o.id then 0 + 1 else 0
             | _ => 0) = 0 := by
          cases h2 : p.2 with
          | layered sc eff d =>
            cases sc with
            | objects ids =>
              cases eff with
              | ptSwitch =>
                cases d with
                | untilEndOfTurn => exact absurd h2 (hxs p List.mem_cons_self ids)
                | _ => rfl
              | _ => rfl
            | _ => rfl
          | _ => rfl
        rw [hstep]
        exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
  have hmain0 :=
    snapshotPT_of_clean_layer7 g o hnotLki hfaceUp hnoCopy hnoPtSet hnoGrantStat hnoCda
      hnoPeerBase hart huntilTurn hnoBfStatic
  let baseP := o.printed.powerValue.getD 0
  let baseT := o.printed.toughnessValue.getD 0
  let cN : Int := (o.status.plusOnePlusOne : Int) - (o.status.minusOneMinusOne : Int)
  let m01 : Int := (o.status.counters.count .minusZeroMinusOne : Int)
  let preP := baseP + (g.pumpOf o).1 + cN
  let preT := baseT + (g.pumpOf o).2 + (cN - m01)
  have hmain := hmain0.trans
    (congrArg (fun k => if k % 2 == 1 then (preT, preP) else (preP, preT)) hswitchEq)
  refine ⟨hmain, ?_, ?_⟩
  · unfold power snapshotPower
    rw [hmain]
    split <;> rfl
  · unfold toughness snapshotToughness
    rw [hmain]
    split <;> rfl

/-- CR 702.23a / CR 514.2: A Rampage pump's duration is `.untilEndOfTurn`. -/
theorem duration_pump_rampage (oid : ObjectId) (delta : Nat) :
    (ContinuousEffectSpec.pump oid (Int.ofNat delta) (Int.ofNat delta)).duration = .untilEndOfTurn := rfl

/-- CR 514.2 / CR 702.23a: `EffectDuration.untilEndOfTurn.endsAtCleanup = true`. -/
theorem endsAtCleanup_untilEndOfTurn_rp :
    EffectDuration.untilEndOfTurn.endsAtCleanup = true := rfl

/-- CR 514.2 / CR 702.23a: `effectEndsAtCleanup` classifies every Rampage pump as expiring during
the cleanup step. -/
theorem effectEndsAtCleanup_rampagePump (oid : ObjectId) (delta : Nat) :
    effectEndsAtCleanup (.pump oid (Int.ofNat delta) (Int.ofNat delta)) = true := rfl

/-- CR 514.2 / CR 702.23a: `effectObject?` recovers `some oid` for every Rampage pump on `oid`. -/
theorem effectObject?_rampagePump (oid : ObjectId) (delta : Nat) :
    effectObject? (.pump oid (Int.ofNat delta) (Int.ofNat delta)) = some oid := rfl

/-- CR 514.2 / CR 702.23a: Every Rampage pump satisfies BOTH cleanup expiry predicates used in
`Turns.clearEOT`: per-object `expireObjectUntilEotEffects` (`effectEndsAtCleanup e && effectObject? e == some o.id`)
and global `expireMatching` (`| .layered _ (.copy ..) _ | .layered _ (.control _) _ => false | .layered _ _ d | .gameRule _ d => d.endsAtCleanup | _ => false`). -/
theorem cleanupExpirePreds_rampagePump (o : GameObject) (delta : Nat) :
    let e := ContinuousEffectSpec.pump o.id (Int.ofNat delta) (Int.ofNat delta)
    (effectEndsAtCleanup e && effectObject? e == some o.id) = true ∧
    (match e with
     | .layered _ (.copy ..) _ | .layered _ (.control _) _ => false
     | .layered _ _ d | .gameRule _ d => d.endsAtCleanup
     | _ => false) = true := by
  dsimp only
  rw [effectEndsAtCleanup_rampagePump, effectObject?_rampagePump]
  simp [ContinuousEffectSpec.pump, EffectDuration.endsAtCleanup]

/-- CR 514.2 / CR 702.23a: Expiring `eid` on a state whose sole active effect is a Rampage pump
`(eid, .pump o.id (Int.ofNat delta) (Int.ofNat delta))` empties `activeEffects` and restores
`pumpOf o` to `(0, 0)`. -/
theorem applyContinuousEffectEvent_expired_rampagePump_restores (g : Game) (eid : EffectId)
    (o : GameObject) (delta : Nat)
    (heff : g.activeEffects = #[(eid, .pump o.id (Int.ofNat delta) (Int.ofNat delta))]) :
    let g' := g.applyContinuousEffectEvent (.expired eid (some (.pump o.id (Int.ofNat delta) (Int.ofNat delta))))
    g'.activeEffects = #[] ∧ g'.pumpOf o = (0, 0) := by
  have hfind : g.activeEffects.findIdx? (·.1 == eid) = some 0 := by
    simp [heff]
  have hact : (g.applyContinuousEffectEvent (.expired eid (some (.pump o.id (Int.ofNat delta) (Int.ofNat delta))))).activeEffects = #[] := by
    unfold applyContinuousEffectEvent
    dsimp only
    split
    next hnone => exact absurd (hnone.symm.trans hfind) (by simp)
    next idx hsome =>
      have hidx : idx = 0 := Option.some.inj (hsome.symm.trans hfind)
      subst hidx
      simp [heff]
  refine ⟨hact, ?_⟩
  have hnoPt : (g.applyContinuousEffectEvent (.expired eid (some (.pump o.id (Int.ofNat delta) (Int.ofNat delta))))).layerSummary.hasPtModify = false := by
    rw [layerSummary_eq_foldl_rp, hact]
    rfl
  unfold pumpOf
  rw [hnoPt]
  simp

end Game
end Mtg.Engine
