import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.InstallEffect
import Mtg.Engine.Game.Turns
import Mtg.Engine.Proofs.RulesBushidoLayer6

/-!
# CR 702.45 Bushido Trigger-Matching, Combat, Layer-7 & Cleanup Proofs (`Mtg.Engine.Proofs.RulesBushido`)

Re-exports `Mtg.Engine.Proofs.RulesBushidoLayer6` (CR 702.45a AST / `CountedKeyword.bushido` &
`ParamKeywordTag.counted .bushido` metadata & parsing / `KeywordTag` matching / `KeywordAbility.expand`
producing `bushidoTrigger n` / Layer-3 text-change invariance, CR 702.45b cumulative keyword
multiplicity & `expandedKeywordTriggers` bijection with `bushidoValues`, CR 122.1b absence of bushido
keyword counters, and CR 613.1f Layer-6 / LKI / face-down / snapshot consistency) and proves the full
CR 702.45a–b runtime trigger, combat, resolution, Layer 7c–7d P/T, and cleanup semantics
(`Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`, `Game/Combat.lean`,
`Game/Turns.lean`, `Game/State/ZoneReducers.lean`, `Game/Interpreter/InstallEffect.lean`,
`Game/Pumps.lean`, `Game/Layers/Layer7.lean`, `Game/Layers/Layer13.lean`, `Game/Event/Specs.lean`):

- **CR 702.45a / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 / CR 509.1g–h / CR 509.3a,c / CR 603.2 / CR 603.2c
  (Disjunct flattening, `BatchEventMask`, trigger pattern matching, and non-block exclusions)**:
  - `(bushidoTrigger n).pattern.flattenDisjuncts` splits `.or (.blocks (.sameAs .this)) (.becomesBlocked (.sameAs .this))`
    into two unconditional (`whenConds = #[]`), non-look-back (`usesLookBack = false`), non-attack
    (`isAttackTrigger = false`) atomic disjuncts: `.blocks (.sameAs .this)` and
    `.becomesBlocked (.sameAs .this)`.
  - `patternCouldMatchMask` tests `mask.hasBlock` for `.blocks (.sameAs .this)` and
    `mask.hasBecameBlocked` for `.becomesBlocked (.sameAs .this)`.
  - Exact iff characterizations of `(BatchEventMask.ofBatch batch hcl).hasBlock` and
    `(BatchEventMask.ofBatch batch hcl).hasBecameBlocked`: true iff `batch` contains a
    `.rules (.combat (.blockersDeclared _ _))` or `.rules (.combat (.becameBlocked _ _))` event
    respectively—so `attackersDeclared` (CR 508.1m / 508.3a), `remainedUnblocked` (CR 509.1h),
    `becameAttacking` (CR 508.4), and `removedFromCombat` (CR 506.4) activate neither Bushido
    disjunct.
  - Exact `evalTriggerPred` evaluation of `.sameAs .this` to `src.id == target.id` (for both
    `matchCtx? = none` and `some mc`), `applyBatchGrouping .perOccurrence` identity (CR 603.2c), and
    `matchAtomicPattern` reduction to `matchCombatPattern` on both disjuncts.
  - Exact `matchCombatPattern` characterizations for `.blocks (.sameAs .this)` (CR 702.45a /
    509.1g / 509.3a): on any `blockersDeclared p decls` event, `seenBlockers` deduplication ensures
    at most one hit for `src.id` even when `src` blocks multiple attackers simultaneously, producing
    `1` hit iff some `(blockerSnap, _)` in `decls` resolves to `src.id` and `0` hits otherwise; any
    non-`blockersDeclared` event produces `#[]`; and across any batch, the hit count equals the
    exact number of `blockersDeclared` events containing `src.id`.
  - Exact `matchCombatPattern` characterizations for `.becomesBlocked (.sameAs .this)` (CR 702.45a /
    509.1h / 509.3c): on a singleton `becameBlocked attackerSnap blockerIds` event, produces exactly
    one hit iff `blockerIds.size ≥ 1` (the `minBlockers = 1` threshold on
    `TriggerPattern.becomesBlocked (.sameAs .this)`, satisfied by every Declare Blockers
    `becameBlocked` event including multi-blocking with `blockerIds.size ≥ 2` per CR 509.3c) and
    the resolved attacker has `id = src.id`; produces `#[]` for other attackers, empty `blockerIds`,
    or any non-`becameBlocked` event; and across any batch, the hit count equals the exact number of
    matching `becameBlocked` events.
- **CR 702.45a–b / CR 113.6 / CR 508.3a / CR 509.3a,c / CR 603.2d / CR 603.4 / CR 800.4d
  (Zone scope, unconditional firing, trigger doubling, and departed-player filtering)**:
  - `(bushidoTrigger n).activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6) and
    unconditional `triggerConditionHolds = true` (CR 603.4).
  - CR 508.3a / 509.3a,c / 603.2d `extraTriggerCopies` theorems: non-battlefield non-emblem sources
    receive `0` extra copies; attack-trigger-only doublers (`.attackedWith ..`) contribute `0` extra
    copies on both `blockersDeclared` and `becameBlocked` (Bushido is NOT an attack trigger);
    event-agnostic permanent trigger doublers (`evPat? = none`) and active
    `.gameRule (.extraTrigger source.id extra) d` effects DO add `extra` copies on both
    `blockersDeclared` and `becameBlocked`.
  - CR 800.4d `enqueueWaitingTriggers` drops any waiting trigger whose controller is no longer in the
    game (`!g.stillInGame wt.controller`).
- **CR 506.4 / CR 509.1g–h / CR 702.26b (Battlefield eligibility & Declare Blockers state reducers)**:
  - `mem_battlefield_iff_bu` and `not_mem_battlefield_of_phasedOut_bu` (phased-out permanents are
    excluded from `g.battlefield` per CR 702.26b).
  - `applyCombatEvent` on singleton `.blockersDeclared` records `attackerId` in `status.blocking`
    (CR 509.1g); `.becameBlocked` sets `status.blocked = true` (CR 509.1h); `.remainedUnblocked` is
    the identity on `Game`; and `.removedFromCombat` clears `attackingTarget = none`,
    `blocking = #[]`, and `blocked = false` (CR 506.4).
- **CR 702.45a–b / CR 113.7a / CR 400.7 / CR 514.2 / CR 611.2a,c / CR 613.4c–d / CR 702.26b
  (Resolution effect installation, Layer 7c `+N/+N`, Layer 7d P/T switch & cleanup expiry)**:
  - Exact `execInstallEffect` reduction on `(bushidoTrigger n).effect.body`: when `src` is live on
    the battlefield (`src.isOnBattlefield = true`), runs `pumpPermanent cur (Int.ofNat n) (Int.ofNat n)`
    installing `ContinuousEffectSpec.pump cur.id (Int.ofNat n) (Int.ofNat n)` regardless of whether
    `src` still has Bushido or any abilities (CR 113.7a); when `src` has left the battlefield
    (CR 400.7) or phased out (CR 702.26b), installs no continuous effect and leaves `activeEffects`
    unchanged.
  - `layerSummary` preservation: pushing `(eid, .pump oid (Int.ofNat n) (Int.ofNat n))` sets
    `hasPtModify = true` while preserving every other `LayerSummary` flag.
  - Exact Layer 7c `Game.pumpOf` theorems: `(+Int.ofNat n, +Int.ofNat n)` on `o.id = oid`, `(0, 0)`
    on `o'.id ≠ oid`, `(0, 0)` for `Bushido 0`, additive accumulation across multiple resolved
    Bushido triggers `es` (CR 702.45b), and incremental additivity when pushing onto existing
    `.objects`-scoped `.untilEndOfTurn` pump/switch effects.
  - Exact Layer 7c + Layer 7d `snapshotPT` / `snapshotPower` / `snapshotToughness` / `power` /
    `toughness` theorems: Layer 7c applies `+N/+N` before Layer 7d P/T switches (CR 613.4c before
    CR 613.4d), yielding `(preP, preT)` on even switch counts and `(preT, preP)` on odd switch
    counts.
  - CR 514.2 cleanup expiry: `(ContinuousEffectSpec.pump oid (Int.ofNat n) (Int.ofNat n)).duration = .untilEndOfTurn`,
    `EffectDuration.untilEndOfTurn.endsAtCleanup = true`, `effectEndsAtCleanup` and `effectObject?`
    match both `expireObjectUntilEotEffects` and `Turns.clearEOT`'s cleanup predicate, and expiring
    `eid` removes the pump from `activeEffects` restoring `pumpOf` to `(0, 0)`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdBu : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdBu : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqEffectIdBu : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

namespace Game

/-! ### 5. CR 702.45a / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 / CR 509.1g–h / CR 509.3a,c / CR 603.2 — Disjunct Flattening, Batch Mask & Trigger Matching -/

/-- CR 702.45a / CR 509.3a,c: Flattening `bushidoTrigger n`'s `.or` pattern produces the exact two
unconditional atomic disjuncts `.blocks (.sameAs .this)` and `.becomesBlocked (.sameAs .this)` with
no outer `whenCond`s. -/
theorem bushidoTrigger_flattenDisjuncts (n : Nat) :
    (KeywordAbility.bushidoTrigger n).pattern.flattenDisjuncts =
      #[(.blocks (.sameAs .this), #[]), (.becomesBlocked (.sameAs .this), #[])] := rfl

/-- CR 702.45a / CR 509.3a,c: `flattenOr` splits `bushidoTrigger n`'s pattern into its exact
`.blocks (.sameAs .this)` and `.becomesBlocked (.sameAs .this)` branches. -/
theorem bushidoTrigger_flattenOr (n : Nat) :
    (KeywordAbility.bushidoTrigger n).pattern.flattenOr =
      #[.blocks (.sameAs .this), .becomesBlocked (.sameAs .this)] := rfl

/-- CR 702.45a / CR 508.3a / CR 509.3a,c / CR 603.10: Neither atomic disjunct of Bushido is a
look-back trigger or an attack trigger. -/
theorem bushido_disjuncts_flags :
    (TriggerPattern.blocks (.sameAs .this)).usesLookBack = false ∧
    (TriggerPattern.blocks (.sameAs .this)).isAttackTrigger = false ∧
    (TriggerPattern.becomesBlocked (.sameAs .this)).usesLookBack = false ∧
    (TriggerPattern.becomesBlocked (.sameAs .this)).isAttackTrigger = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- CR 702.45a / CR 509.1g / CR 509.3a: `patternCouldMatchMask` tests `m.hasBlock` for Bushido's
`"blocks"` disjunct `.blocks (.sameAs .this)`. -/
theorem patternCouldMatchMask_bushido_blocks (m : BatchEventMask) :
    patternCouldMatchMask m (.blocks (.sameAs .this)) = m.hasBlock := rfl

/-- CR 702.45a / CR 509.1h / CR 509.3c: `patternCouldMatchMask` tests `m.hasBecameBlocked` for
Bushido's `"becomes blocked"` disjunct `.becomesBlocked (.sameAs .this)`. -/
theorem patternCouldMatchMask_bushido_becomesBlocked (m : BatchEventMask) :
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = m.hasBecameBlocked := rfl

/-- CR 702.45a / CR 509.1g / CR 509.3a: A singleton `blockersDeclared` batch activates
`BatchEventMask.hasBlock` (matching Bushido's `"blocks"` disjunct), while leaving
`hasBecameBlocked`, `hasAttack`, `hasRemainedUnblocked`, `hasDamage`, `hasLifeLoss`, `hasCast`,
`hasZoneEnter`, and `hasZoneLeave` all `false`. -/
theorem batchEventMask_ofBatch_blockersDeclared_bu (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.blockersDeclared turn p decls cause] hcl
    m.hasBlock = true ∧
    patternCouldMatchMask m (.blocks (.sameAs .this)) = true ∧
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = false ∧
    m.hasAttack = false ∧
    m.hasRemainedUnblocked = false ∧
    m.hasDamage = false ∧
    m.hasLifeLoss = false ∧
    m.hasCast = false ∧
    m.hasZoneEnter = false ∧
    m.hasZoneLeave = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.45a / CR 509.1h / CR 509.3c: A singleton `becameBlocked` batch activates
`BatchEventMask.hasBecameBlocked` (matching Bushido's `"becomes blocked"` disjunct), while leaving
`hasBlock`, `hasAttack`, `hasRemainedUnblocked`, `hasDamage`, `hasLifeLoss`, `hasCast`,
`hasZoneEnter`, and `hasZoneLeave` all `false`. -/
theorem batchEventMask_ofBatch_becameBlocked_bu (turn : Nat) (eo : EventObject)
    (blockers : Array ObjectId) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.becameBlocked turn eo blockers cause] hcl
    m.hasBecameBlocked = true ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = true ∧
    m.hasBlock = false ∧
    patternCouldMatchMask m (.blocks (.sameAs .this)) = false ∧
    m.hasAttack = false ∧
    m.hasRemainedUnblocked = false ∧
    m.hasDamage = false ∧
    m.hasLifeLoss = false ∧
    m.hasCast = false ∧
    m.hasZoneEnter = false ∧
    m.hasZoneLeave = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 508.1m / CR 508.3a / CR 702.45a: Declaring attackers (`attackersDeclared`) sets neither `hasBlock` nor
`hasBecameBlocked`, so `patternCouldMatchMask` rejects both Bushido disjuncts at attacker
declaration time. -/
theorem batchEventMask_ofBatch_attackersDeclared_no_bushido (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.attackersDeclared p decls)) cause] hcl
    m.hasBlock = false ∧
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m (.blocks (.sameAs .this)) = false ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- CR 509.1h / CR 702.45a: Remaining unblocked (`remainedUnblocked`) sets neither `hasBlock` nor
`hasBecameBlocked`, so `patternCouldMatchMask` rejects both Bushido disjuncts for unblocked
attackers. -/
theorem batchEventMask_ofBatch_remainedUnblocked_no_bushido (turn : Nat) (eo : EventObject)
    (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.remainedUnblocked turn eo cause] hcl
    m.hasBlock = false ∧
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m (.blocks (.sameAs .this)) = false ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- CR 508.4 / CR 702.45a: Entering the battlefield attacking (`becameAttacking`, such as via
Myriad or Sneak) sets neither `hasBlock` nor `hasBecameBlocked`, so `patternCouldMatchMask` rejects
both Bushido disjuncts. -/
theorem batchEventMask_ofBatch_becameAttacking_no_bushido (turn : Nat) (eo : EventObject)
    (tgt : AttackTarget) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.becameAttacking eo tgt)) cause] hcl
    m.hasBlock = false ∧
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m (.blocks (.sameAs .this)) = false ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- CR 506.4 / CR 702.45a: Being removed from combat (`removedFromCombat`) sets neither `hasBlock`
nor `hasBecameBlocked`, so `patternCouldMatchMask` rejects both Bushido disjuncts. -/
theorem batchEventMask_ofBatch_removedFromCombat_no_bushido (turn : Nat) (eo : EventObject)
    (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.removedFromCombat eo)) cause] hcl
    m.hasBlock = false ∧
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m (.blocks (.sameAs .this)) = false ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

private def maskAddRuleSpecBu (m : BatchEventMask) : RulesEvent → BatchEventMask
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

private def maskStepSpecBu (m : BatchEventMask) (e : GameEvent) : BatchEventMask :=
  let m := if !e.countersPutInEvent.isEmpty then { m with hasCounters := true } else m
  match e.change with
  | .engine _ => m
  | .rules r => maskAddRuleSpecBu m r

private theorem maskAddRuleSpecBu_hasBlock (m : BatchEventMask) (r : RulesEvent) :
    (maskAddRuleSpecBu m r).hasBlock = true ↔
      m.hasBlock = true ∨ ∃ p decls, r = .combat (.blockersDeclared p decls) := by
  cases r with
  | zone z =>
    cases z with
    | created obj _ => dsimp only [maskAddRuleSpecBu]; split <;> simp
    | moved _ _ _ _ _ _ _ _ _ => simp [maskAddRuleSpecBu]
    | ceasedToExist snap => dsimp only [maskAddRuleSpecBu]; split <;> simp
  | permanent p =>
    cases p with
    | attached _ _ prev =>
      cases prev with
      | none => simp [maskAddRuleSpecBu]
      | some _ => dsimp only [maskAddRuleSpecBu]; split <;> simp
    | _ => simp [maskAddRuleSpecBu]
  | combat c =>
    cases c with
    | blockersDeclared p decls => simp [maskAddRuleSpecBu]
    | _ => simp [maskAddRuleSpecBu]
  | damage d => cases d <;> simp [maskAddRuleSpecBu]
  | life l => cases l <;> simp [maskAddRuleSpecBu]
  | cast c => cases c <;> simp [maskAddRuleSpecBu]
  | player p => cases p <;> simp [maskAddRuleSpecBu]
  | turn t => cases t <;> simp [maskAddRuleSpecBu]
  | stackObject s => cases s <;> simp [maskAddRuleSpecBu]
  | triggerQueue t => cases t <;> simp [maskAddRuleSpecBu]
  | continuousEffect _ => simp [maskAddRuleSpecBu]
  | delayedTrigger _ => simp [maskAddRuleSpecBu]

private theorem maskAddRuleSpecBu_hasBecameBlocked (m : BatchEventMask) (r : RulesEvent) :
    (maskAddRuleSpecBu m r).hasBecameBlocked = true ↔
      m.hasBecameBlocked = true ∨ ∃ eo blks, r = .combat (.becameBlocked eo blks) := by
  cases r with
  | zone z =>
    cases z with
    | created obj _ => dsimp only [maskAddRuleSpecBu]; split <;> simp
    | moved _ _ _ _ _ _ _ _ _ => simp [maskAddRuleSpecBu]
    | ceasedToExist snap => dsimp only [maskAddRuleSpecBu]; split <;> simp
  | permanent p =>
    cases p with
    | attached _ _ prev =>
      cases prev with
      | none => simp [maskAddRuleSpecBu]
      | some _ => dsimp only [maskAddRuleSpecBu]; split <;> simp
    | _ => simp [maskAddRuleSpecBu]
  | combat c =>
    cases c with
    | becameBlocked eo blks => simp [maskAddRuleSpecBu]
    | _ => simp [maskAddRuleSpecBu]
  | damage d => cases d <;> simp [maskAddRuleSpecBu]
  | life l => cases l <;> simp [maskAddRuleSpecBu]
  | cast c => cases c <;> simp [maskAddRuleSpecBu]
  | player p => cases p <;> simp [maskAddRuleSpecBu]
  | turn t => cases t <;> simp [maskAddRuleSpecBu]
  | stackObject s => cases s <;> simp [maskAddRuleSpecBu]
  | triggerQueue t => cases t <;> simp [maskAddRuleSpecBu]
  | continuousEffect _ => simp [maskAddRuleSpecBu]
  | delayedTrigger _ => simp [maskAddRuleSpecBu]

private theorem batchEventMask_ofBatch_eq_foldl_spec_bu (batch : Array GameEvent) (hcl : Bool) :
    BatchEventMask.ofBatch batch hcl =
      batch.toList.foldl maskStepSpecBu { hasControlLost := hcl } := by
  unfold BatchEventMask.ofBatch
  rw [← Array.foldl_toList]
  rfl

/-- CR 702.45a / CR 509.1g / CR 509.3a: Across ANY simultaneous batch of events,
`(BatchEventMask.ofBatch batch hcl).hasBlock = true` (equivalently
`patternCouldMatchMask ... (.blocks (.sameAs .this)) = true`) if and only if `batch` contains at
least one `.rules (.combat (.blockersDeclared _ _))` event. -/
theorem batchEventMask_ofBatch_hasBlock_iff (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasBlock = true ↔
      ∃ e ∈ batch, ∃ p decls, e.change = .rules (.combat (.blockersDeclared p decls)) := by
  rw [batchEventMask_ofBatch_eq_foldl_spec_bu]
  suffices ∀ (xs : List GameEvent) (m : BatchEventMask),
      (xs.foldl maskStepSpecBu m).hasBlock = true ↔
        m.hasBlock = true ∨
          ∃ e ∈ xs, ∃ p decls, e.change = .rules (.combat (.blockersDeclared p decls)) by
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
        (maskStepSpecBu m e).hasBlock = true ↔
          m.hasBlock = true ∨ ∃ p decls, e.change = .rules (.combat (.blockersDeclared p decls)) := by
      unfold maskStepSpecBu
      have hcnt : (if !e.countersPutInEvent.isEmpty then { m with hasCounters := true } else m).hasBlock =
          m.hasBlock := by
        split <;> rfl
      cases hch : e.change with
      | engine _ =>
        dsimp only
        rw [hcnt]
        simp
      | rules r =>
        dsimp only
        rw [maskAddRuleSpecBu_hasBlock, hcnt]
        simp
    rw [hstep]
    constructor
    · rintro ((hm | ⟨p, decls, h⟩) | ⟨e', he', p, decls, h⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨e, List.mem_cons_self, p, decls, h⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem e he', p, decls, h⟩
    · rintro (hm | ⟨e', he', p, decls, h⟩)
      · exact Or.inl (Or.inl hm)
      · rcases List.mem_cons.mp he' with rfl | hmem'
        · exact Or.inl (Or.inr ⟨p, decls, h⟩)
        · exact Or.inr ⟨e', hmem', p, decls, h⟩

/-- CR 702.45a / CR 509.1h / CR 509.3c: Across ANY simultaneous batch of events,
`(BatchEventMask.ofBatch batch hcl).hasBecameBlocked = true` (equivalently
`patternCouldMatchMask ... (.becomesBlocked (.sameAs .this)) = true`) if and only if `batch`
contains at least one `.rules (.combat (.becameBlocked _ _))` event. -/
theorem batchEventMask_ofBatch_hasBecameBlocked_iff (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasBecameBlocked = true ↔
      ∃ e ∈ batch, ∃ eo blks, e.change = .rules (.combat (.becameBlocked eo blks)) := by
  rw [batchEventMask_ofBatch_eq_foldl_spec_bu]
  suffices ∀ (xs : List GameEvent) (m : BatchEventMask),
      (xs.foldl maskStepSpecBu m).hasBecameBlocked = true ↔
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
        (maskStepSpecBu m e).hasBecameBlocked = true ↔
          m.hasBecameBlocked = true ∨ ∃ eo blks, e.change = .rules (.combat (.becameBlocked eo blks)) := by
      unfold maskStepSpecBu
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
        rw [maskAddRuleSpecBu_hasBecameBlocked, hcnt]
        simp
    rw [hstep]
    constructor
    · rintro ((hm | ⟨eo, blks, h⟩) | ⟨e', he', eo, blks, h⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨e, List.mem_cons_self, eo, blks, h⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem e he', eo, blks, h⟩
    · rintro (hm | ⟨e', he', eo, blks, h⟩)
      · exact Or.inl (Or.inl hm)
      · rcases List.mem_cons.mp he' with rfl | hmem'
        · exact Or.inl (Or.inr ⟨eo, blks, h⟩)
        · exact Or.inr ⟨e', hmem', eo, blks, h⟩

private theorem array_singleton_contains_objId_bu (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
  exact eq_comm

/-- CR 702.45a: Evaluating Bushido's trigger subject predicate `.sameAs .this` in `evalTriggerPred`
checks `src.id == target.id` for both `matchCtx? = none` and `matchCtx? = some mc`. -/
theorem evalTriggerPred_bushido_sameAs_this (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_bu src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_bu src.id target.id

/-- CR 603.2c / CR 702.45a: `applyBatchGrouping .perOccurrence` leaves trigger hits unchanged. -/
theorem applyBatchGrouping_perOccurrence_bu (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.45a / CR 509.3a: `matchAtomicPattern` on Bushido's `"blocks"` disjunct
`.blocks (.sameAs .this)` delegates directly to `matchCombatPattern` with `.perOccurrence`
grouping. -/
theorem matchAtomicPattern_bushido_blocks_eq_matchCombatPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (n : Nat) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl
        (KeywordAbility.bushidoTrigger n) (.blocks (.sameAs .this))
        controlLostList matchCtx? =
      matchCombatPattern post batch src srcCtrl .perOccurrence
        (.blocks (.sameAs .this)) (matchCtx? := matchCtx?) := by
  unfold matchAtomicPattern
  dsimp only [KeywordAbility.bushidoTrigger]
  exact applyBatchGrouping_perOccurrence_bu _

/-- CR 702.45a / CR 509.3c: `matchAtomicPattern` on Bushido's `"becomes blocked"` disjunct
`.becomesBlocked (.sameAs .this)` delegates directly to `matchCombatPattern` with `.perOccurrence`
grouping. -/
theorem matchAtomicPattern_bushido_becomesBlocked_eq_matchCombatPattern (pre : GameSnapshot)
    (post : Game) (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (n : Nat) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl
        (KeywordAbility.bushidoTrigger n) (.becomesBlocked (.sameAs .this))
        controlLostList matchCtx? =
      matchCombatPattern post batch src srcCtrl .perOccurrence
        (.becomesBlocked (.sameAs .this)) (matchCtx? := matchCtx?) := by
  unfold matchAtomicPattern
  dsimp only [KeywordAbility.bushidoTrigger]
  exact applyBatchGrouping_perOccurrence_bu _

/-- When `eo.id = some src.id`, `post.findObject? src.id = some src`, and `src.isOnBattlefield = true`,
`findTriggerEventObj post eo` resolves directly to `src`. -/
theorem findTriggerEventObj_of_live_on_battlefield_bu (post : Game) (eo : EventObject)
    (src : GameObject) (heo : eo.id = some src.id)
    (hfind : post.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true) :
    findTriggerEventObj post eo = src := by
  have hph : src.status.phasedOut = false := by
    unfold GameObject.isOnBattlefield at hbf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbf
    exact hbf.2
  unfold findTriggerEventObj
  simp [heo, hfind, hbf, hph]

private theorem forIn_list_foldl_id_bu {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

private theorem forIn_array_foldl_id_bu {α β : Type} (xs : Array α) (init : β) (f : β → α → β) :
    (forIn xs init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (xs.foldl f init) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact forIn_list_foldl_id_bu xs.toList init f

/-! #### 5a. CR 702.45a / CR 509.1g / CR 509.3a — `"Blocks"` Disjunct Matching (`.blocks (.sameAs .this)`) -/

/-- Step function for a single `(blockerSnap, attackerId)` entry inside `blockersDeclared`. -/
private def bushidoBlocksDeclStep (post : Game) (src : GameObject) (eIdx : Nat)
    (st : Array ObjectId × Array TriggerMatchPayload) (decl : EventObject × ObjectId) :
    Array ObjectId × Array TriggerMatchPayload :=
  let b := findTriggerEventObj post decl.1
  if !st.1.contains b.id then
    let seen' := st.1.push b.id
    let hits' :=
      if src.id == b.id then
        st.2.push {
          eventIdx := eIdx, cause := some b,
          causeController := (post.controllerOf b).orElse (fun _ => decl.1.controller),
          groupSourceId? := some b.id }
      else st.2
    (seen', hits')
  else st

/-- Accumulated hits from a single `GameEvent` under `.blocks (.sameAs .this)`. -/
private def bushidoBlocksEventStep (post : Game) (src : GameObject) (eIdx : Nat)
    (hits : Array TriggerMatchPayload) (e : GameEvent) : Array TriggerMatchPayload :=
  match e.change with
  | .rules (.combat (.blockersDeclared _ decls)) =>
    (decls.foldl (bushidoBlocksDeclStep post src eIdx) (#[], hits)).2
  | _ => hits

private theorem matchCombatPattern_bushido_blocks_eq_foldl (post : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchCombatPattern post batch src srcCtrl grouping
        (.blocks (.sameAs .this)) countIntoLk matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]? with
        | some e => bushidoBlocksEventStep post src i hits e
        | none => hits) #[] := by
  unfold matchCombatPattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_bu (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]? with
      | some e => bushidoBlocksEventStep post src i hits e
      | none => hits)
  dsimp only [pure, bind] at hfold ⊢
  rw [← hfold]
  congr 1
  · simp [Std.Legacy.Range.size]
  · funext eIdx hits
    cases batch[eIdx]? with
    | none => rfl
    | some e =>
      dsimp only [bushidoBlocksEventStep]
      cases hch : e.change with
      | engine _ => rfl
      | rules r =>
        cases r with
        | combat c =>
          cases c with
          | blockersDeclared p decls =>
            dsimp only
            have hinner :
                ∀ (xs : List (EventObject × ObjectId))
                  (seen : Array ObjectId) (hs : Array TriggerMatchPayload),
                  (forIn xs (hs, seen) (fun d r =>
                    let b := findTriggerEventObj post d.1
                    if !r.2.contains b.id then
                      let seen' := r.2.push b.id
                      if post.evalTriggerPred src srcCtrl b (.sameAs .this) (matchCtx? := matchCtx?) then
                        pure (ForInStep.yield (r.1.push {
                          eventIdx := eIdx, cause := some b,
                          causeController := (post.controllerOf b).orElse (fun _ => d.1.controller),
                          groupSourceId? := some b.id }, seen'))
                      else pure (ForInStep.yield (r.1, seen'))
                    else pure (ForInStep.yield (r.1, r.2))) : Id _) =
                  pure ((xs.foldl (bushidoBlocksDeclStep post src eIdx) (seen, hs)).2,
                        (xs.foldl (bushidoBlocksDeclStep post src eIdx) (seen, hs)).1) := by
              intro xs
              induction xs with
              | nil => intro seen hs; rfl
              | cons d rest ih =>
                intro seen hs
                simp only [List.forIn_cons, List.foldl_cons, bind, pure]
                dsimp only [bushidoBlocksDeclStep]
                rw [evalTriggerPred_bushido_sameAs_this (matchCtx? := matchCtx?)]
                by_cases hnot : (!seen.contains (findTriggerEventObj post d.1).id) = true
                · simp only [hnot, ↓reduceIte]
                  by_cases heq : (src.id == (findTriggerEventObj post d.1).id) = true
                  · simp only [heq, ↓reduceIte]
                    exact ih _ _
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
                    exact ih _ _
                · simp only [hnot, Bool.false_eq_true, ↓reduceIte]
                  exact ih _ _
            rw [← Array.forIn_toList, ← Array.foldl_toList]
            have hrun := hinner decls.toList #[] hits
            dsimp only [pure, bind] at hrun ⊢
            rw [hrun]
          | _ => rfl
        | _ => rfl

private theorem array_contains_objId_iff_bu (arr : Array ObjectId) (x : ObjectId) :
    arr.contains x = true ↔ x ∈ arr := by
  unfold Array.contains
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hbeq⟩
    rw [← beq_iff_eq.mp hbeq] at hy
    exact Array.mem_toList_iff.mp hy
  · intro hmem
    exact ⟨x, Array.mem_toList_iff.mpr hmem, beq_self_eq_true x⟩

/-- Invariant for `bushidoBlocksDeclStep`: once `src.id ∈ seen`, no further entries in `xs` can
push any additional hit; and before `src.id ∈ seen`, scanning `xs` appends `1` hit iff some entry
in `xs` resolves to `src.id`, and `0` hits otherwise (CR 509.3a). -/
private theorem bushidoBlocksDeclStep_foldl_size (post : Game) (src : GameObject) (eIdx : Nat)
    (xs : List (EventObject × ObjectId)) (seen : Array ObjectId) (hits : Array TriggerMatchPayload) :
    (xs.foldl (bushidoBlocksDeclStep post src eIdx) (seen, hits)).2.size =
      hits.size +
        if !seen.contains src.id && xs.any (fun d => src.id == (findTriggerEventObj post d.1).id)
        then 1 else 0 := by
  induction xs generalizing seen hits with
  | nil => simp
  | cons d rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    dsimp only [bushidoBlocksDeclStep]
    cases hseenB : seen.contains (findTriggerEventObj post d.1).id with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases hmatch : src.id = (findTriggerEventObj post d.1).id
      · have hbeq : (src.id == (findTriggerEventObj post d.1).id) = true := beq_iff_eq.mpr hmatch
        rw [← hmatch] at hseenB
        simp only [hseenB, hbeq, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · have hbeq : (src.id == (findTriggerEventObj post d.1).id) = false := beq_false_of_ne hmatch
        simp only [hbeq, Bool.false_or]
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      by_cases hmatch : src.id = (findTriggerEventObj post d.1).id
      · have hbeq : (src.id == (findTriggerEventObj post d.1).id) = true := beq_iff_eq.mpr hmatch
        have hseenSrcFalse : seen.contains src.id = false := by rw [hmatch]; exact hseenB
        have hseenSrcAfter : (seen.push (findTriggerEventObj post d.1).id).contains src.id = true := by
          rw [array_contains_objId_iff_bu, hmatch]
          exact Array.mem_push_self
        simp only [hbeq, ↓reduceIte, Bool.true_or, hseenSrcFalse, Bool.not_false, Bool.true_and]
        rw [ih]
        simp only [hseenSrcAfter, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Array.size_push, Nat.add_zero]
      · have hbeq : (src.id == (findTriggerEventObj post d.1).id) = false := beq_false_of_ne hmatch
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        rw [ih]
        have hseenEq : (seen.push (findTriggerEventObj post d.1).id).contains src.id =
            seen.contains src.id := by
          apply Bool.eq_iff_iff.mpr
          rw [array_contains_objId_iff_bu, array_contains_objId_iff_bu, Array.mem_push]
          exact ⟨fun h => h.resolve_right hmatch, Or.inl⟩
        rw [hseenEq]

private theorem bushidoBlocksDeclStep_foldl_eq_of_seen (post : Game) (src : GameObject) (eIdx : Nat)
    (xs : List (EventObject × ObjectId)) (seen : Array ObjectId) (hits : Array TriggerMatchPayload)
    (hseen : seen.contains src.id = true) :
    (xs.foldl (bushidoBlocksDeclStep post src eIdx) (seen, hits)).2 = hits := by
  induction xs generalizing seen with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.foldl_cons]
    dsimp only [bushidoBlocksDeclStep]
    cases hseenB : seen.contains (findTriggerEventObj post d.1).id with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih seen hseen
    | false =>
      have hne : (src.id == (findTriggerEventObj post d.1).id) = false := by
        apply beq_false_of_ne
        intro heq
        rw [← heq] at hseenB
        rw [hseen] at hseenB
        exact Bool.noConfusion hseenB
      have hseen' : (seen.push (findTriggerEventObj post d.1).id).contains src.id = true := by
        rw [array_contains_objId_iff_bu, Array.mem_push]
        exact Or.inl ((array_contains_objId_iff_bu seen src.id).mp hseen)
      simp only [Bool.not_false, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih _ hseen'

/-- CR 702.45a / CR 509.1g / CR 509.3a: On a singleton `blockersDeclared p decls` batch with ANY
number of blocking pairs in `decls` (including a creature blocking multiple attackers
simultaneously), `matchCombatPattern` for `.blocks (.sameAs .this)` produces `1` hit iff at least
one declared blocker in `decls` resolves to `src.id`, and `0` hits otherwise (CR 509.3a: blocking
multiple creatures triggers Bushido only once per combat). -/
theorem matchCombatPattern_bushido_blocks_singleton_size (post : Game) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool := false) (matchCtx? : Option TriggerMatchCtx := none) :
    (matchCombatPattern post #[GameEvent.blockersDeclared turn p decls cause] src srcCtrl grouping
        (.blocks (.sameAs .this)) countIntoLk matchCtx?).size =
      if decls.any (fun d => src.id == (findTriggerEventObj post d.1).id) then 1 else 0 := by
  rw [matchCombatPattern_bushido_blocks_eq_foldl]
  have hget : (#[GameEvent.blockersDeclared turn p decls cause] : Array GameEvent)[0]? =
      some (GameEvent.blockersDeclared turn p decls cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget]
  unfold bushidoBlocksEventStep
  dsimp only [GameEvent.blockersDeclared, GameEvent.change]
  rw [← Array.foldl_toList, bushidoBlocksDeclStep_foldl_size, ← Array.any_toList]
  simp

/-- CR 702.45a / CR 509.1g / CR 509.3a: Exact singleton hit when `src` is declared as a blocker in
`#[(blockerSnap, attackerId)]` (`findTriggerEventObj post blockerSnap = src`). -/
theorem matchAtomicPattern_bushido_blocks_singleton_self (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId) (blockerSnap : EventObject) (attackerId : ObjectId)
    (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres : findTriggerEventObj post blockerSnap = src) :
    let blkCtrl? := (post.controllerOf src).orElse (fun _ => blockerSnap.controller)
    matchAtomicPattern pre post #[GameEvent.blockersDeclared turn p #[(blockerSnap, attackerId)] cause]
        board src srcCtrl (KeywordAbility.bushidoTrigger n) (.blocks (.sameAs .this))
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some src,
          causeController := blkCtrl?,
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_bushido_blocks_eq_matchCombatPattern,
    matchCombatPattern_bushido_blocks_eq_foldl]
  have hget : (#[GameEvent.blockersDeclared turn p #[(blockerSnap, attackerId)] cause] : Array GameEvent)[0]? =
      some (GameEvent.blockersDeclared turn p #[(blockerSnap, attackerId)] cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget]
  unfold bushidoBlocksEventStep
  dsimp only [GameEvent.blockersDeclared, GameEvent.change]
  rw [← Array.foldl_toList]
  simp [bushidoBlocksDeclStep, hres]

/-- CR 702.45a / CR 509.3a: Once `src` is declared as a blocker in `(snap1, atk1)`
(`findTriggerEventObj post snap1 = src`), any additional entries in `rest` (including `src`
blocking a second or further attacker simultaneously) produce zero extra hits—so
`matchAtomicPattern` produces the exact same single hit as blocking one attacker (CR 509.3a). -/
theorem matchAtomicPattern_bushido_blocks_multi_attacker_once (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId) (snap1 : EventObject) (atk1 : ObjectId)
    (rest : Array (EventObject × ObjectId)) (cause : Option EventCause) (src : GameObject)
    (srcCtrl : PlayerId) (n : Nat) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres1 : findTriggerEventObj post snap1 = src) :
    let blkCtrl? := (post.controllerOf src).orElse (fun _ => snap1.controller)
    matchAtomicPattern pre post
        #[GameEvent.blockersDeclared turn p (#[(snap1, atk1)] ++ rest) cause]
        board src srcCtrl (KeywordAbility.bushidoTrigger n) (.blocks (.sameAs .this))
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some src,
          causeController := blkCtrl?,
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_bushido_blocks_eq_matchCombatPattern,
    matchCombatPattern_bushido_blocks_eq_foldl]
  have hget : (#[GameEvent.blockersDeclared turn p (#[(snap1, atk1)] ++ rest) cause] : Array GameEvent)[0]? =
      some (GameEvent.blockersDeclared turn p (#[(snap1, atk1)] ++ rest) cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget]
  unfold bushidoBlocksEventStep
  dsimp only [GameEvent.blockersDeclared, GameEvent.change]
  rw [← Array.foldl_toList, Array.toList_append]
  have hhead : (#[(snap1, atk1)] : Array (EventObject × ObjectId)).toList = [(snap1, atk1)] := rfl
  rw [hhead, List.singleton_append, List.foldl_cons]
  let hit : TriggerMatchPayload :=
    { eventIdx := 0, cause := some src,
      causeController := (post.controllerOf src).orElse (fun _ => snap1.controller),
      groupSourceId? := some src.id }
  have h1 : bushidoBlocksDeclStep post src 0 (#[], #[]) (snap1, atk1) = (#[src.id], #[hit]) := by
    simp [bushidoBlocksDeclStep, hres1, hit]
  rw [h1]
  have hseen : (#[src.id] : Array ObjectId).contains src.id = true := by
    rw [array_singleton_contains_objId_bu]
    exact beq_self_eq_true src.id
  exact bushidoBlocksDeclStep_foldl_eq_of_seen post src 0 rest.toList #[src.id] #[hit] hseen

/-- CR 702.45a / CR 509.3a: When no declared blocker in `decls` resolves to `src.id`,
`matchAtomicPattern` on `.blocks (.sameAs .this)` returns `#[]`. -/
theorem matchAtomicPattern_bushido_blocks_singleton_other (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId) (decls : Array (EventObject × ObjectId))
    (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hother : ∀ d ∈ decls, (findTriggerEventObj post d.1).id ≠ src.id) :
    matchAtomicPattern pre post #[GameEvent.blockersDeclared turn p decls cause] board src srcCtrl
        (KeywordAbility.bushidoTrigger n) (.blocks (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_bushido_blocks_eq_matchCombatPattern]
  have hsz := matchCombatPattern_bushido_blocks_singleton_size post turn p decls cause src srcCtrl
    .perOccurrence false matchCtx?
  have hany : decls.any (fun d => src.id == (findTriggerEventObj post d.1).id) = false := by
    rw [← Array.any_toList, List.any_eq_false]
    intro d hd hbeq
    exact hother d (Array.mem_toList_iff.mp hd) (beq_iff_eq.mp hbeq).symm
  rw [hany] at hsz
  simp only [Bool.false_eq_true, ↓reduceIte] at hsz
  exact Array.eq_empty_of_size_eq_zero hsz

/-- CR 702.45a / CR 506.4 / CR 508.1m / CR 508.4 / CR 509.1h: On any singleton batch whose event is NOT
`.rules (.combat (.blockersDeclared _ _))` (including `attackersDeclared`, `becameBlocked`,
`remainedUnblocked`, `becameAttacking`, and `removedFromCombat`), `matchCombatPattern` on
`.blocks (.sameAs .this)` returns `#[]`. -/
theorem matchCombatPattern_bushido_blocks_singleton_non_blockersDeclared (post : Game) (e : GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool := false) (matchCtx? : Option TriggerMatchCtx := none)
    (hnot : ∀ p decls, e.change ≠ .rules (.combat (.blockersDeclared p decls))) :
    matchCombatPattern post #[e] src srcCtrl grouping
        (.blocks (.sameAs .this)) countIntoLk matchCtx? = #[] := by
  rw [matchCombatPattern_bushido_blocks_eq_foldl]
  have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget]
  unfold bushidoBlocksEventStep
  cases hch : e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | combat c =>
      cases c with
      | blockersDeclared p decls => exact absurd hch (hnot p decls)
      | _ => rfl
    | _ => rfl

/-- CR 702.45a / CR 509.1g / CR 509.3a: Across ANY simultaneous `batch : Array GameEvent`,
`matchCombatPattern` on `.blocks (.sameAs .this)` produces exactly one hit for each
`.rules (.combat (.blockersDeclared _ decls))` event in `batch` containing at least one blocker
entry resolving to `src.id`, and zero hits for all other events. -/
theorem matchCombatPattern_bushido_blocks_batch_size (post : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool := false) (matchCtx? : Option TriggerMatchCtx := none) :
    (matchCombatPattern post batch src srcCtrl grouping
        (.blocks (.sameAs .this)) countIntoLk matchCtx?).size =
      (batch.filter fun e =>
        match e.change with
        | .rules (.combat (.blockersDeclared _ decls)) =>
          decls.any (fun d => src.id == (findTriggerEventObj post d.1).id)
        | _ => false).size := by
  rw [matchCombatPattern_bushido_blocks_eq_foldl]
  have hcount : ∀ (k start : Nat) (acc : Array TriggerMatchPayload),
      batch.size - start = k →
      ((List.range' start k 1).foldl (fun hits i =>
          match batch[i]? with
          | some e => bushidoBlocksEventStep post src i hits e
          | none => hits) acc).size =
        acc.size + ((batch.toList.drop start).filter fun e =>
          match e.change with
          | .rules (.combat (.blockersDeclared _ decls)) =>
            decls.any (fun d => src.id == (findTriggerEventObj post d.1).id)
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
      rw [hget]
      dsimp only [bushidoBlocksEventStep]
      cases hch : (batch.toList[start]'hltL).change with
      | engine _ => simp
      | rules r =>
        cases r with
        | combat c =>
          cases c with
          | blockersDeclared p decls =>
            dsimp only
            rw [← Array.foldl_toList, bushidoBlocksDeclStep_foldl_size]
            have hanyEq : decls.toList.any (fun d => src.id == (findTriggerEventObj post d.1).id) =
                decls.any (fun d => src.id == (findTriggerEventObj post d.1).id) :=
              Array.any_toList
            rw [hanyEq]
            by_cases hb : decls.any (fun d => src.id == (findTriggerEventObj post d.1).id) = true
            · simp only [hb, ↓reduceIte, Array.contains_empty, Bool.not_false, Bool.true_and,
                List.length_cons]
              omega
            · simp only [hb, Bool.false_eq_true, ↓reduceIte, Array.contains_empty, Bool.not_false,
                Bool.true_and, Nat.add_zero]
          | _ => simp
        | _ => simp
  have h0 := hcount batch.size 0 #[] (Nat.sub_zero batch.size)
  simp only [Array.size_empty, Nat.zero_add, List.drop_zero] at h0
  rw [h0, ← Array.length_toList, Array.toList_filter]

/-! #### 5b. CR 702.45a / CR 509.1h / CR 509.3c — `"Becomes Blocked"` Disjunct Matching (`.becomesBlocked (.sameAs .this)`) -/

/-- Step function for a single event index in `matchCombatPattern` for `.becomesBlocked (.sameAs .this)`. -/
private def bushidoBecomesBlockedHitAt (post : Game) (src : GameObject) (eIdx : Nat) (e : GameEvent) :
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

private theorem matchCombatPattern_bushido_becomesBlocked_eq_foldl (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchCombatPattern post batch src srcCtrl grouping
        (.becomesBlocked (.sameAs .this)) countIntoLk matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]?.bind (bushidoBecomesBlockedHitAt post src i) with
        | some h => hits.push h
        | none => hits) #[] := by
  unfold matchCombatPattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_bu (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]?.bind (bushidoBecomesBlockedHitAt post src i) with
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
      dsimp only [bushidoBecomesBlockedHitAt]
      cases hch : e.change with
      | engine _ => rfl
      | rules r =>
        cases r with
        | combat c =>
          cases c with
          | becameBlocked attackerSnap blockerIds =>
            dsimp only
            by_cases hsz : blockerIds.size ≥ 1
            · simp only [hsz, ↓reduceIte, evalTriggerPred_bushido_sameAs_this (matchCtx? := matchCtx?)]
              cases (src.id == (findTriggerEventObj post attackerSnap).id) <;> rfl
            · simp only [hsz, ↓reduceIte]
          | _ => rfl
        | _ => rfl

/-- CR 702.45a / CR 509.1h / CR 509.3c: On a singleton `becameBlocked attackerSnap blockerIds` batch,
`matchCombatPattern` for `.becomesBlocked (.sameAs .this)` produces exactly one hit iff
`blockerIds.size ≥ 1` (satisfied for any single or multi-blocker declaration in Declare Blockers,
triggering once even when blocked by multiple creatures per CR 509.3c) and the resolved attacker
`a` has `a.id = src.id`, and produces `#[]` otherwise. -/
theorem matchCombatPattern_bushido_becomesBlocked_singleton (post : Game) (turn : Nat)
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
  rw [matchCombatPattern_bushido_becomesBlocked_eq_foldl]
  have hget : (#[GameEvent.becameBlocked turn attackerSnap blockerIds cause] : Array GameEvent)[0]? =
      some (GameEvent.becameBlocked turn attackerSnap blockerIds cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold bushidoBecomesBlockedHitAt
  dsimp only [GameEvent.becameBlocked, GameEvent.change]
  by_cases hsz : blockerIds.size ≥ 1
  · cases hEq : (src.id == (findTriggerEventObj post attackerSnap).id) <;> simp [hsz]
  · simp [hsz]

/-- CR 702.45a / CR 509.1h / CR 509.3c: Corollary for a live blocked attacker `src` on `post`
(`findTriggerEventObj post attackerSnap = src`, `blockerIds.size ≥ 1` — whether blocked by 1
creature or multiple creatures): `matchAtomicPattern` for `.becomesBlocked (.sameAs .this)` produces
exactly one hit with `cause = some src`. -/
theorem matchAtomicPattern_bushido_becomesBlocked_singleton_self (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (attackerSnap : EventObject) (blockerIds : Array ObjectId)
    (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres : findTriggerEventObj post attackerSnap = src) (hblk : blockerIds.size ≥ 1) :
    let atkCtrl? := (post.controllerOf src).orElse (fun _ => attackerSnap.controller)
    matchAtomicPattern pre post #[GameEvent.becameBlocked turn attackerSnap blockerIds cause]
        board src srcCtrl (KeywordAbility.bushidoTrigger n) (.becomesBlocked (.sameAs .this))
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some src,
          causeController := atkCtrl?,
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_bushido_becomesBlocked_eq_matchCombatPattern,
    matchCombatPattern_bushido_becomesBlocked_singleton]
  simp [hres, hblk]

/-- CR 702.45a / CR 509.3c: Another attacker (`(findTriggerEventObj post attackerSnap).id ≠ src.id`)
becoming blocked never matches `src`'s `.becomesBlocked (.sameAs .this)` disjunct. -/
theorem matchAtomicPattern_bushido_becomesBlocked_singleton_other (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (attackerSnap : EventObject) (blockerIds : Array ObjectId)
    (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hne : (findTriggerEventObj post attackerSnap).id ≠ src.id) :
    matchAtomicPattern pre post #[GameEvent.becameBlocked turn attackerSnap blockerIds cause]
        board src srcCtrl (KeywordAbility.bushidoTrigger n) (.becomesBlocked (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_bushido_becomesBlocked_eq_matchCombatPattern,
    matchCombatPattern_bushido_becomesBlocked_singleton]
  have hbeq : (src.id == (findTriggerEventObj post attackerSnap).id) = false :=
    beq_false_of_ne (Ne.symm hne)
  simp [hbeq]

/-- Shared `minBlockers = 1` guard on `TriggerPattern.becomesBlocked (.sameAs .this)`: a
`becameBlocked` event with empty `blockerIds = #[]` yields `#[]`. (In Declare Blockers,
`Combat.declareBlockersWith` always emits non-empty `blockerIds` for each blocked attacker per
CR 509.1h.) -/
theorem matchAtomicPattern_bushido_becomesBlocked_empty_blockers (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (attackerSnap : EventObject) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchAtomicPattern pre post #[GameEvent.becameBlocked turn attackerSnap #[] cause]
        board src srcCtrl (KeywordAbility.bushidoTrigger n) (.becomesBlocked (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_bushido_becomesBlocked_eq_matchCombatPattern,
    matchCombatPattern_bushido_becomesBlocked_singleton]
  simp

/-- CR 702.45a / CR 506.4 / CR 508.1m / CR 508.4 / CR 509.1g–h: On any singleton batch whose event is NOT
`.rules (.combat (.becameBlocked _ _))` (including `attackersDeclared`, `blockersDeclared`,
`remainedUnblocked`, `becameAttacking`, and `removedFromCombat`), `matchCombatPattern` on
`.becomesBlocked (.sameAs .this)` returns `#[]`. -/
theorem matchCombatPattern_bushido_becomesBlocked_singleton_non_becameBlocked (post : Game)
    (e : GameEvent) (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool := false) (matchCtx? : Option TriggerMatchCtx := none)
    (hnot : ∀ eo blks, e.change ≠ .rules (.combat (.becameBlocked eo blks))) :
    matchCombatPattern post #[e] src srcCtrl grouping
        (.becomesBlocked (.sameAs .this)) countIntoLk matchCtx? = #[] := by
  rw [matchCombatPattern_bushido_becomesBlocked_eq_foldl]
  have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold bushidoBecomesBlockedHitAt
  cases hch : e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | combat c =>
      cases c with
      | becameBlocked eo blks => exact absurd hch (hnot eo blks)
      | _ => rfl
    | _ => rfl

/-- CR 702.45a / CR 509.1h / CR 509.3c: Across ANY simultaneous `batch : Array GameEvent`,
`matchCombatPattern` on `.becomesBlocked (.sameAs .this)` produces exactly one hit for each
`.rules (.combat (.becameBlocked eo blks))` event in `batch` with `blks.size ≥ 1` whose resolved
attacker has `id = src.id`, and zero hits for all other events. -/
theorem matchCombatPattern_bushido_becomesBlocked_batch_size (post : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool := false) (matchCtx? : Option TriggerMatchCtx := none) :
    (matchCombatPattern post batch src srcCtrl grouping
        (.becomesBlocked (.sameAs .this)) countIntoLk matchCtx?).size =
      (batch.filter fun e =>
        match e.change with
        | .rules (.combat (.becameBlocked eo blks)) =>
          decide (blks.size ≥ 1) && (src.id == (findTriggerEventObj post eo).id)
        | _ => false).size := by
  rw [matchCombatPattern_bushido_becomesBlocked_eq_foldl]
  have hcount : ∀ (k start : Nat) (acc : Array TriggerMatchPayload),
      batch.size - start = k →
      ((List.range' start k 1).foldl (fun hits i =>
          match batch[i]?.bind (bushidoBecomesBlockedHitAt post src i) with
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
      unfold bushidoBecomesBlockedHitAt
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

/-! ### 6. CR 702.45a–b / CR 113.6 / CR 508.3a / CR 509.3a,c / CR 603.2d / CR 603.4 / CR 800.4d — Zone Scope, Unconditional Firing, Doubling & Departed Players -/

/-- CR 113.6 / CR 702.45a: `bushidoTrigger n` is active exclusively on the battlefield. -/
theorem bushidoTrigger_activeZones_contains_iff (n : Nat) (zk : ZoneKind) :
    (KeywordAbility.bushidoTrigger n).activeZones.contains zk = true ↔ zk = .battlefield := by
  change (#[ZoneKind.battlefield]).contains zk = true ↔ zk = .battlefield
  cases zk <;> (simp [Array.contains]; rfl)

/-- CR 702.45a / CR 603.4: `bushidoTrigger n` has no intervening-`"if"` condition, no outer `when`
conditions, and no optional-once-each-turn guard, so `triggerConditionHolds` is unconditionally
`true` (both on triggering and on resolution). -/
theorem triggerConditionHolds_bushido (g : Game) (controller : PlayerId) (n : Nat)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller (KeywordAbility.bushidoTrigger n) cause source causeController = true := by
  unfold triggerConditionHolds
  simp [KeywordAbility.bushidoTrigger, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.26b: A non-battlefield (or phased-out) non-emblem permanent receives `0`
extra trigger copies from `Game.extraTriggerCopies`. -/
theorem extraTriggerCopies_nonBattlefield_nonEmblem_bu (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 := by
  unfold extraTriggerCopies
  simp [hnotBf, hnotEmb]

private theorem activeEffects_extraTrigger_zero_bu (g : Game) (source : GameObject)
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

/-- CR 508.3a / CR 509.3a / CR 603.2d / CR 702.45a: An attack-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount thisCombatOnly)) incEmb)`)
contributes `0` extra trigger copies when the triggering event is `GameEvent.blockersDeclared`—
because Bushido is a Declare Blockers trigger, NOT an attack trigger. -/
theorem extraTriggerCopies_blockersDeclared_attackDoubler_zero (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (cause : Option EventCause)
    (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred) (minCount : Nat)
    (thisCombatOnly : Bool) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.attackedWith pred minCount thisCombatOnly)) incEmb))])
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.blockersDeclared turn p decls cause))
      (matchedPat? := some (.blocks (.sameAs .this))) = 0 := by
  unfold extraTriggerCopies
  simp only [hsrcBf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hperms,
    GameEvent.blockersDeclared]
  have h2 := activeEffects_extraTrigger_zero_bu g source hnoEff
  have hadd0 : ∀ (a b : Nat), a = 0 → b = 0 → a + b = 0 := by intro a b ha hb; omega
  refine hadd0 _ _ ?_ h2
  simp only [← Array.foldl_toList]
  simp [hstat, RuleModification.flatten, GameEvent.change]

/-- CR 508.3a / CR 509.3c / CR 603.2d / CR 702.45a: An attack-trigger-only doubler static
contributes `0` extra trigger copies when the triggering event is `GameEvent.becameBlocked`—
because Bushido is a Declare Blockers trigger, NOT an attack trigger. -/
theorem extraTriggerCopies_becameBlocked_attackDoubler_zero (g : Game) (controller : PlayerId)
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
  have h2 := activeEffects_extraTrigger_zero_bu g source hnoEff
  have hadd0 : ∀ (a b : Nat), a = 0 → b = 0 → a + b = 0 := by intro a b ha hb; omega
  refine hadd0 _ _ ?_ h2
  simp only [← Array.foldl_toList]
  simp [hstat, RuleModification.flatten, GameEvent.change]

/-- CR 603.2d / CR 702.45a: An event-agnostic permanent trigger doubler static
(`.trigger (.extraTrigger sc extra none incEmb)`) whose scope matches battlefield permanent `source`
adds at least `extra` extra trigger copies on `GameEvent.blockersDeclared` and on
`GameEvent.becameBlocked`. -/
theorem extraTriggerCopies_bushido_unfilteredDoubler_adds (g : Game)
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

/-- CR 603.2d / CR 702.45a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies to `g.extraTriggerCopies`
for a battlefield permanent `source` (covering both `blockersDeclared` and `becameBlocked`). -/
theorem extraTriggerCopies_bushido_activeEffect_adds (g : Game)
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

/-- CR 800.4d / CR 702.45a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when
all candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop_bu (g : Game) (wts : Array WaitingTrigger)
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

/-! ### 7. CR 506.4 / CR 509.1g–h / CR 702.26b — Battlefield Eligibility & Declare Blockers State Reducers -/

/-- CR 110.1 / CR 702.26b: An object belongs to `g.battlefield` iff it belongs to
`g.zoneObjects .battlefield` and is not phased out. -/
theorem mem_battlefield_iff_bu (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 110.1 / CR 702.26b: Phased-out permanents are excluded from `g.battlefield`. -/
theorem not_mem_battlefield_of_phasedOut_bu (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_bu]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

/-- CR 509.1g / CR 702.45a: Applying a singleton `CombatEvent.blockersDeclared p #[(blocker, attackerId)]`
to a blocker found at index `i` in `g.objects` records `attackerId` in `status.blocking` (without
duplicating an already-present `attackerId`). -/
theorem applyCombatEvent_blockersDeclared_singleton_records_blocking (g : Game) (p : PlayerId)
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
    exact (array_contains_objId_iff_bu _ attackerId).mp hcont
  · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
    exact Array.mem_push_self

/-- CR 509.1h / CR 702.45a: Applying `CombatEvent.becameBlocked` to an attacker found at index `i`
in `g.objects` sets its `status.blocked` to `true`. -/
theorem applyCombatEvent_becameBlocked_sets_blocked_bu (g : Game) (eo : EventObject)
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
theorem applyCombatEvent_remainedUnblocked_bu (g : Game) (eo : EventObject) :
    g.applyCombatEvent (.remainedUnblocked eo) = g := rfl

/-- CR 509.1h: `applyRulesEvent` on `.combat (.remainedUnblocked eo)` leaves `Game` unchanged. -/
theorem applyRulesEvent_remainedUnblocked_bu (g : Game) (eo : EventObject)
    (evIdx? : Option Nat := none) :
    g.applyRulesEvent (.combat (.remainedUnblocked eo)) evIdx? = g := rfl

/-- CR 506.4: Applying `CombatEvent.removedFromCombat` to an object at index `i` in `g.objects`
clears `attackingTarget = none`, `blocking = #[]`, and `blocked = false`. -/
theorem applyCombatEvent_removedFromCombat_clears_combat_bu (g : Game) (eo : EventObject)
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

/-! ### 8. CR 702.45a–b / CR 113.7a / CR 400.7 / CR 514.2 / CR 611.2a,c / CR 613.4c–d / CR 702.26b — Resolution, Layer 7c–7d & Cleanup Expiry -/

/-- CR 702.45a / CR 611.2a: Evaluating `DurationExpr.untilEndOfTurn` always produces
`some .untilEndOfTurn`. -/
theorem evalDuration_untilEndOfTurn_bu (g : Game) (env : EvalEnv) :
    EvalExpr.evalDuration g env .untilEndOfTurn = some .untilEndOfTurn := rfl

/-- CR 702.45a: Evaluating a constant integer `ValueExpr.const z` yields `z`. -/
theorem evalValue_const_bu (g : Game) (env : EvalEnv) (z : Int) :
    EvalExpr.evalValue g env (.const z) = z := rfl

/-- CR 702.45a / CR 611.2c / CR 613.4c: `ContinuousEffectSpec.pump oid (Int.ofNat n) (Int.ofNat n)`
is the exact object-locked `.layered (.objects #[oid]) (.ptModify (Int.ofNat n) (Int.ofNat n)) .untilEndOfTurn`
continuous effect. -/
theorem pump_bushido_spec (oid : ObjectId) (n : Nat) :
    ContinuousEffectSpec.pump oid (Int.ofNat n) (Int.ofNat n) =
      .layered (.objects #[oid]) (.ptModify (Int.ofNat n) (Int.ofNat n)) .untilEndOfTurn := rfl

/-- CR 702.45a / CR 113.7a: When `env.lkiObjects = #[]`, `env.lookBackState? = none`,
`env.sourceId = some sid`, and `g.findLiveSourceObject? sid = some src`, resolving `.this` via
`resolveLiveObjects` yields `#[src]`. -/
theorem resolveLiveObjects_this_live_bu (g : Game) (env : EvalEnv) (sid : ObjectId)
    (src : GameObject)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src) :
    resolveLiveObjects g env .this = #[src] := by
  unfold resolveLiveObjects EvalExpr.evalObjects EvalExpr.evalObjectsWith
  change (EvalExpr.resolveRefViewsWith EvalExpr.fullOps g env .this).filterMap ObjectView.live? = #[src]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps EvalExpr.resolveObjectView? EvalExpr.boardState
  simp [hlki, hlb, hsid, hlive, ObjectView.live?]

/-- CR 400.7 / CR 702.45a: When `env.lkiObjects = #[]`, `env.lookBackState? = none`,
`env.sourceId = some sid`, and `g.findLiveSourceObject? sid = none` (the creature has left the
game/zone so only LKI exists), `resolveLiveObjects g env .this = #[]`. -/
theorem resolveLiveObjects_this_departed_bu (g : Game) (env : EvalEnv) (sid : ObjectId)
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

/-- CR 702.45a: The instruction body of `bushidoTrigger n` is
`.installEffect (.applyContinuous .untilEndOfTurn .this (.modifyPT (.const (Int.ofNat n)) (.const (Int.ofNat n))))`. -/
theorem bushidoTrigger_body_eq (n : Nat) :
    (KeywordAbility.bushidoTrigger n).effect.body =
      .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT (.const (Int.ofNat n)) (.const (Int.ofNat n)))) := rfl

/-- CR 702.45a / CR 113.7a / CR 611.2a,c: Resolving `bushidoTrigger n`'s `InstallEffectOp` when
the source creature `src` is live on the battlefield (`src.isOnBattlefield = true`, with no
trigger-LKI override for `sid`) executes `pumpPermanent cur (Int.ofNat n) (Int.ofNat n)` inside a
single batch and returns `succeeded = true`—with NO check that `src` still has Bushido, any
abilities, or creature type on resolution (CR 113.7a / 700.7). -/
theorem execInstallEffect_bushido_live (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (src : GameObject) (n : Nat)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this
          (.modifyPT (.const (Int.ofNat n)) (.const (Int.ofNat n)))) =
      (g.withBatch (some (interpCause g ctx)) (fun g' =>
        match g'.findObject? src.id with
        | some cur =>
          if cur.isOnBattlefield then g'.pumpPermanent cur (Int.ofNat n) (Int.ofNat n) else g'
        | none => g'),
       some { objects := #[src.id], movedCount := 1, succeeded := true }) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvSid : (interpEnv g ctx).sourceId = some sid := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsid]
  have hres : resolveLiveObjects g (interpEnv g ctx) .this = #[src] :=
    resolveLiveObjects_this_live_bu g (interpEnv g ctx) sid src hEnvLki hEnvLb hEnvSid hlive
  have hfilt : (#[src] : Array GameObject).filter (·.isOnBattlefield) = #[src] := by
    simp [hbf]
  rw [execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_this_ne g ctx
    (Int.ofNat n) (Int.ofNat n) (by omega)]
  dsimp only
  rw [hres, hfilt]
  have hemp : (#[src] : Array GameObject).isEmpty = false := rfl
  have hsz : (#[src] : Array GameObject).size = 1 := rfl
  have hmap : (#[src] : Array GameObject).map (·.id) = #[src.id] := by simp
  rw [hemp, hsz, hmap]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  rfl

/-- CR 400.7 / CR 702.45a: Resolving `bushidoTrigger n`'s `InstallEffectOp` when the source
creature has left the battlefield (`g.findLiveSourceObject? sid = none`) installs NO continuous
effect (`activeEffects` unchanged) and logs `"The source is no longer in play"`. -/
theorem execInstallEffect_bushido_departed (g : Game) (ctx : InterpCtx) (sid : ObjectId) (n : Nat)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hnone : g.findLiveSourceObject? sid = none) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this
          (.modifyPT (.const (Int.ofNat n)) (.const (Int.ofNat n)))) =
      (g.logMsg "The source is no longer in play", none) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvSid : (interpEnv g ctx).sourceId = some sid := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsid]
  have hres : resolveLiveObjects g (interpEnv g ctx) .this = #[] :=
    resolveLiveObjects_this_departed_bu g (interpEnv g ctx) sid hEnvLki hEnvLb hEnvSid hnone
  rw [execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_this_ne g ctx
    (Int.ofNat n) (Int.ofNat n) (by omega)]
  simp [hres]

/-- CR 400.7 / CR 702.26b / CR 702.45a: Resolving `bushidoTrigger n`'s `InstallEffectOp` when the
source creature is no longer phased in on the battlefield (`src.isOnBattlefield = false`, covering
both non-battlefield zones per CR 400.7 and phased-out permanents per CR 702.26b) installs NO
continuous effect and logs `"The source is no longer in play"`. -/
theorem execInstallEffect_bushido_not_on_battlefield (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (src : GameObject) (n : Nat)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hnotBf : src.isOnBattlefield = false) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this
          (.modifyPT (.const (Int.ofNat n)) (.const (Int.ofNat n)))) =
      (g.logMsg "The source is no longer in play", none) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvSid : (interpEnv g ctx).sourceId = some sid := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsid]
  have hres : resolveLiveObjects g (interpEnv g ctx) .this = #[src] :=
    resolveLiveObjects_this_live_bu g (interpEnv g ctx) sid src hEnvLki hEnvLb hEnvSid hlive
  rw [execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_this_ne g ctx
    (Int.ofNat n) (Int.ofNat n) (by omega)]
  simp [hres, hnotBf]

/-- CR 702.45a / CR 611.2a / CR 613.4c: `Game.pumpPermanent o (Int.ofNat n) (Int.ofNat n)` (with
default `trample := false`) creates `ContinuousEffectSpec.pump o.id (Int.ofNat n) (Int.ofNat n)`
and logs the `+N/+N until end of turn` message. -/
theorem pumpPermanent_bushido_eq (g : Game) (o : GameObject) (n : Nat) :
    g.pumpPermanent o (Int.ofNat n) (Int.ofNat n) =
      let g1 := g.createEffect (.pump o.id (Int.ofNat n) (Int.ofNat n))
      g1.logMsg s!"{g1.name o} gets {signedStat (Int.ofNat n)}/{signedStat (Int.ofNat n)} until end of turn" := by
  unfold pumpPermanent
  simp [toString]

/-- CR 702.45a / CR 611.2a: Applying `ContinuousEffectEvent.created eid (.pump oid (Int.ofNat n) (Int.ofNat n))`
pushes `(eid, .pump oid (Int.ofNat n) (Int.ofNat n))` onto `g.activeEffects`. -/
theorem applyContinuousEffectEvent_created_bushidoPump (g : Game) (eid : EffectId)
    (oid : ObjectId) (n : Nat) :
    (g.applyContinuousEffectEvent (.created eid (.pump oid (Int.ofNat n) (Int.ofNat n)))).activeEffects =
      g.activeEffects.push (eid, .pump oid (Int.ofNat n) (Int.ofNat n)) := rfl

/-- CR 611.2c / CR 702.45a: An `.objects #[oid]` continuous effect scope matches `o` iff
`oid == o.id` (completely independent of controller, creature type, keywords, or phasing lock). -/
theorem scopeMatches_objects_singleton_bu (g : Game) (oid : ObjectId) (o : GameObject)
    (eid? : Option EffectId := none) (dur? : Option EffectDuration := none) :
    g.scopeMatches (.objects #[oid]) o eid? dur? = (oid == o.id) := by
  unfold scopeMatches
  exact array_singleton_contains_objId_bu oid o.id

/-- CR 611.2a / CR 702.45a: `EffectDuration.untilEndOfTurn` is always active while present in
`g.activeEffects`. -/
theorem durationActive_untilEndOfTurn_bu (g : Game) :
    g.durationActive .untilEndOfTurn = true := rfl

private def layerSummaryStepBu (ls : LayerSummary) (s : ContinuousEffectSpec) : LayerSummary :=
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

private theorem layerSummary_eq_foldl_bu (g : Game) :
    g.layerSummary =
      g.activeEffects.foldl (fun ls (_, s) => layerSummaryStepBu ls s) {} := by
  unfold Game.layerSummary
  by_cases hemp : g.activeEffects.isEmpty = true
  · have hnil : g.activeEffects = #[] := Array.isEmpty_iff.mp hemp
    simp [hnil]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hf : (forIn g.activeEffects ({} : LayerSummary)
        (fun p ls => pure (ForInStep.yield (layerSummaryStepBu ls p.2))) : Id LayerSummary) =
        pure (g.activeEffects.foldl (fun ls (_, s) => layerSummaryStepBu ls s) {}) :=
      forIn_array_foldl_id_bu g.activeEffects {} (fun ls p => layerSummaryStepBu ls p.2)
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
          pure (ForInStep.yield (layerSummaryStepBu ls p.2)) := by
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
          dsimp only [layerSummaryStepBu]
          split <;> rfl
        | _ => rfl
      | _ => rfl
    dsimp only [Id.run, bind, pure] at hf ⊢
    rw [← hf]
    congr 1
    funext p ls
    exact hbody p ls

/-- CR 702.45a / CR 613.4c: Pushing a Bushido `+N/+N` pump effect onto `g.activeEffects` sets
`layerSummary.hasPtModify := true` and leaves every other `LayerSummary` flag unchanged. -/
theorem layerSummary_push_bushidoPump (g : Game) (eid : EffectId) (oid : ObjectId) (n : Nat) :
    ({ g with activeEffects := g.activeEffects.push (eid, .pump oid (Int.ofNat n) (Int.ofNat n)) }).layerSummary =
      { g.layerSummary with hasPtModify := true } := by
  rw [layerSummary_eq_foldl_bu, layerSummary_eq_foldl_bu, Array.foldl_push]
  rfl

/-- CR 613.4c: LKI snapshots always have `pumpOf = (0, 0)`. -/
theorem pumpOf_lkiSnapshot_bu (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.pumpOf o = (0, 0) := by
  unfold pumpOf
  simp [hlki]

private theorem layerSummaryStepBu_hasPtModify_mono (ls : LayerSummary) (s : ContinuousEffectSpec)
    (h : ls.hasPtModify = true) :
    (layerSummaryStepBu ls s).hasPtModify = true := by
  cases s with
  | layered sc eff d =>
    cases eff with
    | ptCda c => cases c <;> simp [layerSummaryStepBu, h]
    | _ => simp [layerSummaryStepBu, h]
  | permission _ pr _ =>
    cases pr <;> simp [layerSummaryStepBu, h]
  | gameRule gr _ =>
    cases gr with
    | cantHaveKeywords _ _ kws =>
      dsimp only [layerSummaryStepBu]
      split <;> simp [h]
    | _ => simp [layerSummaryStepBu, h]
  | _ => simp [layerSummaryStepBu, h]

private theorem layerSummary_hasPtModify_of_mem_bushidoPump (g : Game) (eid : EffectId)
    (oid : ObjectId) (n : Nat)
    (hmem : (eid, ContinuousEffectSpec.pump oid (Int.ofNat n) (Int.ofNat n)) ∈ g.activeEffects) :
    g.layerSummary.hasPtModify = true := by
  rw [layerSummary_eq_foldl_bu, ← Array.foldl_toList]
  have hmemL := Array.mem_toList_iff.mpr hmem
  suffices ∀ (xs : List (EffectId × ContinuousEffect)) (ls : LayerSummary),
      (eid, ContinuousEffectSpec.pump oid (Int.ofNat n) (Int.ofNat n)) ∈ xs →
      (xs.foldl (fun acc (_, s) => layerSummaryStepBu acc s) ls).hasPtModify = true from
    this g.activeEffects.toList {} hmemL
  have hkeep : ∀ (xs : List (EffectId × ContinuousEffect)) (ls : LayerSummary),
      ls.hasPtModify = true →
      (xs.foldl (fun acc (_, s) => layerSummaryStepBu acc s) ls).hasPtModify = true := by
    intro xs
    induction xs with
    | nil => intro ls h; exact h
    | cons p rest ih =>
      intro ls h
      simp only [List.foldl_cons]
      exact ih _ (layerSummaryStepBu_hasPtModify_mono ls p.2 h)
  intro xs
  induction xs with
  | nil => intro _ h; cases h
  | cons p rest ih =>
    intro ls h
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact hkeep rest _ rfl
    · exact ih _ hrest

/-- CR 702.45a / CR 613.4c: A single active Bushido `+N/+N` pump on `o.id` contributes exactly
`(Int.ofNat n, Int.ofNat n)` to `g.pumpOf o`. -/
theorem pumpOf_singleton_bushido_self (g : Game) (eid : EffectId) (o : GameObject) (n : Nat)
    (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = #[(eid, .pump o.id (Int.ofNat n) (Int.ofNat n))]) :
    g.pumpOf o = (Int.ofNat n, Int.ofNat n) := by
  have hpt : g.layerSummary.hasPtModify = true :=
    layerSummary_hasPtModify_of_mem_bushidoPump g eid o.id n (by simp [heff])
  unfold pumpOf
  simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, heff]
  rw [← Array.foldl_toList]
  simp [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_bu, durationActive_untilEndOfTurn_bu]

/-- CR 702.45a / CR 613.4c: A single active Bushido `+N/+N` pump on `oid` contributes `(0, 0)` to
any other creature `o'` with `o'.id ≠ oid`. -/
theorem pumpOf_singleton_bushido_other (g : Game) (eid : EffectId) (oid : ObjectId)
    (o' : GameObject) (n : Nat) (hne : oid ≠ o'.id)
    (heff : g.activeEffects = #[(eid, .pump oid (Int.ofNat n) (Int.ofNat n))]) :
    g.pumpOf o' = (0, 0) := by
  unfold pumpOf
  by_cases hskip : (o'.isLkiSnapshot || !g.layerSummary.hasPtModify) = true
  · simp [hskip]
  · simp only [hskip, heff]
    rw [← Array.foldl_toList]
    simp [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_bu,
      durationActive_untilEndOfTurn_bu, beq_false_of_ne hne]

/-- CR 702.45a / CR 613.4c: `Bushido 0` resolves its pump effect with `(0, 0)` P/T delta. -/
theorem pumpOf_singleton_bushido_zero (g : Game) (eid : EffectId) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = #[(eid, .pump o.id 0 0)]) :
    g.pumpOf o = (0, 0) := by
  simpa using pumpOf_singleton_bushido_self g eid o 0 hnotLki heff

/-- CR 702.45b / CR 613.4c: Multiple resolved Bushido triggers `es : Array (EffectId × Nat)` on
`oid` (from multiple identical or distinct instances of Bushido, including `Bushido 0`) accumulate
additively into `(Int.ofNat sum, Int.ofNat sum)` on `o` when `o.id = oid`, and `(0, 0)` on any
other object `o'` with `o'.id ≠ oid`. -/
theorem pumpOf_bushido_multi (g : Game) (oid : ObjectId) (o : GameObject)
    (es : Array (EffectId × Nat)) (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = es.map fun (eid, n) =>
      (eid, ContinuousEffectSpec.pump oid (Int.ofNat n) (Int.ofNat n))) :
    g.pumpOf o =
      if oid == o.id then
        let total := Int.ofNat (es.foldl (fun acc (_, n) => acc + n) 0)
        (total, total)
      else (0, 0) := by
  by_cases hemp : es.isEmpty = true
  · have hnil : es = #[] := Array.isEmpty_iff.mp hemp
    have hact : g.activeEffects = #[] := by simp [heff, hnil]
    have hnoPt : g.layerSummary.hasPtModify = false := by
      rw [layerSummary_eq_foldl_bu, hact]; rfl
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
      layerSummary_hasPtModify_of_mem_bushidoPump g es[0].1 oid es[0].2 hmem0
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
        simp [scopeMatches_objects_singleton_bu, durationActive_untilEndOfTurn_bu]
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

/-- Predicate for active effects whose `scopeMatches` and `durationActive` are purely object-locked
and `.untilEndOfTurn` (covering `.pump` and `.ptSwitch` effects), so appending a Bushido pump
effect leaves their `pumpOf` and `switchCnt` evaluations unchanged. -/
def isEotObjectPtOrSwitchEffectBu : ContinuousEffectSpec → Bool
  | .layered (.objects _) (.ptModify _ _) .untilEndOfTurn => true
  | .layered (.objects _) .ptSwitch .untilEndOfTurn => true
  | _ => false

/-- CR 702.45a–b / CR 613.4c: Pushing a Bushido `+N/+N` pump onto any `g` whose existing active
effects are object-locked until-end-of-turn P/T-modify or P/T-switch effects adds exactly
`(Int.ofNat n, Int.ofNat n)` to `g.pumpOf o` when `o.id = oid` and `(0, 0)` otherwise. -/
theorem pumpOf_push_bushido_of_ptOrSwitch (g : Game) (eid : EffectId) (oid : ObjectId)
    (o : GameObject) (n : Nat) (hnotLki : o.isLkiSnapshot = false)
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffectBu p.2 = true) :
    let g' := { g with activeEffects := g.activeEffects.push (eid, .pump oid (Int.ofNat n) (Int.ofNat n)) }
    g'.pumpOf o =
      if oid == o.id then
        ((g.pumpOf o).1 + Int.ofNat n, (g.pumpOf o).2 + Int.ofNat n)
      else g.pumpOf o := by
  dsimp only
  let g' : Game := { g with activeEffects := g.activeEffects.push (eid, .pump oid (Int.ofNat n) (Int.ofNat n)) }
  have hpt' : g'.layerSummary.hasPtModify = true := by
    change ({ g with activeEffects := g.activeEffects.push (eid, .pump oid (Int.ofNat n) (Int.ofNat n)) }).layerSummary.hasPtModify = true
    rw [layerSummary_push_bushidoPump]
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
            simp [scopeMatches, durationActive_untilEndOfTurn_bu]
          | _ => simp [h2, isEotObjectPtOrSwitchEffectBu] at hok
        | ptSwitch => rfl
        | _ => simp [h2, isEotObjectPtOrSwitchEffectBu] at hok
      | _ => simp [h2, isEotObjectPtOrSwitchEffectBu] at hok
    | _ => simp [h2, isEotObjectPtOrSwitchEffectBu] at hok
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
          rw [layerSummary_eq_foldl_bu, ← Array.foldl_toList]
          have hmemL := Array.mem_toList_iff.mpr hp
          suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              p ∈ xs →
              (xs.foldl (fun acc (_, s) => layerSummaryStepBu acc s) ls).hasPtModify = true from
            this g.activeEffects.toList {} hmemL
          have hkeep : ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              ls.hasPtModify = true →
              (xs.foldl (fun acc (_, s) => layerSummaryStepBu acc s) ls).hasPtModify = true := by
            intro xs
            induction xs with
            | nil => intro _ h; exact h
            | cons q rest ih =>
              intro ls h
              simp only [List.foldl_cons]
              exact ih _ (layerSummaryStepBu_hasPtModify_mono ls q.2 h)
          intro xs
          induction xs with
          | nil => intro _ h; cases h
          | cons q rest ih =>
            intro ls h
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp h with rfl | hrest
            · exact hkeep rest _ (by simp [hEq, layerSummaryStepBu])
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
  change (g.activeEffects.push (eid, .pump oid (Int.ofNat n) (Int.ofNat n))).foldl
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
  simp only [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_bu,
    durationActive_untilEndOfTurn_bu, Bool.not_false, Bool.true_and, Bool.and_true]

private theorem mem_battlefieldAndEmblems_of_mem_battlefield_bu (g : Game) (src : GameObject)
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

private theorem mem_battlefieldAndEmblems_of_mem_command_emblem_bu (g : Game) (src : GameObject)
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

private theorem zoneKind_beq_command_iff_bu (zk : ZoneKind) :
    (zk == ZoneKind.command) = true ↔ zk = .command := by
  cases zk <;> decide

private theorem zone_eq_command_of_mem_zoneObjects_command_bu (g : Game) (src : GameObject)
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
            exact (zoneKind_beq_command_iff_bu _).mp hk
          next => cases hmap
        · cases hmap
      · exact (zoneKind_beq_command_iff_bu _).mp (Array.mem_filter.mp hsrc).2
    · exact (zoneKind_beq_command_iff_bu _).mp (Array.mem_filter.mp hsrc).2
  cases hz : src.zone <;> simp [hz, Zone.kind] at hkind ⊢

/-- CR 702.45a–b / CR 613.4c–d: Full Layer 7a–7d P/T evaluation (`snapshotPT`, `power`, `toughness`)
on a clean face-up creature `o` (no printed P/T CDA, no Layer 7b base-setting effects, no
battlefield/emblem static P/T-modifying abilities, no `.ptCda .pumpPerArtifact` effects) under
any combination of object-locked until-end-of-turn Bushido pumps and `switchCnt` Layer 7d
`.ptSwitch` effects on `o.id`:
- Layer 7c adds `g.pumpOf o` (`+N/+N` per resolved Bushido `N`) BEFORE Layer 7d switches P/T.
- When `switchCnt % 2 = 0` (including no switches), `g.snapshotPT o = (preP, preT)`.
- When `switchCnt % 2 = 1` (odd Layer 7d P/T switch), `g.snapshotPT o = (preT, preP)` (CR 613.4c
  before CR 613.4d). -/
theorem snapshotPT_bushido_layer7c_7d (g : Game) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (hfaceUp : o.status.faceDown = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPtSet : g.layerSummary.hasPtSet = false)
    (hnoGrantStat : g.layerSummary.hasGrantedStaticAbilities = false)
    (hnoCda : o.printed.staticAbilities.any StaticAbility.isPTDefiningCDA = false)
    (hnoBfStatic : ∀ src ∈ g.battlefieldAndEmblems,
      src.printed.staticAbilities = #[] ∧ g.staticAbilities src = #[] ∧
      (src.attachedTo == some o.id → src.status.hone = 0))
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffectBu p.2 = true) :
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
        have hmem := mem_battlefieldAndEmblems_of_mem_battlefield_bu g src (Array.mem_toList_iff.mp hsrc)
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
            have hz := zone_eq_command_of_mem_zoneObjects_command_bu g src hsrcCmd
            have hnotFd : (src.status.faceDown && (src.zone == .battlefield || src.zone == .stack)) = false := by
              rw [hz]
              cases src.status.faceDown <;> rfl
            simp only [hnotFd, Bool.false_eq_true, ↓reduceIte]
            cases src.isLkiSnapshot <;> simp [hnoCopy, hty]
          have hmem := mem_battlefieldAndEmblems_of_mem_command_emblem_bu g src hsrcCmd hbcSrc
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
            (∀ p ∈ xs, isEotObjectPtOrSwitchEffectBu p.2 = true) →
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
              | ptCda _ => simp [h2, isEotObjectPtOrSwitchEffectBu] at hok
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
        (∀ p ∈ xs, isEotObjectPtOrSwitchEffectBu p.2 = true) →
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
            | untilNextTurnOf _ => simp [h2, isEotObjectPtOrSwitchEffectBu] at hok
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
          (∀ p ∈ xs, isEotObjectPtOrSwitchEffectBu p.2 = true) →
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
                  simp [scopeMatches, durationActive_untilEndOfTurn_bu]
                | _ => simp [h2, isEotObjectPtOrSwitchEffectBu] at hok
              | _ => simp [h2, isEotObjectPtOrSwitchEffectBu] at hok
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
          rw [layerSummary_eq_foldl_bu, ← Array.foldl_toList]
          have hmemL := Array.mem_toList_iff.mpr hp
          have hmonoSw : ∀ (ls : LayerSummary) (s : ContinuousEffectSpec),
              ls.hasPtSwitch = true → (layerSummaryStepBu ls s).hasPtSwitch = true := by
            intro ls s h
            cases s with
            | layered _ eff _ =>
              cases eff with
              | ptCda c => cases c <;> simp [layerSummaryStepBu, h]
              | _ => simp [layerSummaryStepBu, h]
            | permission _ pr _ => cases pr <;> simp [layerSummaryStepBu, h]
            | gameRule gr _ =>
              cases gr with
              | cantHaveKeywords _ _ _ => dsimp only [layerSummaryStepBu]; split <;> simp [h]
              | _ => simp [layerSummaryStepBu, h]
            | _ => simp [layerSummaryStepBu, h]
          have hkeepSw : ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              ls.hasPtSwitch = true →
              (xs.foldl (fun acc (_, s) => layerSummaryStepBu acc s) ls).hasPtSwitch = true := by
            intro xs
            induction xs with
            | nil => intro _ h; exact h
            | cons q rest ih =>
              intro ls h
              simp only [List.foldl_cons]
              exact ih _ (hmonoSw ls q.2 h)
          suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              p ∈ xs →
              (xs.foldl (fun acc (_, s) => layerSummaryStepBu acc s) ls).hasPtSwitch = true from
            this g.activeEffects.toList {} hmemL
          intro xs
          induction xs with
          | nil => intro _ h; cases h
          | cons q rest ih =>
            intro ls h
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp h with rfl | hrest
            · exact hkeepSw rest _ (by simp [hEq, layerSummaryStepBu])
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

/-- CR 702.45a / CR 514.2: A Bushido pump's duration is `.untilEndOfTurn`. -/
theorem duration_pump_bushido (oid : ObjectId) (n : Nat) :
    (ContinuousEffectSpec.pump oid (Int.ofNat n) (Int.ofNat n)).duration = .untilEndOfTurn := rfl

/-- CR 514.2 / CR 702.45a: `EffectDuration.untilEndOfTurn.endsAtCleanup = true`. -/
theorem endsAtCleanup_untilEndOfTurn_bu :
    EffectDuration.untilEndOfTurn.endsAtCleanup = true := rfl

/-- CR 514.2 / CR 702.45a: `effectEndsAtCleanup` classifies every Bushido pump as expiring during
the cleanup step. -/
theorem effectEndsAtCleanup_bushidoPump (oid : ObjectId) (n : Nat) :
    effectEndsAtCleanup (.pump oid (Int.ofNat n) (Int.ofNat n)) = true := rfl

/-- CR 514.2 / CR 702.45a: `effectObject?` recovers `some oid` for every Bushido pump on `oid`. -/
theorem effectObject?_bushidoPump (oid : ObjectId) (n : Nat) :
    effectObject? (.pump oid (Int.ofNat n) (Int.ofNat n)) = some oid := rfl

/-- CR 514.2 / CR 702.45a: Every Bushido pump satisfies BOTH cleanup expiry predicates used in
`Turns.clearEOT`: per-object `expireObjectUntilEotEffects` (`effectEndsAtCleanup e && effectObject? e == some o.id`)
and global `expireMatching` (`| .layered _ (.copy ..) _ | .layered _ (.control _) _ => false | .layered _ _ d | .gameRule _ d => d.endsAtCleanup | _ => false`). -/
theorem cleanupExpirePreds_bushidoPump (o : GameObject) (n : Nat) :
    let e := ContinuousEffectSpec.pump o.id (Int.ofNat n) (Int.ofNat n)
    (effectEndsAtCleanup e && effectObject? e == some o.id) = true ∧
    (match e with
     | .layered _ (.copy ..) _ | .layered _ (.control _) _ => false
     | .layered _ _ d | .gameRule _ d => d.endsAtCleanup
     | _ => false) = true := by
  dsimp only
  rw [effectEndsAtCleanup_bushidoPump, effectObject?_bushidoPump]
  simp [ContinuousEffectSpec.pump, EffectDuration.endsAtCleanup]

/-- CR 514.2 / CR 702.45a: Expiring `eid` on a state whose sole active effect is a Bushido pump
`(eid, .pump o.id (Int.ofNat n) (Int.ofNat n))` empties `activeEffects` and restores `pumpOf o` to
`(0, 0)`. -/
theorem applyContinuousEffectEvent_expired_bushidoPump_restores (g : Game) (eid : EffectId)
    (o : GameObject) (n : Nat)
    (heff : g.activeEffects = #[(eid, .pump o.id (Int.ofNat n) (Int.ofNat n))]) :
    let g' := g.applyContinuousEffectEvent (.expired eid (some (.pump o.id (Int.ofNat n) (Int.ofNat n))))
    g'.activeEffects = #[] ∧ g'.pumpOf o = (0, 0) := by
  have hfind : g.activeEffects.findIdx? (·.1 == eid) = some 0 := by
    simp [heff]
  have hact : (g.applyContinuousEffectEvent (.expired eid (some (.pump o.id (Int.ofNat n) (Int.ofNat n))))).activeEffects = #[] := by
    unfold applyContinuousEffectEvent
    dsimp only
    split
    next hnone => exact absurd (hnone.symm.trans hfind) (by simp)
    next idx hsome =>
      have hidx : idx = 0 := Option.some.inj (hsome.symm.trans hfind)
      subst hidx
      simp [heff]
  refine ⟨hact, ?_⟩
  have hnoPt : (g.applyContinuousEffectEvent (.expired eid (some (.pump o.id (Int.ofNat n) (Int.ofNat n))))).layerSummary.hasPtModify = false := by
    rw [layerSummary_eq_foldl_bu, hact]
    rfl
  unfold pumpOf
  rw [hnoPt]
  simp

end Game
end Mtg.Engine
