import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.InstallEffect
import Mtg.Engine.Game.Turns
import Mtg.Engine.Proofs.RulesFlankingLayer6

/-!
# CR 702.25 Flanking Trigger-Matching, Combat, Layer-7 & Cleanup Proofs (`Mtg.Engine.Proofs.RulesFlanking`)

Re-exports `Mtg.Engine.Proofs.RulesFlankingLayer6` (CR 702.25a AST / `MechanicKeyword.flanking` &
`SimpleKeyword.mechanic .flanking` metadata & parsing / `KeywordTag` matching /
`KeywordAbility.expand` producing `flankingTrigger` / Layer-3 text-change invariance, CR 702.25b
cumulative keyword multiplicity & `expandedKeywordTriggers` bijection with `flankingCount`,
CR 122.1b absence of flanking keyword counters, and CR 613.1f Layer-6 / LKI / face-down / snapshot
consistency) and proves the full CR 702.25a–b runtime trigger, combat, resolution, Layer 7c–7d P/T,
and cleanup semantics (`Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`,
`Game/Combat.lean`, `Game/Turns.lean`, `Game/State/ZoneReducers.lean`,
`Game/Interpreter/InstallEffect.lean`, `Game/Pumps.lean`, `Game/Layers/Layer7.lean`,
`Game/Layers/Layer13.lean`, `Game/Event/Specs.lean`):

- **CR 702.25a / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 / CR 509.1h / CR 509.3d / CR 509.3f / CR 603.2 / CR 603.2c
  (Pattern flattening, `BatchEventMask`, predicate evaluation, and per-blocker trigger matching)**:
  - `flankingTrigger.pattern.flattenDisjuncts` yields the single unconditional (`whenConds = #[]`),
    non-look-back (`usesLookBack = false`), non-attack (`isAttackTrigger = false`) atomic pattern
    `.becomesBlockedBy (.sameAs .this) (.all #[.hasType .creature, .not (.hasKeyword (.simple (.mechanic .flanking)))])`.
  - `patternCouldMatchMask` tests `mask.hasBecameBlocked`, and exact iff characterization of
    `(BatchEventMask.ofBatch batch hcl).hasBecameBlocked` proves it holds iff `batch` contains a
    `.rules (.combat (.becameBlocked _ _))` event—so `blockersDeclared` (a flanking creature
    blocking another creature), `attackersDeclared` (CR 508.1m / 508.3a), `remainedUnblocked`
    (CR 509.1h), `becameAttacking` (CR 508.4), and `removedFromCombat` (CR 506.4) never activate
    Flanking.
  - Exact `evalTriggerPred` reductions (for both `matchCtx? = none` and `some mc`):
    `.sameAs .this` evaluates to `src.id == target.id`, and Flanking's match-time blocker predicate
    `.all #[.hasType .creature, .not (.hasKeyword (.simple (.mechanic .flanking)))]` (CR 509.3f)
    evaluates to `g.isCreature target && !g.hasFlanking target`.
  - `applyBatchGrouping .perOccurrence` identity (CR 603.2c) and `matchAtomicPattern` reduction to
    `matchCombatPattern`.
  - Exact `matchCombatPattern` characterizations for Flanking's `.becomesBlockedBy` pattern
    (CR 702.25a / 509.1h / 509.3d / 509.3f):
    - Non-`becameBlocked` events, wrong-attacker `becameBlocked` events, and effect-only
      `becameBlocked` events with empty `blockerIds = #[]` (CR 509.3d's last sentence vs. 509.3c)
      all yield `#[]`.
    - On a singleton blocker `#[blkId]` when the attacker resolves to `src.id`, yields exactly one
      hit with `cause = some blk`, `causeController = post.controllerOf blk`, and
      `groupSourceId? = some blk.id` iff `post.findObject? blkId = some blk`, `post.isCreature blk`,
      and `post.hasFlanking blk = false`; blockers that already have flanking (CR 702.25a / 509.3f),
      noncreature blockers (CR 702.25a), and absent objects yield `#[]`.
    - `seenBlockers` deduplication ensures a duplicate `blkId` yields at most one hit.
    - Multi-blocker exact characterizations: two distinct non-flanking blockers yield two separate
      hits (one per blocker, CR 509.3d / 509.3f); mixed flanking + non-flanking blockers yield only
      the non-flanking blocker's hit (CR 702.25a / 509.3d / 509.3f); all-flanking blockers yield
      `#[]`; for any `blockerIds`, every hit targets a qualifying creature without flanking in
      `blockerIds`; for any `Nodup` `blockerIds`, the exact hit count equals the count of
      qualifying non-flanking creatures in `blockerIds`; and across any batch, total hits equal the
      sum over matching `becameBlocked` events.
- **CR 702.25a–b / CR 113.6 / CR 508.3a / CR 509.3d / CR 603.2d / CR 603.4 / CR 800.4d
  (Zone scope, unconditional firing, trigger doubling, and departed-player filtering)**:
  - `flankingTrigger.activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6) and
    unconditional `triggerConditionHolds = true` (CR 603.4 — no intervening-if, so granting
    flanking to the blocking creature while the trigger is on the stack does not prevent
    resolution).
  - CR 508.3a / 509.3d / 603.2d `extraTriggerCopies` theorems: non-battlefield non-emblem sources
    receive `0` extra copies; attack-trigger-only doublers (`.attackedWith ..`) contribute `0` extra
    copies on `becameBlocked`; event-agnostic permanent trigger doublers (`evPat? = none`) and
    active `.gameRule (.extraTrigger source.id extra) d` effects add `≥ extra` copies.
  - CR 800.4d `enqueueWaitingTriggers` drops any waiting trigger whose controller has left the game.
- **CR 506.4 / CR 509.1g–h / CR 702.26b (Battlefield eligibility & Declare Blockers state reducers)**:
  - `mem_battlefield_iff_fl` and `not_mem_battlefield_of_phasedOut_fl` (phased-out permanents are
    excluded from `g.battlefield` per CR 702.26b).
  - `applyCombatEvent` on singleton `.blockersDeclared` records `attackerId` in `status.blocking`
    (CR 509.1g); `.becameBlocked` sets `status.blocked = true` (CR 509.1h); `.remainedUnblocked` is
    the identity on `Game`; and `.removedFromCombat` clears `attackingTarget`, `blocking`, and
    `blocked` (CR 506.4).
- **CR 702.25a–b / CR 113.7a / CR 400.7 / CR 506.4 / CR 514.2 / CR 603.4 / CR 611.2a,c / CR 613.4c–d / CR 700.7 / CR 702.26b
  (Resolution effect installation, Layer 7c `-1 / -1`, Layer 7d P/T switch, non-positive toughness inequality & cleanup expiry)**:
  - Exact `execInstallEffect` reduction on `flankingTrigger.effect.body`: when the blocking creature
    `blk` (bound in `ctx.triggerSubjectId = some blkId`) is live and phased in on the battlefield
    (`blk.isOnBattlefield = true`), executes `pumpPermanent cur (-1) (-1)` inside a batch—regardless
    of whether the attacking creature left the battlefield, lost flanking, or changed controllers
    (CR 113.7a), or whether `blk` later gained flanking (CR 603.4), was removed from combat
    (CR 506.4), or ceased to be a creature (CR 700.7); when `blk` has left the battlefield
    (CR 400.7) or phased out (CR 702.26b), returns `(g, none)` cleanly without falling back to
    `ctx.sourceId` and without modifying `activeEffects`.
  - `layerSummary` preservation: pushing `(eid, .pump oid (-1) (-1))` sets `hasPtModify = true`
    while preserving every other `LayerSummary` flag.
  - Exact Layer 7c `Game.pumpOf` theorems: `(-1, -1)` on `o.id = oid`, `(0, 0)` on `o'.id ≠ oid`,
    additive `(-Int.ofNat es.size, -Int.ofNat es.size)` accumulation across `es.size` resolved
    Flanking triggers (CR 702.25b), and incremental additivity when pushing onto existing
    `.objects`-scoped `.untilEndOfTurn` pump/switch effects.
  - Exact Layer 7c + Layer 7d `snapshotPT` / `power` / `toughness` theorems: Layer 7c applies
    `-1 / -1` before Layer 7d P/T switches (CR 613.4c before CR 613.4d), plus the
    CR 613.4c / 702.25a–b inequality showing that under clean Layer 7 hypotheses with
    `plusOnePlusOne = 0` and printed toughness `≤ es.size`, `es.size` resolved Flanking pumps yield
    `g.toughness o ≤ 0`.
  - CR 514.2 cleanup expiry: `(ContinuousEffectSpec.pump oid (-1) (-1)).duration = .untilEndOfTurn`,
    `EffectDuration.untilEndOfTurn.endsAtCleanup = true`, `effectEndsAtCleanup` and `effectObject?`
    match both `expireObjectUntilEotEffects` and `Turns.clearEOT`'s cleanup predicate, and expiring
    `eid` removes the pump from `activeEffects` restoring `pumpOf` to `(0, 0)`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdFl : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdFl : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqEffectIdFl : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

namespace Game

/-- Flanking's blocker predicate: `"a creature without flanking"` (CR 702.25a). -/
abbrev flankingBlockerPred : ObjectPred :=
  .all #[.hasType .creature, .not (.hasKeyword (.simple (.mechanic .flanking)))]

/-! ### 5. CR 702.25a / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 / CR 509.1h / CR 509.3d / CR 509.3f / CR 603.2 — Pattern Flattening, Batch Mask & Per-Blocker Trigger Matching -/

/-- CR 702.25a / CR 509.3d: Flattening `flankingTrigger`'s pattern produces the single
unconditional atomic pattern `.becomesBlockedBy (.sameAs .this) flankingBlockerPred` with no outer
`whenCond`s. -/
theorem flankingTrigger_flattenDisjuncts :
    KeywordAbility.flankingTrigger.pattern.flattenDisjuncts =
      #[(.becomesBlockedBy (.sameAs .this) flankingBlockerPred, #[])] := rfl

/-- CR 702.25a / CR 509.3d: `flattenOr` on `flankingTrigger`'s pattern returns the singleton
atomic `.becomesBlockedBy` pattern. -/
theorem flankingTrigger_flattenOr :
    KeywordAbility.flankingTrigger.pattern.flattenOr =
      #[.becomesBlockedBy (.sameAs .this) flankingBlockerPred] := rfl

/-- CR 702.25a / CR 508.3a / CR 509.3d / CR 603.10: Flanking's trigger pattern is neither a
look-back trigger nor an attack trigger. -/
theorem flanking_pattern_flags :
    KeywordAbility.flankingTrigger.pattern.usesLookBack = false ∧
    KeywordAbility.flankingTrigger.pattern.isAttackTrigger = false :=
  ⟨rfl, rfl⟩

/-- CR 702.25a / CR 509.1h / CR 509.3d / CR 509.4: `patternCouldMatchMask` tests
`m.hasBecameBlocked || m.hasAddedBlockers` for Flanking's `.becomesBlockedBy` pattern. -/
theorem patternCouldMatchMask_flanking (m : BatchEventMask) :
    patternCouldMatchMask m KeywordAbility.flankingTrigger.pattern =
      (m.hasBecameBlocked || m.hasAddedBlockers) := rfl

/-- CR 702.25a / CR 509.1h / CR 509.3d: A singleton `becameBlocked` batch activates
`BatchEventMask.hasBecameBlocked` (matching Flanking), while leaving `hasBlock`, `hasAttack`,
`hasRemainedUnblocked`, `hasDamage`, `hasLifeLoss`, `hasCast`, `hasZoneEnter`, and `hasZoneLeave`
all `false`. -/
theorem batchEventMask_ofBatch_becameBlocked_fl (turn : Nat) (eo : EventObject)
    (blockers : Array ObjectId) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.becameBlocked turn eo blockers cause] hcl
    m.hasBecameBlocked = true ∧
    patternCouldMatchMask m KeywordAbility.flankingTrigger.pattern = true ∧
    m.hasBlock = false ∧
    m.hasAttack = false ∧
    m.hasRemainedUnblocked = false ∧
    m.hasDamage = false ∧
    m.hasLifeLoss = false ∧
    m.hasCast = false ∧
    m.hasZoneEnter = false ∧
    m.hasZoneLeave = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.25a / CR 509.1g / CR 509.3d: Declaring blockers (`blockersDeclared` alone) sets
`hasBlock = true` and `hasBecameBlocked = false`, so a creature with flanking that blocks another
creature never triggers Flanking from `blockersDeclared`. -/
theorem batchEventMask_ofBatch_blockersDeclared_no_flanking (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.blockersDeclared turn p decls cause] hcl
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m KeywordAbility.flankingTrigger.pattern = false :=
  ⟨rfl, rfl⟩

/-- CR 508.1m / CR 508.3a / CR 702.25a: Declaring attackers (`attackersDeclared`) sets
`hasBecameBlocked = false`, so `patternCouldMatchMask` rejects Flanking at attacker declaration. -/
theorem batchEventMask_ofBatch_attackersDeclared_no_flanking (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.attackersDeclared p decls)) cause] hcl
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m KeywordAbility.flankingTrigger.pattern = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1h / CR 702.25a: Remaining unblocked (`remainedUnblocked`) sets
`hasBecameBlocked = false`, so `patternCouldMatchMask` rejects Flanking for unblocked attackers. -/
theorem batchEventMask_ofBatch_remainedUnblocked_no_flanking (turn : Nat) (eo : EventObject)
    (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.remainedUnblocked turn eo cause] hcl
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m KeywordAbility.flankingTrigger.pattern = false :=
  ⟨rfl, rfl⟩

/-- CR 508.4 / CR 702.25a: Entering the battlefield attacking (`becameAttacking`, such as via
Myriad or post-blockers Sneak) sets `hasBecameBlocked = false`, so `patternCouldMatchMask` rejects
Flanking on the entry event itself. -/
theorem batchEventMask_ofBatch_becameAttacking_no_flanking (turn : Nat) (eo : EventObject)
    (tgt : AttackTarget) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.becameAttacking eo tgt)) cause] hcl
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m KeywordAbility.flankingTrigger.pattern = false :=
  ⟨rfl, rfl⟩

/-- CR 506.4 / CR 702.25a: Being removed from combat (`removedFromCombat`) sets
`hasBecameBlocked = false`, so `patternCouldMatchMask` rejects Flanking. -/
theorem batchEventMask_ofBatch_removedFromCombat_no_flanking (turn : Nat) (eo : EventObject)
    (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.removedFromCombat eo)) cause] hcl
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m KeywordAbility.flankingTrigger.pattern = false :=
  ⟨rfl, rfl⟩

private def maskAddRuleSpecFl (m : BatchEventMask) : RulesEvent → BatchEventMask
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

private def maskStepSpecFl (m : BatchEventMask) (e : GameEvent) : BatchEventMask :=
  let m := if !e.countersPutInEvent.isEmpty then { m with hasCounters := true } else m
  match e.change with
  | .engine _ => m
  | .rules r => maskAddRuleSpecFl m r

private theorem maskAddRuleSpecFl_hasBecameBlocked (m : BatchEventMask) (r : RulesEvent) :
    (maskAddRuleSpecFl m r).hasBecameBlocked = true ↔
      m.hasBecameBlocked = true ∨ ∃ eo blks, r = .combat (.becameBlocked eo blks) := by
  cases r with
  | zone z =>
    cases z with
    | created obj _ => dsimp only [maskAddRuleSpecFl]; split <;> simp
    | moved _ _ _ _ _ _ _ _ _ => simp [maskAddRuleSpecFl]
    | ceasedToExist snap => dsimp only [maskAddRuleSpecFl]; split <;> simp
  | permanent p =>
    cases p with
    | attached _ _ prev =>
      cases prev with
      | none => simp [maskAddRuleSpecFl]
      | some _ => dsimp only [maskAddRuleSpecFl]; split <;> simp
    | _ => simp [maskAddRuleSpecFl]
  | combat c =>
    cases c with
    | becameBlocked eo blks => simp [maskAddRuleSpecFl]
    | _ => simp [maskAddRuleSpecFl]
  | damage d => cases d <;> simp [maskAddRuleSpecFl]
  | life l => cases l <;> simp [maskAddRuleSpecFl]
  | cast c => cases c <;> simp [maskAddRuleSpecFl]
  | player p => cases p <;> simp [maskAddRuleSpecFl]
  | turn t => cases t <;> simp [maskAddRuleSpecFl]
  | stackObject s => cases s <;> simp [maskAddRuleSpecFl]
  | triggerQueue t => cases t <;> simp [maskAddRuleSpecFl]
  | continuousEffect _ => simp [maskAddRuleSpecFl]
  | delayedTrigger _ => simp [maskAddRuleSpecFl]

private theorem batchEventMask_ofBatch_eq_foldl_spec_fl (batch : Array GameEvent) (hcl : Bool) :
    BatchEventMask.ofBatch batch hcl =
      batch.toList.foldl maskStepSpecFl { hasControlLost := hcl } := by
  unfold BatchEventMask.ofBatch
  rw [← Array.foldl_toList]
  rfl

/-- CR 702.25a / CR 509.1h / CR 509.3d: Across ANY simultaneous batch of events,
`(BatchEventMask.ofBatch batch hcl).hasBecameBlocked = true` (equivalently
`patternCouldMatchMask ... flankingTrigger.pattern = true`) if and only if `batch` contains at least
one `.rules (.combat (.becameBlocked _ _))` event. -/
theorem batchEventMask_ofBatch_hasBecameBlocked_iff_fl (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasBecameBlocked = true ↔
      ∃ e ∈ batch, ∃ eo blks, e.change = .rules (.combat (.becameBlocked eo blks)) := by
  rw [batchEventMask_ofBatch_eq_foldl_spec_fl]
  suffices ∀ (xs : List GameEvent) (m : BatchEventMask),
      (xs.foldl maskStepSpecFl m).hasBecameBlocked = true ↔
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
        (maskStepSpecFl m e).hasBecameBlocked = true ↔
          m.hasBecameBlocked = true ∨ ∃ eo blks, e.change = .rules (.combat (.becameBlocked eo blks)) := by
      unfold maskStepSpecFl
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
        rw [maskAddRuleSpecFl_hasBecameBlocked, hcnt]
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

private theorem array_singleton_contains_objId_fl (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
  exact eq_comm

/-- CR 702.25a: Evaluating Flanking's attacker predicate `.sameAs .this` in `evalTriggerPred`
checks `src.id == target.id` for both `matchCtx? = none` and `matchCtx? = some mc`. -/
theorem evalTriggerPred_flanking_sameAs_this (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_fl src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_fl src.id target.id

/-- CR 702.25a: `liveObjectHasExtraKeyword` returns `false` for Flanking's keyword tag. -/
theorem liveObjectHasExtraKeyword_flanking (g : Game) (target : GameObject) :
    g.liveObjectHasExtraKeyword target (.simple (.mechanic .flanking)) = false := rfl

private theorem evalTriggerPred_flanking_hasKeyword_live (g : Game) (target : GameObject) :
    (if target.isLkiSnapshot then staticLkiHasKeyword target (.simple (.mechanic .flanking))
     else if KeywordAbility.hasTag (g.currentKeywords target) (.simple (.mechanic .flanking)) then true
     else g.liveObjectHasExtraKeyword target (.simple (.mechanic .flanking))) =
      g.hasFlanking target := by
  cases hlki : target.isLkiSnapshot with
  | true =>
    simp only [↓reduceIte, staticLkiHasKeyword_flanking, hasFlanking_lkiSnapshot g target hlki]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, KeywordAbility.hasTag_flanking_eq_hasFlanking,
      liveObjectHasExtraKeyword_flanking]
    unfold Game.hasFlanking Game.hasSimpleKeyword KeywordAbility.hasFlanking
    cases KeywordAbility.hasSimple (g.currentKeywords target) (.mechanic .flanking) <;> rfl

/-- CR 702.25a / CR 509.3f: Evaluating Flanking's match-time blocker predicate
`.all #[.hasType .creature, .not (.hasKeyword (.simple (.mechanic .flanking)))]` in
`evalTriggerPred` examines the blocking creature's characteristics when it becomes a blocking
creature (`g.isCreature target && !g.hasFlanking target`, for both `matchCtx? = none` and
`matchCtx? = some mc`, and for both live objects and LKI snapshots). -/
theorem evalTriggerPred_flanking_blocker_pred (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target flankingBlockerPred triggerSubject? matchCtx? =
      (g.isCreature target && !g.hasFlanking target) := by
  have hall2 : ∀ (f : ObjectPred → Bool) (p1 p2 : ObjectPred),
      (#[p1, p2] : Array ObjectPred).all f = (f p1 && f p2) := by
    intro f p1 p2
    rw [← Array.all_toList]
    simp
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore flankingBlockerPred
    change (#[ObjectPred.hasType .creature,
        .not (.hasKeyword (.simple (.mechanic .flanking)))] : Array ObjectPred).all _ = _
    rw [hall2]
    have h1 : g.isCreature target = g.isCreature target := rfl
    have h2 := evalTriggerPred_flanking_hasKeyword_live g target
    exact congrArg (g.isCreature target && !·) h2
  | some mc =>
    unfold evalTriggerPred flankingBlockerPred
    change (#[ObjectPred.hasType .creature,
        .not (.hasKeyword (.simple (.mechanic .flanking)))] : Array ObjectPred).all _ = _
    rw [hall2]
    have h2 := evalTriggerPred_flanking_hasKeyword_live g target
    exact congrArg (g.isCreature target && !·) h2

/-- CR 603.2c / CR 702.25a: `applyBatchGrouping .perOccurrence` leaves trigger hits unchanged. -/
theorem applyBatchGrouping_perOccurrence_fl (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.25a / CR 509.3d: `matchAtomicPattern` on `flankingTrigger` delegates directly to
`matchCombatPattern` with `.perOccurrence` grouping. -/
theorem matchAtomicPattern_flanking_eq_matchCombatPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl KeywordAbility.flankingTrigger
        KeywordAbility.flankingTrigger.pattern controlLostList matchCtx? =
      matchCombatPattern post batch src srcCtrl .perOccurrence
        KeywordAbility.flankingTrigger.pattern (matchCtx? := matchCtx?) := by
  unfold matchAtomicPattern
  dsimp only [KeywordAbility.flankingTrigger]
  exact applyBatchGrouping_perOccurrence_fl _

/-- When `eo.id = some src.id`, `post.findObject? src.id = some src`, and
`src.isOnBattlefield = true`, `findTriggerEventObj post eo` resolves directly to `src`. -/
theorem findTriggerEventObj_of_live_on_battlefield_fl (post : Game) (eo : EventObject)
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

private theorem forIn_list_foldl_id_fl {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

private theorem forIn_array_foldl_id_fl {α β : Type} (xs : Array α) (init : β) (f : β → α → β) :
    (forIn xs init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (xs.foldl f init) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact forIn_list_foldl_id_fl xs.toList init f

private theorem forIn_list_swap_foldl_fl {α β γ : Type}
    (xs : List α) (f : β × γ → α → β × γ)
    (step : α → γ × β → Id (ForInStep (γ × β)))
    (hstep : ∀ a r, step a r = pure (ForInStep.yield ((f (r.2, r.1) a).2, (f (r.2, r.1) a).1)))
    (seen : β) (hits : γ) :
    (forIn xs (hits, seen) step : Id _) =
      pure ((xs.foldl f (seen, hits)).2, (xs.foldl f (seen, hits)).1) := by
  induction xs generalizing seen hits with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, hstep, bind, pure]
    exact ih (f (seen, hits) a).1 (f (seen, hits) a).2

private theorem array_empty_contains_objId_fl (x : ObjectId) :
    (#[] : Array ObjectId).contains x = false := by
  simp

private theorem array_contains_objId_iff_fl (arr : Array ObjectId) (x : ObjectId) :
    arr.contains x = true ↔ x ∈ arr := by
  unfold Array.contains
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hbeq⟩
    rw [← beq_iff_eq.mp hbeq] at hy
    exact Array.mem_toList_iff.mp hy
  · intro hmem
    exact ⟨x, Array.mem_toList_iff.mpr hmem, beq_self_eq_true x⟩

/-- Pure step function for a single `blkId` inside `becameBlocked`'s `blockerIds` loop under
Flanking's `.becomesBlockedBy` pattern. -/
private def flankingBlockerStep (post : Game) (eIdx : Nat)
    (st : Array ObjectId × Array TriggerMatchPayload) (blkId : ObjectId) :
    Array ObjectId × Array TriggerMatchPayload :=
  if !st.1.contains blkId then
    let seen' := st.1.push blkId
    let hits' :=
      match post.findObject? blkId with
      | some b =>
        if post.isCreature b && !post.hasFlanking b then
          st.2.push {
            eventIdx := eIdx, cause := some b,
            causeController := post.controllerOf b,
            groupSourceId? := some b.id }
        else st.2
      | none => st.2
    (seen', hits')
  else st

/-- Pure single-event hit accumulator for Flanking's `.becomesBlockedBy` pattern. -/
private def flankingEventStep (post : Game) (src : GameObject) (eIdx : Nat)
    (hits : Array TriggerMatchPayload) (e : GameEvent) : Array TriggerMatchPayload :=
  match e.change with
  | .rules (.combat (.becameBlocked attackerSnap blockerIds))
  | .rules (.combat (.addedBlockers attackerSnap blockerIds _ _)) =>
    if src.id == (findTriggerEventObj post attackerSnap).id then
      (blockerIds.foldl (flankingBlockerStep post eIdx) (#[], hits)).2
    else hits
  | _ => hits

private theorem matchCombatPattern_flanking_eq_foldl (post : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchCombatPattern post batch src srcCtrl grouping
        KeywordAbility.flankingTrigger.pattern countIntoLk matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]? with
        | some e => flankingEventStep post src i hits e
        | none => hits) #[] := by
  unfold matchCombatPattern
  dsimp only [Id.run, KeywordAbility.flankingTrigger]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_fl (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]? with
      | some e => flankingEventStep post src i hits e
      | none => hits)
  dsimp only [pure, bind] at hfold ⊢
  rw [← hfold]
  congr 1
  · simp [Std.Legacy.Range.size]
  · funext eIdx hits
    cases batch[eIdx]? with
    | none => rfl
    | some e =>
      dsimp only [flankingEventStep]
      cases hch : e.change with
      | engine _ => rfl
      | rules r =>
        cases r with
        | combat c =>
          cases c with
          | becameBlocked attackerSnap blockerIds | addedBlockers attackerSnap blockerIds _ _ =>
            dsimp only
            rw [evalTriggerPred_flanking_sameAs_this (matchCtx? := matchCtx?)]
            by_cases hatk : (src.id == (findTriggerEventObj post attackerSnap).id) = true
            · simp only [hatk, ↓reduceIte]
              rw [← Array.forIn_toList, ← Array.foldl_toList]
              apply congrArg ForInStep.yield
              exact congrArg Prod.fst (forIn_list_swap_foldl_fl blockerIds.toList
                (flankingBlockerStep post eIdx) _ (by
                  intro blkId r
                  dsimp only [flankingBlockerStep, pure]
                  cases hseen : r.2.contains blkId with
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  | false =>
                    simp only [Bool.not_false, ↓reduceIte]
                    cases hfind : post.findObject? blkId with
                    | none => rfl
                    | some b =>
                      dsimp only
                      change (if post.evalTriggerPred src srcCtrl b flankingBlockerPred none matchCtx? = true then _ else _) = _
                      rw [evalTriggerPred_flanking_blocker_pred (matchCtx? := matchCtx?)]
                      by_cases hqual : (post.isCreature b && !post.hasFlanking b) = true
                      · simp only [hqual, ↓reduceIte]
                      · simp only [hqual, Bool.false_eq_true, ↓reduceIte]) #[] hits)
            · simp only [hatk, Bool.false_eq_true, ↓reduceIte]
          | _ => rfl
        | _ => rfl

private theorem getElem?_singleton_zero_fl {α : Type} (x : α) :
    (#[x] : Array α)[0]? = some x := rfl

/-- CR 702.25a / CR 506.4 / CR 508.1m / CR 508.4 / CR 509.1g–h / CR 509.3d / CR 509.4: Any
singleton batch whose event is neither `.rules (.combat (.becameBlocked _ _))` nor
`.rules (.combat (.addedBlockers _ _ _ _))` (including `blockersDeclared`, `attackersDeclared`,
`remainedUnblocked`, `becameAttacking`, and `removedFromCombat`) produces zero Flanking hits. -/
theorem matchCombatPattern_flanking_nonBecameBlocked_empty (post : Game) (e : GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hnot : ∀ eo blks, e.change ≠ .rules (.combat (.becameBlocked eo blks)))
    (hnotAdd : ∀ eo blks prev tot, e.change ≠ .rules (.combat (.addedBlockers eo blks prev tot))) :
    matchCombatPattern post #[e] src srcCtrl grouping
        KeywordAbility.flankingTrigger.pattern countIntoLk matchCtx? = #[] := by
  rw [matchCombatPattern_flanking_eq_foldl]
  have hr : List.range' 0 (#[e] : Array GameEvent).size 1 = [0] := rfl
  rw [hr, List.foldl_cons, List.foldl_nil, getElem?_singleton_zero_fl]
  dsimp only [flankingEventStep]
  cases hch : e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | combat c =>
      cases c with
      | becameBlocked eo blks => exact absurd hch (hnot eo blks)
      | addedBlockers eo blks prev tot => exact absurd hch (hnotAdd eo blks prev tot)
      | _ => rfl
    | _ => rfl

/-- CR 702.25a: A `becameBlocked` event for a different attacker (`(findTriggerEventObj post eo).id ≠ src.id`)
produces zero Flanking trigger hits on `src`. -/
theorem matchCombatPattern_flanking_wrongAttacker_empty (post : Game) (turn : Nat)
    (eo : EventObject) (blockers : Array ObjectId) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hne : src.id ≠ (findTriggerEventObj post eo).id) :
    matchCombatPattern post #[GameEvent.becameBlocked turn eo blockers cause] src srcCtrl grouping
        KeywordAbility.flankingTrigger.pattern countIntoLk matchCtx? = #[] := by
  rw [matchCombatPattern_flanking_eq_foldl]
  have hr : List.range' 0 (#[GameEvent.becameBlocked turn eo blockers cause] : Array GameEvent).size 1 = [0] := rfl
  rw [hr, List.foldl_cons, List.foldl_nil, getElem?_singleton_zero_fl]
  simp only [flankingEventStep, GameEvent.becameBlocked, GameEvent.change,
    beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]

/-- CR 509.3d / CR 702.25a: Becoming blocked by an effect rather than a blocking creature
(`becameBlocked` with `blockerIds = #[]`) produces zero Flanking trigger hits (unlike CR 509.3c
`"becomes blocked"` abilities). -/
theorem matchCombatPattern_flanking_emptyBlockers_empty (post : Game) (turn : Nat)
    (eo : EventObject) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchCombatPattern post #[GameEvent.becameBlocked turn eo #[] cause] src srcCtrl grouping
        KeywordAbility.flankingTrigger.pattern countIntoLk matchCtx? = #[] := by
  rw [matchCombatPattern_flanking_eq_foldl]
  have hr : List.range' 0 (#[GameEvent.becameBlocked turn eo #[] cause] : Array GameEvent).size 1 = [0] := rfl
  rw [hr, List.foldl_cons, List.foldl_nil, getElem?_singleton_zero_fl]
  simp only [flankingEventStep, GameEvent.becameBlocked, GameEvent.change]
  split <;> rfl

/-- CR 702.25a / CR 509.3d / CR 509.3f: When `src` becomes blocked by a single creature `blk`
without flanking (`post.findObject? blkId = some blk`, `post.isCreature blk = true`,
`post.hasFlanking blk = false`), Flanking matches with exactly one trigger hit whose
`cause = some blk`, `causeController = post.controllerOf blk`, and
`groupSourceId? = some blk.id`. -/
theorem matchCombatPattern_flanking_singleton_qualifying (post : Game) (turn : Nat)
    (eo : EventObject) (blkId : ObjectId) (blk : GameObject) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hatk : (findTriggerEventObj post eo).id = src.id)
    (hfind : post.findObject? blkId = some blk)
    (hcr : post.isCreature blk = true)
    (hnofl : post.hasFlanking blk = false) :
    matchCombatPattern post #[GameEvent.becameBlocked turn eo #[blkId] cause] src srcCtrl grouping
        KeywordAbility.flankingTrigger.pattern countIntoLk matchCtx? =
      #[{ eventIdx := 0, cause := some blk, causeController := post.controllerOf blk,
          groupSourceId? := some blk.id }] := by
  rw [matchCombatPattern_flanking_eq_foldl]
  have hr : List.range' 0 (#[GameEvent.becameBlocked turn eo #[blkId] cause] : Array GameEvent).size 1 = [0] := rfl
  rw [hr, List.foldl_cons, List.foldl_nil, getElem?_singleton_zero_fl]
  simp only [flankingEventStep, GameEvent.becameBlocked, GameEvent.change,
    hatk, beq_self_eq_true, ↓reduceIte]
  rw [← Array.foldl_toList]
  simp [flankingBlockerStep, hfind, hcr, hnofl]

/-- CR 702.25a / CR 509.3f: When `src` is blocked by a creature `blk` that already has flanking
at match time (`post.hasFlanking blk = true`), Flanking does NOT trigger (`#[]`). -/
theorem matchCombatPattern_flanking_singleton_flankingBlocker_empty (post : Game) (turn : Nat)
    (eo : EventObject) (blkId : ObjectId) (blk : GameObject) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hfind : post.findObject? blkId = some blk)
    (hfl : post.hasFlanking blk = true) :
    matchCombatPattern post #[GameEvent.becameBlocked turn eo #[blkId] cause] src srcCtrl grouping
        KeywordAbility.flankingTrigger.pattern countIntoLk matchCtx? = #[] := by
  rw [matchCombatPattern_flanking_eq_foldl]
  have hr : List.range' 0 (#[GameEvent.becameBlocked turn eo #[blkId] cause] : Array GameEvent).size 1 = [0] := rfl
  rw [hr, List.foldl_cons, List.foldl_nil, getElem?_singleton_zero_fl]
  simp only [flankingEventStep, GameEvent.becameBlocked, GameEvent.change]
  split
  · rw [← Array.foldl_toList]
    simp [flankingBlockerStep, hfind, hfl]
  · rfl

/-- CR 702.25a: When the blocking object `blk` is not a creature (`post.isCreature blk = false`),
Flanking does NOT trigger (`#[]`). -/
theorem matchCombatPattern_flanking_singleton_noncreatureBlocker_empty (post : Game) (turn : Nat)
    (eo : EventObject) (blkId : ObjectId) (blk : GameObject) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hfind : post.findObject? blkId = some blk)
    (hncr : post.isCreature blk = false) :
    matchCombatPattern post #[GameEvent.becameBlocked turn eo #[blkId] cause] src srcCtrl grouping
        KeywordAbility.flankingTrigger.pattern countIntoLk matchCtx? = #[] := by
  rw [matchCombatPattern_flanking_eq_foldl]
  have hr : List.range' 0 (#[GameEvent.becameBlocked turn eo #[blkId] cause] : Array GameEvent).size 1 = [0] := rfl
  rw [hr, List.foldl_cons, List.foldl_nil, getElem?_singleton_zero_fl]
  simp only [flankingEventStep, GameEvent.becameBlocked, GameEvent.change]
  split
  · rw [← Array.foldl_toList]
    simp [flankingBlockerStep, hfind, hncr]
  · rfl

/-- CR 702.25a: If `blkId` is not found in `post.objects`, Flanking produces zero hits (`#[]`). -/
theorem matchCombatPattern_flanking_singleton_missingBlocker_empty (post : Game) (turn : Nat)
    (eo : EventObject) (blkId : ObjectId) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hnone : post.findObject? blkId = none) :
    matchCombatPattern post #[GameEvent.becameBlocked turn eo #[blkId] cause] src srcCtrl grouping
        KeywordAbility.flankingTrigger.pattern countIntoLk matchCtx? = #[] := by
  rw [matchCombatPattern_flanking_eq_foldl]
  have hr : List.range' 0 (#[GameEvent.becameBlocked turn eo #[blkId] cause] : Array GameEvent).size 1 = [0] := rfl
  rw [hr, List.foldl_cons, List.foldl_nil, getElem?_singleton_zero_fl]
  simp only [flankingEventStep, GameEvent.becameBlocked, GameEvent.change]
  split
  · rw [← Array.foldl_toList]
    simp [flankingBlockerStep, hnone]
  · rfl

/-- CR 702.25a / CR 509.3d: `seenBlockers` deduplication ensures a duplicate `blkId` in
`blockerIds` triggers Flanking at most once (yielding the exact single hit when qualifying). -/
theorem matchCombatPattern_flanking_duplicateBlocker_dedup (post : Game) (turn : Nat)
    (eo : EventObject) (blkId : ObjectId) (blk : GameObject) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hatk : (findTriggerEventObj post eo).id = src.id)
    (hfind : post.findObject? blkId = some blk)
    (hcr : post.isCreature blk = true)
    (hnofl : post.hasFlanking blk = false) :
    matchCombatPattern post #[GameEvent.becameBlocked turn eo #[blkId, blkId] cause] src srcCtrl
        grouping KeywordAbility.flankingTrigger.pattern countIntoLk matchCtx? =
      #[{ eventIdx := 0, cause := some blk, causeController := post.controllerOf blk,
          groupSourceId? := some blk.id }] := by
  rw [matchCombatPattern_flanking_eq_foldl]
  have hr : List.range' 0 (#[GameEvent.becameBlocked turn eo #[blkId, blkId] cause] : Array GameEvent).size 1 = [0] := rfl
  rw [hr, List.foldl_cons, List.foldl_nil, getElem?_singleton_zero_fl]
  simp only [flankingEventStep, GameEvent.becameBlocked, GameEvent.change,
    hatk, beq_self_eq_true, ↓reduceIte]
  rw [← Array.foldl_toList]
  simp [flankingBlockerStep, hfind, hcr, hnofl]

/-- CR 702.25a / CR 509.3d / CR 509.3f: When `src` is multi-blocked by two distinct non-flanking
creatures `blk1` and `blk2` (`b1 ≠ b2`), Flanking triggers twice—once for `blk1` and once for
`blk2`. -/
theorem matchCombatPattern_flanking_two_nonFlanking_blockers (post : Game) (turn : Nat)
    (eo : EventObject) (b1 b2 : ObjectId) (blk1 blk2 : GameObject) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hatk : (findTriggerEventObj post eo).id = src.id)
    (hne : b1 ≠ b2)
    (hfind1 : post.findObject? b1 = some blk1) (hcr1 : post.isCreature blk1 = true)
    (hnofl1 : post.hasFlanking blk1 = false)
    (hfind2 : post.findObject? b2 = some blk2) (hcr2 : post.isCreature blk2 = true)
    (hnofl2 : post.hasFlanking blk2 = false) :
    matchCombatPattern post #[GameEvent.becameBlocked turn eo #[b1, b2] cause] src srcCtrl
        grouping KeywordAbility.flankingTrigger.pattern countIntoLk matchCtx? =
      #[{ eventIdx := 0, cause := some blk1, causeController := post.controllerOf blk1,
          groupSourceId? := some blk1.id },
        { eventIdx := 0, cause := some blk2, causeController := post.controllerOf blk2,
          groupSourceId? := some blk2.id }] := by
  rw [matchCombatPattern_flanking_eq_foldl]
  have hr : List.range' 0 (#[GameEvent.becameBlocked turn eo #[b1, b2] cause] : Array GameEvent).size 1 = [0] := rfl
  rw [hr, List.foldl_cons, List.foldl_nil, getElem?_singleton_zero_fl]
  simp only [flankingEventStep, GameEvent.becameBlocked, GameEvent.change,
    hatk, beq_self_eq_true, ↓reduceIte]
  rw [← Array.foldl_toList]
  simp [flankingBlockerStep, hne.symm, hfind1, hcr1, hnofl1, hfind2, hcr2, hnofl2]

/-- CR 702.25a / CR 509.3d / CR 509.3f: When `src` is blocked by one creature `blk1` with flanking
at match time and one non-flanking creature `blk2` (`b1 ≠ b2`), Flanking triggers once—strictly for
the non-flanking creature `blk2`. -/
theorem matchCombatPattern_flanking_mixed_blockers (post : Game) (turn : Nat)
    (eo : EventObject) (b1 b2 : ObjectId) (blk1 blk2 : GameObject) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hatk : (findTriggerEventObj post eo).id = src.id)
    (hne : b1 ≠ b2)
    (hfind1 : post.findObject? b1 = some blk1) (hfl1 : post.hasFlanking blk1 = true)
    (hfind2 : post.findObject? b2 = some blk2) (hcr2 : post.isCreature blk2 = true)
    (hnofl2 : post.hasFlanking blk2 = false) :
    matchCombatPattern post #[GameEvent.becameBlocked turn eo #[b1, b2] cause] src srcCtrl
        grouping KeywordAbility.flankingTrigger.pattern countIntoLk matchCtx? =
      #[{ eventIdx := 0, cause := some blk2, causeController := post.controllerOf blk2,
          groupSourceId? := some blk2.id }] := by
  rw [matchCombatPattern_flanking_eq_foldl]
  have hr : List.range' 0 (#[GameEvent.becameBlocked turn eo #[b1, b2] cause] : Array GameEvent).size 1 = [0] := rfl
  rw [hr, List.foldl_cons, List.foldl_nil, getElem?_singleton_zero_fl]
  simp only [flankingEventStep, GameEvent.becameBlocked, GameEvent.change,
    hatk, beq_self_eq_true, ↓reduceIte]
  rw [← Array.foldl_toList]
  simp [flankingBlockerStep, hne.symm, hfind1, hfl1, hfind2, hcr2, hnofl2]

/-- Qualifying predicate for a blocker ID under Flanking (CR 702.25a): resolves to a live object
that is a creature without flanking. -/
def isQualifyingFlankingBlockerId (post : Game) (blkId : ObjectId) : Bool :=
  match post.findObject? blkId with
  | some b => post.isCreature b && !post.hasFlanking b
  | none => false

private theorem flankingBlockerStep_mem_inv (post : Game) (eIdx : Nat)
    (xs : List ObjectId) (seen : Array ObjectId) (hits : Array TriggerMatchPayload)
    (hinv : ∀ h ∈ hits,
      ∃ blkId, ∃ b, post.findObject? blkId = some b ∧
        post.isCreature b = true ∧ post.hasFlanking b = false ∧
        h = { eventIdx := eIdx, cause := some b,
              causeController := post.controllerOf b, groupSourceId? := some b.id }) :
    ∀ h ∈ (xs.foldl (flankingBlockerStep post eIdx) (seen, hits)).2,
      ∃ blkId, ∃ b, post.findObject? blkId = some b ∧
        post.isCreature b = true ∧ post.hasFlanking b = false ∧
        h = { eventIdx := eIdx, cause := some b,
              causeController := post.controllerOf b, groupSourceId? := some b.id } := by
  induction xs generalizing seen hits with
  | nil => exact hinv
  | cons blkId rest ih =>
    simp only [List.foldl_cons]
    dsimp only [flankingBlockerStep]
    cases hseen : seen.contains blkId with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih seen hits hinv
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      cases hfind : post.findObject? blkId with
      | none => exact ih (seen.push blkId) hits hinv
      | some b =>
        by_cases hqual : (post.isCreature b && !post.hasFlanking b) = true
        · simp only [hqual, ↓reduceIte]
          apply ih (seen.push blkId)
          intro h hm
          rcases Array.mem_push.mp hm with hold | rfl
          · exact hinv h hold
          · have hcr : post.isCreature b = true := ((Bool.and_eq_true _ _).mp hqual).1
            have hnofl : post.hasFlanking b = false := by
              have hnot' := ((Bool.and_eq_true _ _).mp hqual).2
              cases hf : post.hasFlanking b with
              | false => rfl
              | true => simp [hf] at hnot'
            exact ⟨blkId, b, hfind, hcr, hnofl, rfl⟩
        · simp only [hqual, Bool.false_eq_true, ↓reduceIte]
          exact ih (seen.push blkId) hits hinv

private theorem flankingBlockerStep_foldl_nodup_size (post : Game) (eIdx : Nat)
    (xs : List ObjectId) (seen : Array ObjectId) (hits : Array TriggerMatchPayload)
    (hnodup : xs.Nodup) (hdisj : ∀ x ∈ xs, seen.contains x = false) :
    (xs.foldl (flankingBlockerStep post eIdx) (seen, hits)).2.size =
      hits.size + (xs.filter (isQualifyingFlankingBlockerId post)).length := by
  induction xs generalizing seen hits with
  | nil => simp
  | cons blkId rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    have hnd := List.nodup_cons.mp hnodup
    have hnotInRest : blkId ∉ rest := hnd.1
    have hndRest : rest.Nodup := hnd.2
    have hnotSeen : seen.contains blkId = false := hdisj blkId List.mem_cons_self
    have hdisjPush : ∀ x ∈ rest, (seen.push blkId).contains x = false := by
      intro x hx
      apply Bool.eq_false_iff.mpr
      intro htrue
      rcases Array.mem_push.mp ((array_contains_objId_iff_fl (seen.push blkId) x).mp htrue) with hInSeen | rfl
      · have hf := hdisj x (List.mem_cons_of_mem blkId hx)
        have ht := (array_contains_objId_iff_fl seen x).mpr hInSeen
        exact Bool.noConfusion (hf.symm.trans ht)
      · exact hnotInRest hx
    dsimp only [flankingBlockerStep]
    simp only [hnotSeen, Bool.not_false, ↓reduceIte]
    have hqHead : isQualifyingFlankingBlockerId post blkId =
        match post.findObject? blkId with
        | some b => post.isCreature b && !post.hasFlanking b
        | none => false := rfl
    rw [hqHead]
    cases hfind : post.findObject? blkId with
    | none =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (seen.push blkId) hits hndRest hdisjPush
    | some b =>
      by_cases hqual : (post.isCreature b && !post.hasFlanking b) = true
      · simp only [hqual, ↓reduceIte, List.length_cons]
        rw [ih (seen.push blkId) _ hndRest hdisjPush, Array.size_push]
        omega
      · simp only [hqual, Bool.false_eq_true, ↓reduceIte]
        exact ih (seen.push blkId) hits hndRest hdisjPush

/-- CR 702.25a / CR 509.3d / CR 509.3f: For ANY `blockerIds` array on a singleton `becameBlocked`
event, every Flanking trigger hit produced by `matchCombatPattern` carries a qualifying live
creature `b` without flanking (`post.isCreature b = true ∧ post.hasFlanking b = false`) as its
`cause`. -/
theorem matchCombatPattern_flanking_singleton_mem_qualifying (post : Game) (turn : Nat)
    (eo : EventObject) (blockerIds : Array ObjectId) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    ∀ h ∈ matchCombatPattern post #[GameEvent.becameBlocked turn eo blockerIds cause] src srcCtrl
        grouping KeywordAbility.flankingTrigger.pattern countIntoLk matchCtx?,
      ∃ blkId, ∃ b, post.findObject? blkId = some b ∧
        post.isCreature b = true ∧ post.hasFlanking b = false ∧
        h = { eventIdx := 0, cause := some b,
              causeController := post.controllerOf b, groupSourceId? := some b.id } := by
  rw [matchCombatPattern_flanking_eq_foldl]
  have hr : List.range' 0 (#[GameEvent.becameBlocked turn eo blockerIds cause] : Array GameEvent).size 1 = [0] := rfl
  rw [hr, List.foldl_cons, List.foldl_nil, getElem?_singleton_zero_fl]
  simp only [flankingEventStep, GameEvent.becameBlocked, GameEvent.change]
  split
  · rw [← Array.foldl_toList]
    exact flankingBlockerStep_mem_inv post 0 blockerIds.toList #[] #[] (fun _ hm => nomatch hm)
  · intro _ hm; exact nomatch hm

/-- CR 702.25a / CR 509.3d / CR 509.3f: When `src` becomes blocked by any duplicate-free array of
blockers `blockerIds` (`blockerIds.toList.Nodup`), the exact number of Flanking trigger hits equals
the number of qualifying creatures without flanking in `blockerIds` (one trigger per non-flanking
blocker, zero for flanking blockers). -/
theorem matchCombatPattern_flanking_singleton_nodup_size (post : Game) (turn : Nat)
    (eo : EventObject) (blockerIds : Array ObjectId) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hatk : (findTriggerEventObj post eo).id = src.id)
    (hnodup : blockerIds.toList.Nodup) :
    (matchCombatPattern post #[GameEvent.becameBlocked turn eo blockerIds cause] src srcCtrl
        grouping KeywordAbility.flankingTrigger.pattern countIntoLk matchCtx?).size =
      (blockerIds.filter (isQualifyingFlankingBlockerId post)).size := by
  rw [matchCombatPattern_flanking_eq_foldl]
  have hr : List.range' 0 (#[GameEvent.becameBlocked turn eo blockerIds cause] : Array GameEvent).size 1 = [0] := rfl
  rw [hr, List.foldl_cons, List.foldl_nil, getElem?_singleton_zero_fl]
  simp only [flankingEventStep, GameEvent.becameBlocked, GameEvent.change,
    hatk, beq_self_eq_true, ↓reduceIte]
  rw [← Array.foldl_toList]
  have h := flankingBlockerStep_foldl_nodup_size post 0 blockerIds.toList #[] #[] hnodup
    (fun x _ => array_empty_contains_objId_fl x)
  simp only [Array.size_empty, Nat.zero_add] at h
  rw [h, ← Array.length_toList, Array.toList_filter]

private theorem flankingBlockerStep_size_shift (post : Game) (eIdx : Nat)
    (xs : List ObjectId) (seen : Array ObjectId) (hits : Array TriggerMatchPayload) :
    (xs.foldl (flankingBlockerStep post eIdx) (seen, hits)).2.size =
      hits.size + (xs.foldl (flankingBlockerStep post eIdx) (seen, #[])).2.size := by
  induction xs generalizing seen hits with
  | nil => simp
  | cons blkId rest ih =>
    simp only [List.foldl_cons]
    dsimp only [flankingBlockerStep]
    split
    · cases hfind : post.findObject? blkId with
      | none => exact ih (seen.push blkId) hits
      | some b =>
        by_cases hqual : (post.isCreature b && !post.hasFlanking b) = true
        · simp only [hqual, ↓reduceIte]
          rw [ih (seen.push blkId) (hits.push _), ih (seen.push blkId) (#[].push _)]
          simp only [Array.size_push, Array.size_empty]
          omega
        · simp only [hqual, Bool.false_eq_true, ↓reduceIte]
          exact ih (seen.push blkId) hits
    · exact ih seen hits

/-- Pure count of Flanking trigger hits generated by a single `GameEvent` for attacker `src`. -/
def flankingEventHitCount (post : Game) (src : GameObject) (e : GameEvent) : Nat :=
  match e.change with
  | .rules (.combat (.becameBlocked attackerSnap blockerIds))
  | .rules (.combat (.addedBlockers attackerSnap blockerIds _ _)) =>
    if src.id == (findTriggerEventObj post attackerSnap).id then
      (blockerIds.foldl (flankingBlockerStep post 0) (#[], #[])).2.size
    else 0
  | _ => 0

private theorem flankingBlockerStep_size_eIdx_indep (post : Game) (eIdx1 eIdx2 : Nat)
    (xs : List ObjectId) (seen : Array ObjectId) (h1 h2 : Array TriggerMatchPayload)
    (hsz : h1.size = h2.size) :
    (xs.foldl (flankingBlockerStep post eIdx1) (seen, h1)).2.size =
      (xs.foldl (flankingBlockerStep post eIdx2) (seen, h2)).2.size := by
  induction xs generalizing seen h1 h2 with
  | nil => exact hsz
  | cons blkId rest ih =>
    simp only [List.foldl_cons]
    dsimp only [flankingBlockerStep]
    split
    · cases hfind : post.findObject? blkId with
      | none => exact ih (seen.push blkId) h1 h2 hsz
      | some b =>
        by_cases hqual : (post.isCreature b && !post.hasFlanking b) = true
        · simp only [hqual, ↓reduceIte]
          exact ih (seen.push blkId) _ _ (by simp [hsz])
        · simp only [hqual, Bool.false_eq_true, ↓reduceIte]
          exact ih (seen.push blkId) h1 h2 hsz
    · exact ih seen h1 h2 hsz

/-- CR 702.25a / CR 509.3d: Across ANY simultaneous batch of events, the total number of Flanking
trigger hits produced by `matchCombatPattern` equals the sum of `flankingEventHitCount post src e`
across all `e ∈ batch`. -/
theorem matchCombatPattern_flanking_batch_size (post : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    (matchCombatPattern post batch src srcCtrl grouping
        KeywordAbility.flankingTrigger.pattern countIntoLk matchCtx?).size =
      batch.foldl (fun acc e => acc + flankingEventHitCount post src e) 0 := by
  rw [matchCombatPattern_flanking_eq_foldl]
  have hcount : ∀ (k start : Nat) (acc : Array TriggerMatchPayload),
      batch.size - start = k →
      ((List.range' start k 1).foldl (fun hits i =>
          match batch[i]? with
          | some e => flankingEventStep post src i hits e
          | none => hits) acc).size =
        (batch.toList.drop start).foldl (fun n e => n + flankingEventHitCount post src e) acc.size := by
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
      rw [hdrop, List.foldl_cons]
      have hget : batch[start]? = some (batch.toList[start]'hltL) := by
        rw [Array.getElem?_eq_getElem hlt]; rfl
      rw [hget]
      have hstepSize :
          (flankingEventStep post src start acc (batch.toList[start]'hltL)).size =
            acc.size + flankingEventHitCount post src (batch.toList[start]'hltL) := by
        unfold flankingEventStep flankingEventHitCount
        cases hch : (batch.toList[start]'hltL).change with
        | engine _ => simp
        | rules r =>
          cases r with
          | combat c =>
            cases c with
            | becameBlocked eo blks | addedBlockers eo blks _ _ =>
              dsimp only
              by_cases hatk : (src.id == (findTriggerEventObj post eo).id) = true
              · simp only [hatk, ↓reduceIte]
                rw [← Array.foldl_toList, ← Array.foldl_toList,
                  flankingBlockerStep_size_shift post start blks.toList #[] acc,
                  flankingBlockerStep_size_eIdx_indep post start 0 blks.toList #[] #[] #[] rfl]
              · simp [hatk]
            | _ => simp
          | _ => simp
      rw [hstepSize]
  have h0 := hcount batch.size 0 #[] (Nat.sub_zero batch.size)
  simp only [Array.size_empty, List.drop_zero] at h0
  rw [h0, ← Array.foldl_toList]

/-! ### 6. CR 702.25a–b / CR 113.6 / CR 508.3a / CR 509.3d / CR 603.2d / CR 603.4 / CR 800.4d — Zone Scope, Unconditional Firing, Doubling & Departed Players -/

/-- CR 113.6 / CR 702.25a: `flankingTrigger` is active exclusively on the battlefield. -/
theorem flankingTrigger_activeZones_contains_iff (zk : ZoneKind) :
    KeywordAbility.flankingTrigger.activeZones.contains zk = true ↔ zk = .battlefield := by
  change (#[ZoneKind.battlefield]).contains zk = true ↔ zk = .battlefield
  cases zk <;> (simp [Array.contains]; rfl)

/-- CR 702.25a / CR 603.4: `flankingTrigger` has no intervening-`"if"` condition, no outer `when`
conditions, and no optional-once-each-turn guard, so `triggerConditionHolds` is unconditionally
`true` (in particular, granting flanking to the blocking creature while the trigger is on the stack
does NOT prevent resolution). -/
theorem triggerConditionHolds_flanking (g : Game) (controller : PlayerId)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller KeywordAbility.flankingTrigger cause source causeController = true := by
  unfold triggerConditionHolds
  simp [KeywordAbility.flankingTrigger, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.26b: A non-battlefield (or phased-out) non-emblem permanent receives `0`
extra trigger copies from `Game.extraTriggerCopies`. -/
theorem extraTriggerCopies_nonBattlefield_nonEmblem_fl (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 := by
  unfold extraTriggerCopies
  simp [hnotBf, hnotEmb]

private theorem activeEffects_extraTrigger_zero_fl (g : Game) (source : GameObject)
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

/-- CR 508.3a / CR 509.3d / CR 603.2d / CR 702.25a: An attack-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount thisCombatOnly)) incEmb)`)
contributes `0` extra trigger copies when the triggering event is `GameEvent.becameBlocked`—because
Flanking is a Declare Blockers trigger, NOT an attack trigger. -/
theorem extraTriggerCopies_flanking_attackDoubler_zero (g : Game) (controller : PlayerId)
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
      (matchedPat? := some KeywordAbility.flankingTrigger.pattern) = 0 := by
  unfold extraTriggerCopies
  simp only [hsrcBf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hperms,
    GameEvent.becameBlocked]
  have h2 := activeEffects_extraTrigger_zero_fl g source hnoEff
  have hadd0 : ∀ (a b : Nat), a = 0 → b = 0 → a + b = 0 := by intro a b ha hb; omega
  refine hadd0 _ _ ?_ h2
  simp only [← Array.foldl_toList]
  simp [hstat, RuleModification.flatten, GameEvent.change]

/-- CR 603.2d / CR 702.25a: An event-agnostic permanent trigger doubler static
(`.trigger (.extraTrigger sc extra none incEmb)`) whose scope matches battlefield permanent `source`
adds at least `extra` extra trigger copies on `GameEvent.becameBlocked`. -/
theorem extraTriggerCopies_flanking_unfilteredDoubler_adds (g : Game)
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

/-- CR 603.2d / CR 702.25a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies to `g.extraTriggerCopies`
for a battlefield permanent `source`. -/
theorem extraTriggerCopies_flanking_activeEffect_adds (g : Game)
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

/-- CR 800.4d / CR 702.25a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when
all candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop_fl (g : Game) (wts : Array WaitingTrigger)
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
theorem mem_battlefield_iff_fl (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 110.1 / CR 702.26b: Phased-out permanents are excluded from `g.battlefield`. -/
theorem not_mem_battlefield_of_phasedOut_fl (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_fl]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

/-- CR 509.1g / CR 702.25a: Applying a singleton `CombatEvent.blockersDeclared p #[(blocker, attackerId)]`
to a blocker found at index `i` in `g.objects` records `attackerId` in `status.blocking`. -/
theorem applyCombatEvent_blockersDeclared_singleton_records_blocking_fl (g : Game) (p : PlayerId)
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
    exact (array_contains_objId_iff_fl _ attackerId).mp hcont
  · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
    exact Array.mem_push_self

/-- CR 509.1h / CR 702.25a: Applying `CombatEvent.becameBlocked` to an attacker found at index `i`
in `g.objects` sets its `status.blocked` to `true`. -/
theorem applyCombatEvent_becameBlocked_sets_blocked_fl (g : Game) (eo : EventObject)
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
theorem applyCombatEvent_remainedUnblocked_fl (g : Game) (eo : EventObject) :
    g.applyCombatEvent (.remainedUnblocked eo) = g := rfl

/-- CR 509.1h: `applyRulesEvent` on `.combat (.remainedUnblocked eo)` leaves `Game` unchanged. -/
theorem applyRulesEvent_remainedUnblocked_fl (g : Game) (eo : EventObject)
    (evIdx? : Option Nat := none) :
    g.applyRulesEvent (.combat (.remainedUnblocked eo)) evIdx? = g := rfl

/-- CR 506.4: Applying `CombatEvent.removedFromCombat` to an object at index `i` in `g.objects`
clears `attackingTarget = none`, `blocking = #[]`, and `blocked = false`. -/
theorem applyCombatEvent_removedFromCombat_clears_combat_fl (g : Game) (eo : EventObject)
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

/-! ### 8. CR 702.25a–b / CR 113.7a / CR 400.7 / CR 506.4 / CR 514.2 / CR 603.4 / CR 611.2a,c / CR 613.4c–d / CR 700.7 / CR 702.26b — Resolution, Layer 7c–7d & Cleanup Expiry -/

/-- CR 702.25a / CR 611.2a: Evaluating `DurationExpr.untilEndOfTurn` always produces
`some .untilEndOfTurn`. -/
theorem evalDuration_untilEndOfTurn_fl (g : Game) (env : EvalEnv) :
    EvalExpr.evalDuration g env .untilEndOfTurn = some .untilEndOfTurn := rfl

/-- CR 702.25a: Evaluating a constant integer `ValueExpr.const z` yields `z`. -/
theorem evalValue_const_fl (g : Game) (env : EvalEnv) (z : Int) :
    EvalExpr.evalValue g env (.const z) = z := rfl

/-- CR 702.25a / CR 611.2c / CR 613.4c: `ContinuousEffectSpec.pump oid (-1) (-1)` is the exact
object-locked `.layered (.objects #[oid]) (.ptModify (-1) (-1)) .untilEndOfTurn` continuous effect. -/
theorem pump_flanking_spec (oid : ObjectId) :
    ContinuousEffectSpec.pump oid (-1) (-1) =
      .layered (.objects #[oid]) (.ptModify (-1) (-1)) .untilEndOfTurn := rfl

/-- CR 702.25a / CR 113.7a / CR 506.4: When `env.lkiObjects = #[]`,
`env.lookBackState? = none`, `env.triggerSubjectIds = #[]`, `env.triggerSubjectId = some blkId`,
and `g.findLiveSourceObject? blkId = some blk`, resolving `.triggerSubject` via `resolveLiveObjects`
yields `#[blk]`—completely independent of whether the attacking creature (`env.sourceId`) is still
on the battlefield or still has flanking. -/
theorem resolveLiveObjects_triggerSubject_live_fl (g : Game) (env : EvalEnv) (blkId : ObjectId)
    (blk : GameObject)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hids : env.triggerSubjectIds = #[])
    (hsubj : env.triggerSubjectId = some blkId)
    (hlive : g.findLiveSourceObject? blkId = some blk) :
    resolveLiveObjects g env .triggerSubject = #[blk] := by
  unfold resolveLiveObjects EvalExpr.evalObjects EvalExpr.evalObjectsWith
  change (EvalExpr.resolveRefViewsWith EvalExpr.fullOps g env .triggerSubject).filterMap ObjectView.live? = #[blk]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps EvalExpr.resolveObjectView? EvalExpr.boardState
  simp [hlki, hlb, hids, hsubj, hlive, ObjectView.live?]

/-- CR 400.7 / CR 702.25a: When `env.lkiObjects = #[]`, `env.lookBackState? = none`,
`env.triggerSubjectIds = #[]`, `env.triggerSubjectId = some blkId`, and
`g.findLiveSourceObject? blkId = none` (the blocking creature left the battlefield so only LKI
exists), `resolveLiveObjects g env .triggerSubject = #[]`. -/
theorem resolveLiveObjects_triggerSubject_departed_fl (g : Game) (env : EvalEnv) (blkId : ObjectId)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hids : env.triggerSubjectIds = #[])
    (hsubj : env.triggerSubjectId = some blkId)
    (hnone : g.findLiveSourceObject? blkId = none) :
    resolveLiveObjects g env .triggerSubject = #[] := by
  unfold resolveLiveObjects EvalExpr.evalObjects EvalExpr.evalObjectsWith
  change (EvalExpr.resolveRefViewsWith EvalExpr.fullOps g env .triggerSubject).filterMap ObjectView.live? = #[]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps EvalExpr.resolveObjectView? EvalExpr.boardState
  simp only [hlki, hlb, hids, hsubj, hnone, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Option.getD_none, Array.find?_empty, Option.map_none]
  cases env.lkiOf? blkId with
  | some _ => rfl
  | none =>
    cases g.lastKnownBefore? blkId with
    | some _ => rfl
    | none =>
      cases env.triggerSubjectSnapshot with
      | some _ => rfl
      | none => rfl

/-- CR 702.25a: The instruction body of `flankingTrigger` is
`.installEffect (.applyContinuous .untilEndOfTurn .triggerSubject (.modifyPT (.const (-1)) (.const (-1))))`. -/
theorem flankingTrigger_body_eq :
    KeywordAbility.flankingTrigger.effect.body =
      .installEffect (.applyContinuous .untilEndOfTurn .triggerSubject
        (.modifyPT (.const (-1)) (.const (-1)))) := rfl

/-- CR 702.25a / CR 113.7a / CR 506.4 / CR 603.4 / CR 611.2a,c / CR 700.7: Resolving
`flankingTrigger`'s `InstallEffectOp` when the blocking creature `blk` (in `ctx.triggerSubjectId`)
is live and phased in on the battlefield (`blk.isOnBattlefield = true`) executes
`pumpPermanent cur (-1) (-1)` inside a single batch and returns `succeeded = true`—with NO check on
whether the attacking creature is still on the battlefield or retains flanking (CR 113.7a), nor
whether `blk` later gained flanking (CR 603.4), was removed from combat (CR 506.4), or ceased to be
a creature (CR 700.7). -/
theorem execInstallEffect_flanking_live (g : Game) (ctx : InterpCtx) (blkId : ObjectId)
    (blk : GameObject)
    (hlki : g.currentTriggerLkiObjects = #[])
    (hids : ctx.triggerSubjectIds = #[])
    (hsubj : ctx.triggerSubjectId = some blkId)
    (hlive : g.findLiveSourceObject? blkId = some blk)
    (hbf : blk.isOnBattlefield = true) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .triggerSubject
          (.modifyPT (.const (-1)) (.const (-1)))) =
      (g.withBatch (some (interpCause g ctx)) (fun g' =>
        match g'.findObject? blk.id with
        | some cur =>
          if cur.isOnBattlefield then g'.pumpPermanent cur (-1) (-1) else g'
        | none => g'),
       some { objects := #[blk.id], movedCount := 1, succeeded := true }) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvIds : (interpEnv g ctx).triggerSubjectIds = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hids]
  have hEnvSubj : (interpEnv g ctx).triggerSubjectId = some blkId := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsubj]
  have hres : resolveLiveObjects g (interpEnv g ctx) .triggerSubject = #[blk] :=
    resolveLiveObjects_triggerSubject_live_fl g (interpEnv g ctx) blkId blk
      hEnvLki hEnvLb hEnvIds hEnvSubj hlive
  have hfilt : (#[blk] : Array GameObject).filter (·.isOnBattlefield) = #[blk] := by
    simp [hbf]
  have hsome : ctx.triggerSubjectId.isSome = true := by simp [hsubj]
  rw [execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_triggerSubject g ctx
    (-1) (-1) hsome]
  dsimp only
  rw [hres, hfilt]
  have hemp : (#[blk] : Array GameObject).isEmpty = false := rfl
  have hsz : (#[blk] : Array GameObject).size = 1 := rfl
  have hmap : (#[blk] : Array GameObject).map (·.id) = #[blk.id] := by simp
  rw [hemp, hsz, hmap]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  rfl

/-- CR 400.7 / CR 702.25a: Resolving `flankingTrigger`'s `InstallEffectOp` when the blocking
creature has left the battlefield (`g.findLiveSourceObject? blkId = none`) installs NO continuous
effect and leaves `g` completely unchanged (never falling back to the attacking creature
`ctx.sourceId`). -/
theorem execInstallEffect_flanking_departed (g : Game) (ctx : InterpCtx) (blkId : ObjectId)
    (hlki : g.currentTriggerLkiObjects = #[])
    (hids : ctx.triggerSubjectIds = #[])
    (hsubj : ctx.triggerSubjectId = some blkId)
    (hnone : g.findLiveSourceObject? blkId = none) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .triggerSubject
          (.modifyPT (.const (-1)) (.const (-1)))) =
      (g, none) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvIds : (interpEnv g ctx).triggerSubjectIds = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hids]
  have hEnvSubj : (interpEnv g ctx).triggerSubjectId = some blkId := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsubj]
  have hres : resolveLiveObjects g (interpEnv g ctx) .triggerSubject = #[] :=
    resolveLiveObjects_triggerSubject_departed_fl g (interpEnv g ctx) blkId
      hEnvLki hEnvLb hEnvIds hEnvSubj hnone
  have hsome : ctx.triggerSubjectId.isSome = true := by simp [hsubj]
  rw [execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_triggerSubject g ctx
    (-1) (-1) hsome]
  simp [hres]

/-- CR 400.7 / CR 702.26b / CR 702.25a: Resolving `flankingTrigger`'s `InstallEffectOp` when the
blocking creature is no longer phased in on the battlefield (`blk.isOnBattlefield = false`,
covering both non-battlefield zones per CR 400.7 and phased-out permanents per CR 702.26b) installs
NO continuous effect and leaves `g` unchanged. -/
theorem execInstallEffect_flanking_not_on_battlefield (g : Game) (ctx : InterpCtx)
    (blkId : ObjectId) (blk : GameObject)
    (hlki : g.currentTriggerLkiObjects = #[])
    (hids : ctx.triggerSubjectIds = #[])
    (hsubj : ctx.triggerSubjectId = some blkId)
    (hlive : g.findLiveSourceObject? blkId = some blk)
    (hnotBf : blk.isOnBattlefield = false) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .triggerSubject
          (.modifyPT (.const (-1)) (.const (-1)))) =
      (g, none) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvIds : (interpEnv g ctx).triggerSubjectIds = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hids]
  have hEnvSubj : (interpEnv g ctx).triggerSubjectId = some blkId := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsubj]
  have hres : resolveLiveObjects g (interpEnv g ctx) .triggerSubject = #[blk] :=
    resolveLiveObjects_triggerSubject_live_fl g (interpEnv g ctx) blkId blk
      hEnvLki hEnvLb hEnvIds hEnvSubj hlive
  have hsome : ctx.triggerSubjectId.isSome = true := by simp [hsubj]
  rw [execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_triggerSubject g ctx
    (-1) (-1) hsome]
  simp [hres, hnotBf]

/-- CR 702.25a / CR 611.2a / CR 613.4c: `Game.pumpPermanent o (-1) (-1)` (with default
`trample := false`) creates `ContinuousEffectSpec.pump o.id (-1) (-1)` and logs the
`-1 / -1 until end of turn` message. -/
theorem pumpPermanent_flanking_eq (g : Game) (o : GameObject) :
    g.pumpPermanent o (-1) (-1) =
      let g1 := g.createEffect (.pump o.id (-1) (-1))
      g1.logMsg s!"{g1.name o} gets {signedStat (-1)}/{signedStat (-1)} until end of turn" := by
  unfold pumpPermanent
  simp [toString]

/-- CR 702.25a / CR 611.2a: Applying `ContinuousEffectEvent.created eid (.pump oid (-1) (-1))`
pushes `(eid, .pump oid (-1) (-1))` onto `g.activeEffects`. -/
theorem applyContinuousEffectEvent_created_flankingPump (g : Game) (eid : EffectId)
    (oid : ObjectId) :
    (g.applyContinuousEffectEvent (.created eid (.pump oid (-1) (-1)))).activeEffects =
      g.activeEffects.push (eid, .pump oid (-1) (-1)) := rfl

/-- CR 611.2c / CR 702.25a: An `.objects #[oid]` continuous effect scope matches `o` iff
`oid == o.id` (completely independent of controller, creature type, keywords, or combat status). -/
theorem scopeMatches_objects_singleton_fl (g : Game) (oid : ObjectId) (o : GameObject)
    (eid? : Option EffectId := none) (dur? : Option EffectDuration := none) :
    g.scopeMatches (.objects #[oid]) o eid? dur? = (oid == o.id) := by
  unfold scopeMatches
  exact array_singleton_contains_objId_fl oid o.id

/-- CR 611.2a / CR 702.25a: `EffectDuration.untilEndOfTurn` is always active while present in
`g.activeEffects`. -/
theorem durationActive_untilEndOfTurn_fl (g : Game) :
    g.durationActive .untilEndOfTurn = true := rfl

private def layerSummaryStepFl (ls : LayerSummary) (s : ContinuousEffectSpec) : LayerSummary :=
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

private theorem layerSummary_eq_foldl_fl (g : Game) :
    g.layerSummary =
      g.activeEffects.foldl (fun ls (_, s) => layerSummaryStepFl ls s) {} := by
  unfold Game.layerSummary
  by_cases hemp : g.activeEffects.isEmpty = true
  · have hnil : g.activeEffects = #[] := Array.isEmpty_iff.mp hemp
    simp [hnil]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hf : (forIn g.activeEffects ({} : LayerSummary)
        (fun p ls => pure (ForInStep.yield (layerSummaryStepFl ls p.2))) : Id LayerSummary) =
        pure (g.activeEffects.foldl (fun ls (_, s) => layerSummaryStepFl ls s) {}) :=
      forIn_array_foldl_id_fl g.activeEffects {} (fun ls p => layerSummaryStepFl ls p.2)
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
          pure (ForInStep.yield (layerSummaryStepFl ls p.2)) := by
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
          dsimp only [layerSummaryStepFl]
          split <;> rfl
        | _ => rfl
      | _ => rfl
    dsimp only [Id.run, bind, pure] at hf ⊢
    rw [← hf]
    congr 1
    funext p ls
    exact hbody p ls

/-- CR 702.25a / CR 613.4c: Pushing a Flanking `-1 / -1` pump effect onto `g.activeEffects` sets
`layerSummary.hasPtModify := true` and leaves every other `LayerSummary` flag unchanged. -/
theorem layerSummary_push_flankingPump (g : Game) (eid : EffectId) (oid : ObjectId) :
    ({ g with activeEffects := g.activeEffects.push (eid, .pump oid (-1) (-1)) }).layerSummary =
      { g.layerSummary with hasPtModify := true } := by
  rw [layerSummary_eq_foldl_fl, layerSummary_eq_foldl_fl, Array.foldl_push]
  rfl

/-- CR 613.4c: LKI snapshots always have `pumpOf = (0, 0)`. -/
theorem pumpOf_lkiSnapshot_fl (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.pumpOf o = (0, 0) := by
  unfold pumpOf
  simp [hlki]

private theorem layerSummaryStepFl_hasPtModify_mono (ls : LayerSummary) (s : ContinuousEffectSpec)
    (h : ls.hasPtModify = true) :
    (layerSummaryStepFl ls s).hasPtModify = true := by
  cases s with
  | layered sc eff d =>
    cases eff with
    | ptCda c => cases c <;> simp [layerSummaryStepFl, h]
    | _ => simp [layerSummaryStepFl, h]
  | permission _ pr _ =>
    cases pr <;> simp [layerSummaryStepFl, h]
  | gameRule gr _ =>
    cases gr with
    | cantHaveKeywords _ _ kws =>
      dsimp only [layerSummaryStepFl]
      split <;> simp [h]
    | _ => simp [layerSummaryStepFl, h]
  | _ => simp [layerSummaryStepFl, h]

private theorem layerSummary_hasPtModify_of_mem_flankingPump (g : Game) (eid : EffectId)
    (oid : ObjectId)
    (hmem : (eid, ContinuousEffectSpec.pump oid (-1) (-1)) ∈ g.activeEffects) :
    g.layerSummary.hasPtModify = true := by
  rw [layerSummary_eq_foldl_fl, ← Array.foldl_toList]
  have hmemL := Array.mem_toList_iff.mpr hmem
  suffices ∀ (xs : List (EffectId × ContinuousEffect)) (ls : LayerSummary),
      (eid, ContinuousEffectSpec.pump oid (-1) (-1)) ∈ xs →
      (xs.foldl (fun acc (_, s) => layerSummaryStepFl acc s) ls).hasPtModify = true from
    this g.activeEffects.toList {} hmemL
  have hkeep : ∀ (xs : List (EffectId × ContinuousEffect)) (ls : LayerSummary),
      ls.hasPtModify = true →
      (xs.foldl (fun acc (_, s) => layerSummaryStepFl acc s) ls).hasPtModify = true := by
    intro xs
    induction xs with
    | nil => intro ls h; exact h
    | cons p rest ih =>
      intro ls h
      simp only [List.foldl_cons]
      exact ih _ (layerSummaryStepFl_hasPtModify_mono ls p.2 h)
  intro xs
  induction xs with
  | nil => intro _ h; cases h
  | cons p rest ih =>
    intro ls h
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact hkeep rest _ rfl
    · exact ih _ hrest

/-- CR 702.25a / CR 613.4c: A single active Flanking `-1 / -1` pump on `o.id` contributes exactly
`(-1, -1)` to `g.pumpOf o`. -/
theorem pumpOf_singleton_flanking_self (g : Game) (eid : EffectId) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = #[(eid, .pump o.id (-1) (-1))]) :
    g.pumpOf o = (-1, -1) := by
  have hpt : g.layerSummary.hasPtModify = true :=
    layerSummary_hasPtModify_of_mem_flankingPump g eid o.id (by simp [heff])
  unfold pumpOf
  simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, heff]
  rw [← Array.foldl_toList]
  simp [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_fl, durationActive_untilEndOfTurn_fl]

/-- CR 702.25a / CR 613.4c: A single active Flanking `-1 / -1` pump on `oid` contributes `(0, 0)` to
any other creature `o'` with `o'.id ≠ oid`. -/
theorem pumpOf_singleton_flanking_other (g : Game) (eid : EffectId) (oid : ObjectId)
    (o' : GameObject) (hne : oid ≠ o'.id)
    (heff : g.activeEffects = #[(eid, .pump oid (-1) (-1))]) :
    g.pumpOf o' = (0, 0) := by
  unfold pumpOf
  by_cases hskip : (o'.isLkiSnapshot || !g.layerSummary.hasPtModify) = true
  · simp [hskip]
  · simp only [hskip, heff]
    rw [← Array.foldl_toList]
    simp [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_fl,
      durationActive_untilEndOfTurn_fl, beq_false_of_ne hne]

/-- CR 702.25b / CR 613.4c: Multiple resolved Flanking triggers `es : Array EffectId` on `oid`
(from multiple cumulative instances of Flanking or multiple combat phases) accumulate additively
into `(-Int.ofNat es.size, -Int.ofNat es.size)` on `o` when `o.id = oid`, and `(0, 0)` on any other
object `o'` with `o'.id ≠ oid`. -/
theorem pumpOf_flanking_multi (g : Game) (oid : ObjectId) (o : GameObject)
    (es : Array EffectId) (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = es.map fun eid =>
      (eid, ContinuousEffectSpec.pump oid (-1) (-1))) :
    g.pumpOf o =
      if oid == o.id then
        (-Int.ofNat es.size, -Int.ofNat es.size)
      else (0, 0) := by
  by_cases hemp : es.isEmpty = true
  · have hnil : es = #[] := Array.isEmpty_iff.mp hemp
    have hact : g.activeEffects = #[] := by simp [heff, hnil]
    have hnoPt : g.layerSummary.hasPtModify = false := by
      rw [layerSummary_eq_foldl_fl, hact]; rfl
    unfold pumpOf
    simp [hnotLki, hnoPt, hnil]
  · have hne : es.size > 0 := by
      cases hsz : es.size with
      | zero => exact absurd (Array.isEmpty_iff_size_eq_zero.mpr hsz) hemp
      | succ _ => exact Nat.zero_lt_succ _
    have hmem0 : (es[0], ContinuousEffectSpec.pump oid (-1) (-1)) ∈ g.activeEffects := by
      rw [heff]
      exact Array.mem_map.mpr ⟨es[0], Array.getElem_mem hne, rfl⟩
    have hpt : g.layerSummary.hasPtModify = true :=
      layerSummary_hasPtModify_of_mem_flankingPump g es[0] oid hmem0
    unfold pumpOf
    simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, heff]
    rw [← Array.foldl_toList, Array.toList_map, List.foldl_map]
    suffices ∀ (xs : List EffectId) (ap atg : Int),
        xs.foldl (fun (acc : Int × Int) (eid : EffectId) =>
          if g.scopeMatches (.objects #[oid]) o (eid? := some eid) (dur? := some .untilEndOfTurn) &&
              g.durationActive .untilEndOfTurn then
            (acc.1 + (-1), acc.2 + (-1))
          else acc) (ap, atg) =
        if oid == o.id then
          (ap - Int.ofNat xs.length, atg - Int.ofNat xs.length)
        else (ap, atg) by
      have h := this es.toList 0 0
      simpa [ContinuousEffectSpec.pump] using h
    intro xs
    induction xs with
    | nil =>
      intro ap atg
      split <;> simp
    | cons eid rest ih =>
      intro ap atg
      rw [List.foldl_cons]
      have hstep :
          (if g.scopeMatches (.objects #[oid]) o (eid? := some eid) (dur? := some .untilEndOfTurn) &&
              g.durationActive .untilEndOfTurn then
            (ap + (-1), atg + (-1))
           else (ap, atg)) =
          if oid == o.id then (ap + (-1), atg + (-1)) else (ap, atg) := by
        simp [scopeMatches_objects_singleton_fl, durationActive_untilEndOfTurn_fl]
      rw [hstep]
      cases hEq : (oid == o.id) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hrec := ih ap atg
        simpa [hEq] using hrec
      | true =>
        simp only [↓reduceIte, List.length_cons]
        have hrec := ih (ap + (-1)) (atg + (-1))
        simp only [hEq, ↓reduceIte] at hrec
        rw [hrec]
        have hsucc : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 :=
          Int.natCast_add rest.length 1
        rw [hsucc]
        exact Prod.ext (by omega) (by omega)

/-- Predicate for active effects whose `scopeMatches` and `durationActive` are purely object-locked
and `.untilEndOfTurn` (covering `.pump` and `.ptSwitch` effects), so appending a Flanking pump
effect leaves their `pumpOf` and `switchCnt` evaluations unchanged. -/
def isEotObjectPtOrSwitchEffectFl : ContinuousEffectSpec → Bool
  | .layered (.objects _) (.ptModify _ _) .untilEndOfTurn => true
  | .layered (.objects _) .ptSwitch .untilEndOfTurn => true
  | _ => false

/-- CR 702.25a–b / CR 613.4c: Pushing a Flanking `-1 / -1` pump onto any `g` whose existing active
effects are object-locked until-end-of-turn P/T-modify or P/T-switch effects adds `(-1, -1)` to
`g.pumpOf o` when `o.id = oid` and `(0, 0)` otherwise. -/
theorem pumpOf_push_flanking_of_ptOrSwitch (g : Game) (eid : EffectId) (oid : ObjectId)
    (o : GameObject) (hnotLki : o.isLkiSnapshot = false)
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffectFl p.2 = true) :
    let g' := { g with activeEffects := g.activeEffects.push (eid, .pump oid (-1) (-1)) }
    g'.pumpOf o =
      if oid == o.id then
        ((g.pumpOf o).1 + (-1), (g.pumpOf o).2 + (-1))
      else g.pumpOf o := by
  dsimp only
  let g' : Game := { g with activeEffects := g.activeEffects.push (eid, .pump oid (-1) (-1)) }
  have hpt' : g'.layerSummary.hasPtModify = true := by
    change ({ g with activeEffects := g.activeEffects.push (eid, .pump oid (-1) (-1)) }).layerSummary.hasPtModify = true
    rw [layerSummary_push_flankingPump]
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
            simp [scopeMatches, durationActive_untilEndOfTurn_fl]
          | _ => simp [h2, isEotObjectPtOrSwitchEffectFl] at hok
        | ptSwitch => rfl
        | _ => simp [h2, isEotObjectPtOrSwitchEffectFl] at hok
      | _ => simp [h2, isEotObjectPtOrSwitchEffectFl] at hok
    | _ => simp [h2, isEotObjectPtOrSwitchEffectFl] at hok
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
          rw [layerSummary_eq_foldl_fl, ← Array.foldl_toList]
          have hmemL := Array.mem_toList_iff.mpr hp
          suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              p ∈ xs →
              (xs.foldl (fun acc (_, s) => layerSummaryStepFl acc s) ls).hasPtModify = true from
            this g.activeEffects.toList {} hmemL
          have hkeep : ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              ls.hasPtModify = true →
              (xs.foldl (fun acc (_, s) => layerSummaryStepFl acc s) ls).hasPtModify = true := by
            intro xs
            induction xs with
            | nil => intro _ h; exact h
            | cons q rest ih =>
              intro ls h
              simp only [List.foldl_cons]
              exact ih _ (layerSummaryStepFl_hasPtModify_mono ls q.2 h)
          intro xs
          induction xs with
          | nil => intro _ h; cases h
          | cons q rest ih =>
            intro ls h
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp h with rfl | hrest
            · exact hkeep rest _ (by simp [hEq, layerSummaryStepFl])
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
  change (g.activeEffects.push (eid, .pump oid (-1) (-1))).foldl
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
  simp only [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_fl,
    durationActive_untilEndOfTurn_fl, Bool.not_false, Bool.true_and, Bool.and_true]

private theorem mem_battlefieldAndEmblems_of_mem_battlefield_fl (g : Game) (src : GameObject)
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

private theorem mem_battlefieldAndEmblems_of_mem_command_emblem_fl (g : Game) (src : GameObject)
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

private theorem zoneKind_beq_command_iff_fl (zk : ZoneKind) :
    (zk == ZoneKind.command) = true ↔ zk = .command := by
  cases zk <;> decide

private theorem zone_eq_command_of_mem_zoneObjects_command_fl (g : Game) (src : GameObject)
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
            exact (zoneKind_beq_command_iff_fl _).mp hk
          next => cases hmap
        · cases hmap
      · exact (zoneKind_beq_command_iff_fl _).mp (Array.mem_filter.mp hsrc).2
    · exact (zoneKind_beq_command_iff_fl _).mp (Array.mem_filter.mp hsrc).2
  cases hz : src.zone <;> simp [hz, Zone.kind] at hkind ⊢

/-- CR 702.25a–b / CR 613.4c–d: Full Layer 7a–7d P/T evaluation (`snapshotPT`, `power`, `toughness`)
on a clean face-up creature `o` (no printed P/T CDA, no Layer 7b base-setting effects, no
battlefield/emblem static P/T-modifying abilities, no `.ptCda .pumpPerArtifact` effects) under any
combination of object-locked until-end-of-turn Flanking pumps and `switchCnt` Layer 7d `.ptSwitch`
effects on `o.id`:
- Layer 7c applies `g.pumpOf o` (`-1 / -1` per resolved Flanking trigger) BEFORE Layer 7d switches
  P/T (CR 613.4c before CR 613.4d).
- When `switchCnt % 2 = 0` (including no switches), `g.snapshotPT o = (preP, preT)`.
- When `switchCnt % 2 = 1` (odd Layer 7d P/T switch), `g.snapshotPT o = (preT, preP)`. -/
theorem snapshotPT_flanking_layer7c_7d (g : Game) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (hfaceUp : o.status.faceDown = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPtSet : g.layerSummary.hasPtSet = false)
    (hnoGrantStat : g.layerSummary.hasGrantedStaticAbilities = false)
    (hnoCda : o.printed.staticAbilities.any StaticAbility.isPTDefiningCDA = false)
    (hnoBfStatic : ∀ src ∈ g.battlefieldAndEmblems,
      src.printed.staticAbilities = #[] ∧ g.staticAbilities src = #[] ∧
      (src.attachedTo == some o.id → src.status.hone = 0))
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffectFl p.2 = true) :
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
        have hmem := mem_battlefieldAndEmblems_of_mem_battlefield_fl g src (Array.mem_toList_iff.mp hsrc)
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
            have hz := zone_eq_command_of_mem_zoneObjects_command_fl g src hsrcCmd
            have hnotFd : (src.status.faceDown && (src.zone == .battlefield || src.zone == .stack)) = false := by
              rw [hz]
              cases src.status.faceDown <;> rfl
            simp only [hnotFd, Bool.false_eq_true, ↓reduceIte]
            cases src.isLkiSnapshot <;> simp [hnoCopy, hty]
          have hmem := mem_battlefieldAndEmblems_of_mem_command_emblem_fl g src hsrcCmd hbcSrc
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
            (∀ p ∈ xs, isEotObjectPtOrSwitchEffectFl p.2 = true) →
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
              | ptCda _ => simp [h2, isEotObjectPtOrSwitchEffectFl] at hok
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
        (∀ p ∈ xs, isEotObjectPtOrSwitchEffectFl p.2 = true) →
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
            | untilNextTurnOf _ => simp [h2, isEotObjectPtOrSwitchEffectFl] at hok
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
          (∀ p ∈ xs, isEotObjectPtOrSwitchEffectFl p.2 = true) →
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
                  simp [scopeMatches, durationActive_untilEndOfTurn_fl]
                | _ => simp [h2, isEotObjectPtOrSwitchEffectFl] at hok
              | _ => simp [h2, isEotObjectPtOrSwitchEffectFl] at hok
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
          rw [layerSummary_eq_foldl_fl, ← Array.foldl_toList]
          have hmemL := Array.mem_toList_iff.mpr hp
          have hmonoSw : ∀ (ls : LayerSummary) (s : ContinuousEffectSpec),
              ls.hasPtSwitch = true → (layerSummaryStepFl ls s).hasPtSwitch = true := by
            intro ls s h
            cases s with
            | layered _ eff _ =>
              cases eff with
              | ptCda c => cases c <;> simp [layerSummaryStepFl, h]
              | _ => simp [layerSummaryStepFl, h]
            | permission _ pr _ => cases pr <;> simp [layerSummaryStepFl, h]
            | gameRule gr _ =>
              cases gr with
              | cantHaveKeywords _ _ kws => dsimp only [layerSummaryStepFl]; split <;> simp [h]
              | _ => simp [layerSummaryStepFl, h]
            | _ => simp [layerSummaryStepFl, h]
          have hkeepSw : ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              ls.hasPtSwitch = true →
              (xs.foldl (fun acc (_, s) => layerSummaryStepFl acc s) ls).hasPtSwitch = true := by
            intro xs
            induction xs with
            | nil => intro _ h; exact h
            | cons q rest ih =>
              intro ls h
              simp only [List.foldl_cons]
              exact ih _ (hmonoSw ls q.2 h)
          suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              p ∈ xs →
              (xs.foldl (fun acc (_, s) => layerSummaryStepFl acc s) ls).hasPtModify = true → True by
            clear this
            suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
                p ∈ xs →
                (xs.foldl (fun acc (_, s) => layerSummaryStepFl acc s) ls).hasPtSwitch = true from
              this g.activeEffects.toList {} hmemL
            intro xs
            induction xs with
            | nil => intro _ h; cases h
            | cons q rest ih =>
              intro ls h
              simp only [List.foldl_cons]
              rcases List.mem_cons.mp h with rfl | hrest
              · exact hkeepSw rest _ (by simp [hEq, layerSummaryStepFl])
              · exact ih _ hrest
          intro _ _ _ _; trivial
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

/-- CR 613.4c / CR 702.25a–b: Under clean Layer 7 hypotheses with `o.status.plusOnePlusOne = 0`
and printed toughness `≤ es.size`, applying `es : Array EffectId` resolved Flanking `-1 / -1` pumps
as the active effects on `o.id` yields Layer 7 toughness `g.toughness o ≤ 0`. -/
theorem toughness_le_zero_of_flanking_multi (g : Game) (o : GameObject) (es : Array EffectId)
    (hnotLki : o.isLkiSnapshot = false)
    (hfaceUp : o.status.faceDown = false)
    (hnoCda : o.printed.staticAbilities.any StaticAbility.isPTDefiningCDA = false)
    (hnoBfStatic : ∀ src ∈ g.battlefieldAndEmblems,
      src.printed.staticAbilities = #[] ∧ g.staticAbilities src = #[] ∧
      (src.attachedTo == some o.id → src.status.hone = 0))
    (heff : g.activeEffects = es.map fun eid => (eid, ContinuousEffectSpec.pump o.id (-1) (-1)))
    (hnoPlus : o.status.plusOnePlusOne = 0)
    (htle : o.printed.toughnessValue.getD 0 ≤ Int.ofNat es.size) :
    g.toughness o ≤ 0 := by
  have honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffectFl p.2 = true := by
    intro p hp
    rw [heff] at hp
    rcases Array.mem_map.mp hp with ⟨eid, _, rfl⟩
    rfl
  have hlsFold : ∀ (xs : List EffectId) (ls : LayerSummary),
      ls.hasCopy = false → ls.hasPtSet = false → ls.hasGrantedStaticAbilities = false →
      ls.hasPtSwitch = false →
      let out := xs.foldl (fun acc _ => layerSummaryStepFl acc (.pump o.id (-1) (-1))) ls
      out.hasCopy = false ∧ out.hasPtSet = false ∧ out.hasGrantedStaticAbilities = false ∧
        out.hasPtSwitch = false := by
    intro xs
    induction xs with
    | nil => intro ls h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    | cons _ rest ih =>
      intro ls h1 h2 h3 h4
      simp only [List.foldl_cons]
      exact ih { ls with hasPtModify := true } h1 h2 h3 h4
  have hflags :
      g.layerSummary.hasCopy = false ∧ g.layerSummary.hasPtSet = false ∧
        g.layerSummary.hasGrantedStaticAbilities = false ∧ g.layerSummary.hasPtSwitch = false := by
    rw [layerSummary_eq_foldl_fl, heff, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    exact hlsFold es.toList {} rfl rfl rfl rfl
  have hpt := snapshotPT_flanking_layer7c_7d g o hnotLki hfaceUp hflags.1 hflags.2.1 hflags.2.2.1
    hnoCda hnoBfStatic honly
  have hsw0 :
      g.activeEffects.foldl (fun cnt (_, s) =>
        match s with
        | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
          if ids.contains o.id then cnt + 1 else cnt
        | _ => cnt) 0 = 0 := by
    rw [heff, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    suffices ∀ (xs : List EffectId),
        xs.foldl (fun cnt _ => cnt) 0 = 0 from this es.toList
    intro xs
    induction xs with
    | nil => rfl
    | cons _ rest ih => exact ih
  have hpump : g.pumpOf o = (-Int.ofNat es.size, -Int.ofNat es.size) := by
    rw [pumpOf_flanking_multi g o.id o es hnotLki heff, beq_self_eq_true]
    rfl
  have htEq : g.toughness o =
      o.printed.toughnessValue.getD 0 + (g.pumpOf o).2 +
        (((o.status.plusOnePlusOne : Int) - (o.status.minusOneMinusOne : Int)) -
          (o.status.counters.count .minusZeroMinusOne : Int)) := by
    have h3 := hpt.2.2
    simp only [hsw0, Nat.zero_mod, beq_iff_eq, Nat.zero_ne_one, ↓reduceIte] at h3
    exact h3
  rw [htEq, hpump, hnoPlus]
  dsimp only
  omega

/-- CR 702.25a / CR 514.2: A Flanking pump's duration is `.untilEndOfTurn`. -/
theorem duration_pump_flanking (oid : ObjectId) :
    (ContinuousEffectSpec.pump oid (-1) (-1)).duration = .untilEndOfTurn := rfl

/-- CR 514.2 / CR 702.25a: `EffectDuration.untilEndOfTurn.endsAtCleanup = true`. -/
theorem endsAtCleanup_untilEndOfTurn_fl :
    EffectDuration.untilEndOfTurn.endsAtCleanup = true := rfl

/-- CR 514.2 / CR 702.25a: `effectEndsAtCleanup` classifies every Flanking pump as expiring during
the cleanup step. -/
theorem effectEndsAtCleanup_flankingPump (oid : ObjectId) :
    effectEndsAtCleanup (.pump oid (-1) (-1)) = true := rfl

/-- CR 514.2 / CR 702.25a: `effectObject?` recovers `some oid` for every Flanking pump on `oid`. -/
theorem effectObject?_flankingPump (oid : ObjectId) :
    effectObject? (.pump oid (-1) (-1)) = some oid := rfl

/-- CR 514.2 / CR 702.25a: Every Flanking pump satisfies BOTH cleanup expiry predicates used in
`Turns.clearEOT`: per-object `expireObjectUntilEotEffects`
(`effectEndsAtCleanup e && effectObject? e == some o.id`) and global `expireMatching`. -/
theorem cleanupExpirePreds_flankingPump (o : GameObject) :
    let e := ContinuousEffectSpec.pump o.id (-1) (-1)
    (effectEndsAtCleanup e && effectObject? e == some o.id) = true ∧
    (match e with
     | .layered _ (.copy ..) _ | .layered _ (.control _) _ => false
     | .layered _ _ d | .gameRule _ d => d.endsAtCleanup
     | _ => false) = true := by
  dsimp only
  rw [effectEndsAtCleanup_flankingPump, effectObject?_flankingPump]
  simp [ContinuousEffectSpec.pump, EffectDuration.endsAtCleanup]

/-- CR 514.2 / CR 702.25a: Expiring `eid` on a state whose sole active effect is a Flanking pump
`(eid, .pump o.id (-1) (-1))` empties `activeEffects` and restores `pumpOf o` to `(0, 0)`. -/
theorem applyContinuousEffectEvent_expired_flankingPump_restores (g : Game) (eid : EffectId)
    (o : GameObject)
    (heff : g.activeEffects = #[(eid, .pump o.id (-1) (-1))]) :
    let g' := g.applyContinuousEffectEvent (.expired eid (some (.pump o.id (-1) (-1))))
    g'.activeEffects = #[] ∧ g'.pumpOf o = (0, 0) := by
  have hfind : g.activeEffects.findIdx? (·.1 == eid) = some 0 := by
    simp [heff]
  have hact : (g.applyContinuousEffectEvent (.expired eid (some (.pump o.id (-1) (-1))))).activeEffects = #[] := by
    unfold applyContinuousEffectEvent
    dsimp only
    split
    next hnone => exact absurd (hnone.symm.trans hfind) (by simp)
    next idx hsome =>
      have hidx : idx = 0 := Option.some.inj (hsome.symm.trans hfind)
      subst hidx
      simp [heff]
  refine ⟨hact, ?_⟩
  have hnoPt : (g.applyContinuousEffectEvent (.expired eid (some (.pump o.id (-1) (-1))))).layerSummary.hasPtModify = false := by
    rw [layerSummary_eq_foldl_fl, hact]
    rfl
  unfold pumpOf
  rw [hnoPt]
  simp

end Game
end Mtg.Engine
