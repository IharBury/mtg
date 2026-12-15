import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.DamageLife
import Mtg.Engine.Game.StateBasedActions
import Mtg.Engine.Proofs.RulesAfflictLayer6

/-!
# CR 702.130 Afflict Trigger-Matching, Defending-Player, Life-Loss & SBA Proofs (`Mtg.Engine.Proofs.RulesAfflict`)

Re-exports `Mtg.Engine.Proofs.RulesAfflictLayer6` (CR 702.130a AST / `CountedKeyword.afflict` &
`ParamKeywordTag.counted .afflict` metadata & parsing / `KeywordTag` matching /
`KeywordAbility.expand` producing `afflictTrigger n` / Layer-3 text-change invariance, CR 702.130b
cumulative keyword multiplicity & `expandedKeywordTriggers` bijection with `afflictValues`,
CR 122.1b absence of afflict keyword counters, and CR 613.1f Layer-6 / LKI / face-down / snapshot
consistency) and proves the full CR 702.130a–b runtime trigger, combat, defending-player,
life-loss, reducer, and zero-life SBA semantics (`Game/TriggerMatch/Patterns.lean`,
`Game/TriggerMatch/Match.lean`, `Game/State/ZoneReducers.lean`, `Game/Layers/EvalExprCore.lean`,
`Game/Interpreter/DamageLife.lean`, `Game/Damage.lean`, `Game/State/PlayerReducers.lean`,
`Game/State/Core.lean`, `Game/StateBasedActions.lean`):

- **CR 702.130a / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 / CR 509.1g–h / CR 509.3c /
  CR 603.2 / CR 603.2c / CR 603.10 (Disjunct flattening, `BatchEventMask`, and `"becomes blocked"`
  pattern matching)**:
  - `(afflictTrigger n).pattern.flattenDisjuncts` yields the single unconditional
    (`whenConds = #[]`), non-look-back (`usesLookBack = false`, CR 603.10), non-attack
    (`isAttackTrigger = false`, CR 508.3a / 509.3c) atomic pattern `.becomesBlocked (.sameAs .this)`.
  - `patternCouldMatchMask` tests `m.hasBecameBlocked`, and
    `(BatchEventMask.ofBatch batch hcl).hasBecameBlocked = true` iff `batch` contains at least one
    `.rules (.combat (.becameBlocked _ _))` event—so `attackersDeclared` (CR 508.1m / 508.3a),
    `blockersDeclared` (CR 509.1g), `addedBlockers` (CR 509.3c: already-blocked attacker receiving
    extra blockers), `remainedUnblocked` (CR 509.1h), `becameAttacking` (CR 508.4), and
    `removedFromCombat` (CR 506.4) never pass the batch mask.
  - Exact `evalTriggerPred` evaluation of `.sameAs .this` (`src.id == target.id`),
    `applyBatchGrouping .perOccurrence` identity (CR 603.2c), and exact `matchCombatPattern` /
    `matchAtomicPattern` characterizations for `.becomesBlocked (.sameAs .this)`:
    - On a singleton `becameBlocked attackerSnap blockerIds` event, produces exactly ONE hit iff
      `blockerIds.size ≥ 1` (triggering once per combat even when multi-blocked per CR 702.130a /
      509.3c) and the resolved attacker has `id = src.id`.
    - Rejects other attackers, empty `blockerIds = #[]` (shared `minBlockers = 1` guard),
      `addedBlockers` (already-blocked creature per CR 509.3c), and every non-`becameBlocked` event.
    - Across any batch, hit count equals the exact number of matching `becameBlocked` events.
- **CR 702.130a–b / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.3a / CR 509.1h / CR 509.3c /
  CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d (Zone scope, unconditional firing, doubling,
  departed-player filtering, and Declare Blockers reducers)**:
  - `(afflictTrigger n).activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6) and
    unconditional `triggerConditionHolds = true` (CR 603.4).
  - CR 603.2d `extraTriggerCopies` on `becameBlocked`: non-battlefield non-emblem sources receive
    `0` extra copies; attack-trigger-only doublers (`.attackedWith ..`, CR 508.3a / 509.3c)
    contribute `0` extra copies; event-agnostic permanent doublers (`evPat? = none`) and active
    `.gameRule (.extraTrigger source.id extra) d` effects add `≥ extra` copies.
  - CR 800.4d `enqueueWaitingTriggers` drops waiting triggers whose controller has left the game.
  - CR 110.1 / 702.26b `battlefield` excludes phased-out permanents, and `applyCombatEvent`
    reducers for `.becameBlocked` (CR 509.1h), `.remainedUnblocked` (CR 509.1h), and
    `.removedFromCombat` (CR 506.4).
- **CR 702.130a / CR 113.7a / CR 310.9d / CR 400.7 / CR 506.2 / CR 506.4c / CR 508.5 /
  CR 608.2h / CR 800.4a (Defending-player resolution in `EvalExpr.evalPlayer`)**:
  - Live attacker attacking a player (`#[d]` when `d` is still in the game, `#[]` when `d` left
    the game per CR 506.2 / 508.5 / 800.4a).
  - Live attacker attacking a planeswalker (controller `#[dp]` while the planeswalker stays in
    combat per CR 506.2 / 508.5; `#[]` when the planeswalker was removed from combat while the
    attacker stays in combat per CR 506.4c / 508.5).
  - Live attacker attacking a battle (protector/controller `#[dp]` while the battle stays in combat
    per CR 310.9d / 506.2 / 508.5; `#[]` when the battle was removed from combat while the attacker
    stays in combat per CR 310.9d / 506.4c / 508.5).
  - Attacker removed from combat or having left the battlefield before resolution while attacking
    a player (still resolves `#[d]` if `d` is still in the game, `#[]` if `d` left the game per
    CR 113.7a / 400.7 / 508.5 second sentence / 608.2h / 800.4a).
- **CR 702.130a–b / CR 101.2 / CR 119.3 / CR 119.8 / CR 120.3 / CR 614.1a / CR 800.4a /
  CR 810.9 / CR 810.9h (`execLife`, `Game.loseLife`, `replaceLifeLossAmount`, `applyLifeEvent`,
  and multi-instance accumulation)**:
  - `Afflict 0` (`n = 0`) leaves `g` unchanged with zero events emitted (CR 119.3).
  - `Afflict n` (`n > 0`) with no living defending player leaves `g` unchanged; with defending
    player `d`, reduces directly to `g.loseLife d n (cause := some (interpCause g ctx))`.
  - `Game.loseLife` is a no-op for `n = 0` (CR 119.3) and departed players (CR 800.4a), logs only
    with zero life-loss events under `"life total can't change"` (CR 101.2) or `"can't lose life"`
    (CR 101.2 / 119.8), and otherwise records `GameEvent.life g.turnNumber p lossAmt false`—an
    explicit non-damage life-loss event (`fromDamage = false`, `combat = false`, distinct from
    `.damage` per CR 119.3 / 120.3) scaled by `replaceLifeLossAmount` (CR 614.1a, equal to `n` on
    a clean board).
  - `applyLifeEvent` / `applyChange` on `.rules (.life (.lost p n false false))` honors active
    `.cantLoseLife` (CR 101.2 / 119.8 / 810.9h) and `.lifeCantChange` / `.lifeLocked` (CR 101.2)
    rules on `p` or a teammate, and when unblocked subtracts exact `Int.ofNat n` from `p`'s life
    in solo/FFA and from BOTH teammates' shared life in Two-Headed Giant (CR 810.9) without
    altering other players' life totals or any player's poison counters; folding `k` resolved
    Afflict instances `ns : List Nat` subtracts exact `Int.ofNat ns.sum` (CR 702.130b).
- **CR 104.3b / CR 119.6 / CR 704.5a / CR 704.6a / CR 810.8a,c / CR 810.9 (Zero-life SBA loss)**:
  - Solo/FFA: `sbaApplyPlayerLosses` leaves `(g, false)` unchanged when `pl.life > 0` (and not
    decked / poison `< 10`), and inside an SBA batch records
    `(GameEvent.playerLost ... .lifeZeroOrLess (.stateBased .lifeZeroOrLess)).withBatch batchId`
    when `pl.life ≤ 0` and unshielded.
  - Two-Headed Giant: `sbaApplyPlayerLosses` leaves `(g, false)` unchanged when both teammates have
    positive life (not decked / team poison `< 15`), and inside an SBA batch records
    `.lifeZeroOrLess` loss for BOTH teammates when shared team life is `≤ 0` and unshielded.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdAf : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdAf : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqEffectIdAf : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

namespace Game

/-! ### 5. CR 702.130a / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 / CR 509.1g–h / CR 509.3c / CR 603.2 / CR 603.2c / CR 603.10 — Disjunct Flattening, Batch Mask & `"Becomes Blocked"` Pattern Matching -/

/-- CR 702.130a / CR 509.3c: Flattening `afflictTrigger n`'s pattern produces the single
unconditional atomic pattern `.becomesBlocked (.sameAs .this)` with no outer `whenCond`s. -/
theorem afflictTrigger_flattenDisjuncts (n : Nat) :
    (KeywordAbility.afflictTrigger n).pattern.flattenDisjuncts =
      #[(.becomesBlocked (.sameAs .this), #[])] := rfl

/-- CR 702.130a / CR 509.3c: `flattenOr` preserves `afflictTrigger n`'s single
`.becomesBlocked (.sameAs .this)` pattern. -/
theorem afflictTrigger_flattenOr (n : Nat) :
    (KeywordAbility.afflictTrigger n).pattern.flattenOr =
      #[.becomesBlocked (.sameAs .this)] := rfl

/-- CR 702.130a / CR 508.3a / CR 509.3c / CR 603.10: Afflict's pattern is neither a look-back
trigger nor an attack trigger. -/
theorem afflict_pattern_flags :
    (TriggerPattern.becomesBlocked (.sameAs .this)).usesLookBack = false ∧
    (TriggerPattern.becomesBlocked (.sameAs .this)).isAttackTrigger = false :=
  ⟨rfl, rfl⟩

/-- CR 702.130a / CR 509.1h / CR 509.3c: `patternCouldMatchMask` tests `m.hasBecameBlocked`
(and NOT `m.hasAddedBlockers`, since `minBlockers = 1 < 2`) for Afflict's `"becomes blocked"`
pattern `.becomesBlocked (.sameAs .this)`. -/
theorem patternCouldMatchMask_afflict (m : BatchEventMask) :
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = m.hasBecameBlocked := rfl

/-- CR 702.130a / CR 509.1h / CR 509.3c: A singleton `becameBlocked` batch activates
`BatchEventMask.hasBecameBlocked` (matching Afflict's pattern), while leaving `hasBlock`,
`hasAddedBlockers`, `hasAttack`, `hasRemainedUnblocked`, `hasDamage`, `hasLifeLoss`, `hasCast`,
`hasZoneEnter`, and `hasZoneLeave` all `false`. -/
theorem batchEventMask_ofBatch_becameBlocked_af (turn : Nat) (eo : EventObject)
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

/-- CR 508.1m / CR 508.3a / CR 702.130a: Declaring attackers (`attackersDeclared`) sets
`hasBecameBlocked = false`, so `patternCouldMatchMask` rejects Afflict at attacker declaration. -/
theorem batchEventMask_ofBatch_attackersDeclared_no_afflict (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.attackersDeclared p decls)) cause] hcl
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1g / CR 702.130a: Declaring a blocker (`blockersDeclared`) sets
`hasBecameBlocked = false`, so blocking creatures with Afflict do not match `becameBlocked`
(contrast with Bushido's `.blocks` disjunct). -/
theorem batchEventMask_ofBatch_blockersDeclared_no_afflict (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.blockersDeclared turn p decls cause] hcl
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.3c / CR 702.130a: Adding blockers to an already-blocked creature (`addedBlockers`)
sets `hasAddedBlockers = true` but leaves `hasBecameBlocked = false`, so `patternCouldMatchMask`
rejects Afflict (`minBlockers = 1`). -/
theorem batchEventMask_ofBatch_addedBlockers_no_afflict (turn : Nat) (eo : EventObject)
    (newBlks : Array ObjectId) (prevCnt totCnt : Nat) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch
      #[GameEvent.rules turn (.combat (.addedBlockers eo newBlks prevCnt totCnt)) cause] hcl
    m.hasAddedBlockers = true ∧
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = false :=
  ⟨rfl, rfl, rfl⟩

/-- CR 509.1h / CR 702.130a: Remaining unblocked (`remainedUnblocked`) sets
`hasBecameBlocked = false`, so `patternCouldMatchMask` rejects Afflict for unblocked attackers. -/
theorem batchEventMask_ofBatch_remainedUnblocked_no_afflict (turn : Nat) (eo : EventObject)
    (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.remainedUnblocked turn eo cause] hcl
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 508.4 / CR 702.130a: Entering the battlefield attacking (`becameAttacking`, such as via
Myriad or Sneak) sets `hasBecameBlocked = false`, so `patternCouldMatchMask` rejects Afflict. -/
theorem batchEventMask_ofBatch_becameAttacking_no_afflict (turn : Nat) (eo : EventObject)
    (tgt : AttackTarget) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.becameAttacking eo tgt)) cause] hcl
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 506.4 / CR 702.130a: Being removed from combat (`removedFromCombat`) sets
`hasBecameBlocked = false`, so `patternCouldMatchMask` rejects Afflict. -/
theorem batchEventMask_ofBatch_removedFromCombat_no_afflict (turn : Nat) (eo : EventObject)
    (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.removedFromCombat eo)) cause] hcl
    m.hasBecameBlocked = false ∧
    patternCouldMatchMask m (.becomesBlocked (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

private def maskAddRuleSpecAf (m : BatchEventMask) : RulesEvent → BatchEventMask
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

private def maskStepSpecAf (m : BatchEventMask) (e : GameEvent) : BatchEventMask :=
  let m := if !e.countersPutInEvent.isEmpty then { m with hasCounters := true } else m
  match e.change with
  | .engine _ => m
  | .rules r => maskAddRuleSpecAf m r

private theorem forIn_list_foldl_id_af {α β : Type} (xs : List α) (init : β) (f : β → α → β) :
    (forIn xs init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

private theorem batchEventMask_ofBatch_eq_foldl_af (batch : Array GameEvent) (hcl : Bool) :
    BatchEventMask.ofBatch batch hcl =
      batch.toList.foldl maskStepSpecAf { hasControlLost := hcl } := by
  unfold BatchEventMask.ofBatch
  rw [← Array.foldl_toList]
  rfl

private theorem maskAddRuleSpecAf_hasBecameBlocked (m : BatchEventMask) (r : RulesEvent) :
    (maskAddRuleSpecAf m r).hasBecameBlocked = true ↔
      m.hasBecameBlocked = true ∨ ∃ eo blks, r = .combat (.becameBlocked eo blks) := by
  cases r with
  | zone z =>
    cases z with
    | created obj _ => dsimp only [maskAddRuleSpecAf]; split <;> simp
    | moved _ _ _ _ _ _ _ _ _ => simp [maskAddRuleSpecAf]
    | ceasedToExist snap => dsimp only [maskAddRuleSpecAf]; split <;> simp
  | permanent p =>
    cases p with
    | attached _ _ prev =>
      cases prev with
      | none => simp [maskAddRuleSpecAf]
      | some _ => dsimp only [maskAddRuleSpecAf]; split <;> simp
    | _ => simp [maskAddRuleSpecAf]
  | combat c =>
    cases c with
    | becameBlocked eo blks => simp [maskAddRuleSpecAf]
    | _ => simp [maskAddRuleSpecAf]
  | damage d => cases d <;> simp [maskAddRuleSpecAf]
  | life l => cases l <;> simp [maskAddRuleSpecAf]
  | cast c => cases c <;> simp [maskAddRuleSpecAf]
  | player p => cases p <;> simp [maskAddRuleSpecAf]
  | turn t => cases t <;> simp [maskAddRuleSpecAf]
  | stackObject s => cases s <;> simp [maskAddRuleSpecAf]
  | triggerQueue tq => cases tq <;> simp [maskAddRuleSpecAf]
  | continuousEffect _ => simp [maskAddRuleSpecAf]
  | delayedTrigger _ => simp [maskAddRuleSpecAf]

/-- CR 702.130a / CR 509.1h / CR 509.3c: `(BatchEventMask.ofBatch batch hcl).hasBecameBlocked = true`
iff `batch` contains at least one `.rules (.combat (.becameBlocked _ _))` event. -/
theorem batchEventMask_ofBatch_hasBecameBlocked_iff_af (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasBecameBlocked = true ↔
      ∃ e ∈ batch, ∃ eo blks, e.change = .rules (.combat (.becameBlocked eo blks)) := by
  rw [batchEventMask_ofBatch_eq_foldl_af]
  suffices ∀ (xs : List GameEvent) (m : BatchEventMask),
      (xs.foldl maskStepSpecAf m).hasBecameBlocked = true ↔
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
        (maskStepSpecAf m e).hasBecameBlocked = true ↔
          m.hasBecameBlocked = true ∨
            ∃ eo blks, e.change = .rules (.combat (.becameBlocked eo blks)) := by
      unfold maskStepSpecAf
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
        rw [maskAddRuleSpecAf_hasBecameBlocked, hcnt]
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

private theorem array_singleton_contains_objId_af (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
  exact eq_comm

/-- CR 702.130a: Evaluating `ObjectPred.sameAs .this` in `evalTriggerPred` reduces directly to
`src.id == target.id` (for both `matchCtx? = none` and `some mc`). -/
theorem evalTriggerPred_afflict_sameAs_this (g : Game) (src target : GameObject)
    (srcCtrl : PlayerId) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_af src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_af src.id target.id

/-- CR 603.2c / CR 702.130a: `applyBatchGrouping .perOccurrence` is the identity on any array of
trigger match payloads. -/
theorem applyBatchGrouping_perOccurrence_af (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.130a: `matchAtomicPattern` for `afflictTrigger n` reduces directly to
`matchCombatPattern` on `.becomesBlocked (.sameAs .this)`. -/
theorem matchAtomicPattern_afflict_eq_matchCombatPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl (KeywordAbility.afflictTrigger n)
        (.becomesBlocked (.sameAs .this)) controlLostList matchCtx? =
      matchCombatPattern post batch src srcCtrl .perOccurrence
        (.becomesBlocked (.sameAs .this)) false matchCtx? := by
  unfold matchAtomicPattern
  dsimp only [KeywordAbility.afflictTrigger]
  exact applyBatchGrouping_perOccurrence_af _

/-- Step function for a single event index in `matchCombatPattern` for `.becomesBlocked (.sameAs .this)`. -/
private def afflictBecomesBlockedHitAt (post : Game) (src : GameObject) (eIdx : Nat) (e : GameEvent) :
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

private theorem matchCombatPattern_afflict_eq_foldl (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchCombatPattern post batch src srcCtrl grouping
        (.becomesBlocked (.sameAs .this)) countIntoLk matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]?.bind (afflictBecomesBlockedHitAt post src i) with
        | some h => hits.push h
        | none => hits) #[] := by
  unfold matchCombatPattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_af (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]?.bind (afflictBecomesBlockedHitAt post src i) with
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
      dsimp only [afflictBecomesBlockedHitAt]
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
                evalTriggerPred_afflict_sameAs_this (triggerSubject? := none) (matchCtx? := matchCtx?)]
              cases (src.id == (findTriggerEventObj post attackerSnap).id) <;> rfl
            · simp only [hsz, ↓reduceIte]
          | addedBlockers _ _ _ _ => rfl
          | _ => rfl
        | _ => rfl

/-- CR 702.130a / CR 509.1h / CR 509.3c: On a singleton `becameBlocked attackerSnap blockerIds` batch,
`matchCombatPattern` for `.becomesBlocked (.sameAs .this)` produces exactly one hit iff
`blockerIds.size ≥ 1` (triggering once even when blocked by multiple creatures per CR 509.3c)
and the resolved attacker `a` has `a.id = src.id`, and produces `#[]` otherwise. -/
theorem matchCombatPattern_afflict_singleton (post : Game) (turn : Nat)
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
  rw [matchCombatPattern_afflict_eq_foldl]
  have hget : (#[GameEvent.becameBlocked turn attackerSnap blockerIds cause] : Array GameEvent)[0]? =
      some (GameEvent.becameBlocked turn attackerSnap blockerIds cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold afflictBecomesBlockedHitAt
  dsimp only [GameEvent.becameBlocked, GameEvent.change]
  by_cases hsz : blockerIds.size ≥ 1
  · cases hEq : (src.id == (findTriggerEventObj post attackerSnap).id) <;> simp [hsz]
  · simp [hsz]

/-- CR 702.130a / CR 509.1h / CR 509.3c: For a live blocked attacker `src` on `post`
(`findTriggerEventObj post attackerSnap = src`, `blockerIds.size ≥ 1` — whether blocked by 1
creature or multiple creatures): `matchAtomicPattern` for `afflictTrigger n` produces exactly
one hit with `cause = some src`. -/
theorem matchAtomicPattern_afflict_singleton_self (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (attackerSnap : EventObject) (blockerIds : Array ObjectId)
    (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres : findTriggerEventObj post attackerSnap = src) (hblk : blockerIds.size ≥ 1) :
    let atkCtrl? := (post.controllerOf src).orElse (fun _ => attackerSnap.controller)
    matchAtomicPattern pre post #[GameEvent.becameBlocked turn attackerSnap blockerIds cause]
        board src srcCtrl (KeywordAbility.afflictTrigger n) (.becomesBlocked (.sameAs .this))
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some src,
          causeController := atkCtrl?,
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_afflict_eq_matchCombatPattern, matchCombatPattern_afflict_singleton]
  simp [hres, hblk]

/-- CR 702.130a / CR 509.3c: Another attacker (`(findTriggerEventObj post attackerSnap).id ≠ src.id`)
becoming blocked never matches `src`'s `afflictTrigger n`. -/
theorem matchAtomicPattern_afflict_singleton_other (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (attackerSnap : EventObject) (blockerIds : Array ObjectId)
    (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hne : (findTriggerEventObj post attackerSnap).id ≠ src.id) :
    matchAtomicPattern pre post #[GameEvent.becameBlocked turn attackerSnap blockerIds cause]
        board src srcCtrl (KeywordAbility.afflictTrigger n) (.becomesBlocked (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_afflict_eq_matchCombatPattern, matchCombatPattern_afflict_singleton]
  have hbeq : (src.id == (findTriggerEventObj post attackerSnap).id) = false :=
    beq_false_of_ne (Ne.symm hne)
  simp [hbeq]

/-- Shared `minBlockers = 1` guard on `TriggerPattern.becomesBlocked (.sameAs .this)`: a
`becameBlocked` event with empty `blockerIds = #[]` yields `#[]`. (In Declare Blockers,
`Combat.declareBlockersWith` always emits non-empty `blockerIds` for each blocked attacker per
CR 509.1h.) -/
theorem matchAtomicPattern_afflict_empty_blockers (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (attackerSnap : EventObject) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchAtomicPattern pre post #[GameEvent.becameBlocked turn attackerSnap #[] cause]
        board src srcCtrl (KeywordAbility.afflictTrigger n) (.becomesBlocked (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_afflict_eq_matchCombatPattern, matchCombatPattern_afflict_singleton]
  simp

/-- CR 702.130a / CR 509.3c: Adding blockers to an already-blocked creature (`addedBlockers`)
never triggers Afflict (`matchAtomicPattern` returns `#[]`), matching CR 509.3c ("only if the
attacking creature was an unblocked creature at that time"). -/
theorem matchAtomicPattern_afflict_addedBlockers_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (attackerSnap : EventObject) (newBlks : Array ObjectId)
    (prevCnt totCnt : Nat) (cause : EventCause) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchAtomicPattern pre post
        #[GameEvent.rules turn (.combat (.addedBlockers attackerSnap newBlks prevCnt totCnt)) cause]
        board src srcCtrl (KeywordAbility.afflictTrigger n) (.becomesBlocked (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_afflict_eq_matchCombatPattern, matchCombatPattern_afflict_eq_foldl]
  rfl

/-- CR 702.130a / CR 506.4 / CR 508.1m / CR 508.4 / CR 509.1g–h / CR 509.3c: On any singleton
batch whose event is NOT `.rules (.combat (.becameBlocked _ _))` (including `attackersDeclared`,
`blockersDeclared`, `addedBlockers`, `remainedUnblocked`, `becameAttacking`, and
`removedFromCombat`), `matchCombatPattern` on `.becomesBlocked (.sameAs .this)` returns `#[]`. -/
theorem matchCombatPattern_afflict_singleton_non_becameBlocked (post : Game)
    (e : GameEvent) (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool := false) (matchCtx? : Option TriggerMatchCtx := none)
    (hnot : ∀ eo blks, e.change ≠ .rules (.combat (.becameBlocked eo blks))) :
    matchCombatPattern post #[e] src srcCtrl grouping
        (.becomesBlocked (.sameAs .this)) countIntoLk matchCtx? = #[] := by
  rw [matchCombatPattern_afflict_eq_foldl]
  have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold afflictBecomesBlockedHitAt
  cases hch : e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | combat c =>
      cases c with
      | becameBlocked eo blks => exact absurd hch (hnot eo blks)
      | _ => rfl
    | _ => rfl

/-- CR 702.130a / CR 509.1h / CR 509.3c: Across ANY simultaneous `batch : Array GameEvent`,
`matchCombatPattern` on `.becomesBlocked (.sameAs .this)` produces exactly one hit for each
`.rules (.combat (.becameBlocked eo blks))` event in `batch` with `blks.size ≥ 1` whose resolved
attacker has `id = src.id`, and zero hits for all other events. -/
theorem matchCombatPattern_afflict_batch_size (post : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (countIntoLk : Bool := false) (matchCtx? : Option TriggerMatchCtx := none) :
    (matchCombatPattern post batch src srcCtrl grouping
        (.becomesBlocked (.sameAs .this)) countIntoLk matchCtx?).size =
      (batch.filter fun e =>
        match e.change with
        | .rules (.combat (.becameBlocked eo blks)) =>
          decide (blks.size ≥ 1) && (src.id == (findTriggerEventObj post eo).id)
        | _ => false).size := by
  rw [matchCombatPattern_afflict_eq_foldl]
  have hcount : ∀ (k start : Nat) (acc : Array TriggerMatchPayload),
      batch.size - start = k →
      ((List.range' start k 1).foldl (fun hits i =>
          match batch[i]?.bind (afflictBecomesBlockedHitAt post src i) with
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
      unfold afflictBecomesBlockedHitAt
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

/-! ### 6. CR 702.130a–b / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.3a / CR 509.1h / CR 509.3c / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d — Zone Scope, Unconditional Firing, Doubling, Departed Players & Combat Reducers -/

/-- CR 113.6 / CR 702.130a: `afflictTrigger n` is active exclusively on the battlefield. -/
theorem afflictTrigger_activeZones_contains_iff (n : Nat) (zk : ZoneKind) :
    (KeywordAbility.afflictTrigger n).activeZones.contains zk = true ↔ zk = .battlefield := by
  change (#[ZoneKind.battlefield]).contains zk = true ↔ zk = .battlefield
  cases zk <;> (simp [Array.contains]; rfl)

/-- CR 702.130a / CR 603.4: `afflictTrigger n` has no intervening-`"if"` condition, no outer `when`
conditions, and no optional-once-each-turn guard, so `triggerConditionHolds` is unconditionally
`true` (both on triggering and on resolution). -/
theorem triggerConditionHolds_afflict (g : Game) (controller : PlayerId) (n : Nat)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller (KeywordAbility.afflictTrigger n) cause source causeController = true := by
  unfold triggerConditionHolds
  simp [KeywordAbility.afflictTrigger, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.26b: A non-battlefield (or phased-out) non-emblem permanent receives `0`
extra trigger copies from `Game.extraTriggerCopies`. -/
theorem extraTriggerCopies_nonBattlefield_nonEmblem_af (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 := by
  unfold extraTriggerCopies
  simp [hnotBf, hnotEmb]

private theorem activeEffects_extraTrigger_zero_af (g : Game) (source : GameObject)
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

/-- CR 508.3a / CR 509.3c / CR 603.2d / CR 702.130a: An attack-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount thisCombatOnly)) incEmb)`)
contributes `0` extra trigger copies when the triggering event is `GameEvent.becameBlocked`—
because Afflict is a Declare Blockers trigger, NOT an attack trigger. -/
theorem extraTriggerCopies_afflict_attackDoubler_zero (g : Game) (controller : PlayerId)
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
  have h2 := activeEffects_extraTrigger_zero_af g source hnoEff
  have hadd0 : ∀ (a b : Nat), a = 0 → b = 0 → a + b = 0 := by intro a b ha hb; omega
  refine hadd0 _ _ ?_ h2
  simp only [← Array.foldl_toList]
  simp [hstat, RuleModification.flatten, GameEvent.change]

/-- CR 603.2d / CR 702.130a: An event-agnostic permanent trigger doubler static
(`.trigger (.extraTrigger sc extra none incEmb)`) whose scope matches battlefield permanent `source`
adds at least `extra` extra trigger copies on `GameEvent.becameBlocked`. -/
theorem extraTriggerCopies_afflict_unfilteredDoubler_adds (g : Game)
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

/-- CR 603.2d / CR 702.130a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies to `g.extraTriggerCopies`
for a battlefield permanent `source`. -/
theorem extraTriggerCopies_afflict_activeEffect_adds (g : Game)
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

/-- CR 800.4d / CR 702.130a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when
all candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop_af (g : Game) (wts : Array WaitingTrigger)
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
theorem mem_battlefield_iff_af (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 110.1 / CR 702.26b: Phased-out permanents are excluded from `g.battlefield`. -/
theorem not_mem_battlefield_of_phasedOut_af (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_af]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

/-- CR 509.1h / CR 702.130a: Applying `CombatEvent.becameBlocked` to an attacker found at index `i`
in `g.objects` sets its `status.blocked` to `true`. -/
theorem applyCombatEvent_becameBlocked_sets_blocked_af (g : Game) (eo : EventObject)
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
theorem applyCombatEvent_remainedUnblocked_af (g : Game) (eo : EventObject) :
    g.applyCombatEvent (.remainedUnblocked eo) = g := rfl

/-- CR 506.4: Applying `CombatEvent.removedFromCombat` to an object at index `i` in `g.objects`
clears `attackingTarget = none`, `blocking = #[]`, and `blocked = false`. -/
theorem applyCombatEvent_removedFromCombat_clears_combat_af (g : Game) (eo : EventObject)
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

/-! ### 7. CR 702.130a / CR 113.7a / CR 310.9d / CR 400.7 / CR 506.2 / CR 506.4c / CR 508.5 / CR 608.2h / CR 800.4a — Defending-Player Resolution -/

/-- CR 506.2 / CR 508.5 / CR 702.130a / CR 800.4a: For an unattached live creature on the
battlefield currently attacking player `d`, `EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer`
resolves to `#[d]` when `d` is still in the game and `#[]` when `d` has left the game. -/
theorem evalPlayer_defendingPlayer_live_player_af (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (src : GameObject) (d : PlayerId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none) (htgt : src.status.attackingTarget = some (.player d)) :
    EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer =
      if g.stillInGame d then #[d] else #[] := by
  unfold EvalExpr.evalPlayer
  exact EvalExpr.evalPlayerWith_defendingPlayer_live_player EvalExpr.fullOps g (interpEnv g ctx)
    sid src d rfl (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki])
    (by simp [interpEnv, EvalEnv.ofInterpCtx]) (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid])
    hlive hbf hatk hunatt htgt

/-- CR 506.2 / CR 508.5 / CR 702.130a: For an unattached live creature on the battlefield
attacking a live battlefield planeswalker `pw` controlled by living opponent `dp` (with no prior
combat departures in `g.events = #[]`), `EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer`
resolves to `#[dp]`. -/
theorem evalPlayer_defendingPlayer_live_planeswalker_af (g : Game) (ctx : InterpCtx)
    (sid pwId : ObjectId) (src pw : GameObject) (dp : PlayerId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none)
    (htgt : src.status.attackingTarget = some (.planeswalker pwId))
    (hevs : g.events = #[])
    (hpwFind : g.findObject? pwId = some pw) (hpwBf : pw.isOnBattlefield = true)
    (hpwType : g.isPlaneswalker pw = true) (hpwCtrl : g.controllerOf pw = some dp)
    (hopp : g.isLivingOpponentOf ((g.controllerOf src).getD src.owner) dp = true)
    (hdpLive : g.stillInGame dp = true) :
    EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[dp] := by
  unfold EvalExpr.evalPlayer
  exact EvalExpr.evalPlayerWith_defendingPlayer_live_planeswalker EvalExpr.fullOps g
    (interpEnv g ctx) sid pwId src pw dp rfl (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki])
    (by simp [interpEnv, EvalEnv.ofInterpCtx]) (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid])
    hlive hbf hatk hunatt htgt hevs hpwFind hpwBf hpwType hpwCtrl hopp hdpLive

/-- CR 506.4c / CR 508.5 / CR 702.130a: When the planeswalker being attacked by a live creature on
the battlefield was removed from combat while the attacker stays in combat,
`EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[]` (no defending player). -/
theorem evalPlayer_defendingPlayer_live_planeswalker_removed_af (g : Game) (ctx : InterpCtx)
    (sid pwId : ObjectId) (src : GameObject)
    (evs : Array GameEvent) (turn : Nat) (pwSnap : EventObject)
    (cause : EventCause) (batch : Option BatchId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none)
    (htgt : src.status.attackingTarget = some (.planeswalker pwId))
    (hevs : g.events = evs.push (.rules turn (.combat (.removedFromCombat pwSnap)) cause batch))
    (hpwSnap : pwSnap.id = some pwId) :
    EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[] := by
  unfold EvalExpr.evalPlayer
  exact EvalExpr.evalPlayerWith_defendingPlayer_live_planeswalker_removed EvalExpr.fullOps g
    (interpEnv g ctx) sid pwId src evs turn pwSnap cause batch rfl
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki]) (by simp [interpEnv, EvalEnv.ofInterpCtx])
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid]) hlive hbf hatk hunatt htgt hevs hpwSnap

/-- CR 310.9d / CR 506.2 / CR 508.5 / CR 702.130a: For an unattached live creature on the
battlefield attacking a live battlefield battle `b` whose protector (or controller fallback) is
living opponent `dp` (with no prior combat departures in `g.events = #[]`),
`EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer` resolves to `#[dp]`. -/
theorem evalPlayer_defendingPlayer_live_battle_af (g : Game) (ctx : InterpCtx)
    (sid bId : ObjectId) (src b : GameObject) (dp : PlayerId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none)
    (htgt : src.status.attackingTarget = some (.battle bId))
    (hevs : g.events = #[])
    (hbFind : g.findObject? bId = some b) (hbBf : b.isOnBattlefield = true)
    (hbType : g.isBattle b = true)
    (hbProt : b.status.protector.orElse (fun _ => g.controllerOf b) = some dp)
    (hopp : g.isLivingOpponentOf ((g.controllerOf src).getD src.owner) dp = true)
    (hdpLive : g.stillInGame dp = true) :
    EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[dp] := by
  unfold EvalExpr.evalPlayer
  exact EvalExpr.evalPlayerWith_defendingPlayer_live_battle EvalExpr.fullOps g
    (interpEnv g ctx) sid bId src b dp rfl (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki])
    (by simp [interpEnv, EvalEnv.ofInterpCtx]) (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid])
    hlive hbf hatk hunatt htgt hevs hbFind hbBf hbType hbProt hopp hdpLive

/-- CR 310.9d / CR 506.4c / CR 508.5 / CR 702.130a: When the battle being attacked by a live
creature on the battlefield was removed from combat while the attacker stays in combat,
`EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[]` (no defending player). -/
theorem evalPlayer_defendingPlayer_live_battle_removed_af (g : Game) (ctx : InterpCtx)
    (sid bId : ObjectId) (src : GameObject)
    (evs : Array GameEvent) (turn : Nat) (bSnap : EventObject)
    (cause : EventCause) (batch : Option BatchId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none)
    (htgt : src.status.attackingTarget = some (.battle bId))
    (hevs : g.events = evs.push (.rules turn (.combat (.removedFromCombat bSnap)) cause batch))
    (hbSnap : bSnap.id = some bId) :
    EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[] := by
  unfold EvalExpr.evalPlayer
  exact EvalExpr.evalPlayerWith_defendingPlayer_live_battle_removed EvalExpr.fullOps g
    (interpEnv g ctx) sid bId src evs turn bSnap cause batch rfl
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki]) (by simp [interpEnv, EvalEnv.ofInterpCtx])
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid]) hlive hbf hatk hunatt htgt hevs hbSnap

/-- CR 113.7a / CR 506.4 / CR 508.5 (second sentence) / CR 702.130a / CR 800.4a: When an
unattached attacking creature was removed from combat before Afflict resolved (with
`.removedFromCombat atkSnap` at the end of `g.events` carrying `attackingTarget = some (.player d)`),
`EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer` still resolves to `#[d]` if `d` is still
in the game (and `#[]` if `d` has left the game). -/
theorem evalPlayer_defendingPlayer_removedFromCombat_player_af (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (src : GameObject) (d : PlayerId)
    (evs : Array GameEvent) (turn : Nat) (atkSnap : EventObject)
    (cause : EventCause) (batch : Option BatchId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hsrcId : src.id = sid) (hnotAtk : src.status.attacking = false)
    (hnotLki : src.isLkiSnapshot = false) (hunatt : src.attachedTo = none)
    (hevs : g.events = evs.push (.rules turn (.combat (.removedFromCombat atkSnap)) cause batch))
    (hsnapId : atkSnap.id = some sid) (hsnapAtk : atkSnap.attacking = true)
    (hsnapTgt : atkSnap.attackingTarget = some (.player d)) :
    EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer =
      if g.stillInGame d then #[d] else #[] := by
  unfold EvalExpr.evalPlayer
  exact EvalExpr.evalPlayerWith_defendingPlayer_removedFromCombat_player EvalExpr.fullOps g
    (interpEnv g ctx) sid src d evs turn atkSnap cause batch rfl
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki]) (by simp [interpEnv, EvalEnv.ofInterpCtx])
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid]) hlive hsrcId hnotAtk hnotLki hunatt hevs
    hsnapId hsnapAtk hsnapTgt

/-- CR 113.7a / CR 400.7 / CR 508.5 (second sentence) / CR 608.2h / CR 702.130a / CR 800.4a:
When an attacking creature left the battlefield before Afflict resolved (with a battlefield-leaving
`ZoneEvent.moved atkSnap ... .battlefield toZ ...` at the end of `g.events` carrying
`attackingTarget = some (.player d)`), `EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer`
still resolves to `#[d]` if `d` is still in the game (and `#[]` if `d` has left the game). -/
theorem evalPlayer_defendingPlayer_leftBattlefield_player_af (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (d : PlayerId)
    (evs : Array GameEvent) (turn : Nat) (atkSnap after : EventObject) (toZ : Zone)
    (verb : ZoneVerb) (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition)
    (cause : EventCause) (batch : Option BatchId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hnone : g.findLiveSourceObject? sid = none)
    (hlkiSnap : ∀ eo, (interpEnv g ctx).lkiOf? sid = some eo ∨ g.lastKnownBefore? sid = some eo →
      eo.id = some sid ∧ eo.attachedTo = none)
    (hevs : g.events = evs.push
      (.rules turn (.zone (.moved atkSnap after .battlefield toZ verb actor entersWith libPos false)) cause batch))
    (hsnapId : atkSnap.id = some sid) (hsnapAtk : atkSnap.attacking = true)
    (htoZ : toZ ≠ .battlefield)
    (hsnapTgt : atkSnap.attackingTarget = some (.player d)) :
    EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer =
      if g.stillInGame d then #[d] else #[] := by
  unfold EvalExpr.evalPlayer
  exact EvalExpr.evalPlayerWith_defendingPlayer_leftBattlefield_player EvalExpr.fullOps g
    (interpEnv g ctx) sid d evs turn atkSnap after toZ verb actor entersWith libPos
    cause batch rfl (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki])
    (by simp [interpEnv, EvalEnv.ofInterpCtx]) (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid])
    hnone hlkiSnap hevs hsnapId hsnapAtk htoZ hsnapTgt

/-! ### 8. CR 702.130a–b / CR 101.2 / CR 119.3 / CR 119.8 / CR 120.3 / CR 614.1a / CR 800.4a / CR 810.9 / CR 810.9h — Resolution (`execLife`, `loseLife`), Life-Loss Reducer & Multi-Instance Accumulation -/

/-- CR 702.130a: The instruction body of `afflictTrigger n` is
`.life (.lose .defendingPlayer (.const (Int.ofNat n)))`. -/
theorem afflictTrigger_body_eq (n : Nat) :
    (KeywordAbility.afflictTrigger n).effect.body =
      .life (.lose .defendingPlayer (.const (Int.ofNat n))) := rfl

/-- CR 702.130a / CR 119.3: Resolving `Afflict 0` (`n = 0`) leaves `g` completely unchanged
(zero life-loss events emitted, zero life change). -/
theorem execLife_afflict_zero (g : Game) (ctx : InterpCtx) :
    g.execLife ctx (.lose .defendingPlayer (.const (Int.ofNat 0))) = g := by
  unfold execLife
  rfl

/-- CR 702.130a / CR 506.4c / CR 508.5 / CR 800.4a: Resolving `Afflict n` when there is no
living defending player (`EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[]`)
leaves `g` completely unchanged. -/
theorem execLife_afflict_no_defender (g : Game) (ctx : InterpCtx) (n : Nat)
    (hdef : EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[]) :
    g.execLife ctx (.lose .defendingPlayer (.const (Int.ofNat n))) = g := by
  unfold execLife
  have hev : EvalExpr.evalValue g (interpEnv g ctx) (.const (Int.ofNat n)) = Int.ofNat n := rfl
  have hnat : (Int.ofNat n).toNat = n := rfl
  simp only [hev, hnat, hdef]
  cases n with
  | zero => rfl
  | succ k => rfl

/-- CR 702.130a / CR 119.3: Resolving `Afflict n` (`n > 0`) when `.defendingPlayer` resolves to
`#[d]` reduces directly to `g.loseLife d n (cause := some (interpCause g ctx))`—with NO check
that the source creature still has Afflict or remains on the battlefield (CR 113.7a / 400.7). -/
theorem execLife_afflict_defender (g : Game) (ctx : InterpCtx) (n : Nat) (d : PlayerId)
    (hn : 0 < n)
    (hdef : EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[d]) :
    g.execLife ctx (.lose .defendingPlayer (.const (Int.ofNat n))) =
      g.loseLife d n (cause := some (interpCause g ctx)) := by
  unfold execLife
  have hev : EvalExpr.evalValue g (interpEnv g ctx) (.const (Int.ofNat n)) = Int.ofNat n := rfl
  have hnat : (Int.ofNat n).toNat = n := rfl
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
  simp only [hev, hnat, Option.getD_none, hne, Bool.false_eq_true, ↓reduceIte, hdef]
  rfl

/-- CR 119.3 / CR 702.130a: `Game.loseLife g p 0 cause` leaves `g` completely unchanged. -/
theorem loseLife_zero_noop (g : Game) (p : PlayerId) (cause : Option EventCause := none) :
    g.loseLife p 0 cause = g := by
  unfold loseLife
  cases g.sbaPaused <;> rfl

/-- CR 800.4a / CR 702.130a: `Game.loseLife g p n cause` on an unpaused state leaves `g`
completely unchanged whenever `p` is no longer in the game (`g.stillInGame p = false`). -/
theorem loseLife_departed_noop (g : Game) (p : PlayerId) (n : Nat)
    (cause : Option EventCause := none)
    (hunpaused : g.sbaPaused = false) (hdep : g.stillInGame p = false) :
    g.loseLife p n cause = g := by
  unfold loseLife
  simp [hunpaused, hdep]

/-- CR 101.2 / CR 702.130a: When `p`'s life total can't change
(`g.playerLifeTotalCantChange p = true`), `Game.loseLife g p n cause` (unpaused, living `p`,
`n > 0`) logs only and records ZERO `.rules` / `.life` / `.damage` events, leaving `g.players`
completely unchanged. -/
theorem loseLife_lifeTotalCantChange_noop (g : Game) (p : PlayerId) (pl : Player) (n : Nat)
    (cause : Option EventCause := none)
    (hunpaused : g.sbaPaused = false) (hn : 0 < n)
    (hlive : g.stillInGame p = true) (hfind : g.findPlayer? p = some pl)
    (hlock : g.playerLifeTotalCantChange p = true) :
    g.loseLife p n cause = g.logMsg s!"{pl.name}'s life total can't change" := by
  unfold loseLife
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
  simp [hunpaused, hne, hlive, hfind, hlock]

/-- CR 101.2 / CR 119.8 / CR 702.130a: When `p` can't lose life (`g.playerCantLoseLife p = true`,
and `g.playerLifeTotalCantChange p = false`), `Game.loseLife g p n cause` (unpaused, living `p`,
`n > 0`) logs only and records ZERO `.rules` / `.life` / `.damage` events, leaving `g.players`
completely unchanged. -/
theorem loseLife_cantLoseLife_noop (g : Game) (p : PlayerId) (pl : Player) (n : Nat)
    (cause : Option EventCause := none)
    (hunpaused : g.sbaPaused = false) (hn : 0 < n)
    (hlive : g.stillInGame p = true) (hfind : g.findPlayer? p = some pl)
    (hnoLock : g.playerLifeTotalCantChange p = false)
    (hcant : g.playerCantLoseLife p = true) :
    g.loseLife p n cause = g.logMsg s!"{pl.name} can't lose life (CR 119.8)" := by
  unfold loseLife
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
  simp [hunpaused, hne, hlive, hfind, hnoLock, hcant]

/-- CR 119.3 / CR 120.3 / CR 614.1a / CR 702.130a: When `p` is alive, unpaused, `n > 0`, and
neither life-locked nor prevented from losing life, `Game.loseLife g p n cause` applies
`replaceLifeLossAmount` and records a non-damage `GameEvent.life` event
(`.rules (.life (.lost p lossAmt false false))`, NOT a `.damage` event). -/
theorem loseLife_records_nonDamage_lifeLoss (g : Game) (p : PlayerId) (pl : Player) (n : Nat)
    (cause : Option EventCause := none)
    (hunpaused : g.sbaPaused = false) (hn : 0 < n)
    (hlive : g.stillInGame p = true) (hfind : g.findPlayer? p = some pl)
    (hnoLock : g.playerLifeTotalCantChange p = false)
    (hcanLose : g.playerCantLoseLife p = false) :
    let effCause := g.resolveOptionalCause cause (fallbackCtrl := some p)
    let (lossAmt, lossCause) := g.replaceLifeLossAmount p n effCause
    let ev := GameEvent.life g.turnNumber p lossAmt false (cause := lossCause)
    ev.change = .rules (.life (.lost p lossAmt false false)) ∧
    g.loseLife p n cause =
      (g.record ev).logMsg s!"{pl.name} loses {lossAmt} life ({pl.life - (lossAmt : Int)} life)" := by
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
  refine ⟨rfl, ?_⟩
  unfold loseLife
  simp only [hunpaused, hne, hlive, hfind, hnoLock, hcanLose, Bool.false_eq_true, Bool.not_true,
    Bool.or_false, ↓reduceIte]
  rfl

/-- CR 614.1a / CR 702.130a: When no battlefield permanents and no `activeEffects` exist,
`replaceLifeLossAmount` leaves any proposed life loss `n` and `cause` completely unchanged. -/
theorem replaceLifeLossAmount_clean (g : Game) (p : PlayerId) (n : Nat) (cause : EventCause)
    (hbf : g.battlefield = #[]) (heff : g.activeEffects = #[]) :
    g.replaceLifeLossAmount p n cause = (n, cause) := by
  unfold replaceLifeLossAmount
  cases n with
  | zero => rfl
  | succ k =>
    simp [hbf, heff]

/-- CR 119.3 / CR 120.3 / CR 702.130a: `GameEvent.life turn p amount false` produces a pure
non-damage `.rules (.life (.lost p amount false false))` event, distinct from every `.damage`
event (so Afflict's loss of life is not damage). -/
theorem gameEvent_life_loss_not_damage (turn : Nat) (p : PlayerId) (amount : Nat)
    (cause : EventCause) (de : DamageEvent) :
    (GameEvent.life turn p amount false (cause := cause)).change =
      .rules (.life (.lost p amount false false)) ∧
    (GameEvent.life turn p amount false (cause := cause)).change ≠ .rules (.damage de) :=
  ⟨rfl, by simp [GameEvent.life, GameEvent.change]⟩

private theorem array_any_activeEffect_mem_af (arr : Array (EffectId × ContinuousEffect))
    (x : EffectId × ContinuousEffect) (pred : EffectId × ContinuousEffect → Bool)
    (hmem : x ∈ arr) (hp : pred x = true) :
    arr.any pred = true := by
  rw [← Array.any_toList, List.any_eq_true]
  exact ⟨x, Array.mem_toList_iff.mpr hmem, hp⟩

/-- CR 101.2 / CR 119.8 / CR 810.9h / CR 702.130a: When an active `.playerRule q .cantLoseLife d`
continuous effect applies to player `p` (either `q = p` or `g.areTeammates q p = true`),
`applyLifeEvent` on `.lost p n fromDmg combat` leaves `g` completely unchanged. -/
theorem applyLifeEvent_lost_blocked_cantLoseLife (g : Game) (p q : PlayerId) (n : Nat)
    (fromDmg combat : Bool) (eid : EffectId) (d : EffectDuration)
    (heff : (eid, ContinuousEffectSpec.playerRule q .cantLoseLife d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true)
    (haffects : q = p ∨ g.areTeammates q p = true) :
    g.applyLifeEvent (.lost p n fromDmg combat) = g := by
  unfold applyLifeEvent
  dsimp only
  split
  · rename_i hp
    have hqOr : ((q == p) || g.areTeammates q p) = true := by
      rcases haffects with rfl | hmate
      · simp
      · simp [hmate]
    have hblk :
        (g.activeEffects.any fun x =>
          match x.2 with
          | .playerRule q' .lifeLocked d' | .playerRule q' .lifeCantChange d' =>
            (q' == p || g.areTeammates q' p) && g.durationActive d'
          | .playerRule q' .cantGainLife d' =>
            false && (q' == p || g.areTeammates q' p) && g.durationActive d'
          | .playerRule q' .cantLoseLife d' =>
            !false && (q' == p || g.areTeammates q' p) && g.durationActive d'
          | _ => false) = true := by
      refine array_any_activeEffect_mem_af g.activeEffects
        (eid, .playerRule q .cantLoseLife d) _ heff ?_
      simp [hqOr, hdur]
    change (if (g.activeEffects.any fun x =>
          match x.2 with
          | .playerRule q' .lifeLocked d' | .playerRule q' .lifeCantChange d' =>
            (q' == p || g.areTeammates q' p) && g.durationActive d'
          | .playerRule q' .cantGainLife d' =>
            false && (q' == p || g.areTeammates q' p) && g.durationActive d'
          | .playerRule q' .cantLoseLife d' =>
            !false && (q' == p || g.areTeammates q' p) && g.durationActive d'
          | _ => false) = true then g else _) = g
    rw [hblk]
    rfl
  · rfl

/-- CR 101.2 / CR 702.130a: When an active `.playerRule q .lifeCantChange d` continuous effect
applies to player `p` (either `q = p` or `g.areTeammates q p = true`), `applyLifeEvent` on
`.lost p n fromDmg combat` leaves `g` completely unchanged. -/
theorem applyLifeEvent_lost_blocked_lifeCantChange (g : Game) (p q : PlayerId) (n : Nat)
    (fromDmg combat : Bool) (eid : EffectId) (d : EffectDuration)
    (heff : (eid, ContinuousEffectSpec.playerRule q .lifeCantChange d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true)
    (haffects : q = p ∨ g.areTeammates q p = true) :
    g.applyLifeEvent (.lost p n fromDmg combat) = g := by
  unfold applyLifeEvent
  dsimp only
  split
  · rename_i hp
    have hqOr : ((q == p) || g.areTeammates q p) = true := by
      rcases haffects with rfl | hmate
      · simp
      · simp [hmate]
    have hblk :
        (g.activeEffects.any fun x =>
          match x.2 with
          | .playerRule q' .lifeLocked d' | .playerRule q' .lifeCantChange d' =>
            (q' == p || g.areTeammates q' p) && g.durationActive d'
          | .playerRule q' .cantGainLife d' =>
            false && (q' == p || g.areTeammates q' p) && g.durationActive d'
          | .playerRule q' .cantLoseLife d' =>
            !false && (q' == p || g.areTeammates q' p) && g.durationActive d'
          | _ => false) = true := by
      refine array_any_activeEffect_mem_af g.activeEffects
        (eid, .playerRule q .lifeCantChange d) _ heff ?_
      simp [hqOr, hdur]
    change (if (g.activeEffects.any fun x =>
          match x.2 with
          | .playerRule q' .lifeLocked d' | .playerRule q' .lifeCantChange d' =>
            (q' == p || g.areTeammates q' p) && g.durationActive d'
          | .playerRule q' .cantGainLife d' =>
            false && (q' == p || g.areTeammates q' p) && g.durationActive d'
          | .playerRule q' .cantLoseLife d' =>
            !false && (q' == p || g.areTeammates q' p) && g.durationActive d'
          | _ => false) = true then g else _) = g
    rw [hblk]
    rfl
  · rfl

/-- CR 101.2 / CR 702.130a: When an active `.playerRule q .lifeLocked d` continuous effect
applies to player `p` (either `q = p` or `g.areTeammates q p = true`), `applyLifeEvent` on
`.lost p n fromDmg combat` leaves `g` completely unchanged. -/
theorem applyLifeEvent_lost_blocked_lifeLocked (g : Game) (p q : PlayerId) (n : Nat)
    (fromDmg combat : Bool) (eid : EffectId) (d : EffectDuration)
    (heff : (eid, ContinuousEffectSpec.playerRule q .lifeLocked d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true)
    (haffects : q = p ∨ g.areTeammates q p = true) :
    g.applyLifeEvent (.lost p n fromDmg combat) = g := by
  unfold applyLifeEvent
  dsimp only
  split
  · rename_i hp
    have hqOr : ((q == p) || g.areTeammates q p) = true := by
      rcases haffects with rfl | hmate
      · simp
      · simp [hmate]
    have hblk :
        (g.activeEffects.any fun x =>
          match x.2 with
          | .playerRule q' .lifeLocked d' | .playerRule q' .lifeCantChange d' =>
            (q' == p || g.areTeammates q' p) && g.durationActive d'
          | .playerRule q' .cantGainLife d' =>
            false && (q' == p || g.areTeammates q' p) && g.durationActive d'
          | .playerRule q' .cantLoseLife d' =>
            !false && (q' == p || g.areTeammates q' p) && g.durationActive d'
          | _ => false) = true := by
      refine array_any_activeEffect_mem_af g.activeEffects
        (eid, .playerRule q .lifeLocked d) _ heff ?_
      simp [hqOr, hdur]
    change (if (g.activeEffects.any fun x =>
          match x.2 with
          | .playerRule q' .lifeLocked d' | .playerRule q' .lifeCantChange d' =>
            (q' == p || g.areTeammates q' p) && g.durationActive d'
          | .playerRule q' .cantGainLife d' =>
            false && (q' == p || g.areTeammates q' p) && g.durationActive d'
          | .playerRule q' .cantLoseLife d' =>
            !false && (q' == p || g.areTeammates q' p) && g.durationActive d'
          | _ => false) = true then g else _) = g
    rw [hblk]
    rfl
  · rfl

/-- CR 119.3 / CR 702.130a: In solo/FFA (`g.teamMembers p = #[p]`, clean `activeEffects = #[]`),
applying `LifeEvent.lost p n fromDmg combat` subtracts exact `Int.ofNat n` from `p`'s life total,
leaves every other player's life unchanged, leaves every player's poison unchanged, and preserves
`players.size`, `id`, `lost`, `leftTheGame`, `teammate`, and `activeEffects`. -/
theorem applyLifeEvent_lost_solo (g : Game) (p : PlayerId) (n : Nat) (fromDmg combat : Bool)
    (hp : p.idx < g.players.size) (heff : g.activeEffects = #[])
    (htm : g.teamMembers p = #[p]) :
    let g' := g.applyLifeEvent (.lost p n fromDmg combat)
    g'.players.size = g.players.size ∧
    (∃ hp' : p.idx < g'.players.size,
      (g'.players[p.idx]'hp').life = (g.players[p.idx]'hp).life - (n : Int)) ∧
    (∀ (j : Nat) (hj : j < g.players.size), j ≠ p.idx →
      ∃ hj' : j < g'.players.size,
        (g'.players[j]'hj').life = (g.players[j]'hj).life) ∧
    (∀ (j : Nat) (hj : j < g.players.size),
      ∃ hj' : j < g'.players.size,
        (g'.players[j]'hj').poison = (g.players[j]'hj).poison ∧
        (g'.players[j]'hj').id = (g.players[j]'hj).id ∧
        (g'.players[j]'hj').lost = (g.players[j]'hj).lost ∧
        (g'.players[j]'hj').leftTheGame = (g.players[j]'hj).leftTheGame ∧
        (g'.players[j]'hj').teammate = (g.players[j]'hj).teammate) ∧
    g'.activeEffects = #[] := by
  let newLife : Int := (g.players[p.idx]'hp).life - (n : Int)
  let pls1 := g.players.set p.idx ({ g.players[p.idx]'hp with life := newLife }) hp
  have hg' : g.applyLifeEvent (.lost p n fromDmg combat) = { g with players := pls1 } := by
    unfold applyLifeEvent
    simp only [heff, hp, ↓reduceDIte, Array.any_empty, Bool.false_eq_true, ↓reduceIte]
    rw [htm, ← Array.foldl_toList]
    simp [pls1, newLife, hp]
  have hsz : pls1.size = g.players.size := by simp [pls1]
  refine ⟨by simp [hg', hsz], ?_, ?_, ?_, by simp [hg', heff]⟩
  · refine ⟨by simp [hg', hsz, hp], ?_⟩
    simp [hg', pls1, newLife]
  · intro j hj hne
    refine ⟨by simp [hg', hsz, hj], ?_⟩
    simp [hg', pls1, Array.getElem_set_ne hp hj (Ne.symm hne)]
  · intro j hj
    refine ⟨by simp [hg', hsz, hj], ?_⟩
    by_cases hEq : j = p.idx
    · subst hEq; simp [hg', pls1, Player.poison, Player.counterCount]
    · simp [hg', pls1, Array.getElem_set_ne hp hj (Ne.symm hEq)]

/-- CR 119.3 / CR 702.130a: `Game.applyChange` on `.rules (.life (.lost p n false false))`
reduces directly to `g.applyLifeEvent (.lost p n false false)`. -/
theorem applyChange_life_lost_eq_applyLifeEvent (g : Game) (p : PlayerId) (n : Nat)
    (fromDmg combat : Bool) (evIdx? : Option Nat) :
    g.applyChange (.rules (.life (.lost p n fromDmg combat))) evIdx? =
      g.applyLifeEvent (.lost p n fromDmg combat) := by
  unfold Game.applyChange
  rfl

private theorem array_forIn_eq_of_map_eq_af {α β γ : Type} (xs ys : Array α) (f : α → β)
    (init : γ) (step : β → γ → Id (ForInStep γ))
    (hmap : xs.map f = ys.map f) :
    (forIn xs init (fun x acc => step (f x) acc) : Id γ) =
      (forIn ys init (fun y acc => step (f y) acc) : Id γ) := by
  have hlist : xs.toList.map f = ys.toList.map f := by
    have := congrArg Array.toList hmap
    simpa [Array.toList_map] using this
  have hconv : ∀ (zs : Array α),
      (forIn zs init (fun z acc => step (f z) acc) : Id γ) =
        (forIn (zs.toList.map f) init (fun b acc => step b acc) : Id γ) := by
    intro zs
    rw [← Array.forIn_toList]
    suffices ∀ (l : List α) (acc : γ),
        (forIn l acc (fun z a => step (f z) a) : Id γ) =
          (forIn (l.map f) acc (fun b a => step b a) : Id γ) from this zs.toList init
    intro l
    induction l with
    | nil => intro _; rfl
    | cons z rest ih =>
      intro acc
      simp only [List.map_cons, List.forIn_cons]
      cases step (f z) acc with
      | done a => rfl
      | yield a => exact ih a
  rw [hconv xs, hconv ys, hlist]

private theorem array_filterMap_eq_of_map_eq_af {α β γ : Type} (xs ys : Array α) (f : α → β)
    (g : β → Option γ) (hmap : xs.map f = ys.map f) :
    xs.filterMap (fun x => g (f x)) = ys.filterMap (fun y => g (f y)) := by
  apply Array.ext'
  rw [Array.toList_filterMap, Array.toList_filterMap]
  have hlist : xs.toList.map f = ys.toList.map f := by
    have := congrArg Array.toList hmap
    simpa [Array.toList_map] using this
  have hcomp : ∀ (l : List α), l.filterMap (fun x => g (f x)) = (l.map f).filterMap g := by
    intro l
    induction l with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.map_cons, List.filterMap_cons]
      cases g (f x) <;> simp [ih]
  rw [hcomp xs.toList, hcomp ys.toList, hlist]

private theorem teamMembers_eq_of_same_teammates_af (g1 g2 : Game) (q : PlayerId)
    (hsz : g1.players.size = g2.players.size)
    (hid : ∀ (i : Nat) (h1 : i < g1.players.size),
      (g1.players[i]'h1).id = (g2.players[i]'(hsz ▸ h1)).id)
    (htm : ∀ (i : Nat) (h1 : i < g1.players.size),
      (g1.players[i]'h1).teammate = (g2.players[i]'(hsz ▸ h1)).teammate) :
    g1.teamMembers q = g2.teamMembers q := by
  have hmapId : g1.players.map (·.id) = g2.players.map (·.id) := by
    apply Array.ext
    · simp [hsz]
    · intro i h1 h2
      simp only [Array.getElem_map]
      exact hid i (by simpa using h1)
  have hany : g1.players.any (·.teammate.isSome) = g2.players.any (·.teammate.isSome) := by
    rw [← Array.any_toList, ← Array.any_toList]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_iff_getElem]
    constructor
    · rintro ⟨pl, ⟨i, hi, rfl⟩, h⟩
      have hi1 : i < g1.players.size := by simpa using hi
      have hi2 : i < g2.players.size := hsz ▸ hi1
      refine ⟨g2.players[i]'hi2, ⟨i, by simpa using hi2, by simp⟩, ?_⟩
      simpa [htm i hi1] using h
    · rintro ⟨pl, ⟨i, hi, rfl⟩, h⟩
      have hi2 : i < g2.players.size := by simpa using hi
      have hi1 : i < g1.players.size := hsz.symm ▸ hi2
      refine ⟨g1.players[i]'hi1, ⟨i, by simpa using hi1, by simp⟩, ?_⟩
      simpa [← htm i hi1] using h
  have hlink : ∀ (a b : PlayerId),
      (if ha : a.idx < g1.players.size then
        if hb : b.idx < g1.players.size then
          a != b && (g1.players[a.idx].teammate == some b || g1.players[b.idx].teammate == some a)
        else false
       else false) =
      (if ha : a.idx < g2.players.size then
        if hb : b.idx < g2.players.size then
          a != b && (g2.players[a.idx].teammate == some b || g2.players[b.idx].teammate == some a)
        else false
       else false) := by
    intro a b
    by_cases ha : a.idx < g1.players.size
    · have ha2 : a.idx < g2.players.size := hsz ▸ ha
      by_cases hb : b.idx < g1.players.size
      · have hb2 : b.idx < g2.players.size := hsz ▸ hb
        simp only [ha, hb, ha2, hb2, ↓reduceDIte]
        rw [htm a.idx ha, htm b.idx hb]
      · have hb2 : ¬(b.idx < g2.players.size) := fun h => hb (hsz.symm ▸ h)
        simp [ha, hb, ha2, hb2]
    · have ha2 : ¬(a.idx < g2.players.size) := fun h => ha (hsz.symm ▸ h)
      simp [ha, ha2]
  by_cases hq : q.idx ≥ g1.players.size
  · have hq2 : q.idx ≥ g2.players.size := hsz ▸ hq
    unfold teamMembers
    simp [hq, hq2]
  · have hq2 : ¬(q.idx ≥ g2.players.size) := fun h => hq (hsz.symm ▸ h)
    cases ha1 : g1.players.any (·.teammate.isSome) with
    | false =>
      have ha2 : g2.players.any (·.teammate.isSome) = false := hany.symm.trans ha1
      unfold teamMembers
      simp [hq, hq2, ha1, ha2]
    | true =>
      have ha2 : g2.players.any (·.teammate.isSome) = true := hany.symm.trans ha1
      unfold teamMembers
      simp only [hq, hq2, ha1, ha2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      dsimp only [Id.run, Bind.bind, Pure.pure]
      have hloop :
          (forIn (m := Id) Lean.Loop.mk (#[q], 0) fun _ __s =>
            if __s.2 < __s.1.size then
              if h : __s.2 < __s.1.size then
                ForInStep.yield
                  (forIn (m := Id) g1.players __s.1 fun pl __s_1 =>
                    if (!__s_1.contains pl.id &&
                        if ha : __s.1[__s.2].idx < g1.players.size then
                          if hb : pl.id.idx < g1.players.size then
                            __s.1[__s.2] != pl.id &&
                              (g1.players[__s.1[__s.2].idx].teammate == some pl.id ||
                                g1.players[pl.id.idx].teammate == some __s.1[__s.2])
                          else false
                        else false) = true then
                      ForInStep.yield (__s_1.push pl.id)
                    else ForInStep.yield __s_1,
                    __s.2 + 1)
              else ForInStep.yield (__s.1, __s.2 + 1)
            else ForInStep.done (__s.1, __s.2)) =
          (forIn (m := Id) Lean.Loop.mk (#[q], 0) fun _ __s =>
            if __s.2 < __s.1.size then
              if h : __s.2 < __s.1.size then
                ForInStep.yield
                  (forIn (m := Id) g2.players __s.1 fun pl __s_1 =>
                    if (!__s_1.contains pl.id &&
                        if ha : __s.1[__s.2].idx < g2.players.size then
                          if hb : pl.id.idx < g2.players.size then
                            __s.1[__s.2] != pl.id &&
                              (g2.players[__s.1[__s.2].idx].teammate == some pl.id ||
                                g2.players[pl.id.idx].teammate == some __s.1[__s.2])
                          else false
                        else false) = true then
                      ForInStep.yield (__s_1.push pl.id)
                    else ForInStep.yield __s_1,
                    __s.2 + 1)
              else ForInStep.yield (__s.1, __s.2 + 1)
            else ForInStep.done (__s.1, __s.2)) := by
        congr 1
        funext _ __s
        by_cases hlt : __s.2 < __s.1.size
        · simp only [hlt, ↓reduceIte, ↓reduceDIte]
          have hstep :
              (forIn (m := Id) g1.players __s.1 fun pl __s_1 =>
                if (!__s_1.contains pl.id &&
                    if ha : (__s.1[__s.2]'hlt).idx < g1.players.size then
                      if hb : pl.id.idx < g1.players.size then
                        (__s.1[__s.2]'hlt) != pl.id &&
                          (g1.players[(__s.1[__s.2]'hlt).idx].teammate == some pl.id ||
                            g1.players[pl.id.idx].teammate == some (__s.1[__s.2]'hlt))
                      else false
                    else false) = true then
                  ForInStep.yield (__s_1.push pl.id)
                else ForInStep.yield __s_1) =
              (forIn (m := Id) g2.players __s.1 fun pl __s_1 =>
                if (!__s_1.contains pl.id &&
                    if ha : (__s.1[__s.2]'hlt).idx < g2.players.size then
                      if hb : pl.id.idx < g2.players.size then
                        (__s.1[__s.2]'hlt) != pl.id &&
                          (g2.players[(__s.1[__s.2]'hlt).idx].teammate == some pl.id ||
                            g2.players[pl.id.idx].teammate == some (__s.1[__s.2]'hlt))
                      else false
                    else false) = true then
                  ForInStep.yield (__s_1.push pl.id)
                else ForInStep.yield __s_1) := by
            have hbody :
                (fun (pl : Player) (__s_1 : Array PlayerId) =>
                  if (!__s_1.contains pl.id &&
                      if ha : (__s.1[__s.2]'hlt).idx < g1.players.size then
                        if hb : pl.id.idx < g1.players.size then
                          (__s.1[__s.2]'hlt) != pl.id &&
                            (g1.players[(__s.1[__s.2]'hlt).idx].teammate == some pl.id ||
                              g1.players[pl.id.idx].teammate == some (__s.1[__s.2]'hlt))
                        else false
                      else false) = true then
                    (ForInStep.yield (__s_1.push pl.id) : Id (ForInStep (Array PlayerId)))
                  else ForInStep.yield __s_1) =
                (fun (pl : Player) (__s_1 : Array PlayerId) =>
                  if (!__s_1.contains pl.id &&
                      if ha : (__s.1[__s.2]'hlt).idx < g2.players.size then
                        if hb : pl.id.idx < g2.players.size then
                          (__s.1[__s.2]'hlt) != pl.id &&
                            (g2.players[(__s.1[__s.2]'hlt).idx].teammate == some pl.id ||
                              g2.players[pl.id.idx].teammate == some (__s.1[__s.2]'hlt))
                        else false
                      else false) = true then
                    (ForInStep.yield (__s_1.push pl.id) : Id (ForInStep (Array PlayerId)))
                  else ForInStep.yield __s_1) := by
              funext pl __s_1
              rw [hlink (__s.1[__s.2]'hlt) pl.id]
            rw [hbody]
            exact array_forIn_eq_of_map_eq_af g1.players g2.players (·.id) __s.1
              (fun pid __s_1 =>
                if (!__s_1.contains pid &&
                    if ha : (__s.1[__s.2]'hlt).idx < g2.players.size then
                      if hb : pid.idx < g2.players.size then
                        (__s.1[__s.2]'hlt) != pid &&
                          (g2.players[(__s.1[__s.2]'hlt).idx].teammate == some pid ||
                            g2.players[pid.idx].teammate == some (__s.1[__s.2]'hlt))
                      else false
                    else false) = true then
                  ForInStep.yield (__s_1.push pid)
                else ForInStep.yield __s_1) hmapId
          exact congrArg (fun c => ForInStep.yield (c, __s.2 + 1)) hstep
        · simp only [hlt, ↓reduceIte]
      rw [hloop]
      exact array_filterMap_eq_of_map_eq_af g1.players g2.players (·.id)
        (fun pid => if (forIn (m := Id) Lean.Loop.mk (#[q], 0) fun _ __s =>
            if __s.2 < __s.1.size then
              if h : __s.2 < __s.1.size then
                ForInStep.yield
                  (forIn (m := Id) g2.players __s.1 fun pl __s_1 =>
                    if (!__s_1.contains pl.id &&
                        if ha : __s.1[__s.2].idx < g2.players.size then
                          if hb : pl.id.idx < g2.players.size then
                            __s.1[__s.2] != pl.id &&
                              (g2.players[__s.1[__s.2].idx].teammate == some pl.id ||
                                g2.players[pl.id.idx].teammate == some __s.1[__s.2])
                          else false
                        else false) = true then
                      ForInStep.yield (__s_1.push pl.id)
                    else ForInStep.yield __s_1,
                    __s.2 + 1)
              else ForInStep.yield (__s.1, __s.2 + 1)
            else ForInStep.done (__s.1, __s.2)).1.contains pid then some pid else none) hmapId

/-- CR 119.3 / CR 702.130a: Applying `LifeEvent.lost p n fromDmg combat` on a solo player preserves
`teamMembers q` for every player `q`. -/
theorem teamMembers_applyLifeEvent_lost_solo (g : Game) (p q : PlayerId) (n : Nat)
    (fromDmg combat : Bool) (hp : p.idx < g.players.size) (heff : g.activeEffects = #[])
    (htm : g.teamMembers p = #[p]) :
    (g.applyLifeEvent (.lost p n fromDmg combat)).teamMembers q = g.teamMembers q := by
  have h := applyLifeEvent_lost_solo g p n fromDmg combat hp heff htm
  dsimp only at h
  exact teamMembers_eq_of_same_teammates_af _ g q h.1
    (fun i hi => by
      rcases h.2.2.2.1 i (h.1 ▸ hi) with ⟨_, _, hid, _, _, _⟩
      exact hid)
    (fun i hi => by
      rcases h.2.2.2.1 i (h.1 ▸ hi) with ⟨_, _, _, _, _, hmt⟩
      exact hmt)

/-- CR 702.130a–b / CR 119.3: Folding `k` resolved Afflict life-loss events `ns : List Nat` against
solo player `p` (with clean `activeEffects = #[]` and `g.teamMembers p = #[p]`) decreases `p`'s
life total by exact `Int.ofNat ns.sum`, leaving every other player's life unchanged. -/
theorem applyLifeEvent_lost_foldl_multi_solo (g : Game) (p : PlayerId) (ns : List Nat)
    (hp : p.idx < g.players.size) (heff : g.activeEffects = #[])
    (htm : g.teamMembers p = #[p]) :
    let g' := ns.foldl (fun acc n => acc.applyLifeEvent (.lost p n false false)) g
    g'.players.size = g.players.size ∧
    (∃ hp' : p.idx < g'.players.size,
      (g'.players[p.idx]'hp').life = (g.players[p.idx]'hp).life - (ns.sum : Int)) ∧
    (∀ (j : Nat) (hj : j < g.players.size), j ≠ p.idx →
      ∃ hj' : j < g'.players.size,
        (g'.players[j]'hj').life = (g.players[j]'hj).life) := by
  induction ns generalizing g with
  | nil =>
    exact ⟨rfl, ⟨hp, by simp⟩, fun j hj _ => ⟨hj, rfl⟩⟩
  | cons n rest ih =>
    simp only [List.foldl_cons, List.sum_cons]
    have h1 := applyLifeEvent_lost_solo g p n false false hp heff htm
    dsimp only at h1
    let g1 := g.applyLifeEvent (.lost p n false false)
    rcases h1.2.1 with ⟨hp1, hlife1⟩
    have heff1 : g1.activeEffects = #[] := h1.2.2.2.2
    have htm1 : g1.teamMembers p = #[p] :=
      (teamMembers_applyLifeEvent_lost_solo g p p n false false hp heff htm).trans htm
    have hrest := ih g1 hp1 heff1 htm1
    dsimp only at hrest
    refine ⟨hrest.1.trans h1.1, ?_, ?_⟩
    · rcases hrest.2.1 with ⟨hp', hlife'⟩
      refine ⟨hp', ?_⟩
      rw [hlife', hlife1]
      omega
    · intro j hj hne
      rcases h1.2.2.1 j hj hne with ⟨hj1, hlifeJ1⟩
      rcases hrest.2.2 j hj1 hne with ⟨hj', hlife'⟩
      exact ⟨hj', hlife'.trans hlifeJ1⟩

/-- CR 702.130a / CR 810.9: In Two-Headed Giant (`g.teamMembers p = #[p, mate]` with
`p.idx ≠ mate.idx`, both in bounds, clean `activeEffects = #[]`), applying
`LifeEvent.lost p n fromDmg combat` updates BOTH teammates' shared life totals to
`(g.players[p.idx]).life - (n : Int)`, leaves every non-teammate's life unchanged, leaves every
player's poison unchanged, and preserves `players.size`, `id`, `lost`, `leftTheGame`, `teammate`,
and `activeEffects`. -/
theorem applyLifeEvent_lost_2hg (g : Game) (p mate : PlayerId) (n : Nat) (fromDmg combat : Bool)
    (hp : p.idx < g.players.size) (hm : mate.idx < g.players.size)
    (hne : p.idx ≠ mate.idx) (heff : g.activeEffects = #[])
    (htm : g.teamMembers p = #[p, mate]) :
    let g' := g.applyLifeEvent (.lost p n fromDmg combat)
    let newLife : Int := (g.players[p.idx]'hp).life - (n : Int)
    g'.players.size = g.players.size ∧
    (∃ hp' : p.idx < g'.players.size, (g'.players[p.idx]'hp').life = newLife) ∧
    (∃ hm' : mate.idx < g'.players.size, (g'.players[mate.idx]'hm').life = newLife) ∧
    (∀ (j : Nat) (hj : j < g.players.size), j ≠ p.idx → j ≠ mate.idx →
      ∃ hj' : j < g'.players.size, (g'.players[j]'hj').life = (g.players[j]'hj).life) ∧
    (∀ (j : Nat) (hj : j < g.players.size),
      ∃ hj' : j < g'.players.size,
        (g'.players[j]'hj').poison = (g.players[j]'hj).poison ∧
        (g'.players[j]'hj').id = (g.players[j]'hj).id ∧
        (g'.players[j]'hj').lost = (g.players[j]'hj).lost ∧
        (g'.players[j]'hj').leftTheGame = (g.players[j]'hj).leftTheGame ∧
        (g'.players[j]'hj').teammate = (g.players[j]'hj).teammate) ∧
    g'.activeEffects = #[] := by
  let newLife : Int := (g.players[p.idx]'hp).life - (n : Int)
  let pls1 := g.players.set p.idx ({ g.players[p.idx]'hp with life := newLife }) hp
  have hp1 : p.idx < pls1.size := by simp [pls1, hp]
  have hm1 : mate.idx < pls1.size := by simp [pls1, hm]
  let pls2 := pls1.set mate.idx ({ pls1[mate.idx]'hm1 with life := newLife }) hm1
  have hg' : g.applyLifeEvent (.lost p n fromDmg combat) = { g with players := pls2 } := by
    unfold applyLifeEvent
    simp only [heff, hp, ↓reduceDIte, Array.any_empty, Bool.false_eq_true, ↓reduceIte]
    rw [htm, ← Array.foldl_toList]
    simp [pls2, pls1, newLife, hp, hm]
  have hsz : pls2.size = g.players.size := by simp [pls2, pls1]
  refine ⟨by simp [hg', hsz], ?_, ?_, ?_, ?_, by simp [hg', heff]⟩
  · refine ⟨by simp [hg', hsz, hp], ?_⟩
    simp [hg', pls2, Array.getElem_set_ne hm1 hp1 (Ne.symm hne), pls1, newLife]
  · refine ⟨by simp [hg', hsz, hm], ?_⟩
    simp [hg', pls2, newLife]
  · intro j hj hjp hjm
    have hj1 : j < pls1.size := by simp [pls1, hj]
    refine ⟨by simp [hg', hsz, hj], ?_⟩
    simp [hg', pls2, Array.getElem_set_ne hm1 hj1 (Ne.symm hjm), pls1,
      Array.getElem_set_ne hp hj (Ne.symm hjp)]
  · intro j hj
    have hj1 : j < pls1.size := by simp [pls1, hj]
    refine ⟨by simp [hg', hsz, hj], ?_⟩
    by_cases hjm : j = mate.idx
    · subst hjm
      simp [hg', pls2, pls1, Array.getElem_set_ne hp hm hne, Player.poison, Player.counterCount]
    · by_cases hjp : j = p.idx
      · subst hjp
        simp [hg', pls2, Array.getElem_set_ne hm1 hj1 (Ne.symm hjm), pls1, Player.poison,
          Player.counterCount]
      · simp [hg', pls2, Array.getElem_set_ne hm1 hj1 (Ne.symm hjm), pls1,
          Array.getElem_set_ne hp hj (Ne.symm hjp)]

/-- CR 702.130a–b / CR 810.9: Folding `k` resolved Afflict life-loss events `ns : List Nat` against
Two-Headed Giant player `p` (with `g.teamMembers p = #[p, mate]`, `p.idx ≠ mate.idx`, clean
`activeEffects = #[]`, and synchronized starting shared life) decreases BOTH `p`'s and `mate`'s
shared life total by exact `Int.ofNat ns.sum`. -/
theorem applyLifeEvent_lost_foldl_multi_2hg (g : Game) (p mate : PlayerId) (ns : List Nat)
    (hp : p.idx < g.players.size) (hm : mate.idx < g.players.size)
    (hne : p.idx ≠ mate.idx) (heff : g.activeEffects = #[])
    (htm : g.teamMembers p = #[p, mate])
    (hsync : (g.players[mate.idx]'hm).life = (g.players[p.idx]'hp).life) :
    let g' := ns.foldl (fun acc n => acc.applyLifeEvent (.lost p n false false)) g
    g'.players.size = g.players.size ∧
    (∃ hp' : p.idx < g'.players.size,
      (g'.players[p.idx]'hp').life = (g.players[p.idx]'hp).life - (ns.sum : Int)) ∧
    (∃ hm' : mate.idx < g'.players.size,
      (g'.players[mate.idx]'hm').life = (g.players[p.idx]'hp).life - (ns.sum : Int)) := by
  induction ns generalizing g with
  | nil =>
    exact ⟨rfl, ⟨hp, by simp⟩, ⟨hm, by simp [hsync]⟩⟩
  | cons n rest ih =>
    simp only [List.foldl_cons, List.sum_cons]
    have h1 := applyLifeEvent_lost_2hg g p mate n false false hp hm hne heff htm
    dsimp only at h1
    let g1 := g.applyLifeEvent (.lost p n false false)
    rcases h1.2.1 with ⟨hp1, hlifeP1⟩
    rcases h1.2.2.1 with ⟨hm1, hlifeM1⟩
    have heff1 : g1.activeEffects = #[] := h1.2.2.2.2.2
    have htm1 : g1.teamMembers p = #[p, mate] := by
      have hEq : g1.teamMembers p = g.teamMembers p := by
        apply teamMembers_eq_of_same_teammates_af g1 g p h1.1
        · intro i hi
          rcases h1.2.2.2.2.1 i (h1.1 ▸ hi) with ⟨_, _, hid, _, _, _⟩
          exact hid
        · intro i hi
          rcases h1.2.2.2.2.1 i (h1.1 ▸ hi) with ⟨_, _, _, _, _, hmt⟩
          exact hmt
      exact hEq.trans htm
    have hsync1 : (g1.players[mate.idx]'hm1).life = (g1.players[p.idx]'hp1).life :=
      hlifeM1.trans hlifeP1.symm
    have hrest := ih g1 hp1 hm1 heff1 htm1 hsync1
    dsimp only at hrest
    refine ⟨hrest.1.trans h1.1, ?_, ?_⟩
    · rcases hrest.2.1 with ⟨hp', hlife'⟩
      refine ⟨hp', ?_⟩
      rw [hlife', hlifeP1]
      omega
    · rcases hrest.2.2 with ⟨hm', hlife'⟩
      refine ⟨hm', ?_⟩
      rw [hlife', hlifeP1]
      omega

/-! ### 9. CR 104.3b / CR 119.6 / CR 704.5a / CR 704.6a / CR 810.8a,c / CR 810.9 — Zero-or-Less-Life SBA Loss -/

private theorem syncBattlefieldControlChangesStep_preserves_fields_af (g2 : Game)
    (nonInitMatId? : Option ObjectId) (preBf : Array (ObjectId × Option PlayerId))
    (evIdx? : Option Nat) (gOut : Game) (o' : GameObject) :
    let g' := syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o'
    g'.turnNumber = gOut.turnNumber ∧
    g'.currentBatch = gOut.currentBatch ∧
    g'.players = gOut.players ∧
    g'.events = gOut.events := by
  intro g'
  dsimp only [g']
  unfold syncBattlefieldControlChangesStep
  extract_lets res sick' cc' echo' echoIdx'
  split
  · split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

private theorem syncBattlefieldControlChanges_preserves_fields_af (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat) :
    let g' := syncBattlefieldControlChanges g2 c preBf evIdx?
    g'.turnNumber = g2.turnNumber ∧
    g'.currentBatch = g2.currentBatch ∧
    g'.players = g2.players ∧
    g'.events = g2.events := by
  intro g'
  dsimp only [g']
  unfold syncBattlefieldControlChanges
  suffices ∀ (nonInitMatId? : Option ObjectId) (xs : List GameObject) (acc : Game),
      let g'' := xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) acc
      g''.turnNumber = acc.turnNumber ∧
      g''.currentBatch = acc.currentBatch ∧
      g''.players = acc.players ∧
      g''.events = acc.events by
    rw [← Array.foldl_toList]
    exact this _ (g2.zoneObjects .battlefield).toList g2
  intro nonInitMatId? xs
  induction xs with
  | nil => intro acc; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons o rest ih =>
    intro acc
    simp only [List.foldl_cons]
    have h1 := syncBattlefieldControlChangesStep_preserves_fields_af g2 nonInitMatId? preBf evIdx? acc o
    have h2 := ih (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? acc o)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

private theorem applyChange_playerLost_zeroLife_fields_af (g : Game) (pid : PlayerId)
    (evIdx? : Option Nat) :
    let g' := g.applyChange (.rules (.player (.lost pid .lifeZeroOrLess))) evIdx?
    g'.turnNumber = g.turnNumber ∧
    g'.currentBatch = g.currentBatch ∧
    (∀ (hp : pid.idx < g.players.size),
      g'.players = g.players.set pid.idx { (g.players[pid.idx]'hp) with lost := true } hp) ∧
    g'.events = g.events := by
  intro g'
  dsimp only [g']
  unfold Game.applyChange
  dsimp only
  have hg1 : g.applyRulesEvent (.player (.lost pid .lifeZeroOrLess)) evIdx? =
      (if h : pid.idx < g.players.size then
        { g with players := g.players.set pid.idx { (g.players[pid.idx]'h) with lost := true } h }
       else g) := by
    simp [Game.applyRulesEvent, Game.applyPlayerEvent, Game.applyPlayerStatusEvent,
      Game.applyPlayerLifecycleEvent]
  split
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change (g.applyRulesEvent (.player (.lost pid .lifeZeroOrLess)) evIdx?).turnNumber = g.turnNumber
      rw [hg1]; split <;> rfl
    · change (g.applyRulesEvent (.player (.lost pid .lifeZeroOrLess)) evIdx?).currentBatch = g.currentBatch
      rw [hg1]; split <;> rfl
    · intro hp
      change (g.applyRulesEvent (.player (.lost pid .lifeZeroOrLess)) evIdx?).players = _
      rw [hg1]; simp [hp]
    · change (g.applyRulesEvent (.player (.lost pid .lifeZeroOrLess)) evIdx?).events = g.events
      rw [hg1]; split <;> rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact (syncBattlefieldControlChanges_preserves_fields_af _ _ _ _).1.trans (by
        change (g.applyRulesEvent (.player (.lost pid .lifeZeroOrLess)) evIdx?).turnNumber = g.turnNumber
        rw [hg1]; split <;> rfl)
    · exact (syncBattlefieldControlChanges_preserves_fields_af _ _ _ _).2.1.trans (by
        change (g.applyRulesEvent (.player (.lost pid .lifeZeroOrLess)) evIdx?).currentBatch = g.currentBatch
        rw [hg1]; split <;> rfl)
    · intro hp
      exact (syncBattlefieldControlChanges_preserves_fields_af _ _ _ _).2.2.1.trans (by
        change (g.applyRulesEvent (.player (.lost pid .lifeZeroOrLess)) evIdx?).players = _
        rw [hg1]; simp [hp])
    · exact (syncBattlefieldControlChanges_preserves_fields_af _ _ _ _).2.2.2.trans (by
        change (g.applyRulesEvent (.player (.lost pid .lifeZeroOrLess)) evIdx?).events = g.events
        rw [hg1]; split <;> rfl)

private theorem applyChange_logMsg_fields_af (g : Game) (msg : String) (evIdx? : Option Nat) :
    let g' := g.applyChange (.engine (.logMsg msg)) evIdx?
    g'.turnNumber = g.turnNumber ∧
    g'.currentBatch = g.currentBatch ∧
    g'.players = g.players ∧
    g'.events = g.events := by
  intro g'
  dsimp only [g']
  unfold Game.applyChange
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact syncBattlefieldControlChanges_preserves_fields_af _ _ _ _

private theorem record_playerLost_zeroLife_logMsg_in_batch_af (g : Game) (batchId : BatchId)
    (pid : PlayerId) (msg : String)
    (hbatch : g.currentBatch = some (batchId, none)) :
    let ev := GameEvent.playerLost g.turnNumber pid .lifeZeroOrLess
      (cause := some (.stateBased .lifeZeroOrLess))
    let g1 := g.record ev
    let g2 := g1.logMsg msg
    g2.turnNumber = g.turnNumber ∧
    g2.currentBatch = some (batchId, none) ∧
    (∀ (hp : pid.idx < g.players.size),
      g2.players = g.players.set pid.idx { (g.players[pid.idx]'hp) with lost := true } hp) ∧
    (ev.withBatch batchId) ∈ g2.events ∧
    (∀ e ∈ g.events, e ∈ g2.events) := by
  intro ev g1 g2
  have hg1 : g1 =
      let e' := ev.withBatch batchId
      let evIdx := g.events.size
      let ga := { g.pushEvent e' with
        nextBatchId := max g.nextBatchId (batchId.raw + 1)
        currentBatch := some (batchId, none) }
      ga.applyChange (.rules (.player (.lost pid .lifeZeroOrLess))) (some evIdx) := by
    unfold g1 Game.record Game.applyEvent Game.applySingleRulesEventInBatch
    simp [ev, GameEvent.playerLost, GameEvent.withBatch, hbatch,
      Game.resolveCauseInBatch, Game.resolveOneShotCause, Game.pushEvent, GameEvent.change]
  have hg2 : g2 =
      let evLog := GameEvent.engine g1.turnNumber (.logMsg msg)
      let evIdx := g1.events.size
      (g1.pushEvent evLog).applyChange (.engine (.logMsg msg)) (some evIdx) := by
    unfold g2 Game.logMsg Game.change Game.applyEngineEvent
    rfl
  let ga : Game := { g.pushEvent (ev.withBatch batchId) with
    nextBatchId := max g.nextBatchId (batchId.raw + 1)
    currentBatch := some (batchId, none) }
  have hga_turn : ga.turnNumber = g.turnNumber := rfl
  have hga_batch : ga.currentBatch = some (batchId, none) := rfl
  have hga_ev : ga.events = g.events.push (ev.withBatch batchId) := rfl
  have hf1 := applyChange_playerLost_zeroLife_fields_af ga pid (some g.events.size)
  dsimp only at hf1
  have hg1' : g1 = ga.applyChange (.rules (.player (.lost pid .lifeZeroOrLess))) (some g.events.size) := hg1
  have hturn1 : g1.turnNumber = g.turnNumber := by rw [hg1', hf1.1, hga_turn]
  have hbatch1 : g1.currentBatch = some (batchId, none) := by rw [hg1', hf1.2.1, hga_batch]
  have hpls1 : ∀ (hp : pid.idx < g.players.size),
      g1.players = g.players.set pid.idx { (g.players[pid.idx]'hp) with lost := true } hp := by
    intro hp
    rw [hg1']
    exact hf1.2.2.1 hp
  have hev1 : g1.events = g.events.push (ev.withBatch batchId) := by rw [hg1', hf1.2.2.2, hga_ev]
  have hf2 := applyChange_logMsg_fields_af (g1.pushEvent (GameEvent.engine g1.turnNumber (.logMsg msg))) msg (some g1.events.size)
  dsimp only at hf2
  have hturn2 : g2.turnNumber = g1.turnNumber := by rw [hg2, hf2.1]; rfl
  have hbatch2 : g2.currentBatch = g1.currentBatch := by rw [hg2, hf2.2.1]; rfl
  have hpls2 : g2.players = g1.players := by rw [hg2, hf2.2.2.1]; rfl
  have hev2 : g2.events = g1.events.push (GameEvent.engine g1.turnNumber (.logMsg msg)) := by
    rw [hg2, hf2.2.2.2]; rfl
  refine ⟨hturn2.trans hturn1, hbatch2.trans hbatch1, fun hp => hpls2.trans (hpls1 hp), ?_, ?_⟩
  · rw [hev2, hev1]
    exact Array.mem_push.mpr (Or.inl Array.mem_push_self)
  · intro e he
    rw [hev2, hev1]
    exact Array.mem_push.mpr (Or.inl (Array.mem_push.mpr (Or.inl he)))

/-- CR 104.3b / CR 119.6 / CR 704.5a / CR 702.130a: Inside an SBA batch
(`g.currentBatch = some (batchId, none)`), on a solo player `pl` (alive, unshielded, with
`pl.life ≤ 0`), `sbaApplyPlayerLosses` returns `changed = true` and records
`(GameEvent.playerLost g.turnNumber pl.id .lifeZeroOrLess (.stateBased .lifeZeroOrLess)).withBatch batchId`. -/
theorem sbaApplyPlayerLosses_solo_zeroLife_loss (g : Game) (pl : Player) (batchId : BatchId)
    (hbatch : g.currentBatch = some (batchId, none))
    (hpls : g.players = #[pl])
    (hid : pl.id = ⟨0⟩)
    (hlive : g.stillInGame pl.id = true)
    (hlife : pl.life ≤ 0)
    (hnoRule : g.playerCantLoseByRule pl.id = false)
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[]) :
    (g.sbaApplyPlayerLosses false).2 = true ∧
    ∃ e ∈ (g.sbaApplyPlayerLosses false).1.events,
      e = (GameEvent.playerLost g.turnNumber pl.id .lifeZeroOrLess
        (cause := some (.stateBased .lifeZeroOrLess))).withBatch batchId := by
  have hfind : g.findPlayer? pl.id = some pl := by
    unfold findPlayer? playerOf
    simp [HasPlayer, hpls, hid]
  have hnoDont : g.dontLoseForZeroLife pl.id = false := by
    unfold dontLoseForZeroLife
    simp [hbf]
  have hnoOther : (g.livingPlayers.any fun mate =>
      g.areTeammates pl.id mate.id &&
        (g.playerCantLoseByRule mate.id || false || false)) = false := by
    unfold livingPlayers
    rw [hpls, ← Array.any_toList, Array.toList_filter]
    have hnotMate : g.areTeammates pl.id pl.id = false := by
      unfold areTeammates
      simp
    cases (!pl.lost && !pl.leftTheGame) <;> simp [hnotMate]
  let msg := s!"{pl.name} loses the game ({s!"life total {pl.life}"})"
  have hrec := record_playerLost_zeroLife_logMsg_in_batch_af g batchId pl.id msg hbatch
  dsimp only at hrec
  let g1 := g.record (GameEvent.playerLost g.turnNumber pl.id .lifeZeroOrLess
    (cause := some (.stateBased .lifeZeroOrLess)))
  let g2 := g1.logMsg msg
  have hpls2 : g2.players = #[{ pl with lost := true }] := by
    have hp0 : pl.id.idx < g.players.size := by simp [hpls, hid]
    have h := hrec.2.2.1 hp0
    change g2.players = _ at h
    rw [h]
    apply Array.ext'
    simp [hpls, hid]
  have hfoldSelf :
      g2.players.foldl (fun g mate =>
        if mate.id != pl.id && g.stillInGame mate.id && g.areTeammates pl.id mate.id then
          let g := g.record (GameEvent.playerLost g.turnNumber mate.id .lifeZeroOrLess
            (cause := some (.stateBased .lifeZeroOrLess)))
          g.logMsg s!"{mate.name} loses the game (teammate lost; CR 810.8a)"
        else g) g2 = g2 := by
    rw [hpls2, ← Array.foldl_toList]
    simp
  have hres : g.sbaApplyPlayerLosses false = (g2, true) := by
    unfold sbaApplyPlayerLosses
    rw [hpls, ← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil, hfind, hlive, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hlife, decide_true, hnoDont, Bool.not_false, Bool.and_self,
      hnoRule, hbf, hcmd, Array.any_empty, Bool.false_or, hnoOther]
    exact congrArg (·, true) hfoldSelf
  rw [hres]
  exact ⟨rfl, _, hrec.2.2.2.1, rfl⟩

/-- CR 104.3b / CR 119.6 / CR 704.5a / CR 702.130a: On a solo player `pl` with `pl.life > 0`,
`pl.poison < 10`, and no empty-library draw, `sbaApplyPlayerLosses` leaves `(g, false)` unchanged. -/
theorem sbaApplyPlayerLosses_solo_positiveLife_survives (g : Game) (pl : Player)
    (hpls : g.players = #[pl])
    (hid : pl.id = ⟨0⟩)
    (hlive : g.stillInGame pl.id = true)
    (hlife : pl.life > 0)
    (hnoDeck : g.drewFromEmpty pl.id = false)
    (hnoMate : pl.teammate = none)
    (hpo : pl.poison < 10) :
    g.sbaApplyPlayerLosses false = (g, false) := by
  have hfind : g.findPlayer? pl.id = some pl := by
    unfold findPlayer? playerOf
    simp [HasPlayer, hpls, hid]
  have htm : g.teamMembers pl.id = #[pl.id] := by
    unfold teamMembers
    simp [hpls, hid, hnoMate]
  have htp : g.teamPoison pl.id = pl.poison := by
    unfold teamPoison
    rw [htm, ← Array.foldl_toList]
    simp [hpls, hid]
  have hnotLife : ¬(pl.life ≤ 0) := by omega
  have hnotPo : ¬(pl.poison ≥ 10) := by omega
  have h10 : (if (g.teamMembers pl.id).size ≤ 1 then 10 else 10 + 5 * ((g.teamMembers pl.id).size - 1)) = 10 := by
    rw [htm]; rfl
  unfold sbaApplyPlayerLosses
  rw [hpls, ← Array.foldl_toList]
  simp [hfind, hlive, h10, htp, hnotPo, hnotLife, hnoDeck]

/-- CR 704.6a / CR 810.8a,c / CR 810.9 / CR 702.130a: Inside an SBA batch
(`g.currentBatch = some (batchId, none)`), on a Two-Headed Giant team `g.players = #[p0, p1]`
whose shared life satisfies `p0.life ≤ 0` (both alive, unshielded), `sbaApplyPlayerLosses`
returns `changed = true` and records
`(GameEvent.playerLost g.turnNumber _ .lifeZeroOrLess (.stateBased .lifeZeroOrLess)).withBatch batchId`
for BOTH teammates `p0` and `p1`. -/
theorem sbaApplyPlayerLosses_2hg_zeroLife_loss (g : Game) (p0 p1 : Player) (batchId : BatchId)
    (hbatch : g.currentBatch = some (batchId, none))
    (hpls : g.players = #[p0, p1])
    (hid0 : p0.id = ⟨0⟩) (hid1 : p1.id = ⟨1⟩)
    (hmate0 : p0.teammate = some p1.id)
    (hlive0 : g.stillInGame p0.id = true) (hlive1 : g.stillInGame p1.id = true)
    (hlife0 : p0.life ≤ 0)
    (hnoRule0 : g.playerCantLoseByRule p0.id = false)
    (hnoRule1 : g.playerCantLoseByRule p1.id = false)
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (htm0 : g.teamMembers p0.id = #[p0.id, p1.id]) :
    (g.sbaApplyPlayerLosses false).2 = true ∧
    (∃ e ∈ (g.sbaApplyPlayerLosses false).1.events,
      e = (GameEvent.playerLost g.turnNumber p0.id .lifeZeroOrLess
        (cause := some (.stateBased .lifeZeroOrLess))).withBatch batchId) ∧
    (∃ e ∈ (g.sbaApplyPlayerLosses false).1.events,
      e = (GameEvent.playerLost g.turnNumber p1.id .lifeZeroOrLess
        (cause := some (.stateBased .lifeZeroOrLess))).withBatch batchId) := by
  have hfind0 : g.findPlayer? p0.id = some p0 := by
    unfold findPlayer? playerOf; simp [HasPlayer, hpls, hid0]
  have hnoDont0 : g.dontLoseForZeroLife p0.id = false := by
    unfold dontLoseForZeroLife; simp [hbf]
  have hnoOther : (g.livingPlayers.any fun mate =>
      g.areTeammates p0.id mate.id &&
        (g.playerCantLoseByRule mate.id || false || false)) = false := by
    unfold livingPlayers
    rw [hpls, ← Array.any_toList, Array.toList_filter]
    simp only [List.filter_cons, List.filter_nil]
    cases (!p0.lost && !p0.leftTheGame) <;> cases (!p1.lost && !p1.leftTheGame) <;>
      simp [hnoRule0, hnoRule1]
  let msg0 := s!"{p0.name} loses the game ({s!"life total {p0.life}"})"
  have hrec0 := record_playerLost_zeroLife_logMsg_in_batch_af g batchId p0.id msg0 hbatch
  dsimp only at hrec0
  let ev0 := GameEvent.playerLost g.turnNumber p0.id .lifeZeroOrLess
    (cause := some (.stateBased .lifeZeroOrLess))
  let g1 := g.record ev0
  let g2 := g1.logMsg msg0
  have hturn2 : g2.turnNumber = g.turnNumber := hrec0.1
  have hbatch2 : g2.currentBatch = some (batchId, none) := hrec0.2.1
  have hpls2 : g2.players = #[{ p0 with lost := true }, p1] := by
    have hp0 : p0.id.idx < g.players.size := by simp [hpls, hid0]
    have h := hrec0.2.2.1 hp0
    change g2.players = _ at h
    rw [h]
    apply Array.ext'
    simp [hpls, hid0]
  have hp1_live : p1.lost = false ∧ p1.leftTheGame = false := by
    unfold stillInGame playerOf at hlive1
    simp [HasPlayer, hpls, hid1] at hlive1
    exact hlive1
  have hlive1_g2 : g2.stillInGame p1.id = true := by
    unfold stillInGame playerOf
    simp [HasPlayer, hpls2, hid1, hp1_live.1, hp1_live.2]
  have htm0_g2 : g2.teamMembers p0.id = #[p0.id, p1.id] := by
    have hEq : g2.teamMembers p0.id = g.teamMembers p0.id := by
      apply teamMembers_eq_of_same_teammates_af g2 g p0.id (by simp [hpls2, hpls])
      · intro i hi
        have hi' : i < 2 := by simpa [hpls2] using hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hpls2, hpls]
      · intro i hi
        have hi' : i < 2 := by simpa [hpls2] using hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hpls2, hpls]
    rw [hEq, htm0]
  have hare_g2 : g2.areTeammates p0.id p1.id = true := by
    unfold areTeammates
    have hne : (p0.id == p1.id) = false := by simp [hid0, hid1]
    have hany : g2.players.any (·.teammate.isSome) = true := by
      rw [hpls2, ← Array.any_toList]
      simp [hmate0]
    simp [hne, hany, htm0_g2]
  have hrec1 := record_playerLost_zeroLife_logMsg_in_batch_af g2 batchId p1.id
    s!"{p1.name} loses the game (teammate lost; CR 810.8a)" hbatch2
  dsimp only at hrec1
  let ev1 := GameEvent.playerLost g2.turnNumber p1.id .lifeZeroOrLess
    (cause := some (.stateBased .lifeZeroOrLess))
  let g3 := g2.record ev1
  let g4 := g3.logMsg s!"{p1.name} loses the game (teammate lost; CR 810.8a)"
  have hfoldMate :
      g2.players.foldl (fun g mate =>
        if mate.id != p0.id && g.stillInGame mate.id && g.areTeammates p0.id mate.id then
          let g := g.record (GameEvent.playerLost g.turnNumber mate.id .lifeZeroOrLess
            (cause := some (.stateBased .lifeZeroOrLess)))
          g.logMsg s!"{mate.name} loses the game (teammate lost; CR 810.8a)"
        else g) g2 = g4 := by
    rw [hpls2, ← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil]
    have hdiff : (p1.id != p0.id) = true := by simp [hid0, hid1]
    simp [hdiff, hlive1_g2, hare_g2, g4, g3, ev1]
  have hpls4 : g4.players = #[{ p0 with lost := true }, { p1 with lost := true }] := by
    have hp1 : p1.id.idx < g2.players.size := by simp [hpls2, hid1]
    have h := hrec1.2.2.1 hp1
    change g4.players = _ at h
    rw [h]
    apply Array.ext'
    simp [hpls2, hid1]
  have hfind1_g4 : g4.findPlayer? p1.id = some { p1 with lost := true } := by
    unfold findPlayer? playerOf; simp [HasPlayer, hpls4, hid1]
  have hlive1_g4 : g4.stillInGame p1.id = false := by
    unfold stillInGame playerOf; simp [HasPlayer, hpls4, hid1]
  have hres : g.sbaApplyPlayerLosses false = (g4, true) := by
    unfold sbaApplyPlayerLosses
    rw [hpls, ← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil, hfind0, hlive0, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hlife0, decide_true, hnoDont0, Bool.not_false, Bool.and_self,
      hnoRule0, hbf, hcmd, Array.any_empty, Bool.false_or, hnoOther]
    rw [hfoldMate]
    simp [hfind1_g4, hlive1_g4]
  rw [hres]
  refine ⟨rfl, ⟨ev0.withBatch batchId, hrec1.2.2.2.2 _ hrec0.2.2.2.1, rfl⟩,
    ⟨ev1.withBatch batchId, hrec1.2.2.2.1, ?_⟩⟩
  simp only [ev1, hturn2]

/-- CR 704.6a / CR 810.8c / CR 810.9 / CR 702.130a: On a Two-Headed Giant team
`g.players = #[p0, p1]` whose shared life is positive (`p0.life > 0`, `p1.life > 0`), with
no empty-library draw and team poison `< 15`, `sbaApplyPlayerLosses` leaves `(g, false)` unchanged. -/
theorem sbaApplyPlayerLosses_2hg_positiveLife_survives (g : Game) (p0 p1 : Player)
    (hpls : g.players = #[p0, p1])
    (hid0 : p0.id = ⟨0⟩) (hid1 : p1.id = ⟨1⟩)
    (hlive0 : g.stillInGame p0.id = true) (hlive1 : g.stillInGame p1.id = true)
    (hlife0 : p0.life > 0) (hlife1 : p1.life > 0)
    (hnoDeck0 : g.drewFromEmpty p0.id = false) (hnoDeck1 : g.drewFromEmpty p1.id = false)
    (htm0 : g.teamMembers p0.id = #[p0.id, p1.id])
    (htm1 : g.teamMembers p1.id = #[p0.id, p1.id])
    (hpo : p0.poison + p1.poison < 15) :
    g.sbaApplyPlayerLosses false = (g, false) := by
  have hfind0 : g.findPlayer? p0.id = some p0 := by
    unfold findPlayer? playerOf; simp [HasPlayer, hpls, hid0]
  have hfind1 : g.findPlayer? p1.id = some p1 := by
    unfold findPlayer? playerOf; simp [HasPlayer, hpls, hid1]
  have htp0 : g.teamPoison p0.id = p0.poison + p1.poison := by
    unfold teamPoison; rw [htm0, ← Array.foldl_toList]; simp [hpls, hid0, hid1]
  have htp1 : g.teamPoison p1.id = p0.poison + p1.poison := by
    unfold teamPoison; rw [htm1, ← Array.foldl_toList]; simp [hpls, hid0, hid1]
  have h15_0 : (if (g.teamMembers p0.id).size ≤ 1 then 10 else 10 + 5 * ((g.teamMembers p0.id).size - 1)) = 15 := by
    rw [htm0]; rfl
  have h15_1 : (if (g.teamMembers p1.id).size ≤ 1 then 10 else 10 + 5 * ((g.teamMembers p1.id).size - 1)) = 15 := by
    rw [htm1]; rfl
  have hnotLife0 : ¬(p0.life ≤ 0) := by omega
  have hnotLife1 : ¬(p1.life ≤ 0) := by omega
  have hnotPo : ¬(p0.poison + p1.poison ≥ 15) := by omega
  unfold sbaApplyPlayerLosses
  rw [hpls, ← Array.foldl_toList]
  simp [hfind0, hfind1, hlive0, hlive1, h15_0, h15_1, htp0, htp1, hnotPo, hnotLife0, hnotLife1,
    hnoDeck0, hnoDeck1]

end Game
end Mtg.Engine
