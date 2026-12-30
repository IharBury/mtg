import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.MoveZone
import Mtg.Engine.Game.Interpreter.InstrStep
import Mtg.Engine.Game.Interpreter
import Mtg.Engine.Game.StateBasedActions
import Mtg.Engine.Proofs.LayersEvalExprCore
import Mtg.Engine.Proofs.RulesIngestLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.115 Ingest Trigger-Matching, Stack-Binding, Top-of-Library Exile & Reducer Proofs (`Mtg.Engine.Proofs.RulesIngest`)

Re-exports `Mtg.Engine.Proofs.RulesIngestLayer6` (CR 702.115a AST / `MechanicKeyword.ingest` &
`SimpleKeyword.mechanic .ingest` canonical name & parsing / `KeywordTag` matching /
`KeywordAbility.expand` producing `ingestTrigger` / Layer-3 text-change invariance, CR 702.115b
cumulative keyword multiplicity & `expandedKeywordTriggers` bijection with `ingestCount`,
CR 122.1b absence of ingest keyword counters, and CR 613.1f Layer-6 / LKI / face-down / snapshot
consistency) and proves the full CR 702.115a–b runtime trigger, stack-binding, resolution-time
top-of-library evaluation, `execMoveZone` / `moveOneObject` / `stepInterpInstr` exile dispatch,
zone-move reducer, cumulative multi-instance folding, and CR 704.5b empty-library non-loss
semantics (`Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`,
`Game/Layers/EvalExprCore.lean`, `Game/Interpreter/MoveZoneHelpers.lean`,
`Game/Interpreter/MoveZone.lean`, `Game/Interpreter/InstrStep.lean`, `Game/Interpreter.lean`,
`Game/State/Core.lean`, `Game/State/PlayerReducers.lean`, `Game/State/ZoneReducers.lean`,
`Game/Layers/ApplyChange.lean`, `Game/Layers/History.lean`, `Game/StateBasedActions.lean`):

- **CR 702.115a / CR 120.8 / CR 508.3a / CR 510.2 / CR 603.2 / CR 603.2c / CR 603.2g / CR 603.10
  (Disjunct flattening, `BatchEventMask`, trigger predicates, and combat-damage pattern matching)**:
  - `ingestTrigger.pattern.flattenDisjuncts` yields the single unconditional (`whenConds = #[]`),
    non-look-back (`usesLookBack = false`, CR 603.10), non-attack (`isAttackTrigger = false`,
    CR 508.3a) atomic pattern `.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)`.
  - `patternCouldMatchMask` tests `m.hasDamage`, and `(BatchEventMask.ofBatch batch hcl).hasDamage = true`
    iff `batch` contains at least one `.rules (.damage (.dealt _))` event—so `attackersDeclared`,
    `blockersDeclared`, `becameBlocked`, `remainedUnblocked`, life loss (CR 119.3), and fully
    prevented damage (`.damage (.prevented _ _ _)`, CR 603.2g) never pass the batch mask.
  - Exact `evalTriggerPred` evaluation of `.sameAs .this` (`src.id == target.id`), exact
    `matchTriggerPlayerFilter` evaluation of `PlayerFilter.any` (`g.stillInGame d`), and
    `resolveTriggerDamageSrc` live-battlefield and departed-LKI identity preservation.
  - Exact `matchAtomicPattern` and `matchDamageAndLifePattern` characterizations under
    `.perPlayerInBatch`:
    - Singleton combat damage (`pkt.combat = true`, `pkt.amount > 0`) from `src` to living player `d`
      produces exactly one trigger payload with `causeController = some d` and `groupPlayer? = some d`
      for ANY positive combat damage amount `amt ≥ 1` (CR 702.115a amount-independence).
    - Zero-amount damage (`amt = 0`, CR 120.8), noncombat damage (`combat = false`, CR 702.115a),
      permanent/planeswalker/battle damage recipients (CR 702.115a), departed players
      (`post.stillInGame d = false`, live-player guard), other damage sources (`dmgSrc.id ≠ src.id`),
      and non-damage events all produce `#[]`.
    - Multiple simultaneous combat-damage packets from `src` to the same living player `d` coalesce
      into one trigger payload for `d` (CR 510.2 / 603.2c), while simultaneous combat-damage packets
      to two distinct living players `d₁ ≠ d₂` produce one trigger payload per player.
    - General batch soundness: every emitted payload belongs to a living player `d` who was dealt
      positive combat damage by `src` in `batch`.
- **CR 702.115a–b / CR 113.6 / CR 508.3a / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d
  (Zone scope, unconditional firing, trigger doubling, and departed-player filtering)**:
  - `ingestTrigger.activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6) and unconditional
    `triggerConditionHolds = true` (CR 603.4).
  - CR 603.2d `extraTriggerCopies` theorems on `GameEvent.damagedPlayer ... true`: non-battlefield
    non-emblem sources receive `0` extra copies; attack-trigger-only doublers (`.attackedWith ..`,
    CR 508.3a) and noncombat-damage-only doublers (`.dealtDamage false true ..`) contribute `0`
    extra copies; combat-damage doublers (`.dealtDamage true false ..`), event-agnostic permanent
    doublers (`evPat? = none`), and active `.gameRule (.extraTrigger source.id extra) d` effects
    add `≥ extra` copies.
  - CR 800.4d `enqueueWaitingTriggers` drops waiting triggers whose controller is no longer in the
    game, and CR 110.1 / 702.26b `battlefield` excludes phased-out permanents.
- **CR 702.115a–b / CR 113.7a / CR 115.10a / CR 400.7 / CR 406.3 / CR 603.3 / CR 616.1 / CR 810.5
  (Stack binding, resolution-time top-of-library evaluation & `execMoveZone` / `moveOneObject` /
  `stepInterpInstr` dispatch)**:
  - `applyTriggerQueueEvent` on `.putOnStack` preserves `triggerCauseController = some d` and
    `triggerCausePlayers = #[]` on the created stack object.
  - `buildUnifiedInterpCtx` binds `(.damagedPlayer, d)` into `ctx.triggerPlayers` so
    `EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer) = #[d]`, reading only
    the stack object's recorded `triggerCauseController` independently of the source object after
    the ability is on the stack (CR 113.7a / 400.7 / 702.26b).
  - Exact `EvalExpr.evalObjects` and `resolveLiveObjects` evaluation of
    `.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)`:
    - Empty library (`pl.library = #[]`) or missing player yields `#[]` (CR 702.115a).
    - Non-empty library (`pl.library = rest.push topId`, `g.findObject? topId = some topObj`)
      yields exact singleton `#[.live topObj]` / `#[topObj]`—specifically the resolution-time top
      card (`pl.library.back?`), fixed at 1 card independent of damage amount, reading strictly from
      `d`'s own library (CR 810.5 per-head isolation in Two-Headed Giant).
  - Exact `execMoveZone`, `moveOneObject`, and `stepInterpInstr` reductions on
    `ingestTrigger.effect.body`:
    - Empty library → exact `(g, #[])` / `(g, { ctx, queue, pc, stack }, false)` with ZERO events
      and ZERO state changes (CR 702.115a).
    - Non-empty library → exact batched `moveOneObject ... topObj .exile .exile {} (interpCause g ctx)`
      invoking `g.move topObj.id .exile none (verb := some .exile) (extraEntersWith := #[]) (faceDown? := none) (cause := some (interpCause g ctx))`
      (face up by default per CR 406.3, attributing `cause` to `ctx.controller`).
- **CR 702.115a–b / CR 108.4 / CR 400.7 / CR 406.3 / CR 704.5b / CR 810.5
  (Zone-move exile reducer, top-card pop, per-player library isolation, cumulative multi-instance
  folding & CR 704.5b empty-library non-loss)**:
  - `materializeMovedObject` for `toZone = .exile`, `after.faceDown = false`, `entersWith = #[]`
    creates a fresh face-up controllerless exiled object (`id = newId` per CR 400.7, `zone = .exile`,
    `status.faceDown = false` per CR 406.3, `controller = none` per CR 108.4, `owner = after.owner`).
  - `stripFromZoneList`, `insertIntoZoneList`, `applyZoneMovedEvent`, and `applyChange` on
    `GameEvent.moved ... (.library d) .exile` pop ONLY `topObj.id` from `d.library` (preserving the
    exact bottom-to-top order of `rest`), leave EVERY OTHER player's seat and library completely
    unchanged (CR 810.5 2HG teammate library isolation), leave `d`'s `life`, `poison`, `hand`,
    `graveyard`, `lost`, `leftTheGame`, and `teammate` unchanged, and place the fresh face-up exiled
    object into `g'.objects` (even when Layer-2 control effects exist in `g.activeEffects`).
  - Folding `k` sequential Ingest resolutions (CR 702.115b) pops the top `k` cards in top-to-bottom
    order while preserving the remaining bottom prefix and all other players' libraries.
  - `drewFromEmpty` is strictly preserved across pushing `GameEvent.moved ... (.library d) .exile`,
    and `sbaApplyPlayerLosses` leaves `(g, false)` unchanged even when `pl.library = #[]` (CR 704.5b).
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdIng : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdIng : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqEffectIdIng : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

namespace Game

/-! ### 5. CR 702.115a / CR 120.8 / CR 508.3a / CR 510.2 / CR 603.2 / CR 603.2c / CR 603.2g / CR 603.10 — Disjunct Flattening, Batch Mask & Combat-Damage Trigger Matching -/

/-- CR 702.115a: Flattening `ingestTrigger`'s pattern produces the single unconditional atomic
pattern `.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)` with no outer
`whenCond`s. -/
theorem ingestTrigger_flattenDisjuncts :
    KeywordAbility.ingestTrigger.pattern.flattenDisjuncts =
      #[(.damageDealt (.sameAs .this) (.player .any) (combatOnly := true), #[])] := rfl

/-- CR 702.115a: `flattenOr` leaves `ingestTrigger`'s atomic combat-damage pattern as a singleton
array. -/
theorem ingestTrigger_flattenOr :
    KeywordAbility.ingestTrigger.pattern.flattenOr =
      #[.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)] := rfl

/-- CR 702.115a / CR 603.10 / CR 508.3a: Ingest's combat-damage trigger pattern is neither a
look-back trigger (`usesLookBack = false`, CR 603.10) nor an attack trigger
(`isAttackTrigger = false`, CR 508.3a). -/
theorem ingest_pattern_flags :
    (TriggerPattern.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)).usesLookBack = false ∧
    (TriggerPattern.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)).isAttackTrigger = false :=
  ⟨rfl, rfl⟩

/-- CR 702.115a / CR 603.2: `patternCouldMatchMask` tests `m.hasDamage` for Ingest's
combat-damage-to-a-player trigger pattern. -/
theorem patternCouldMatchMask_ingest (m : BatchEventMask) :
    patternCouldMatchMask m
      (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)) = m.hasDamage := rfl

/-- CR 702.115a / CR 603.2: A singleton `GameEvent.damagedPlayer` batch activates
`BatchEventMask.hasDamage` (matching Ingest's pattern), while leaving `hasAttack`, `hasBlock`,
`hasBecameBlocked`, `hasRemainedUnblocked`, `hasLifeLoss`, `hasCast`, `hasZoneEnter`, and
`hasZoneLeave` all `false`. -/
theorem batchEventMask_ofBatch_damagedPlayer_ing (turn : Nat) (srcEo : EventObject)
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

/-- CR 508.1m / CR 508.3a / CR 702.115a: Declaring attackers (`attackersDeclared`) does not set
`hasDamage`, so `patternCouldMatchMask` rejects Ingest at attacker declaration time. -/
theorem batchEventMask_ofBatch_attackersDeclared_no_ingest (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.attackersDeclared p decls)) cause] hcl
    m.hasDamage = false ∧
    patternCouldMatchMask m
      (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1g–h / CR 702.115a: Declaring blockers (`blockersDeclared`), becoming blocked
(`becameBlocked`), and remaining unblocked (`remainedUnblocked`) do not set `hasDamage`, so
`patternCouldMatchMask` rejects Ingest before combat damage is dealt. -/
theorem batchEventMask_ofBatch_declareBlockers_no_ingest (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (eo : EventObject) (blks : Array ObjectId)
    (cause : Option EventCause) (hcl : Bool) :
    (BatchEventMask.ofBatch #[GameEvent.blockersDeclared turn p decls cause] hcl).hasDamage = false ∧
    (BatchEventMask.ofBatch #[GameEvent.becameBlocked turn eo blks cause] hcl).hasDamage = false ∧
    (BatchEventMask.ofBatch #[GameEvent.remainedUnblocked turn eo cause] hcl).hasDamage = false :=
  ⟨rfl, rfl, rfl⟩

/-- CR 119.3 / CR 120.3 / CR 702.115a: Non-damage life loss (`LifeEvent.lost`) does not set
`hasDamage`, so `patternCouldMatchMask` rejects Ingest on loss of life. -/
theorem batchEventMask_ofBatch_lifeLost_no_ingest (turn : Nat) (p : PlayerId)
    (amt : Nat) (isCombat isDmg : Bool) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.life (.lost p amt isCombat isDmg)) cause] hcl
    m.hasDamage = false ∧
    patternCouldMatchMask m
      (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)) = false :=
  ⟨rfl, rfl⟩

/-- CR 603.2g / CR 702.115a: Prevented damage (`DamageEvent.prevented`) does not set
`hasDamage`, so `patternCouldMatchMask` rejects Ingest when combat damage is fully prevented. -/
theorem batchEventMask_ofBatch_damagePrevented_no_ingest (turn : Nat) (srcEo : EventObject)
    (rec : DamageRecipient) (amt : Nat) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.damage (.prevented srcEo rec amt)) cause] hcl
    m.hasDamage = false ∧
    patternCouldMatchMask m
      (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)) = false :=
  ⟨rfl, rfl⟩

/-- CR 702.115a / CR 603.2: Across ANY batch of events,
`(BatchEventMask.ofBatch batch hcl).hasDamage = true` (equivalently
`patternCouldMatchMask ... ingestTrigger.pattern = true`) if and only if `batch` contains at least
one `.rules (.damage (.dealt pkts))` event. -/
theorem batchEventMask_ofBatch_hasDamage_iff_ing (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasDamage = true ↔
      ∃ e ∈ batch, ∃ pkts, e.change = .rules (.damage (.dealt pkts)) :=
  TriggerCombatShared.batchEventMask_ofBatch_hasDamage_iff batch hcl

private theorem array_singleton_contains_objId_ing (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
  exact eq_comm

/-- CR 702.115a: Evaluating Ingest's damage-source predicate `.sameAs .this` in `evalTriggerPred`
checks `src.id == target.id` for both `matchCtx? = none` and `matchCtx? = some mc`. -/
theorem evalTriggerPred_ingest_sameAs_this (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_ing src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_ing src.id target.id

/-- CR 702.115a: Evaluating Ingest's recipient player filter `PlayerFilter.any` in
`matchTriggerPlayerFilter` checks `g.stillInGame d` (live-player guard, `allowLost = false`)
for both `matchCtx? = none` and `matchCtx? = some mc`. -/
theorem matchTriggerPlayerFilter_ingest_any (g : Game) (src : GameObject) (srcCtrl : PlayerId)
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

/-- CR 702.115a: When `eo.id = some src.id`, `post.findObject? src.id = some src`, and
`src.isOnBattlefield = true`, `resolveTriggerDamageSrc pre post eo` resolves directly to `src`. -/
theorem resolveTriggerDamageSrc_live_on_battlefield_ing (pre : GameSnapshot) (post : Game)
    (eo : EventObject) (src : GameObject) (heo : eo.id = some src.id)
    (hfind : post.findObject? src.id = some src) (hbf : src.isOnBattlefield = true) :
    resolveTriggerDamageSrc pre post eo = src := by
  have hph : src.status.phasedOut = false := by
    unfold GameObject.isOnBattlefield at hbf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbf
    exact hbf.2
  unfold resolveTriggerDamageSrc
  simp [heo, hfind, hbf, hph, Option.filter]

/-- CR 702.115a / CR 113.7a: When `eo` is a full event snapshot with `eo.id = some sid` and `sid`
is no longer present in `post`, `resolveTriggerDamageSrc pre post eo` falls back to
`damageSourceObjectFromLki eo` whose `.id = sid`. -/
theorem resolveTriggerDamageSrc_departed_lki_id_ing (pre : GameSnapshot) (post : Game)
    (eo : EventObject) (sid : ObjectId) (heo : eo.id = some sid)
    (hfull : isFullEventSnapshot eo = true) (hnone : post.findObject? sid = none) :
    (resolveTriggerDamageSrc pre post eo).id = sid := by
  unfold resolveTriggerDamageSrc
  simp [heo, hnone, hfull, damageSourceObjectFromLki, lkiEventObjectAsGameObject]

/-- CR 702.115a / CR 510.2 / CR 603.2c: `matchAtomicPattern` on `ingestTrigger` delegates directly
to `matchDamageAndLifePattern` with `.perPlayerInBatch` grouping (without applying an extra outer
`applyBatchGrouping` pass). -/
theorem matchAtomicPattern_ingest_eq_matchDamageAndLifePattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl
        KeywordAbility.ingestTrigger KeywordAbility.ingestTrigger.pattern
        controlLostList matchCtx? =
      matchDamageAndLifePattern pre post batch src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        .unlimited matchCtx? := rfl

private theorem forIn_list_foldl_id_ing {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

private theorem forIn_array_foldl_id_ing {α β : Type} (xs : Array α) (init : β) (f : β → α → β) :
    (forIn xs init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (xs.foldl f init) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact forIn_list_foldl_id_ing xs.toList init f

private abbrev IngMatchedRow := Nat × GameObject × Option GameObject × Option PlayerId × DamagePacket

private def ingestPktStep (pre : GameSnapshot) (post : Game) (src : GameObject) (eIdx : Nat)
    (matched : Array IngMatchedRow) (pkt : DamagePacket) : Array IngMatchedRow :=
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

private def ingestEventStep (pre : GameSnapshot) (post : Game) (src : GameObject) (eIdx : Nat)
    (matched : Array IngMatchedRow) (e : GameEvent) : Array IngMatchedRow :=
  match e.change with
  | .rules (.damage (.dealt pkts)) => pkts.foldl (ingestPktStep pre post src eIdx) matched
  | _ => matched

private def ingestCollectMatches (pre : GameSnapshot) (post : Game) (batch : Array GameEvent)
    (src : GameObject) : Array IngMatchedRow :=
  (List.range' 0 batch.size 1).foldl (fun matched i =>
    match batch[i]? with
    | some e => ingestEventStep pre post src i matched e
    | none => matched) #[]

private def ingestGroupStep (matched : Array IngMatchedRow)
    (st : Array PlayerId × Array TriggerMatchPayload) (row : IngMatchedRow) :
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

private def ingestGroupPerPlayer (matched : Array IngMatchedRow) : Array TriggerMatchPayload :=
  if matched.isEmpty then #[]
  else (matched.foldl (ingestGroupStep matched) (#[], #[])).2

private theorem matchDamageAndLifePattern_ingest_eq_spec (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) :
    matchDamageAndLifePattern pre post batch src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? =
      ingestGroupPerPlayer (ingestCollectMatches pre post batch src) := by
  have hpredEq : ∀ (dmgSrc : GameObject),
      post.evalTriggerPred src srcCtrl dmgSrc (.sameAs .this) none matchCtx? =
        (src.id == dmgSrc.id) := fun dmgSrc =>
    evalTriggerPred_ingest_sameAs_this post src srcCtrl dmgSrc none matchCtx?
  have hpfEq : ∀ (d : PlayerId),
      (post.stillInGame d && post.matchTriggerPlayerFilter src srcCtrl .any d none matchCtx?) =
        post.stillInGame d := fun d => by
    rw [matchTriggerPlayerFilter_ingest_any post src srcCtrl d none matchCtx?]
    exact Bool.and_self _
  have hpktBody : ∀ (eIdx : Nat) (pkts : Array DamagePacket) (acc : Array IngMatchedRow),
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
        pure (pkts.foldl (ingestPktStep pre post src eIdx) acc) := by
    intro eIdx pkts acc
    rw [← forIn_array_foldl_id_ing pkts acc (ingestPktStep pre post src eIdx)]
    congr 1
    funext pkt matched
    simp only [Option.all_none, Bool.and_true, Bool.not_true, Bool.false_or, Bool.not_false,
      hpredEq]
    unfold ingestPktStep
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
      (forIn (m := Id) (List.range' 0 batch.size 1) (#[] : Array IngMatchedRow) fun eIdx matched =>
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
        pure (ingestCollectMatches pre post batch src) := by
    unfold ingestCollectMatches
    rw [← forIn_list_foldl_id_ing]
    congr 1
    funext eIdx matched
    cases hbe : batch[eIdx]? with
    | none => rfl
    | some e =>
      dsimp only [ingestEventStep]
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
  have hnoRo : ∀ row ∈ ingestCollectMatches pre post batch src, row.2.2.1 = none := by
    have hpkt : ∀ eIdx (pkts : Array DamagePacket) (acc : Array IngMatchedRow),
        (∀ r ∈ acc, r.2.2.1 = none) →
        ∀ r ∈ pkts.foldl (ingestPktStep pre post src eIdx) acc, r.2.2.1 = none := by
      intro eIdx pkts acc hacc
      rw [← Array.foldl_toList]
      induction pkts.toList generalizing acc with
      | nil => exact hacc
      | cons pkt rest ih =>
        apply ih
        intro r hr
        unfold ingestPktStep at hr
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
    unfold ingestCollectMatches
    suffices ∀ (idxs : List Nat) (acc : Array IngMatchedRow),
        (∀ r ∈ acc, r.2.2.1 = none) →
        ∀ r ∈ idxs.foldl (fun matched i =>
          match batch[i]? with
          | some e => ingestEventStep pre post src i matched e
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
        unfold ingestEventStep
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
  have hgroup : ∀ (matched : Array IngMatchedRow),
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
        pure (let r := matched.foldl (ingestGroupStep matched) (#[], #[]); (r.1, #[], r.2)) := by
    intro matched hmr
    rw [← Array.forIn_toList, ← Array.foldl_toList]
    suffices ∀ (xs : List IngMatchedRow) (st2 : Array PlayerId × Array TriggerMatchPayload),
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
          pure (let r := xs.foldl (ingestGroupStep matched) st2; (r.1, #[], r.2)) by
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
          pure (ForInStep.yield (let r := ingestGroupStep matched st2 row; (r.1, #[], r.2))) := by
        unfold ingestGroupStep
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
      exact ih (ingestGroupStep matched st2 row) hrest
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
  unfold ingestGroupPerPlayer
  cases hemp : (ingestCollectMatches pre post batch src).isEmpty with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hbind _ _ _ (hgroup _ hnoRo)

private theorem ingestCollectMatches_singleton_damagedPlayer (pre : GameSnapshot) (post : Game)
    (src : GameObject) (turn : Nat) (eo : EventObject) (d : PlayerId) (amt : Nat)
    (combat : Bool) (cause : EventCause) :
    ingestCollectMatches pre post #[GameEvent.damagedPlayer turn eo d amt combat cause] src =
      let dmgSrc := resolveTriggerDamageSrc pre post eo
      if amt > 0 && combat && (src.id == dmgSrc.id) && post.stillInGame d then
        #[(0, dmgSrc, none, some d,
          { source := eo, recipient := .player d, amount := amt, combat := combat })]
      else #[] := by
  unfold ingestCollectMatches ingestEventStep ingestPktStep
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

/-- CR 702.115a / CR 603.2: When `src` deals ANY positive amount (`amt > 0`) of combat damage
(`combat = true`) to a living player `d` (`post.stillInGame d = true`), `matchDamageAndLifePattern`
for Ingest produces exactly one trigger payload with `causeController = some d` and
`groupPlayer? = some d` (completely independent of how large `amt` is). -/
theorem matchDamageAndLifePattern_ingest_singleton_combat_hit (pre : GameSnapshot) (post : Game)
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
  rw [matchDamageAndLifePattern_ingest_eq_spec, ingestCollectMatches_singleton_damagedPlayer]
  have hcond : (decide (amt > 0) && true &&
      (src.id == (resolveTriggerDamageSrc pre post eo).id) && post.stillInGame d) = true := by
    simp [hamt, hsrc, hlive]
  dsimp only
  rw [hcond]
  simp only [↓reduceIte]
  unfold ingestGroupPerPlayer
  have hemp : (#[(0, resolveTriggerDamageSrc pre post eo, (none : Option GameObject), some d,
      ({ source := eo, recipient := .player d, amount := amt, combat := true } : DamagePacket))]).isEmpty = false := rfl
  rw [hemp]
  simp only [Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil]
  unfold ingestGroupStep
  simp

/-- CR 120.8 / CR 702.115a: Zero-amount combat damage (`amt = 0`) does NOT trigger Ingest. -/
theorem matchDamageAndLifePattern_ingest_zero_damage_empty (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject) (d : PlayerId)
    (cause : EventCause) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) :
    matchDamageAndLifePattern pre post #[GameEvent.damagedPlayer turn eo d 0 true cause]
        src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  rw [matchDamageAndLifePattern_ingest_eq_spec, ingestCollectMatches_singleton_damagedPlayer]
  rfl

/-- CR 702.115a: Noncombat damage (`combat = false`) dealt by `src` to a player does NOT trigger
Ingest. -/
theorem matchDamageAndLifePattern_ingest_noncombat_empty (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject) (d : PlayerId)
    (amt : Nat) (cause : EventCause) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) :
    matchDamageAndLifePattern pre post #[GameEvent.damagedPlayer turn eo d amt false cause]
        src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  rw [matchDamageAndLifePattern_ingest_eq_spec, ingestCollectMatches_singleton_damagedPlayer]
  simp [ingestGroupPerPlayer]

/-- CR 702.115a: Under the live-player filter (`allowLost = false`), combat damage to a player no
longer in the game (`post.stillInGame d = false`) does NOT trigger Ingest. -/
theorem matchDamageAndLifePattern_ingest_departed_player_empty (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject) (d : PlayerId)
    (amt : Nat) (cause : EventCause) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx)
    (hdep : post.stillInGame d = false) :
    matchDamageAndLifePattern pre post #[GameEvent.damagedPlayer turn eo d amt true cause]
        src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  rw [matchDamageAndLifePattern_ingest_eq_spec, ingestCollectMatches_singleton_damagedPlayer]
  simp [hdep, ingestGroupPerPlayer]

/-- CR 702.115a: Combat damage dealt to a player by a DIFFERENT creature
(`(resolveTriggerDamageSrc pre post eo).id ≠ src.id`) does NOT trigger `src`'s Ingest. -/
theorem matchDamageAndLifePattern_ingest_other_source_empty (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject) (d : PlayerId)
    (amt : Nat) (cause : EventCause) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx)
    (hne : (resolveTriggerDamageSrc pre post eo).id ≠ src.id) :
    matchDamageAndLifePattern pre post #[GameEvent.damagedPlayer turn eo d amt true cause]
        src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  rw [matchDamageAndLifePattern_ingest_eq_spec, ingestCollectMatches_singleton_damagedPlayer]
  have hbeq : (src.id == (resolveTriggerDamageSrc pre post eo).id) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact hne (beq_iff_eq.mp h).symm
  simp [hbeq, ingestGroupPerPlayer]

/-- CR 702.115a: Combat damage dealt to a non-player recipient (creature, planeswalker, or battle:
`DamageRecipient.permanent eoRec` or `DamageRecipient.battle eoRec`) does NOT trigger Ingest. -/
theorem matchDamageAndLifePattern_ingest_nonplayer_recipient_empty (pre : GameSnapshot)
    (post : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (pkt : DamagePacket) (cause : EventCause) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx)
    (hnonPl : ∀ d, pkt.recipient ≠ .player d) :
    matchDamageAndLifePattern pre post
        #[GameEvent.rules turn (.damage (.dealt #[pkt])) cause]
        src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  rw [matchDamageAndLifePattern_ingest_eq_spec]
  have hcoll : ingestCollectMatches pre post
      #[GameEvent.rules turn (.damage (.dealt #[pkt])) cause] src = #[] := by
    unfold ingestCollectMatches ingestEventStep ingestPktStep
    have hrange : List.range' 0 (#[GameEvent.rules turn (.damage (.dealt #[pkt])) cause]).size 1 = [0] := rfl
    rw [hrange]
    simp only [List.foldl_cons, List.foldl_nil]
    have hget : (#[GameEvent.rules turn (.damage (.dealt #[pkt])) cause] : Array GameEvent)[0]? =
        some (GameEvent.rules turn (.damage (.dealt #[pkt])) cause) := rfl
    rw [hget]
    simp only [GameEvent.change]
    rw [← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil]
    cases hrec : pkt.recipient with
    | player d => exact absurd hrec (hnonPl d)
    | permanent eo => simp
    | battle eo => simp
  rw [hcoll]
  rfl

/-- CR 702.115a: Any singleton batch whose event is NOT a `.rules (.damage (.dealt _))` event
(such as `attackersDeclared`, `blockersDeclared`, `becameBlocked`, `remainedUnblocked`,
`LifeEvent.lost`, or `DamageEvent.prevented`) produces `#[]` for Ingest. -/
theorem matchDamageAndLifePattern_ingest_non_damage_empty (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (e : GameEvent) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx)
    (hnd : ∀ pkts, e.change ≠ .rules (.damage (.dealt pkts))) :
    matchDamageAndLifePattern pre post #[e] src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  rw [matchDamageAndLifePattern_ingest_eq_spec]
  have hcoll : ingestCollectMatches pre post #[e] src = #[] := by
    unfold ingestCollectMatches ingestEventStep
    have hrange : List.range' 0 (#[e]).size 1 = [0] := rfl
    rw [hrange]
    simp only [List.foldl_cons, List.foldl_nil]
    have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
    rw [hget]
    dsimp only
    cases hch : e.change with
    | engine _ => rfl
    | rules r =>
      cases r with
      | damage d =>
        cases d with
        | dealt pkts => exact absurd hch (hnd pkts)
        | _ => rfl
      | _ => rfl
  rw [hcoll]
  rfl

/-- CR 510.2 / CR 603.2c / CR 702.115a: Multiple simultaneous combat-damage packets from `src` to the
SAME living player `d` in one batch coalesce under `.perPlayerInBatch` into a single trigger
payload for `d` with `causeController = some d` and `groupPlayer? = some d`. -/
theorem matchDamageAndLifePattern_ingest_same_player_coalesces (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo1 eo2 : EventObject) (d : PlayerId)
    (amt1 amt2 : Nat) (cause : EventCause) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx)
    (hamt1 : amt1 > 0) (hamt2 : amt2 > 0)
    (hsrc1 : (resolveTriggerDamageSrc pre post eo1).id = src.id)
    (hsrc2 : (resolveTriggerDamageSrc pre post eo2).id = src.id)
    (hlive : post.stillInGame d = true) :
    let pkt1 : DamagePacket := { source := eo1, recipient := .player d, amount := amt1, combat := true }
    let pkt2 : DamagePacket := { source := eo2, recipient := .player d, amount := amt2, combat := true }
    let hits := matchDamageAndLifePattern pre post
      #[GameEvent.rules turn (.damage (.dealt #[pkt1, pkt2])) cause]
      src srcCtrl .perPlayerInBatch
      (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
      limit matchCtx?
    hits.size = 1 ∧
    hits[0]?.map (·.causeController) = some (some d) ∧
    hits[0]?.map (·.groupPlayer?) = some (some d) := by
  intro pkt1 pkt2 hits
  have hspec : hits = ingestGroupPerPlayer (ingestCollectMatches pre post
      #[GameEvent.rules turn (.damage (.dealt #[pkt1, pkt2])) cause] src) :=
    matchDamageAndLifePattern_ingest_eq_spec pre post _ src srcCtrl limit matchCtx?
  have hcoll : ingestCollectMatches pre post
      #[GameEvent.rules turn (.damage (.dealt #[pkt1, pkt2])) cause] src =
      #[(0, resolveTriggerDamageSrc pre post eo1, none, some d, pkt1),
        (0, resolveTriggerDamageSrc pre post eo2, none, some d, pkt2)] := by
    unfold ingestCollectMatches ingestEventStep ingestPktStep
    have hrange : List.range' 0 (#[GameEvent.rules turn (.damage (.dealt #[pkt1, pkt2])) cause]).size 1 = [0] := rfl
    rw [hrange]
    simp only [List.foldl_cons, List.foldl_nil]
    have hget : (#[GameEvent.rules turn (.damage (.dealt #[pkt1, pkt2])) cause] : Array GameEvent)[0]? =
        some (GameEvent.rules turn (.damage (.dealt #[pkt1, pkt2])) cause) := rfl
    rw [hget]
    simp only [GameEvent.change]
    rw [← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil]
    simp [pkt1, pkt2, hamt1, hamt2, hsrc1, hsrc2, hlive]
  rw [hspec, hcoll]
  unfold ingestGroupPerPlayer
  have hemp : (#[(0, resolveTriggerDamageSrc pre post eo1, (none : Option GameObject), some d, pkt1),
      (0, resolveTriggerDamageSrc pre post eo2, none, some d, pkt2)]).isEmpty = false := rfl
  rw [hemp]
  simp only [Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil]
  unfold ingestGroupStep
  simp

/-- CR 510.2 / CR 603.2c / CR 702.115a: Simultaneous combat-damage packets from `src` to two
DISTINCT living players `d1 ≠ d2` in one batch produce two separate trigger payloads—one for `d1`
and one for `d2`—each carrying its own `causeController` and `groupPlayer?`. -/
theorem matchDamageAndLifePattern_ingest_distinct_players (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo1 eo2 : EventObject)
    (d1 d2 : PlayerId) (amt1 amt2 : Nat) (cause : EventCause) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx)
    (hne : d1 ≠ d2)
    (hamt1 : amt1 > 0) (hamt2 : amt2 > 0)
    (hsrc1 : (resolveTriggerDamageSrc pre post eo1).id = src.id)
    (hsrc2 : (resolveTriggerDamageSrc pre post eo2).id = src.id)
    (hlive1 : post.stillInGame d1 = true) (hlive2 : post.stillInGame d2 = true) :
    let pkt1 : DamagePacket := { source := eo1, recipient := .player d1, amount := amt1, combat := true }
    let pkt2 : DamagePacket := { source := eo2, recipient := .player d2, amount := amt2, combat := true }
    let hits := matchDamageAndLifePattern pre post
      #[GameEvent.rules turn (.damage (.dealt #[pkt1, pkt2])) cause]
      src srcCtrl .perPlayerInBatch
      (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
      limit matchCtx?
    hits.size = 2 ∧
    hits[0]?.map (·.causeController) = some (some d1) ∧
    hits[0]?.map (·.groupPlayer?) = some (some d1) ∧
    hits[1]?.map (·.causeController) = some (some d2) ∧
    hits[1]?.map (·.groupPlayer?) = some (some d2) := by
  intro pkt1 pkt2 hits
  have hspec : hits = ingestGroupPerPlayer (ingestCollectMatches pre post
      #[GameEvent.rules turn (.damage (.dealt #[pkt1, pkt2])) cause] src) :=
    matchDamageAndLifePattern_ingest_eq_spec pre post _ src srcCtrl limit matchCtx?
  have hcoll : ingestCollectMatches pre post
      #[GameEvent.rules turn (.damage (.dealt #[pkt1, pkt2])) cause] src =
      #[(0, resolveTriggerDamageSrc pre post eo1, none, some d1, pkt1),
        (0, resolveTriggerDamageSrc pre post eo2, none, some d2, pkt2)] := by
    unfold ingestCollectMatches ingestEventStep ingestPktStep
    have hrange : List.range' 0 (#[GameEvent.rules turn (.damage (.dealt #[pkt1, pkt2])) cause]).size 1 = [0] := rfl
    rw [hrange]
    simp only [List.foldl_cons, List.foldl_nil]
    have hget : (#[GameEvent.rules turn (.damage (.dealt #[pkt1, pkt2])) cause] : Array GameEvent)[0]? =
        some (GameEvent.rules turn (.damage (.dealt #[pkt1, pkt2])) cause) := rfl
    rw [hget]
    simp only [GameEvent.change]
    rw [← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil]
    simp [pkt1, pkt2, hamt1, hamt2, hsrc1, hsrc2, hlive1, hlive2]
  rw [hspec, hcoll]
  unfold ingestGroupPerPlayer
  have hemp : (#[(0, resolveTriggerDamageSrc pre post eo1, (none : Option GameObject), some d1, pkt1),
      (0, resolveTriggerDamageSrc pre post eo2, none, some d2, pkt2)]).isEmpty = false := rfl
  rw [hemp]
  simp only [Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil]
  unfold ingestGroupStep
  have hbeq12 : (some d1 == some d2) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact hne (Option.some.inj (beq_iff_eq.mp h))
  have hbeq21 : (some d2 == some d1) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact hne (Option.some.inj (beq_iff_eq.mp h)).symm
  simp [Ne.symm hne, hbeq12, hbeq21]

private theorem mem_ingestPktStep_sound (pre : GameSnapshot) (post : Game) (src : GameObject)
    (eIdx : Nat) (pkts : Array DamagePacket) (init : Array IngMatchedRow)
    (row : IngMatchedRow)
    (hmem : row ∈ pkts.foldl (ingestPktStep pre post src eIdx) init) :
    row ∈ init ∨
      ∃ pkt ∈ pkts,
        pkt.amount > 0 ∧ pkt.combat = true ∧
        (resolveTriggerDamageSrc pre post pkt.source).id = src.id ∧
        ∃ d, pkt.recipient = .player d ∧ post.stillInGame d = true ∧
          row = (eIdx, resolveTriggerDamageSrc pre post pkt.source, none, some d, pkt) := by
  rw [← Array.foldl_toList] at hmem
  suffices ∀ (xs : List DamagePacket) (acc : Array IngMatchedRow),
      row ∈ xs.foldl (ingestPktStep pre post src eIdx) acc →
        row ∈ acc ∨
          ∃ pkt ∈ xs,
            pkt.amount > 0 ∧ pkt.combat = true ∧
            (resolveTriggerDamageSrc pre post pkt.source).id = src.id ∧
            ∃ d, pkt.recipient = .player d ∧ post.stillInGame d = true ∧
              row = (eIdx, resolveTriggerDamageSrc pre post pkt.source, none, some d, pkt) by
    rcases this pkts.toList init hmem with h0 | ⟨pkt, hpkt, rest⟩
    · exact Or.inl h0
    · exact Or.inr ⟨pkt, Array.mem_toList_iff.mp hpkt, rest⟩
  intro xs
  induction xs with
  | nil => intro acc h; exact Or.inl h
  | cons pkt rest ih =>
    intro acc h
    simp only [List.foldl_cons] at h
    rcases ih _ h with hstep | ⟨p', hp', hrest⟩
    · unfold ingestPktStep at hstep
      by_cases h1 : (decide (pkt.amount > 0) && pkt.combat) = true
      · simp only [h1, ↓reduceIte] at hstep
        by_cases h2 : (src.id == (resolveTriggerDamageSrc pre post pkt.source).id) = true
        · simp only [h2, ↓reduceIte] at hstep
          cases hrec : pkt.recipient with
          | player d =>
            rw [hrec] at hstep
            dsimp only at hstep
            by_cases hlive : post.stillInGame d = true
            · simp only [hlive, ↓reduceIte] at hstep
              rcases Array.mem_push.mp hstep with hacc | rfl
              · exact Or.inl hacc
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                exact Or.inr ⟨pkt, List.mem_cons_self, h1.1, h1.2, (beq_iff_eq.mp h2).symm,
                  d, hrec, hlive, rfl⟩
            · simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hstep
              exact Or.inl hstep
          | permanent eo => rw [hrec] at hstep; exact Or.inl hstep
          | battle eo => rw [hrec] at hstep; exact Or.inl hstep
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hstep
          exact Or.inl hstep
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hstep
        exact Or.inl hstep
    · exact Or.inr ⟨p', List.mem_cons_of_mem pkt hp', hrest⟩

private theorem mem_ingestCollectMatches_sound (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (src : GameObject) (row : IngMatchedRow)
    (hmem : row ∈ ingestCollectMatches pre post batch src) :
    ∃ e ∈ batch, ∃ pkts, e.change = .rules (.damage (.dealt pkts)) ∧
      ∃ pkt ∈ pkts,
        pkt.amount > 0 ∧ pkt.combat = true ∧
        (resolveTriggerDamageSrc pre post pkt.source).id = src.id ∧
        ∃ d, pkt.recipient = .player d ∧ post.stillInGame d = true ∧
          row.2.2.2.1 = some d := by
  unfold ingestCollectMatches at hmem
  suffices ∀ (idxs : List Nat) (acc : Array IngMatchedRow),
      row ∈ idxs.foldl (fun matched i =>
        match batch[i]? with
        | some e => ingestEventStep pre post src i matched e
        | none => matched) acc →
        row ∈ acc ∨
          ∃ e ∈ batch, ∃ pkts, e.change = .rules (.damage (.dealt pkts)) ∧
            ∃ pkt ∈ pkts,
              pkt.amount > 0 ∧ pkt.combat = true ∧
              (resolveTriggerDamageSrc pre post pkt.source).id = src.id ∧
              ∃ d, pkt.recipient = .player d ∧ post.stillInGame d = true ∧
                row.2.2.2.1 = some d by
    rcases this (List.range' 0 batch.size 1) #[] hmem with h0 | h1
    · simp at h0
    · exact h1
  intro idxs
  induction idxs with
  | nil => intro acc h; exact Or.inl h
  | cons i rest ih =>
    intro acc h
    simp only [List.foldl_cons] at h
    rcases ih _ h with hstep | hfound
    · cases hbe : batch[i]? with
      | none => rw [hbe] at hstep; exact Or.inl hstep
      | some e =>
        rw [hbe] at hstep
        dsimp only at hstep
        have heMem : e ∈ batch := Array.mem_of_getElem? hbe
        unfold ingestEventStep at hstep
        cases hch : e.change with
        | engine _ => rw [hch] at hstep; exact Or.inl hstep
        | rules r =>
          cases r with
          | damage dg =>
            cases dg with
            | dealt pkts =>
              rw [hch] at hstep
              dsimp only at hstep
              rcases mem_ingestPktStep_sound pre post src i pkts acc row hstep with
                hacc | ⟨pkt, hpkt, hamt, hcmb, hsid, d, hrec, hlive, hrow⟩
              · exact Or.inl hacc
              · refine Or.inr ⟨e, heMem, pkts, hch, pkt, hpkt, hamt, hcmb, hsid, d, hrec, hlive, ?_⟩
                rw [hrow]
            | _ => rw [hch] at hstep; exact Or.inl hstep
          | _ => rw [hch] at hstep; exact Or.inl hstep
    · exact Or.inr hfound

/-- CR 702.115a / CR 120.8 / CR 510.2 / CR 603.2c: Soundness across ANY batch: every
`TriggerMatchPayload` produced by `matchDamageAndLifePattern` for Ingest carries a living player `d`
(`causeController = some d`, `groupPlayer? = some d`, `post.stillInGame d = true`) who was dealt
positive combat damage (`pkt.amount > 0`, `pkt.combat = true`) by `src` in `batch`. -/
theorem matchDamageAndLifePattern_ingest_sound (pre : GameSnapshot) (post : Game)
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
  rw [matchDamageAndLifePattern_ingest_eq_spec] at hmem
  unfold ingestGroupPerPlayer at hmem
  let matched := ingestCollectMatches pre post batch src
  change hit ∈ (if matched.isEmpty then #[] else (matched.foldl (ingestGroupStep matched) (#[], #[])).2) at hmem
  by_cases hemp : matched.isEmpty = true
  · simp [hemp] at hmem
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hmem
    rw [← Array.foldl_toList] at hmem
    suffices ∀ (rows : List IngMatchedRow) (st : Array PlayerId × Array TriggerMatchPayload),
        (∀ r ∈ rows, r ∈ matched) →
        hit ∈ (rows.foldl (ingestGroupStep matched) st).2 →
          hit ∈ st.2 ∨
            ∃ d, hit.causeController = some d ∧ hit.groupPlayer? = some d ∧
              ∃ r ∈ matched, r.2.2.2.1 = some d by
      rcases this matched.toList (#[], #[]) (fun r hr => Array.mem_toList_iff.mp hr) hmem with
        h0 | ⟨d, hcc, hgp, r, hr, hrd⟩
      · simp at h0
      · rcases mem_ingestCollectMatches_sound pre post batch src r hr with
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
      · unfold ingestGroupStep at hstep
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

/-! ### 6. CR 702.115a–b / CR 113.6 / CR 508.3a / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d — Zone Scope, Unconditional Firing, Trigger Doubling & Departed-Player Filtering -/

/-- CR 113.6 / CR 702.115a: `ingestTrigger` is active exclusively on the battlefield. -/
theorem ingestTrigger_activeZones_contains_iff (zk : ZoneKind) :
    KeywordAbility.ingestTrigger.activeZones.contains zk = true ↔ zk = .battlefield := by
  unfold KeywordAbility.ingestTrigger Array.contains
  dsimp only
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases zk <;> decide

/-- CR 603.4 / CR 702.115a: `ingestTrigger` has no intervening-if clause, no outer `whenCond`, and
no optional-once-per-turn cap, so `triggerConditionHolds` is unconditionally `true`. -/
theorem triggerConditionHolds_ingest (g : Game) (controller : PlayerId)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller KeywordAbility.ingestTrigger cause source
      causeController = true := by
  simp [triggerConditionHolds, KeywordAbility.ingestTrigger, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.115a: `extraTriggerCopies` returns `0` for any non-battlefield, non-emblem
source. -/
theorem extraTriggerCopies_nonBattlefield_zero_ing (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hnotSpell : (source.zone == .stack && source.abilityEffect.isNone && source.triggeredAbility.isNone) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 := by
  unfold extraTriggerCopies
  simp [hnotBf, hnotEmb, hnotSpell]

/-- CR 508.3a / CR 603.2d / CR 702.115a: An attack-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount thisCombatOnly)) incEmb)`)
contributes `0` extra trigger copies when the triggering event is combat damage
(`GameEvent.damagedPlayer ... true`)—because Ingest is a combat-damage trigger, NOT an attack
trigger. -/
theorem extraTriggerCopies_ingest_attackDoubler_zero (g : Game) (controller : PlayerId)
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

/-- CR 603.2d / CR 702.115a: A noncombat-damage-only doubler static
(`.trigger (.extraTrigger sc extra (some (.dealtDamage false true minAmt srcPred?)) incEmb)`)
contributes `0` extra trigger copies when the triggering event is combat damage
(`GameEvent.damagedPlayer ... true`). -/
theorem extraTriggerCopies_ingest_noncombatDoubler_zero (g : Game) (controller : PlayerId)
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

/-- CR 603.2d / CR 702.115a: A combat-damage trigger doubler static
(`.trigger (.extraTrigger sc extra (some (.dealtDamage true false minAmt srcPred?)) incEmb)`)
adds at least `extra` extra trigger copies when `source` deals `amt ≥ minAmt` combat damage and
matches `sc` and `srcPred?`. -/
theorem extraTriggerCopies_ingest_combatDoubler_adds (g : Game) (controller : PlayerId)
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

/-- CR 603.2d / CR 702.115a: An event-agnostic permanent trigger doubler static
(`.trigger (.extraTrigger sc extra none incEmb)`) whose scope matches battlefield permanent
`source` adds at least `extra` extra trigger copies for Ingest. -/
theorem extraTriggerCopies_ingest_unfilteredDoubler_adds (g : Game)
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

/-- CR 603.2d / CR 702.115a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies to `g.extraTriggerCopies`
for a battlefield permanent `source`. -/
theorem extraTriggerCopies_ingest_activeEffect_adds (g : Game)
    (controller : PlayerId) (source : GameObject)
    (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥
      extra :=
  TriggerCombatShared.extraTriggerCopies_activeEffect_adds g controller source
    causeEv? matchedPat? eid extra d hsrcBf heff hdur

/-- CR 800.4d / CR 702.115a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when
all candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop_ing (g : Game) (wts : Array WaitingTrigger)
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
theorem mem_battlefield_iff_ing (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 110.1 / CR 702.26b: Phased-out permanents are excluded from `g.battlefield`. -/
theorem not_mem_battlefield_of_phasedOut_ing (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_ing]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

/-! ### 7. CR 702.115a–b / CR 113.7a / CR 115.10a / CR 400.7 / CR 406.3 / CR 603.3 / CR 616.1 / CR 810.5 — Stack Binding, Resolution-Time Top-of-Library Evaluation & Exile Dispatch -/

private theorem mem_putObject_objects_ing (g : Game) (o : GameObject) :
    o ∈ (g.putObject o).objects := by
  unfold Game.putObject
  let g0 : Game :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  change o ∈ (match h : g0.findObjectIdx? o.id with
    | some i =>
      have hi : i < g0.objects.size := g0.findObjectIdx?_lt o.id i h
      ({ g0 with
        objects := g0.objects.set i o hi
        stateIndex := g0.stateIndex.recordReplace (g0.objects[i]'hi) o i } : Game)
    | none =>
      { g0 with
        objects := g0.objects.push o
        stateIndex := g0.stateIndex.recordInsert o g0.objects.size (by
          dsimp only [g0]; split
          · rename_i hc; exact (beq_iff_eq.mp hc).symm
          · exact (StateIndex.rebuildObjects_objCount _ _).symm) }).objects
  split
  · rename_i i h
    have hi : i < g0.objects.size := g0.findObjectIdx?_lt o.id i h
    have hi' : i < (g0.objects.set i o hi).size := by simp [hi]
    have hmem : (g0.objects.set i o hi)[i]'hi' ∈ g0.objects.set i o hi := Array.getElem_mem hi'
    simpa [Array.getElem_set_self] using hmem
  · exact Array.mem_push_self

/-- CR 702.115a / CR 603.3: Putting an Ingest triggered ability onto the stack via
`applyTriggerQueueEvent` with `spec.triggerCauseController = some d` and
`spec.triggerCausePlayers = #[]` places a fresh stack object recording
`triggerCauseController = some d` and `triggerCausePlayers = #[]`. -/
theorem applyTriggerQueueEvent_putOnStack_ingest_causeController (g : Game)
    (stackObj : ObjectId) (source : EventObject) (controller : PlayerId)
    (spec : StackTriggerSpec) (evIdx? : Option Nat) (d : PlayerId)
    (hfresh : g.findObjectIdx? stackObj = none)
    (hcc : spec.triggerCauseController = some d)
    (hcp : spec.triggerCausePlayers = #[]) :
    let g' := g.applyTriggerQueueEvent (.putOnStack stackObj source controller spec) evIdx?
    ∃ obj ∈ g'.objects,
      obj.id = stackObj ∧ obj.zone = .stack ∧
      obj.triggerCauseController = some d ∧ obj.triggerCausePlayers = #[] := by
  intro g'
  dsimp only [g']
  unfold applyTriggerQueueEvent
  simp only [hfresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, mem_putObject_objects_ing g _, rfl, rfl, hcc, hcp⟩

private theorem foldl_damagedPlayer_append_nonDamaged_ing (xs ys : Array (TriggerPlayerRole × PlayerId))
    (hno : ∀ p ∈ xs, p.1 ≠ .damagedPlayer) :
    (xs ++ ys).foldl (fun acc x =>
      if x.1 == .damagedPlayer then EvalExpr.pushUnique acc x.2 else acc) #[] =
      ys.foldl (fun acc x =>
        if x.1 == .damagedPlayer then EvalExpr.pushUnique acc x.2 else acc) #[] := by
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_append, List.foldl_append]
  have hxs : xs.toList.foldl (fun acc x =>
      if x.1 == .damagedPlayer then EvalExpr.pushUnique acc x.2 else acc) #[] = #[] := by
    suffices ∀ (l : List (TriggerPlayerRole × PlayerId)),
        (∀ p ∈ l, p.1 ≠ .damagedPlayer) →
        l.foldl (fun acc x =>
          if x.1 == .damagedPlayer then EvalExpr.pushUnique acc x.2 else acc) #[] = #[] by
      exact this xs.toList (fun p hp => hno p (Array.mem_toList_iff.mp hp))
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro hall
      simp only [List.foldl_cons]
      have hne : p.1 ≠ .damagedPlayer := hall p List.mem_cons_self
      have hbeq : (p.1 == TriggerPlayerRole.damagedPlayer) = false := by
        cases h1 : p.1 <;> first | exact absurd h1 hne | rfl
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q hq => hall q (List.mem_cons_of_mem p hq))
  rw [hxs]

/-- CR 702.115a / CR 113.7a / CR 400.7 / CR 702.26b: When a resolving Ingest triggered ability
stack object `abObj` carries `triggerCausePlayers = #[]` and `triggerCauseController = some d`,
`buildUnifiedInterpCtx` binds `(.damagedPlayer, d)` into `ctx.triggerPlayers` so
`EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer)` evaluates to `#[d]`—
reading only `abObj`'s recorded trigger-player metadata, completely independent of whether the
source creature left the battlefield, phased out, lost abilities, or changed controller after the
ability triggered. -/
theorem evalPlayer_buildUnifiedInterpCtx_ingest_damagedPlayer (g : Game)
    (abObj : GameObject) (d : PlayerId)
    (controller : PlayerId) (srcId? : Option ObjectId) (targets : Array Target)
    (legalSlots : Array (Array Target)) (spec : TargetSpec) (resolvedX : Nat)
    (castFromGraveyard kicked giftPromised : Bool)
    (lastKnownPower lastKnownToughness : Option Int) (effectiveSkipped : Array Nat)
    (hres : g.resolvingAbilityObject? = some abObj)
    (hcp : abObj.triggerCausePlayers = #[])
    (hcc : abObj.triggerCauseController = some d) :
    let ctx := g.buildUnifiedInterpCtx controller srcId? targets legalSlots spec
      resolvedX castFromGraveyard kicked giftPromised lastKnownPower lastKnownToughness
      effectiveSkipped
    EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer) = #[d] := by
  intro ctx
  have htp : (interpEnv g ctx).triggerPlayers = ctx.triggerPlayers := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  unfold EvalExpr.evalPlayer
  rw [EvalExpr.evalPlayerWith_triggerPlayer_damagedPlayer, htp]
  dsimp only [ctx]
  unfold buildUnifiedInterpCtx
  simp only [hres, Option.bind_some, Option.map_some, Option.getD_some, hcp, hcc,
    Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.orElse_some,
    Array.map_singleton]
  have hprefix : ∀ (p1 : Option PlayerId) (x : TriggerPlayerRole × PlayerId),
      x ∈ ((match p1 with
            | some p => #[(TriggerPlayerRole.controllerOfSubject, p)]
            | none => (#[] : Array (TriggerPlayerRole × PlayerId))) ++
        #[(TriggerPlayerRole.actor, d)]) →
        x.1 ≠ .damagedPlayer := by
    intro p1 x hx
    rw [Array.mem_append] at hx
    rcases hx with h1 | h2
    · cases p1 with
      | none => simp at h1
      | some p =>
        have hx' : x = (TriggerPlayerRole.controllerOfSubject, p) := by simpa using h1
        rw [hx']
        intro h; cases h
    · have hx' : x = (TriggerPlayerRole.actor, d) := by simpa using h2
      rw [hx']
      intro h; cases h
  refine (foldl_damagedPlayer_append_nonDamaged_ing _ #[(.damagedPlayer, d)] (hprefix _)).trans ?_
  rw [← Array.foldl_toList]
  simp [EvalExpr.pushUnique]
  rfl

/-- CR 702.115a: `EvalExpr.evalObjects` for Ingest's `.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)`
returns `#[]` when `damagedPlayer` evaluates to `#[d]` and `d`'s library is empty or `d` is absent
from `g` (there is no top card to exile). -/
theorem evalObjects_ingest_topOfLibrary_empty (g : Game) (ctx : InterpCtx) (d : PlayerId)
    (heval : EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer) = #[d])
    (hemp : ∀ pl, g.findPlayer? d = some pl → pl.library = #[]) :
    EvalExpr.evalObjects g (interpEnv g ctx)
        (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) = #[] := by
  have hboard : EvalExpr.boardState g (interpEnv g ctx) = g := by
    simp [EvalExpr.boardState, interpEnv, EvalEnv.ofInterpCtx]
  unfold EvalExpr.evalObjects
  rw [EvalExpr.evalObjectsWith_topOfLibrary_damagedPlayer_one]
  change (EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer)).foldl _ #[] = #[]
  rw [heval, hboard, ← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil]
  cases hpl : g.findPlayer? d with
  | none => rfl
  | some pl =>
    dsimp only
    rw [hemp pl hpl]
    rfl

/-- CR 702.115a / CR 810.5: `EvalExpr.evalObjects` for Ingest's
`.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)` evaluates at resolution time to the exact
singleton `#[.live topObj]` where `topObj` is the top card (`pl.library.back? = some topId`) of
`d`'s own library—fixed at 1 card regardless of combat damage dealt, reading the live resolution-time
top card after any intervening draws/scries/shuffles, and reading strictly from `d`'s library
(leaving every other player's and Two-Headed Giant teammate's library untouched per CR 810.5). -/
theorem evalObjects_ingest_topOfLibrary_singleton (g : Game) (ctx : InterpCtx) (d : PlayerId)
    (pl : Player) (topId : ObjectId) (topObj : GameObject)
    (heval : EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer) = #[d])
    (hpl : g.findPlayer? d = some pl)
    (hback : pl.library.back? = some topId)
    (htop : g.findObject? topId = some topObj) :
    EvalExpr.evalObjects g (interpEnv g ctx)
        (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) = #[.live topObj] := by
  have hboard : EvalExpr.boardState g (interpEnv g ctx) = g := by
    simp [EvalExpr.boardState, interpEnv, EvalEnv.ofInterpCtx]
  unfold EvalExpr.evalObjects
  rw [EvalExpr.evalObjectsWith_topOfLibrary_damagedPlayer_one]
  change (EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer)).foldl _ #[] = _
  rw [heval, hboard, ← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, hpl, hback, htop]
  rfl

/-- CR 702.115a: `resolveLiveObjects` on Ingest's top-of-library expression returns `#[]` when `d`'s
library is empty or `d` is absent. -/
theorem resolveLiveObjects_ingest_topOfLibrary_empty (g : Game) (ctx : InterpCtx) (d : PlayerId)
    (heval : EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer) = #[d])
    (hemp : ∀ pl, g.findPlayer? d = some pl → pl.library = #[]) :
    resolveLiveObjects g (interpEnv g ctx)
        (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) = #[] := by
  unfold resolveLiveObjects
  rw [evalObjects_ingest_topOfLibrary_empty g ctx d heval hemp]
  rfl

/-- CR 702.115a / CR 810.5: `resolveLiveObjects` on Ingest's top-of-library expression returns the
exact singleton `#[topObj]` for `d`'s resolution-time top library card. -/
theorem resolveLiveObjects_ingest_topOfLibrary_singleton (g : Game) (ctx : InterpCtx) (d : PlayerId)
    (pl : Player) (topId : ObjectId) (topObj : GameObject)
    (heval : EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer) = #[d])
    (hpl : g.findPlayer? d = some pl)
    (hback : pl.library.back? = some topId)
    (htop : g.findObject? topId = some topObj) :
    resolveLiveObjects g (interpEnv g ctx)
        (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) = #[topObj] := by
  unfold resolveLiveObjects
  rw [evalObjects_ingest_topOfLibrary_singleton g ctx d pl topId topObj heval hpl hback htop]
  rfl

/-- CR 702.115a: The instruction body of `ingestTrigger` is
`.moveZone (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) .exile .exile {}`. -/
theorem ingestTrigger_body_eq :
    KeywordAbility.ingestTrigger.effect.body =
      .moveZone (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) .exile .exile {} := rfl

/-- CR 702.115a: Executing Ingest's `execMoveZone` when the damaged player `d`'s library is empty
(or `d` is absent) returns `(g, #[])` with ZERO events recorded and ZERO state changes. -/
theorem execMoveZone_ingest_empty_library (g : Game) (ctx : InterpCtx) (d : PlayerId)
    (heval : EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer) = #[d])
    (hemp : ∀ pl, g.findPlayer? d = some pl → pl.library = #[]) :
    execMoveZone g ctx (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) .exile .exile {} =
      (g, #[]) :=
  execMoveZone_topOfLibrary_exile_plain_empty g ctx (.triggerPlayer .damagedPlayer) (.const 1)
    (resolveLiveObjects_ingest_topOfLibrary_empty g ctx d heval hemp)

/-- CR 702.115a / CR 113.7a / CR 115.10a / CR 810.5: Executing Ingest's `execMoveZone` when the
damaged player `d`'s library has top card `topObj` runs a single batched `moveOneObject` moving
`topObj` to `.exile` with verb `.exile`, plain `mods = {}`, and `cause = interpCause g ctx`. -/
theorem execMoveZone_ingest_nonempty_library (g : Game) (ctx : InterpCtx) (d : PlayerId)
    (pl : Player) (topId : ObjectId) (topObj : GameObject)
    (heval : EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer) = #[d])
    (hpl : g.findPlayer? d = some pl)
    (hback : pl.library.back? = some topId)
    (htop : g.findObject? topId = some topObj) :
    let env := interpEnv g ctx
    let cause := interpCause g ctx
    execMoveZone g ctx (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) .exile .exile {} =
      let (g', cont?) := g.withBatchReturn (some cause) fun g =>
        match g.findObject? topObj.id with
        | some cur => moveOneObject g env ctx cur .exile .exile {} cause
        | none => (g, none)
      (g', cont?.toArray) :=
  execMoveZone_topOfLibrary_exile_plain_singleton g ctx (.triggerPlayer .damagedPlayer) (.const 1)
    topObj (resolveLiveObjects_ingest_topOfLibrary_singleton g ctx d pl topId topObj heval hpl hback htop)

/-- CR 702.115a / CR 406.3: `moveOneObject` for a library card `o` (`o.zone = .library d`, hence
`o.zone ≠ .exile`) under Ingest's plain exile move (`.exile`, `.exile`, `{}`) calls
`g.move o.id .exile none (verb := some .exile) (extraEntersWith := #[]) (faceDown? := none) (cause := some cause)`
—exiling face up by default (`faceDown? = none`, CR 406.3) with `verb = some .exile` and
`cause = some cause`, then either yielding `.afterExileMove` if paused by a CR 616.1 replacement
choice or finalizing cleanly via `finishExileMove`. -/
theorem moveOneObject_ingest_exile_dispatch (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (o : GameObject) (d : PlayerId) (cause : EventCause) (hzone : o.zone = .library d) :
    moveOneObject g env ctx o .exile .exile {} cause =
      let (g1, _) := g.move o.id .exile none
        (verb := some .exile) (extraEntersWith := #[]) (faceDown? := none) (cause := some cause)
      if g1.sbaPaused then
        (g1, some (.afterExileMove o.id (g.name o) {} cause))
      else
        (finishExileMove g1 env ctx o.id (g.name o) {} cause, none) := by
  unfold moveOneObject
  have hne : (o.zone == Zone.exile) = false := by rw [hzone]; rfl
  have hnotBf : o.isOnBattlefield = false := by unfold GameObject.isOnBattlefield; rw [hzone]; rfl
  simp [hne, hnotBf]

/-- CR 702.115a: Stepping `ingestTrigger.effect.body` in `stepInterpInstr` when the
damaged player `d`'s library is empty leaves `g` and `(ctx, queue, pc, stack)` completely unchanged
with zero continuations and `earlyReturn = false`. -/
theorem stepInterpInstr_ingest_empty_library (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont) (d : PlayerId)
    (heval : EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer) = #[d])
    (hemp : ∀ pl, g.findPlayer? d = some pl → pl.library = #[]) :
    stepInterpInstr g ctx queue pc stack KeywordAbility.ingestTrigger.effect.body =
      (g, { ctx, queue, pc, stack }, false) := by
  rw [ingestTrigger_body_eq, stepInterpInstr_moveZone_exile,
    execMoveZone_ingest_empty_library g ctx d heval hemp]
  rfl

/-- CR 702.115a: Stepping `ingestTrigger.effect.body` in `stepInterpInstr` delegates directly to
`execMoveZone` without remapping targets (`ctx` preserved identically). -/
theorem stepInterpInstr_ingest_nonempty_library (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont) :
    stepInterpInstr g ctx queue pc stack KeywordAbility.ingestTrigger.effect.body =
      let (g1, conts) := execMoveZone g ctx
        (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) .exile .exile {}
      if !conts.isEmpty then
        let stack := (if pc < queue.size then stack.push (.seqRest queue pc) else stack) ++ conts
        (g1, { ctx, queue := #[], pc := 0, stack }, false)
      else (g1, { ctx, queue, pc, stack }, false) :=
  stepInterpInstr_moveZone_exile g ctx queue pc stack
    (.topOfLibrary (.triggerPlayer .damagedPlayer) (.const 1)) .exile {}

/-! ### 8. CR 702.115a–b / CR 108.4 / CR 400.7 / CR 406.3 / CR 704.5b / CR 810.5 — Zone-Move Exile Reducer, Top-Card Pop, Per-Player Library Isolation, Cumulative Folding & Empty-Library Non-Loss -/

/-- CR 702.115a / CR 108.4 / CR 400.7 / CR 406.3: Materializing an Ingest-exiled card
(`toZone = .exile`, `after.faceDown = false`, `after.printed = none`, `entersWith = #[]`,
`after.counters = #[]`) produces a fresh object with new identity `id = newId` (CR 400.7),
`zone = .exile`, `status.faceDown = false` (CR 406.3 face-up exile), `controller = none`
(CR 108.4), `owner = after.owner`, `attachedTo = none`, `attachedToPlayer = none`, and
`chosenX = none`. -/
theorem materializeMovedObject_ingest_exile (before after : EventObject) (evIdx? : Option Nat)
    (newId : ObjectId) (ts : Nat) (printed : CardDef) (existing? : Option GameObject)
    (hfd : after.faceDown = false) (hpr : after.printed = none) (hcnt : after.counters = #[]) :
    let ex := materializeMovedObject before after .exile #[] evIdx? newId ts printed existing?
    ex.id = newId ∧
    ex.zone = .exile ∧
    ex.status.faceDown = false ∧
    ex.controller = none ∧
    ex.owner = after.owner ∧
    ex.attachedTo = none ∧
    ex.attachedToPlayer = none ∧
    ex.chosenX = none := by
  intro ex
  dsimp only [ex]
  unfold materializeMovedObject
  have hneBf : (Zone.exile == Zone.battlefield) = false := rfl
  have hneStk : (Zone.exile == Zone.stack) = false := rfl
  simp [hfd, hpr, hcnt, hneBf, hneStk]

private theorem array_filter_ne_push_self {α : Type} [BEq α] [LawfulBEq α]
    (rest : Array α) (x : α) (hnot : x ∉ rest) :
    (rest.push x).filter (· != x) = rest := by
  apply Array.ext'
  rw [Array.toList_filter, Array.toList_push, List.filter_append]
  have hrest : rest.toList.filter (· != x) = rest.toList := by
    apply List.filter_eq_self.mpr
    intro y hy
    have hne : y ≠ x := fun heq => hnot (Array.mem_toList_iff.mp (heq ▸ hy))
    simp [bne, hne]
  have hsing : [x].filter (· != x) = [] := by simp [bne]
  rw [hrest, hsing, List.append_nil]

/-- CR 702.115a / CR 810.5: Stripping the top card `topId` from player `d`'s library
(`(g.players[d.idx]).library = rest.push topId`, `topId ∉ rest`) via `stripFromZoneList` pops ONLY
`topId`—leaving `d.library = rest` in exact bottom-to-top order, leaving EVERY other player's seat
and library (including `d`'s Two-Headed Giant teammate per CR 810.5) completely untouched, and
leaving `d`'s `life`, `poison`, `hand`, `graveyard`, `lost`, `leftTheGame`, and `teammate`
completely unchanged. -/
theorem stripFromZoneList_library_pop_top (g : Game) (d : PlayerId) (topId : ObjectId)
    (rest : Array ObjectId)
    (hd : d.idx < g.players.size)
    (hlib : (g.players[d.idx]'hd).library = rest.push topId)
    (hnot : topId ∉ rest) :
    let g' := g.stripFromZoneList topId (.library d)
    g'.players.size = g.players.size ∧
    (g'.players[d.idx]'(by simp [g', stripFromZoneList, modifyPlayer, hd])).library = rest ∧
    (∀ (j : Nat) (hj : j < g.players.size), j ≠ d.idx →
      g'.players[j]'(by simp [g', stripFromZoneList, modifyPlayer, hd, hj]) = g.players[j]'hj) ∧
    (g'.players[d.idx]'(by simp [g', stripFromZoneList, modifyPlayer, hd])).life = (g.players[d.idx]'hd).life ∧
    (g'.players[d.idx]'(by simp [g', stripFromZoneList, modifyPlayer, hd])).poison = (g.players[d.idx]'hd).poison ∧
    (g'.players[d.idx]'(by simp [g', stripFromZoneList, modifyPlayer, hd])).hand = (g.players[d.idx]'hd).hand ∧
    (g'.players[d.idx]'(by simp [g', stripFromZoneList, modifyPlayer, hd])).graveyard = (g.players[d.idx]'hd).graveyard ∧
    (g'.players[d.idx]'(by simp [g', stripFromZoneList, modifyPlayer, hd])).lost = (g.players[d.idx]'hd).lost ∧
    (g'.players[d.idx]'(by simp [g', stripFromZoneList, modifyPlayer, hd])).leftTheGame = (g.players[d.idx]'hd).leftTheGame ∧
    (g'.players[d.idx]'(by simp [g', stripFromZoneList, modifyPlayer, hd])).teammate = (g.players[d.idx]'hd).teammate ∧
    g'.objects = g.objects ∧
    g'.events = g.events := by
  intro g'
  have hdef : g' = { g with
      players := g.players.set d.idx
        { (g.players[d.idx]'hd) with library := (g.players[d.idx]'hd).library.filter (· != topId) } hd } := by
    unfold g' stripFromZoneList modifyPlayer
    simp [hd]
  refine ⟨by simp [hdef], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [hdef], by simp [hdef]⟩
  · simp only [hdef, Array.getElem_set_self, hlib]
    exact array_filter_ne_push_self rest topId hnot
  · intro j hj hne
    simp only [hdef]
    exact Array.getElem_set_ne hd hj (Ne.symm hne)
  · simp only [hdef, Array.getElem_set_self]
  · simp only [hdef, Array.getElem_set_self]; rfl
  · simp only [hdef, Array.getElem_set_self]
  · simp only [hdef, Array.getElem_set_self]
  · simp only [hdef, Array.getElem_set_self]
  · simp only [hdef, Array.getElem_set_self]
  · simp only [hdef, Array.getElem_set_self]

/-- `insertIntoZoneList` into `.exile` is the identity on `Game` (exile membership is stored on
each `GameObject.zone`). -/
theorem insertIntoZoneList_exile_eq (g : Game) (id : ObjectId) (libPos : Option LibraryPosition) :
    g.insertIntoZoneList id .exile libPos = g := rfl

private theorem replaceObjectMoved_preserves_players_events_and_has_fresh (g : Game)
    (oldId : ObjectId) (fresh : GameObject) :
    let g' := g.replaceObjectMoved oldId fresh
    g'.players = g.players ∧
    g'.events = g.events ∧
    fresh ∈ g'.objects := by
  intro g'
  have hrem : (g.removeObjectById oldId).players = g.players ∧
      (g.removeObjectById oldId).events = g.events := by
    unfold removeObjectById
    dsimp only
    split
    · by_cases hsz : g.stateIndex.objCount == g.objects.size <;> simp [hsz]
    · by_cases hsz : g.stateIndex.objCount == g.objects.size <;> simp [hsz]
  have hput : ∀ (st : Game), (st.putObject fresh).players = st.players ∧
      (st.putObject fresh).events = st.events ∧ fresh ∈ (st.putObject fresh).objects := fun st => by
    refine ⟨?_, ?_, mem_putObject_objects_ing st fresh⟩
    · unfold putObject; dsimp only; split <;> (by_cases hsz : st.stateIndex.objCount == st.objects.size <;> simp [hsz])
    · unfold putObject; dsimp only; split <;> (by_cases hsz : st.stateIndex.objCount == st.objects.size <;> simp [hsz])
  have hp := hput (g.removeObjectById oldId)
  exact ⟨hp.1.trans hrem.1, hp.2.1.trans hrem.2, hp.2.2⟩

private theorem remapPerpetualEffects_preserves_players_objects_events (g : Game)
    (oldId newId : ObjectId) :
    let g' := g.remapPerpetualEffects oldId newId
    g'.players = g.players ∧ g'.objects = g.objects ∧ g'.events = g.events := by
  intro g'
  unfold g' remapPerpetualEffects
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

/-- CR 702.115a / CR 108.4 / CR 400.7 / CR 406.3 / CR 810.5: Applying `applyZoneMovedEvent` for
an Ingest library-to-exile move of `d`'s top library card `topObj` (`topObj.zone = .library d`,
`(g.players[d.idx]).library = rest.push topObj.id`, `topObj.id ∉ rest`, `after.id = some newId`,
`after.faceDown = false`, `after.printed = none`, `after.counters = #[]`, `entersWith = #[]`):
- preserves `players.size`,
- pops ONLY `topObj.id` from `d`'s library (`library = rest`, preserving order of all remaining cards),
- leaves every OTHER player's seat and library completely untouched (CR 810.5 2HG teammate isolation),
- leaves `d`'s `life`, `poison`, `hand`, `graveyard`, `lost`, `leftTheGame`, and `teammate` unchanged,
- preserves `events`, and
- places a fresh face-up controllerless exiled object `ex ∈ g'.objects` with `ex.id = newId`
  (CR 400.7), `ex.zone = .exile`, `ex.status.faceDown = false` (CR 406.3), `ex.controller = none`
  (CR 108.4), and `ex.owner = after.owner`. -/
theorem applyZoneMovedEvent_ingest_library_to_exile (g : Game) (d : PlayerId)
    (topObj : GameObject) (before after : EventObject) (rest : Array ObjectId)
    (newId : ObjectId) (libPos : Option LibraryPosition) (evIdx? : Option Nat)
    (hd : d.idx < g.players.size)
    (hbid : before.id = some topObj.id)
    (hfind : g.findObject? topObj.id = some topObj)
    (hzone : topObj.zone = .library d)
    (hlib : (g.players[d.idx]'hd).library = rest.push topObj.id)
    (hnot : topObj.id ∉ rest)
    (haid : after.id = some newId)
    (hfd : after.faceDown = false)
    (hpr : after.printed = none)
    (hcnt : after.counters = #[]) :
    let g' := g.applyZoneMovedEvent before after (.library d) .exile #[] libPos evIdx?
    ∃ hsz : g'.players.size = g.players.size,
      (g'.players[d.idx]'(hsz ▸ hd)).library = rest ∧
      (∀ (j : Nat) (hj : j < g.players.size), j ≠ d.idx →
        g'.players[j]'(hsz ▸ hj) = g.players[j]'hj) ∧
      (g'.players[d.idx]'(hsz ▸ hd)).life = (g.players[d.idx]'hd).life ∧
      (g'.players[d.idx]'(hsz ▸ hd)).poison = (g.players[d.idx]'hd).poison ∧
      (g'.players[d.idx]'(hsz ▸ hd)).hand = (g.players[d.idx]'hd).hand ∧
      (g'.players[d.idx]'(hsz ▸ hd)).graveyard = (g.players[d.idx]'hd).graveyard ∧
      (g'.players[d.idx]'(hsz ▸ hd)).lost = (g.players[d.idx]'hd).lost ∧
      (g'.players[d.idx]'(hsz ▸ hd)).leftTheGame = (g.players[d.idx]'hd).leftTheGame ∧
      (g'.players[d.idx]'(hsz ▸ hd)).teammate = (g.players[d.idx]'hd).teammate ∧
      g'.events = g.events ∧
      ∃ ex ∈ g'.objects,
        ex.id = newId ∧ ex.zone = .exile ∧ ex.status.faceDown = false ∧
        ex.controller = none ∧ ex.owner = after.owner := by
  intro g'
  have hzoneEq : (topObj.zone == Zone.library d) = true := by
    rw [hzone]
    change (d == d) = true
    exact beq_self_eq_true d
  have hexist : before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == .library d)) =
      some topObj := by
    simp [hbid, hfind, hzoneEq, Option.filter]
  have hstrip := stripFromZoneList_library_pop_top g d topObj.id rest hd hlib hnot
  dsimp only at hstrip
  let g1 := g.stripFromZoneList topObj.id (.library d)
  let printed0 := topObj.printed
  let printed := adjustTokenCardDef after.token printed0
  let fresh := materializeMovedObject before after .exile #[] evIdx? newId (g.timestamp + 1)
    printed (some topObj)
  have hg'eq : g' =
      let g2 := g1.replaceObjectMoved topObj.id fresh
      let g3 := g2.remapPerpetualEffects topObj.id newId
      { g3 with
        nextObjectId := max g3.nextObjectId (newId.raw + 1)
        timestamp := max g3.timestamp (g.timestamp + 1) } := by
    unfold g' applyZoneMovedEvent
    simp only [Zone.toOwnerZone_exile, haid, Option.getD_some, hexist, hpr]
    have hnotLp : (((Zone.library d == Zone.battlefield) || (Zone.library d == Zone.stack)) &&
        (Zone.exile != Zone.battlefield) && (Zone.exile != Zone.stack)) = false := rfl
    have hnotToBf : (((Zone.exile == Zone.battlefield) || (Zone.exile == Zone.stack)) &&
        after.transformed && !topObj.status.transformed) = false := rfl
    have hnotStkBf : (Zone.library d == Zone.stack && Zone.exile == Zone.battlefield &&
        !topObj.leaveTriggerExile.isEmpty) = false := rfl
    simp only [hnotLp, hnotToBf, hnotStkBf, Bool.false_eq_true, ↓reduceIte,
      insertIntoZoneList_exile_eq]
    rfl
  have hrep := replaceObjectMoved_preserves_players_events_and_has_fresh g1 topObj.id fresh
  dsimp only at hrep
  have hrem := remapPerpetualEffects_preserves_players_objects_events
    (g1.replaceObjectMoved topObj.id fresh) topObj.id newId
  dsimp only at hrem
  have hpls : g'.players = g1.players := by
    rw [hg'eq]; exact hrem.1.trans hrep.1
  have hevs : g'.events = g.events := by
    rw [hg'eq]; exact hrem.2.2.trans (hrep.2.1.trans hstrip.2.2.2.2.2.2.2.2.2.2.2)
  have hfreshMem : fresh ∈ g'.objects := by
    rw [hg'eq]; dsimp only; rw [hrem.2.1]; exact hrep.2.2
  have hmat := materializeMovedObject_ingest_exile before after evIdx? newId (g.timestamp + 1)
    printed (some topObj) hfd hpr hcnt
  dsimp only at hmat
  have hsz : g'.players.size = g.players.size := by rw [hpls]; exact hstrip.1
  refine ⟨hsz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hevs,
    fresh, hfreshMem, hmat.1, hmat.2.1, hmat.2.2.1, hmat.2.2.2.1, hmat.2.2.2.2.1⟩
  · simpa [hpls] using hstrip.2.1
  · intro j hj hne
    simpa [hpls] using hstrip.2.2.1 j hj hne
  · simpa [hpls] using hstrip.2.2.2.1
  · simpa [hpls] using hstrip.2.2.2.2.1
  · simpa [hpls] using hstrip.2.2.2.2.2.1
  · simpa [hpls] using hstrip.2.2.2.2.2.2.1
  · simpa [hpls] using hstrip.2.2.2.2.2.2.2.1
  · simpa [hpls] using hstrip.2.2.2.2.2.2.2.2.1
  · simpa [hpls] using hstrip.2.2.2.2.2.2.2.2.2.1

private theorem syncBattlefieldControlChangesStep_preserves_players_and_other_obj (g2 : Game)
    (nonInitMatId? : Option ObjectId) (preBf : Array (ObjectId × Option PlayerId))
    (evIdx? : Option Nat) (gOut : Game) (o' ex : GameObject)
    (hne : ex.id ≠ o'.id) (hex : ex ∈ gOut.objects) :
    let gOut' := syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o'
    gOut'.players = gOut.players ∧ gOut'.events = gOut.events ∧ ex ∈ gOut'.objects := by
  intro gOut'
  dsimp only [gOut']
  unfold syncBattlefieldControlChangesStep
  dsimp only
  split
  · split
    · rename_i idx hidx
      have hi : idx < gOut.objects.size := gOut.findObjectIdx?_lt o'.id idx hidx
      have hidIdx : (gOut.objects[idx]'hi).id = o'.id :=
        gOut.findObjectIdx?_get_id o'.id idx hidx
      refine ⟨rfl, rfl, ?_⟩
      change ex ∈ gOut.objects.set idx _ hi
      suffices ∀ (v : GameObject), ex ∈ gOut.objects.set idx v hi from this _
      intro v
      rcases Array.mem_iff_getElem.mp hex with ⟨k, hk, hget⟩
      have hkne : k ≠ idx := by
        intro hEq
        subst hEq
        exact hne ((congrArg GameObject.id hget).symm.trans hidIdx)
      have hk' : k < (gOut.objects.set idx v hi).size := by simp [hk]
      have hset : (gOut.objects.set idx v hi)[k]'hk' = ex := by
        rw [Array.getElem_set_ne hi hk (Ne.symm hkne), hget]
      rw [← hset]
      exact Array.getElem_mem hk'
    · exact ⟨rfl, rfl, hex⟩
  · exact ⟨rfl, rfl, hex⟩

private theorem syncBattlefieldControlChanges_preserves_players_and_other_obj (g2 : Game)
    (c : GameChange) (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat)
    (ex : GameObject) (hex : ex ∈ g2.objects)
    (hneBf : ∀ o' ∈ g2.zoneObjects .battlefield, ex.id ≠ o'.id) :
    let g' := syncBattlefieldControlChanges g2 c preBf evIdx?
    g'.players = g2.players ∧ g'.events = g2.events ∧ ex ∈ g'.objects := by
  intro g'
  dsimp only [g']
  unfold syncBattlefieldControlChanges
  suffices ∀ (nonInitMatId? : Option ObjectId) (xs : List GameObject) (acc : Game),
      (∀ o' ∈ xs, ex.id ≠ o'.id) →
      ex ∈ acc.objects →
      let g'' := xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) acc
      g''.players = acc.players ∧ g''.events = acc.events ∧ ex ∈ g''.objects by
    rw [← Array.foldl_toList]
    exact this _ (g2.zoneObjects .battlefield).toList g2
      (fun o' ho' => hneBf o' (Array.mem_toList_iff.mp ho')) hex
  intro nonInitMatId? xs
  induction xs with
  | nil => intro acc _ hexAcc; exact ⟨rfl, rfl, hexAcc⟩
  | cons o rest ih =>
    intro acc hne hexAcc
    simp only [List.foldl_cons]
    have h1 := syncBattlefieldControlChangesStep_preserves_players_and_other_obj g2 nonInitMatId?
      preBf evIdx? acc o ex (hne o List.mem_cons_self) hexAcc
    have h2 := ih (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? acc o)
      (fun q hq => hne q (List.mem_cons_of_mem o hq)) h1.2.2
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2⟩

/-- CR 702.115a / CR 400.7 / CR 406.3 / CR 810.5: Applying full `Game.applyChange` on an Ingest
move event `(GameEvent.moved turn before (.library d) .exile (after := some after) (verb := some .exile) ...).change`
reduces `players`, `events`, and any non-battlefield exiled object `ex` (with fresh `newId` distinct
from battlefield permanent IDs) directly through `applyZoneMovedEvent`—even when Layer-2 control
effects are active in `g.activeEffects`. -/
theorem applyChange_ingest_moved_library_to_exile (g : Game) (turn : Nat) (d : PlayerId)
    (topObj : GameObject) (before after : EventObject) (rest : Array ObjectId)
    (newId : ObjectId) (actor : Option PlayerId) (libPos : Option LibraryPosition)
    (cause : EventCause) (evIdx? : Option Nat)
    (hd : d.idx < g.players.size)
    (hbid : before.id = some topObj.id)
    (hfind : g.findObject? topObj.id = some topObj)
    (hzone : topObj.zone = .library d)
    (hlib : (g.players[d.idx]'hd).library = rest.push topObj.id)
    (hnot : topObj.id ∉ rest)
    (haid : after.id = some newId)
    (hfd : after.faceDown = false)
    (hpr : after.printed = none)
    (hcnt : after.counters = #[])
    (hfreshBf : ∀ o' ∈ (g.applyZoneMovedEvent { before with zone := .library d }
        { after with zone := .exile } (.library d) .exile #[] libPos evIdx?).zoneObjects .battlefield,
      newId ≠ o'.id) :
    let ev := GameEvent.moved turn before (.library d) .exile (after := some after)
      (verb := some .exile) (actor := actor) (entersWith := #[]) (libraryPosition := libPos)
      (cause := cause)
    let g' := g.applyChange ev.change evIdx?
    ∃ hsz : g'.players.size = g.players.size,
      (g'.players[d.idx]'(hsz ▸ hd)).library = rest ∧
      (∀ (j : Nat) (hj : j < g.players.size), j ≠ d.idx →
        g'.players[j]'(hsz ▸ hj) = g.players[j]'hj) ∧
      (g'.players[d.idx]'(hsz ▸ hd)).life = (g.players[d.idx]'hd).life ∧
      (g'.players[d.idx]'(hsz ▸ hd)).poison = (g.players[d.idx]'hd).poison ∧
      (g'.players[d.idx]'(hsz ▸ hd)).hand = (g.players[d.idx]'hd).hand ∧
      (g'.players[d.idx]'(hsz ▸ hd)).graveyard = (g.players[d.idx]'hd).graveyard ∧
      (g'.players[d.idx]'(hsz ▸ hd)).lost = (g.players[d.idx]'hd).lost ∧
      (g'.players[d.idx]'(hsz ▸ hd)).leftTheGame = (g.players[d.idx]'hd).leftTheGame ∧
      (g'.players[d.idx]'(hsz ▸ hd)).teammate = (g.players[d.idx]'hd).teammate ∧
      g'.events = g.events ∧
      ∃ ex ∈ g'.objects,
        ex.id = newId ∧ ex.zone = .exile ∧ ex.status.faceDown = false ∧
        ex.controller = none ∧ ex.owner = after.owner := by
  intro ev g'
  let beforeObj : EventObject := { before with zone := .library d }
  let afterObj : EventObject := { after with zone := .exile }
  let g1 := g.applyZoneMovedEvent beforeObj afterObj (.library d) .exile #[] libPos evIdx?
  rcases applyZoneMovedEvent_ingest_library_to_exile g d topObj beforeObj afterObj rest newId libPos evIdx?
      hd hbid hfind hzone hlib hnot haid hfd hpr hcnt with
    ⟨hsz1, hlib1, hoth1, hlife1, hpo1, hhand1, hgy1, hlost1, hleft1, htm1, hev1,
      ex, hexMem1, hexId, hexZone, hexFd, hexCtrl, hexOwn⟩
  have hg'fields : g'.players = g1.players ∧ g'.events = g1.events ∧ ex ∈ g'.objects := by
    have hch : ev.change =
        .rules (.zone (.moved beforeObj afterObj (.library d) .exile .exile actor #[] libPos false)) := by
      cases actor <;> rfl
    dsimp only [g']
    rw [hch]
    unfold Game.applyChange
    dsimp only
    split
    · exact ⟨rfl, rfl, hexMem1⟩
    · exact syncBattlefieldControlChanges_preserves_players_and_other_obj g1 _ _ evIdx? ex hexMem1
        (fun o' ho' => by rw [hexId]; exact hfreshBf o' ho')
  have hsz : g'.players.size = g.players.size := by rw [hg'fields.1]; exact hsz1
  refine ⟨hsz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hg'fields.2.1.trans hev1,
    ex, hg'fields.2.2, hexId, hexZone, hexFd, hexCtrl, hexOwn⟩
  · simpa [hg'fields.1] using hlib1
  · intro j hj hne; simpa [hg'fields.1] using hoth1 j hj hne
  · simpa [hg'fields.1] using hlife1
  · simpa [hg'fields.1] using hpo1
  · simpa [hg'fields.1] using hhand1
  · simpa [hg'fields.1] using hgy1
  · simpa [hg'fields.1] using hlost1
  · simpa [hg'fields.1] using hleft1
  · simpa [hg'fields.1] using htm1

/-- CR 702.115b / CR 810.5: Resolving `k` sequential Ingest instances (each popping the current
top card `id ∈ topIds` in top-to-bottom order from `d`'s library `rest ++ topIds.reverse.toArray`
with all popped IDs pairwise distinct and disjoint from `rest`) strips exactly those `k` top cards
leaving `d.library = rest`, while preserving `players.size`, every other player's seat and library
(CR 810.5), and `d`'s `life`, `poison`, `lost`, and `leftTheGame`. -/
theorem stripFromZoneList_library_foldl_multi (g : Game) (d : PlayerId)
    (topIds : List ObjectId) (rest : Array ObjectId)
    (hd : d.idx < g.players.size)
    (hlib : (g.players[d.idx]'hd).library = rest ++ topIds.reverse.toArray)
    (hnodup : topIds.Nodup)
    (hdisj : ∀ id ∈ topIds, id ∉ rest) :
    let g' := topIds.foldl (fun acc id => acc.stripFromZoneList id (.library d)) g
    ∃ hsz : g'.players.size = g.players.size,
      (g'.players[d.idx]'(hsz ▸ hd)).library = rest ∧
      (∀ (j : Nat) (hj : j < g.players.size), j ≠ d.idx →
        g'.players[j]'(hsz ▸ hj) = g.players[j]'hj) ∧
      (g'.players[d.idx]'(hsz ▸ hd)).life = (g.players[d.idx]'hd).life ∧
      (g'.players[d.idx]'(hsz ▸ hd)).poison = (g.players[d.idx]'hd).poison ∧
      (g'.players[d.idx]'(hsz ▸ hd)).lost = (g.players[d.idx]'hd).lost ∧
      (g'.players[d.idx]'(hsz ▸ hd)).leftTheGame = (g.players[d.idx]'hd).leftTheGame := by
  induction topIds generalizing g with
  | nil =>
    refine ⟨rfl, ?_, fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
    simpa using hlib
  | cons topId tail ih =>
    simp only [List.foldl_cons]
    have hnd : topId ∉ tail ∧ tail.Nodup := List.nodup_cons.mp hnodup
    have hlibPush : (g.players[d.idx]'hd).library = (rest ++ tail.reverse.toArray).push topId := by
      rw [hlib]
      apply Array.ext'
      simp [List.reverse_cons]
    have hnotSub : topId ∉ rest ++ tail.reverse.toArray := by
      intro hmem
      rcases Array.mem_append.mp hmem with hr | ht
      · exact hdisj topId List.mem_cons_self hr
      · exact hnd.1 (by simpa using ht)
    have h1 := stripFromZoneList_library_pop_top g d topId (rest ++ tail.reverse.toArray)
      hd hlibPush hnotSub
    dsimp only at h1
    let g1 := g.stripFromZoneList topId (.library d)
    have hd1 : d.idx < g1.players.size := h1.1.symm ▸ hd
    have hlib1 : (g1.players[d.idx]'hd1).library = rest ++ tail.reverse.toArray := h1.2.1
    rcases ih g1 hd1 hlib1 hnd.2 (fun x hx => hdisj x (List.mem_cons_of_mem topId hx)) with
      ⟨hsz2, hlib2, hoth2, hlife2, hpo2, hlost2, hleft2⟩
    refine ⟨hsz2.trans h1.1, hlib2, ?_, hlife2.trans h1.2.2.2.1,
      hpo2.trans h1.2.2.2.2.1, hlost2.trans h1.2.2.2.2.2.2.2.1,
      hleft2.trans h1.2.2.2.2.2.2.2.2.1⟩
    intro j hj hne
    have hj1 : j < g1.players.size := h1.1.symm ▸ hj
    exact (hoth2 j hj1 hne).trans (h1.2.2.1 j hj hne)

/-- CR 704.5b / CR 702.115a: Pushing a `GameEvent.moved ... (.library d) .exile` event onto `g`
never turns `drewFromEmpty p` from `false` to `true`—exiling the top card (or last card) of a
library is NOT drawing from an empty library. -/
theorem drewFromEmpty_pushEvent_moved_exile (g : Game) (turn : Nat) (before after : EventObject)
    (d p : PlayerId) (actor : Option PlayerId) (libPos : Option LibraryPosition) (cause : EventCause)
    (hnoDraw : ∀ e ∈ g.events, e.change ≠ .rules (.player (.drawFromEmptyAttempted p))) :
    let ev := GameEvent.moved turn before (.library d) .exile (after := some after)
      (verb := some .exile) (actor := actor) (entersWith := #[]) (libraryPosition := libPos)
      (cause := cause)
    (g.pushEvent ev).drewFromEmpty p = false := by
  intro ev
  unfold drewFromEmpty
  dsimp only
  split
  · rfl
  · rw [← Array.any_toList]
    apply List.any_eq_false.mpr
    intro e he
    have heMem : e ∈ g.events.push ev :=
      mem_events_of_mem_currentGameEvents (g := g.pushEvent ev) (Array.mem_toList_iff.mp he)
    rcases Array.mem_push.mp heMem with hprev | rfl
    · cases hch : e.change with
      | engine _ => exact Bool.false_ne_true
      | rules r =>
        cases r with
        | player pe =>
          cases pe with
          | drawFromEmptyAttempted q =>
            dsimp only
            intro hbeq
            have hqp : q = p := beq_iff_eq.mp hbeq
            subst hqp
            exact hnoDraw e hprev hch
          | _ => exact Bool.false_ne_true
        | _ => exact Bool.false_ne_true
    · exact Bool.false_ne_true

/-- CR 704.5b / CR 702.115a: On a solo player `pl` whose library is completely empty
(`pl.library = #[]`, whether after Ingest exiled their last card or resolved against an already
empty library), with positive life, `< 10` poison counters, and `g.drewFromEmpty pl.id = false`,
`sbaApplyPlayerLosses` leaves `(g, false)` completely unchanged—Ingest NEVER causes a CR 704.5b
empty-library loss. -/
theorem sbaApplyPlayerLosses_ingest_empty_library_no_loss (g : Game) (pl : Player)
    (hpls : g.players = #[pl])
    (hid : pl.id = ⟨0⟩)
    (hlive : g.stillInGame pl.id = true)
    (hlibEmpty : pl.library = #[])
    (hlife : pl.life > 0)
    (hnoDeck : g.drewFromEmpty pl.id = false)
    (hnoMate : pl.teammate = none)
    (hpo : pl.poison < 10) :
    g.sbaApplyPlayerLosses false = (g, false) := by
  have _ := hlibEmpty
  have hfind : g.findPlayer? pl.id = some pl := by
    unfold findPlayer? playerOf; simp [HasPlayer, hpls, hid]
  have htm : g.teamMembers pl.id = #[pl.id] := by
    unfold teamMembers; simp [hpls, hid, hnoMate]
  have htp : g.teamPoison pl.id = pl.poison := by
    unfold teamPoison; rw [htm, ← Array.foldl_toList]; simp [hpls, hid]
  have hnotLife : ¬(pl.life ≤ 0) := by omega
  have hnotPo : ¬(pl.poison ≥ 10) := by omega
  have h10 : (if (g.teamMembers pl.id).size ≤ 1 then 10 else 10 + 5 * ((g.teamMembers pl.id).size - 1)) = 10 := by
    rw [htm]; rfl
  unfold sbaApplyPlayerLosses
  rw [hpls, ← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, hfind, hlive, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, h10, htp, hnotLife, hnoDeck, hnotPo, decide_false,
    Bool.false_and]

end Game
end Mtg.Engine

