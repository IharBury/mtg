import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.Player
import Mtg.Engine.Game.Interpreter
import Mtg.Engine.Game.StateBasedActions
import Mtg.Engine.Proofs.LayersEvalExprCore
import Mtg.Engine.Proofs.RulesPoisonousLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.70 Poisonous Trigger-Matching, Resolution, Counter & SBA Proofs (`Mtg.Engine.Proofs.RulesPoisonous`)

Re-exports `Mtg.Engine.Proofs.RulesPoisonousLayer6` (CR 702.70a AST / `CountedKeyword.poisonous` &
`ParamKeywordTag.counted .poisonous` metadata & parsing / `KeywordTag` matching /
`KeywordAbility.expand` producing `poisonousTrigger n` / Layer-3 text-change invariance, CR 702.70b
cumulative keyword multiplicity & `expandedKeywordTriggers` bijection with `poisonousValues`,
CR 122.1b absence of poisonous keyword counters, and CR 613.1f Layer-6 / LKI / face-down / snapshot
consistency) and proves the full CR 702.70a–b runtime trigger, stack-binding, resolution,
poison-counter reducer, and CR 104.3d / 704.5c / 704.6b / 810.8d / 810.10 poison-threshold
semantics (`Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`,
`Game/State/PermanentReducers.lean`, `Game/State/PlayerReducers.lean`,
`Game/Layers/EvalExprCore.lean`, `Game/Interpreter/Player.lean`, `Game/Interpreter.lean`,
`Game/State/Core.lean`, `Game/StateBasedActions.lean`):

- **CR 702.70a / CR 120.8 / CR 508.3a / CR 510.2 / CR 603.2 / CR 603.2c / CR 603.2g / CR 603.10
  (Disjunct flattening, `BatchEventMask`, trigger predicates, and combat-damage pattern matching)**:
  - `(poisonousTrigger n).pattern.flattenDisjuncts` yields the single unconditional (`whenConds = #[]`),
    non-look-back (`usesLookBack = false`, CR 603.10), non-attack (`isAttackTrigger = false`,
    CR 508.3a) atomic pattern `.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)`.
  - `patternCouldMatchMask` tests `m.hasDamage`, and `(BatchEventMask.ofBatch batch hcl).hasDamage = true`
    iff `batch` contains at least one `.rules (.damage (.dealt _))` event—so `attackersDeclared`,
    `blockersDeclared`, `becameBlocked`, `remainedUnblocked`, life loss, and fully prevented damage
    (`.damage (.prevented _ _ _)`, CR 603.2g) never pass the batch mask.
  - Exact `evalTriggerPred` evaluation of `.sameAs .this` (`src.id == target.id`), exact
    `matchTriggerPlayerFilter` evaluation of `PlayerFilter.any` (`g.stillInGame d`), and
    `resolveTriggerDamageSrc` live-battlefield and departed-LKI identity preservation.
  - Exact `matchAtomicPattern` and `matchDamageAndLifePattern` characterizations under
    `.perPlayerInBatch`:
    - Singleton combat damage (`pkt.combat = true`, `pkt.amount > 0`) from `src` to living player `d`
      produces exactly one trigger payload with `causeController = some d` and `groupPlayer? = some d`
      for ANY positive combat damage amount `amt ≥ 1` (CR 702.70a amount-independence).
    - Zero-amount damage (`amt = 0`, CR 120.8), noncombat damage (`combat = false`, CR 702.70a),
      permanent/planeswalker/battle damage recipients (CR 702.70a), departed players
      (`post.stillInGame d = false`, live-player guard), other damage sources (`dmgSrc.id ≠ src.id`), and
      non-damage events all produce `#[]`.
    - Multiple simultaneous combat-damage packets from `src` to the same living player `d` coalesce
      into one trigger payload for `d` (CR 510.2 / 603.2c), while simultaneous combat-damage packets
      to two distinct living players `d₁ ≠ d₂` produce one trigger payload per player.
    - General batch soundness: every emitted payload belongs to a living player `d` who was dealt
      positive combat damage by `src` in `batch`.
- **CR 702.70a–b / CR 113.6 / CR 508.3a / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d
  (Zone scope, unconditional firing, trigger doubling, and departed-player filtering)**:
  - `(poisonousTrigger n).activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6) and
    unconditional `triggerConditionHolds = true` (CR 603.4).
  - CR 603.2d `extraTriggerCopies` theorems on `GameEvent.damagedPlayer ... true`: non-battlefield
    non-emblem sources receive `0` extra copies; attack-trigger-only doublers (`.attackedWith ..`,
    CR 508.3a) and noncombat-damage-only doublers (`.dealtDamage false true ..`) contribute `0`
    extra copies; combat-damage doublers (`.dealtDamage true false ..`), event-agnostic permanent
    doublers (`evPat? = none`), and active `.gameRule (.extraTrigger source.id extra) d` effects
    add `≥ extra` copies.
  - CR 800.4d `enqueueWaitingTriggers` drops waiting triggers whose controller is no longer in the
    game, and CR 110.1 / 702.26b `battlefield` excludes phased-out permanents.
- **CR 702.70a–b / CR 113.7a / CR 115.10a / CR 400.7 / CR 603.3
  (Stack binding and `execPlayer` resolution)**:
  - `applyTriggerQueueEvent` on `.putOnStack` preserves `triggerCauseController = some d` and
    `triggerCausePlayers = #[]` on the created stack object.
  - `buildUnifiedInterpCtx` binds `(.damagedPlayer, d)` into `ctx.triggerPlayers` so
    `EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer) = #[d]`, reading only
    the stack object's recorded `triggerCauseController` independently of the source object after
    the ability is on the stack (CR 113.7a / 400.7).
  - Exact `execPlayer` reduction on `(poisonousTrigger n).effect.body`:
    - `Poisonous 0` (`n = 0`) returns `(g, none, #[])` with zero events emitted.
    - `Poisonous n` (`n > 0`) with living `d` records `GameEvent.playerCounters g.turnNumber d .poison (.put n) (byPlayer := some ctx.controller) (cause := interpCause g ctx)` and returns `StepOutcome` `{ players := #[d], countersChanged := Int.ofNat n, succeeded := true }` with zero continuations.
    - `Poisonous n` (`n > 0`) with departed `d` (`g.stillInGame d = false`) records zero events and
      leaves `g` unchanged (live-player guard).
- **CR 702.70a–b / CR 104.3d / CR 704.5c / CR 704.6b / CR 810.8a,d / CR 810.10
  (Poison counter state reducer, additive accumulation, and poison-loss thresholds)**:
  - `applyPermanentCounterEvent` / `applyChange` on `GameEvent.playerCounters turn p .poison (.put n)`
    increases `(g.players[p.idx]).poison` by exact `n`, leaves all other players' poison counts
    unchanged, leaves every player's `life` unchanged, and preserves `players.size` and `teamMembers`.
  - Folding `k` resolved Poisonous instances `ns : List Nat` against player `p` adds exact `ns.sum`
    poison counters (CR 702.70b).
  - `teamPoison` equals `p.poison` in solo/FFA (`teamMembers p = #[p]`) and `p.poison + mate.poison`
    in Two-Headed Giant (`teamMembers p = #[p, mate]`, CR 810.10), increasing by exact `n`
    when player `p` receives `n` poison counters.
  - CR 104.3d / 704.5c solo/FFA SBA loss (`sbaApplyPlayerLosses` inside an SBA batch records
    `(GameEvent.playerLost ... .poison (.stateBased .tenPoison)).withBatch batchId` at `≥ 10`
    poison when unshielded and leaves `(g, false)` unchanged below `10`) and CR 704.6b /
    810.8a,d / 810.10 Two-Headed Giant 15-poison team SBA (`sbaApplyPlayerLosses` leaves `(g, false)`
    unchanged when combined team poison is `< 15`, and inside an SBA batch records
    `(GameEvent.playerLost ... .poison (.stateBased .tenPoison)).withBatch batchId` for BOTH
    teammates when combined team poison is `≥ 15`).
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdPo : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdPo : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqEffectIdPo : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

namespace Game

/-! ### 5. CR 702.70a / CR 120.8 / CR 508.3a / CR 510.2 / CR 603.2 / CR 603.2c / CR 603.2g / CR 603.10 — Disjunct Flattening, Batch Mask & Combat-Damage Trigger Matching -/

/-- CR 702.70a: Flattening `poisonousTrigger n`'s pattern produces the single unconditional atomic
pattern `.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)` with no outer
`whenCond`s. -/
theorem poisonousTrigger_flattenDisjuncts (n : Nat) :
    (KeywordAbility.poisonousTrigger n).pattern.flattenDisjuncts =
      #[(.damageDealt (.sameAs .this) (.player .any) (combatOnly := true), #[])] := rfl

/-- CR 702.70a: `flattenOr` leaves `poisonousTrigger n`'s atomic combat-damage pattern as a
singleton array. -/
theorem poisonousTrigger_flattenOr (n : Nat) :
    (KeywordAbility.poisonousTrigger n).pattern.flattenOr =
      #[.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)] := rfl

/-- CR 702.70a / CR 603.10 / CR 508.3a: Poisonous's combat-damage trigger pattern is
neither a look-back trigger (`usesLookBack = false`, CR 603.10) nor an attack trigger
(`isAttackTrigger = false`, CR 508.3a). -/
theorem poisonous_pattern_flags :
    (TriggerPattern.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)).usesLookBack = false ∧
    (TriggerPattern.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)).isAttackTrigger = false :=
  ⟨rfl, rfl⟩

/-- CR 702.70a / CR 603.2: `patternCouldMatchMask` tests `m.hasDamage` for Poisonous's
combat-damage-to-a-player trigger pattern. -/
theorem patternCouldMatchMask_poisonous (m : BatchEventMask) :
    patternCouldMatchMask m
      (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)) = m.hasDamage := rfl

/-- CR 702.70a / CR 603.2: A singleton `GameEvent.damagedPlayer` batch activates
`BatchEventMask.hasDamage` (matching Poisonous's pattern), while leaving `hasAttack`, `hasBlock`,
`hasBecameBlocked`, `hasRemainedUnblocked`, `hasLifeLoss`, `hasCast`, `hasZoneEnter`, and
`hasZoneLeave` all `false`. -/
theorem batchEventMask_ofBatch_damagedPlayer_po (turn : Nat) (srcEo : EventObject)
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

/-- CR 508.1m / CR 508.3a / CR 702.70a: Declaring attackers (`attackersDeclared`) does not set
`hasDamage`, so `patternCouldMatchMask` rejects Poisonous at attacker declaration time. -/
theorem batchEventMask_ofBatch_attackersDeclared_no_poisonous (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.combat (.attackersDeclared p decls)) cause] hcl
    m.hasDamage = false ∧
    patternCouldMatchMask m
      (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1g–h / CR 702.70a: Declaring blockers (`blockersDeclared`), becoming blocked
(`becameBlocked`), and remaining unblocked (`remainedUnblocked`) do not set `hasDamage`, so
`patternCouldMatchMask` rejects Poisonous before combat damage is dealt. -/
theorem batchEventMask_ofBatch_declareBlockers_no_poisonous (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (eo : EventObject) (blks : Array ObjectId)
    (cause : Option EventCause) (hcl : Bool) :
    (BatchEventMask.ofBatch #[GameEvent.blockersDeclared turn p decls cause] hcl).hasDamage = false ∧
    (BatchEventMask.ofBatch #[GameEvent.becameBlocked turn eo blks cause] hcl).hasDamage = false ∧
    (BatchEventMask.ofBatch #[GameEvent.remainedUnblocked turn eo cause] hcl).hasDamage = false :=
  ⟨rfl, rfl, rfl⟩

/-- CR 119.3 / CR 120.3 / CR 702.70a: Non-damage life loss (`LifeEvent.lost`) does not set
`hasDamage`, so `patternCouldMatchMask` rejects Poisonous on loss of life. -/
theorem batchEventMask_ofBatch_lifeLost_no_poisonous (turn : Nat) (p : PlayerId)
    (amt : Nat) (isCombat isDmg : Bool) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.life (.lost p amt isCombat isDmg)) cause] hcl
    m.hasDamage = false ∧
    patternCouldMatchMask m
      (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)) = false :=
  ⟨rfl, rfl⟩

/-- CR 603.2g / CR 702.70a: Prevented damage (`DamageEvent.prevented`) does not set
`hasDamage`, so `patternCouldMatchMask` rejects Poisonous when combat damage is fully prevented. -/
theorem batchEventMask_ofBatch_damagePrevented_no_poisonous (turn : Nat) (srcEo : EventObject)
    (rec : DamageRecipient) (amt : Nat) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.damage (.prevented srcEo rec amt)) cause] hcl
    m.hasDamage = false ∧
    patternCouldMatchMask m
      (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)) = false :=
  ⟨rfl, rfl⟩

/-- CR 702.70a / CR 603.2: Across ANY batch of events,
`(BatchEventMask.ofBatch batch hcl).hasDamage = true` (equivalently
`patternCouldMatchMask ... (poisonousTrigger n).pattern = true`) if and only if `batch` contains
at least one `.rules (.damage (.dealt pkts))` event. -/
theorem batchEventMask_ofBatch_hasDamage_iff (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasDamage = true ↔
      ∃ e ∈ batch, ∃ pkts, e.change = .rules (.damage (.dealt pkts)) :=
  TriggerCombatShared.batchEventMask_ofBatch_hasDamage_iff batch hcl

private theorem array_singleton_contains_objId_po (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
  exact eq_comm

private theorem array_contains_playerId_iff_po (xs : Array PlayerId) (p : PlayerId) :
    xs.contains p = true ↔ p ∈ xs := by
  unfold Array.contains
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨q, hq, hbeq⟩
    have heq : p = q := beq_iff_eq.mp hbeq
    subst heq
    exact Array.mem_toList_iff.mp hq
  · intro hmem
    exact ⟨p, Array.mem_toList_iff.mpr hmem, beq_self_eq_true p⟩

/-- CR 702.70a: Evaluating Poisonous's damage-source predicate `.sameAs .this` in `evalTriggerPred`
checks `src.id == target.id` for both `matchCtx? = none` and `matchCtx? = some mc`. -/
theorem evalTriggerPred_poisonous_sameAs_this (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_po src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_po src.id target.id

/-- CR 702.70a: Evaluating Poisonous's recipient player filter `PlayerFilter.any` in
`matchTriggerPlayerFilter` checks `g.stillInGame d` (live-player guard, `allowLost = false`)
for both `matchCtx? = none` and `matchCtx? = some mc`. -/
theorem matchTriggerPlayerFilter_poisonous_any (g : Game) (src : GameObject) (srcCtrl : PlayerId)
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

/-- CR 702.70a: When `eo.id = some src.id`, `post.findObject? src.id = some src`, and
`src.isOnBattlefield = true`, `resolveTriggerDamageSrc pre post eo` resolves directly to `src`. -/
theorem resolveTriggerDamageSrc_live_on_battlefield_po (pre : GameSnapshot) (post : Game)
    (eo : EventObject) (src : GameObject) (heo : eo.id = some src.id)
    (hfind : post.findObject? src.id = some src) (hbf : src.isOnBattlefield = true) :
    resolveTriggerDamageSrc pre post eo = src := by
  have hph : src.status.phasedOut = false := by
    unfold GameObject.isOnBattlefield at hbf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbf
    exact hbf.2
  unfold resolveTriggerDamageSrc
  simp [heo, hfind, hbf, hph, Option.filter]

/-- CR 702.70a / CR 113.7a: When `eo` is a full event snapshot with `eo.id = some sid` and `sid`
is no longer present in `post`, `resolveTriggerDamageSrc pre post eo` falls back to
`damageSourceObjectFromLki eo` whose `.id = sid`. -/
theorem resolveTriggerDamageSrc_departed_lki_id_po (pre : GameSnapshot) (post : Game)
    (eo : EventObject) (sid : ObjectId) (heo : eo.id = some sid)
    (hfull : isFullEventSnapshot eo = true) (hnone : post.findObject? sid = none) :
    (resolveTriggerDamageSrc pre post eo).id = sid := by
  unfold resolveTriggerDamageSrc
  simp [heo, hnone, hfull, damageSourceObjectFromLki, lkiEventObjectAsGameObject]

/-- CR 702.70a / CR 510.2 / CR 603.2c: `matchAtomicPattern` on `poisonousTrigger n` delegates
directly to `matchDamageAndLifePattern` with `.perPlayerInBatch` grouping (without applying an
extra outer `applyBatchGrouping` pass). -/
theorem matchAtomicPattern_poisonous_eq_matchDamageAndLifePattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (n : Nat) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl
        (KeywordAbility.poisonousTrigger n) (KeywordAbility.poisonousTrigger n).pattern
        controlLostList matchCtx? =
      matchDamageAndLifePattern pre post batch src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        .unlimited matchCtx? := rfl

private theorem forIn_list_foldl_id_po {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

private theorem forIn_array_foldl_id_po {α β : Type} (xs : Array α) (init : β) (f : β → α → β) :
    (forIn xs init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (xs.foldl f init) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact forIn_list_foldl_id_po xs.toList init f

private abbrev PoMatchedRow := Nat × GameObject × Option GameObject × Option PlayerId × DamagePacket

private def poisonousPktStep (pre : GameSnapshot) (post : Game) (src : GameObject) (eIdx : Nat)
    (matched : Array PoMatchedRow) (pkt : DamagePacket) : Array PoMatchedRow :=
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

private def poisonousEventStep (pre : GameSnapshot) (post : Game) (src : GameObject) (eIdx : Nat)
    (matched : Array PoMatchedRow) (e : GameEvent) : Array PoMatchedRow :=
  match e.change with
  | .rules (.damage (.dealt pkts)) => pkts.foldl (poisonousPktStep pre post src eIdx) matched
  | _ => matched

private def poisonousCollectMatches (pre : GameSnapshot) (post : Game) (batch : Array GameEvent)
    (src : GameObject) : Array PoMatchedRow :=
  (List.range' 0 batch.size 1).foldl (fun matched i =>
    match batch[i]? with
    | some e => poisonousEventStep pre post src i matched e
    | none => matched) #[]

private def poisonousGroupStep (matched : Array PoMatchedRow)
    (st : Array PlayerId × Array TriggerMatchPayload) (row : PoMatchedRow) :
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

private def poisonousGroupPerPlayer (matched : Array PoMatchedRow) : Array TriggerMatchPayload :=
  if matched.isEmpty then #[]
  else (matched.foldl (poisonousGroupStep matched) (#[], #[])).2

private theorem matchDamageAndLifePattern_poisonous_eq_spec (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) :
    matchDamageAndLifePattern pre post batch src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? =
      poisonousGroupPerPlayer (poisonousCollectMatches pre post batch src) := by
  have hnotAny : (match ObjectPred.sameAs .this with | .all ps => ps.isEmpty | _ => false) = false := rfl
  have hpredEq : ∀ (dmgSrc : GameObject),
      post.evalTriggerPred src srcCtrl dmgSrc (.sameAs .this) none matchCtx? =
        (src.id == dmgSrc.id) := fun dmgSrc =>
    evalTriggerPred_poisonous_sameAs_this post src srcCtrl dmgSrc none matchCtx?
  have hpfEq : ∀ (d : PlayerId),
      (post.stillInGame d && post.matchTriggerPlayerFilter src srcCtrl .any d none matchCtx?) =
        post.stillInGame d := fun d => by
    rw [matchTriggerPlayerFilter_poisonous_any post src srcCtrl d none matchCtx?]
    exact Bool.and_self _
  have hpktBody : ∀ (eIdx : Nat) (pkts : Array DamagePacket) (acc : Array PoMatchedRow),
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
        pure (pkts.foldl (poisonousPktStep pre post src eIdx) acc) := by
    intro eIdx pkts acc
    rw [← forIn_array_foldl_id_po pkts acc (poisonousPktStep pre post src eIdx)]
    congr 1
    funext pkt matched
    simp only [Option.all_none, Bool.and_true, Bool.not_true, Bool.false_or, Bool.not_false,
      hpredEq]
    unfold poisonousPktStep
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
      (forIn (m := Id) (List.range' 0 batch.size 1) (#[] : Array PoMatchedRow) fun eIdx matched =>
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
        pure (poisonousCollectMatches pre post batch src) := by
    unfold poisonousCollectMatches
    rw [← forIn_list_foldl_id_po]
    congr 1
    funext eIdx matched
    cases hbe : batch[eIdx]? with
    | none => rfl
    | some e =>
      dsimp only [poisonousEventStep]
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
  have hnoRo : ∀ row ∈ poisonousCollectMatches pre post batch src, row.2.2.1 = none := by
    have hpkt : ∀ eIdx (pkts : Array DamagePacket) (acc : Array PoMatchedRow),
        (∀ r ∈ acc, r.2.2.1 = none) →
        ∀ r ∈ pkts.foldl (poisonousPktStep pre post src eIdx) acc, r.2.2.1 = none := by
      intro eIdx pkts acc hacc
      rw [← Array.foldl_toList]
      induction pkts.toList generalizing acc with
      | nil => exact hacc
      | cons pkt rest ih =>
        apply ih
        intro r hr
        unfold poisonousPktStep at hr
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
    unfold poisonousCollectMatches
    suffices ∀ (idxs : List Nat) (acc : Array PoMatchedRow),
        (∀ r ∈ acc, r.2.2.1 = none) →
        ∀ r ∈ idxs.foldl (fun matched i =>
          match batch[i]? with
          | some e => poisonousEventStep pre post src i matched e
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
        unfold poisonousEventStep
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
  have hgroup : ∀ (matched : Array PoMatchedRow),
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
        pure (let r := matched.foldl (poisonousGroupStep matched) (#[], #[]); (r.1, #[], r.2)) := by
    intro matched hmr
    rw [← Array.forIn_toList, ← Array.foldl_toList]
    suffices ∀ (xs : List PoMatchedRow) (st2 : Array PlayerId × Array TriggerMatchPayload),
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
          pure (let r := xs.foldl (poisonousGroupStep matched) st2; (r.1, #[], r.2)) by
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
          pure (ForInStep.yield (let r := poisonousGroupStep matched st2 row; (r.1, #[], r.2))) := by
        unfold poisonousGroupStep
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
      exact ih (poisonousGroupStep matched st2 row) hrest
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
  unfold poisonousGroupPerPlayer
  cases hemp : (poisonousCollectMatches pre post batch src).isEmpty with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hbind _ _ _ (hgroup _ hnoRo)

private theorem poisonousCollectMatches_singleton_damagedPlayer (pre : GameSnapshot) (post : Game)
    (src : GameObject) (turn : Nat) (eo : EventObject) (d : PlayerId) (amt : Nat)
    (combat : Bool) (cause : EventCause) :
    poisonousCollectMatches pre post #[GameEvent.damagedPlayer turn eo d amt combat cause] src =
      let dmgSrc := resolveTriggerDamageSrc pre post eo
      if amt > 0 && combat && (src.id == dmgSrc.id) && post.stillInGame d then
        #[(0, dmgSrc, none, some d,
          { source := eo, recipient := .player d, amount := amt, combat := combat })]
      else #[] := by
  unfold poisonousCollectMatches poisonousEventStep poisonousPktStep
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

/-- CR 702.70a / CR 603.2: When `src` deals ANY positive amount (`amt > 0`) of combat damage
(`combat = true`) to a living player `d` (`post.stillInGame d = true`), `matchDamageAndLifePattern`
for Poisonous produces exactly one trigger payload with `causeController = some d` and
`groupPlayer? = some d` (completely independent of how large `amt` is). -/
theorem matchDamageAndLifePattern_poisonous_singleton_combat_hit (pre : GameSnapshot) (post : Game)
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
  rw [matchDamageAndLifePattern_poisonous_eq_spec, poisonousCollectMatches_singleton_damagedPlayer]
  have hcond : (decide (amt > 0) && true &&
      (src.id == (resolveTriggerDamageSrc pre post eo).id) && post.stillInGame d) = true := by
    simp [hamt, hsrc, hlive]
  dsimp only
  rw [hcond]
  simp only [↓reduceIte]
  unfold poisonousGroupPerPlayer
  have hemp : (#[(0, resolveTriggerDamageSrc pre post eo, (none : Option GameObject), some d,
      ({ source := eo, recipient := .player d, amount := amt, combat := true } : DamagePacket))]).isEmpty = false := rfl
  rw [hemp]
  simp only [Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil]
  unfold poisonousGroupStep
  simp

/-- CR 120.8 / CR 702.70a: Zero-amount combat damage (`amt = 0`) does NOT trigger Poisonous. -/
theorem matchDamageAndLifePattern_poisonous_zero_damage_empty (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject) (d : PlayerId)
    (cause : EventCause) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) :
    matchDamageAndLifePattern pre post #[GameEvent.damagedPlayer turn eo d 0 true cause]
        src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  rw [matchDamageAndLifePattern_poisonous_eq_spec, poisonousCollectMatches_singleton_damagedPlayer]
  rfl

/-- CR 702.70a: Noncombat damage (`combat = false`) dealt by `src` to a player does NOT trigger
Poisonous. -/
theorem matchDamageAndLifePattern_poisonous_noncombat_empty (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject) (d : PlayerId)
    (amt : Nat) (cause : EventCause) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) :
    matchDamageAndLifePattern pre post #[GameEvent.damagedPlayer turn eo d amt false cause]
        src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  rw [matchDamageAndLifePattern_poisonous_eq_spec, poisonousCollectMatches_singleton_damagedPlayer]
  simp [poisonousGroupPerPlayer]

/-- CR 702.70a: Under the live-player filter (`allowLost = false`), combat damage to a player no
longer in the game (`post.stillInGame d = false`) does NOT trigger Poisonous. -/
theorem matchDamageAndLifePattern_poisonous_departed_player_empty (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject) (d : PlayerId)
    (amt : Nat) (cause : EventCause) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx)
    (hdep : post.stillInGame d = false) :
    matchDamageAndLifePattern pre post #[GameEvent.damagedPlayer turn eo d amt true cause]
        src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  rw [matchDamageAndLifePattern_poisonous_eq_spec, poisonousCollectMatches_singleton_damagedPlayer]
  simp [hdep, poisonousGroupPerPlayer]

/-- CR 702.70a: Combat damage dealt to a player by a DIFFERENT creature
(`(resolveTriggerDamageSrc pre post eo).id ≠ src.id`) does NOT trigger `src`'s Poisonous. -/
theorem matchDamageAndLifePattern_poisonous_other_source_empty (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject) (d : PlayerId)
    (amt : Nat) (cause : EventCause) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx)
    (hne : (resolveTriggerDamageSrc pre post eo).id ≠ src.id) :
    matchDamageAndLifePattern pre post #[GameEvent.damagedPlayer turn eo d amt true cause]
        src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  rw [matchDamageAndLifePattern_poisonous_eq_spec, poisonousCollectMatches_singleton_damagedPlayer]
  have hbeq : (src.id == (resolveTriggerDamageSrc pre post eo).id) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact hne (beq_iff_eq.mp h).symm
  simp [hbeq, poisonousGroupPerPlayer]

/-- CR 702.70a: Combat damage dealt to a non-player recipient (creature, planeswalker, or battle:
`DamageRecipient.permanent eoRec` or `DamageRecipient.battle eoRec`) does NOT trigger Poisonous. -/
theorem matchDamageAndLifePattern_poisonous_nonplayer_recipient_empty (pre : GameSnapshot)
    (post : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (pkt : DamagePacket) (cause : EventCause) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx)
    (hnonPl : ∀ d, pkt.recipient ≠ .player d) :
    matchDamageAndLifePattern pre post
        #[GameEvent.rules turn (.damage (.dealt #[pkt])) cause]
        src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  rw [matchDamageAndLifePattern_poisonous_eq_spec]
  have hcoll : poisonousCollectMatches pre post
      #[GameEvent.rules turn (.damage (.dealt #[pkt])) cause] src = #[] := by
    unfold poisonousCollectMatches poisonousEventStep poisonousPktStep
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

/-- CR 702.70a: Any singleton batch whose event is NOT a `.rules (.damage (.dealt _))` event
(such as `attackersDeclared`, `blockersDeclared`, `becameBlocked`, `remainedUnblocked`,
`LifeEvent.lost`, or `DamageEvent.prevented`) produces `#[]` for Poisonous. -/
theorem matchDamageAndLifePattern_poisonous_non_damage_empty (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (e : GameEvent) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx)
    (hnd : ∀ pkts, e.change ≠ .rules (.damage (.dealt pkts))) :
    matchDamageAndLifePattern pre post #[e] src srcCtrl .perPlayerInBatch
        (.damageDealt (.sameAs .this) (.player .any) (combatOnly := true))
        limit matchCtx? = #[] := by
  rw [matchDamageAndLifePattern_poisonous_eq_spec]
  have hcoll : poisonousCollectMatches pre post #[e] src = #[] := by
    unfold poisonousCollectMatches poisonousEventStep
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

/-- CR 510.2 / CR 603.2c / CR 702.70a: Multiple simultaneous combat-damage packets from `src` to the
SAME living player `d` in one batch coalesce under `.perPlayerInBatch` into a single trigger
payload for `d` with `causeController = some d` and `groupPlayer? = some d`. -/
theorem matchDamageAndLifePattern_poisonous_same_player_coalesces (pre : GameSnapshot) (post : Game)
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
  have hspec : hits = poisonousGroupPerPlayer (poisonousCollectMatches pre post
      #[GameEvent.rules turn (.damage (.dealt #[pkt1, pkt2])) cause] src) :=
    matchDamageAndLifePattern_poisonous_eq_spec pre post _ src srcCtrl limit matchCtx?
  have hcoll : poisonousCollectMatches pre post
      #[GameEvent.rules turn (.damage (.dealt #[pkt1, pkt2])) cause] src =
      #[(0, resolveTriggerDamageSrc pre post eo1, none, some d, pkt1),
        (0, resolveTriggerDamageSrc pre post eo2, none, some d, pkt2)] := by
    unfold poisonousCollectMatches poisonousEventStep poisonousPktStep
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
  unfold poisonousGroupPerPlayer
  have hemp : (#[(0, resolveTriggerDamageSrc pre post eo1, (none : Option GameObject), some d, pkt1),
      (0, resolveTriggerDamageSrc pre post eo2, none, some d, pkt2)]).isEmpty = false := rfl
  rw [hemp]
  simp only [Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil]
  unfold poisonousGroupStep
  simp

/-- CR 510.2 / CR 603.2c / CR 702.70a: Simultaneous combat-damage packets from `src` to two
DISTINCT living players `d1 ≠ d2` in one batch produce two separate trigger payloads—one for `d1`
and one for `d2`—each carrying its own `causeController` and `groupPlayer?`. -/
theorem matchDamageAndLifePattern_poisonous_distinct_players (pre : GameSnapshot) (post : Game)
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
  have hspec : hits = poisonousGroupPerPlayer (poisonousCollectMatches pre post
      #[GameEvent.rules turn (.damage (.dealt #[pkt1, pkt2])) cause] src) :=
    matchDamageAndLifePattern_poisonous_eq_spec pre post _ src srcCtrl limit matchCtx?
  have hcoll : poisonousCollectMatches pre post
      #[GameEvent.rules turn (.damage (.dealt #[pkt1, pkt2])) cause] src =
      #[(0, resolveTriggerDamageSrc pre post eo1, none, some d1, pkt1),
        (0, resolveTriggerDamageSrc pre post eo2, none, some d2, pkt2)] := by
    unfold poisonousCollectMatches poisonousEventStep poisonousPktStep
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
  unfold poisonousGroupPerPlayer
  have hemp : (#[(0, resolveTriggerDamageSrc pre post eo1, (none : Option GameObject), some d1, pkt1),
      (0, resolveTriggerDamageSrc pre post eo2, none, some d2, pkt2)]).isEmpty = false := rfl
  rw [hemp]
  simp only [Bool.false_eq_true, ↓reduceIte, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil]
  unfold poisonousGroupStep
  have hbeq12 : (some d1 == some d2) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact hne (Option.some.inj (beq_iff_eq.mp h))
  have hbeq21 : (some d2 == some d1) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact hne (Option.some.inj (beq_iff_eq.mp h)).symm
  simp [Ne.symm hne, hbeq12, hbeq21]

private theorem mem_poisonousPktStep_sound (pre : GameSnapshot) (post : Game) (src : GameObject)
    (eIdx : Nat) (pkts : Array DamagePacket) (init : Array PoMatchedRow)
    (row : PoMatchedRow)
    (hmem : row ∈ pkts.foldl (poisonousPktStep pre post src eIdx) init) :
    row ∈ init ∨
      ∃ pkt ∈ pkts,
        pkt.amount > 0 ∧ pkt.combat = true ∧
        (resolveTriggerDamageSrc pre post pkt.source).id = src.id ∧
        ∃ d, pkt.recipient = .player d ∧ post.stillInGame d = true ∧
          row = (eIdx, resolveTriggerDamageSrc pre post pkt.source, none, some d, pkt) := by
  rw [← Array.foldl_toList] at hmem
  suffices ∀ (xs : List DamagePacket) (acc : Array PoMatchedRow),
      row ∈ xs.foldl (poisonousPktStep pre post src eIdx) acc →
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
    · unfold poisonousPktStep at hstep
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

private theorem mem_poisonousCollectMatches_sound (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (src : GameObject) (row : PoMatchedRow)
    (hmem : row ∈ poisonousCollectMatches pre post batch src) :
    ∃ e ∈ batch, ∃ pkts, e.change = .rules (.damage (.dealt pkts)) ∧
      ∃ pkt ∈ pkts,
        pkt.amount > 0 ∧ pkt.combat = true ∧
        (resolveTriggerDamageSrc pre post pkt.source).id = src.id ∧
        ∃ d, pkt.recipient = .player d ∧ post.stillInGame d = true ∧
          row.2.2.2.1 = some d := by
  unfold poisonousCollectMatches at hmem
  suffices ∀ (idxs : List Nat) (acc : Array PoMatchedRow),
      row ∈ idxs.foldl (fun matched i =>
        match batch[i]? with
        | some e => poisonousEventStep pre post src i matched e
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
        unfold poisonousEventStep at hstep
        cases hch : e.change with
        | engine _ => rw [hch] at hstep; exact Or.inl hstep
        | rules r =>
          cases r with
          | damage dg =>
            cases dg with
            | dealt pkts =>
              rw [hch] at hstep
              dsimp only at hstep
              rcases mem_poisonousPktStep_sound pre post src i pkts acc row hstep with hacc | ⟨pkt, hpkt, hamt, hcmb, hsid, d, hrec, hlive, hrow⟩
              · exact Or.inl hacc
              · refine Or.inr ⟨e, heMem, pkts, hch, pkt, hpkt, hamt, hcmb, hsid, d, hrec, hlive, ?_⟩
                rw [hrow]
            | _ => rw [hch] at hstep; exact Or.inl hstep
          | _ => rw [hch] at hstep; exact Or.inl hstep
    · exact Or.inr hfound

/-- CR 702.70a / CR 120.8 / CR 510.2 / CR 603.2c: Soundness across ANY batch: every
`TriggerMatchPayload` produced by `matchDamageAndLifePattern` for Poisonous carries a living
player `d` (`causeController = some d`, `groupPlayer? = some d`, `post.stillInGame d = true`) who
was dealt positive combat damage (`pkt.amount > 0`, `pkt.combat = true`) by `src` in `batch`. -/
theorem matchDamageAndLifePattern_poisonous_sound (pre : GameSnapshot) (post : Game)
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
  rw [matchDamageAndLifePattern_poisonous_eq_spec] at hmem
  unfold poisonousGroupPerPlayer at hmem
  let matched := poisonousCollectMatches pre post batch src
  change hit ∈ (if matched.isEmpty then #[] else (matched.foldl (poisonousGroupStep matched) (#[], #[])).2) at hmem
  by_cases hemp : matched.isEmpty = true
  · simp [hemp] at hmem
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hmem
    rw [← Array.foldl_toList] at hmem
    suffices ∀ (rows : List PoMatchedRow) (st : Array PlayerId × Array TriggerMatchPayload),
        (∀ r ∈ rows, r ∈ matched) →
        hit ∈ (rows.foldl (poisonousGroupStep matched) st).2 →
          hit ∈ st.2 ∨
            ∃ d, hit.causeController = some d ∧ hit.groupPlayer? = some d ∧
              ∃ r ∈ matched, r.2.2.2.1 = some d by
      rcases this matched.toList (#[], #[]) (fun r hr => Array.mem_toList_iff.mp hr) hmem with h0 | ⟨d, hcc, hgp, r, hr, hrd⟩
      · simp at h0
      · rcases mem_poisonousCollectMatches_sound pre post batch src r hr with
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
      · unfold poisonousGroupStep at hstep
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

/-! ### 6. CR 702.70a–b / CR 113.6 / CR 508.3a / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d — Zone Scope, Unconditional Firing, Trigger Doubling & Departed-Player Filtering -/

/-- CR 113.6 / CR 702.70a: `poisonousTrigger n` is active exclusively on the battlefield. -/
theorem poisonousTrigger_activeZones_contains_iff (n : Nat) (zk : ZoneKind) :
    (KeywordAbility.poisonousTrigger n).activeZones.contains zk = true ↔ zk = .battlefield := by
  unfold KeywordAbility.poisonousTrigger Array.contains
  dsimp only
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases zk <;> decide

/-- CR 603.4 / CR 702.70a: `poisonousTrigger n` has no intervening-if clause, no outer `whenCond`,
and no optional-once-per-turn cap, so `triggerConditionHolds` is unconditionally `true`. -/
theorem triggerConditionHolds_poisonous (g : Game) (controller : PlayerId) (n : Nat)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller (KeywordAbility.poisonousTrigger n) cause source
      causeController = true := by
  simp [triggerConditionHolds, KeywordAbility.poisonousTrigger, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.70a: `extraTriggerCopies` returns `0` for any non-battlefield, non-emblem
source. -/
theorem extraTriggerCopies_nonBattlefield_zero_po (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hnotSpell : (source.zone == .stack && source.abilityEffect.isNone && source.triggeredAbility.isNone) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 := by
  unfold extraTriggerCopies
  simp [hnotBf, hnotEmb, hnotSpell]

private theorem activeEffects_extraTrigger_zero_po (g : Game) (source : GameObject)
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.activeEffects.foldl (fun acc (_, eff) =>
      match eff with
      | .gameRule (.extraTrigger oid ex) d =>
        if oid == source.id && g.durationActive d then acc + ex else acc
      | _ => acc) 0 = 0 := by
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List (EffectId × ContinuousEffect)),
      (∀ p ∈ xs, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) →
      xs.foldl (fun acc (_, eff) =>
        match eff with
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

/-- CR 508.3a / CR 603.2d / CR 702.70a: An attack-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount thisCombatOnly)) incEmb)`)
contributes `0` extra trigger copies when the triggering event is combat damage
(`GameEvent.damagedPlayer ... true`)—because Poisonous is a combat-damage trigger, NOT an attack
trigger. -/
theorem extraTriggerCopies_damagedPlayer_attackDoubler_zero (g : Game) (controller : PlayerId)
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

/-- CR 603.2d / CR 702.70a: A noncombat-damage-only doubler static
(`.trigger (.extraTrigger sc extra (some (.dealtDamage false true minAmt srcPred?)) incEmb)`)
contributes `0` extra trigger copies when the triggering event is combat damage
(`GameEvent.damagedPlayer ... true`). -/
theorem extraTriggerCopies_damagedPlayer_noncombatDoubler_zero (g : Game) (controller : PlayerId)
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

/-- CR 603.2d / CR 702.70a: A combat-damage trigger doubler static
(`.trigger (.extraTrigger sc extra (some (.dealtDamage true false minAmt srcPred?)) incEmb)`)
adds at least `extra` extra trigger copies when `source` deals `amt ≥ minAmt` combat damage and
matches `sc` and `srcPred?`. -/
theorem extraTriggerCopies_damagedPlayer_combatDoubler_adds (g : Game) (controller : PlayerId)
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

/-- CR 603.2d / CR 702.70a: An event-agnostic permanent trigger doubler static
(`.trigger (.extraTrigger sc extra none incEmb)`) whose scope matches battlefield permanent
`source` adds at least `extra` extra trigger copies for Poisonous. -/
theorem extraTriggerCopies_poisonous_unfilteredDoubler_adds (g : Game)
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

/-- CR 603.2d / CR 702.70a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies to `g.extraTriggerCopies`
for a battlefield permanent `source`. -/
theorem extraTriggerCopies_poisonous_activeEffect_adds (g : Game)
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

/-- CR 800.4d / CR 702.70a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when
all candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop_po (g : Game) (wts : Array WaitingTrigger)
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
theorem mem_battlefield_iff_po (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 110.1 / CR 702.26b: Phased-out permanents are excluded from `g.battlefield`. -/
theorem not_mem_battlefield_of_phasedOut_po (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_po]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

/-! ### 7. CR 702.70a–b / CR 113.7a / CR 115.10a / CR 400.7 / CR 603.3 — Stack Binding & `execPlayer` Resolution -/

private theorem mem_putObject_objects_po (g : Game) (o : GameObject) :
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

/-- CR 702.70a / CR 603.3: Putting a Poisonous triggered ability onto the stack via
`applyTriggerQueueEvent` with `spec.triggerCauseController = some d` and
`spec.triggerCausePlayers = #[]` places a fresh stack object recording
`triggerCauseController = some d` and `triggerCausePlayers = #[]`. -/
theorem applyTriggerQueueEvent_putOnStack_poisonous_causeController (g : Game)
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
  refine ⟨_, mem_putObject_objects_po g _, rfl, rfl, hcc, hcp⟩

private theorem foldl_damagedPlayer_append_nonDamaged (xs ys : Array (TriggerPlayerRole × PlayerId))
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

/-- CR 702.70a / CR 113.7a / CR 400.7: When a resolving Poisonous triggered ability stack object
`abObj` carries `triggerCausePlayers = #[]` and `triggerCauseController = some d`,
`buildUnifiedInterpCtx` binds `(.damagedPlayer, d)` into `ctx.triggerPlayers` so
`EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer)` evaluates to `#[d]`—
reading only `abObj`'s recorded trigger-player metadata, independently of the source object after
the ability is on the stack. -/
theorem evalPlayer_buildUnifiedInterpCtx_poisonous_damagedPlayer (g : Game)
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
  refine (foldl_damagedPlayer_append_nonDamaged _ #[(.damagedPlayer, d)] (hprefix _)).trans ?_
  rw [← Array.foldl_toList]
  simp [EvalExpr.pushUnique]
  rfl

/-- CR 702.70a: The instruction body of `poisonousTrigger n` is
`.player (.giveCounters (.triggerPlayer .damagedPlayer) .poison (.const (Int.ofNat n)))`. -/
theorem poisonousTrigger_body_eq (n : Nat) :
    (KeywordAbility.poisonousTrigger n).effect.body =
      .player (.giveCounters (.triggerPlayer .damagedPlayer) .poison (.const (Int.ofNat n))) := rfl

/-- CR 702.70a: Resolving `Poisonous 0`'s `PlayerOp` returns `(g, none, #[])` with zero events
recorded and zero poison counters given (regardless of who was damaged). -/
theorem execPlayer_poisonous_zero (g : Game) (ctx : InterpCtx) :
    execPlayer g ctx
      (.giveCounters (.triggerPlayer .damagedPlayer) .poison (.const (Int.ofNat 0))) =
      (g, none, #[]) := rfl

/-- CR 702.70a / CR 113.7a / CR 115.10a / CR 400.7: Resolving `Poisonous n` (`n > 0`) when
`EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer) = #[d]` and `d` is still
in the game (`g.stillInGame d = true`) records
`GameEvent.playerCounters g.turnNumber d .poison (.put n) (byPlayer := some ctx.controller) (cause := interpCause g ctx)`,
logs the counter gain, and returns `StepOutcome`
`{ players := #[d], countersChanged := Int.ofNat n, succeeded := true }` with zero continuation
frames—independent of the combat damage amount and reading only `ctx` and `g.stillInGame d`. -/
theorem execPlayer_poisonous_living (g : Game) (ctx : InterpCtx) (d : PlayerId) (n : Nat)
    (hn : n > 0)
    (heval : EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer) = #[d])
    (hlive : g.stillInGame d = true)
    (hmod : g.modifyPlayerCountersToPut d .poison n (some ctx.controller) (interpCause g ctx) = n)
    (hnoCap : g.hasCapPlayerCountersOncePerTurn d .poison = false := by rfl) :
    execPlayer g ctx
      (.giveCounters (.triggerPlayer .damagedPlayer) .poison (.const (Int.ofNat n))) =
      let cause := interpCause g ctx
      let g' := (g.record (GameEvent.playerCounters g.turnNumber d .poison (.put n)
        (byPlayer := some ctx.controller) (cause := cause)))
        |>.logMsg s!"{g.playerName d} gets {CounterKind.poison.countersPhrase n}"
      (g', some { players := #[d], countersChanged := Int.ofNat n, succeeded := true }, #[]) := by
  have hne0 : (n == 0) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have := beq_iff_eq.mp h
    omega
  have hnoCapArr : ((EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer)).filter g.stillInGame).any
      (fun p => g.hasCapPlayerCountersOncePerTurn p .poison && !g.playerCantGetCounters p .poison) = false := by
    simp [heval, hlive, hnoCap]
  rw [execPlayer_giveCounters_const _ _ _ _ _ hnoCapArr]
  simp only [hne0, Bool.false_eq_true, ↓reduceIte, heval]
  have hfilt : (#[d] : Array PlayerId).filter g.stillInGame = #[d] := by
    simp [hlive]
  rw [hfilt]
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, hmod, hne0, Bool.false_eq_true, ↓reduceIte,
    Nat.zero_add, decide_eq_true_eq.mpr hn]

/-- CR 702.70a: Under the live-player filter (`g.stillInGame`), resolving `Poisonous n` (`n > 0`)
when the damaged player `d` has already lost or left the game (`g.stillInGame d = false`) records
ZERO events and leaves `g` unchanged. -/
theorem execPlayer_poisonous_departed (g : Game) (ctx : InterpCtx) (d : PlayerId) (n : Nat)
    (hn : n > 0)
    (heval : EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer) = #[d])
    (hdep : g.stillInGame d = false) :
    execPlayer g ctx
      (.giveCounters (.triggerPlayer .damagedPlayer) .poison (.const (Int.ofNat n))) =
      (g, some { players := #[], countersChanged := 0, succeeded := false }, #[]) := by
  have hne0 : (n == 0) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have := beq_iff_eq.mp h
    omega
  have hnoCapArr : ((EvalExpr.evalPlayer g (interpEnv g ctx) (.triggerPlayer .damagedPlayer)).filter g.stillInGame).any
      (fun p => g.hasCapPlayerCountersOncePerTurn p .poison && !g.playerCantGetCounters p .poison) = false := by
    simp [heval, hdep]
  rw [execPlayer_giveCounters_const _ _ _ _ _ hnoCapArr]
  simp only [hne0, Bool.false_eq_true, ↓reduceIte, heval]
  have hfilt : (#[d] : Array PlayerId).filter g.stillInGame = #[] := by
    simp [hdep]
  rw [hfilt]
  simp

/-! ### 8. CR 702.70a–b / CR 104.3d / CR 704.5c / CR 704.6b / CR 810.8a,d / CR 810.10 — Poison Counter Reducer, Additive Multi-Instance Accumulation & Poison-Loss SBA -/

private theorem find?_filter_ne_poison (xs : List (CounterKind × Nat)) :
    (xs.filter (fun p => p.1 != CounterKind.poison)).find? (·.1 == CounterKind.poison) = none := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.filter_cons]
    cases hne : (p.1 != CounterKind.poison) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih
    | true =>
      simp only [↓reduceIte, List.find?_cons]
      have heqFalse : (p.1 == CounterKind.poison) = false := by
        cases h1 : (p.1 == CounterKind.poison) <;> simp_all [bne]
      rw [heqFalse]
      exact ih

private theorem find?_append_none {α : Type} (xs ys : List α) (p : α → Bool)
    (h : xs.find? p = none) :
    (xs ++ ys).find? p = ys.find? p := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.find?_cons] at h
    cases hx : p x with
    | true => simp [hx] at h
    | false =>
      rw [hx] at h
      simp only [List.cons_append, List.find?_cons, hx]
      exact ih h

/-- CR 702.70a: Setting a player's `.poison` counter count via `Player.setCounter`
yields exact `pl.poison = count`. -/
theorem Player.poison_setCounter_poison (pl : Player) (count : Nat) :
    (pl.setCounter .poison count).poison = count := by
  unfold Player.poison Player.counterCount Player.setCounter
  dsimp only
  cases count with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [← Array.find?_toList, Array.toList_filter, find?_filter_ne_poison]
  | succ k =>
    have hne : (Nat.succ k == 0) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.find?_toList, Array.toList_push, Array.toList_filter,
      find?_append_none _ _ _ (find?_filter_ne_poison pl.counters.toList)]
    rfl

/-- CR 702.70a: Setting a player's `.poison` counter count leaves `pl.life`, `pl.id`,
`pl.lost`, `pl.leftTheGame`, and `pl.teammate` completely unchanged. -/
theorem Player.fields_setCounter_poison (pl : Player) (count : Nat) :
    (pl.setCounter .poison count).life = pl.life ∧
    (pl.setCounter .poison count).id = pl.id ∧
    (pl.setCounter .poison count).lost = pl.lost ∧
    (pl.setCounter .poison count).leftTheGame = pl.leftTheGame ∧
    (pl.setCounter .poison count).teammate = pl.teammate := by
  unfold Player.setCounter
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.70a: Applying `applyPermanentCounterEvent` for `.player p` `.poison`
`(.put n)` with `hp : p.idx < g.players.size` adds exact `n` poison counters to player `p`,
preserves `g.players.size`, leaves every other player's poison count unchanged, leaves EVERY
player's `life` unchanged, and preserves every player's `id`, `lost`, `leftTheGame`, and
`teammate`. -/
theorem applyPermanentCounterEvent_player_poison_put (g : Game) (p : PlayerId) (n : Nat)
    (evIdx? : Option Nat) (hp : p.idx < g.players.size) :
    let g' := g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?
    g'.players.size = g.players.size ∧
    (g'.players[p.idx]'(by simp [g', applyPermanentCounterEvent, hp])).poison =
      (g.players[p.idx]'hp).poison + n ∧
    (∀ (j : Nat) (hj : j < g.players.size), j ≠ p.idx →
      (g'.players[j]'(by simp [g', applyPermanentCounterEvent, hp, hj])).poison =
        (g.players[j]'hj).poison) ∧
    (∀ (j : Nat) (hj : j < g.players.size),
      (g'.players[j]'(by simp [g', applyPermanentCounterEvent, hp, hj])).life =
        (g.players[j]'hj).life ∧
      (g'.players[j]'(by simp [g', applyPermanentCounterEvent, hp, hj])).id =
        (g.players[j]'hj).id ∧
      (g'.players[j]'(by simp [g', applyPermanentCounterEvent, hp, hj])).lost =
        (g.players[j]'hj).lost ∧
      (g'.players[j]'(by simp [g', applyPermanentCounterEvent, hp, hj])).leftTheGame =
        (g.players[j]'hj).leftTheGame ∧
      (g'.players[j]'(by simp [g', applyPermanentCounterEvent, hp, hj])).teammate =
        (g.players[j]'hj).teammate) := by
  intro g'
  have hdef : g' = { g with
      players := g.players.set p.idx
        ((g.players[p.idx]'hp).setCounter .poison ((g.players[p.idx]'hp).poison + n)) hp } := by
    unfold g' applyPermanentCounterEvent
    simp [hp, Player.poison]
  refine ⟨by simp [hdef], ?_, ?_, ?_⟩
  · simp only [hdef, Array.getElem_set_self]
    exact Player.poison_setCounter_poison _ _
  · intro j hj hne
    simp only [hdef]
    rw [Array.getElem_set_ne]
    omega
  · intro j hj
    by_cases hjeq : j = p.idx
    · subst hjeq
      simp only [hdef, Array.getElem_set_self]
      exact Player.fields_setCounter_poison _ _
    · simp only [hdef]
      have hne' : p.idx ≠ j := Ne.symm hjeq
      have heq : (g.players.set p.idx
          ((g.players[p.idx]'hp).setCounter .poison ((g.players[p.idx]'hp).poison + n)) hp)[j]'(by simp [hj]) =
          g.players[j]'hj := Array.getElem_set_ne hp hj hne'
      rw [heq]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.70a: Applying `Game.applyChange` on
`(GameEvent.playerCounters turn p .poison (.put n) byPlayer cause).change` reduces directly to
`applyPermanentCounterEvent (.player p) .poison (.put n)`. -/
theorem applyChange_playerCounters_poison_put (g : Game) (turn : Nat) (p : PlayerId) (n : Nat)
    (byPlayer : Option PlayerId) (cause : EventCause) (evIdx? : Option Nat) :
    g.applyChange (GameEvent.playerCounters turn p .poison (.put n) byPlayer cause).change evIdx? =
      g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx? := rfl

/-- CR 702.70b: Resolving multiple Poisonous instances with values `ns : List Nat`
against player `p` accumulates `ns.sum` total poison counters on `p`, while preserving
`players.size`, every other player's poison count, and every player's life total. -/
theorem applyPermanentCounterEvent_player_poison_foldl_multi (g : Game) (p : PlayerId)
    (ns : List Nat) (hp : p.idx < g.players.size) :
    let g' := ns.foldl (fun acc n => acc.applyPermanentCounterEvent (.player p) .poison (.put n) none) g
    ∃ hsz : g'.players.size = g.players.size,
      (g'.players[p.idx]'(hsz ▸ hp)).poison = (g.players[p.idx]'hp).poison + ns.sum ∧
      (∀ (j : Nat) (hj : j < g.players.size), j ≠ p.idx →
        (g'.players[j]'(hsz ▸ hj)).poison = (g.players[j]'hj).poison) ∧
      (∀ (j : Nat) (hj : j < g.players.size),
        (g'.players[j]'(hsz ▸ hj)).life = (g.players[j]'hj).life) := by
  induction ns generalizing g with
  | nil =>
    exact ⟨rfl, by simp, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | cons n rest ih =>
    simp only [List.foldl_cons, List.sum_cons]
    have h1 := applyPermanentCounterEvent_player_poison_put g p n none hp
    dsimp only at h1
    let g1 := g.applyPermanentCounterEvent (.player p) .poison (.put n) none
    have hp1 : p.idx < g1.players.size := h1.1.symm ▸ hp
    rcases ih g1 hp1 with ⟨hsz2, hpo2, hoth2, hlife2⟩
    refine ⟨hsz2.trans h1.1, ?_, ?_, ?_⟩
    · rw [hpo2, h1.2.1]
      omega
    · intro j hj hne
      have hj1 : j < g1.players.size := h1.1.symm ▸ hj
      rw [hoth2 j hj1 hne, h1.2.2.1 j hj hne]
    · intro j hj
      have hj1 : j < g1.players.size := h1.1.symm ▸ hj
      rw [hlife2 j hj1, (h1.2.2.2 j hj).1]

/-- CR 702.70b: Two resolved Poisonous instances (`Poisonous n` and `Poisonous m`) against player
`p` add exact `n + m` poison counters to `p`. -/
theorem applyPermanentCounterEvent_player_poison_pair (g : Game) (p : PlayerId) (n m : Nat)
    (hp : p.idx < g.players.size) :
    let g1 := g.applyPermanentCounterEvent (.player p) .poison (.put n) none
    let g2 := g1.applyPermanentCounterEvent (.player p) .poison (.put m) none
    ∃ hsz : g2.players.size = g.players.size,
      (g2.players[p.idx]'(hsz ▸ hp)).poison = (g.players[p.idx]'hp).poison + n + m := by
  rcases applyPermanentCounterEvent_player_poison_foldl_multi g p [n, m] hp with
    ⟨hsz, hpo, _, _⟩
  refine ⟨hsz, ?_⟩
  simpa [Nat.add_assoc] using hpo

private theorem array_forIn_eq_of_map_eq {α β γ : Type} (xs ys : Array α) (f : α → β)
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

private theorem array_filterMap_eq_of_map_eq {α β γ : Type} (xs ys : Array α) (f : α → β)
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

/-- CR 810.10 / CR 702.70a: Any two games with identical player-seat count, identical player `id`s,
and identical `teammate` fields have identical `Game.teamMembers q` for every player `q`. -/
theorem teamMembers_eq_of_same_teammates (g1 g2 : Game) (q : PlayerId)
    (hsz : g1.players.size = g2.players.size)
    (hid : ∀ (i : Nat) (h1 : i < g1.players.size),
      (g1.players[i]'h1).id = (g2.players[i]'(hsz ▸ h1)).id)
    (htm : ∀ (i : Nat) (h1 : i < g1.players.size),
      (g1.players[i]'h1).teammate = (g2.players[i]'(hsz ▸ h1)).teammate) :
    g1.teamMembers q = g2.teamMembers q :=
  TriggerCombatShared.teamMembers_eq_of_same_teammates g1 g2 q hsz hid htm

/-- CR 810.10 / CR 702.70a: Putting `n` poison counters on player `p` preserves `teamMembers q` for
every player `q`. -/
theorem teamMembers_applyPermanentCounterEvent_poison_put (g : Game) (p q : PlayerId) (n : Nat)
    (evIdx? : Option Nat) (hp : p.idx < g.players.size) :
    (g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?).teamMembers q =
      g.teamMembers q := by
  have h := applyPermanentCounterEvent_player_poison_put g p n evIdx? hp
  dsimp only at h
  exact teamMembers_eq_of_same_teammates _ g q h.1
    (fun i hi => (h.2.2.2 i (h.1 ▸ hi)).2.1)
    (fun i hi => (h.2.2.2 i (h.1 ▸ hi)).2.2.2.2)

/-- CR 104.3d / CR 704.5c: In a solo/FFA game where `g.teamMembers p = #[p]` and
`hp : p.idx < g.players.size`, `g.teamPoison p` equals `(g.players[p.idx]'hp).poison`. -/
theorem teamPoison_singleton_eq (g : Game) (p : PlayerId) (hp : p.idx < g.players.size)
    (htm : g.teamMembers p = #[p]) :
    g.teamPoison p = (g.players[p.idx]'hp).poison := by
  unfold teamPoison
  rw [htm, ← Array.foldl_toList]
  simp [hp]

/-- CR 810.10: In a Two-Headed Giant game where `g.teamMembers p = #[p, mate]` with
both seats in bounds, `g.teamPoison p` equals the sum of both teammates' poison counters
`(g.players[p.idx]).poison + (g.players[mate.idx]).poison`. -/
theorem teamPoison_twoHeadedGiant_eq (g : Game) (p mate : PlayerId)
    (hp : p.idx < g.players.size) (hm : mate.idx < g.players.size)
    (htm : g.teamMembers p = #[p, mate]) :
    g.teamPoison p = (g.players[p.idx]'hp).poison + (g.players[mate.idx]'hm).poison := by
  unfold teamPoison
  rw [htm, ← Array.foldl_toList]
  simp [hp, hm]

/-- CR 104.3d / CR 702.70a / CR 704.5c: In solo/FFA (`g.teamMembers p = #[p]`), giving player `p`
`n` poison counters increases `g.teamPoison p` by exact `n`. -/
theorem teamPoison_after_poison_put_solo (g : Game) (p : PlayerId) (n : Nat)
    (evIdx? : Option Nat) (hp : p.idx < g.players.size)
    (htm : g.teamMembers p = #[p]) :
    (g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?).teamPoison p =
      g.teamPoison p + n := by
  have h := applyPermanentCounterEvent_player_poison_put g p n evIdx? hp
  have htm' : (g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?).teamMembers p = #[p] := by
    rw [teamMembers_applyPermanentCounterEvent_poison_put g p p n evIdx? hp, htm]
  rw [teamPoison_singleton_eq _ p (h.1.symm ▸ hp) htm', teamPoison_singleton_eq g p hp htm]
  exact h.2.1

/-- CR 702.70a / CR 810.10: In Two-Headed Giant (`g.teamMembers p = #[p, mate]` with
`p.idx ≠ mate.idx`), giving player `p` `n` poison counters increases `g.teamPoison p` by exact `n`
while leaving `mate.poison` unchanged. -/
theorem teamPoison_after_poison_put_2hg (g : Game) (p mate : PlayerId) (n : Nat)
    (evIdx? : Option Nat) (hp : p.idx < g.players.size) (hm : mate.idx < g.players.size)
    (hne : mate.idx ≠ p.idx) (htm : g.teamMembers p = #[p, mate]) :
    let g' := g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?
    g'.teamPoison p = g.teamPoison p + n ∧
    (g'.players[mate.idx]'(by simp [g', applyPermanentCounterEvent, hp, hm])).poison =
      (g.players[mate.idx]'hm).poison := by
  intro g'
  have h := applyPermanentCounterEvent_player_poison_put g p n evIdx? hp
  dsimp only at h
  have htm' : g'.teamMembers p = #[p, mate] := by
    rw [teamMembers_applyPermanentCounterEvent_poison_put g p p n evIdx? hp, htm]
  have hp' : p.idx < g'.players.size := h.1.symm ▸ hp
  have hm' : mate.idx < g'.players.size := h.1.symm ▸ hm
  have hpoP : (g'.players[p.idx]'hp').poison = (g.players[p.idx]'hp).poison + n := h.2.1
  have hpoM : (g'.players[mate.idx]'hm').poison = (g.players[mate.idx]'hm).poison :=
    h.2.2.1 mate.idx hm hne
  refine ⟨?_, hpoM⟩
  rw [teamPoison_twoHeadedGiant_eq g' p mate hp' hm' htm',
    teamPoison_twoHeadedGiant_eq g p mate hp hm htm, hpoP, hpoM]
  omega

/-- CR 104.3d / CR 704.5c / CR 704.6b / CR 810.8d: The SBA poison-loss threshold formula in
`sbaApplyPlayerLosses` evaluates to `10` for a solo/FFA player (`teamSize = 1`) and `15` for a
Two-Headed Giant team (`teamSize = 2`). -/
theorem sba_poisonThreshold_solo_and_2hg :
    (if 1 ≤ 1 then 10 else 10 + 5 * (1 - 1)) = 10 ∧
    (if 2 ≤ 1 then 10 else 10 + 5 * (2 - 1)) = 15 := ⟨rfl, rfl⟩

private theorem syncBattlefieldControlChangesStep_preserves_fields (g2 : Game)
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

private theorem syncBattlefieldControlChanges_preserves_fields (g2 : Game) (c : GameChange)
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
    have h1 := syncBattlefieldControlChangesStep_preserves_fields g2 nonInitMatId? preBf evIdx? acc o
    have h2 := ih (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? acc o)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

private theorem applyChange_playerLost_fields (g : Game) (pid : PlayerId) (evIdx? : Option Nat) :
    let g' := g.applyChange (.rules (.player (.lost pid .poison))) evIdx?
    g'.turnNumber = g.turnNumber ∧
    g'.currentBatch = g.currentBatch ∧
    (∀ (hp : pid.idx < g.players.size),
      g'.players = g.players.set pid.idx { (g.players[pid.idx]'hp) with lost := true } hp) ∧
    g'.events = g.events := by
  intro g'
  dsimp only [g']
  unfold Game.applyChange
  dsimp only
  have hg1 : g.applyRulesEvent (.player (.lost pid .poison)) evIdx? =
      (if h : pid.idx < g.players.size then
        { g with players := g.players.set pid.idx { (g.players[pid.idx]'h) with lost := true } h }
       else g) := by
    simp [Game.applyRulesEvent, Game.applyPlayerEvent, Game.applyPlayerStatusEvent,
      Game.applyPlayerLifecycleEvent]
  split
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).turnNumber = g.turnNumber
      rw [hg1]; split <;> rfl
    · change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).currentBatch = g.currentBatch
      rw [hg1]; split <;> rfl
    · intro hp
      change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).players = _
      rw [hg1]; simp [hp]
    · change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).events = g.events
      rw [hg1]; split <;> rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact (syncBattlefieldControlChanges_preserves_fields _ _ _ _).1.trans (by
        change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).turnNumber = g.turnNumber
        rw [hg1]; split <;> rfl)
    · exact (syncBattlefieldControlChanges_preserves_fields _ _ _ _).2.1.trans (by
        change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).currentBatch = g.currentBatch
        rw [hg1]; split <;> rfl)
    · intro hp
      exact (syncBattlefieldControlChanges_preserves_fields _ _ _ _).2.2.1.trans (by
        change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).players = _
        rw [hg1]; simp [hp])
    · exact (syncBattlefieldControlChanges_preserves_fields _ _ _ _).2.2.2.trans (by
        change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).events = g.events
        rw [hg1]; split <;> rfl)

private theorem applyChange_logMsg_fields (g : Game) (msg : String) (evIdx? : Option Nat) :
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
  · exact syncBattlefieldControlChanges_preserves_fields _ _ _ _

private theorem record_playerLost_logMsg_in_batch (g : Game) (batchId : BatchId)
    (pid : PlayerId) (msg : String)
    (hbatch : g.currentBatch = some (batchId, none)) :
    let ev := GameEvent.playerLost g.turnNumber pid .poison (cause := some (.stateBased .tenPoison))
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
      ga.applyChange (.rules (.player (.lost pid .poison))) (some evIdx) := by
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
  have hga_pls : ga.players = g.players := rfl
  have hga_ev : ga.events = g.events.push (ev.withBatch batchId) := rfl
  have hf1 := applyChange_playerLost_fields ga pid (some g.events.size)
  dsimp only at hf1
  have hg1' : g1 = ga.applyChange (.rules (.player (.lost pid .poison))) (some g.events.size) := hg1
  have hturn1 : g1.turnNumber = g.turnNumber := by rw [hg1', hf1.1, hga_turn]
  have hbatch1 : g1.currentBatch = some (batchId, none) := by rw [hg1', hf1.2.1, hga_batch]
  have hpls1 : ∀ (hp : pid.idx < g.players.size),
      g1.players = g.players.set pid.idx { (g.players[pid.idx]'hp) with lost := true } hp := by
    intro hp
    rw [hg1']
    exact hf1.2.2.1 hp
  have hev1 : g1.events = g.events.push (ev.withBatch batchId) := by rw [hg1', hf1.2.2.2, hga_ev]
  have hf2 := applyChange_logMsg_fields (g1.pushEvent (GameEvent.engine g1.turnNumber (.logMsg msg))) msg (some g1.events.size)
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

/-- CR 104.3d / CR 704.5c / CR 702.70a: Inside an SBA batch (`g.currentBatch = some (batchId, none)`),
on a solo player `pl` (sole player in `g.players`, alive with positive life, no empty-library draw,
and no `"can't lose"` shield), `sbaApplyPlayerLosses` records
`(GameEvent.playerLost g.turnNumber pl.id .poison (.stateBased .tenPoison)).withBatch batchId` and
returns `changed = true` whenever `pl.poison ≥ 10`. -/
theorem sbaApplyPlayerLosses_solo_poison_loss (g : Game) (pl : Player) (batchId : BatchId)
    (hbatch : g.currentBatch = some (batchId, none))
    (hpls : g.players = #[pl])
    (hid : pl.id = ⟨0⟩)
    (hlive : g.stillInGame pl.id = true)
    (hlife : pl.life > 0)
    (hnoDeck : g.drewFromEmpty pl.id = false)
    (hnoRule : g.playerCantLoseByRule pl.id = false)
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (hnoMate : pl.teammate = none)
    (hpo : pl.poison ≥ 10) :
    (g.sbaApplyPlayerLosses false).2 = true ∧
    ∃ e ∈ (g.sbaApplyPlayerLosses false).1.events,
      e = (GameEvent.playerLost g.turnNumber pl.id .poison
        (cause := some (.stateBased .tenPoison))).withBatch batchId := by
  have hfind : g.findPlayer? pl.id = some pl := by
    unfold findPlayer? playerOf
    simp [HasPlayer, hpls, hid]
  have htm : g.teamMembers pl.id = #[pl.id] := by
    unfold teamMembers
    simp [hpls, hid, hnoMate]
  have htp : g.teamPoison pl.id = pl.poison := by
    have h := teamPoison_singleton_eq g pl.id (by simp [hpls, hid]) htm
    simpa [hpls, hid] using h
  have hnotLife : ¬(pl.life ≤ 0) := by omega
  have h10 : (if (g.teamMembers pl.id).size ≤ 1 then 10 else 10 + 5 * ((g.teamMembers pl.id).size - 1)) = 10 := by
    rw [htm]; rfl
  have hnoOther : (g.livingPlayers.any fun mate =>
      g.areTeammates pl.id mate.id &&
        (g.playerCantLoseByRule mate.id || false || false)) = false := by
    unfold livingPlayers
    rw [hpls, ← Array.any_toList, Array.toList_filter]
    have hnotMate : g.areTeammates pl.id pl.id = false := by
      unfold areTeammates
      simp
    cases (!pl.lost && !pl.leftTheGame) <;> simp [hnotMate]
  let msg := s!"{pl.name} loses the game ({"poison"})"
  have hrec := record_playerLost_logMsg_in_batch g batchId pl.id msg hbatch
  dsimp only at hrec
  let g1 := g.record (GameEvent.playerLost g.turnNumber pl.id .poison
    (cause := some (.stateBased .tenPoison)))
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
          let g := g.record (GameEvent.playerLost g.turnNumber mate.id .poison
            (cause := some (.stateBased .tenPoison)))
          g.logMsg s!"{mate.name} loses the game (teammate lost; CR 810.8a)"
        else g) g2 = g2 := by
    rw [hpls2, ← Array.foldl_toList]
    simp
  have hres : g.sbaApplyPlayerLosses false = (g2, true) := by
    unfold sbaApplyPlayerLosses
    rw [hpls, ← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil, hfind, hlive, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, h10, htp, hpo, hnotLife, decide_false, Bool.false_and,
      hnoDeck, hnoRule, hbf, hcmd, Array.any_empty, Bool.false_or, hnoOther]
    exact congrArg (·, true) hfoldSelf
  rw [hres]
  exact ⟨rfl, _, hrec.2.2.2.1, rfl⟩

/-- CR 104.3d / CR 704.5c / CR 702.70a: On a solo player `pl` with `pl.poison < 10`, positive life,
and no empty-library draw, `sbaApplyPlayerLosses` leaves `(g, false)` completely unchanged (no
poison loss SBA fires below `10`). -/
theorem sbaApplyPlayerLosses_solo_poison_survives (g : Game) (pl : Player)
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
    have h := teamPoison_singleton_eq g pl.id (by simp [hpls, hid]) htm
    simpa [hpls, hid] using h
  have hnotLife : ¬(pl.life ≤ 0) := by omega
  have hnotPo : ¬(pl.poison ≥ 10) := by omega
  have h10 : (if (g.teamMembers pl.id).size ≤ 1 then 10 else 10 + 5 * ((g.teamMembers pl.id).size - 1)) = 10 := by
    rw [htm]; rfl
  unfold sbaApplyPlayerLosses
  rw [hpls, ← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, hfind, hlive, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, h10, htp, hnotLife, hnoDeck, hnotPo, decide_false,
    Bool.false_and]

/-- CR 704.6b / CR 810.8d / CR 810.10 / CR 702.70a: On a Two-Headed Giant team `g.players = #[p0, p1]`
(with `g.teamMembers p0.id = #[p0.id, p1.id]` and `g.teamMembers p1.id = #[p0.id, p1.id]`) whose
combined poison counters satisfy `p0.poison + p1.poison < 15` (including the 10–14 range where a
solo player would lose), `sbaApplyPlayerLosses` leaves `(g, false)` completely unchanged. -/
theorem sbaApplyPlayerLosses_2hg_poison_survives (g : Game) (p0 p1 : Player)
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
  simp only [List.foldl_cons, List.foldl_nil, hfind0, hfind1, hlive0, hlive1,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, h15_0, h15_1, htp0, htp1, hnotLife0, hnotLife1,
    hnoDeck0, hnoDeck1, hnotPo, decide_false, Bool.false_and]

/-- CR 704.6b / CR 810.8a,d / CR 810.10 / CR 702.70a: Inside an SBA batch
(`g.currentBatch = some (batchId, none)`), on a Two-Headed Giant team `g.players = #[p0, p1]` whose
combined poison counters satisfy `p0.poison + p1.poison ≥ 15` (both alive, positive life for `p0`,
no empty-library draw for `p0`, and neither player shielded by a `"can't lose"` rule/permanent/emblem),
`sbaApplyPlayerLosses` returns `changed = true` and records
`(GameEvent.playerLost g.turnNumber _ .poison (.stateBased .tenPoison)).withBatch batchId` for BOTH
teammates `p0` and `p1`. -/
theorem sbaApplyPlayerLosses_2hg_poison_loss (g : Game) (p0 p1 : Player) (batchId : BatchId)
    (hbatch : g.currentBatch = some (batchId, none))
    (hpls : g.players = #[p0, p1])
    (hid0 : p0.id = ⟨0⟩) (hid1 : p1.id = ⟨1⟩)
    (hmate0 : p0.teammate = some p1.id)
    (hlive0 : g.stillInGame p0.id = true) (hlive1 : g.stillInGame p1.id = true)
    (hlife0 : p0.life > 0)
    (hnoDeck0 : g.drewFromEmpty p0.id = false)
    (hnoRule0 : g.playerCantLoseByRule p0.id = false)
    (hnoRule1 : g.playerCantLoseByRule p1.id = false)
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (htm0 : g.teamMembers p0.id = #[p0.id, p1.id])
    (hpo : p0.poison + p1.poison ≥ 15) :
    (g.sbaApplyPlayerLosses false).2 = true ∧
    (∃ e ∈ (g.sbaApplyPlayerLosses false).1.events,
      e = (GameEvent.playerLost g.turnNumber p0.id .poison
        (cause := some (.stateBased .tenPoison))).withBatch batchId) ∧
    (∃ e ∈ (g.sbaApplyPlayerLosses false).1.events,
      e = (GameEvent.playerLost g.turnNumber p1.id .poison
        (cause := some (.stateBased .tenPoison))).withBatch batchId) := by
  have hfind0 : g.findPlayer? p0.id = some p0 := by
    unfold findPlayer? playerOf; simp [HasPlayer, hpls, hid0]
  have htp0 : g.teamPoison p0.id = p0.poison + p1.poison := by
    unfold teamPoison; rw [htm0, ← Array.foldl_toList]; simp [hpls, hid0, hid1]
  have h15_0 : (if (g.teamMembers p0.id).size ≤ 1 then 10 else 10 + 5 * ((g.teamMembers p0.id).size - 1)) = 15 := by
    rw [htm0]; rfl
  have hnotLife0 : ¬(p0.life ≤ 0) := by omega
  have hnoOther : (g.livingPlayers.any fun mate =>
      g.areTeammates p0.id mate.id &&
        (g.playerCantLoseByRule mate.id || false || false)) = false := by
    unfold livingPlayers
    rw [hpls, ← Array.any_toList, Array.toList_filter]
    simp only [List.filter_cons, List.filter_nil]
    cases (!p0.lost && !p0.leftTheGame) <;> cases (!p1.lost && !p1.leftTheGame) <;>
      simp [hnoRule0, hnoRule1]
  let msg0 := s!"{p0.name} loses the game ({"poison"})"
  have hrec0 := record_playerLost_logMsg_in_batch g batchId p0.id msg0 hbatch
  dsimp only at hrec0
  let ev0 := GameEvent.playerLost g.turnNumber p0.id .poison (cause := some (.stateBased .tenPoison))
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
      apply teamMembers_eq_of_same_teammates g2 g p0.id (by simp [hpls2, hpls])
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
  have hrec1 := record_playerLost_logMsg_in_batch g2 batchId p1.id
    s!"{p1.name} loses the game (teammate lost; CR 810.8a)" hbatch2
  dsimp only at hrec1
  let ev1 := GameEvent.playerLost g2.turnNumber p1.id .poison (cause := some (.stateBased .tenPoison))
  let g3 := g2.record ev1
  let g4 := g3.logMsg s!"{p1.name} loses the game (teammate lost; CR 810.8a)"
  have hfoldMate :
      g2.players.foldl (fun g mate =>
        if mate.id != p0.id && g.stillInGame mate.id && g.areTeammates p0.id mate.id then
          let g := g.record (GameEvent.playerLost g.turnNumber mate.id .poison
            (cause := some (.stateBased .tenPoison)))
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
      Bool.false_eq_true, ↓reduceIte, h15_0, htp0, hpo, hnotLife0, decide_false, Bool.false_and,
      hnoDeck0, hnoRule0, hbf, hcmd, Array.any_empty, Bool.false_or, hnoOther]
    rw [hfoldMate]
    simp [hfind1_g4, hlive1_g4]
  rw [hres]
  refine ⟨rfl, ⟨ev0.withBatch batchId, hrec1.2.2.2.2 _ hrec0.2.2.2.1, rfl⟩,
    ⟨ev1.withBatch batchId, hrec1.2.2.2.1, ?_⟩⟩
  simp only [ev1, hturn2]

end Game
end Mtg.Engine
