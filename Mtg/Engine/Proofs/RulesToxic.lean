import Mtg.Engine.Card.CostManaPrint
import Mtg.Engine.Game.StateBasedActions
import Mtg.Engine.Game.Damage
import Mtg.Engine.Game.Combat
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.RulesTriggerCombatShared
import Mtg.Engine.Proofs.RulesToxicLayer6

/-!
# CR 702.164 Toxic Rendering, Combat Damage, Exclusions, Reducers & SBA Proofs (`Mtg.Engine.Proofs.RulesToxic`)

Re-exports `Mtg.Engine.Proofs.RulesToxicLayer6` (CR 702.164a / 702.1d AST / `ParamKeywordTag.toxic`
canonical name & parsing / `KeywordTag` matching / empty `KeywordAbility.expand` / zero expanded
triggers / `CardDef.toxic` / Layer-3 text-change invariance, CR 702.164b total toxic value sum
identity & cumulative `add`/`merge`/`mergeAll` multiplicity including the `toxic 2 + toxic 1 = 3`
example, CR 122.1b absence of toxic keyword counters, and CR 101.2 / 113.6 / 113.7a / 305.7 /
608.2h / 613.1a,c,f / 702.164a–b / 708.2a zone-scope / LKI / Layer-6 / `viewHasKeywordWith` /
`Game.snapshot` consistency) and proves the complete runtime **CR 702.164a–c** & **CR 120.3g**
semantics (`Card/CostManaPrint.lean`, `Game/Layers/Layer7.lean`, `Game/Combat.lean`,
`Game/Damage.lean`, `Game/State/PermanentReducers.lean`, `Game/State/PlayerReducers.lean`,
`Game/StateBasedActions.lean`):

- **CR 702.164a (Canonical Oracle rendering)**:
  - `KeywordAbility.toOracleStr` renders `.toxic n` as `"toxic N"` (lowercase) and `"Toxic N"`
    (capitalized) for every `n : Nat`.
- **CR 702.164b–c / CR 120.3g / CR 122.6 / CR 510.2 / CR 609.1 / CR 614.1a (`Game.modifyPlayerCountersToPut`)**:
  - `count = 0` yields `0`; when no battlefield static or active replacement modifies player poison
    counters, `modifyPlayerCountersToPut` preserves `count` verbatim; and because dealing combat
    damage is a turn-based action (CR 510.2) rather than an effect (CR 609.1, so `isEffectPut = false`
    on `.turnBased (.dealCombatDamage fs)`), effect-only (`effOnly = true`) replacements ignore it
    while non-effect-only (`effOnly = false`) replacements modify it cleanly (CR 122.6 / 614.1a).
- **CR 702.164c / CR 101.2 / CR 108.4a / CR 119.8 / CR 120.3a,b,g / CR 120.4c / CR 120.8 /
  CR 122.1f / CR 122.6 / CR 614.1a / CR 615.1 (Combat damage to a player — poison counters in
  addition to damage's other results)**:
  - Positive unprevented combat damage (`Game.dealCombatStepToPlayerDealt`, `rep.amount > 0`,
    `srcEvent.toxic > 0`, non-Infect) records `GameEvent.damagedPlayer ... true`, STILL applies
    normal combat damage life loss (`GameEvent.life` via `replaceLifeLossAmount`, CR 120.3a), AND
    additionally records `GameEvent.poisoned` for `toxicAmt := modifyPlayerCountersToPut defn
    .poison srcEvent.toxic putter dealtCause` (attributed to `srcEvent.controller`, or
    `srcEvent.owner` when controllerless per CR 108.4a) whenever `toxicAmt > 0`—strictly independent
    of the combat damage amount `rep.amount`.
  - Partial prevention (`rep.preventedAmount > 0`, `rep.amount > 0`) records
    `GameEvent.damagePrevented`, still deals `rep.amount` combat damage with life loss via
    `replaceLifeLossAmount`, and still gives the full total toxic value (`srcEvent.toxic`, via
    `modifyPlayerCountersToPut`) of poison counters.
  - `playerLifeTotalCantChange` (CR 101.2), `playerCantLoseLife` (CR 101.2 / 119.8), and
    `damageReducesLifeToAtLeastOne` (CR 120.4c / 614.1a) suppress or defer life loss while still
    recording `GameEvent.damagedPlayer` and Toxic `GameEvent.poisoned`.
  - Infect + Toxic (`damageSourceHasInfect = true` and `srcEvent.toxic > 0`, CR 702.90b / 702.164c /
    120.3b,g) apply additively: `GameEvent.damagedPlayer`, Infect `GameEvent.poisoned` for
    `rep.amount.toNat`, AND Toxic `GameEvent.poisoned` for `srcEvent.toxic`, with zero life loss.
  - Non-positive combat damage (`rep.amount ≤ 0`, CR 120.8), zero total toxic value
    (`srcEvent.toxic = 0`, including `toxic 0` or Layer-6 removal), and fully prevented combat damage
    (`Game.dealCombatStepToPlayerPrevented`, CR 615.1) record ZERO Toxic poison counters.
  - End-to-end `Game.dealCombatStepToPlayerOrPw` dispatch connects a live battlefield attacker `src`
    through `g.snapshot src` (whose `.toxic` equals `KeywordAbility.toxicTotal (g.evalLayer6 src).kw`
    by `snapshot_toxic_eq_evalLayer6`) directly to `dealCombatStepToPlayerDealt` (unprevented) or
    `dealCombatStepToPlayerPrevented` (prevented).
- **CR 702.164c / CR 120.3g (Strict exclusions — non-player combat damage & noncombat damage)**:
  - Combat damage to a creature (`Game.dealCombatStepToCreature`, CR 120.3e), to a planeswalker
    (`dealCombatStepToPlayerOrPw` with `attackingTarget = some (.planeswalker _)`, CR 506.2 / 120.3c),
    to a battle (`dealCombatStepToPlayerOrPw` with `attackingTarget = some (.battle _)`, CR 506.2 /
    310.6 / 120.3h), or redirected to a permanent (`dealCombatStepToPlayerOrPw` with
    `rep.redirectedTo?`, CR 614.9) all route to `Game.markDamageOn` / `Game.applyMarkedDamage`,
    which never inspects `srcEvent.toxic` and never emits `GameEvent.poisoned`.
  - Noncombat damage to a player (`Game.dealDamageToPlayer` with `hasInf = false`) never inspects
    `srcEvent.toxic` and records zero `GameEvent.poisoned` events even when `srcSnap.toxic > 0`.
- **CR 702.164c / CR 104.3d / CR 120.3a,g / CR 122.1f / CR 704.5c / CR 704.6b / CR 810.8a,d /
  CR 810.10 (Simultaneous life-loss + poison-counter reducers, multi-hit accumulation & SBAs)**:
  - `applyChange` / `applyPermanentCounterEvent` on `GameEvent.poisoned` adds exact `n` poison
    counters while preserving other players' poison and every player's life total.
  - Sequential combat life loss (`GameEvent.life`) + Toxic poison (`GameEvent.poisoned`) in solo/FFA
    reduces `p.life` by exact `(dmg : Int)` AND increases `p.poison` by exact `tox` (CR 120.3a +
    CR 120.3g / 702.164c).
  - Multiple Toxic hits (`ns : List Nat`) accumulate exact `ns.sum` poison counters.
  - Solo/FFA `teamPoison` & CR 104.3d / 704.5c 10-poison SBA (loss at `≥ 10`, survival at `< 10`)
    and Two-Headed Giant `teamPoison` & CR 704.6b / 810.8a,d / 810.10 15-poison team SBA (survival
    at `< 15`, simultaneous loss for both teammates at `≥ 15`).
-/

namespace Mtg.Engine

private local instance instLawfulBEqPlayerIdTox : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

/-! ### 5. CR 702.164a — Canonical Oracle Rendering -/

namespace KeywordAbility

/-- CR 702.164a: Lowercase canonical Oracle rendering of `KeywordAbility.toxic n` is `"toxic N"`. -/
theorem toOracleStr_toxic_lower (ctx : PrintCtx) (n : Nat) :
    KeywordAbility.toOracleStr { ctx with capitalize := false } (.toxic n) = s!"toxic {n}" := rfl

/-- CR 702.164a: Capitalized canonical Oracle rendering of `KeywordAbility.toxic n` is `"Toxic N"`. -/
theorem toOracleStr_toxic_cap (ctx : PrintCtx) (n : Nat) :
    KeywordAbility.toOracleStr { ctx with capitalize := true } (.toxic n) = s!"Toxic {n}" := by
  change capitalizeAscii ("toxic " ++ toString n) = "Toxic " ++ toString n
  unfold capitalizeAscii
  have h1 : ("toxic " ++ toString n).toList =
      't' :: 'o' :: 'x' :: 'i' :: 'c' :: ' ' :: (toString n).toList := by
    simp [String.toList_append]
  rw [h1]
  apply String.toList_inj.mp
  simp [String.toList_append]

end KeywordAbility

namespace Game

/-! ### 6. CR 702.164b–c / CR 120.3g / CR 122.6 / CR 510.2 / CR 609.1 / CR 614.1a — `Game.modifyPlayerCountersToPut` -/

/-- CR 702.164c / 122.6 / 614.1a: Zero counters to put (`count = 0`) always stays `0` under
`Game.modifyPlayerCountersToPut`. -/
theorem modifyPlayerCountersToPut_zero (g : Game) (targetPlayer : PlayerId) (kind : CounterKind)
    (who : Option PlayerId) (cause : EventCause) :
    g.modifyPlayerCountersToPut targetPlayer kind 0 who cause = 0 := rfl

/-- CR 702.164b–c / 120.3g / 122.6 / 614.1a: When no battlefield permanents or active effects
modify player counters (`g.battlefield = #[]`, `g.activeEffects = #[]`),
`Game.modifyPlayerCountersToPut` returns the exact input `count` unmodified. -/
theorem modifyPlayerCountersToPut_unmodified (g : Game) (targetPlayer : PlayerId)
    (kind : CounterKind) (count : Nat) (who : Option PlayerId) (cause : EventCause)
    (hbf : g.battlefield = #[]) (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    g.modifyPlayerCountersToPut targetPlayer kind count who cause = count := by
  cases count with
  | zero => rfl
  | succ k =>
    unfold modifyPlayerCountersToPut
    have hne : (Nat.succ k == 0) = false := rfl
    simp [hne, playerCantGetCounters, hasCapPlayerCountersOncePerTurn, battlefieldAndEmblems, hbf, hcmd, heff, Id.run, pure]
    rfl

/-- CR 120.3g / 122.6 / 614.1a / 702.164c: A single active non-effect-only (`effOnly = false`)
player-counter replacement with `includePlayers = true`, matching kind `some .poison` (or `none`),
unrestricted putter `byPl? = none`, and `add > 0 ∨ mult > 1` transforms positive Toxic poison count
`count` to `count * mult + add` under combat-damage cause `.turnBased (.dealCombatDamage fs)`. -/
theorem modifyPlayerCountersToPut_active_nonEffOnly_combat (g : Game) (targetPlayer : PlayerId)
    (count : Nat) (who : Option PlayerId) (fs : Bool) (eid : EffectId)
    (spec : ReplacementSpec) (d : EffectDuration)
    (k? : Option CounterKind) (add mult : Nat) (scope? : Option ObjectFilter)
    (hpos : count > 0)
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[(eid, .replacement spec d)])
    (hdur : g.durationActive d = true)
    (hkind : spec.kind = .modifyCountersPut none k? add mult scope? none false true)
    (hmatch : k? = none ∨ k? = some .poison)
    (hmod : add > 0 ∨ mult > 1) :
    g.modifyPlayerCountersToPut targetPlayer .poison count who
      (.turnBased (.dealCombatDamage fs)) = count * mult + add := by
  cases count with
  | zero => exact absurd hpos (Nat.lt_irrefl 0)
  | succ n =>
    unfold modifyPlayerCountersToPut
    have hne : (Nat.succ n == 0) = false := rfl
    have hmatch' : k? = none ∨ (k? == some CounterKind.poison) = true := by
      rcases hmatch with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hmod' : 0 < add ∨ 1 < mult := hmod
    simp [hne, playerCantGetCounters, hasCapPlayerCountersOncePerTurn, battlefieldAndEmblems, hbf, hcmd, heff, hdur, hkind, hmatch', hmod', Id.run, pure]
    rfl

/-- CR 120.3g / 510.2 / 609.1 / 614.1a / 702.164c: Because dealing combat damage is a turn-based
action (CR 510.2, `.turnBased (.dealCombatDamage fs)`) rather than an effect (CR 609.1, so
`isEffectPut = false`), an active effect-only (`effOnly = true`) player-counter replacement leaves
positive Toxic poison count `count` strictly unchanged. -/
theorem modifyPlayerCountersToPut_active_effOnly_combat_unchanged (g : Game)
    (targetPlayer : PlayerId) (count : Nat) (who : Option PlayerId) (fs : Bool)
    (eid : EffectId) (spec : ReplacementSpec) (d : EffectDuration)
    (k? : Option CounterKind) (add mult : Nat) (scope? : Option ObjectFilter)
    (byPl? : Option PlayerFilter)
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[(eid, .replacement spec d)])
    (hkind : spec.kind = .modifyCountersPut none k? add mult scope? byPl? true true) :
    g.modifyPlayerCountersToPut targetPlayer .poison count who
      (.turnBased (.dealCombatDamage fs)) = count := by
  cases count with
  | zero => rfl
  | succ n =>
    unfold modifyPlayerCountersToPut
    have hne : (Nat.succ n == 0) = false := rfl
    simp [hne, playerCantGetCounters, hasCapPlayerCountersOncePerTurn, battlefieldAndEmblems, hbf, hcmd, heff, hkind, Id.run, pure]
    rfl

/-! ### 7. CR 702.164c / CR 101.2 / CR 108.4a / CR 119.8 / CR 120.3a,b,g / CR 120.4c / CR 120.8 / CR 122.1f / CR 122.6 / CR 614.1a / CR 615.1 — Combat Damage to a Player -/

/-- CR 702.164c / 108.4a / 120.3a,g / 122.1f / 122.6 / 614.1a: Positive unprevented combat damage
(`rep.preventedAmount = 0`, `rep.amount > 0`) dealt to a player by a non-Infect creature with
positive total toxic value (`srcEvent.toxic > 0`) under normal life rules records:
1. `GameEvent.damagedPlayer ... rep.amount.toNat true` (CR 120.3),
2. normal combat-damage life loss `GameEvent.life ... lossRes.1 false true true` for the result of
   `replaceLifeLossAmount defn rep.amount.toNat dealtCause` whenever `lossRes.1 > 0`
   (CR 120.3a — `"in addition to the damage's other results"`), AND
3. `GameEvent.poisoned ... toxicAmt` for
   `toxicAmt := modifyPlayerCountersToPut defn .poison srcEvent.toxic putter dealtCause`
   attributed to `srcEvent.controller` (or `srcEvent.owner` when controllerless per CR 108.4a)
   whenever `toxicAmt > 0`—strictly independent of `rep.amount`! -/
theorem dealCombatStepToPlayerDealt_toxic_normal_life_and_poison (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (evBefore : Nat) (src : GameObject) (srcEvent : EventObject)
    (defn : PlayerId) (defnName : String) (rep : DamageReplacementResult)
    (hnoPrevAmt : rep.preventedAmount = 0)
    (hpos : rep.amount > 0)
    (hnoInf : g.damageSourceHasInfect (some src) srcEvent = false)
    (hnoPlayerInf : g.damageToPlayerAsInfectPreBatch defn = false)
    (htox : srcEvent.toxic > 0)
    (hlifeCan :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      g1.playerLifeTotalCantChange defn = false)
    (hcanLose :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      g1.playerCantLoseLife defn = false)
    (hnoClamp :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      g1.damageReducesLifeToAtLeastOne defn = false)
    (hnoToxChoice :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      let lossRes := g1.replaceLifeLossAmount defn rep.amount.toNat dealtCause
      let g2 :=
        if lossRes.1 > 0 then
          g1.record (GameEvent.life g1.turnNumber defn lossRes.1 false true true (cause := lossRes.2))
        else g1
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      (g2.resolvePlayerCounterReplacements defn .poison srcEvent.toxic putter dealtCause (order := g2.replacementOrder)).2.2.1 = none)
    (hnoClampAfter :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      let lossRes := g1.replaceLifeLossAmount defn rep.amount.toNat dealtCause
      let g2 :=
        if lossRes.1 > 0 then
          g1.record (GameEvent.life g1.turnNumber defn lossRes.1 false true true (cause := lossRes.2))
        else g1
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let (toxicAmt, applied, _, capApplied) :=
        g2.resolvePlayerCounterReplacements defn .poison srcEvent.toxic putter dealtCause (order := g2.replacementOrder)
      let g2b := g2.consumeReplacementOrder applied
      let g2c := if capApplied then g2b.applyPlayerCounterCapEffect defn .poison dealtCause else g2b
      let g3 :=
        if toxicAmt > 0 then
          (g2c.record (GameEvent.poisoned g2c.turnNumber defn toxicAmt
            (byPlayer := putter) (cause := dealtCause))).logMsg
            s!"{defnName} gets {toxicAmt} poison counter(s) (toxic)"
        else g2c
      g3.damageReducesLifeToAtLeastOne defn = false) :
    let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
    let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
      (cause := dealtCause))
    let lossRes := g1.replaceLifeLossAmount defn rep.amount.toNat dealtCause
    let g2 :=
      if lossRes.1 > 0 then
        g1.record (GameEvent.life g1.turnNumber defn lossRes.1 false true true (cause := lossRes.2))
      else g1
    let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
    let (toxicAmt, applied, _, capApplied) :=
      g2.resolvePlayerCounterReplacements defn .poison srcEvent.toxic putter dealtCause (order := g2.replacementOrder)
    let g2b := g2.consumeReplacementOrder applied
    let g2c := if capApplied then g2b.applyPlayerCounterCapEffect defn .poison dealtCause else g2b
    let g3 :=
      if toxicAmt > 0 then
        (g2c.record (GameEvent.poisoned g2c.turnNumber defn toxicAmt
          (byPlayer := putter) (cause := dealtCause))).logMsg
          s!"{defnName} gets {toxicAmt} poison counter(s) (toxic)"
      else g2c
    let defnLife := (g3.findPlayer? defn).map (·.life) |>.getD 0
    (g.dealCombatStepToPlayerDealt dealtBySrc fs evBefore src srcEvent defn defnName rep).1 =
      if src.status.blocked then
        g3.logMsg s!"{g3.name src} tramples for {rep.amount} to {defnName} ({defnLife} life)"
      else
        g3.logMsg s!"{g3.name src} deals {rep.amount} combat damage to {defnName} ({defnLife} life)" := by
  dsimp only at hlifeCan hcanLose hnoClamp hnoToxChoice hnoClampAfter ⊢
  unfold dealCombatStepToPlayerDealt
  simp only [Id.run, hnoPrevAmt, Nat.lt_irrefl, ↓reduceIte, hnoInf, hnoPlayerInf, Bool.false_or,
    hpos, htox, decide_true, Bool.and_self, Bool.false_eq_true, Bool.not_false, Bool.true_and]
  generalize rep.cause.getD (.turnBased (.dealCombatDamage fs)) = dc at hlifeCan hcanLose hnoClamp hnoToxChoice hnoClampAfter ⊢
  generalize g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true (cause := dc)) = s1 at hlifeCan hcanLose hnoClamp hnoToxChoice hnoClampAfter ⊢
  simp only [hlifeCan, hcanLose, hnoClamp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  generalize (srcEvent.controller.orElse fun _ => srcEvent.id.map fun _ => srcEvent.owner) = pt at hnoToxChoice hnoClampAfter ⊢
  by_cases hloss : (s1.replaceLifeLossAmount defn rep.amount.toNat dc).1 > 0
  · simp only [hloss, ↓reduceIte] at hnoToxChoice hnoClampAfter ⊢
    generalize s1.record (GameEvent.life s1.turnNumber defn (s1.replaceLifeLossAmount defn rep.amount.toNat dc).1 false true true (cause := (s1.replaceLifeLossAmount defn rep.amount.toNat dc).2)) = s2 at hnoToxChoice hnoClampAfter ⊢
    generalize s2.resolvePlayerCounterReplacements defn .poison srcEvent.toxic pt dc s2.replacementOrder = tres at hnoToxChoice hnoClampAfter ⊢
    rcases tres with ⟨toxicAmt, applied, ch?, capApplied⟩
    dsimp only at hnoToxChoice hnoClampAfter ⊢
    rw [hnoToxChoice]
    cases capApplied <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnoClampAfter ⊢ <;>
      (by_cases hta : toxicAmt > 0 <;>
        simp only [hta, ↓reduceIte] at hnoClampAfter ⊢ <;>
        simp only [hnoClampAfter, Bool.false_eq_true, ↓reduceIte, pure] <;>
        split <;> split <;> rfl)
  · simp only [hloss, ↓reduceIte] at hnoToxChoice hnoClampAfter ⊢
    generalize s1.resolvePlayerCounterReplacements defn .poison srcEvent.toxic pt dc s1.replacementOrder = tres at hnoToxChoice hnoClampAfter ⊢
    rcases tres with ⟨toxicAmt, applied, ch?, capApplied⟩
    dsimp only at hnoToxChoice hnoClampAfter ⊢
    rw [hnoToxChoice]
    cases capApplied <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnoClampAfter ⊢ <;>
      (by_cases hta : toxicAmt > 0 <;>
        simp only [hta, ↓reduceIte] at hnoClampAfter ⊢ <;>
        simp only [hnoClampAfter, Bool.false_eq_true, ↓reduceIte, pure] <;>
        split <;> split <;> rfl)

private theorem dealCombatStepToPlayerDealt_prevAmt_pos (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (evBefore : Nat) (src : GameObject) (srcEvent : EventObject)
    (defn : PlayerId) (defnName : String) (rep : DamageReplacementResult)
    (hprevAmt : rep.preventedAmount > 0) :
    g.dealCombatStepToPlayerDealt dealtBySrc fs evBefore src srcEvent defn defnName rep =
      (g.record (GameEvent.damagePrevented g.turnNumber srcEvent (.player defn)
        rep.preventedAmount (g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
          (fallbackCtrl := (g.controllerOf src).orElse (fun _ => some defn))))).dealCombatStepToPlayerDealt
        dealtBySrc fs evBefore src srcEvent defn defnName { rep with preventedAmount := 0 } := by
  cases rep
  unfold dealCombatStepToPlayerDealt
  simp (config := { zeta := false }) only [hprevAmt, Nat.lt_irrefl, ↓reduceIte]
  rfl

/-- CR 702.164c / 108.4a / 120.3a,g / 122.6 / 614.1a / 615.1: Partial prevention
(`rep.preventedAmount > 0` with remaining `rep.amount > 0`) dealt to a player by a non-Infect
creature with Toxic (`srcEvent.toxic > 0`) under normal life rules records:
1. `GameEvent.damagePrevented ... rep.preventedAmount prevCause` (CR 615.1),
2. `GameEvent.damagedPlayer ... rep.amount.toNat true` for the remaining unprevented damage,
3. combat-damage life loss `GameEvent.life ... lossRes.1 false true true` for the result of
   `replaceLifeLossAmount defn rep.amount.toNat dealtCause` whenever `lossRes.1 > 0`, AND
4. Toxic `GameEvent.poisoned ... toxicAmt` for the FULL `srcEvent.toxic` (via
   `modifyPlayerCountersToPut`, whenever `toxicAmt > 0`), completely undiminished by
   `rep.preventedAmount`. -/
theorem dealCombatStepToPlayerDealt_toxic_partial_prevention (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (evBefore : Nat) (src : GameObject) (srcEvent : EventObject)
    (defn : PlayerId) (defnName : String) (rep : DamageReplacementResult)
    (hprevAmt : rep.preventedAmount > 0)
    (hpos : rep.amount > 0)
    (hnoInf :
      let prevCause :=
        g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
          (fallbackCtrl := (g.controllerOf src).orElse (fun _ => some defn))
      let gPrev := g.record (GameEvent.damagePrevented g.turnNumber srcEvent (.player defn)
        rep.preventedAmount prevCause)
      gPrev.damageSourceHasInfect (some src) srcEvent = false ∧
      gPrev.damageToPlayerAsInfectPreBatch defn = false)
    (htox : srcEvent.toxic > 0)
    (hlifeCan :
      let prevCause :=
        g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
          (fallbackCtrl := (g.controllerOf src).orElse (fun _ => some defn))
      let gPrev := g.record (GameEvent.damagePrevented g.turnNumber srcEvent (.player defn)
        rep.preventedAmount prevCause)
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := gPrev.record (GameEvent.damagedPlayer gPrev.turnNumber srcEvent defn
        rep.amount.toNat true (cause := dealtCause))
      g1.playerLifeTotalCantChange defn = false)
    (hcanLose :
      let prevCause :=
        g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
          (fallbackCtrl := (g.controllerOf src).orElse (fun _ => some defn))
      let gPrev := g.record (GameEvent.damagePrevented g.turnNumber srcEvent (.player defn)
        rep.preventedAmount prevCause)
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := gPrev.record (GameEvent.damagedPlayer gPrev.turnNumber srcEvent defn
        rep.amount.toNat true (cause := dealtCause))
      g1.playerCantLoseLife defn = false)
    (hnoClamp :
      let prevCause :=
        g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
          (fallbackCtrl := (g.controllerOf src).orElse (fun _ => some defn))
      let gPrev := g.record (GameEvent.damagePrevented g.turnNumber srcEvent (.player defn)
        rep.preventedAmount prevCause)
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := gPrev.record (GameEvent.damagedPlayer gPrev.turnNumber srcEvent defn
        rep.amount.toNat true (cause := dealtCause))
      g1.damageReducesLifeToAtLeastOne defn = false)
    (hnoToxChoice :
      let prevCause :=
        g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
          (fallbackCtrl := (g.controllerOf src).orElse (fun _ => some defn))
      let gPrev := g.record (GameEvent.damagePrevented g.turnNumber srcEvent (.player defn)
        rep.preventedAmount prevCause)
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := gPrev.record (GameEvent.damagedPlayer gPrev.turnNumber srcEvent defn
        rep.amount.toNat true (cause := dealtCause))
      let lossRes := g1.replaceLifeLossAmount defn rep.amount.toNat dealtCause
      let g2 :=
        if lossRes.1 > 0 then
          g1.record (GameEvent.life g1.turnNumber defn lossRes.1 false true true (cause := lossRes.2))
        else g1
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      (g2.resolvePlayerCounterReplacements defn .poison srcEvent.toxic putter dealtCause (order := g2.replacementOrder)).2.2.1 = none)
    (hnoClampAfter :
      let prevCause :=
        g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
          (fallbackCtrl := (g.controllerOf src).orElse (fun _ => some defn))
      let gPrev := g.record (GameEvent.damagePrevented g.turnNumber srcEvent (.player defn)
        rep.preventedAmount prevCause)
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := gPrev.record (GameEvent.damagedPlayer gPrev.turnNumber srcEvent defn
        rep.amount.toNat true (cause := dealtCause))
      let lossRes := g1.replaceLifeLossAmount defn rep.amount.toNat dealtCause
      let g2 :=
        if lossRes.1 > 0 then
          g1.record (GameEvent.life g1.turnNumber defn lossRes.1 false true true (cause := lossRes.2))
        else g1
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let (toxicAmt, applied, _, capApplied) :=
        g2.resolvePlayerCounterReplacements defn .poison srcEvent.toxic putter dealtCause (order := g2.replacementOrder)
      let g2b := g2.consumeReplacementOrder applied
      let g2c := if capApplied then g2b.applyPlayerCounterCapEffect defn .poison dealtCause else g2b
      let g3 :=
        if toxicAmt > 0 then
          (g2c.record (GameEvent.poisoned g2c.turnNumber defn toxicAmt
            (byPlayer := putter) (cause := dealtCause))).logMsg
            s!"{defnName} gets {toxicAmt} poison counter(s) (toxic)"
        else g2c
      g3.damageReducesLifeToAtLeastOne defn = false) :
    let prevCause :=
      g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
        (fallbackCtrl := (g.controllerOf src).orElse (fun _ => some defn))
    let gPrev := g.record (GameEvent.damagePrevented g.turnNumber srcEvent (.player defn)
      rep.preventedAmount prevCause)
    let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
    let g1 := gPrev.record (GameEvent.damagedPlayer gPrev.turnNumber srcEvent defn
      rep.amount.toNat true (cause := dealtCause))
    let lossRes := g1.replaceLifeLossAmount defn rep.amount.toNat dealtCause
    let g2 :=
      if lossRes.1 > 0 then
        g1.record (GameEvent.life g1.turnNumber defn lossRes.1 false true true (cause := lossRes.2))
      else g1
    let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
    let (toxicAmt, applied, _, capApplied) :=
      g2.resolvePlayerCounterReplacements defn .poison srcEvent.toxic putter dealtCause (order := g2.replacementOrder)
    let g2b := g2.consumeReplacementOrder applied
    let g2c := if capApplied then g2b.applyPlayerCounterCapEffect defn .poison dealtCause else g2b
    let g3 :=
      if toxicAmt > 0 then
        (g2c.record (GameEvent.poisoned g2c.turnNumber defn toxicAmt
          (byPlayer := putter) (cause := dealtCause))).logMsg
          s!"{defnName} gets {toxicAmt} poison counter(s) (toxic)"
      else g2c
    let defnLife := (g3.findPlayer? defn).map (·.life) |>.getD 0
    (g.dealCombatStepToPlayerDealt dealtBySrc fs evBefore src srcEvent defn defnName rep).1 =
      if src.status.blocked then
        g3.logMsg s!"{g3.name src} tramples for {rep.amount} to {defnName} ({defnLife} life)"
      else
        g3.logMsg s!"{g3.name src} deals {rep.amount} combat damage to {defnName} ({defnLife} life)" := by
  rw [dealCombatStepToPlayerDealt_prevAmt_pos g dealtBySrc fs evBefore src srcEvent defn defnName rep hprevAmt]
  cases rep
  exact dealCombatStepToPlayerDealt_toxic_normal_life_and_poison _ dealtBySrc fs evBefore src srcEvent defn defnName _
    rfl hpos hnoInf.1 hnoInf.2 htox hlifeCan hcanLose hnoClamp hnoToxChoice hnoClampAfter

/-- CR 702.164c / 101.2 / 108.4a / 120.3g / 122.1f / 614.1a: When `playerLifeTotalCantChange defn`
holds (e.g., *Platinum Emperion*), positive unprevented combat damage dealt by a non-Infect creature
with Toxic (`srcEvent.toxic > 0`) records `GameEvent.damagedPlayer`, logs `"life total can't
change"` with ZERO `GameEvent.life` loss, AND STILL gives `toxicAmt` poison counters. -/
theorem dealCombatStepToPlayerDealt_toxic_lifeTotalCantChange (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (evBefore : Nat) (src : GameObject) (srcEvent : EventObject)
    (defn : PlayerId) (defnName : String) (rep : DamageReplacementResult)
    (hnoPrevAmt : rep.preventedAmount = 0)
    (hpos : rep.amount > 0)
    (hnoInf : g.damageSourceHasInfect (some src) srcEvent = false)
    (hnoPlayerInf : g.damageToPlayerAsInfectPreBatch defn = false)
    (htox : srcEvent.toxic > 0)
    (hlifeCant :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      g1.playerLifeTotalCantChange defn = true)
    (hnoToxChoice :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      let g2 := g1.logMsg s!"{defnName}'s life total can't change"
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      (g2.resolvePlayerCounterReplacements defn .poison srcEvent.toxic putter dealtCause (order := g2.replacementOrder)).2.2.1 = none) :
    let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
    let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
      (cause := dealtCause))
    let g2 := g1.logMsg s!"{defnName}'s life total can't change"
    let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
    let (toxicAmt, applied, _, capApplied) :=
      g2.resolvePlayerCounterReplacements defn .poison srcEvent.toxic putter dealtCause (order := g2.replacementOrder)
    let g2b := g2.consumeReplacementOrder applied
    let g2c := if capApplied then g2b.applyPlayerCounterCapEffect defn .poison dealtCause else g2b
    let g3 :=
      if toxicAmt > 0 then
        (g2c.record (GameEvent.poisoned g2c.turnNumber defn toxicAmt
          (byPlayer := putter) (cause := dealtCause))).logMsg
          s!"{defnName} gets {toxicAmt} poison counter(s) (toxic)"
      else g2c
    (g.dealCombatStepToPlayerDealt dealtBySrc fs evBefore src srcEvent defn defnName rep).1 = g3 := by
  dsimp only at hlifeCant hnoToxChoice ⊢
  unfold dealCombatStepToPlayerDealt
  simp only [Id.run, hnoPrevAmt, Nat.lt_irrefl, ↓reduceIte, hnoInf, hnoPlayerInf, Bool.false_or,
    hpos, htox, decide_true, Bool.and_self, Bool.false_eq_true, Bool.not_false, Bool.true_and]
  generalize rep.cause.getD (.turnBased (.dealCombatDamage fs)) = dc at hlifeCant hnoToxChoice ⊢
  generalize g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true (cause := dc)) = s1 at hlifeCant hnoToxChoice ⊢
  simp only [hlifeCant, ↓reduceIte, Bool.not_true, Bool.false_eq_true, pure]
  generalize (s1.logMsg s!"{defnName}'s life total can't change") = s2 at hnoToxChoice ⊢
  generalize (srcEvent.controller.orElse fun _ => srcEvent.id.map fun _ => srcEvent.owner) = pt at hnoToxChoice ⊢
  generalize s2.resolvePlayerCounterReplacements defn .poison srcEvent.toxic pt dc s2.replacementOrder = tres at hnoToxChoice ⊢
  rcases tres with ⟨toxicAmt, applied, ch?, capApplied⟩
  dsimp only at hnoToxChoice ⊢
  rw [hnoToxChoice]
  cases capApplied <;> by_cases hta : toxicAmt > 0 <;>
    simp only [hta, Bool.false_eq_true, ↓reduceIte] <;>
    split <;> rfl

/-- CR 702.164c / 101.2 / 108.4a / 119.8 / 120.3g / 122.1f / 614.1a: When `playerCantLoseLife defn`
holds (CR 119.8, with `playerLifeTotalCantChange = false`), positive unprevented combat damage
dealt by a non-Infect creature with Toxic (`srcEvent.toxic > 0`) records `GameEvent.damagedPlayer`,
records ZERO `GameEvent.life` loss, AND STILL gives `toxicAmt` poison counters. -/
theorem dealCombatStepToPlayerDealt_toxic_cantLoseLife (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (evBefore : Nat) (src : GameObject) (srcEvent : EventObject)
    (defn : PlayerId) (defnName : String) (rep : DamageReplacementResult)
    (hnoPrevAmt : rep.preventedAmount = 0)
    (hpos : rep.amount > 0)
    (hnoInf : g.damageSourceHasInfect (some src) srcEvent = false)
    (hnoPlayerInf : g.damageToPlayerAsInfectPreBatch defn = false)
    (htox : srcEvent.toxic > 0)
    (hlifeCan :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      g1.playerLifeTotalCantChange defn = false)
    (hcantLose :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      g1.playerCantLoseLife defn = true)
    (hnoToxChoice :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      (g1.resolvePlayerCounterReplacements defn .poison srcEvent.toxic putter dealtCause (order := g1.replacementOrder)).2.2.1 = none) :
    let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
    let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
      (cause := dealtCause))
    let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
    let (toxicAmt, applied, _, capApplied) :=
      g1.resolvePlayerCounterReplacements defn .poison srcEvent.toxic putter dealtCause (order := g1.replacementOrder)
    let g1b := g1.consumeReplacementOrder applied
    let g1c := if capApplied then g1b.applyPlayerCounterCapEffect defn .poison dealtCause else g1b
    let g2 :=
      if toxicAmt > 0 then
        (g1c.record (GameEvent.poisoned g1c.turnNumber defn toxicAmt
          (byPlayer := putter) (cause := dealtCause))).logMsg
          s!"{defnName} gets {toxicAmt} poison counter(s) (toxic)"
      else g1c
    (g.dealCombatStepToPlayerDealt dealtBySrc fs evBefore src srcEvent defn defnName rep).1 =
      if src.status.blocked then
        g2.logMsg s!"{g2.name src} tramples for {rep.amount} to {defnName} (can't lose life, CR 119.8)"
      else
        g2.logMsg s!"{g2.name src} deals {rep.amount} combat damage to {defnName} (can't lose life, CR 119.8)" := by
  dsimp only at hlifeCan hcantLose hnoToxChoice ⊢
  unfold dealCombatStepToPlayerDealt
  simp only [Id.run, hnoPrevAmt, Nat.lt_irrefl, ↓reduceIte, hnoInf, hnoPlayerInf, Bool.false_or,
    hpos, htox, decide_true, Bool.and_self, Bool.false_eq_true, Bool.not_false, Bool.true_and]
  generalize rep.cause.getD (.turnBased (.dealCombatDamage fs)) = dc at hlifeCan hcantLose hnoToxChoice ⊢
  generalize g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true (cause := dc)) = s1 at hlifeCan hcantLose hnoToxChoice ⊢
  simp only [hlifeCan, hcantLose, Bool.false_eq_true, ↓reduceIte, Bool.not_false, pure]
  generalize (srcEvent.controller.orElse fun _ => srcEvent.id.map fun _ => srcEvent.owner) = pt at hnoToxChoice ⊢
  generalize s1.resolvePlayerCounterReplacements defn .poison srcEvent.toxic pt dc s1.replacementOrder = tres at hnoToxChoice ⊢
  rcases tres with ⟨toxicAmt, applied, ch?, capApplied⟩
  dsimp only at hnoToxChoice ⊢
  rw [hnoToxChoice]
  cases capApplied <;> by_cases hta : toxicAmt > 0 <;>
    simp only [hta, Bool.false_eq_true, ↓reduceIte] <;>
    split <;> split <;> rfl

/-- CR 702.164c / 108.4a / 120.3g / 120.4c / 614.1a: When `damageReducesLifeToAtLeastOne defn`
holds (e.g., *Angel's Grace* life-clamping), positive unprevented combat damage dealt by a
non-Infect creature with Toxic (`srcEvent.toxic > 0`) defers life loss while STILL recording
`GameEvent.damagedPlayer` and Toxic `GameEvent.poisoned` for `toxicAmt`. -/
theorem dealCombatStepToPlayerDealt_toxic_clampedAtOne (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (evBefore : Nat) (src : GameObject) (srcEvent : EventObject)
    (defn : PlayerId) (defnName : String) (rep : DamageReplacementResult)
    (hnoPrevAmt : rep.preventedAmount = 0)
    (hpos : rep.amount > 0)
    (hnoInf : g.damageSourceHasInfect (some src) srcEvent = false)
    (hnoPlayerInf : g.damageToPlayerAsInfectPreBatch defn = false)
    (htox : srcEvent.toxic > 0)
    (hlifeCan :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      g1.playerLifeTotalCantChange defn = false)
    (hcanLose :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      g1.playerCantLoseLife defn = false)
    (hclamp :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      g1.damageReducesLifeToAtLeastOne defn = true)
    (hnoToxChoice :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      (g1.resolvePlayerCounterReplacements defn .poison srcEvent.toxic putter dealtCause (order := g1.replacementOrder)).2.2.1 = none)
    (hclampAfter :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let (toxicAmt, applied, _, capApplied) :=
        g1.resolvePlayerCounterReplacements defn .poison srcEvent.toxic putter dealtCause (order := g1.replacementOrder)
      let g1b := g1.consumeReplacementOrder applied
      let g1c := if capApplied then g1b.applyPlayerCounterCapEffect defn .poison dealtCause else g1b
      let g2 :=
        if toxicAmt > 0 then
          (g1c.record (GameEvent.poisoned g1c.turnNumber defn toxicAmt
            (byPlayer := putter) (cause := dealtCause))).logMsg
            s!"{defnName} gets {toxicAmt} poison counter(s) (toxic)"
        else g1c
      g2.damageReducesLifeToAtLeastOne defn = true) :
    let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
    let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
      (cause := dealtCause))
    let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
    let (toxicAmt, applied, _, capApplied) :=
      g1.resolvePlayerCounterReplacements defn .poison srcEvent.toxic putter dealtCause (order := g1.replacementOrder)
    let g1b := g1.consumeReplacementOrder applied
    let g1c := if capApplied then g1b.applyPlayerCounterCapEffect defn .poison dealtCause else g1b
    let g2 :=
      if toxicAmt > 0 then
        (g1c.record (GameEvent.poisoned g1c.turnNumber defn toxicAmt
          (byPlayer := putter) (cause := dealtCause))).logMsg
          s!"{defnName} gets {toxicAmt} poison counter(s) (toxic)"
      else g1c
    (g.dealCombatStepToPlayerDealt dealtBySrc fs evBefore src srcEvent defn defnName rep).1 =
      if src.status.blocked then
        g2.logMsg s!"{g2.name src} tramples for {rep.amount} to {defnName}"
      else
        g2.logMsg s!"{g2.name src} deals {rep.amount} combat damage to {defnName}" := by
  dsimp only at hlifeCan hcanLose hclamp hnoToxChoice hclampAfter ⊢
  unfold dealCombatStepToPlayerDealt
  simp only [Id.run, hnoPrevAmt, Nat.lt_irrefl, ↓reduceIte, hnoInf, hnoPlayerInf, Bool.false_or,
    hpos, htox, decide_true, Bool.and_self, Bool.false_eq_true, Bool.not_false, Bool.true_and]
  generalize rep.cause.getD (.turnBased (.dealCombatDamage fs)) = dc at hlifeCan hcanLose hclamp hnoToxChoice hclampAfter ⊢
  generalize g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true (cause := dc)) = s1 at hlifeCan hcanLose hclamp hnoToxChoice hclampAfter ⊢
  simp only [hlifeCan, hcanLose, hclamp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  generalize (srcEvent.controller.orElse fun _ => srcEvent.id.map fun _ => srcEvent.owner) = pt at hnoToxChoice hclampAfter ⊢
  generalize s1.resolvePlayerCounterReplacements defn .poison srcEvent.toxic pt dc s1.replacementOrder = tres at hnoToxChoice hclampAfter ⊢
  rcases tres with ⟨toxicAmt, applied, ch?, capApplied⟩
  dsimp only at hnoToxChoice hclampAfter ⊢
  rw [hnoToxChoice]
  cases capApplied <;> simp only [Bool.false_eq_true, ↓reduceIte] at hclampAfter ⊢ <;>
    (by_cases hta : toxicAmt > 0 <;>
      simp only [hta, ↓reduceIte] at hclampAfter ⊢ <;>
      simp only [hclampAfter, ↓reduceIte, pure] <;>
      split <;> split <;> rfl)

/-- CR 702.164c / 702.90b / 108.4a / 120.3b,g / 122.1f / 614.1a: When a combat-damage
source has BOTH Toxic (`srcEvent.toxic > 0`) AND Infect (`damageSourceHasInfect = true`), positive
unprevented combat damage to a player records `GameEvent.damagedPlayer`, gives Infect poison
counters (`poisonAmt`, for `rep.amount.toNat`), AND additionally gives Toxic poison counters
(`toxicAmt`, for `srcEvent.toxic`), with zero `GameEvent.life` loss. -/
theorem dealCombatStepToPlayerDealt_toxic_with_infect_additive (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (evBefore : Nat) (src : GameObject) (srcEvent : EventObject)
    (defn : PlayerId) (defnName : String) (rep : DamageReplacementResult)
    (hnoPrevAmt : rep.preventedAmount = 0)
    (hpos : rep.amount > 0)
    (hinf : g.damageSourceHasInfect (some src) srcEvent = true)
    (htox : srcEvent.toxic > 0)
    (hnoToxChoice :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let (poisonAmt, pApp, pCap) :=
        g1.resolvePlayerCounterReplacementsSuppressed defn .poison rep.amount.toNat putter dealtCause (order := g1.replacementOrder)
      let g1b := g1.consumeReplacementOrder pApp
      let g1c := if pCap then g1b.applyPlayerCounterCapEffect defn .poison dealtCause else g1b
      let g2 :=
        if poisonAmt > 0 then
          g1c.record (GameEvent.poisoned g1c.turnNumber defn poisonAmt
            (byPlayer := putter) (cause := dealtCause))
        else g1c
      let defnPoison := (g2.findPlayer? defn).map (·.poison) |>.getD 0
      let g3 := g2.logMsg s!"{g2.name src} deals {rep.amount} combat damage to {defnName} ({defnPoison} poison)"
      (g3.resolvePlayerCounterReplacements defn .poison srcEvent.toxic putter dealtCause (order := g3.replacementOrder)).2.2.1 = none) :
    let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
    let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
      (cause := dealtCause))
    let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
    let (poisonAmt, pApp, pCap) :=
      g1.resolvePlayerCounterReplacementsSuppressed defn .poison rep.amount.toNat putter dealtCause (order := g1.replacementOrder)
    let g1b := g1.consumeReplacementOrder pApp
    let g1c := if pCap then g1b.applyPlayerCounterCapEffect defn .poison dealtCause else g1b
    let g2 :=
      if poisonAmt > 0 then
        g1c.record (GameEvent.poisoned g1c.turnNumber defn poisonAmt
          (byPlayer := putter) (cause := dealtCause))
      else g1c
    let defnPoison := (g2.findPlayer? defn).map (·.poison) |>.getD 0
    let g3 := g2.logMsg s!"{g2.name src} deals {rep.amount} combat damage to {defnName} ({defnPoison} poison)"
    let (toxicAmt, tApp, _, tCap) :=
      g3.resolvePlayerCounterReplacements defn .poison srcEvent.toxic putter dealtCause (order := g3.replacementOrder)
    let g3b := g3.consumeReplacementOrder tApp
    let g3c := if tCap then g3b.applyPlayerCounterCapEffect defn .poison dealtCause else g3b
    let g4 :=
      if toxicAmt > 0 then
        (g3c.record (GameEvent.poisoned g3c.turnNumber defn toxicAmt
          (byPlayer := putter) (cause := dealtCause))).logMsg
          s!"{defnName} gets {toxicAmt} poison counter(s) (toxic)"
      else g3c
    (g.dealCombatStepToPlayerDealt dealtBySrc fs evBefore src srcEvent defn defnName rep).1 = g4 := by
  dsimp only at hnoToxChoice ⊢
  unfold dealCombatStepToPlayerDealt
  simp only [Id.run, hnoPrevAmt, Nat.lt_irrefl, ↓reduceIte, hinf, Bool.true_or, hpos, htox,
    decide_true, Bool.and_self, Bool.not_true, Bool.false_and, Bool.false_eq_true]
  generalize rep.cause.getD (.turnBased (.dealCombatDamage fs)) = dc at hnoToxChoice ⊢
  generalize g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true (cause := dc)) = s1 at hnoToxChoice ⊢
  generalize (srcEvent.controller.orElse fun _ => srcEvent.id.map fun _ => srcEvent.owner) = pt at hnoToxChoice ⊢
  generalize s1.resolvePlayerCounterReplacementsSuppressed defn .poison rep.amount.toNat pt dc s1.replacementOrder = pres at hnoToxChoice ⊢
  rcases pres with ⟨poisonAmt, pApp, pCap⟩
  dsimp only at hnoToxChoice ⊢
  cases pCap <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnoToxChoice ⊢
  · by_cases hpa : poisonAmt > 0 <;> simp only [hpa, ↓reduceIte] at hnoToxChoice ⊢
    · generalize ((s1.consumeReplacementOrder pApp).record (GameEvent.poisoned (s1.consumeReplacementOrder pApp).turnNumber defn poisonAmt (byPlayer := pt) (cause := dc))) = s2 at hnoToxChoice ⊢
      generalize (s2.logMsg s!"{s2.name src} deals {rep.amount} combat damage to {defnName} ({(s2.findPlayer? defn).map (·.poison) |>.getD 0} poison)") = s3 at hnoToxChoice ⊢
      generalize s3.resolvePlayerCounterReplacements defn .poison srcEvent.toxic pt dc s3.replacementOrder = tres at hnoToxChoice ⊢
      rcases tres with ⟨toxicAmt, tApp, tCh?, tCap⟩
      dsimp only at hnoToxChoice ⊢
      rw [hnoToxChoice]
      cases tCap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        (by_cases hta : toxicAmt > 0 <;> simp only [hta, ↓reduceIte, pure] <;> split <;> rfl)
    · generalize (s1.consumeReplacementOrder pApp) = s2 at hnoToxChoice ⊢
      generalize (s2.logMsg s!"{s2.name src} deals {rep.amount} combat damage to {defnName} ({(s2.findPlayer? defn).map (·.poison) |>.getD 0} poison)") = s3 at hnoToxChoice ⊢
      generalize s3.resolvePlayerCounterReplacements defn .poison srcEvent.toxic pt dc s3.replacementOrder = tres at hnoToxChoice ⊢
      rcases tres with ⟨toxicAmt, tApp, tCh?, tCap⟩
      dsimp only at hnoToxChoice ⊢
      rw [hnoToxChoice]
      cases tCap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        (by_cases hta : toxicAmt > 0 <;> simp only [hta, ↓reduceIte, pure] <;> split <;> rfl)
  · by_cases hpa : poisonAmt > 0 <;> simp only [hpa, ↓reduceIte] at hnoToxChoice ⊢
    · generalize (((s1.consumeReplacementOrder pApp).applyPlayerCounterCapEffect defn .poison dc).record (GameEvent.poisoned ((s1.consumeReplacementOrder pApp).applyPlayerCounterCapEffect defn .poison dc).turnNumber defn poisonAmt (byPlayer := pt) (cause := dc))) = s2 at hnoToxChoice ⊢
      generalize (s2.logMsg s!"{s2.name src} deals {rep.amount} combat damage to {defnName} ({(s2.findPlayer? defn).map (·.poison) |>.getD 0} poison)") = s3 at hnoToxChoice ⊢
      generalize s3.resolvePlayerCounterReplacements defn .poison srcEvent.toxic pt dc s3.replacementOrder = tres at hnoToxChoice ⊢
      rcases tres with ⟨toxicAmt, tApp, tCh?, tCap⟩
      dsimp only at hnoToxChoice ⊢
      rw [hnoToxChoice]
      cases tCap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        (by_cases hta : toxicAmt > 0 <;> simp only [hta, ↓reduceIte, pure] <;> split <;> rfl)
    · generalize ((s1.consumeReplacementOrder pApp).applyPlayerCounterCapEffect defn .poison dc) = s2 at hnoToxChoice ⊢
      generalize (s2.logMsg s!"{s2.name src} deals {rep.amount} combat damage to {defnName} ({(s2.findPlayer? defn).map (·.poison) |>.getD 0} poison)") = s3 at hnoToxChoice ⊢
      generalize s3.resolvePlayerCounterReplacements defn .poison srcEvent.toxic pt dc s3.replacementOrder = tres at hnoToxChoice ⊢
      rcases tres with ⟨toxicAmt, tApp, tCh?, tCap⟩
      dsimp only at hnoToxChoice ⊢
      rw [hnoToxChoice]
      cases tCap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        (by_cases hta : toxicAmt > 0 <;> simp only [hta, ↓reduceIte, pure] <;> split <;> rfl)

/-- CR 120.8 / 702.164c: When `rep.preventedAmount = 0` and `rep.amount ≤ 0`,
`Game.dealCombatStepToPlayerDealt` records ZERO `GameEvent.damagedPlayer`, ZERO `GameEvent.life`,
and ZERO `GameEvent.poisoned`—even when `srcEvent.toxic > 0`! -/
theorem dealCombatStepToPlayerDealt_toxic_zero_damage_no_poison (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (evBefore : Nat) (src : GameObject) (srcEvent : EventObject)
    (defn : PlayerId) (defnName : String) (rep : DamageReplacementResult)
    (hnoPrevAmt : rep.preventedAmount = 0)
    (hnonPos : ¬(rep.amount > 0))
    (hnoInf : g.damageSourceHasInfect (some src) srcEvent = false)
    (hnoPlayerInf : g.damageToPlayerAsInfectPreBatch defn = false)
    (hlifeCan : g.playerLifeTotalCantChange defn = false)
    (hcanLose : g.playerCantLoseLife defn = false)
    (hnoClamp : g.damageReducesLifeToAtLeastOne defn = false) :
    let defnLife := (g.findPlayer? defn).map (·.life) |>.getD 0
    (g.dealCombatStepToPlayerDealt dealtBySrc fs evBefore src srcEvent defn defnName rep).1 =
      if src.status.blocked then
        g.logMsg s!"{g.name src} tramples for {rep.amount} to {defnName} ({defnLife} life)"
      else
        g.logMsg s!"{g.name src} deals {rep.amount} combat damage to {defnName} ({defnLife} life)" := by
  intro defnLife
  unfold dealCombatStepToPlayerDealt
  simp only [Id.run, hnoPrevAmt, Nat.lt_irrefl, ↓reduceIte, hnoInf, hnoPlayerInf, Bool.false_or,
    hnonPos, decide_false, Bool.false_and, Bool.false_eq_true, Bool.not_false, Bool.and_self,
    hlifeCan, hcanLose, hnoClamp, pure]
  split <;> split <;> rfl

/-- CR 702.164b–c: When `srcEvent.toxic = 0` (no toxic, `toxic 0`, or Layer-6 stripped) and
`damageSourceHasInfect = false`, positive unprevented combat damage records ONLY `damagedPlayer`
and normal `GameEvent.life` loss—ZERO `GameEvent.poisoned` events. -/
theorem dealCombatStepToPlayerDealt_zero_toxic_no_poison (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (evBefore : Nat) (src : GameObject) (srcEvent : EventObject)
    (defn : PlayerId) (defnName : String) (rep : DamageReplacementResult)
    (hnoPrevAmt : rep.preventedAmount = 0)
    (hpos : rep.amount > 0)
    (hnoInf : g.damageSourceHasInfect (some src) srcEvent = false)
    (hnoPlayerInf : g.damageToPlayerAsInfectPreBatch defn = false)
    (hnoTox : srcEvent.toxic = 0)
    (hlifeCan :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      g1.playerLifeTotalCantChange defn = false)
    (hcanLose :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      g1.playerCantLoseLife defn = false)
    (hnoClamp :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      g1.damageReducesLifeToAtLeastOne defn = false)
    (hnoClampAfter :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
        (cause := dealtCause))
      let lossRes := g1.replaceLifeLossAmount defn rep.amount.toNat dealtCause
      let g2 :=
        if lossRes.1 > 0 then
          g1.record (GameEvent.life g1.turnNumber defn lossRes.1 false true true (cause := lossRes.2))
        else g1
      g2.damageReducesLifeToAtLeastOne defn = false) :
    let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
    let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
      (cause := dealtCause))
    let lossRes := g1.replaceLifeLossAmount defn rep.amount.toNat dealtCause
    let g2 :=
      if lossRes.1 > 0 then
        g1.record (GameEvent.life g1.turnNumber defn lossRes.1 false true true (cause := lossRes.2))
      else g1
    let defnLife := (g2.findPlayer? defn).map (·.life) |>.getD 0
    (g.dealCombatStepToPlayerDealt dealtBySrc fs evBefore src srcEvent defn defnName rep).1 =
      if src.status.blocked then
        g2.logMsg s!"{g2.name src} tramples for {rep.amount} to {defnName} ({defnLife} life)"
      else
        g2.logMsg s!"{g2.name src} deals {rep.amount} combat damage to {defnName} ({defnLife} life)" := by
  dsimp only at hlifeCan hcanLose hnoClamp hnoClampAfter ⊢
  unfold dealCombatStepToPlayerDealt
  simp only [Id.run, hnoPrevAmt, Nat.lt_irrefl, ↓reduceIte, hnoInf, hnoPlayerInf, Bool.false_or,
    hpos, hnoTox, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, Bool.not_false]
  generalize rep.cause.getD (.turnBased (.dealCombatDamage fs)) = dc at hlifeCan hcanLose hnoClamp hnoClampAfter ⊢
  generalize g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true (cause := dc)) = s1 at hlifeCan hcanLose hnoClamp hnoClampAfter ⊢
  simp only [hlifeCan, hcanLose, hnoClamp, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
    Bool.true_and]
  by_cases hloss : (s1.replaceLifeLossAmount defn rep.amount.toNat dc).1 > 0 <;>
    simp only [hloss, ↓reduceIte] at hnoClampAfter ⊢ <;>
    simp only [hnoClampAfter, Bool.false_eq_true, ↓reduceIte, pure] <;>
    split <;> split <;> rfl

/-- CR 615.1 / 702.164c: When combat damage to a player is fully prevented
(`Game.dealCombatStepToPlayerPrevented` with no deal-back, token, or reflexive riders), ZERO
`GameEvent.damagedPlayer`, ZERO `GameEvent.poisoned`, and ZERO `GameEvent.life` events are
recorded—even when `srcEvent.toxic > 0`. -/
theorem dealCombatStepToPlayerPrevented_no_toxic_poison (g : Game)
    (src : GameObject) (srcEvent : EventObject) (defn : PlayerId) (defnName : String)
    (rep : DamageReplacementResult)
    (hnoBack : rep.dealBackSpecs = #[])
    (hnoGain : rep.gainLifeSpecs = #[] := by rfl)
    (hnoTok : rep.createTokenSpecs = #[])
    (hnoRefl : rep.reflexivePreventSpecs = #[]) :
    let g1 :=
      if rep.preventedAmount > 0 then
        let prevCause :=
          g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
            (fallbackCtrl := (g.controllerOf src).orElse (fun _ => some defn))
        g.record (GameEvent.damagePrevented g.turnNumber srcEvent (.player defn)
          rep.preventedAmount prevCause)
      else g
    g.dealCombatStepToPlayerPrevented src srcEvent defn defnName rep =
      if g1.playerProtectedFrom defn (some src) then
        g1.logMsg s!"combat damage to {defnName} is prevented"
      else
        g1.logMsg s!"combat damage from {g1.name src} is prevented" := by
  unfold dealCombatStepToPlayerPrevented
  simp only [Id.run, hnoBack, hnoGain, hnoTok, hnoRefl, queuePreventedDamageReflexive, Array.foldl_empty]
  by_cases hpa : rep.preventedAmount > 0 <;>
    simp only [hpa, ↓reduceIte] <;>
    rfl

private theorem applyDrawHalfSpecs_empty_tox (g : Game) :
    g.applyDrawHalfSpecs #[] = g := rfl

/-- CR 702.164b–c / 510.2 / 613.1f: End-to-end `Game.dealCombatStepToPlayerOrPw` dispatch for a
live battlefield attacker `src` attacking a living opponent `defn` (not a planeswalker or battle,
no replacement choice, no permanent redirect, `rep.prevented = false`, no riders): snapshots
`srcEvent := g.snapshot src`—whose `srcEvent.toxic` equals `KeywordAbility.toxicTotal (g.evalLayer6 src).kw`
by `snapshot_toxic_eq_evalLayer6`—and dispatches directly to `Game.dealCombatStepToPlayerDealt`. -/
theorem dealCombatStepToPlayerOrPw_player_dealt_uses_snapshot_toxic (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (combatCause : Option EventCause) (k evBefore : Nat)
    (srcId : ObjectId) (amt : Int) (src : GameObject) (rep : DamageReplacementResult)
    (hsrc : g.findObject? srcId = some src)
    (hsrcBf : src.isOnBattlefield = true)
    (hnotPw : ∀ pid, src.status.attackingTarget ≠ some (.planeswalker pid))
    (hnotBat : ∀ bid, src.status.attackingTarget ≠ some (.battle bid))
    (hlivingOpp : g.isLivingOpponentOf ((g.controllerOf src).getD g.activePlayer)
      (g.defendingPlayerOf src) = true)
    (hrep : g.replaceDamage amt (src? := some src) (srcEvent? := some (g.snapshot src))
      (recipientPlayer? := some (g.defendingPlayerOf src)) (combat := true)
      (cause := combatCause) = rep)
    (hchoice : rep.choice? = none)
    (hnoApp : rep.applied = #[])
    (hnoCons : rep.consumedPreventions = #[])
    (hnoConsRedir : rep.consumedRedirects = #[])
    (hnoRedir : rep.redirectedTo? = none)
    (hnoRedirP : rep.redirectedToPlayer? = none := by rfl)
    (hnoSplitRedir : rep.splitRedirectSpecs = #[])
    (hnoPutSrc : rep.putCountersOnSource = #[])
    (hnoMill : rep.millEachOpponentSpecs = #[])
    (hnoDrawHalf : rep.drawHalfSpecs = #[])
    (hnoPrev : rep.prevented = false)
    (hnoCounterChoice :
      let srcEvent := g.snapshot src
      let defn := g.defendingPlayerOf src
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let hasInf := g.damageSourceHasInfect (some src) srcEvent || g.damageToPlayerAsInfectPreBatch defn
      let counterPutter? := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      (if rep.prevented || rep.amount <= 0 || rep.redirectedTo?.isSome ||
          g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay then
        none
      else
        if hasInf then
          (g.resolvePlayerCounterReplacements defn .poison rep.amount.toNat counterPutter? dealtCause (order := g.replacementOrder)).2.2.1
        else if srcEvent.toxic > 0 then
          (g.resolvePlayerCounterReplacements defn .poison srcEvent.toxic counterPutter? dealtCause (order := g.replacementOrder)).2.2.1
        else none) = none) :
    let srcEvent := g.snapshot src
    let defn := g.defendingPlayerOf src
    let g1 := (g.dealCombatStepToPlayerDealt dealtBySrc fs evBefore src srcEvent defn
      (g.playerName defn) rep).1
    srcEvent.toxic = KeywordAbility.toxicTotal (g.evalLayer6 src).kw ∧
    (g.dealCombatStepToPlayerOrPw dealtBySrc fs combatCause k evBefore srcId amt).1 =
      if g1.sbaPaused then g1.chainWork (.dealAssignedCombatDamage (k + 1)) else g1 := by
  refine ⟨snapshot_toxic_eq_evalLayer6 g src, ?_⟩
  unfold dealCombatStepToPlayerOrPw applyCombatDamageToPlayerRep
  dsimp only at hnoCounterChoice
  simp only [hnoPrev, hnoRedir, Option.isSome_none, Bool.false_or, Bool.or_false] at hnoCounterChoice
  cases ht : src.status.attackingTarget with
  | none =>
    simp only [hsrc, hsrcBf, Option.filter, ↓reduceIte, Option.isSome_none,
      Bool.false_eq_true, hlivingOpp, hrep, hchoice, hnoPrev, hnoRedir, hnoRedirP, Bool.false_or, Bool.or_false,
      Bool.false_and, hnoCounterChoice, hnoApp, hnoCons, hnoConsRedir, consumeReplacementOrder,
      consumeFinitePreventions, consumeFiniteRedirects, Array.isEmpty_empty, Bool.or_true, hnoSplitRedir, Option.bind_none,
      hnoPutSrc, hnoMill, hnoDrawHalf, Array.foldl_empty, applyDrawHalfSpecs_empty_tox]
    generalize (g.dealCombatStepToPlayerDealt dealtBySrc fs evBefore src (g.snapshot src)
      (g.defendingPlayerOf src) (g.playerName (g.defendingPlayerOf src)) rep) = res
    by_cases hsba : res.1.sbaPaused <;> simp [hsba]
  | some t =>
    cases t with
    | player _ =>
      simp only [hsrc, hsrcBf, Option.filter, ↓reduceIte, Option.isSome_none,
        Bool.false_eq_true, hlivingOpp, hrep, hchoice, hnoPrev, hnoRedir, hnoRedirP, Bool.false_or, Bool.or_false,
        Bool.false_and, hnoCounterChoice, hnoApp, hnoCons, hnoConsRedir, consumeReplacementOrder,
        consumeFinitePreventions, consumeFiniteRedirects, Array.isEmpty_empty, Bool.or_true, hnoSplitRedir, Option.bind_none,
        hnoPutSrc, hnoMill, hnoDrawHalf, Array.foldl_empty, applyDrawHalfSpecs_empty_tox]
      generalize (g.dealCombatStepToPlayerDealt dealtBySrc fs evBefore src (g.snapshot src)
        (g.defendingPlayerOf src) (g.playerName (g.defendingPlayerOf src)) rep) = res
      by_cases hsba : res.1.sbaPaused <;> simp [hsba]
    | planeswalker pid => exact absurd ht (hnotPw pid)
    | battle bid => exact absurd ht (hnotBat bid)

/-- CR 615.1 / 702.164c: End-to-end `Game.dealCombatStepToPlayerOrPw` dispatch when combat damage
to the defending player is prevented (`rep.prevented = true`, no redirect/riders) routes to
`Game.dealCombatStepToPlayerPrevented` and gives ZERO Toxic poison counters. -/
theorem dealCombatStepToPlayerOrPw_player_prevented_no_toxic (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (combatCause : Option EventCause) (k evBefore : Nat)
    (srcId : ObjectId) (amt : Int) (src : GameObject) (rep : DamageReplacementResult)
    (hsrc : g.findObject? srcId = some src)
    (hsrcBf : src.isOnBattlefield = true)
    (hnotPw : ∀ pid, src.status.attackingTarget ≠ some (.planeswalker pid))
    (hnotBat : ∀ bid, src.status.attackingTarget ≠ some (.battle bid))
    (hlivingOpp : g.isLivingOpponentOf ((g.controllerOf src).getD g.activePlayer)
      (g.defendingPlayerOf src) = true)
    (hrep : g.replaceDamage amt (src? := some src) (srcEvent? := some (g.snapshot src))
      (recipientPlayer? := some (g.defendingPlayerOf src)) (combat := true)
      (cause := combatCause) = rep)
    (hchoice : rep.choice? = none)
    (hnoApp : rep.applied = #[])
    (hnoCons : rep.consumedPreventions = #[])
    (hnoConsRedir : rep.consumedRedirects = #[])
    (hnoRedir : rep.redirectedTo? = none)
    (hnoRedirP : rep.redirectedToPlayer? = none := by rfl)
    (hnoSplitRedir : rep.splitRedirectSpecs = #[])
    (hnoPutSrc : rep.putCountersOnSource = #[])
    (hnoMill : rep.millEachOpponentSpecs = #[])
    (hnoDrawHalf : rep.drawHalfSpecs = #[])
    (hprev : rep.prevented = true) :
    let defn := g.defendingPlayerOf src
    let g1 := g.dealCombatStepToPlayerPrevented src (g.snapshot src) defn (g.playerName defn) rep
    (g.dealCombatStepToPlayerOrPw dealtBySrc fs combatCause k evBefore srcId amt).1 =
      if g1.sbaPaused then g1.chainWork (.dealAssignedCombatDamage (k + 1)) else g1 := by
  unfold dealCombatStepToPlayerOrPw applyCombatDamageToPlayerRep
  cases ht : src.status.attackingTarget with
  | none =>
    simp only [hsrc, hsrcBf, Option.filter, ↓reduceIte, Option.isSome_none,
      Bool.false_eq_true, hlivingOpp, hrep, hchoice, hprev, Bool.true_or, Bool.false_and, hnoApp, hnoCons, hnoConsRedir, consumeReplacementOrder,
      consumeFinitePreventions, consumeFiniteRedirects, Array.isEmpty_empty, Bool.or_true, hnoRedir, hnoRedirP, hnoSplitRedir, Option.bind_none,
      hnoPutSrc, hnoMill, hnoDrawHalf, Array.foldl_empty, applyDrawHalfSpecs_empty_tox]
    split <;> rfl
  | some t =>
    cases t with
    | player _ =>
      simp only [hsrc, hsrcBf, Option.filter, ↓reduceIte, Option.isSome_none,
        Bool.false_eq_true, hlivingOpp, hrep, hchoice, hprev, Bool.true_or, Bool.false_and, hnoApp, hnoCons, hnoConsRedir, consumeReplacementOrder,
        consumeFinitePreventions, consumeFiniteRedirects, Array.isEmpty_empty, Bool.or_true, hnoRedir, hnoRedirP, hnoSplitRedir, Option.bind_none,
        hnoPutSrc, hnoMill, hnoDrawHalf, Array.foldl_empty, applyDrawHalfSpecs_empty_tox]
      split <;> rfl
    | planeswalker pid => exact absurd ht (hnotPw pid)
    | battle bid => exact absurd ht (hnotBat bid)

/-! ### 8. CR 702.164c / CR 120.3g — Strict Exclusions (Non-Player Combat Damage & Noncombat Damage) -/

/-- CR 702.164c / 120.3c / 506.2: Combat damage dealt by a creature with Toxic to an attacked
planeswalker (`src.status.attackingTarget = some (.planeswalker pwId)`) routes strictly to
`Game.markDamageOn pw`—never to `dealCombatStepToPlayerDealt`, giving ZERO Toxic poison counters. -/
theorem dealCombatStepToPlayerOrPw_planeswalker_no_toxic (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (combatCause : Option EventCause) (k evBefore : Nat)
    (srcId pwId : ObjectId) (amt : Int) (src pw : GameObject) (rep : DamageReplacementResult)
    (hsrc : g.findObject? srcId = some src)
    (hsrcBf : src.isOnBattlefield = true)
    (htgt : src.status.attackingTarget = some (.planeswalker pwId))
    (hpw : g.findObject? pwId = some pw)
    (hpwBf : pw.isOnBattlefield = true)
    (hrep : g.replaceDamage amt (src? := some src) (srcEvent? := some (g.snapshot src))
      (recipientPerm? := some pw) (combat := true) (cause := combatCause) = rep)
    (hchoice : rep.choice? = none)
    (hnoRedirP : rep.redirectedToPlayer? = none := by rfl) :
    let g1 := g.markDamageOn pw amt s!"{g.name src} deals {rep.amount} combat damage to {g.name pw}"
      (deathtouch := g.hasDeathtouch src) (combat := true)
      (source := some (g.snapshot src)) (sourceObj := some src)
      (replaced := some rep) (consumeOrder := true) (cause := rep.cause)
    (g.dealCombatStepToPlayerOrPw dealtBySrc fs combatCause k evBefore srcId amt).1 =
      if g1.sbaPaused then g1.chainWork (.dealAssignedCombatDamage (k + 1)) else g1 := by
  unfold dealCombatStepToPlayerOrPw
  simp only [hsrc, hsrcBf, Option.filter, ↓reduceIte, htgt, Option.isSome_some,
    Option.bind_some, hpw, hpwBf, hrep, hchoice, hnoRedirP]
  split <;> rfl

/-- CR 702.164c / 120.3h / 310.6 / 506.2: Combat damage dealt by a creature with Toxic to an attacked
battle (`src.status.attackingTarget = some (.battle bId)`) routes strictly to `Game.markDamageOn b`
—never to `dealCombatStepToPlayerDealt`, giving ZERO Toxic poison counters. -/
theorem dealCombatStepToPlayerOrPw_battle_no_toxic (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (combatCause : Option EventCause) (k evBefore : Nat)
    (srcId bId : ObjectId) (amt : Int) (src bat : GameObject) (rep : DamageReplacementResult)
    (hsrc : g.findObject? srcId = some src)
    (hsrcBf : src.isOnBattlefield = true)
    (htgt : src.status.attackingTarget = some (.battle bId))
    (hbat : g.findObject? bId = some bat)
    (hbatBf : bat.isOnBattlefield = true)
    (hrep : g.replaceDamage amt (src? := some src) (srcEvent? := some (g.snapshot src))
      (recipientPerm? := some bat) (combat := true) (cause := combatCause) = rep)
    (hchoice : rep.choice? = none)
    (hnoRedirP : rep.redirectedToPlayer? = none := by rfl) :
    let g1 := g.markDamageOn bat amt s!"{g.name src} deals {rep.amount} combat damage to {g.name bat}"
      (deathtouch := g.hasDeathtouch src) (combat := true)
      (source := some (g.snapshot src)) (sourceObj := some src)
      (replaced := some rep) (consumeOrder := true) (cause := rep.cause)
    (g.dealCombatStepToPlayerOrPw dealtBySrc fs combatCause k evBefore srcId amt).1 =
      if g1.sbaPaused then g1.chainWork (.dealAssignedCombatDamage (k + 1)) else g1 := by
  unfold dealCombatStepToPlayerOrPw
  simp only [hsrc, hsrcBf, Option.filter, ↓reduceIte, htgt, Option.isSome_some,
    Option.bind_some, hbat, hbatBf, hrep, hchoice, hnoRedirP]
  split <;> rfl

/-- CR 702.164c / 614.9: When combat damage to a defending player is redirected to a battlefield
permanent (`rep.redirectedTo? = some redirId`), `Game.dealCombatStepToPlayerOrPw` routes strictly
to `Game.markDamageOn redirObj`—never to `dealCombatStepToPlayerDealt`, giving ZERO Toxic poison
counters. -/
theorem dealCombatStepToPlayerOrPw_redirected_to_permanent_no_toxic (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (combatCause : Option EventCause) (k evBefore : Nat)
    (srcId redirId : ObjectId) (amt : Int) (src redirObj : GameObject)
    (rep : DamageReplacementResult)
    (hsrc : g.findObject? srcId = some src)
    (hsrcBf : src.isOnBattlefield = true)
    (hnotPw : ∀ pid, src.status.attackingTarget ≠ some (.planeswalker pid))
    (hnotBat : ∀ bid, src.status.attackingTarget ≠ some (.battle bid))
    (hlivingOpp : g.isLivingOpponentOf ((g.controllerOf src).getD g.activePlayer)
      (g.defendingPlayerOf src) = true)
    (hrep : g.replaceDamage amt (src? := some src) (srcEvent? := some (g.snapshot src))
      (recipientPlayer? := some (g.defendingPlayerOf src)) (combat := true)
      (cause := combatCause) = rep)
    (hchoice : rep.choice? = none)
    (hnoApp : rep.applied = #[])
    (hnoCons : rep.consumedPreventions = #[])
    (hnoConsRedir : rep.consumedRedirects = #[])
    (hredir : rep.redirectedTo? = some redirId)
    (hnoRedirP : rep.redirectedToPlayer? = none := by rfl)
    (hfindRedir : g.findObject? redirId = some redirObj)
    (hredirBf : redirObj.isOnBattlefield = true)
    (hnoDrawHalf : rep.drawHalfSpecs = #[]) :
    let g1 := g.markDamageOn redirObj amt
      s!"{g.name src} deals {rep.amount} combat damage to {g.name redirObj} (redirected)"
      (deathtouch := g.hasDeathtouch src) (combat := true)
      (source := some (g.snapshot src)) (sourceObj := some src)
      (replaced := some { rep with redirectedTo? := none }) (consumeOrder := false)
      (cause := rep.cause)
    (g.dealCombatStepToPlayerOrPw dealtBySrc fs combatCause k evBefore srcId amt).1 =
      if g1.sbaPaused then g1.chainWork (.dealAssignedCombatDamage (k + 1)) else g1 := by
  unfold dealCombatStepToPlayerOrPw applyCombatDamageToPlayerRep
  cases ht : src.status.attackingTarget with
  | none =>
    simp only [hsrc, hsrcBf, Option.filter, ↓reduceIte, Option.isSome_none,
      Bool.false_eq_true, hlivingOpp, hrep, hchoice, hredir, hnoRedirP, Option.isSome_some, Bool.or_true, Bool.true_or,
      hnoApp, hnoCons, hnoConsRedir, consumeReplacementOrder,
      consumeFinitePreventions, consumeFiniteRedirects, Array.isEmpty_empty, Option.bind_some,
      hfindRedir, hredirBf, hnoDrawHalf, applyDrawHalfSpecs_empty_tox, Array.foldl_empty]
    split <;> rfl
  | some t =>
    cases t with
    | player _ =>
      simp only [hsrc, hsrcBf, Option.filter, ↓reduceIte, Option.isSome_none,
        Bool.false_eq_true, hlivingOpp, hrep, hchoice, hredir, hnoRedirP, Option.isSome_some, Bool.or_true, Bool.true_or,
        hnoApp, hnoCons, hnoConsRedir, consumeReplacementOrder,
        consumeFinitePreventions, consumeFiniteRedirects, Array.isEmpty_empty, Option.bind_some,
        hfindRedir, hredirBf, hnoDrawHalf, applyDrawHalfSpecs_empty_tox, Array.foldl_empty]
      split <;> rfl
    | planeswalker pid => exact absurd ht (hnotPw pid)
    | battle bid => exact absurd ht (hnotBat bid)

/-- CR 120.3e (contrast with CR 702.164c / 120.3g): Single-source combat damage dealt to a
creature (`Game.dealCombatStepToCreature`) routes strictly to `Game.markDamageOn t`—never to
`dealCombatStepToPlayerDealt`, giving ZERO Toxic poison counters. -/
theorem dealCombatStepToCreature_routes_to_markDamageOn_toxic (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (combatCause : Option EventCause) (k evBefore : Nat)
    (srcId tid : ObjectId) (amt : Int) (src t : GameObject)
    (hsrc : g.findObject? srcId = some src) (hsrcBf : src.isOnBattlefield = true)
    (ht : g.findObject? tid = some t) (htBf : t.isOnBattlefield = true)
    (hchoice :
      (g.replaceDamage amt (src? := some src) (srcEvent? := some (g.snapshot src))
        (recipientPerm? := some t) (combat := true) (cause := combatCause)).choice? = none)
    (hnoRedirP :
      (g.replaceDamage amt (src? := some src) (srcEvent? := some (g.snapshot src))
        (recipientPerm? := some t) (combat := true) (cause := combatCause)).redirectedToPlayer? = none) :
    let rep := g.replaceDamage amt (src? := some src) (srcEvent? := some (g.snapshot src))
      (recipientPerm? := some t) (combat := true) (cause := combatCause)
    let g1 := g.markDamageOn t amt
      s!"{g.name src} deals {rep.amount} combat damage to {g.name t}"
      (deathtouch := g.hasDeathtouch src) (combat := true)
      (source := some (g.snapshot src)) (sourceObj := some src)
      (replaced := some rep) (consumeOrder := true) (cause := rep.cause)
    (g.dealCombatStepToCreature dealtBySrc combatCause k evBefore srcId tid amt).1 =
      if g1.sbaPaused then g1.chainWork (.dealAssignedCombatDamage (k + 1)) else g1 := by
  unfold dealCombatStepToCreature
  simp only [hsrc, hsrcBf, ht, htBf, Option.filter, ↓reduceIte, hchoice, hnoRedirP]
  split <;> rfl

private theorem array_any_eq_false_of_forall_tox {α : Type} (xs : Array α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = false) : xs.any p = false := by
  rw [← Array.any_toList]
  exact Bool.eq_false_iff.mpr fun h1 => by
    rcases List.any_eq_true.mp h1 with ⟨x, hx, hpx⟩
    rw [h x (Array.mem_toList_iff.mp hx)] at hpx
    cases hpx

private theorem anyReplacement_eq_false_of_no_heal_tox (ab : StaticAbility)
    (p : Option Condition → StaticReplacementSpec → Bool)
    (hp : ∀ cond? sp, sp ≠ .healOtherDamageWhenDealt .self → p cond? sp = false)
    (hnoHeal : ∀ cond? spec, ab = .replacement cond? spec →
      StaticReplacementSpec.healOtherDamageWhenDealt .self ∉ spec.flatten) :
    ab.anyReplacement p = false := by
  unfold StaticAbility.anyReplacement
  cases ab with
  | replacement cond? spec =>
    apply array_any_eq_false_of_forall_tox
    intro sp hsp
    by_cases heq : sp = .healOtherDamageWhenDealt .self
    · subst heq; exact absurd hsp (hnoHeal cond? spec rfl)
    · exact hp cond? sp heq
  | _ => rfl

private def damageExcessTox (g : Game) (o : GameObject) (srcEvent : EventObject)
    (amt : Nat) (deathtouch : Bool := false) : Nat :=
  g.computeDamageExcess o srcEvent amt deathtouch

private theorem damageExcessTox_eq (g : Game) (o : GameObject) (srcEvent : EventObject) (amt : Nat) :
    g.computeDamageExcess o srcEvent amt false = damageExcessTox g o srcEvent amt := rfl

/-- CR 120.3e (contrast with CR 702.164c / 120.3g): `Game.applyMarkedDamage` on a pure creature (with `infect = false`,
no heal-other replacement, not a planeswalker or battle) records ONLY `GameEvent.damaged` and
`GameEvent.damageMarked`—never `GameEvent.poisoned`, regardless of `srcEvent.toxic`. -/
theorem applyMarkedDamage_creature_no_toxic_poison (g : Game) (o : GameObject)
    (srcEvent : EventObject) (amt : Nat) (combat : Bool) (dmgCause : EventCause) (msg : String)
    (hpos : amt > 0)
    (hnoHeal : ∀ ab ∈ g.staticAbilities o, ∀ cond? spec,
      ab = .replacement cond? spec →
        StaticReplacementSpec.healOtherDamageWhenDealt .self ∉ spec.flatten)
    (hfind : g.findObject? o.id = some o)
    (hisCrea : (g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat
      (cause := dmgCause) (excess := damageExcessTox g o srcEvent amt))).isCreature o = true)
    (hnotPw :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat
        (cause := dmgCause) (excess := damageExcessTox g o srcEvent amt))
      let g2 := g1.record (GameEvent.damageMarked g1.turnNumber o.id amt (cause := dmgCause))
      ∀ cur, g2.findObject? o.id = some cur → (cur.isOnBattlefield && g2.isPlaneswalker cur) = false)
    (hnotBat :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat
        (cause := dmgCause) (excess := damageExcessTox g o srcEvent amt))
      let g2 := g1.record (GameEvent.damageMarked g1.turnNumber o.id amt (cause := dmgCause))
      ∀ cur, g2.findObject? o.id = some cur → (cur.isOnBattlefield && g2.isBattle cur) = false) :
    let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat
      (cause := dmgCause) (excess := damageExcessTox g o srcEvent amt))
    let g2 := g1.record (GameEvent.damageMarked g1.turnNumber o.id amt (cause := dmgCause))
    g.applyMarkedDamage o srcEvent amt combat dmgCause msg (infect := false) =
      if !msg.isEmpty then g2.logMsg msg else g2 := by
  intro g1 g2
  unfold applyMarkedDamage
  simp only [hpos, decide_true, Bool.true_and, ↓reduceIte]
  rw [array_any_eq_false_of_forall_tox (g.staticAbilities o) _ (fun ab hab =>
    anyReplacement_eq_false_of_no_heal_tox ab _
      (fun cond? sp hne => by
        cases sp with
        | healOtherDamageWhenDealt sc => cases sc with | self => exact absurd rfl hne | _ => rfl
        | _ => rfl)
      (hnoHeal ab hab))]
  simp only [Bool.false_eq_true, ↓reduceIte, hfind, Option.getD_some]
  rw [damageExcessTox_eq]
  simp only [hisCrea, ↓reduceIte]
  cases hf2 : ((g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat
      (cause := dmgCause) (excess := damageExcessTox g o srcEvent amt))).record
      (GameEvent.damageMarked (g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt
        combat (cause := dmgCause) (excess := damageExcessTox g o srcEvent amt))).turnNumber o.id amt (cause := dmgCause))).findObject? o.id with
  | none => rfl
  | some cur =>
    have hpw := hnotPw cur hf2
    have hbat := hnotBat cur hf2
    dsimp only [g2, g1] at hpw hbat ⊢
    simp only [hpw, Bool.false_eq_true, ↓reduceIte, hf2, hbat]

private theorem withBatch_congr_tox (g : Game) (c : Option EventCause) (f1 f2 : Game → Game)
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

/-- CR 702.164c / 120.3a,g: Noncombat damage dealt to a player (`Game.dealDamageToPlayer`) by a
non-Infect source `src` with arbitrary `srcSnap.toxic` (including `srcSnap.toxic > 0`!) records ONLY
`GameEvent.damagedPlayer ... false` and normal `GameEvent.life` loss—ZERO `GameEvent.poisoned`
events. Toxic applies strictly to COMBAT damage dealt to a player. -/
theorem dealDamageToPlayer_noncombat_toxic_no_poison (g : Game) (pid : PlayerId) (n : Int)
    (src : GameObject) (srcSnap : EventObject) (cause : Option EventCause) (pl : Player)
    (rep : DamageReplacementResult)
    (hnotPaused : g.sbaPaused = false)
    (hstill : g.stillInGame pid = true)
    (hpl : g.findPlayer? pid = some pl)
    (hsnapIdem : g.refreshOrKeepDamageSnapshot srcSnap = srcSnap)
    (hrep : g.replaceDamage n (src? := some src) (srcEvent? := some srcSnap)
      (recipientPlayer? := some pid) (unpreventable := true) (cause := cause) = rep)
    (hchoice : rep.choice? = none)
    (hnoApp : rep.applied = #[])
    (hnoCons : rep.consumedPreventions = #[])
    (hnoConsRedir : rep.consumedRedirects = #[])
    (hnoRedir : rep.redirectedTo? = none)
    (hnoRedirP : rep.redirectedToPlayer? = none := by rfl)
    (hnoSplitRedir : rep.splitRedirectSpecs = #[])
    (hnoPutSrc : rep.putCountersOnSource = #[])
    (hnoMill : rep.millEachOpponentSpecs = #[])
    (hnoDrawHalf : rep.drawHalfSpecs = #[])
    (hnoPrev : rep.prevented = false)
    (hpos : rep.amount > 0)
    (hnoInfPre : g.damageSourceHasInfect (some src) srcSnap = false ∧ g.damageToPlayerAsInfect pid = false)
    (hnoInf : ∀ (cb : Option (BatchId × Option EventCause)) (ob : OpenBatchSnapshot) (q : Bool),
      let g0 := { g with currentBatch := cb, openBatch := ob, openBatchSuppressInteractive := q }
      let srcEvent := g0.refreshOrKeepDamageSnapshot srcSnap
      let dmgCause :=
        g0.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
          (fallbackCtrl := (if (g0.findLiveSourceObject? src.id).isSome then g0.controllerOf src
            else srcEvent.controller).orElse (fun _ => srcEvent.controller))
      let g1 := g0.record (GameEvent.damagedPlayer g0.turnNumber srcEvent pid rep.amount.toNat false
        (cause := dmgCause))
      g1.damageSourceHasInfect (some src) srcEvent = false ∧
      g1.damageToPlayerAsInfect pid = false)
    (hlifeCan : ∀ (cb : Option (BatchId × Option EventCause)) (ob : OpenBatchSnapshot) (q : Bool),
      let g0 := { g with currentBatch := cb, openBatch := ob, openBatchSuppressInteractive := q }
      let srcEvent := g0.refreshOrKeepDamageSnapshot srcSnap
      let dmgCause :=
        g0.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
          (fallbackCtrl := (if (g0.findLiveSourceObject? src.id).isSome then g0.controllerOf src
            else srcEvent.controller).orElse (fun _ => srcEvent.controller))
      let g1 := g0.record (GameEvent.damagedPlayer g0.turnNumber srcEvent pid rep.amount.toNat false
        (cause := dmgCause))
      g1.playerLifeTotalCantChange pid = false)
    (hcanLose : ∀ (cb : Option (BatchId × Option EventCause)) (ob : OpenBatchSnapshot) (q : Bool),
      let g0 := { g with currentBatch := cb, openBatch := ob, openBatchSuppressInteractive := q }
      let srcEvent := g0.refreshOrKeepDamageSnapshot srcSnap
      let dmgCause :=
        g0.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
          (fallbackCtrl := (if (g0.findLiveSourceObject? src.id).isSome then g0.controllerOf src
            else srcEvent.controller).orElse (fun _ => srcEvent.controller))
      let g1 := g0.record (GameEvent.damagedPlayer g0.turnNumber srcEvent pid rep.amount.toNat false
        (cause := dmgCause))
      g1.playerCantLoseLife pid = false)
    (hnoClamp : ∀ (cb : Option (BatchId × Option EventCause)) (ob : OpenBatchSnapshot) (q : Bool),
      let g0 := { g with currentBatch := cb, openBatch := ob, openBatchSuppressInteractive := q }
      let srcEvent := g0.refreshOrKeepDamageSnapshot srcSnap
      let dmgCause :=
        g0.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
          (fallbackCtrl := (if (g0.findLiveSourceObject? src.id).isSome then g0.controllerOf src
            else srcEvent.controller).orElse (fun _ => srcEvent.controller))
      let g1 := g0.record (GameEvent.damagedPlayer g0.turnNumber srcEvent pid rep.amount.toNat false
        (cause := dmgCause))
      g1.damageReducesLifeToAtLeastOne pid = false) :
    let defaultCause :=
      cause.orElse (fun _ =>
        if rep.amount <= 0 then none
        else
          let fbCtrl :=
            (match (g.findObject? src.id).filter GameObject.isOnBattlefield with
             | some liveSrc => g.controllerOf liveSrc
             | none => srcSnap.controller).orElse (fun _ => srcSnap.controller)
          g.currentResolvingContext?.map fun (ctxSrc, ctrl) =>
            .oneShotEffect none (ctxSrc.orElse (fun _ => some src.id)) (ctrl.orElse (fun _ => fbCtrl)))
    g.dealDamageToPlayer pid n (preventable := false) (source := some src)
        (sourceSnap := some srcSnap) (cause := cause) (suppressLifelink := true) =
      g.withBatch defaultCause fun g =>
        let srcEvent := g.refreshOrKeepDamageSnapshot srcSnap
        let dmgCause :=
          g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
            (fallbackCtrl := (if (g.findLiveSourceObject? src.id).isSome then g.controllerOf src
              else srcEvent.controller).orElse (fun _ => srcEvent.controller))
        let g := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent pid rep.amount.toNat false
          (cause := dmgCause))
        let (lossAmt0, lossCause) := g.replaceLifeLossAmount pid rep.amount.toNat dmgCause
        let lossAmt := g.clampDamageLifeLossWithBase pl.life pid lossAmt0
        let g :=
          if lossAmt > 0 then
            g.record (GameEvent.life g.turnNumber pid lossAmt false true false (cause := lossCause))
          else g
        let curLife := (g.findPlayer? pid).map (·.life) |>.getD (pl.life - (lossAmt : Int))
        g.logMsg s!"{pl.name} is dealt {rep.amount} damage ({curLife} life)" := by
  unfold dealDamageToPlayer applyResolvedDamageToPlayer
  have hne0 : (rep.amount == 0) = false := by
    have : rep.amount ≠ 0 := by omega
    simp [beq_false_of_ne, this]
  simp only [Option.orElse_some, Option.map_some, hsnapIdem, Bool.false_and, Bool.not_false,
    hnotPaused, Bool.false_eq_true, ↓reduceIte, hstill, Bool.not_true, hpl, hrep, hchoice,
    hnoInfPre.1, hnoInfPre.2, Option.getD_some, Bool.false_or, ite_self,
    hnoApp, hnoCons, hnoConsRedir, consumeReplacementOrder, consumeFinitePreventions, consumeFiniteRedirects, Array.isEmpty_empty,
    Bool.or_true, hnoRedir, hnoRedirP, hnoSplitRedir, Option.bind_none, Option.filter, hnoPutSrc, hnoMill, hnoDrawHalf,
    applyDrawHalfSpecs_empty_tox, Array.foldl_empty,
    hnoPrev, hne0, Option.isSome_some, Bool.and_false, Bool.and_true, decide_eq_true_eq]
  apply withBatch_congr_tox
  intro cb ob q
  rcases hnoInf cb ob q with ⟨hnoInf', hnoPlayerInf'⟩
  have hlifeCan' := hlifeCan cb ob q
  have hcanLose' := hcanLose cb ob q
  have hnoClamp' := hnoClamp cb ob q
  dsimp only at hnoInf' hnoPlayerInf' hlifeCan' hcanLose' hnoClamp' ⊢
  simp only [Option.bind_some, hpos, decide_true, ↓reduceIte, hnoInf',
    hnoPlayerInf', Bool.false_or, hlifeCan', hcanLose', hnoClamp', Bool.false_and, Bool.and_false,
    Bool.not_false, Bool.false_eq_true, Bool.true_or]

/-! ### 9. CR 702.164c / CR 104.3d / CR 120.3a,g / CR 122.1f / CR 704.5c / CR 704.6b / CR 810.8a,d / CR 810.10 — Simultaneous Life-Loss + Poison Reducers, Accumulation & SBAs -/

private theorem find?_filter_ne_poison_tox (xs : List (CounterKind × Nat)) :
    (xs.filter (fun p => p.1 != CounterKind.poison)).find? (fun p => p.1 == CounterKind.poison) = none := by
  induction xs with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨k, n⟩
    simp only [List.filter_cons]
    cases h : (k == CounterKind.poison) with
    | true =>
      have hbne : (k != CounterKind.poison) = false := by simp [bne, h]
      simp only [hbne, Bool.false_eq_true, ↓reduceIte]
      exact ih
    | false =>
      have hbne : (k != CounterKind.poison) = true := by simp [bne, h]
      simp only [hbne, ↓reduceIte, List.find?_cons, h]
      exact ih

private theorem find?_append_none_tox {α : Type} (p : α → Bool) (xs ys : List α)
    (h : xs.find? p = none) :
    (xs ++ ys).find? p = ys.find? p := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.find?_cons] at h
    cases hpa : p a with
    | true => simp [hpa] at h
    | false =>
      simp only [hpa] at h
      simp [List.cons_append, hpa, ih h]

private theorem player_poison_setCounter_poison_tox (pl : Player) (count : Nat) :
    (pl.setCounter .poison count).poison = count := by
  unfold Player.poison Player.counterCount Player.setCounter
  dsimp only
  cases count with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [← Array.find?_toList, Array.toList_filter, find?_filter_ne_poison_tox]
  | succ k =>
    have hne : (Nat.succ k == 0) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.find?_toList, Array.toList_push, Array.toList_filter,
      find?_append_none_tox _ _ _ (find?_filter_ne_poison_tox pl.counters.toList)]
    rfl

/-- CR 702.164c / 120.3g / 122.1f: Applying `Game.applyChange` on
`(GameEvent.poisoned turn p n byPlayer cause).change` reduces directly to
`applyPermanentCounterEvent (.player p) .poison (.put n)`. -/
theorem applyChange_poisoned_eq_toxic (g : Game) (turn : Nat) (p : PlayerId) (n : Nat)
    (byPlayer : Option PlayerId) (cause : EventCause) (evIdx? : Option Nat) :
    g.applyChange (GameEvent.poisoned turn p n byPlayer cause).change evIdx? =
      g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx? := rfl

/-- CR 702.164c / 120.3g / 122.1f: Applying `applyPermanentCounterEvent` for `.player p` `.poison`
`(.put n)` with `hp : p.idx < g.players.size` adds exact `n` poison counters to player `p`,
preserves `g.players.size`, leaves every other player's poison count unchanged, leaves EVERY
player's `life` unchanged, and preserves `id`, `lost`, `leftTheGame`, and `teammate`. -/
theorem applyPermanentCounterEvent_player_poison_put_toxic (g : Game) (p : PlayerId) (n : Nat)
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
    exact player_poison_setCounter_poison_tox _ _
  · intro j hj hne
    simp only [hdef]
    rw [Array.getElem_set_ne]
    omega
  · intro j hj
    by_cases hjeq : j = p.idx
    · subst hjeq
      simp only [hdef, Array.getElem_set_self]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hdef]
      have hne' : p.idx ≠ j := Ne.symm hjeq
      have heq : (g.players.set p.idx
          ((g.players[p.idx]'hp).setCounter .poison ((g.players[p.idx]'hp).poison + n)) hp)[j]'(by simp [hj]) =
          g.players[j]'hj := Array.getElem_set_ne hp hj hne'
      rw [heq]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.164c / 120.3a,g: In solo/FFA (`g.teamMembers p = #[p]`, no active life-lock effects),
applying combat damage life loss (`applyLifeEvent (.lost p dmg true true)`) followed by Toxic
poison placement (`applyPermanentCounterEvent (.player p) .poison (.put tox)`) BOTH reduces
player `p`'s life total by exact `(dmg : Int)` AND increases `p`'s poison count by exact `tox`,
while leaving every other player's life and poison unchanged. -/
theorem applyLifeLoss_then_poison_put_solo_toxic (g : Game) (p : PlayerId) (dmg tox : Nat)
    (evIdx? : Option Nat) (hp : p.idx < g.players.size)
    (heff : g.activeEffects = #[])
    (htm : g.teamMembers p = #[p]) :
    let g1 := g.applyLifeEvent (.lost p dmg true true)
    let g2 := g1.applyPermanentCounterEvent (.player p) .poison (.put tox) evIdx?
    ∃ hsz : g2.players.size = g.players.size,
      (g2.players[p.idx]'(hsz ▸ hp)).life = (g.players[p.idx]'hp).life - (dmg : Int) ∧
      (g2.players[p.idx]'(hsz ▸ hp)).poison = (g.players[p.idx]'hp).poison + tox ∧
      (∀ (j : Nat) (hj : j < g.players.size), j ≠ p.idx →
        (g2.players[j]'(hsz ▸ hj)).life = (g.players[j]'hj).life ∧
        (g2.players[j]'(hsz ▸ hj)).poison = (g.players[j]'hj).poison) := by
  intro g1 g2
  have hg1 : g1 = { g with
      players := g.players.set p.idx
        { (g.players[p.idx]'hp) with life := (g.players[p.idx]'hp).life - (dmg : Int) } hp } := by
    unfold g1 applyLifeEvent
    simp [hp, heff, htm]
  have hsz1 : g1.players.size = g.players.size := by simp [hg1]
  have hp1 : p.idx < g1.players.size := hsz1.symm ▸ hp
  have hpo := applyPermanentCounterEvent_player_poison_put_toxic g1 p tox evIdx? hp1
  dsimp only at hpo
  have hsz : g2.players.size = g.players.size := hpo.1.trans hsz1
  refine ⟨hsz, ?_, ?_, ?_⟩
  · have hlife2 := (hpo.2.2.2 p.idx hp1).1
    have hlife1 : (g1.players[p.idx]'hp1).life = (g.players[p.idx]'hp).life - (dmg : Int) := by
      simp [hg1]
    exact hlife2.trans hlife1
  · have hpo2 := hpo.2.1
    have hpo1 : (g1.players[p.idx]'hp1).poison = (g.players[p.idx]'hp).poison := by
      simp [hg1, Player.poison, Player.counterCount]
    exact hpo2.trans (by rw [hpo1])
  · intro j hj hne
    have hj1 : j < g1.players.size := hsz1.symm ▸ hj
    have hne' : p.idx ≠ j := Ne.symm hne
    have hg1j : g1.players[j]'hj1 = g.players[j]'hj := by
      simp only [hg1]
      exact Array.getElem_set_ne hp hj hne'
    refine ⟨(hpo.2.2.2 j hj1).1.trans (congrArg Player.life hg1j),
      (hpo.2.2.1 j hj1 hne).trans (congrArg Player.poison hg1j)⟩

/-- CR 702.164c / 120.3g: Multiple Toxic combat-damage hits (e.g., multiple attacking creatures
or first-strike + regular combat damage steps) giving `ns : List Nat` poison counters to player `p`
accumulate exact `ns.sum` total poison counters on `p`, while preserving `players.size`, every
other player's poison count, and every player's life total. -/
theorem applyPermanentCounterEvent_player_poison_foldl_multi_toxic (g : Game) (p : PlayerId)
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
    have h1 := applyPermanentCounterEvent_player_poison_put_toxic g p n none hp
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

/-- CR 810.10 / CR 702.164c: Putting `n` poison counters on player `p` preserves `teamMembers q` for
every player `q`. -/
theorem teamMembers_applyPermanentCounterEvent_poison_put_toxic (g : Game) (p q : PlayerId)
    (n : Nat) (evIdx? : Option Nat) (hp : p.idx < g.players.size) :
    (g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?).teamMembers q =
      g.teamMembers q := by
  have h := applyPermanentCounterEvent_player_poison_put_toxic g p n evIdx? hp
  dsimp only at h
  exact TriggerCombatShared.teamMembers_eq_of_same_teammates _ g q h.1
    (fun i hi => (h.2.2.2 i (h.1 ▸ hi)).2.1)
    (fun i hi => (h.2.2.2 i (h.1 ▸ hi)).2.2.2.2)

/-- CR 104.3d / CR 702.164c / CR 704.5c: In solo/FFA (`g.teamMembers p = #[p]`), giving player `p`
`n` poison counters from Toxic increases `g.teamPoison p` by exact `n`. -/
theorem teamPoison_after_poison_put_solo_toxic (g : Game) (p : PlayerId) (n : Nat)
    (evIdx? : Option Nat) (hp : p.idx < g.players.size)
    (htm : g.teamMembers p = #[p]) :
    (g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?).teamPoison p =
      g.teamPoison p + n := by
  have h := applyPermanentCounterEvent_player_poison_put_toxic g p n evIdx? hp
  have htm' : (g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?).teamMembers p = #[p] := by
    rw [teamMembers_applyPermanentCounterEvent_poison_put_toxic g p p n evIdx? hp, htm]
  unfold teamPoison
  rw [htm', htm, ← Array.foldl_toList, ← Array.foldl_toList]
  have hp' : p.idx < (g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?).players.size :=
    h.1.symm ▸ hp
  simp only [List.foldl_cons, List.foldl_nil, hp, hp', ↓reduceDIte, Nat.zero_add]
  exact h.2.1

/-- CR 702.164c / CR 810.10: In Two-Headed Giant (`g.teamMembers p = #[p, mate]` with
`p.idx ≠ mate.idx`), giving player `p` `n` poison counters from Toxic increases the team's shared
`teamPoison` by exact `n`. -/
theorem teamPoison_after_poison_put_2hg_toxic (g : Game) (p mate : PlayerId) (n : Nat)
    (evIdx? : Option Nat) (hp : p.idx < g.players.size) (hmate : mate.idx < g.players.size)
    (hne : mate.idx ≠ p.idx) (htm : g.teamMembers p = #[p, mate]) :
    (g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?).teamPoison p =
      g.teamPoison p + n := by
  have h := applyPermanentCounterEvent_player_poison_put_toxic g p n evIdx? hp
  have htm' : (g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?).teamMembers p = #[p, mate] := by
    rw [teamMembers_applyPermanentCounterEvent_poison_put_toxic g p p n evIdx? hp, htm]
  unfold teamPoison
  rw [htm', htm, ← Array.foldl_toList, ← Array.foldl_toList]
  have hp' : p.idx < (g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?).players.size :=
    h.1.symm ▸ hp
  have hmate' : mate.idx < (g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?).players.size :=
    h.1.symm ▸ hmate
  simp only [List.foldl_cons, List.foldl_nil, hp, hp', hmate, hmate', ↓reduceDIte, Nat.zero_add]
  rw [h.2.1, h.2.2.1 mate.idx hmate hne]
  omega

private theorem syncBattlefieldControlChangesStep_preserves_fields_tox (g2 : Game)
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
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

private theorem syncBattlefieldControlChanges_preserves_fields_tox (g2 : Game) (c : GameChange)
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
    have h1 := syncBattlefieldControlChangesStep_preserves_fields_tox g2 nonInitMatId? preBf evIdx? acc o
    have h2 := ih (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? acc o)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

private theorem applyChange_playerLost_fields_tox (g : Game) (pid : PlayerId) (evIdx? : Option Nat) :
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
    · exact (syncBattlefieldControlChanges_preserves_fields_tox _ _ _ _).1.trans (by
        change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).turnNumber = g.turnNumber
        rw [hg1]; split <;> rfl)
    · exact (syncBattlefieldControlChanges_preserves_fields_tox _ _ _ _).2.1.trans (by
        change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).currentBatch = g.currentBatch
        rw [hg1]; split <;> rfl)
    · intro hp
      exact (syncBattlefieldControlChanges_preserves_fields_tox _ _ _ _).2.2.1.trans (by
        change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).players = _
        rw [hg1]; simp [hp])
    · exact (syncBattlefieldControlChanges_preserves_fields_tox _ _ _ _).2.2.2.trans (by
        change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).events = g.events
        rw [hg1]; split <;> rfl)

private theorem applyChange_logMsg_fields_tox (g : Game) (msg : String) (evIdx? : Option Nat) :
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
  · exact syncBattlefieldControlChanges_preserves_fields_tox _ _ _ _

private theorem record_playerLost_logMsg_in_batch_tox (g : Game) (batchId : BatchId)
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
  have hf1 := applyChange_playerLost_fields_tox ga pid (some g.events.size)
  dsimp only at hf1
  have hg1' : g1 = ga.applyChange (.rules (.player (.lost pid .poison))) (some g.events.size) := hg1
  have hturn1 : g1.turnNumber = g.turnNumber := by rw [hg1', hf1.1]; rfl
  have hbatch1 : g1.currentBatch = some (batchId, none) := by rw [hg1', hf1.2.1]
  have hpls1 : ∀ (hp : pid.idx < g.players.size),
      g1.players = g.players.set pid.idx { (g.players[pid.idx]'hp) with lost := true } hp := by
    intro hp; rw [hg1']; exact hf1.2.2.1 hp
  have hev1 : g1.events = g.events.push (ev.withBatch batchId) := by rw [hg1', hf1.2.2.2]; rfl
  have hf2 := applyChange_logMsg_fields_tox (g1.pushEvent (GameEvent.engine g1.turnNumber (.logMsg msg))) msg (some g1.events.size)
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

/-- CR 104.3d / CR 704.5c / CR 702.164c: Inside an SBA batch
(`g.currentBatch = some (batchId, none)`), on a solo player `pl` (alive with positive life, no
empty-library draw, and no `"can't lose"` shield), `sbaApplyPlayerLosses` records
`(GameEvent.playerLost g.turnNumber pl.id .poison (.stateBased .tenPoison)).withBatch batchId` and
returns `changed = true` whenever `pl.poison ≥ 10`. -/
theorem sbaApplyPlayerLosses_solo_poison_loss_toxic (g : Game) (pl : Player) (batchId : BatchId)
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
    unfold findPlayer? playerOf; simp [HasPlayer, hpls, hid]
  have htm : g.teamMembers pl.id = #[pl.id] := by
    unfold teamMembers; simp [hpls, hid, hnoMate]
  have htp : g.teamPoison pl.id = pl.poison := by
    unfold teamPoison; rw [htm, ← Array.foldl_toList]; simp [hpls, hid]
  have hnotLife : ¬(pl.life ≤ 0) := by omega
  have h10 : (if (g.teamMembers pl.id).size ≤ 1 then 10 else 10 + 5 * ((g.teamMembers pl.id).size - 1)) = 10 := by
    rw [htm]; rfl
  have hnoOther : (g.livingPlayers.any fun mate =>
      g.areTeammates pl.id mate.id &&
        (g.playerCantLoseByRule mate.id || false || false)) = false := by
    unfold livingPlayers
    rw [hpls, ← Array.any_toList, Array.toList_filter]
    have hnotMate : g.areTeammates pl.id pl.id = false := by
      unfold areTeammates; simp
    cases (!pl.lost && !pl.leftTheGame) <;> simp [hnotMate]
  let msg := s!"{pl.name} loses the game ({"poison"})"
  have hrec := record_playerLost_logMsg_in_batch_tox g batchId pl.id msg hbatch
  dsimp only at hrec
  let g1 := g.record (GameEvent.playerLost g.turnNumber pl.id .poison
    (cause := some (.stateBased .tenPoison)))
  let g2 := g1.logMsg msg
  have hpls2 : g2.players = #[{ pl with lost := true }] := by
    have hp0 : pl.id.idx < g.players.size := by simp [hpls, hid]
    have h := hrec.2.2.1 hp0
    change g2.players = _ at h
    rw [h]; apply Array.ext'; simp [hpls, hid]
  have hfoldSelf :
      g2.players.foldl (fun g mate =>
        if mate.id != pl.id && g.stillInGame mate.id && g.areTeammates pl.id mate.id then
          let g := g.record (GameEvent.playerLost g.turnNumber mate.id .poison
            (cause := some (.stateBased .tenPoison)))
          g.logMsg s!"{mate.name} loses the game (teammate lost; CR 810.8a)"
        else g) g2 = g2 := by
    rw [hpls2, ← Array.foldl_toList]; simp
  have hres : g.sbaApplyPlayerLosses false = (g2, true) := by
    unfold sbaApplyPlayerLosses
    rw [hpls, ← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil, hfind, hlive, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, h10, htp, hpo, hnotLife, decide_false, Bool.false_and,
      hnoDeck, hnoRule, hbf, hcmd, Array.any_empty, Bool.false_or, hnoOther]
    exact congrArg (·, true) hfoldSelf
  rw [hres]
  exact ⟨rfl, _, hrec.2.2.2.1, rfl⟩

/-- CR 104.3d / CR 704.5c / CR 702.164c: On a solo player `pl` with `pl.poison < 10`, positive life,
and no empty-library draw, `sbaApplyPlayerLosses` leaves `(g, false)` completely unchanged. -/
theorem sbaApplyPlayerLosses_solo_poison_survives_toxic (g : Game) (pl : Player)
    (hpls : g.players = #[pl])
    (hid : pl.id = ⟨0⟩)
    (hlive : g.stillInGame pl.id = true)
    (hlife : pl.life > 0)
    (hnoDeck : g.drewFromEmpty pl.id = false)
    (hnoMate : pl.teammate = none)
    (hpo : pl.poison < 10) :
    g.sbaApplyPlayerLosses false = (g, false) := by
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

/-- CR 704.6b / CR 810.8d / CR 810.10 / CR 702.164c: On a Two-Headed Giant team
`g.players = #[p0, p1]` whose combined poison counters satisfy `p0.poison + p1.poison < 15`,
`sbaApplyPlayerLosses` leaves `(g, false)` completely unchanged. -/
theorem sbaApplyPlayerLosses_2hg_poison_survives_toxic (g : Game) (p0 p1 : Player)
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

/-- CR 704.6b / CR 810.8a,d / CR 810.10 / CR 702.164c: Inside an SBA batch
(`g.currentBatch = some (batchId, none)`), on a Two-Headed Giant team `g.players = #[p0, p1]` whose
combined poison counters satisfy `p0.poison + p1.poison ≥ 15`, `sbaApplyPlayerLosses` returns
`changed = true` and records
`(GameEvent.playerLost g.turnNumber _ .poison (.stateBased .tenPoison)).withBatch batchId` for BOTH
teammates `p0` and `p1`. -/
theorem sbaApplyPlayerLosses_2hg_poison_loss_toxic (g : Game) (p0 p1 : Player) (batchId : BatchId)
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
  have hrec0 := record_playerLost_logMsg_in_batch_tox g batchId p0.id msg0 hbatch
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
    rw [h]; apply Array.ext'; simp [hpls, hid0]
  have hp1_live : p1.lost = false ∧ p1.leftTheGame = false := by
    unfold stillInGame playerOf at hlive1
    simp [HasPlayer, hpls, hid1] at hlive1
    exact hlive1
  have hlive1_g2 : g2.stillInGame p1.id = true := by
    unfold stillInGame playerOf
    simp [HasPlayer, hpls2, hid1, hp1_live.1, hp1_live.2]
  have htm0_g2 : g2.teamMembers p0.id = #[p0.id, p1.id] := by
    have hEq : g2.teamMembers p0.id = g.teamMembers p0.id := by
      apply TriggerCombatShared.teamMembers_eq_of_same_teammates g2 g p0.id (by simp [hpls2, hpls])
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
  have hrec1 := record_playerLost_logMsg_in_batch_tox g2 batchId p1.id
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
    rw [h]; apply Array.ext'; simp [hpls2, hid1]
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
