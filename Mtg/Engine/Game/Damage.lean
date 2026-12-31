import Mtg.Engine.Game.Leaving.Permanent
import Mtg.Engine.Game.Library

/-!
# Damage, destruction, and life (CR 120 / 119)

Destroying permanents (CR 701.8), marking damage with replacement
effects (shield counters, prevention, multipliers), damage to players,
fights (CR 701.14), and life loss and gain (CR 119).
-/

namespace Mtg.Engine
namespace Game

/-- The resolving spell, or the source of the resolving ability, as the
default damage source when an effect deals damage without naming another
source (CR 609.7 / 113.7 / 120.2). -/
def resolvingDamageSource? (g : Game) : Option GameObject :=
  match g.resolvingSpell.bind g.damageSourceById? with
  | some s => some s
  | none =>
  match (g.resolvingAbility.bind g.findObject?).bind (fun ab => ab.sourceId.bind g.damageSourceById?) with
  | some s => some s
  | none =>
  match g.topInterp?.bind (fun st => st.ctx.sourceId.bind g.damageSourceById?) with
  | some s => some s
  | none => none

/-- Snapshot a damage source by `id`: live `g.snapshot` if still at `id`,
otherwise `g.lastKnownBefore? sid` (CR 113.7a / 608.2h). -/
def damageSourceEventById? (g : Game) (sid : ObjectId) : Option EventObject :=
  match g.findLiveSourceObject? sid with
  | some s => some (g.snapshot s)
  | none => g.lastKnownBefore? sid

/-- Snapshot a `GameObject` damage source: live `g.snapshot` if still at `src.id`,
otherwise its frozen `lastKnownBefore?` LKI snapshot (CR 113.7a / 608.2h). -/
def snapshotDamageSource (g : Game) (src : GameObject) : EventObject :=
  if (g.findLiveSourceObject? src.id).isSome then g.snapshot src
  else (g.lastKnownBefore? src.id).getD (g.snapshot src)

/-- Resolve a stored damage-source `EventObject` snapshot to a `GameObject`:
returns the live `GameObject` if still at `eo.id`, otherwise reconstructs an
LKI `GameObject` via `damageSourceObjectFromLki` without calling `followMoved`
(which would pick up the post-move object and drop battlefield LKI, CR 113.7a /
608.2h). -/
def damageSourceFromSnapshot (g : Game) (eo : EventObject) : GameObject :=
  match eo.id.bind g.findLiveSourceObject? with
  | some live => live
  | none =>
    damageSourceObjectFromLki eo
      (prepared := if eo.copiable.isSome then none else eo.id.bind g.wasPreparedAtDeparture?)

/-- Optional wrapper around `damageSourceFromSnapshot`. -/
def damageSourceObjFromSnapshot? (g : Game) (source : Option EventObject) : Option GameObject :=
  source.map g.damageSourceFromSnapshot

/-- Refresh a stored `EventObject` snapshot if its `id` is still live in `g`,
or keep the frozen LKI snapshot when the original `id` has departed. -/
def refreshOrKeepDamageSnapshot (g : Game) (eo : EventObject) : EventObject :=
  match eo.id.bind g.findLiveSourceObject? with
  | some live => g.snapshot live
  | none => eo

/-- Source `ObjectId` of the currently resolving ability/continuation when the
source is no longer at its original `ObjectId`. -/
private def resolvingDepartedSourceId? (g : Game) : Option ObjectId :=
  (g.resolvingAbility.bind g.findObject?).bind (·.sourceId)
    |>.orElse (fun _ => g.topInterp?.bind (·.ctx.sourceId))
    |>.orElse (fun _ => g.currentResolvingContext?.bind Prod.fst)

/-- The resolving damage source object, using `lastKnownBefore?` LKI if the
source left its zone before its ability resolved (CR 113.7a / 608.2h). -/
def resolvingMovedDamageSource? (g : Game) : Option GameObject :=
  match g.resolvingDamageSource? with
  | some s => some s
  | none => g.resolvingDepartedSourceId?.bind g.damageSourceById?

/-- Snapshot the resolving damage source as an `EventObject`, using
`lastKnownBefore?` LKI if the source left its zone before its ability resolved
(CR 113.7a / 608.2h). -/
def resolvingDamageSourceEvent? (g : Game) : Option EventObject :=
  match g.resolvingDamageSource? with
  | some s => some (g.snapshot s)
  | none => g.resolvingDepartedSourceId?.bind g.damageSourceEventById?

/-- Result of running the CR 616.1 replacement and prevention loop on proposed damage. -/
structure DamageReplacementResult where
  amount : Int
  prevented : Bool := false
  preventedAmount : Nat := 0
  /-- True when prevention came from a permanent-targeted prevent-all effect
  (`.preventAllDamageToPermanent`, self/peer prevent, or temporary permanent prevention). -/
  preventedByPermanentAll : Bool := false
  shieldRemoved : Bool := false
  shieldRemoveCause : Option EventCause := none
  consumedPreventions : Array (EffectId × Nat) := #[]
  /-- Counters to put on the permanent when prevention replaces damage with counters (Panther Habit). -/
  putCounters : Array (CounterKind × Nat) := #[]
  /-- Counters to remove from the permanent when a counter-removal prevention effect applies
  (Undergrowth Champion; CR 615.12 still removes a counter even when damage can't be prevented). -/
  removeCounters : Array CounterKind := #[]
  /-- Per-damage counter removal prevention (`(removeKind, count, giveEachPlayerKind?)`,
  e.g. Bloatfly Swarm: remove `min(damage, counters)` +1/+1 counters and give each player that many rad counters,
  even when damage can't be prevented per CR 615.12). -/
  removeCounterCounts : Array (CounterKind × Nat × Option CounterKind) := #[]
  /-- Counters to put on the prevention source itself (Nine Lives: incarnation counter on Nine Lives, even if damage can't be prevented per CR 615.12). -/
  putCountersOnSource : Array (ObjectId × CounterKind × Nat) := #[]
  /-- Comeuppance / Deflecting Palm deal-back specs: `(sourceId?, controller?, preventedAmount, controllerOnly)`. -/
  dealBackSpecs : Array (Option ObjectId × Option PlayerId × Nat × Bool) := #[]
  /-- Inkshield prevent-and-create-tokens specs: `(controller, tokenCard, tokenCount, sourceId?)`. -/
  createTokenSpecs : Array (PlayerId × CardDef × Nat × Option ObjectId) := #[]
  /-- Chant of Vitu-Ghazi prevent-and-gain-life specs: `(controller, preventedAmount, sourceId?)`. -/
  gainLifeSpecs : Array (PlayerId × Nat × Option ObjectId) := #[]
  /-- Judgment of Alexander prevent-and-reflexive-trigger specs:
  `(controller, grantorSourceId?, reflexiveEffect, preventedAmount, damageSourceId?)`. -/
  reflexivePreventSpecs : Array (PlayerId × Option ObjectId × Effect × Nat × Option ObjectId) := #[]
  /-- The Mindskinner prevent-and-mill-each-opponent specs:
  `(controller, millAmount, sourceId?)`. -/
  millEachOpponentSpecs : Array (PlayerId × Nat × Option ObjectId) := #[]
  /-- Sokrates, Athenian Teacher prevent-and-draw-half specs:
  `(sourceController, damagedPlayer, drawCount, sourceId?)`. -/
  drawHalfSpecs : Array (PlayerId × PlayerId × Nat × Option ObjectId) := #[]
  /-- Weeping Angel prevent-combat-damage-to-creature-and-shuffle specs:
  `(creatureId, sourceId?)`. -/
  shuffleCreatureTargets : Array (ObjectId × Option ObjectId) := #[]
  /-- Redirected permanent recipient when a damage redirection replacement applies (Heroic Sacrifice). -/
  redirectedTo? : Option ObjectId := none
  /-- Redirected player recipient when a damage redirection replacement applies (Goblin Psychopath). -/
  redirectedToPlayer? : Option PlayerId := none
  /-- Split redirected damage batches `(toId, amount)` when a finite-shield redirect (Carom)
  redirects only part of a larger damage event. -/
  splitRedirectSpecs : Array (ObjectId × Nat) := #[]
  /-- Finite damage-redirection shields consumed by `replaceDamage` (`(effectId, amountUsed)`). -/
  consumedRedirects : Array (EffectId × Nat) := #[]
  applied : Array ReplacementId := #[]
  cause : Option EventCause := none
  choice? : Option (PlayerId × Array ReplacementId) := none
deriving Inhabited, BEq

/-- Enqueue CR 603.12 reflexive triggers produced by a damage-prevention effect
(e.g. Judgment of Alexander: "Whenever damage from a creature is prevented this way, ..."). -/
def queuePreventedDamageReflexive (g : Game)
    (specs : Array (PlayerId × Option ObjectId × Effect × Nat × Option ObjectId))
    (cause : Option EventCause) : Game :=
  specs.foldl (fun g (ctrl, grantorId?, reflEff, prevAmt, dmgSrcId?) =>
    if prevAmt == 0 || !g.stillInGame ctrl then g
    else
      let srcObj : GameObject :=
        match grantorId? with
        | some sid =>
          match g.findLiveSourceObject? sid with
          | some o => o
          | none =>
            match g.lastKnownBefore? sid with
            | some eo => Game.damageSourceObjectFromLki eo
            | none =>
              { id := sid, printed := { name := "The ability", types := #[] },
                owner := ctrl, controller := some ctrl, zone := .stack }
        | none =>
          { id := noSourceSentinelId, printed := { name := "The ability", types := #[] },
            owner := ctrl, controller := some ctrl, zone := .stack }
      let ab : TriggeredAbility := TriggeredAbility.ofPattern .thisEnters reflEff.body (word := .whenever)
      let eventCause := g.resolveOptionalCause cause (fallbackSrc := grantorId?) (fallbackCtrl := some ctrl)
      g.recordReflexiveTrigger {
        controller := ctrl
        source := srcObj
        ability := ab
        pattern := ab.pattern
        causeId := dmgSrcId?
        cause := dmgSrcId?.bind g.findObject?
        lastKnownPower := some (Int.ofNat prevAmt)
        eventCause := some eventCause
        abilityEffect := some reflEff
        isReflexive := true
        checked := true }) g

/-- True when a `.shield` counter was already removed from `oid` earlier in the
currently open combat-damage batch (CR 510.2 / 122.1c). -/
def shieldRemovedInCurrentCombatBatch (g : Game) (oid : ObjectId) : Bool :=
  match g.currentBatch with
  | some (bid, _) => Id.run do
    let startIdx := g.openBatch.startIdx?.getD 0
    for i in [startIdx : g.events.size] do
      if let some e := g.events[i]? then
        if e.batch == some bid then
          if let .rules (.permanent (.counters (.object eo) .shield (.removed _) _)) := e.change then
            if eo.id == some oid then return true
    return false
  | none => false

/-- True when a `kind` counter was already removed from `oid` by `.preventDamageRemoveCounter`
earlier in the currently open batch (CR 510.2 / Undergrowth Champion ruling: simultaneous
damage from multiple sources removes only one counter total to prevent all of it). -/
def preventCounterRemovedInCurrentBatch (g : Game) (oid : ObjectId) (kind : CounterKind) : Bool :=
  let rec hasPreventRemCause : EventCause → Bool
    | .replaced rid inner => rid.kind == .preventDamageRemoveCounter || hasPreventRemCause inner
    | _ => false
  match g.currentBatch with
  | some (bid, _) => Id.run do
    let startIdx := g.openBatch.startIdx?.getD 0
    for i in [startIdx : g.events.size] do
      if let some e := g.events[i]? then
        if e.batch == some bid then
          if let .rules (.permanent (.counters (.object eo) k (.removed _) _)) := e.change then
            if eo.id == some oid && k == kind && e.cause?.any hasPreventRemCause then
              return true
    return false
  | none => false

/-- True when an active effect or battlefield/emblem static ability states that
damage (or combat damage when `combatOnly`, optionally restricted to sources matching
`sourcePred?`, e.g. Questing Beast / Questing Role) from `src?`/`srcEvent?` can't be
prevented (CR 615.12, e.g. Impractical Joke, Frenzied Baloth, Questing Cosplayer). -/
def damageCantBePrevented (g : Game) (isCombat : Bool := false)
    (src? : Option GameObject := none) (srcEvent? : Option EventObject := none) : Bool :=
  g.activeEffects.any (fun (_, e) =>
    match e with
    | .gameRule (.damageCantBePrevented combatOnly sourceId? sourcePred?) d =>
      g.durationActive d && (!combatOnly || isCombat) &&
        sourceId?.all (fun sid => src?.any (·.id == sid) || srcEvent?.any (·.id == some sid)) &&
        sourcePred?.all (fun (ctrl, pred) =>
          match src?, srcEvent? with
          | some dmgSrc, _ => EvalExpr.evalObjectPred g { controller := ctrl } (.live dmgSrc) pred
          | none, some dmgEv => EvalExpr.evalObjectPred g { controller := ctrl } (.lki dmgEv) pred
          | none, none => false)
    | _ => false) ||
  g.battlefieldAndEmblems.any (fun src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        match r with
        | .game (.damageCantBePrevented combatOnly sourcePred?) =>
          (!combatOnly || isCombat) &&
            cond?.all (EvalExpr.evalCondition g env) &&
            match sourcePred? with
            | none => true
            | some pred =>
              match src?, srcEvent? with
              | some dmgSrc, _ => EvalExpr.evalObjectPred g env (.live dmgSrc) pred
              | none, some dmgEv => EvalExpr.evalObjectPred g env (.lki dmgEv) pred
              | none, none => false
        | _ => false)

/-- Build one CR 702.64a–c / CR 615.10 Absorb static damage-prevention item when `absorbN > 0`,
or `none` for `Absorb 0` so zero-value instances emit no candidate and never trigger CR 616.1
prompts. -/
def absorbPreventionItem? (o : GameObject) (ctrl? : Option PlayerId) (curAffected : PlayerId)
    (idx absorbN : Nat) : Option ReplacementOrPrevention :=
  if absorbN > 0 then
    some (.prevention {
      id := { kind := .absorbPreventDamage idx absorbN, object := some o.id }
      source := some o.id
      controller := ctrl?
      affectedPlayer := curAffected
      kind := .preventStaticDamageToPermanent o.id absorbN
    })
  else none

/-- Collect CR 702.64a–c / CR 615.10 / CR 700.7 static damage-prevention items for each positive
`Absorb N` instance currently on `o` in Layer 6, preserving order and assigning each instance its
own `ReplacementEffectKind.absorbPreventDamage idx absorbN` ID. -/
def absorbPreventionItems (g : Game) (o : GameObject) (curAffected : PlayerId) :
    Array ReplacementOrPrevention :=
  let ctrl? := g.controllerOf o
  (g.absorbValues o).zipIdx.filterMap fun (absorbN, idx) =>
    absorbPreventionItem? o ctrl? curAffected idx absorbN

/-- Apply one CR 615.10 / CR 702.64a static partial damage prevention of `amt` damage to `st`,
preventing `min (max st.amount 0) amt` damage without consuming any finite prevention shield. -/
def applyStaticDamagePreventionStep (st : DamageReplacementResult) (amt : Nat)
    (curCause : Option EventCause) : DamageReplacementResult :=
  let incoming := if st.amount > 0 then st.amount.toNat else 0
  let used := min incoming amt
  let leftAmt : Int := st.amount - Int.ofNat used
  { st with
    amount := leftAmt
    prevented := st.prevented || leftAmt ≤ 0
    preventedAmount := st.preventedAmount + used
    preventedByPermanentAll := st.preventedByPermanentAll || leftAmt ≤ 0
    cause := curCause }

/-- Phase 1 of `replaceDamage`: collect direct recipient prevention candidates (protection,
recipient self-prevention statics, CR 702.64 Absorb instances, shield counters, and player
protection) when damage is preventable. -/
def collectDirectDamagePreventions (g : Game) (effSrc? : Option GameObject)
    (srcView? : Option ObjectView) (curPerm? : Option GameObject) (curPlayer? : Option PlayerId)
    (curAffected : PlayerId) (combat alreadyRemovedShield : Bool)
    (st : DamageReplacementResult) (curApplied : Array ReplacementId) :
    Array ReplacementOrPrevention := Id.run do
  let mut items : Array ReplacementOrPrevention := #[]
  if let some o := curPerm? then
    match effSrc? with
    | some src =>
      if g.protectedFrom o src then
        items := items.push (.prevention {
          id := { kind := .protectionPreventDamage, object := some o.id }
          source := some o.id
          controller := g.controllerOf o
          affectedPlayer := curAffected
          kind := .protectionPreventDamage o.id src.id
        })
    | none =>
      if (g.effectiveKeywords o).contains (.protection .everything) then
        items := items.push (.prevention {
          id := { kind := .protectionPreventDamage, object := some o.id }
          source := some o.id
          controller := g.controllerOf o
          affectedPlayer := curAffected
          kind := .protectionPreventDamage o.id noSourceSentinelId
        })
    let oEnv : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
    let mut oSelfPrevent := false
    let mut oStaticPartialIdx : Nat := 0
    for ab in g.staticAbilities o do
      match ab with
      | .replacement cond? spec =>
        if cond?.all (EvalExpr.evalCondition g oEnv) then
          for sp in spec.flatten do
            match sp with
            | .preventDamage .self none srcPred? combatOnly none none false _ none noncombatOnly none false =>
              if (!combatOnly || combat) && (!noncombatOnly || !combat) &&
                  srcPred?.all (fun pred =>
                    match srcView? with
                    | some sv => EvalExpr.evalObjectPred g oEnv sv pred
                    | none => false) then
                oSelfPrevent := true
            | .preventDamage .self none srcPred? combatOnly none none false _ (some ctrKind) noncombatOnly giveEachKind? uncondRem =>
              if (!combatOnly || combat) && (!noncombatOnly || !combat) &&
                  srcPred?.all (fun pred =>
                    match srcView? with
                    | some sv => EvalExpr.evalObjectPred g oEnv sv pred
                    | none => false) then
                let perDmg := giveEachKind?.isSome
                let alreadyRem := !perDmg && g.preventCounterRemovedInCurrentBatch o.id ctrKind
                let rid : ReplacementId := { kind := .preventDamageRemoveCounter, object := some o.id, counterKind := some ctrKind }
                if (uncondRem || o.status.counters.count ctrKind > 0 || alreadyRem) &&
                    !st.removeCounters.contains ctrKind &&
                    !st.removeCounterCounts.any (·.1 == ctrKind) &&
                    !curApplied.contains rid then
                  items := items.push (.prevention {
                    id := rid
                    source := some o.id
                    controller := g.controllerOf o
                    affectedPlayer := curAffected
                    kind := .preventDamageRemoveCounter o.id ctrKind perDmg giveEachKind? uncondRem
                  })
            | .preventDamage .self (some amtExpr) srcPred? combatOnly none none false _ none noncombatOnly none false =>
              if (!combatOnly || combat) && (!noncombatOnly || !combat) &&
                  srcPred?.all (fun pred =>
                    match srcView? with
                    | some sv => EvalExpr.evalObjectPred g oEnv sv pred
                    | none => false) then
                let amtVal := EvalExpr.evalValue g oEnv amtExpr
                if amtVal > 0 then
                  let n := amtVal.toNat
                  items := items.push (.prevention {
                    id := { kind := .preventStaticDamageAmount oStaticPartialIdx n, object := some o.id }
                    source := some o.id
                    controller := g.controllerOf o
                    affectedPlayer := curAffected
                    kind := .preventStaticDamageToPermanent o.id n
                  })
                oStaticPartialIdx := oStaticPartialIdx + 1
            | _ => pure ()
      | _ => pure ()
    if oSelfPrevent then
      items := items.push (.prevention {
        id := { kind := .preventAllDamageToThis, object := some o.id }
        source := some o.id
        controller := g.controllerOf o
        affectedPlayer := curAffected
        kind := .preventAllDamageToPermanent o.id
      })
    -- CR 702.64a–c / 615.10 / 700.7: Absorb N prevents N damage from this source in
    -- this damage event; each positive instance applies separately with its own ID.
    items := items ++ g.absorbPreventionItems o curAffected
    let shieldId : ReplacementId := { kind := .shieldCounterPreventDamage, object := some o.id }
    if (o.status.shield > 0 || alreadyRemovedShield) && !st.shieldRemoved &&
        !curApplied.contains shieldId then
      items := items.push (.prevention {
        id := shieldId
        source := some o.id
        controller := g.controllerOf o
        affectedPlayer := curAffected
        kind := .shieldCounterPreventDamage o.id
      })
  if let some pid := curPlayer? then
    if g.protectionFromEverything pid then
      items := items.push (.prevention {
        id := { kind := .protectionFromEverythingPlayer, player := some pid }
        source := none
        controller := some pid
        affectedPlayer := pid
        kind := .protectionFromEverythingPlayer pid
      })
    for em in g.battlefieldAndEmblems do
      if g.permanentGrantsPlayerProtectionFrom em pid effSrc? then
        items := items.push (.prevention {
          id := { kind := .protectionPreventDamage, grantor := some em.id, player := some pid }
          source := some em.id
          controller := g.controllerOf em
          affectedPlayer := pid
          kind := .protectionFromEverythingPlayer pid
        })
  return items

/-- Phase 2 of `replaceDamage`: collect peer prevention, damage modifier, and static redirection
candidates from battlefield permanents `bf`. -/
def collectBattlefieldDamageReplacements (g : Game) (effSrc? : Option GameObject)
    (srcView? : Option ObjectView) (curPerm? : Option GameObject) (curPlayer? : Option PlayerId)
    (curAffected : PlayerId) (combat unpreventable : Bool) (bf : Array GameObject)
    (st : DamageReplacementResult) : Array ReplacementOrPrevention := Id.run do
  let mut items : Array ReplacementOrPrevention := #[]
  let checkPeerPrev := !unpreventable && (curPerm?.isSome || curPlayer?.isSome)
  let checkDmgMods := effSrc?.isSome
  if checkPeerPrev || checkDmgMods || curPerm?.isSome || curPlayer?.isSome then
    for bObj in bf do
      let bCtrl := (g.controllerOf bObj).getD bObj.owner
      let bEnv : EvalEnv := { controller := bCtrl, sourceId := some bObj.id }
      let mut peerPrevPushed := false
      let mut playerPrevPushed := false
      let mut drawHalfIdx : Nat := 0
      for ab in g.staticAbilities bObj do
        match ab with
        | .replacement cond? spec =>
          if cond?.all (EvalExpr.evalCondition g bEnv) then
            for sp in spec.flatten do
              match sp with
              | .preventDamage (.matching sc) none srcPred? combatOnly allBut? putCtr? _ _ none noncombatOnly =>
                if checkPeerPrev && !peerPrevPushed && (!combatOnly || combat) && (!noncombatOnly || !combat) then
                  if let some o := curPerm? then
                    if EvalExpr.evalObjectPred g bEnv (.live o) sc.pred &&
                        srcPred?.all (fun pred =>
                          match srcView? with
                          | some sv => EvalExpr.evalObjectPred g bEnv sv pred
                          | none => false) then
                      match allBut?, putCtr? with
                      | some keep, _ =>
                        if st.amount > Int.ofNat keep then
                          peerPrevPushed := true
                          items := items.push (.prevention {
                            id := { kind := .preventAllButDamage, object := some bObj.id }
                            source := some bObj.id
                            controller := g.controllerOf bObj
                            affectedPlayer := curAffected
                            kind := .preventAllButDamageToPermanent o.id keep
                          })
                      | none, some ctrKind =>
                        peerPrevPushed := true
                        items := items.push (.prevention {
                          id := { kind := .preventDamagePutCounters, object := some bObj.id, counterKind := some ctrKind }
                          source := some bObj.id
                          controller := g.controllerOf bObj
                          affectedPlayer := curAffected
                          kind := .preventDamagePutCounters o.id ctrKind
                        })
                      | none, none =>
                        peerPrevPushed := true
                        items := items.push (.prevention {
                          id := { kind := .preventAllDamageToPermanent, object := some bObj.id }
                          source := some bObj.id
                          controller := g.controllerOf bObj
                          affectedPlayer := curAffected
                          kind := .preventAllDamageToPermanent o.id
                        })
              | .preventDamageToPlayer pf none combatOnly srcPred? allBut? dealBack putSrcCtr? _ _ millOpp noncombatOnly =>
                if checkPeerPrev && !playerPrevPushed && (!combatOnly || combat) && (!noncombatOnly || !combat) then
                  if let some pid := curPlayer? then
                    if EvalExpr.matchesPlayerFilter g bEnv pf pid &&
                        srcPred?.all (fun pred =>
                          match srcView? with
                          | some sv => EvalExpr.evalObjectPred g bEnv sv pred
                          | none => false) then
                      if millOpp then
                        playerPrevPushed := true
                        items := items.push (.prevention {
                          id := { kind := .preventDamageMillEachOpponent, object := some bObj.id, player := some pid }
                          source := some bObj.id
                          controller := g.controllerOf bObj
                          affectedPlayer := pid
                          kind := .preventDamageMillEachOpponent pid bCtrl
                        })
                      else match allBut?, putSrcCtr? with
                      | some keep, _ =>
                        if st.amount > Int.ofNat keep then
                          playerPrevPushed := true
                          items := items.push (.prevention {
                            id := { kind := .preventAllButDamage, object := some bObj.id, player := some pid }
                            source := some bObj.id
                            controller := g.controllerOf bObj
                            affectedPlayer := pid
                            kind := .preventAllButDamageToPlayer pid keep
                          })
                      | none, some ctrKind =>
                        playerPrevPushed := true
                        items := items.push (.prevention {
                          id := { kind := .preventDamagePutCounterOnSource, object := some bObj.id, player := some pid, counterKind := some ctrKind }
                          source := some bObj.id
                          controller := g.controllerOf bObj
                          affectedPlayer := pid
                          kind := .preventDamageToPlayerWith pid srcPred? dealBack (some ctrKind) none false false noncombatOnly
                        })
                      | none, none =>
                        playerPrevPushed := true
                        items := items.push (.prevention {
                          id := { kind := .preventAllDamageToPlayer, object := some bObj.id, player := some pid }
                          source := some bObj.id
                          controller := g.controllerOf bObj
                          affectedPlayer := pid
                          kind := .preventAllDamageToPlayer pid noncombatOnly
                        })
              | .preventCombatDamageToPlayerDrawHalf =>
                -- CR 615.12 / 616.1 (Sokrates, Athenian Teacher ruling 9720): collect inside
                -- the replacement loop even when damage can't be prevented so CR 616.1 orders
                -- it with doublers/redirects; distinct `abilityIdx` distinguishes multiple
                -- draw-half abilities on the same creature.
                if combat && effSrc?.any (·.id == bObj.id) then
                  if let some pid := curPlayer? then
                    let rid : ReplacementId := {
                      kind := .preventCombatDamageToPlayerDrawHalf
                      object := some bObj.id
                      player := some pid
                      abilityIdx := drawHalfIdx
                    }
                    drawHalfIdx := drawHalfIdx + 1
                    items := items.push (.prevention {
                      id := rid
                      source := some bObj.id
                      controller := g.controllerOf bObj
                      affectedPlayer := pid
                      kind := .preventCombatDamageToPlayerDrawHalf bObj.id bCtrl pid
                    })
              | .preventHalfDamage recipient roundUp =>
                if !unpreventable then
                  let recMatches : Bool :=
                    match recipient with
                    | .any => true
                    | .player pf => curPlayer?.any (EvalExpr.matchesPlayerFilter g bEnv pf)
                    | .object of => curPerm?.any (fun perm => EvalExpr.evalObjectPred g bEnv (.live perm) of.pred)
                    | .playerOrObject pf of =>
                      curPlayer?.any (EvalExpr.matchesPlayerFilter g bEnv pf) ||
                        curPerm?.any (fun perm => EvalExpr.evalObjectPred g bEnv (.live perm) of.pred)
                    | .ownerOfSource => curPlayer?.any fun p => effSrc?.any (·.owner == p)
                  if recMatches then
                    items := items.push (.prevention {
                      id := { kind := .preventHalfDamage, object := some bObj.id }
                      source := some bObj.id
                      controller := some bCtrl
                      affectedPlayer := curAffected
                      kind := .preventHalfDamage bObj.id recipient roundUp
                    })
              | .preventCombatDamageToCreatureShuffle _ =>
                if combat && effSrc?.any (·.id == bObj.id) then
                  if let some perm := curPerm? then
                    if g.isCreature perm then
                      items := items.push (.prevention {
                        id := { kind := .preventCombatDamageToCreatureShuffle, object := some bObj.id }
                        source := some bObj.id
                        controller := g.controllerOf bObj
                        affectedPlayer := (g.controllerOf perm).getD perm.owner
                        kind := .preventCombatDamageToCreatureShuffle bObj.id perm.id
                      })
              | .modifyDamage sourceScope noncombatOnly recipient mult addExpr minAmt? combatOnly =>
                if checkDmgMods && (!noncombatOnly || !combat) && (!combatOnly || combat) then
                  if let (some src, some srcView) := (effSrc?, srcView?) then
                    let srcMatches : Bool :=
                      if StaticAbility.isScopeEquippedCreature sourceScope then
                        bObj.attachedTo == some src.id
                      else if StaticAbility.isScopeSelf sourceScope then
                        src.id == bObj.id
                      else
                        EvalExpr.evalObjectPred g bEnv srcView sourceScope.pred
                    let recMatches : Bool :=
                      match recipient with
                      | .any => true
                      | .player pf =>
                        curPlayer?.any (EvalExpr.matchesPlayerFilter g bEnv pf)
                      | .object of =>
                        curPerm?.any (fun perm => EvalExpr.evalObjectPred g bEnv (.live perm) of.pred)
                      | .playerOrObject pf of =>
                        curPlayer?.any (EvalExpr.matchesPlayerFilter g bEnv pf) ||
                          curPerm?.any (fun perm => EvalExpr.evalObjectPred g bEnv (.live perm) of.pred)
                      | .ownerOfSource => curPlayer?.any fun p => src.owner == p
                    if srcMatches && recMatches then
                      if let some minExpr := minAmt? then
                        let minVal := EvalExpr.evalValue g bEnv minExpr
                        if st.amount > 0 && st.amount < minVal then
                          items := items.push (.replacement {
                            id := { kind := .setMinDamage, object := some bObj.id }
                            source := some bObj.id
                            controller := some bCtrl
                            affectedPlayer := curAffected
                            kind := .setMinDamage (some src.id) minVal.toNat
                          })
                      else if mult > 1 then
                        let rk : ReplacementEffectKind :=
                          if StaticAbility.isScopeEquippedCreature sourceScope && mult == 2 then
                            .equippedDealsDoubleDamage
                          else .multiplyDamage
                        items := items.push (.replacement {
                          id := { kind := rk, object := some bObj.id }
                          source := some bObj.id
                          controller := some bCtrl
                          affectedPlayer := curAffected
                          kind := .multiplyDamage (some src.id) mult
                        })
                      else
                        let bonus := (EvalExpr.evalValue g bEnv addExpr).toNat
                        if bonus > 0 then
                          let rk : ReplacementEffectKind :=
                            if addExpr == .objectStat .power .this then
                              .noncombatDamagePlusSourcePower
                            else if addExpr == .const 1 && noncombatOnly then
                              .noncombatDamagePlusOne
                            else .addNoncombatDamage
                          items := items.push (.replacement {
                            id := { kind := rk, object := some bObj.id }
                            source := some bObj.id
                            controller := some bCtrl
                            affectedPlayer := curAffected
                            kind := .addNoncombatDamage (some src.id) bonus
                          })
              | .redirectDamage fromRec toObjExpr _ =>
                if let some toId := EvalExpr.evalObjectId? g bEnv toObjExpr then
                  if let some toObj := (g.findObject? toId).filter (fun x => x.isOnBattlefield && (g.isCreature x || g.isPlaneswalker x || g.isBattle x)) then
                    if curPerm?.map (·.id) != some toObj.id then
                      let matchesFrom : Bool :=
                        match fromRec with
                        | .any => true
                        | .player pf => curPlayer?.any (EvalExpr.matchesPlayerFilter g bEnv pf)
                        | .object of => curPerm?.any (fun perm => EvalExpr.evalObjectPred g bEnv (.live perm) of.pred)
                        | .playerOrObject pf of =>
                          curPlayer?.any (EvalExpr.matchesPlayerFilter g bEnv pf) ||
                            curPerm?.any (fun perm => EvalExpr.evalObjectPred g bEnv (.live perm) of.pred)
                        | .ownerOfSource => curPlayer?.any fun p => effSrc?.any (·.owner == p)
                      if matchesFrom then
                        items := items.push (.replacement {
                          id := { kind := .redirectDamage, object := some bObj.id }
                          source := some bObj.id
                          controller := some bCtrl
                          affectedPlayer := curAffected
                          kind := .redirectDamageToPermanent fromRec toObj.id bCtrl
                        })
              | .replaceDamageWithCounters subj k =>
                if let some perm := curPerm? then
                  if g.ruleScopeMatches bObj bCtrl perm none subj then
                    items := items.push (.replacement {
                      id := { kind := .replaceDamageWithCounters k, object := some bObj.id }
                      source := some bObj.id
                      controller := some bCtrl
                      affectedPlayer := curAffected
                      kind := .replaceDamageWithCounters perm.id k
                    })
              | .preventDamageToPermanentReflexive subj combatOnly srcPred? reflEff =>
                if !unpreventable && (!combatOnly || combat) then
                  if let some perm := curPerm? then
                    if g.ruleScopeMatches bObj bCtrl perm none subj &&
                        srcPred?.all (fun pred =>
                          match srcView? with
                          | some sv => EvalExpr.evalObjectPred g bEnv sv pred
                          | none => false) then
                      items := items.push (.prevention {
                        id := { kind := .preventDamageToPermanentReflexive, object := some bObj.id }
                        source := some bObj.id
                        controller := some bCtrl
                        affectedPlayer := curAffected
                        kind := .preventDamageToPermanentReflexive perm.id bCtrl reflEff
                      })
              | _ => pure ()
        | _ => pure ()
  return items

/-- Phase 3 of `replaceDamage`: append active-effect player-protection, prevention, and damage
replacement candidates from `g.activeEffects` onto `existing`. -/
def collectActiveEffectDamageReplacements (g : Game) (effSrc? : Option GameObject)
    (srcView? : Option ObjectView) (curPerm? : Option GameObject) (curPlayer? : Option PlayerId)
    (curAffected : PlayerId) (combat unpreventable alreadyRemovedShield : Bool)
    (st : DamageReplacementResult) (curApplied : Array ReplacementId)
    (existing : Array ReplacementOrPrevention) : Array ReplacementOrPrevention := Id.run do
  let mut items := existing
  for (eid, eff) in g.activeEffects do
    match eff with
    | .playerRule p (.protectionFrom q srcId? ctrl?) d =>
      if !unpreventable && curPlayer? == some p && q != .everything &&
          g.durationActive d &&
          g.playerProtectionRuleMatches p q srcId? ctrl? effSrc? then
        let rid : ReplacementId :=
          { kind := .protectionPreventDamage, grantor := srcId?, player := some p }
        if !items.any (fun it => it.replacementId == rid) then
          items := items.push (.prevention {
            id := rid
            source := srcId?
            controller := ctrl?.orElse (fun _ => some p)
            affectedPlayer := p
            kind := .protectionFromEverythingPlayer p
          })
    | .prevention spec d =>
      let allowWhenUnpreventable : Bool :=
        match spec.kind with
        | .preventDamagePutCounters _ _ => true
        | _ => false
      if (!unpreventable || allowWhenUnpreventable) && g.durationActive d then
        let matchesTarget : Bool :=
          match spec.kind with
          | .preventAllDamageToPermanent tid combatOnly =>
            (!combatOnly || combat) && curPerm?.any (·.id == tid)
          | .preventAllDamageFromSource sid combatOnly =>
            (!combatOnly || combat) && effSrc?.any (fun s => s.id != noSourceSentinelId && s.id == sid)
          | .preventAllDamageFromPred srcPred combatOnly ctrl _ =>
            (!combatOnly || combat) &&
              match srcView? with
              | some sv =>
                let pEnv : EvalEnv := { controller := ctrl, sourceId := spec.source }
                EvalExpr.evalObjectPred g pEnv sv srcPred
              | none => false
          | .protectionPreventDamage tid sid =>
            curPerm?.any (·.id == tid) &&
              effSrc?.any (fun s => s.id != noSourceSentinelId && s.id == sid)
          | .protectionFromEverythingPlayer pid =>
            curPlayer? == some pid
          | .preventAllDamageToPlayer pid noncombatOnly =>
            curPlayer? == some pid && (!noncombatOnly || !combat)
          | .shieldCounterPreventDamage tid =>
            curPerm?.any (fun o => o.id == tid && (o.status.shield > 0 || alreadyRemovedShield)) &&
              !st.shieldRemoved && !curApplied.contains spec.id
          | .preventNextDamageToPermanent tid rem =>
            rem > 0 && st.amount > 0 && curPerm?.any (·.id == tid)
          | .preventNextDamageToPlayer pid rem =>
            rem > 0 && st.amount > 0 && curPlayer? == some pid
          | .preventAllCombatDamage srcPred? ctrl? =>
            combat && srcPred?.all fun pred =>
              match srcView? with
              | some sv =>
                let pEnv : EvalEnv := { controller := ctrl?.getD curAffected, sourceId := spec.source }
                EvalExpr.evalObjectPred g pEnv sv pred
              | none => false
          | .preventAllButDamageToPermanent tid keep =>
            st.amount > Int.ofNat keep && curPerm?.any (·.id == tid)
          | .preventAllButDamageToPlayer pid keep =>
            st.amount > Int.ofNat keep && curPlayer? == some pid
          | .preventDamagePutCounters tid _ =>
            curPerm?.any (·.id == tid)
          | .preventDamageRemoveCounter tid ctrKind perDmg _ uncondRem =>
            curPerm?.any (fun o => o.id == tid &&
              (uncondRem || o.status.counters.count ctrKind > 0 || (!perDmg && g.preventCounterRemovedInCurrentBatch o.id ctrKind))) &&
              !st.removeCounters.contains ctrKind &&
              !st.removeCounterCounts.any (·.1 == ctrKind) &&
              !curApplied.contains spec.id
          | .preventDamageToPlayerWith pid srcPred? _ _ chosenSrcId? _ _ noncombatOnly =>
            curPlayer? == some pid && (!noncombatOnly || !combat) &&
              (match chosenSrcId? with
               | some cid =>
                 effSrc?.any fun s =>
                   s.id != noSourceSentinelId &&
                     (s.id == cid ||
                       (g.followMovedToZone? s.id (fun _ => true)).any (·.id == cid))
               | none => true) &&
              srcPred?.all fun pred =>
                match srcView? with
                | some sv =>
                  let pEnv : EvalEnv := { controller := spec.controller.getD curAffected, sourceId := spec.source }
                  EvalExpr.evalObjectPred g pEnv sv pred
                | none => false
          | .preventDamageToMatchingDealBack targetFilter srcPred? ctrl _ combatOnly =>
            let pEnv : EvalEnv := { controller := ctrl, sourceId := spec.source }
            (!combatOnly || combat) &&
              curPerm?.any (fun o => EvalExpr.evalObjectPred g pEnv (.live o) targetFilter.pred) &&
              srcPred?.all fun pred =>
                match srcView? with
                | some sv => EvalExpr.evalObjectPred g pEnv sv pred
                | none => false
          | .preventDamageToPlayerCreateTokens pid? combatOnly _ _ srcId? _ =>
            curPlayer?.isSome && pid?.all (fun pid => curPlayer? == some pid) &&
              (!combatOnly || combat) &&
              srcId?.all (fun sid => effSrc?.any (·.id == sid) || srcView?.any (·.id? == some sid))
          | .preventDamageToPermanentReflexive tid _ _ =>
            curPerm?.any (·.id == tid)
          | .preventDamageToPlayerReflexive pid srcPred? combatOnly _ _ _ chosenSrcId? =>
            curPlayer? == some pid && (!combatOnly || combat) &&
              chosenSrcId?.all (fun cid => srcView?.any (·.id? == some cid)) &&
              srcPred?.all fun pred =>
                match srcView? with
                | some sv =>
                  let pEnv : EvalEnv := { controller := spec.controller.getD curAffected, sourceId := spec.source }
                  EvalExpr.evalObjectPred g pEnv sv pred
                | none => false
          | .preventStaticDamageToPermanent tid amt =>
            amt > 0 && st.amount > 0 && curPerm?.any (·.id == tid)
          | .preventDamageMillEachOpponent pid _ =>
            curPlayer? == some pid
          | .preventCombatDamageToPlayerDrawHalf sid _ pid =>
            combat && curPlayer? == some pid && effSrc?.any (·.id == sid)
          | .preventCombatDamageToCreatureShuffle sid tid =>
            combat && curPerm?.any (·.id == tid) && effSrc?.any (·.id == sid)
          | .preventHalfDamage _ recipient _ =>
            if unpreventable then false
            else
              let pEnv : EvalEnv := { controller := spec.controller.getD curAffected, sourceId := spec.source }
              match recipient with
              | .any => true
              | .player pf => curPlayer?.any (EvalExpr.matchesPlayerFilter g pEnv pf)
              | .object of => curPerm?.any (fun perm => EvalExpr.evalObjectPred g pEnv (.live perm) of.pred)
              | .playerOrObject pf of =>
                curPlayer?.any (EvalExpr.matchesPlayerFilter g pEnv pf) ||
                  curPerm?.any (fun perm => EvalExpr.evalObjectPred g pEnv (.live perm) of.pred)
              | .ownerOfSource => curPlayer?.any fun p => effSrc?.any (·.owner == p)
        if matchesTarget then
          let ctrl := spec.controller.orElse (fun _ => spec.source.bind g.findObject? |>.bind g.controllerOf)
          let specId :=
            match spec.kind with
            | .preventNextDamageToPermanent _ _ | .preventNextDamageToPlayer _ _ =>
              { spec.id with effectId := some eid }
            | .preventDamageToPlayerWith _ _ _ _ _ true _ _ =>
              { spec.id with effectId := some eid }
            | .preventDamageToPlayerReflexive _ _ _ true _ _ _ =>
              { spec.id with effectId := some eid }
            | .preventDamageToPlayerCreateTokens _ _ _ _ _ true =>
              { spec.id with effectId := some eid }
            | _ => spec.id
          items := items.push (.prevention { spec with id := specId, controller := ctrl, affectedPlayer := curAffected })
    | .replacement spec d =>
      if g.durationActive d then
        match spec.kind with
        | .addNoncombatDamage sid bonus =>
          if !combat && (sid.isNone || effSrc?.any (fun s => some s.id == sid)) && bonus > 0 then
            items := items.push (.replacement { spec with affectedPlayer := curAffected })
        | .multiplyDamage sid _ =>
          if sid.isNone || effSrc?.any (fun s => some s.id == sid) then
            items := items.push (.replacement { spec with affectedPlayer := curAffected })
        | .setMinDamage sid minAmt =>
          if !combat && st.amount > 0 && st.amount < Int.ofNat minAmt &&
              (sid.isNone || effSrc?.any (fun s => some s.id == sid)) then
            items := items.push (.replacement { spec with affectedPlayer := curAffected })
        | .redirectDamageToPermanent fromRec toId ctrl fromId? rem? =>
          if rem?.all (· > 0) then
            if let some toObj := (g.findObject? toId).filter (fun x => x.isOnBattlefield && (g.isCreature x || g.isPlaneswalker x || g.isBattle x)) then
              if curPerm?.map (·.id) != some toObj.id then
                let rEnv : EvalEnv := { controller := ctrl, sourceId := spec.source }
                let matchesFrom : Bool :=
                  match fromId? with
                  | some fid => curPerm?.any (·.id == fid)
                  | none =>
                    match fromRec with
                    | .any => true
                    | .player pf => curPlayer?.any (EvalExpr.matchesPlayerFilter g rEnv pf)
                    | .object of => curPerm?.any (fun perm => EvalExpr.evalObjectPred g rEnv (.live perm) of.pred)
                    | .playerOrObject pf of =>
                      curPlayer?.any (EvalExpr.matchesPlayerFilter g rEnv pf) ||
                        curPerm?.any (fun perm => EvalExpr.evalObjectPred g rEnv (.live perm) of.pred)
                    | .ownerOfSource => curPlayer?.any fun p => effSrc?.any (·.owner == p)
                if matchesFrom then
                  let specId := { spec.id with effectId := some eid }
                  items := items.push (.replacement { spec with id := specId, affectedPlayer := curAffected })
        | .redirectDamageFromSource srcId toPlayer combatOnly _ =>
          if (!combatOnly || combat) && effSrc?.any (·.id == srcId) &&
              g.stillInGame toPlayer && curPlayer? != some toPlayer then
            let specId := { spec.id with effectId := some eid }
            items := items.push (.replacement { spec with id := specId, affectedPlayer := curAffected })
        | _ => pure ()
    | _ => pure ()
  return items

/-- Candidate-collection callback used by `replaceDamage` inside `runReplacementLoop`. -/
def collectDamageReplacements (g : Game) (effSrc? : Option GameObject)
    (srcView? : Option ObjectView) (recipientPerm? : Option GameObject)
    (recipientPlayer? : Option PlayerId) (affected : PlayerId)
    (combat unpreventable alreadyRemovedShield : Bool) (bf : Array GameObject)
    (st : DamageReplacementResult) (curApplied : Array ReplacementId) :
    DamageReplacementResult × Array (ReplacementCandidate × ReplacementOrPrevention) :=
  if st.amount <= 0 then (st, #[])
  else
    let curPerm? : Option GameObject :=
      if st.redirectedToPlayer?.isSome then none
      else
        match st.redirectedTo? with
        | some tid => (g.findObject? tid).filter (·.isOnBattlefield)
        | none => recipientPerm?
    let curPlayer? : Option PlayerId :=
      match st.redirectedToPlayer? with
      | some pid => some pid
      | none => if st.redirectedTo?.isSome then none else recipientPlayer?
    let curAffected : PlayerId :=
      curPlayer?.orElse (fun _ => curPerm?.bind g.controllerOf)
        |>.orElse (fun _ => curPerm?.map (·.owner))
        |>.getD affected
    let items1 :=
      if !unpreventable then
        g.collectDirectDamagePreventions effSrc? srcView? curPerm? curPlayer?
          curAffected combat alreadyRemovedShield st curApplied
      else #[]
    let items2 :=
      items1 ++ g.collectBattlefieldDamageReplacements effSrc? srcView? curPerm? curPlayer?
        curAffected combat unpreventable bf st
    let items :=
      g.collectActiveEffectDamageReplacements effSrc? srcView? curPerm? curPlayer?
        curAffected combat unpreventable alreadyRemovedShield st curApplied items2
    (st, items.map fun it => (it.toCandidate, it))

/-- Single-step applier callback used by `replaceDamage` inside `runReplacementLoop`. -/
def applyDamageReplacementItem (g : Game) (effSrc? : Option GameObject) (srcEvent : EventObject)
    (affected : PlayerId) (unpreventable alreadyRemovedShield : Bool)
    (st : DamageReplacementResult) (chosen : ReplacementCandidate)
    (item : ReplacementOrPrevention) : DamageReplacementResult :=
  let curCause := g.wrapReplacedCause chosen.id st.cause (some affected)
  match item with
  | .prevention pspec =>
    match pspec.kind with
    | .preventNextDamageToPermanent _ rem
    | .preventNextDamageToPlayer _ rem =>
      let incoming := if st.amount > 0 then st.amount.toNat else 0
      let used := min incoming rem
      let leftAmt : Int := st.amount - Int.ofNat used
      let isPermAll :=
        leftAmt ≤ 0 &&
          match pspec.kind with
          | .preventNextDamageToPermanent _ _ => true
          | _ => false
      let consumed' :=
        match pspec.id.effectId with
        | some eid =>
          if used > 0 then st.consumedPreventions.push (eid, used)
          else st.consumedPreventions
        | none => st.consumedPreventions
      { st with
        amount := leftAmt
        prevented := st.prevented || leftAmt ≤ 0
        preventedAmount := st.preventedAmount + used
        preventedByPermanentAll := st.preventedByPermanentAll || isPermAll
        consumedPreventions := consumed'
        cause := curCause }
    | .preventAllButDamageToPermanent _ keep
    | .preventAllButDamageToPlayer _ keep =>
      let preventAmt := if st.amount > Int.ofNat keep then (st.amount - Int.ofNat keep).toNat else 0
      let leftAmt := st.amount - Int.ofNat preventAmt
      { st with
        amount := leftAmt
        prevented := st.prevented || leftAmt ≤ 0
        preventedAmount := st.preventedAmount + preventAmt
        cause := curCause }
    | .preventHalfDamage _ _ roundUp =>
      let incoming := if st.amount > 0 then st.amount.toNat else 0
      let preventAmt := if roundUp then (incoming + 1) / 2 else incoming / 2
      let leftAmt : Int := st.amount - Int.ofNat preventAmt
      { st with
        amount := leftAmt
        prevented := st.prevented || leftAmt ≤ 0
        preventedAmount := st.preventedAmount + preventAmt
        cause := curCause }
    | .preventStaticDamageToPermanent _ amt =>
      applyStaticDamagePreventionStep st amt curCause
    | .preventDamagePutCounters _ ctrKind =>
      let prevAmt := if st.amount > 0 then st.amount.toNat else 0
      if unpreventable then
        -- CR 615.12 (Gatta and Luzzu): damage can't be prevented, but counters are still put on it.
        { st with
          putCounters := if prevAmt > 0 then st.putCounters.push (ctrKind, prevAmt) else st.putCounters
          cause := curCause }
      else
        { st with
          amount := 0
          prevented := true
          preventedAmount := st.preventedAmount + prevAmt
          preventedByPermanentAll := true
          putCounters := if prevAmt > 0 then st.putCounters.push (ctrKind, prevAmt) else st.putCounters
          cause := curCause }
    | .preventDamageRemoveCounter tid ctrKind perDmg giveEachKind? _ =>
      let prevAmt := if st.amount > 0 then st.amount.toNat else 0
      if perDmg then
        let curHave := (g.findObject? tid).map (·.status.counters.count ctrKind) |>.getD 0
        let toRem := min prevAmt curHave
        let remCnts' :=
          if toRem > 0 && !st.removeCounterCounts.any (·.1 == ctrKind) then
            st.removeCounterCounts.push (ctrKind, toRem, giveEachKind?)
          else st.removeCounterCounts
        { st with
          amount := 0
          prevented := true
          preventedAmount := st.preventedAmount + prevAmt
          preventedByPermanentAll := true
          removeCounterCounts := remCnts'
          cause := curCause }
      else
        let alreadyRem := g.preventCounterRemovedInCurrentBatch tid ctrKind
        let hasCtr := (g.findObject? tid).any (fun cur => cur.status.counters.count ctrKind > 0)
        let rem' :=
          if hasCtr && !alreadyRem && !st.removeCounters.contains ctrKind then st.removeCounters.push ctrKind
          else st.removeCounters
        { st with
          amount := 0
          prevented := true
          preventedAmount := st.preventedAmount + prevAmt
          preventedByPermanentAll := true
          removeCounters := rem'
          cause := curCause }
    | .preventDamageToPlayerWith _ _ dealBack putSrcCtr? _ nextTimeOnly controllerOnly _ =>
      let prevAmt := if st.amount > 0 then st.amount.toNat else 0
      let srcCtrs' :=
        match putSrcCtr?, pspec.source with
        | some k, some sid => if prevAmt > 0 then st.putCountersOnSource.push (sid, k, 1) else st.putCountersOnSource
        | _, _ => st.putCountersOnSource
      let dealBacks' :=
        if (dealBack || controllerOnly) && prevAmt > 0 then
          st.dealBackSpecs.push (pspec.source, pspec.controller, prevAmt, controllerOnly)
        else st.dealBackSpecs
      let consumed' :=
        if nextTimeOnly then
          match pspec.id.effectId with
          | some eid => st.consumedPreventions.push (eid, 1)
          | none => st.consumedPreventions
        else st.consumedPreventions
      { st with
        amount := 0
        prevented := true
        preventedAmount := st.preventedAmount + prevAmt
        putCountersOnSource := srcCtrs'
        dealBackSpecs := dealBacks'
        consumedPreventions := consumed'
        cause := curCause }
    | .preventDamageToMatchingDealBack _ _ ctrl dealBack _ =>
      let prevAmt := if st.amount > 0 then st.amount.toNat else 0
      let dealBacks' :=
        if dealBack && prevAmt > 0 then
          st.dealBackSpecs.push (pspec.source, some ctrl, prevAmt, false)
        else st.dealBackSpecs
      { st with
        amount := 0
        prevented := true
        preventedAmount := st.preventedAmount + prevAmt
        preventedByPermanentAll := true
        dealBackSpecs := dealBacks'
        cause := curCause }
    | .preventAllDamageFromPred _ _ ctrl gainLifeCtrl =>
      let prevAmt := if st.amount > 0 then st.amount.toNat else 0
      let gainSpecs' :=
        if gainLifeCtrl && prevAmt > 0 then st.gainLifeSpecs.push (ctrl, prevAmt, pspec.source)
        else st.gainLifeSpecs
      { st with
        amount := 0
        prevented := true
        preventedAmount := st.preventedAmount + prevAmt
        gainLifeSpecs := gainSpecs'
        cause := curCause }
    | .preventDamageToPlayerCreateTokens _ _ ctrl tok _ nextTimeOnly =>
      let prevAmt := if st.amount > 0 then st.amount.toNat else 0
      let tokSpecs' :=
        if prevAmt > 0 then st.createTokenSpecs.push (ctrl, tok, prevAmt, pspec.source)
        else st.createTokenSpecs
      let consumed' :=
        if nextTimeOnly then
          match pspec.id.effectId with
          | some eid => st.consumedPreventions.push (eid, 1)
          | none => st.consumedPreventions
        else st.consumedPreventions
      { st with
        amount := 0
        prevented := true
        preventedAmount := st.preventedAmount + prevAmt
        consumedPreventions := consumed'
        createTokenSpecs := tokSpecs'
        cause := curCause }
    | .preventDamageToPermanentReflexive _ ctrl reflEff =>
      let prevAmt := if st.amount > 0 then st.amount.toNat else 0
      let dmgSrcId? := effSrc?.map (·.id) |>.orElse (fun _ => srcEvent.id)
      let reflSpecs' :=
        if prevAmt > 0 then
          st.reflexivePreventSpecs.push (ctrl, pspec.source, reflEff, prevAmt, dmgSrcId?)
        else st.reflexivePreventSpecs
      { st with
        amount := 0
        prevented := true
        preventedAmount := st.preventedAmount + prevAmt
        reflexivePreventSpecs := reflSpecs'
        cause := curCause }
    | .preventDamageToPlayerReflexive _ _ _ nextTimeOnly ctrl reflEff _ =>
      let prevAmt := if st.amount > 0 then st.amount.toNat else 0
      let srcIsCreature := effSrc?.any g.isCreature || srcEvent.types.contains .creature
      let dmgSrcId? := effSrc?.map (·.id) |>.orElse (fun _ => srcEvent.id)
      let reflSpecs' :=
        if prevAmt > 0 && (nextTimeOnly || srcIsCreature) then
          st.reflexivePreventSpecs.push (ctrl, pspec.source, reflEff, prevAmt, dmgSrcId?)
        else st.reflexivePreventSpecs
      let consumed' :=
        if nextTimeOnly then
          match pspec.id.effectId with
          | some eid => st.consumedPreventions.push (eid, 1)
          | none => st.consumedPreventions
        else st.consumedPreventions
      { st with
        amount := 0
        prevented := true
        preventedAmount := st.preventedAmount + prevAmt
        consumedPreventions := consumed'
        reflexivePreventSpecs := reflSpecs'
        cause := curCause }
    | .preventDamageMillEachOpponent _ ctrl =>
      let prevAmt := if st.amount > 0 then st.amount.toNat else 0
      let millSpecs' :=
        if prevAmt > 0 then st.millEachOpponentSpecs.push (ctrl, prevAmt, pspec.source)
        else st.millEachOpponentSpecs
      { st with
        amount := 0
        prevented := true
        preventedAmount := st.preventedAmount + prevAmt
        millEachOpponentSpecs := millSpecs'
        cause := curCause }
    | .preventCombatDamageToPlayerDrawHalf _ srcCtrl pid =>
      let prevAmt := if st.amount > 0 then st.amount.toNat else 0
      let drawSpecs' :=
        if prevAmt / 2 > 0 then st.drawHalfSpecs.push (srcCtrl, pid, prevAmt / 2, pspec.source)
        else st.drawHalfSpecs
      if unpreventable then
        -- CR 615.12 / 616.1 (Sokrates, Athenian Teacher ruling 9720): damage can't be
        -- prevented, so `amount` and `prevented` stay unchanged while both players draw
        -- half of the current damage amount, rounded down.
        { st with
          drawHalfSpecs := drawSpecs'
          cause := curCause }
      else
        { st with
          amount := 0
          prevented := true
          preventedAmount := st.preventedAmount + prevAmt
          drawHalfSpecs := drawSpecs'
          cause := curCause }
    | .preventCombatDamageToCreatureShuffle _ tid =>
      let prevAmt := if st.amount > 0 then st.amount.toNat else 0
      let shuf' := st.shuffleCreatureTargets.push (tid, pspec.source)
      if unpreventable then
        { st with shuffleCreatureTargets := shuf', cause := curCause }
      else
        { st with
          amount := 0
          prevented := true
          preventedAmount := st.preventedAmount + prevAmt
          shuffleCreatureTargets := shuf'
          cause := curCause }
    | _ =>
      let preventedAmt :=
        if st.amount > 0 then st.preventedAmount + st.amount.toNat else st.preventedAmount
      let isPermAll :=
        match pspec.kind with
        | .preventAllDamageToPermanent _ _ => true
        | _ => false
      let (shieldRemoved, shieldRemoveCause) :=
        match pspec.kind with
        | .shieldCounterPreventDamage _ =>
          if !alreadyRemovedShield then (true, curCause)
          else (st.shieldRemoved, st.shieldRemoveCause)
        | _ => (st.shieldRemoved, st.shieldRemoveCause)
      { st with
        amount := 0
        prevented := true
        preventedAmount := preventedAmt
        preventedByPermanentAll := st.preventedByPermanentAll || isPermAll
        shieldRemoved := shieldRemoved
        shieldRemoveCause := shieldRemoveCause
        cause := curCause }
  | .replacement rspec =>
    match rspec.kind with
    | .addNoncombatDamage _ bonus =>
      { st with amount := st.amount + Int.ofNat bonus, cause := curCause }
    | .multiplyDamage _ factor =>
      { st with amount := st.amount * Int.ofNat factor, cause := curCause }
    | .setMinDamage _ minAmt =>
      let amt' := if st.amount > 0 && st.amount < Int.ofNat minAmt then Int.ofNat minAmt else st.amount
      { st with amount := amt', cause := curCause }
    | .redirectDamageToPermanent _ toId _ _ rem? =>
      match rem? with
      | none =>
        { st with redirectedTo? := some toId, redirectedToPlayer? := none, cause := curCause }
      | some rem =>
        if st.amount <= 0 || rem == 0 then { st with cause := curCause }
        else
          let redirAmt := min st.amount.toNat rem
          let consumed' :=
            match rspec.id.effectId with
            | some eid => st.consumedRedirects.push (eid, redirAmt)
            | none => st.consumedRedirects
          if st.amount.toNat ≤ rem then
            { st with redirectedTo? := some toId, redirectedToPlayer? := none, consumedRedirects := consumed', cause := curCause }
          else
            { st with
              amount := st.amount - Int.ofNat redirAmt
              splitRedirectSpecs := st.splitRedirectSpecs.push (toId, redirAmt)
              consumedRedirects := consumed'
              cause := curCause }
    | .redirectDamageFromSource _ toPlayer _ nextTimeOnly =>
      let consumed' :=
        if nextTimeOnly then
          match rspec.id.effectId with
          | some eid => st.consumedRedirects.push (eid, 1)
          | none => st.consumedRedirects
        else st.consumedRedirects
      { st with
        redirectedTo? := none
        redirectedToPlayer? := some toPlayer
        consumedRedirects := consumed'
        cause := curCause }
    | .replaceDamageWithCounters _ k =>
      if st.amount > 0 then
        { st with amount := 0, putCounters := st.putCounters.push (k, st.amount.toNat), cause := curCause }
      else { st with cause := curCause }
    | _ => { st with cause := curCause }

/-- Pre-pass for unpreventable damage (`unpreventable = true`): still removes shield counters
(CR 122.1c) and triggers CR 615.12 side effects (counter-removal / incarnation-counter / mill
prevention abilities) without preventing any damage. -/
def initUnpreventableDamageState (g : Game) (n : Int)
    (srcView? : Option ObjectView) (recipientPerm? : Option GameObject)
    (recipientPlayer? : Option PlayerId) (combat alreadyRemovedShield : Bool)
    (bf : Array GameObject) (applied : Array ReplacementId) (cause : Option EventCause) :
    DamageReplacementResult × Array ReplacementId := Id.run do
  let mut initShieldRemoved := false
  let mut initShieldRemoveCause : Option EventCause := none
  let mut initPutCountersOnSource : Array (ObjectId × CounterKind × Nat) := #[]
  let mut initMillEachOpponentSpecs : Array (PlayerId × Nat × Option ObjectId) := #[]
  let mut initRemoveCounters : Array CounterKind := #[]
  let mut initRemoveCounterCounts : Array (CounterKind × Nat × Option CounterKind) := #[]
  let mut initApplied := applied
  let mut initCause := cause
  if let some o := recipientPerm? then
    if o.status.shield > 0 && !alreadyRemovedShield then
      let sid : ReplacementId := { kind := .shieldCounterPreventDamage, object := some o.id }
      initApplied := initApplied.push sid
      initShieldRemoved := true
      initShieldRemoveCause := g.wrapReplacedCause sid initCause (g.controllerOf o)
      initCause := initShieldRemoveCause
    -- CR 615.12 (Undergrowth Champion ruling): if damage that can't be prevented would be dealt
    -- to a permanent with a counter-removal prevention ability while it has that counter,
    -- still remove one counter (at most once per simultaneous damage batch).
    let oCtrl := (g.controllerOf o).getD o.owner
    let oEnv : EvalEnv := { controller := oCtrl, sourceId := some o.id }
    for ab in g.staticAbilities o do
      match ab with
      | .replacement cond? spec =>
        if cond?.all (EvalExpr.evalCondition g oEnv) then
          for sp in spec.flatten do
            match sp with
            | .preventDamage .self none srcPred? combatOnly none none false false (some ctrKind) noncombatOnly none _ =>
              if (!combatOnly || combat) && (!noncombatOnly || !combat) &&
                  srcPred?.all (fun pred =>
                    match srcView? with
                    | some sv => EvalExpr.evalObjectPred g oEnv sv pred
                    | none => false) &&
                  o.status.counters.count ctrKind > 0 &&
                  !g.preventCounterRemovedInCurrentBatch o.id ctrKind &&
                  !initRemoveCounters.contains ctrKind then
                let rid : ReplacementId := { kind := .preventDamageRemoveCounter, object := some o.id, counterKind := some ctrKind }
                if !initApplied.contains rid then
                  initApplied := initApplied.push rid
                  initRemoveCounters := initRemoveCounters.push ctrKind
                  initCause := g.wrapReplacedCause rid initCause (g.controllerOf o)
            | .preventDamage .self none srcPred? combatOnly none none false _ (some ctrKind) noncombatOnly (some giveEachKind) _ =>
              if (!combatOnly || combat) && (!noncombatOnly || !combat) &&
                  srcPred?.all (fun pred =>
                    match srcView? with
                    | some sv => EvalExpr.evalObjectPred g oEnv sv pred
                    | none => false) &&
                  o.status.counters.count ctrKind > 0 &&
                  !initRemoveCounterCounts.any (·.1 == ctrKind) then
                let rid : ReplacementId := { kind := .preventDamageRemoveCounter, object := some o.id, counterKind := some ctrKind }
                if !initApplied.contains rid then
                  let toRem := min n.toNat (o.status.counters.count ctrKind)
                  initApplied := initApplied.push rid
                  initRemoveCounterCounts := initRemoveCounterCounts.push (ctrKind, toRem, some giveEachKind)
                  initCause := g.wrapReplacedCause rid initCause (g.controllerOf o)
            | _ => pure ()
      | _ => pure ()
  -- CR 615.12 (Nine Lives ruling): "prevent that damage and put an incarnation counter on this enchantment"
  -- still puts a counter on the source even when damage can't be prevented.
  if let some pid := recipientPlayer? then
    for bObj in bf do
      let bCtrl := (g.controllerOf bObj).getD bObj.owner
      let bEnv : EvalEnv := { controller := bCtrl, sourceId := some bObj.id }
      for ab in g.staticAbilities bObj do
        match ab with
        | .replacement cond? spec =>
          if cond?.all (EvalExpr.evalCondition g bEnv) then
            for sp in spec.flatten do
              match sp with
              | .preventDamageToPlayer pf none combatOnly srcPred? none _ ctrKind? _ _ millOpp noncombatOnly =>
                if (!combatOnly || combat) && (!noncombatOnly || !combat) && EvalExpr.matchesPlayerFilter g bEnv pf pid &&
                    srcPred?.all (fun pred =>
                      match srcView? with
                      | some sv => EvalExpr.evalObjectPred g bEnv sv pred
                      | none => false) then
                  if let some ctrKind := ctrKind? then
                    let nid : ReplacementId := { kind := .preventDamagePutCounterOnSource, object := some bObj.id, player := some pid, counterKind := some ctrKind }
                    if !initApplied.contains nid then
                      initApplied := initApplied.push nid
                      initPutCountersOnSource := initPutCountersOnSource.push (bObj.id, ctrKind, 1)
                  if millOpp then
                    let mid : ReplacementId := { kind := .preventDamageMillEachOpponent, object := some bObj.id, player := some pid }
                    if !initApplied.contains mid then
                      initApplied := initApplied.push mid
                      initMillEachOpponentSpecs := initMillEachOpponentSpecs.push (bCtrl, n.toNat, some bObj.id)
              | _ => pure ()
        | _ => pure ()
  let init : DamageReplacementResult := {
    amount := n
    shieldRemoved := initShieldRemoved
    shieldRemoveCause := initShieldRemoveCause
    putCountersOnSource := initPutCountersOnSource
    millEachOpponentSpecs := initMillEachOpponentSpecs
    removeCounters := initRemoveCounters
    removeCounterCounts := initRemoveCounterCounts
    cause := initCause
  }
  return (init, initApplied)

/-- Run the CR 616.1 replacement and prevention loop on `n` damage from `src?`
to `recipientPerm?` or `recipientPlayer?` (CR 614.1a / 615.1 / 616.1; rulings
MSH 177–179, 237, 305). -/
def replaceDamage (g : Game) (n : Int)
    (src? : Option GameObject := none)
    (srcEvent? : Option EventObject := none)
    (recipientPerm? : Option GameObject := none)
    (recipientPlayer? : Option PlayerId := none)
    (combat : Bool := false)
    (unpreventable : Bool := false)
    (applied : Array ReplacementId := #[])
    (cause : Option EventCause := none) : DamageReplacementResult :=
  let unpreventable := unpreventable || g.damageCantBePrevented combat src? srcEvent?
  if n <= 0 then
    { amount := n, applied := applied, cause := cause }
  else
  let recipientCtrl? : Option PlayerId :=
    recipientPlayer?.orElse (fun _ => recipientPerm?.bind g.controllerOf)
  let affected : PlayerId :=
    recipientCtrl?.orElse (fun _ => recipientPerm?.map (·.owner))
      |>.orElse (fun _ => src?.bind g.controllerOf)
      |>.getD g.activePlayer
  let srcEvent : EventObject :=
    srcEvent?.orElse (fun _ => src?.map g.snapshotDamageSource)
      |>.orElse (fun _ => g.resolvingDamageSourceEvent?)
      |>.getD default
  let propCause := g.resolveOptionalCause cause (fallbackSrc := srcEvent.id) (fallbackCtrl := some affected)
  let proposed? : Option GameEvent :=
    match recipientPerm?, recipientPlayer? with
    | some o, _ => some (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) n.toNat combat (cause := propCause))
    | none, some pid => some (GameEvent.damagedPlayer g.turnNumber srcEvent pid n.toNat combat (cause := propCause))
    | none, none => none
  if proposed?.any (!·.watches .wouldDealDamage) then
    { amount := 0, prevented := true, applied := applied, cause := cause }
  else
  -- Unpreventable damage to a permanent with a shield counter still removes a
  -- shield counter via its replacement effect without preventing the damage (CR 122.1c).
  -- In a simultaneous combat-damage batch (CR 510.2 / 122.1c), a single shield
  -- counter removed earlier in the batch prevents all remaining preventable
  -- combat damage to that permanent without removing a second shield counter.
  let alreadyRemovedShield : Bool :=
    combat && recipientPerm?.any (fun o => g.shieldRemovedInCurrentCombatBatch o.id)
  let effSrc? : Option GameObject :=
    src?.orElse (fun _ => g.damageSourceObjFromSnapshot? srcEvent?)
      |>.orElse (fun _ => if srcEvent.id.isSome then g.damageSourceObjFromSnapshot? (some srcEvent) else none)
  let srcView? : Option ObjectView :=
    effSrc?.map fun src =>
      if src.isLkiSnapshot then .lki (g.snapshot src) else .live src
  let bf := g.battlefieldAndEmblems
  let (init, initApplied) :=
    if unpreventable then
      g.initUnpreventableDamageState n srcView? recipientPerm? recipientPlayer?
        combat alreadyRemovedShield bf applied cause
    else
      ({ amount := n, cause := cause }, applied)
  let res :=
    g.runReplacementLoop init
      (fun st curApplied _ =>
        g.collectDamageReplacements effSrc? srcView? recipientPerm? recipientPlayer?
          affected combat unpreventable alreadyRemovedShield bf st curApplied)
      (fun st chosen item =>
        (g.applyDamageReplacementItem effSrc? srcEvent affected unpreventable
          alreadyRemovedShield st chosen item, #[], false))
      (applied := initApplied) (maxSteps := 32)
  { res.state with applied := res.applied, choice? := res.choice? }

/-- Update or expire finite CR 615.7 prevention shields consumed by `replaceDamage`,
preserving exact event-sourced replay determinism (`Game.replayEvents g.events == g`). -/
def consumeFinitePreventions (g : Game) (consumed : Array (EffectId × Nat))
    (cause : Option EventCause := none) : Game :=
  consumed.foldl (fun g (eid, used) =>
    if used == 0 then g
    else
      match g.activeEffects.find? (fun (id, _) => id == eid) with
      | some (_, eff@(.prevention pspec dur)) =>
        let rem? : Option (Nat × PreventionKind) :=
          match pspec.kind with
          | .preventNextDamageToPermanent tid rem =>
            if rem > used then some (rem - used, .preventNextDamageToPermanent tid (rem - used))
            else none
          | .preventNextDamageToPlayer pid rem =>
            if rem > used then some (rem - used, .preventNextDamageToPlayer pid (rem - used))
            else none
          | _ => none
        let expCause := cause.getD (.gameRule .continuousEffect)
        let g := g.record (GameEvent.effectExpired g.turnNumber eid (some eff) (cause := expCause))
        match rem? with
        | some (_, nextKind) =>
          let nextSpec : PreventionSpec := {
            pspec with
            id := { pspec.id with effectId := none }
            kind := nextKind
          }
          g.createEffect (.prevention nextSpec dur) (cause := cause)
        | none => g
      | _ => g) g

/-- Update or expire finite damage-redirection shields consumed by `replaceDamage` (Carom).
When `deferEventRedirects = true` (during a simultaneous combat-damage batch, CR 510.2),
one-shot per-event `.redirectDamageFromSource` effects are left active until
`consumeUsedCombatEventRedirectsSince` expires them once the whole combat-damage step finishes. -/
def consumeFiniteRedirects (g : Game) (consumed : Array (EffectId × Nat))
    (cause : Option EventCause := none) (deferEventRedirects : Bool := false) : Game :=
  consumed.foldl (fun g (eid, used) =>
    if used == 0 then g
    else
      match g.activeEffects.find? (fun (id, _) => id == eid) with
      | some (_, eff@(.replacement rspec dur)) =>
        let skip :=
          deferEventRedirects &&
            match rspec.kind with
            | .redirectDamageFromSource _ _ _ _ => true
            | _ => false
        if skip then g
        else
          let nextKind? : Option ReplacementKind :=
            match rspec.kind with
            | .redirectDamageToPermanent fromRec toId ctrl fromId? (some rem) =>
              if rem > used then some (.redirectDamageToPermanent fromRec toId ctrl fromId? (some (rem - used)))
              else none
            | .redirectDamageFromSource _ _ _ _ => none
            | _ => none
          let expCause := cause.getD (.gameRule .continuousEffect)
          let g := g.record (GameEvent.effectExpired g.turnNumber eid (some eff) (cause := expCause))
          match nextKind? with
          | some nk =>
            let nextSpec : ReplacementSpec := {
              rspec with
              id := { rspec.id with effectId := none }
              kind := nk
            }
            g.createEffect (.replacement nextSpec dur) (cause := cause)
          | none => g
      | _ => g) g

/-- Expire every one-shot (`nextTimeOnly = true`) `.redirectDamageFromSource` effect that
applied to at least one event in `g.events[startIdx:]` (CR 510.2 / 614.9), called at the end
of a simultaneous combat-damage batch before any separate double-strike damage step begins. -/
def consumeUsedCombatEventRedirectsSince (g : Game) (startIdx : Nat)
    (cause : Option EventCause := none) : Game := Id.run do
  let mut toConsume : Array (EffectId × Nat) := #[]
  for (eid, eff) in g.activeEffects do
    match eff with
    | .replacement rspec _ =>
      match rspec.kind with
      | .redirectDamageFromSource _ _ _ true =>
        let used := (g.events.extract startIdx g.events.size).any fun ev =>
          ev.cause?.any (EventCause.containsReplacementEffectId eid)
        if used then
          toConsume := toConsume.push (eid, 1)
      | _ => pure ()
    | _ => pure ()
  return g.consumeFiniteRedirects toConsume (cause := cause)

/-- Record a `DamageEvent.prevented` when `amount > 0`, resolving its cause cleanly. -/
def recordDamagePrevented (g : Game) (srcEvent : EventObject)
    (recipient : DamageRecipient) (amount : Nat)
    (cause : Option EventCause) (fallbackCtrl : Option PlayerId) : Game :=
  if amount == 0 then g
  else
    let prevCause :=
      g.resolveOptionalCause cause (fallbackSrc := srcEvent.id) (fallbackCtrl := fallbackCtrl)
    g.record (GameEvent.damagePrevented g.turnNumber srcEvent recipient amount prevCause)

/-- Controller who gains life from lifelink on damage dealt by `(srcId?, srcEvent?)`
(CR 702.15b / 113.7a: live battlefield permanent or stack spell wins; otherwise LKI snapshot). -/
def lifelinkControllerOf (g : Game) (srcId? : Option ObjectId)
    (srcEvent? : Option EventObject) : Option PlayerId :=
  match srcId?.orElse (fun _ => srcEvent?.bind (·.id)) |>.bind g.findObject?
      |>.filter (fun o => o.isOnBattlefield || o.zone == .stack) with
  | some liveSrc =>
    if g.hasLifelink liveSrc then g.controllerOf liveSrc else none
  | none =>
    srcEvent?.bind fun src => if src.hasLifelink then src.controller else none

/-- Whether damage source `(src?, srcEvent)` currently has Infect (CR 702.90).
Checks both battlefield permanents and spells on the stack (CR 702.90e), as well
as non-battlefield/non-stack objects and LKI snapshots (CR 702.90d–e). -/
def damageSourceHasInfect (g : Game) (src? : Option GameObject) (srcEvent : EventObject) : Bool :=
  match src?.bind (fun s => (g.findObject? s.id).filter fun o => o.isOnBattlefield || o.zone == .stack) with
  | some liveSrc => g.hasInfect liveSrc
  | none => src?.any g.hasInfect || KeywordAbility.hasSimple srcEvent.keywords (.mechanic .infect)

/-- Whether any static ability on the battlefield makes all damage be dealt as though its
source had wither (`Everlasting Torment`, CR 702.80). -/
def allDamageAsWither (g : Game) : Bool :=
  g.battlefield.any fun o =>
    let ctrl := (g.controllerOf o).getD o.owner
    let env : EvalEnv := { controller := ctrl, sourceId := some o.id }
    (g.staticAbilities o).any fun ab =>
      ab.anyRule fun cond? rm =>
        match rm with
        | .game .allDamageDealtAsWither => cond?.all (EvalExpr.evalCondition g env)
        | _ => false

/-- Whether an active static ability on the battlefield or command zone makes all damage
dealt to `pid` be dealt as though its source had infect (CR 120.3b / 702.90, e.g.
*Phyrexian Unlife*). -/
def damageToPlayerAsInfect (g : Game) (pid : PlayerId) : Bool :=
  g.battlefieldAndEmblems.any fun o =>
    let ctrl := (g.controllerOf o).getD o.owner
    let env : EvalEnv := { controller := ctrl, sourceId := some o.id }
    (g.staticAbilities o).any fun ab =>
      ab.anyRule fun cond? rm =>
        match rm with
        | .player (.damageDealtAsInfect who) =>
          cond?.all (EvalExpr.evalCondition g env) &&
            EvalExpr.matchesPlayerFilter g env who pid
        | _ => false

/-- Variant of `damageToPlayerAsInfect` evaluated against `pid`'s life total at the start
of the current open batch (CR 510.2 / *Phyrexian Unlife* ruling 13838): simultaneous
combat damage packets that reduce `pid` from positive life to `≤ 0` do not make later
packets in the same combat damage step count as infect. -/
def damageToPlayerAsInfectPreBatch (g : Game) (pid : PlayerId) : Bool :=
  match g.currentBatch with
  | none => g.damageToPlayerAsInfect pid
  | some (bid, _) =>
    let startIdx := g.openBatch.startIdx?.getD 0
    let delta : Int := Id.run do
      let mut tot : Int := 0
      for i in [startIdx : g.events.size] do
        if let some ev := g.events[i]? then
          if ev.batch == some bid then
            match ev.change with
            | .rules (.life (.gained q amt)) =>
              if q == pid || g.areTeammates q pid then
                tot := tot + (amt : Int)
            | .rules (.life (.lost q amt _ _)) =>
              if q == pid || g.areTeammates q pid then
                tot := tot - (amt : Int)
            | _ => pure ()
      return tot
    if delta == 0 then g.damageToPlayerAsInfect pid
    else
      let gPre : Game := { g with
        players := g.players.map fun pl =>
          if pl.id == pid || g.areTeammates pl.id pid then { pl with life := pl.life - delta }
          else pl }
      gPre.damageToPlayerAsInfect pid

/-- Whether damage source `(src?, srcEvent)` currently has Wither (CR 702.80).
Checks both battlefield permanents and spells on the stack (e.g. Spinerock Tyrant),
as well as global static wither effects (`Everlasting Torment`). -/
def damageSourceHasWither (g : Game) (src? : Option GameObject) (srcEvent : EventObject) : Bool :=
  g.allDamageAsWither ||
    match src?.bind (fun s => (g.findObject? s.id).filter fun o => o.isOnBattlefield || o.zone == .stack) with
    | some liveSrc => g.hasWither liveSrc
    | none => src?.any g.hasWither || KeywordAbility.hasSimple srcEvent.keywords (.mechanic .wither)

/-- Compute the CR 120.10 excess damage contributed by a positive damage packet of `amt`
(with `deathtouch` or `srcEvent.hasDeathtouch`) to permanent `o`, accounting for any
simultaneous damage already recorded to `o.id` in the current open batch (CR 120.10 /
CR 510.2 / CR 702.2c):
- For each applicable type (creature, planeswalker, battle), excess is the amount greater
  than that type's lethal threshold (creature: 0 if already dealt deathtouch damage since
  the last SBA check prior to this simultaneous batch, else `min rem 1` if any simultaneous
  positive source has deathtouch, else `rem`; planeswalker: pre-batch loyalty counters;
  battle: pre-batch defense counters).
- If a permanent is more than one of creature, planeswalker, and battle, CR 120.10 excess
  is the greatest of the per-type excesses.
- Across simultaneous packets in the same batch, returns `combinedExcess - prevBatchExcess`
  so the sum of `DamagePacket.excess` across the batch equals the exact combined CR 120.10
  excess regardless of source application order. -/
def computeDamageExcess (g : Game) (o : GameObject) (srcEvent : EventObject)
    (amt : Nat) (deathtouch : Bool := false) : Nat :=
  let hasDt := deathtouch || srcEvent.hasDeathtouch
  match g.currentBatch with
  | some (bid, _) =>
    let startIdx := g.openBatch.startIdx?.getD 0
    let (prevAmt, prevDt, prevExcess, firstEo?, clearedInBatch, markedAfterClear) :
        Nat × Bool × Nat × Option EventObject × Bool × Nat := Id.run do
      let mut pAmt : Nat := 0
      let mut pDt : Bool := false
      let mut pEx : Nat := 0
      let mut fEo? : Option EventObject := none
      let mut cleared : Bool := false
      let mut marked : Nat := 0
      for i in [startIdx : g.events.size] do
        if let some ev := g.events[i]? then
          if ev.batch == some bid then
            match ev.change with
            | .rules (.damage (.dealt pkts)) =>
              for pkt in pkts do
                if pkt.amount > 0 then
                  match pkt.recipient with
                  | .permanent eo | .battle eo =>
                    if eo.id == some o.id then
                      pAmt := pAmt + pkt.amount
                      if pkt.source.hasDeathtouch then pDt := true
                      pEx := pEx + pkt.excess
                      if fEo?.isNone then fEo? := some eo
                  | .player _ => pure ()
            | .rules (.damage (.marked oid m)) =>
              if oid == o.id then marked := marked + m
            | .rules (.damage (.markedCleared oids)) =>
              if oids.contains o.id then
                cleared := true
                marked := 0
            | .rules (.damage (.markedRemoved oid m)) =>
              if oid == o.id then marked := marked - m
            | _ => pure ()
      return (pAmt, pDt, pEx, fEo?, cleared, marked)
    if prevAmt == 0 then
      let isC := g.isCreature o
      let isPw := g.isPlaneswalker o
      let isBat := g.isBattle o
      let creatureExcess :=
        if isC then
          let creatureLethal :=
            if g.deathtouchDealtSinceLastSbaBeforeBatch o.id bid then 0
            else
              let rem := (g.lethalDamageStat o - o.status.damage).toNat
              if hasDt then Nat.min rem 1 else rem
          amt - creatureLethal
        else 0
      let pwExcess := if isPw then amt - o.status.loyaltyCounters else 0
      let battleExcess := if isBat then amt - o.status.counterCount .defense else 0
      Nat.max creatureExcess (Nat.max pwExcess battleExcess)
    else
      let totalAmt := prevAmt + amt
      let anyDt := prevDt || hasDt
      let isC := firstEo?.map (fun eo => eo.types.contains .creature) |>.getD (g.isCreature o)
      let isPw := firstEo?.map (fun eo => eo.types.contains .planeswalker) |>.getD (g.isPlaneswalker o)
      let isBat := firstEo?.map (fun eo => eo.types.contains .battle) |>.getD (g.isBattle o)
      let tough0 : Int :=
        if g.usesPowerForLethalDamage o then
          (firstEo?.bind (·.power)).getD (g.power o)
        else
          (firstEo?.bind (·.toughness)).getD (g.toughness o)
      let dmg0 : Int :=
        if clearedInBatch then 0
        else
          (g.openBatch.objects.find? (·.id == o.id)).map (·.status.damage)
            |>.getD (o.status.damage - Int.ofNat markedAfterClear)
      let loyalty0 : Nat := firstEo?.map (fun eo => eo.counters.count .loyalty) |>.getD o.status.loyaltyCounters
      let defense0 : Nat := firstEo?.map (fun eo => eo.counters.count .defense) |>.getD (o.status.counterCount .defense)
      let creatureExcess :=
        if isC then
          let creatureLethal :=
            if g.deathtouchDealtSinceLastSbaBeforeBatch o.id bid then 0
            else
              let rem := (tough0 - dmg0).toNat
              if anyDt then Nat.min rem 1 else rem
          totalAmt - creatureLethal
        else 0
      let pwExcess := if isPw then totalAmt - loyalty0 else 0
      let battleExcess := if isBat then totalAmt - defense0 else 0
      Nat.max creatureExcess (Nat.max pwExcess battleExcess) - prevExcess
  | none =>
    let isC := g.isCreature o
    let isPw := g.isPlaneswalker o
    let isBat := g.isBattle o
    let creatureExcess :=
      if isC then
        let creatureLethal :=
          if g.deathtouchDealtSinceLastSba o.id then 0
          else
            let rem := (g.lethalDamageStat o - o.status.damage).toNat
            if hasDt then Nat.min rem 1 else rem
        amt - creatureLethal
      else 0
    let pwExcess := if isPw then amt - o.status.loyaltyCounters else 0
    let battleExcess := if isBat then amt - o.status.counterCount .defense else 0
    Nat.max creatureExcess (Nat.max pwExcess battleExcess)

/-- Whether an active `StaticReplacementSpec.keepOneLoyaltyOnFatalDamage` replacement
(e.g., *Deification*) protects planeswalker `cur` from losing its last loyalty counter
to fatal damage. -/
def keepOneLoyaltyOnFatalDamage (g : Game) (cur : GameObject) : Bool :=
  g.battlefieldAndEmblems.any fun src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    let srcEnv : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
    (g.staticAbilities src).any fun ab =>
      ab.anyReplacement fun cond? sp =>
        match sp with
        | .keepOneLoyaltyOnFatalDamage scope =>
          cond?.all (EvalExpr.evalCondition g srcEnv) &&
            EvalExpr.evalObjectPred g srcEnv (.live cur) scope.pred
        | _ => false

/-- CR 701.69a / 614.1a: True when an active `StaticReplacementSpec.healOtherDamageWhenDealt`
static replacement on any phased-in battlefield permanent or command-zone emblem applies to `o`
(e.g., *Wolverine, Fierce Fighter*). -/
def hasHealOtherDamageWhenDealt (g : Game) (o : GameObject) : Bool :=
  g.battlefieldAndEmblems.any fun src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    let srcEnv : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
    (g.staticAbilities src).any fun ab =>
      ab.anyReplacement fun cond? sp =>
        match sp with
        | .healOtherDamageWhenDealt subj =>
          g.ruleScopeMatches src srcCtrl o none subj &&
            cond?.all (EvalExpr.evalCondition g srcEnv)
        | _ => false

/-- True when `id` has already been dealt positive damage inside the currently open
simultaneous event batch (CR 120.4b / 510.2 / 701.69a). Used so simultaneous damage
sources in the same batch do not heal one another's damage via `healOtherDamageWhenDealt`. -/
def dealtDamageToInCurrentBatch (g : Game) (id : ObjectId) : Bool :=
  match g.currentBatch with
  | none => false
  | some (bid, _) =>
    let startIdx := g.openBatch.startIdx?.getD 0
    (g.events.extract startIdx g.events.size).any fun ev =>
      ev.batch == some bid &&
        match ev.change with
        | .rules (.damage (.dealt pkts)) =>
          pkts.any fun pkt =>
            pkt.amount > 0 &&
              match pkt.recipient with
              | .permanent eo | .battle eo => eo.id == some id
              | .player _ => false
        | _ => false

/-- Mark `amt` damage on permanent `o` (CR 108.4a / 120.3c–e,h / 701.69a / 702.80a / 702.90c):
clear prior marked damage if `o` has an active `healOtherDamageWhenDealt` replacement and has not
already been dealt damage in the current simultaneous batch, record `.dealt`, put `-1 / -1`
counters (if wither/infect, attributed to the source's controller or owner when controllerless
per CR 108.4a) or mark creature damage, remove planeswalker loyalty / battle defense counters,
and emit `msg`. -/
def applyMarkedDamage (g : Game) (o : GameObject) (srcEvent : EventObject)
    (amt : Nat) (combat : Bool) (dmgCause : EventCause) (msg : String)
    (infect : Bool := false) (deathtouch : Bool := false) : Game :=
  let g :=
    if amt > 0 then
      let g :=
        if o.status.damage > 0 && !g.dealtDamageToInCurrentBatch o.id &&
            g.hasHealOtherDamageWhenDealt o then
          let healCause := g.healDamageCause o dmgCause true
          g.record (GameEvent.damageMarkedCleared g.turnNumber #[o.id] (cause := healCause))
        else g
      let o := (g.findObject? o.id).getD o
      let excess := g.computeDamageExcess o srcEvent amt deathtouch
      let happened := GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause) (excess := excess)
      let g := g.record happened
      let g :=
        if g.isCreature o then
          if infect then
            let counterPutter? :=
              srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
            g.recordPutCounters o.id .minusOneMinusOne amt (byPlayer := counterPutter?)
              (cause := some dmgCause)
          else
            g.record (GameEvent.damageMarked g.turnNumber o.id amt (cause := dmgCause))
        else g
      match g.findObject? o.id with
      | some cur =>
        let g :=
          if cur.isOnBattlefield && g.isPlaneswalker cur then
            let curLoyalty := cur.status.counterCount .loyalty
            let keepOne : Bool := curLoyalty > 0 && amt ≥ curLoyalty && g.keepOneLoyaltyOnFatalDamage cur
            let lose := if keepOne then curLoyalty - 1 else min amt curLoyalty
            if lose > 0 then
              g.recordRemoveCounters cur.id .loyalty lose (noActor := true) (cause := some dmgCause)
            else g
          else g
        match g.findObject? o.id with
        | some curB =>
          if curB.isOnBattlefield && g.isBattle curB then
            let lose := min amt (curB.status.counterCount .defense)
            if lose > 0 then
              g.recordRemoveCounters curB.id .defense lose (noActor := true) (cause := some dmgCause)
            else g
          else g
        | none => g
      | none => g
    else g
  if amt > 0 && !msg.isEmpty then g.logMsg msg else g

/-- Total damage dealt in `g.events[startIdx : g.events.size]` matching `combat` (and optionally
source `srcId?`), used to aggregate lifelink across synchronous partial redirects (CR 702.15b). -/
def dealtDamageAmountSince (g : Game) (startIdx : Nat) (combat : Bool)
    (srcId? : Option ObjectId := none) : Nat := Id.run do
  let mut total : Nat := 0
  for i in [startIdx : g.events.size] do
    if let some ev := g.events[i]? then
      if let .rules (.damage (.dealt pkts)) := ev.change then
        for pkt in pkts do
          if pkt.combat == combat && pkt.amount > 0 &&
              srcId?.all (fun sid => pkt.source.id == some sid) then
            total := total + pkt.amount
  return total

/-- Increase `p`'s life total (CR 119.3), running the CR 616.1 replacement loop
for any active `.modifyLifeGain` replacement effects. Gaining 0 life does
nothing (CR 119.9). -/
def gainLife (g : Game) (p : PlayerId) (n : Nat)
    (cause : Option EventCause := none) : Game :=
  if g.sbaPaused then
    g.chainWork (.gainLife p n cause)
  else if !g.stillInGame p then g
  else
  let propCause := g.resolveOptionalCause cause (fallbackCtrl := some p)
  let proposed := GameEvent.life g.turnNumber p n true (cause := propCause)
  if n == 0 || !proposed.watches .wouldGainLife then g
  else if g.playerLifeTotalCantChange p then
    g.logMsg s!"{g.playerName p}'s life total can't change"
  else if g.playerCantGainLife p then
    g.logMsg s!"{g.playerName p} can't gain life"
  else
  match g.findPlayer? p with
  | none => g
  | some pl =>
      let loop :=
        g.runReplacementLoopPure (α := Nat × Option EventCause) (β := Nat × Nat)
          (init := (n, cause))
          (maxSteps := 32)
          (collectCandidates := fun (curN, _) =>
            if curN == 0 then #[]
            else Id.run do
              let mut specs : Array (ReplacementCandidate × (Nat × Nat)) := #[]
              for o in g.battlefield do
                let srcCtrl := (g.controllerOf o).getD o.owner
                if g.stillInGame srcCtrl then
                  let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
                  for ab in g.staticAbilities o do
                    match ab with
                    | .replacement cond? rspec =>
                      if cond?.all (EvalExpr.evalCondition g env) then
                        for sp in rspec.flatten do
                          match sp with
                          | .modifyLifeGain who add mult =>
                            if EvalExpr.matchesPlayerFilter g env who p then
                              let rid : ReplacementId :=
                                { kind := if mult > 1 then .multiplyLifeGain else .addLifeGain
                                  object := some o.id }
                              let spec : ReplacementSpec :=
                                { id := rid
                                  source := some o.id
                                  controller := some srcCtrl
                                  affectedPlayer := p
                                  kind := .modifyLifeGain p add mult }
                              specs := specs.push
                                ((ReplacementOrPrevention.replacement spec).toCandidate, (add, mult))
                          | _ => pure ()
                    | _ => pure ()
              for (_, eff) in g.activeEffects do
                match eff with
                | .replacement spec d =>
                  if g.durationActive d then
                    match spec.kind with
                    | .modifyLifeGain who add mult =>
                      if who == p then
                        specs := specs.push
                          ((ReplacementOrPrevention.replacement { spec with affectedPlayer := p }).toCandidate,
                           (add, mult))
                    | _ => pure ()
                | _ => pure ()
              return specs)
          (applyChosen := fun (curN, curCause) chosen (add, mult) =>
            (curN * mult + add, g.wrapReplacedCause chosen.id curCause (some p)))
      let (finalN, cause') := loop.state
      match loop.choice? with
      | some (chooser, choices) =>
        g.promptChooseReplacement chooser choices (.gainLife p n cause)
      | none =>
        let g := g.consumeReplacementOrder loop.applied
        -- Enforce `maxLifeTotal` (MB2 *You Compleat Me*): life total can't exceed active cap.
        let maxLifeCap? : Option Int := Id.run do
          let mut cap? : Option Int := none
          for (_, eff) in g.activeEffects do
            if let .playerRule q (.maxLifeTotal lim) d := eff then
              if q == p && g.durationActive d then
                let c := Int.ofNat lim
                cap? := some (match cap? with | some prev => min prev c | none => c)
          for o in g.battlefieldAndEmblems do
            let srcCtrl := (g.controllerOf o).getD o.owner
            if g.stillInGame srcCtrl then
              let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
              for ab in g.staticAbilities o do
                if ab.anyRule (fun cond? r =>
                    match r with
                    | .player (.maxLifeTotal who _) =>
                      cond?.all (EvalExpr.evalCondition g env) && EvalExpr.matchesPlayerFilter g env who p
                    | _ => false) then
                  for r in (match ab with | .ruleModifying _ rl => rl.flatten | _ => #[]) do
                    if let .player (.maxLifeTotal who lim) := r then
                      if EvalExpr.matchesPlayerFilter g env who p then
                        let c := Int.ofNat lim
                        cap? := some (match cap? with | some prev => min prev c | none => c)
          return cap?
        let effN : Nat :=
          match maxLifeCap? with
          | none => finalN
          | some cap =>
            if pl.life ≥ cap then 0
            else min finalN (cap - pl.life).toNat
        if effN == 0 then g
        else
          let before := pl.life
          let finalCause := g.resolveOptionalCause cause' (fallbackCtrl := some p)
          let happened := GameEvent.life g.turnNumber p effN true (cause := finalCause)
          (g.record happened).logMsg
            s!"{pl.name} gains {effN} life ({before + (effN : Int)} life)"

/-- Apply `removeCounterCounts` side effects from damage prevention (e.g. Bloatfly Swarm):
removes the counters immediately, then gives players any `giveEachKind?` counters with full
CR 614.1a / 616.1 replacement ordering via `givePlayerCountersEntries` (preserving already
removed counters when resuming after a replacement prompt). -/
private def applyRemoveCounterCounts (g : Game) (targetId : ObjectId)
    (removeCounterCounts : Array (CounterKind × Nat × Option CounterKind))
    (cause : Option EventCause) : Game :=
  removeCounterCounts.foldl (fun g (k, cnt, giveEachKind?) =>
    match g.findObject? targetId with
    | some cur =>
      if cur.isOnBattlefield && cur.status.counters.count k > 0 && cnt > 0 then
        let actualRem := min cnt (cur.status.counters.count k)
        let ctrl := g.controllerOf cur
        let g := g.recordRemoveCounters targetId k actualRem (byPlayer := ctrl) (noActor := ctrl.isNone) (cause := cause)
        match giveEachKind? with
        | some pk =>
          let effCause := g.resolveOptionalCause cause (fallbackSrc := some targetId) (fallbackCtrl := ctrl)
          let entries := g.apnapPlayers.map fun pid => (pid, pk, actualRem, ctrl)
          g.givePlayerCountersEntries entries effCause
        | none => g
      else g
    | none => g) g

/-- Synchronously apply partial damage redirects (`splitRedirectSpecs`, e.g. Carom)
within the active damage batch so redirected damage shares the same batch, triggers
combat-damage accounting, and contributes to lifelink (CR 614.5 / 614.9 / 702.15). -/
private def applySplitRedirectsAux : Nat → Game → Array (ObjectId × Nat) →
    Bool → Bool → Bool → Option EventObject → Option GameObject →
    Option EventCause → Array ReplacementId → Game
  | 0, g, _, _, _, _, _, _, _, _ => g
  | fuel + 1, g, specs, deathtouch, combat, unpreventable, srcSnap, src?, cause, parentApplied =>
    specs.foldl (fun g (toId, redirAmt) =>
      if redirAmt == 0 then g
      else if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
        g.chainWork (.markDamageOn toId redirAmt "" deathtouch srcSnap combat unpreventable cause false parentApplied)
      else
        match (g.findObject? toId).filter (·.isOnBattlefield) with
        | none => g
        | some toObj =>
          let unprev := unpreventable || g.damageCantBePrevented combat src? srcSnap
          let amtInt : Int := Int.ofNat redirAmt
          let rep2 :=
            g.replaceDamage amtInt (src? := src?) (srcEvent? := srcSnap)
              (recipientPerm? := some toObj) (combat := combat)
              (unpreventable := unprev) (applied := parentApplied) (cause := cause)
          match rep2.choice? with
          | some (chooser, choices) =>
            g.promptChooseReplacement chooser choices
              (.markDamageOn toId redirAmt "" deathtouch srcSnap combat unprev cause false parentApplied)
          | none =>
            let g := g.consumeReplacementOrder rep2.applied
            let g := g.consumeFinitePreventions rep2.consumedPreventions (cause := rep2.cause)
            let g := g.consumeFiniteRedirects rep2.consumedRedirects (cause := rep2.cause)
            let finalObj :=
              match rep2.redirectedTo?.bind g.findObject? |>.filter (·.isOnBattlefield) with
              | some rObj => rObj
              | none => toObj
            let srcEvent : EventObject :=
              let base := srcSnap.getD default
              { base with keywords := if deathtouch then KeywordAbility.add base.keywords Keyword.deathtouch else base.keywords }
            let srcHasInfect := g.damageSourceHasInfect src? srcEvent || g.damageSourceHasWither src? srcEvent
            let g :=
              if !unprev && rep2.prevented && !rep2.shieldRemoved then
                let fallbackCtrl := (src?.bind g.controllerOf).orElse (fun _ => g.controllerOf finalObj)
                let g := g.recordDamagePrevented srcEvent (.permanent (g.snapshot finalObj)) rep2.preventedAmount rep2.cause fallbackCtrl
                let g := rep2.putCounters.foldl (fun g (k, cnt) =>
                  if cnt > 0 then g.recordPutCounters finalObj.id k cnt (byPlayer := g.controllerOf finalObj) (cause := rep2.cause)
                  else g) g
                let g := rep2.removeCounters.foldl (fun g k =>
                  if (g.findObject? finalObj.id).any (fun cur => cur.isOnBattlefield && cur.status.counters.count k > 0) then
                    let ctrl := g.controllerOf finalObj
                    g.recordRemoveCounters finalObj.id k 1 (byPlayer := ctrl) (noActor := ctrl.isNone) (cause := rep2.cause)
                  else g) g
                let g := applyRemoveCounterCounts g finalObj.id rep2.removeCounterCounts rep2.cause
                let g := rep2.putCountersOnSource.foldl (fun g (sid, k, cnt) =>
                  if cnt > 0 && (g.findObject? sid).any (·.isOnBattlefield) then
                    g.recordPutCounters sid k cnt (byPlayer := sid |> g.findObject? |>.bind g.controllerOf) (cause := rep2.cause)
                  else g) g
                let g := rep2.dealBackSpecs.foldl (fun g (backSrcId?, backCtrl?, backAmt, controllerOnly) =>
                  if backAmt == 0 then g
                  else
                    let backObj? := backSrcId?.bind g.damageSourceById?
                    let backSnap? := backSrcId?.bind g.damageSourceEventById?
                    let backName := (backObj?.map g.name).orElse (fun _ => backSnap?.map (·.name)) |>.getD "The source"
                    let backCause := EventCause.oneShotEffect none backSrcId? backCtrl?
                    let srcIsCreature := !controllerOnly && (src?.any g.isCreature || srcEvent.types.contains .creature)
                    if srcIsCreature then
                      match src?.bind (fun s => (g.findObject? s.id).filter (·.isOnBattlefield)) with
                      | some liveCreature =>
                        g.chainWork (.dealDamageFrom backName backSnap? liveCreature.id backAmt false (some backCause) false)
                      | none => g
                    else
                      match (src?.bind g.controllerOf).orElse (fun _ => srcEvent.controller) with
                      | some sc =>
                        if g.stillInGame sc then
                          g.chainWork (.dealDamageToPlayer sc backAmt backSnap? false (some backCause) false #[(backSrcId?, sc)])
                        else g
                      | none => g) g
                let g := rep2.gainLifeSpecs.foldl (fun g (glCtrl, glAmt, glSrcId?) =>
                  if glAmt > 0 && g.stillInGame glCtrl then
                    g.gainLife glCtrl glAmt (cause := some (.oneShotEffect none glSrcId? (some glCtrl)))
                  else g) g
                g.logMsg s!"Damage that would be dealt to {g.name finalObj} is prevented"
              else
                let g := rep2.putCounters.foldl (fun g (k, cnt) =>
                  if cnt > 0 && (g.findObject? finalObj.id).any (·.isOnBattlefield) then
                    g.recordPutCounters finalObj.id k cnt (byPlayer := g.controllerOf finalObj) (cause := rep2.cause)
                  else g) g
                let g := rep2.putCountersOnSource.foldl (fun g (sid, k, cnt) =>
                  if cnt > 0 && (g.findObject? sid).any (·.isOnBattlefield) then
                    g.recordPutCounters sid k cnt (byPlayer := sid |> g.findObject? |>.bind g.controllerOf) (cause := rep2.cause)
                  else g) g
                let dmgCause :=
                  g.resolveOptionalCause rep2.cause (fallbackSrc := srcEvent.id) (fallbackCtrl := src?.bind g.controllerOf)
                let finalObj := (g.findObject? finalObj.id).getD finalObj
                let g := rep2.removeCounters.foldl (fun g k =>
                  if (g.findObject? finalObj.id).any (fun cur => cur.isOnBattlefield && cur.status.counters.count k > 0) then
                    let ctrl := g.controllerOf finalObj
                    g.recordRemoveCounters finalObj.id k 1 (byPlayer := ctrl) (noActor := ctrl.isNone) (cause := rep2.cause)
                  else g) g
                let g := applyRemoveCounterCounts g finalObj.id rep2.removeCounterCounts rep2.cause
                let finalObj := (g.findObject? finalObj.id).getD finalObj
                let ctrl := g.controllerOf finalObj
                let shieldCause := g.resolveOptionalCause rep2.shieldRemoveCause (fallbackCtrl := ctrl)
                if rep2.shieldRemoved && !unprev then
                  let g := g.recordDamagePrevented srcEvent (.permanent (g.snapshot finalObj)) rep2.preventedAmount (some shieldCause) ctrl
                  let g := g.recordRemoveCounters finalObj.id .shield 1 (byPlayer := ctrl) (noActor := ctrl.isNone)
                    (cause := some shieldCause)
                  g.logMsg s!"A shield counter is removed from {g.name finalObj} instead of damage"
                else if rep2.shieldRemoved && unprev then
                  let g := g.recordRemoveCounters finalObj.id .shield 1 (byPlayer := ctrl) (noActor := ctrl.isNone)
                    (cause := some shieldCause)
                  let g := g.logMsg s!"A shield counter is removed from {g.name finalObj} (unpreventable damage)"
                  let amt := rep2.amount.toNat
                  if g.sbaPaused then
                    if amt > 0 then
                      g.chainWork (.markDamageOn finalObj.id amt "" deathtouch srcSnap combat unprev (some dmgCause) true)
                    else g
                  else
                    match (g.findObject? finalObj.id).filter (·.isOnBattlefield) with
                    | some marked =>
                      g.applyMarkedDamage marked srcEvent amt combat dmgCause
                        (if amt > 0 then s!"{g.name marked} is dealt {amt} damage (redirected)" else "")
                        (infect := srcHasInfect) (deathtouch := deathtouch)
                    | none => g
                else
                  let g :=
                    if !unprev && rep2.preventedAmount > 0 then
                      let fallbackCtrl := (src?.bind g.controllerOf).orElse (fun _ => g.controllerOf finalObj)
                      g.recordDamagePrevented srcEvent (.permanent (g.snapshot finalObj)) rep2.preventedAmount rep2.cause fallbackCtrl
                    else g
                  let amt := if rep2.amount > 0 then rep2.amount.toNat else 0
                  g.applyMarkedDamage finalObj srcEvent amt combat dmgCause
                    (if amt > 0 then s!"{g.name finalObj} is dealt {amt} damage (redirected)" else "")
                    (infect := srcHasInfect) (deathtouch := deathtouch)
            if rep2.splitRedirectSpecs.isEmpty then g
            else
              applySplitRedirectsAux fuel g rep2.splitRedirectSpecs
                deathtouch combat unprev srcSnap src? rep2.cause rep2.applied) g

/-- Synchronously apply partial damage redirects (`splitRedirectSpecs`) inside the active
damage batch (CR 614.5 / 614.9 / 702.15). -/
def applySplitRedirects (g : Game) (specs : Array (ObjectId × Nat))
    (deathtouch combat unpreventable : Bool)
    (srcSnap : Option EventObject) (src? : Option GameObject)
    (cause : Option EventCause) (parentApplied : Array ReplacementId := #[]) : Game :=
  applySplitRedirectsAux 8 g specs deathtouch combat unpreventable srcSnap src? cause parentApplied

/-- Apply any active `.modifyLifeLoss` replacement effects (e.g. Selenia's Curse:
"If enchanted player would lose life, they lose twice that much life instead",
CR 119.3 / 614.1a / 616.1) to a proposed loss of `n` life by `p`. Does NOT modify
damage dealt (so lifelink still gains only the damage dealt). -/
def replaceLifeLossAmount (g : Game) (p : PlayerId) (n : Nat)
    (cause : EventCause) : Nat × EventCause :=
  if n == 0 then (0, cause)
  else Id.run do
    let mut curN := n
    let mut curCause := cause
    for o in g.battlefield do
      let srcCtrl := (g.controllerOf o).getD o.owner
      if g.stillInGame srcCtrl then
        let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
        for ab in g.staticAbilities o do
          match ab with
          | .replacement cond? rspec =>
            if cond?.all (EvalExpr.evalCondition g env) then
              for sp in rspec.flatten do
                match sp with
                | .modifyLifeLoss who add mult =>
                  if EvalExpr.matchesPlayerFilter g env who p then
                    let rid : ReplacementId := { kind := .modifyLifeLoss, object := some o.id }
                    curN := curN * mult + add
                    curCause := g.wrapReplacedCause rid (some curCause) (some p) |>.getD curCause
                | _ => pure ()
          | _ => pure ()
    for (_, eff) in g.activeEffects do
      match eff with
      | .replacement spec d =>
        if g.durationActive d then
          match spec.kind with
          | .modifyLifeLoss who add mult =>
            if who == p then
              curN := curN * mult + add
              curCause := g.wrapReplacedCause spec.id (some curCause) (some p) |>.getD curCause
          | _ => pure ()
      | _ => pure ()
    return (curN, curCause)

/-- Clamp damage-induced life loss for `pid` under CR 120.4c / 614.1a (e.g.
Angel's Grace / Worship: "damage that would reduce your life total to less than 1
reduces it to 1 instead"), evaluated against the whole damage event's net life
change starting from `preLife` (including any simultaneous lifelink life gain
already applied to `pid`, CR 120.4c). Applies only when `preLife ≥ 1` and the
post-event life total `curLife - lossAmt` would be `< 1`; if `preLife < 1` or
simultaneous lifelink keeps life at `≥ 1`, `lossAmt` is unchanged. -/
def clampDamageLifeLossWithBase (g : Game) (preLife : Int) (pid : PlayerId) (lossAmt : Nat) : Nat :=
  if !g.damageReducesLifeToAtLeastOne pid then lossAmt
  else
    match g.findPlayer? pid with
    | some pl =>
      if preLife ≥ 1 && pl.life - (lossAmt : Int) < 1 then (pl.life - 1).toNat
      else lossAmt
    | none => lossAmt

/-- Convenience wrapper for `clampDamageLifeLossWithBase` when no simultaneous
lifelink life gain occurred for `pid` in this damage event. -/
def clampDamageLifeLoss (g : Game) (pid : PlayerId) (lossAmt : Nat) : Nat :=
  match g.findPlayer? pid with
  | some pl => g.clampDamageLifeLossWithBase pl.life pid lossAmt
  | none => lossAmt

/-- Execute Sokrates-style draw-half follow-up specs collected during damage replacement
(CR 615.12 / 616.1: runs even when damage cannot be prevented or is subsequently redirected). -/
def applyDrawHalfSpecs (g : Game)
    (specs : Array (PlayerId × PlayerId × Nat × Option ObjectId)) : Game :=
  specs.foldl (fun g (srcCtrl, dmgPlayer, halfAmt, drawSrcId?) =>
    if halfAmt == 0 then g
    else
      let drawCause := EventCause.oneShotEffect none drawSrcId? (some srcCtrl)
      let g := if g.stillInGame srcCtrl then g.draw srcCtrl halfAmt (cause := some drawCause) else g
      if dmgPlayer != srcCtrl && g.stillInGame dmgPlayer then
        g.draw dmgPlayer halfAmt (cause := some drawCause)
      else g) g

theorem applyDrawHalfSpecs_empty (g : Game) : g.applyDrawHalfSpecs #[] = g := rfl

/-- Shared player-damage execution once damage replacements (`rep`) have already been
resolved and consumed. Used by both `dealDamageToPlayer` and permanent-to-player damage
redirection in `markDamageOn` so life-loss replacements, life-floor clamping, poison-counter
replacements, prevention side effects, and split redirects are never bypassed. -/
@[noinline] def applyResolvedDamageToPlayer (g : Game) (pid : PlayerId)
    (rep : DamageReplacementResult) (preventable : Bool)
    (source : Option GameObject) (srcSnap : Option EventObject)
    (cause : Option EventCause) (suppressLifelink : Bool)
    (reflectedFrom : Array (Option ObjectId × PlayerId) := #[])
    (combat : Bool := false) : Game :=
  if !g.stillInGame pid then g
  else
  match g.findPlayer? pid with
  | none => g
  | some pl =>
  let resolveSrcEvent (g : Game) : EventObject :=
    ((srcSnap.map g.refreshOrKeepDamageSnapshot)
      |>.orElse (fun _ => source.map g.snapshotDamageSource)
      |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
  let recordPlayerPrevented (g : Game) : Game :=
    let srcEvent := resolveSrcEvent g
    let fallbackCtrl :=
      (source.bind (fun src =>
        if (g.findLiveSourceObject? src.id).isSome then g.controllerOf src else srcEvent.controller)).orElse
        (fun _ => srcEvent.controller.orElse (fun _ => some pid))
    g.recordDamagePrevented srcEvent (.player pid) rep.preventedAmount rep.cause fallbackCtrl
  let applyNineLivesCounters (g : Game) : Game :=
    rep.putCountersOnSource.foldl (fun g (sid, k, cnt) =>
      if cnt > 0 && (g.findObject? sid).any (·.isOnBattlefield) then
        let sCtrl := (g.findObject? sid).bind g.controllerOf
        g.recordPutCounters sid k cnt (byPlayer := sCtrl) (cause := rep.cause)
      else g) g
  let g := applyNineLivesCounters g
  let g := rep.millEachOpponentSpecs.foldl (fun g (millCtrl, millAmt, millSrcId?) =>
    if millAmt > 0 && g.stillInGame millCtrl then
      let opps := g.playersInOrderFrom g.activePlayer (fun pl => g.isLivingOpponentOf millCtrl pl.id)
      if opps.isEmpty then g
      else
        let millCause := EventCause.oneShotEffect none millSrcId? (some millCtrl)
        g.chainWork (.finishPostStep (.millOpponentsOnly opps millAmt (some millCause)))
    else g) g
  let g := g.applyDrawHalfSpecs rep.drawHalfSpecs
  let effSrc? : Option GameObject :=
    source.orElse (fun _ => g.damageSourceObjFromSnapshot? srcSnap)
  let applyDealBack (g : Game) : Game :=
    if rep.dealBackSpecs.isEmpty then g
    else
      let origEvent := resolveSrcEvent g
      let srcIsCreature : Bool :=
        effSrc?.any g.isCreature || origEvent.types.contains .creature
      rep.dealBackSpecs.foldl (fun g (backSrcId?, backCtrl?, backAmt, controllerOnly) =>
        if g.over || backAmt == 0 then g
        else
          let backObj? := backSrcId?.bind g.damageSourceById?
          let backSnap? := backSrcId?.bind g.damageSourceEventById?
          let backName := (backObj?.map g.name).orElse (fun _ => backSnap?.map (·.name)) |>.getD "The source"
          let backCause := EventCause.oneShotEffect none backSrcId? backCtrl?
          if !controllerOnly && srcIsCreature then
            match effSrc?.bind (fun s => (g.findObject? s.id).filter (·.isOnBattlefield)) with
            | some liveCreature =>
              g.chainWork (.dealDamageFrom backName backSnap? liveCreature.id backAmt false (some backCause) false)
            | none => g
          else
            let srcCtrl? :=
              (effSrc?.bind g.controllerOf).orElse (fun _ => origEvent.controller)
            match srcCtrl? with
            | some sc =>
              if g.stillInGame sc then
                let refKey := (backSrcId?, sc)
                if reflectedFrom.contains refKey then
                  let g := g.revealFaceDownAtGameEnd
                  (g.record (GameEvent.gameEnded g.turnNumber .draw (cause := some backCause))).logMsg
                    "The game is a draw (CR 104.4b)"
                else
                  g.chainWork (.dealDamageToPlayer sc backAmt backSnap? false (some backCause) false
                    (reflectedFrom.push refKey))
              else g
            | none => g) g
  let applyPostPrevent (g : Game) : Game :=
    let g := applyDealBack g
    let g := rep.createTokenSpecs.foldl (fun g (tokCtrl, tokCard, tokAmt, tokSrcId?) =>
      if tokAmt > 0 && g.stillInGame tokCtrl then
        let tokCause := EventCause.oneShotEffect none tokSrcId? (some tokCtrl)
        g.chainWork (.createToken tokCtrl tokCard false false none false #[] false (some tokCause) tokAmt none none)
      else g) g
    let g := rep.gainLifeSpecs.foldl (fun g (glCtrl, glAmt, glSrcId?) =>
      if glAmt > 0 && g.stillInGame glCtrl then
        g.gainLife glCtrl glAmt (cause := some (.oneShotEffect none glSrcId? (some glCtrl)))
      else g) g
    let g := g.queuePreventedDamageReflexive rep.reflexivePreventSpecs rep.cause
    if rep.splitRedirectSpecs.isEmpty then g
    else
      let defaultCause :=
        cause.orElse (fun _ =>
          let fbId := source.map (·.id) |>.orElse (fun _ => srcSnap.bind (·.id))
          let fbCtrl :=
            (source.bind (fun src =>
              match (g.findObject? src.id).filter (·.isOnBattlefield) with
              | some liveSrc => g.controllerOf liveSrc
              | none => srcSnap.bind (·.controller))).orElse (fun _ => srcSnap.bind (·.controller))
          g.currentResolvingContext?.map fun (ctxSrc, ctrl) =>
            .oneShotEffect none
              (ctxSrc.orElse (fun _ => fbId))
              (ctrl.orElse (fun _ => fbCtrl)))
      g.withBatch defaultCause fun g =>
      let evBefore := g.events.size
      let srcEvent := resolveSrcEvent g
      let srcHasDt := source.any g.hasDeathtouch || srcEvent.hasDeathtouch
      let g := g.applySplitRedirects rep.splitRedirectSpecs srcHasDt combat (!preventable)
        (some srcEvent) source rep.cause rep.applied
      if suppressLifelink then g
      else if g.sbaPaused then
        let dmgCause :=
          g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
            (fallbackCtrl := (source.bind (fun src =>
              if (g.findLiveSourceObject? src.id).isSome then g.controllerOf src else srcEvent.controller)).orElse
              (fun _ => srcEvent.controller))
        let llSrcId? := (source.map (·.id)).orElse (fun _ => srcEvent.id)
        g.chainWork (.applyLifelinkSince evBefore llSrcId? (some srcEvent) (some dmgCause))
      else
        let redirDealt := g.dealtDamageAmountSince evBefore (combat := combat) (srcId? := srcEvent.id)
        if redirDealt == 0 then g
        else
          let dmgCause :=
            g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
              (fallbackCtrl := (source.bind (fun src =>
                if (g.findLiveSourceObject? src.id).isSome then g.controllerOf src else srcEvent.controller)).orElse
                (fun _ => srcEvent.controller))
          match g.lifelinkControllerOf (source.map (·.id)) (some srcEvent) with
          | some c => g.gainLife c redirDealt (cause := some dmgCause)
          | none => g
  if rep.prevented && preventable && g.protectionFromEverything pid &&
      !(source.any (fun src => (g.preventDamageGrantedBy src).any g.grantorStillInPlay)) then
    applyPostPrevent ((recordPlayerPrevented g).logMsg s!"damage to {pl.name} is prevented (protection from everything)")
  else if rep.prevented && preventable &&
      (g.playerProtectedFromStatic pid effSrc? || g.playerProtectedFromRule pid effSrc?) &&
      !(source.any (fun src => (g.preventDamageGrantedBy src).any g.grantorStillInPlay)) then
    applyPostPrevent ((recordPlayerPrevented g).logMsg s!"damage to {pl.name} is prevented (protection)")
  else if (rep.prevented || rep.amount == 0) && source.isSome then
    applyPostPrevent ((recordPlayerPrevented g).logMsg s!"damage from the source is prevented")
  else if rep.prevented then
    applyPostPrevent ((recordPlayerPrevented g).logMsg s!"damage to {pl.name} is prevented")
  else
    let g := if preventable && rep.preventedAmount > 0 then recordPlayerPrevented g else g
    let n := rep.amount
    let defaultCause :=
      cause.orElse (fun _ =>
        if n <= 0 && rep.splitRedirectSpecs.isEmpty then none
        else
          let fbId := source.map (·.id) |>.orElse (fun _ => srcSnap.bind (·.id))
          let fbCtrl :=
            (source.bind (fun src =>
              match (g.findObject? src.id).filter (·.isOnBattlefield) with
              | some liveSrc => g.controllerOf liveSrc
              | none => srcSnap.bind (·.controller))).orElse (fun _ => srcSnap.bind (·.controller))
          g.currentResolvingContext?.map fun (ctxSrc, ctrl) =>
            .oneShotEffect none
              (ctxSrc.orElse (fun _ => fbId))
              (ctrl.orElse (fun _ => fbCtrl)))
    g.withBatch defaultCause fun g =>
    let evBefore := g.events.size
    let srcEvent := resolveSrcEvent g
    let dmgCause :=
      g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
        (fallbackCtrl := (source.bind (fun src =>
          if (g.findLiveSourceObject? src.id).isSome then g.controllerOf src else srcEvent.controller)).orElse
          (fun _ => srcEvent.controller))
    let happened := GameEvent.damagedPlayer g.turnNumber srcEvent pid n.toNat combat (cause := dmgCause)
    let g := if n > 0 then g.record happened else g
    let g :=
      if rep.splitRedirectSpecs.isEmpty then g
      else
        let srcHasDt := source.any g.hasDeathtouch || srcEvent.hasDeathtouch
        g.applySplitRedirects rep.splitRedirectSpecs srcHasDt combat (!preventable)
          (some srcEvent) source rep.cause rep.applied
    let hasInf := g.damageSourceHasInfect effSrc? srcEvent || g.damageToPlayerAsInfect pid
    let deferSplitLifelink := !suppressLifelink && !rep.splitRedirectSpecs.isEmpty && g.sbaPaused
    let deferClampedLoss :=
      (suppressLifelink || deferSplitLifelink) && !hasInf && n > 0 &&
        !g.playerCantLoseLife pid &&
        g.damageReducesLifeToAtLeastOne pid
    let lifelinkAmt : Nat :=
      if rep.splitRedirectSpecs.isEmpty then
        if n <= 0 then 0 else n.toNat
      else
        g.dealtDamageAmountSince evBefore (combat := combat) (srcId? := srcEvent.id)
    let lifelinkCtrl? : Option PlayerId :=
      if suppressLifelink || deferSplitLifelink || lifelinkAmt == 0 then none
      else g.lifelinkControllerOf (source.map (·.id)) (some srcEvent)
    let applyLifelinkFirst :=
      !suppressLifelink && !deferSplitLifelink && !hasInf && n > 0 && lifelinkAmt > 0 &&
        !g.playerCantLoseLife pid &&
        g.damageReducesLifeToAtLeastOne pid &&
        lifelinkCtrl?.any (fun c => c == pid || g.areTeammates c pid)
    let preLife := pl.life
    let g :=
      if applyLifelinkFirst then
        match lifelinkCtrl? with
        | some c => g.gainLife c lifelinkAmt (cause := some dmgCause)
        | none => g
      else g
    let g :=
      if hasInf && n > 0 then
        let counterPutter? :=
          srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
        let (poisonAmt, applied, capApplied) :=
          g.resolvePlayerCounterReplacementsSuppressed pid .poison n.toNat counterPutter? dmgCause (order := g.replacementOrder)
        let g := g.consumeReplacementOrder applied
        let g := if capApplied then g.applyPlayerCounterCapEffect pid .poison dmgCause else g
        let g :=
          if poisonAmt > 0 then
            g.record (GameEvent.poisoned g.turnNumber pid poisonAmt
              (byPlayer := counterPutter?) (cause := dmgCause))
          else g
        g.logMsg s!"{pl.name} gets {poisonAmt} poison counter(s) (infect)"
      else if g.playerLifeTotalCantChange pid && n != 0 then
        g.logMsg s!"{pl.name}'s life total can't change"
      else if g.playerCantLoseLife pid && n > 0 then
        g.logMsg s!"{pl.name} is dealt {n} damage (can't lose life, CR 119.8)"
      else if deferClampedLoss then
        g.logMsg s!"{pl.name} is dealt {n} damage"
      else if n > 0 then
        let (lossAmt0, lossCause) := g.replaceLifeLossAmount pid n.toNat dmgCause
        let lossAmt := g.clampDamageLifeLossWithBase preLife pid lossAmt0
        let g :=
          if lossAmt > 0 then
            g.record (GameEvent.life g.turnNumber pid lossAmt false true combat (cause := lossCause))
          else g
        let curLife := ((g.findPlayer? pid).map (fun p => p.life)).getD (preLife - (lossAmt : Int))
        g.logMsg s!"{pl.name} is dealt {n} damage ({curLife} life)"
      else
        g.logMsg s!"{pl.name} is dealt {n} damage ({pl.life - n} life)"
    if deferSplitLifelink then
      let llSrcId? := (source.map (·.id)).orElse (fun _ => srcEvent.id)
      let clampedEvIdx? : Option Nat := if deferClampedLoss then some evBefore else none
      g.chainWork (.applyLifelinkSince evBefore llSrcId? (some srcEvent) (some dmgCause) clampedEvIdx?)
    else if suppressLifelink || applyLifelinkFirst || lifelinkAmt == 0 then g
    else
      match lifelinkCtrl? with
      | some c => g.gainLife c lifelinkAmt (cause := some dmgCause)
      | none => g

def redirectedPlayerInfectChoice? (g : Game) (rep : DamageReplacementResult)
    (src? : Option GameObject) (srcSnap : Option EventObject) :
    Option (PlayerId × Array ReplacementId) :=
  match rep.redirectedToPlayer? with
  | some redirP =>
    if rep.prevented || rep.amount <= 0 || rep.redirectedTo?.isSome || !g.stillInGame redirP ||
        g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay then
      none
    else
      let srcEvent0 := srcSnap.getD default
      if g.damageSourceHasInfect src? srcEvent0 || g.damageToPlayerAsInfect redirP then
        let dmgCause0 :=
          g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent0.id)
            (fallbackCtrl := (src?.bind g.controllerOf).orElse (fun _ => srcEvent0.controller))
        let counterPutter? :=
          srcEvent0.controller.orElse (fun _ => srcEvent0.id.map fun _ => srcEvent0.owner)
        (g.resolvePlayerCounterReplacements redirP .poison rep.amount.toNat counterPutter? dmgCause0 (order := g.replacementOrder)).2.2.1
      else none
  | none => none

def markDamageOn (g : Game) (o : GameObject) (n : Int) (msg : String)
    (deathtouch := false) (combat := false) (unpreventable := false)
    (source : Option EventObject := none)
    (sourceObj : Option GameObject := none)
    (replaced : Option DamageReplacementResult := none)
    (applied : Array ReplacementId := #[])
    (consumeOrder : Bool := true)
    (cause : Option EventCause := none)
    (skipReplace : Bool := false)
    (suppressLifelink : Bool := false) : Game :=
  let srcSnap :=
    (source.map g.refreshOrKeepDamageSnapshot)
      |>.orElse (fun _ => sourceObj.map g.snapshotDamageSource)
      |>.orElse (fun _ => g.resolvingDamageSourceEvent?)
  let src? :=
    sourceObj.orElse (fun _ => g.damageSourceObjFromSnapshot? srcSnap)
      |>.orElse (fun _ => g.resolvingMovedDamageSource?)
  let unpreventable := unpreventable || g.damageCantBePrevented combat src? srcSnap
  if !skipReplace && replaced.isNone &&
      (g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false)) then
    g.chainWork
      (.markDamageOn o.id n.toNat msg deathtouch srcSnap combat unpreventable cause skipReplace)
  else if !o.isOnBattlefield then g
  else
  let rep :=
    if skipReplace then
      { amount := n, cause := cause }
    else
      replaced.getD
        (g.replaceDamage n (src? := src?) (srcEvent? := srcSnap) (recipientPerm? := some o)
          (combat := combat) (unpreventable := unpreventable) (applied := applied) (cause := cause))
  match rep.choice? with
  | some (chooser, choices) =>
    g.promptChooseReplacement chooser choices
      (.markDamageOn o.id n.toNat msg deathtouch srcSnap combat unpreventable cause skipReplace)
  | none =>
  let redirInfectChoice? : Option (PlayerId × Array ReplacementId) :=
    if consumeOrder then redirectedPlayerInfectChoice? g rep src? srcSnap else none
  match redirInfectChoice? with
  | some (chooser, choices) =>
    g.promptChooseReplacement chooser choices
      (.markDamageOn o.id n.toNat msg deathtouch srcSnap combat unpreventable cause skipReplace)
  | none =>
  let g := if consumeOrder then g.consumeReplacementOrder rep.applied else g
  let g := if consumeOrder then g.consumeFinitePreventions rep.consumedPreventions (cause := rep.cause) else g
  let g := if consumeOrder then g.consumeFiniteRedirects rep.consumedRedirects (cause := rep.cause) (deferEventRedirects := combat) else g
  if let some redirP := rep.redirectedToPlayer? then
    let srcEvent : EventObject :=
      let base := srcSnap.getD default
      { base with keywords := if deathtouch then KeywordAbility.add base.keywords Keyword.deathtouch else base.keywords }
    g.applyResolvedDamageToPlayer redirP rep (!unpreventable) src? (some srcEvent) cause
      (suppressLifelink := suppressLifelink) (combat := combat)
  else
  let (o, msg) :=
    match rep.redirectedTo?.bind g.findObject? |>.filter (·.isOnBattlefield) with
    | some redirObj =>
      (redirObj, if msg.isEmpty then msg else s!"{msg} (redirected to {g.name redirObj})")
    | none => (o, msg)
  let srcEvent : EventObject :=
    let base := srcSnap.getD default
    { base with keywords := if deathtouch then KeywordAbility.add base.keywords Keyword.deathtouch else base.keywords }
  let srcHasInfect := g.damageSourceHasInfect src? srcEvent || g.damageSourceHasWither src? srcEvent
  if n > 0 && !unpreventable && rep.prevented && !rep.shieldRemoved then
    let fallbackCtrl := (src?.bind g.controllerOf).orElse (fun _ => g.controllerOf o)
    let g := g.recordDamagePrevented srcEvent (.permanent (g.snapshot o)) rep.preventedAmount rep.cause fallbackCtrl
    let g := rep.putCounters.foldl (fun g (k, cnt) =>
      if cnt > 0 then g.recordPutCounters o.id k cnt (byPlayer := g.controllerOf o) (cause := rep.cause)
      else g) g
    let g := rep.removeCounters.foldl (fun g k =>
      if (g.findObject? o.id).any (fun cur => cur.isOnBattlefield && cur.status.counters.count k > 0) then
        let ctrl := g.controllerOf o
        g.recordRemoveCounters o.id k 1 (byPlayer := ctrl) (noActor := ctrl.isNone) (cause := rep.cause)
      else g) g
    let g :=
      if rep.removeCounterCounts.isEmpty then g
      else applyRemoveCounterCounts g o.id rep.removeCounterCounts rep.cause
    let g := rep.putCountersOnSource.foldl (fun g (sid, k, cnt) =>
      if cnt > 0 && (g.findObject? sid).any (·.isOnBattlefield) then
        g.recordPutCounters sid k cnt (byPlayer := sid |> g.findObject? |>.bind g.controllerOf) (cause := rep.cause)
      else g) g
    let g := rep.dealBackSpecs.foldl (fun g (backSrcId?, backCtrl?, backAmt, controllerOnly) =>
      if backAmt == 0 then g
      else
        let backObj? := backSrcId?.bind g.damageSourceById?
        let backSnap? := backSrcId?.bind g.damageSourceEventById?
        let backName := (backObj?.map g.name).orElse (fun _ => backSnap?.map (·.name)) |>.getD "The source"
        let backCause := EventCause.oneShotEffect none backSrcId? backCtrl?
        let srcIsCreature := !controllerOnly && (src?.any g.isCreature || srcEvent.types.contains .creature)
        if srcIsCreature then
          match src?.bind (fun s => (g.findObject? s.id).filter (·.isOnBattlefield)) with
          | some liveCreature =>
            g.chainWork (.dealDamageFrom backName backSnap? liveCreature.id backAmt false (some backCause) false)
          | none => g
        else
          match (src?.bind g.controllerOf).orElse (fun _ => srcEvent.controller) with
          | some sc =>
            if g.stillInGame sc then
              g.chainWork (.dealDamageToPlayer sc backAmt backSnap? false (some backCause) false #[(backSrcId?, sc)])
            else g
          | none => g) g
    let g := rep.gainLifeSpecs.foldl (fun g (glCtrl, glAmt, glSrcId?) =>
      if glAmt > 0 && g.stillInGame glCtrl then
        g.gainLife glCtrl glAmt (cause := some (.oneShotEffect none glSrcId? (some glCtrl)))
      else g) g
    let g := g.queuePreventedDamageReflexive rep.reflexivePreventSpecs rep.cause
    let g := g.logMsg s!"Damage that would be dealt to {g.name o} is prevented"
    let g := rep.shuffleCreatureTargets.foldl (fun g (tid, srcId?) =>
      match g.findObject? tid with
      | some tgt =>
        if tgt.isOnBattlefield then
          let owner := tgt.owner
          let shufCause := EventCause.oneShotEffect none srcId? (srcId?.bind g.findObject? |>.bind g.controllerOf)
          let (g, _) := g.move tid (.library owner) none (actor := some owner) (cause := some shufCause)
          let g := g.logMsg s!"{g.playerName owner} shuffles {g.name tgt} into their library"
          g.requestShuffle owner
        else g
      | none => g) g
    if rep.splitRedirectSpecs.isEmpty then g
    else
      let defaultCause :=
        rep.cause.orElse (fun _ =>
          g.currentResolvingContext?.map fun (src, ctrl) => .oneShotEffect none src ctrl)
      g.withBatch defaultCause fun g =>
        g.applySplitRedirects rep.splitRedirectSpecs deathtouch combat unpreventable
          srcSnap src? rep.cause rep.applied
  else
  let g := rep.putCounters.foldl (fun g (k, cnt) =>
    if cnt > 0 && (g.findObject? o.id).any (·.isOnBattlefield) then
      g.recordPutCounters o.id k cnt (byPlayer := g.controllerOf o) (cause := rep.cause)
    else g) g
  let g := rep.putCountersOnSource.foldl (fun g (sid, k, cnt) =>
    if cnt > 0 && (g.findObject? sid).any (·.isOnBattlefield) then
      g.recordPutCounters sid k cnt (byPlayer := sid |> g.findObject? |>.bind g.controllerOf) (cause := rep.cause)
    else g) g
  let cause := rep.cause
  let defaultCause :=
    cause.orElse (fun _ =>
      if n <= 0 then none
      else g.currentResolvingContext?.map fun (src, ctrl) => .oneShotEffect none src ctrl)
  g.withBatch defaultCause fun g =>
  let dmgCause :=
    g.resolveOptionalCause cause (fallbackSrc := srcEvent.id) (fallbackCtrl := src?.bind g.controllerOf)
  let shieldCause :=
    g.resolveOptionalCause rep.shieldRemoveCause (fallbackCtrl := g.controllerOf o)
  let o := (g.findObject? o.id).getD o
  let g := rep.removeCounters.foldl (fun g k =>
    if (g.findObject? o.id).any (fun cur => cur.isOnBattlefield && cur.status.counters.count k > 0) then
      let ctrl := g.controllerOf o
      g.recordRemoveCounters o.id k 1 (byPlayer := ctrl) (noActor := ctrl.isNone) (cause := rep.cause)
    else g) g
  let g :=
    if rep.removeCounterCounts.isEmpty then g
    else applyRemoveCounterCounts g o.id rep.removeCounterCounts rep.cause
  let o := (g.findObject? o.id).getD o
  let oName := g.name o
  let ctrl := g.controllerOf o
  let g :=
    if n > 0 && rep.shieldRemoved && !unpreventable then
      let g := g.recordDamagePrevented srcEvent (.permanent (g.snapshot o)) rep.preventedAmount (some shieldCause) ctrl
      let g := g.recordRemoveCounters o.id .shield 1 (byPlayer := ctrl) (noActor := ctrl.isNone)
        (cause := some shieldCause)
      g.logMsg s!"A shield counter is removed from {oName} instead of damage"
    else if n > 0 && rep.shieldRemoved && unpreventable then
      let g := g.recordRemoveCounters o.id .shield 1 (byPlayer := ctrl) (noActor := ctrl.isNone)
        (cause := some shieldCause)
      let g := g.logMsg s!"A shield counter is removed from {oName} (unpreventable damage)"
      let amt := rep.amount.toNat
      if g.sbaPaused then
        if amt > 0 then
          g.chainWork
            (.markDamageOn o.id amt msg deathtouch srcSnap combat unpreventable (some dmgCause) true)
        else g
      else
        match g.findObject? o.id with
        | some marked =>
          if marked.isOnBattlefield then
            g.applyMarkedDamage marked srcEvent amt combat dmgCause msg (infect := srcHasInfect) (deathtouch := deathtouch)
          else g
        | none => g
    else
      let g :=
        if n > 0 && !unpreventable && rep.preventedAmount > 0 then
          let fallbackCtrl := (src?.bind g.controllerOf).orElse (fun _ => g.controllerOf o)
          g.recordDamagePrevented srcEvent (.permanent (g.snapshot o)) rep.preventedAmount rep.cause fallbackCtrl
        else g
      let amt := if rep.amount > 0 then rep.amount.toNat else 0
      g.applyMarkedDamage o srcEvent amt combat dmgCause msg (infect := srcHasInfect) (deathtouch := deathtouch)
  if rep.splitRedirectSpecs.isEmpty then g
  else
    g.applySplitRedirects rep.splitRedirectSpecs deathtouch combat unpreventable
      srcSnap src? rep.cause rep.applied

/-- Shared permanent-damage pipeline backing both `dealDamageToPermanent`
(`namedSource? := none`) and `dealDamageFrom` (`namedSource? := some sourceName`). -/
def dealDamageToPermanentCore (g : Game) (o : GameObject) (n : Int)
    (namedSource? : Option String) (deathtouch : Bool)
    (srcObj? : Option GameObject) (srcEvent? : Option EventObject)
    (cause : Option EventCause) (suppressLifelink : Bool)
    (mkWorkStep : Option EventObject → WorkStep) : Game :=
  let rep :=
    g.replaceDamage n (src? := srcObj?) (srcEvent? := srcEvent?) (recipientPerm? := some o)
      (cause := cause)
  match rep.choice? with
  | some (chooser, choices) =>
    g.promptChooseReplacement chooser choices (mkWorkStep srcEvent?)
  | none =>
  match redirectedPlayerInfectChoice? g rep srcObj? srcEvent? with
  | some (chooser, choices) =>
    g.promptChooseReplacement chooser choices (mkWorkStep srcEvent?)
  | none =>
    let g := g.consumeReplacementOrder rep.applied
    let g := g.consumeFinitePreventions rep.consumedPreventions (cause := rep.cause)
    let g := g.consumeFiniteRedirects rep.consumedRedirects (cause := rep.cause)
    match namedSource? with
    | some sourceName =>
      if rep.redirectedToPlayer?.isNone && rep.prevented && !rep.shieldRemoved && !rep.preventedByPermanentAll && rep.splitRedirectSpecs.isEmpty then
        let (prevSrc, fallbackCtrl, preventedLabel) :=
          match srcObj? with
          | some src =>
            let isLive := (g.findLiveSourceObject? src.id).isSome
            let ev := if isLive then g.snapshot src else srcEvent?.getD (g.snapshotDamageSource src)
            let ctrl := (if isLive then g.controllerOf src else ev.controller).orElse (fun _ => g.controllerOf o)
            (ev, ctrl, g.name src)
          | none =>
            let ev := srcEvent?.getD default
            let ctrl := (srcEvent?.bind (·.controller)).orElse (fun _ => g.controllerOf o)
            (ev, ctrl, sourceName)
        let g := g.recordDamagePrevented prevSrc (.permanent (g.snapshot o)) rep.preventedAmount rep.cause fallbackCtrl
        let g := g.queuePreventedDamageReflexive rep.reflexivePreventSpecs rep.cause
        g.logMsg s!"damage from {preventedLabel} is prevented"
      else
        let dealtAmt := rep.amount
        let msg := s!"{sourceName} deals {dealtAmt} damage to {g.name o}"
        if srcObj?.isNone then
          g.markDamageOn o n msg deathtouch (source := srcEvent?) (replaced := some rep)
            (consumeOrder := false) (cause := rep.cause)
            (suppressLifelink := suppressLifelink && rep.redirectedToPlayer?.isSome)
        else
          let (fbSrcId, fbSrcCtrl) :=
            match srcObj? with
            | some src =>
              let isLive := (g.findLiveSourceObject? src.id).isSome
              (some src.id, if isLive then g.controllerOf src else srcEvent?.bind (·.controller))
            | none => (none, none)
          let defaultCause :=
            cause.orElse (fun _ =>
              if dealtAmt <= 0 && !rep.shieldRemoved && rep.removeCounters.isEmpty && rep.splitRedirectSpecs.isEmpty then none
              else g.currentResolvingContext?.map fun (ctxSrc, ctrl) =>
                .oneShotEffect none (ctxSrc.orElse (fun _ => fbSrcId)) (ctrl.orElse (fun _ => fbSrcCtrl)))
          g.withBatch defaultCause fun g =>
          let liveSrc? := srcObj?.bind fun src => (g.findObject? src.id).filter (·.isOnBattlefield)
          let markSrcEvent? : Option EventObject :=
            match liveSrc?, srcObj? with
            | some liveSrc, _ => some (g.snapshot liveSrc)
            | none, some src => some (srcEvent?.getD (g.snapshotDamageSource src))
            | none, none => srcEvent?
          let srcHasDt :=
            match liveSrc? with
            | some liveSrc => g.hasDeathtouch liveSrc
            | none => markSrcEvent?.any (·.hasDeathtouch)
          let evBefore := g.events.size
          let g :=
            g.markDamageOn o n msg (deathtouch || srcHasDt)
              (source := markSrcEvent?)
              (sourceObj := liveSrc?.orElse (fun _ => srcObj?))
              (replaced := some rep)
              (consumeOrder := false)
              (cause := rep.cause)
              (suppressLifelink := suppressLifelink && rep.redirectedToPlayer?.isSome)
          if suppressLifelink || rep.redirectedToPlayer?.isSome then g
          else if !rep.splitRedirectSpecs.isEmpty && g.sbaPaused then
            let dmgCause :=
              g.resolveOptionalCause rep.cause
                (fallbackSrc := markSrcEvent?.bind (·.id))
                (fallbackCtrl := (liveSrc?.bind g.controllerOf).orElse (fun _ => markSrcEvent?.bind (·.controller)))
            let llSrcId? := (srcObj?.map (·.id)).orElse (fun _ => markSrcEvent?.bind (·.id))
            g.chainWork (.applyLifelinkSince evBefore llSrcId? markSrcEvent? (some dmgCause))
          else
            let lifelinkAmt : Nat :=
              if rep.splitRedirectSpecs.isEmpty then
                if dealtAmt <= 0 || rep.prevented then 0 else dealtAmt.toNat
              else
                g.dealtDamageAmountSince evBefore (combat := false) (srcId? := markSrcEvent?.bind (·.id))
            if lifelinkAmt == 0 then g
            else
              let dmgCause :=
                g.resolveOptionalCause rep.cause
                  (fallbackSrc := markSrcEvent?.bind (·.id))
                  (fallbackCtrl := (liveSrc?.bind g.controllerOf).orElse (fun _ => markSrcEvent?.bind (·.controller)))
              match g.lifelinkControllerOf (srcObj?.map (·.id)) markSrcEvent? with
              | some c => g.gainLife c lifelinkAmt (cause := some dmgCause)
              | none => g
    | none =>
      let dealtAmt := rep.amount
      let msg := s!"{g.name o} is dealt {dealtAmt} damage"
      let defaultCause :=
        cause.orElse (fun _ =>
          if dealtAmt <= 0 && !rep.shieldRemoved && rep.removeCounters.isEmpty && rep.splitRedirectSpecs.isEmpty then none
          else g.currentResolvingContext?.map fun (ctxSrc, ctrl) =>
            .oneShotEffect none
              (ctxSrc.orElse (fun _ => srcEvent?.bind (·.id)))
              (ctrl.orElse (fun _ => srcEvent?.bind (·.controller))))
      g.withBatch defaultCause fun g =>
      let evBefore := g.events.size
      let g :=
        g.markDamageOn o n msg deathtouch
          (source := srcEvent?) (sourceObj := srcObj?) (replaced := some rep)
          (consumeOrder := false) (cause := cause)
          (suppressLifelink := suppressLifelink && rep.redirectedToPlayer?.isSome)
      if suppressLifelink || rep.redirectedToPlayer?.isSome then g
      else if !rep.splitRedirectSpecs.isEmpty && g.sbaPaused then
        let dmgCause :=
          g.resolveOptionalCause rep.cause
            (fallbackSrc := srcEvent?.bind (·.id))
            (fallbackCtrl := (srcObj?.bind g.controllerOf).orElse (fun _ => srcEvent?.bind (·.controller)))
        g.chainWork (.applyLifelinkSince evBefore (srcEvent?.bind (·.id)) srcEvent? (some dmgCause))
      else
        let lifelinkAmt : Nat :=
          if rep.splitRedirectSpecs.isEmpty then
            if dealtAmt <= 0 || rep.prevented then 0 else dealtAmt.toNat
          else
            g.dealtDamageAmountSince evBefore (combat := false) (srcId? := srcEvent?.bind (·.id))
        if lifelinkAmt == 0 then g
        else
          let dmgCause :=
            g.resolveOptionalCause rep.cause
              (fallbackSrc := srcEvent?.bind (·.id))
              (fallbackCtrl := (srcObj?.bind g.controllerOf).orElse (fun _ => srcEvent?.bind (·.controller)))
          match g.lifelinkControllerOf (srcEvent?.bind (·.id)) srcEvent? with
          | some c => g.gainLife c lifelinkAmt (cause := some dmgCause)
          | none => g

/-- Deal `n` damage to a creature and log the generic “is dealt” message. -/
def dealDamageToPermanent (g : Game) (o : GameObject) (n : Int)
    (source : Option EventObject := none)
    (cause : Option EventCause := none)
    (suppressLifelink : Bool := false) : Game :=
  let srcEvent? :=
    (source.map g.refreshOrKeepDamageSnapshot).orElse (fun _ => g.resolvingDamageSourceEvent?)
  if g.sbaPaused then
    g.chainWork
      (.dealDamageToPermanent o.id n.toNat srcEvent? cause suppressLifelink)
  else
    let srcObj? :=
      (g.damageSourceObjFromSnapshot? srcEvent?).orElse (fun _ => g.resolvingMovedDamageSource?)
    g.dealDamageToPermanentCore o n none false srcObj? srcEvent? cause suppressLifelink
      (fun ev? => .dealDamageToPermanent o.id n.toNat ev? cause suppressLifelink)

/-- Deal `n` damage from a named source (fight, dies trigger, blocked trigger). -/
def dealDamageFrom (g : Game) (sourceName : String) (o : GameObject) (n : Int)
    (deathtouch := false) (source : Option GameObject := none)
    (sourceSnap : Option EventObject := none)
    (cause : Option EventCause := none)
    (suppressLifelink : Bool := false) : Game :=
  let resolvedSrc? :=
    source.orElse (fun _ => g.damageSourceObjFromSnapshot? sourceSnap)
      |>.orElse (fun _ => g.resolvingMovedDamageSource?)
  let srcEvent? :=
    match resolvedSrc? with
    | some src => some ((sourceSnap.map g.refreshOrKeepDamageSnapshot).getD (g.snapshotDamageSource src))
    | none => sourceSnap.map g.refreshOrKeepDamageSnapshot
  if g.sbaPaused then
    g.chainWork
      (.dealDamageFrom sourceName srcEvent? o.id n.toNat deathtouch cause suppressLifelink)
  else
    g.dealDamageToPermanentCore o n (some sourceName) deathtouch resolvedSrc? srcEvent? cause suppressLifelink
      (fun ev? => .dealDamageFrom sourceName ev? o.id n.toNat deathtouch cause suppressLifelink)

/-- Apply deferred damage-induced life losses for any player shielded by
`damageReducesLifeToAtLeastOne` across all damage packets in `g.events[startIdx:]`
after simultaneous lifelink life gains from the same damage event have been
applied (CR 120.4c / 614.1a, Worship / Angel's Grace). -/
def applyDeferredClampedDamageLossSince (g : Game) (startIdx : Nat) (combat : Bool)
    (cause : Option EventCause := none) (evIdxOnly? : Option Nat := none) : Game := Id.run do
  if startIdx >= g.events.size then
    return g
  let mut losses : Array (PlayerId × Nat × Option EventCause) := #[]
  let scanLo := evIdxOnly?.getD startIdx
  let scanHi :=
    match evIdxOnly? with
    | some idx => min (idx + 1) g.events.size
    | none => g.events.size
  for i in [scanLo : scanHi] do
    if let some ev := g.events[i]? then
      if let .rules (.damage (.dealt pkts)) := ev.change then
        for pkt in pkts do
          if pkt.combat == combat && pkt.amount > 0 then
            if let .player pid := pkt.recipient then
              if g.damageReducesLifeToAtLeastOne pid &&
                  !g.playerCantLoseLife pid &&
                  !g.damageSourceHasInfect none pkt.source &&
                  !g.damageToPlayerAsInfect pid then
                let cur := losses
                match h : cur.findIdx? (fun (p, _, _) => p == pid) with
                | some idx =>
                  have hi : idx < cur.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
                  let (_, prevAmt, prevCause?) := cur[idx]'hi
                  losses := cur.set idx (pid, prevAmt + pkt.amount, prevCause?) hi
                | none =>
                  losses := cur.push (pid, pkt.amount, ev.cause?)
  if losses.isEmpty then
    return g
  -- Freeze each affected player's (and shared 2HG team's, CR 810.9) pre-event life
  -- before recording any deferred losses, so later teammates sharing the same life
  -- total clamp their combined damage against the true pre-event baseline (CR 120.4c).
  let netLifeDeltaInEvent (pid : PlayerId) : Int := Id.run do
    let mut tot : Int := 0
    for i in [startIdx : g.events.size] do
      if let some ev := g.events[i]? then
        match ev.change with
        | .rules (.life (.gained q amt)) =>
          if q == pid || g.areTeammates q pid then
            tot := tot + (amt : Int)
        | .rules (.life (.lost q amt _ _)) =>
          if q == pid || g.areTeammates q pid then
            tot := tot - (amt : Int)
        | _ => pure ()
    return tot
  let planned : Array (PlayerId × Nat × Option EventCause × Int) :=
    losses.filterMap fun (pid, rawAmt, firstCause?) =>
      if rawAmt > 0 && g.stillInGame pid then
        (g.findPlayer? pid).map fun pl =>
          (pid, rawAmt, firstCause?, pl.life - netLifeDeltaInEvent pid)
      else none
  let mut g := g
  for (pid, rawAmt, firstCause?, preLife) in planned do
    if g.stillInGame pid then
      if let some pl := g.findPlayer? pid then
        let effCause :=
          g.resolveOptionalCause (firstCause?.orElse fun _ => cause)
            (fallbackCtrl := some pid)
        let (lossAmt0, lossCause) := g.replaceLifeLossAmount pid rawAmt effCause
        let lossAmt := g.clampDamageLifeLossWithBase preLife pid lossAmt0
        if lossAmt > 0 then
          g := g.record (GameEvent.life g.turnNumber pid lossAmt false true combat (cause := lossCause))
        let finalLife := (g.findPlayer? pid).map (·.life) |>.getD (pl.life - (lossAmt : Int))
        let kindWord := if combat then "combat damage" else "damage"
        g := g.logMsg s!"{pl.name} loses {lossAmt} life from {kindWord} ({finalLife} life)"
  return g

/-- Deal `n` damage to a player and log the resulting life total (CR 120). -/
def dealDamageToPlayer (g : Game) (pid : PlayerId) (n : Int)
    (preventable := true) (source : Option GameObject := none)
    (sourceSnap : Option EventObject := none)
    (cause : Option EventCause := none)
    (suppressLifelink : Bool := false)
    (reflectedFrom : Array (Option ObjectId × PlayerId) := #[]) : Game :=
  let source :=
    source.orElse (fun _ => g.damageSourceObjFromSnapshot? sourceSnap)
      |>.orElse (fun _ => g.resolvingMovedDamageSource?)
  let srcSnap :=
    (sourceSnap.map g.refreshOrKeepDamageSnapshot)
      |>.orElse (fun _ => source.map g.snapshotDamageSource)
      |>.orElse (fun _ => g.resolvingDamageSourceEvent?)
  let preventable := preventable && !g.damageCantBePrevented false source srcSnap
  if g.sbaPaused then
    g.chainWork
      (.dealDamageToPlayer pid n.toNat srcSnap (!preventable) cause suppressLifelink reflectedFrom)
  else if !g.stillInGame pid then g
  else
  match g.findPlayer? pid with
  | none => g
  | some pl =>
  let rep :=
    g.replaceDamage n (src? := source) (srcEvent? := srcSnap) (recipientPlayer? := some pid)
      (unpreventable := !preventable) (cause := cause)
  match rep.choice? with
  | some (chooser, choices) =>
    g.promptChooseReplacement chooser choices
      (.dealDamageToPlayer pid n.toNat srcSnap (!preventable) cause suppressLifelink reflectedFrom)
  | none =>
  -- CR 616.1 (Melira + Vorinclex, ruling 15379): for noncombat infect damage to a player,
  -- check player-counter replacement ordering BEFORE consuming `rep.applied` or recording damage
  -- so resuming `.dealDamageToPlayer` re-runs cleanly with no duplicate events.
  let effPid : PlayerId :=
    match rep.redirectedToPlayer? with
    | some rp => if g.stillInGame rp then rp else pid
    | none => pid
  let infectCounterChoice? : Option (PlayerId × Array ReplacementId) :=
    if rep.prevented || rep.amount <= 0 || rep.redirectedTo?.isSome ||
        g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay then
      none
    else
      let srcEvent0 :=
        ((srcSnap.map g.refreshOrKeepDamageSnapshot)
          |>.orElse (fun _ => source.map g.snapshotDamageSource)
          |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
      let effSrc0? := source.orElse (fun _ => g.damageSourceObjFromSnapshot? srcSnap)
      if g.damageSourceHasInfect effSrc0? srcEvent0 || g.damageToPlayerAsInfect effPid then
        let dmgCause0 :=
          g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent0.id)
            (fallbackCtrl := (source.bind (fun src =>
              if (g.findLiveSourceObject? src.id).isSome then g.controllerOf src else srcEvent0.controller)).orElse
              (fun _ => srcEvent0.controller))
        let counterPutter? :=
          srcEvent0.controller.orElse (fun _ => srcEvent0.id.map fun _ => srcEvent0.owner)
        (g.resolvePlayerCounterReplacements effPid .poison rep.amount.toNat counterPutter? dmgCause0 (order := g.replacementOrder)).2.2.1
      else none
  match infectCounterChoice? with
  | some (chooser, choices) =>
    g.promptChooseReplacement chooser choices
      (.dealDamageToPlayer pid n.toNat srcSnap (!preventable) cause suppressLifelink reflectedFrom)
  | none =>
  let g := g.consumeReplacementOrder rep.applied
  let g := g.consumeFinitePreventions rep.consumedPreventions (cause := rep.cause)
  let g := g.consumeFiniteRedirects rep.consumedRedirects (cause := rep.cause)
  if let some redirObj := rep.redirectedTo?.bind g.findObject? |>.filter (·.isOnBattlefield) then
    let srcEvent :=
      ((srcSnap.map g.refreshOrKeepDamageSnapshot)
        |>.orElse (fun _ => source.map g.snapshotDamageSource)
        |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
    let srcHasDt := source.any g.hasDeathtouch || srcEvent.hasDeathtouch
    let g :=
      if rep.splitRedirectSpecs.isEmpty then
        let g := g.markDamageOn redirObj n
          s!"{g.name redirObj} is dealt {rep.amount} damage (redirected from {pl.name})"
          (deathtouch := srcHasDt) (combat := false) (unpreventable := !preventable)
          (source := some srcEvent) (sourceObj := source)
          (replaced := some { rep with redirectedTo? := none }) (consumeOrder := false) (cause := rep.cause)
        if suppressLifelink || rep.amount <= 0 || rep.prevented then g
        else
          let dmgCause :=
            g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
              (fallbackCtrl := (source.bind g.controllerOf).orElse (fun _ => srcEvent.controller))
          match g.lifelinkControllerOf (source.map (·.id)) (some srcEvent) with
          | some c => g.gainLife c rep.amount.toNat (cause := some dmgCause)
          | none => g
      else
        let defaultCause :=
          cause.orElse (fun _ =>
            let fbId := source.map (·.id) |>.orElse (fun _ => srcSnap.bind (·.id))
            let fbCtrl :=
              (source.bind (fun src =>
                match (g.findObject? src.id).filter (·.isOnBattlefield) with
                | some liveSrc => g.controllerOf liveSrc
                | none => srcSnap.bind (·.controller))).orElse (fun _ => srcSnap.bind (·.controller))
            g.currentResolvingContext?.map fun (ctxSrc, ctrl) =>
              .oneShotEffect none
                (ctxSrc.orElse (fun _ => fbId))
                (ctrl.orElse (fun _ => fbCtrl)))
        g.withBatch defaultCause fun g =>
        let evBefore := g.events.size
        let g := g.markDamageOn redirObj n
          s!"{g.name redirObj} is dealt {rep.amount} damage (redirected from {pl.name})"
          (deathtouch := srcHasDt) (combat := false) (unpreventable := !preventable)
          (source := some srcEvent) (sourceObj := source)
          (replaced := some { rep with redirectedTo? := none }) (consumeOrder := false) (cause := rep.cause)
        if suppressLifelink then g
        else
          let dmgCause :=
            g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
              (fallbackCtrl := (source.bind g.controllerOf).orElse (fun _ => srcEvent.controller))
          if g.sbaPaused then
            let llSrcId? := (source.map (·.id)).orElse (fun _ => srcEvent.id)
            g.chainWork (.applyLifelinkSince evBefore llSrcId? (some srcEvent) (some dmgCause))
          else
            let lifelinkAmt := g.dealtDamageAmountSince evBefore (combat := false) (srcId? := srcEvent.id)
            if lifelinkAmt == 0 then g
            else
              match g.lifelinkControllerOf (source.map (·.id)) (some srcEvent) with
              | some c => g.gainLife c lifelinkAmt (cause := some dmgCause)
              | none => g
    g.applyDrawHalfSpecs rep.drawHalfSpecs
  else
    g.applyResolvedDamageToPlayer effPid rep preventable source srcSnap cause suppressLifelink reflectedFrom (combat := false)

/-- Aggregate noncombat lifelink life gain across all simultaneous damage events
recorded in `g.events[startIdx:]` (CR 119.9 / 120.3f / 603.2c / 616.1 / 702.15b). -/
def applyAggregatedLifelinkSince (g : Game) (startIdx : Nat)
    (cause : Option EventCause := none) : Game := Id.run do
  if startIdx >= g.events.size then
    return g
  let mut gains : Array (PlayerId × Nat × Option EventCause × Bool) := #[]
  for i in [startIdx : g.events.size] do
    if let some ev := g.events[i]? then
      if let .rules (.damage (.dealt pkts)) := ev.change then
        for pkt in pkts do
          if !pkt.combat && pkt.amount > 0 then
            if let some ctrl := g.lifelinkControllerOf pkt.source.id (some pkt.source) then
              let curGains := gains
              match h : curGains.findIdx? (fun (p, _, _, _) => p == ctrl) with
              | some idx =>
                have hi : idx < curGains.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
                let (_, prevAmt, prevCause?, allSame) := curGains[idx]'hi
                let sameNow := allSame && prevCause? == ev.cause?
                gains := curGains.set idx (ctrl, prevAmt + pkt.amount, prevCause?, sameNow) hi
              | none =>
                gains := curGains.push (ctrl, pkt.amount, ev.cause?, true)
  let mut g := g
  let rec stripReplaced : EventCause → EventCause
    | .replaced _ inner => stripReplaced inner
    | c => c
  for (ctrl, totalAmt, firstCause?, allSame) in gains do
    if totalAmt > 0 && g.stillInGame ctrl then
      let gainCause : Option EventCause :=
        if allSame && firstCause?.isSome then firstCause?
        else
          cause.orElse (fun _ => g.currentBatch.bind (·.2))
            |>.orElse (fun _ => firstCause?.map stripReplaced)
      g := g.gainLife ctrl totalAmt (cause := gainCause)
  -- CR 120.4c / 614.1a: Apply any deferred damage-clamped-at-1 life losses after
  -- simultaneous lifelink life gains from the same damage event have resolved.
  g := g.applyDeferredClampedDamageLossSince startIdx (combat := false) (cause := cause)
  return g

/-- Deal `n` damage to each living player in `players`, stopping if a replacement
choice opens so the remaining players resume after the choice is answered, and
aggregating lifelink life gain once after all recipients' damage (CR 119.9 / 702.15b). -/
def dealDamageToPlayers (g : Game) (players : Array PlayerId) (n : Int)
    (source : Option GameObject := none)
    (sourceSnap : Option EventObject := none)
    (cause : Option EventCause := none)
    (startEventIdx : Option Nat := none)
    (suppressLifelink : Bool := false) : Game :=
  let source :=
    source.orElse (fun _ => g.damageSourceObjFromSnapshot? sourceSnap)
      |>.orElse (fun _ => g.resolvingMovedDamageSource?)
  let srcSnap :=
    (sourceSnap.map g.refreshOrKeepDamageSnapshot)
      |>.orElse (fun _ => source.map g.snapshotDamageSource)
      |>.orElse (fun _ => g.resolvingDamageSourceEvent?)
  if g.sbaPaused then
    g.chainWork
      (.dealDamageToPlayers players n.toNat srcSnap cause startEventIdx suppressLifelink)
  else
  g.withBatch cause fun g => Id.run do
    let mut g := g
    let sIdx := startEventIdx.getD g.events.size
    let c := cause.orElse (fun _ => g.currentBatch.bind (·.2))
    for h : i in [0:players.size] do
      let pid := players[i]'h.upper
      if g.stillInGame pid then
        g := g.dealDamageToPlayer pid n (source := source) (sourceSnap := srcSnap)
          (cause := c) (suppressLifelink := true)
        if g.sbaPaused then
          let rem := players.extract (i + 1) players.size
          if !rem.isEmpty || !suppressLifelink then
            g := g.chainWork
              (.dealDamageToPlayers rem n.toNat srcSnap c (some sIdx) suppressLifelink)
          return g
    if !suppressLifelink then
      g := g.applyAggregatedLifelinkSince sIdx (cause := c)
    return g

/-- Deal this creature's power (or pre-snapshotted `amount`) as damage to `dest` (one side of a fight). -/
def dealFightDamage (g : Game) (src dest : GameObject)
    (cause : Option EventCause := none)
    (amount : Option Nat := none) : Game :=
  let amt : Int := Int.ofNat (amount.getD (g.power src).toNat)
  g.dealDamageFrom (g.name src) dest amt (source := some src) (cause := cause)

/-- Both sides of a fight deal damage simultaneously (CR 701.14a–c): if a
creature fights itself (`src.id == dest.id`), it deals a single `2 * power`
damage event to itself (CR 701.14c); otherwise both creatures' powers are
snapshotted upfront before dealing either side's damage / lifelink (CR 701.14a). -/
def fightCreatures (g : Game) (src dest : GameObject)
    (cause : Option EventCause := none) : Game :=
  if g.sbaPaused then
    g.chainWork (.finishPostStep (.fightCreatures src.id dest.id cause))
  else if !src.isOnBattlefield || !dest.isOnBattlefield || !g.isCreature src || !g.isCreature dest then
    g
  else
    let defaultCause :=
      cause.orElse (fun _ =>
        g.currentResolvingContext?.map fun (ctxSrc, ctrl) =>
          .oneShotEffect none
            (ctxSrc.orElse (fun _ => some src.id))
            (ctrl.orElse (fun _ => g.controllerOf src)))
    g.withBatch defaultCause fun g =>
    let c := cause.orElse (fun _ => g.currentBatch.bind (·.2))
    if src.id == dest.id then
      let selfAmt := 2 * (g.power src).toNat
      g.dealFightDamage src src (cause := c) (amount := some selfAmt)
    else
      let srcAmt := (g.power src).toNat
      let destAmt := (g.power dest).toNat
      let g := g.dealFightDamage src dest (cause := c) (amount := some srcAmt)
      if g.sbaPaused then
        g.chainWork (.dealFightDamage dest.id src.id c (some destAmt))
      else
        match g.findObject? dest.id, g.findObject? src.id with
        | some dest, some src =>
          if dest.isOnBattlefield && src.isOnBattlefield && g.isCreature dest && g.isCreature src then
            g.dealFightDamage dest src (cause := c) (amount := some destAmt)
          else g
        | _, _ => g

/-- Decrease `p`'s life total (CR 119.3). Losing 0 life does nothing
(CR 119.3). Loss of life is not damage (CR 119.3 / 120.3). -/
def loseLife (g : Game) (p : PlayerId) (n : Nat)
    (cause : Option EventCause := none) : Game :=
  if g.sbaPaused then
    if n == 0 then g else g.chainWork (.loseLifeAfterDraw p n cause)
  else if n == 0 || !g.stillInGame p then g
  else
    match g.findPlayer? p with
    | none => g
    | some pl =>
      if g.playerLifeTotalCantChange p then
        g.logMsg s!"{pl.name}'s life total can't change"
      else if g.playerCantLoseLife p then
        g.logMsg s!"{pl.name} can't lose life (CR 119.8)"
      else
        let effCause := g.resolveOptionalCause cause (fallbackCtrl := some p)
        let (lossAmt, lossCause) := g.replaceLifeLossAmount p n effCause
        (g.record (GameEvent.life g.turnNumber p lossAmt false (cause := lossCause))).logMsg
          s!"{pl.name} loses {lossAmt} life ({pl.life - (lossAmt : Int)} life)"

/-- Set `p`'s life total to `life` and log `msg` (CR 119.5): if `life` is
greater than `p`'s current life total, `p` gains the difference via `gainLife`;
if less, `p` loses the difference (subject to life-loss replacement effects). -/
def setLife (g : Game) (p : PlayerId) (life : Int) (msg : String)
    (cause : Option EventCause := none) : Game :=
  if g.sbaPaused then
    g.chainWork (.setLife p life msg cause)
  else if !g.stillInGame p then g
  else
    match g.findPlayer? p with
    | none => g
    | some pl =>
      if g.playerLifeTotalCantChange p then
        g.logMsg msg
      else if life > pl.life then
        let g := g.gainLife p (life - pl.life).toNat (cause := cause)
        if g.sbaPaused then
          g.chainWork (.logMessage msg)
        else
          g.logMsg msg
      else if life < pl.life then
        if g.playerCantLoseLife p then
          g.logMsg s!"{pl.name} can't lose life (CR 119.8)"
        else
          let effCause := g.resolveOptionalCause cause (fallbackCtrl := some p)
          let (lossAmt, lossCause) := g.replaceLifeLossAmount p (pl.life - life).toNat effCause
          (g.record (GameEvent.life g.turnNumber p lossAmt false (cause := lossCause))).logMsg msg
      else
        g.logMsg msg

/-- If a shuffle is waiting for a `--norandom` result, leave it. Otherwise
run a stored life-gain after-action. -/
def continueIfShuffled (g : Game) : Game :=
  match g.pendingRandom? with
  | some _ => g
  | none =>
    let after := g.afterRandom
    let g := g.change (.afterRandom .none)
    match after with
    | .gainLife p n => g.gainLife p n
    | other => g.change (.afterRandom other)

/-- Total unprevented damage dealt across all recipients in `g.events[startIdx:]`
(CR 120.2 / 615.6). -/
def damageDealtSince (g : Game) (startIdx : Nat) : Nat := Id.run do
  let mut total : Nat := 0
  for i in [startIdx : g.events.size] do
    if let some ev := g.events[i]? then
      if let .rules (.damage (.dealt pkts)) := ev.change then
        for pkt in pkts do
          total := total + pkt.amount
  return total

/-- Total damage dealt to permanent `oid` recorded in `g.events[startIdx:]`
(CR 120.2 / 120.10). -/
def damageDealtToPermanentSince (g : Game) (oid : ObjectId) (startIdx : Nat) : Nat := Id.run do
  let mut total : Nat := 0
  for i in [startIdx : g.events.size] do
    if let some ev := g.events[i]? then
      if let .rules (.damage (.dealt pkts)) := ev.change then
        for pkt in pkts do
          match pkt.recipient with
          | .permanent eo | .battle eo =>
            if eo.id == some oid then total := total + pkt.amount
          | .player _ => pure ()
  return total

/-- Lethal damage threshold of `o` before dealing damage (CR 120.4a / 702.2c;
ruling 790): remaining toughness for a creature (0 if already dealt deathtouch
damage since the last SBA check, or capped at 1 when the incoming damage source
has deathtouch), loyalty for a planeswalker, and the greater of the two when it
is both. -/
def lethalDamageThreshold (g : Game) (o : GameObject) (deathtouch : Bool := false) : Nat :=
  let creatureLethal :=
    if g.isCreature o then
      if g.deathtouchDealtSinceLastSba o.id then 0
      else
        let rem := (g.lethalDamageStat o - o.status.damage).toNat
        if deathtouch then Nat.min rem 1 else rem
    else 0
  let loyalty := if g.isPlaneswalker o then o.status.loyaltyCounters else 0
  Nat.max creatureLethal loyalty

end Game
end Mtg.Engine
