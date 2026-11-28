import Mtg.Engine.Game.ActivationCosts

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
  match g.currentInterpWait?.bind (fun st => st.ctx.sourceId.bind g.damageSourceById?) with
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
    |>.orElse (fun _ => g.currentInterpWait?.bind (·.ctx.sourceId))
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

/-- True when all damage that would be dealt to `o` is prevented. -/
def preventsAllDamageTo (g : Game) (o : GameObject) : Bool :=
  let selfPrev :=
    let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
    (g.staticAbilities o).any fun ab =>
      ab.anyReplacement fun cond? sp =>
        match sp with
        | .preventDamage .self none => cond?.all (EvalExpr.evalCondition g env)
        | _ => false
  let peerPrev :=
    g.battlefield.any fun src =>
      let env : EvalEnv := { controller := (g.controllerOf src).getD src.owner, sourceId := some src.id }
      (g.staticAbilities src).any fun ab =>
        ab.anyReplacement fun cond? sp =>
          match sp with
          | .preventDamage (.matching sc) none =>
            cond?.all (EvalExpr.evalCondition g env) &&
              EvalExpr.evalObjectPred g env (.live o) sc.pred
          | _ => false
  selfPrev || peerPrev ||
  g.activeEffects.any (fun (_, eff) =>
    match eff with
    | .prevention spec d =>
      g.durationActive d &&
        match spec.kind with
        | .preventAllDamageToPermanent tid => tid == o.id
        | _ => false
    | _ => false)

/-- Result of running the CR 616.1 replacement and prevention loop on proposed damage. -/
structure DamageReplacementResult where
  amount : Int
  prevented : Bool := false
  preventedAmount : Nat := 0
  shieldRemoved : Bool := false
  shieldRemoveCause : Option EventCause := none
  applied : Array ReplacementId := #[]
  cause : Option EventCause := none
  choice? : Option (PlayerId × Array ReplacementId) := none
deriving Repr, Inhabited, BEq

/-- True when a `.shield` counter was already removed from `oid` earlier in the
currently open combat-damage batch (CR 510.2 / 122.1c). -/
def shieldRemovedInCurrentCombatBatch (g : Game) (oid : ObjectId) : Bool :=
  match g.currentBatch with
  | some (bid, _) =>
    g.events.any (fun e =>
      e.batch == some bid &&
        match e.change with
        | .rules (.permanent (.counters (.object eo) .shield (.removed _) _)) =>
          eo.id == some oid
        | _ => false)
  | none => false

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
    (cause : Option EventCause := none) : DamageReplacementResult := Id.run do
  if n <= 0 then
    return { amount := n, applied := applied, cause := cause }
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
    return { amount := 0, prevented := true, applied := applied, cause := cause }
  -- Unpreventable damage to a permanent with a shield counter still removes a
  -- shield counter via its replacement effect without preventing the damage (CR 122.1c).
  -- In a simultaneous combat-damage batch (CR 510.2 / 122.1c), a single shield
  -- counter removed earlier in the batch prevents all remaining preventable
  -- combat damage to that permanent without removing a second shield counter.
  let alreadyRemovedShield : Bool :=
    combat && recipientPerm?.any (fun o => g.shieldRemovedInCurrentCombatBatch o.id)
  let mut shieldRemoved := false
  let mut shieldRemoveCause : Option EventCause := none
  let mut curAmount := n
  let mut curApplied := applied
  let mut curCause := cause
  let mut curOrder := g.replacementOrder
  let mut choice? : Option (PlayerId × Array ReplacementId) := none
  let mut prevented := false
  let mut preventedAmt : Nat := 0
  if unpreventable then
    if let some o := recipientPerm? then
      if o.status.shield > 0 && !alreadyRemovedShield then
        let sid : ReplacementId := { kind := .shieldCounterPreventDamage, object := some o.id }
        curApplied := curApplied.push sid
        shieldRemoved := true
        shieldRemoveCause := g.wrapReplacedCause sid curCause (g.controllerOf o)
        curCause := shieldRemoveCause
  let effSrc? : Option GameObject :=
    src?.orElse (fun _ => g.damageSourceObjFromSnapshot? srcEvent?)
  let mut fuel := 32
  while fuel > 0 do
    fuel := fuel - 1
    if curAmount <= 0 then
      fuel := 0
    else
      let mut items : Array ReplacementOrPrevention := #[]
      -- 1. Preventions (when damage is preventable)
      if !unpreventable then
        if let some o := recipientPerm? then
          match effSrc? with
          | some src =>
            if g.protectedFrom o src then
              items := items.push (.prevention {
                id := { kind := .protectionPreventDamage, object := some o.id }
                source := some o.id
                controller := g.controllerOf o
                affectedPlayer := affected
                kind := .protectionPreventDamage o.id src.id
              })
          | none =>
            if (g.effectiveKeywords o).contains (.protection .everything) then
              items := items.push (.prevention {
                id := { kind := .protectionPreventDamage, object := some o.id }
                source := some o.id
                controller := g.controllerOf o
                affectedPlayer := affected
                kind := .protectionPreventDamage o.id noSourceSentinelId
              })
          let oSelfPrevent :=
            let oEnv : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
            (g.staticAbilities o).any fun ab =>
              ab.anyReplacement fun cond? sp =>
                match sp with
                | .preventDamage .self none => cond?.all (EvalExpr.evalCondition g oEnv)
                | _ => false
          if oSelfPrevent then
            items := items.push (.prevention {
              id := { kind := .preventAllDamageToThis, object := some o.id }
              source := some o.id
              controller := g.controllerOf o
              affectedPlayer := affected
              kind := .preventAllDamageToPermanent o.id
            })
          for psrc in g.battlefield do
            let pEnv : EvalEnv := { controller := (g.controllerOf psrc).getD psrc.owner, sourceId := some psrc.id }
            let preventsPeer :=
              (g.staticAbilities psrc).any fun ab =>
                ab.anyReplacement fun cond? sp =>
                  match sp with
                  | .preventDamage (.matching sc) none =>
                    cond?.all (EvalExpr.evalCondition g pEnv) &&
                      EvalExpr.evalObjectPred g pEnv (.live o) sc.pred
                  | _ => false
            if preventsPeer then
              items := items.push (.prevention {
                id := { kind := .preventAllDamageToPermanent, object := some psrc.id }
                source := some psrc.id
                controller := g.controllerOf psrc
                affectedPlayer := affected
                kind := .preventAllDamageToPermanent o.id
              })
          let shieldId : ReplacementId := { kind := .shieldCounterPreventDamage, object := some o.id }
          if (o.status.shield > 0 || alreadyRemovedShield) && !shieldRemoved &&
              !curApplied.contains shieldId then
            items := items.push (.prevention {
              id := shieldId
              source := some o.id
              controller := g.controllerOf o
              affectedPlayer := affected
              kind := .shieldCounterPreventDamage o.id
            })
        if let some pid := recipientPlayer? then
          if g.protectionFromEverything pid then
            items := items.push (.prevention {
              id := { kind := .protectionFromEverythingPlayer, player := some pid }
              source := none
              controller := some pid
              affectedPlayer := pid
              kind := .protectionFromEverythingPlayer pid
            })
          for em in g.objects do
            if (em.isOnBattlefield || (em.zone == .command && (g.baseCard em).types.isEmpty)) &&
                g.permanentGrantsPlayerProtectionFrom em pid effSrc? then
              items := items.push (.prevention {
                id := { kind := .protectionPreventDamage, grantor := some em.id, player := some pid }
                source := some em.id
                controller := g.controllerOf em
                affectedPlayer := pid
                kind := .protectionFromEverythingPlayer pid
              })
          for (_, eff) in g.activeEffects do
            match eff with
            | .playerRule p (.protectionFrom q srcId? ctrl?) d =>
              if p == pid && q != .everything && g.durationActive d &&
                  g.playerProtectionRuleMatches pid q srcId? ctrl? effSrc? then
                let rid : ReplacementId :=
                  { kind := .protectionPreventDamage, grantor := srcId?, player := some pid }
                if !items.any (fun it => it.replacementId == rid) then
                  items := items.push (.prevention {
                    id := rid
                    source := srcId?
                    controller := ctrl?.orElse (fun _ => some pid)
                    affectedPlayer := pid
                    kind := .protectionFromEverythingPlayer pid
                  })
            | _ => pure ()
        for (_, eff) in g.activeEffects do
          match eff with
          | .prevention spec d =>
            if g.durationActive d then
              let matchesTarget : Bool :=
                match spec.kind with
                | .preventAllDamageToPermanent tid =>
                  recipientPerm?.any (·.id == tid)
                | .preventAllDamageFromSource sid =>
                  effSrc?.any (fun s => s.id != noSourceSentinelId && s.id == sid)
                | .protectionPreventDamage tid sid =>
                  recipientPerm?.any (·.id == tid) &&
                    effSrc?.any (fun s => s.id != noSourceSentinelId && s.id == sid)
                | .protectionFromEverythingPlayer pid
                | .preventAllDamageToPlayer pid =>
                  recipientPlayer? == some pid
                | .shieldCounterPreventDamage tid =>
                  recipientPerm?.any (fun o => o.id == tid && (o.status.shield > 0 || alreadyRemovedShield)) &&
                    !shieldRemoved && !curApplied.contains spec.id
              if matchesTarget then
                let ctrl := spec.controller.orElse (fun _ => spec.source.bind g.findObject? |>.bind g.controllerOf)
                items := items.push (.prevention { spec with controller := ctrl, affectedPlayer := affected })
          | _ => pure ()
      -- 2. Damage-increasing and damage-multiplying replacements (CR 614.1a / 616.1)
      if let some src := effSrc? then
        for o in g.battlefield do
          let srcCtrl := (g.controllerOf o).getD o.owner
          let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
          for ab in g.staticAbilities o do
            match ab with
            | .replacement cond? spec =>
              if cond?.all (EvalExpr.evalCondition g env) then
                for sp in spec.flatten do
                  match sp with
                  | .modifyDamage sourceScope noncombatOnly recipient mult addExpr =>
                    if !noncombatOnly || !combat then
                      let srcMatches : Bool :=
                        if StaticAbility.isScopeEquippedCreature sourceScope then
                          o.attachedTo == some src.id
                        else if StaticAbility.isScopeSelf sourceScope then
                          src.id == o.id
                        else
                          let srcView : ObjectView :=
                            if src.isLkiSnapshot then .lki (g.snapshot src) else .live src
                          EvalExpr.evalObjectPred g env srcView sourceScope.pred
                      let recMatches : Bool :=
                        match recipient with
                        | .any => true
                        | .player pf =>
                          recipientPlayer?.any (EvalExpr.matchesPlayerFilter g env pf)
                        | .object of =>
                          recipientPerm?.any (fun perm => EvalExpr.evalObjectPred g env (.live perm) of.pred)
                        | .playerOrObject pf of =>
                          recipientPlayer?.any (EvalExpr.matchesPlayerFilter g env pf) ||
                            recipientPerm?.any (fun perm => EvalExpr.evalObjectPred g env (.live perm) of.pred)
                      if srcMatches && recMatches then
                        if mult > 1 then
                          let rk : ReplacementEffectKind :=
                            if StaticAbility.isScopeEquippedCreature sourceScope && mult == 2 then
                              .equippedDealsDoubleDamage
                            else .multiplyDamage
                          items := items.push (.replacement {
                            id := { kind := rk, object := some o.id }
                            source := some o.id
                            controller := some srcCtrl
                            affectedPlayer := affected
                            kind := .multiplyDamage (some src.id) mult
                          })
                        else
                          let bonus := (EvalExpr.evalValue g env addExpr).toNat
                          if bonus > 0 then
                            let rk : ReplacementEffectKind :=
                              if addExpr == .objectStat .power .this then
                                .noncombatDamagePlusSourcePower
                              else if addExpr == .const 1 && noncombatOnly then
                                .noncombatDamagePlusOne
                              else .addNoncombatDamage
                            items := items.push (.replacement {
                              id := { kind := rk, object := some o.id }
                              source := some o.id
                              controller := some srcCtrl
                              affectedPlayer := affected
                              kind := .addNoncombatDamage (some src.id) bonus
                            })
                  | _ => pure ()
            | _ => pure ()
      for (_, eff) in g.activeEffects do
        match eff with
        | .replacement spec d =>
          if g.durationActive d then
            match spec.kind with
            | .addNoncombatDamage sid bonus =>
              if !combat && (sid.isNone || effSrc?.any (fun s => some s.id == sid)) && bonus > 0 then
                items := items.push (.replacement { spec with affectedPlayer := affected })
            | .multiplyDamage sid _ =>
              if sid.isNone || effSrc?.any (fun s => some s.id == sid) then
                items := items.push (.replacement { spec with affectedPlayer := affected })
            | _ => pure ()
        | _ => pure ()
      let candidates := items.map ReplacementOrPrevention.toCandidate
      match g.selectNextReplacementStep candidates curApplied curOrder with
      | .none => fuel := 0
      | .needChoice chooser choices ord' =>
        curOrder := ord'
        choice? := some (chooser, choices)
        fuel := 0
      | .chosen chosen ord' =>
        curOrder := ord'
        match items.find? (fun it => it.replacementId == chosen.id) with
        | none => fuel := 0
        | some (.prevention pspec) =>
          curApplied := curApplied.push chosen.id
          curCause := g.wrapReplacedCause chosen.id curCause (some affected)
          if curAmount > 0 then
            preventedAmt := preventedAmt + curAmount.toNat
          curAmount := 0
          prevented := true
          match pspec.kind with
          | .shieldCounterPreventDamage _ =>
            if !alreadyRemovedShield then
              shieldRemoved := true
              shieldRemoveCause := curCause
          | _ => pure ()
        | some (.replacement rspec) =>
          curApplied := curApplied.push chosen.id
          curCause := g.wrapReplacedCause chosen.id curCause (some affected)
          match rspec.kind with
          | .addNoncombatDamage _ bonus =>
            curAmount := curAmount + Int.ofNat bonus
          | .multiplyDamage _ factor =>
            curAmount := curAmount * Int.ofNat factor
          | _ => pure ()
  return {
    amount := curAmount
    prevented := prevented
    preventedAmount := preventedAmt
    shieldRemoved := shieldRemoved
    shieldRemoveCause := shieldRemoveCause
    applied := curApplied
    cause := curCause
    choice? := choice?
  }

def markDamageOn (g : Game) (o : GameObject) (n : Int) (msg : String)
    (deathtouch := false) (combat := false) (unpreventable := false)
    (source : Option EventObject := none)
    (sourceObj : Option GameObject := none)
    (replaced : Option DamageReplacementResult := none)
    (applied : Array ReplacementId := #[])
    (consumeOrder : Bool := true)
    (cause : Option EventCause := none)
    (deferPlayFromExileLogs : Bool := false)
    (skipReplace : Bool := false)
    (fromEventIdx? : Option Nat := none) : Game :=
  let srcSnap :=
    (source.map g.refreshOrKeepDamageSnapshot)
      |>.orElse (fun _ => sourceObj.map g.snapshotDamageSource)
      |>.orElse (fun _ => g.resolvingDamageSourceEvent?)
  let finishDeferred (g : Game) : Game :=
    match fromEventIdx? with
    | some idx =>
      if !deferPlayFromExileLogs then
        if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
          g.chainPendingReplacement (.finishPostStep (.emitExpiredPlayFromExileFrom idx))
        else emitExpiredPlayFromExileLogsLazy (fun _ => g.mkHistoricalGameAt idx) g idx
      else g
    | none => g
  if !skipReplace && replaced.isNone &&
      (g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false)) then
    g.chainPendingReplacement
      (.markDamageOn o.id n.toNat msg deathtouch srcSnap combat unpreventable cause
        deferPlayFromExileLogs skipReplace fromEventIdx?)
  else if !o.isOnBattlefield then finishDeferred g
  else
  let src? :=
    sourceObj.orElse (fun _ => g.damageSourceObjFromSnapshot? srcSnap)
      |>.orElse (fun _ => g.resolvingMovedDamageSource?)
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
      (.markDamageOn o.id n.toNat msg deathtouch srcSnap combat unpreventable cause
        deferPlayFromExileLogs skipReplace fromEventIdx?)
  | none =>
  let g := if consumeOrder then g.consumeReplacementOrder rep.applied else g
  let srcEvent : EventObject :=
    let base := srcSnap.getD default
    { base with keywords := if deathtouch then KeywordAbility.add base.keywords Keyword.deathtouch else base.keywords }
  if n > 0 && !unpreventable && rep.prevented && !rep.shieldRemoved then
    let g :=
      if rep.preventedAmount > 0 then
        let prevCause :=
          g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
            (fallbackCtrl := (src?.bind g.controllerOf).orElse (fun _ => g.controllerOf o))
        g.record (GameEvent.damagePrevented g.turnNumber srcEvent (.permanent (g.snapshot o))
          rep.preventedAmount prevCause)
      else g
    finishDeferred (g.logMsg s!"Damage that would be dealt to {g.name o} is prevented")
  else
  let cause := rep.cause
  let defaultCause :=
    cause.orElse (fun _ =>
      if n <= 0 then none
      else g.currentResolvingContext?.map fun (src, ctrl) => .oneShotEffect none src ctrl)
  g.withBatch defaultCause fun g =>
  let hasHealsOther (g : Game) (target : GameObject) : Bool :=
    let oEnv : EvalEnv := { controller := (g.controllerOf target).getD target.owner, sourceId := some target.id }
    (g.staticAbilities target).any fun ab =>
      ab.anyReplacement fun cond? sp =>
        match sp with
        | .healOtherDamageWhenDealt .self => cond?.all (EvalExpr.evalCondition g oEnv)
        | _ => false
  let dmgCause :=
    g.resolveOptionalCause cause (fallbackSrc := srcEvent.id) (fallbackCtrl := src?.bind g.controllerOf)
  let shieldCause :=
    g.resolveOptionalCause rep.shieldRemoveCause (fallbackCtrl := g.controllerOf o)
  let o := g.findObject? o.id |>.getD o
  let oName := g.name o
  let ctrl := g.controllerOf o
  if n > 0 && rep.shieldRemoved && !unpreventable then
    let g :=
      if rep.preventedAmount > 0 then
        g.record (GameEvent.damagePrevented g.turnNumber srcEvent (.permanent (g.snapshot o))
          rep.preventedAmount shieldCause)
      else g
    let g := g.recordRemoveCounters o.id .shield 1 (byPlayer := ctrl) (noActor := ctrl.isNone)
      (cause := some shieldCause) (deferPlayFromExileLogs := deferPlayFromExileLogs || fromEventIdx?.isSome)
    finishDeferred (g.logMsg s!"A shield counter is removed from {oName} instead of damage")
  else if n > 0 && rep.shieldRemoved && unpreventable then
    let hitFromIdx := fromEventIdx?.getD g.events.size
    let ownHitDefer := !deferPlayFromExileLogs
    let g := g.recordRemoveCounters o.id .shield 1 (byPlayer := ctrl) (noActor := ctrl.isNone)
      (cause := some shieldCause) (deferPlayFromExileLogs := true)
    let g := g.logMsg s!"A shield counter is removed from {oName} (unpreventable damage)"
    let amt := rep.amount.toNat
    if g.sbaPaused then
      if amt > 0 then
        g.chainPendingReplacement
          (.markDamageOn o.id amt msg deathtouch srcSnap combat unpreventable (some dmgCause)
            deferPlayFromExileLogs true (if ownHitDefer then some hitFromIdx else fromEventIdx?))
      else if ownHitDefer then
        g.chainPendingReplacement (.finishPostStep (.emitExpiredPlayFromExileFrom hitFromIdx))
      else g
    else
      let g :=
        match g.findObject? o.id with
        | some marked =>
          if marked.isOnBattlefield then
            let g :=
              if amt > 0 then
                let g :=
                  if hasHealsOther g marked then
                    g.record (GameEvent.damageMarkedCleared g.turnNumber #[marked.id] (cause := dmgCause))
                  else g
                let marked := g.findObject? marked.id |>.getD marked
                let happened := GameEvent.damaged g.turnNumber srcEvent (g.snapshot marked) amt combat (cause := dmgCause)
                let g := g.record happened
                let g :=
                  if g.isCreature marked then
                    g.record (GameEvent.damageMarked g.turnNumber marked.id amt (cause := dmgCause))
                  else g
                match g.findObject? o.id with
                | some cur =>
                  if cur.isOnBattlefield && g.isPlaneswalker cur then
                    let lose := min amt (cur.status.counterCount .loyalty)
                    if lose > 0 then
                      g.recordRemoveCounters cur.id .loyalty lose (noActor := true) (cause := some dmgCause)
                        (deferPlayFromExileLogs := true)
                    else g
                  else g
                | none => g
              else g
            if amt > 0 && !msg.isEmpty then g.logMsg msg else g
          else g
        | none => g
      if ownHitDefer then
        if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
          g.chainPendingReplacement (.finishPostStep (.emitExpiredPlayFromExileFrom hitFromIdx))
        else emitExpiredPlayFromExileLogsLazy (fun _ => g.mkHistoricalGameAt hitFromIdx) g hitFromIdx
      else g
  else
  -- CR 120.3c / 120.3e: damage dealt to a creature is marked on it; damage
  -- dealt to a planeswalker removes up to its remaining loyalty counters.
  let n := rep.amount
  let amt := n.toNat
  let g :=
    if n > 0 then
      let g :=
        if hasHealsOther g o then
          g.record (GameEvent.damageMarkedCleared g.turnNumber #[o.id] (cause := dmgCause))
        else g
      let o := g.findObject? o.id |>.getD o
      let happened := GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
      let g := g.record happened
      let g :=
        if g.isCreature o then
          g.record (GameEvent.damageMarked g.turnNumber o.id amt (cause := dmgCause))
        else g
      match g.findObject? o.id with
      | some cur =>
        if cur.isOnBattlefield && g.isPlaneswalker cur then
          let lose := min amt (cur.status.counterCount .loyalty)
          if lose > 0 then
            g.recordRemoveCounters cur.id .loyalty lose (noActor := true) (cause := some dmgCause)
              (deferPlayFromExileLogs := deferPlayFromExileLogs || fromEventIdx?.isSome)
          else g
        else g
      | none => g
    else g
  let g := if amt > 0 && !msg.isEmpty then g.logMsg msg else g
  finishDeferred g

/-- Increase `p`'s life total (CR 119.3), running the CR 616.1 replacement loop
for any active `.modifyLifeGain` replacement effects. Gaining 0 life does
nothing (CR 119.9). -/
def gainLife (g : Game) (p : PlayerId) (n : Nat)
    (cause : Option EventCause := none) : Game :=
  if g.sbaPaused then
    g.chainPendingReplacement (.gainLife p n cause)
  else if !g.stillInGame p then g
  else
  let propCause := g.resolveOptionalCause cause (fallbackCtrl := some p)
  let proposed := GameEvent.life g.turnNumber p n true (cause := propCause)
  let cantGain :=
    g.battlefield.any fun o =>
      let srcCtrl := (g.controllerOf o).getD o.owner
      g.stillInGame srcCtrl &&
        let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
        (g.staticAbilities o).any fun ab =>
          ab.anyRule fun cond? r =>
            match r with
            | .player (.cantGainLife who) =>
              cond?.all (EvalExpr.evalCondition g env) &&
                EvalExpr.matchesPlayerFilter g env who p
            | _ => false
  if n == 0 || !proposed.watches .wouldGainLife then g
  else if cantGain then
    g.logMsg s!"{(g.player p).name} can't gain life"
  else
    let pl := g.player p
    if g.lifeLocked p || g.lifeCantChange p then
      g.logMsg s!"{pl.name}'s life total can't change"
    else
      let (finalN, applied, cause', choice?) :
          Nat × Array ReplacementId × Option EventCause × Option (PlayerId × Array ReplacementId) := Id.run do
        let mut curN := n
        let mut curApplied : Array ReplacementId := #[]
        let mut curCause := cause
        let mut curOrder := g.replacementOrder
        let mut choice? : Option (PlayerId × Array ReplacementId) := none
        let mut fuel := 32
        while fuel > 0 do
          fuel := fuel - 1
          if curN == 0 then
            fuel := 0
          else
            let mut specs : Array (ReplacementSpec × Nat × Nat) := #[]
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
                            specs := specs.push (
                              { id := rid
                                source := some o.id
                                controller := some srcCtrl
                                affectedPlayer := p
                                kind := .modifyLifeGain p add mult }, add, mult)
                        | _ => pure ()
                  | _ => pure ()
            for (_, eff) in g.activeEffects do
              match eff with
              | .replacement spec d =>
                if g.durationActive d then
                  match spec.kind with
                  | .modifyLifeGain who add mult =>
                    if who == p then specs := specs.push ({ spec with affectedPlayer := p }, add, mult)
                  | _ => pure ()
              | _ => pure ()
            let candidates := specs.map (fun (s, _, _) => (ReplacementOrPrevention.replacement s).toCandidate)
            match g.selectNextReplacementStep candidates curApplied curOrder with
            | .none => fuel := 0
            | .needChoice chooser choices ord' =>
              curOrder := ord'
              choice? := some (chooser, choices)
              fuel := 0
            | .chosen chosen ord' =>
              curOrder := ord'
              match specs.find? (fun (s, _, _) => s.id == chosen.id) with
              | none => fuel := 0
              | some (_, add, mult) =>
                curN := curN * mult + add
                curApplied := curApplied.push chosen.id
                curCause := g.wrapReplacedCause chosen.id curCause (some p)
        return (curN, curApplied, curCause, choice?)
      match choice? with
      | some (chooser, choices) =>
        g.promptChooseReplacement chooser choices (.gainLife p n cause)
      | none =>
        let g := g.consumeReplacementOrder applied
        if finalN == 0 then g
        else
          let before := pl.life
          let finalCause := g.resolveOptionalCause cause' (fallbackCtrl := some p)
          let happened := GameEvent.life g.turnNumber p finalN true (cause := finalCause)
          (g.record happened).logMsg
            s!"{pl.name} gains {finalN} life ({before + (finalN : Int)} life)"

/-- Deal `n` damage to a creature and log the generic “is dealt” message. -/
def dealDamageToPermanent (g : Game) (o : GameObject) (n : Int)
    (source : Option EventObject := none)
    (cause : Option EventCause := none)
    (suppressLifelink : Bool := false)
    (deferPlayFromExileLogs : Bool := false) : Game :=
  let srcEvent? :=
    (source.map g.refreshOrKeepDamageSnapshot).orElse (fun _ => g.resolvingDamageSourceEvent?)
  if g.sbaPaused then
    g.chainPendingReplacement
      (.dealDamageToPermanent o.id n.toNat srcEvent? cause suppressLifelink deferPlayFromExileLogs)
  else
  let srcObj? :=
    (g.damageSourceObjFromSnapshot? srcEvent?).orElse (fun _ => g.resolvingMovedDamageSource?)
  let rep :=
    g.replaceDamage n (src? := srcObj?) (srcEvent? := srcEvent?) (recipientPerm? := some o)
      (cause := cause)
  match rep.choice? with
  | some (chooser, choices) =>
    g.promptChooseReplacement chooser choices
      (.dealDamageToPermanent o.id n.toNat srcEvent? cause suppressLifelink deferPlayFromExileLogs)
  | none =>
    let g := g.consumeReplacementOrder rep.applied
    let dealtAmt := rep.amount
    let prevented := rep.prevented || g.preventsAllDamageTo o || o.status.shield > 0
    let defaultCause :=
      cause.orElse (fun _ =>
        if dealtAmt <= 0 && !rep.shieldRemoved then none
        else g.currentResolvingContext?.map fun (ctxSrc, ctrl) =>
          .oneShotEffect none
            (ctxSrc.orElse (fun _ => srcEvent?.bind (·.id)))
            (ctrl.orElse (fun _ => srcEvent?.bind (·.controller))))
    g.withBatch defaultCause fun g =>
    let g :=
      g.markDamageOn o n s!"{g.name o} is dealt {dealtAmt} damage"
        (source := srcEvent?) (sourceObj := srcObj?) (replaced := some rep) (cause := cause)
        (deferPlayFromExileLogs := deferPlayFromExileLogs)
    if suppressLifelink then g
    else
      let dmgCause :=
        g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent?.bind (·.id))
          (fallbackCtrl := (srcObj?.bind g.controllerOf).orElse (fun _ => srcEvent?.bind (·.controller)))
      -- CR 702.15b: damage dealt by a source with lifelink.
      let lifelinkCtrl? : Option PlayerId :=
        match (srcEvent?.bind (·.id)).bind g.findObject? |>.filter (·.isOnBattlefield) with
        | some liveSrc =>
          if g.hasLifelink liveSrc then g.controllerOf liveSrc else none
        | none =>
          srcEvent?.bind (fun src => if src.hasLifelink then src.controller else none)
      match lifelinkCtrl? with
      | some c =>
        if dealtAmt > 0 && !prevented then g.gainLife c dealtAmt.toNat (cause := some dmgCause) else g
      | none => g

/-- Deal `n` damage from a named source (fight, dies trigger, blocked trigger). -/
def dealDamageFrom (g : Game) (sourceName : String) (o : GameObject) (n : Int)
    (deathtouch := false) (source : Option GameObject := none)
    (sourceSnap : Option EventObject := none)
    (cause : Option EventCause := none)
    (suppressLifelink : Bool := false)
    (deferPlayFromExileLogs : Bool := false) : Game :=
  let resolvedSrc? :=
    source.orElse (fun _ => g.damageSourceObjFromSnapshot? sourceSnap)
      |>.orElse (fun _ => g.resolvingMovedDamageSource?)
  if g.sbaPaused then
    let srcEvent? :=
      (sourceSnap.map g.refreshOrKeepDamageSnapshot)
        |>.orElse (fun _ => resolvedSrc?.map g.snapshotDamageSource)
    g.chainPendingReplacement
      (.dealDamageFrom sourceName srcEvent? o.id n.toNat deathtouch cause suppressLifelink deferPlayFromExileLogs)
  else
  match resolvedSrc? with
  | some src =>
    let srcSnap :=
      (sourceSnap.map g.refreshOrKeepDamageSnapshot).getD (g.snapshotDamageSource src)
    let rep :=
      g.replaceDamage n (src? := some src) (srcEvent? := some srcSnap)
        (recipientPerm? := some o) (cause := cause)
    match rep.choice? with
    | some (chooser, choices) =>
      g.promptChooseReplacement chooser choices
        (.dealDamageFrom sourceName (some srcSnap) o.id n.toNat deathtouch cause suppressLifelink deferPlayFromExileLogs)
    | none =>
      let g := g.consumeReplacementOrder rep.applied
      if rep.prevented && !rep.shieldRemoved && !g.preventsAllDamageTo o then
        let g :=
          if rep.preventedAmount > 0 then
            let isLive := (g.findLiveSourceObject? src.id).isSome
            let srcEvent := if isLive then g.snapshot src else srcSnap
            let prevCause :=
              g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
                (fallbackCtrl := (if isLive then g.controllerOf src else srcEvent.controller).orElse (fun _ => g.controllerOf o))
            g.record (GameEvent.damagePrevented g.turnNumber srcEvent (.permanent (g.snapshot o))
              rep.preventedAmount prevCause)
          else g
        g.logMsg s!"damage from {g.name src} is prevented"
      else
        let dealtAmt := rep.amount
        let prevented := rep.prevented || g.preventsAllDamageTo o || o.status.shield > 0
        let isLive := (g.findLiveSourceObject? src.id).isSome
        let srcCtrl? := if isLive then g.controllerOf src else srcSnap.controller
        let defaultCause :=
          cause.orElse (fun _ =>
            if dealtAmt <= 0 && !rep.shieldRemoved then none
            else g.currentResolvingContext?.map fun (ctxSrc, ctrl) =>
              .oneShotEffect none
                (ctxSrc.orElse (fun _ => some src.id))
                (ctrl.orElse (fun _ => srcCtrl?)))
        g.withBatch defaultCause fun g =>
        let liveSrc? := (g.findObject? src.id).filter (·.isOnBattlefield)
        let srcEvent :=
          match liveSrc? with
          | some liveSrc => g.snapshot liveSrc
          | none => srcSnap
        let hasDt :=
          match liveSrc? with
          | some liveSrc => g.hasDeathtouch liveSrc
          | none => srcEvent.hasDeathtouch
        let hasLl :=
          match liveSrc? with
          | some liveSrc => g.hasLifelink liveSrc
          | none => srcEvent.hasLifelink
        let ctrl? :=
          match liveSrc? with
          | some liveSrc => g.controllerOf liveSrc
          | none => srcEvent.controller
        let g :=
          g.markDamageOn o n s!"{sourceName} deals {dealtAmt} damage to {g.name o}"
            (deathtouch || hasDt) (source := some srcEvent)
            (sourceObj := liveSrc?.orElse (fun _ => some src)) (replaced := some rep) (cause := rep.cause)
            (deferPlayFromExileLogs := deferPlayFromExileLogs)
        if suppressLifelink then g
        else
          let dmgCause :=
            g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id) (fallbackCtrl := ctrl?)
          -- CR 702.15b: damage dealt by a source with lifelink.
          let lifelinkCtrl? : Option PlayerId :=
            match (g.findObject? src.id).filter (·.isOnBattlefield) with
            | some liveSrc => if g.hasLifelink liveSrc then g.controllerOf liveSrc else none
            | none => if hasLl then ctrl? else none
          match lifelinkCtrl? with
          | some c =>
            if dealtAmt > 0 && !prevented then g.gainLife c dealtAmt.toNat (cause := some dmgCause) else g
          | none => g
  | none =>
    let srcEvent? := sourceSnap.map g.refreshOrKeepDamageSnapshot
    let rep := g.replaceDamage n (srcEvent? := srcEvent?) (recipientPerm? := some o) (cause := cause)
    match rep.choice? with
    | some (chooser, choices) =>
      g.promptChooseReplacement chooser choices
        (.dealDamageFrom sourceName srcEvent? o.id n.toNat deathtouch cause suppressLifelink deferPlayFromExileLogs)
    | none =>
      let g := g.consumeReplacementOrder rep.applied
      if rep.prevented && !rep.shieldRemoved && !g.preventsAllDamageTo o then
        let g :=
          if rep.preventedAmount > 0 then
            let prevSrc := srcEvent?.getD default
            let prevCause :=
              g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent?.bind (·.id))
                (fallbackCtrl := (srcEvent?.bind (·.controller)).orElse (fun _ => g.controllerOf o))
            g.record (GameEvent.damagePrevented g.turnNumber prevSrc (.permanent (g.snapshot o))
              rep.preventedAmount prevCause)
          else g
        g.logMsg s!"damage from {sourceName} is prevented"
      else
        let dealtAmt := rep.amount
        g.markDamageOn o n s!"{sourceName} deals {dealtAmt} damage to {g.name o}" deathtouch
          (source := srcEvent?) (replaced := some rep) (consumeOrder := false) (cause := rep.cause)
          (deferPlayFromExileLogs := deferPlayFromExileLogs)

/-- Deal `n` damage to a player and log the resulting life total (CR 120). -/
def dealDamageToPlayer (g : Game) (pid : PlayerId) (n : Int)
    (preventable := true) (source : Option GameObject := none)
    (sourceSnap : Option EventObject := none)
    (cause : Option EventCause := none)
    (suppressLifelink : Bool := false) : Game :=
  let source :=
    source.orElse (fun _ => g.damageSourceObjFromSnapshot? sourceSnap)
      |>.orElse (fun _ => g.resolvingMovedDamageSource?)
  let srcSnap :=
    (sourceSnap.map g.refreshOrKeepDamageSnapshot)
      |>.orElse (fun _ => source.map g.snapshotDamageSource)
      |>.orElse (fun _ => g.resolvingDamageSourceEvent?)
  let pl := g.player pid
  if g.sbaPaused then
    g.chainPendingReplacement
      (.dealDamageToPlayer pid n.toNat srcSnap (!preventable) cause suppressLifelink)
  else if !g.stillInGame pid then g
  else
  let rep :=
    g.replaceDamage n (src? := source) (srcEvent? := srcSnap) (recipientPlayer? := some pid)
      (unpreventable := !preventable) (cause := cause)
  match rep.choice? with
  | some (chooser, choices) =>
    g.promptChooseReplacement chooser choices
      (.dealDamageToPlayer pid n.toNat srcSnap (!preventable) cause suppressLifelink)
  | none =>
  let g := g.consumeReplacementOrder rep.applied
  let recordPlayerPrevented (g : Game) : Game :=
    if rep.preventedAmount > 0 then
      let srcEvent :=
        ((srcSnap.map g.refreshOrKeepDamageSnapshot)
          |>.orElse (fun _ => source.map g.snapshotDamageSource)
          |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
      let prevCause :=
        g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
          (fallbackCtrl := (source.bind (fun src =>
            if (g.findLiveSourceObject? src.id).isSome then g.controllerOf src else srcEvent.controller)).orElse
            (fun _ => srcEvent.controller.orElse (fun _ => some pid)))
      g.record (GameEvent.damagePrevented g.turnNumber srcEvent (.player pid)
        rep.preventedAmount prevCause)
    else g
  let effSrc? : Option GameObject :=
    source.orElse (fun _ => g.damageSourceObjFromSnapshot? srcSnap)
  if rep.prevented && preventable && g.protectionFromEverything pid &&
      !(source.any (fun src => (g.preventDamageGrantedBy src).any g.grantorStillInPlay)) then
    (recordPlayerPrevented g).logMsg s!"damage to {pl.name} is prevented (protection from everything)"
  else if rep.prevented && preventable &&
      (g.playerProtectedFromStatic pid effSrc? || g.playerProtectedFromRule pid effSrc?) &&
      !(source.any (fun src => (g.preventDamageGrantedBy src).any g.grantorStillInPlay)) then
    (recordPlayerPrevented g).logMsg s!"damage to {pl.name} is prevented (protection)"
  else if (rep.prevented || rep.amount == 0) && source.isSome then
    (recordPlayerPrevented g).logMsg s!"damage from the source is prevented"
  else if rep.prevented then
    (recordPlayerPrevented g).logMsg s!"damage to {pl.name} is prevented"
  else
    let n := rep.amount
    let defaultCause :=
      cause.orElse (fun _ =>
        if n <= 0 then none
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
    let srcEvent :=
      ((srcSnap.map g.refreshOrKeepDamageSnapshot)
        |>.orElse (fun _ => source.map g.snapshotDamageSource)
        |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
    let dmgCause :=
      g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
        (fallbackCtrl := (source.bind (fun src =>
          if (g.findLiveSourceObject? src.id).isSome then g.controllerOf src else srcEvent.controller)).orElse
          (fun _ => srcEvent.controller))
    let happened := GameEvent.damagedPlayer g.turnNumber srcEvent pid n.toNat false (cause := dmgCause)
    let g := if n > 0 then g.record happened else g
    let g :=
      if (g.lifeLocked pid || g.lifeCantChange pid) && n != 0 then
        g.logMsg s!"{pl.name}'s life total can't change"
      else if n > 0 then
        (g.record (GameEvent.life g.turnNumber pid n.toNat false true false (cause := dmgCause))).logMsg
          s!"{pl.name} is dealt {n} damage ({pl.life - n} life)"
      else
        g.logMsg s!"{pl.name} is dealt {n} damage ({pl.life - n} life)"
    if suppressLifelink then g
    else
      -- CR 702.15b: damage dealt by a source with lifelink (including departed LKI, CR 113.7a).
      let lifelinkCtrl? : Option PlayerId :=
        match (source.map (·.id) |>.orElse (fun _ => srcEvent.id)).bind g.findObject? |>.filter (·.isOnBattlefield) with
        | some liveSrc =>
          if g.hasLifelink liveSrc then g.controllerOf liveSrc else none
        | none =>
          if srcEvent.hasLifelink then srcEvent.controller else none
      match lifelinkCtrl? with
      | some c => if n > 0 then g.gainLife c n.toNat (cause := some dmgCause) else g
      | none => g

/-- Aggregate noncombat lifelink life gain across all simultaneous damage events
recorded in `g.events[startIdx:]` (CR 119.9 / 120.3f / 603.2c / 616.1 / 702.15b). -/
def applyAggregatedLifelinkSince (g : Game) (startIdx : Nat)
    (cause : Option EventCause := none) : Game := Id.run do
  if startIdx >= g.events.size then
    return g
  let mut gains : Array (PlayerId × Nat × Option EventCause × Bool) := #[]
  for i in [startIdx : g.events.size] do
    let ev := g.events[i]!
    if let .rules (.damage (.dealt pkts)) := ev.change then
      for pkt in pkts do
        if !pkt.combat && pkt.amount > 0 then
          let lifelinkCtrl? : Option PlayerId :=
            match pkt.source.id.bind g.findObject? |>.filter (·.isOnBattlefield) with
            | some liveSrc =>
              if g.hasLifelink liveSrc then g.controllerOf liveSrc else none
            | none =>
              if pkt.source.hasLifelink then pkt.source.controller else none
          if let some ctrl := lifelinkCtrl? then
            match gains.findIdx? (fun (p, _, _, _) => p == ctrl) with
            | some idx =>
              let (_, prevAmt, prevCause?, allSame) := gains[idx]!
              let sameNow := allSame && prevCause? == ev.cause?
              gains := gains.set! idx (ctrl, prevAmt + pkt.amount, prevCause?, sameNow)
            | none =>
              gains := gains.push (ctrl, pkt.amount, ev.cause?, true)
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
    g.chainPendingReplacement
      (.dealDamageToPlayers players n.toNat srcSnap cause startEventIdx suppressLifelink)
  else
  g.withBatch cause fun g => Id.run do
    let mut g := g
    let sIdx := startEventIdx.getD g.events.size
    let c := cause.orElse (fun _ => g.currentBatch.bind (·.2))
    for i in [0:players.size] do
      let pid := players[i]!
      if g.stillInGame pid then
        g := g.dealDamageToPlayer pid n (source := source) (sourceSnap := srcSnap)
          (cause := c) (suppressLifelink := true)
        if g.sbaPaused then
          let rem := players.extract (i + 1) players.size
          if !rem.isEmpty || !suppressLifelink then
            g := g.chainPendingReplacement
              (.dealDamageToPlayers rem n.toNat srcSnap c (some sIdx) suppressLifelink)
          return g
    if !suppressLifelink then
      g := g.applyAggregatedLifelinkSince sIdx (cause := c)
    return g

/-- Deal `n` damage to each opponent of `controller` under a single shared
`.oneShotEffect` cause when resolving (CR 120 / 610.1). -/
def dealDamageToEachOpponent (g : Game) (controller : PlayerId) (n : Int)
    (source : Option GameObject := none)
    (cause : Option EventCause := none)
    (startEventIdx : Option Nat := none)
    (suppressLifelink : Bool := false) : Game :=
  let source := source.orElse (fun _ => g.resolvingMovedDamageSource?)
  let defaultCause :=
    cause.orElse (fun _ =>
      if n <= 0 && startEventIdx.isNone then none
      else if (g.livingOpponents controller).isEmpty && startEventIdx.isNone then none
      else g.currentResolvingContext?.map fun (ctxSrc, ctrl) =>
        .oneShotEffect none
          (ctxSrc.orElse (fun _ => source.map (·.id)))
          (ctrl.orElse (fun _ => some controller)))
  g.dealDamageToPlayers ((g.livingOpponents controller).map (·.id)) n
    (source := source) (cause := defaultCause)
    (startEventIdx := startEventIdx) (suppressLifelink := suppressLifelink)

/-- Deal this creature's power (or pre-snapshotted `amount`) as damage to `dest` (one side of a fight). -/
def dealFightDamage (g : Game) (src dest : GameObject)
    (cause : Option EventCause := none)
    (amount : Option Nat := none)
    (deferPlayFromExileLogs : Bool := false) : Game :=
  let amt : Int := Int.ofNat (amount.getD (g.power src).toNat)
  g.dealDamageFrom (g.name src) dest amt (source := some src) (cause := cause)
    (deferPlayFromExileLogs := deferPlayFromExileLogs)

/-- Both sides of a fight deal damage simultaneously (CR 701.14a–c): if a
creature fights itself (`src.id == dest.id`), it deals a single `2 * power`
damage event to itself (CR 701.14c); otherwise both creatures' powers are
snapshotted upfront before dealing either side's damage / lifelink (CR 701.14a). -/
def fightCreatures (g : Game) (src dest : GameObject)
    (cause : Option EventCause := none) : Game :=
  if g.sbaPaused then
    g.chainPendingReplacement (.finishPostStep (.fightCreatures src.id dest.id cause))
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
    let fightFromIdx := g.events.size
    if src.id == dest.id then
      let selfAmt := 2 * (g.power src).toNat
      g.dealFightDamage src src (cause := c) (amount := some selfAmt)
    else
      let srcAmt := (g.power src).toNat
      let destAmt := (g.power dest).toNat
      let g := g.dealFightDamage src dest (cause := c) (amount := some srcAmt)
        (deferPlayFromExileLogs := true)
      if g.sbaPaused then
        g.chainPendingReplacement (.dealFightDamage dest.id src.id c (some destAmt) false (some fightFromIdx))
      else
        let g :=
          match g.findObject? dest.id, g.findObject? src.id with
          | some dest, some src =>
            if dest.isOnBattlefield && src.isOnBattlefield && g.isCreature dest && g.isCreature src then
              g.dealFightDamage dest src (cause := c) (amount := some destAmt)
                (deferPlayFromExileLogs := true)
            else g
          | _, _ => g
        if g.sbaPaused then
          g.chainPendingReplacement (.finishPostStep (.emitExpiredPlayFromExileFrom fightFromIdx))
        else
          emitExpiredPlayFromExileLogsLazy (fun _ => g.mkHistoricalGameAt fightFromIdx) g fightFromIdx

/-- Decrease `p`'s life total (CR 119.3). Losing 0 life does nothing
(CR 119.3). Loss of life is not damage (CR 119.3 / 120.3). -/
def loseLife (g : Game) (p : PlayerId) (n : Nat)
    (cause : Option EventCause := none) : Game :=
  if g.sbaPaused then
    if n == 0 then g else g.chainPendingReplacement (.loseLifeAfterDraw p n cause)
  else if n == 0 || !g.stillInGame p then g
  else
    let pl := g.player p
    if g.lifeLocked p || g.lifeCantChange p then
      g.logMsg s!"{pl.name}'s life total can't change"
    else
      let effCause := g.resolveOptionalCause cause (fallbackCtrl := some p)
      (g.record (GameEvent.life g.turnNumber p n false (cause := effCause))).logMsg
        s!"{pl.name} loses {n} life ({pl.life - (n : Int)} life)"

/-- Set `p`'s life total to `life` and log `msg` (CR 119.5): if `life` is
greater than `p`'s current life total, `p` gains the difference via `gainLife`;
if less, `p` loses the difference. -/
def setLife (g : Game) (p : PlayerId) (life : Int) (msg : String)
    (cause : Option EventCause := none) : Game :=
  if g.sbaPaused then
    g.chainPendingReplacement (.setLife p life msg cause)
  else if !g.stillInGame p then g
  else
    let pl := g.player p
    if g.lifeLocked p || g.lifeCantChange p then
      g.logMsg msg
    else if life > pl.life then
      let g := g.gainLife p (life - pl.life).toNat (cause := cause)
      if g.sbaPaused then
        g.chainPendingReplacement (.logMessage msg)
      else
        g.logMsg msg
    else if life < pl.life then
      let effCause := g.resolveOptionalCause cause (fallbackCtrl := some p)
      (g.record (GameEvent.life g.turnNumber p (pl.life - life).toNat false (cause := effCause))).logMsg msg
    else
      g.logMsg msg

/-- Each opponent of `controller` loses `n` life under one shared
`.oneShotEffect` cause when resolving (CR 119.3 / 610.1). -/
def loseLifeEachOpponent (g : Game) (controller : PlayerId) (n : Nat)
    (cause : Option EventCause := none) : Game :=
  let defaultCause :=
    cause.orElse (fun _ =>
      if n == 0 || (g.livingOpponents controller).isEmpty then none
      else g.currentResolvingContext?.map fun (src, ctrl) =>
        .oneShotEffect none src (ctrl.orElse (fun _ => some controller)))
  g.withBatch defaultCause fun g =>
  g.forEachOpponent controller (fun g pid => g.loseLife pid n (cause := cause))

/-- Each opponent of `controller` loses `n` life and `controller` gains `n`
life under one shared `.oneShotEffect` cause when resolving (CR 119 / 610.1). -/
def eachOpponentLosesYouGain (g : Game) (controller : PlayerId) (n : Nat)
    (cause : Option EventCause := none) : Game :=
  let defaultCause :=
    cause.orElse (fun _ =>
      if n == 0 then none
      else g.currentResolvingContext?.map fun (src, ctrl) =>
        .oneShotEffect none src (ctrl.orElse (fun _ => some controller)))
  g.withBatch defaultCause fun g =>
  let g := g.forEachOpponent controller (fun g pid => g.loseLife pid n (cause := cause))
  g.gainLife controller n (cause := cause)

/-- Draw `cards`, then lose `life` (Night's Whisper, MSH draw-and-lose, CR 121.2 / 608.2c):
individual card draws and subsequent life loss remain in separate batches while
sharing one `.oneShotEffect` cause allocated via `allocDelayedCause`. -/
def drawThenLoseLife (g : Game) (p : PlayerId) (cards life : Nat) : Game :=
  let (g, sharedCause?) : Game × Option EventCause :=
    if cards == 0 && life == 0 then (g, none)
    else
      match g.currentBatch with
      | some (_, some (.oneShotEffect (some bid) bsrc bctrl)) =>
        (g, some (.oneShotEffect (some bid) bsrc (bctrl.orElse (fun _ => some p))))
      | _ =>
        let (g, c) := g.allocDelayedCause (some p)
        (g, some c)
  if g.sbaPaused then
    let g := g.chainPendingReplacement (.draw p cards sharedCause?)
    g.chainPendingReplacement (.loseLifeAfterDraw p life sharedCause?)
  else
    let g := g.draw p cards (cause := sharedCause?)
    if g.sbaPaused then
      g.chainPendingReplacement (.loseLifeAfterDraw p life sharedCause?)
    else
      g.loseLife p life (cause := sharedCause?)

/-- If a shuffle is waiting for a `--norandom` result, leave it. Otherwise
run a stored draw or life-gain after-action. -/
def continueIfShuffled (g : Game) : Game :=
  match g.pendingRandom? with
  | some _ => g
  | none =>
    let after := g.afterRandom
    let g := g.change (.afterRandom .none)
    match after with
    | .draw p n => g.draw p n
    | .gainLife p n => g.gainLife p n
    | other => g.change (.afterRandom other)

/-- Deal `n` damage to an already-legal player or permanent target. -/
def dealDamageToTarget (g : Game) (t : Target) (n : Int)
    (source : Option GameObject := none)
    (cause : Option EventCause := none)
    (suppressLifelink : Bool := false) : Game :=
  -- The source is the resolving spell, or the source of the resolving
  -- ability (CR 609.7 / 113.7); departed sources are resolved via LKI inside
  -- `dealDamageToPlayer` / `dealDamageToPermanent` (CR 113.7a).
  let src := source.orElse (fun _ => g.resolvingDamageSource?)
  match t with
  | Target.player pid =>
    g.dealDamageToPlayer pid n (source := src) (cause := cause) (suppressLifelink := suppressLifelink)
  | Target.permanent oid =>
    match g.findObject? oid with
    | some o =>
      match src with
      | some s =>
        g.dealDamageFrom (g.name s) o n (source := some s) (cause := cause) (suppressLifelink := suppressLifelink)
      | none =>
        g.dealDamageToPermanent o n (cause := cause) (suppressLifelink := suppressLifelink)
    | none => g.logMsg "The target is no longer in play"
  | Target.card _ => g.logMsg "The target is no longer legal"

/-- Total unprevented damage dealt across all recipients in `g.events[startIdx:]`
(CR 120.2 / 615.6). -/
def damageDealtSince (g : Game) (startIdx : Nat) : Nat := Id.run do
  let mut total : Nat := 0
  for i in [startIdx : g.events.size] do
    if let .rules (.damage (.dealt pkts)) := g.events[i]!.change then
      for pkt in pkts do
        total := total + pkt.amount
  return total

/-- Total damage dealt to permanent `oid` recorded in `g.events[startIdx:]`
(CR 120.2 / 120.10). -/
def damageDealtToPermanentSince (g : Game) (oid : ObjectId) (startIdx : Nat) : Nat := Id.run do
  let mut total : Nat := 0
  for i in [startIdx : g.events.size] do
    if let .rules (.damage (.dealt pkts)) := g.events[i]!.change then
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
        let rem := (g.toughness o - o.status.damage).toNat
        if deathtouch then Nat.min rem 1 else rem
    else 0
  let loyalty := if g.isPlaneswalker o then o.status.loyaltyCounters else 0
  Nat.max creatureLethal loyalty

end Game
end Mtg.Engine
