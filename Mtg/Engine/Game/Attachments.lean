import Mtg.Engine.Game.Expiry.Core

/-!
# Attach and unattach (CR 701.3)

Attaching a source to a host, a token ceasing to exist (CR 111.7),
zone-list bookkeeping, and unattaching from a leaving host.
-/

namespace Mtg.Engine
namespace Game

/-- Whether `eq` can legally become attached to `host` as an Equipment
(CR 301.5c / 701.3a–b / 702.16d / 702.26b). -/
def canAttachEquipmentTo (g : Game) (eq host : GameObject) : Bool :=
  eq.isOnBattlefield && host.isOnBattlefield && eq.id != host.id &&
    g.isEquipment eq && g.isCreature host &&
    (!g.isCreature eq || KeywordAbility.hasReconfigure (g.currentKeywords eq)) && !g.isBattle eq &&
    !g.protectedFrom host eq

/-- Whether `fort` can legally become attached to `host` as a Fortification
(CR 301.6 / 701.3a–b / 702.16d / 702.26b). Note CR 301.6's clarification: a Fortification
that's also a creature (not a land) can't fortify a land, and a Fortification can't fortify
itself (`fort.id != host.id`). -/
def canAttachFortificationTo (g : Game) (fort host : GameObject) : Bool :=
  fort.isOnBattlefield && host.isOnBattlefield && fort.id != host.id &&
    g.isFortification fort && g.isLand host &&
    !g.isCreature fort && !g.isBattle fort &&
    !g.protectedFrom host fort

/-- Whether `src` can legally be attached to `host` on the battlefield
(CR 301.5c / 301.6 / 303.4 / 310.10 / 701.3a–b / 702.16d / 702.26b / 702.151b). -/
def canAttachSourceTo (g : Game) (src host : GameObject) : Bool :=
  src.isOnBattlefield && host.isOnBattlefield && src.id != host.id &&
    if g.isBattle src then false
    else if g.isCreature src then
      g.isEquipment src && !g.isFortification src &&
        KeywordAbility.hasReconfigure (g.currentKeywords src) &&
        g.isCreature host && !g.protectedFrom host src
    else if g.isAura src then
      g.auraObjCanEnchant host src &&
        (!g.isEquipment src || (g.isCreature host && !g.protectedFrom host src)) &&
        (!g.isFortification src || (g.isLand host && !g.protectedFrom host src))
    else if g.isEquipment src || g.isFortification src then
      (!g.isEquipment src || g.isCreature host) &&
        (!g.isFortification src || g.isLand host) &&
        !g.protectedFrom host src
    else false

/-- Attach `src` to `host` (CR 301.5 / 303.4 / 701.3a–b). Does nothing if either
permanent is not phased in on `.battlefield`, `src.id == host.id`, `src` is
already attached to `host` (preserving its CR 613.7e timestamp), or `src` cannot
legally attach to `host`. -/
def attachSourceTo (g : Game) (src host : GameObject)
    (cause : Option EventCause := none) : Game :=
  match g.findObject? src.id, g.findObject? host.id with
  | some src, some host =>
    if src.attachedTo == some host.id || !g.canAttachSourceTo src host then
      g
    else
      let effCause := g.resolveOptionalCause cause (fallbackSrc := some src.id) (fallbackCtrl := g.controllerOf src)
      let g := g.record (GameEvent.attached g.turnNumber (g.snapshot src) host.id (previous := src.attachedTo) (cause := effCause))
      let srcObj := (g.findObject? src.id).getD src
      let hostObj := (g.findObject? host.id).getD host
      let g := g.logMsg s!"{g.name srcObj} attaches to {g.name hostObj}"
      -- CR 614.1c (Psychic Paper): "As this Equipment becomes attached to a creature, choose
      -- a creature card name and a creature type."
      let g :=
        if g.isCreature hostObj then
          let attachChooseKind? : Option AsEntersChoiceKind :=
            (g.staticAbilities srcObj).findSome? fun ab =>
              match ab with
              | .replacement _ (.asAttachedChoose k) => some k
              | .replacement _ (.all rs) =>
                rs.findSome? fun | .asAttachedChoose k => some k | _ => none
              | _ => none
          match attachChooseKind? with
          | some .creatureNameAndType =>
            let eqCtrl := (g.controllerOf srcObj).getD srcObj.owner
            if !g.stillInGame eqCtrl then g
            else
              let defName :=
                if !(g.name hostObj).isEmpty then g.name hostObj else "Doctor"
              let defType :=
                (g.subtypes hostObj).find? (fun s => !s.isNoncreature) |>.getD (CardSubtype.ofName "Doctor")
              let g := g.change (.object srcObj.id (.chosenName (some defName)))
              let g := g.change (.object srcObj.id (.chosenCreatureType (some defType)))
              g.logMsg s!"{g.playerName eqCtrl} chooses {defName} and {defType.englishName} for {g.name srcObj}"
          | _ => g
        else g
      -- CR 702.167c (*Dinosaur Headdress*): "As this Equipment becomes attached to a creature,
      -- choose an exiled creature card used to craft this Equipment."
      if g.isCreature hostObj && !srcObj.status.craftedWith.isEmpty then
        let craftChoicePred? : Option ObjectPred :=
          (g.staticAbilities srcObj).findSome? fun ab =>
            match ab with
            | .replacement _ (.asAttachedChooseCraftCard pred) => some pred
            | .replacement _ (.all rs) =>
              rs.findSome? fun | .asAttachedChooseCraftCard pred => some pred | _ => none
            | _ => none
        match craftChoicePred? with
        | none => g
        | some pred =>
          let eqCtrl := (g.controllerOf srcObj).getD srcObj.owner
          if !g.stillInGame eqCtrl then g
          else
            let env : EvalEnv := { controller := eqCtrl, sourceId := some srcObj.id }
            let cands := srcObj.status.craftedWith.filterMap fun cid =>
              (g.findObject? cid).filter fun co =>
                co.zone == .exile && !co.printed.isToken && EvalExpr.evalObjectPred g env (.live co) pred
            if h1 : cands.size = 1 then
              let chosen := cands[0]'(by omega)
              let g := g.createEffectNoReconcile
                (.layered (.objects #[hostObj.id]) (.copy chosen.printed) (.whileAttached srcObj.id hostObj.id))
                (cause := some effCause)
              g.logMsg s!"{g.playerName eqCtrl} chooses {g.name chosen} for {g.name srcObj}"
            else if cands.size > 1 then
              g.beginResolutionChoice eqCtrl
                (.chooseObjects {
                  candidates := cands.map (·.id)
                  prompt := s!"choose an exiled card used to craft {g.name srcObj}"
                  policy := .range 1 1 false
                  defaultPick := .first 1
                  action := .chooseCraftCard srcObj.id hostObj.id effCause
                })
                s!"{g.playerName eqCtrl} chooses an exiled card used to craft {g.name srcObj}"
            else g
      else g
  | _, _ => g

/-- An object ceases to exist (CR 111.7 / 704.5d / 704.5e), parameterized by
`MovementHooks` so `Movement` can tie the `Expiry.Core` ↔ `Movement` cycle. -/
def ceaseToExistWith (g : Game) (hooks : MovementHooks) (id : ObjectId)
    (cause : Option EventCause := none)
    (reconcileControl : Bool := true) (suppressReturnLog : Bool := false)
    (preState? : Option Game := none)
    (skipLogIds : Array ObjectId := #[])
    (suppressEmblemLog : Bool := false)
    (coLeavingIds : Array ObjectId := #[]) : Game :=
  let effCause :=
    g.resolveOptionalCause cause (fallbackSrc := some id)
      (defaultCause := .gameRule .leavingZone)
  match g.findObject? id with
  | some old =>
    let pre := preState?.getD g
    let hasLeavingEffect :=
      g.activeEffects.any fun (_, e) => g.effectExpiresWithLeavingObj old.id old.zone coLeavingIds e
    let effSkipLogIds : Array ObjectId :=
      if old.isBattlefieldObject || old.zone == .command || hasLeavingEffect then
        (g.coDepartingIds #[old.id]).foldl
          (fun acc cid => if acc.contains cid then acc else acc.push cid) skipLogIds
      else skipLogIds
    let snap :=
      { (pre.snapshot ((pre.findObject? id).getD old)) with
        id := some old.id
        zone := old.zone }
    let g := g.record (GameEvent.ceasedToExist g.turnNumber snap (cause := effCause))
    let expCause := cause.orElse (fun _ => some (.gameRule .leavingZone))
    let allEmbIds :=
      let base := if old.zone == .command then g.expandTransitiveCommandEmblems #[id] else #[]
      coLeavingIds.foldl (fun acc cid => if acc.contains cid then acc else acc.push cid) base
    let g := g.expireLeavingObjectEffectsWithLogsWith hooks old (cause := expCause)
      (preState? := some pre) (suppressEmblemLog := suppressEmblemLog)
      (suppressReturnLog := suppressReturnLog) (skipLogIds := effSkipLogIds)
      (coLeavingIds := allEmbIds) (includeWhileSource := old.zone == .battlefield)
    if reconcileControl then
      reconcileControlAfterTransitionWith pre g hooks (cause := expCause)
    else g
  | none =>
    g.record (GameEvent.ceasedToExist g.turnNumber { id := some id } (cause := effCause))

/-- Move an object to a new zone, assigning a new object identity (CR 400.7).
Phased-in Auras, Equipment, and Fortifications (plus indirectly phased-out
attachments whose co-phased host leaves `.battlefield`, CR 702.26g / 800.4a)
become unattached and remain on the battlefield (CR 701.3d). Directly
phased-out attachments (`phasedOut && phasedWith.isNone`) are treated as though
they do not exist while phased out (CR 702.26b, j) and instead phase in
unattached under CR 702.26i / 702.103g. -/
def unattachFrom (g : Game) (hostId : ObjectId) (skipIds : Array ObjectId := #[])
    (preState? : Option Game := none) : Game :=
  let pre := preState?.getD g
  Id.run do
    let mut g := g
    for o in g.objects.filter (fun o =>
        o.isOnBattlefield || (o.isBattlefieldObject && o.status.phasedWith.isSome)) do
      if o.attachedTo == some hostId && !skipIds.contains o.id then
        let preObj := (pre.findObject? o.id).getD o
        let oName := pre.name preObj
        let snap :=
          { (pre.snapshot preObj) with
            id := some o.id
            zone := o.zone
            attachedTo := o.attachedTo
            counters := o.status.toCounterBag }
        g := g.record (GameEvent.unattached g.turnNumber snap hostId
          (cause := .gameRule .unattachOnHostLeave))
        g := g.logMsg s!"{oName} becomes unattached"
    return g

/-- Attach Aura `src` to player `p` (CR 303.4 / 701.3a–b). Does nothing if `src` is not
a phased-in Aura on the battlefield, is already attached to `p`, or cannot legally enchant `p`
(e.g. protection from `src`, CR 702.16c). -/
def attachAuraToPlayer (g : Game) (src : GameObject) (p : PlayerId)
    (cause : Option EventCause := none) : Game :=
  match g.findObject? src.id with
  | some src =>
    if !src.isOnBattlefield || !g.isAura src || src.attachedToPlayer == some p ||
        !g.auraObjCanEnchantPlayer p src then
      g
    else
      let effCause := g.resolveOptionalCause cause (fallbackSrc := some src.id) (fallbackCtrl := g.controllerOf src)
      let g := g.record (GameEvent.attachedToPlayer g.turnNumber (g.snapshot src) p
        (previousObj := src.attachedTo) (previousPlayer := src.attachedToPlayer) (cause := effCause))
      let srcObj := (g.findObject? src.id).getD src
      g.logMsg s!"{g.name srcObj} attaches to {g.playerName p}"
  | none => g

/-- Unattach all phased-in Auras attached to leaving player `p` (CR 800.4a / 704.5m).
Phased-out Auras attached to `p` phased out directly (players cannot phase out),
so they are treated as though they do not exist while phased out (CR 702.26b, j)
and instead phase in unattached under CR 702.26i. -/
def unattachFromPlayer (g : Game) (p : PlayerId) (skipIds : Array ObjectId := #[])
    (preState? : Option Game := none) : Game :=
  let pre := preState?.getD g
  Id.run do
    let mut g := g
    for o in g.objects.filter (·.isOnBattlefield) do
      if o.attachedToPlayer == some p && !skipIds.contains o.id then
        let preObj := (pre.findObject? o.id).getD o
        let oName := pre.name preObj
        let snap :=
          { (pre.snapshot preObj) with
            id := some o.id
            zone := o.zone
            attachedToPlayer := o.attachedToPlayer
            counters := o.status.toCounterBag }
        g := g.record (GameEvent.unattachedFromPlayer g.turnNumber snap p
          (cause := .gameRule .unattachOnHostLeave))
        g := g.logMsg s!"{oName} becomes unattached"
    return g

end Game
end Mtg.Engine
