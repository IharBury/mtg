import Mtg.Engine.Game.Layers.Layer13
import Mtg.Engine.Game.Event.CastQueries

/-!
# Active Play Permissions & Continuous-Effect Status Queries (`Game.Layers.EffectQueries`)

Play-permission lookups (`playPermissionEntriesOf`, `playPermissionOf?`,
`preparedCopyOf?`, `flashbackUntilEot`, `hasFlashbackPermission`,
`castViaFlashback`) and continuous-effect status predicates (`colorlessGrantUntilCast`
through `copyUntilSourceLeaves`), compiling in three-way parallel with
`Layers.Layer4` and `Layers.LkiHelpers`.
-/

namespace Mtg.Engine
namespace Game

-- Object / status rule and permission queries (CR 611.2 / 613)

def playPermissionEntriesOf (g : Game) (id : ObjectId) :
    Array (EffectId × PlayerId × PlayPermission × EffectDuration) :=
  let active :=
    g.activeEffects.foldl (fun acc (eid, s) =>
      match s with
      | .permission p (.playFromExile oid perm) d =>
        let grantee := p.getD perm.player
        if oid == id && g.durationActive d &&
            (perm.prepareSource.isSome || g.stillInGame grantee) then
          acc.push (eid, grantee, { perm with player := grantee }, d)
        else acc
      | _ => acc) #[]
  if !active.isEmpty then active
  else if g.stateIndex.indexedEventsSize == g.events.size && !g.stateIndex.hasPlayFromExilePerm then #[]
  else
    let targetId? : Option ObjectId :=
      match g.findObject? id with
      | some o =>
        if o.zone == .stack then
          let fromEntry? : Option (Option ObjectId) :=
            match o.entryEventIdx with
            | some idx =>
              match g.events[idx]? with
              | some ev =>
                match ev.change with
                | .rules (.zone (.moved before after fromZ .stack ..)) =>
                  if after.id == some id then
                    some (if fromZ == .exile then before.id else none)
                  else none
                | _ => none
              | none => none
            | none => none
          match fromEntry? with
          | some res => res
          | none =>
            Id.run do
              for h : rev in [0:g.events.size] do
                have hrev : rev < g.events.size := h.upper
                let i := g.events.size - 1 - rev
                match (g.events[i]'(by omega)).change with
                | .rules (.zone (.moved before after .exile .stack ..)) =>
                  if after.id == some id then
                    return before.id
                | _ => pure ()
              return none
        else none
      | none =>
        Id.run do
          for h : rev in [0:g.events.size] do
            have hrev : rev < g.events.size := h.upper
            let i := g.events.size - 1 - rev
            match (g.events[i]'(by omega)).change with
            | .rules (.zone (.moved before after .exile .stack ..)) =>
              if after.id == some id then
                return before.id
              if before.id == some id then
                return some id
            | _ => pure ()
          return some id
    match targetId? with
    | none => #[]
    | some targetId =>
      let depIdx? : Option Nat := Id.run do
        for h : rev in [0:g.events.size] do
          have hrev : rev < g.events.size := h.upper
          let i := g.events.size - 1 - rev
          match (g.events[i]'(by omega)).change with
          | .rules (.zone (.moved before _ .exile ..)) =>
            if before.id == some targetId then
              return some i
          | .rules (.zone (.ceasedToExist eo)) =>
            if eo.id == some targetId then
              return some i
          | _ => pure ()
        return none
      match depIdx? with
      | none => #[]
      | some depIdx =>
        (g.activeEffectsAt depIdx).foldl (fun acc (eid, sp) =>
          match sp with
          | .permission p (.playFromExile oid perm) d =>
            let grantee := p.getD perm.player
            if oid == targetId &&
                g.durationActiveAt d depIdx &&
                (perm.prepareSource.isSome || g.playerStillInGameAt grantee depIdx) then
              acc.push (eid, grantee, { perm with player := grantee }, d)
            else acc
          | _ => acc) #[]

def playPermissionEntryOf? (g : Game) (id : ObjectId) :
    Option (EffectId × PlayerId × PlayPermission × EffectDuration) :=
  (g.playPermissionEntriesOf id).back?

def playPermissionOf? (g : Game) (o : GameObject) : Option PlayPermission :=
  (g.playPermissionEntryOf? o.id).map fun (_, _, perm, _) => perm

@[inline] def playPermission (g : Game) (o : GameObject) : Option PlayPermission :=
  g.playPermissionOf? o

def playPermissionDuration (g : Game) (o : GameObject) : Option EffectDuration :=
  (g.playPermissionEntryOf? o.id).map fun (_, _, _, d) => d

/-- The copy of `srcId`'s prepare spell in exile, if any. -/
def preparedCopyOf? (g : Game) (srcId : ObjectId) : Option GameObject :=
  (g.zoneObjects .exile).find? (fun o =>
    (g.playPermissionEntriesOf o.id).any (fun (_, _, perm, _) => perm.prepareSource == some srcId))

def flashbackUntilEot (g : Game) (o : GameObject) : Bool :=
  let hasAny := g.activeEffects.any fun (_, s) =>
    match s with
    | .permission _ (.flashback _ _) _ => true
    | _ => false
  if !hasAny then false
  else
    let originId := GameEvent.castOriginIdOf g.events o.id
    g.activeEffects.any fun (_, s) =>
      match s with
      | .permission _ (.flashback id _) d =>
        g.durationActive d && (id == o.id || id == originId)
      | _ => false

/-- Flashback `CostSpec`s granted to `o` (`face`) by active `PlayPermissionSpec.flashback`
continuous effects (CR 702.34a / 611.2a). An explicit `some cs` grants `cs` (e.g. *Archmage's
Newt* saddled flashback `{0}`, payable even if `face` has no mana cost); `none` grants
`face.manaCost` when payable (CR 118.6). Also recovers origin-zone grants when `o` is on the stack. -/
def grantedFlashbackCosts (g : Game) (o : GameObject) (face : CardDef) : Array CostSpec := Id.run do
  let pushCost (out : Array CostSpec) (cost? : Option CostSpec) : Array CostSpec :=
    match cost? with
    | some cs => if !cs.items.isEmpty && !out.contains cs then out.push cs else out
    | none =>
      if !face.manaCost.symbols.isEmpty then
        let permCs := CostSpec.ofMana face.manaCost
        if !out.contains permCs then out.push permCs else out
      else out
  let mut out : Array CostSpec := #[]
  let originId := GameEvent.castOriginIdOf g.events o.id
  for (_, s) in g.activeEffects do
    match s with
    | .permission _ (.flashback id cost?) d =>
      if g.durationActive d && (id == o.id || id == originId) then
        out := pushCost out cost?
    | _ => pure ()
  if out.isEmpty && (g.stateIndex.indexedEventsSize != g.events.size || g.stateIndex.hasFlashbackPerm) then
    if originId != o.id || (g.findObject? o.id).isNone then
      let expiredOtherwise (eid : EffectId) : Bool :=
        g.events.any fun x =>
          match x.change, x.cause? with
          | .rules (.continuousEffect (.expired ..)), some (.gameRule .leavingZone) => false
          | .rules (.continuousEffect (.expired xid _)), _ => xid == eid
          | _, _ => false
      for e in g.events do
        match e.change with
        | .rules (.continuousEffect (.created eid (.permission _ (.flashback id cost?) d))) =>
          if (id == originId || id == o.id) && g.durationActive d && !expiredOtherwise eid then
            out := pushCost out cost?
        | _ => pure ()
  return out

/-- Whether `o` (or the graveyard card it was cast from, CR 400.7) has a flashback
permission whose duration is still active (CR 611.2a / 702.34a). Once the card moves
onto the stack its graveyard permission expires on leaving the zone (CR 400.7), so the
fallback reads the creating event — but only while `g.durationActive d` holds and the
effect did not expire for any other reason (such as an earlier turn's cleanup, CR
514.2), so a stale "until end of turn" grant from a previous turn never matches. -/
def hasFlashbackPermission (g : Game) (o : GameObject) : Bool :=
  if g.flashbackUntilEot o then true
  else if g.stateIndex.indexedEventsSize == g.events.size && !g.stateIndex.hasFlashbackPerm then false
  else
    let originId := GameEvent.castOriginIdOf g.events o.id
    if originId == o.id && (g.findObject? o.id).isSome then false
    else
      let expiredOtherwise (eid : EffectId) : Bool :=
        g.events.any fun x =>
          match x.change, x.cause? with
          | .rules (.continuousEffect (.expired ..)), some (.gameRule .leavingZone) => false
          | .rules (.continuousEffect (.expired xid _)), _ => xid == eid
          | _, _ => false
      g.events.any fun e =>
        match e.change with
        | .rules (.continuousEffect (.created eid (.permission _ (.flashback id _) d))) =>
          (id == originId || id == o.id) && g.durationActive d && !expiredOtherwise eid
        | _ => false

/-- Whether spell `o` was actually cast via Flashback (CR 702.34a / 601.2b,f): proposed
for its flashback cost (`GameEvent.castWithFlashback`, `CastWay.alternative "flashback"`)
or carrying the active flashback permission `castSpell` re-creates on the stack spell
itself. A graveyard cast through any other permission — *Bilbo, Thief in the Night*'s
`ResolutionChoice.mayCastFromGraveyard` (`CastWay.normal`), a free-cast permission — is not a
Flashback cast even when the card has (or was granted) flashback, so neither the
flashback cost nor the "exile instead" replacement applies to it. Copies are never
cast via Flashback (CR 707.10). -/
def castViaFlashback (g : Game) (o : GameObject) : Bool :=
  !o.isCopy &&
    (GameEvent.castWithFlashback g.events o.id ||
      (o.zone == .stack &&
        g.activeEffects.any fun (_, s) =>
          match s with
          | .permission _ (.flashback id _) d => id == o.id && g.durationActive d
          | _ => false))

/-- CR 702.127a: True when `o` is a non-copy spell with Aftermath that was cast
from a graveyard (so it is exiled instead of going anywhere else when leaving the stack). -/
def castViaAftermath (g : Game) (o : GameObject) : Bool :=
  !o.isCopy && (g.baseCard o).hasAftermath && GameEvent.castFromGraveyard g.events o.id o.isCopy

/-- CR 702.133a: True when `o` is a non-copy spell that was cast using its jump-start ability
(so it is exiled instead of putting it anywhere else any time it would leave the stack).
Uncast copies of a spell on the stack are never cast using jump-start (CR 707.10). -/
def castViaJumpStart (g : Game) (o : GameObject) : Bool :=
  !o.isCopy && GameEvent.castWithJumpStart g.events o.id o.isCopy

def harmonizeUntilEot (g : Game) (o : GameObject) : Bool :=
  let hasAny := g.activeEffects.any fun (_, s) =>
    match s with
    | .permission _ (.harmonize _) _ => true
    | _ => false
  if !hasAny then false
  else
    let originId := GameEvent.castOriginIdOf g.events o.id
    g.activeEffects.any fun (_, s) =>
      match s with
      | .permission _ (.harmonize id) d =>
        g.durationActive d && (id == o.id || id == originId)
      | _ => false

/-- Whether `o` (or the graveyard card it was cast from, CR 400.7) has a harmonize
permission whose duration is still active (CR 611.2a / 702.180a, e.g. Songcrafter Mage). -/
def hasHarmonizePermission (g : Game) (o : GameObject) : Bool :=
  if g.harmonizeUntilEot o then true
  else if g.stateIndex.indexedEventsSize == g.events.size && !g.stateIndex.hasHarmonizePerm then false
  else
    let originId := GameEvent.castOriginIdOf g.events o.id
    if originId == o.id && (g.findObject? o.id).isSome then false
    else
      let expiredOtherwise (eid : EffectId) : Bool :=
        g.events.any fun x =>
          match x.change, x.cause? with
          | .rules (.continuousEffect (.expired ..)), some (.gameRule .leavingZone) => false
          | .rules (.continuousEffect (.expired eid' ..)), _ => eid' == eid
          | _, _ => false
      g.events.any fun e =>
        match e.change with
        | .rules (.continuousEffect (.created eid (.permission _ (.harmonize id) d))) =>
          (id == originId || id == o.id) && g.durationActive d && !expiredOtherwise eid
        | _ => false

/-- Whether spell `o` was actually cast via Harmonize (CR 702.180a / 601.2b,f).
Copies are never cast via Harmonize (CR 707.10). -/
def castViaHarmonize (g : Game) (o : GameObject) : Bool :=
  !o.isCopy &&
    (GameEvent.castWithHarmonize g.events o.id ||
      (o.zone == .stack &&
        g.activeEffects.any fun (_, s) =>
          match s with
          | .permission _ (.harmonize id) d => id == o.id && g.durationActive d
          | _ => false))

def colorlessGrantUntilCast (g : Game) (o : GameObject) : Array ObjectId :=
  g.activeEffects.filterMap fun (_, s) =>
    match s with
    | .permission _ (.colorlessGrant landId cardId) d =>
      if landId == o.id && g.durationActive d then some cardId else none
    | _ => none

def uncounterableThisCast (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .gameRule (.uncounterable id) d => id == o.id && g.durationActive d
    | _ => false

def exileInstantSorceryInstead (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .replacement r d =>
      g.durationActive d && r.id.kind == .exileInstantSorceryInstead && r.id.object == some o.id
    | _ => false

def untilEotExileIfDies (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .replacement r d =>
      g.durationActive d && r.id.kind == .untilEotExileIfDies && r.id.object == some o.id
    | _ => false

def preventDamageGrantedBy (g : Game) (o : GameObject) : Array ObjectId :=
  g.activeEffects.filterMap fun (_, s) =>
    match s with
    | .prevention p d =>
      match d with
      | .whileSourceOnBattlefield src =>
        if !g.durationActive d then none
        else
          match p.kind with
          | .preventAllDamageFromSource id _ => if id == o.id then some src else none
          | _ => none
      | _ => none
    | _ => none

def cantUntapGrantedBy (g : Game) (o : GameObject) : Array ObjectId :=
  g.activeEffects.filterMap fun (_, s) =>
    match s with
    | .gameRule (.cantUntap id src) d =>
      match d with
      | .whileSourceOnBattlefield _ =>
        if id == o.id && g.durationActive d then some src else none
      | _ => none
    | _ => none

/-- CR 702.145c / 702.145f: a daybound/nightbound permanent that entered
transformed at night can't transform via spells or abilities. Non-daybound
transforming double-faced permanents may transform back and forth freely. -/
def cantTransform (g : Game) (o : GameObject) : Bool :=
  (o.status.transformed && (o.printed.daybound || o.printed.otherFace.any (·.daybound))) ||
  g.activeEffects.any fun (_, s) =>
    match s with
    | .gameRule (.cantTransform id) d => id == o.id && g.durationActive d
    | _ => false

/-- True when `o` is currently detained by an active CR 701.35a continuous effect. -/
def isDetained (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .gameRule (.detained id) d => id == o.id && g.durationActive d
    | _ => false

/-- True when an active `.cantAttack` or `.detained` rule effect prevents `o` from attacking
(CR 508.1c / 701.35a). -/
def cantAttackByEffect (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .gameRule (.cantAttack id) d | .gameRule (.detained id) d =>
      id == o.id && g.durationActive d
    | _ => false

def cantBlockUntilEot (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .gameRule (.cantBlock id) d | .gameRule (.detained id) d =>
      id == o.id && g.durationActive d
    | _ => false

/-- Generic mana cost increase imposed on spells `p` casts by active `.spellCostMore` player
rules (CR 601.2f, e.g. Tax Collector). -/
def spellCostIncreaseByRule (g : Game) (p : PlayerId) : Nat :=
  g.activeEffects.foldl (fun acc (_, s) =>
    match s with
    | .playerRule q (.spellCostMore n) d =>
      if q == p && g.durationActive d then acc + n else acc
    | _ => acc) 0

def cantBeBlockedByPlayer (g : Game) (o : GameObject) : Array PlayerId :=
  g.activeEffects.foldl (fun acc (_, s) =>
    match s with
    | .gameRule (.cantBeBlockedByPlayer id p) d =>
      if id == o.id && g.durationActive d && !acc.contains p then acc.push p else acc
    | _ => acc) #[]

def cantBeBlockedExceptByHasteUntilEot (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .gameRule (.cantBeBlockedExceptByHaste id) d => id == o.id && g.durationActive d
    | _ => false

def hexproofGrantedBy (g : Game) (o : GameObject) : Array ObjectId :=
  g.activeEffects.filterMap fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.abilities add _) d =>
      match d with
      | .whileSourceOnBattlefield src =>
        if id == o.id && KeywordAbility.hasHexproof add.keywords && g.durationActive d then some src else none
      | _ => none
    | _ => none

def losesAbilitiesUntilEot (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.abilities _ .all) .untilEndOfTurn => id == o.id
    | _ => false

def losesAbilitiesGrantedBy (g : Game) (o : GameObject) : Array ObjectId :=
  g.activeEffects.filterMap fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.abilities _ .all) d =>
      match d with
      | .whileSourceOnBattlefield src =>
        if id == o.id && g.durationActive d then some src else none
      | _ => none
    | _ => none

def untilEotLosesIndestructible (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects ids) (.abilities _ .loseIndestructible) d =>
      ids.contains o.id && g.durationActive d
    | .layered (.objects ids) (.abilities _ (.loseKeywords ks)) d =>
      ids.contains o.id && ks.contains Keyword.indestructible && g.durationActive d
    | _ => false

def firstStrikeOnYourTurn (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.abilities add _) d =>
      id == o.id && add.firstStrikeOnYourTurn && g.durationActive d
    | _ => false

def onlyFoodArtifact (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.types .set ts subs _ _ _ _ _ _) d =>
      id == o.id && ts == #[.artifact] && subs == #[.food] && g.durationActive d
    | _ => false

def returnedAsArtifact (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.types .add ts _ _ remTs _ _ _ _) d =>
      id == o.id && ts.contains .artifact && remTs.contains .creature && g.durationActive d
    | _ => false

def notACreature (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.types .add ts _ _ remTs _ _ _ _) d =>
      id == o.id && ts.isEmpty && remTs.contains .creature && g.durationActive d
    | _ => false

def additionalArtifactUntilEot (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.types .add ts _ _ _ _ _ _ _) .untilEndOfTurn =>
      id == o.id && ts.contains .artifact
    | _ => false

def additionalCreature (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.types .add ts _ _ _ _ _ _ _) .indefinite =>
      id == o.id && ts.contains .creature
    | _ => false

def pumpPerArtifactUntilEot (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.ptCda .pumpPerArtifact) d =>
      id == o.id && g.durationActive d
    | _ => false

def cardsInHandPowerUntilEot (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.ptCda .cardsInHandPower) d =>
      id == o.id && g.durationActive d
    | _ => false

def controlUntilEot (g : Game) (o : GameObject) : Bool :=
  let applied := g.appliedControlEffectIds o
  g.activeEffects.any fun (eid, s) =>
    match s with
    | .layered (.objects ids) (.control _) .untilEndOfTurn => ids.contains o.id
    | .layered _ (.control _) .untilEndOfTurn => applied.contains eid
    | _ => false

def controlTurnEndsLeft (g : Game) (o : GameObject) : Nat :=
  let applied := g.appliedControlEffectIds o
  g.activeEffects.foldl (fun acc (eid, s) =>
    let hits :=
      match s with
      | .layered (.objects ids) (.control _) d => ids.contains o.id && g.durationActive d
      | .layered _ (.control _) d => applied.contains eid && g.durationActive d
      | _ => false
    if !hits then acc
    else
      match s with
      | .layered _ (.control _) (.untilNextTurnOf _) => max acc 1
      | .layered _ (.control _) (.untilEndOfNextTurnOf p) =>
        let rem := if g.hasTurnBegunSince eid p then 1 else 2
        max acc rem
      | _ => acc) 0

def controlUntilSourceLeaves (g : Game) (o : GameObject) : Option ObjectId :=
  let applied := g.appliedControlEffectIds o
  g.activeEffects.foldl (fun acc (eid, s) =>
    match s with
    | .layered (.objects ids) (.control _) d =>
      match d with
      | .whileSourceOnBattlefield src | .whileTapped src | .whileAttached src _ | .untilSourceLeaves src
      | .whileSourceHasCounter src _ | .whileControlledBy src _ =>
        if g.durationActive d && ids.contains o.id then some src else acc
      | _ => acc
    | .layered _ (.control _) d =>
      match d with
      | .whileSourceOnBattlefield src | .whileTapped src | .whileAttached src _ | .untilSourceLeaves src
      | .whileSourceHasCounter src _ | .whileControlledBy src _ =>
        if g.durationActive d && applied.contains eid then some src else acc
      | _ => acc
    | _ => acc) none

/-- Whether `o` currently has an active Layer 1 copy effect (CR 613.1a / 707). -/
def hasActiveCopy (g : Game) (o : GameObject) : Bool :=
  if o.isLkiSnapshot then false
  else
    g.activeEffects.any fun (_, s) =>
      match s with
      | .layered sc (.copy _) d =>
        g.durationActive d &&
          match sc with
          | .objects ids => ids.contains o.id
          | _ => (g.unmaskedCopiableValuesWithTs o).1 != o.printed
      | _ => false

def copyRestore (g : Game) (o : GameObject) : Option CardDef :=
  if o.isLkiSnapshot then none
  else if g.hasActiveCopy o then some o.printed else none

def copyUntilEot (g : Game) (o : GameObject) : Bool :=
  if o.isLkiSnapshot then false
  else
    g.activeEffects.any fun (_, s) =>
      match s with
      | .layered (.objects #[id]) (.copy _) .untilEndOfTurn => id == o.id
      | _ => false

def copyUntilNextTurn (g : Game) (o : GameObject) : Bool :=
  if o.isLkiSnapshot then false
  else
    g.activeEffects.any fun (_, s) =>
      match s with
      | .layered (.objects #[id]) (.copy _) (.untilNextTurnOf _) => id == o.id
      | _ => false

def copyUntilSourceLeaves (g : Game) (o : GameObject) : Option ObjectId :=
  if o.isLkiSnapshot then none
  else
    g.activeEffects.foldl (fun acc (_, s) =>
      match s with
      | .layered (.objects #[id]) (.copy _) d =>
        match d with
        | .untilSourceLeaves src | .whileSourceOnBattlefield src | .whileTapped src | .whileAttached src _
        | .whileSourceHasCounter src _ | .whileControlledBy src _ =>
          if id == o.id && g.durationActive d then some src else acc
        | _ => acc
      | _ => acc) none

end Game
end Mtg.Engine
