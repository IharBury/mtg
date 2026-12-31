import Mtg.Engine.Game.Casting
import Mtg.Engine.Game.Designations
import Mtg.Engine.Game.Leaving.Permanent
import Mtg.Engine.Game.Library
import Mtg.Engine.Game.Tokens

/-!
# Optional costs, cascade, and the Ring

Kicker (CR 702.33), gift, and teamwork announcements, cascade
(CR 702.85), copying spells, the Ring tempts you (CR 701.54), and
related resolution helpers.
-/

namespace Mtg.Engine
namespace Game

/-- Start an optional “discard a card. If you do, draw `n`” (CR 701.9 / 608.2d). -/
def beginMayDiscardDraw (g : Game) (p : PlayerId) (n : Nat) : Game :=
  if !g.stillInGame p then g
  else
    let pName := g.playerName p
    let hand := g.discardableHandIds p
    if hand.isEmpty then
      g.logMsg s!"{pName} has no card to discard"
    else
      g.beginResolutionChoice p
        (.chooseObjects {
          candidates := hand
          prompt := s!"may discard a card, then draw {n}"
          policy := .range 0 1 true
          defaultPick := .agentLast 1
          action := .discardChain #[] (drawAfter := n)
          acceptDiscardAlias := true })
        s!"{pName} may discard a card. If they do, they draw {n}"

/-- Start “sacrifices a creature of their choice” for `p` (CR 701.21 / 608.2d). -/
def beginSacrificeCreature (g : Game) (p : PlayerId) : Game :=
  if !g.stillInGame p then g
  else
    let choices := g.sacrificeCreatureChoices p
    if choices.isEmpty then
      g.logMsg s!"{g.playerName p} has no creature to sacrifice"
    else
      g.beginResolutionChoice p
        (.chooseObjects {
          candidates := choices.map (·.id)
          prompt := "sacrifice a creature"
          policy := .range 1 1 false
          defaultPick := .first 1
          action := .sacrificeOne ""
          acceptSacrificeAlias := true
          liveZone? := some .battlefield })
        s!"{g.playerName p} must sacrifice a creature of their choice"

/-- As the Ring tempts `p`: get The Ring emblem if needed, gain its next
ability, then choose a Ring-bearer if `p` controls a creature. Re-choosing
the same creature still counts as choosing it. -/
def temptWithTheRing (g : Game) (p : PlayerId) (chosen : Option ObjectId := none) : Game :=
  if !g.stillInGame p then g
  else
    let curAbilities := ((g.findPlayer? p).map (·.theRingAbilities)).getD 0
    let nextAbilities := min 4 (curAbilities + 1)
    let gainedEmblem := curAbilities == 0
    let g :=
      if gainedEmblem then
        g.logMsg s!"{g.playerName p} gets an emblem named The Ring"
      else g
    let g := g.logMsg
      s!"{g.playerName p}'s emblem named The Ring gains its next ability ({nextAbilities})"
    let choices := g.ringBearerChoices p
    let pick :=
      match chosen with
      | some id =>
        if choices.any (fun o => o.id == id) then some id else choices[0]?.map (·.id)
      | none => choices[0]?.map (·.id)
    let cause := some (g.resolvingOrRuleCause p)
    g.withBatch cause fun g =>
      let g := if pick.isSome then g.setRingBearer p pick (cause := cause) else g
      let g :=
        match pick with
        | some id =>
          let chosenName := ((g.findObject? id).map g.name).getD ""
          g.logMsg s!"{g.playerName p} chooses {chosenName} as their Ring-bearer"
        | none =>
          g.logMsg s!"{g.playerName p} controls no creature to become Ring-bearer"
      g.record (GameEvent.ringTempted g.turnNumber p pick nextAbilities
        (cause := some (g.resolvingOrRuleCause p)))

/-- Interactive CR 701.54a Ring temptation over an APNAP queue of players:
- 0 controlled creatures: resolves immediately with `chosen := none`.
- 1 controlled creature: auto-chooses that creature (re-choosing the current Ring-bearer still counts).
- 2+ controlled creatures: prompts `p` with `ObjectChoiceAction.chooseRingBearer` to choose their Ring-bearer. -/
partial def stepTemptWithRingPlayers (g : Game) (pids : Array PlayerId) : Game :=
  match pids[0]? with
  | none => g
  | some p =>
    let rest := pids.extract 1 pids.size
    if !g.stillInGame p then
      g.stepTemptWithRingPlayers rest
    else
      let choices := g.ringBearerChoices p
      if choices.size ≤ 1 then
        let g' := g.temptWithTheRing p (choices[0]?.map (·.id))
        g'.stepTemptWithRingPlayers rest
      else
        g.beginResolutionChoice p
          (.chooseObjects {
            candidates := choices.map (·.id)
            prompt := "choose a creature you control as your Ring-bearer"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .chooseRingBearer rest
            liveZone? := some .battlefield })
          s!"{g.playerName p} must choose a creature they control as their Ring-bearer"

/-- Give the promised gift to `to` before an instant or sorcery's other effects (CR 702.174d–j;
702.174j is the instant/sorcery spell ability, 702.174d–i define the six gift kinds). -/
def givePromisedGift (g : Game) (to : PlayerId) (kind : GiftKind := .treasure)
    (giver? : Option PlayerId := none) : Game :=
  -- CR 702.174c / Ruling 9412: record `gaveGift` upon spell resolution even if the
  -- chosen opponent has already left the game (CR 800.4) so "whenever you give a gift"
  -- still triggers while the gift effect itself no-ops.
  let g :=
    match giver? with
    | some giver =>
      g.record (GameEvent.gaveGift g.turnNumber giver to
        (cause := some (g.resolvingOrRuleCause giver)))
    | none => g
  if !g.stillInGame to then g
  else
    match kind with
    | .treasure =>
      let (g, _) := g.createToken to treasureToken
      if let .chooseReplacement .. := g.pending then
        g.chainWork (.finishPostStep (.logGiftTreasureGiven to))
      else
        g.logMsg s!"{g.playerName to} is given a Treasure (gift)"
    | .food =>
      let (g, _) := g.createToken to foodToken
      if let .chooseReplacement .. := g.pending then g
      else g.logMsg s!"{g.playerName to} is given a Food (gift)"
    | .card =>
      let g := g.draw to 1 (cause := some (g.resolvingOrRuleCause to))
      g.logMsg s!"{g.playerName to} draws a card (gift)"
    | .tappedFish =>
      let fishDef := creatureToken "Fish" #[.fish] 1 1 (some .blue)
      let (g, _) := g.createToken to fishDef (tapped := true)
      if let .chooseReplacement .. := g.pending then g
      else g.logMsg s!"{g.playerName to} is given a tapped 1/1 blue Fish (gift)"
    | .octopus =>
      let octDef := creatureToken "Octopus" #[.octopus] 8 8 (some .blue)
      let (g, _) := g.createToken to octDef
      if let .chooseReplacement .. := g.pending then g
      else g.logMsg s!"{g.playerName to} is given an 8/8 blue Octopus (gift)"
    | .extraTurn =>
      let g := g.record (GameEvent.extraTurnAdded g.turnNumber to (cause := g.resolvingOrRuleCause to))
      g.logMsg s!"{g.playerName to} takes an extra turn after this one (gift)"

/-- Averna, the Chaos Bloom: continue cascade after the optional exiled land choice
(and any CR 616.1 ETB replacement pause) finishes. -/
def finishAvernaCascadeLand (g : Game) (p : PlayerId) (maxMv : Nat)
    (cause : EventCause) (castCard? : Option ObjectId) (others : Array ObjectId) : Game :=
  if !g.stillInGame p then g
  else
    let liveOthers := others.filter fun id => (g.findObject? id).any (·.zone == .exile)
    match castCard?.bind (fun cid => (g.findObject? cid).filter (·.zone == .exile)) with
    | some card =>
      g.beginResolutionChoice p
        (.castDuringResolution {
          eligible := #[card.id]
          withoutPaying := true
          maxManaValue? := some (Int.ofNat maxMv - 1)
          acceptSingle := true
          cleanup := .bottomExiledRandom p liveOthers
          prompt := "cascade: cast the exiled card without paying its mana cost (accept), or decline" })
        s!"{g.playerName p} may cast {g.name card} without paying its mana cost (cascade)"
    | none =>
      if liveOthers.isEmpty then g
      else
        g.requestOrderInto liveOthers (.library p)
          s!"No cheaper nonland card was exiled; {g.playerName p} puts the exiled cards on the bottom of their library in a random order"
          (cause := some cause)

/-- Pause-safe loop for `resolveCascade` (CR 702.85a / 616.1). -/
partial def resolveCascadeLoop (g : Game) (p : PlayerId) (maxMv : Nat)
    (cause : EventCause) (exiled : Array ObjectId := #[])
    (pendingFromId : Option ObjectId := none) : Game :=
  let finishCascade (g : Game) (castCard? : Option GameObject) (exiledIds : Array ObjectId) : Game :=
    let others := match castCard? with
      | some c => exiledIds.filter (· != c.id)
      | none => exiledIds
    let exiledLands := exiledIds.filter fun id =>
      (g.findObject? id).any (fun o => o.zone == .exile && g.isLand o)
    if g.playerHasCascadeMayPutLandTapped p && !exiledLands.isEmpty then
      g.beginResolutionChoice p
        (.chooseObjects {
          candidates := exiledLands
          prompt := "you may put a land card from among the exiled cards onto the battlefield tapped (or decline)"
          policy := .range 0 1 true
          defaultPick := .first 1
          action := .avernaCascadeLand p maxMv cause (castCard?.map (·.id)) exiledIds
        })
        s!"{g.playerName p} may put a land card from among the exiled cards onto the battlefield tapped"
    else
      g.finishAvernaCascadeLand p maxMv cause (castCard?.map (·.id)) others
  match pendingFromId with
  | some fid =>
    if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
      g.chainWork
        (.finishPostStep (.resolveCascadeLoop p maxMv cause exiled (some fid)))
    else if !g.stillInGame p then g
    else
      match g.followMovedToZone? fid (· == .exile) with
      | some card =>
        let exiled := exiled.push card.id
        if !g.isLand card && g.objectManaValue card < maxMv then
          let g := g.logMsg s!"{g.playerName p} exiles cards for cascade (less than {maxMv})"
          finishCascade g (some card) exiled
        else
          g.resolveCascadeLoop p maxMv cause exiled none
      | none =>
        g.resolveCascadeLoop p maxMv cause exiled none
  | none =>
    if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
      g.chainWork
        (.finishPostStep (.resolveCascadeLoop p maxMv cause exiled none))
    else if !g.stillInGame p then g
    else
      match (g.findPlayer? p).bind (·.library.back?) with
      | none =>
        let g := g.logMsg s!"{g.playerName p} exiles cards for cascade (less than {maxMv})"
        finishCascade g none exiled
      | some id =>
        let (g, _) := g.move id .exile none (cause := some cause)
        if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
          g.chainWork
            (.finishPostStep (.resolveCascadeLoop p maxMv cause exiled (some id)))
        else
          g.resolveCascadeLoop p maxMv cause exiled (some id)

/-- Cascade (CR 702.85a): exile from the top until a nonland card with mana
value less than `maxMv`. The player may cast it without paying its mana
cost; the other exiled cards go on the bottom in a random order. -/
def resolveCascade (g : Game) (p : PlayerId) (maxMv : Nat) : Game :=
  if !g.stillInGame p then g
  else
    let (g, cause) := g.allocDelayedCause (some p)
    g.resolveCascadeLoop p maxMv cause

@[noinline] private def checkCleanAltPermError (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (fallbackMsg : String) : Except String Unit := do
  let preSpell := { spell with
    id := prop.original.id
    zone := prop.original.zone
    exiledBy := prop.original.exiledBy
    controller := some prop.caster }
  let allExilePerms := g.playPermissionsFor prop.caster preSpell
  let contClean := allExilePerms.filter PlayPermission.isCleanAlt
  let hasNullSummoner := preSpell.zone == .exile && g.mayCastExiledBySource prop.caster preSpell
  if !allExilePerms.isEmpty && contClean.isEmpty && !prop.resolutionCast && !hasNullSummoner then
    throw "You can't apply more than one alternative cost to a spell (CR 118.9a)"
  throw fallbackMsg

@[noinline] private def declineAlternativeCastToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace kwFace : CardDef) (choice : AlternativeCastChoice) :
    Except String Game := do
  match choice with
  | .morph =>
    if prop.mustCastFaceDown then
      throw s!"{rawFace.name} can only be cast face down this way"
    if prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone && kwFace.morphCost?.isSome then
      let effPerm :=
        if prop.resolutionCast then
          some { (prop.origPerm.getD { player := prop.caster }) with
            ignoreTiming :=
              prop.resolutionIgnoreTiming || prop.origPerm.any (·.ignoreTiming) }
        else prop.origPerm
      g.validateFrontFaceCast prop.caster prop.original rawFace
        (origPermOverride := effPerm)
        (excludeIdOverride := some prop.spellId)
      if !prop.resolutionCast && prop.original.zone == .graveyard prop.original.owner &&
          !GameEvent.castWithFlashback g.events prop.spellId &&
          !GameEvent.castWithHarmonize g.events prop.spellId &&
          prop.chosenAltCast.isNone then
        let faceUpPermOk : Bool :=
          match prop.consumedGyRuleEffectId? with
          | some eid => (g.activeGyOneShotGrant? prop.caster prop.original).any (·.1 == eid)
          | none =>
            let gyOpts := g.legalGraveyardCastOptions prop.caster prop.original rawFace
              prop.hadFlashbackPerm prop.hadHarmonizePerm
            if prop.gyCastChoseNormalStatic then gyOpts.contains .normalStatic
            else gyOpts.any GyCastOption.isStaticPermission
        if !faceUpPermOk then
          throw s!"You may not cast {rawFace.name} face up from your graveyard"
    if let some maxMv := prop.maxCastManaValue? then
      let mv := g.objectManaValue spell
      if mv > maxMv then
        throw s!"{rawFace.name} has mana value {mv} (must be {maxMv} or less)"
    return g.changeProposals #[.morphAnnounced true]
  | .impending =>
    return g.changeProposals #[.impendingAnnounced true]
  | .costSpec =>
    if Game.isNoManaCostSuspendCard rawFace then
      throw s!"{rawFace.name} has no mana cost and must be cast using an alternative cost (CR 118.6)"
    return g.changeProposals #[.altCostAnnounced true, .staticAltCostOptions #[]]
  | .evoke | .escape | .mayhem =>
    if Game.isNoManaCostSuspendCard rawFace then
      throw s!"{rawFace.name} has no mana cost and must be cast using an alternative cost (CR 118.6)"
    return g.changeProposals #[.altCostAnnounced true]
  | .overload =>
    return g.changeProposals #[.overloadAnnounced true, .overloaded false]
  | .cleave =>
    return g.changeProposals #[.cleaveAnnounced true, .cleaved false]
  | .freeColorless =>
    if Game.isNoManaCostSuspendCard rawFace then
      throw s!"{rawFace.name} has no mana cost and must be cast using an alternative cost (CR 118.6)"
    return g.changeProposals #[.freeColorlessAnnounced true]
  | .webSlinging =>
    if Game.isNoManaCostSuspendCard rawFace then
      throw s!"{rawFace.name} has no mana cost and must be cast using an alternative cost (CR 118.6)"
    return g.changeProposals #[.webSlingingAnnounced true]
  | .bestow =>
    if Game.isNoManaCostSuspendCard rawFace then
      throw s!"{rawFace.name} has no mana cost and must be cast using an alternative cost (CR 118.6)"
    return g.changeProposals #[.bestowAnnounced true]
  | .mutate =>
    if Game.isNoManaCostSuspendCard rawFace then
      throw s!"{rawFace.name} has no mana cost and must be cast using an alternative cost (CR 118.6)"
    return g.changeProposals #[.mutateAnnounced true, .mutateCostOptions #[]]
  | .warp =>
    if Game.isNoManaCostSuspendCard rawFace then
      throw s!"{rawFace.name} has no mana cost and must be cast using an alternative cost (CR 118.6)"
    return g.changeProposals #[.warpAnnounced true, .warpCostOptions #[]]
  | .blitz =>
    if Game.isNoManaCostSuspendCard rawFace then
      throw s!"{rawFace.name} has no mana cost and must be cast using an alternative cost (CR 118.6)"
    return g.changeProposals #[.blitzAnnounced true, .blitzCostOptions #[]]
  | .dash =>
    if Game.isNoManaCostSuspendCard rawFace then
      throw s!"{rawFace.name} has no mana cost and must be cast using an alternative cost (CR 118.6)"
    return g.changeProposals #[.dashAnnounced true, .dashCostOptions #[]]
  | .spectacle =>
    if Game.isNoManaCostSuspendCard rawFace then
      throw s!"{rawFace.name} has no mana cost and must be cast using an alternative cost (CR 118.6)"
    return g.changeProposals #[.spectacleAnnounced true, .spectacleCostOptions #[]]
  | .freerunning =>
    if Game.isNoManaCostSuspendCard rawFace then
      throw s!"{rawFace.name} has no mana cost and must be cast using an alternative cost (CR 118.6)"
    return g.changeProposals #[.freerunningAnnounced true, .freerunningCostOptions #[]]
  | .surge =>
    if Game.isNoManaCostSuspendCard rawFace then
      throw s!"{rawFace.name} has no mana cost and must be cast using an alternative cost (CR 118.6)"
    return g.changeProposals #[.surgeAnnounced true, .surgeCostOptions #[]]
  | .prowl =>
    if Game.isNoManaCostSuspendCard rawFace then
      throw s!"{rawFace.name} has no mana cost and must be cast using an alternative cost (CR 118.6)"
    return g.changeProposals #[.prowlAnnounced true, .prowlCostOptions #[]]
  | .emerge =>
    if Game.isNoManaCostSuspendCard rawFace then
      throw s!"{rawFace.name} has no mana cost and must be cast using an alternative cost (CR 118.6)"
    return g.changeProposals #[.emergeAnnounced true, .emergeCostOptions #[]]
  | .disturb =>
    return g.changeProposals #[.altCostAnnounced true]
  | .moreThanMeetsTheEye =>
    if prop.mustCastConverted then
      throw s!"{rawFace.name} can only be cast converted this way (CR 702.162a)"
    if Game.isNoManaCostSuspendCard rawFace then
      throw s!"{rawFace.name} has no mana cost and must be cast using an alternative cost (CR 118.6)"
    if prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone && kwFace.moreThanMeetsTheEyeCost?.isSome then
      let effPerm :=
        if prop.resolutionCast then
          some { (prop.origPerm.getD { player := prop.caster }) with
            ignoreTiming :=
              prop.resolutionIgnoreTiming || prop.origPerm.any (·.ignoreTiming) }
        else prop.origPerm
      g.validateFrontFaceCast prop.caster prop.original rawFace
        (origPermOverride := effPerm)
        (excludeIdOverride := some prop.spellId)
      if !prop.resolutionCast && prop.original.zone == .graveyard prop.original.owner &&
          !GameEvent.castWithFlashback g.events prop.spellId &&
          !GameEvent.castWithHarmonize g.events prop.spellId &&
          prop.chosenAltCast.isNone then
        let frontPermOk : Bool :=
          match prop.consumedGyRuleEffectId? with
          | some eid => (g.activeGyOneShotGrant? prop.caster prop.original).any (·.1 == eid)
          | none =>
            let gyOpts := g.legalGraveyardCastOptions prop.caster prop.original rawFace
              prop.hadFlashbackPerm prop.hadHarmonizePerm
            if prop.gyCastChoseNormalStatic then gyOpts.contains .normalStatic
            else gyOpts.any GyCastOption.isStaticPermission
        if !frontPermOk then
          throw s!"You may not cast {rawFace.name}'s front face from your graveyard"
    if let some maxMv := prop.maxCastManaValue? then
      let mv := g.objectManaValue spell
      if mv > maxMv then
        throw s!"{rawFace.name} has mana value {mv} (must be {maxMv} or less)"
    return g.changeProposals #[.moreThanMeetsTheEyeAnnounced true, .moreThanMeetsTheEyeCostOptions #[]]

@[noinline] private def applyMorphToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (kwFace : CardDef) : Except String Game := do
  if kwFace.morphCost?.isNone then
    throw "That spell has no morph or disguise cost"
  if g.spellNameForbidden "" then
    throw "Nameless spells can't be cast"
  let isDisguise := kwFace.disguiseCost?.isSome
  if let some err := g.spellCastRuleForbiddenError? prop.caster prop.original (morphCharacteristicFace isDisguise) then
    throw err
  if !prop.allowFaceDown ||
      !g.canPlayFaceDownFromOrigin prop.caster prop.original
        (resolutionCast := prop.resolutionCast && !prop.resolutionOnlyExplicitPerm) then
    throw "That card can't be cast face down from its current zone (CR 601.3 / 702.37b / 702.168b)"
  let some morphPerm := g.proposalAltCleanPerm? prop (morphCharacteristicFace isDisguise)
    | checkCleanAltPermError g prop spell "Morph/disguise can be cast face down only when you could cast a creature spell (CR 702.37a–b / 702.168a–b)"
      return g
  let preSpell : GameObject :=
    { spell with
      id := prop.original.id
      zone := prop.original.zone
      exiledBy := prop.original.exiledBy
      controller := some prop.caster }
  let isStaticGyCast :=
    !prop.resolutionCast &&
      (match prop.original.zone with | .graveyard _ => true | _ => false) &&
      prop.original.owner == prop.caster &&
      (g.allPlayPermissionsFor prop.caster preSpell).isEmpty
  if isStaticGyCast then
    let fdProbe := g.morphFaceDownProbe prop.original
    match prop.consumedGyRuleEffectId? with
    | some eid =>
      if !(g.activeGyOneShotGrant? prop.caster fdProbe).any (·.1 == eid) then
        throw "That card can't be cast face down using the chosen graveyard permission (CR 601.3 / 702.37b)"
    | none =>
      if prop.gyCastChoseNormalStatic &&
          !g.controlsNonOneShotStaticPlayFromZone prop.caster fdProbe .graveyard &&
          (g.staticPlayFromZoneExtraCost? prop.caster fdProbe .graveyard).isNone then
        throw "That card can't be cast face down using the chosen graveyard permission (CR 601.3 / 702.37b)"
  let (effMorphPerm, gyPropChanges, onceSrc?, grantDie?, enterCtr?, enterAddSub?, consumedGyEffId?, entTap, statHaste, mSlot?, mAnn, mCands) :=
    if isStaticGyCast then
      let p := prop.caster
      let fdProbe := g.morphFaceDownProbe prop.original
      let fdExtraPair? := g.staticPlayFromZoneExtraCost? p fdProbe .graveyard
      let fdPerm : Option PlayPermission :=
        fdExtraPair?.map fun (ec, _) =>
          { player := p, landsAllowed := false, extraCost? := some ec }
      let (onceSrc?, grantDie?, enterCtr?, enterAddSub?, consumedGyEffId?) :
          Option ObjectId × Option Nat × Option CounterKind × Option CardSubtype × Option EffectId :=
        if prop.consumedGyRuleEffectId?.isSome then
          -- Preserve an explicitly selected one-shot permission (e.g. The Tomb of Aclazotz)
          (none, none, prop.staticEnterCounter?, prop.staticEnterAddSubtype?, prop.consumedGyRuleEffectId?)
        else
          match g.staticPlayFromZoneGrants? p fdProbe .graveyard with
          | some (onceId?, gd?, ctr?) => (onceId?, gd?, ctr?, none, none)
          | none =>
            if prop.gyCastChoseNormalStatic then
              -- Preserve an explicitly selected non-one-shot static permission (e.g. Muldrotha)
              (fdExtraPair?.bind Prod.snd, none, none, none, none)
            else
              match g.activeGyOneShotGrant? p fdProbe with
              | some (eid, ck?, sub?) =>
                if (g.availableMuldrothaSlotsFor p fdProbe (g.types fdProbe)).isEmpty &&
                    fdExtraPair?.isNone then
                  (none, none, ck?, sub?, some eid)
                else
                  (fdExtraPair?.bind Prod.snd, none, none, none, none)
              | none => (fdExtraPair?.bind Prod.snd, none, none, none, none)
      let muldrothaSlots : Array (ObjectId × CardType) :=
        if consumedGyEffId?.isNone &&
            (g.staticPlayFromZoneGrants? p fdProbe .graveyard).isNone &&
            fdExtraPair?.isNone then
          g.availableMuldrothaSlotsFor p fdProbe (g.types fdProbe)
        else #[]
      let (mSlot?, mAnn, mCands) :
          Option (ObjectId × CardType) × Bool × Array (ObjectId × CardType) :=
        if muldrothaSlots.isEmpty then (none, true, #[])
        else if muldrothaSlots.size == 1 then (muldrothaSlots[0]?, true, #[])
        else (none, false, muldrothaSlots)
      let entTap :=
        g.staticPlayFromZoneEntersTapped p fdProbe .graveyard ||
          fdPerm.any (·.entersTapped)
      let statHaste := g.staticPlayFromZoneGrantsHaste p fdProbe .graveyard
      let chgs : Array ProposalChange := #[
        .staticGyOnceSourceId onceSrc?,
        .grantDieExileGainLife grantDie?,
        .staticEnterCounter enterCtr?,
        .staticEnterAddSubtype enterAddSub?,
        .consumedGyRuleEffectId consumedGyEffId?,
        .permEntersTapped entTap,
        .staticGrantHaste statHaste,
        .muldrothaSlot mSlot?,
        .muldrothaSlotAnnounced mAnn,
        .muldrothaCandidates mCands
      ]
      (fdPerm, chgs, onceSrc?, grantDie?, enterCtr?, enterAddSub?, consumedGyEffId?, entTap, statHaste, mSlot?, mAnn, mCands)
    else
      (morphPerm, #[], prop.staticGyOnceSourceId?, prop.grantDieExileGainLife?,
        prop.staticEnterCounter?, prop.staticEnterAddSubtype?, prop.consumedGyRuleEffectId?,
        prop.permEntersTapped, prop.staticGrantHaste,
        prop.muldrothaSlot?, prop.muldrothaSlotAnnounced, prop.muldrothaCandidates)
  let extraLife := (effMorphPerm.bind (·.extraCost?) |>.map (·.payLife)).getD 0
  let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := if isDisguise then #[.morph, .disguise] else #[.morph]))
  let spell' := (g.findObject? prop.spellId).getD spell
  let prop' : ProposedSpell :=
    { prop with
      chosenAltCast := some .morph
      morphAnnounced := true
      payLife := extraLife
      alternativeCost := true
      origPerm := effMorphPerm
      staticGyOnceSourceId? := onceSrc?
      grantDieExileGainLife? := grantDie?
      staticEnterCounter? := enterCtr?
      staticEnterAddSubtype? := enterAddSub?
      consumedGyRuleEffectId? := consumedGyEffId?
      permEntersTapped := entTap
      staticGrantHaste := statHaste
      muldrothaSlot? := mSlot?
      muldrothaSlotAnnounced := mAnn
      muldrothaCandidates := mCands
      needsSacrificeOther := false
      sacrificeOtherPred? := none
      additionalChoiceCostSpec? := none
      needsDiscardCard := false }
  let (_, cost) := prop'.effectiveFaceAndCost g spell'
  return g.changeProposals
    (#[.chosenAltCast (some .morph), .morphAnnounced true, .cost cost, .payLife extraLife,
       .alternativeCost true, .origPerm effMorphPerm, .needsSacrificeOther false,
       .sacrificeOtherPred none, .additionalChoiceCostSpec none,
       .needsDiscardCard false] ++ gyPropChanges)

@[noinline] private def applyImpendingToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace kwFace : CardDef) : Except String Game := do
  let some (n, alt) := kwFace.impending | throw "That spell has no impending cost"
  let impFace : CardDef := { rawFace with manaCost := alt }
  let some impPerm := g.proposalAltCleanPerm? prop impFace
    | checkCleanAltPermError g prop spell s!"{rawFace.name} has sorcery speed"
      return g
  let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.impending n]))
  let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
    g.applyAltCostZeroXReset prop spell rawFace alt.containsX
  let addLife := entLife + escLife + bbLife
  let prop' : ProposedSpell :=
    { prop with
      chosenAltCast := some .impending
      impendingAnnounced := true
      payLife := addLife
      entwinePayLife := entLife
      escalatePayLife := escLife
      buybackPayLife := bbLife
      waterbendGenericCap := baseWbCap
      alternativeCost := true
      origPerm := impPerm }
  let (_, cost) := prop'.effectiveFaceAndCost g spell'
  return g.changeProposals
    (#[.chosenAltCast (some .impending), .impendingAnnounced true, .cost cost, .payLife addLife,
      .alternativeCost true, .origPerm impPerm] ++ xResetChgs)

@[noinline] private def applyCostSpecToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace : CardDef) : Except String Game := do
  let opts := g.proposalStaticAltCostOptions prop spell rawFace
  if opts.isEmpty then
    throw "That spell has no alternative cost"
  if h1 : opts.size = 1 then
    let opt := opts[0]'(by omega)
    let cs := opt.cost
    let altFace : CardDef := { rawFace with manaCost := cs.mana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its alternative cost"
        return g
    if !g.canPayStaticAltCostNonMana prop.caster prop.spellId cs then
      throw s!"{g.playerName prop.caster} cannot pay {cs.toNotation}"
    let g :=
      if opt.isSelfAlt then g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.selfAltCost]))
      else g
    let g :=
      match opt.onceSourceId? with
      | some srcId => g.record (GameEvent.optionalOnceActed g.turnNumber prop.caster srcId)
      | none => g
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let newPayLife := cs.payLife + entLife + escLife + bbLife
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .costSpec
        altCostAnnounced := true
        altCostSpec? := some cs
        altCostSourceId? := opt.onceSourceId?
        staticAltCostOptions := #[]
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        buybackPayLife := bbLife
        waterbendGenericCap := baseWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, cost) := prop'.effectiveFaceAndCost g spell'
    return g.changeProposals
      (#[.chosenAltCast (some .costSpec), .altCostAnnounced true, .altCostSpec (some cs),
        .altCostSourceId opt.onceSourceId?, .staticAltCostOptions #[],
        .cost cost, .payLife newPayLife, .alternativeCost true, .origPerm altPerm] ++ xResetChgs)
  else
    return g.changeProposals
      #[.chosenAltCast (some .costSpec), .altCostAnnounced true, .staticAltCostOptions opts,
        .alternativeCost true]

@[noinline] private def applyWarpToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace : CardDef) : Except String Game := do
  let warpCosts := g.proposalWarpCosts prop spell rawFace
  if warpCosts.isEmpty then
    throw "That spell has no warp cost"
  if h1 : warpCosts.size = 1 then
    let cs := warpCosts[0]'(by omega)
    let altFace : CardDef := { rawFace with manaCost := cs.mana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its warp cost"
        return g
    if !g.canPayStaticAltCostNonMana prop.caster prop.spellId cs then
      throw s!"{g.playerName prop.caster} cannot pay {cs.toNotation}"
    let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.warp]))
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let newPayLife := cs.payLife + entLife + escLife + bbLife
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .warp
        warpAnnounced := true
        warpCost? := some cs
        warpCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        waterbendGenericCap := baseWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, cost) := prop'.effectiveFaceAndCost g spell'
    return g.changeProposals
      (#[.chosenAltCast (some .warp), .warpAnnounced true, .warpCost (some cs), .warpCostOptions #[],
        .altCostAnnounced true, .altCostSpec (some cs), .cost cost, .payLife newPayLife,
        .alternativeCost true, .origPerm altPerm] ++ xResetChgs)
  else
    let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.warp]))
    return g.changeProposals
      #[.chosenAltCast (some .warp), .warpAnnounced true, .warpCostOptions warpCosts,
        .altCostAnnounced true, .alternativeCost true]

@[noinline] private def applyBlitzToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace : CardDef) : Except String Game := do
  let blitzCosts := g.proposalBlitzCosts prop spell rawFace
  if blitzCosts.isEmpty then
    throw "That spell has no blitz cost"
  if h1 : blitzCosts.size = 1 then
    let cs := blitzCosts[0]'(by omega)
    let altFace : CardDef := { rawFace with manaCost := cs.mana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its blitz cost"
        return g
    if !g.canPayStaticAltCostNonMana prop.caster prop.spellId cs then
      throw s!"{g.playerName prop.caster} cannot pay {cs.toNotation}"
    let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.blitz]))
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let newPayLife := cs.payLife + entLife + escLife + bbLife
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .blitz
        blitzAnnounced := true
        blitzCost? := some cs
        blitzCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        waterbendGenericCap := baseWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, cost) := prop'.effectiveFaceAndCost g spell'
    return g.changeProposals
      (#[.chosenAltCast (some .blitz), .blitzAnnounced true, .blitzCost (some cs), .blitzCostOptions #[],
        .altCostAnnounced true, .altCostSpec (some cs), .cost cost, .payLife newPayLife,
        .alternativeCost true, .origPerm altPerm] ++ xResetChgs)
  else
    let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.blitz]))
    return g.changeProposals
      #[.chosenAltCast (some .blitz), .blitzAnnounced true, .blitzCostOptions blitzCosts,
        .altCostAnnounced true, .alternativeCost true]

@[noinline] private def applyEvokeToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace kwFace : CardDef) : Except String Game := do
  let some cs := spellEvokeCost? kwFace
    | throw "That spell has no evoke cost"
  let altFace : CardDef := { rawFace with manaCost := cs.mana }
  let some altPerm := g.proposalAltCleanPerm? prop altFace
    | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its evoke cost"
      return g
  if !g.canPayStaticAltCostNonMana prop.caster prop.spellId cs then
    throw s!"{g.playerName prop.caster} cannot pay {cs.toNotation}"
  let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.evoke]))
  let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
    g.applyAltCostZeroXReset prop spell rawFace cs.containsX
  let newPayLife := cs.payLife + entLife + escLife + bbLife
  let prop' : ProposedSpell :=
    { prop with
      chosenAltCast := some .evoke
      altCostAnnounced := true
      altCostSpec? := some cs
      payLife := newPayLife
      entwinePayLife := entLife
      escalatePayLife := escLife
      buybackPayLife := bbLife
      waterbendGenericCap := baseWbCap
      alternativeCost := true
      origPerm := altPerm }
  let (_, cost) := prop'.effectiveFaceAndCost g spell'
  return g.changeProposals
    (#[.chosenAltCast (some .evoke), .altCostAnnounced true, .altCostSpec (some cs),
      .cost cost, .payLife newPayLife, .alternativeCost true, .origPerm altPerm] ++ xResetChgs)

@[noinline] private def applyDashToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace kwFace : CardDef) : Except String Game := do
  let dashCosts := g.proposalDashCosts prop spell rawFace
  if dashCosts.isEmpty then
    if (spellDashCosts kwFace).isEmpty then
      throw "That spell has no dash cost"
    else
      checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its dash cost"
      return g
  if dashCosts.size == 1 then
    let some cs := dashCosts[0]? | throw "That spell has no dash cost"
    let altFace : CardDef := { rawFace with manaCost := cs.mana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its dash cost"
        return g
    if !g.canPayStaticAltCostNonMana prop.caster prop.spellId cs then
      throw s!"{g.playerName prop.caster} cannot pay {cs.toNotation}"
    let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.dash]))
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let newPayLife := cs.payLife + entLife + escLife + bbLife
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .dash
        dashAnnounced := true
        dashCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        waterbendGenericCap := baseWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, cost) := prop'.effectiveFaceAndCost g spell'
    return g.changeProposals
      (#[.chosenAltCast (some .dash), .dashAnnounced true, .dashCostOptions #[],
        .altCostAnnounced true, .altCostSpec (some cs),
        .cost cost, .payLife newPayLife, .alternativeCost true, .origPerm altPerm] ++ xResetChgs)
  else
    let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.dash]))
    return g.changeProposals
      #[.chosenAltCast (some .dash), .dashAnnounced true, .dashCostOptions dashCosts,
        .altCostAnnounced true, .alternativeCost true]

@[noinline] private def applySpectacleToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace kwFace : CardDef) : Except String Game := do
  if !g.spectacleConditionMet prop.caster then
    throw "No opponent lost life this turn (CR 702.137a)"
  let spectacleCosts := g.proposalSpectacleCosts prop spell rawFace
  if spectacleCosts.isEmpty then
    if (spellSpectacleCosts kwFace).isEmpty then
      throw "That spell has no spectacle cost"
    else
      checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its spectacle cost"
      return g
  if spectacleCosts.size == 1 then
    let some cs := spectacleCosts[0]? | throw "That spell has no spectacle cost"
    let altFace : CardDef := { rawFace with manaCost := cs.mana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its spectacle cost"
        return g
    if !g.canPayStaticAltCostNonMana prop.caster prop.spellId cs then
      throw s!"{g.playerName prop.caster} cannot pay {cs.toNotation}"
    let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.spectacle]))
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let newPayLife := cs.payLife + entLife + escLife + bbLife
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .spectacle
        spectacleAnnounced := true
        spectacleCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        waterbendGenericCap := baseWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, cost) := prop'.effectiveFaceAndCost g spell'
    return g.changeProposals
      (#[.chosenAltCast (some .spectacle), .spectacleAnnounced true, .spectacleCostOptions #[],
        .altCostAnnounced true, .altCostSpec (some cs),
        .cost cost, .payLife newPayLife, .alternativeCost true, .origPerm altPerm] ++ xResetChgs)
  else
    let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.spectacle]))
    return g.changeProposals
      #[.chosenAltCast (some .spectacle), .spectacleAnnounced true, .spectacleCostOptions spectacleCosts,
        .altCostAnnounced true, .alternativeCost true]

@[noinline] private def applyFreerunningToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace kwFace : CardDef) : Except String Game := do
  if !g.freerunningConditionMet prop.caster then
    throw "No player was dealt combat damage this turn by an Assassin creature or commander you control (CR 702.173a)"
  let freerunningCosts := g.proposalFreerunningCosts prop spell rawFace
  if freerunningCosts.isEmpty then
    if (spellFreerunningCosts kwFace).isEmpty then
      throw "That spell has no freerunning cost"
    else
      checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its freerunning cost"
      return g
  if freerunningCosts.size == 1 then
    let some cs := freerunningCosts[0]? | throw "That spell has no freerunning cost"
    let extraHasX := prop.additionalCostPreservesX rawFace
    let nextChosenX? :=
      if !cs.containsX && !extraHasX && (spell.chosenX.isSome || rawFace.manaCost.containsX) then some 0 else spell.chosenX
    let altMana := g.entwineExtraMana prop cs (chosenX? := nextChosenX?)
    let altFace : CardDef := { rawFace with manaCost := altMana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its freerunning cost"
        return g
    if !g.canPayStaticAltCostNonMana prop.caster prop.spellId cs then
      throw s!"{g.playerName prop.caster} cannot pay {cs.toNotation}"
    let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.freerunning]))
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let altLife := g.entwineLifeCost prop cs (chosenX? := spell'.chosenX)
    let altWb := g.entwineWaterbendCap prop cs (chosenX? := spell'.chosenX)
    let newPayLife := altLife + entLife + escLife + bbLife
    let newWbCap := baseWbCap + altWb
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .freerunning
        freerunningAnnounced := true
        freerunningCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        waterbendActive := prop.waterbendActive || altWb > 0
        waterbendGenericCap := newWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, cost) := prop'.effectiveFaceAndCost g spell'
    let wbChanges : Array ProposalChange :=
      if altWb > 0 then #[.waterbendActive true, .waterbendGenericCap newWbCap] else #[]
    return g.changeProposals
      (#[.chosenAltCast (some .freerunning), .freerunningAnnounced true, .freerunningCostOptions #[],
        .altCostAnnounced true, .altCostSpec (some cs),
        .cost cost, .payLife newPayLife, .alternativeCost true, .origPerm altPerm] ++ xResetChgs ++ wbChanges)
  else
    let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.freerunning]))
    return g.changeProposals
      #[.chosenAltCast (some .freerunning), .freerunningAnnounced true, .freerunningCostOptions freerunningCosts,
        .altCostAnnounced true, .alternativeCost true]

@[noinline] private def applySurgeToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace kwFace : CardDef) : Except String Game := do
  if !g.surgeConditionMet prop.caster (some prop.spellId) then
    throw "Neither you nor a teammate has cast another spell this turn (CR 702.117a)"
  let surgeCosts := g.proposalSurgeCosts prop spell rawFace
  if surgeCosts.isEmpty then
    if (spellSurgeCosts kwFace).isEmpty then
      throw "That spell has no surge cost"
    else
      checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its surge cost"
      return g
  if surgeCosts.size == 1 then
    let some cs := surgeCosts[0]? | throw "That spell has no surge cost"
    let extraHasX := prop.additionalCostPreservesX rawFace
    let nextChosenX? :=
      if !cs.containsX && !extraHasX && (spell.chosenX.isSome || rawFace.manaCost.containsX) then some 0 else spell.chosenX
    let altMana := g.entwineExtraMana prop cs (chosenX? := nextChosenX?)
    let altFace : CardDef := { rawFace with manaCost := altMana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its surge cost"
        return g
    if !g.canPayStaticAltCostNonMana prop.caster prop.spellId cs then
      throw s!"{g.playerName prop.caster} cannot pay {cs.toNotation}"
    let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.surge]))
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let altLife := g.entwineLifeCost prop cs (chosenX? := spell'.chosenX)
    let altWb := g.entwineWaterbendCap prop cs (chosenX? := spell'.chosenX)
    let newPayLife := altLife + entLife + escLife + bbLife
    let newWbCap := baseWbCap + altWb
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .surge
        surgeAnnounced := true
        surgeCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        waterbendActive := prop.waterbendActive || altWb > 0
        waterbendGenericCap := newWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, cost) := prop'.effectiveFaceAndCost g spell'
    let wbChanges : Array ProposalChange :=
      if altWb > 0 then #[.waterbendActive true, .waterbendGenericCap newWbCap] else #[]
    return g.changeProposals
      (#[.chosenAltCast (some .surge), .surgeAnnounced true, .surgeCostOptions #[],
        .altCostAnnounced true, .altCostSpec (some cs),
        .cost cost, .payLife newPayLife, .alternativeCost true, .origPerm altPerm] ++ xResetChgs ++ wbChanges)
  else
    let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.surge]))
    return g.changeProposals
      #[.chosenAltCast (some .surge), .surgeAnnounced true, .surgeCostOptions surgeCosts,
        .altCostAnnounced true, .alternativeCost true]

@[noinline] private def applyProwlToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace kwFace : CardDef) : Except String Game := do
  if !g.prowlConditionMet prop.caster spell then
    throw "No source you controlled sharing a creature type with this spell dealt combat damage to a player this turn (CR 702.76a)"
  let prowlCosts := g.proposalProwlCosts prop spell rawFace
  if prowlCosts.isEmpty then
    if (spellProwlCosts kwFace).isEmpty then
      throw "That spell has no prowl cost"
    else
      checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its prowl cost"
      return g
  if prowlCosts.size == 1 then
    let some cs := prowlCosts[0]? | throw "That spell has no prowl cost"
    let extraHasX := prop.additionalCostPreservesX rawFace
    let nextChosenX? :=
      if !cs.containsX && !extraHasX && (spell.chosenX.isSome || rawFace.manaCost.containsX) then some 0 else spell.chosenX
    let altMana := g.entwineExtraMana prop cs (chosenX? := nextChosenX?)
    let altFace : CardDef := { rawFace with manaCost := altMana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its prowl cost"
        return g
    if !g.canPayStaticAltCostNonMana prop.caster prop.spellId cs then
      throw s!"{g.playerName prop.caster} cannot pay {cs.toNotation}"
    let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.prowl]))
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let altLife := g.entwineLifeCost prop cs (chosenX? := spell'.chosenX)
    let altWb := g.entwineWaterbendCap prop cs (chosenX? := spell'.chosenX)
    let newPayLife := altLife + entLife + escLife + bbLife
    let newWbCap := baseWbCap + altWb
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .prowl
        prowlAnnounced := true
        prowlCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        waterbendActive := prop.waterbendActive || altWb > 0
        waterbendGenericCap := newWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, cost) := prop'.effectiveFaceAndCost g spell'
    let wbChanges : Array ProposalChange :=
      if altWb > 0 then #[.waterbendActive true, .waterbendGenericCap newWbCap] else #[]
    return g.changeProposals
      (#[.chosenAltCast (some .prowl), .prowlAnnounced true, .prowlCostOptions #[],
        .altCostAnnounced true, .altCostSpec (some cs),
        .cost cost, .payLife newPayLife, .alternativeCost true, .origPerm altPerm] ++ xResetChgs ++ wbChanges)
  else
    let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.prowl]))
    return g.changeProposals
      #[.chosenAltCast (some .prowl), .prowlAnnounced true, .prowlCostOptions prowlCosts,
        .altCostAnnounced true, .alternativeCost true]

@[noinline] private def applyEmergeToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace kwFace : CardDef) : Except String Game := do
  let opts := g.proposalEmergeOptions prop spell rawFace
  if opts.isEmpty then
    if (spellEmergeOptions kwFace).isEmpty then
      throw "That spell has no emerge cost (CR 702.119)"
    else
      checkCleanAltPermError g prop spell "That spell cannot be cast for its emerge cost right now (CR 702.119)"
      return g
  if h1 : opts.size = 1 then
    let opt := opts[0]'(by omega)
    let cs := opt.cost
    let extraHasX := prop.additionalCostPreservesX rawFace
    let nextChosenX? :=
      if !cs.containsX && !extraHasX && (spell.chosenX.isSome || rawFace.manaCost.containsX) then some 0 else spell.chosenX
    let altMana := g.entwineExtraMana prop cs (chosenX? := nextChosenX?)
    let some altPerm := g.proposalAltCleanPerm? prop { rawFace with manaCost := altMana }
      | checkCleanAltPermError g prop spell "That spell cannot be cast for its emerge cost right now (CR 702.119)"
        return g
    if !g.canPayStaticAltCostNonMana prop.caster prop.spellId cs then
      throw s!"{g.playerName prop.caster} cannot pay {cs.toNotation}"
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let altLife := g.entwineLifeCost prop cs (chosenX? := spell'.chosenX)
    let altWb := g.entwineWaterbendCap prop cs (chosenX? := spell'.chosenX)
    let newPayLife := altLife + entLife + escLife + bbLife
    let newWbCap := baseWbCap + altWb
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .emerge
        emergeAnnounced := true
        emergeCost? := some opt
        emergeCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        waterbendActive := prop.waterbendActive || altWb > 0
        waterbendGenericCap := newWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, cost) := prop'.effectiveFaceAndCost g spell'
    let wbChanges : Array ProposalChange :=
      if altWb > 0 then #[.waterbendActive true, .waterbendGenericCap newWbCap] else #[]
    return g.changeProposals
      (#[.chosenAltCast (some .emerge), .emergeAnnounced true, .emergeCost (some opt),
        .emergeCostOptions #[], .altCostAnnounced true, .altCostSpec (some cs), .cost cost,
        .payLife newPayLife, .alternativeCost true, .origPerm altPerm] ++ xResetChgs ++ wbChanges)
  else
    return g.changeProposals
      #[.chosenAltCast (some .emerge), .emergeAnnounced true, .emergeCostOptions opts,
        .altCostAnnounced true, .alternativeCost true]

@[noinline] private def applyEscapeToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace : CardDef) : Except String Game := do
  let escCosts := g.playableEscapeCosts prop.caster prop.original rawFace
  let some cs := escCosts[0]?
    | throw "That spell has no escape cost"
  let altFace : CardDef := { rawFace with manaCost := cs.mana }
  let some altPerm := g.proposalAltCleanPerm? prop altFace
    | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its escape cost"
      return g
  let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.escape]))
  let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
    g.applyAltCostZeroXReset prop spell rawFace cs.containsX
  let newPayLife := cs.payLife + entLife + escLife + bbLife
  let prop' : ProposedSpell :=
    { prop with
      chosenAltCast := some .escape
      altCostAnnounced := true
      altCostSpec? := some cs
      payLife := newPayLife
      entwinePayLife := entLife
      escalatePayLife := escLife
      buybackPayLife := bbLife
      waterbendGenericCap := baseWbCap
      alternativeCost := true
      origPerm := altPerm }
  let (_, cost) := prop'.effectiveFaceAndCost g spell'
  return g.changeProposals
    (#[.chosenAltCast (some .escape), .altCostAnnounced true, .altCostSpec (some cs),
      .cost cost, .payLife newPayLife, .alternativeCost true, .origPerm altPerm] ++ xResetChgs)

@[noinline] private def applyMayhemToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace : CardDef) : Except String Game := do
  let mayhemCosts := g.playableMayhemCosts prop.caster prop.original rawFace
  let some cs := mayhemCosts[0]?
    | throw "That spell has no mayhem cost"
  let altFace : CardDef := { rawFace with manaCost := cs.mana }
  let some altPerm := g.proposalAltCleanPerm? prop altFace
    | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its mayhem cost"
      return g
  let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.mayhem]))
  let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
    g.applyAltCostZeroXReset prop spell rawFace cs.containsX
  let newPayLife := cs.payLife + entLife + escLife + bbLife
  let prop' : ProposedSpell :=
    { prop with
      chosenAltCast := some .mayhem
      altCostAnnounced := true
      altCostSpec? := some cs
      payLife := newPayLife
      entwinePayLife := entLife
      escalatePayLife := escLife
      buybackPayLife := bbLife
      waterbendGenericCap := baseWbCap
      alternativeCost := true
      origPerm := altPerm }
  let (_, cost) := prop'.effectiveFaceAndCost g spell'
  return g.changeProposals
    (#[.chosenAltCast (some .mayhem), .altCostAnnounced true, .altCostSpec (some cs),
      .cost cost, .payLife newPayLife, .alternativeCost true, .origPerm altPerm] ++ xResetChgs)

@[noinline] private def applyOverloadToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace kwFace : CardDef) : Except String Game := do
  let some cs := spellOverloadCost? kwFace
    | throw "That spell has no overload cost"
  let altFace : CardDef := { rawFace with manaCost := cs.mana }
  let some altPerm := g.proposalAltCleanPerm? prop altFace
    | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its overload cost"
      return g
  let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.overload]))
  let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
    g.applyAltCostZeroXReset prop spell rawFace cs.containsX
  let newPayLife := cs.payLife + entLife + escLife + bbLife
  let prop' : ProposedSpell :=
    { prop with
      chosenAltCast := some .overload
      overloadAnnounced := true
      overloaded := true
      altCostSpec? := some cs
      payLife := newPayLife
      entwinePayLife := entLife
      escalatePayLife := escLife
      buybackPayLife := bbLife
      waterbendGenericCap := baseWbCap
      alternativeCost := true
      origPerm := altPerm }
  let (_, cost) := prop'.effectiveFaceAndCost g spell'
  return g.changeProposals
    (#[.chosenAltCast (some .overload), .overloadAnnounced true, .overloaded true,
      .altCostSpec (some cs), .cost cost, .payLife newPayLife,
      .alternativeCost true, .origPerm altPerm] ++ xResetChgs)

@[noinline] private def applyCleaveToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace kwFace : CardDef) : Except String Game := do
  let some cs := spellCleaveCost? kwFace
    | throw "That spell has no cleave cost"
  let altFace : CardDef := { rawFace with manaCost := cs.mana }
  let some altPerm := g.proposalAltCleanPerm? prop altFace
    | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its cleave cost"
      return g
  let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.cleave]))
  let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
    g.applyAltCostZeroXReset prop spell rawFace cs.containsX
  let newPayLife := cs.payLife + entLife + escLife + bbLife
  let prop' : ProposedSpell :=
    { prop with
      chosenAltCast := some .cleave
      cleaveAnnounced := true
      cleaved := true
      altCostSpec? := some cs
      payLife := newPayLife
      entwinePayLife := entLife
      escalatePayLife := escLife
      buybackPayLife := bbLife
      waterbendGenericCap := baseWbCap
      alternativeCost := true
      origPerm := altPerm }
  let (_, cost) := prop'.effectiveFaceAndCost g spell'
  return g.changeProposals
    (#[.chosenAltCast (some .cleave), .cleaveAnnounced true, .cleaved true,
      .altCostSpec (some cs), .cost cost, .payLife newPayLife,
      .alternativeCost true, .origPerm altPerm] ++ xResetChgs)

@[noinline] private def applyFreeColorlessToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace : CardDef) : Except String Game := do
  let allOpts := g.spellStaticAltCostOptions prop.caster spell rawFace
      (origZoneKind := prop.original.zone.kind) (origPerm? := prop.origPerm)
  let some opt := (allOpts.find? (fun o => !o.isSelfAlt && o.cost == CostSpec.ofMana ManaCost.zero))
      <|> allOpts[0]?
    | throw "That spell has no free colorless alternative cost"
  let (cs, onceSrc?) := (opt.cost, opt.onceSourceId?)
  let altFace : CardDef := { rawFace with manaCost := cs.mana }
  let some altPerm := g.proposalAltCleanPerm? prop altFace
    | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its alternative cost"
      return g
  let g :=
    match onceSrc? with
    | some srcId => g.record (GameEvent.optionalOnceActed g.turnNumber prop.caster srcId)
    | none => g
  let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
    g.applyAltCostZeroXReset prop spell rawFace cs.containsX
  let newPayLife := cs.payLife + entLife + escLife + bbLife
  let prop' : ProposedSpell :=
    { prop with
      chosenAltCast := some .freeColorless
      freeColorlessAnnounced := true
      altCostSpec? := some cs
      altCostSourceId? := onceSrc?
      payLife := newPayLife
      entwinePayLife := entLife
      escalatePayLife := escLife
      buybackPayLife := bbLife
      waterbendGenericCap := baseWbCap
      alternativeCost := true
      origPerm := altPerm }
  let (_, cost) := prop'.effectiveFaceAndCost g spell'
  return g.changeProposals
    (#[.chosenAltCast (some .freeColorless), .freeColorlessAnnounced true,
      .altCostSpec (some cs), .altCostSourceId onceSrc?, .cost cost,
      .payLife newPayLife, .alternativeCost true, .origPerm altPerm] ++ xResetChgs)

@[noinline] private def applyWebSlingingToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace kwFace : CardDef) : Except String Game := do
  let some cs := spellWebSlingingCost? kwFace
    | throw "That spell has no web-slinging cost"
  if (g.creaturesControlledBy prop.caster).isEmpty then
    throw "You control no creature to return for web-slinging (CR 702.188a)"
  let altFace : CardDef := { rawFace with manaCost := cs.mana }
  let some altPerm := g.proposalAltCleanPerm? prop altFace
    | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its web-slinging cost"
      return g
  let fullCs := CostSpec.webSlingingFullCost cs
  let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.webSlinging]))
  let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
    g.applyAltCostZeroXReset prop spell rawFace fullCs.containsX
  let newPayLife := fullCs.payLife + entLife + escLife + bbLife
  let prop' : ProposedSpell :=
    { prop with
      chosenAltCast := some .webSlinging
      webSlingingAnnounced := true
      altCostSpec? := some fullCs
      payLife := newPayLife
      entwinePayLife := entLife
      escalatePayLife := escLife
      buybackPayLife := bbLife
      waterbendGenericCap := baseWbCap
      alternativeCost := true
      origPerm := altPerm }
  let (_, cost) := prop'.effectiveFaceAndCost g spell'
  return g.changeProposals
    (#[.chosenAltCast (some .webSlinging), .webSlingingAnnounced true,
      .altCostSpec (some fullCs), .cost cost, .payLife newPayLife,
      .alternativeCost true, .origPerm altPerm] ++ xResetChgs)

@[noinline] private def applyBestowToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace kwFace : CardDef) : Except String Game := do
  let some cs := spellBestowCost? kwFace
    | throw "That spell has no bestow cost"
  let bestowProbe := { spell with status := { spell.status with bestowed := true } }
  if (g.legalAuraTargetsOf prop.caster bestowProbe).isEmpty then
    throw "No legal creature target for bestow (CR 702.103b)"
  if let some eid := prop.consumedGyRuleEffectId? then
    let origBestow := { prop.original with status := { prop.original.status with bestowed := true } }
    if !(g.activeGyOneShotGrant? prop.caster origBestow).any (·.1 == eid) then
      throw "That spell can't be cast for its bestow cost using the chosen graveyard permission (CR 702.103b)"
  let altFace : CardDef := { rawFace with manaCost := cs.mana }
  let some altPerm := g.proposalAltCleanPerm? prop altFace
    | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its bestow cost"
      return g
  if !g.canPayStaticAltCostNonMana prop.caster prop.spellId cs then
    throw s!"{g.playerName prop.caster} cannot pay {cs.toNotation}"
  let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.bestow]))
  let g := g.changeObject spell.id (.bestowed true)
  let spellB := (g.findObject? prop.spellId).getD bestowProbe
  let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
    g.applyAltCostZeroXReset prop spellB rawFace cs.containsX
  let newPayLife := cs.payLife + entLife + escLife + bbLife
  let prop' : ProposedSpell :=
    { prop with
      chosenAltCast := some .bestow
      bestowAnnounced := true
      altCostSpec? := some cs
      payLife := newPayLife
      entwinePayLife := entLife
      escalatePayLife := escLife
      buybackPayLife := bbLife
      waterbendGenericCap := baseWbCap
      alternativeCost := true
      origPerm := altPerm }
  let (_, cost) := prop'.effectiveFaceAndCost g spell'
  return g.changeProposals
    (#[.chosenAltCast (some .bestow), .bestowAnnounced true, .altCostSpec (some cs),
      .cost cost, .payLife newPayLife, .alternativeCost true, .origPerm altPerm] ++ xResetChgs)

@[noinline] private def applyMutateToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace kwFace : CardDef) : Except String Game := do
  let mCosts := spellMutateCosts kwFace
  if mCosts.isEmpty then
    throw "That spell has no mutate cost"
  if (g.legalMutateTargetsOf prop.caster spell).isEmpty then
    throw "No legal non-Human creature you own to mutate onto (CR 702.140a)"
  let payable := mCosts.filter fun cs =>
    (g.proposalAltCleanPerm? prop { rawFace with manaCost := cs.mana }).isSome &&
      g.canPayStaticAltCostNonMana prop.caster prop.spellId cs
  if payable.isEmpty then
    throw s!"{g.playerName prop.caster} cannot pay mutate cost for {rawFace.name}"
  if h1 : payable.size = 1 then
    let cs := payable[0]'(by omega)
    let altFace : CardDef := { rawFace with manaCost := cs.mana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast for its mutate cost"
        return g
    let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.mutate]))
    let spellM := (g.findObject? prop.spellId).getD spell
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spellM rawFace cs.containsX
    let newPayLife := cs.payLife + entLife + escLife + bbLife
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .mutate
        mutateAnnounced := true
        mutateCost? := some cs
        mutateCostOptions := #[]
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        buybackPayLife := bbLife
        waterbendGenericCap := baseWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, cost) := prop'.effectiveFaceAndCost g spell'
    return g.changeProposals
      (#[.chosenAltCast (some .mutate), .mutateAnnounced true, .mutateCost (some cs),
        .mutateCostOptions #[], .altCostSpec (some cs),
        .cost cost, .payLife newPayLife, .alternativeCost true, .origPerm altPerm] ++ xResetChgs)
  else
    return g.changeProposals
      #[.chosenAltCast (some .mutate), .mutateAnnounced true, .mutateCostOptions payable]

@[noinline] private def applyMoreThanMeetsTheEyeToProposed (g : Game) (prop : ProposedSpell)
    (spell : GameObject) (rawFace kwFace : CardDef) : Except String Game := do
  if !prop.allowConverted then
    throw "That card can't be cast converted this way (CR 702.162a)"
  let some backFace := g.transformedBackFaceCardDef? prop.original
    | throw s!"{rawFace.name} has no castable back face (CR 702.162a)"
  let mtmteCosts := g.proposalMoreThanMeetsTheEyeCosts prop spell rawFace
  if mtmteCosts.isEmpty then
    if (spellMoreThanMeetsTheEyeCosts kwFace).isEmpty then
      throw "That spell has no More Than Meets the Eye cost"
    else
      checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast converted for its More Than Meets the Eye cost (CR 702.162a)"
      return g
  if g.spellNameForbidden backFace.name then
    throw s!"Spells named {backFace.name} can't be cast"
  if let some err := g.spellCastRuleForbiddenError? prop.caster prop.original backFace then
    throw err
  if !g.canPlayConvertedFromOrigin prop.caster prop.original backFace
      (resolutionCast := prop.resolutionCast && !prop.resolutionOnlyExplicitPerm) then
    throw "That card can't be cast converted from its current zone (CR 601.3 / 702.162a)"
  let preSpell : GameObject :=
    { spell with
      id := prop.original.id
      zone := prop.original.zone
      exiledBy := prop.original.exiledBy
      controller := some prop.caster }
  let isStaticGyCast :=
    !prop.resolutionCast &&
      (match prop.original.zone with | .graveyard _ => true | _ => false) &&
      prop.original.owner == prop.caster &&
      (g.allPlayPermissionsFor prop.caster preSpell).isEmpty
  let backProbe : GameObject :=
    { prop.original with
      printed := backFace
      status := { prop.original.status with transformed := true } }
  if isStaticGyCast then
    match prop.consumedGyRuleEffectId? with
    | some eid =>
      if !(g.activeGyOneShotGrant? prop.caster backProbe).any (·.1 == eid) then
        throw "That card can't be cast converted using the chosen graveyard permission (CR 601.3 / 702.162a)"
    | none =>
      if prop.gyCastChoseNormalStatic &&
          !g.controlsNonOneShotStaticPlayFromZone prop.caster backProbe .graveyard &&
          (g.staticPlayFromZoneExtraCost? prop.caster backProbe .graveyard).isNone then
        throw "That card can't be cast converted using the chosen graveyard permission (CR 601.3 / 702.162a)"
  if h1 : mtmteCosts.size = 1 then
    let cs := mtmteCosts[0]'(by omega)
    let altFace : CardDef := { backFace with manaCost := cs.mana }
    let some rawAltPerm := g.proposalAltCleanPerm? prop altFace
      | checkCleanAltPermError g prop spell s!"{rawFace.name} can't be cast converted for its More Than Meets the Eye cost (CR 702.162a)"
        return g
    if !g.canPayStaticAltCostNonMana prop.caster prop.spellId cs then
      throw s!"{g.playerName prop.caster} cannot pay {cs.toNotation}"
    let (effPerm, gyPropChanges, onceSrc?, grantDie?, enterCtr?, enterAddSub?, consumedGyEffId?, entTap, statHaste, mSlot?, mAnn, mCands) :=
      if isStaticGyCast then
        let p := prop.caster
        let bkExtraPair? := g.staticPlayFromZoneExtraCost? p backProbe .graveyard
        let bkPerm : Option PlayPermission :=
          bkExtraPair?.map fun (ec, _) =>
            { player := p, landsAllowed := false, extraCost? := some ec }
        let (onceSrc?, grantDie?, enterCtr?, enterAddSub?, consumedGyEffId?) :
            Option ObjectId × Option Nat × Option CounterKind × Option CardSubtype × Option EffectId :=
          if prop.consumedGyRuleEffectId?.isSome then
            (none, none, prop.staticEnterCounter?, prop.staticEnterAddSubtype?, prop.consumedGyRuleEffectId?)
          else
            match g.staticPlayFromZoneGrants? p backProbe .graveyard with
            | some (onceId?, gd?, ctr?) => (onceId?, gd?, ctr?, none, none)
            | none =>
              if prop.gyCastChoseNormalStatic then
                (bkExtraPair?.bind Prod.snd, none, none, none, none)
              else
                match g.activeGyOneShotGrant? p backProbe with
                | some (eid, ck?, sub?) =>
                  if (g.availableMuldrothaSlotsFor p backProbe (g.types backProbe)).isEmpty &&
                      bkExtraPair?.isNone then
                    (none, none, ck?, sub?, some eid)
                  else
                    (bkExtraPair?.bind Prod.snd, none, none, none, none)
                | none => (bkExtraPair?.bind Prod.snd, none, none, none, none)
        let muldrothaSlots : Array (ObjectId × CardType) :=
          if consumedGyEffId?.isNone &&
              (g.staticPlayFromZoneGrants? p backProbe .graveyard).isNone &&
              bkExtraPair?.isNone then
            g.availableMuldrothaSlotsFor p backProbe (g.types backProbe)
          else #[]
        let (mSlot?, mAnn, mCands) :
            Option (ObjectId × CardType) × Bool × Array (ObjectId × CardType) :=
          if muldrothaSlots.isEmpty then (none, true, #[])
          else if muldrothaSlots.size == 1 then (muldrothaSlots[0]?, true, #[])
          else (none, false, muldrothaSlots)
        let entTap :=
          g.staticPlayFromZoneEntersTapped p backProbe .graveyard ||
            bkPerm.any (·.entersTapped)
        let statHaste := g.staticPlayFromZoneGrantsHaste p backProbe .graveyard
        let chgs : Array ProposalChange := #[
          .staticGyOnceSourceId onceSrc?,
          .grantDieExileGainLife grantDie?,
          .staticEnterCounter enterCtr?,
          .staticEnterAddSubtype enterAddSub?,
          .consumedGyRuleEffectId consumedGyEffId?,
          .permEntersTapped entTap,
          .staticGrantHaste statHaste,
          .muldrothaSlot mSlot?,
          .muldrothaSlotAnnounced mAnn,
          .muldrothaCandidates mCands
        ]
        (bkPerm, chgs, onceSrc?, grantDie?, enterCtr?, enterAddSub?, consumedGyEffId?, entTap, statHaste, mSlot?, mAnn, mCands)
      else
        (rawAltPerm, #[], prop.staticGyOnceSourceId?, prop.grantDieExileGainLife?,
          prop.staticEnterCounter?, prop.staticEnterAddSubtype?, prop.consumedGyRuleEffectId?,
          prop.permEntersTapped, prop.staticGrantHaste,
          prop.muldrothaSlot?, prop.muldrothaSlotAnnounced, prop.muldrothaCandidates)
    let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.moreThanMeetsTheEye]))
    let spell' := (g.findObject? prop.spellId).getD spell
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell' backFace cs.containsX
    let extraLife := (effPerm.bind (·.extraCost?) |>.map (·.payLife)).getD 0
    let newPayLife := cs.payLife + extraLife + entLife + escLife + bbLife
    let needsSac := (g.mandatorySacrificeFilterFor? spell' backFace).isSome
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .moreThanMeetsTheEye
        moreThanMeetsTheEyeAnnounced := true
        moreThanMeetsTheEyeCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        buybackPayLife := bbLife
        waterbendGenericCap := baseWbCap
        alternativeCost := true
        origPerm := effPerm
        staticGyOnceSourceId? := onceSrc?
        grantDieExileGainLife? := grantDie?
        staticEnterCounter? := enterCtr?
        staticEnterAddSubtype? := enterAddSub?
        consumedGyRuleEffectId? := consumedGyEffId?
        permEntersTapped := entTap
        staticGrantHaste := statHaste
        muldrothaSlot? := mSlot?
        muldrothaSlotAnnounced := mAnn
        muldrothaCandidates := mCands
        needsSacrificeOther := needsSac
        sacrificeOtherPred? := none
        additionalChoiceCostSpec? := none
        needsDiscardCard := false }
    let (_, cost) := prop'.effectiveFaceAndCost g spell'
    return g.changeProposals
      (#[.chosenAltCast (some .moreThanMeetsTheEye), .moreThanMeetsTheEyeAnnounced true,
         .moreThanMeetsTheEyeCostOptions #[], .altCostAnnounced true, .altCostSpec (some cs),
         .cost cost, .payLife newPayLife, .alternativeCost true, .origPerm effPerm,
         .needsSacrificeOther needsSac, .sacrificeOtherPred none,
         .additionalChoiceCostSpec none, .needsDiscardCard false] ++ gyPropChanges ++ xResetChgs)
  else
    let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.moreThanMeetsTheEye]))
    return g.changeProposals
      #[.chosenAltCast (some .moreThanMeetsTheEye), .moreThanMeetsTheEyeAnnounced true,
        .moreThanMeetsTheEyeCostOptions mtmteCosts, .altCostAnnounced true, .alternativeCost true]

/-- Apply an alternative casting cost choice (Morph face-down CR 702.37a,
More Than Meets the Eye CR 702.162a, or Impending CR 702.176a) to the proposed spell
(CR 118.9a / 601.2b,f). -/
def applyAlternativeCastToProposed (g : Game) (choice : AlternativeCastChoice) (pay : Bool) :
    Except String Game := do
  let some prop := g.proposedSpell | throw "No spell is waiting for an alternative cast choice"
  let some spell := g.findObject? prop.spellId | throw "The spell left the stack"
  let rawFace := g.baseCard spell
  let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
  if !pay then
    return ← declineAlternativeCastToProposed g prop spell rawFace kwFace choice
  if !prop.gyCastAnnounced || prop.chosenAltCast.isSome || prop.sneakAttacker.isSome || prop.beamMeUpCreature.isSome ||
      GameEvent.castWithFlashback g.events prop.spellId ||
      (prop.origPerm.bind (·.prepareSource)).isSome ||
      g.isForcedWithoutManaCostProposal prop then
    throw "You can't apply more than one alternative cost to a spell (CR 118.9a)"
  match choice with
  | .morph => applyMorphToProposed g prop spell kwFace
  | .impending => applyImpendingToProposed g prop spell rawFace kwFace
  | .costSpec => applyCostSpecToProposed g prop spell rawFace
  | .evoke => applyEvokeToProposed g prop spell rawFace kwFace
  | .escape => applyEscapeToProposed g prop spell rawFace
  | .overload => applyOverloadToProposed g prop spell rawFace kwFace
  | .cleave => applyCleaveToProposed g prop spell rawFace kwFace
  | .freeColorless => applyFreeColorlessToProposed g prop spell rawFace
  | .webSlinging => applyWebSlingingToProposed g prop spell rawFace kwFace
  | .mayhem => applyMayhemToProposed g prop spell rawFace
  | .bestow => applyBestowToProposed g prop spell rawFace kwFace
  | .mutate => applyMutateToProposed g prop spell rawFace kwFace
  | .warp => applyWarpToProposed g prop spell rawFace
  | .blitz => applyBlitzToProposed g prop spell rawFace
  | .dash => applyDashToProposed g prop spell rawFace kwFace
  | .spectacle => applySpectacleToProposed g prop spell rawFace kwFace
  | .freerunning => applyFreerunningToProposed g prop spell rawFace kwFace
  | .surge => applySurgeToProposed g prop spell rawFace kwFace
  | .prowl => applyProwlToProposed g prop spell rawFace kwFace
  | .emerge => applyEmergeToProposed g prop spell rawFace kwFace
  | .disturb =>
    throw "Disturb must be chosen when casting from a graveyard (CR 702.146a)"
  | .moreThanMeetsTheEye => applyMoreThanMeetsTheEyeToProposed g prop spell rawFace kwFace

/-- Mark the proposed spell kicked and add the kicker cost. Supports both single kicker
(CR 702.33a) and multiple distinct kicker costs (CR 702.33b, e.g. Wastescape Battlemage). -/
def applyKickerToProposed (g : Game) (kick : Bool) : Except String Game := do
  let some prop := g.proposedSpell | throw "No spell is waiting for kicker"
  let some spell := g.findObject? prop.spellId | throw "The spell left the stack"
  let rawFace := g.baseCard spell
  let kwFace := { rawFace with keywords := g.proposedSpellKeywords prop spell }
  let kickers : Array CostSpec := kwFace.keywords.filterMap fun
    | .kicker cs _ => some cs
    | _ => none
  if kickers.isEmpty then
    if !kick then return g.changeProposals #[.kicked false, .kickerAnnounced true]
    else throw "That spell has no kicker"
  if prop.kickerNextIdx ≥ kickers.size then
    throw "The kicker ability doesn't let you pay a kicker cost more than once"
  let nextIdx := prop.kickerNextIdx + 1
  let done := nextIdx ≥ kickers.size
  if !kick then
    return g.changeProposals #[.kickerNextIdx nextIdx, .kickerAnnounced done]
  let some kcs := kickers[prop.kickerNextIdx]? | throw "That spell has no kicker"
  let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.kicker, .kickerCost kcs.manaCost]))
  let kickedCosts' := prop.kickedCosts.push kcs.manaCost
  let times' := prop.timesKicked + 1
  let prop' : ProposedSpell := {
    prop with
      kicked := true
      timesKicked := times'
      kickerNextIdx := nextIdx
      kickedCosts := kickedCosts'
      kickerAnnounced := done
  }
  let (_, cost) := prop'.effectiveFaceAndCost g spell
  return g.changeProposals #[
    .kicked true, .timesKicked times', .kickerNextIdx nextIdx,
    .kickedCosts kickedCosts', .kickerAnnounced done, .cost cost
  ]

/-- Announce paying a repeatable optional additional cost (`multikicker`, `squad`,
or `replicate`) `times` times on the proposed spell (CR 601.2b / 601.2f). -/
def applyRepeatableCostToProposed (g : Game) (tag : ParamKeywordTag) (times : Nat) :
    Except String Game := do
  let some prop := g.proposedSpell | throw "No spell is waiting for an additional cost announcement"
  let some spell := g.findObject? prop.spellId | throw "The spell left the stack"
  let g :=
    if times > 0 then
      let choice : AdditionalCostChoice :=
        match tag with
        | .multikicker => .multikicker times
        | .squad => .squad times
        | .replicate => .replicate times
        | _ => .multikicker times
      g.record (GameEvent.announced g.turnNumber spell.id (costs := #[choice]))
    else g
  let prop' : ProposedSpell :=
    match tag with
    | .multikicker => { prop with kicked := times > 0, timesKicked := times, kickerAnnounced := true }
    | .squad => { prop with timesSquad := times, squadAnnounced := true }
    | .replicate => { prop with timesReplicate := times, replicateAnnounced := true }
    | _ => prop
  let (_, cost) := prop'.effectiveFaceAndCost g spell
  let changes : Array ProposalChange :=
    match tag with
    | .multikicker => #[.kicked (times > 0), .timesKicked times, .kickerAnnounced true, .cost cost]
    | .squad => #[.timesSquad times, .squadAnnounced true, .cost cost]
    | .replicate => #[.timesReplicate times, .replicateAnnounced true, .cost cost]
    | _ => #[.cost cost]
  return g.changeProposals changes

/-- Promise a gift to `to`. Cannot promise more than once. -/
def applyGiftToProposed (g : Game) (to : Option PlayerId) : Except String Game := do
  let some prop := g.proposedSpell | throw "No spell is waiting for a gift"
  if prop.giftTo.isSome && to.isSome then
    throw "You can't pay a gift cost more than once"
  let some spell := g.findObject? prop.spellId | throw "The spell left the stack"
  let g :=
    match to with
    | some opp =>
      g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.gift opp]))
    | none => g
  return g.changeProposals #[.giftTo to, .giftAnnounced true]

/-- Untapped creatures `p` controls, taken in battlefield order until their
total power is at least `need` (heuristic / test idle choice). -/
def pickTeamworkCreatures (g : Game) (p : PlayerId) (need : Nat) : Array ObjectId :=
  let rec pick (cs : List GameObject) (acc : Array ObjectId) (total : Int) :
      Array ObjectId :=
    if total >= (need : Int) then acc
    else
      match cs with
      | [] => acc
      | o :: rest =>
        if o.status.tapped || g.power o ≤ 0 then pick rest acc total
        else pick rest (acc.push o.id) (total + g.power o)
  pick (g.creaturesControlledBy p).toList #[] 0

/-- Finish registering `.endStepReturn` for `exileUntilNextEndStep` once `g.move`
to `.exile` completes. -/
def finishExileUntilNextEndStep (g : Game) (ctrl : PlayerId) (fromId : ObjectId)
    (cause : EventCause) (tapped : Bool := false) (underController : Option PlayerId := none)
    (tappedIfPred? : Option ObjectPred := none)
    (enterCounters : Array (CounterKind × Nat) := #[])
    (ifEnteredUnderYourControl? : Option (ObjectId × CounterKind × Nat) := none)
    (enterTransformed : Bool := false)
    (enterCountersIf : Array (ObjectPred × CounterKind × ValueExpr) := #[]) : Game :=
  (g.followMovedAllToZone fromId (· == .exile)).foldl (fun g moved =>
    let g := g.registerDelayedTrigger
      { controller := ctrl, source := some moved
        kind := .endStepReturn moved.id tapped underController tappedIfPred? enterCounters ifEnteredUnderYourControl? enterTransformed enterCountersIf, cause }
    g.logMsg s!"{g.name moved} is exiled until the beginning of the next end step") g

/-- Exile `o` and return it at the beginning of the next end step. -/
def exileUntilNextEndStep (g : Game) (o : GameObject)
    (cause : Option EventCause := none) (tapped : Bool := false)
    (underController : Option PlayerId := none)
    (tappedIfPred? : Option ObjectPred := none)
    (enterCounters : Array (CounterKind × Nat) := #[])
    (ifEnteredUnderYourControl? : Option (ObjectId × CounterKind × Nat) := none)
    (triggerController? : Option PlayerId := none)
    (enterTransformed : Bool := false)
    (enterCountersIf : Array (ObjectPred × CounterKind × ValueExpr) := #[]) : Game :=
  let curCtrl := triggerController?.orElse (fun _ => g.controllerOf o)
  let (g, cause) :=
    match cause with
    | some c => (g, c)
    | none => g.allocDelayedCause curCtrl
  let ctrl := curCtrl.getD o.owner
  let (g, _) := g.move o.id .exile none (cause := some cause)
  if let .chooseReplacement .. := g.pending then
    g.chainWork
      (.finishPostStep (.finishExileUntilNextEndStep ctrl o.id cause tapped underController tappedIfPred? enterCounters ifEnteredUnderYourControl? enterTransformed enterCountersIf))
  else
    g.finishExileUntilNextEndStep ctrl o.id cause tapped underController tappedIfPred? enterCounters ifEnteredUnderYourControl? enterTransformed enterCountersIf

/-- Finish registering `.endStepReturnUnlessPays` for `exileUntilNextEndStepUnlessPays`
once `g.move` to `.exile` completes (Koya, Death from Above). -/
def finishExileUntilNextEndStepUnlessPays (g : Game) (ctrl : PlayerId) (fromId : ObjectId)
    (cost : CostSpec) (cause : EventCause) (tapped : Bool := false)
    (underController : Option PlayerId := none) : Game :=
  (g.followMovedAllToZone fromId (· == .exile)).foldl (fun g moved =>
    let g := g.registerDelayedTrigger
      { controller := ctrl, source := some moved
        kind := .endStepReturnUnlessPays moved.id cost tapped underController, cause }
    g.logMsg s!"{g.name moved} is exiled until the beginning of the next end step") g

/-- Exile `o` and return it at the beginning of the next end step unless its owner pays `cost`
(Koya, Death from Above). -/
def exileUntilNextEndStepUnlessPays (g : Game) (ctrl : PlayerId) (o : GameObject)
    (cost : CostSpec) (cause : Option EventCause := none) (tapped : Bool := false)
    (underController : Option PlayerId := none) : Game :=
  let (g, cause) :=
    match cause with
    | some c => (g, c)
    | none => g.allocDelayedCause (some ctrl)
  let (g, _) := g.move o.id .exile none (cause := some cause)
  if let .chooseReplacement .. := g.pending then
    g.chainWork
      (.finishPostStep (.finishExileUntilNextEndStepUnlessPays ctrl o.id cost cause tapped underController))
  else
    g.finishExileUntilNextEndStepUnlessPays ctrl o.id cost cause tapped underController

end Game
end Mtg.Engine
