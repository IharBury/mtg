import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-! ### Phase 28 Item 2: Idle-priority & mid-proposal `concede` / `Concede.runConcedeTail`
(`popEmptyContinuationFrames`, `runSba`, `promptTriggerTargetsIfNeeded`) and
`chooseCastFromLooked` / `castAsPartOfResolution` outer `TaskFrame` preservation below `.proposalScope` -/
section Phase28Item2EventAlignment

-- 1. Mid-proposal `concede` pops trailing empty `ContinuationFrame`s, runs SBAs (`runSba := true`)
--    and calls `promptTriggerTargetsIfNeeded` in `Concede.runConcedeTail`, and
--    `castAsPartOfResolution` / `chooseCastFromLooked` preserve outer tasks below
--    the delimited `.proposalScope` boundary (CR 117.3 / 603.3 / 608.2g / 704.3 / 800.4a).
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g3 := mkThreePlayer27i1 2821

  -- 1a. Mid-proposal `concede`: `p1` is proposing a spell (`g.proposedSpell.isSome`) with an empty
  --     trailing `ContinuationFrame` (`{}`) while `p0` controls a 2/2 Bear with 2 marked damage AND
  --     a stacked targeted trigger (`triggerNeedingTargets`) is waiting for `p0` to choose targets.
  --     When `p1` concedes, `stepConcedeTail` aborts the proposal, pops the empty continuation
  --     frame, runs SBAs, destroys the lethally damaged Bear via SBA 704.5g, and
  --     prompts `p0` for the trigger's targets via `promptTriggerTargetsIfNeeded`!
  let gMid0 :=
    insertObject (addPermanent g3 bear p0 p0) bear p1 (.hand p1)
  let p0BearId := (gMid0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let p1HandId := (gMid0.player p1).hand.back!
  let propP1 : ProposedSpell := {
    caster := p1, cost := default, spellId := p1HandId, original := gMid0.object! p1HandId
  }
  let gMid1 :=
    (((gMid0.markDamageOn (gMid0.object! p0BearId) 2 "lethal" (cause := some testCause)).putReflexiveTrigger
      p0 none { targets := .player, body := Instruction.gainLifeFixed 1 }).change
      (.pushContinuationFrame {})).changes #[
      .pending (.activateManaAbilities p1),
      .proposedSpell (some propP1)
    ]
  let gAfterMidConcede := mustApply gMid1 p1 .concede
  let midProposalConcedeSbaAndTrigOk :=
    (gAfterMidConcede.player p1).leftTheGame &&
    gAfterMidConcede.continuations.isEmpty &&
    (gAfterMidConcede.followMovedToZone? p0BearId (· == .graveyard p0)).isSome &&
    gAfterMidConcede.pending == .chooseTargets p0

  -- 1b. `castAsPartOfResolution` and `chooseCastFromLooked` preserve outer tasks on `g.tasks`
  --     below the new delimited `.proposalScope` frame:
  let costSpellDef : CardDef := {
    name := "P28i2 Free Sac Bolt"
    manaCost := ⟨#[.colored .red]⟩
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.gainLifeFixed 1 }, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
  }
  let stashedTask : TaskFrame :=
    .interp { ctx := { controller := p0 }, queue := #[Instruction.scryFixed 1], stack := #[] }
  let gCastRes0 :=
    ((insertObject (addPermanent miniAfterDraw bear p0 p0) costSpellDef p0 .exile).change
      (.pushContinuationFrame {})).change (.pushTask stashedTask)
  let exBoltId := (gCastRes0.objects.filter (fun o => o.zone == .exile && o.name == costSpellDef.name))[0]!.id
  let gCastRes1 := gCastRes0.castAsPartOfResolution p0 exBoltId (withoutManaCost := true)
  let castAsPartOfResStashOk :=
    gCastRes1.tasks.back?.any TaskFrame.isProposalScope &&
    gCastRes1.tasks.pop.back? == some stashedTask &&
    gCastRes1.proposedSpell.isSome

  let gLookCast0 :=
    ((insertObject (addPermanent miniAfterDraw bear p0 p0) costSpellDef p0 (.library p0)).changes #[
      .pushContinuationFrame {},
      .pushTask stashedTask ])
  let libBoltId := (gLookCast0.player p0).library.back!
  let gLookCast1 := gLookCast0.change (.pending (.resolutionChoice p0 (.castDuringResolution (.looked p0 #[libBoltId] 5))))
  let gLookCast2 :=
    match gLookCast1.apply p0 (.cast libBoltId) with
    | .ok g' => g'
    | .error e => panic! e
  let chooseCastFromLookedStashOk :=
    gLookCast2.tasks.back?.any TaskFrame.isProposalScope &&
    gLookCast2.tasks.pop.back? == some stashedTask &&
    gLookCast2.proposedSpell.isSome

  mustHold "1a.midProposalConcedeSbaAndTrigOk" midProposalConcedeSbaAndTrigOk &&
  mustHold "1b.castAsPartOfResStashOk" castAsPartOfResStashOk &&
  mustHold "1b.chooseCastFromLookedStashOk" chooseCastFromLookedStashOk &&
  mustHold "1.replay" (replayOk #[gAfterMidConcede, gCastRes1, gLookCast2])

end Phase28Item2EventAlignment

/-! ### Phase 28 Item 3: 2HG `.assignCombatDamage` `redirectPendingAfterLeave` &
remaining `g.stillInGame` (`leftTheGame` vs `.lost`) guards -/
section Phase28Item3EventAlignment

-- 1. 2HG `.assignCombatDamage` `redirectPendingAfterLeave` teammate takeover & defender-stillInGame
--    check, plus `g.stillInGame` guards across `Core`, `Library`, `SacrificeDiscard`, `Choices`,
--    `Interpreter`, and `Tokens` when `leftTheGame == true` (CR 510.1c / 800.4a,c–d / 810.7).
namespace Part6G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g2hg := mkTwoHeadedGiant27i4 2831

-- 1a. In 2HG, `p1` controls a 3/3 creature attacking `p2`, blocked by two 2/2 Bears controlled
--     by `p2`. While `g.pending == .assignCombatDamage p0 true`, if `p0` leaves via
--     `playerLeavesGame p0`, surviving teammate `p1` takes over the prompt
--     (`g.pending == .assignCombatDamage p1 true`):
private def hillGiant : CardDef := { bear with name := "P28i3 Giant", power := some (.fixed 3), toughness := some (.fixed 3) }

private def gCombat0 :=
  addPermanent (addPermanent (addPermanent g2hg hillGiant p1 p1) bear p2 p2) bear p2 p2

private def atkId := (gCombat0.permanentsOf p1).find? (·.name == hillGiant.name) |>.get!.id

#guard
  let p2Bears := (gCombat0.permanentsOf p2).filter (·.name == bear.name)
  let blk0 := p2Bears[0]!.id
  let blk1 := p2Bears[1]!.id
  let gCombat1 :=
    (((gCombat0.record
      (GameEvent.attackersDeclared gCombat0.turnNumber p0 #[
        (gCombat0.snapshot (gCombat0.object! atkId), .player p2)
      ])).record
      (GameEvent.blockersDeclared gCombat0.turnNumber p2 #[
        (gCombat0.snapshot (gCombat0.object! blk0), atkId),
        (gCombat0.snapshot (gCombat0.object! blk1), atkId)
      ])).change (.pending (.assignCombatDamage p0 true)))
  let gAfterP0Leave := gCombat1.playerLeavesGame p0
  let teammateTakeoverOk :=
    (gAfterP0Leave.player p0).leftTheGame &&
    gAfterP0Leave.stillInGame p1 &&
    gAfterP0Leave.pending == .assignCombatDamage p1 true
  mustHold "1a.teammateTakeoverOk" teammateTakeoverOk &&
  mustHold "1.replay" (replayOk #[gAfterP0Leave])

#guard
  -- 1b. Remaining `g.stillInGame` guards when `p1` has `leftTheGame == true`:
  let g3 := mkThreePlayer27i1 2832
  let gLeftOnly :=
    g3.record (GameEvent.playerLeftGame g3.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))
  let sIdx := gLeftOnly.events.size
  let gRecruit := gLeftOnly.finishBeginRecruit p1
  let gShuffle := gLeftOnly.shuffleLibrary p1
  let gSacCreats := gLeftOnly.applyEffect p1 Effect.triggerEachPlayerSacrificesCreature #[]
  let gVillainCon := gLeftOnly.applyTriggeredAbility p1 (.onWatch Effect.watchVillainConniveOnce) (some atkId) #[.permanent atkId]
  let gSacLeast := gLeftOnly.sacrificeLeastPowerCreature p1
  let gDiscHand := gLeftOnly.applyEffect p1 { body := .moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard } #[]
  let gExSub := gLeftOnly.applyEffect p1 (Effect.exileTopPlayIfYouControlSubtype 2 "Elf") #[]
  let gRiddles := gLeftOnly.applyEffect p1
    { body := .player (.inspectLibrary {
        source := .topCards .you (.const 4)
        action := .splitIntoPiles .you (.matching .opponent .any) 2 (.hand .owner) .exile
      }) } #[]
  let gTreasures := gLeftOnly.createTreasureTokens p1 2
  let gGainLifeSearch := gLeftOnly.applyEffect p0 (Effect.gainLifeSearchBasicPlusOne 2) #[.player p1] (sourceId := some atkId)
  let stillInGameGuardsOk :=
    !gLeftOnly.stillInGame p1 &&
    (gLeftOnly.player p1).leftTheGame &&
    !gLeftOnly.defendingPlayers.contains p1 &&
    !gLeftOnly.apnapPlayers.contains p1 &&
    gLeftOnly.nextLiving p0 == p2 &&
    gRecruit.events.size == sIdx &&
    gShuffle.events.size == sIdx &&
    gSacCreats.pending == .none &&
    gSacCreats.battlefield.size == gLeftOnly.battlefield.size &&
    gVillainCon.pending == .none &&
    !(gVillainCon.events.extract sIdx gVillainCon.events.size).any (fun e =>
      match e.change with | .rules _ => true | .engine _ => false) &&
    gSacLeast.events.size == sIdx &&
    gDiscHand.pending == .none &&
    !(gDiscHand.events.extract sIdx gDiscHand.events.size).any (fun e =>
      match e.change with | .rules _ => true | .engine _ => false) &&
    !(gExSub.events.extract sIdx gExSub.events.size).any (fun e =>
      match e.change with | .rules _ => true | .engine _ => false) &&
    (gExSub.player p1).library == (gLeftOnly.player p1).library &&
    gRiddles.pending == .none &&
    !(gRiddles.events.extract sIdx gRiddles.events.size).any (fun e =>
      match e.change with | .rules _ => true | .engine _ => false) &&
    gTreasures.battlefield.size == gLeftOnly.battlefield.size &&
    gTreasures.log.back? == some "no token is created (CR 800.4b)" &&
    gGainLifeSearch.log.contains "The target is no longer legal"
  mustHold "1b.stillInGameGuardsOk" stillInGameGuardsOk &&
  mustHold "1.replay" (replayOk #[gLeftOnly]) &&
  mustHold "1.replay" (replayOk #[gSacCreats]) &&
  mustHold "1.replay" (replayOk #[gTreasures]) &&
  mustHold "1.replay" (replayOk #[gGainLifeSearch])

end Part6G2


end Phase28Item3EventAlignment

/-! ### Phase 28 Item 4: *Palantír* `.influence` / Aura & Equipment `.attachedHost` /
`.damageEqualSourcePower` LKI fallbacks and remaining Layer 1 `g.name` / `g.nameWithToken` reads -/
section Phase28Item4EventAlignment

-- 1. CR 608.2h / 613.1a:
--    *Palantír* optional draw/mill decline LKI `.influence` counter reads via `g.damageSourceById?`,
--    Aura & Equipment `attachedTo` LKI fallbacks across `Game.resolveObjectIds ... .attachedHost`,
--    `Interpreter` tap-enchanted/unprepare/attach/removeCounters,
--    `.damageEqualSourcePower` LKI power fallback, and Layer 1 `g.name` / `g.nameWithToken` log reads.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gBase := addPermanent (addPermanent miniAfterDraw bear p0 p0) bear p1 p1
  let p0BearId := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let p1BearId := (gBase.permanentsOf p1).find? (·.name == bear.name) |>.get!.id

  -- 1a. *Palantír* LKI `.influence` counter fallback when *Palantír* left the battlefield with
  --     3 `.influence` counters before the optional draw/mill choice resolves:
  let palDef : CardDef := { name := "Palantír of Orthanc", types := #[.artifact] }
  let gPal0 := addPermanent gBase palDef p0 p0
  let palId := (gPal0.permanentsOf p0).find? (·.name == palDef.name) |>.get!.id
  let (gPalDeparted, _) :=
    (gPal0.recordPutCounters palId .influence 3 (byPlayer := some p0) (cause := some testCause)).move
      palId (.graveyard p0) none (cause := some testCause)
  let palOptEff : Effect := {
    targets := .opponent
    body := .optional (.target 0) none
      (Instruction.drawFixed 1)
      (.bind ⟨0⟩ (Instruction.mill (.counterCount (some .influence) .this))
        (.life (.lose (.target 0) (.aggregate .sum (.stat .manaValue) (.stepObjects ⟨0⟩)))))
  }
  let gPalOffered := (gPalDeparted.change (.pushContinuationFrame {})).applyAbilityEffect p0 palOptEff #[.player p1] (some palId)
  let palOfferLogOk :=
    (match gPalOffered.pending with
     | .resolutionChoice q (.chooseBool _ _ _ _ _ src guard) =>
       q == p1 && src == some palId && guard.subjectPlayer? == some p0
     | _ => false) &&
    gPalOffered.log.any (·.contains "may have")
  let libBefore := (gPalOffered.player p0).library.size
  let gPalDeclined := mustApply gPalOffered p1 .decline
  let palDeclineMillOk :=
    (gPalDeclined.player p0).library.size + 3 == libBefore

  -- 1b. Aura & Equipment LKI `attachedTo` fallback when the Aura/Equipment left the battlefield
  --     while attached to `p0BearId`:
  let auraDef : CardDef := {
    name := "P28i4 Test Aura"
    types := #[.enchantment]
    subtypes := #[.aura]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisEnters { body := Instruction.gainLifeFixed 1 }]
  }
  let equipDef : CardDef := { name := "P28i4 Test Equip", types := #[.artifact], subtypes := #[.equipment] }
  let gAura0 :=
    addPermanent (addPermanent gBase auraDef p0 p0) equipDef p0 p0
  let auraId := (gAura0.permanentsOf p0).find? (·.name == auraDef.name) |>.get!.id
  let equipId := (gAura0.permanentsOf p0).find? (·.name == equipDef.name) |>.get!.id
  let gAuraAttached :=
    (gAura0.record (GameEvent.attached gAura0.turnNumber (gAura0.snapshot (gAura0.object! auraId)) p0BearId (cause := testCause))).recordPutCounters
      p0BearId .plusOnePlusOne 2 (byPlayer := some p0) (cause := some testCause)
  let (gAuraDeparted, _) := gAuraAttached.move auraId (.graveyard p0) none (cause := some testCause)
  -- `Game.resolveObjectIds ... .attachedHost` finds `p0BearId` via LKI:
  let attachedHostLkiOk :=
    Game.resolveObjectIds gAuraDeparted { controller := p0, sourceId := some auraId } .attachedHost == #[p0BearId]
  -- Unified tap-enchanted + unprepare taps `p0BearId` via LKI:
  let gFraTapHost :=
    gAuraDeparted.applyAbilityEffect p0
      { body := .seq #[Instruction.tap .attachedHost, .permanent (.setDesignation .attachedHost .prepared false)] }
      #[] (some auraId)
  -- Unified `Instruction.tap .attachedHost` taps `p0BearId` via LKI:
  let gTrigTapHost := gAuraDeparted.applyAbilityEffect p0 { body := Instruction.tap .attachedHost } #[] (some auraId)
  -- Unified `.permanent (.attach ... .attachedHost)` attaches `equipId` to `p0BearId` via LKI:
  let gTrigAttachHost :=
    gAuraDeparted.applyAbilityEffect p0
      { body := .permanent (.attach (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .controlledBy .you])) .attachedHost) }
      #[] (some auraId)
  -- Unified `.permanent (.modifyCounters (.remove none .anyNumber) .attachedHost)` removes all counters from `p0BearId` via LKI:
  let gTrigRemCntHost :=
    gAuraDeparted.applyAbilityEffect p0
      { body := .permanent (.modifyCounters (.remove none .anyNumber true) .attachedHost) }
      #[] (some auraId)
  let auraHostLkiFallbacksOk :=
    attachedHostLkiOk &&
    (gFraTapHost.object! p0BearId).status.tapped &&
    (gTrigTapHost.object! p0BearId).status.tapped &&
    (gTrigAttachHost.object! equipId).attachedTo == some p0BearId &&
    (gTrigRemCntHost.object! p0BearId).status.plusOnePlusOne == 0

  -- 1c. Unified `Instruction.dealDamage (.targetSlot 0) (.objectStat .power .this)` uses LKI
  --     when the source left the battlefield with pumped power (2 + 2 = 4) before resolution:
  let (gBearPumpedDeparted, _) :=
    (gBase.recordPutCounters p0BearId .plusOnePlusOne 2 (byPlayer := some p0) (cause := some testCause)).move
      p0BearId (.graveyard p0) none (cause := some testCause)
  let gDmgEqPow :=
    (gBearPumpedDeparted.change
      (.pushContinuationFrame { resolvingAbility := some p0BearId })).applyAbilityEffect
      p0 { targets := .creature, body := Instruction.dealDamage (.targetSlot 0) (.objectStat .power .this) }
      #[.permanent p1BearId] (some p0BearId)
  let dmgEqSourcePowerLkiOk :=
    (gDmgEqPow.object! p1BearId).status.damage == 4

  -- 1d. Layer 1 `g.name` / `g.nameWithToken` reads on copied objects:
  let cloneNameCard : CardDef := { bear with name := "P28i4 Layer1 Copy Name" }
  let gCopiedBear :=
    gBase.createEffect
      (.layered (.objects #[p0BearId]) (.copy cloneNameCard) .indefinite)
      (cause := some testCause)
  let layer1NameOk :=
    gCopiedBear.name (gCopiedBear.object! p0BearId) == "P28i4 Layer1 Copy Name" &&
    gCopiedBear.nameWithToken (gCopiedBear.object! p0BearId) == "P28i4 Layer1 Copy Name"

  mustHold "1a.palantirLkiOk" (palOfferLogOk && palDeclineMillOk) &&
  mustHold "1b.auraHostLkiFallbacksOk" auraHostLkiFallbacksOk &&
  mustHold "1c.dmgEqSourcePowerLkiOk" dmgEqSourcePowerLkiOk &&
  mustHold "1d.layer1NameOk" layer1NameOk &&
  mustHold "1.replay"
    (replayOk #[gPalOffered, gPalDeclined, gFraTapHost, gTrigTapHost, gTrigAttachHost, gTrigRemCntHost, gDmgEqPow, gCopiedBear])

end Phase28Item4EventAlignment

/-! ### Phase 29 Item 1: Co-departing `.chooseReplacement` preservation in `playerLeavesGameCore`,
`redirectPendingAfterLeave` retarget cleanup when `q != p`, and `.crew` / `.zemoBoastExile` /
`.chooseTeamworkCreatures` `.restorePending`, `checkReversal`, & `decline` revalidation -/
section Phase29Item1EventAlignment

-- 1. Co-departing `.chooseReplacement` preservation (`allowLost := true` in `replacementChoiceValid`
--    inside `playerLeavesGameCore`), `redirectPendingAfterLeave` stack-object retarget cleanup
--    when `q != p`, and `.crew` / `.zemoBoastExile` / `.chooseTeamworkCreatures` revalidation
--    across `.restorePending`, `checkReversal`, `decline`, `pickTeamworkCreatures`, `Game.applyIdle`,
--    and `Agent.choose` (CR 601.2b,h / 602.2b / 616.1 / 702.122a / 702.142a / 734.1 / 800.4a).
namespace Part6G4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

-- 1b. `redirectPendingAfterLeave` retarget cleanup when `q != p`:
--     * `.mayChangeSpellTarget spellId 0 #[]`: clears when `spellId` left `.stack` during `p1`'s leave,
--       keeps when `spellId` is still on `.stack`:
private def boltDef : CardDef := {
  name := "P29i1 Bolt", manaCost := ⟨#[.colored .red]⟩, types := #[.instant]
  spellAbility := some { effect := { targets := .player, body := Instruction.dealDamageFixed (.targetSlot 0) 3 } }
}

-- 1c. `.crew`, `.zemoBoastExile`, and `.teamworkCreatures` revalidation in `.restorePending`,
--     proposal-scope unwind, `decline`, `pickTeamworkCreatures`, `Game.applyIdle`, and `Agent.choose`:
private def wall04 : CardDef := { bear with name := "P29i1 Wall 0/4", power := some (.fixed 0), toughness := some (.fixed 4) }

private def vehicleDef : CardDef := {
  name := "P29i1 Skiff", types := #[.artifact], subtypes := #[.vehicle]
  power := some (.fixed 4), toughness := some (.fixed 4)
}

private def blackMv15 : CardDef := {
  name := "P29i1 Fifteen Black"
  manaCost := { symbols := Array.replicate 15 (.colored .black) }
  types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2)
}

private def gCost0 :=
  insertObject (insertObject (addPermanent (addPermanent (addPermanent miniAfterDraw wall04 p0 p0) bear p0 p0) vehicleDef p0 p0)
    blackMv15 p0 (.graveyard p0)) boltDef p0 (.hand p0)

private def bearId := (gCost0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

private def handBoltId := (gCost0.player p0).hand.back!

private def _sharedTuple33 :=
  ((gCost0.changes #[.pushContinuationFrame {}, .pushProposalScope p0 (.spell true)]).move
    handBoltId .stack (some p0) (cause := some testCause))
private def gCost1 := _sharedTuple33.1
private def stackBoltId := _sharedTuple33.2

private def propCost : ProposedSpell := {
  caster := p0, cost := default, spellId := stackBoltId, original := gCost0.object! handBoltId
}

private def gWithProp :=
  gCost1.changes #[.pushStack { objectId := stackBoltId, controller := p0, targets := #[] }, .proposedSpell (some propCost)]

private def gTwOk :=
  gWithProp.stepWorkStep (.restorePending (.resolutionChoice p0 (.payProposalCost stackBoltId (.teamworkCreatures 2))))

#guard
  let p2 : PlayerId := ⟨2⟩
  let g3 := mkThreePlayer27i1 2911
  -- 1a. `replacementChoiceValid` `allowLost := true` preserves co-departing `p1`'s
  --     `.chooseReplacement` across `p0`'s departure in `leavePlayersWhoLost`, so `p1`'s
  --     subsequent departure takes the `q == p` branch and runs `runPostCastAndPropCleanup`,
  --     allowing the trampoline to resume `p2`'s outer `.interp` task (`.scry p2 1`):
  let rConnive : ReplacementId := { kind := .extraDrawOnConnive, object := none }
  let scryP2Task : TaskFrame :=
    .interp { ctx := { controller := p2 }, queue := #[Instruction.scryFixed 1], stack := #[] }
  let gCoLost0 :=
    ((g3.changes #[.pushContinuationFrame {}, .pushTask scryP2Task]).record
      (GameEvent.playerLost g3.turnNumber p0 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))).record
      (GameEvent.playerLost g3.turnNumber p1 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))
  let allowLostFlagOk :=
    !gCoLost0.replacementChoiceValid p1 #[rConnive] (allowLost := false) &&
    gCoLost0.replacementChoiceValid p1 #[rConnive] (allowLost := true)
  let gCoLost1 := gCoLost0.change (.pending (.chooseReplacement p1 #[rConnive]))
  let (gAfterP0Core, savedAfterP0?, _) := gCoLost1.playerLeavesGameCore p0 (deferRestore := true)
  let gAfterCoLostLeave :=
    (gCoLost0.leavePlayersWhoLost (savedIn := some (.chooseReplacement p1 #[rConnive]))).runUntilIdleOrPrompt 0
  let coDepartingChooseReplOk :=
    allowLostFlagOk &&
    savedAfterP0? == some (Pending.chooseReplacement p1 #[rConnive]) &&
    (gAfterCoLostLeave.player p0).leftTheGame &&
    (gAfterCoLostLeave.player p1).leftTheGame &&
    gAfterCoLostLeave.pending == .scry p2 1
  let gStack0 :=
    insertObject (insertObject g3 boltDef p0 (.hand p0)) boltDef p1 (.hand p1)
  let p0HandBolt := (gStack0.player p0).hand.back!
  let p1HandBolt := (gStack0.player p1).hand.back!
  let (gStack1, p0SpellId) := gStack0.move p0HandBolt .stack (some p0) (cause := some testCause)
  let (gStack2, p1SpellId) := gStack1.move p1HandBolt .stack (some p1) (cause := some testCause)
  let gRetargetStale :=
    ((gStack2.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.retargetStackObjects #[p1SpellId] 0 #[.player p0] false)))).playerLeavesGame p1
  let gRetargetLive :=
    ((gStack2.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.retargetStackObjects #[p0SpellId] 0 #[.player p0] false)))).playerLeavesGame p1
  --     * `.retargetStackObjects` (`strictErrors := true`):
  --       - all copies gone -> clears `.pending`;
  --       - `copies[0]` (`p1SpellId`) gone while `copies[1]` (`p0SpellId`) still on `.stack` ->
  --         resets to `.resolutionChoice p0 (.retargetStackObjects #[p0SpellId])`;
  --       - `copies[0]` (`p0SpellId`) still on `.stack` while `copies[1]` (`p1SpellId`) gone ->
  --         preserves `.resolutionChoice p0 (.retargetStackObjects #[p0SpellId] 1 #[.player p0] true)`:
  let gCopiesAllGone :=
    ((gStack2.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.retargetStackObjects #[p1SpellId])))).playerLeavesGame p1
  let gCopiesFirstGone :=
    ((gStack2.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.retargetStackObjects #[p1SpellId, p0SpellId] 1 #[.player p0] true)))).playerLeavesGame p1
  let gCopiesSecondGone :=
    ((gStack2.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.retargetStackObjects #[p0SpellId, p1SpellId] 1 #[.player p0] true)))).playerLeavesGame p1
  let retargetAfterLeaveOk :=
    gRetargetStale.pending == .none &&
    gRetargetLive.pending == .resolutionChoice p0 (.retargetStackObjects #[p0SpellId] 0 #[.player p0] false) &&
    gCopiesAllGone.pending == .none &&
    gCopiesFirstGone.pending == .resolutionChoice p0 (.retargetStackObjects #[p0SpellId]) &&
    gCopiesSecondGone.pending == .resolutionChoice p0 (.retargetStackObjects #[p0SpellId] 1 #[.player p0] true)
  mustHold "1a.coDepartingChooseReplOk" coDepartingChooseReplOk &&
  mustHold "1.replay"
    (replayOk #[gAfterP0Core]) &&
  mustHold "1.replay"
    (replayOk #[gAfterCoLostLeave]) &&
  mustHold "1b.retargetAfterLeaveOk" retargetAfterLeaveOk &&
  mustHold "1.replay"
    (replayOk #[gRetargetStale]) &&
  mustHold "1.replay"
    (replayOk #[gRetargetLive]) &&
  mustHold "1.replay"
    (replayOk #[gCopiesAllGone]) &&
  mustHold "1.replay"
    (replayOk #[gCopiesFirstGone]) &&
  mustHold "1.replay"
    (replayOk #[gCopiesSecondGone])

#guard
  let scryP0Task : TaskFrame :=
    .interp { ctx := { controller := p0 }, queue := #[Instruction.scryFixed 1], stack := #[] }
  let vehId := (gCost0.permanentsOf p0).find? (·.name == vehicleDef.name) |>.get!.id
  -- `.restorePending` + delimited `.proposalScope` unwind:
  -- Untapped power for `p0` is `0 + 2 = 2`. So `crew` / `teamworkCreatures` needing `3`
  -- fails revalidation and reverses `proposedSpell`, unwinding `.proposalScope` so proposal-internal
  -- tasks stacked above it (`scryP0Task`) do not run, whereas needing `2` succeeds and opens the prompt!
  let gCrewFailSeq :=
    ((gWithProp.pushTask scryP0Task).pushTask
      (.work (.restorePending (.resolutionChoice p0 (.payProposalCost vehId (.crew vehId 3)))))).runUntilIdleOrPrompt 0
  let gCrewOk :=
    gWithProp.stepWorkStep (.restorePending (.resolutionChoice p0 (.payProposalCost vehId (.crew vehId 2))))
  let gZemoOk :=
    gWithProp.stepWorkStep (.restorePending (.resolutionChoice p0 (.payProposalCost bearId (.zemoBoastExile bearId))))
  let gZemoFailSeq :=
    let gyId := (gWithProp.player p0).graveyard.back!
    let (gNoGy, _) := gWithProp.move gyId .exile none (cause := some testCause)
    ((gNoGy.pushTask scryP0Task).pushTask
      (.work (.restorePending (.resolutionChoice p0 (.payProposalCost bearId (.zemoBoastExile bearId)))))).runUntilIdleOrPrompt 0
  let gTwFailSeq :=
    ((gWithProp.pushTask scryP0Task).pushTask
      (.work (.restorePending (.resolutionChoice p0 (.payProposalCost stackBoltId (.teamworkCreatures 3)))))).runUntilIdleOrPrompt 0
  let restoreCostRevalOk :=
    gCrewFailSeq.proposedSpell.isNone && gCrewFailSeq.pending == .none &&
    gCrewOk.proposedSpell.isSome && gCrewOk.pending == .resolutionChoice p0 (.payProposalCost vehId (.crew vehId 2)) &&
    gZemoOk.proposedSpell.isSome && gZemoOk.pending == .resolutionChoice p0 (.payProposalCost bearId (.zemoBoastExile bearId)) &&
    gZemoFailSeq.proposedSpell.isNone && gZemoFailSeq.pending == .none &&
    gTwFailSeq.proposedSpell.isNone && gTwFailSeq.pending == .none &&
    gTwOk.proposedSpell.isSome && gTwOk.pending == .resolutionChoice p0 (.payProposalCost stackBoltId (.teamworkCreatures 2))
  mustHold "1c.restoreCostRevalOk" restoreCostRevalOk &&
  mustHold "1.replay"
    (replayOk #[gCrewFailSeq]) &&
  mustHold "1.replay"
    (replayOk #[gCrewOk]) &&
  mustHold "1.replay"
    (replayOk #[gZemoOk]) &&
  mustHold "1.replay"
    (replayOk #[gZemoFailSeq]) &&
  mustHold "1.replay"
    (replayOk #[gTwFailSeq]) &&
  mustHold "1.replay"
    (replayOk #[gTwOk])

#guard
  let wallId := (gCost0.permanentsOf p0).find? (·.name == wall04.name) |>.get!.id
  -- `Decisions.decline`, `pickTeamworkCreatures`, `Game.applyIdle`, and `Agent.choose`:
  let wrongPlayerDeclineErr :=
    match gTwOk.apply p1 .decline with
    | .error msg => msg.contains "Only"
    | .ok _ => false
  let mustPayDeclineErr :=
    match gTwOk.apply p0 .decline with
    | .error msg => msg.contains "You must tap creatures with total power 2 or more"
    | .ok _ => false
  let gTwNeed3 := gWithProp.change (.pending (.resolutionChoice p0 (.payProposalCost stackBoltId (.teamworkCreatures 3))))
  let gTwDeclined := mustApply gTwNeed3 p0 .decline
  let pickedNeed2 := gTwOk.pickTeamworkCreatures p0 2
  let gTwIdle := applyIdle gTwNeed3
  let agentActNeed3Ok :=
    match Agent.choose gTwNeed3 p0 with
    | some .decline => true
    | _ => false
  let teamworkDeclineAndPickOk :=
    wrongPlayerDeclineErr &&
    mustPayDeclineErr &&
    gTwDeclined.proposedSpell.isNone &&
    gTwDeclined.pending == .none &&
    pickedNeed2 == #[bearId] &&
    !pickedNeed2.contains wallId &&
    gTwIdle.proposedSpell.isNone &&
    gTwIdle.pending == .none &&
    agentActNeed3Ok
  mustHold "1c.teamworkDeclineAndPickOk" teamworkDeclineAndPickOk &&
  mustHold "1.replay"
    (replayOk #[gTwDeclined]) &&
  mustHold "1.replay"
    (replayOk #[gTwIdle])

end Part6G4


end Phase29Item1EventAlignment

/-! ### Phase 29 Item 2: `EventCause` allocation & `ContinuationFrame` pushing in
`Library.moveIdsInOrder`, `ResolutionEffects.offerBottomAnyOrder`, `ResolutionEffects.offerCardChoice`,
`LibrarySearch.beginLibrarySearch`, `ModeledTriggers`, and `ResolutionEffects` -/
section Phase29Item2EventAlignment

-- 1. `Library.moveIdsInOrder` and `ResolutionEffects.offerBottomAnyOrder` allocate a `.oneShotEffect`
--    `EventCause` from `currentResolvingContext?` via `allocDelayedCause`, `offerCardChoice` writes
--    `stashedCause` onto the `ContinuationFrame` pushed by `beginResolutionChoice`, and `beginLibrarySearch`,
--    `ModeledTriggers`, and `ResolutionEffects` push a `ContinuationFrame` via `beginResolutionChoice`
--    (CR 608.2c / 701.20 / 701.23).
namespace Part6G5

private def p0 : PlayerId := ⟨0⟩

private def g3 := mkThreePlayer27i1 2921

private def gBase := addPermanent g3 bear p0 p0

private def srcId := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

-- 1a. `Library.moveIdsInOrder` with `cause := none` and `resolvingContext := some (some srcId, p0)`
--     allocates a `.oneShotEffect` cause and stamps it onto the moved events:
private def gMove0 :=
  insertObject (insertObject (gBase.change (.pushContinuationFrame { resolvingContext := some (some srcId, p0) }))
    bear p0 .exile) bear p0 .exile

private def exIds := (gMove0.objects.filter (·.zone == .exile)).map (·.id)

private def gMovedInOrder := gMove0.moveIdsInOrder exIds (.library p0) (cause := none)

-- 1b. `ResolutionEffects.offerBottomAnyOrder` with `cause := none` allocates a fresh
--     `.oneShotEffect` cause from `currentResolvingContext?` (ignoring any earlier move cause
--     on the library cards) and stores it in `g.stashedCause`:
private def topTwo := gMovedInOrder.scryLookedIds p0 2

#guard
  let preMoveEv := gMove0.events.size
  let moveInOrderEvents := (gMovedInOrder.events.extract preMoveEv gMovedInOrder.events.size).filter fun ev =>
    match ev with
    | .rules _ (.zone (.moved _ _ .exile (.library _) ..)) _ _ => true
    | _ => false
  let moveIdsInOrderCauseOk :=
    moveInOrderEvents.size == 2 &&
    match moveInOrderEvents[0]!, moveInOrderEvents[1]! with
    | .rules _ _ (.oneShotEffect id1 s1 c1) b1, .rules _ _ (.oneShotEffect id2 s2 c2) b2 =>
      id1.isSome && id1 == id2 && s1 == some srcId && c1 == some p0 &&
      s2 == some srcId && c2 == some p0 && b1.isSome && b1 == b2
    | _, _ => false
  let gOfferBottom := gMovedInOrder.offerBottomAnyOrder p0 topTwo (cause := none)
  let offerBottomCauseOk :=
    (match gOfferBottom.pending with
     | .resolutionChoice q (.orderObjects ids dest _ false) => q == p0 && ids == topTwo && dest == .library p0
     | _ => false) &&
    match gOfferBottom.stashedCause with
    | some (.oneShotEffect (some eid) s c) =>
      s == some srcId && c == some p0 && eid.raw + 1 == gOfferBottom.nextEffectId
    | _ => false
  mustHold "1a.moveIdsInOrderCauseOk" moveIdsInOrderCauseOk &&
  mustHold "1.replay"
    (replayOk #[gMovedInOrder]) &&
  mustHold "1b.offerBottomCauseOk" offerBottomCauseOk &&
  mustHold "1.replay"
    (replayOk #[gOfferBottom])

#guard
  -- 1c. `ResolutionEffects.offerCardChoice` with `g.continuations == #[]` calls `beginResolutionChoice`
  --     BEFORE `.change (.stashedCause (some testCause))` so `g.stashedCause == some testCause`:
  let gCardChoice :=
    gBase.offerCardChoice p0 topTwo 1 .toHand "Choose a card" (cause := some testCause)
  let offerCardChoiceCauseOk :=
    !gCardChoice.continuations.isEmpty &&
    (match gCardChoice.pending with
     | .resolutionChoice q (.chooseObjects spec) =>
       q == p0 && spec.candidates == topTwo && spec.action == .toHand &&
         spec.policy == .range 0 1 true
     | _ => false) &&
    gCardChoice.stashedCause == some testCause
  mustHold "1c.offerCardChoiceCauseOk" offerCardChoiceCauseOk &&
  mustHold "1.replay"
    (replayOk #[gCardChoice])

#guard
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  -- 1d. `LibrarySearch.beginLibrarySearch`, `ModeledTriggers`, and `ResolutionEffects` push a
  --     `ContinuationFrame` via `beginResolutionChoice` when `g.continuations` is empty:
  let boltDef : CardDef := {
    name := "P29i2 Bolt", manaCost := ⟨#[.colored .red]⟩, types := #[.instant]
    spellAbility := some { effect := { targets := .player, body := Instruction.dealDamageFixed (.targetSlot 0) 3 } }
  }
  let gWithStackAndHand :=
    insertObject (insertObject gBase bear p0 (.hand p0)) boltDef p0 (.hand p0)
  let handBolt := (gWithStackAndHand.player p0).hand.back!
  let (gStack0, spellId) := gWithStackAndHand.move handBolt .stack (some p0) (cause := some testCause)
  let gStack :=
    gStack0.change (.pushStack { objectId := spellId, controller := p0, targets := #[Target.player p1], targetsAnnounced := true })
  let gLibSearch := gBase.beginLibrarySearch p0 (fun _ => true) "a card" .hand
  let gLibMaySearch := gBase.beginLibrarySearch p0 (fun _ => true) "a card" .hand (optional := true)
  let gSacNontoken := gBase.applyEffect p1 Effect.deathDeathtouchOppSac #[]
  let gRetarget := gStack.offerSpellRetarget p0 spellId 0
  let gHyde := gBase.applyTriggeredAbility p0 (.onStep Effect.stepHydeChoose) (some srcId)
  let gDaredevil := gBase.applyTriggeredAbility p0 (.onYouAttacking Effect.youAttackingExileTopHeroPump) (some srcId)
  let gKingpin := gBase.applyTriggeredAbility p0 (.onYouAttacking Effect.youAttackingPay2LifeToughness) (some srcId)
  let gVision := gBase.beginResolutionChoice p0 (.chooseOption (.mode .interp #[0, 1, 2])) "Choose a mode"
  let gWall := gBase.applyTriggeredAbility p0 (.onResource Effect.resourcePlusOneOnHeroesCreateWall) (some srcId)
  let gPayRefl := gBase.applyAbilityEffect p0
    { body := Instruction.may .you (some { items := #[.mana { symbols := #[.colored .red] }] })
        (.queueReflexiveTrigger {
          word := .when
          pattern := .thisLeaves
          effect := { targets := .anyTarget, body := Instruction.dealDamageFixed (.targetSlot 0) 2 }
        }) } #[] (some srcId)
  let gExCasts := gBase.offerExileCasts p0 #[srcId] 1
  let gEntAtk :=
    gBase.promptEnteringAttackItems #[.token p0 Game.soldier11whiteToken true #[.player p1, .player p2]]
  let gWorlds :=
    gStack.beginResolutionChoice p0
      (.chooseObjects { candidates := #[srcId], prompt := "put creatures", policy := .range 0 1 true })
      "put creatures"
  let allFraPushFrameOk :=
    #[gLibSearch, gLibMaySearch, gSacNontoken, gRetarget, gHyde,
      gDaredevil, gKingpin, gVision, gWall, gPayRefl, gExCasts, gEntAtk, gWorlds].all (fun g =>
      !g.continuations.isEmpty &&
      match g.pending with
      | .resolutionChoice .. => true
      | _ => false)
  mustHold "1d.allFraPushFrameOk" allFraPushFrameOk &&
  mustHold "1.replay"
    (replayOk #[gLibSearch]) &&
  mustHold "1.replay"
    (replayOk #[gLibMaySearch]) &&
  mustHold "1.replay"
    (replayOk #[gSacNontoken]) &&
  mustHold "1.replay"
    (replayOk #[gRetarget]) &&
  mustHold "1.replay"
    (replayOk #[gHyde]) &&
  mustHold "1.replay"
    (replayOk #[gDaredevil]) &&
  mustHold "1.replay"
    (replayOk #[gKingpin]) &&
  mustHold "1.replay"
    (replayOk #[gVision]) &&
  mustHold "1.replay"
    (replayOk #[gWall]) &&
  mustHold "1.replay"
    (replayOk #[gPayRefl]) &&
  mustHold "1.replay"
    (replayOk #[gExCasts]) &&
  mustHold "1.replay"
    (replayOk #[gEntAtk]) &&
  mustHold "1.replay"
    (replayOk #[gWorlds])

end Part6G5


end Phase29Item2EventAlignment

/-! ### Phase 29 Item 3: Remaining `g.stillInGame` (`!pl.lost && !pl.leftTheGame`) checks and
departed-player entry-point / post-pause guards -/
section Phase29Item3EventAlignment

-- 1. `StateBasedActions.checkSBACounted`, `Targeting.expandEachOpponentEffect`,
--    `Triggers.putTriggeredAbilityOnStack`, `ResolutionEffects` (`queueFollowupReflexive`,
--    `putReflexiveTrigger`, `beginMayCastFromLooked`), `SacrificeDiscard` (`finishConniveDraws`,
--    `applyConnive`), `Choices` (`beholdQuality`, `drawPerSevenCardGraveyard`,
--    `mayDiscardHandDrawThatMany`, `discardHandThenDraw`, `exileTopPlayIfYouControlSubtypeLoop`,
--    `finishGrimaDirectCast`, `exileUntilInstantOrSorceryLoop`, `grimaExileUntilInstantOrSorcery`),
--    `LibrarySearch.resolveExileTopPlayUntilEndOfNextTurn`, and `Continuations.stepPostStep`
--    `.grantPlayUntilEndOfNextTurn` check `g.stillInGame` (CR 800.4a).
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g3 := mkThreePlayer27i1 2931
  let gBase := addPermanent (insertObject g3 bear p1 (.hand p1)) bear p0 p0
  let p0BearId := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

  -- Synthetic state where `p1` has `leftTheGame == true` (while `lost == false`):
  let gLeft0 :=
    gBase.record (GameEvent.playerLeftGame gBase.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))
  -- Record a spell proposal after `p1` left so `expandEachOpponentEffect` exercises its `some idx` branch:
  let gLeft :=
    gLeft0.record
      (GameEvent.proposed gLeft0.turnNumber p0BearId p0 (.hand p0) .normal)
  let sIdx := gLeft.events.size

  -- 1a. `Targeting.expandEachOpponentEffect` skips `p1` (`!g.stillInGame p1`) and includes only `p2`:
  let effOpp : Effect := {
    targets := (.forEachOpponentControlled (.hasType .creature) (.exact 1))
    body := Instruction.dealDamageFixed (.targetSlot 0) 2
  }
  let expandedEff := gLeft.expandEachOpponentEffect p0 effOpp (some p0BearId)
  let expandOppOk := expandedEff.maxTargetCount == 1

  -- 1b. `Triggers.putTriggeredAbilityOnStack` and `ResolutionEffects` (`queueFollowupReflexive`,
  --     `putReflexiveTrigger`, `beginMayCastFromLooked`) are no-ops when `!g.stillInGame p1`:
  let gTrigStack :=
    gLeft.putTriggeredAbilityOnStack p1 (gLeft.object! p0BearId)
      (TriggeredAbility.mkTrigger .thisEnters { body := Instruction.gainLifeFixed 1 }) "enters"
  let gQueueRefl := gLeft.putReflexiveTrigger p1 (some p0BearId) { body := Instruction.gainLifeFixed 1 }
  let gPutRefl := gLeft.putReflexiveTrigger p1 (some p0BearId) { body := Instruction.gainLifeFixed 1 }
  let gLookCast := gLeft.beginMayCastFromLooked p1 6 5

  -- 1c. `SacrificeDiscard` (`finishConniveDraws`, `applyConnive`), `Choices` (`beholdQuality`,
  --     `exileUntilInstantOrSorceryLoop`), and interpreter `applyEffect` on departed `p1`:
  let gFinConnive := gLeft.finishConniveDraws p1 #[] none
  let gAppConnive := gLeft.applyConnive p1 (some p0BearId)
  let gBehold := gLeft.beholdQuality p1 .bear
  let gDraw7 := gLeft.applyEffect p1
    { body := .player (.drawCards .you (.playerMetric .one (.matching .anyPlayer (.metric .graveyardSize .ge (.const 7))))) } #[]
  let gWheel := gLeft.applyEffect p1
    { body := .seq #[.moveZone (.inZones .yourHand .anyObject) .graveyard .discard {}, .player (.drawCards .you (.const 3))] } #[]
  let gExSubLoop := gLeft.applyEffect p1 (Effect.exileTopPlayIfYouControlSubtype 2 "Bear") #[]
  let gExLoop := gLeft.exileUntilInstantOrSorceryLoop p1 p0 none #[p0BearId]
  let gExPlayNext := gLeft.applyEffect p1
    { body := .moveZone (.topOfLibrary .you (.const 1)) .exile .exile
        { grantPlayPerm? := some { duration := .untilEndOfNextTurnOf .you } } } #[]

  let noRulesEvents (g : Game) : Bool :=
    !(g.events.extract sIdx g.events.size).any (fun e =>
      match e.change with | .rules _ => true | .engine _ => false)
  let allDepartedNoOpsOk :=
    expandOppOk &&
    #[gTrigStack, gQueueRefl, gPutRefl, gLookCast, gFinConnive, gAppConnive,
      gBehold, gExLoop].all (fun g => g.events.size == sIdx) &&
    #[gDraw7, gWheel, gExSubLoop, gExPlayNext].all noRulesEvents &&
    (gExSubLoop.player p1).library == (gLeft.player p1).library &&
    (gExLoop.player p1).library.size == (gLeft.player p1).library.size

  mustHold "1.allDepartedNoOpsOk" allDepartedNoOpsOk &&
  mustHold "1.replay" (replayOk #[gLeft, gExLoop])

end Phase29Item3EventAlignment

/-! ### Phase 29 Item 4: CR 608.2h LKI power/toughness fallback and remaining
Layer 1 `g.name` / `g.isCreature` / `g.isInstantOrSorcery` / `!g.isLand` / `g.objectManaValue` reads -/
section Phase29Item4EventAlignment

-- 1. `EvalExpr` `.objectStat` falls back to `lastKnownPowerOf?` /
--    `lastKnownToughnessOf?` and `snapshotPower` / `snapshotToughness` (CR 608.2h), and
--    `Decisions`, `Triggers`, `ResolutionEffects`, `Casting`, `ResolutionChoices`, `Movement`, and
--    `TriggeredAbilities` read Layer 1–6 characteristics (`g.name`, `g.isCreature`,
--    `g.isInstantOrSorcery`, `!g.isLand`, `g.objectManaValue`, CR 613.1a,d,f).
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gBase := addPermanent (addPermanent miniAfterDraw bear p0 p0) bear p1 p1
  let p0BearId := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

  -- 1a. LKI fallback when `p0BearId` had two +1/+1 counters (4/4) before
  --     leaving the battlefield to `.graveyard p0` (`newGyId`, printed 2/2):
  let (gDeparted, newGyId) :=
    (gBase.recordPutCounters p0BearId .plusOnePlusOne 2 (byPlayer := some p0) (cause := some testCause)).move
      p0BearId (.graveyard p0) none (cause := some testCause)
  let evalPT (src? : Option ObjectId) : Int × Int :=
    let env : EvalEnv := { controller := p0, sourceId := src? }
    (EvalExpr.evalValue gDeparted env (.objectStat .power .this),
     EvalExpr.evalValue gDeparted env (.objectStat .toughness .this))
  let ptLki := evalPT (some p0BearId)
  let ptSnap := evalPT (some newGyId)
  let ptNone := evalPT none
  let sourcePTLkiOk :=
    ptLki == (4, 4) &&
    ptSnap == (2, 2) &&
    ptNone == (0, 0)

  -- 1b. Layer 1 `g.name` reads when a continuous copy effect renames an object:
  let renamedDef : CardDef := {
    name := "P29i4 Layer1 Renamed Card"
    manaCost := ⟨#[.generic 2]⟩
    types := #[.creature]
    power := some (.fixed 3), toughness := some (.fixed 3)
  }
  let gRenamed :=
    gBase.createEffect
      (.layered (.objects #[p0BearId]) (.copy renamedDef) .indefinite)
      (cause := some testCause)
  -- `withSourceOnBattlefield` logs `g.name o` when `o` is no longer on the battlefield
  -- (`o` moved to `.exile`, with Layer 1 copy effect on `exId`):
  let (gEx0, exId) := gBase.move p0BearId .exile none (cause := some testCause)
  let gExRenamed :=
    gEx0.createEffect
      (.layered (.objects #[exId]) (.copy renamedDef) .indefinite)
      (cause := some testCause)
  let gWithSrcLog := gExRenamed.withSourceOnBattlefield (some exId) (fun g _ => g)
  let layer1ResolutionNameLogsOk :=
    gRenamed.name (gRenamed.object! p0BearId) == renamedDef.name &&
    gWithSrcLog.log.back? == some s!"{renamedDef.name} is no longer on the battlefield"

  -- 1c. `TriggeredAbilities.revealLibrary` `.untilCreature` / `.revealedManaValueAtMostLands`
  --     uses `g.isCreature o` and `g.objectManaValue o` (Layer 1 copy effect turning a 0-MV
  --     artifact in `.library p0` into a 2-MV creature):
  let relic0Def : CardDef := { name := "P29i4 Relic", types := #[.artifact] }
  let gLib0 := insertObject gBase relic0Def p0 (.library p0)
  let topRelicId := (gLib0.player p0).library.back!
  let gLibCopiedAsCreature :=
    gLib0.createEffect
      (.layered (.objects #[topRelicId]) (.copy renamedDef) .indefinite)
      (cause := some testCause)
  -- `p0` controls 0 lands (`landsYouControl p0 == 0`), while `g.objectManaValue` of the Layer 1
  -- copy is `2` (`> 0`), so `.untilCreature` finds `topRelicId` via `g.isCreature` and puts it into
  -- `p0`'s hand (rather than onto the battlefield as a 0-MV card):
  let gAfterRevealUntilCreature :=
    gLibCopiedAsCreature.applyTriggeredAbility p0
      (TriggeredAbility.mkTrigger .thisEnters Effect.triggerRevealUntilCreature) (some p0BearId)
  let layer1RevealLibraryOk :=
    (gAfterRevealUntilCreature.followMovedToZone? topRelicId (· == .hand p0)).isSome

  mustHold "1a.sourcePTLkiOk" sourcePTLkiOk &&
  mustHold "1b.layer1ResolutionNameLogsOk" layer1ResolutionNameLogsOk &&
  mustHold "1c.layer1RevealLibraryOk" layer1RevealLibraryOk &&
  mustHold "1.replay"
    (replayOk #[gDeparted, gRenamed, gExRenamed, gWithSrcLog, gAfterRevealUntilCreature])

end Phase29Item4EventAlignment

/-! ### Phase 30 Item 1: `Leaving.redirectPendingAfterLeave` and `Continuations.stepWorkStep` `.restorePending` revalidation -/
section Phase30Item1EventAlignment

namespace Part6G8

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g3 := mkThreePlayer27i1 3011

private def gBase := addPermanent (addPermanent g3 bear p0 p0) bear p1 p1

private def p0BearId := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

private def p1BearId := (gBase.permanentsOf p1).find? (·.name == bear.name) |>.get!.id

-- 1a. Multi-player `.collectPlayersChoice` (`.sacrificeCreatures`): when `p1` leaves while `p0`
--     (`q != leaver`) has no sacrificeable creatures (`gNoP0Bear`), `redirectPendingAfterLeave`
--     filters `p1` from `rest` and finishes the batch!
private def _sharedTuple6 := gBase.move p0BearId (.graveyard p0) none (cause := some testCause)
private def gNoP0Bear := _sharedTuple6.1

private def tricksterChoice : ResolutionChoice :=
  .chooseOption (.mode (.interp (isLibrary := true) (cardId? := some p1BearId)))

#guard
  let sacCreatureSpec : ObjectChoiceSpec := {
    candidates := #[p0BearId]
    prompt := "sacrifice a creature"
    policy := .range 1 1 false
    defaultPick := .first 1
    action := .resumeInterp
    acceptSacrificeAlias := true
    liveZone? := some .battlefield
  }
  let gPendChooseSac :=
    gNoP0Bear.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0 }
        queue := #[]
        stack := #[.collectPlayersChoice (.sacrificeCreatures (.hasType .creature)) (some p0) #[p1] #[]] }),
      .pending (.resolutionChoice p0 (.chooseObjects sacCreatureSpec))]
  let gAfterChooseSacLeave := gPendChooseSac.concede p1
  let chooseSacNonLeaverOk :=
    gAfterChooseSacLeave.pending == .none &&
    gAfterChooseSacLeave.continuations.isEmpty
  -- 1b. `.collectPlayersChoice` (creature-each & nontoken-each) when `p1` leaves while `p0`
  --     (`q != leaver`) has no sacrificeable creatures (`gNoP0Bear`):
  let gPendSacEach :=
    (gNoP0Bear.beginResolutionChoice p0 (.chooseObjects sacCreatureSpec)).pushTask
      (.interp {
        ctx := { controller := p0 }
        queue := #[]
        stack := #[.collectPlayersChoice
          (.sacrificeCreatures (.hasType .creature) (allowEmptyMsg := false) (createBeastFor? := some p0))
          (some p0) #[p1] #[]] })
  let gAfterSacEachLeave := gPendSacEach.concede p1
  let gPendSacNontoken :=
    (gNoP0Bear.beginResolutionChoice p0 (.chooseObjects sacCreatureSpec)).pushTask
      (.interp {
        ctx := { controller := p0 }
        queue := #[]
        stack := #[.collectPlayersChoice
          (.sacrificeCreatures (.all #[.hasType .creature, .isToken false]) (allowEmptyMsg := false))
          (some p0) #[p1] #[]] })
  let gAfterSacNontokenLeave := gPendSacNontoken.concede p1
  let sacEachNonLeaverOk :=
    gAfterSacEachLeave.pending == .none &&
    gAfterSacEachLeave.continuations.isEmpty &&
    gAfterSacNontokenLeave.pending == .none &&
    gAfterSacNontokenLeave.continuations.isEmpty
  -- 1c. `.chooseObjects` (damager sacrifice) and `.chooseOption (.mode (.interp (isLibrary := true) ...))`:
  --     when `p1` leaves and `p1BearId` leaves the battlefield with `p1`, `redirectPendingAfterLeave`
  --     finishes the stale `resolutionChoice` for `p0`:
  let damagerChoice : ResolutionChoice := .chooseObjects {
    candidates := #[p1BearId]
    prompt := "sacrifice a creature"
    policy := .range 1 1 false
    defaultPick := .first 1
    action := .resumeInterp
    acceptSacrificeAlias := true
    liveZone? := some .battlefield
  }
  let gPendDamager := gBase.beginResolutionChoice p0 damagerChoice
  let gAfterDamagerLeave := gPendDamager.concede p1
  let gPendTrickster := gBase.beginResolutionChoice p0 tricksterChoice
  let gAfterTricksterLeave := gPendTrickster.concede p1
  let damagerAndTricksterLeaveOk :=
    gAfterDamagerLeave.pending != Pending.resolutionChoice p0 damagerChoice &&
    gAfterDamagerLeave.continuations.isEmpty &&
    gAfterTricksterLeave.pending != Pending.resolutionChoice p0 tricksterChoice &&
    gAfterTricksterLeave.continuations.isEmpty
  mustHold "1a.chooseSacNonLeaverOk" chooseSacNonLeaverOk &&
  mustHold "1.replay"
    (replayOk #[gAfterChooseSacLeave]) &&
  mustHold "1b.sacEachNonLeaverOk" sacEachNonLeaverOk &&
  mustHold "1.replay"
    (replayOk #[gAfterSacEachLeave]) &&
  mustHold "1.replay"
    (replayOk #[gAfterSacNontokenLeave]) &&
  mustHold "1c.damagerAndTricksterLeaveOk" damagerAndTricksterLeaveOk &&
  mustHold "1.replay"
    (replayOk #[gAfterDamagerLeave]) &&
  mustHold "1.replay"
    (replayOk #[gAfterTricksterLeave])

#guard
  -- 1d. Least-power `.sacrificeOne` (`autoResolveOnSingle := true`): when `p1` (`q != leaver`)
  --     leaves and only `p0BearId` remains tied for least power under `p0`'s control
  --     (`liveTied.size <= 1`), `redirectPendingAfterLeave` delegates to
  --     `sacrificeLeastPowerCreature p0`, sacrificing `p0BearId`:
  let leastPowerChoice : ResolutionChoice := .chooseObjects {
    candidates := #[p0BearId, p1BearId]
    prompt := "choose a least-power creature to sacrifice"
    policy := .range 1 1 false
    defaultPick := .first 1
    action := .sacrificeOne " (least power)"
    acceptSacrificeAlias := true
    liveZone? := some .battlefield
    autoResolveOnSingle := true
  }
  let gPendLeastPower := gBase.beginResolutionChoice p0 leastPowerChoice
  let gAfterLeastPowerLeave := gPendLeastPower.concede p1
  let leastPowerLeaveOk :=
    (gAfterLeastPowerLeave.followMovedToZone? p0BearId (· == .graveyard p0)).isSome &&
    gAfterLeastPowerLeave.continuations.isEmpty
  -- 1e. `.chooseObjects` (`autoResolveOnSingle := true`) with `.onObjectsChoice (.removeAnyCounterAndDraw ...)`:
  --     when `p1` (`q != leaver`) leaves while `p0BearId` has a `+1/+1` counter (`live.size == 1 <= 1`),
  --     `redirectPendingAfterLeave` auto-delivers `#[p0BearId]` and removes the counter:
  let gWithCounter := gBase.addPlusOnePlusOneTo (gBase.object! p0BearId) 1 (cause := some testCause)
  let hydeChoice : ResolutionChoice := .chooseObjects {
    candidates := #[p0BearId, p1BearId]
    prompt := "choose a creature to remove a counter from"
    policy := .range 1 1 false
    defaultPick := .first 1
    action := .resumeInterp
    liveZone? := some .battlefield
    autoResolveOnSingle := true
  }
  let gPendHyde :=
    (gWithCounter.beginResolutionChoice p0 hydeChoice).pushTask
      (.interp {
        ctx := { controller := p0 }
        queue := #[]
        stack := #[.onObjectsChoice (.removeAnyCounterAndDraw p0 testCause)] })
  let gAfterHydeLeave := gPendHyde.concede p1
  let hydeLeaveOk :=
    (gAfterHydeLeave.object! p0BearId).status.plusOnePlusOne == 0 &&
    gAfterHydeLeave.continuations.isEmpty
  -- 1f. `.sacrificeOne ""`: when `p1` leaves while `p0` (`q != leaver`) has no remaining
  --     creatures (`gNoP0Bear`), `redirectPendingAfterLeave` clears the prompt:
  let sacOneChoice : ResolutionChoice := .chooseObjects {
    candidates := #[p0BearId]
    prompt := "sacrifice a creature"
    policy := .range 1 1 false
    defaultPick := .first 1
    action := .sacrificeOne ""
    acceptSacrificeAlias := true
    liveZone? := some .battlefield
  }
  let gPendSacCreature := gNoP0Bear.change (.pending (.resolutionChoice p0 sacOneChoice))
  let gAfterSacCreatureLeave := gPendSacCreature.concede p1
  let sacCreatureNonLeaverOk :=
    gAfterSacCreatureLeave.pending != Pending.resolutionChoice p0 sacOneChoice
  -- 1g. `Continuations.stepWorkStep` `.restorePending` for `.assignCombatDamage p0 true`
  --     (when no combat damage assignment is needed) and library placement (when `p1BearId` left the battlefield):
  let (gBlockersGone, _) := gBase.move p1BearId (.graveyard p1) none (cause := some testCause)
  let gRestoreCombat :=
    gBlockersGone.stepWorkStep (.restorePending (.assignCombatDamage p0 true))
  let gRestoreTrickster :=
    gBlockersGone.stepWorkStep
      (.restorePending (.resolutionChoice p0 tricksterChoice) none #[p1])
  let restorePendingOk :=
    gRestoreCombat.pending != Pending.assignCombatDamage p0 true &&
    gRestoreTrickster.pending != Pending.resolutionChoice p0 tricksterChoice &&
    gRestoreTrickster.log.back? == some "The target is no longer legal"
  mustHold "1d.leastPowerLeaveOk" leastPowerLeaveOk &&
  mustHold "1.replay"
    (replayOk #[gAfterLeastPowerLeave]) &&
  mustHold "1e.hydeLeaveOk" hydeLeaveOk &&
  mustHold "1.replay"
    (replayOk #[gAfterHydeLeave]) &&
  mustHold "1f.sacCreatureNonLeaverOk" sacCreatureNonLeaverOk &&
  mustHold "1.replay"
    (replayOk #[gAfterSacCreatureLeave]) &&
  mustHold "1g.restorePendingOk" restorePendingOk &&
  mustHold "1.replay"
    (replayOk #[gRestoreCombat]) &&
  mustHold "1.replay"
    (replayOk #[gRestoreTrickster])

end Part6G8


end Phase30Item1EventAlignment

/-! ### Phase 30 Item 2: `Core.beginResolutionChoice` frame-push invariant across all `.resolutionChoice` writers -/
section Phase30Item2EventAlignment

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gBase := addPermanent (addPermanent miniAfterDraw bear p0 p0) bear p1 p1
  let p0BearId := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

  -- 1a. `g.beginResolutionChoice p choice` (default `msg := ""`) pushes a continuation frame when
  --     `g.continuations.isEmpty` and does not log an empty message:
  let logSize0 := gBase.log.size
  let silentChoice : ResolutionChoice := .chooseObjects {
    candidates := #[p0BearId]
    prompt := "choose a creature to remove a counter from"
    policy := .range 1 1 false
    defaultPick := .first 1
    action := .resumeInterp
    liveZone? := some .battlefield
  }
  let gSilentChoice := gBase.beginResolutionChoice p0 silentChoice
  let gSilentFinished := (gSilentChoice.change (.pending .none)).finishResolutionChoice
  let silentBeginFraChoiceOk :=
    gBase.continuations.isEmpty &&
    gSilentChoice.continuations.size == 1 &&
    gSilentChoice.log.size == logSize0 &&
    gSilentChoice.pending == Pending.resolutionChoice p0 silentChoice &&
    gSilentFinished.continuations.isEmpty &&
    gSilentFinished.pending == .none

  -- 1b. Direct calls to `ResolutionEffects.offerBottomAnyOrder`
  --     when `g.continuations.isEmpty` push a frame via `beginResolutionChoice`:
  let gLib2 := insertObject (insertObject gBase bear p0 (.library p0)) bear p0 (.library p0)
  let topTwo := (gLib2.player p0).library.extract ((gLib2.player p0).library.size - 2) (gLib2.player p0).library.size
  let gBottomChoice := gLib2.offerBottomAnyOrder p0 topTwo
  let directWritersPushFrameOk :=
    gBottomChoice.continuations.size == 1 &&
    (match gBottomChoice.pending with
     | .resolutionChoice q (.orderObjects ids dest _ false) => q == p0 && ids == topTwo && dest == .library p0
     | _ => false)

  mustHold "1a.silentBeginFraChoiceOk" silentBeginFraChoiceOk &&
  mustHold "1b.directWritersPushFrameOk" directWritersPushFrameOk &&
  mustHold "1.replay"
    (replayOk #[gSilentChoice, gSilentFinished, gLib2, gBottomChoice])

end Phase30Item2EventAlignment

/-! ### Phase 30 Item 3: Unified `stillInGame` checks and departed-player guards -/
section Phase30Item3EventAlignment

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gBase := addPermanent (addPermanent miniAfterDraw bear p0 p0) bear p1 p1
  let p0BearId := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gLeft := gBase.playerLeavesGame p1
  let sIdx := gLeft.events.size

  -- 1. All departed-player entrypoints / loops / PostSteps return `gLeft` without emitting new events:
  let gCascadeLoop := gLeft.resolveCascadeLoop p1 3 testCause #[] none
  let gCascade := gLeft.resolveCascade p1 3
  let gMayCastLooked := gLeft.beginMayCastFromLooked p1 3 3
  let gMill := gLeft.mill p1 2
  let gMillLoop := gLeft.millCardsLoop p1 #[] (freshCount := some 2)
  let gMovePubHand := gLeft.movePublicCardsToHandLoop p1 #[p0BearId] 1 true none
  let gMoveOrder := gLeft.moveIdsInOrderLoop #[p0BearId] (.library p1) "ordered"
  let gReqOrder := gLeft.requestOrderInto #[p0BearId] (.library p1) "ordered"
  let gWidowCast := gLeft.grantWidowCast p1 (some p0BearId)
  let gPostNick := gLeft.stepPostStep (.finishInspectLibraryRest p1 .bottomRandom #[p0BearId] testCause)
  let gPostOppDraw := gLeft.stepPostStep (.drawCardsPlayer p1 1 none)
  let gPostLoseMill := gLeft.stepPostStep (.gainLifePlayer p1 3 none)
  let gPostShuffle := gLeft.shuffleThen p1 .none
  let gPostPutMill :=
    gLeft.resumeInterpreter { ctx := { controller := p1 }, queue := #[], stack := #[.afterDiscoverLoop p1 3 #[] testCause] }

  -- 2. Verify pending-arrival logs in `millCardsLoop` and `movePublicCardsToHandLoop`
  --    still emit when the card already arrived before `p1` left,
  --    then return before further departed-player actions:
  let gMillWithLog := gLeft.millCardsLoop p1 #[p0BearId] (logCard := some bear.name)
  let gMovedToP1Hand := (gBase.move p0BearId (.hand p1) none (cause := some testCause)).1.playerLeavesGame p1
  let sIdxHand := gMovedToP1Hand.events.size
  let gMovePubWithPending :=
    gMovedToP1Hand.movePublicCardsToHandLoop p1 #[p0BearId] 1 true none
      (pendingCard := some (p0BearId, bear.name))
  let pendingArrivalLogsOk :=
    gMillWithLog.log.back? == some s!"{(gLeft.player p1).name} mills {bear.name}" &&
    gMillWithLog.events.size == sIdx + 1 &&
    gMovePubWithPending.log.back? == some s!"{(gLeft.player p1).name} puts {bear.name} into their hand" &&
    gMovePubWithPending.events.size == sIdxHand + 1

  -- 3. Also verify `.grantAdventureExilePermission` when `controller` (`p1`) has left the game:
  --    logs `"{name} is exiled"` without creating a `.playPermission` effect for `p1`:
  let (gExBear, exBearId) := gLeft.move p0BearId .exile none (cause := some testCause)
  let effCountBefore := gExBear.activeEffects.size
  let gAdvGone := gExBear.stepPostStep (.grantAdventureExilePermission p1 p0BearId (some testCause))
  let advGoneOk :=
    gAdvGone.activeEffects.size == effCountBefore &&
    gAdvGone.log.back? == some s!"{gExBear.name (gExBear.object! exBearId)} is exiled"

  let departedGuardsOk :=
    #[gCascadeLoop, gCascade, gMayCastLooked, gMill, gMillLoop, gMovePubHand,
      gMoveOrder, gReqOrder, gWidowCast, gPostNick, gPostOppDraw,
      gPostLoseMill, gPostShuffle, gPostPutMill].all (fun g => g.events.size == sIdx) &&
    pendingArrivalLogsOk &&
    advGoneOk

  mustHold "1.departedGuardsOk" departedGuardsOk &&
  mustHold "1.replay"
    (replayOk #[gLeft, gMillWithLog, gMovedToP1Hand, gMovePubWithPending,
      gExBear, gAdvGone])

end Phase30Item3EventAlignment

/-! ### Phase 30 Item 4: Single `Core.snapshot` constructor and Layer 1–6 characteristic reads -/
section Phase30Item4EventAlignment

#guard
  let p0 : PlayerId := ⟨0⟩
  let gBase := addPermanent miniAfterDraw bear p0 p0
  let p0BearId := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

  -- 1a. `ActivationCosts.costPickAllows` `.discardLegendaryCard` and `.discardLegendarySameName`
  --     use `g.isLegendary` and `g.name`:
  let legBearDef : CardDef := {
    bear with
    name := "P30i4 Legendary Bear"
    supertypes := #[.legendary]
  }
  let gWithHandBear := insertObject gBase bear p0 (.hand p0)
  let handBearId := (gWithHandBear.player p0).hand.back!
  let gCopiedLeg :=
    (gWithHandBear.createEffect
      (.layered (.objects #[p0BearId]) (.copy legBearDef) .indefinite)
      (cause := some testCause)).createEffect
      (.layered (.objects #[handBearId]) (.copy legBearDef) .indefinite)
      (cause := some testCause)
  let handObj := gCopiedLeg.object! handBearId
  let costPickLayerOk :=
    gCopiedLeg.costPickAllows p0 none (.custom (.discard (.exact 1) (.matching (.hasSupertype .legendary)))) handObj &&
    gCopiedLeg.costPickAllows p0 none (.custom CostSpec.discardLegendarySameName.items[0]!) handObj

  -- 1b. `Costs.returnToHand`, `ResolutionEffects.revealHand`, and `ResolutionHelpers.exilePermanentsLoop`
  --     log `g.name` (Layer 1 copy name):
  let gRevealed := gCopiedLeg.revealHand p0
  let gReturned := gCopiedLeg.returnToHand p0BearId p0 (cause := some testCause)
  let gExiled :=
    gCopiedLeg.applyUnified p0
      { targets := { slots := #[{ domain := .object .battlefield .anyObject }] }
        body := .moveZone (.target 0) .exile .exile {} }
      #[.permanent p0BearId]
  let layer1NamesOk :=
    (gRevealed.log.back?.getD "").endsWith s!"{legBearDef.name})" &&
    gReturned.log.back? == some s!"{legBearDef.name} is returned to {(gReturned.player p0).name}'s hand" &&
    gExiled.log.back? == some s!"{legBearDef.name} is exiled"

  mustHold "1a.costPickLayerOk" costPickLayerOk &&
  mustHold "1b.layer1NamesOk" layer1NamesOk &&
  mustHold "1.replay"
    (replayOk #[gCopiedLeg, gRevealed, gReturned, gExiled])

end Phase30Item4EventAlignment

end Mtg.Engine.EventTests
