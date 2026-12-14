import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

-- Merged from Part6a.lean
namespace Mtg.Engine.EventTests.Shard1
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
  let gLookCast1 := gLookCast0.change (.pending (.resolutionChoice p0 (.castDuringResolution (.looked p0 #[libBoltId] (some 5)))))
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
  let gLookCast := gLeft.beginMayCastFromLooked p1 6 (some 5)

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
  let gMayCastLooked := gLeft.beginMayCastFromLooked p1 3 (some 3)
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

end Mtg.Engine.EventTests.Shard1

-- Merged from Part6b.lean
namespace Mtg.Engine.EventTests.Shard2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/- ### Phase 33 Item 2: Modal `chosen` revalidation & departed-seat guards in `stepPostStep`, and `.restorePending` cost/2HG-combat/`.unlessPays` completion -/
section Phase33Item2EventAlignment

private def mustApply33i2 (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Phase33Item2EventAlignment apply failed: {e}"

namespace Part6G20

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def gBase := addPermanent (addPermanent g3 bear p0 p0) hero p1 p1

private def p0Bear := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!

-- 2a. Departed-seat `!g.stillInGame p` and controller/caster guards in `Continuations.stepPostStep`:
private def gLeftP1 := gBase.playerLeavesGame p1

private def oppTrig : TriggeredAbility :=
  TriggeredAbility.mkTrigger (.gainLife .you) { targets := .creature, body := Instruction.tap (.target 0) }

private def gP0TrigAwaiting := gLeftP1.putTriggeredAbilityOnStack p0 p0Bear oppTrig "triggers" (eventCause := some testCause)

private def p0TrigId := gP0TrigAwaiting.stack.back!.objectId

-- When `p0` has an open `proposedSpell`, `.resumeChooseTargetsAfterLeave p2` neither reverses/grants priority
-- when `prop.spellId` is gone nor leaves `p0`'s live targeted proposal without `.chooseTargets p0`:
private def tapSpellDef : CardDef := {
  name := "P33 Tap Spell"
  manaCost := ManaCost.empty
  types := #[.sorcery]
  spellAbility := some { effect := { targets := .creature, body := Instruction.tap (.target 0) } }
}

private def gTap0 := insertObject gLeftP1 tapSpellDef p0 (.hand p0)

private def gTapCast := mustApply33i2 gTap0 p0 (.cast (gTap0.player p0).hand.back!)

private def vanishedProp : ProposedSpell := { gTapCast.proposedSpell.get! with spellId := ⟨999999⟩ }

private def vanishedPropP2 : ProposedSpell := { vanishedProp with caster := p2 }

-- Queued waiting trigger proves whether `receivePriority` ran (which stacks waiting triggers):
private def probeWt : WaitingTrigger := {
  controller := p0
  source := p0Bear
  ability := TriggeredAbility.mkTrigger (.gainLife .you) (Effect.gainLife 1)
  pattern := .thisEnters
  checked := true
  eventCause := some testCause
}

private def gTrigWithProbe := (gP0TrigAwaiting.change (.pending .none)).change (.waitingTriggers #[probeWt])

private def gOwnVanishedWithTrig := gTrigWithProbe.changes #[.pushProposalScope p0 (.spell true), .proposedSpell (some vanishedProp)]

private def gOtherCasterVanishedWithTrig :=
  gTrigWithProbe.changes #[.pushProposalScope p2 (.spell true), .proposedSpell (some vanishedPropP2)]

private def gTargetOwnP2SeatWithTrig := gOtherCasterVanishedWithTrig.stepPostStep (.resumeChooseTargetsAfterLeave p2)

private def gTargetOwnP2SeatAnnounced := mustApply33i2 gTargetOwnP2SeatWithTrig p0 (.target (.permanent p0Bear.id))

private def gTargetOtherCasterSameSeat := gOtherCasterVanishedWithTrig.stepPostStep (.resumeChooseTargetsAfterLeave p0)

private def gTargetOtherAnnouncedB := mustApply33i2 gTargetOtherCasterSameSeat p0 (.target (.permanent p0Bear.id))

-- (4) Plain `reverseProposedSpell` (`alwaysGrantPriority == false`) while `p0TrigId` still needs targets:
--     both with a post-checkpoint kept stack entry + `probeWt` (stacks `waitingTriggers` via `receivePriority` and prompts `.chooseTargets p0`)
--     and with no waiting triggers / kept events (prompts `.chooseTargets p0` and queues priority for `p2`):
private def gPlainRevWithTrig :=
  (gOtherCasterVanishedWithTrig.change (.stackEntry p0TrigId .clearChosenModes)).reverseProposedSpell

-- (5) Proposal reversal when a kept `.player (.gameEnded ..)` event is replayed while a non-proposal
--     stacked trigger still needs targets (`triggerNeedingTargets.isSome`): both `alwaysGrantPriority`
--     (`.resumeChooseTargetsAfterLeave` and `afterTriggerTargetsChosen`) and plain `reverseProposedSpell`
--     tear down continuation frames / resolving entries via `receivePriority` without opening `.chooseTargets`:
private def simpleResAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) (Effect.gainLife 1)

private def gResAbStack := gLeftP1.putTriggeredAbilityOnStack p0 p0Bear simpleResAb "triggers" (eventCause := some testCause)

private def resAbId := gResAbStack.stack.back!.objectId

private def resAbSnap := gResAbStack.snapshot (gResAbStack.object! resAbId)

private def gOverStackCont :=
  (((gResAbStack.change (.pushContinuationFrame {
    resolutionFinish := some (.ability resAbId resAbSnap p0 (some p0Bear.id) none)
  })).putTriggeredAbilityOnStack p0 p0Bear oppTrig "triggers" (eventCause := some testCause)).change (.pending .none))

private def gOverBaseCont :=
  ((gOverStackCont.changes #[.pushProposalScope p0 (.spell true), .proposedSpell (some vanishedProp)]).playerLeavesGame
    p2).decideGameIfFinished.get!

private def gOverBaseFlat :=
  ((gP0TrigAwaiting.changes #[.pending .none, .pushProposalScope p0 (.spell true), .proposedSpell (some vanishedProp)]).playerLeavesGame
    p2).decideGameIfFinished.get!

private def gOverAlwaysGrantFlat := gOverBaseFlat.stepPostStep (.resumeChooseTargetsAfterLeave p0)

-- (ii) `.resumeTriggerModesAfterLeave`: source with 3 modes (mode 0 token-only, mode 1 gain 2 life,
--      mode 2 draw 1), choosing 2 modes: `p0` picks mode 0 (`remaining == 1, chosen == #[0]`), then
--      `p1` leaves removing the token -> `validChosen == #[]` and `needed == 2`!
--      Also verify `needed == 0` finalizes `validChosen == #[1]` when `remaining == 0`:
private def chooseTwoTrigAb : TriggeredAbility :=
  TriggeredAbility.mkModal .thisEnters #[
    { targets := (.ofDomain (.object .battlefield (.isToken true)))
      body := Instruction.destroy (.target 0) },
    { body := Instruction.gainLifeFixed 2 },
    { body := Instruction.drawFixed 1 }
  ] (minModes := .const 2) (maxModes := .const 2)

private def threeModesDef : CardDef := {
  bear with
  name := "P33 Three Modes"
  triggeredAbilities := #[chooseTwoTrigAb]
}

private def _sharedTuple69 := (addPermanent g3 threeModesDef p0 p0).createOneToken p1
  { bear with name := "P33 Tok2", isToken := true } (cause := some testCause)
private def gTrigModes0 := _sharedTuple69.1

private def threeSrc := (gTrigModes0.permanentsOf p0).find? (·.name == "P33 Three Modes") |>.get!

private def gTrigModesStack := gTrigModes0.putTriggeredAbilityOnStack p0 threeSrc chooseTwoTrigAb "enters" (eventCause := some testCause)

private def trigModesObjId := gTrigModesStack.stack.back!.objectId

private def gTrigModesPicked0 := mustApply33i2 gTrigModesStack p0 (.chooseMode 0)

private def gTrigModesAfterLeave := gTrigModesPicked0.concede p1

#guard
  -- Calling `.resumeChooseTargetsAfterLeave p1` (departed) or `.resumeChooseTargetsAfterLeave p2`
  -- (living non-controller) prompts `p0` via `afterTriggerTargetsChosen` instead of removing `p0`'s trigger:
  let gTargetPostDeparted := (gP0TrigAwaiting.change (.pending .none)).stepPostStep (.resumeChooseTargetsAfterLeave p1)
  let gTargetPostWrongSeat := (gP0TrigAwaiting.change (.pending .none)).stepPostStep (.resumeChooseTargetsAfterLeave p2)
  let gTargetOtherPropLive := (gTapCast.change (.pending .none)).stepPostStep (.resumeChooseTargetsAfterLeave p2)
  let gVanishedOnCastP2 := gTapCast.changes #[.proposedSpell (some vanishedPropP2), .pending .none]
  let gTargetOwnPropGone := gVanishedOnCastP2.stepPostStep (.resumeChooseTargetsAfterLeave p2)
  let gTargetOtherPropGone := gVanishedOnCastP2.stepPostStep (.resumeChooseTargetsAfterLeave p0)
  mustHold "2a.departedSeatGuardsOk" ((gTargetPostDeparted.findObject? p0TrigId).any (·.zone == .stack)) &&
  mustHold "2.replay"
    (replayOk #[gLeftP1]) &&
  mustHold "2.replay"
    (replayOk #[gP0TrigAwaiting]) &&
  mustHold "2.replay"
    (replayOk #[gTargetPostDeparted]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetPostDeparted.pending == .chooseTargets p0) &&
  mustHold "2a.departedSeatGuardsOk" ((gTargetPostWrongSeat.findObject? p0TrigId).any (·.zone == .stack)) &&
  mustHold "2.replay"
    (replayOk #[gTargetPostWrongSeat]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetPostWrongSeat.pending == .chooseTargets p0) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherPropLive.pending == .chooseTargets p0) &&
  mustHold "2.replay"
    (replayOk #[gTargetOtherPropLive]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherPropLive.proposedSpell.isSome) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnPropGone.pending == .none) &&
  mustHold "2.replay"
    (replayOk #[gTargetOwnPropGone]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnPropGone.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnPropGone.priority == p2) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherPropGone.pending == .none) &&
  mustHold "2.replay"
    (replayOk #[gTargetOtherPropGone]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherPropGone.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherPropGone.priority == p2)

#guard
  -- (1) Own vanished proposal (`caster == p2` while `activePlayer == p0`, plus `caster == p0`)
  --     + `p0`'s trigger: reverses the proposal, queues priority for caster, prompts `.chooseTargets p0`, and returns priority to caster:
  let gTargetOwnSeatWithTrig := gOwnVanishedWithTrig.stepPostStep (.resumeChooseTargetsAfterLeave p0)
  let gTargetOwnSeatAnnounced := mustApply33i2 gTargetOwnSeatWithTrig p0 (.target (.permanent p0Bear.id))
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnSeatWithTrig.proposedSpell.isNone) &&
  mustHold "2.replay"
    (replayOk #[gTargetOwnSeatWithTrig]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnSeatWithTrig.pending == .chooseTargets p0) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnSeatAnnounced.pending == .none) &&
  mustHold "2.replay"
    (replayOk #[gTargetOwnSeatAnnounced]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnSeatAnnounced.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnSeatAnnounced.priority == p0) &&
  mustHold "2a.departedSeatGuardsOk" ((gTargetOwnSeatAnnounced.stack.find? (·.objectId == p0TrigId)).any (fun se =>
      se.targetsAnnounced && se.targets == #[.permanent p0Bear.id])) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnSeatAnnounced.waitingTriggers.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnP2SeatWithTrig.proposedSpell.isNone) &&
  mustHold "2.replay"
    (replayOk #[gTargetOwnP2SeatWithTrig]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnP2SeatWithTrig.pending == .chooseTargets p0) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnP2SeatWithTrig.queuedPriorityRecipient? == some p2) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnP2SeatAnnounced.pending == .none) &&
  mustHold "2.replay"
    (replayOk #[gTargetOwnP2SeatAnnounced]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnP2SeatAnnounced.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnP2SeatAnnounced.priority == p2)

#guard
  -- (2) Other player's vanished proposal (`caster != p` on both `p == p2` and `caster == p2, p == p0`) + `p0`'s trigger:
  --     prompts `.chooseTargets p0` first, and once `p0Bear.id` is announced, `afterTriggerTargetsChosen` reverses the
  --     vanished proposal (preserving `p0TrigId`'s target) and runs `receivePriority` for the vanished caster:
  let gTargetOtherPropGoneWithTrig := gOwnVanishedWithTrig.stepPostStep (.resumeChooseTargetsAfterLeave p2)
  let gTargetOtherAnnouncedA := mustApply33i2 gTargetOtherPropGoneWithTrig p0 (.target (.permanent p0Bear.id))
  mustHold "2a.departedSeatGuardsOk" ((gTargetOwnP2SeatAnnounced.stack.find? (·.objectId == p0TrigId)).any (fun se =>
      se.targetsAnnounced && se.targets == #[.permanent p0Bear.id])) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnP2SeatAnnounced.waitingTriggers.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherPropGoneWithTrig.proposedSpell.isSome) &&
  mustHold "2.replay"
    (replayOk #[gTargetOtherPropGoneWithTrig]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherPropGoneWithTrig.pending == .chooseTargets p0) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherAnnouncedA.pending == .none) &&
  mustHold "2.replay"
    (replayOk #[gTargetOtherAnnouncedA]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherAnnouncedA.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherAnnouncedA.priority == p0) &&
  mustHold "2a.departedSeatGuardsOk" ((gTargetOtherAnnouncedA.stack.find? (·.objectId == p0TrigId)).any (fun se =>
      se.targetsAnnounced && se.targets == #[.permanent p0Bear.id])) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherAnnouncedA.waitingTriggers.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherCasterSameSeat.proposedSpell.isSome) &&
  mustHold "2.replay"
    (replayOk #[gTargetOtherCasterSameSeat]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherCasterSameSeat.pending == .chooseTargets p0) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherAnnouncedB.pending == .none) &&
  mustHold "2.replay"
    (replayOk #[gTargetOtherAnnouncedB]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherAnnouncedB.proposedSpell.isNone)

#guard
  -- (3) No-legal-target trigger (`ceaseToExist` CR 603.3d) alongside own vs other vanished `proposedSpell`:
  let tokOnlyTrig : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.gainLife .you)
      { targets := (.ofDomain (.object .battlefield (.isToken true)))
        body := Instruction.tap (.target 0) }
  let gNoLegalTrig0 :=
    ((gLeftP1.putTriggeredAbilityOnStack p0 p0Bear tokOnlyTrig "triggers" (eventCause := some testCause)).change
      (.pending .none)).change (.waitingTriggers #[probeWt])
  let noLegalTrigId := gNoLegalTrig0.stack.back!.objectId
  let gNoLegalOwnRemoved :=
    (gNoLegalTrig0.changes #[.pushProposalScope p2 (.spell true), .proposedSpell (some vanishedPropP2)]).stepPostStep
      (.resumeChooseTargetsAfterLeave p2)
  let gNoLegalOtherRemoved :=
    (gNoLegalTrig0.changes #[.pushProposalScope p2 (.spell true), .proposedSpell (some vanishedPropP2)]).stepPostStep
      (.resumeChooseTargetsAfterLeave p0)
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherAnnouncedB.priority == p2) &&
  mustHold "2a.departedSeatGuardsOk" ((gTargetOtherAnnouncedB.stack.find? (·.objectId == p0TrigId)).any (fun se =>
      se.targetsAnnounced && se.targets == #[.permanent p0Bear.id])) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherAnnouncedB.waitingTriggers.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gNoLegalOwnRemoved.proposedSpell.isNone) &&
  mustHold "2.replay"
    (replayOk #[gNoLegalOwnRemoved]) &&
  mustHold "2a.departedSeatGuardsOk" (gNoLegalOwnRemoved.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gNoLegalOwnRemoved.priority == p2) &&
  mustHold "2a.departedSeatGuardsOk" ((gNoLegalOwnRemoved.findObject? noLegalTrigId).isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gNoLegalOwnRemoved.waitingTriggers.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gNoLegalOtherRemoved.proposedSpell.isNone) &&
  mustHold "2.replay"
    (replayOk #[gNoLegalOtherRemoved]) &&
  mustHold "2a.departedSeatGuardsOk" (gNoLegalOtherRemoved.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gNoLegalOtherRemoved.priority == p2) &&
  mustHold "2a.departedSeatGuardsOk" ((gNoLegalOtherRemoved.findObject? noLegalTrigId).isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gNoLegalOtherRemoved.waitingTriggers.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gPlainRevWithTrig.proposedSpell.isNone) &&
  mustHold "2.replay"
    (replayOk #[gPlainRevWithTrig]) &&
  mustHold "2a.departedSeatGuardsOk" (gPlainRevWithTrig.pending == .chooseTargets p0)

#guard
  let gPlainRevAnnounced := mustApply33i2 gPlainRevWithTrig p0 (.target (.permanent p0Bear.id))
  let gPlainRevNoWt :=
    (gP0TrigAwaiting.changes #[.pending .none,
      .pushProposalScope p2 (.spell true), .proposedSpell (some vanishedPropP2)]).reverseProposedSpell
  let gOverAlwaysGrantCont := gOverBaseCont.stepPostStep (.resumeChooseTargetsAfterLeave p0)
  mustHold "2a.departedSeatGuardsOk" (gPlainRevWithTrig.queuedPriorityRecipient? == some p2) &&
  mustHold "2a.departedSeatGuardsOk" (gPlainRevAnnounced.waitingTriggers.isEmpty) &&
  mustHold "2.replay"
    (replayOk #[gPlainRevAnnounced]) &&
  mustHold "2a.departedSeatGuardsOk" (gPlainRevAnnounced.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gPlainRevAnnounced.priority == p2) &&
  mustHold "2a.departedSeatGuardsOk" (gPlainRevNoWt.proposedSpell.isNone) &&
  mustHold "2.replay"
    (replayOk #[gPlainRevNoWt]) &&
  mustHold "2a.departedSeatGuardsOk" (gPlainRevNoWt.pending == .chooseTargets p0) &&
  mustHold "2a.departedSeatGuardsOk" (gPlainRevNoWt.queuedPriorityRecipient? == some p2) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAlwaysGrantCont.over) &&
  mustHold "2.replay"
    (replayOk #[gOverAlwaysGrantCont]) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAlwaysGrantCont.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAlwaysGrantCont.continuations.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAlwaysGrantCont.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" ((gOverAlwaysGrantCont.findObject? resAbId).isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAlwaysGrantFlat.over) &&
  mustHold "2.replay"
    (replayOk #[gOverAlwaysGrantFlat]) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAlwaysGrantFlat.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAlwaysGrantFlat.continuations.isEmpty)

#guard
  let gOverPlainRevCont := gOverBaseCont.reverseProposedSpell
  let gOverPlainRevFlat := gOverBaseFlat.reverseProposedSpell
  let gOverOtherSeatLeave := gOverBaseCont.stepPostStep (.resumeChooseTargetsAfterLeave p2)
  mustHold "2a.departedSeatGuardsOk" (gOverAlwaysGrantFlat.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gOverPlainRevCont.over) &&
  mustHold "2.replay"
    (replayOk #[gOverPlainRevCont]) &&
  mustHold "2a.departedSeatGuardsOk" (gOverPlainRevCont.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gOverPlainRevCont.continuations.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gOverPlainRevCont.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" ((gOverPlainRevCont.findObject? resAbId).isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gOverPlainRevFlat.over) &&
  mustHold "2.replay"
    (replayOk #[gOverPlainRevFlat]) &&
  mustHold "2a.departedSeatGuardsOk" (gOverPlainRevFlat.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gOverPlainRevFlat.continuations.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gOverPlainRevFlat.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gOverOtherSeatLeave.over) &&
  mustHold "2.replay"
    (replayOk #[gOverOtherSeatLeave]) &&
  mustHold "2a.departedSeatGuardsOk" (gOverOtherSeatLeave.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gOverOtherSeatLeave.continuations.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gOverOtherSeatLeave.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" ((gOverOtherSeatLeave.findObject? resAbId).isNone)

#guard
  let overTrigId := gOverStackCont.stack.back!.objectId
  let gOverAfterTrigBracketed :=
    (((gOverStackCont.changes #[
      .pushProposalScope p0 (.spell true),
      .proposedSpell (some vanishedProp),
      .beginProposalAction .costAction,
      .stackEntry overTrigId (.targetsAnnounced true),
      .endProposalAction]).playerLeavesGame p2).decideGameIfFinished.get!).afterTriggerTargetsChosen
  let gOverAfterTrigDirect := gOverBaseCont.afterTriggerTargetsChosen
  let gModePostDeparted :=
    ((gLeftP1.change (.pushContinuationFrame {})).stepPostStep (.resumeTriggerModesAfterLeave p1 p0TrigId 1 1 #[])).runUntilIdleOrPrompt 0
  let gUpToPostDeparted :=
    ((gLeftP1.change (.pushContinuationFrame {})).stepPostStep (.resumeTriggerModesAfterLeave p1 p0TrigId 0 1 #[])).runUntilIdleOrPrompt 0
  mustHold "2a.departedSeatGuardsOk" (gOverAfterTrigBracketed.over) &&
  mustHold "2.replay"
    (replayOk #[gOverAfterTrigBracketed]) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAfterTrigBracketed.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAfterTrigBracketed.continuations.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAfterTrigBracketed.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" ((gOverAfterTrigBracketed.findObject? resAbId).isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAfterTrigDirect.over) &&
  mustHold "2.replay"
    (replayOk #[gOverAfterTrigDirect]) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAfterTrigDirect.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAfterTrigDirect.continuations.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAfterTrigDirect.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" ((gOverAfterTrigDirect.findObject? resAbId).isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gModePostDeparted.pending == .none) &&
  mustHold "2.replay"
    (replayOk #[gModePostDeparted]) &&
  mustHold "2a.departedSeatGuardsOk" (gModePostDeparted.continuations.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gUpToPostDeparted.pending == .none) &&
  mustHold "2.replay"
    (replayOk #[gUpToPostDeparted]) &&
  mustHold "2a.departedSeatGuardsOk" (gUpToPostDeparted.continuations.isEmpty)

#guard
  -- 2b. Revalidation of already-selected modes in `chosen` across `.resumeChooseModeAfterLeave`,
  --     `.resumeTriggerModesAfterLeave`, `.resumeUpToTriggerModesAfterLeave`, and `.resumeHawkeyeModesAfterLeave`:
  -- (i) Modal spell (`Choose one or both` `ModalSpec`) where mode 0 targets a token (only `p1` controls one)
  --     and mode 1 gains 2 life: `p0` picks mode 0 while `chooseMode` stays open for the optional second mode;
  --     then `p1` concedes, removing the only token! `validChosen` drops mode 0 via `StackEntryChange.clearChosenModes`
  --     and re-opens `Pending.chooseMode p0` with `chosenModesOf == #[]`!
  let modalBothSpell : CardDef := {
    name := "P33 Modal Both"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := {
      body := .chooseModes {
        maxModes := .const 2
        modes := #[
          { targets := (.ofDomain (.object .battlefield (.isToken true)))
            body := Instruction.destroy (.target 0) },
          { body := Instruction.gainLifeFixed 2 }
        ]
      }
    } }
  }
  let (gModal0, _) := (insertObject g3 modalBothSpell p0 (.hand p0)).createOneToken p1
    { bear with name := "P33 Token", isToken := true } (cause := some testCause)
  let modalSpellId := (gModal0.player p0).hand.back!
  let gModalCast := mustApply33i2 gModal0 p0 (.cast modalSpellId)
  let stackModalId := gModalCast.stack.back!.objectId
  let gModalPicked0 := mustApply33i2 gModalCast p0 (.chooseMode 0)
  let gModalAfterLeave := gModalPicked0.concede p1
  let modalSpellClearedOk :=
    gModalPicked0.chosenModesOf (gModalPicked0.object! stackModalId) == #[0] &&
    gModalAfterLeave.pending == .chooseMode p0 &&
    gModalAfterLeave.chosenModesOf (gModalAfterLeave.object! stackModalId) == #[]
  let gTrigModesFinalize0 :=
    (gTrigModesAfterLeave.change (.pending .none)).stepPostStep
      (.resumeTriggerModesAfterLeave p0 trigModesObjId 2 2 #[1, 2])
  let trigModesRevalOk :=
    (match gTrigModesAfterLeave.pending with
     | .resolutionChoice q (.chooseOption (.mode (.stackTrigger oid 2 2 #[]) ..)) =>
       q == p0 && oid == trigModesObjId
     | _ => false) &&
    gTrigModesFinalize0.pending == .none &&
    (gTrigModesFinalize0.stack.find? (·.objectId == trigModesObjId)).any (·.targetsAnnounced)
  mustHold "2b.modalSpellClearedOk" modalSpellClearedOk &&
  mustHold "2.replay"
    (replayOk #[gModal0]) &&
  mustHold "2.replay"
    (replayOk #[gModalCast]) &&
  mustHold "2.replay"
    (replayOk #[gModalPicked0]) &&
  mustHold "2.replay"
    (replayOk #[gModalAfterLeave]) &&
  mustHold "2b.trigModesRevalOk" trigModesRevalOk &&
  mustHold "2.replay"
    (replayOk #[gTrigModes0]) &&
  mustHold "2.replay"
    (replayOk #[gTrigModesStack]) &&
  mustHold "2.replay"
    (replayOk #[gTrigModesPicked0]) &&
  mustHold "2.replay"
    (replayOk #[gTrigModesAfterLeave]) &&
  mustHold "2.replay"
    (replayOk #[gTrigModesFinalize0])

#guard
  -- (iii) `.resumeTriggerModesAfterLeave` (`0..max`):
  --       when `chosen` contained invalidated mode `0`, `validChosen` filters out `0` (re-opening when
  --       another legal mode remains choosable, or finalizing `validChosen` when none remain):
  let gUpToReopen :=
    ((gTrigModesAfterLeave.change (.pushContinuationFrame {})).change (.pending .none)).stepPostStep
      (.resumeTriggerModesAfterLeave p0 trigModesObjId 0 2 #[0, 1])
  let gUpToFilter :=
    ((gTrigModesAfterLeave.change (.pushContinuationFrame {})).change (.pending .none)).stepPostStep
      (.resumeTriggerModesAfterLeave p0 trigModesObjId 0 3 #[0, 1, 2])
  let gHkNoCreatures := g3
  let gHkStack :=
    gHkNoCreatures.putReflexiveTrigger p0 none
      { body := .chooseModes { minModes := .const 0, maxModes := .eventAmount, modes := Effect.hawkeyeModeEffects } }
      (lastKnownPower := some 2)
  let hkObjId := gHkStack.stack.back!.objectId
  -- Mode 0 (`Net — target creature`) is illegal on empty battlefield while modes 1 and 2 are legal:
  let gHkReopen :=
    ((gHkStack.change (.pushContinuationFrame {})).change (.pending .none)).stepPostStep
      (.resumeTriggerModesAfterLeave p0 hkObjId 0 2 #[0, 2])
  let gHkFiltered :=
    (gHkStack.change (.pending .none)).stepPostStep
      (.resumeTriggerModesAfterLeave p0 hkObjId 0 3 #[0, 1, 2])
  let upToAndHkFilterOk :=
    (match gUpToReopen.pending with
     | .resolutionChoice q (.chooseOption (.mode (.stackTrigger oid 0 2 #[1]) ..)) =>
       q == p0 && oid == trigModesObjId
     | _ => false) &&
    gUpToFilter.pending == .none &&
    gUpToFilter.chosenModesOf (gUpToFilter.object! trigModesObjId) == #[1, 2] &&
    (match gHkReopen.pending with
     | .resolutionChoice q (.chooseOption (.mode (.stackTrigger oid 0 2 #[2]) ..)) =>
       q == p0 && oid == hkObjId
     | _ => false) &&
    gHkFiltered.pending == .none &&
    (gHkFiltered.stack.find? (·.objectId == hkObjId)).any (!·.targetsAnnounced) &&
    gHkFiltered.chosenModesOf (gHkFiltered.object! hkObjId) == #[1, 2]
  mustHold "2b.upToAndHkFilterOk" upToAndHkFilterOk &&
  mustHold "2.replay"
    (replayOk #[gUpToReopen]) &&
  mustHold "2.replay"
    (replayOk #[gUpToFilter]) &&
  mustHold "2.replay"
    (replayOk #[gHkStack]) &&
  mustHold "2.replay"
    (replayOk #[gHkReopen]) &&
  mustHold "2.replay"
    (replayOk #[gHkFiltered])

#guard
  -- 2c. `.restorePending` proposal-cost `proposalCostPromptStillPayable`, 2HG attacker
  --     `.assignCombatDamage`, and `.unlessPays` flushing:
  let gRestoreDeadCost :=
    gLeftP1.stepWorkStep (.restorePending (.resolutionChoice p1 (.payProposalCost ⟨0⟩ .discardCard)) none #[])
  -- `.assignCombatDamage q true`: departed `q` with no living teammate needing assignment clears
  -- `pendingBlockerAssignments` and logs CR 800.4j, whereas living `q` without needing assignment
  -- keeps `pendingBlockerAssignments` untouched and does NOT log CR 800.4j:
  let p0BearId := p0Bear.id
  let dummyAsgn : CreatureCombatAssignment := { source := p0BearId, toCreatures := #[], toPlayer := 2 }
  let gWithAsgnLiving := gBase.change (.pendingBlockerAssignments #[dummyAsgn])
  let gRestoreLivingAtk :=
    gWithAsgnLiving.stepWorkStep (.restorePending (.assignCombatDamage p0 true) none #[])
  let gWithAsgnDead := (gWithAsgnLiving.playerLeavesGame p0).change (.pendingBlockerAssignments #[dummyAsgn])
  let gRestoreDeadAtk :=
    gWithAsgnDead.stepWorkStep (.restorePending (.assignCombatDamage p0 true) none #[])
  -- 2HG (`areTeammates p0 p1`): when `p0` departed and living teammate `p1` controls a multi-blocked
  -- attacker needing assignment, `.restorePending (.assignCombatDamage p0 true)` hands off to `p1` (CR 800.4h):
  let g2HG0 := mkTwoHeadedGiant18 3302
  let g2HG1 :=
    addPermanent (addPermanent (addPermanent g2HG0 bear p1 p1) bear p2 p2) hero p2 p2
  let p1AtkId := (g2HG1.permanentsOf p1)[0]!.id
  let b1Id := (g2HG1.permanentsOf p2)[0]!.id
  let b2Id := (g2HG1.permanentsOf p2)[1]!.id
  let g2HGCombat :=
    (((g2HG1.record (GameEvent.attacked g2HG1.turnNumber p1 (g2HG1.snapshot (g2HG1.object! p1AtkId)) p2)).record
      (GameEvent.blockersDeclared g2HG1.turnNumber p2
        #[(g2HG1.snapshot (g2HG1.object! b1Id), p1AtkId), (g2HG1.snapshot (g2HG1.object! b2Id), p1AtkId)])).record
      (GameEvent.becameBlocked g2HG1.turnNumber (g2HG1.snapshot (g2HG1.object! p1AtkId)) #[b1Id, b2Id])).playerLeavesGame p0
  let g2HGHandoff :=
    g2HGCombat.stepWorkStep (.restorePending (.assignCombatDamage p0 true) none #[])
  -- `.unlessPays` flushing in `.restorePending` when `p1` left via `playerLeavesGame`:
  let unlessPay2 : Pending :=
    .resolutionChoice p1 (.chooseBool "may pay {2}" (some (CostSpec.ofGeneric 2))
      (kind := .interp (isUnlessPays := true)))
  let gUnless0 :=
    gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0 }
        queue := #[]
        stack := #[.unlessPays p1 (Instruction.gainLifeFixed 3)]
      }),
      .pending unlessPay2 ]
  let p0LifeBefore := (gUnless0.player p0).life
  let gUnlessLeft := (gUnless0.change (.pending .none)).playerLeavesGame p1
  let gUnlessRestored :=
    (gUnlessLeft.stepWorkStep (.restorePending unlessPay2 none #[p1])).runUntilIdleOrPrompt 0
  let restorePendingCompleteOk :=
    gRestoreDeadCost.pending == .none &&
    gRestoreLivingAtk.pending == .none &&
    gRestoreLivingAtk.pendingBlockerAssignments == #[dummyAsgn] &&
    !gRestoreLivingAtk.log.any (·.endsWith "(CR 800.4j)") &&
    gRestoreDeadAtk.pending == .none &&
    gRestoreDeadAtk.pendingBlockerAssignments.isEmpty &&
    gRestoreDeadAtk.log.any (· == "no active player assigns combat damage (CR 800.4j)") &&
    g2HGHandoff.pending == .assignCombatDamage p1 true &&
    g2HGHandoff.log.any (·.endsWith "assigns combat damage (CR 800.4h)") &&
    gUnlessRestored.pending == .none &&
    gUnlessRestored.topInterp?.isNone &&
    (gUnlessRestored.player p0).life == p0LifeBefore + 3
  mustHold "2c.restorePendingCompleteOk" restorePendingCompleteOk &&
  mustHold "2.replay"
    (replayOk #[gRestoreDeadCost]) &&
  mustHold "2.replay"
    (replayOk #[gRestoreLivingAtk]) &&
  mustHold "2.replay"
    (replayOk #[gRestoreDeadAtk]) &&
  mustHold "2.replay"
    (replayOk #[g2HGCombat]) &&
  mustHold "2.replay"
    (replayOk #[g2HGHandoff]) &&
  mustHold "2.replay"
    (replayOk #[gUnlessRestored])

end Part6G20


end Phase33Item2EventAlignment

/-! ### Phase 33 Item 3: `redirectPendingAfterLeave` `q != p` proposal-cost, `.mayAttachEquipment`, `.payWard`, staged-retarget, and `--norandom` `AfterRandom` revalidation -/
section Phase33Item3EventAlignment

private def mustApply33i3 (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Phase33Item3EventAlignment apply failed: {e}"

namespace Part6G21

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def gBase := addPermanent (addPermanent (addPermanent g3 bear p0 p0) hero p1 p1) bear p2 p2

private def p0Bear := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!

#guard
  -- 3a. `redirectPendingAfterLeave` `q != p` proposal-cost revalidation (`.crew` / `.chooseTeamworkCreatures`):
  --     `p0` steals `p1`'s Vehicle (`crew := some 2`) and activates Crew; while `Pending.resolutionChoice p0 (.crew ...)`
  --     is open, `p1` concedes, removing the Vehicle! `resumeProposalCostAfterLeave` reverses `p0`'s proposal!
  --     Conversely, if `p0` owns the Vehicle and still controls `p0Bear` (power 2), `p1` conceding keeps `.crew` open!
  let vehicleDef : CardDef := {
    name := "P33 Skiff"
    manaCost := ManaCost.empty
    types := #[.artifact]
    subtypes := #[.vehicle]
    power := some (.fixed 3)
    toughness := some (.fixed 3)
    keywords := #[.crew 2]
  }
  let gStolenVeh0 := addPermanent gBase vehicleDef p1 p0
  let stolenVehId := (gStolenVeh0.permanentsOf p0).find? (·.name == "P33 Skiff") |>.get!.id
  let gCrewStolen := mustApply33i3 gStolenVeh0 p0 (.activate stolenVehId 0)
  let gCrewStolenAfterLeave := gCrewStolen.concede p1
  -- When `.resumeProposalCostAfterLeave` reverses a living caster's proposal,
  -- `.proposalScope` unwind discards proposal-internal tails above the scope (`gCrewSeqTail`),
  -- while a pre-proposal task saved below `.proposalScope` (`gCrewCkptAfterLeave`) runs once via `reverseProposedSpell`:
  let p0LifeBeforeCrew := (gStolenVeh0.player p0).life
  let gStolenVehWithCont :=
    gStolenVeh0.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishPostStep (.gainLifePlayer p0 3))) ]
  let gCrewCkptAfterLeave := (mustApply33i3 gStolenVehWithCont p0 (.activate stolenVehId 0)).concede p1
  let savedCrewPending := gCrewStolen.pending
  let (gCrewVehGone, _) := (gCrewStolen.change (.pending .none)).move stolenVehId .exile none (cause := some testCause)
  let gCrewSeqTail :=
    ((gCrewVehGone.pushTask (.work (.finishPostStep (.gainLifePlayer p0 3)))).pushTask
      (.work (.finishPostStep (.resumeProposalCostAfterLeave p0 savedCrewPending)))).runUntilIdleOrPrompt 0
  let gOwnVeh0 := addPermanent gBase vehicleDef p0 p0
  let ownVehId := (gOwnVeh0.permanentsOf p0).find? (·.name == "P33 Skiff") |>.get!.id
  let gCrewOwn := mustApply33i3 gOwnVeh0 p0 (.activate ownVehId 0)
  let gCrewOwnAfterLeave := gCrewOwn.concede p1
  let proposalCostLeaveOk :=
    (match gCrewStolen.pending with | .resolutionChoice q (.payProposalCost vid (.crew _ 2)) => q == p0 && vid == stolenVehId | _ => false) &&
    gCrewStolenAfterLeave.pending == .none &&
    gCrewStolenAfterLeave.proposedSpell.isNone &&
    gCrewStolenAfterLeave.stack.isEmpty &&
    gCrewCkptAfterLeave.proposedSpell.isNone &&
    (gCrewCkptAfterLeave.player p0).life == p0LifeBeforeCrew + 3 &&
    gCrewSeqTail.proposedSpell.isNone &&
    (gCrewSeqTail.player p0).life == p0LifeBeforeCrew &&
    (match gCrewOwnAfterLeave.pending with | .resolutionChoice q (.payProposalCost vid (.crew _ 2)) => q == p0 && vid == ownVehId | _ => false) &&
    gCrewOwnAfterLeave.proposedSpell.isSome
  mustHold "3a.proposalCostLeaveOk" proposalCostLeaveOk &&
  mustHold "3.replay"
    (replayOk #[gCrewStolen]) &&
  mustHold "3.replay"
    (replayOk #[gCrewStolenAfterLeave]) &&
  mustHold "3.replay"
    (replayOk #[gCrewCkptAfterLeave]) &&
  mustHold "3.replay"
    (replayOk #[gCrewSeqTail]) &&
  mustHold "3.replay"
    (replayOk #[gCrewOwn]) &&
  mustHold "3.replay"
    (replayOk #[gCrewOwnAfterLeave])

#guard
  let p1Hero := (gBase.permanentsOf p1).find? (·.name == hero.name) |>.get!
  let p2Bear := (gBase.permanentsOf p2).find? (·.name == bear.name) |>.get!
  -- 3b. `.attachEquipment`, `.payWard`, and multi-slot staged target reversion (`q != p`):
  let equipDef : CardDef := {
    name := "P33 Blade"
    manaCost := ManaCost.empty
    types := #[.artifact]
    subtypes := #[.equipment]
  }
  -- (i) `.attachEquipment`: when `p0` only controls a stolen Equipment owned by `p1`, `p1` leaving cancels;
  --     when `p0` controls their own Equipment and `hostId` is `p2`'s creature (`!g.controlledBy o p0`), it stays open!
  let gEquipStolen0 := addPermanent gBase equipDef p1 p0
  let stolenEqId := (gEquipStolen0.permanentsOf p0).find? (·.name == equipDef.name) |>.get!.id
  let gEquipStolen :=
    (gEquipStolen0.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.chooseObjects {
        candidates := #[stolenEqId]
        prompt := "may attach an Equipment you control"
        policy := .range 0 1 true
        defaultPick := .canAttachTo p0Bear.id
        action := .attachEquipment p0Bear.id none false
        liveZone? := some .battlefield
      })))
  let gEquipStolenGone := gEquipStolen.concede p1
  let gEquipOwn0 := addPermanent gBase equipDef p0 p0
  let ownEqId := (gEquipOwn0.permanentsOf p0).find? (·.name == equipDef.name) |>.get!.id
  let ownEquipPrompt : Pending := .resolutionChoice p0 (.chooseObjects {
    candidates := #[ownEqId]
    prompt := "may attach an Equipment you control"
    policy := .range 0 1 true
    defaultPick := .canAttachTo p2Bear.id
    action := .attachEquipment p2Bear.id none false
    liveZone? := some .battlefield
  })
  let gEquipOwnOnP2 :=
    (gEquipOwn0.change (.pushContinuationFrame {})).change (.pending ownEquipPrompt)
  let gEquipOwnKept := gEquipOwnOnP2.concede p1
  -- (ii) `.payWard` (`q != p`):
  --      - when `spellId` left the stack with `p1`, `.payWard p0 spellId ...` clears to `.none`;
  --      - when `cost == .sacrificePermanents 1 1 #[p0Bear.id]` (`paid > 0`) and `p0`'s only other permanent
  --        was stolen from `p1`, `p1` leaving logs `"cannot finish paying ward"` and counters `spellId`!
  let simpleAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) (Effect.gainLife 1)
  let gP1AbStack := gBase.putTriggeredAbilityOnStack p1 p1Hero simpleAb "triggers" (eventCause := some testCause)
  let p1AbId := gP1AbStack.stack.back!.objectId
  let gWardSpellGone :=
    ((gP1AbStack.change (.pushContinuationFrame {})).change
      (.pending (.payWard p0 p1AbId (CostSpec.ofGeneric 1)))).concede p1
  let gP0AbStack := (addPermanent gBase bear p1 p0).putTriggeredAbilityOnStack p0 p0Bear simpleAb "triggers" (eventCause := some testCause)
  let p0AbId := gP0AbStack.stack.back!.objectId
  let gWardPartialUnpayable :=
    ((gP0AbStack.change (.pushContinuationFrame {})).change
      (.pending (.payWard p0 p0AbId (CostSpec.sacrificePermanents 2) #[p0Bear.id]))).concede p1
  -- (iii) Multi-slot staged target reversion on `.retargetStackObjects`:
  let twoTargetSpell : CardDef := {
    name := "P33 Twin Tap"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := {
      body := .chooseModes {
        maxModes := .const 2
        modes := #[
          { targets := .creature, body := Instruction.tap (.target 0) },
          { targets := .creature, body := Instruction.tap (.target 0) }
        ]
      }
    } }
  }
  let gTwin0 := insertObject gBase twoTargetSpell p0 (.hand p0)
  let handTwinId := (gTwin0.player p0).hand.back!
  let (gTwin1, twinId) := gTwin0.move handTwinId .stack (some p0) (cause := some testCause)
  let gTwinOnStack :=
    gTwin1.change (.pushStack {
      objectId := twinId
      controller := p0
      targets := #[Target.permanent p0Bear.id, Target.permanent p2Bear.id]
      targetsAnnounced := true
    })
  -- Staged slot 0 was retargeted to `p1Hero.id` (which leaves with `p1`), while slot 1 is still `p2Bear.id`:
  let stagedBefore := #[Target.permanent p1Hero.id, Target.permanent p2Bear.id]
  let gRetargetAfterLeave :=
    ((gTwinOnStack.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.retargetStackObjects #[twinId] 1 stagedBefore false)))).concede p1
  let gCopySlotAfterLeave :=
    ((gTwinOnStack.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.retargetStackObjects #[twinId] 1 stagedBefore true)))).concede p1
  let equipWardAndRetargetOk :=
    gEquipStolenGone.pending == .none && gEquipStolenGone.continuations.isEmpty &&
    gEquipOwnKept.pending == ownEquipPrompt &&
    gWardSpellGone.pending == .none && gWardSpellGone.continuations.isEmpty &&
    gWardPartialUnpayable.pending == .none &&
    (gWardPartialUnpayable.findObject? p0AbId).isNone &&
    gWardPartialUnpayable.log.any (·.endsWith "cannot finish paying ward") &&
    gRetargetAfterLeave.pending == .resolutionChoice p0
      (.retargetStackObjects #[twinId] 1 #[Target.permanent p0Bear.id, Target.permanent p2Bear.id] false) &&
    gCopySlotAfterLeave.pending == .resolutionChoice p0
      (.retargetStackObjects #[twinId] 1 #[Target.permanent p0Bear.id, Target.permanent p2Bear.id] true)
  mustHold "3b.equipWardAndRetargetOk" equipWardAndRetargetOk &&
  mustHold "3.replay"
    (replayOk #[gEquipStolenGone]) &&
  mustHold "3.replay"
    (replayOk #[gEquipOwnKept]) &&
  mustHold "3.replay"
    (replayOk #[gWardSpellGone]) &&
  mustHold "3.replay"
    (replayOk #[gWardPartialUnpayable]) &&
  mustHold "3.replay"
    (replayOk #[gTwinOnStack]) &&
  mustHold "3.replay"
    (replayOk #[gRetargetAfterLeave]) &&
  mustHold "3.replay"
    (replayOk #[gCopySlotAfterLeave])

#guard
  -- 3c. `AfterRandom.player?`, `--norandom` `.resolveRandom` (`PostStep.runAfterRandom` &
  --     `autoResolveSingleChooseObject`), `resolveRandomCreatureReveal`, and `Actions.rawActor` `.outside`:
  let afterRandomPlayerOk :=
    AfterRandom.none.player? == Option.none &&
    (AfterRandom.gainLife p0 1).player? == some p0 &&
    (AfterRandom.gainLife p1 2).player? == some p1 &&
    (AfterRandom.putOnTop p1 #[]).player? == some p1 &&
    (AfterRandom.continueInterpreter p1).player? == some p1
  -- `.shuffleLibrary p1` with `afterRandom == .gainLife p0 3`: when `p1` concedes (`q == p`),
  -- `PostStep.runAfterRandom` runs `.gainLife p0 3` so surviving `p0` gains 3 life and `afterRandom == .none`!
  let p0LifeBeforeShuf := (gBase.player p0).life
  let gShufRunAfter :=
    ((gBase.change (.pushContinuationFrame {})).changes #[
      .pending (.resolveRandom (.shuffleLibrary p1)),
      .afterRandom (.gainLife p0 3) ]).concede p1
  -- `.shuffleLibrary p0` with `afterRandom == .gainLife p1 1`: when `p1` concedes (`q != p`),
  -- `afterRandom` is cleared to `.none` while `shuffleLibrary p0` stays open:
  let gShufDropAfter :=
    ((gBase.change (.pushContinuationFrame {})).changes #[
      .pending (.resolveRandom (.shuffleLibrary p0)),
      .afterRandom (.gainLife p1 1) ]).concede p1
  -- `.chooseObject #[p0HandId, p1HandId]` with `afterRandom == .continueInterpreter p0` and top
  -- `InterpCont.afterRandomObject (.discard p0)`: when `p1` concedes, `liveIds` shrinks to
  -- `#[p0HandId]` (`size == 1`) and `autoResolveSingleChooseObject` discards `p0HandId`!
  let p0HandId := (gBase.player p0).hand[0]!
  let p1HandId := (gBase.player p1).hand[0]!
  let gChooseObjAuto :=
    ((gBase.change (.pushContinuationFrame {})).changes #[
      .pushTask (.interp { ctx := { controller := p0 }, queue := #[], stack := #[.afterRandomObject (.discard p0)] }),
      .pending (.resolveRandom (.chooseObject #[p0HandId, p1HandId])),
      .afterRandom (.continueInterpreter p0) ]).concede p1
  -- `resolveRandomCreatureReveal` filters vanished cards owned by departed `p1` out of `revealed`:
  let p0LibTop := (gBase.player p0).library.back!
  let p1LibTop := (gBase.player p1).library.back!
  let gLeftP1 := gBase.playerLeavesGame p1
  let gRevealFiltered := gLeftP1.resolveRandomCreatureReveal p0 #[p0Bear.id, p0LibTop, p1LibTop] p0Bear.id
  -- `finishAfterRandom` and `PostStep.runAfterRandom` run `.gainLife` for surviving `p0` and
  -- skip `.gainLife` for departed `p1`:
  let p0LifeBeforeFinish := (gLeftP1.player p0).life
  let gFinishGainSurviving :=
    ((gLeftP1.change (.pushContinuationFrame {})).change
      (.afterRandom (.gainLife p0 3))).finishAfterRandom false
  let gPostRunGainSurviving :=
    gLeftP1.stepPostStep (.runAfterRandom (.gainLife p0 3))
  let p1LifeDeadBefore := (gLeftP1.player p1).life
  let gPostRunGainDeparted :=
    gLeftP1.stepPostStep (.runAfterRandom (.gainLife p1 5))
  -- `Actions.rawActor` on `.resolveRandom (.orderInto #[] (.outside p2) none)` returns `some p2`:
  let gOrderOutside := gBase.change (.pending (.resolveRandom (.orderInto #[] (.outside p2) none)))
  let norandomRevalOk :=
    afterRandomPlayerOk &&
    gShufRunAfter.pending == .none &&
    gShufRunAfter.afterRandom == .none &&
    (gShufRunAfter.player p0).life == p0LifeBeforeShuf + 3 &&
    (gFinishGainSurviving.player p0).life == p0LifeBeforeFinish + 3 &&
    (gPostRunGainSurviving.player p0).life == p0LifeBeforeFinish + 3 &&
    (gPostRunGainDeparted.player p1).life == p1LifeDeadBefore &&
    gShufDropAfter.pending == .resolveRandom (.shuffleLibrary p0) &&
    gShufDropAfter.afterRandom == .none &&
    gChooseObjAuto.pending == .none &&
    gChooseObjAuto.afterRandom == .none &&
    !(gChooseObjAuto.player p0).hand.contains p0HandId &&
    !(gRevealFiltered.player p0).library.contains p1LibTop &&
    gOrderOutside.rawActor == some p2
  mustHold "3c.norandomRevalOk" norandomRevalOk &&
  mustHold "3.replay"
    (replayOk #[gShufRunAfter]) &&
  mustHold "3.replay"
    (replayOk #[gFinishGainSurviving]) &&
  mustHold "3.replay"
    (replayOk #[gPostRunGainSurviving]) &&
  mustHold "3.replay"
    (replayOk #[gPostRunGainDeparted]) &&
  mustHold "3.replay"
    (replayOk #[gShufDropAfter]) &&
  mustHold "3.replay"
    (replayOk #[gChooseObjAuto]) &&
  mustHold "3.replay"
    (replayOk #[gRevealFiltered]) &&
  mustHold "3.replay"
    (replayOk #[gOrderOutside])

end Part6G21


end Phase33Item3EventAlignment

/-! ### Phase 33 Item 4: `stillInGame` guards (`playerCanBeTargetedBy`, `emptyManaPools`, `finishProliferate`, `canPayLife`) and Layer 1 `g.name` / `originalSnapshot.name` reads -/
section Phase33Item4EventAlignment

private def mustApply33i4 (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Phase33Item4EventAlignment apply failed: {e}"

namespace Part6G22

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def gBase := addPermanent (addPermanent (addPermanent g3 bear p0 p0) forest p1 p1) bear p2 p2

#guard
  -- 4a. `g.stillInGame` guards in `playerCanBeTargetedBy`, `playerLeavesGameCore` + `emptyManaPools`,
  --     `finishProliferate` + `finishProliferateLoop`, and `canPayLife`:
  let gP1WithMana :=
    (gBase.addMana p1 (.colored .green) 1).addPlayerCounters p1 .poison 1
  let preLeaveEvents := gP1WithMana.events.size
  let gP1Departed := gP1WithMana.concede p1
  let emptiedOnLeave :=
    (gP1Departed.events.extract preLeaveEvents gP1Departed.events.size).any fun e =>
      match e.change with
      | .rules (.player (.manaEmptied pid _)) => pid == p1
      | _ => false
  let preStepEmptyIdx := gP1Departed.events.size
  let gAfterEmptyPools := gP1Departed.emptyManaPools
  let noRepeatDepartedEmpty :=
    !(gAfterEmptyPools.events.extract preStepEmptyIdx gAfterEmptyPools.events.size).any fun e =>
      match e.change with
      | .rules (.player (.manaEmptied pid _)) => pid == p1
      | _ => false
  let gProlifPrompt :=
    (gP1Departed.change (.pushContinuationFrame {})).change (.pending (.chooseProliferate p0 1))
  let prolifRejectsDeparted :=
    match gProlifPrompt.finishProliferate p0 #[Target.player p1] with
    | .error msg => mentions msg "is no longer in the game (CR 701.34a / 800.4a)"
    | .ok _ => false
  let p1PoisonBefore := (gP1Departed.player p1).poison
  let gProlifLoopSkips :=
    gP1Departed.withBatch (some testCause) fun g =>
      g.finishProliferateLoop p0 #[Target.player p1] #[] #[] false 0 (some testCause)
  let stillInGameChecksOk :=
    gBase.playerCanBeTargetedBy p0 p1 none &&
    !gP1Departed.playerCanBeTargetedBy p0 p1 none &&
    emptiedOnLeave &&
    (gP1Departed.player p1).manaPool.isEmpty &&
    noRepeatDepartedEmpty &&
    prolifRejectsDeparted &&
    (gProlifLoopSkips.player p1).poison == p1PoisonBefore &&
    gBase.canPayLife p1 0 &&
    !gP1Departed.canPayLife p1 0
  mustHold "4a.stillInGameChecksOk" stillInGameChecksOk &&
  mustHold "4.replay"
    (replayOk #[gP1WithMana]) &&
  mustHold "4.replay"
    (replayOk #[gP1Departed]) &&
  mustHold "4.replay"
    (replayOk #[gAfterEmptyPools]) &&
  mustHold "4.replay"
    (replayOk #[gProlifLoopSkips])

#guard
  -- 4b. Layer 1 `g.name` / `pr.originalSnapshot.name` queries in `ResolutionHelpers`,
  --     `CastExtras`, `StateBasedActions`, and `ResolutionChoices`:
  let sphinxCopyDef : CardDef := { bear with name := "Sphinx's Approach" }
  let cloneCardDef : CardDef := { bear with name := "Cloned Illusion" }
  let gGy0 := insertObject gBase bear p0 (.graveyard p0)
  let gyId := (gGy0.player p0).graveyard.back!
  let gGySphinx := gGy0.createEffect (ContinuousEffectSpec.copy gyId sphinxCopyDef) (cause := some testCause)
  let p0BearId := (gBase.permanentsOf p0)[0]!.id
  let gSrcCopied := gBase.createEffect (ContinuousEffectSpec.copy p0BearId cloneCardDef) (cause := some testCause)
  let gHand0 := insertObject gBase bear p2 (.hand p2)
  let p2HandId := (gHand0.player p2).hand.back!
  let gHandCopied := gHand0.createEffect (ContinuousEffectSpec.copy p2HandId cloneCardDef) (cause := some testCause)
  let gDiscRevealed := gHandCopied.beginRevealDiscard p0 p2 false
  let p0TopLibId := (gBase.player p0).library.back!
  let gLibCopied := gBase.createEffect (ContinuousEffectSpec.copy p0TopLibId cloneCardDef) (cause := some testCause)
  let gMilled := gLibCopied.mill p0 1 (cause := some testCause)
  let gExile0 := insertObject gBase bear p0 .exile
  let exId := (gExile0.objects.filter (fun o => o.owner == p0 && o.zone == .exile))[0]!.id
  let gExCopied := gExile0.createEffect (ContinuousEffectSpec.copy exId cloneCardDef) (cause := some testCause)
  let gMovedToHand :=
    gExCopied.withBatch (some testCause) fun g =>
      g.movePublicCardsToHandLoop p0 #[exId] 1 true (some testCause)
  -- Token outside battlefield (`CR 704.5d`) logs its Layer 1 copy name before `ceaseToExist`:
  let (gTok0, tok) := gBase.createOneToken p0 { bear with name := "Printed Cub", isToken := true } (cause := some testCause)
  let gTokCopied := gTok0.createEffect (ContinuousEffectSpec.copy tok.id cloneCardDef) (cause := some testCause)
  let (gTokGy, tokGyId) := gTokCopied.move tok.id (.graveyard p0) none (cause := some testCause)
  let gTokGyCopied := gTokGy.createEffect (ContinuousEffectSpec.copy tokGyId cloneCardDef) (cause := some testCause)
  let gAfterSba := gTokGyCopied.checkSBA
  -- `ResolutionChoices` `.zemoBoastExile`: when `sourceId` left the battlefield before choosing exiled cards,
  -- `pr.originalSnapshot.name` supplies the Layer 1 name (`"Cloned Zemo"`) to the activated ability log!
  let blackCardDef : CardDef := {
    bear with
    name := "Black Fuel"
    manaCost := { symbols := Array.replicate 15 (.colored .black) }
  }
  let gZemo00 :=
    insertObject (addPermanent gBase bear p2 p1) blackCardDef p0 (.graveyard p0)
  let zemoSrc := (gZemo00.permanentsOf p1).back!
  let blackGyId := (gZemo00.player p0).graveyard.back!
  let cloneZemoDef : CardDef := { bear with name := "Cloned Zemo" }
  let gZemo0 :=
    (gZemo00.createEffect
      (.layered (.objects #[zemoSrc.id]) (.control p0) (.whileInZone blackGyId (.graveyard p0)))
      (cause := some testCause)).concede p1
  let gZemoCopied := gZemo0.createEffect (ContinuousEffectSpec.copy zemoSrc.id cloneZemoDef) (cause := some testCause)
  let zemoObj := gZemoCopied.object! zemoSrc.id
  let zemoSnap := gZemoCopied.snapshot zemoObj
  let (gZemoStack, abObj) := gZemoCopied.putStackAbility zemoObj p0
    (abilityEffect := some ActivatedAbility.zemoBoastAbility.effect)
  let abId := abObj.id
  let zemoProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := abId
    original := zemoObj
    originalSnapshot := zemoSnap
    kind := .activatedAbility
    sourceId := some zemoSrc.id
    activation := some ActivatedAbility.zemoBoastAbility
  }
  let gZemoPrompt :=
    (gZemoStack.change (.pushContinuationFrame {})).changes #[
      .pushProposalScope p0 .activatedAbility,
      .proposedSpell (some zemoProp),
      .pending (.resolutionChoice p0 (.payProposalCost zemoSrc.id (.zemoBoastExile abId))) ]
  let gZemoActivated := mustApply33i4 gZemoPrompt p0 (.choosePermanents #[blackGyId])
  let layeredNameReadsOk :=
    gGy0.graveyardCardsNamed p0 "Sphinx's Approach" == #[] &&
    gGySphinx.graveyardCardsNamed p0 "Sphinx's Approach" == #[gyId] &&
    gSrcCopied.effectSourceName (some p0BearId) == "Cloned Illusion" &&
    gDiscRevealed.log.any (fun s => mentions s "Cloned Illusion") &&
    gMilled.log.any (·.endsWith "mills Cloned Illusion") &&
    gMovedToHand.log.any (·.endsWith "puts Cloned Illusion into their hand") &&
    gAfterSba.log.any (· == "Cloned Illusion ceases to exist (token left the battlefield)") &&
    gZemoActivated.log.any (fun s => mentions s "Cloned Zemo")
  mustHold "4b.layeredNameReadsOk" layeredNameReadsOk &&
  mustHold "4.replay"
    (replayOk #[gGySphinx]) &&
  mustHold "4.replay"
    (replayOk #[gSrcCopied]) &&
  mustHold "4.replay"
    (replayOk #[gDiscRevealed]) &&
  mustHold "4.replay"
    (replayOk #[gMilled]) &&
  mustHold "4.replay"
    (replayOk #[gMovedToHand]) &&
  mustHold "4.replay"
    (replayOk #[gAfterSba]) &&
  mustHold "4.replay"
    (replayOk #[gZemoActivated])

end Part6G22


end Phase33Item4EventAlignment

/-! ### Phase 34 Item 1: `reverseToProposalCheckpointCore?` non-proposal modal trigger preservation, `finishResolutionChoice` / `finishAndGrantPriority` / `afterWardResolved` proposal reversal & `TaskFrame.interp` ordering -/
section Phase34Item1EventAlignment

namespace Part6G23

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def gBase :=
  addPermanent
    (addPermanent
      (addPermanent (insertObject g3 bear p0 (.hand p0)) bear p0 p0)
      hero p1 p1)
    bear p2 p2

private def p0Bear := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!

private def handBoltId := (gBase.player p0).hand.back!

-- 1a. `Core.reverseToProposalCheckpointCore?` preserves:
--     - non-proposal modal trigger `.abilityEffect` and `TriggerQueueEvent.modeChosen` on stack, and
--     - non-proposal modal trigger `.noLegalMode` stack removal (`ZoneEvent.moved _ .stack .command`).
private def simpleTrigAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) (Effect.gainLife 1)

private def gCp0 := gBase.change (.pushProposalScope p0 (.spell true))

private def _sharedTuple22 := gCp0.move handBoltId .stack (some p0) (cause := some testCause)
private def gCp1 := _sharedTuple22.1
private def stackBoltId := _sharedTuple22.2

private def boltProp : ProposedSpell := {
  caster := p0
  cost := ManaCost.ofColor .red
  spellId := stackBoltId
  original := gBase.object! handBoltId
  originalSnapshot := gBase.snapshot (gBase.object! handBoltId)
}

private def gWithProp :=
  gCp1.changes #[
    .pushStack { objectId := stackBoltId, controller := p0, targets := #[] },
    .proposedSpell (some boltProp),
    .pending (.activateManaAbilities p0) ]

-- 1b. `finishResolutionChoice` and `finishAndGrantPriority`:
-- (i) Game-over (`g.over`) with an orphaned `proposedSpell` reverses the proposal to hand BEFORE
--     `completeActiveResolutions.clearTransientPromptsOnGameOver`:
private def _sharedTuple25 := gWithProp.move stackBoltId (.graveyard p0) none (cause := some testCause)
private def gVanishedProp0 := _sharedTuple25.1

private def gVanishedProp := (gVanishedProp0.change (.removeStackEntry stackBoltId)).change (.pending .none)

private def gOverWithProp :=
  gVanishedProp.record (GameEvent.gameEnded gVanishedProp.turnNumber (.won p0))

#guard
  let gWithTrigs0 :=
    (gBase.putTriggeredAbilityOnStack p0 p0Bear simpleTrigAb "triggers" (eventCause := some testCause)).putTriggeredAbilityOnStack
      p0 p0Bear simpleTrigAb "triggers" (eventCause := some testCause)
  let modalTrigId := gWithTrigs0.stack[0]!.objectId
  let noLegalTrigId := gWithTrigs0.stack[1]!.objectId
  let gModalCp0 := gWithTrigs0.change (.pushProposalScope p0 (.spell true))
  let (gModalCp1, modalStackBoltId) := gModalCp0.move handBoltId .stack (some p0) (cause := some testCause)
  let modalBoltProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.ofColor .red
    spellId := modalStackBoltId
    original := gBase.object! handBoltId
    originalSnapshot := gBase.snapshot (gBase.object! handBoltId)
  }
  let gModalWithProp :=
    gModalCp1.changes #[
      .pushStack { objectId := modalStackBoltId, controller := p0, targets := #[] },
      .proposedSpell (some modalBoltProp),
      .pending (.activateManaAbilities p0) ]
  -- Install `.abilityEffect (some (Effect.gainLife 2))` and record `triggerModeChosen` on `modalTrigId`,
  -- and remove `noLegalTrigId` with `.gameRule .noLegalMode` after the checkpoint:
  let gWithModalTrig :=
    (gModalWithProp.changeObject modalTrigId (.abilityEffect (some (Effect.gainLife 2)))).record
      (GameEvent.triggerModeChosen gModalWithProp.turnNumber p0Bear.id 1 (lifetime := true)
        (cause := some (.gameRule .triggeredAbility)))
  let gWithBothModalTrigs :=
    gWithModalTrig.ceaseToExist noLegalTrigId (cause := some (.gameRule .noLegalMode))
  -- Reverse the spell proposal:
  let gReversedModal := gWithBothModalTrigs.reverseProposedSpell (resumeContinuation := false)
  let hasModeChosenEvent :=
    gReversedModal.events.any fun e =>
      match e.change with
      | .rules (.triggerQueue (.modeChosen src m lt)) => src == p0Bear.id && m == 1 && lt
      | _ => false
  let checkpointPreservationOk :=
    mustHold "1a.propNone" gReversedModal.proposedSpell.isNone &&
    mustHold "1a.handBolt" ((gReversedModal.player p0).hand.contains handBoltId) &&
    mustHold "1a.modalOnStack" (gReversedModal.stack.any (·.objectId == modalTrigId)) &&
    mustHold "1a.modalAbEff" ((gReversedModal.object! modalTrigId).abilityEffect == some (Effect.gainLife 2)) &&
    mustHold "1a.modeChosenEv" hasModeChosenEvent &&
    mustHold "1a.noLegalRemoved" (!gReversedModal.stack.any (·.objectId == noLegalTrigId)) &&
    mustHold "1a.noLegalGone" (gReversedModal.findObject? noLegalTrigId).isNone
  mustHold "1a.checkpointPreservationOk" checkpointPreservationOk &&
  mustHold "1.replay"
    (replayOk #[gWithBothModalTrigs]) &&
  mustHold "1.replay"
    (replayOk #[gReversedModal])

#guard
  let gFinishFraOver := gOverWithProp.finishResolutionChoice
  let gFinishGrantOver := gOverWithProp.finishAndGrantPriority p0
  -- (ii) `triggerNeedingTargets` is prompted before `waitingTriggers`:
  let targTrigAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.gainLife .you) {
      targets := .creature
      body := Instruction.tap (.target 0)
    }
  let gUnannouncedTrig :=
    (gBase.putTriggeredAbilityOnStack p0 p0Bear targTrigAb "triggers" (eventCause := some testCause)).changes #[
      .waitingTriggers #[{ controller := p0, source := p0Bear, ability := simpleTrigAb },
                         { controller := p0, source := p0Bear, ability := simpleTrigAb }],
      .pushContinuationFrame {},
      .pending .none ]
  let gFraPromptsTarg := gUnannouncedTrig.finishResolutionChoice
  let gGrantPromptsTarg := gUnannouncedTrig.finishAndGrantPriority p0
  -- (iii) Vanished `proposedSpell` (`spellId` no longer on `.stack`) is reversed by both
  --       `finishResolutionChoice` and `finishAndGrantPriority` (and live `proposedSpell` in
  --       `finishAndGrantPriority` pops empty top continuation frames without granting idle priority):
  let gFraRevVanished := gVanishedProp.finishResolutionChoice
  let gGrantRevVanished := gVanishedProp.finishAndGrantPriority p0
  let gLivePropGrant :=
    ((gWithProp.change (.pushContinuationFrame {})).change (.pending .none)).finishAndGrantPriority p0
  let finishFraAndGrantOk :=
    gFinishFraOver.over && gFinishFraOver.proposedSpell.isNone &&
    (gFinishFraOver.player p0).hand.contains handBoltId &&
    gFinishGrantOver.over && gFinishGrantOver.proposedSpell.isNone &&
    (gFinishGrantOver.player p0).hand.contains handBoltId &&
    gFraPromptsTarg.pending == .chooseTargets p0 &&
    gFraPromptsTarg.continuations.isEmpty &&
    gGrantPromptsTarg.pending == .chooseTargets p0 &&
    gGrantPromptsTarg.continuations.isEmpty &&
    gFraRevVanished.proposedSpell.isNone &&
    (gFraRevVanished.player p0).hand.contains handBoltId &&
    gGrantRevVanished.proposedSpell.isNone &&
    (gGrantRevVanished.player p0).hand.contains handBoltId &&
    gLivePropGrant.proposedSpell.isSome &&
    gLivePropGrant.continuations.isEmpty &&
    gLivePropGrant.pending == .none
  mustHold "1b.finishFraAndGrantOk" finishFraAndGrantOk &&
  mustHold "1.replay"
    (replayOk #[gFinishFraOver]) &&
  mustHold "1.replay"
    (replayOk #[gFinishGrantOver]) &&
  mustHold "1.replay"
    (replayOk #[gFraPromptsTarg]) &&
  mustHold "1.replay"
    (replayOk #[gGrantPromptsTarg]) &&
  mustHold "1.replay"
    (replayOk #[gFraRevVanished]) &&
  mustHold "1.replay"
    (replayOk #[gGrantRevVanished]) &&
  mustHold "1.replay"
    (replayOk #[gLivePropGrant])

#guard
  let p1Hero := (gBase.permanentsOf p1).find? (·.name == hero.name) |>.get!
  -- 1c. `Casting.afterWardResolved`:
  --     - Game-over (`g.over`) reverses orphaned `proposedSpell` before `completeActiveResolutions`;
  --     - Live `proposedSpell` returns without granting idle priority;
  --     - Vanished `proposedSpell` reverses via `reverseProposedSpell`;
  --     - `TaskFrame.interp` (`.branchOnChoice` and queued instruction) resumes and drains
  --       before popping the continuation frame.
  let gWardOver := gOverWithProp.afterWardResolved
  let gWardLiveProp :=
    ((gWithProp.change (.pushContinuationFrame {})).change (.pending .none)).afterWardResolved
  let gWardVanishedProp := gVanishedProp.afterWardResolved
  let interpCtx34 : InterpCtx := { controller := p0, sourceId := some p0Bear.id }
  let gWardMayResume :=
    (gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := interpCtx34
        queue := #[]
        stack := #[.onBoolChoice (Instruction.gainLifeFixed 4) .noop (answer? := some true)]
      }),
      .pending .none ]).afterWardResolved
  let gWardTrigSeqResume :=
    (gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := interpCtx34
        queue := #[Instruction.gainLifeFixed 4]
        stack := #[]
      }),
      .pending .none ]).afterWardResolved
  let afterWardOk :=
    gWardOver.over && gWardOver.proposedSpell.isNone &&
    (gWardOver.player p0).hand.contains handBoltId &&
    gWardLiveProp.proposedSpell.isSome &&
    gWardLiveProp.continuations.isEmpty &&
    gWardLiveProp.pending == .none &&
    gWardVanishedProp.proposedSpell.isNone &&
    (gWardVanishedProp.player p0).hand.contains handBoltId &&
    (gWardMayResume.player p0).life == (gBase.player p0).life + 4 &&
    gWardMayResume.topInterp?.isNone &&
    gWardMayResume.continuations.isEmpty &&
    (gWardTrigSeqResume.player p0).life == (gBase.player p0).life + 4 &&
    gWardTrigSeqResume.continuations.isEmpty &&
    (gBase.object! p1Hero.id).zone == .battlefield
  mustHold "1c.afterWardOk" afterWardOk &&
  mustHold "1.replay"
    (replayOk #[gWardOver]) &&
  mustHold "1.replay"
    (replayOk #[gWardLiveProp]) &&
  mustHold "1.replay"
    (replayOk #[gWardVanishedProp]) &&
  mustHold "1.replay"
    (replayOk #[gWardMayResume]) &&
  mustHold "1.replay"
    (replayOk #[gWardTrigSeqResume])

end Part6G23


end Phase34Item1EventAlignment

/-! ### Phase 34 Item 2: `proposalCostPromptStillPayable`, `.restorePending` departed-seat ordering, and `.resume*AfterLeave` game-over / vanished-proposal guards -/
section Phase34Item2EventAlignment

namespace Part6G24

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def gBase :=
  addPermanent
    (addPermanent (insertObject g3 bear p0 (.hand p0)) bear p0 p0)
    bear p1 p1

private def handBoltId := (gBase.player p0).hand.back!

-- 2a. `proposalCostPromptStillPayable`:
--     Requires `!g.over && g.stillInGame caster` and a matching `g.proposedSpell` whose `spellId`
--     is still on `.stack` (or on `.battlefield` for `.turnFaceUp`).
private def gCp0 := gBase.change (.pushProposalScope p0 (.spell true))

private def _sharedTuple8 := gCp0.move handBoltId .stack (some p0) (cause := some testCause)
private def gCp1 := _sharedTuple8.1
private def stackBoltId := _sharedTuple8.2

private def boltProp : ProposedSpell := {
  caster := p0
  cost := ManaCost.ofColor .red
  spellId := stackBoltId
  original := gBase.object! handBoltId
  originalSnapshot := gBase.snapshot (gBase.object! handBoltId)
}

private def gLiveProp :=
  gCp1.changes #[
    .pushStack { objectId := stackBoltId, controller := p0, targets := #[] },
    .proposedSpell (some boltProp) ]

private def _sharedTuple12 := gLiveProp.move stackBoltId (.graveyard p0) none (cause := some testCause)
private def gVanished0 := _sharedTuple12.1

private def gVanishedProp := gVanished0.change (.removeStackEntry stackBoltId)

private def discP0Prompt : Pending := .resolutionChoice p0 (.payProposalCost stackBoltId .discardCard)

#guard
  let p0Bear := (gBase.permanentsOf p0)[0]!
  let gOverLiveProp := gLiveProp.record (GameEvent.gameEnded gLiveProp.turnNumber (.won p0))
  let gTurnFaceUpProp :=
    gBase.change (.proposedSpell (some {
      caster := p0
      cost := ManaCost.empty
      spellId := p0Bear.id
      original := p0Bear
      originalSnapshot := gBase.snapshot p0Bear
      kind := .turnFaceUp
    }))
  let (gTurnFaceUpGone0, _) := gTurnFaceUpProp.move p0Bear.id (.graveyard p0) none (cause := some testCause)
  let discP1Prompt : Pending := .resolutionChoice p1 (.payProposalCost stackBoltId .discardCard)
  let discTurnFaceUpPrompt : Pending := .resolutionChoice p0 (.payProposalCost p0Bear.id .discardCard)
  let gRestoreVanishedCost :=
    gVanishedProp.stepWorkStep (.restorePending discP0Prompt none #[])
  let proposalCostPayableOk :=
    gLiveProp.proposalCostPromptStillPayable p0 discP0Prompt &&
    !gLiveProp.proposalCostPromptStillPayable p1 discP1Prompt &&
    !gBase.proposalCostPromptStillPayable p0 discP0Prompt &&
    !gOverLiveProp.proposalCostPromptStillPayable p0 discP0Prompt &&
    !gVanishedProp.proposalCostPromptStillPayable p0 discP0Prompt &&
    gTurnFaceUpProp.proposalCostPromptStillPayable p0 discTurnFaceUpPrompt &&
    !gTurnFaceUpGone0.proposalCostPromptStillPayable p0 discTurnFaceUpPrompt &&
    gRestoreVanishedCost.proposedSpell.isNone &&
    (gRestoreVanishedCost.player p0).hand.contains handBoltId
  -- 2b. `stepWorkStep` `.restorePending` departed-seat ordering:
  --     When `saved` has `promptSeat? == some p1` and `!g.stillInGame p1`, `effectiveDeparted`
  --     prepends `p1` (`#[p1] ++ departed.filter (· != p1)`) even when `departed` was `#[p2]`!
  let gLeftP1 := gBase.playerLeavesGame p1
  let depP1CostPrompt : Pending := .resolutionChoice p1 (.chooseObjects {
    prompt := "may discard a card"
    policy := .costPick .discardACard none true
    action := .payPickThen .discardACard (Instruction.drawFixed 1) none
  })
  let gRestoreDepartedSeat :=
    ((gLeftP1.change (.pushContinuationFrame {})).change (.pending .none)).stepWorkStep
      (.restorePending depP1CostPrompt none #[p2])
  let departedSeatOrderOk :=
    gRestoreDepartedSeat.pending == .none &&
    gRestoreDepartedSeat.continuations.isEmpty &&
    gRestoreDepartedSeat.log.any (·.endsWith "declines (CR 800.4f)")
  mustHold "2a.proposalCostPayableOk" proposalCostPayableOk &&
  mustHold "2.replay"
    (replayOk #[gLiveProp]) &&
  mustHold "2.replay"
    (replayOk #[gOverLiveProp]) &&
  mustHold "2.replay"
    (replayOk #[gVanishedProp]) &&
  mustHold "2.replay"
    (replayOk #[gRestoreVanishedCost]) &&
  mustHold "2b.departedSeatOrderOk" departedSeatOrderOk &&
  mustHold "2.replay"
    (replayOk #[gRestoreDepartedSeat])

#guard
  let gOverProp := gVanishedProp.record (GameEvent.gameEnded gVanishedProp.turnNumber (.won p0))
  -- 2c. `stepPostStep` (`.resumeChooseModeAfterLeave`, `.resumeChooseTargetsAfterLeave`,
  --     `.resumeTriggerModesAfterLeave`, and `.resumeProposalCostAfterLeave`):
  --     - Game-over (`g.over`) reverses any orphaned `proposedSpell` before `completeActiveResolutions`;
  --     - Departed `p1` tears down cleanly without re-opening `.resolutionChoice` or emitting
  --       post-departure announcements or stack removals;
  --     - Living `p0` with vanished `proposedSpell` reverses in `.resumeChooseModeAfterLeave`,
  --       `.resumeChooseTargetsAfterLeave`, and `.resumeProposalCostAfterLeave`.
  let gOverModePost := gOverProp.stepPostStep (.resumeChooseModeAfterLeave p0)
  let gOverTargPost := gOverProp.stepPostStep (.resumeChooseTargetsAfterLeave p0)
  let gOverTrigModePost := (gOverProp.stepPostStep (.resumeTriggerModesAfterLeave p0 stackBoltId 1 1 #[])).runUntilIdleOrPrompt 0
  let gOverUpToModePost := (gOverProp.stepPostStep (.resumeTriggerModesAfterLeave p0 stackBoltId 0 1 #[])).runUntilIdleOrPrompt 0
  let gOverCostPost := gOverProp.stepPostStep (.resumeProposalCostAfterLeave p0 discP0Prompt)
  let simpleTrigAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) (Effect.gainLife 1)
  let gP1TrigStack :=
    gBase.putTriggeredAbilityOnStack p1 (gBase.permanentsOf p1)[0]! simpleTrigAb "triggers" (eventCause := some testCause)
  let p1TrigId := gP1TrigStack.stack.back!.objectId
  let gP1TrigLeft :=
    (gP1TrigStack.record (GameEvent.playerLeftGame gP1TrigStack.turnNumber p1)).changes #[
      .pushContinuationFrame {},
      .pending .none ]
  let gP1TrigFinished := gP1TrigLeft.finishResolutionChoice
  let gDepartedTrigModes :=
    (gP1TrigLeft.stepPostStep (.resumeTriggerModesAfterLeave p1 p1TrigId 1 1 #[])).runUntilIdleOrPrompt 0
  let gDepartedUpToModes :=
    (gP1TrigLeft.stepPostStep (.resumeTriggerModesAfterLeave p1 p1TrigId 0 1 #[])).runUntilIdleOrPrompt 0
  let gVanishedModePost := gVanishedProp.stepPostStep (.resumeChooseModeAfterLeave p0)
  let gVanishedTargPost := gVanishedProp.stepPostStep (.resumeChooseTargetsAfterLeave p0)
  let gVanishedCostPost := gVanishedProp.stepPostStep (.resumeProposalCostAfterLeave p0 discP0Prompt)
  let resumePostStepsOk :=
    mustHold "2c.overPostSteps"
      ((#[gOverModePost, gOverTargPost, gOverTrigModePost, gOverUpToModePost, gOverCostPost]).all
        (fun g => g.over && g.proposedSpell.isNone && (g.player p0).hand.contains handBoltId)) &&
    mustHold "2c.departedTrigModes"
      ((#[gDepartedTrigModes, gDepartedUpToModes]).all
        (fun g =>
          g.pending == .none && g.continuations.isEmpty && g.tasks.isEmpty &&
          g.stack == gP1TrigFinished.stack &&
          g.priority == gP1TrigFinished.priority &&
          !(g.events.extract gP1TrigLeft.events.size g.events.size).any (fun e =>
            match e.change with | .rules _ => true | _ => false))) &&
    mustHold "2c.vanishedPostSteps"
      ((#[gVanishedModePost, gVanishedTargPost, gVanishedCostPost]).all
        (fun g => g.proposedSpell.isNone && (g.player p0).hand.contains handBoltId))
  mustHold "2c.resumePostStepsOk" resumePostStepsOk &&
  mustHold "2.replay"
    (replayOk #[gOverProp]) &&
  mustHold "2.replay"
    (replayOk #[gOverModePost]) &&
  mustHold "2.replay"
    (replayOk #[gOverTargPost]) &&
  mustHold "2.replay"
    (replayOk #[gOverTrigModePost]) &&
  mustHold "2.replay"
    (replayOk #[gOverUpToModePost]) &&
  mustHold "2.replay"
    (replayOk #[gOverCostPost]) &&
  mustHold "2.replay"
    (replayOk #[gDepartedTrigModes]) &&
  mustHold "2.replay"
    (replayOk #[gDepartedUpToModes]) &&
  mustHold "2.replay"
    (replayOk #[gVanishedModePost]) &&
  mustHold "2.replay"
    (replayOk #[gVanishedTargPost]) &&
  mustHold "2.replay"
    (replayOk #[gVanishedCostPost])

end Part6G24


end Phase34Item2EventAlignment

end Mtg.Engine.EventTests.Shard2
