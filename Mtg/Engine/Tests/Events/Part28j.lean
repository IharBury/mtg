import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 17 Regressions: interactive `.addMana` (*Lotus Cobra*, *Qo'noS Quartermaster*,
*Culber and Stamets, Star-Crossed*, multi-player with restriction/riders/`damageYou`),
multi-player `.reveal` (*Alexander, Ship's Fool*, *Ambassador K'Ehleyr*, interactive `count?`),
multi-player `.shuffle` without clobbering, *Captain Kathryn Janeway* LKI/empty-target/pause-safe
multi-creature `.explore`, interactive *Mabel, Bitter Recluse* & *Dathon, His Heart Open*,
`choice?` on non-`.put` counter ops and `sbaPaused` `.double`, *H.M.S. Bounty, Unlikely Timeship*
extra-turn power-up legality vs. forbidden extra turns, interactive `.optional [.behold _]`,
`!cantSacrificeObject` in `.collectPlayersChoice` + cause-preserving inlined sacrifice-each-beast,
cancelled `.chooseBranch` / `.afterChoosePileSplitter` never executing branch 0,
`canDefaultCastCard` / `defaultChoiceAction` / `answerChooseObjects` / `Leaving` parity,
`.putFromHand` pause parity, `resumeTriggerModesAfterLeave` `facedDilemma`, and `replayOk` -/
section Phase17Regressions

-- Block 1: Defect #21 — interactive player/counter/behold/explore/extra-turn/sacrifice-each ops.
namespace Part28cG3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 17 regression guard failed: {label}"

private def g0 : Game := emptyHand (emptyHand miniAfterDraw p0) p1

private def g3 : Game := emptyHand (g0.change (.addPlayer { id := p2, name := "Liliana" })) p2

private def crBear : CardDef := creature "P17 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

private def crOgre : CardDef := creature "P17 Ogre" (ManaCost.ofGeneric 5) #[.ogre] 5 5

private def crElf : CardDef := creature "P17 Elf" (ManaCost.ofGeneric 1) #[.elf] 1 1

private def crDragon : CardDef := creature "P17 Dragon" (ManaCost.ofGeneric 4) #[.dragon] 4 4

private def crWhale : CardDef := creature "P17 Whale" (ManaCost.ofGeneric 4) #[CardSubtype.ofOracleD "Whale"] 4 4

private def enchDef : CardDef := { name := "P17 Ench", manaCost := ManaCost.ofGeneric 2, types := #[.enchantment] }

-- 1. Interactive `.addMana` color prompts:
-- (a) Live *Lotus Cobra*: Landfall prompts for color; choosing Blue (1) adds {U}, Red (3) adds {R}.
private def gCobra0 := addPermanent g0 lotusCobra p0 p0

private def cobraId := (gCobra0.permanentsOf p0).find? (·.name == lotusCobra.name) |>.get!.id

private def gCobraP := gCobra0.applyTriggeredAbility p0 lotusCobra.triggeredAbilities[0]! (some cobraId)

private def gCobraBlue := mustApply gCobraP p0 (.chooseMode 1)

private def gCobraRed := mustApply gCobraP p0 (.chooseMode 3)

-- (b) Live *Qo'noS Quartermaster*: attack trigger prompts for color and preserves `dontLoseUntilEot` across `emptyManaPools`.
private def gQon0 := addPermanent g0 qonosQuartermaster p0 p0

private def qonId := (gQon0.permanentsOf p0).find? (·.name == qonosQuartermaster.name) |>.get!.id

private def gQonP := gQon0.applyTriggeredAbility p0 qonosQuartermaster.triggeredAbilities[0]! (some qonId)

private def gQonGreen := mustApply gQonP p0 (.chooseMode 4)

private def gQonAfterStep := gQonGreen.emptyManaPools

-- (c) Live *Culber and Stamets, Star-Crossed*: mode 1 ("Add two mana of any one color") prompts and adds {B}{B}.
private def gCul0 := addPermanent g0 culberAndStametsStarCrossed p0 p0

private def culObj := (gCul0.permanentsOf p0).find? (·.name == culberAndStametsStarCrossed.name) |>.get!

private def gCulStack := gCul0.putTriggeredAbilityOnStack p0 culObj culberAndStametsStarCrossed.triggeredAbilities[0]! "enters"

private def gCulMode1 := mustApply gCulStack p0 (.chooseMode 1)

private def gCulPrompt := gCulMode1.resolveTop

private def gCulBlack := mustApply gCulPrompt p0 (.chooseMode 2)

-- (d) Multi-player `.addMana` with restriction, riders, and `damageYou`: prompts p0 then p1.
private def multiManaEff : Effect := {
  body := .player (.addMana (.matching .anyPlayer .any) {
    spec := .oneOf .anyColor (.const 1)
    restriction := some .artifactSpell
    damageYou := 1
  })
}

private def gMmP0 := g0.applyEffect p0 multiManaEff #[]

private def gMmP1 := mustApply gMmP0 p0 (.chooseMode 0) -- p0 picks white

private def gMmDone := mustApply gMmP1 p1 (.chooseMode 3) -- p1 picks red

-- 2. Multi-player `.reveal`:
-- (a) Live *Alexander, Ship's Fool*: 3 players reveal top card (MV 1, MV 5, MV 2), draw, and deal 5 damage to a random opponent.
private def gAlex0 :=
  insertObject
    (insertObject
      (insertObject (addPermanent g3 alexanderShipsFool p0 p0) crElf p0 (.library p0))
      crOgre p1 (.library p1))
    crBear p2 (.library p2)

private def alexId := (gAlex0.permanentsOf p0).find? (·.name == alexanderShipsFool.name) |>.get!.id

private def gAlexP := gAlex0.applyAbilityEffect p0 alexanderShipsFool.activatedAbilities[0]!.effect #[] (some alexId)

private def gAlexDone :=
  match gAlexP.pending with
  | .resolveRandom (.chooseIndex _) =>
    match gAlexP.supplyIndex 0 with
    | .ok g => g
    | .error e => panic! e
  | _ => gAlexP

-- (b) Live *Ambassador K'Ehleyr*: 3 players (2 nonlands, 1 land) -> 3 per-player revealed events + 2 +1/+1 counters.
private def gKeh0 :=
  insertObject
    (insertObject
      (insertObject (addPermanent g3 ambassadorKehleyr p0 p0) crBear p0 (.library p0))
      forest p1 (.library p1))
    crElf p2 (.library p2)

private def kehId := (gKeh0.permanentsOf p0).find? (·.name == ambassadorKehleyr.name) |>.get!.id

private def gKehDone := gKeh0.applyTriggeredAbility p0 ambassadorKehleyr.triggeredAbilities[0]! (some kehId)

-- (c) Interactive multi-player `count?` `.reveal` binds both chosen cards into enclosing `.bind`.
private def gRevInt0 :=
  insertObject (insertObject (insertObject (insertObject g0 crBear p0 (.hand p0)) crElf p0 (.hand p0))
    crOgre p1 (.hand p1)) crDragon p1 (.hand p1)

private def p0H0 := (gRevInt0.player p0).hand[0]!

private def p1H0 := (gRevInt0.player p1).hand[0]!

private def multiRevIntEff : Effect := {
  body := .bind ⟨0⟩
    (.player (.reveal (.matching .anyPlayer .any) (.inZones .yourHand .anyObject) (some (.exact (.const 1)))))
    (.life (.gain .you (.count (.stepObjects ⟨0⟩))))
}

private def gRevIntP0 := gRevInt0.applyEffect p0 multiRevIntEff #[]

private def gRevIntP1 := mustApply gRevIntP0 p0 (.choosePermanents #[p0H0])

private def gRevIntDone := mustApply gRevIntP1 p1 (.choosePermanents #[p1H0])

-- 3. Multi-player `.shuffle` without clobbering under `--norandom`:
private def gShuf0 :=
  insertObject (insertObject (insertObject (insertObject (insertObject (insertObject g3
    crBear p0 (.library p0)) crElf p0 (.library p0))
    crBear p1 (.library p1)) crElf p1 (.library p1))
    crBear p2 (.library p2)) crElf p2 (.library p2)

private def gShufP0 := gShuf0.applyEffect p0 { body := .player (.shuffle (.matching .anyPlayer .any)) } #[]

private def gShufP1 := mustApply gShufP0 p0 (.supplyOrder #[])

private def gShufP2 := mustApply gShufP1 p1 (.supplyOrder #[])

private def gShufDone := mustApply gShufP2 p2 (.supplyOrder #[])

-- 4. *Captain Kathryn Janeway* LKI `.triggerSubject` explore, empty non-self target no-op,
--    and pause-safe multi-creature explore preserving `interpCause`:
private def gJan0 := insertObject (insertObject (addPermanent g0 captainKathrynJaneway p0 p0) crBear p0 (.hand p0)) crOgre p0 (.library p0)

private def bearHandId := (gJan0.player p0).hand.back!

private def _sharedTuple69 := gJan0.putOntoBattlefield bearHandId p0 (cause := some testCause)
private def gJanEnt := _sharedTuple69.1
private def entBearId := _sharedTuple69.2

private def gJanStack := gJanEnt.receivePriority p0

private def gJanDead := gJanStack.destroyPermanent (gJanStack.object! entBearId) (cause := some testCause)

private def gJanRes := gJanDead.resolveTop -- crBear dead, LKI explores -> nonland Ogre offers graveyard choice; Janeway gets 0 counters!

private def gJanDecl := mustApply gJanRes p0 .accept -- put revealed Ogre into graveyard

-- Empty non-self target `.explore (.target 0)` does NOT fall back to `ctx.sourceId`:
private def gExpNoop0 := insertObject (addPermanent g0 crBear p0 p0) crOgre p0 (.library p0)

private def expSrcId := (gExpNoop0.permanentsOf p0)[0]!.id

private def gExpNoop := gExpNoop0.applyAbilityEffect p0 { body := .player (.explore (.target 0)) } #[] (some expSrcId)

-- Pause-safe multi-creature explore preserving `interpCause` (`oneShotEffectId` + `sourceId`):
private def gMultiExp0 :=
  insertObject (insertObject (addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0)
    crOgre p0 (.library p0)) crDragon p0 (.library p0)

private def multiExpSrcId := (gMultiExp0.permanentsOf p0)[0]!.id

private def gMultiExpP1 := gMultiExp0.applyAbilityEffect p0
  { body := .bind ⟨0⟩
      (.player (.explore (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))))
      .noop }
  #[] (some multiExpSrcId)

private def gMultiExpP2 := mustApply gMultiExpP1 p0 .accept

private def gMultiExpDone := mustApply gMultiExpP2 p0 .accept

-- 5. Interactive counter modification:
-- (a) Live *Mabel, Bitter Recluse*: choose count & distinct counter kinds, simultaneous removal,
--     and rejecting under-`lo` `.decline`.
private def gMab0 := addPermanent (addPermanent g0 mabelBitterRecluse p0 p0) crBear p1 p1

private def mabId := (gMab0.permanentsOf p0).find? (·.name == mabelBitterRecluse.name) |>.get!.id

private def mabTgtId := (gMab0.permanentsOf p1).find? (·.name == crBear.name) |>.get!.id

private def gMabCnt := (gMab0.recordPutCounters mabTgtId .plusOnePlusOne 2 (some p0)).recordPutCounters mabTgtId .charge 2 (some p0)

private def gMabP0 := gMabCnt.applyTriggeredAbility p0 mabelBitterRecluse.triggeredAbilities[0]! (some mabId) #[.permanent mabTgtId]

private def gMabP1 := mustApply gMabP0 p0 (.chooseMode 0) -- pick first kind

private def gMabP2 := mustApply gMabP1 p0 (.chooseMode 1) -- pick second kind

private def gMabDone := mustApply gMabP2 p0 .decline -- stop at 2 removed (of up to 3)

-- (b) Live *Dathon, His Heart Open*: multi-kind `.putAnotherOfChosen` prompt.
private def gDat0 := addPermanent (addPermanent g0 dathonHisHeartOpen p0 p0) enchDef p0 p0

private def datId := (gDat0.permanentsOf p0).find? (·.name == dathonHisHeartOpen.name) |>.get!.id

private def datEnchId := (gDat0.permanentsOf p0).find? (·.name == enchDef.name) |>.get!.id

private def gDatCnt := (gDat0.recordPutCounters datEnchId .lore 1 (some p0)).recordPutCounters datEnchId .charge 1 (some p0)

private def gDatP := gDatCnt.applyAbilityEffect p0 dathonHisHeartOpen.activatedAbilities[0]!.effect #[.permanent datEnchId] (some datId)

private def datChargeIdx :=
  match gDatP.pending with
  | .resolutionChoice _ (.chooseOption (.counterModify _ ks (.putAnother _))) =>
    (ks.findIdx? (· == CounterKind.charge)).getD 0
  | _ => 0

private def gDatDone := mustApply gDatP p0 (.chooseMode datChargeIdx)

-- (c) `choice?` on non-`.put` counter op (`.remove`) and `sbaPaused` pause-safety on multi-kind `.double`.
private def gCntCh0 :=
  let g := addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0
  let bId := (g.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let eId := (g.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id
  (g.recordPutCounters bId .plusOnePlusOne 1 (some p0)).recordPutCounters eId .plusOnePlusOne 1 (some p0)

private def cntChElfId := (gCntCh0.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id

private def gCntChP := gCntCh0.applyEffect p0
  { body := .permanent (.modifyCounters (.remove (some .plusOnePlusOne) (.exact (.const 1)))
      (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))
      (choice? := some { count := .exact (.const 1) })) } #[]

private def gCntChDone := mustApply gCntChP p0 (.choosePermanents #[cntChElfId])

-- `sbaPaused` multi-kind `.double`:
private def leyADef : CardDef := { name := "P17 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P17 LeyB", types := #[.enchantment] }

private def gDblBase := addPermanent (addPermanent (addPermanent g0 leyADef p0 p0) leyBDef p0 p0) crBear p0 p0

private def pLeyA := (gDblBase.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id

private def pLeyB := (gDblBase.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id

private def dblId := (gDblBase.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id

private def dblRidA : ReplacementId := { kind := .addNoncombatDamage, object := some pLeyA }

private def dblRidB : ReplacementId := { kind := .multiplyDamage, object := some pLeyB }

private def gDblSetup :=
  (((gDblBase.recordPutCounters dblId .plusOnePlusOne 2 (some p0)).recordPutCounters dblId .charge 3 (some p0)).createEffect
    (.replacement { id := dblRidA, source := some pLeyA, controller := some p0, affectedPlayer := p0,
                    kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
    (.replacement { id := dblRidB, source := some pLeyB, controller := some p0, affectedPlayer := p0,
                    kind := .multiplyDamage none 2 }) (cause := some testCause)

private def gDblPaused :=
  (gDblSetup.change (.pending (.chooseReplacement p0 #[dblRidA, dblRidB]))).applyEffect p0
    { targets := .creature, body := .permanent (.modifyCounters (.double none) (.target 0)) }
    #[.permanent dblId]

private def gDblResumed := mustApply gDblPaused p0 (.chooseReplacement dblRidA)

-- 6. *H.M.S. Bounty, Unlikely Timeship* extra-turn power-up legality vs. forbidden extra turn:
private def gBounty0 :=
  insertObject (addPermanent (addPermanent g0 hmsBountyUnlikelyTimeship p0 p0) crWhale p0 p0)
    crBear p0 (.library p0)

private def bountyId := (gBounty0.permanentsOf p0).find? (·.name == hmsBountyUnlikelyTimeship.name) |>.get!.id

private def gBounty8 := gBounty0.recordPutCounters bountyId .charge 8 (some p0)

private def bountyTrig := (gBounty8.triggeredAbilities (gBounty8.object! bountyId))[1]!

private def gBountyQueued := gBounty8.applyTriggeredAbility p0 bountyTrig (some bountyId)

private def gBountyExtra := gBountyQueued.startNextTurnAndBegin

private def gKangQueued := g0.applyEffect p0
  { body := .turn (.extraTurn .you (some (.player (.forbidAbilityActivation .any .powerUp)))) } #[]

private def gKangExtra := gKangQueued.startNextTurnAndBegin

-- 7. Interactive `.optional [.behold _]`: choose permanent vs reveal hand card vs decline.
private def gBeh0 := insertObject (addPermanent g0 crDragon p0 p0) crDragon p0 (.hand p0)

private def behPermId := (gBeh0.permanentsOf p0).find? (·.name == crDragon.name) |>.get!.id

private def behHandId := (gBeh0.player p0).hand.back!

private def beholdEff : Effect := {
  body := .optional .you (some (CostSpec.ofItem (.behold .dragon)))
    (Instruction.drawFixed 1) (Instruction.gainLifeFixed 3)
}

private def gBehP := gBeh0.applyEffect p0 beholdEff #[]

private def gBehPerm := mustApply gBehP p0 (.choosePermanents #[behPermId])

private def gBehHand := mustApply gBehP p0 (.choosePermanents #[behHandId])

private def gBehDecl := mustApply gBehP p0 .decline

#guard
  let cobraOk :=
    (match gCobraP.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p0 | _ => false) &&
    (gCobraBlue.player p0).manaPool.blue == 1 &&
    (gCobraBlue.player p0).manaPool.total == 1 &&
    (gCobraRed.player p0).manaPool.red == 1 &&
    (gCobraRed.player p0).manaPool.total == 1
  let qonosOk :=
    (match gQonP.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p0 | _ => false) &&
    (gQonGreen.player p0).manaPool.green == 1 &&
    (gQonAfterStep.player p0).manaPool.green == 1
  let culberOk :=
    (match gCulPrompt.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p0 | _ => false) &&
    (gCulBlack.player p0).manaPool.black == 2 &&
    (gCulBlack.player p0).manaPool.total == 2
  let multiManaOk :=
    (match gMmP0.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p0 | _ => false) &&
    (match gMmP1.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p1 | _ => false) &&
    gMmDone.pending == .none &&
    (gMmDone.player p0).manaPool.restrictedEntries == #[(.colored .white, .artifactSpell)] &&
    (gMmDone.player p1).manaPool.restrictedEntries == #[(.colored .red, .artifactSpell)] &&
    (gMmDone.player p0).life == (g0.player p0).life - 1 &&
    (gMmDone.player p1).life == (g0.player p1).life - 1
  mustHold "p17_cobra" cobraOk &&
  mustHold "p17_qonos" qonosOk &&
  mustHold "p17_culber" culberOk &&
  mustHold "p17_multiMana" multiManaOk

#guard
  let alexPreIdx := gAlex0.events.size
  let alexRevPlayers :=
    (gAlexDone.events.extract alexPreIdx gAlexDone.events.size).filterMap fun e =>
      match e.change with | .rules (.player (.revealed p _)) => some p | _ => none
  let alexOk :=
    alexRevPlayers == #[p0, p1, p2] &&
    (gAlexDone.player p0).hand.size == 1 &&
    (gAlexDone.player p1).hand.size == 1 &&
    (gAlexDone.player p2).hand.size == 1 &&
    ((gAlexDone.player p1).life == (gAlex0.player p1).life - 5 ||
     (gAlexDone.player p2).life == (gAlex0.player p2).life - 5)
  let kehPreIdx := gKeh0.events.size
  let kehRevPlayers :=
    (gKehDone.events.extract kehPreIdx gKehDone.events.size).filterMap fun e =>
      match e.change with | .rules (.player (.revealed p _)) => some p | _ => none
  let kehleyrOk :=
    kehRevPlayers == #[p0, p1, p2] &&
    (gKehDone.player p0).hand.size == 1 &&
    (gKehDone.player p1).hand.size == 1 &&
    (gKehDone.player p2).hand.size == 1 &&
    (gKehDone.object! kehId).status.plusOnePlusOne == 2
  let multiRevIntOk :=
    (match gRevIntP0.pending with | .resolutionChoice q (.chooseObjects _) => q == p0 | _ => false) &&
    (match gRevIntP1.pending with | .resolutionChoice q (.chooseObjects _) => q == p1 | _ => false) &&
    gRevIntDone.pending == .none &&
    (gRevIntDone.player p0).life == (gRevInt0.player p0).life + 2
  mustHold "p17_alexander" alexOk &&
  mustHold "p17_kehleyr" kehleyrOk &&
  mustHold "p17_multiRevInt" multiRevIntOk

#guard
  let shufPreIdx := gShuf0.events.size
  let shufPlayers :=
    (gShufDone.events.extract shufPreIdx gShufDone.events.size).filterMap fun e =>
      match e.change with | .rules (.player (.shuffled p _)) => some p | _ => none
  let multiShuffleOk :=
    gShufP0.pending == .resolveRandom (.shuffleLibrary p0) &&
    gShufP1.pending == .resolveRandom (.shuffleLibrary p1) &&
    gShufP2.pending == .resolveRandom (.shuffleLibrary p2) &&
    gShufDone.pending == .none &&
    shufPlayers == #[p0, p1, p2]
  let janId := (gJan0.permanentsOf p0).find? (·.name == captainKathrynJaneway.name) |>.get!.id
  let multiExpPre := gMultiExp0.events.size
  let multiExpRevCauses :=
    (gMultiExpDone.events.extract multiExpPre gMultiExpDone.events.size).filterMap fun e =>
      match e.change with | .rules (.player (.revealed _ _)) => e.cause? | _ => none
  let exploreOk :=
    (match gJanRes.pending with | .resolutionChoice q (.chooseBool _ _ _ _ (.exploreGraveyard _ (some _)) ..) => q == p0 | _ => false) &&
    (gJanDecl.object! janId).status.plusOnePlusOne == 0 &&
    (gJanDecl.player p0).graveyard.any (fun id => (gJanDecl.object! id).name == crOgre.name) &&
    gExpNoop.pending == .none &&
    (gExpNoop.object! expSrcId).status.plusOnePlusOne == 0 &&
    (match gMultiExpP1.pending with | .resolutionChoice q (.chooseBool _ _ _ _ (.exploreGraveyard ..) ..) => q == p0 | _ => false) &&
    (match gMultiExpP2.pending with | .resolutionChoice q (.chooseBool _ _ _ _ (.exploreGraveyard ..) ..) => q == p0 | _ => false) &&
    gMultiExpDone.pending == .none &&
    (gMultiExpDone.permanentsOf p0).all (·.status.plusOnePlusOne == 1) &&
    multiExpRevCauses.size == 2 &&
    multiExpRevCauses[0]! == multiExpRevCauses[1]! &&
    multiExpRevCauses.all (fun c => match c with | .oneShotEffect (some _) (some sid) (some ctrl) => sid == multiExpSrcId && ctrl == p0 | _ => false)
  mustHold "p17_multiShuffle" multiShuffleOk &&
  mustHold "p17_explore" exploreOk

#guard
  let mabTgtObj := gMabDone.object! mabTgtId
  -- Mandatory `lo := 2` rejects `.decline` with fewer than 2 chosen:
  let gMandRem0 := gMabCnt.applyEffect p0
    { targets := .creature
      body := .permanent (.modifyCounters (.remove none (.exact (.const 2))) (.target 0)) }
    #[.permanent mabTgtId]
  let mandDeclineRejected := !(gMandRem0.apply p0 .decline).isOk
  let counterOpsOk :=
    (match gMabP0.pending with | .resolutionChoice q (.chooseOption (.counterModify _ _ (.removeCounters 0 3 #[] _))) => q == p0 | _ => false) &&
    mabTgtObj.status.plusOnePlusOne == 1 &&
    mabTgtObj.status.charge == 1 &&
    mandDeclineRejected &&
    (match gDatP.pending with | .resolutionChoice q (.chooseOption (.counterModify _ _ (.putAnother _))) => q == p0 | _ => false) &&
    (gDatDone.object! datEnchId).status.charge == 2 &&
    (gDatDone.object! datEnchId).status.lore == 1 &&
    (match gCntChP.pending with | .resolutionChoice q (.chooseObjects _) => q == p0 | _ => false) &&
    (gCntChDone.object! cntChElfId).status.plusOnePlusOne == 0 &&
    gDblPaused.pending == .chooseReplacement p0 #[dblRidA, dblRidB] &&
    (gDblResumed.object! dblId).status.plusOnePlusOne == 4 &&
    (gDblResumed.object! dblId).status.charge == 6
  mustHold "p17_counterOps" counterOpsOk

#guard
  let extraTurnPowerUpOk :=
    gBountyExtra.activePlayer == p0 &&
    !gBountyExtra.powerUpsForbidden &&
    gKangExtra.activePlayer == p0 &&
    gKangExtra.powerUpsForbidden
  let behPreIdx := gBehP.events.size
  let behPermRevealed :=
    (gBehPerm.events.extract behPreIdx gBehPerm.events.size).any fun e =>
      match e.change with | .rules (.player (.revealed ..)) => true | _ => false
  let behHandRevealed :=
    (gBehHand.events.extract behPreIdx gBehHand.events.size).any fun e =>
      match e.change with | .rules (.player (.revealed p ids)) => p == p0 && ids == #[behHandId] | _ => false
  let beholdOk :=
    (match gBehP.pending with | .resolutionChoice q (.chooseObjects spec) => q == p0 && spec.candidates == #[behPermId, behHandId] | _ => false) &&
    (gBehPerm.beheldQualities p0).contains .dragon &&
    !behPermRevealed &&
    (gBehPerm.player p0).hand.size == (gBeh0.player p0).hand.size + 1 &&
    (gBehHand.beheldQualities p0).contains .dragon &&
    behHandRevealed &&
    (gBehHand.player p0).hand.size == (gBeh0.player p0).hand.size + 1 &&
    !(gBehDecl.beheldQualities p0).contains .dragon &&
    (gBehDecl.player p0).life == (gBeh0.player p0).life + 3
  mustHold "p17_extraTurnPowerUp" extraTurnPowerUpOk &&
  mustHold "p17_behold" beholdOk

#guard
  let replayOk (gs : Array Game) : Bool :=
    gs.all fun g => Game.replayEvents g.events == g
  -- 8. `!g.cantSacrificeObject` in `.collectPlayersChoice (.sacrificeCreatures ...)` +
  --    cause-preserving inlined `isSacEachBeast` (`ctx.sourceId` & `ctx.oneShotEffectId`):
  let cantSacDef : CardDef := {
    crBear with
    name := "P17 CantSac Bear"
    staticAbilities := #[.ruleModifying none (.player (.cantSacrifice .you (.hasType .creature)))]
  }
  let gNoSac0 := addPermanent (addPermanent g0 cantSacDef p0 p0) crBear p1 p1
  let noSacOppId := (gNoSac0.permanentsOf p1)[0]!.id
  let gNoSacP := gNoSac0.applyEffect p0 Effect.triggerEachPlayerSacrificesCreature #[]
  let gNoSacDone := mustApply gNoSacP p1 (.choosePermanents #[noSacOppId])
  let gSacBeast0 := addPermanent (addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0) crOgre p1 p1
  let beastSrcId := (gSacBeast0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let beastSacId := (gSacBeast0.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id
  let beastOppId := (gSacBeast0.permanentsOf p1)[0]!.id
  let sacEachBeastEff : Effect := {
    body := .bind ⟨0⟩
      (.bind ⟨1⟩
        (.forEach (.eachPlayer .any) ⟨2⟩
          (.moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers ⟨2⟩))]))
            .graveyard .sacrifice
            { choice? := some { chooser := .player (.stepPlayers ⟨2⟩), count := .exact (.const 1) } }))
        (.ifCond (.exists (.filter (.stepObjects ⟨1⟩) (.controlledBy .you)))
          (.create (.tokens .you (.const 1) .beast44trample))
          .noop))
      .noop
  }
  let sbPreIdx := gSacBeast0.events.size
  let gSbP0 := gSacBeast0.applyAbilityEffect p0 sacEachBeastEff #[] (some beastSrcId)
  let gSbP1 := mustApply gSbP0 p0 (.choosePermanents #[beastSacId])
  let gSbDone := mustApply gSbP1 p1 (.choosePermanents #[beastOppId])
  let sbSacCauses :=
    (gSbDone.events.extract sbPreIdx gSbDone.events.size).filterMap fun e =>
      match e.change with | .rules (.zone (.moved _ _ .battlefield (.graveyard _) .sacrifice ..)) => e.cause? | _ => none
  let sbTokCauses :=
    (gSbDone.events.extract sbPreIdx gSbDone.events.size).filterMap fun e =>
      match e.change with | .rules (.zone (.created _ _)) => e.cause? | _ => none
  let sacCollectOk :=
    (match gNoSacP.pending with | .resolutionChoice q (.chooseObjects sp) => q == p1 && sp.candidates == #[noSacOppId] | _ => false) &&
    gNoSacDone.pending == .none &&
    (gNoSacDone.permanentsOf p0).any (·.name == cantSacDef.name) &&
    (gNoSacDone.permanentsOf p1).isEmpty &&
    (match gSbP0.pending with | .resolutionChoice q (.chooseObjects _) => q == p0 | _ => false) &&
    (match gSbP1.pending with | .resolutionChoice q (.chooseObjects sp) => q == p1 && sp.candidates == #[beastOppId] | _ => false) &&
    gSbDone.pending == .none &&
    sbSacCauses.size == 2 &&
    sbSacCauses.all (fun c => match c with | .oneShotEffect (some _) (some sid) (some ctrl) => sid == beastSrcId && ctrl == p0 | _ => false) &&
    sbTokCauses.size == 1 &&
    sbTokCauses.all (fun c => match c with | .oneShotEffect (some _) (some sid) (some ctrl) => sid == beastSrcId && ctrl == p0 | _ => false)
  mustHold "p17_sacCollect" sacCollectOk &&
  mustHold "p17.block1.replay" (replayOk #[
    gCobraBlue, gCobraRed, gQonAfterStep, gCulBlack, gMmDone,
    gAlexDone, gKehDone, gRevIntDone, gShufDone,
    gJanDecl, gExpNoop, gMultiExpDone,
    gMabDone, gDatDone, gCntChDone, gDblResumed,
    gBountyExtra, gKangExtra, gBehPerm, gBehHand, gBehDecl,
    gNoSacDone, gSbDone
  ])

-- Block 2: Defect #22 — cancelled `.chooseBranch` / `.afterChoosePileSplitter`,
-- `canDefaultCastCard`, `defaultChoiceAction`, `answerChooseObjects`, `Leaving`,
-- `.putFromHand` pause parity, and `resumeTriggerModesAfterLeave` `facedDilemma`.

end Part28cG3

namespace Part28cG4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 17 block 2 regression guard failed: {label}"

private def replayOk (gs : Array Game) : Bool :=
  gs.all fun g => Game.replayEvents g.events == g

private def g0 : Game := emptyHand (emptyHand miniAfterDraw p0) p1

private def g3 : Game := emptyHand (g0.change (.addPlayer { id := p2, name := "Liliana" })) p2

private def crBear : CardDef := creature "P17B Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

private def crZero : CardDef := creature "P17B Zero" ManaCost.empty #[.kobold] 0 1

private def artDef : CardDef := { name := "P17B Relic", manaCost := ManaCost.ofGeneric 2, types := #[.artifact] }

private def eqDef : CardDef := { name := "P17B Sword", manaCost := ManaCost.ofGeneric 1, types := #[.artifact], subtypes := #[.equipment] }

#guard
  -- 9. Cancelled `.chooseBranch` and `.afterChoosePileSplitter` never execute branch 0:
  let gBrEmpty0 :=
    g3.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0 }, queue := #[]
        stack := #[.chooseBranch #[Instruction.gainLifeFixed 9, Instruction.drawFixed 1] false]
      }),
      .pending (.resolutionChoice p0 (.chooseOption (.mode (.interp false "top" none false 0 none) #[] "choose a mode")))
    ]
  let gBrEmptyDecl := mustApply gBrEmpty0 p0 .decline
  let gBrLeave0 :=
    g3.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0 }, queue := #[]
        stack := #[.chooseBranch #[Instruction.gainLifeFixed 9, Instruction.drawFixed 1] false]
      }),
      .pending (.resolutionChoice p0 (.chooseOption (.mode (.interp false "top" none false 0 (some p1)) #[0, 1] "choose a mode")))
    ]
  let gBrLeaveDone := gBrLeave0.concede p1
  let gSplitLeave0 :=
    g3.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0 }, queue := #[Instruction.gainLifeFixed 2]
        stack := #[.afterChoosePileSplitter p0 #[] (.hand .owner) .graveyard testCause none]
      }),
      .pending (.resolutionChoice p0 (.chooseOption (.player #[p1] none "choose an opponent")))
    ]
  let gSplitLeaveDone := gSplitLeave0.concede p1
  let cancelBranchOk :=
    gBrEmptyDecl.pending == .none &&
    (gBrEmptyDecl.player p0).life == (g3.player p0).life &&
    gBrLeaveDone.pending == .none &&
    (gBrLeaveDone.player p0).life == (g3.player p0).life &&
    gSplitLeaveDone.pending == .none &&
    (gSplitLeaveDone.player p0).life == (g3.player p0).life + 2
  -- 10. `canDefaultCastCard` vs `validateResolutionCast` parity (`.multiFreeCopies` `isFree`,
  --     `castsLeft == 0`, negative `maxManaValue?`):
  let gCast0 := insertObject (insertObject g0 crBear p0 .exile) crZero p0 .exile
  let exBearId := (gCast0.objects.filter (fun o => o.zone == .exile && o.name == crBear.name))[0]!.id
  let exZeroId := (gCast0.objects.filter (fun o => o.zone == .exile && o.name == crZero.name))[0]!.id
  let freeCopiesSpec : ResolutionCastSpec := {
    eligible := #[exBearId], withoutPaying := false, cleanup := .multiFreeCopies 5 1
  }
  let zeroCastsLeftSpec : ResolutionCastSpec := {
    eligible := #[exZeroId], withoutPaying := true, cleanup := .multiFreeCopies 5 0
  }
  let negMvSpec : ResolutionCastSpec := {
    eligible := #[exZeroId], withoutPaying := true, maxManaValue? := some (-1)
  }
  let castParityOk :=
    (match gCast0.defaultChoiceAction p0 (.castDuringResolution freeCopiesSpec) with | .cast id => id == exBearId | _ => false) &&
    (match gCast0.defaultChoiceAction p0 (.castDuringResolution zeroCastsLeftSpec) with | .decline => true | _ => false) &&
    (match gCast0.defaultChoiceAction p0 (.castDuringResolution negMvSpec) with | .decline => true | _ => false)
  -- 11. `defaultChoiceAction` & `Leaving` parity:
  -- (a) LKI `.createTokenCopy` candidate:
  let gLkiTok0 := addPermanent g0 crBear p0 p0
  let lkiSrcId := (gLkiTok0.permanentsOf p0)[0]!.id
  let (gLkiTok1, _) := gLkiTok0.move lkiSrcId .exile none (cause := some testCause)
  let lkiCopySpec : ObjectChoiceSpec := {
    candidates := #[lkiSrcId], prompt := "choose a creature to copy",
    policy := .range 1 1 false, defaultPick := .first 1,
    action := .createTokenCopy #[] 1 false false none #[] (some testCause) none #[]
  }
  let lkiTokOk :=
    match gLkiTok1.defaultChoiceAction p0 (.chooseObjects lkiCopySpec) with
    | .choosePermanents ids => ids == #[lkiSrcId]
    | _ => false
  mustHold "p17_cancelBranch" cancelBranchOk &&
  mustHold "p17.block2.replay" (replayOk #[gBrEmptyDecl]) &&
  mustHold "p17.block2.replay" (replayOk #[gBrLeaveDone]) &&
  mustHold "p17.block2.replay" (replayOk #[gSplitLeaveDone]) &&
  mustHold "p17_castParity" castParityOk &&
  mustHold "p17_lkiTok" lkiTokOk

#guard
  -- (b) `.agentArtifactOrLastHand` respects `spec.candidates` and `!cantSacrificeObject`:
  let cantSacArtDef : CardDef := {
    artDef with
    name := "P17B Locked Relic"
    staticAbilities := #[.ruleModifying none (.player (.cantSacrifice .you (.hasType .artifact)))]
  }
  let gArtHand0 := insertObject (insertObject (addPermanent g0 cantSacArtDef p0 p0) crBear p0 (.hand p0)) crZero p0 (.hand p0)
  let lockedArtId := (gArtHand0.permanentsOf p0)[0]!.id
  let handFirstId := (gArtHand0.player p0).hand[0]!
  let handLastId := (gArtHand0.player p0).hand[1]!
  let artHandSpec : ObjectChoiceSpec := {
    candidates := #[lockedArtId, handFirstId] -- excludes `handLastId`, and `lockedArtId` cannot be sacrificed
    prompt := "sacrifice an artifact or discard a card"
    policy := .range 1 1 false, defaultPick := .agentArtifactOrLastHand, action := .resumeInterp
  }
  let artHandOk :=
    (match gArtHand0.defaultChoiceAction p0 (.chooseObjects artHandSpec) (forAgent := true) with
     | .discard id => id == handFirstId
     | _ => false) &&
    handFirstId != handLastId
  -- (c) `.attackTarget` empty-opts fallback + `p != q` leave pruning of `remaining`:
  let gAtk0 := addPermanent (addPermanent g3 crBear p0 p0) crZero p1 p1
  let atk0Id := (gAtk0.permanentsOf p0)[0]!.id
  let atk1Id := (gAtk0.permanentsOf p1)[0]!.id
  let gAtkEmpty := gAtk0.defaultChoiceAction p0 (.chooseOption (.attackTarget #[atk0Id] false testCause))
  let gAtkMarked := (gAtk0.markAttacking atk0Id (some (.player p2))).markAttacking atk1Id (some (.player p2))
  let gAtkLeave :=
    (gAtkMarked.change (.pending (.resolutionChoice p0 (.chooseOption (.attackTarget #[atk1Id, atk0Id] false testCause))))).concede p1
  let atkTargetOk :=
    (match gAtkEmpty with | .decline => true | _ => false) &&
    (match gAtkLeave.pending with
     | .resolutionChoice q (.chooseOption (.attackTarget rem false _)) => q == p0 && rem == #[atk0Id]
     | _ => false)
  -- (d) `.canAttachTo` (`eq.attachedTo != some hostId` + `maxCount`) & `.agentAll` (`maxCount`):
  let gEq0 := addPermanent (addPermanent (addPermanent (addPermanent g0 crBear p0 p0) eqDef p0 p0) eqDef p0 p0) eqDef p0 p0
  let hostId := (gEq0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let eqs := ((gEq0.permanentsOf p0).filter (·.name == eqDef.name)).map (·.id)
  let gEq1 := gEq0.attachSourceTo (gEq0.object! eqs[0]!) (gEq0.object! hostId)
  let eqAttachSpec : ObjectChoiceSpec := {
    candidates := eqs, prompt := "attach up to 1", policy := .range 0 1 true,
    defaultPick := .canAttachTo hostId, action := .attachEquipment hostId none true, liveZone? := some .battlefield
  }
  let agentAllSpec : ObjectChoiceSpec := {
    candidates := eqs, prompt := "choose up to 2", policy := .range 0 2 true,
    defaultPick := .agentAll, action := .resumeInterp, liveZone? := some .battlefield
  }
  let attachAndAgentAllOk :=
    (match gEq1.defaultChoiceAction p0 (.chooseObjects eqAttachSpec) with
     | .choosePermanents ids => ids == #[eqs[1]!]
     | _ => false) &&
    (match gEq1.defaultChoiceAction p0 (.chooseObjects agentAllSpec) (forAgent := true) with
     | .choosePermanents ids => ids == #[eqs[0]!, eqs[1]!]
     | _ => false)
  mustHold "p17_artHand" artHandOk &&
  mustHold "p17_atkTarget" atkTargetOk &&
  mustHold "p17.block2.replay" (replayOk #[gAtkLeave]) &&
  mustHold "p17_attachAndAgentAll" attachAndAgentAllOk

#guard
  -- (e) `.discardChain` multi-player leave `policy` recomputation + multi-card `.discardOrType`:
  let gDc0 := insertObject (insertObject (insertObject g3 crBear p1 (.hand p1)) crBear p1 (.hand p1)) crZero p2 (.hand p2)
  let p1Hand := (gDc0.player p1).hand
  let gDcP := (gDc0.changes #[.pendingDiscardsLeft 2, .discardCountPerPlayer 2]).change
    (.pending (.resolutionChoice p1 (.chooseObjects {
      candidates := p1Hand, prompt := "discard 2 cards", policy := .range 2 2 false,
      defaultPick := .first 2, action := .discardChain #[p2] false 0 "", liveZone? := some .hand
    })))
  let gDcLeave := gDcP.concede p1
  let gDot0 := insertObject (insertObject (insertObject g0 crBear p0 (.hand p0)) crZero p0 (.hand p0)) crBear p0 (.hand p0)
  let dotH := (gDot0.player p0).hand
  let gDotP := (gDot0.change (.thirstDiscardsLeft 2)).change
    (.pending (.resolutionChoice p0 (.chooseObjects {
      candidates := dotH, prompt := "discard 2 cards unless artifact", policy := .discardOrType 2 .artifact,
      defaultPick := .first 2, action := .discardChain #[] false 0 "", liveZone? := some .hand
    })))
  let gDotDone := mustApply gDotP p0 (.choosePermanents #[dotH[0]!, dotH[1]!])
  let discardChainOk :=
    (match gDcLeave.pending with
     | .resolutionChoice q (.chooseObjects spec) =>
       q == p2 && spec.policy == .range 1 1 false && spec.candidates.size == 1
     | _ => false) &&
    gDotDone.pending == .none &&
    (gDotDone.player p0).hand.size == 1 &&
    (gDotDone.player p0).graveyard.size == 2
  -- (f) `.orderObjects` exiled-card leave filtering (`onTop := false`) & generic `liveZone?`:
  let gOrd0 := insertObject (insertObject (insertObject g3 crBear p0 .exile) crZero p0 .exile) crBear p1 .exile
  let p0Ex := (gOrd0.objects.filter (fun o => o.zone == .exile && o.owner == p0)).map (·.id)
  let p1Ex := (gOrd0.objects.filter (fun o => o.zone == .exile && o.owner == p1)).map (·.id)
  let gOrdLeave :=
    (gOrd0.change (.pending (.resolutionChoice p0 (.orderObjects (p0Ex ++ p1Ex) (.library p0) "order" false)))).concede p1
  let gLz0 :=
    let (g, stObj) := g0.allocObject crBear p0 .stack (some p0)
    let (g, cmdObj) := g.allocObject crZero p0 .command (some p0)
    let (g, outObj) := g.allocObject artDef p0 (.outside p0) none
    let g := insertObject g eqDef p0 (.library p0)
    (g, stObj.id, cmdObj.id, outObj.id, (g.player p0).library.back!)
  let lzCheck (zk : ZoneKind) (id : ObjectId) : Bool :=
    gLz0.1.liveObjectCandidates p0 {
      candidates := #[id], prompt := "", policy := .range 1 1 false, action := .resumeInterp, liveZone? := some zk
    } == #[id]
  let orderAndLiveZoneOk :=
    (match gOrdLeave.pending with
     | .resolutionChoice q (.orderObjects ids _ _ false) => q == p0 && ids == p0Ex
     | _ => false) &&
    lzCheck .stack gLz0.2.1 &&
    lzCheck .command gLz0.2.2.1 &&
    lzCheck .outside gLz0.2.2.2.1 &&
    lzCheck .library gLz0.2.2.2.2
  mustHold "p17_discardChain" discardChainOk &&
  mustHold "p17.block2.replay" (replayOk #[gDcLeave]) &&
  mustHold "p17.block2.replay" (replayOk #[gDotDone]) &&
  mustHold "p17_orderAndLiveZone" orderAndLiveZoneOk &&
  mustHold "p17.block2.replay" (replayOk #[gOrdLeave])

#guard
  -- (g) `.putFromHand` pause parity (`isArtifact` log + ETB triggers after CR 616.1 pause):
  let shockArtEtbDef : CardDef := {
    name := "P17B Shock Relic"
    manaCost := ManaCost.ofGeneric 2
    types := #[.artifact]
    staticAbilities := #[.entersTappedUnlessPayLife 2]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 4)]
  }
  let gPut0 := insertObject g0 shockArtEtbDef p0 (.hand p0)
  let putHandId := (gPut0.player p0).hand.back!
  let gPutP := gPut0.change (.pending (.resolutionChoice p0 (.chooseObjects {
    candidates := #[putHandId], prompt := "may put an artifact from hand",
    policy := .range 0 1 true, action := .putFromHand false true, liveZone? := some .hand
  })))
  let gPutRepl := mustApply gPutP p0 (.choosePermanents #[putHandId])
  let gPutResumed := (mustApply gPutRepl p0 .decline).receivePriority p0
  let gPutResolved := gPutResumed.resolveTop
  let putFromHandPauseOk :=
    (match gPutRepl.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gPutResumed.log.any (fun s => mentions s "puts P17B Shock Relic onto the battlefield") &&
    gPutResumed.stack.size == 1 &&
    (gPutResolved.player p0).life == (gPut0.player p0).life + 4
  -- (h) `PostStep.resumeTriggerModesAfterLeave` emits `GameEvent.facedDilemma`:
  let modalLeaveTrig : TriggeredAbility := {
    word := .when
    pattern := .thisEnters
    effect := {
      body := .chooseModes {
        minModes := .const 1, maxModes := .const 2
        modes := #[
          Effect.gainLife 2,
          { targets := .ofDomain (.object .battlefield (.all #[.hasType .creature, .controlledBy .opponent])) (.exact 1)
            body := .permanent (.setTapped (.target 0) true) }
        ]
      }
    }
  }
  let modalSrcDef : CardDef := { crBear with name := "P17B Modal Src", triggeredAbilities := #[modalLeaveTrig] }
  let gMod0 := addPermanent (addPermanent g3 modalSrcDef p0 p0) crBear p1 p1
  let modSrcObj := (gMod0.permanentsOf p0).find? (·.name == modalSrcDef.name) |>.get!
  let gModStack := gMod0.putTriggeredAbilityOnStack p0 modSrcObj modalLeaveTrig "enters"
  let gModCh0 := mustApply gModStack p0 (.chooseMode 0)
  let modPreIdx := gModCh0.events.size
  let gModAfterLeave := gModCh0.concede p1
  let resumeDilemmaOk :=
    (gModAfterLeave.events.extract modPreIdx gModAfterLeave.events.size).any fun e =>
      match e.change with | .rules (.player (.facedDilemma q)) => q == p0 | _ => false
  mustHold "p17_putFromHandPause" putFromHandPauseOk &&
  mustHold "p17.block2.replay" (replayOk #[gPutResolved]) &&
  mustHold "p17_resumeDilemma" resumeDilemmaOk &&
  mustHold "p17.block2.replay" (replayOk #[gModAfterLeave])

end Part28cG4


end Phase17Regressions

end Mtg.Engine.EventTests
