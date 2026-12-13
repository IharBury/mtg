import Mtg.Engine.Agent
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

-- Merged from Part28j.lean
namespace Mtg.Engine.EventTests.Shard1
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

end Mtg.Engine.EventTests.Shard1

-- Merged from Part28k.lean
namespace Mtg.Engine.EventTests.Shard2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/- ### Phase 31 Regressions (Defect #38): APNAP multi-player `.scry`/`.surveil`/`.proliferate`/
`.discover`/`.shuffle` & guarded `fusedScryDraw?`, pause-safe `finishInspectLibraryRest`
`.shuffleIntoLibrary`, `.whileInZone` installation validation in `effectDurationStillValid`,
and CR 616.1 / `tempCopyUntilEot` / `sbaPaused` / APNAP `shuffleThen`-safe MBA conjure -/
section Phase31Regressions

namespace Part31G1

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩

private def g3Base : Game :=
  emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2

private def g2Base : Game :=
  emptyHand (emptyHand miniAfterDraw p0) p1

private def bearA : CardDef := creature "P31 Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P31 Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def elfA : CardDef := creature "P31 Elf A" (ManaCost.ofGeneric 1) #[.elf] 1 1
private def elfB : CardDef := creature "P31 Elf B" (ManaCost.ofGeneric 1) #[.elf] 1 1
private def bigOgre : CardDef := creature "P31 Ogre" (ManaCost.ofGeneric 6) #[.ogre] 6 6
private def landA : CardDef := { name := "P31 Plains", supertypes := #[.basic], types := #[.land], subtypes := #[.plains] }
private def landB : CardDef := { name := "P31 Island", supertypes := #[.basic], types := #[.land], subtypes := #[.island] }

private def mustApplyRaw (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Part31 apply failed: {e}"

private def withTurnOf (g : Game) (p : PlayerId) : Game :=
  g.record (GameEvent.turnBegan (g.turnNumber + 1) p false (cause := some (.gameRule .stepAdvance)))

private def clearLibrary (g : Game) (p : PlayerId) : Game :=
  (g.player p).library.foldl (fun g id => (g.move id .exile none (cause := some testCause)).1) g

private def pushOnTopOfLibrary (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
  cards.foldl (fun g c => insertObject g c p (.library p)) g

private def shuffledPlayersSince (g : Game) (startIdx : Nat) : Array PlayerId :=
  Id.run do
    let mut out : Array PlayerId := #[]
    for i in [startIdx:g.events.size] do
      match g.events[i]! with
      | .rules _ (.player (.shuffled p _)) _ _ => out := out.push p
      | _ => pure ()
    return out

#guard
  -- 1. Multi-player `.scry` + `.drawCards` (`fusedScryDraw?` guard) & departed-first-entry
  --    unfiltered `.ownerOf` in `fusedScryDraw?` + APNAP order on non-seat-0 active player.
  let g0 := withTurnOf g3Base p1 -- APNAP order: p1, p2, p0
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary (pushOnTopOfLibrary g0 p0 #[bearA, elfA]) p1 #[bearB, elfB]) p2 #[bearA, elfA]
  let scryDrawEff : Effect := {
    body := .seq #[
      .player (.scry (.matching .anyPlayer .any) (.const 1)),
      .player (.drawCards (.matching .anyPlayer .any) (.const 1))
    ]
  }
  let gP1 := g0.applyEffect p0 scryDrawEff #[]
  let p1PendingOk := match gP1.pending with | .scry q 1 _ => q == p1 | _ => false
  let p1Top := (gP1.player p1).library.back!
  let gP2 := mustApply gP1 p1 (.scry #[] #[p1Top])
  let p2PendingOk := match gP2.pending with | .scry q 1 _ => q == p2 | _ => false
  let p2Top := (gP2.player p2).library.back!
  let gP0 := mustApply gP2 p2 (.scry #[p2Top] #[])
  let p0PendingOk := match gP0.pending with | .scry q 1 _ => q == p0 | _ => false
  let p0Top := (gP0.player p0).library.back!
  let gDone := mustApply gP0 p0 (.scry #[p0Top] #[])
  -- Also check unfiltered `.ownerOf` with departed first object + living second object:
  -- `fusedScryDraw?` must filter `g.stillInGame` so it fuses on the living owner (`p1`) rather than
  -- selecting departed `p2` and dropping `p1`.
  let gDep0 := pushOnTopOfLibrary g3Base p1 #[elfA, elfB]
  let gDep1 := gDep0.concede p2
  let gDep2 := insertObject (insertObject gDep1 bearA p2 .exile) bearB p1 .exile
  let depScryDrawEff : Effect := {
    body := .seq #[
      .player (.scry (.ownerOf (.inZones .exile .anyObject)) (.const 1)),
      .player (.drawCards (.ownerOf (.inZones .exile .anyObject)) (.const 1))
    ]
  }
  let gDepScry := gDep2.applyEffect p0 depScryDrawEff #[]
  let depPendingOk := match gDepScry.pending with | .scry q 1 _ => q == p1 | _ => false
  let depTop := (gDepScry.player p1).library.back!
  let gDepDone := mustApply gDepScry p1 (.scry #[depTop] #[])
  let ok :=
    p1PendingOk && p2PendingOk && p0PendingOk &&
    gDone.pending == .none &&
    (gDone.player p1).hand.size == 1 &&
    (gDone.player p2).hand.size == 1 &&
    (gDone.player p0).hand.size == 1 &&
    (gDone.followMovedToZone? p1Top (· == .hand p1)).isNone &&
    (gDone.followMovedToZone? p2Top (· == .hand p2)).isSome &&
    (gDone.followMovedToZone? p0Top (· == .hand p0)).isSome &&
    depPendingOk &&
    gDepDone.pending == .none &&
    (gDepDone.player p1).hand.size == 1 &&
    (gDepDone.followMovedToZone? depTop (· == .hand p1)).isSome
  mustHold "p31_multiPlayerScryDraw" ok &&
  mustHold "p31_multiPlayerScryDraw.replay" (replayOk #[gP1, gP2, gP0, gDone, gDepScry, gDepDone])

#guard
  -- 2. Multi-player APNAP `.surveil` (non-seat-0 active player `p1` → APNAP order `p1, p2, p0`).
  let g0 := withTurnOf g3Base p1
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary (pushOnTopOfLibrary g0 p0 #[bearA]) p1 #[bearB]) p2 #[elfA]
  let surveilEff : Effect := {
    body := .player (.surveil (.matching .anyPlayer .any) (.const 1))
  }
  let gP1 := g0.applyEffect p0 surveilEff #[]
  let p1Ok := match gP1.pending with | .surveil q 1 _ => q == p1 | _ => false
  let c1 := (gP1.player p1).library.back!
  let gP2 := mustApply gP1 p1 (.surveil #[] #[c1])
  let p2Ok := match gP2.pending with | .surveil q 1 _ => q == p2 | _ => false
  let c2 := (gP2.player p2).library.back!
  let gP0 := mustApply gP2 p2 (.surveil #[c2] #[])
  let p0Ok := match gP0.pending with | .surveil q 1 _ => q == p0 | _ => false
  let c0 := (gP0.player p0).library.back!
  let gDone := mustApply gP0 p0 (.surveil #[] #[c0])
  let ok :=
    p1Ok && p2Ok && p0Ok &&
    gDone.pending == .none &&
    (gDone.player p1).graveyard.any (fun id => (gDone.findObject? id).any (·.name == bearB.name)) &&
    (gDone.player p2).graveyard.isEmpty &&
    (gDone.player p2).library.back? == some c2 &&
    (gDone.player p0).graveyard.any (fun id => (gDone.findObject? id).any (·.name == bearA.name))
  mustHold "p31_multiPlayerSurveilApnap" ok &&
  mustHold "p31_multiPlayerSurveilApnap.replay" (replayOk #[gP1, gP2, gP0, gDone])

#guard
  -- 3. Multi-player APNAP `.proliferate` (`tgtOnly? = none`) AND departed-player skipping
  --    (never opening `Pending.chooseProliferate` for a departed player).
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0
  let g0 := addPermanent g0 bearA p0 p0
  let bearId := (g0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let g0 := g0.putCountersCore bearId .plusOnePlusOne 1 (cause := some testCause)
  let prolifAll : Effect := {
    body := .player (.proliferate (.matching .anyPlayer .any) (.const 1) none)
  }
  let gP1 := g0.applyEffect p0 prolifAll #[]
  let p1Ok := match gP1.pending with | .chooseProliferate q 1 => q == p1 | _ => false
  let gP2 := mustApply gP1 p1 (.targets #[.permanent bearId])
  let p2Ok := match gP2.pending with | .chooseProliferate q 1 => q == p2 | _ => false
  let gP0 := mustApply gP2 p2 (.targets #[.permanent bearId])
  let p0Ok := match gP0.pending with | .chooseProliferate q 1 => q == p0 | _ => false
  let gDone := mustApply gP0 p0 (.targets #[.permanent bearId])
  -- Departed player via unfiltered `.ownerOf`: put a card owned by departed `p2` BEFORE a card
  -- owned by living `p1` in exile so `[0]?` would have hit departed `p2`.
  let gDep0 := addPermanent g3Base bearA p0 p0
  let gDep1 := gDep0.concede p2
  let gDep2 := insertObject (insertObject gDep1 bearB p2 .exile) elfA p1 .exile
  let depBearId := (gDep2.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let gDep2 := gDep2.putCountersCore depBearId .plusOnePlusOne 1 (cause := some testCause)
  let prolifExileOwners : Effect := {
    body := .player (.proliferate (.ownerOf (.inZones .exile .anyObject)) (.const 1) none)
  }
  let gDepOnly := (insertObject gDep1 bearB p2 .exile).applyEffect p0 prolifExileOwners #[]
  let depOnlyNoPrompt := gDepOnly.pending == .none
  let gDepPrompt := gDep2.applyEffect p0 prolifExileOwners #[]
  let depOnlyP1Ok := match gDepPrompt.pending with | .chooseProliferate q 1 => q == p1 | _ => false
  let gDepDone := mustApply gDepPrompt p1 (.targets #[.permanent depBearId])
  let ok :=
    p1Ok && p2Ok && p0Ok &&
    gDone.pending == .none &&
    (gDone.object! bearId).status.counterCount .plusOnePlusOne == 4 &&
    depOnlyNoPrompt &&
    depOnlyP1Ok &&
    gDepDone.pending == .none &&
    (gDepDone.object! depBearId).status.counterCount .plusOnePlusOne == 2
  mustHold "p31_multiPlayerAndDepartedProliferate" ok &&
  mustHold "p31_multiPlayerAndDepartedProliferate.replay" (replayOk #[gP1, gP2, gP0, gDone, gDepOnly, gDepPrompt, gDepDone])

#guard
  -- 4. Multi-player APNAP `.discover` with missed-bottom random ordering and hand fallback.
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0
  let g0 := clearLibrary (clearLibrary (clearLibrary g0 p0) p1) p2
  -- Top of library is the LAST inserted card:
  -- p1 library (bottom -> top): [elfA (MV1, hit), landA (miss), bigOgre (miss)]
  -- p2 library (bottom -> top): [elfB (MV1, hit), landB (miss)]
  -- p0 library (bottom -> top): [bearA (MV2, hit)]
  let g0 := pushOnTopOfLibrary g0 p1 #[elfA, landA, bigOgre]
  let g0 := pushOnTopOfLibrary g0 p2 #[elfB, landB]
  let g0 := pushOnTopOfLibrary g0 p0 #[bearA]
  let discEff : Effect := {
    body := .player (.discover (.matching .anyPlayer .any) (.const 2))
  }
  let gP1Cast := g0.applyEffect p0 discEff #[]
  let p1CastOk := match gP1Cast.pending with | .resolutionChoice q (.castDuringResolution _) => q == p1 | _ => false
  -- p1 declines free cast -> elfA goes to p1's hand, then p1 has 2 missed cards needing random order!
  let gP1Rand := mustApplyRaw gP1Cast p1 .decline
  let (p1RandOk, p1Missed) :=
    match gP1Rand.pending with
    | .resolveRandom (.orderInto ids (.library q) _) => (q == p1 && ids.size == 2, ids)
    | _ => (false, #[])
  -- Supply p1's missed-card bottom order -> now p2's discover prompt opens!
  let gP2Cast := mustApplyRaw gP1Rand p1 (.supplyOrder p1Missed)
  let p2CastOk := match gP2Cast.pending with | .resolutionChoice q (.castDuringResolution _) => q == p2 | _ => false
  -- p2 declines free cast -> elfB goes to p2's hand, 1 missed card auto-bottomed -> p0's discover prompt opens!
  let gP0Cast := mustApplyRaw gP2Cast p2 .decline
  let p0CastOk := match gP0Cast.pending with | .resolutionChoice q (.castDuringResolution _) => q == p0 | _ => false
  let gDone := mustApplyRaw gP0Cast p0 .decline
  let ok :=
    p1CastOk && p1RandOk && p2CastOk && p0CastOk &&
    gDone.pending == .none &&
    (gDone.player p1).hand.any (fun id => (gDone.findObject? id).any (·.name == elfA.name)) &&
    (gDone.player p1).library.size == 2 &&
    (gDone.player p2).hand.any (fun id => (gDone.findObject? id).any (·.name == elfB.name)) &&
    (gDone.player p2).library.size == 1 &&
    (gDone.player p0).hand.any (fun id => (gDone.findObject? id).any (·.name == bearA.name))
  mustHold "p31_multiPlayerDiscoverApnap" ok &&
  mustHold "p31_multiPlayerDiscoverApnap.replay" (replayOk #[gP1Cast, gP1Rand, gP2Cast, gP0Cast, gDone])

#guard
  -- 5. Multi-player APNAP `.shuffle` when non-seat-0 player `p1` is active:
  --    prompts in APNAP order `[p1, p2, p0]` and emits `GameEvent.shuffled` for every living player.
  let g0 := withTurnOf g3Base p1
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary (pushOnTopOfLibrary g0 p0 #[bearA, elfA]) p1 #[bearB, elfB]) p2 #[landA, landB]
  let startIdx := g0.events.size
  let shufEff : Effect := {
    body := .player (.shuffle (.matching .anyPlayer .any))
  }
  let gS1 := g0.applyEffect p0 shufEff #[]
  let s1Ok := match gS1.pending with | .resolveRandom (.shuffleLibrary q) => q == p1 | _ => false
  let gS2 := mustApply gS1 p1 (.supplyOrder (gS1.player p1).library)
  let s2Ok := match gS2.pending with | .resolveRandom (.shuffleLibrary q) => q == p2 | _ => false
  let gS3 := mustApply gS2 p2 (.supplyOrder (gS2.player p2).library)
  let s3Ok := match gS3.pending with | .resolveRandom (.shuffleLibrary q) => q == p0 | _ => false
  let gDone := mustApply gS3 p0 (.supplyOrder (gS3.player p0).library)
  let shuffledOrder := shuffledPlayersSince gDone startIdx
  let ok :=
    s1Ok && s2Ok && s3Ok &&
    gDone.pending == .none &&
    shuffledOrder == #[p1, p2, p0]
  mustHold "p31_multiPlayerShuffleApnap" ok &&
  mustHold "p31_multiPlayerShuffleApnap.replay" (replayOk #[gS1, gS2, gS3, gDone])

#guard
  -- 6. `finishInspectLibraryRest` `.shuffleIntoLibrary` under CR 616.1 replacement pause:
  --    moving card 1 pauses on `Pending.chooseReplacement` BEFORE card 2 moves to library or
  --    shuffle runs; after resolving the choice, card 2 moves into library and shuffle completes.
  let g0 := pushOnTopOfLibrary g2Base p0 #[landA, landB]
  let g0 := insertObject (insertObject g0 bearA p0 .stack (some p0)) bearB p0 .exile
  let id1 := (g0.objects.find? (·.name == bearA.name)).get!.id
  let id2 := (g0.objects.find? (·.name == bearB.name)).get!.id
  let ridA : ReplacementId := { kind := .flashbackExile, object := some id1 }
  let ridB : ReplacementId := { kind := .beamMeUpExile, object := some id1 }
  let g1 :=
    (g0.createEffect (.replacement {
        id := ridA, source := some id1, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfStackLeave (some id1) }) (cause := some testCause)).createEffect
      (.replacement {
        id := ridB, source := some id1, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfStackLeave (some id1) }) (cause := some testCause)
  let startIdx := g1.events.size
  let gPaused := g1.finishInspectLibraryRest p0 .shuffleIntoLibrary #[id1, id2] testCause
  -- While paused on card 1's CR 616.1 replacement choice, card 2 is STILL in exile and no shuffle occurred!
  let pausedOk :=
    (match gPaused.pending with
     | .chooseReplacement q cs => q == p0 && cs.contains ridA && cs.contains ridB
     | _ => false) &&
    (gPaused.findObject? id2).any (·.zone == .exile) &&
    (shuffledPlayersSince gPaused startIdx).isEmpty
  let gAfterRepl := mustApplyRaw gPaused p0 (.chooseReplacement ridA)
  -- Card 1 was exiled by replacement, card 2 moved into p0's library, and now shuffleLibrary prompt is open!
  let shufOpenOk :=
    (match gAfterRepl.pending with | .resolveRandom (.shuffleLibrary q) => q == p0 | _ => false) &&
    (gAfterRepl.followMovedToZone? id1 (· == .exile)).isSome &&
    (gAfterRepl.followMovedToZone? id2 (· == .library p0)).isSome
  let gDone := mustApplyRaw gAfterRepl p0 (.supplyOrder (gAfterRepl.player p0).library)
  let ok :=
    pausedOk && shufOpenOk &&
    gDone.pending == .none &&
    shuffledPlayersSince gDone startIdx == #[p0]
  mustHold "p31_finishInspectLibraryRestShufflePause" ok &&
  mustHold "p31_finishInspectLibraryRestShufflePause.replay" (replayOk #[gPaused, gAfterRepl, gDone])

#guard
  -- 7. `.whileInZone oid z` installation validation in `effectDurationStillValid`:
  --    installing a `.whileInZone` continuous effect OR rule effect after `oid` is not in `z`
  --    installs neither effect and emits no resolution log; when `oid` IS in `z`, both install.
  let g0 := addPermanent (insertObject g2Base elfA p0 (.graveyard p0)) bearA p0 p0
  let srcGyId := (g0.objects.find? (·.name == elfA.name)).get!.id
  let tgtBearId := (g0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let contEff : Effect := {
    targets := TargetSpec.ofDomain (.object .battlefield (.hasType .creature))
    body := .installEffect (.applyContinuous (.whileInZone .this .exile) (.target 0) (.modifyPT (.const 2) (.const 2)))
  }
  let ruleEff : Effect := {
    targets := TargetSpec.ofDomain (.object .battlefield (.hasType .creature))
    body := .installEffect (.applyRule (.whileInZone .this .exile) (.player (.lifeTotalCantChange .you)))
  }
  -- (a) Source is in graveyard (NOT in exile): neither installs, zero new active effects or logs.
  let effCount0 := g0.activeEffects.size
  let logCount0 := g0.log.size
  let gSkip1 := g0.applyAbilityEffect p0 contEff #[.permanent tgtBearId] (some srcGyId)
  let gSkip2 := gSkip1.applyAbilityEffect p0 ruleEff #[.permanent tgtBearId] (some srcGyId)
  let skippedOk :=
    gSkip2.activeEffects.size == effCount0 &&
    gSkip2.log.size == logCount0 &&
    gSkip2.snapshotPT (gSkip2.object! tgtBearId) == (2, 2)
  -- (b) Source IS in exile: both install and take effect immediately.
  let (gEx0, srcExId) := g0.move srcGyId .exile none (cause := some testCause)
  let gInst1 := gEx0.applyAbilityEffect p0 contEff #[.permanent tgtBearId] (some srcExId)
  let gInst2 := gInst1.applyAbilityEffect p0 ruleEff #[.permanent tgtBearId] (some srcExId)
  let installedOk :=
    gInst2.activeEffects.size == gEx0.activeEffects.size + 2 &&
    gInst2.snapshotPT (gInst2.object! tgtBearId) == (4, 4) &&
    gInst2.activeEffects.any (fun (_, e) =>
      match e with
      | .playerRule _ .lifeCantChange (.whileInZone oid .exile) => oid == srcExId
      | _ => false)
  mustHold "p31_whileInZoneInstallValidation" (skippedOk && installedOk) &&
  mustHold "p31_whileInZoneInstallValidation.replay" (replayOk #[gSkip2, gInst2])

#guard
  -- 8. Conjured battlefield permanents under:
  --    (a) non-commuting CR 616.1 ETB replacement choices (`+1` vs `×2` counters) across 2 conjured cards,
  --        pausing card 2 cleanly while card 1's `Pending.chooseReplacement` is open;
  --    (b) `tempCopyUntilEot` (enters as a copy of a creature with haste until EOT with `isToken == false`,
  --        and reverts to the conjured printed card at EOT).
  let counterBearA : CardDef := {
    bearA with
    name := "P31 Counter Bear A"
    staticAbilities := #[.replacement none (.entersWithCounters .self .plusOnePlusOne (.const 1))]
  }
  let counterBearB : CardDef := {
    bearB with
    name := "P31 Counter Bear B"
    staticAbilities := #[.replacement none (.entersWithCounters .self .plusOnePlusOne (.const 1))]
  }
  let ridAdd : ReplacementId := { kind := .extraPlusOneCounter, object := some ⟨9001⟩, counterKind := some .plusOnePlusOne }
  let ridMult : ReplacementId := { kind := .multiplyCountersPut, object := some ⟨9002⟩, counterKind := some .plusOnePlusOne }
  let gC0 :=
    (g2Base.createEffect (.replacement {
        id := ridAdd, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := ridMult, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut none (some .plusOnePlusOne) 0 2 }) (cause := some testCause)
  let (gCPause1, _) := gC0.conjureCards p0 #[counterBearA, counterBearB] .battlefield (cause := some testCause)
  -- Paused on card 1 BEFORE either card entered the battlefield:
  let cPause1Ok :=
    (match gCPause1.pending with
     | .chooseReplacement q cs => q == p0 && cs.contains ridAdd && cs.contains ridMult
     | _ => false) &&
    !(gCPause1.permanentsOf p0).any (·.name == counterBearA.name) &&
    !(gCPause1.permanentsOf p0).any (·.name == counterBearB.name)
  -- Choose `+1` first on card 1 -> (1 + 1) * 2 = 4 counters, then card 2 pauses on its own choice!
  let gCPause2 := mustApply gCPause1 p0 (.chooseReplacement ridAdd)
  let cPause2Ok :=
    (match gCPause2.pending with
     | .chooseReplacement q cs => q == p0 && cs.contains ridAdd && cs.contains ridMult
     | _ => false) &&
    (gCPause2.permanentsOf p0).any (fun o =>
      o.name == counterBearA.name && !o.printed.isToken && o.status.counterCount .plusOnePlusOne == 4) &&
    !(gCPause2.permanentsOf p0).any (·.name == counterBearB.name)
  -- Choose `×2` first on card 2 -> (1 * 2) + 1 = 3 counters!
  let gCDone := mustApply gCPause2 p0 (.chooseReplacement ridMult)
  let cDoneOk :=
    gCDone.pending == .none &&
    (gCDone.permanentsOf p0).any (fun o =>
      o.name == counterBearB.name && !o.printed.isToken && o.status.counterCount .plusOnePlusOne == 3)
  -- (b) `tempCopyUntilEot`: conjure a Cursed-Mirror-like artifact onto battlefield while `bigOgre` is present.
  let mirrorCard : CardDef := {
    name := "P31 Conjured Mirror"
    manaCost := ManaCost.ofGeneric 3
    types := #[.artifact]
    staticAbilities := #[
      .replacement none (.asEntersMayCopy { zones := .battlefield, pred := .hasType .creature }
        .untilEndOfTurn #[.addKeywords #[Keyword.haste]])
    ]
  }
  let gM0 := addPermanent g2Base bigOgre p0 p0
  let ogreId := (gM0.permanentsOf p0).find? (·.name == bigOgre.name) |>.get!.id
  let (gMPause, _) := gM0.conjureCards p0 #[mirrorCard] .battlefield (cause := some testCause)
  let copyChoice? : Option ReplacementId :=
    match gMPause.pending with
    | .chooseReplacement q cs =>
      if q == p0 then
        cs.find? (fun (rid : ReplacementId) =>
          match rid.kind with
          | .entersAsCopyCreatureUntilEot cid => cid == ogreId
          | _ => false)
      else none
    | _ => none
  let (mCopyOk, gMCopy, gMEot) :=
    match copyChoice? with
    | some rid =>
      let gCopied := mustApply gMPause p0 (.chooseReplacement rid)
      let conjured? := (gCopied.permanentsOf p0).find? (fun o => o.id != ogreId && o.printed.name == mirrorCard.name)
      let copiedOk :=
        match conjured? with
        | some obj =>
          gCopied.pending == .none &&
          !obj.printed.isToken &&
          gCopied.name obj == bigOgre.name &&
          gCopied.hasKeyword obj (· == Keyword.haste) &&
          gCopied.snapshotPT obj == (6, 6)
        | none => false
      let gCleared := gCopied.clearEOT
      let revertedOk :=
        match conjured?.bind (fun o => gCleared.findObject? o.id) with
        | some obj =>
          !obj.printed.isToken &&
          gCleared.name obj == mirrorCard.name &&
          !gCleared.hasKeyword obj (· == Keyword.haste) &&
          !gCleared.isCreature obj
        | none => false
      (copiedOk && revertedOk, gCopied, gCleared)
    | none => (false, gMPause, gMPause)
  mustHold "p31_conjureCr616AndTempCopy" (cPause1Ok && cPause2Ok && cDoneOk && mCopyOk) &&
  mustHold "p31_conjureCr616AndTempCopy.replay" (replayOk #[gCPause1, gCPause2, gCDone, gMPause, gMCopy, gMEot])

#guard
  -- 9. Multi-player `.conjure` with `shuffleAfter := true`:
  --    executes in APNAP order `[p1, p2, p0]` on `p1`'s turn, conjures into every living
  --    player's library, and emits `GameEvent.shuffled` for every living player without clobbering.
  let g0 := withTurnOf g3Base p1
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary (pushOnTopOfLibrary g0 p0 #[landA, landB]) p1 #[landA, landB]) p2 #[landA, landB]
  let startIdx := g0.events.size
  let conjureShufEff : Effect := {
    body := .create (.conjure (.matching .anyPlayer .any) (.const 1) (.namedCard .moxRuby)
      (.library .owner .top) {} true)
  }
  let gP1 := g0.applyEffect p0 conjureShufEff #[]
  let p1ShufOk := match gP1.pending with | .resolveRandom (.shuffleLibrary q) => q == p1 | _ => false
  let gP2 := mustApply gP1 p1 (.supplyOrder (gP1.player p1).library)
  let p2ShufOk := match gP2.pending with | .resolveRandom (.shuffleLibrary q) => q == p2 | _ => false
  let gP0 := mustApply gP2 p2 (.supplyOrder (gP2.player p2).library)
  let p0ShufOk := match gP0.pending with | .resolveRandom (.shuffleLibrary q) => q == p0 | _ => false
  let gDone := mustApply gP0 p0 (.supplyOrder (gP0.player p0).library)
  let hasMoxRuby (g : Game) (p : PlayerId) : Bool :=
    (g.player p).library.any fun id =>
      (g.findObject? id).any (fun o => o.name == "Mox Ruby" && !o.printed.isToken && o.owner == p)
  let ok :=
    p1ShufOk && p2ShufOk && p0ShufOk &&
    gDone.pending == .none &&
    shuffledPlayersSince gDone startIdx == #[p1, p2, p0] &&
    hasMoxRuby gDone p1 && hasMoxRuby gDone p2 && hasMoxRuby gDone p0
  mustHold "p31_multiPlayerConjureShuffleApnap" ok &&
  mustHold "p31_multiPlayerConjureShuffleApnap.replay" (replayOk #[gP1, gP2, gP0, gDone])

#guard
  -- 10. Effect controller (`p1`) conceding during their own multi-player `.scry`, `.surveil`,
  --     and `.proliferate` as the last instruction (`isQueueEmpty == true`, `stack.size == 1`):
  --     `deliverInterpDecline` must preserve the loop frame so remaining living players (`p2`, `p0`)
  --     still take the action.
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0; p1 is ALSO effect controller!
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary (pushOnTopOfLibrary g0 p0 #[bearA, elfA]) p1 #[bearB, elfB]) p2 #[landA, landB]
  -- (a) Scry: p1 controls and concedes while prompted -> p2 and p0 still scry.
  let scryEff : Effect := { body := .player (.scry (.matching .anyPlayer .any) (.const 1)) }
  let gScryP1 := g0.applyEffect p1 scryEff #[]
  let scryP1Ok := match gScryP1.pending with | .scry q 1 _ => q == p1 | _ => false
  let gScryP2 := mustApply gScryP1 p1 .concede
  let scryP2Ok := match gScryP2.pending with | .scry q 1 _ => q == p2 | _ => false
  let scryTop2 := (gScryP2.player p2).library.back!
  let gScryP0 := mustApply gScryP2 p2 (.scry #[] #[scryTop2])
  let scryP0Ok := match gScryP0.pending with | .scry q 1 _ => q == p0 | _ => false
  let scryTop0 := (gScryP0.player p0).library.back!
  let gScryDone := mustApply gScryP0 p0 (.scry #[] #[scryTop0])
  let scryOk :=
    scryP1Ok && scryP2Ok && scryP0Ok &&
    gScryDone.pending == .none &&
    (gScryDone.player p2).library[0]? == some scryTop2 &&
    (gScryDone.player p0).library[0]? == some scryTop0
  -- (b) Surveil: p1 controls and concedes while prompted -> p2 and p0 still surveil.
  let surveilEff : Effect := { body := .player (.surveil (.matching .anyPlayer .any) (.const 1)) }
  let gSurvP1 := g0.applyEffect p1 surveilEff #[]
  let survP1Ok := match gSurvP1.pending with | .surveil q 1 _ => q == p1 | _ => false
  let gSurvP2 := mustApply gSurvP1 p1 .concede
  let survP2Ok := match gSurvP2.pending with | .surveil q 1 _ => q == p2 | _ => false
  let survTop2 := (gSurvP2.player p2).library.back!
  let gSurvP0 := mustApply gSurvP2 p2 (.surveil #[] #[survTop2])
  let survP0Ok := match gSurvP0.pending with | .surveil q 1 _ => q == p0 | _ => false
  let survTop0 := (gSurvP0.player p0).library.back!
  let gSurvDone := mustApply gSurvP0 p0 (.surveil #[] #[survTop0])
  let survOk :=
    survP1Ok && survP2Ok && survP0Ok &&
    gSurvDone.pending == .none &&
    (gSurvDone.player p2).graveyard.any (fun id => (gSurvDone.findObject? id).any (·.name == landB.name)) &&
    (gSurvDone.player p0).graveyard.any (fun id => (gSurvDone.findObject? id).any (·.name == elfA.name))
  -- (c) Proliferate: p1 controls and concedes while prompted -> p2 and p0 still proliferate.
  let gPr0 := addPermanent g0 bearA p0 p0
  let prBearId := (gPr0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let gPr0 := gPr0.putCountersCore prBearId .plusOnePlusOne 1 (cause := some testCause)
  let prolifEff : Effect := { body := .player (.proliferate (.matching .anyPlayer .any) (.const 1) none) }
  let gPrP1 := gPr0.applyEffect p1 prolifEff #[]
  let prP1Ok := match gPrP1.pending with | .chooseProliferate q 1 => q == p1 | _ => false
  let gPrP2 := mustApply gPrP1 p1 .concede
  let prP2Ok := match gPrP2.pending with | .chooseProliferate q 1 => q == p2 | _ => false
  let gPrP0 := mustApply gPrP2 p2 (.targets #[.permanent prBearId])
  let prP0Ok := match gPrP0.pending with | .chooseProliferate q 1 => q == p0 | _ => false
  let gPrDone := mustApply gPrP0 p0 (.targets #[.permanent prBearId])
  let prolifOk :=
    prP1Ok && prP2Ok && prP0Ok &&
    gPrDone.pending == .none &&
    (gPrDone.object! prBearId).status.counterCount .plusOnePlusOne == 3
  mustHold "p31_controllerConcedeDuringMultiPlayerLoops" (scryOk && survOk && prolifOk) &&
  mustHold "p31_controllerConcedeDuringMultiPlayerLoops.replay"
    (replayOk #[gScryP1, gScryP2, gScryP0, gScryDone, gSurvP1, gSurvP2, gSurvP0, gSurvDone, gPrP1, gPrP2, gPrP0, gPrDone])

#guard
  -- 11. Multi-player `.discover` inside `.bind` unions per-player discovered hit IDs
  --     (excluding missed exiles) across all players instead of keeping only the last player's hit.
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0
  let g0 := clearLibrary (clearLibrary (clearLibrary g0 p0) p1) p2
  -- p1 discovers elfA (MV 1) after 2 misses (bigOgre MV 6, landA MV 0);
  -- p2 discovers bearB (MV 2) after 1 miss (landB MV 0);
  -- p0 discovers elfB (MV 1) with 0 misses.
  -- Bound step objects must be all 3 hits (count = 3, sum MV = 1 + 2 + 1 = 4, excluding bigOgre MV 6).
  let g0 := pushOnTopOfLibrary g0 p1 #[elfA, landA, bigOgre]
  let g0 := pushOnTopOfLibrary g0 p2 #[bearB, landB]
  let g0 := pushOnTopOfLibrary g0 p0 #[elfB]
  let p0Life0 := (g0.player p0).life
  let p2Life0 := (g0.player p2).life
  let boundDiscEff : Effect := {
    body := .bind ⟨0⟩ (.player (.discover (.matching .anyPlayer .any) (.const 2)))
      (.seq #[
        .life (.gain .you (.count (.stepObjects ⟨0⟩))),
        .life (.gain (.ownerOf (.inZones { zones := #[.hand], owner := .any } (.named (.literal bearB.name))))
          (.aggregate .sum (.stat .manaValue) (.stepObjects ⟨0⟩)))
      ])
  }
  let gP1Cast := g0.applyEffect p0 boundDiscEff #[]
  let gP1Rand := mustApplyRaw gP1Cast p1 .decline
  let p1Missed :=
    match gP1Rand.pending with
    | .resolveRandom (.orderInto ids (.library _) _) => ids
    | _ => #[]
  let gP2Cast := mustApplyRaw gP1Rand p1 (.supplyOrder p1Missed)
  let gP0Cast := mustApplyRaw gP2Cast p2 .decline
  let gDone := mustApplyRaw gP0Cast p0 .decline
  let ok :=
    gDone.pending == .none &&
    (gDone.player p0).life == p0Life0 + 3 &&
    (gDone.player p2).life == p2Life0 + 4
  mustHold "p31_multiPlayerDiscoverBindUnionHits" ok &&
  mustHold "p31_multiPlayerDiscoverBindUnionHits.replay"
    (replayOk #[gP1Cast, gP1Rand, gP2Cast, gP0Cast, gDone])

end Part31G1

end Phase31Regressions

end Mtg.Engine.EventTests.Shard2

-- Merged from Part28l.lean
namespace Mtg.Engine.EventTests.Shard3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/- ### Phase 32 Regressions (Defect #39): APNAP pause-safe `.flipCoin`/`.rollDie`,
departed-chooser `[.payAnyLife]`, `InspectAction.sequentialPicks` chooser/rest preservation,
CR 616.1 pause-safe multi-spell `.counterStack`, departure-safe `RandomRequest.chooseIndex`
leave redirects, and non-stranding aborted-proposal / `.chooseAdditionalSacrifice` /
`.assistPlayer` leave-redirect & `isProposalPromptFor` cleanup -/
section Phase32Regressions

namespace Part32G1

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩

private def g3Base : Game :=
  ((emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2).beginStep .precombatMain).change (.priority p0)

private def g2Base : Game :=
  ((emptyHand (emptyHand miniAfterDraw p0) p1).beginStep .precombatMain).change (.priority p0)

private def bearA : CardDef := creature "P32 Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P32 Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def elfA : CardDef := creature "P32 Elf A" (ManaCost.ofGeneric 1) #[.elf] 1 1
private def landA : CardDef := { name := "P32 Plains", supertypes := #[.basic], types := #[.land], subtypes := #[.plains] }
private def landB : CardDef := { name := "P32 Island", supertypes := #[.basic], types := #[.land], subtypes := #[.island] }

private def mustApplyRaw (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Part32 apply failed: {e}"

private def withTurnOf (g : Game) (p : PlayerId) : Game :=
  g.record (GameEvent.turnBegan (g.turnNumber + 1) p false (cause := some (.gameRule .stepAdvance)))

private def clearLibrary (g : Game) (p : PlayerId) : Game :=
  (g.player p).library.foldl (fun g id => (g.move id .exile none (cause := some testCause)).1) g

private def pushOnTopOfLibrary (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
  cards.foldl (fun g c => insertObject g c p (.library p)) g

private def mustSupplyIndex (g : Game) (i : Nat) : Game :=
  match g.supplyIndex i with
  | .ok g' => g'
  | .error e => panic! s!"Part32 supplyIndex {i} failed: {e}"

private def curseAuraDef (name : String) : CardDef := {
  name
  manaCost := ManaCost.ofGeneric 2
  types := #[.enchantment]
  subtypes := #[.aura]
  staticAbilities := #[.enchantRestriction { domain := .player .any }]
}

private def twoPlayerTargets : TargetSpec := {
  slots := #[{ domain := .player .any }, { domain := .player .any }]
}

#guard
  -- 1. `.flipCoin` and `.rollDie`:
  --    (a) Empty `whoExpr` returns `{ succeeded := false }` without defaulting to `ctx.controller`
  --        or opening `Pending.resolveRandom (.chooseIndex _)`.
  --    (b) 3-player APNAP order on non-seat-0 active player (`p1 -> p2 -> p0`) for both
  --        `.flipCoin` and `.rollDie`.
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0
  let noPlayer : PlayerExpr := .matching .anyPlayer .isMonarch
  let emptyFlipEff : Effect := {
    body := .bind ⟨0⟩ (.player (.flipCoin noPlayer))
      (.ifCond (.stepSucceeded ⟨0⟩) (.life (.gain .you (.const 5))) (.life (.gain .you (.const 1))))
  }
  let emptyRollEff : Effect := {
    body := .bind ⟨0⟩ (.player (.rollDie noPlayer 6))
      (.ifCond (.stepSucceeded ⟨0⟩) (.life (.gain .you (.const 5))) (.life (.gain .you (.const 1))))
  }
  let gEmptyFlip := g0.applyEffect p0 emptyFlipEff #[]
  let gEmptyRoll := g0.applyEffect p0 emptyRollEff #[]
  let emptyOk :=
    gEmptyFlip.pending == .none &&
    (gEmptyFlip.player p0).life == (g0.player p0).life + 1 &&
    gEmptyRoll.pending == .none &&
    (gEmptyRoll.player p0).life == (g0.player p0).life + 1
  -- (b1) Multi-player `.flipCoin` in APNAP order (p1 wins, p2 loses, p0 wins):
  let multiFlipEff : Effect := {
    body := .player (.flipCoin (.matching .anyPlayer .any))
  }
  let gFlip1 := g0.applyEffect p0 multiFlipEff #[]
  let flip1Ok :=
    gFlip1.pending == .resolveRandom (.chooseIndex 2) &&
    gFlip1.afterRandom == .continueInterpreter p1
  let gFlip2 := mustSupplyIndex gFlip1 0 -- p1 wins
  let flip2Ok :=
    gFlip2.pending == .resolveRandom (.chooseIndex 2) &&
    gFlip2.afterRandom == .continueInterpreter p2
  let gFlip3 := mustSupplyIndex gFlip2 1 -- p2 loses
  let flip3Ok :=
    gFlip3.pending == .resolveRandom (.chooseIndex 2) &&
    gFlip3.afterRandom == .continueInterpreter p0
  let gFlipDone := mustSupplyIndex gFlip3 0 -- p0 wins
  let flipLogs := gFlipDone.log.extract g0.log.size gFlipDone.log.size
  let flipApnapOk :=
    flip1Ok && flip2Ok && flip3Ok &&
    gFlipDone.pending == .none &&
    flipLogs.size == 3 &&
    mentions flipLogs[0]! s!"{(g0.player p1).name} flips a coin and wins" &&
    mentions flipLogs[1]! s!"{(g0.player p2).name} flips a coin and loses" &&
    mentions flipLogs[2]! s!"{(g0.player p0).name} flips a coin and wins"
  -- (b2) Multi-player `.rollDie` in APNAP order (p1 rolls 4, p2 rolls 1, p0 rolls 6):
  let multiRollEff : Effect := {
    body := .player (.rollDie (.matching .anyPlayer .any) 6)
  }
  let gRoll1 := g0.applyEffect p0 multiRollEff #[]
  let roll1Ok :=
    gRoll1.pending == .resolveRandom (.chooseIndex 6) &&
    gRoll1.afterRandom == .continueInterpreter p1
  let gRoll2 := mustSupplyIndex gRoll1 3 -- p1 rolls 4
  let roll2Ok :=
    gRoll2.pending == .resolveRandom (.chooseIndex 6) &&
    gRoll2.afterRandom == .continueInterpreter p2
  let gRoll3 := mustSupplyIndex gRoll2 0 -- p2 rolls 1
  let roll3Ok :=
    gRoll3.pending == .resolveRandom (.chooseIndex 6) &&
    gRoll3.afterRandom == .continueInterpreter p0
  let gRollDone := mustSupplyIndex gRoll3 5 -- p0 rolls 6
  let rollLogs := gRollDone.log.extract g0.log.size gRollDone.log.size
  let rollApnapOk :=
    roll1Ok && roll2Ok && roll3Ok &&
    gRollDone.pending == .none &&
    rollLogs.size == 3 &&
    mentions rollLogs[0]! s!"{(g0.player p1).name} rolls a 6-sided die and gets 4" &&
    mentions rollLogs[1]! s!"{(g0.player p2).name} rolls a 6-sided die and gets 1" &&
    mentions rollLogs[2]! s!"{(g0.player p0).name} rolls a 6-sided die and gets 6"
  mustHold "p32_flipRollEmptyAndApnap" (emptyOk && flipApnapOk && rollApnapOk) &&
  mustHold "p32_flipRollEmptyAndApnap.replay"
    (replayOk #[gEmptyFlip, gEmptyRoll, gFlip1, gFlip2, gFlip3, gFlipDone, gRoll1, gRoll2, gRoll3, gRollDone])

#guard
  -- 2. Departed active flipper/roller during `.flipCoin` and `.rollDie`:
  --    (a) Controller `p1` is ALSO the active flipper/roller and concedes mid-flip/mid-roll:
  --        `p1`'s `.afterRandomIndex` is dropped without resolving/logging `p1`, and remaining
  --        living players (`p2`, `p0`) still flip/roll in APNAP order.
  --    (b) Single-player `.flipCoin` / `.rollDie` for non-controller `p2` (controlled by `p0`):
  --        when `p2` concedes, `.chooseIndex`/`.afterRandom` clear and `.afterRandomIndex` is
  --        dropped without resolving/logging `p2`.
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0
  let multiFlipEff : Effect := { body := .player (.flipCoin (.matching .anyPlayer .any)) }
  let gF1 := g0.applyEffect p1 multiFlipEff #[]
  let gF2 := mustApplyRaw gF1 p1 .concede
  let f2Ok :=
    gF2.pending == .resolveRandom (.chooseIndex 2) &&
    gF2.afterRandom == .continueInterpreter p2 &&
    !(gF2.log.extract g0.log.size gF2.log.size).any (fun s => mentions s "flips a coin")
  let gF3 := mustSupplyIndex gF2 0
  let f3Ok :=
    gF3.pending == .resolveRandom (.chooseIndex 2) &&
    gF3.afterRandom == .continueInterpreter p0
  let gFDone := mustSupplyIndex gF3 1
  let fLogs := (gFDone.log.extract g0.log.size gFDone.log.size).filter (fun s => mentions s "flips a coin")
  let flipConcedeOk :=
    f2Ok && f3Ok && gFDone.pending == .none &&
    fLogs.size == 2 &&
    mentions fLogs[0]! (g0.player p2).name &&
    mentions fLogs[1]! (g0.player p0).name
  -- Same for `.rollDie`:
  let multiRollEff : Effect := { body := .player (.rollDie (.matching .anyPlayer .any) 6) }
  let gR1 := g0.applyEffect p1 multiRollEff #[]
  let gR2 := mustApplyRaw gR1 p1 .concede
  let r2Ok :=
    gR2.pending == .resolveRandom (.chooseIndex 6) &&
    gR2.afterRandom == .continueInterpreter p2 &&
    !(gR2.log.extract g0.log.size gR2.log.size).any (fun s => mentions s "rolls a 6-sided die")
  let gR3 := mustSupplyIndex gR2 2
  let gRDone := mustSupplyIndex gR3 4
  let rLogs := (gRDone.log.extract g0.log.size gRDone.log.size).filter (fun s => mentions s "rolls a 6-sided die")
  let rollConcedeOk :=
    r2Ok && gRDone.pending == .none &&
    rLogs.size == 2 &&
    mentions rLogs[0]! (g0.player p2).name &&
    mentions rLogs[1]! (g0.player p0).name
  -- (b) Non-controller `p2` concedes during single-player `.flipCoin` / `.rollDie`:
  let p2OnlyFlip : Effect := {
    targets := .player
    body := .player (.flipCoin (.target 0))
  }
  let p2OnlyRoll : Effect := {
    targets := .player
    body := .player (.rollDie (.target 0) 6)
  }
  let gSingleF1 := g0.applyEffect p0 p2OnlyFlip #[.player p2]
  let gSingleFDone := mustApplyRaw gSingleF1 p2 .concede
  let gSingleR1 := g0.applyEffect p0 p2OnlyRoll #[.player p2]
  let gSingleRDone := mustApplyRaw gSingleR1 p2 .concede
  let singleConcedeOk :=
    gSingleFDone.pending == .none &&
    gSingleFDone.afterRandom == .none &&
    !(gSingleFDone.log.extract g0.log.size gSingleFDone.log.size).any (fun s => mentions s "flips a coin") &&
    gSingleRDone.pending == .none &&
    gSingleRDone.afterRandom == .none &&
    !(gSingleRDone.log.extract g0.log.size gSingleRDone.log.size).any (fun s => mentions s "rolls a 6-sided die")
  mustHold "p32_departedFlipperRoller" (flipConcedeOk && rollConcedeOk && singleConcedeOk) &&
  mustHold "p32_departedFlipperRoller.replay"
    (replayOk #[gF1, gF2, gF3, gFDone, gR1, gR2, gR3, gRDone, gSingleF1, gSingleFDone, gSingleR1, gSingleRDone])

#guard
  -- 3. Departed-chooser `[.payAnyLife]` in `stepInterpOptionalWithCost`:
  --    must NOT open `.resolutionChoice chooser (.chooseOption (.payLifeAmount ..))`;
  --    instead runs `onNo` (preserving trailing `.seq` instructions) or skips cleanly when `onNo == .noop`.
  --    (Two-player target spec keeps the effect resolving under CR 608.2b because target 1 `p0` is still legal.)
  let gGone := mustApplyRaw g3Base p2 .concede
  let p0Life0 := (gGone.player p0).life
  let payAnyWithOnNo : Effect := {
    targets := twoPlayerTargets
    body := .seq #[
      .optional (.target 0) (some (CostSpec.ofItems #[.payAnyLife]))
        (.life (.gain .you (.const 10))) (.life (.gain .you (.const 2))),
      .life (.gain .you (.const 3))
    ]
  }
  let payAnyNoop : Effect := {
    targets := twoPlayerTargets
    body := .seq #[
      .optional (.target 0) (some (CostSpec.ofItems #[.payAnyLife]))
        (.life (.gain .you (.const 10))) .noop,
      .life (.gain .you (.const 4))
    ]
  }
  let gRes1 := gGone.applyEffect p0 payAnyWithOnNo #[.player p2, .player p0]
  let gRes2 := gGone.applyEffect p0 payAnyNoop #[.player p2, .player p0]
  let ok :=
    gRes1.pending == .none &&
    (gRes1.player p0).life == p0Life0 + 5 &&
    gRes2.pending == .none &&
    (gRes2.player p0).life == p0Life0 + 4
  mustHold "p32_departedChooserPayAnyLife" ok &&
  mustHold "p32_departedChooserPayAnyLife.replay" (replayOk #[gGone, gRes1, gRes2])

#guard
  -- 4. `InspectAction.sequentialPicks`:
  --    (a) Distinct `chooser != ctx.controller` is preserved across `sequentialPickStep`
  --        (pick 0 AND pick 1 both prompt `p1`, not `p0`).
  --    (b) Departed chooser (`liveRem.size > 1`) does not prompt departed `p2` and places
  --        remaining inspected cards via `rest`.
  --    (c) `revealUntil` with `.sequentialPicks` and `liveRem.size > 1` places non-hit revealed
  --        cards via `restContsFor liveRem` instead of silently dropping them.
  let g0 := clearLibrary g3Base p0
  let g0 := pushOnTopOfLibrary g0 p0 #[bearA, bearB, elfA]
  let picksSpec : InspectAction :=
    .sequentialPicks #[(.hand .owner, {}), (.graveyard, {})]
  -- (a) Distinct chooser `p1` while `p0` controls the effect:
  let distinctEff : Effect := {
    targets := twoPlayerTargets
    body := .player (.inspectLibrary {
      source := .topCards .you (.const 3) false
      action := picksSpec
      rest := .exile
      chooser := .target 0
    })
  }
  let gPick0 := g0.applyEffect p0 distinctEff #[.player p1, .player p0]
  let (pick0Ok, pick0Card) :=
    match gPick0.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      (q == p1 && spec.candidates.size == 3, spec.candidates[0]!)
    | _ => (false, ⟨0⟩)
  let gPick1 := mustApply gPick0 p1 (.choosePermanents #[pick0Card])
  let (pick1Ok, pick1Card) :=
    match gPick1.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      (q == p1 && spec.candidates.size == 2, spec.candidates[0]!)
    | _ => (false, ⟨0⟩)
  let gPickDone := mustApply gPick1 p1 (.choosePermanents #[pick1Card])
  let distinctOk :=
    pick0Ok && pick1Ok &&
    gPickDone.pending == .none &&
    (gPickDone.player p0).hand.contains (gPickDone.followMoved pick0Card) &&
    (gPickDone.player p0).graveyard.contains (gPickDone.followMoved pick1Card) &&
    (gPickDone.objects.filter (fun o => o.zone == .exile && o.owner == p0)).size >= 1
  -- (b) Already-departed chooser `p2` with `liveRem.size == 3 > 1` (target 1 keeps effect legal):
  let gGone := mustApplyRaw g0 p2 .concede
  let gDepPick := gGone.applyEffect p0 distinctEff #[.player p2, .player p0]
  let departedChooserOk :=
    gDepPick.pending == .none &&
    (gDepPick.player p0).library.isEmpty &&
    (gDepPick.objects.filter (fun o => o.zone == .exile &&
      (o.name == bearA.name || o.name == bearB.name || o.name == elfA.name))).size == 3
  -- (c) `revealUntil` 2 creatures with 2 non-hit lands (`landA`, `landB`) interleaved:
  --     top-to-bottom library order: `landA`, `bearA`, `landB`, `bearB` (pushed bottom-up).
  let gRev0 := clearLibrary g2Base p0
  let gRev0 := pushOnTopOfLibrary gRev0 p0 #[bearB, landB, bearA, landA]
  let revUntilEff : Effect := {
    body := .player (.inspectLibrary {
      source := .revealUntil .you (.hasType .creature) (.const 2)
      action := .sequentialPicks #[(.hand .owner, {}), (.exile, {})]
      rest := .graveyard
      chooser := .you
    })
  }
  let gRevP0 := gRev0.applyEffect p0 revUntilEff #[]
  let (revP0Ok, revHit0) :=
    match gRevP0.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      (q == p0 && spec.candidates.size == 2, spec.candidates[0]!)
    | _ => (false, ⟨0⟩)
  let gRevDone := mustApply gRevP0 p0 (.choosePermanents #[revHit0])
  let gyNames := (gRevDone.player p0).graveyard.filterMap (fun id => (gRevDone.findObject? id).map (·.name))
  let revUntilOk :=
    revP0Ok &&
    gRevDone.pending == .none &&
    (gRevDone.player p0).hand.contains (gRevDone.followMoved revHit0) &&
    gyNames.contains landA.name &&
    gyNames.contains landB.name
  mustHold "p32_sequentialPicksChooserAndRest" (distinctOk && departedChooserOk && revUntilOk) &&
  mustHold "p32_sequentialPicksChooserAndRest.replay"
    (replayOk #[gPick0, gPick1, gPickDone, gDepPick, gRevP0, gRevDone])

#guard
  -- 5. Multi-spell `.counterStack` (`ifMatchingToBattlefield? = some (.hasType .creature)`)
  --    under CR 616.1 ETB replacement pause:
  --    when spell 1 triggers `Pending.chooseReplacement`, spell 2 stays on the stack until
  --    spell 1's replacement resolves, then spell 2 pauses for its own replacement and enters cleanly.
  let counterBearA : CardDef := {
    bearA with
    name := "P32 Counter Bear A"
    staticAbilities := #[.replacement none (.entersWithCounters .self .plusOnePlusOne (.const 1))]
  }
  let counterBearB : CardDef := {
    bearB with
    name := "P32 Counter Bear B"
    staticAbilities := #[.replacement none (.entersWithCounters .self .plusOnePlusOne (.const 1))]
  }
  let ridAdd : ReplacementId := { kind := .extraPlusOneCounter, object := some ⟨9101⟩, counterKind := some .plusOnePlusOne }
  let ridMult : ReplacementId := { kind := .multiplyCountersPut, object := some ⟨9102⟩, counterKind := some .plusOnePlusOne }
  let g0 :=
    (g2Base.createEffect (.replacement {
        id := ridAdd, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := ridMult, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut none (some .plusOnePlusOne) 0 2 }) (cause := some testCause)
  let g0 := insertObject (insertObject g0 counterBearA p1 .stack) counterBearB p1 .stack
  let spellA := (g0.objects.find? (·.name == counterBearA.name)).get!.id
  let spellB := (g0.objects.find? (·.name == counterBearB.name)).get!.id
  let g0 := g0.changes #[
    .pushStack { objectId := spellA, controller := p1, targets := #[] },
    .pushStack { objectId := spellB, controller := p1, targets := #[] }
  ]
  let counterToBfEff : Effect := {
    body := .stack (.counterStack
      (.inZones { zones := #[.stack], owner := .any } .anyObject)
      (ifMatchingToBattlefield? := some (.hasType .creature)))
  }
  let gPause1 := g0.applyEffect p0 counterToBfEff #[]
  -- Spell 1 paused on CR 616.1; spell 2 must STILL be on the stack (not moved onto battlefield)!
  let pause1Ok :=
    (match gPause1.pending with
     | .chooseReplacement q cs => q == p0 && cs.contains ridAdd && cs.contains ridMult
     | _ => false) &&
    (gPause1.permanentsOf p0).isEmpty &&
    gPause1.stack.any (·.objectId == spellB)
  -- Resolve spell 1 with `+1` first -> `(1 + 1) * 2 = 4` counters; spell 2 now pauses!
  let gPause2 := mustApply gPause1 p0 (.chooseReplacement ridAdd)
  let pause2Ok :=
    (match gPause2.pending with
     | .chooseReplacement q cs => q == p0 && cs.contains ridAdd && cs.contains ridMult
     | _ => false) &&
    (gPause2.permanentsOf p0).any (fun o =>
      o.name == counterBearA.name && o.status.counterCount .plusOnePlusOne == 4) &&
    !(gPause2.permanentsOf p0).any (·.name == counterBearB.name)
  -- Resolve spell 2 with `×2` first -> `(1 * 2) + 1 = 3` counters!
  let gDone := mustApply gPause2 p0 (.chooseReplacement ridMult)
  let doneOk :=
    gDone.pending == .none &&
    gDone.stack.isEmpty &&
    (gDone.permanentsOf p0).any (fun o =>
      o.name == counterBearA.name && o.status.counterCount .plusOnePlusOne == 4) &&
    (gDone.permanentsOf p0).any (fun o =>
      o.name == counterBearB.name && o.status.counterCount .plusOnePlusOne == 3)
  mustHold "p32_multiSpellCounterStackPauseSafe" (pause1Ok && pause2Ok && doneOk) &&
  mustHold "p32_multiSpellCounterStackPauseSafe.replay" (replayOk #[gPause1, gPause2, gDone])

#guard
  -- 6. `RandomRequest.chooseIndex` departure during `RandomIndexAction.attachAuraToRandomPlayer`:
  --    (a) 3 -> 2 living legal players rewrites `.afterRandomIndex` `legalPlayers` & `.chooseIndex 2`
  --        (and restores it cleanly across `runTrampolineLoop` even while `afterRandom != .none`);
  --    (b) 2 -> 1 living legal player auto-attaches to sole remaining player without leaving `.chooseIndex` open;
  --    (c) Departing Aura owner skips `attId` and continues to `restAtts`.
  let aura1Def := curseAuraDef "P32 Curse One"
  let aura2Def := curseAuraDef "P32 Curse Two"
  let attachAllEff : Effect := {
    body := .permanent (.attachToPlayer
      (.inZones .battlefield (.all #[.hasType .enchantment, .hasSubtype (.literal .aura)]))
      (.matching .anyPlayer .any) (atRandom := true))
  }
  -- (a) 3 -> 2 living legal players: `aura1` starts attached to `p0` so post-departure SBA does not remove it
  let gA0 := addPermanent g3Base aura1Def p0 p0
  let aura1Id := (gA0.permanentsOf p0).find? (·.name == aura1Def.name) |>.get!.id
  let gA0 := gA0.attachAuraToPlayer (gA0.object! aura1Id) p0 (cause := some testCause)
  let gA3 := gA0.applyEffect p0 attachAllEff #[]
  let a3Ok := gA3.pending == .resolveRandom (.chooseIndex 3)
  let gA2 := mustApplyRaw gA3 p1 .concede
  let a2Ok := gA2.pending == .resolveRandom (.chooseIndex 2)
  let gA2Pick1 := mustSupplyIndex gA2 1
  let a2Pick1Ok :=
    gA2Pick1.pending == .none &&
    (gA2Pick1.findObject? aura1Id).any (·.attachedToPlayer == some p2)
  -- (b) 2 -> 1 living legal player (`opponents` = `[p1, p2]`): `p1` concedes -> auto-attaches to `p2`!
  let attachOppEff : Effect := {
    body := .permanent (.attachToPlayer
      (.inZones .battlefield (.all #[.hasType .enchantment, .hasSubtype (.literal .aura)]))
      .opponents (atRandom := true))
  }
  let gB2 := gA0.applyEffect p0 attachOppEff #[]
  let b2Ok := gB2.pending == .resolveRandom (.chooseIndex 2)
  let gB1 := mustApplyRaw gB2 p1 .concede
  let b1Ok :=
    !gB1.over &&
    gB1.pending == .none &&
    (gB1.findObject? aura1Id).any (·.attachedToPlayer == some p2)
  -- (c) `aura1` owned by `p1` + `aura2` owned by `p0` (attached to `p0`) in `restAtts`:
  --     when `p1` concedes during `aura1`'s `.chooseIndex`, `aura1` leaves and `restAtts`
  --     continues to `aura2` (opening `.chooseIndex 2` for `[p0, p2]`, and `supplyIndex 1`
  --     attaches `aura2` to `p2`)!
  let gC0 := addPermanent (addPermanent g3Base aura1Def p1 p1) aura2Def p0 p0
  let aura1CId := (gC0.permanentsOf p1).find? (·.name == aura1Def.name) |>.get!.id
  let aura2Id := (gC0.permanentsOf p0).find? (·.name == aura2Def.name) |>.get!.id
  let gC0 := gC0.attachAuraToPlayer (gC0.object! aura1CId) p0 (cause := some testCause)
  let gC0 := gC0.attachAuraToPlayer (gC0.object! aura2Id) p0 (cause := some testCause)
  let gC1 := gC0.applyEffect p0 attachAllEff #[]
  let gC2 := mustApplyRaw gC1 p1 .concede
  let c2Ok := gC2.pending == .resolveRandom (.chooseIndex 2)
  let gCDone := mustSupplyIndex gC2 1
  let cDoneOk :=
    gCDone.pending == .none &&
    (gCDone.findObject? aura2Id).any (·.attachedToPlayer == some p2)
  -- (d) Resolving controller `p0` concedes while `p0`'s `aura1` is current and `p1`'s `aura2`
  --     is in `restAtts`: `aura1` leaves, `skipAttachAura` walks `restAtts` to `aura2`, opening
  --     `.chooseIndex 2` for `[p1, p2]`, and `supplyIndex 1` attaches `aura2` to `p2`.
  let gD0 := addPermanent (addPermanent g3Base aura1Def p0 p0) aura2Def p1 p1
  let aura1DId := (gD0.permanentsOf p0).find? (·.name == aura1Def.name) |>.get!.id
  let aura2DId := (gD0.permanentsOf p1).find? (·.name == aura2Def.name) |>.get!.id
  let gD0 := gD0.attachAuraToPlayer (gD0.object! aura1DId) p1 (cause := some testCause)
  let gD0 := gD0.attachAuraToPlayer (gD0.object! aura2DId) p1 (cause := some testCause)
  let gD1 := gD0.applyEffect p0 attachAllEff #[]
  let gD2 := mustApplyRaw gD1 p0 .concede
  let d2Ok := gD2.pending == .resolveRandom (.chooseIndex 2)
  let gDDone := mustSupplyIndex gD2 1
  let dDoneOk :=
    gDDone.pending == .none &&
    (gDDone.findObject? aura2DId).any (·.attachedToPlayer == some p2)
  -- (e) Resolving controller `p0` concedes while `p1`'s `aura1` is STILL on the battlefield
  --     and `p2`'s `aura2` is in `restAtts`: `aura1`'s `legalPlayers` is re-filtered to `[p1, p2]`
  --     (`.chooseIndex 2`), `supplyIndex 1` attaches `aura1` to `p2` and opens `.chooseIndex 2`
  --     for `aura2`, and `supplyIndex 0` attaches `aura2` to `p1`.
  let gE0 := addPermanent (addPermanent g3Base aura1Def p1 p1) aura2Def p2 p2
  let aura1EId := (gE0.permanentsOf p1).find? (·.name == aura1Def.name) |>.get!.id
  let aura2EId := (gE0.permanentsOf p2).find? (·.name == aura2Def.name) |>.get!.id
  let gE0 := gE0.attachAuraToPlayer (gE0.object! aura1EId) p1 (cause := some testCause)
  let gE0 := gE0.attachAuraToPlayer (gE0.object! aura2EId) p2 (cause := some testCause)
  let gE1 := gE0.applyEffect p0 attachAllEff #[]
  let gE2 := mustApplyRaw gE1 p0 .concede
  let e2Ok := gE2.pending == .resolveRandom (.chooseIndex 2)
  let gE3 := mustSupplyIndex gE2 1
  let e3Ok :=
    gE3.pending == .resolveRandom (.chooseIndex 2) &&
    (gE3.findObject? aura1EId).any (·.attachedToPlayer == some p2)
  let gEDone := mustSupplyIndex gE3 0
  let eDoneOk :=
    gEDone.pending == .none &&
    (gEDone.findObject? aura1EId).any (·.attachedToPlayer == some p2) &&
    (gEDone.findObject? aura2EId).any (·.attachedToPlayer == some p1)
  mustHold "p32_chooseIndexAttachAuraRedirect"
    (a3Ok && a2Ok && a2Pick1Ok && b2Ok && b1Ok && c2Ok && cDoneOk &&
      d2Ok && dDoneOk && e2Ok && e3Ok && eDoneOk) &&
  mustHold "p32_chooseIndexAttachAuraRedirect.replay"
    (replayOk #[gA3, gA2, gA2Pick1, gB2, gB1, gC1, gC2, gCDone, gD1, gD2, gDDone, gE1, gE2, gE3, gEDone])

#guard
  -- 7. `.chooseAdditionalSacrifice` when a departing opponent owns caster's sole candidate permanent:
  --    must set `additionalSacrificeAnnounced := true` / `additionalSacrificeIds := #[]` and
  --    continue the CR 601.2b–g ladder past `.afterAdditionalCost` (into `.chooseKicker p0`)
  --    instead of stranding `g.proposedSpell` with `g.pending == .none`.
  let dargoKickerDef : CardDef := {
    name := "P32 Dargo Kicker"
    manaCost := ManaCost.ofGeneric 2
    types := #[.sorcery]
    keywords := #[.kicker (CostSpec.ofMana (ManaCost.ofGeneric 1))]
    spellAbility := some {
      effect := Effect.gainLife 1
      additionalCosts := #[{
        cost := CostSpec.ofItems #[.sacrifice .anyNumber (.filter (.hasType .creature))]
        optional := true
      }]
    }
  }
  -- `p0` controls a creature OWNED by `p1` (stolen via Layer 2 control effect):
  let g0 := addPermanent (insertObject g3Base dargoKickerDef p0 (.hand p0)) bearA p1 p1
  let stolenBearId := (g0.permanentsOf p1)[0]!.id
  let g0 := g0.createEffect (.layered (.objects #[stolenBearId]) (.control p0) .indefinite) (cause := some testCause)
  let spellHandId := (g0.player p0).hand.back!
  let gPrompt := mustApply g0 p0 (.cast spellHandId)
  let promptOk :=
    match gPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 &&
      spec.candidates == #[stolenBearId] &&
      (match spec.action with | .chooseAdditionalSacrifice _ => true | _ => false)
    | _ => false
  -- `p1` concedes: `stolenBearId` leaves the game -> candidates become empty ->
  -- proposal advances past `.afterAdditionalCost` to `.chooseKicker p0`!
  let gAfterLeave := mustApplyRaw gPrompt p1 .concede
  let afterLeaveOk :=
    gAfterLeave.pending == .chooseKicker p0 &&
    gAfterLeave.proposedSpell.any fun prop =>
      prop.additionalSacrificeAnnounced && prop.additionalSacrificeIds.isEmpty
  mustHold "p32_chooseAdditionalSacrificeSoleCandidateLeaves" (promptOk && afterLeaveOk) &&
  mustHold "p32_chooseAdditionalSacrificeSoleCandidateLeaves.replay" (replayOk #[gPrompt, gAfterLeave])

#guard
  -- 8. Non-rewind aborted-proposal cleanup: caster `p0` leaves while Assist helper `p1`
  --    is in `.assistManaWindow` OR `.assistPay _` -> clears `g.pending` and `g.proposedSpell`
  --    without stranding helper `p1`'s prompt!
  let assistSpellDef : CardDef := {
    name := "P32 Assist Spell"
    manaCost := ManaCost.ofGenericAndColor 2 .red
    types := #[.sorcery]
    keywords := #[.assist]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let g0 := insertObject g3Base assistSpellDef p0 (.hand p0)
  let spellId := (g0.player p0).hand.back!
  let gChooseHelper := mustApply g0 p0 (.cast spellId)
  let gHelperMW := mustApply gChooseHelper p0 (.chooseMode 0) -- choose p1
  let mwOpen := gHelperMW.pending == .resolutionChoice p1 (.chooseOption .assistManaWindow)
  -- Case A: caster `p0` concedes during helper `p1`'s `.assistManaWindow`
  let gAbortMW := mustApplyRaw gHelperMW p0 .concede
  let abortMwOk := gAbortMW.pending == .none && gAbortMW.proposedSpell.isNone
  -- Case B: helper finishes mana window, caster finishes 601.2g -> `.assistPay 2`, then caster `p0` concedes
  let gCasterMW := mustApply gHelperMW p1 .decline
  let gHelperPay := mustApply gCasterMW p0 .pay
  let payOpen :=
    match gHelperPay.pending with
    | .resolutionChoice q (.chooseOption (.assistPay _)) => q == p1
    | _ => false
  let gAbortPay := mustApplyRaw gHelperPay p0 .concede
  let abortPayOk := gAbortPay.pending == .none && gAbortPay.proposedSpell.isNone
  mustHold "p32_nonRewindAbortAssistHelperPrompts" (mwOpen && abortMwOk && payOpen && abortPayOk) &&
  mustHold "p32_nonRewindAbortAssistHelperPrompts.replay"
    (replayOk #[gChooseHelper, gHelperMW, gAbortMW, gCasterMW, gHelperPay, gAbortPay])

#guard
  -- 9. Rewind aborted-proposal cleanup: card owner `p1` leaves while living caster `p0` is in
  --    (a) `.flashbackCost`, (b) `.graveyardCastPermission`, (c) `.assistPlayer`,
  --    (d) `.chooseAdditionalSacrifice`, or (e) `.phyrexian` ->
  --    rewinds cleanly (`proposedSpell == none`, `pending == none`) without restoring the stale prompt!
  let grantPlay (g : Game) (cid : ObjectId) : Game :=
    g.createEffect (.playPermission cid { player := p0 }) (cause := some testCause)
  -- Helper: start a real `proposalScope` for a card owned by `p1` cast from exile by `p0`
  let assistDef : CardDef := {
    name := "P32 Stolen Assist"
    manaCost := ManaCost.ofGenericAndColor 2 .red
    types := #[.sorcery]
    keywords := #[.assist]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gAs0 := insertObject g3Base assistDef p1 .exile
  let asCid := (gAs0.objects.find? (·.name == assistDef.name)).get!.id
  let gAs0 := grantPlay gAs0 asCid
  let gAsPrompt := mustApply gAs0 p0 (.cast asCid)
  let asPromptOk :=
    match gAsPrompt.pending with
    | .resolutionChoice q (.chooseOption (.assistPlayer _)) => q == p0
    | _ => false
  -- (a) `.flashbackCost` on a `proposalScope` for `p1`-owned card
  let fbOpts := #[CostSpec.ofMana (ManaCost.ofGeneric 1), CostSpec.ofMana (ManaCost.ofGeneric 2)]
  let gFbPrompt := gAsPrompt.change (.pending (.resolutionChoice p0 (.chooseOption (.flashbackCost fbOpts))))
  let gFbRewind := mustApplyRaw gFbPrompt p1 .concede
  let fbRewindOk := gFbRewind.pending == .none && gFbRewind.proposedSpell.isNone
  -- (b) `.graveyardCastPermission` on a `proposalScope` for `p1`-owned card
  let gyOpts : Array GyCastOption := #[.flashback (CostSpec.ofMana (ManaCost.ofGeneric 1)), .escape (CostSpec.ofMana (ManaCost.ofGeneric 2))]
  let gGyPrompt := gAsPrompt.change (.pending (.resolutionChoice p0 (.chooseOption (.graveyardCastPermission gyOpts))))
  let gGyRewind := mustApplyRaw gGyPrompt p1 .concede
  let gyRewindOk := gGyRewind.pending == .none && gGyRewind.proposedSpell.isNone
  -- (c) `.assistPlayer`
  let gAsRewind := mustApplyRaw gAsPrompt p1 .concede
  let asRewindOk := asPromptOk && gAsRewind.pending == .none && gAsRewind.proposedSpell.isNone
  -- (d) `.chooseAdditionalSacrifice`: Dargo-style card owned by `p1` in exile with play permission for `p0`
  let dargoDef : CardDef := {
    name := "P32 Stolen Dargo"
    manaCost := ManaCost.ofGeneric 2
    types := #[.sorcery]
    spellAbility := some {
      effect := Effect.gainLife 1
      additionalCosts := #[{
        cost := CostSpec.ofItems #[.sacrifice .anyNumber (.filter (.hasType .creature))]
        optional := true
      }]
    }
  }
  let gSac0 := addPermanent (insertObject g3Base dargoDef p1 .exile) bearA p0 p0
  let sacCid := (gSac0.objects.find? (·.name == dargoDef.name)).get!.id
  let gSac0 := grantPlay gSac0 sacCid
  let gSacPrompt := mustApply gSac0 p0 (.cast sacCid)
  let sacPromptOk :=
    match gSacPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 && (match spec.action with | .chooseAdditionalSacrifice _ => true | _ => false)
    | _ => false
  let gSacRewind := mustApplyRaw gSacPrompt p1 .concede
  let sacRewindOk := sacPromptOk && gSacRewind.pending == .none && gSacRewind.proposedSpell.isNone
  -- (e) `.phyrexian`: Phyrexian-cost card owned by `p1` in exile with play permission for `p0`
  let phyrDef : CardDef := {
    name := "P32 Stolen Phyrexian"
    manaCost := { symbols := #[.phyrexian .red] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gPh0 := insertObject g3Base phyrDef p1 .exile
  let phCid := (gPh0.objects.find? (·.name == phyrDef.name)).get!.id
  let gPh0 := grantPlay gPh0 phCid
  let gPhPrompt := mustApply gPh0 p0 (.cast phCid)
  let phPromptOk :=
    match gPhPrompt.pending with
    | .resolutionChoice q (.chooseBool _ _ _ _ (.phyrexian _) _ _) => q == p0
    | _ => false
  let gPhRewind := mustApplyRaw gPhPrompt p1 .concede
  let phRewindOk := phPromptOk && gPhRewind.pending == .none && gPhRewind.proposedSpell.isNone
  mustHold "p32_rewindAbortedProposalPrompts"
    (fbRewindOk && gyRewindOk && asRewindOk && sacRewindOk && phRewindOk) &&
  mustHold "p32_rewindAbortedProposalPrompts.replay"
    (replayOk #[gFbPrompt, gFbRewind, gGyPrompt, gGyRewind, gAsPrompt, gAsRewind,
      gSacPrompt, gSacRewind, gPhPrompt, gPhRewind])

#guard
  -- 10. `.assistPlayer` empty candidates (`live` vs `abortedProp`) + `isProposalPromptFor`:
  --     (a) Live proposal where sole remaining Assist candidate `p1` leaves: sets assist flags
  --         and advances past `.afterPhyrexian` to `.activateManaAbilities p0` instead of stranding `proposedSpell`.
  --     (b) Aborted proposal + empty `.assistPlayer` candidates (`p1` is BOTH card owner AND sole
  --         candidate): `abortedProp` is tested FIRST -> stops cleanly (`proposedSpell == none`,
  --         `pending == none`) without continuing into payment!
  --     (c) `isProposalPromptFor` matches caster-owned prompts iff `q == caster` and matches
  --         helper-owned `.assistManaWindow` / `.assistPay _` even when `q != caster`.
  let assistDef : CardDef := {
    name := "P32 Assist Empty Cands"
    manaCost := ManaCost.ofGenericAndColor 2 .red
    types := #[.sorcery]
    keywords := #[.assist]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  -- (a) Live proposal with `cands == #[p1]` while `p2` keeps the game alive:
  let gLive0 := insertObject g3Base assistDef p0 (.hand p0)
  let liveCid := (gLive0.player p0).hand.back!
  let gLiveP := mustApply gLive0 p0 (.cast liveCid)
  let gLiveSole := gLiveP.change (.pending (.resolutionChoice p0 (.chooseOption (.assistPlayer #[p1]))))
  let gLiveAfter := mustApplyRaw gLiveSole p1 .concede
  let liveEmptyOk :=
    !gLiveAfter.over &&
    gLiveAfter.pending == .activateManaAbilities p0 &&
    gLiveAfter.proposedSpell.any fun prop =>
      prop.assistAnnounced && prop.assistedBy?.isNone && prop.assistPaymentDone
  -- (b) Aborted proposal + empty `cands'` (`p1` owns the card AND is sole candidate in `#[p1]`):
  let gAb0 := insertObject g3Base assistDef p1 .exile
  let abCid := (gAb0.objects.find? (·.name == assistDef.name)).get!.id
  let gAb0 := gAb0.createEffect (.playPermission abCid { player := p0 }) (cause := some testCause)
  let gAbP := mustApply gAb0 p0 (.cast abCid)
  let gAbSole := gAbP.change (.pending (.resolutionChoice p0 (.chooseOption (.assistPlayer #[p1]))))
  let gAbAfter := mustApplyRaw gAbSole p1 .concede
  let abortEmptyOk :=
    !gAbAfter.over &&
    gAbAfter.pending == .none &&
    gAbAfter.proposedSpell.isNone
  -- (c) `isProposalPromptFor` unit check:
  let dummySpec : ObjectChoiceSpec := {
    candidates := #[⟨1⟩]
    prompt := "sac"
    policy := .range 0 1 true
    defaultPick := .decline
    action := .chooseAdditionalSacrifice ⟨1⟩
  }
  let phyrChoice : ResolutionChoice := .chooseBool "p" none 1 .accept (.phyrexian .red) none {}
  let isPropOk :=
    isProposalPromptFor p0 (.resolutionChoice p0 (.chooseObjects dummySpec)) &&
    !isProposalPromptFor p0 (.resolutionChoice p1 (.chooseObjects dummySpec)) &&
    isProposalPromptFor p0 (.resolutionChoice p0 phyrChoice) &&
    !isProposalPromptFor p0 (.resolutionChoice p1 phyrChoice) &&
    isProposalPromptFor p0 (.resolutionChoice p0 (.chooseOption (.flashbackCost #[]))) &&
    !isProposalPromptFor p0 (.resolutionChoice p1 (.chooseOption (.flashbackCost #[]))) &&
    isProposalPromptFor p0 (.resolutionChoice p0 (.chooseOption (.graveyardCastPermission #[]))) &&
    !isProposalPromptFor p0 (.resolutionChoice p1 (.chooseOption (.graveyardCastPermission #[]))) &&
    isProposalPromptFor p0 (.resolutionChoice p0 (.chooseOption (.assistPlayer #[p1]))) &&
    !isProposalPromptFor p0 (.resolutionChoice p1 (.chooseOption (.assistPlayer #[p1]))) &&
    isProposalPromptFor p0 (.resolutionChoice p1 (.chooseOption .assistManaWindow)) &&
    isProposalPromptFor p0 (.resolutionChoice p1 (.chooseOption (.assistPay 2)))
  mustHold "p32_assistEmptyAndIsProposalPromptFor" (liveEmptyOk && abortEmptyOk && isPropOk) &&
  mustHold "p32_assistEmptyAndIsProposalPromptFor.replay" (replayOk #[gLiveSole, gLiveAfter, gAbSole, gAbAfter])

end Part32G1

end Phase32Regressions

end Mtg.Engine.EventTests.Shard3

-- Merged from Part28m.lean
namespace Mtg.Engine.EventTests.Shard4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests


/- ### Phase 21: Live-Catalog Silent Parser Drops, `Effect.beneficialHint` Inversion & `CombatQueries` Delegation -/
section Phase21Regressions

-- Block 1: Live Hawkeye, Night Nurse, Commander Spock, Rules of Acquisition (Modes 1 & 2),
-- Jace Multiverse Architect, and Winter Tormented Loner.
namespace Part28dG3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand miniAfterDraw p0

private def bear22 : CardDef := creature "P21 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

private def bearB : CardDef := creature "P21 BearB" (ManaCost.ofGeneric 2) #[.bear] 2 2

#guard
  -- 1. Live `Catalog.hawkeyeMasterMarksman`:
  --    (a) Declining `{1}` queues NO reflexive trigger.
  --    (b) Paying `{1}` twice queues the CR 603.12 reflexive modal trigger with `maxModes = 2`;
  --        choosing Net (mode 0) + Explosive (mode 1) stops oppBear blocking & deals 2 to p1.
  let gHawk0 :=
    (addPermanent (addPermanent g0 Catalog.hawkeyeMasterMarksman p0 p0) bear22 p1 p1).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .red }, { mana := .colored .red }])
  let hawkId := (gHawk0.permanentsOf p0).find? (·.name == Catalog.hawkeyeMasterMarksman.name) |>.get!.id
  let hawkOppBearId := (gHawk0.permanentsOf p1).find? (·.name == "P21 Bear") |>.get!.id
  let hawkAb := Catalog.hawkeyeMasterMarksman.triggeredAbilities[0]!
  let gHawkPrompt := gHawk0.applyTriggeredAbility p0 hawkAb (some hawkId)
  let gHawkDeclined := mustApply gHawkPrompt p0 .decline
  let gHawkPaid2 := mustApply gHawkPrompt p0 (.chooseMode 2)
  let gHawkModes := mustApply (mustApply gHawkPaid2 p0 (.chooseMode 0)) p0 (.chooseMode 1)
  let gHawkTgts := mustApply (mustApply gHawkModes p0 (.target (.permanent hawkOppBearId))) p0 (.target (.player p1))
  let gHawkDone := mustApply (mustApply gHawkTgts p0 .pass) p1 .pass
  let hawkeyeOk :=
    gHawkDeclined.pending == .none &&
    gHawkDeclined.stack.isEmpty &&
    (gHawkDeclined.player p0).manaPool.red == 2 &&
    (gHawkDone.player p0).manaPool.red == 0 &&
    gHawkDone.cantBlockUntilEot (gHawkDone.object! hawkOppBearId) &&
    (gHawkDone.player p1).life == (gHawk0.player p1).life - 2
  -- 2. Live `Catalog.nightNurseHealerOfHeroes`:
  --    Only permanent cards put into your graveyard from anywhere THIS turn are legal targets
  --    (card discarded/moved from hand this turn is legal; card put into graveyard on a prior turn is rejected).
  let gNnTurn1 := insertObject g0 bear22 p0 (.graveyard p0)
  let nnOldId := (gNnTurn1.player p0).graveyard.back!
  let gNnTurn2 := insertObject gNnTurn1.startNextTurnAndBegin.startNextTurnAndBegin bearB p0 (.hand p0)
  let nnHandId := (gNnTurn2.player p0).hand.back!
  let (gNnMoved, nnFreshId) := gNnTurn2.move nnHandId (.graveyard p0) none (cause := some testCause)
  let gNnEnter0 := insertObject gNnMoved Catalog.nightNurseHealerOfHeroes p0 (.hand p0)
  let nnHandCardId := (gNnEnter0.player p0).hand.back!
  let (gNnEntered, _) := gNnEnter0.move nnHandCardId .battlefield (some p0) (cause := some testCause)
  let gNnPrompt := gNnEntered.receivePriority p0
  let nnOldRejected :=
    match gNnPrompt.apply p0 (.target (.card nnOldId)) with
    | .error _ => true
    | .ok _ => false
  let gNnChosen := mustApply gNnPrompt p0 (.target (.card nnFreshId))
  let gNnDone := mustApply (mustApply gNnChosen p0 .pass) p1 .pass
  let nightNurseOk :=
    gNnPrompt.pending == .chooseTargets p0 &&
    nnOldRejected &&
    gNnDone.pending == .none &&
    (gNnDone.player p0).hand.any (fun id => (gNnDone.object! id).name == "P21 BearB") &&
    (gNnDone.player p0).graveyard.any (fun id => (gNnDone.object! id).name == "P21 Bear")
  -- 3. Live `Catalog.commanderSpock`:
  --    (a) Nonland revealed (MV 2, 0 lands controlled) stays on top -> final `ifCond` sees it on top -> draws it!
  --    (b) Land revealed and put onto battlefield tapped -> no longer on top -> does NOT draw a card!
  let spockAb := Catalog.commanderSpock.triggeredAbilities[0]!
  let gSpNon0 := insertObject (addPermanent g0 Catalog.commanderSpock p0 p0) bear22 p0 (.library p0)
  let spNonId := (gSpNon0.permanentsOf p0).find? (·.name == Catalog.commanderSpock.name) |>.get!.id
  let gSpNonDone := gSpNon0.applyTriggeredAbility p0 spockAb (some spNonId)
  let gSpLand0 := insertObject (addPermanent g0 Catalog.commanderSpock p0 p0) forest p0 (.library p0)
  let spLandId := (gSpLand0.permanentsOf p0).find? (·.name == Catalog.commanderSpock.name) |>.get!.id
  let gSpLandPrompt := gSpLand0.applyTriggeredAbility p0 spockAb (some spLandId)
  let gSpLandDone := mustApply gSpLandPrompt p0 .accept
  let spockOk :=
    gSpNonDone.pending == .none &&
    (gSpNonDone.player p0).hand.size == (gSpNon0.player p0).hand.size + 1 &&
    (gSpNonDone.player p0).hand.any (fun id => (gSpNonDone.object! id).name == "P21 Bear") &&
    gSpLandDone.pending == .none &&
    (gSpLandDone.permanentsOf p0).any (fun o => o.name == forest.name && o.status.tapped) &&
    (gSpLandDone.player p0).hand.size == (gSpLand0.player p0).hand.size
  mustHold "p21_hawkeye" hawkeyeOk &&
  mustHold "p21.block1.replay" (replayOk #[gHawkDeclined]) &&
  mustHold "p21.block1.replay" (replayOk #[gHawkDone]) &&
  mustHold "p21_nightNurse" nightNurseOk &&
  mustHold "p21.block1.replay" (replayOk #[gNnDone]) &&
  mustHold "p21_spock" spockOk &&
  mustHold "p21.block1.replay" (replayOk #[gSpNonDone]) &&
  mustHold "p21.block1.replay" (replayOk #[gSpLandDone])

#guard
  -- 4. Live `Catalog.rulesOfAcquisition`:
  --    (a) Mode 1: p0 steals p1's nonland permanent AND p1 (the prior controller) draws 3 cards, p0 draws 0!
  --    (b) Mode 2 (both legal): p1 steals p0's nonland permanent AND p0 draws 3 cards!
  --    (c) Mode 2 (permanent leaves before resolution -> illegal): p1 gains no control AND p0 draws 0 (Ruling 1171)!
  let gRoaBase :=
    (insertObject (addPermanent (addPermanent g0 bear22 p0 p0) bearB p1 p1)
      Catalog.rulesOfAcquisition p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[
        { mana := .colored .blue }, { mana := .colored .blue },
        { mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let roaMyBearId := (gRoaBase.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let roaOppBearId := (gRoaBase.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let roaCardId := (gRoaBase.player p0).hand.back!
  let roaP0Hand0 := (gRoaBase.player p0).hand.size - 1
  let roaP1Hand0 := (gRoaBase.player p1).hand.size
  -- Mode 1
  let gRoaM1Cast :=
    mustApply (mustApply (mustApply (mustApply gRoaBase p0 (.cast roaCardId))
      p0 (.chooseMode 0)) p0 (.target (.permanent roaOppBearId))) p0 .pay
  let gRoaM1Done := mustApply (mustApply gRoaM1Cast p0 .pass) p1 .pass
  -- Mode 2 (legal)
  let gRoaM2Cast :=
    mustApply (mustApply (mustApply (mustApply (mustApply gRoaBase p0 (.cast roaCardId))
      p0 (.chooseMode 1)) p0 (.target (.player p1))) p0 (.target (.permanent roaMyBearId))) p0 .pay
  let gRoaM2Done := mustApply (mustApply gRoaM2Cast p0 .pass) p1 .pass
  -- Mode 2 (permanent removed before resolution)
  let (gRoaM2Gone, _) := gRoaM2Cast.move roaMyBearId (.exile) none (cause := some testCause)
  let gRoaM2Fail := mustApply (mustApply gRoaM2Gone p0 .pass) p1 .pass
  let rulesOfAcqOk :=
    gRoaM1Done.controlledBy (gRoaM1Done.object! roaOppBearId) p0 &&
    (gRoaM1Done.player p1).hand.size == roaP1Hand0 + 3 &&
    (gRoaM1Done.player p0).hand.size == roaP0Hand0 &&
    gRoaM2Done.controlledBy (gRoaM2Done.object! roaMyBearId) p1 &&
    (gRoaM2Done.player p0).hand.size == roaP0Hand0 + 3 &&
    (gRoaM2Fail.player p0).hand.size == roaP0Hand0
  mustHold "p21_rulesOfAcq" rulesOfAcqOk &&
  mustHold "p21.block1.replay" (replayOk #[gRoaM1Done]) &&
  mustHold "p21.block1.replay" (replayOk #[gRoaM2Done]) &&
  mustHold "p21.block1.replay" (replayOk #[gRoaM2Fail])

#guard
  -- 5. Live `Catalog.jaceMultiverseArchitect`:
  --    Declining `{2}` stops p1's creatures from attacking Jaces p0 controls ONLY—NOT p0
  --    and NOT a non-Jace planeswalker p0 controls! Also verified for static & one-shot `.cantAttackPlayer ... false`.
  let nonJacePwDef : CardDef := {
    name := "P21 NonJace Walker", types := #[.planeswalker], subtypes := #[.chandra], loyalty := some 4
  }
  let gJace0 :=
    addPermanent
      (insertObject
        (insertObject g0.startNextTurnAndBegin Catalog.jaceMultiverseArchitect p0 .battlefield (some p0)
          { counters := #[(.loyalty, 4)] })
        nonJacePwDef p0 .battlefield (some p0) { counters := #[(.loyalty, 4)] })
      bear22 p1 p1
  let jaceId := (gJace0.permanentsOf p0).find? (·.name == Catalog.jaceMultiverseArchitect.name) |>.get!.id
  let otherPwId := (gJace0.permanentsOf p0).find? (·.name == "P21 NonJace Walker") |>.get!.id
  let jaceOppBearId := (gJace0.permanentsOf p1).find? (·.name == "P21 Bear") |>.get!.id
  let gJacePrompt := gJace0.applyTriggeredAbility p0 Catalog.jaceMultiverseArchitect.triggeredAbilities[0]! (some jaceId)
  let gJaceDecl := mustApply gJacePrompt p1 .decline
  let staticJaceGuardDef : CardDef := {
    name := "P21 Jace Ward", types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none (.combat (.cantAttackPlayer .anyObject .you
        (some (.all #[.hasSubtype (.literal .jace), .controlledBy .you])) false))
    ]
  }
  let gStaticJace := addPermanent gJace0 staticJaceGuardDef p0 p0
  let chandraOnlyEff : Effect := {
    body := .installEffect (.applyRule .untilEndOfTurn
      (.combat (.cantAttackPlayer .anyObject .you
        (some (.all #[.hasSubtype (.literal .chandra), .hasType .planeswalker])) false)))
  }
  let jaceNounPhraseEff : Effect := {
    body := .installEffect (.applyRule .untilEndOfTurn
      (.combat (.cantAttackPlayer
        (.all #[.hasType .creature, .controlledBy { relation := .anyPlayer, pred := .matchesExpr .activePlayer }])
        .you (some (.all #[.hasSubtype (.literal .jace), .controlledBy .you])) false)))
  }
  let youOrChandraEff : Effect := {
    body := .installEffect (.applyRule .untilEndOfTurn
      (.combat (.cantAttackPlayer (.hasType .creature) .you
        (some (.all #[.hasSubtype (.literal .chandra), .controlledBy .you])) true)))
  }
  let gChandraRule0 := gJace0.applyUnified p0 chandraOnlyEff #[]
  let gChandraRule := addPermanent gChandraRule0 bearB p1 p1
  let chandraLateBearId := (gChandraRule.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let gJaceNpRule := gJace0.applyUnified p0 jaceNounPhraseEff #[]
  let gYouOrChandra0 := gJace0.applyUnified p0 youOrChandraEff #[]
  let gYouOrChandra := addPermanent gYouOrChandra0 bearB p1 p1
  let yocLateBearId := (gYouOrChandra.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let jaceOk :=
    !gJaceDecl.creatureCantAttackDest (gJaceDecl.object! jaceOppBearId) p0 false none &&
    !gJaceDecl.cantAttackJace p1 (gJaceDecl.object! otherPwId) &&
    gJaceDecl.cantAttackJace p1 (gJaceDecl.object! jaceId) &&
    gJaceNpRule.cantAttackJace p1 (gJaceNpRule.object! jaceId) &&
    !gJaceNpRule.cantAttackJace p1 (gJaceNpRule.object! otherPwId) &&
    !gStaticJace.creatureCantAttackDest (gStaticJace.object! jaceOppBearId) p0 false none &&
    !gStaticJace.creatureCantAttackDest (gStaticJace.object! jaceOppBearId) p0 true (some (gStaticJace.object! otherPwId)) &&
    gStaticJace.creatureCantAttackDest (gStaticJace.object! jaceOppBearId) p0 true (some (gStaticJace.object! jaceId)) &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! jaceOppBearId) p0 false none &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! jaceOppBearId) p0 true (some (gChandraRule.object! jaceId)) &&
    gChandraRule.creatureCantAttackDest (gChandraRule.object! jaceOppBearId) p0 true (some (gChandraRule.object! otherPwId)) &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! chandraLateBearId) p0 false none &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! chandraLateBearId) p0 true (some (gChandraRule.object! jaceId)) &&
    gChandraRule.creatureCantAttackDest (gChandraRule.object! chandraLateBearId) p0 true (some (gChandraRule.object! otherPwId)) &&
    gYouOrChandra.creatureCantAttackDest (gYouOrChandra.object! yocLateBearId) p0 false none &&
    !gYouOrChandra.creatureCantAttackDest (gYouOrChandra.object! yocLateBearId) p0 true (some (gYouOrChandra.object! jaceId)) &&
    gYouOrChandra.creatureCantAttackDest (gYouOrChandra.object! yocLateBearId) p0 true (some (gYouOrChandra.object! otherPwId))
  mustHold "p21_jace" jaceOk &&
  mustHold "p21.block1.replay" (replayOk #[gJaceDecl]) &&
  mustHold "p21.block1.replay" (replayOk #[gJaceNpRule]) &&
  mustHold "p21.block1.replay" (replayOk #[gChandraRule]) &&
  mustHold "p21.block1.replay" (replayOk #[gYouOrChandra])

#guard
  -- 6. Live `Catalog.winterTormentedLoner`:
  --    Sacrificing a creature on ETB queues a CR 603.12 reflexive trigger onto the stack (leaving
  --    opponent's creature alive during the priority window) before resolving to force opponent sacrifice!
  let gWin0 := insertObject (addPermanent (addPermanent g0 bear22 p0 p0) bearB p1 p1)
    Catalog.winterTormentedLoner p0 (.hand p0)
  let winHandId := (gWin0.player p0).hand.back!
  let winSacId := (gWin0.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let winOppSacId := (gWin0.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let (gWinEntered, _) := gWin0.move winHandId .battlefield (some p0) (cause := some testCause)
  let gWinStack := gWinEntered.receivePriority p0
  let gWinPrompt := mustApply (mustApply gWinStack p0 .pass) p1 .pass
  let gWinAfterSac := mustApply gWinPrompt p0 (.choosePermanents #[winSacId])
  let gWinReflRes := mustApply (mustApply gWinAfterSac p0 .pass) p1 .pass
  let gWinDone := mustApply gWinReflRes p1 (.choosePermanents #[winOppSacId])
  let winterOk :=
    gWinAfterSac.pending == .none &&
    gWinAfterSac.stack.size == 1 &&
    (gWinAfterSac.permanentsOf p1).any (·.name == "P21 BearB") &&
    gWinDone.pending == .none &&
    gWinDone.stack.isEmpty &&
    !(gWinDone.permanentsOf p1).any (·.name == "P21 BearB")
  mustHold "p21_winter" winterOk &&
  mustHold "p21.block1.replay" (replayOk #[gWinAfterSac]) &&
  mustHold "p21.block1.replay" (replayOk #[gWinDone])

end Part28dG3

-- Block 2: Live Ant-Man's Army, Super Hero Civil War Ch. III, Windcrag Siege stacking,
-- Extrapolate the Impossible (2p + 3p interactive opponent choice), `Effect.beneficialHint` / Agent
-- own-creature targeting on 4 live cards, and `isLandwalkUnblockable` via `EvalExpr`.
namespace Part28dG4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand miniAfterDraw p0

private def bear22 : CardDef := creature "P21 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

private def bearB : CardDef := creature "P21 BearB" (ManaCost.ofGeneric 2) #[.bear] 2 2

#guard
  -- 7. Live `Catalog.antManSArmy`:
  --    ETB trigger stacks WITHOUT prompting at trigger announcement (CR 603.3c);
  --    mode choice happens ON RESOLUTION (CR 608.2d), creating the chosen Treasure token.
  let gAnt0 := insertObject g0 Catalog.antManSArmy p0 (.hand p0)
  let antHandId := (gAnt0.player p0).hand.back!
  let (gAntEntered, _) := gAnt0.move antHandId .battlefield (some p0) (cause := some testCause)
  let gAntStacked := gAntEntered.receivePriority p0
  let gAntResPrompt := mustApply (mustApply gAntStacked p0 .pass) p1 .pass
  let gAntDone := mustApply gAntResPrompt p0 (.chooseMode 1)
  let antManOk :=
    gAntStacked.pending == .none &&
    gAntStacked.stack.size == 1 &&
    (match gAntResPrompt.pending with
     | .resolutionChoice q (.chooseOption (.mode ..)) => q == p0
     | _ => false) &&
    gAntDone.pending == .none &&
    (gAntDone.permanentsOf p0).any (fun o => o.printed.isToken && gAntDone.hasSubtype o .treasure) &&
    !(gAntDone.permanentsOf p0).any (fun o => o.printed.isToken && gAntDone.hasSubtype o .food)
  -- 8. Live `Catalog.theSuperHeroCivilWar` Chapter III:
  --    `.distinct` cross-slot constraint rejects targeting the same creature twice and accepts two distinct creatures.
  let gCw0 :=
    addPermanent
      (addPermanent
        (insertObject g0 Catalog.theSuperHeroCivilWar p0 .battlefield (some p0) { counters := #[(.lore, 2)] })
        bear22 p0 p0)
      bearB p0 p0
  let cwSagaId := (gCw0.permanentsOf p0).find? (·.name == Catalog.theSuperHeroCivilWar.name) |>.get!.id
  let cwBear1Id := (gCw0.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let cwBear2Id := (gCw0.permanentsOf p0).find? (·.name == "P21 BearB") |>.get!.id
  let gCwLore3 := gCw0.withBatch (some testCause) fun g =>
    g.recordPutCounters cwSagaId .lore 1 (some p0) (cause := some testCause)
  let gCwTrigger := gCwLore3.receivePriority p0
  let gCwSlot0 := mustApply gCwTrigger p0 (.target (.permanent cwBear1Id))
  let cwSelfFightRejected :=
    match gCwSlot0.apply p0 (.target (.permanent cwBear1Id)) with
    | .error _ => true
    | .ok _ => false
  let gCwSlot1 := mustApply gCwSlot0 p0 (.target (.permanent cwBear2Id))
  let civilWarOk :=
    gCwTrigger.pending == .chooseTargets p0 &&
    cwSelfFightRejected &&
    gCwSlot1.pending == .none &&
    gCwSlot1.stack.size == 1
  -- 9. Live `Catalog.windcragSiege`:
  --    0 copies -> 1 attack trigger; 1 copy on Mardu -> 2 triggers;
  --    2 copies on Mardu -> 3 triggers (proving additive stacking rather than `.any` cap).
  let atkTrigDef : CardDef := {
    creature "P21 AttackHealer" ManaCost.empty #[.soldier] 2 2 with
    triggeredAbilities := #[TriggeredAbility.ofPattern .thisAttacks (Instruction.gainLifeFixed 1)]
  }
  let addMarduSiege (g : Game) : Game :=
    let g1 := insertObject g Catalog.windcragSiege p0 (.hand p0)
    let cid := (g1.player p0).hand.back!
    let (g2, _) := g1.putOntoBattlefield cid p0 (cause := some testCause)
    mustApply g2 p0 (.chooseMode 0)
  let runAttack (g : Game) : Nat :=
    let gComb := g.beginStep .declareAttackers
    let atkId := (gComb.permanentsOf p0).find? (·.name == "P21 AttackHealer") |>.get!.id
    let gAtk := mustApply gComb p0 (.declareAttackers #[atkId] (some p1))
    gAtk.stack.size
  let gWsBase := addPermanent g0 atkTrigDef p0 p0
  let gWsOne := addMarduSiege gWsBase
  let gWsTwo := addMarduSiege gWsOne
  let windcragOk :=
    runAttack gWsBase == 1 &&
    runAttack gWsOne == 2 &&
    runAttack gWsTwo == 3
  mustHold "p21_antMan" antManOk &&
  mustHold "p21.block2.replay" (replayOk #[gAntDone]) &&
  mustHold "p21_civilWar" civilWarOk &&
  mustHold "p21.block2.replay" (replayOk #[gCwSlot1]) &&
  mustHold "p21_windcrag" windcragOk &&
  mustHold "p21.block2.replay" (replayOk #[gWsTwo])

#guard
  let p2 : PlayerId := ⟨2⟩
  let g3 := (g0.change (.addPlayer { id := p2, name := "Liliana" }))
  -- 10. Live `Catalog.extrapolateTheImpossible`:
  --     (a) 2-player: prompts sole opponent `p1` directly.
  --     (b) 3-player: prompts `p0` to choose an opponent (`#[p1, p2]`), and picking `p2` prompts `p2`!
  let castExtrap (gBase : Game) : Game :=
    let g1 :=
      (insertObject (insertObject (insertObject gBase hillGiant p0 (.outside p0))
        crawWurm p0 (.outside p0)) Catalog.extrapolateTheImpossible p0 (.hand p0)).record
        (GameEvent.manaAdded gBase.turnNumber p0 #[{ mana := .colored .black }, { mana := .colorless }])
    let cid := (g1.player p0).hand.back!
    let gCast := mustApply (mustApply g1 p0 (.cast cid)) p0 .pay
    let gRes := mustApply (mustApply gCast p0 .pass) p1 .pass
    let gRes := if gRes.pending == .none && gRes.priority == p2 then mustApply gRes p2 .pass else gRes
    let outIds := (gRes.objects.filter (·.zone == .outside p0)).map (·.id)
    mustApply gRes p0 (.choosePermanents outIds)
  let gEx2OppPrompt := castExtrap g0
  let ex2Ids := match gEx2OppPrompt.pending with
    | .resolutionChoice q (.chooseObjects { candidates := ids, action := .extrapolatePick _, .. }) =>
      if q == p1 then ids else #[]
    | _ => #[]
  let gEx2Done := mustApply gEx2OppPrompt p1 (.choosePermanents (ex2Ids.extract 0 1))
  let gEx3PickOpp := castExtrap g3
  let gEx3P2Prompt := mustApply gEx3PickOpp p0 (.chooseMode 1)
  let ex3P2Ids := match gEx3P2Prompt.pending with
    | .resolutionChoice q (.chooseObjects { candidates := ids, action := .extrapolatePick _, .. }) =>
      if q == p2 then ids else #[]
    | _ => #[]
  let gEx3Done := mustApply gEx3P2Prompt p2 (.choosePermanents (ex3P2Ids.extract 1 2))
  let extrapolateOk :=
    ex2Ids.size == 2 &&
    (gEx2Done.player p0).hand.any (fun id => (gEx2Done.object! id).name == hillGiant.name) &&
    (match gEx3PickOpp.pending with
     | .resolutionChoice q (.chooseOption (.player ps ..)) => q == p0 && ps == #[p1, p2]
     | _ => false) &&
    ex3P2Ids.size == 2 &&
    (gEx3Done.player p0).hand.any (fun id => (gEx3Done.object! id).name == crawWurm.name)
  -- 11. Live `Effect.beneficialHint` & `Agent.choose` own-creature targeting on live
  --     `academicAscent`, `rampartHunter`, `tethermagesAdvantage`, and `smaugsFury`.
  let gAgentBoard := addPermanent (addPermanent g0 bear22 p0 p0) bearB p1 p1
  let agMyBearId := (gAgentBoard.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let agentTargetsOwn (card : CardDef) (mana : Array ManaUnit) : Bool :=
    let g1 := (insertObject gAgentBoard card p0 (.hand p0)).record (GameEvent.manaAdded g0.turnNumber p0 mana)
    let cid := (g1.player p0).hand.back!
    let gCast := mustApply g1 p0 (.cast cid)
    match Agent.choose gCast p0 with
    | some (.target (.permanent oid)) => oid == agMyBearId
    | _ => false
  let gRhBoard := insertObject gAgentBoard Catalog.rampartHunter p0 (.hand p0)
  let rhHandId := (gRhBoard.player p0).hand.back!
  let (gRhEntered, _) := gRhBoard.move rhHandId .battlefield (some p0) (cause := some testCause)
  let gRhPrompt := gRhEntered.receivePriority p0
  let rhChoice := Agent.choose gRhPrompt p0
  let rhPicksOwn :=
    match rhChoice with
    | some (.target (.permanent oid)) => (gRhPrompt.findObject? oid).any (fun o => gRhPrompt.controlledBy o p0)
    | _ => false
  let beneficialAgentOk :=
    Catalog.academicAscent.spellEffect.any (·.targetPreference == .own) &&
    Catalog.rampartHunter.triggeredAbilities[0]!.effect.targetPreference == .own &&
    Catalog.tethermagesAdvantage.spellEffect.any (·.targetPreference == .own) &&
    Catalog.smaugsFury.spellEffect.any (·.targetPreference == .own) &&
    agentTargetsOwn Catalog.academicAscent #[{ mana := .colored .white }, { mana := .colorless }] &&
    agentTargetsOwn Catalog.tethermagesAdvantage #[{ mana := .colored .green }] &&
    agentTargetsOwn Catalog.smaugsFury #[{ mana := .colored .red }, { mana := .colorless }] &&
    rhPicksOwn
  mustHold "p21_extrapolate" extrapolateOk &&
  mustHold "p21.block2.replay" (replayOk #[gEx2Done]) &&
  mustHold "p21.block2.replay" (replayOk #[gEx3Done]) &&
  mustHold "p21_beneficialAgent" beneficialAgentOk

#guard
  -- 12. `Game.isLandwalkUnblockable` delegated to `EvalExpr`:
  --     evaluates arbitrary land predicates (nonbasic landwalk & tapped landwalk).
  let nonbasicWalkDef : CardDef := {
    creature "P21 NonbasicWalker" ManaCost.empty #[.scout] 2 2 with
    keywords := #[.landwalk (.all #[.hasType .land, .not (.hasSupertype .basic)])]
  }
  let tappedWalkDef : CardDef := {
    creature "P21 TappedWalker" ManaCost.empty #[.scout] 2 2 with
    keywords := #[.landwalk (.all #[.hasType .land, .tapped true])]
  }
  let nonbasicLandDef : CardDef := { name := "P21 NonbasicLand", types := #[.land] }
  let gLwBasic := addPermanent (addPermanent (addPermanent g0 nonbasicWalkDef p0 p0) tappedWalkDef p0 p0) forest p1 p1
  let lwNbId := (gLwBasic.permanentsOf p0).find? (·.name == "P21 NonbasicWalker") |>.get!.id
  let lwTapId := (gLwBasic.permanentsOf p0).find? (·.name == "P21 TappedWalker") |>.get!.id
  let lwForId := (gLwBasic.permanentsOf p1).find? (·.name == forest.name) |>.get!.id
  let gLwNonbasic := addPermanent gLwBasic nonbasicLandDef p1 p1
  let gLwTapped := gLwBasic.record (GameEvent.tapped gLwBasic.turnNumber (gLwBasic.snapshot (gLwBasic.object! lwForId)) (cause := testCause))
  let landwalkOk :=
    !gLwBasic.isLandwalkUnblockable (gLwBasic.object! lwNbId) p1 &&
    gLwNonbasic.isLandwalkUnblockable (gLwNonbasic.object! lwNbId) p1 &&
    !gLwBasic.isLandwalkUnblockable (gLwBasic.object! lwTapId) p1 &&
    gLwTapped.isLandwalkUnblockable (gLwTapped.object! lwTapId) p1
  mustHold "p21_landwalk" landwalkOk &&
  mustHold "p21.block2.replay" (replayOk #[gLwTapped])

end Part28dG4

end Phase21Regressions

/-! ### Phase 22: Live-catalog interpreter, resolution, retargeting, `ManaSolver`, and reversal fixes
(Mister Hyde Mode 2 untargeted + multi-kind counter removal, Sylvia Tilly compound `.optional` cost,
Khan Noonien Singh non-mana `.unlessPays`, A.I.M. Scientists self-connive LKI controller,
Cloak and Dagger cross-slot retargeting legality, Forsaken Monument reachability,
`ProposalReversal` `linkedObjects` remapping, Countersculpt interactive behold,
non-indestructible `.loseKeywords`, and `orderObjects` `onTop` library owner) -/
section Phase22Regressions

-- Block 1 (Tests 1–5): Mister Hyde Mode 2, Sylvia Tilly compound cost, Khan Noonien Singh
-- non-mana `.unlessPays`, A.I.M. Scientists self-connive LKI, and Cloak & Dagger cross-slot retargeting.
namespace Part28dG5

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand (emptyHand miniAfterDraw p0) p1

private def bearA : CardDef := creature "P22 BearA" ManaCost.empty #[.bear] 2 2

private def bearB : CardDef := creature "P22 BearB" ManaCost.empty #[.bear] 2 2

#guard
  -- 1. Live `Catalog.misterHydeMonsterWithin` Mode 2:
  --    (a) 1 creature with 1 counter kind -> auto-removes counter and draws a card;
  --    (b) 1 creature with 2 counter kinds (`+1/+1` + `shield`) -> opens `.counterModify`,
  --        rejects `.decline`, and choosing `.shield` removes only shield and draws;
  --    (c) 2 creatures -> opens `.chooseObjects`, rejects `.decline`, picking multi-kind creature
  --        opens `.counterModify`, choosing `.shield` removes only shield and draws.
  let runHydeMode2 (gBase : Game) : Game :=
    let gWithLib := insertObject gBase forest p0 (.library p0)
    let gUpk := gWithLib.beginStep .upkeep
    let gMode := mustApply gUpk p0 (.chooseMode 1)
    mustApply (mustApply gMode p0 .pass) p1 .pass
  let gHyde1Base :=
    addPermanent
      (addPermanent g0 Catalog.misterHydeMonsterWithin p0 p0)
      bearA p0 p0
  let hBear1Id := (gHyde1Base.permanentsOf p0).find? (·.name == "P22 BearA") |>.get!.id
  let gHyde1 := gHyde1Base.recordPutCounters hBear1Id .plusOnePlusOne 1 (byPlayer := some p0) (cause := some testCause)
  let gHyde1Done := runHydeMode2 gHyde1
  let gHydeMulti :=
    gHyde1.recordPutCounters hBear1Id .shield 1 (byPlayer := some p0) (cause := some testCause)
  let gHydeMultiPrompt := runHydeMode2 gHydeMulti
  let hydeMultiKinds :=
    match gHydeMultiPrompt.pending with
    | .resolutionChoice q (.chooseOption (.counterModify tid ks (.removeCounters 1 1 #[] _))) =>
      if q == p0 && tid == hBear1Id then ks else #[]
    | _ => #[]
  let hydeMultiDeclineErr :=
    match gHydeMultiPrompt.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let shieldIdx1 := (hydeMultiKinds.findIdx? (· == .shield)).getD 99
  let gHydeMultiDone := mustApply gHydeMultiPrompt p0 (.chooseMode shieldIdx1)
  let gHyde2Base := addPermanent gHydeMulti bearB p0 p0
  let hBear2Id := (gHyde2Base.permanentsOf p0).find? (·.name == "P22 BearB") |>.get!.id
  let gHyde2 := gHyde2Base.recordPutCounters hBear2Id .plusOnePlusOne 1 (byPlayer := some p0) (cause := some testCause)
  let gHyde2PickObj := runHydeMode2 gHyde2
  let hyde2DeclineErr :=
    match gHyde2PickObj.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let gHyde2PickKind := mustApply gHyde2PickObj p0 (.choosePermanents #[hBear1Id])
  let hyde2Kinds :=
    match gHyde2PickKind.pending with
    | .resolutionChoice q (.chooseOption (.counterModify tid ks (.removeCounters 1 1 #[] _))) =>
      if q == p0 && tid == hBear1Id then ks else #[]
    | _ => #[]
  let shieldIdx2 := (hyde2Kinds.findIdx? (· == .shield)).getD 99
  let gHyde2Done := mustApply gHyde2PickKind p0 (.chooseMode shieldIdx2)
  let hydeOk :=
    gHyde1Done.pending == .none &&
    (gHyde1Done.object! hBear1Id).status.plusOnePlusOne == 0 &&
    (gHyde1Done.player p0).hand.size == 1 &&
    hydeMultiKinds.size == 2 &&
    hydeMultiDeclineErr &&
    gHydeMultiDone.pending == .none &&
    (gHydeMultiDone.object! hBear1Id).status.counterCount .shield == 0 &&
    (gHydeMultiDone.object! hBear1Id).status.plusOnePlusOne == 1 &&
    (gHydeMultiDone.player p0).hand.size == 1 &&
    (match gHyde2PickObj.pending with
     | .resolutionChoice q (.chooseObjects { candidates := cs, .. }) =>
       q == p0 && cs.contains hBear1Id && cs.contains hBear2Id
     | _ => false) &&
    hyde2DeclineErr &&
    hyde2Kinds.size == 2 &&
    gHyde2Done.pending == .none &&
    (gHyde2Done.object! hBear1Id).status.counterCount .shield == 0 &&
    (gHyde2Done.object! hBear1Id).status.plusOnePlusOne == 1 &&
    (gHyde2Done.object! hBear2Id).status.plusOnePlusOne == 1 &&
    (gHyde2Done.player p0).hand.size == 1
  mustHold "p22_hyde" hydeOk &&
  mustHold "p22.block1.replay" (replayOk #[gHyde1Done]) &&
  mustHold "p22.block1.replay" (replayOk #[gHydeMultiDone]) &&
  mustHold "p22.block1.replay" (replayOk #[gHyde2Done])

#guard
  -- 2. Live `Catalog.sylviaTillyJoyOfDiscovery` compound `.optional` (`{1}` + exile card from GY):
  --    (a) With `{1}` in pool and 0 GY cards: `.accept` errors and leaves `{1}` unspent; `.decline` resolves cleanly.
  --    (b) With `{1}` in pool and a GY card: `.accept` pays `{1}` and opens non-declinable `.chooseObjects`
  --        (rejects `.decline`), choosing the GY card exiles it and triggers reflexive `+1/+1` counter ability.
  let gSylBase :=
    (addPermanent (addPermanent g0 Catalog.sylviaTillyJoyOfDiscovery p0 p0) bearA p0 p0).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }])
  let sylBearId := (gSylBase.permanentsOf p0).find? (·.name == "P22 BearA") |>.get!.id
  let gSylEmptyPrompt :=
    let gComb := gSylBase.beginStep .beginningOfCombat
    mustApply (mustApply gComb p0 .pass) p1 .pass
  let sylEmptyAcceptErr :=
    match gSylEmptyPrompt.apply p0 .accept with
    | .error _ => true
    | .ok _ => false
  let gSylEmptyDeclined := mustApply gSylEmptyPrompt p0 .decline
  let gSylWithGy := insertObject gSylBase forest p0 (.graveyard p0)
  let sylGyId := (gSylWithGy.player p0).graveyard.back!
  let gSylGyPrompt :=
    let gComb := gSylWithGy.beginStep .beginningOfCombat
    mustApply (mustApply gComb p0 .pass) p1 .pass
  let gSylAfterMana := mustApply gSylGyPrompt p0 .accept
  let sylExileDeclineErr :=
    match gSylAfterMana.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let gSylExiled := mustApply gSylAfterMana p0 (.choosePermanents #[sylGyId])
  let gSylTargeted := mustApply gSylExiled p0 (.target (.permanent sylBearId))
  let gSylDone := mustApply (mustApply gSylTargeted p0 .pass) p1 .pass
  let sylviaOk :=
    (match gSylEmptyPrompt.pending with | .resolutionChoice q (.chooseBool ..) => q == p0 | _ => false) &&
    sylEmptyAcceptErr &&
    (gSylEmptyPrompt.player p0).manaPool.total == 1 &&
    gSylEmptyDeclined.pending == .none &&
    (gSylEmptyDeclined.player p0).manaPool.total == 1 &&
    (match gSylAfterMana.pending with
     | .resolutionChoice q (.chooseObjects { candidates := cs, action := .payPickThen .., .. }) =>
       q == p0 && cs == #[sylGyId]
     | _ => false) &&
    (gSylAfterMana.player p0).manaPool.total == 0 &&
    sylExileDeclineErr &&
    (gSylExiled.player p0).graveyard.isEmpty &&
    gSylExiled.objects.any (fun o => o.zone == .exile && o.name == forest.name) &&
    gSylExiled.pending == .chooseTargets p0 &&
    gSylDone.pending == .none &&
    (gSylDone.object! sylBearId).status.plusOnePlusOne == 1
  mustHold "p22_sylvia" sylviaOk &&
  mustHold "p22.block1.replay" (replayOk #[gSylEmptyDeclined]) &&
  mustHold "p22.block1.replay" (replayOk #[gSylDone])

#guard
  -- 3. Live `Catalog.khanNoonienSingh` non-mana `.unlessPays` (`.or` sacrifice nonland or discard):
  --    (a) With a nonland permanent and hand card: opens `.chooseObjects` (not `.chooseBool`),
  --        sacrificing nonland prevents 3 life loss, discarding prevents 3 life loss, declining loses 3 life,
  --        and `Agent.choose` pays rather than declining.
  --    (b) With only a land and empty hand: resolves immediately and `p1` loses 3 life without prompting.
  let triggerKhan (gBase : Game) : Game :=
    let gH := insertObject gBase Catalog.khanNoonienSingh p0 (.hand p0)
    let kId := (gH.player p0).hand.back!
    let (gEnt, _) := gH.putOntoBattlefield kId p0 (cause := some testCause)
    let gTrig := gEnt.receivePriority p0
    mustApply (mustApply gTrig p0 .pass) p1 .pass
  let gKhanFullBase := insertObject (addPermanent g0 bearB p1 p1) forest p1 (.hand p1)
  let kBearId := (gKhanFullBase.permanentsOf p1).find? (·.name == "P22 BearB") |>.get!.id
  let kHandId := (gKhanFullBase.player p1).hand.back!
  let gKhanPrompt := triggerKhan gKhanFullBase
  let gKhanSac := mustApply gKhanPrompt p1 (.choosePermanents #[kBearId])
  let gKhanDisc := mustApply gKhanPrompt p1 (.choosePermanents #[kHandId])
  let gKhanDecl := mustApply gKhanPrompt p1 .decline
  let khanAgentPays :=
    match Agent.choose gKhanPrompt p1 with
    | some (.choosePermanents ids) => ids.size == 1 && (ids[0]! == kBearId || ids[0]! == kHandId)
    | _ => false
  let gKhanUnpayableBase := addPermanent g0 forest p1 p1
  let gKhanUnpayableDone := triggerKhan gKhanUnpayableBase
  let khanOk :=
    (match gKhanPrompt.pending with
     | .resolutionChoice q (.chooseObjects { candidates := cs, action := .payPickThen .., .. }) =>
       q == p1 && cs.contains kBearId && cs.contains kHandId
     | _ => false) &&
    gKhanSac.pending == .none &&
    (gKhanSac.player p1).life == 20 &&
    (gKhanSac.permanentsOf p1).isEmpty &&
    gKhanDisc.pending == .none &&
    (gKhanDisc.player p1).life == 20 &&
    (gKhanDisc.player p1).hand.isEmpty &&
    gKhanDecl.pending == .none &&
    (gKhanDecl.player p1).life == 17 &&
    khanAgentPays &&
    gKhanUnpayableDone.pending == .none &&
    (gKhanUnpayableDone.player p1).life == 17
  -- 4. Live `Catalog.aIMScientists` self-connive LKI (CR 701.50a):
  --    `p0` enters `aIMScientists` (ETB trigger controlled by `p0`), `p1` gains control of it,
  --    then it dies before resolution -> `p1` (the LKI controller, not `p0`) draws 1 and discards 1.
  let gConn0 :=
    insertObject (insertObject (insertObject g0 forest p0 (.library p0)) forest p1 (.library p1))
      Catalog.aIMScientists p0 (.hand p0)
  let aimHandId := (gConn0.player p0).hand.back!
  let (gConnEnt, _) := gConn0.putOntoBattlefield aimHandId p0 (cause := some testCause)
  let aimBfId := (gConnEnt.permanentsOf p0).find? (·.name == Catalog.aIMScientists.name) |>.get!.id
  let gConnTrig := gConnEnt.receivePriority p0
  let gConnStolen := gConnTrig.createEffect
    (.layered (.objects #[aimBfId]) (.control p1) .indefinite) (cause := some testCause)
  let (gConnDied, _) := gConnStolen.move aimBfId (.graveyard p0) (cause := some testCause)
  let gConnRes := mustApply (mustApply gConnDied p0 .pass) p1 .pass
  let conniveLkiOk :=
    (gConnRes.player p0).hand.isEmpty &&
    (gConnRes.player p1).hand.size == 1 &&
    gConnRes.conniveSource.isSome &&
    (match gConnRes.pending with
     | .resolutionChoice q (.chooseObjects { action := .discardChain .., .. }) => q == p1
     | _ => false)
  mustHold "p22_khan" khanOk &&
  mustHold "p22.block1.replay" (replayOk #[gKhanSac]) &&
  mustHold "p22.block1.replay" (replayOk #[gKhanDisc]) &&
  mustHold "p22.block1.replay" (replayOk #[gKhanDecl]) &&
  mustHold "p22.block1.replay" (replayOk #[gKhanUnpayableDone]) &&
  mustHold "p22_conniveLki" conniveLkiOk &&
  mustHold "p22.block1.replay" (replayOk #[gConnRes])

#guard
  let p2 : PlayerId := ⟨2⟩
  let g3 := g0.change (.addPlayer { id := p2, name := "Liliana" })
  -- 5. Live `Catalog.cloakAndDaggerEntwined` cross-slot retargeting legality (CR 115.7d / 707.10c):
  --    3-player game: ETB trigger targets `(p1, p1Bear)`.
  --    `validTargetArrayForEntry (allowUnchangedIllegal := true)` rejects `(p2, p1Bear)` and accepts `(p2, p2Bear)`;
  --    interactive `offerSpellRetarget` changing slot 0 to `p2` rejects `p1Bear`, reverts to `(p1, p1Bear)` on
  --    declining slot 1, and updates to `(p2, p2Bear)` on choosing `p2Bear`.
  let gCd0 :=
    insertObject
      (addPermanent (addPermanent g3 bearA p1 p1) bearB p2 p2)
      Catalog.cloakAndDaggerEntwined p0 (.hand p0)
  let cdP1BearId := (gCd0.permanentsOf p1).find? (·.name == "P22 BearA") |>.get!.id
  let cdP2BearId := (gCd0.permanentsOf p2).find? (·.name == "P22 BearB") |>.get!.id
  let cdHandId := (gCd0.player p0).hand.back!
  let (gCdEnt, _) := gCd0.putOntoBattlefield cdHandId p0 (cause := some testCause)
  let gCdT0 := gCdEnt.receivePriority p0
  let gCdT1 := mustApply gCdT0 p0 (.target (.player p1))
  let gCdStacked := mustApply gCdT1 p0 (.target (.permanent cdP1BearId))
  let cdEntry := gCdStacked.stack[0]!
  let cdObj := gCdStacked.object! cdEntry.objectId
  let cdSpec := gCdStacked.targetSpecOf cdObj
  let cdOrigValid := gCdStacked.validTargetArrayForEntry cdEntry cdObj cdSpec
    #[Target.player p1, Target.permanent cdP1BearId] (allowUnchangedIllegal := true)
  let cdCrossSlotInvalid := !gCdStacked.validTargetArrayForEntry cdEntry cdObj cdSpec
    #[Target.player p2, Target.permanent cdP1BearId] (allowUnchangedIllegal := true)
  let cdNewPairValid := gCdStacked.validTargetArrayForEntry cdEntry cdObj cdSpec
    #[Target.player p2, Target.permanent cdP2BearId] (allowUnchangedIllegal := true)
  let gCdRetStrict0 := gCdStacked.beginResolutionChoice p0
    (.retargetStackObjects #[cdEntry.objectId] 0 cdEntry.targets (strictErrors := true))
    "Choose new targets for the copy"
  let gCdRetSlot1 := mustApply gCdRetStrict0 p0 (.chooseMode p2.idx)
  let cdRetRejectsP1Bear :=
    match gCdRetSlot1.apply p0 (.choosePermanents #[cdP1BearId]) with
    | .error _ => true
    | .ok _ => false
  let gCdRetDeclined := mustApply gCdRetSlot1 p0 .decline
  let gCdRetUpdated := mustApply gCdRetSlot1 p0 (.choosePermanents #[cdP2BearId])
  let gCdOffer0 := gCdStacked.offerSpellRetarget p0 cdEntry.objectId 0
  let gCdOfferUpdated := mustApply (mustApply gCdOffer0 p0 (.chooseMode p2.idx)) p0 (.choosePermanents #[cdP2BearId])
  let cloakRetargetOk :=
    cdOrigValid &&
    cdCrossSlotInvalid &&
    cdNewPairValid &&
    cdRetRejectsP1Bear &&
    gCdRetDeclined.pending == .none &&
    gCdRetDeclined.stack[0]!.targets == #[Target.player p1, Target.permanent cdP1BearId] &&
    gCdRetUpdated.pending == .none &&
    gCdRetUpdated.stack[0]!.targets == #[Target.player p2, Target.permanent cdP2BearId] &&
    gCdOfferUpdated.pending == .none &&
    gCdOfferUpdated.stack[0]!.targets == #[Target.player p2, Target.permanent cdP2BearId]
  mustHold "p22_cloakRetarget" cloakRetargetOk &&
  mustHold "p22.block1.replay" (replayOk #[gCdRetDeclined]) &&
  mustHold "p22.block1.replay" (replayOk #[gCdRetUpdated])

end Part28dG5

end Phase22Regressions

end Mtg.Engine.EventTests.Shard4
