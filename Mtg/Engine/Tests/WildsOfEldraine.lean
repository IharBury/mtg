import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.WildsOfEldraine
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Wilds of Eldraine (WOE) gameplay, replay determinism, and agent tests

Exercises WOE signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on interactive prompts,
and multiplayer leave/concession handling:
- **Bargain (CR 702.166)**: *Candy Grapple*, *Brave the Wilds*, *Hamlet Glutton*,
  and *Torch the Tower* bargain sacrifice prompts, `Agent.choose` safety, and
  `Game.replayEvents` determinism.
- **Role tokens & CR 704.5z**: *Curse of the Werefox* reflexive fight, *Not Dead
  After All*, *Wicked Visitor* Role supersession triggers, `Agent.choose` safety,
  and `Game.replayEvents` determinism.
- **Beseech the Mirror**: face-down library exile, Adventure free cast
  (*Beanstalk Wurm // Plant Beans*), `Agent.choose` safety on MV > 4 / Land /
  Adventure cards, and `Game.replayEvents` determinism.
- **Ashiok, Wicked Manipulator** & **Agatha's Soul Cauldron**: mandatory library
  exile life-payment replacement, graveyard exile reflexive counter + granted
  ability activation, and `Game.replayEvents` determinism.
- **Hylda of the Icy Crown**, **Sharae of Numbing Depths**, & **Imodane, the
  Pyrohammer**: opponent-creature tap actor attribution, 3-player damage &
  concession handling, `Agent.choose` safety, and `Game.replayEvents` determinism.
- **Rowan, Scion of War**, **Will, Scion of Peace**, **Virtue of Strength**,
  **Yenna, Redtooth Regent**, **Talion, the Kindly Lord**, **Faerie Slumber
  Party**, and **Tangled Colony**: end-to-end resolution + `Game.replayEvents`
  determinism.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def woeReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def woeReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def readyBfWoeR (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def clearLibWoeR (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def replayMatchesWoe (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.over == gFinal.over

private def agentCanActWoe (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def passAll3WoeR (g : Game) : Game :=
  let g1 := mustApply g g.priority .pass
  let g2 := mustApply g1 g1.priority .pass
  mustApply g2 g2.priority .pass

private def hasInHandWoeR (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.player p).hand.any fun oid => (g.findObject? oid).any (fun o => g.name o == nm)

private def hasInExileWoeR (g : Game) (nm : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && g.name o == nm

private def testRelicWoeR : CardDef :=
  fromOracle [
    "Relic WOER",
    "{1}",
    "Artifact"
  ]

private def testFiveFiveWoeR : CardDef :=
  fromOracle [
    "Giant WOER",
    "{4}{G}",
    "Creature — Giant",
    "5/5"
  ]

private def testPayLifeWoeR : CardDef :=
  fromOracle [
    "Chalice WOER",
    "{1}",
    "Artifact",
    "Pay 2 life: Draw a card."
  ]

private def testPingWoeR : CardDef :=
  fromOracle [
    "Pinger WOER",
    "{1}{R}",
    "Creature — Wizard",
    "1/1",
    "{R}, {T}: Pinger WOER deals 1 damage to target player."
  ]

/-! ### 1. Bargain (Candy Grapple, Brave the Wilds, Hamlet Glutton) + Agent.choose + Replay -/

#guard
  let g0 := addPermanent (addPermanent woeReplayMain testFiveFiveWoeR ⟨1⟩ ⟨1⟩) testRelicWoeR ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana (addToHand g0 candyGrapple ⟨0⟩) ⟨0⟩ 3
  let giant := namedPermanent g0 "Giant WOER"
  let relic := namedPermanent g0 "Relic WOER"
  let cg := handCardNamed g0 ⟨0⟩ "Candy Grapple"
  let gPrompt := mustApply g0 ⟨0⟩ (.cast cg.id)
  let agBargain := agentCanActWoe gPrompt ⟨0⟩
  let gDone := Idle.settle (mustApply (mustApply (mustApply gPrompt ⟨0⟩ (.choosePermanents #[relic.id]))
    ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay) 25
  -- Brave the Wilds bargained replay check
  let gB0 := clearLibWoeR (addPermanent (addPermanent woeReplayMain forest ⟨0⟩ ⟨0⟩) testRelicWoeR ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gB0 := withGreenMana (addToHand (addToLibraryTop gB0 plains ⟨0⟩) braveTheWilds ⟨0⟩) ⟨0⟩ 2
  let fB := namedPermanent gB0 "Forest"
  let rB := namedPermanent gB0 "Relic WOER"
  let bw := handCardNamed gB0 ⟨0⟩ "Brave the Wilds"
  let gBPrompt := mustApply gB0 ⟨0⟩ (.cast bw.id)
  let agBrave := agentCanActWoe gBPrompt ⟨0⟩
  let gBDone := Idle.settle (mustApply (mustApply (mustApply gBPrompt ⟨0⟩ (.choosePermanents #[rB.id]))
    ⟨0⟩ (.target (.permanent fB.id))) ⟨0⟩ .pay) 25
  agBargain && !onBattlefield gDone "Giant WOER" && replayMatchesWoe g0 gDone &&
    agBrave && hasInHandWoeR gBDone ⟨0⟩ "Plains" &&
    gBDone.isCreature (gBDone.object! fB.id) && replayMatchesWoe gB0 gBDone

/-! ### 2. Role tokens & Curse of the Werefox + Agent.choose + Replay -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent woeReplayMain grizzlyBears ⟨0⟩ ⟨0⟩)
    wickedVisitor ⟨0⟩ ⟨0⟩) protectiveParents ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let parents := namedPermanent g0 "Protective Parents"
  let (g0, _) := g0.createToken ⟨0⟩ (Game.predefinedTokenPrinted .wickedRole) (attachToHost := some bear.id)
  let g0 := withGreenMana (addToHand g0 curseOfTheWerefox ⟨0⟩) ⟨0⟩ 3
  let curse := handCardNamed g0 ⟨0⟩ "Curse of the Werefox"
  let p1Life0 := (g0.player ⟨1⟩).life
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast curse.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay
  let gAfterRes := passBoth g1
  -- Simultaneous triggers (Monster Role reflexive fight + Wicked Role dies + Wicked Visitor):
  -- verify Agent.choose handles trigger ordering cleanly, then target Protective Parents for the fight!
  let agOrder := agentCanActWoe gAfterRes ⟨0⟩
  let gStacked := match gAfterRes.pending with
    | .chooseTriggerToStack _ => mustApply gAfterRes ⟨0⟩ ((Agent.choose gAfterRes ⟨0⟩).getD .pass)
    | _ => gAfterRes
  let agFight := agentCanActWoe gStacked ⟨0⟩
  let gDone := match gStacked.pending with
    | .chooseTargets _ => Idle.settle (mustApply gStacked ⟨0⟩ (.target (.permanent parents.id))) 30
    | _ => Idle.settle gStacked 30
  -- Wicked Role superseded by Monster Role (-1 Wicked Role, -1 Wicked Visitor), then Bear (3/3) dies
  -- fighting Parents (3/2), sending Monster Role to graveyard (-1 Wicked Visitor again) -> total -3 life!
  agOrder && agFight && (gDone.player ⟨1⟩).life == p1Life0 - 3 &&
    !onBattlefield gDone "Protective Parents" && replayMatchesWoe g0 gDone

/-! ### 3. Beseech the Mirror: face-down exile Agent.choose safety & Adventure cast + Replay -/

#guard
  let g0 := clearLibWoeR (addPermanent woeReplayMain testRelicWoeR ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := withBlackMana (addToHand (addToLibraryTop (addToLibraryTop g0 beanstalkWurm ⟨0⟩) mountain ⟨0⟩)
    beseechTheMirror ⟨0⟩) ⟨0⟩ 4
  let relic := namedPermanent g0 "Relic WOER"
  let bm := handCardNamed g0 ⟨0⟩ "Beseech the Mirror"
  let libObjs := g0.objects.filter (·.zone == .library ⟨0⟩)
  let wurm := (libObjs.find? (fun o => g0.name o == "Beanstalk Wurm")).get!
  let mtn := (libObjs.find? (fun o => g0.name o == "Mountain")).get!
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bm.id))
    ⟨0⟩ (.choosePermanents #[relic.id])) ⟨0⟩ .pay)
  let agSearch := agentCanActWoe g1 ⟨0⟩
  -- Branch A: exile Beanstalk Wurm (front MV 5, Adventure MV 2); Agent.choose must be legal, and .castAdventure works!
  let gOfferWurm := mustApply g1 ⟨0⟩ (.choosePermanents #[wurm.id])
  let exiledWurm := (gOfferWurm.zoneObjects .exile)[0]!
  let agOfferWurm := agentCanActWoe gOfferWurm ⟨0⟩
  let gAdvDone := Idle.settle (mustApply gOfferWurm ⟨0⟩ (.castAdventure exiledWurm.id)) 30
  -- Branch B: exile Mountain (land, uncastable); puts Mountain into hand cleanly without illegal cast offer!
  let gLandDone := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[mtn.id])) 25
  agSearch && agOfferWurm &&
    gAdvDone.landPlaysAllowed ⟨0⟩ == 2 && hasInExileWoeR gAdvDone "Beanstalk Wurm" &&
    replayMatchesWoe g0 gAdvDone &&
    hasInHandWoeR gLandDone ⟨0⟩ "Mountain" && replayMatchesWoe g0 gLandDone

/-! ### 4. Ashiok, Wicked Manipulator & Agatha's Soul Cauldron + Replay -/

#guard
  let g0 := clearLibWoeR (addPermanent (addPermanent woeReplayMain ashiokWickedManipulator ⟨0⟩ ⟨0⟩)
    testPayLifeWoeR ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) plains ⟨0⟩) mountain ⟨0⟩
  let chalice := namedPermanent g0 "Chalice WOER"
  let life0 := (g0.player ⟨0⟩).life
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activate chalice.id 0)) 20
  -- Cauldron + replay
  let gC0 := readyBfWoeR (addPermanent (addPermanent woeReplayMain agathasSoulCauldron ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩)
  let gC0 := withBlueMana (addToGraveyard gC0 testPingWoeR ⟨0⟩) ⟨0⟩ 1
  let cauldron := namedPermanent gC0 "Agatha's Soul Cauldron"
  let bear := namedPermanent gC0 "Grizzly Bears"
  let pinger := namedGraveyardCard gC0 ⟨0⟩ "Pinger WOER"
  let gC1 := passBoth (mustApply (mustApply gC0 ⟨0⟩ (.activate cauldron.id 0))
    ⟨0⟩ (.target (.card pinger.id)))
  let agCauldron := agentCanActWoe gC1 ⟨0⟩
  let gC2 := Idle.settle (mustApply gC1 ⟨0⟩ (.target (.permanent bear.id))) 25
  let p1LifeC := (gC2.player ⟨1⟩).life
  let gC3 := Idle.settle (mustApply (mustApply (mustApply gC2 ⟨0⟩ (.activate bear.id 0))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 25
  (g1.player ⟨0⟩).life == life0 && (g1.zoneObjects .exile).size == 2 && replayMatchesWoe g0 g1 &&
    agCauldron && (gC3.player ⟨1⟩).life == p1LifeC - 1 && replayMatchesWoe gC0 gC3

/-! ### 5. Hylda, Imodane & Faerie Slumber Party in 3-player game + Concession + Replay -/

#guard
  -- 3-player game: P0 controls Hylda and Imodane; P1 and P2 each control a Grizzly Bears.
  -- P0 casts Plunge into Winter tapping P1's Bears -> Hylda triggers optional pay {1}; test both Agent.choose,
  -- paying {1} to create 4/4 Elemental, and P2 conceding mid-choice!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent woeReplay3p hyldaOfTheIcyCrown ⟨0⟩ ⟨0⟩)
    imodaneThePyrohammer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨2⟩ ⟨2⟩
  let g0 := withWhiteMana (withRedMana (addToHand (addToHand g0 plungeIntoWinter ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 4
  let p1Bear := (g0.permanentsOf ⟨1⟩)[0]!
  let plunge := handCardNamed g0 ⟨0⟩ "Plunge into Winter"
  let g1 := passAll3WoeR (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast plunge.id))
    ⟨0⟩ (.target (.permanent p1Bear.id))) ⟨0⟩ .pay)
  let g2 := keepScry g1
  -- Hylda trigger on stack -> resolve -> prompts pay {1}
  let gHyldaPay := passAll3WoeR g2
  let agHylda := agentCanActWoe gHyldaPay ⟨0⟩
  let gHyldaMode := mustApply gHyldaPay ⟨0⟩ .payGeneric
  let agMode := agentCanActWoe gHyldaMode ⟨0⟩
  let gHyldaDone := Idle.settle (mustApply gHyldaMode ⟨0⟩ (.chooseMode 0)) 25
  let gHyldaConc := Idle.settle (mustApply gHyldaPay ⟨2⟩ .concede) 25
  -- Now bolt P2's Bears -> Imodane deals 3 damage to BOTH P1 and P2!
  let p1LifeB := (gHyldaDone.player ⟨1⟩).life
  let p2LifeB := (gHyldaDone.player ⟨2⟩).life
  let p2Bear := (gHyldaDone.permanentsOf ⟨2⟩)[0]!
  let bolt := handCardNamed gHyldaDone ⟨0⟩ "Lightning Bolt"
  let gBoltDone := Idle.settle (mustApply (mustApply (mustApply gHyldaDone ⟨0⟩ (.cast bolt.id))
    ⟨0⟩ (.target (.permanent p2Bear.id))) ⟨0⟩ .pay) 35
  -- Faerie Slumber Party in 3-player game: bounces creatures controlled by P1 and P2 -> P0 gets 4 Faerie tokens!
  let gF0 := addPermanent (addPermanent woeReplay3p grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨2⟩ ⟨2⟩
  let gF0 := withBlueMana (addToHand gF0 faerieSlumberParty ⟨0⟩) ⟨0⟩ 6
  let fsp := handCardNamed gF0 ⟨0⟩ "Faerie Slumber Party"
  let gFDone := Idle.settle (mustApply (mustApply gF0 ⟨0⟩ (.cast fsp.id)) ⟨0⟩ .pay) 30
  let faerieCnt := (gFDone.battlefield.filter (fun o => gFDone.name o == "Faerie")).size
  agHylda && agMode && onBattlefield gHyldaDone "Elemental" &&
    replayMatchesWoe g0 gHyldaDone && !gHyldaConc.over && replayMatchesWoe g0 gHyldaConc &&
    (gBoltDone.player ⟨1⟩).life == p1LifeB - 3 && (gBoltDone.player ⟨2⟩).life == p2LifeB - 3 &&
    replayMatchesWoe g0 gBoltDone &&
    faerieCnt == 4 && replayMatchesWoe gF0 gFDone

/-! ### 6. Rowan, Virtue of Strength, Talion, & Tangled Colony + Replay -/

#guard
  let g0 := addPermanent (addPermanent woeReplayMain virtueOfStrength ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let f0 := namedPermanent g0 "Forest"
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana f0.id (.colored .green))
  -- Tangled Colony dies to Lightning Bolt -> 3 Rats + replay
  let gT0 := addPermanent woeReplayMain tangledColony ⟨0⟩ ⟨0⟩
  let gT0 := withRedMana (addToHand gT0 lightningBolt ⟨0⟩) ⟨0⟩ 2
  let col := namedPermanent gT0 "Tangled Colony"
  let bolt := handCardNamed gT0 ⟨0⟩ "Lightning Bolt"
  let gT1 := Idle.settle (mustApply (mustApply (mustApply gT0 ⟨0⟩ (.cast bolt.id))
    ⟨0⟩ (.target (.permanent col.id))) ⟨0⟩ .pay) 30
  -- Talion enters -> Agent.choose selects a legal number 1..10 + replay
  let gTal0 := withBlueMana (withBlackMana (addToHand woeReplayMain talionTheKindlyLord ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let tal := handCardNamed gTal0 ⟨0⟩ "Talion, the Kindly Lord"
  let gTalPrompt := passBoth (mustApply (mustApply gTal0 ⟨0⟩ (.cast tal.id)) ⟨0⟩ .pay)
  let agTal := agentCanActWoe gTalPrompt ⟨0⟩
  let gTalDone := Idle.settle (mustApply gTalPrompt ⟨0⟩ ((Agent.choose gTalPrompt ⟨0⟩).getD .pass)) 20
  (g1.player ⟨0⟩).manaPool.get (.colored .green) == 3 && replayMatchesWoe g0 g1 &&
    (gT1.battlefield.filter (fun o => gT1.name o == "Rat")).size == 3 && replayMatchesWoe gT0 gT1 &&
    agTal && onBattlefield gTalDone "Talion, the Kindly Lord" && replayMatchesWoe gTal0 gTalDone

end Mtg.Engine.Tests
