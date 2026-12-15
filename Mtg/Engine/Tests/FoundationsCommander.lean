import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Magic: The Gathering Foundations Commander (FDC) gameplay and mechanic smoke tests

Exercises signature FDC cards and rules interactions not duplicated in
`FdcOracleTests`:
- `All Is Dust` simultaneous sacrifice of all colored permanents while sparing colorless artifacts and lands
- `Dragonhawk, Fate's Tempest` ETB impulse-exile, play permission until next end step, and delayed end-step burn for remaining exiled cards
- `Emeria Shepherd` Landfall graveyard-to-hand return for a non-Plains land and graveyard-to-battlefield return for a Plains
- `Endless Atlas` activation gated on controlling three or more lands with the same name
- `Ezuri's Predation` creating 4/4 Phyrexian Beast tokens and fighting each opponent creature simultaneously one-to-one
- `Goddric, Cloaked Reveler` Celebration becoming a 4/4 flying Dragon with firebreathing `{R}`
- `Hit the Mother Lode` Discover 10 creating tapped Treasure tokens equal to `10 - discovered MV`
- `Kalitas, Traitor of Ghet` exiling dying nontoken opponent creatures instead and creating 2/2 black Zombie tokens while leaving token deaths unreplaced
- `Ram Through` non-trample creature damage vs. trample excess damage to controller
- `Tangleweave Armor` Living weapon creating and equipping a 0/0 Phyrexian Germ and scaling with commander mana value in the command zone
- `Agent.choose` playing an FDC card cleanly
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def fdcSmokeMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfFdc (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def skipUntilPendingFdc (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingFdc fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingFdc (applyIdle g) pred n

private def clearLibraryFdc (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def isErrFdc {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def trampleSixSixFdc : CardDef :=
  fromOracle [
    "Trample Giant FDC Test",
    "{4}{G}{G}",
    "Creature — Giant",
    "6/6",
    "Trample",
  ]

#guard
  -- All Is Dust: each player simultaneously sacrifices all colored permanents they control,
  -- while colorless artifacts (Endless Atlas) and lands (Forest) survive!
  let g0 := addPermanent (addPermanent fdcSmokeMain grizzlyBears ⟨0⟩ ⟨0⟩) endlessAtlas ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 hillGiant ⟨1⟩ ⟨1⟩) forest ⟨1⟩ ⟨1⟩
  let g0 := (addToHand g0 allIsDust ⟨0⟩).addMana ⟨0⟩ .colorless 7
  let aid := handCardNamed g0 ⟨0⟩ "All Is Dust"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast aid.id)) ⟨0⟩ .pay) 50
  !onBattlefield g1 "Grizzly Bears" && !onBattlefield g1 "Hill Giant" &&
    onBattlefield g1 "Endless Atlas" && onBattlefield g1 "Forest"

#guard
  -- Dragonhawk, Fate's Tempest: enters as a 5/5 (1 creature with power ≥ 4), exiles top card
  -- (Shock); playing Shock from exile leaves 0 exiled cards (0 end-step burn), whereas leaving
  -- it exiled deals 2 damage to each opponent at the beginning of your next end step!
  let gBase := clearLibraryFdc (withRedMana (addToHand fdcSmokeMain dragonhawkFatesTempest ⟨0⟩) ⟨0⟩ 6) ⟨0⟩
  let gBase := addToLibraryTop (addToLibraryTop (addToLibraryTop gBase plains ⟨0⟩) mountain ⟨0⟩) shock ⟨0⟩
  let dh := handCardNamed gBase ⟨0⟩ "Dragonhawk, Fate's Tempest"
  let gEtb := Idle.settle (mustApply (mustApply gBase ⟨0⟩ (.cast dh.id)) ⟨0⟩ .pay) 50
  let shEx? := gEtb.objects.find? fun o => o.zone == .exile && o.printed.name == "Shock"
  -- Branch A: leave Shock exiled -> at your end step Dragonhawk deals 2 to P1 (life 20 -> 18)
  let gEndNoPlay := Idle.settle (skipTo gEtb .end 80) 40
  let noPlayOk := shEx?.isSome && (gEndNoPlay.player ⟨1⟩).life == 18
  -- Branch B: cast Shock from exile targeting P1 (life 20 -> 18) -> 0 exiled at end step (still 18)
  let playOk :=
    match shEx? with
    | some shEx =>
      let gCast := Idle.settle (mustApply (mustApply (mustApply gEtb ⟨0⟩ (.cast shEx.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 50
      let gEndPlay := Idle.settle (skipTo gCast .end 80) 40
      (gEndPlay.player ⟨1⟩).life == 18
    | none => false
  noPlayOk && playOk

#guard
  -- Emeria Shepherd: Landfall with a Forest returns target nonland permanent card from graveyard
  -- to hand; Landfall with a Plains lets you return it directly to the battlefield instead!
  let gBase := addToGraveyard (addPermanent fdcSmokeMain emeriaShepherd ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩
  -- Branch A: play Forest -> accept optional return to hand
  let gFor := addToHand gBase forest ⟨0⟩
  let forCard := handCardNamed gFor ⟨0⟩ "Forest"
  let bearsGy := (gFor.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Grizzly Bears").get!
  let gTgtA := skipUntilPendingFdc (mustApply gFor ⟨0⟩ (.playLand forCard.id))
    (fun | .chooseTargets .. => true | _ => false) 30
  let gOptA := skipUntilPendingFdc (mustApply gTgtA ⟨0⟩ (.target (.card bearsGy.id)))
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gDoneA := Idle.settle (mustApply gOptA ⟨0⟩ .accept) 40
  let forestOk := (gDoneA.handObjects ⟨0⟩).any (·.printed.name == "Grizzly Bears") && !onBattlefield gDoneA "Grizzly Bears"
  -- Branch B: play Plains -> accept optional return directly to battlefield
  let gPln := addToHand gBase plains ⟨0⟩
  let plnCard := handCardNamed gPln ⟨0⟩ "Plains"
  let bearsGyB := (gPln.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Grizzly Bears").get!
  let gTgtB := skipUntilPendingFdc (mustApply gPln ⟨0⟩ (.playLand plnCard.id))
    (fun | .chooseTargets .. => true | _ => false) 30
  let gOptB := skipUntilPendingFdc (mustApply gTgtB ⟨0⟩ (.target (.card bearsGyB.id)))
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gDoneB := Idle.settle (mustApply gOptB ⟨0⟩ .accept) 40
  let plainsOk := onBattlefield gDoneB "Grizzly Bears"
  forestOk && plainsOk

#guard
  -- Endless Atlas: can't activate with only two Mountains, CAN activate with three Mountains!
  let gTwo := (addPermanent (addPermanent (addPermanent fdcSmokeMain endlessAtlas ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩).addMana ⟨0⟩ .colorless 2
  let eaTwo := namedPermanent gTwo "Endless Atlas"
  let blockedTwo := isErrFdc (gTwo.apply ⟨0⟩ (.activate eaTwo.id 0))
  let gThree := addToLibraryTop (addPermanent gTwo mountain ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩
  let eaThree := namedPermanent gThree "Endless Atlas"
  let gDrawn := Idle.settle (mustApply (mustApply gThree ⟨0⟩ (.activate eaThree.id 0)) ⟨0⟩ .pay) 40
  blockedTwo && (gDrawn.handObjects ⟨0⟩).any (·.printed.name == "Grizzly Bears")

#guard
  -- Ezuri's Predation (rulings 8266, 8277, 8410): opponent controls a 2/2 (Grizzly Bears) and
  -- a 6/6 (Trample Giant); creates two 4/4 Phyrexian Beast tokens and prompts the caster to
  -- choose which Beast fights which opposing creature before executing both fights simultaneously:
  -- choosing Bears for Beast #0 leaves Beast #0 alive with 2 dmg (Beast #1 dies to 6/6);
  -- choosing Giant for Beast #0 kills Beast #0 and leaves Beast #1 alive with 2 dmg!
  let g0 := addPermanent (addPermanent fdcSmokeMain grizzlyBears ⟨1⟩ ⟨1⟩) trampleSixSixFdc ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (addToHand g0 ezurisPredation ⟨0⟩) ⟨0⟩ 8
  let ep := handCardNamed g0 ⟨0⟩ "Ezuri's Predation"
  let bearsId := (namedPermanent g0 "Grizzly Bears").id
  let giantId := (namedPermanent g0 "Trample Giant FDC Test").id
  let gPick := skipUntilPendingFdc (mustApply (mustApply g0 ⟨0⟩ (.cast ep.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseObjects { action := .pairFightNext .., .. }) => true | _ => false) 60
  let curBeastId? : Option ObjectId :=
    match gPick.pending with
    | .resolutionChoice _ (.chooseObjects { action := .pairFightNext _ true cur .., .. }) => some cur
    | _ => none
  let beastsAtPick := gPick.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .beast
  -- Pairing A: assign curBeast -> Grizzly Bears (curBeast survives with 2 dmg, other dies to 6/6)
  let gA := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[bearsId])) 60
  let survA := gA.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .beast
  -- Pairing B: assign curBeast -> Trample Giant (curBeast dies to 6/6, OTHER Beast survives with 2 dmg!)
  let gB := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[giantId])) 60
  let survB := gB.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .beast
  let aOk := !onBattlefield gA "Grizzly Bears" && onBattlefield gA "Trample Giant FDC Test" &&
    survA.size == 1 && (survA[0]?.map (·.id)) == curBeastId? && (survA[0]?.map (·.status.damage)) == some 2
  let bOk := !onBattlefield gB "Grizzly Bears" && onBattlefield gB "Trample Giant FDC Test" &&
    survB.size == 1 && (survB[0]?.map (·.id)) != curBeastId? && (survB[0]?.map (·.status.damage)) == some 2
  beastsAtPick.size == 2 && curBeastId?.isSome && aOk && bOk

#guard
  -- Goddric, Cloaked Reveler: starts as a 3/3 Human Noble without flying;
  -- after two nonland permanents enter under your control this turn (Celebration),
  -- becomes a 4/4 flying Dragon and gains "{R}: Dragons you control get +1/+0 until end of turn"!
  let g0 := withRedMana (addToHand (addToHand fdcSmokeMain goddricCloakedReveler ⟨0⟩) ichorWellspring ⟨0⟩) ⟨0⟩ 6
  let godCard := handCardNamed g0 ⟨0⟩ "Goddric, Cloaked Reveler"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast godCard.id)) ⟨0⟩ .pay) 40
  let god1 := namedPermanent g1 "Goddric, Cloaked Reveler"
  let beforeCel := g1.power god1 == 3 && g1.toughness god1 == 3 && !g1.hasFlying god1 && !(g1.subtypes god1).contains .dragon
  let iwCard := handCardNamed g1 ⟨0⟩ "Ichor Wellspring"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast iwCard.id)) ⟨0⟩ .pay) 50
  let god2 := namedPermanent g2 "Goddric, Cloaked Reveler"
  let afterCel := g2.power god2 == 4 && g2.toughness god2 == 4 && g2.hasFlying god2 && (g2.subtypes god2).contains .dragon
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate god2.id 0)) ⟨0⟩ .pay) 40
  let god3 := namedPermanent g3 "Goddric, Cloaked Reveler"
  beforeCel && afterCel && g3.power god3 == 5 && g3.toughness god3 == 4

#guard
  -- Hit the Mother Lode: Discover 10 finds a 3-MV creature (Hill Giant MV 4 -> 6 tapped Treasures;
  -- Gray Ogre MV 3 -> 7 tapped Treasures); declining to cast puts it into hand, then creates 7 tapped Treasures!
  let g0 := clearLibraryFdc (withRedMana (addToHand fdcSmokeMain hitTheMotherLode ⟨0⟩) ⟨0⟩ 7) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 grayOgre ⟨0⟩) mountain ⟨0⟩
  let hml := handCardNamed g0 ⟨0⟩ "Hit the Mother Lode"
  let gDisc := skipUntilPendingFdc (mustApply (mustApply g0 ⟨0⟩ (.cast hml.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 50
  let gDone := Idle.settle (mustApply gDisc ⟨0⟩ .decline) 60
  let treasures := gDone.battlefield.filter fun o => o.printed.isToken && o.printed.name == "Treasure" && o.status.tapped
  (gDone.handObjects ⟨0⟩).any (·.printed.name == "Gray Ogre") && treasures.size == 7

#guard
  -- Kalitas, Traitor of Ghet (CR 614.1a, rulings 5537, 8248, 8280): when an opponent's nontoken
  -- creature (Grizzly Bears) would die, exile it and create a 2/2 black Zombie token DIRECTLY as
  -- part of the replacement with NO stack trigger/window; a dying opponent token is NOT replaced!
  let g0 := addPermanent (addPermanent fdcSmokeMain kalitasTraitorOfGhet ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let (g0, tokObj) := g0.createToken ⟨1⟩ (Game.creatureToken "Goblin" #[.goblin] 1 1 (some .red))
  let g0 := withRedMana (addToHand (addToHand g0 shock ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 2
  let bears := namedPermanent g0 "Grizzly Bears"
  let sh1 := handCardNamed g0 ⟨0⟩ "Shock"
  let gShockOnStack := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh1.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay
  -- Resolve Shock with a single priority round (NO extra passes for any reflexive trigger!):
  let g1 := mustApply (mustApply gShockOnStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let zombies1 := g1.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .zombie && g1.controlledBy o ⟨0⟩
  let bearsExiled := g1.objects.any fun o => o.zone == .exile && o.printed.name == "Grizzly Bears"
  let noStackTrigger := g1.stack.isEmpty && g1.pending == .none
  let sh2 := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast sh2.id)) ⟨0⟩ (.target (.permanent tokObj.id))) ⟨0⟩ .pay) 50
  let zombies2 := g2.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .zombie && g2.controlledBy o ⟨0⟩
  bearsExiled && noStackTrigger && zombies1.size == 1 && zombies2.size == 1

#guard
  -- Ram Through: non-trample 6/6 deals 6 to opponent's 2/2 and 0 to opponent;
  -- trample 6/6 deals 2 lethal to opponent's 2/2 and 4 excess simultaneously to opponent!
  let gNoTr := addPermanent (addPermanent fdcSmokeMain hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gNoTr := withGreenMana (addToHand gNoTr ramThrough ⟨0⟩) ⟨0⟩ 2
  let hg := namedPermanent gNoTr "Hill Giant"
  let b1 := namedPermanent gNoTr "Grizzly Bears"
  let rt1 := handCardNamed gNoTr ⟨0⟩ "Ram Through"
  let gRes1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gNoTr ⟨0⟩ (.cast rt1.id)) ⟨0⟩ (.target (.permanent hg.id))) ⟨0⟩ (.target (.permanent b1.id))) ⟨0⟩ .pay) 50
  let noTrOk := !onBattlefield gRes1 "Grizzly Bears" && (gRes1.player ⟨1⟩).life == 20
  let gTr := addPermanent (addPermanent fdcSmokeMain trampleSixSixFdc ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gTr := withGreenMana (addToHand gTr ramThrough ⟨0⟩) ⟨0⟩ 2
  let tr := namedPermanent gTr "Trample Giant FDC Test"
  let b2 := namedPermanent gTr "Grizzly Bears"
  let rt2 := handCardNamed gTr ⟨0⟩ "Ram Through"
  let gRes2 := Idle.settle (mustApply (mustApply (mustApply (mustApply gTr ⟨0⟩ (.cast rt2.id)) ⟨0⟩ (.target (.permanent tr.id))) ⟨0⟩ (.target (.permanent b2.id))) ⟨0⟩ .pay) 50
  let trOk := !onBattlefield gRes2 "Grizzly Bears" && (gRes2.player ⟨1⟩).life == 16
  noTrOk && trOk

#guard
  -- Tangleweave Armor: Living weapon creates a 0/0 Phyrexian Germ token and attaches to it;
  -- while your commander (MV 5 Dragonhawk) is in the command zone, equipped Germ gets +5/+5!
  let (g0, _) := fdcSmokeMain.allocObject dragonhawkFatesTempest ⟨0⟩ .command none (isCommander := true)
  let g0 := withGreenMana (addToHand g0 tangleweaveArmor ⟨0⟩) ⟨0⟩ 4
  let twa := handCardNamed g0 ⟨0⟩ "Tangleweave Armor"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast twa.id)) ⟨0⟩ .pay) 50
  let germs := g1.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .germ
  match germs[0]? with
  | some germ => g1.power germ == 5 && g1.toughness germ == 5
  | none => false

#guard
  -- Agent.choose cleanly plays an FDC creature (`Pugnacious Hammerskull`) from hand when mana is available.
  let g0 := withGreenMana (addToHand fdcSmokeMain pugnaciousHammerskull ⟨0⟩) ⟨0⟩ 3
  match Agent.choose g0 ⟨0⟩ with
  | some act => (g0.apply ⟨0⟩ act).isOk
  | none => false

end Mtg.Engine.Tests
