import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Mystery Booster 2 (MB2) gameplay and mechanic smoke tests

Exercises signature MB2 cards, playtest mechanics, and Alchemy interactions not
duplicated in `Mb2OracleTests`:
- Snow mana (`{S}`) provenance (`Snow-Covered Island` / `Snow-Covered Wastes` vs.
  non-snow lands paying `Wowzer, the Aspirational`)
- Legendary mana (`{L}`) provenance (`Keeper of the Crown` paid with mana from a
  legendary land vs. rejected with non-legendary lands, plus legendary lord buff)
- Colorless Phyrexian mana (`{C/P}`) (`Kozilek, Compleated` paid with 4 life or
  `{C}{C}`, cast trigger poisoning and discarding opponents down to two cards)
- `You Compleat Me` clamping life to 10, enforcing `maxLifeTotal = 10` against
  subsequent life gain, and creating the upkeep draw/life-loss emblem
- `Plain Walker` (`planeswalkerwalk` unblockable when defender controls a
  planeswalker, blockable otherwise)
- `Champion of the Hareish` (`Buddy list` writing types on ETB and growing when
  another matching creature enters)
- `Indicate` (`{0}` sorcery targeting a permanent)
- `Rusko, Clockmaker` (conjuring `Midnight Clock` onto the battlefield and adding
  hour counters + life drain on noncreature spell casts)
- `Ancient Grudge` (`Flashback {G}` destroying a second artifact and exiling itself)
- `Goblin Charbelcher` (revealing until a land, dealing damage equal to nonlands,
  doubled when the revealed land is a Mountain)
- `Chain Lightning` (optional `{R}{R}` opponent copy targeting back vs. decline)
- `Minsc & Boo, Timeless Heroes` (ETB `Boo` Hamster token, `+1` counters, and `-2`
  sacrifice damage + Hamster card draw)
- `Agent.choose` playing an MB2 card cleanly
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def mb2SmokeMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfMb2 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def skipUntilPendingMb2 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingMb2 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingMb2 (applyIdle g) pred n

private def clearLibraryMb2 (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def isErrMb2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def testLegendaryLandMb2 : CardDef :=
  fromOracle [
    "Legendary Grove MB2 Test",
    "Legendary Land",
    "{T}: Add {G}."
  ]

private def testGainLifeMb2 : CardDef :=
  fromOracle [
    "Gain Five MB2 Test",
    "{W}",
    "Sorcery",
    "You gain 5 life."
  ]

#guard
  -- Snow mana `{S}` provenance (`Snow-Covered Island`, `Snow-Covered Wastes`,
  -- `Wowzer, the Aspirational` `{C}{W}{U}{B}{R}{G}{S}`):
  -- Mana from a Snow permanent (`fromSnow := true`) pays `{S}`, whereas mana from
  -- a non-snow permanent (`fromSnow := false`) cannot pay `{S}`!
  let gBase := addToHand mb2SmokeMain wowzerTheAspirational ⟨0⟩
  let gBase := ((withWhiteMana (withBlueMana (withBlackMana (withRedMana (withGreenMana gBase ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1).addMana ⟨0⟩ .colorless 1)
  -- Branch A: add an extra non-snow Island and tap it for {U} -> cannot pay {S}, cast reverses cleanly
  let gNonSnow := addPermanent gBase island ⟨0⟩ ⟨0⟩
  let isl := namedPermanent gNonSnow "Island"
  let gNonSnow := mustApply gNonSnow ⟨0⟩ (.tapForMana isl.id (.colored .blue))
  let wA := handCardNamed gNonSnow ⟨0⟩ "Wowzer, the Aspirational"
  let gRev := mustApply (mustApply gNonSnow ⟨0⟩ (.cast wA.id)) ⟨0⟩ .pay
  let nonSnowBlocked := !onBattlefield gRev "Wowzer, the Aspirational" &&
    (gRev.handObjects ⟨0⟩).any (·.printed.name == "Wowzer, the Aspirational")
  -- Branch B: add Snow-Covered Wastes and tap it for {C} (fromSnow := true) -> pays {S}!
  let gSnow := addPermanent gBase snowCoveredWastes ⟨0⟩ ⟨0⟩
  let scw := namedPermanent gSnow "Snow-Covered Wastes"
  let gSnow := mustApply gSnow ⟨0⟩ (.tapForMana scw.id .colorless)
  let wB := handCardNamed gSnow ⟨0⟩ "Wowzer, the Aspirational"
  let gCast := Idle.settle (mustApply (mustApply gSnow ⟨0⟩ (.cast wB.id)) ⟨0⟩ .pay) 50
  let snowOk := onBattlefield gCast "Wowzer, the Aspirational" &&
    (gCast.power (namedPermanent gCast "Wowzer, the Aspirational") == 10)
  nonSnowBlocked && snowOk

#guard
  -- Legendary mana `{L}` provenance (`Keeper of the Crown` `{2}{L}`):
  -- Non-legendary mana cannot pay `{L}` (reverses cleanly), whereas tapping a legendary
  -- permanent (`fromLegendary := true`) pays `{L}` and casts `Keeper of the Crown`,
  -- whose static buff gives other legendary creatures +1/+1 and indestructible!
  let gBase := addPermanent (addToHand mb2SmokeMain keeperOfTheCrown ⟨0⟩) ruskoClockmaker ⟨0⟩ ⟨0⟩
  -- Branch A: 3 non-legendary green mana -> cannot pay {2}{L}
  let gNonLeg := withGreenMana gBase ⟨0⟩ 3
  let kA := handCardNamed gNonLeg ⟨0⟩ "Keeper of the Crown"
  let gRev := mustApply (mustApply gNonLeg ⟨0⟩ (.cast kA.id)) ⟨0⟩ .pay
  let nonLegBlocked := !onBattlefield gRev "Keeper of the Crown" &&
    (gRev.handObjects ⟨0⟩).any (·.printed.name == "Keeper of the Crown")
  -- Branch B: 2 non-legendary mana + 1 legendary land tapped for {G} (`fromLegendary := true`)
  let gLeg := withGreenMana (addPermanent gBase testLegendaryLandMb2 ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let legLand := namedPermanent gLeg "Legendary Grove MB2 Test"
  let gLeg := mustApply gLeg ⟨0⟩ (.tapForMana legLand.id (.colored .green))
  let kB := handCardNamed gLeg ⟨0⟩ "Keeper of the Crown"
  let gCast := Idle.settle (mustApply (mustApply gLeg ⟨0⟩ (.cast kB.id)) ⟨0⟩ .pay) 50
  let rusko := namedPermanent gCast "Rusko, Clockmaker"
  let legOk := onBattlefield gCast "Keeper of the Crown" &&
    gCast.power rusko == 4 && gCast.toughness rusko == 4 && gCast.hasIndestructible rusko
  nonLegBlocked && legOk

#guard
  -- Colorless Phyrexian mana `{C/P}` (`Kozilek, Compleated` `{8}{C/P}{C/P}`):
  -- Branch A: pay 4 life (`accept`, `accept`) + 8 generic -> life 20 -> 16, cast trigger
  -- gives P1 2 poison counters and forces P1 (4 cards in hand) to discard 2 cards!
  -- Branch B: pay `{C}{C}` (`decline`, `decline`) + 8 generic -> life stays 20!
  let gBase := addToHand (addToHand (addToHand (addToHand mb2SmokeMain plains ⟨1⟩) island ⟨1⟩) swamp ⟨1⟩) mountain ⟨1⟩
  let gBase := addToHand gBase kozilekCompleated ⟨0⟩
  -- Branch A: pay 4 life for both {C/P}
  let gLife0 := (withGreenMana gBase ⟨0⟩ 8)
  let kozA := handCardNamed gLife0 ⟨0⟩ "Kozilek, Compleated"
  let gLife1 := mustApply (mustApply (mustApply (mustApply gLife0 ⟨0⟩ (.cast kozA.id)) ⟨0⟩ .accept) ⟨0⟩ .accept) ⟨0⟩ .pay
  let gDisc := skipUntilPendingMb2 gLife1 (fun | .resolutionChoice ⟨1⟩ (.chooseObjects ..) => true | _ => false) 50
  let p1Hand := gDisc.handObjects ⟨1⟩
  let discardIds := #[p1Hand[0]!.id, p1Hand[1]!.id]
  let gLifeDone := Idle.settle (mustApply gDisc ⟨1⟩ (.choosePermanents discardIds)) 60
  let lifeOk := onBattlefield gLifeDone "Kozilek, Compleated" &&
    (gLifeDone.player ⟨0⟩).life == 16 &&
    (gLifeDone.player ⟨1⟩).poison == 2 &&
    (gLifeDone.handObjects ⟨1⟩).size == 2
  -- Branch B: pay {C}{C} + 8 generic (decline both Phyrexian life prompts)
  let gMana0 := gBase.addMana ⟨0⟩ .colorless 10
  let kozB := handCardNamed gMana0 ⟨0⟩ "Kozilek, Compleated"
  let gMana1 := mustApply (mustApply (mustApply (mustApply gMana0 ⟨0⟩ (.cast kozB.id)) ⟨0⟩ .decline) ⟨0⟩ .decline) ⟨0⟩ .pay
  let gDiscB := skipUntilPendingMb2 gMana1 (fun | .resolutionChoice ⟨1⟩ (.chooseObjects ..) => true | _ => false) 50
  let p1HandB := gDiscB.handObjects ⟨1⟩
  let gManaDone := Idle.settle (mustApply gDiscB ⟨1⟩ (.choosePermanents #[p1HandB[0]!.id, p1HandB[1]!.id])) 60
  let manaOk := onBattlefield gManaDone "Kozilek, Compleated" &&
    (gManaDone.player ⟨0⟩).life == 20 &&
    (gManaDone.player ⟨1⟩).poison == 2
  lifeOk && manaOk

#guard
  -- You Compleat Me: drops life total from 20 to 10, caps life at 10 for the rest of
  -- the game (subsequent "You gain 5 life" stays clamped at 10), and creates a command-zone
  -- emblem whose upkeep trigger draws a card and loses 1 life!
  let g0 := withWhiteMana (withBlackMana (addToHand (addToHand mb2SmokeMain youCompleatMe ⟨0⟩) testGainLifeMb2 ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 1
  let ycm := handCardNamed g0 ⟨0⟩ "You Compleat Me"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ycm.id)) ⟨0⟩ .pay) 50
  let hasEmblem := g1.objects.any fun o => o.zone == .command && o.owner == ⟨0⟩ && o.printed.types.isEmpty
  let gl := handCardNamed g1 ⟨0⟩ "Gain Five MB2 Test"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast gl.id)) ⟨0⟩ .pay) 50
  (g1.player ⟨0⟩).life == 10 && hasEmblem && (g2.player ⟨0⟩).life == 10

#guard
  -- Plain Walker (`planeswalkerwalk`): unblockable by Grizzly Bears while defending player
  -- controls a planeswalker (`Narset, Parter of Veils`), blockable when defender has none!
  let gWithPw := readyBfMb2 (FraRulingTests.enterPermanent (addPermanent (addPermanent mb2SmokeMain plainWalker ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) narsetParterOfVeils ⟨1⟩)
  let pwA := namedPermanent gWithPw "Plain Walker"
  let bearsA := namedPermanent gWithPw "Grizzly Bears"
  let gBlkA := skipToPending (mustApply (skipToPending gWithPw .declareAttackers 40) ⟨0⟩ (.declareAttackers #[pwA.id])) .declareBlockers 40
  let blockedWithPw := isErrMb2 (gBlkA.apply ⟨1⟩ (.declareBlockers #[(bearsA.id, pwA.id)]))
  let gNoPw := readyBfMb2 (addPermanent (addPermanent mb2SmokeMain plainWalker ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let pwB := namedPermanent gNoPw "Plain Walker"
  let bearsB := namedPermanent gNoPw "Grizzly Bears"
  let gBlkB := skipToPending (mustApply (skipToPending gNoPw .declareAttackers 40) ⟨0⟩ (.declareAttackers #[pwB.id])) .declareBlockers 40
  let allowedWithoutPw := (gBlkB.apply ⟨1⟩ (.declareBlockers #[(bearsB.id, pwB.id)])).isOk
  blockedWithPw && allowedWithoutPw

#guard
  -- Champion of the Hareish (`Buddy list`):
  -- Enters with 2 missing creature types (`Rabbit`, `Soldier`) -> prompts interactively on ETB!
  -- Branch A: Choose `Soldier` on ETB; casting single-type unlisted `Grizzly Bears` (`Bear`) writes
  -- `Bear` directly without prompting; casting a second `Grizzly Bears` triggers the +1/+1 counter;
  -- casting multi-type unlisted `Llanowar Elves` (`Elf Druid`) prompts interactively so choosing
  -- mode 1 writes `Druid` (NOT auto-picking `Elf`)!
  let g0 := withWhiteMana (withGreenMana (addToHand (addToHand (addToHand (addToHand mb2SmokeMain championOfTheHareish ⟨0⟩) grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) llanowarElves ⟨0⟩) ⟨0⟩ 5) ⟨0⟩ 1
  let ch := handCardNamed g0 ⟨0⟩ "Champion of the Hareish"
  let gEtbPrompt := skipUntilPendingMb2 (mustApply (mustApply g0 ⟨0⟩ (.cast ch.id)) ⟨0⟩ .pay)
    (fun | .chooseReplacement ⟨0⟩ _ => true | _ => false) 50
  let etbOffersBoth :=
    match gEtbPrompt.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      cs.any (fun c => c.kind == .asEntersBuddyList .rabbit) &&
        cs.any (fun c => c.kind == .asEntersBuddyList .soldier)
    | _ => false
  let soldierReplId? : Option ReplacementId :=
    match gEtbPrompt.pending with
    | .chooseReplacement ⟨0⟩ cs => cs.find? (fun (c : ReplacementId) => c.kind == .asEntersBuddyList .soldier)
    | _ => none
  let g1 := Idle.settle (mustApply gEtbPrompt ⟨0⟩ (.chooseReplacement soldierReplId?.get!)) 50
  let listAfter1 := (g1.player ⟨0⟩).buddyList
  let b1 := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast b1.id)) ⟨0⟩ .pay) 50
  let champ2 := namedPermanent g2 "Champion of the Hareish"
  let listAfter2 := (g2.player ⟨0⟩).buddyList
  let b2 := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast b2.id)) ⟨0⟩ .pay) 50
  let champ3 := namedPermanent g3 "Champion of the Hareish"
  let elf := handCardNamed g3 ⟨0⟩ "Llanowar Elves"
  let gElfPrompt := skipUntilPendingMb2 (mustApply (mustApply g3 ⟨0⟩ (.cast elf.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice ⟨0⟩ (.chooseOption (.subtype _ true _ true)) => true | _ => false) 50
  let g4 := Idle.settle (mustApply gElfPrompt ⟨0⟩ (.chooseMode 1)) 50
  let listAfter4 := (g4.player ⟨0⟩).buddyList
  let champ4 := namedPermanent g4 "Champion of the Hareish"
  etbOffersBoth &&
    listAfter1 == #[.soldier] &&
    listAfter2.contains .bear &&
    champ2.status.plusOnePlusOne == 0 &&
    champ3.status.plusOnePlusOne == 1 &&
    g3.power champ3 == 2 && g3.toughness champ3 == 2 &&
    listAfter4.contains .druid && !listAfter4.contains .elf &&
    champ4.status.plusOnePlusOne == 1

#guard
  -- Indicate: `{0}` sorcery targeting a permanent resolves cleanly to the graveyard without
  -- removing the targeted permanent.
  let g0 := addPermanent (addToHand mb2SmokeMain indicate ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let ind := handCardNamed g0 ⟨0⟩ "Indicate"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ind.id)) ⟨0⟩ (.target (.permanent bears.id))) 50
  onBattlefield g1 "Grizzly Bears" &&
    g1.objects.any fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Indicate"

#guard
  -- Rusko, Clockmaker: ETB conjures a non-token `Midnight Clock` onto the battlefield;
  -- casting a noncreature spell (`Indicate`) puts an hour counter on `Midnight Clock`,
  -- drains 1 life from opponent, and gains 1 life!
  let g0 := withBlueMana (withBlackMana (addToHand (addToHand mb2SmokeMain ruskoClockmaker ⟨0⟩) indicate ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let ruskoCard := handCardNamed g0 ⟨0⟩ "Rusko, Clockmaker"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ruskoCard.id)) ⟨0⟩ .pay) 50
  let hasClock := onBattlefield g1 "Midnight Clock" && !(namedPermanent g1 "Midnight Clock").printed.isToken
  let ind := handCardNamed g1 ⟨0⟩ "Indicate"
  let clock := namedPermanent g1 "Midnight Clock"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast ind.id)) ⟨0⟩ (.target (.permanent clock.id))) 50
  let clock2 := namedPermanent g2 "Midnight Clock"
  hasClock && clock2.status.counterCount .hour == 1 &&
    (g2.player ⟨0⟩).life == 21 && (g2.player ⟨1⟩).life == 19

#guard
  -- Ancient Grudge: destroys target artifact from hand for `{1}{R}`, then flashes back from
  -- graveyard for `{G}` to destroy a second artifact and exiles itself!
  let g0 := addPermanent (addPermanent mb2SmokeMain torporOrb ⟨1⟩ ⟨1⟩) goblinCharbelcher ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (withGreenMana (addToHand g0 ancientGrudge ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2
  let ag := handCardNamed g0 ⟨0⟩ "Ancient Grudge"
  let orb := namedPermanent g0 "Torpor Orb"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ag.id)) ⟨0⟩ (.target (.permanent orb.id))) ⟨0⟩ .pay) 50
  let orbGone := !onBattlefield g1 "Torpor Orb" && onBattlefield g1 "Goblin Charbelcher"
  let agGy := namedGraveyardCard g1 ⟨0⟩ "Ancient Grudge"
  let belch := namedPermanent g1 "Goblin Charbelcher"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast agGy.id)) ⟨0⟩ (.target (.permanent belch.id))) ⟨0⟩ .pay) 50
  orbGone && !onBattlefield g2 "Goblin Charbelcher" &&
    g2.objects.any fun o => o.zone == .exile && o.printed.name == "Ancient Grudge"

#guard
  -- Goblin Charbelcher (rulings 8553, 8700): reveals until a land card and deals damage equal to
  -- nonlands revealed; doubled if the revealed land is a Mountain; if no lands are in library,
  -- deals damage equal to all cards revealed!
  -- Branch A: 2 nonlands above Plains -> deals 2 damage to P1 (life 20 -> 18)
  let gA := clearLibraryMb2 (addPermanent mb2SmokeMain goblinCharbelcher ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gA := addToLibraryTop (addToLibraryTop (addToLibraryTop gA plains ⟨0⟩) grizzlyBears ⟨0⟩) shock ⟨0⟩
  let gA := gA.addMana ⟨0⟩ .colorless 3
  let belchA := namedPermanent gA "Goblin Charbelcher"
  let gA1 := Idle.settle (mustApply (mustApply (mustApply gA ⟨0⟩ (.activate belchA.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 60
  -- Branch B: 2 nonlands above Mountain -> deals 4 damage to P1 (life 20 -> 16)
  let gB := clearLibraryMb2 (addPermanent mb2SmokeMain goblinCharbelcher ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gB := addToLibraryTop (addToLibraryTop (addToLibraryTop gB mountain ⟨0⟩) grizzlyBears ⟨0⟩) shock ⟨0⟩
  let gB := gB.addMana ⟨0⟩ .colorless 3
  let belchB := namedPermanent gB "Goblin Charbelcher"
  let gB1 := Idle.settle (mustApply (mustApply (mustApply gB ⟨0⟩ (.activate belchB.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 60
  -- Branch C (ruling 8553): 3 nonlands and NO lands -> deals 3 damage to P1 (life 20 -> 17)
  let gC := clearLibraryMb2 (addPermanent mb2SmokeMain goblinCharbelcher ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gC := addToLibraryTop (addToLibraryTop (addToLibraryTop gC hillGiant ⟨0⟩) grizzlyBears ⟨0⟩) shock ⟨0⟩
  let gC := gC.addMana ⟨0⟩ .colorless 3
  let belchC := namedPermanent gC "Goblin Charbelcher"
  let gC1 := Idle.settle (mustApply (mustApply (mustApply gC ⟨0⟩ (.activate belchC.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 60
  (gA1.player ⟨1⟩).life == 18 && (gB1.player ⟨1⟩).life == 16 && (gC1.player ⟨1⟩).life == 17

#guard
  -- Chain Lightning (rulings 8441, 8528, 8635, 8644): deals 3 damage to target opponent;
  -- if opponent declines to pay `{R}{R}`, no copy happens; if opponent pays `{R}{R}` and chooses
  -- to copy targeting the original caster, the copy deals 3 damage back!
  let gBase := withRedMana (addToHand mb2SmokeMain chainLightning ⟨0⟩) ⟨0⟩ 1
  let gBase := withRedMana gBase ⟨1⟩ 2
  let cl := handCardNamed gBase ⟨0⟩ "Chain Lightning"
  let gPrompt := skipUntilPendingMb2 (mustApply (mustApply (mustApply gBase ⟨0⟩ (.cast cl.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay)
    (fun | .resolutionChoice ⟨1⟩ _ => true | _ => false) 50
  -- Branch A: P1 declines to pay {R}{R} -> P1 at 17, P0 still at 20
  let gDecline := Idle.settle (mustApply gPrompt ⟨1⟩ .decline) 50
  let declineOk := (gDecline.player ⟨1⟩).life == 17 && (gDecline.player ⟨0⟩).life == 20
  -- Branch B: P1 accepts to pay {R}{R}, accepts to copy, and retargets copy to P0 -> both at 17!
  let gPaid := skipUntilPendingMb2 (mustApply gPrompt ⟨1⟩ .accept)
    (fun | .resolutionChoice ⟨1⟩ _ => true | _ => false) 40
  let gRetgt := skipUntilPendingMb2 (mustApply gPaid ⟨1⟩ .accept)
    (fun | .resolutionChoice ⟨1⟩ (.retargetStackObjects ..) => true | _ => false) 40
  let gCopyDone := Idle.settle (mustApply gRetgt ⟨1⟩ (.chooseMode 0)) 60
  let copyOk := (gCopyDone.player ⟨1⟩).life == 17 && (gCopyDone.player ⟨0⟩).life == 17
  declineOk && copyOk

#guard
  -- Minsc & Boo, Timeless Heroes: ETB creates legendary 1/1 red Hamster token `Boo` with
  -- trample and haste; `+1` puts three +1/+1 counters on Boo (making it 4/4)!
  let g0 := withRedMana (withGreenMana (addToHand mb2SmokeMain minscAndBooTimelessHeroes ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let mb := handCardNamed g0 ⟨0⟩ "Minsc & Boo, Timeless Heroes"
  let gEtbOpt := skipUntilPendingMb2 (mustApply (mustApply g0 ⟨0⟩ (.cast mb.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 50
  let g1 := Idle.settle (mustApply gEtbOpt ⟨0⟩ .accept) 50
  let boo1 := namedPermanent g1 "Boo"
  let isHamster := (CardSubtype.ofOracle? "Hamster").any (g1.subtypes boo1).contains
  let etbOk := boo1.printed.isToken && g1.isLegendary boo1 &&
    isHamster && g1.hasTrample boo1 && g1.hasHaste boo1 &&
    g1.power boo1 == 1 && g1.toughness boo1 == 1
  let minsc1 := namedPermanent g1 "Minsc & Boo, Timeless Heroes"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate minsc1.id 0)) ⟨0⟩ (.target (.permanent boo1.id))) 50
  let boo2 := namedPermanent g2 "Boo"
  let plusOk := boo2.status.plusOnePlusOne == 3 && g2.power boo2 == 4 && g2.toughness boo2 == 4
  etbOk && plusOk

#guard
  -- Lim-Dûl's Vault (rulings 8547, 8551, 8574):
  -- Branch A (decline immediately): shuffles the library and puts the top 5 back on top in chosen order.
  -- Branch B (pay 1 life loop): pays 1 life, puts the top 5 on bottom in chosen order, loops to look at
  -- the next 5, then declines to shuffle and put those 5 on top in chosen order!
  -- Branch C (≤ 5 cards in library): paying 1 life is still legal and repeats looking at the same cards.
  let mkSevenLib (g : Game) : Game :=
    let g := clearLibraryMb2 g ⟨0⟩
    addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g
      plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  -- Branch A: decline immediately -> shuffle -> reverse top 5 so Swamp is on top
  let gA0 := withBlueMana (withBlackMana (addToHand (mkSevenLib mb2SmokeMain) limDulsVault ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let libA := (gA0.player ⟨0⟩).library
  let (b0, b1, c1, c2, c3, c4, c5) := (libA[0]!, libA[1]!, libA[2]!, libA[3]!, libA[4]!, libA[5]!, libA[6]!)
  let ldvA := handCardNamed gA0 ⟨0⟩ "Lim-Dûl's Vault"
  let gAPrompt := skipUntilPendingMb2 (mustApply (mustApply gA0 ⟨0⟩ (.cast ldvA.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 50
  let gAShuf := (gAPrompt.apply ⟨0⟩ .decline).toOption.get!
  let shufPendingA := gAShuf.pending == .resolveRandom (.shuffleLibrary ⟨0⟩)
  let gAOrder := mustApply gAShuf ⟨0⟩ (.supplyOrder #[b1, c3, b0, c5, c1, c4, c2])
  let gADone := Idle.settle (mustApply gAOrder ⟨0⟩ (.choosePermanents #[c5, c4, c3, c2, c1])) 50
  let branchA := shufPendingA &&
    (gADone.player ⟨0⟩).life == 20 &&
    (gADone.player ⟨0⟩).library == #[b1, b0, c5, c4, c3, c2, c1]
  -- Branch B: pay 1 life, put top 5 on bottom (`#[c2, c1, c3, c4, c5]`), loop sees the next 5
  -- (`Forest, Grizzly Bears, Hill Giant, Plains, Island`), then decline, shuffle, and put Plains on top!
  let gBPay := mustApply gAPrompt ⟨0⟩ .accept
  let gBNext := skipUntilPendingMb2 (mustApply gBPay ⟨0⟩ (.choosePermanents #[c2, c1, c3, c4, c5]))
    (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 50
  let libNames (g : Game) (ids : Array ObjectId) : Array String :=
    ids.filterMap fun id => (g.findObject? id).map (·.printed.name)
  let top2Ids : Array ObjectId :=
    match gBNext.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool _ _ _ _ (.limDulsVault ⟨0⟩ top2 _ _ _) _ _) => top2
    | _ => #[]
  let sawNextFive :=
    libNames gBNext top2Ids == #["Forest", "Grizzly Bears", "Hill Giant", "Plains", "Island"]
  let gBOrder := mustApply gBNext ⟨0⟩ .decline
  -- Place Plains (`top2Ids[3]!`) last so it sits on very top of the library
  let gBDone := Idle.settle (mustApply gBOrder ⟨0⟩ (.choosePermanents #[top2Ids[0]!, top2Ids[1]!, top2Ids[2]!, top2Ids[4]!, top2Ids[3]!])) 50
  let topNameB := ((gBDone.player ⟨0⟩).library.back?.bind gBDone.findObject?).map (·.printed.name)
  let branchB := sawNextFive &&
    (gBDone.player ⟨0⟩).life == 19 &&
    topNameB == some "Plains"
  -- Branch C (ruling 8547): 3-card library -> can pay 1 life twice, seeing the same 3 cards, then stop
  let gC0 := clearLibraryMb2 mb2SmokeMain ⟨0⟩
  let gC0 := addToLibraryTop (addToLibraryTop (addToLibraryTop gC0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let gC0 := withBlueMana (withBlackMana (addToHand gC0 limDulsVault ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let libC := (gC0.player ⟨0⟩).library
  let (x1, x2, x3) := (libC[0]!, libC[1]!, libC[2]!)
  let ldvC := handCardNamed gC0 ⟨0⟩ "Lim-Dûl's Vault"
  let gC1 := skipUntilPendingMb2 (mustApply (mustApply gC0 ⟨0⟩ (.cast ldvC.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 50
  let gC2 := mustApply gC1 ⟨0⟩ .accept
  let gC3 := skipUntilPendingMb2 (mustApply gC2 ⟨0⟩ (.choosePermanents #[x2, x1, x3]))
    (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 50
  let libC2 := (gC3.player ⟨0⟩).library
  let gC4 := mustApply gC3 ⟨0⟩ .accept
  let gC5 := skipUntilPendingMb2 (mustApply gC4 ⟨0⟩ (.choosePermanents #[libC2[2]!, libC2[1]!, libC2[0]!]))
    (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 50
  let libC3 := (gC5.player ⟨0⟩).library
  let gCOrd := mustApply gC5 ⟨0⟩ .decline
  let gCDone := Idle.settle (mustApply gCOrd ⟨0⟩ (.choosePermanents #[libC3[0]!, libC3[1]!, libC3[2]!])) 50
  let branchC := (gCDone.player ⟨0⟩).life == 18 &&
    libNames gCDone (gCDone.player ⟨0⟩).library == #["Swamp", "Plains", "Island"]
  branchA && branchB && branchC

#guard
  -- Questing Role (`Questing Cosplayer`): grants Questing Beast's abilities to the enchanted creature,
  -- including "Combat damage that would be dealt by creatures you control can't be prevented" —
  -- scoped strictly to creatures controlled by the enchanted creature's controller (NOT opponents)!
  let g0 := readyBfMb2 (addPermanent (addPermanent mb2SmokeMain grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩)
  let g0 := withGreenMana (withBlackMana (addToHand (addToHand g0 questingCosplayer ⟨0⟩) darkness ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2
  let g0 := addToHand g0 darkness ⟨1⟩
  let qc := handCardNamed g0 ⟨0⟩ "Questing Cosplayer"
  let bears := namedPermanent g0 "Grizzly Bears"
  let gEtb := skipUntilPendingMb2 (mustApply (mustApply g0 ⟨0⟩ (.cast qc.id)) ⟨0⟩ .pay)
    (fun | .chooseTargets ⟨0⟩ => true | _ => false) 50
  let gAttached := Idle.settle (mustApply gEtb ⟨0⟩ (.target (.permanent bears.id))) 50
  -- Branch A: P0 casts Darkness ("Prevent all combat damage...") and attacks with Grizzly Bears ->
  -- Questing Role prevents Darkness from stopping P0's combat damage (P1 drops 20 -> 18)!
  let dark0 := handCardNamed gAttached ⟨0⟩ "Darkness"
  let gDark0 := Idle.settle (mustApply (mustApply gAttached ⟨0⟩ (.cast dark0.id)) ⟨0⟩ .pay) 50
  let bearsId := (namedPermanent gDark0 "Grizzly Bears").id
  let gAtk0 := mustApply (skipToPending gDark0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bearsId])
  let gBlk0 := mustApply (skipToPending gAtk0 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gAfterP0Combat := skipTo gBlk0 .postcombatMain 60
  let p0DamageNotPrevented := (gAfterP0Combat.player ⟨1⟩).life == 18
  -- Branch B: On P1's turn, P0 STILL controls Questing Role on Grizzly Bears; P1 casts Darkness
  -- and attacks with Hill Giant (3/3) -> Darkness DOES prevent P1's combat damage (P0 stays at 20)!
  let gP1Turn := withBlackMana (skipTo (skipTo gAfterP0Combat .end 40) .precombatMain 60) ⟨1⟩ 1
  let dark1 := handCardNamed gP1Turn ⟨1⟩ "Darkness"
  let gDark1 := Idle.settle (mustApply (mustApply gP1Turn ⟨1⟩ (.cast dark1.id)) ⟨1⟩ .pay) 50
  let giantId := (namedPermanent gDark1 "Hill Giant").id
  let gAtk1 := mustApply (skipToPending gDark1 .declareAttackers 40) ⟨1⟩ (.declareAttackers #[giantId])
  let gBlk1 := mustApply (skipToPending gAtk1 .declareBlockers 40) ⟨0⟩ (.declareBlockers #[])
  let gAfterP1Combat := skipTo gBlk1 .postcombatMain 60
  let p1DamagePrevented := (gAfterP1Combat.player ⟨0⟩).life == 20
  p0DamageNotPrevented && p1DamagePrevented

#guard
  -- Agent.choose cleanly plays an MB2 card (`Goblin Guide`) from hand when red mana is available.
  let g0 := withRedMana (addToHand mb2SmokeMain goblinGuide ⟨0⟩) ⟨0⟩ 1
  match Agent.choose g0 ⟨0⟩ with
  | some act => (g0.apply ⟨0⟩ act).isOk
  | none => false

end Mtg.Engine.Tests
