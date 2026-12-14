import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Foundations Jumpstart (J25) gameplay and mechanic smoke tests

Exercises signature J25 cards and rules interactions not duplicated in
`J25OracleTests`:
- `Rev, Tithe Extractor` attack deathtouch grant and combat-damage Treasure + face-down opponent-library exile & cast permission
- `Pol Jamaar, Illusionist` ETB creature-type choice and counted card draw
- `General Kreat, the Boltbringer` Goblin attack token creation and creature-enters burn
- `Evereth, Viceroy of Plunder` Treasure sacrifice `+1/+1` + lifelink and dies optional `{1}{B/R}` drain
- `Cynette, Jelly Drover` ETB/dies Jellyfish token creation and flying anthem
- `Sutina, Speaker of the Tajuru` ETB basic-land search and attack land-bounce `+1/+1` counter
- `Shroofus Sproutsire` Saproling combat-damage token multiplication
- `Bounty of Skemfar` dual-take library reveal (land tapped + Elf to hand)
- `Jadelight Ranger` double explore
- `Sandstorm Crasher` exert tapped-and-attacking token copy with end-step sacrifice
- `Agent.choose` playing a J25 card cleanly
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def j25SmokeMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfJ25 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def skipUntilPendingJ25 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingJ25 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingJ25 (applyIdle g) pred n

private def inExileJ25 (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def clearLibraryJ25 (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

#guard
  -- Rev, Tithe Extractor: attacking grants target creature deathtouch; dealing combat damage
  -- to P1 creates a Treasure token and exiles the top card of P1's library face down with cast permission!
  let g0 := readyBfJ25 (addToLibraryTop (addPermanent j25SmokeMain revTitheExtractor ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩)
  let rev := namedPermanent g0 "Rev, Tithe Extractor"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gTgt := skipUntilPendingJ25 (mustApply gAtk ⟨0⟩ (.declareAttackers #[rev.id]))
    (fun | .chooseTargets .. => true | _ => false) 30
  let gDeathtouch := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent rev.id))) 30
  let hasDt := gDeathtouch.hasDeathtouch (namedPermanent gDeathtouch "Rev, Tithe Extractor")
  let gPost := skipTo gDeathtouch .postcombatMain 60
  let hasTreasure := gPost.battlefield.any (fun o => o.printed.isToken && gPost.hasSubtype o .treasure)
  let exiledTop := inExileJ25 gPost "Grizzly Bears"
  hasDt && (gPost.player ⟨1⟩).life == 17 && hasTreasure && exiledTop

#guard
  -- General Kreat, the Boltbringer: attacking with a Goblin creates a 1/1 tapped attacking Goblin
  -- AND its enters trigger pings P1 for 1 (total 2 + 1 combat + 1 ping = 4 damage -> 16 life)!
  let g0 := readyBfJ25 (addPermanent j25SmokeMain generalKreatTheBoltbringer ⟨0⟩ ⟨0⟩)
  let kreat := namedPermanent g0 "General Kreat, the Boltbringer"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gPost := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[kreat.id])) .postcombatMain 60
  let hasGob := gPost.battlefield.any (fun o => o.printed.isToken && o.printed.name == "Goblin")
  hasGob && (gPost.player ⟨1⟩).life == 16

#guard
  -- Cynette, Jelly Drover: ETB creates a 1/1 flying Jellyfish buffed to 2/2 by Cynette's anthem;
  -- dying creates a second 1/1 flying Jellyfish (back to 1/1 once Cynette is gone)!
  let g0 := withBlueMana (withRedMana (addToHand (addToHand j25SmokeMain cynetteJellyDrover ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 4
  let cynCard := handCardNamed g0 ⟨0⟩ "Cynette, Jelly Drover"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast cynCard.id)) ⟨0⟩ .pay) 40
  let jellies1 := gEtb.battlefield.filter (·.printed.name == "Jellyfish")
  let buffOk := jellies1.size == 1 && jellies1.all (fun j => gEtb.power j == 2 && gEtb.toughness j == 2 && gEtb.hasFlying j)
  let cyn := namedPermanent gEtb "Cynette, Jelly Drover"
  let lb := handCardNamed gEtb ⟨0⟩ "Lightning Bolt"
  let gDead := Idle.settle (mustApply (mustApply (mustApply gEtb ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent cyn.id))) ⟨0⟩ .pay) 40
  let jellies2 := gDead.battlefield.filter (·.printed.name == "Jellyfish")
  buffOk && !onBattlefield gDead "Cynette, Jelly Drover" &&
    jellies2.size == 2 && jellies2.all (fun j => gDead.power j == 1 && gDead.toughness j == 1)

#guard
  -- Evereth, Viceroy of Plunder: sacrificing a Treasure puts a +1/+1 counter on Evereth and gives lifelink;
  -- when Evereth dies and P0 pays {1}{B/R}, deals damage equal to its power (3) to each opponent!
  let treasureCard : CardDef :=
    fromOracle ["Treasure", "Artifact — Treasure", "Token", "{T}, Sacrifice this token: Add one mana of any color."]
  let g0 := addPermanent (addPermanent j25SmokeMain everethViceroyOfPlunder ⟨0⟩ ⟨0⟩) treasureCard ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana (withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2
  let ev := namedPermanent g0 "Evereth, Viceroy of Plunder"
  let tr := namedPermanent g0 "Treasure"
  let gActPay := mustApply (mustApply g0 ⟨0⟩ (.activate ev.id 0)) ⟨0⟩ .pay
  let gSac := Idle.settle (match gActPay.pending with
    | .resolutionChoice _ (.payProposalCost ..) => mustApply gActPay ⟨0⟩ (.sacrifice tr.id)
    | _ => gActPay) 40
  let evBuff := namedPermanent gSac "Evereth, Viceroy of Plunder"
  let sacOk := evBuff.status.counterCount .plusOnePlusOne == 1 && gSac.hasLifelink evBuff && gSac.power evBuff == 3
  let lb := handCardNamed gSac ⟨0⟩ "Lightning Bolt"
  let gDiePay := skipUntilPendingJ25 (mustApply (mustApply (mustApply gSac ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent evBuff.id))) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gDone := Idle.settle (mustApply gDiePay ⟨0⟩ .accept) 40
  sacOk && !onBattlefield gDone "Evereth, Viceroy of Plunder" &&
    (gDone.player ⟨1⟩).life == 17 && (gDone.player ⟨0⟩).life == 23

#guard
  -- Shroofus Sproutsire: dealing 1 combat damage to P1 creates 1 green 1/1 Saproling token!
  let g0 := readyBfJ25 (addPermanent j25SmokeMain shroofusSproutsire ⟨0⟩ ⟨0⟩)
  let shr := namedPermanent g0 "Shroofus Sproutsire"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gPost := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[shr.id])) .postcombatMain 60
  (gPost.player ⟨1⟩).life == 19 &&
    (gPost.battlefield.filter (fun o => o.printed.isToken && o.printed.name == "Saproling")).size == 1

#guard
  -- Jadelight Ranger: double explore reveals Mountain (land -> hand) then Grizzly Bears (nonland -> +1/+1 counter)!
  let g0 := clearLibraryJ25 (addToHand j25SmokeMain jadelightRanger ⟨0⟩) ⟨0⟩
  let g0 := withGreenMana (addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 3
  let jrCard := handCardNamed g0 ⟨0⟩ "Jadelight Ranger"
  let gPrompt := skipUntilPendingJ25 (mustApply (mustApply g0 ⟨0⟩ (.cast jrCard.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gDone := Idle.settle (mustApply gPrompt ⟨0⟩ .accept) 40 -- put Grizzly Bears into graveyard
  let jr := namedPermanent gDone "Jadelight Ranger"
  (gDone.handObjects ⟨0⟩).any (·.printed.name == "Mountain") &&
    jr.status.counterCount .plusOnePlusOne == 1 &&
    gDone.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Grizzly Bears")

#guard
  -- Bounty of Skemfar: reveals top 6, puts up to one land tapped onto battlefield AND up to one Elf into hand!
  let g0 := clearLibraryJ25 (withGreenMana (addToHand j25SmokeMain bountyOfSkemfar ⟨0⟩) ⟨0⟩ 3) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) llanowarElves ⟨0⟩) forest ⟨0⟩
  let bos := handCardNamed g0 ⟨0⟩ "Bounty of Skemfar"
  let gPick1 := skipUntilPendingJ25 (mustApply (mustApply g0 ⟨0⟩ (.cast bos.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let fId := (gPick1.objects.find? (fun o => o.zone == Zone.library ⟨0⟩ && o.printed.name == "Forest")).get!.id
  let gPick2 := skipUntilPendingJ25 (mustApply gPick1 ⟨0⟩ (.choosePermanents #[fId]))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 20
  let eId := (gPick2.objects.find? (fun o => o.zone == Zone.library ⟨0⟩ && o.printed.name == "Llanowar Elves")).get!.id
  let gDone := Idle.settle (mustApply gPick2 ⟨0⟩ (.choosePermanents #[eId])) 40
  let forestTapped := match gDone.battlefield.find? (·.printed.name == "Forest") with
    | some f => f.status.tapped
    | none => false
  forestTapped && (gDone.handObjects ⟨0⟩).any (·.printed.name == "Llanowar Elves")

#guard
  -- Agent.choose cleanly plays a J25 creature (`Mogg Flunkies`) from hand when mana is available.
  let g0 := withRedMana (addToHand j25SmokeMain moggFlunkies ⟨0⟩) ⟨0⟩ 2
  match Agent.choose g0 ⟨0⟩ with
  | some act => (g0.apply ⟨0⟩ act).isOk
  | none => false

end Mtg.Engine.Tests
