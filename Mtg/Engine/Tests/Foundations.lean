import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Magic: The Gathering Foundations (FDN) gameplay and mechanic smoke tests

Exercises signature FDN cards and rules interactions not duplicated in
`FdnOracleTests`:
- `Gratuitous Violence` doubling damage dealt by creatures you control (not noncreature spells)
- `Soul-Shackled Zombie` ETB graveyard creature exile life drain
- `Hoarding Dragon` ETB linked-exile artifact search and dies return-to-hand
- `Genesis Wave` revealing top `X` cards and putting permanent cards with mana value `≤ X` onto the battlefield
- `Sphinx of Forgotten Lore` attack trigger flashback grant equal to mana cost
- `Chandra, Flameshaper` `+2` impulse-exile choose-one
- `Redcap Gutter-Dweller` ETB Rat tokens
- `Agent.choose` playing an FDN card cleanly
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def fdnSmokeMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfFdn (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def skipUntilPendingFdn (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingFdn fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingFdn (applyIdle g) pred n

private def clearLibraryFdn (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

#guard
  -- Gratuitous Violence: doubles combat damage dealt by creatures you control (2/2 deals 4),
  -- while noncreature spells (Shock) still deal their normal 2 damage!
  let g0 := readyBfFdn (addPermanent (addPermanent fdnSmokeMain gratuitousViolence ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 1
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gBurn := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let afterShock := (gBurn.player ⟨1⟩).life == 18
  let bears := namedPermanent gBurn "Grizzly Bears"
  let gAtk := skipToPending gBurn .declareAttackers 40
  let gPost := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[bears.id])) .postcombatMain 60
  afterShock && (gPost.player ⟨1⟩).life == 14

#guard
  -- Soul-Shackled Zombie: ETB exiles a creature card from a graveyard -> each opponent loses 2 life and you gain 2 life!
  let g0 := withBlackMana (addToHand fdnSmokeMain soulShackledZombie ⟨0⟩) ⟨0⟩ 4
  let g0 := addToGraveyard g0 grizzlyBears ⟨1⟩
  let zCard := handCardNamed g0 ⟨0⟩ "Soul-Shackled Zombie"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast zCard.id)) ⟨0⟩ .pay) 40
  onBattlefield gDone "Soul-Shackled Zombie" &&
    gDone.objects.any (fun o => o.zone == .exile && o.printed.name == "Grizzly Bears") &&
    (gDone.player ⟨1⟩).life == 18 && (gDone.player ⟨0⟩).life == 22

#guard
  -- Hoarding Dragon: ETB searches library for an artifact card and exiles it linked to the Dragon;
  -- when Hoarding Dragon dies, the exiled artifact returns to your hand!
  let g0 := clearLibraryFdn (withRedMana (addToHand (addToHand fdnSmokeMain hoardingDragon ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 7) ⟨0⟩
  let g0 := addToLibraryTop (addToHand g0 lightningBolt ⟨0⟩) bannerOfKinship ⟨0⟩
  let hdCard := handCardNamed g0 ⟨0⟩ "Hoarding Dragon"
  let gExiled := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast hdCard.id)) ⟨0⟩ .pay) 60
  let inExileNow := gExiled.objects.any (fun o => o.zone == .exile && o.printed.name == "Banner of Kinship")
  let hd := namedPermanent gExiled "Hoarding Dragon"
  let lb1 := handCardNamed gExiled ⟨0⟩ "Lightning Bolt"
  let gBolt1 := Idle.settle (mustApply (mustApply (mustApply gExiled ⟨0⟩ (.cast lb1.id)) ⟨0⟩ (.target (.permanent hd.id))) ⟨0⟩ .pay) 40
  let hd2 := namedPermanent gBolt1 "Hoarding Dragon"
  let lb2 := handCardNamed gBolt1 ⟨0⟩ "Lightning Bolt"
  let gDiePrompt := skipUntilPendingFdn
    (mustApply (mustApply (mustApply gBolt1 ⟨0⟩ (.cast lb2.id)) ⟨0⟩ (.target (.permanent hd2.id))) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 60
  let gReturned := Idle.settle (mustApply gDiePrompt ⟨0⟩ .accept) 60
  inExileNow && !onBattlefield gReturned "Hoarding Dragon" &&
    (gReturned.handObjects ⟨0⟩).any (·.printed.name == "Banner of Kinship")

#guard
  -- Genesis Wave (X = 2): reveals top 2 cards (Grizzly Bears MV 2 + Lightning Bolt instant),
  -- puts Grizzly Bears onto battlefield and Lightning Bolt into graveyard!
  let g0 := clearLibraryFdn (withGreenMana (addToHand fdnSmokeMain genesisWave ⟨0⟩) ⟨0⟩ 5) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 lightningBolt ⟨0⟩) grizzlyBears ⟨0⟩
  let gw := handCardNamed g0 ⟨0⟩ "Genesis Wave"
  let gX := mustApply g0 ⟨0⟩ (.cast gw.id)
  let gPick := skipUntilPendingFdn (mustApply (mustApply gX ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let bearsId := (gPick.objects.find? (fun o => o.zone == Zone.library ⟨0⟩ && o.printed.name == "Grizzly Bears")).get!.id
  let gDone := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[bearsId])) 40
  onBattlefield gDone "Grizzly Bears" &&
    gDone.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Lightning Bolt")

#guard
  -- Sphinx of Forgotten Lore: attack trigger grants target instant/sorcery in graveyard flashback equal to its mana cost!
  let g0 := readyBfFdn (addToGraveyard (addPermanent fdnSmokeMain sphinxOfForgottenLore ⟨0⟩ ⟨0⟩) shock ⟨0⟩)
  let sph := namedPermanent g0 "Sphinx of Forgotten Lore"
  let shGy := (g0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Shock")).get!
  let gAtk := skipToPending g0 .declareAttackers 40
  let gTgt := skipUntilPendingFdn (mustApply gAtk ⟨0⟩ (.declareAttackers #[sph.id]))
    (fun | .chooseTargets .. => true | _ => false) 40
  let gGranted := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.card shGy.id))) 40
  let gPost := withRedMana (skipTo gGranted .postcombatMain 60) ⟨0⟩ 1
  let shGy2 := (gPost.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Shock")).get!
  let gCast := Idle.settle (mustApply (mustApply (mustApply gPost ⟨0⟩ (.cast shGy2.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  (gCast.player ⟨1⟩).life == 15 &&
    gCast.objects.any (fun o => o.zone == .exile && o.printed.name == "Shock")

#guard
  -- Chandra, Flameshaper: +2 exiles top 3 cards of library, lets controller choose 1, and lets them play it this turn!
  let g0 := clearLibraryFdn (withRedMana (addPermanent fdnSmokeMain chandraFlameshaper ⟨0⟩ ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let ch0 := namedPermanent g0 "Chandra, Flameshaper"
  let g0 := g0.recordPutCounters ch0.id .loyalty 6
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) mountain ⟨0⟩) shock ⟨0⟩
  let ch := namedPermanent g0 "Chandra, Flameshaper"
  let gPick := skipUntilPendingFdn (mustApply g0 ⟨0⟩ (.activate ch.id 0))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let shEx := (gPick.objects.find? (fun o => o.zone == .exile && o.printed.name == "Shock")).get!
  let gDone := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[shEx.id])) 40
  let chAfter := namedPermanent gDone "Chandra, Flameshaper"
  let gCast := Idle.settle (mustApply (mustApply (mustApply gDone ⟨0⟩ (.cast shEx.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  chAfter.status.counterCount .loyalty == 8 && (gCast.player ⟨1⟩).life == 18

#guard
  -- Redcap Gutter-Dweller: ETB creates two 1/1 black Rat creature tokens that can't block.
  let g0 := clearLibraryFdn (withRedMana (addToHand fdnSmokeMain redcapGutterDweller ⟨0⟩) ⟨0⟩ 4) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 shock ⟨0⟩) mountain ⟨0⟩
  let rgdCard := handCardNamed g0 ⟨0⟩ "Redcap Gutter-Dweller"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rgdCard.id)) ⟨0⟩ .pay) 40
  let rats := gEtb.battlefield.filter (fun o => o.printed.isToken && o.printed.name == "Rat")
  rats.size == 2 && onBattlefield gEtb "Redcap Gutter-Dweller"

#guard
  -- Agent.choose cleanly plays an FDN creature (`Knight of Grace`) from hand when mana is available.
  let g0 := withWhiteMana (addToHand fdnSmokeMain knightOfGrace ⟨0⟩) ⟨0⟩ 2
  match Agent.choose g0 ⟨0⟩ with
  | some act => (g0.apply ⟨0⟩ act).isOk
  | none => false

end Mtg.Engine.Tests
