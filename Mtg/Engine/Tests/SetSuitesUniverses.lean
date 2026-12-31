import Mtg.Engine.Agent
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelsSpiderMan
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Catalog.MarvelsSpiderManSpe
import Mtg.Engine.Tests.SharedFixtures
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Catalog.FinalFantasyCommander

/-! ## Consolidated from `MarvelsSpiderMan.lean` -/

/-!
# Marvel's Spider-Man (SPM) card & mechanic smoke tests

Live `Game` checks exercising new mechanics and signature cards introduced in SPM:
- **`Multiversal Passage`** (`ReplacementEffectKind.asEntersChooseBasicLandType`,
  `ContinuousModification.setChosenBasicLandType`, CR 305.7): chooses a basic land
  type as it enters, optionally pays 2 life to enter untapped (or enters tapped if
  declined), and taps for the chosen basic land type's mana.
- **`Spider-Man 2099`** (`PlayerMetric.turnsTakenThisGame`,
  `EventPattern.playedLand` / `EventPattern.castSpell` with `notFromZone?`):
  cannot be cast during your first, second, or third turns of the game; castable
  starting turn 4; deals damage equal to his power at end step when you played a
  land or cast a spell from outside your hand this turn.
- **`Kraven the Hunter`** (`ObjectPred.greatestStatAmongControllers .power`):
  triggers when an opponent's greatest-power creature dies (including ties), draws
  a card and puts a `+1/+1` counter on Kraven, and does not trigger when a
  lesser-power creature dies.
- **`Spider-Slayer, Hatred Honed`**: dealing damage to a Spider destroys that
  Spider (not Spider-Slayer itself).
- **`Shadow of the Goblin`**: playing a land or casting a spell from outside
  your hand deals 1 damage to each opponent.
- **`With Great Power . . .`**: redirects all damage that would be dealt to you
  to enchanted creature, even when damage can't be prevented (`Spider-Punk`).
- **`Parker Luck`** (`PlayerOp.mutualTopCardRevealLifeLoss`): two target players
  reveal top cards, each loses life equal to the other's mana value, then each
  puts the revealed card into hand.
- **`Symbiote Spider-Man`** (`ContinuousModification.gainOtherAbilitiesOf`):
  Find New Host exiles from graveyard, puts a `+1/+1` counter on target creature,
  and indefinitely grants Symbiote Spider-Man's combat-damage ability without
  granting Find New Host.
- **`Iron Spider, Stark Upgrade`**: removes two `+1/+1` counters from among
  multiple artifacts you control to draw a card.
- **Transforming MDFCs** (`Eddie Brock` // `Venom, Lethal Protector`,
  `Miles Morales` // `Ultimate Spider-Man`, `Norman Osborn` // `Green Goblin`,
  `Gwen Stacy` // `Ghost-Spider`): castable on either face and transformable.
-/

namespace Mtg.Engine.Tests.MarvelsSpiderMan

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def spmMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrSpm {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingSpm (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingSpm (mustApply g g.priority .pass) n

private def readyCreatures (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def pickRepl (g : Game) (p : PlayerId) (pred : ReplacementId → Bool) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? pred with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

/-! ### `Multiversal Passage` (CR 305.7, basic land type choice + pay 2 life) -/

#guard
  -- Choose Island and pay 2 life -> enters untapped, is an Island, taps for {U}.
  let g0 := addToHand spmMain multiversalPassage ⟨0⟩
  let land := handCardNamed g0 ⟨0⟩ "Multiversal Passage"
  let g1 := mustApply g0 ⟨0⟩ (.playLand land.id)
  let g2 := pickRepl g1 ⟨0⟩ (fun rid => rid.kind == .asEntersChooseBasicLandType .island)
  let g3 := pickRepl g2 ⟨0⟩ (fun rid => rid.kind == .entersUntappedPayLife 2)
  let mp := namedPermanent g3 "Multiversal Passage"
  let g4 := mustApply g3 ⟨0⟩ (.tapForMana mp.id (.colored .blue))
  !mp.status.tapped &&
    g3.hasSubtype mp .island &&
    (g3.player ⟨0⟩).life == 18 &&
    (g4.player ⟨0⟩).manaPool.blue == 1

#guard
  -- Choose Mountain and decline paying 2 life -> enters tapped, life stays 20, is a Mountain.
  let g0 := addToHand spmMain multiversalPassage ⟨0⟩
  let land := handCardNamed g0 ⟨0⟩ "Multiversal Passage"
  let g1 := mustApply g0 ⟨0⟩ (.playLand land.id)
  let g2 := pickRepl g1 ⟨0⟩ (fun rid => rid.kind == .asEntersChooseBasicLandType .mountain)
  let g3 := pickRepl g2 ⟨0⟩ (fun rid => rid.kind == .entersTappedDeclinePayLife)
  let mp := namedPermanent g3 "Multiversal Passage"
  mp.status.tapped &&
    g3.hasSubtype mp .mountain &&
    (g3.player ⟨0⟩).life == 20

#guard
  -- CR 614.12 / 305.7 regression: a 1st Multiversal Passage on the battlefield must NOT
  -- strip a 2nd Multiversal Passage's own ETB choice or optional 2-life payment.
  let g0 := addToHand spmMain multiversalPassage ⟨0⟩
  let land1 := handCardNamed g0 ⟨0⟩ "Multiversal Passage"
  let g1 := mustApply g0 ⟨0⟩ (.playLand land1.id)
  let g2 := pickRepl g1 ⟨0⟩ (fun rid => rid.kind == .asEntersChooseBasicLandType .island)
  let g3 := pickRepl g2 ⟨0⟩ (fun rid => rid.kind == .entersUntappedPayLife 2)
  let mp1Id := (namedPermanent g3 "Multiversal Passage").id
  -- Advance to player 0's next main phase and play a 2nd Multiversal Passage.
  let gNextOpp := skipTo (passBoth g3) .precombatMain 200
  let gNextOwn := skipTo (passBoth gNextOpp) .precombatMain 200
  let g4 := addToHand gNextOwn multiversalPassage ⟨0⟩
  let land2 := handCardNamed g4 ⟨0⟩ "Multiversal Passage"
  let g5 := mustApply g4 ⟨0⟩ (.playLand land2.id)
  let promptedType := match g5.pending with
    | .chooseReplacement _ cs => cs.any (fun rid => rid.kind == .asEntersChooseBasicLandType .plains)
    | _ => false
  let g6 := pickRepl g5 ⟨0⟩ (fun rid => rid.kind == .asEntersChooseBasicLandType .plains)
  let promptedLife := match g6.pending with
    | .chooseReplacement _ cs => cs.any (fun rid => rid.kind == .entersUntappedPayLife 2)
    | _ => false
  -- Branch A: decline paying 2 life on 2nd copy -> enters tapped, Plains only, life stays 18.
  let g7Decline := pickRepl g6 ⟨0⟩ (fun rid => rid.kind == .entersTappedDeclinePayLife)
  let mp1A := g7Decline.object! mp1Id
  let declineOk :=
    match (g7Decline.battlefield.filter (fun o => o.name == "Multiversal Passage" && o.id != mp1Id))[0]? with
    | some mp2A =>
      mp2A.status.tapped &&
      g7Decline.hasSubtype mp2A .plains && !g7Decline.hasSubtype mp2A .island &&
      g7Decline.hasSubtype mp1A .island && !g7Decline.hasSubtype mp1A .plains &&
      (g7Decline.player ⟨0⟩).life == 18
    | none => false
  -- Branch B: pay 2 life on 2nd copy -> enters untapped, life drops to 16, taps for {W}.
  let g7Pay := pickRepl g6 ⟨0⟩ (fun rid => rid.kind == .entersUntappedPayLife 2)
  let payOk :=
    match (g7Pay.battlefield.filter (fun o => o.name == "Multiversal Passage" && o.id != mp1Id))[0]? with
    | some mp2B =>
      let g8Pay := mustApply g7Pay ⟨0⟩ (.tapForMana mp2B.id (.colored .white))
      !mp2B.status.tapped &&
      g7Pay.hasSubtype mp2B .plains &&
      (g7Pay.player ⟨0⟩).life == 16 &&
      (g8Pay.player ⟨0⟩).manaPool.white == 1
    | none => false
  promptedType && promptedLife && declineOk && payOk

#guard
  -- CR 305.7 / 614.12 / 613.8 & CR 205.3d regression:
  -- 1. Under Blood Moon, Multiversal Passage enters as an untapped Mountain with no ETB prompts.
  -- 2. Under Blood Moon + Urborg, Tomb of Yawgmoth, CR 613.8 strips Urborg so nonbasic lands
  --    are Mountains and NOT Swamps.
  -- 3. CR 205.3d: `hasSubtype` strips creature subtypes on non-creature non-Kindred permanents.
  let bmCard : CardDef := fromOracle [
    "Blood Moon",
    "{2}{R}",
    "Enchantment",
    "Nonbasic lands are Mountains."
  ]
  let urborgCard : CardDef := fromOracle [
    "Urborg, Tomb of Yawgmoth",
    "Legendary Land",
    "Each land is a Swamp in addition to its other land types."
  ]
  let gBm0 := addToHand (addPermanent spmMain bmCard ⟨1⟩ ⟨1⟩) multiversalPassage ⟨0⟩
  let mpHand := handCardNamed gBm0 ⟨0⟩ "Multiversal Passage"
  let gBm1 := mustApply gBm0 ⟨0⟩ (.playLand mpHand.id)
  let mpBm := namedPermanent gBm1 "Multiversal Passage"
  let gBmTap := mustApply gBm1 ⟨0⟩ (.tapForMana mpBm.id (.colored .red))
  let bloodMoonEtbOk :=
    gBm1.pending == .none &&
    !mpBm.status.tapped &&
    (gBm1.player ⟨0⟩).life == 20 &&
    gBm1.hasSubtype mpBm .mountain &&
    !gBm1.hasSubtype mpBm .island &&
    (gBmTap.player ⟨0⟩).manaPool.red == 1
  let gUrb := addPermanent gBm1 urborgCard ⟨1⟩ ⟨1⟩
  let urbObj := namedPermanent gUrb "Urborg, Tomb of Yawgmoth"
  let mpUrb := namedPermanent gUrb "Multiversal Passage"
  let urborgDepOk :=
    gUrb.hasSubtype urbObj .mountain && !gUrb.hasSubtype urbObj .swamp &&
    gUrb.hasSubtype mpUrb .mountain && !gUrb.hasSubtype mpUrb .swamp
  let weirdArtifact : CardDef := {
    name := "Typeless Elf Artifact"
    types := #[.artifact]
    subtypes := #[.equipment, .elf]
  }
  let gArt := addPermanent spmMain weirdArtifact ⟨0⟩ ⟨0⟩
  let artObj := namedPermanent gArt "Typeless Elf Artifact"
  let cr205_3dOk :=
    gArt.hasSubtype artObj .equipment && !gArt.hasSubtype artObj .elf
  bloodMoonEtbOk && urborgDepOk && cr205_3dOk

/-! ### `Spider-Man 2099` (turn count restriction & non-hand end-step trigger) -/

private def advanceToOwnMain (g : Game) (p : PlayerId) (turns : Nat) : Game :=
  let rec go : Nat → Nat → Game → Game
    | 0, _, cur => cur
    | _, 0, cur => cur
    | fuel + 1, rem, cur =>
      let cur1 := skipTo (passBoth cur) .precombatMain 200
      if cur1.activePlayer == p then go fuel (rem - 1) cur1
      else go fuel rem cur1
  go (turns * 4 + 4) turns g

#guard
  -- Cannot cast Spider-Man 2099 on player 0's 1st, 2nd, or 3rd turn; CAN cast on 4th turn!
  let g1 := withMana (withMana (addToHand spmMain spiderMan2099 ⟨0⟩) ⟨0⟩ .blue 1) ⟨0⟩ .red 1
  let sm1 := handCardNamed g1 ⟨0⟩ "Spider-Man 2099"
  let blockedT1 := isErrSpm (g1.apply ⟨0⟩ (.cast sm1.id))
  -- Advance to player 0's 2nd and 3rd turns
  let g2 := advanceToOwnMain g1 ⟨0⟩ 1
  let g2 := withMana (withMana g2 ⟨0⟩ .blue 1) ⟨0⟩ .red 1
  let blockedT2 := isErrSpm (g2.apply ⟨0⟩ (.cast (handCardNamed g2 ⟨0⟩ "Spider-Man 2099").id))
  let g3 := advanceToOwnMain g2 ⟨0⟩ 1
  let g3 := withMana (withMana g3 ⟨0⟩ .blue 1) ⟨0⟩ .red 1
  let blockedT3 := isErrSpm (g3.apply ⟨0⟩ (.cast (handCardNamed g3 ⟨0⟩ "Spider-Man 2099").id))
  -- Advance to player 0's 4th turn -> now legal!
  let g4 := advanceToOwnMain g3 ⟨0⟩ 1
  let g4 := withMana (withMana g4 ⟨0⟩ .blue 1) ⟨0⟩ .red 1
  let sm4 := handCardNamed g4 ⟨0⟩ "Spider-Man 2099"
  let g5 := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.cast sm4.id)) ⟨0⟩ .pay) 40
  blockedT1 && blockedT2 && blockedT3 && onBattlefield g5 "Spider-Man 2099"

#guard
  -- End step trigger fires when you played a land from exile (via Interdimensional Web Watch),
  -- dealing 2 damage (Spider-Man 2099's power) to target opponent.
  let g0 := addPermanent spmMain spiderMan2099 ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) mountain ⟨0⟩
  let g0 := withMana (addToHand g0 interdimensionalWebWatch ⟨0⟩) ⟨0⟩ .red 4
  let watch := handCardNamed g0 ⟨0⟩ "Interdimensional Web Watch"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast watch.id)) ⟨0⟩ .pay) 40
  let exiledLand := (g1.objects.find? fun o => o.zone == .exile && o.name == "Mountain").get!
  let g2 := mustApply g1 ⟨0⟩ (.playLand exiledLand.id)
  let g3 := skipToPending g2 (.chooseTargets ⟨0⟩) 60
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  (g4.player ⟨1⟩).life == 18

/-! ### `Kraven the Hunter` (`greatestStatAmongControllers .power`) -/

#guard
  -- Opponent controls 4/4 and 2/2: killing the 2/2 does NOT trigger Kraven;
  -- killing the 4/4 DOES trigger Kraven (draw 1 + put +1/+1 counter).
  let g0 := addPermanent (addPermanent (addPermanent spmMain kravenTheHunter ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop g0 plains ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  -- Bears (2/2) dies while Hill Giant (3/3) is on board -> no Kraven trigger
  let g1 := Idle.settle (g0.destroyPermanent bears) 40
  let noTriggerOnSmall := (g1.player ⟨0⟩).hand.size == 0 &&
    (namedPermanent g1 "Kraven the Hunter").status.plusOnePlusOne == 0
  -- Hill Giant (3/3) now dies as greatest power -> Kraven triggers!
  let g2 := Idle.settle (g1.destroyPermanent giant) 40
  let triggeredOnBiggest := (g2.player ⟨0⟩).hand.size == 1 &&
    (namedPermanent g2 "Kraven the Hunter").status.plusOnePlusOne == 1
  noTriggerOnSmall && triggeredOnBiggest

/-! ### `Spider-Slayer, Hatred Honed` (deals damage to a Spider -> destroys that Spider) -/

#guard
  -- Spider-Slayer (2/1) deals combat damage to Giant Web Spider (0/5) ->
  -- Spider-Slayer's trigger destroys Giant Web Spider (not Spider-Slayer)!
  let bigSpider : CardDef := fromOracle ["Giant Web Spider", "{2}{G}", "Creature — Spider", "0/5"]
  let g0 := readyCreatures (addPermanent (addPermanent spmMain spiderSlayerHatredHoned ⟨0⟩ ⟨0⟩)
    bigSpider ⟨1⟩ ⟨1⟩)
  let slayer := namedPermanent g0 "Spider-Slayer, Hatred Honed"
  let sp := namedPermanent g0 "Giant Web Spider"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[slayer.id] (some ⟨1⟩) #[] #[] #[])
  let g3 := skipToPending g2 .declareBlockers 40
  let g4 := skipTo (mustApply g3 ⟨1⟩ (.declareBlockers #[(sp.id, slayer.id)])) .postcombatMain 60
  onBattlefield g4 "Spider-Slayer, Hatred Honed" && !onBattlefield g4 "Giant Web Spider"

/-! ### `Shadow of the Goblin` (land played from exile triggers 1 damage to each opponent) -/

#guard
  let g0 := addPermanent spmMain shadowOfTheGoblin ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) mountain ⟨0⟩
  let g0 := withMana (addToHand g0 interdimensionalWebWatch ⟨0⟩) ⟨0⟩ .red 4
  let watch := handCardNamed g0 ⟨0⟩ "Interdimensional Web Watch"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast watch.id)) ⟨0⟩ .pay) 40
  let exiledLand := (g1.objects.find? fun o => o.zone == .exile && o.name == "Mountain").get!
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.playLand exiledLand.id)) 40
  (g2.player ⟨1⟩).life == 19

/-! ### `With Great Power . . .` (redirects damage even when unpreventable) -/

#guard
  -- Spider-Punk makes damage unpreventable; With Great Power . . . still redirects
  -- Lightning Bolt's 3 damage from player 0 to enchanted 4/4 creature!
  let hostDef : CardDef := fromOracle ["Sturdy Guard", "{3}{W}", "Creature — Human", "4/4"]
  let g0 := addPermanent (addPermanent spmMain hostDef ⟨0⟩ ⟨0⟩) spiderPunk ⟨1⟩ ⟨1⟩
  let host := namedPermanent g0 "Sturdy Guard"
  let g0 := addAttachedAura g0 withGreatPower host ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 lightningBolt ⟨1⟩) ⟨1⟩ .red 1
  -- Pass priority to player 1 to cast Lightning Bolt targeting player 0
  let g1 := mustApply g0 ⟨0⟩ .pass
  let bolt := handCardNamed g1 ⟨1⟩ "Lightning Bolt"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast bolt.id))
    ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  let hostAfter := namedPermanent g2 "Sturdy Guard"
  (g2.player ⟨0⟩).life == 20 && hostAfter.status.damage == 3

/-! ### `Parker Luck` (`mutualTopCardRevealLifeLoss`) -/

#guard
  -- Player 0 top card is Hill Giant (MV 4); Player 1 top card is Grizzly Bears (MV 2).
  -- At end step, player 0 loses 2 life (opp's MV) and player 1 loses 4 life (p0's MV);
  -- both put their revealed card into their hands!
  let g0 := addPermanent spmMain parkerLuck ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop g0 hillGiant ⟨0⟩
  let g0 := addToLibraryTop g0 grizzlyBears ⟨1⟩
  let g1 := skipToPending g0 (.chooseTargets ⟨0⟩) 60
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.targets #[.player ⟨0⟩, .player ⟨1⟩])) 40
  (g2.player ⟨0⟩).life == 18 &&
    (g2.player ⟨1⟩).life == 16 &&
    inHand g2 ⟨0⟩ "Hill Giant" &&
    inHand g2 ⟨1⟩ "Grizzly Bears"

/-! ### `Symbiote Spider-Man` (Find New Host grants other abilities indefinitely) -/

#guard
  -- Activate Find New Host from graveyard targeting Grizzly Bears -> exiles Symbiote Spider-Man,
  -- puts +1/+1 counter on Bears, grants combat damage trigger (not Find New Host!), and
  -- the granted trigger still exists on the next turn!
  let g0 := readyCreatures (addPermanent (addToGraveyard spmMain symbioteSpiderMan ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := withMana g0 ⟨0⟩ .black 3
  let sym := namedGraveyardCard g0 ⟨0⟩ "Symbiote Spider-Man"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.activate sym.id 0)
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent bears.id))
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  let bearsAfter := namedPermanent g3 "Grizzly Bears"
  let hasCounter := bearsAfter.status.plusOnePlusOne == 1
  let hasTrig := !(g3.triggeredAbilities bearsAfter).isEmpty
  let noFindNewHost := (g3.activatedAbilitiesOf bearsAfter).isEmpty
  -- Advance to next turn -> granted ability persists indefinitely!
  let g4 := advanceToOwnMain g3 ⟨0⟩ 1
  let bearsNext := namedPermanent g4 "Grizzly Bears"
  inExile g3 "Symbiote Spider-Man" &&
    hasCounter && hasTrig && noFindNewHost &&
    !(g4.triggeredAbilities bearsNext).isEmpty

/-! ### `Iron Spider, Stark Upgrade` (remove two +1/+1 counters from among multiple artifacts) -/

#guard
  -- Iron Spider + another artifact creature each have ONE +1/+1 counter.
  -- Activating Iron Spider's draw ability removes 1 counter from each artifact and draws a card!
  let g0 := addPermanent (addPermanent spmMain ironSpiderStarkUpgrade ⟨0⟩ ⟨0⟩)
    spiderBot ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop g0 plains ⟨0⟩
  let g0 := plusOnes (plusOnes g0 "Iron Spider, Stark Upgrade" 1) "Spider-Bot" 1
  let g0 := withMana g0 ⟨0⟩ .red 2
  let iron := namedPermanent g0 "Iron Spider, Stark Upgrade"
  let bot := namedPermanent g0 "Spider-Bot"
  let drawIdx := abIdx g0 iron "Draw a card"
  let g1 := mustApply g0 ⟨0⟩ (.activate iron.id drawIdx)
  let g2 :=
    match g1.pending with
    | .activateManaAbilities _ => mustApply g1 ⟨0⟩ .pay
    | .resolutionChoice _ _ =>
      let g1a := mustApply g1 ⟨0⟩ (.choosePermanents #[iron.id, bot.id])
      if g1a.pending == .none then g1a else mustApply g1a ⟨0⟩ .pay
    | _ => g1
  let g3 := Idle.settle g2 40
  (g3.player ⟨0⟩).hand.size == 1 &&
    (namedPermanent g3 "Iron Spider, Stark Upgrade").status.plusOnePlusOne == 0 &&
    (namedPermanent g3 "Spider-Bot").status.plusOnePlusOne == 0

/-! ### Transforming MDFCs (`Eddie Brock` // `Venom, Lethal Protector`, `Miles Morales` // `Ultimate Spider-Man`) -/

#guard
  -- Cast Eddie Brock front face -> transforms into Venom, Lethal Protector via {3}{B}{R}{G}.
  let g0 := addPermanent spmMain eddieBrock ⟨0⟩ ⟨0⟩
  let g0 := everyColor g0 ⟨0⟩ 4
  let eb := namedPermanent g0 "Eddie Brock"
  let tfIdx := abIdx g0 eb "Transform"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate eb.id tfIdx)) ⟨0⟩ .pay) 40
  onBattlefield g1 "Venom, Lethal Protector" && !onBattlefield g1 "Eddie Brock"

#guard
  -- Cast Miles Morales on back face (`Ultimate Spider-Man`) directly from hand!
  let g0 := everyColor (addToHand spmMain milesMorales ⟨0⟩) ⟨0⟩ 4
  let mm := handCardNamed g0 ⟨0⟩ "Miles Morales"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.castBackFace mm.id)) ⟨0⟩ .pay) 40
  onBattlefield g1 "Ultimate Spider-Man" && !onBattlefield g1 "Miles Morales"

end Mtg.Engine.Tests.MarvelsSpiderMan

/-! ## Consolidated from `MarvelsSpiderManSpe.lean` -/

/-!
# Magic: The Gathering | Marvel's Spider-Man (SPE) card & mechanic smoke tests

Live `Game` checks exercising signature SPE cards and mechanics beyond the
ruling-specific checks in `Mtg.Engine.SpeOracleTests2`:
- **`The Mary Janes`** (`TurnEventCountKind.attacked`): costs `{1}` less for
  each distinct creature that attacked this turn, even if an attacking creature
  died in combat before casting.
- **`Venom, Deadly Devourer`**: `{3}` exiles target creature card from a
  graveyard and queues a CR 603.12 reflexive trigger reading THAT specific
  exiled card's toughness (ignoring other cards in exile); if the target leaves
  the graveyard before resolution, the reflexive trigger does not fire.
- **`Amazing Alliance`**: gives creatures you control `+1/+1` and gains life
  equal to the number of legendary creatures you attacked with (ignoring
  non-legendary attackers).
- **`Doc Ock, Evil Inventor`**: indefinitely animates target noncreature
  artifact you control into an `8/8` Robot Villain artifact creature in addition
  to its other types.
- **`Grasping Tentacles`**: mills target opponent 8 cards and optionally puts an
  artifact card from that player's graveyard onto the battlefield under your
  control.
- **`Venom, Eddie Brock`** & **`Symbiote Spawn`**: dying non-Villain gives a
  `+1/+1` counter without drawing; dying Villain (`Symbiote Spawn`) gives a
  `+1/+1` counter AND draws a card (while draining 2 life).
- **`Green Goblin, Nemesis`**: discarding a nonland card puts a `+1/+1` counter
  on target Goblin you control; discarding a land card creates a tapped Treasure
  token.
- **`Venom Blast`**: puts two `+1/+1` counters on target creature you control
  and has it deal its updated power to another target creature (forbidding the
  same target for both slots).
- **`Spider-Man, Peter Parker`**, **`Amateur Hero`**, **`Twisted Spider-Clone`**,
  **`Alchemax Slayer-Bots`**, **`Future Flight`**, **`Lyla, Holographic Assistant`**,
  **`Lethal Protection`**, and **`Rampaging Classmate`**.
-/

namespace Mtg.Engine.Tests.MarvelsSpiderManSpe

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def speCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrSpeCard {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesCard (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def passUntilPendingCard (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingCard (mustApply g g.priority .pass) n

/-! ### `The Mary Janes` (`TurnEventCountKind.attacked` cost reduction) -/

#guard
  -- Attack with Grizzly Bears and Hill Giant (2 attackers); Bears dies to Lightning Bolt in combat.
  -- In postcombat main phase, The Mary Janes ({3}{R}) costs only {1}{R} (dead attacker still counts!).
  let g0 := readyCreaturesCard
    (addPermanent (addPermanent speCardMain grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let g0 := addToHand g0 theMaryJanes ⟨0⟩
  let g0 := addToHand g0 lightningBolt ⟨1⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[bears.id, giant.id] (some ⟨1⟩) #[] #[] #[])
  -- Player 1 bolts Grizzly Bears during declare attackers
  let g3 := withMana (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ .red 1
  let bolt := handCardNamed g3 ⟨1⟩ "Lightning Bolt"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨1⟩ (.cast bolt.id))
    ⟨1⟩ (.target (.permanent bears.id))) ⟨1⟩ .pay) 40
  let g5 := skipTo g4 .postcombatMain 80
  let mjHand := handCardNamed g5 ⟨0⟩ "The Mary Janes"
  -- With only {R} (1 red mana), paying {1}{R} fails and reverses the casting (CR 601.2 / 734.1)!
  let gTooLittle := withMana g5 ⟨0⟩ .red 1
  let gRev := mustApply (mustApply gTooLittle ⟨0⟩ (.cast mjHand.id)) ⟨0⟩ .pay
  let reversed1 := gRev.stack.isEmpty && inHand gRev ⟨0⟩ "The Mary Janes"
  -- With {1}{R} (2 red mana), The Mary Janes is castable (both attackers counted, including dead Bears)!
  let gEnough := withMana g5 ⟨0⟩ .red 2
  let g6 := Idle.settle (mustApply (mustApply gEnough ⟨0⟩ (.cast mjHand.id)) ⟨0⟩ .pay) 40
  !onBattlefield g5 "Grizzly Bears" && reversed1 && onBattlefield g6 "The Mary Janes"

/-! ### `Venom, Deadly Devourer` (reflexive graveyard exile reading THAT exiled card's toughness) -/

#guard
  -- Grizzly Bears (2/2) is ALREADY in exile; Craw Wurm (6/4) is in graveyard.
  -- Activate Venom, Deadly Devourer's {3} exiling Craw Wurm -> reflexive trigger targets Venom
  -- and puts 4 +1/+1 counters (Craw Wurm's toughness, NOT Bears's 2) on Venom!
  let g0 := addPermanent speCardMain venomDeadlyDevourer ⟨0⟩ ⟨0⟩
  let g0 := insertObject g0 grizzlyBears ⟨0⟩ .exile
  let g0 := addToGraveyard g0 crawWurm ⟨1⟩
  let g0 := withMana g0 ⟨0⟩ .black 3
  let venom := namedPermanent g0 "Venom, Deadly Devourer"
  let wurmGy := namedGraveyardCard g0 ⟨1⟩ "Craw Wurm"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate venom.id 0))
    ⟨0⟩ (.target (.card wurmGy.id))) ⟨0⟩ .pay
  -- Resolve the activated ability -> exiles Craw Wurm and prompts for target Symbiote on reflexive trigger!
  let g2 := passUntilPendingCard g1 10
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent venom.id))) 40
  inExile g3 "Craw Wurm" && (namedPermanent g3 "Venom, Deadly Devourer").status.plusOnePlusOne == 4

#guard
  -- Negative guard: if targeted creature card leaves graveyard before {3} resolves,
  -- exile fails and the reflexive trigger does NOT fire!
  let g0 := addPermanent speCardMain venomDeadlyDevourer ⟨0⟩ ⟨0⟩
  let g0 := addToGraveyard g0 crawWurm ⟨1⟩
  let g0 := withMana g0 ⟨0⟩ .black 3
  let venom := namedPermanent g0 "Venom, Deadly Devourer"
  let wurmGy := namedGraveyardCard g0 ⟨1⟩ "Craw Wurm"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate venom.id 0))
    ⟨0⟩ (.target (.card wurmGy.id))) ⟨0⟩ .pay
  -- Move Craw Wurm out of graveyard to hand before resolution
  let (g2, _) := g1.move wurmGy.id (.hand ⟨1⟩) none
  let g3 := Idle.settle g2 40
  (namedPermanent g3 "Venom, Deadly Devourer").status.plusOnePlusOne == 0

/-! ### `Amazing Alliance` (static +1/+1 & legendary attacker batch life gain) -/

#guard
  -- Control Amazing Alliance + 2 legendary creatures (Grendel, Venom) + 1 non-legendary (Grizzly Bears).
  -- All creatures get +1/+1; attacking with all 3 gains exactly 2 life (only the 2 legendaries)!
  let g0 := readyCreaturesCard
    (addPermanent (addPermanent (addPermanent (addPermanent speCardMain amazingAlliance ⟨0⟩ ⟨0⟩)
      grendelSpawnOfKnull ⟨0⟩ ⟨0⟩) prowlerMisguidedMentor ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let bears := namedPermanent g0 "Grizzly Bears"
  let grendel := namedPermanent g0 "Grendel, Spawn of Knull"
  let prowler := namedPermanent g0 "Prowler, Misguided Mentor"
  let pumpedOk := g0.power bears == 3 && g0.toughness bears == 3
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := Idle.settle (mustApply g1 ⟨0⟩
    (.declareAttackers #[grendel.id, prowler.id, bears.id] (some ⟨1⟩) #[] #[] #[])) 40
  pumpedOk && (g2.player ⟨0⟩).life == 22

/-! ### `Doc Ock, Evil Inventor` (indefinite 8/8 Robot Villain artifact creature animation) -/

#guard
  -- At beginning of combat on your turn, target Pumpkin Bombs (noncreature artifact) ->
  -- becomes an 8/8 Robot Villain artifact creature indefinitely (persists into next turn)!
  let g0 := addPermanent (addPermanent speCardMain docOckEvilInventor ⟨0⟩ ⟨0⟩) pumpkinBombs ⟨0⟩ ⟨0⟩
  let pb := namedPermanent g0 "Pumpkin Bombs"
  let g1 := skipToPending g0 (.chooseTargets ⟨0⟩) 40
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent pb.id))) 40
  let pbNow := namedPermanent g2 "Pumpkin Bombs"
  let animatedNow :=
    g2.isArtifact pbNow && g2.isCreature pbNow &&
    g2.hasSubtype pbNow .robot && g2.hasSubtype pbNow .villain &&
    g2.power pbNow == 8 && g2.toughness pbNow == 8
  -- Advance to Player 1's precombatMain -> still an 8/8 Robot Villain artifact creature!
  let g3 := skipTo g2 .precombatMain 120
  let pbLater := namedPermanent g3 "Pumpkin Bombs"
  animatedNow && g3.activePlayer == ⟨1⟩ &&
    g3.isCreature pbLater && g3.power pbLater == 8 && g3.toughness pbLater == 8

/-! ### `Grasping Tentacles` (mill 8 & reanimate artifact from opponent's graveyard) -/

#guard
  -- Put Pumpkin Bombs on top of Player 1's library, cast Grasping Tentacles ->
  -- Player 1 mills 8 cards (including Pumpkin Bombs), Player 0 accepts putting Pumpkin Bombs
  -- onto the battlefield under Player 0's control!
  let g0 := addToLibraryTop speCardMain pumpkinBombs ⟨1⟩
  let g0 := withMana (withMana (withMana (addToHand g0 graspingTentacles ⟨0⟩) ⟨0⟩ .blue 1) ⟨0⟩ .black 1) ⟨0⟩ .red 1
  let gt := handCardNamed g0 ⟨0⟩ "Grasping Tentacles"
  let g1 := passUntilPendingCard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gt.id))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 10
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 40
  onBattlefield g2 "Pumpkin Bombs" &&
    g2.controllerOf (namedPermanent g2 "Pumpkin Bombs") == some ⟨0⟩

/-! ### `Venom, Eddie Brock` & `Symbiote Spawn` -/

#guard
  -- Non-Villain (Grizzly Bears) dies -> Venom gets +1/+1 counter, 0 cards drawn.
  -- Villain (Symbiote Spawn) dies -> Venom gets +1/+1 counter AND draws 1 card, and opp loses 2 / you gain 2!
  let g0 := addPermanent (addPermanent (addPermanent speCardMain venomEddieBrock ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) symbioteSpawn ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (g0.destroyPermanent bears) 40
  let afterBear :=
    (namedPermanent g1 "Venom, Eddie Brock").status.plusOnePlusOne == 1 &&
    (g1.player ⟨0⟩).hand.size == 0
  let spawn := namedPermanent g1 "Symbiote Spawn"
  let g2 := Idle.settle (g1.destroyPermanent spawn) 40
  afterBear &&
    (namedPermanent g2 "Venom, Eddie Brock").status.plusOnePlusOne == 2 &&
    (g2.player ⟨0⟩).hand.size == 1 &&
    (g2.player ⟨1⟩).life == 18 &&
    (g2.player ⟨0⟩).life == 22

/-! ### `Green Goblin, Nemesis` (discard nonland vs land triggers) -/

#guard
  let g0 := addPermanent speCardMain greenGoblinNemesis ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 grizzlyBears ⟨0⟩) mountain ⟨0⟩
  let gg := namedPermanent g0 "Green Goblin, Nemesis"
  let bearHand := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let (g1, _) := g0.move bearHand.id (.graveyard ⟨0⟩) none (verb := some .discard) (actor := some ⟨0⟩)
  let g2 := passUntilPendingCard (g1.receivePriority g1.activePlayer) 10
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent gg.id))) 40
  let nonlandOk := (namedPermanent g3 "Green Goblin, Nemesis").status.plusOnePlusOne == 1
  let mtnHand := handCardNamed g3 ⟨0⟩ "Mountain"
  let (g4, _) := g3.move mtnHand.id (.graveyard ⟨0⟩) none (verb := some .discard) (actor := some ⟨0⟩)
  let g5 := Idle.settle (g4.receivePriority g4.activePlayer) 40
  let treas := namedPermanent g5 "Treasure"
  nonlandOk && treas.status.tapped && g5.controllerOf treas == some ⟨0⟩

/-! ### `Venom Blast` (+2/+2 counters then updated-power bite to another creature) -/

#guard
  -- Target 2/2 Grizzly Bears and 4/4 Rumbling Baloth -> Bears becomes 4/4 and deals 4 lethal damage to Baloth!
  let g0 := addPermanent (addPermanent speCardMain grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let g0 := withMana (addToHand g0 venomBlast ⟨0⟩) ⟨0⟩ .green 4
  let bears := namedPermanent g0 "Grizzly Bears"
  let baloth := namedPermanent g0 "Rumbling Baloth"
  let vb := handCardNamed g0 ⟨0⟩ "Venom Blast"
  let gCast := mustApply g0 ⟨0⟩ (.cast vb.id)
  let gT1 := mustApply gCast ⟨0⟩ (.target (.permanent bears.id))
  -- Same creature for second slot must be rejected ("other target creature")
  let sameRejected := isErrSpeCard (gT1.apply ⟨0⟩ (.target (.permanent bears.id)))
  let g1 := Idle.settle (mustApply (mustApply gT1 ⟨0⟩
    (.target (.permanent baloth.id))) ⟨0⟩ .pay) 40
  sameRejected &&
    (namedPermanent g1 "Grizzly Bears").status.plusOnePlusOne == 2 &&
    !onBattlefield g1 "Rumbling Baloth"

/-! ### `Spider-Man, Peter Parker`, `Amateur Hero`, `Twisted Spider-Clone`, `Lyla`, `Future Flight`, `Lethal Protection`, `Rampaging Classmate` -/

#guard
  -- Amateur Hero gains 2 life -> Spider-Man, Peter Parker puts +1/+1 counter + indestructible on Amateur Hero ->
  -- Twisted Spider-Clone enters and puts another +1/+1 counter ONLY on Amateur Hero (not Peter Parker)!
  let g0 := addPermanent speCardMain spiderManPeterParker ⟨0⟩ ⟨0⟩
  let g0 := withMana (withMana (addToHand (addToHand g0 amateurHero ⟨0⟩) twistedSpiderClone ⟨0⟩) ⟨0⟩ .white 3) ⟨0⟩ .green 4
  let ahHand := handCardNamed g0 ⟨0⟩ "Amateur Hero"
  let g1 := passUntilPendingCard (mustApply (mustApply g0 ⟨0⟩ (.cast ahHand.id)) ⟨0⟩ .pay) 15
  let ahPerm := namedPermanent g1 "Amateur Hero"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent ahPerm.id))) 40
  let afterHero :=
    (namedPermanent g2 "Amateur Hero").status.plusOnePlusOne == 1 &&
    g2.hasIndestructible (namedPermanent g2 "Amateur Hero")
  let tscHand := handCardNamed g2 ⟨0⟩ "Twisted Spider-Clone"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast tscHand.id)) ⟨0⟩ .pay) 40
  afterHero &&
    (namedPermanent g3 "Amateur Hero").status.plusOnePlusOne == 2 &&
    (namedPermanent g3 "Spider-Man, Peter Parker").status.plusOnePlusOne == 0

#guard
  -- Future Flight draws 2 cards (triggering Lyla twice -> 2 +1/+1 counters) and grants +2/+0 and flying;
  -- Alchemax Slayer-Bots taps opp creature with a stun counter; Lethal Protection destroys + returns creature from GY;
  -- Rampaging Classmate gets +1/+0 per other attacking creature.
  let g0 := addPermanent (addPermanent speCardMain lylaHolographicAssistant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩
  let g0 := withMana (addToHand g0 futureFlight ⟨0⟩) ⟨0⟩ .blue 4
  let lyla := namedPermanent g0 "Lyla, Holographic Assistant"
  let ff := handCardNamed g0 ⟨0⟩ "Future Flight"
  let g1 := passUntilPendingCard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ff.id))
    ⟨0⟩ (.target (.permanent lyla.id))) ⟨0⟩ .pay) 15
  -- Two Lyla draw triggers: target Lyla twice!
  let g2 := passUntilPendingCard (mustApply g1 ⟨0⟩ (.target (.permanent lyla.id))) 15
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent lyla.id))) 40
  let lylaAfter := namedPermanent g3 "Lyla, Holographic Assistant"
  let ffOk :=
    (g3.player ⟨0⟩).hand.size == 2 &&
    lylaAfter.status.plusOnePlusOne == 2 &&
    g3.power lylaAfter == 6 && g3.toughness lylaAfter == 4 &&
    g3.hasFlying lylaAfter
  -- Rampaging Classmate attacking alongside 2 other creatures gets +2/+0 (5/2)
  let gR0 := readyCreaturesCard
    (addPermanent (addPermanent (addPermanent speCardMain rampagingClassmate ⟨0⟩ ⟨0⟩)
      grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let rc := namedPermanent gR0 "Rampaging Classmate"
  let rBears := namedPermanent gR0 "Grizzly Bears"
  let rGiant := namedPermanent gR0 "Hill Giant"
  let gR1 := skipToPending gR0 .declareAttackers 40
  let gR2 := Idle.settle (mustApply gR1 ⟨0⟩
    (.declareAttackers #[rc.id, rBears.id, rGiant.id] (some ⟨1⟩) #[] #[] #[])) 40
  let rcOk := gR2.power (namedPermanent gR2 "Rampaging Classmate") == 5
  -- Lethal Protection destroys opp creature and returns creature card from own graveyard
  let gL0 := addToGraveyard (addPermanent speCardMain hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩
  let gL0 := withMana (addToHand gL0 lethalProtection ⟨0⟩) ⟨0⟩ .black 4
  let lp := handCardNamed gL0 ⟨0⟩ "Lethal Protection"
  let oppGiant := namedPermanent gL0 "Hill Giant"
  let gyBear := namedGraveyardCard gL0 ⟨0⟩ "Grizzly Bears"
  let gL1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gL0 ⟨0⟩ (.cast lp.id))
    ⟨0⟩ (.target (.permanent oppGiant.id))) ⟨0⟩ (.target (.card gyBear.id))) ⟨0⟩ .pay) 40
  let lpOk := !onBattlefield gL1 "Hill Giant" && inHand gL1 ⟨0⟩ "Grizzly Bears"
  -- Alchemax Slayer-Bots taps an opponent's creature and puts a stun counter on it
  let gA0 := withMana (addToHand (addPermanent speCardMain grizzlyBears ⟨1⟩ ⟨1⟩) alchemaxSlayerBots ⟨0⟩) ⟨0⟩ .blue 3
  let asb := handCardNamed gA0 ⟨0⟩ "Alchemax Slayer-Bots"
  let oppBear := namedPermanent gA0 "Grizzly Bears"
  let gA1 := passUntilPendingCard (mustApply (mustApply gA0 ⟨0⟩ (.cast asb.id)) ⟨0⟩ .pay) 15
  let gA2 := Idle.settle (mustApply gA1 ⟨0⟩ (.target (.permanent oppBear.id))) 40
  let oppBearAfter := namedPermanent gA2 "Grizzly Bears"
  let asbOk := oppBearAfter.status.tapped && oppBearAfter.status.stun == 1
  ffOk && rcOk && lpOk && asbOk

end Mtg.Engine.Tests.MarvelsSpiderManSpe

/-! ## Consolidated from `FinalFantasy.lean` -/

/-!
# Magic: The Gathering—FINAL FANTASY (FIN) card & mechanic live gameplay tests

Comprehensive live `Game` checks covering signature FIN cards and rulings:
- **`Triple Triad`** (`4319`, `5757`): upkeep exiles top of each library;
  controller may play their own exiled card (including lands obeying main-phase
  timing) and opponents' exiled cards with strictly lesser mana value free,
  while opponents' cards with equal or greater mana value are rejected.
- **`Town Greeter`**: mills 4 and optionally takes a land card to hand; gains
  2 life only when a `Town` was actually put into hand (not when a `Town` was
  milled while a non-Town land was chosen).
- **`Sidequest: Catch a Fish // Cooking Campsite`** (`5755`): upkeep reveals
  top artifact/creature to hand, creating a Food and transforming into
  `Cooking Campsite`; declining leaves the card on top without transforming.
- **`Sidequest: Play Blitzball // World Champion, Celestial Weapon`**: deals
  6+ combat damage to a player -> transforms at end of combat and attaches to a
  controlled creature, granting `+2/+0` and double strike.
- **`Unexpected Request`**: Threaten + optional Equipment attachment with
  delayed next-end-step unattach (and skipping unattach on decline).
- **`Stolen Uniform`** (`5585`, `5682`): steals opponent's Equipment until end
  of turn, attaches it, and reflexive trigger unattaches it upon losing control.
- **`Memories Returning`**: reveals 5 cards and runs alternating controller /
  chosen-opponent picks (3 to hand, 2 to bottom of library).
- **`Summoner's Grimoire`** (`5561`, `5654`, `5758`): Job select 1/1 Hero token
  attachment, Shaman subtype grant, and attack trigger putting a creature card
  from hand onto the battlefield (tapped and attacking if it's an enchantment).
- **`Starting Town`** (`5528`, `5649`): enters untapped on turns 1–3 of the
  controller, tapped on turn 4+; `{T}: Add {C}` and `{T}, Pay 1 life: Add any`.
- **`Squall, SeeD Mercenary`** (`5474`, `5150`): lone-attacker double strike
  and combat-damage MV ≤ 3 graveyard permanent reanimation.
- **`Vivi Ornitier`** (`5732`, `5733`): noncreature-cast `+1/+1` + ping before
  spell resolves, and stackless once-per-turn power-scaled `{U}`/`{R}` mana
  ability.
- **`Traveling Chocobo`** (`5539`, `5601`, `5760`): play lands/Birds from top
  of library and double land/Bird ETB triggers (two copies = 3x).
- **`Quina, Qu Gourmet`** (`5661`): adds an extra 1/1 green Frog token to token
  creation and sacrifices a Frog for a `+1/+1` counter.
- **`Cloud, Midgar Mercenary`** (`5497`): ETB Equipment tutor and equipped
  trigger doubling for Cloud and attached Equipment.
-/

namespace Mtg.Engine.Tests.FinalFantasy

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FinRulingTests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def finMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFin {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesFin (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Triple Triad` (`4319`, `5757`) -/

#guard
  -- 5757: Triple Triad exiles top of each library on upkeep:
  -- ⟨0⟩ exiles Hill Giant (MV 4); ⟨1⟩ exiles Grizzly Bears (MV 2 < 4) -> both playable free in main!
  -- When ⟨0⟩ exiles Grizzly Bears (MV 2) and ⟨1⟩ exiles Hill Giant (MV 4 >= 2) -> Hill Giant NOT playable!
  let gPrevEnd := skipTo (passBoth (skipTo finMain .end 60)) .end 60
  let gA := addToLibraryTop (addToLibraryTop (addPermanent gPrevEnd tripleTriad ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩) grizzlyBears ⟨1⟩
  let gA := skipTo (Idle.settle (skipTo gA .upkeep 60) 40) .precombatMain 40
  let ownHg := (exiledCopies gA "Hill Giant")[0]!
  let oppBear := (exiledCopies gA "Grizzly Bears")[0]!
  let canPlayOwn := gA.canCast ⟨0⟩ ownHg
  let canPlayLesserOpp := gA.canCast ⟨0⟩ oppBear
  let castFree := fun (g : Game) (oid : ObjectId) =>
    let g := mustApply g ⟨0⟩ (.cast oid)
    Idle.settle (if g.pending == .activateManaAbilities ⟨0⟩ then mustApply g ⟨0⟩ .pay else g) 40
  let gA1 := castFree gA ownHg.id
  let gA2 := castFree gA1 oppBear.id
  let playedBothFree := onBattlefield gA2 "Hill Giant" && onBattlefield gA2 "Grizzly Bears"
  -- Case B: ⟨0⟩ exiles Grizzly Bears (MV 2), ⟨1⟩ exiles Hill Giant (MV 4 >= 2) -> opp's Hill Giant rejected!
  let gB := addToLibraryTop (addToLibraryTop (addPermanent gPrevEnd tripleTriad ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨1⟩
  let gB := skipTo (Idle.settle (skipTo gB .upkeep 60) 40) .precombatMain 40
  let oppHg := (exiledCopies gB "Hill Giant")[0]!
  let higherRejected := !gB.canCast ⟨0⟩ oppHg
  -- Case C: ⟨0⟩ exiles a Forest (MV 0) -> playable as a land during main phase (5757)!
  let gC := addToLibraryTop (addToLibraryTop (addPermanent gPrevEnd tripleTriad ⟨0⟩ ⟨0⟩) forest ⟨0⟩) hillGiant ⟨1⟩
  let gC := skipTo (Idle.settle (skipTo gC .upkeep 60) 40) .precombatMain 40
  let ownFor := (exiledCopies gC "Forest")[0]!
  let gC1 := mustApply gC ⟨0⟩ (.playLand ownFor.id)
  let playedExiledLand := onBattlefield gC1 "Forest"
  canPlayOwn && canPlayLesserOpp && playedBothFree && higherRejected && playedExiledLand

/-! ## `Town Greeter` -/

#guard
  -- Town Greeter mills 4 and lets you take a land card into hand:
  -- 1. Taking a Town (Starting Town) gains 2 life (22).
  -- 2. Taking a Forest even when Starting Town was ALSO milled does NOT gain 2 life (stays 20)!
  let gBase := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop finMain
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) startingTown ⟨0⟩) forest ⟨0⟩
  -- Branch 1: pick Starting Town
  let g1 := passBoth (stackTriggers (enterPermanent gBase townGreeter ⟨0⟩))
  let stGy := graveyardCard g1 ⟨0⟩ "Starting Town"
  let gTakeTown := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[stGy.id])) 40
  let tookTownGained2 := inHand gTakeTown ⟨0⟩ "Starting Town" && life gTakeTown ⟨0⟩ == 22
  -- Branch 2: pick Forest (Starting Town stays milled in graveyard -> NO life gained!)
  let forGy := graveyardCard g1 ⟨0⟩ "Forest"
  let gTakeForest := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[forGy.id])) 40
  let tookForestNoGain := inHand gTakeForest ⟨0⟩ "Forest" && life gTakeForest ⟨0⟩ == 20
  tookTownGained2 && tookForestNoGain

/-! ## `Sidequest: Catch a Fish // Cooking Campsite` (`5755`) -/

#guard
  -- 5755: Upkeep look at top card (Grizzly Bears):
  -- 1. Accept -> puts Grizzly Bears into hand, creates a Food token, transforms into Cooking Campsite!
  -- 2. Decline -> leaves Grizzly Bears on top of library, no Food, does NOT transform!
  let gPrevEnd := skipTo (passBoth (skipTo finMain .end 60)) .end 60
  let g0 := addToLibraryTop (addPermanent gPrevEnd sidequestCatchAFish ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩
  let gTrig := passBoth (skipTo g0 .upkeep 60)
  let topBearId := (gTrig.player ⟨0⟩).library.back!
  -- Accept branch (choose top Grizzly Bears to reveal and put into hand)
  let gAcc := Idle.settle (mustApply gTrig ⟨0⟩ (.choosePermanents #[topBearId])) 40
  let accOk := inHand gAcc ⟨0⟩ "Grizzly Bears" && onBattlefield gAcc "Food" &&
    onBattlefield gAcc "Cooking Campsite" && !onBattlefield gAcc "Sidequest: Catch a Fish"
  -- Decline branch
  let gDec := Idle.settle (mustApply gTrig ⟨0⟩ .decline) 40
  let decOk := !inHand gDec ⟨0⟩ "Grizzly Bears" && libraryTopName gDec ⟨0⟩ == "Grizzly Bears" &&
    !onBattlefield gDec "Food" && onBattlefield gDec "Sidequest: Catch a Fish"
  accOk && decOk

/-! ## `Sidequest: Play Blitzball // World Champion, Celestial Weapon` -/

#guard
  -- Sidequest: Play Blitzball gives +2/+0 at beginning of combat; attacking with 4/4 (becomes 6/4)
  -- deals 6 combat damage -> end of combat transforms into World Champion, Celestial Weapon and
  -- attaches it to the controlled creature (granting +2/+0 and double strike)!
  let fourFour : CardDef := fromOracle ["Test Blitz Player", "{3}{R}", "Creature — Human", "4/4"]
  let g0 := readyCreaturesFin (addPermanent (addPermanent finMain sidequestPlayBlitzball ⟨0⟩ ⟨0⟩) fourFour ⟨0⟩ ⟨0⟩)
  let gBoc := skipTo g0 .beginningOfCombat 40
  let bp := namedPermanent gBoc "Test Blitz Player"
  let gBocRes := Idle.settle
    (if gBoc.pending == .chooseTargets ⟨0⟩ then mustApply gBoc ⟨0⟩ (.target (.permanent bp.id)) else gBoc) 40
  let gAtk := skipToPending gBocRes .declareAttackers 40
  let gPost := Idle.settle (skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[bp.id])) .postcombatMain 80) 40
  let wc := namedPermanent gPost "World Champion, Celestial Weapon"
  let bpAfter := namedPermanent gPost "Test Blitz Player"
  life gPost ⟨1⟩ == 14 && wc.attachedTo == some bpAfter.id &&
    gPost.power bpAfter == 8 && gPost.hasKeyword bpAfter (· == Keyword.doubleStrike)

/-! ## `Unexpected Request` & `Stolen Uniform` (`5682`) -/

#guard
  -- Unexpected Request: steal opponent's Grizzly Bears, attach own Test Sword -> at next end step,
  -- Test Sword unattaches from Grizzly Bears! Declining attachment skips attaching cleanly.
  let testSword : CardDef := fromOracle ["Test Sword", "{1}", "Artifact — Equipment", "Equipped creature gets +1/+0.", "Equip {1}"]
  let g0 := everyColor (addToHand (addPermanent (addPermanent finMain testSword ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) unexpectedRequest ⟨0⟩) ⟨0⟩ 4
  let ur := handCardNamed g0 ⟨0⟩ "Unexpected Request"
  let bear := namedPermanent g0 "Grizzly Bears"
  let sw := namedPermanent g0 "Test Sword"
  let gPrompt := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ur.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  -- Attach Test Sword directly from the single Equipment-attachment prompt
  let gAttached := Idle.settle (mustApply gPrompt ⟨0⟩ (.choosePermanents #[sw.id])) 40
  let stolenAndAttached := gAttached.controllerOf (gAttached.object! bear.id) == some ⟨0⟩ &&
    gAttached.hasKeyword (gAttached.object! bear.id) (· == Keyword.haste) &&
    (gAttached.object! sw.id).attachedTo == some bear.id
  -- Next end step unattaches Test Sword!
  let gEnd := Idle.settle (skipTo gAttached .end 60) 40
  let unattachedAtEnd := (gEnd.object! sw.id).attachedTo == none
  -- Decline branch: leaves Test Sword unattached
  let gDecl := Idle.settle (mustApply gPrompt ⟨0⟩ .decline) 40
  let declSkipped := (gDecl.object! sw.id).attachedTo == none
  stolenAndAttached && unattachedAtEnd && declSkipped

#guard
  -- 5682: Stolen Uniform steals opponent's Equipment until EOT, attaches it to ⟨0⟩'s creature, and
  -- when EOT ends (losing control of the Equipment), reflexive trigger unattaches it!
  let testHelm : CardDef := fromOracle ["Test Helm", "{1}", "Artifact — Equipment", "Equipped creature gets +0/+2.", "Equip {1}"]
  let g0 := withBlueMana (addToHand (addPermanent (addPermanent finMain grizzlyBears ⟨0⟩ ⟨0⟩) testHelm ⟨1⟩ ⟨1⟩) stolenUniform ⟨0⟩) ⟨0⟩ 2
  let su := handCardNamed g0 ⟨0⟩ "Stolen Uniform"
  let bear := namedPermanent g0 "Grizzly Bears"
  let helm := namedPermanent g0 "Test Helm"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast su.id)) ⟨0⟩
    (.target (.permanent bear.id))) ⟨0⟩ (.target (.permanent helm.id))) ⟨0⟩ .pay) 40
  let attachedDuringTurn := g1.controllerOf (g1.object! helm.id) == some ⟨0⟩ &&
    (g1.object! helm.id).attachedTo == some bear.id
  -- Cross cleanup into opponent's turn -> control reverts to ⟨1⟩ -> reflexive trigger unattaches Test Helm!
  let gNext := Idle.settle (skipTo (passBoth (skipTo g1 .end 60)) .precombatMain 60) 40
  let unattachedOnControlLoss := gNext.controllerOf (gNext.object! helm.id) == some ⟨1⟩ &&
    (gNext.object! helm.id).attachedTo == none
  attachedDuringTurn && unattachedOnControlLoss

/-! ## `Memories Returning` -/

#guard
  -- Memories Returning: reveals top 5 cards -> controller picks 1 to hand, opponent picks 1 to bottom,
  -- controller picks 1 to hand, opponent picks 1 to bottom, remaining 1 to hand (3 in hand, 2 on bottom)!
  let g0 := everyColor (addToHand finMain memoriesReturning ⟨0⟩) ⟨0⟩ 6
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0
    plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let libBefore := (g0.player ⟨0⟩).library.size
  let mr := handCardNamed g0 ⟨0⟩ "Memories Returning"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast mr.id)) ⟨0⟩ .pay) 60
  handSize g1 ⟨0⟩ == 3 && (g1.player ⟨0⟩).library.size == libBefore - 3

/-! ## `Summoner's Grimoire` (`5561`, `5654`, `5758`) -/

#guard
  -- Summoner's Grimoire: Job select creates 1/1 Hero token and attaches; equipped creature becomes a
  -- Shaman in addition; attacking lets you put an enchantment creature from hand tapped and attacking!
  let enchCrit : CardDef := fromOracle ["Test Eidolon", "{2}{G}", "Enchantment Creature — Spirit", "3/3"]
  let g0 := addToHand finMain enchCrit ⟨0⟩
  let g1 := Idle.settle (enterPermanent g0 summonersGrimoire ⟨0⟩) 40
  let hero := namedPermanent g1 "Hero"
  let grim := namedPermanent g1 "Summoner's Grimoire"
  let jobSelectOk := grim.attachedTo == some hero.id &&
    g1.hasSubtype hero .hero &&
    g1.hasSubtype hero .shaman
  let g2 := readyCreaturesFin g1
  let gAtk := skipToPending g2 .declareAttackers 40
  let gDec := mustApply gAtk ⟨0⟩ (.declareAttackers #[hero.id])
  let gPrompt := passBoth gDec
  let eidHand := handCardNamed gPrompt ⟨0⟩ "Test Eidolon"
  let gPut := Idle.settle (mustApply gPrompt ⟨0⟩ (.choosePermanents #[eidHand.id])) 40
  let eid := namedPermanent gPut "Test Eidolon"
  let enteredTappedAndAttacking := eid.status.tapped && eid.status.attacking
  jobSelectOk && enteredTappedAndAttacking

/-! ## `Starting Town`, `Squall, SeeD Mercenary`, `Vivi Ornitier`, `Traveling Chocobo`, `Quina`, `Cloud` -/

#guard
  -- 5649: Starting Town enters UNTAPPED on ⟨0⟩'s 1st turn of the game and taps for {C} or {T}, Pay 1 life -> {U}!
  let g0 := addToHand finMain startingTown ⟨0⟩
  let stCard := handCardNamed g0 ⟨0⟩ "Starting Town"
  let g1 := mustApply g0 ⟨0⟩ (.playLand stCard.id)
  let st := namedPermanent g1 "Starting Town"
  let untappedT1 := !st.status.tapped
  let gMana := mustApply g1 ⟨0⟩ (.activateManaAbility st.id 1 #[.colored .blue] #[])
  let manaOk := (gMana.player ⟨0⟩).manaPool.get (.colored .blue) == 1 && life gMana ⟨0⟩ == 19
  untappedT1 && manaOk

#guard
  -- 5474: Squall, SeeD Mercenary attacking alone gains double strike and deals 6 combat damage,
  -- reanimating Grizzly Bears (MV 2 <= 3) from graveyard!
  let g0 := readyCreaturesFin (addToGraveyard (addPermanent finMain squallSeeDMercenary ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩)
  let sq := namedPermanent g0 "Squall, SeeD Mercenary"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gPost := Idle.settle (skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[sq.id])) .postcombatMain 80) 40
  life gPost ⟨1⟩ == 14 && onBattlefield gPost "Grizzly Bears"

#guard
  -- 5732 & 5733: Vivi Ornitier: casting Shock triggers +1/+1 counter + 1 dmg to opponent BEFORE Shock
  -- resolves (Vivi becomes 1/4); then activating Vivi's {0} mana ability does NOT use the stack and
  -- adds 1 {U} (power == 1), usable only once each turn!
  let g0 := withRedMana (addToHand (addPermanent finMain viviOrnitier ⟨0⟩ ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 2
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let trigOnTop := g1.stack.size == 2 && (topOfStack g1).contains "Vivi"
  let g2 := Idle.settle g1 40
  let vivi := namedPermanent g2 "Vivi Ornitier"
  let grewAndPinged := g2.power vivi == 1 && life g2 ⟨1⟩ == 17
  let gMana := mustApply g2 ⟨0⟩ (.activateManaAbility vivi.id 0 #[.colored .blue] #[])
  let manaStackless := gMana.stack.isEmpty && (gMana.player ⟨0⟩).manaPool.get (.colored .blue) == 1
  let secondActivateRejected := isErrFin (gMana.apply ⟨0⟩ (.activateManaAbility vivi.id 0 #[.colored .red] #[]))
  trigOnTop && grewAndPinged && manaStackless && secondActivateRejected

#guard
  -- 5601 & 5760: Two Traveling Chocobos allow playing a Forest from top of library AND cause a
  -- landfall trigger to trigger THREE times (not four)!
  let lfWatcher : CardDef := fromOracle [
    "Test Landfall", "{G}", "Enchantment",
    "Whenever a land you control enters, you gain 1 life."
  ]
  let g0 := addToLibraryTop (addPermanent (addPermanent (addPermanent finMain travelingChocobo ⟨0⟩ ⟨0⟩) travelingChocobo ⟨0⟩ ⟨0⟩) lfWatcher ⟨0⟩ ⟨0⟩) forest ⟨0⟩
  let topFor := g0.object! (g0.player ⟨0⟩).library.back!
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.playLand topFor.id)) 40
  onBattlefield g1 "Forest" && life g1 ⟨0⟩ == 23

#guard
  -- 5661: Quina, Qu Gourmet adds a 1/1 green Frog token whenever you create tokens, and
  -- "{2}, Sacrifice a Frog" puts a +1/+1 counter on Quina!
  let makeGob : CardDef := fromOracle ["Test Make Token", "{R}", "Sorcery", "Create a 1/1 red Goblin creature token."]
  let g0 := everyColor (addToHand (addPermanent finMain quinaQuGourmet ⟨0⟩ ⟨0⟩) makeGob ⟨0⟩) ⟨0⟩ 4
  let mg := handCardNamed g0 ⟨0⟩ "Test Make Token"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast mg.id)) ⟨0⟩ .pay) 40
  let madeFrog := onBattlefield g1 "Goblin" && onBattlefield g1 "Frog"
  let quina := namedPermanent g1 "Quina, Qu Gourmet"
  let gAct := mustApply g1 ⟨0⟩ (.activate quina.id 0)
  let gPaid := mustApply gAct ⟨0⟩ .pay
  let g2 := Idle.settle gPaid 40
  madeFrog && !onBattlefield g2 "Frog" && (namedPermanent g2 "Quina, Qu Gourmet").status.plusOnePlusOne == 1

#guard
  -- 5497: Cloud, Midgar Mercenary equipped with an Equipment that triggers on attack doubles the trigger!
  let atkEq : CardDef := fromOracle [
    "Test Buster", "{1}", "Artifact — Equipment",
    "Whenever equipped creature attacks, you gain 2 life.",
    "Equip {1}"
  ]
  let g0 := readyCreaturesFin (addPermanent finMain cloudMidgarMercenary ⟨0⟩ ⟨0⟩)
  let cl := namedPermanent g0 "Cloud, Midgar Mercenary"
  let (g0, _) := g0.allocObject atkEq ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some cl.id)
  let gAtk := skipToPending g0 .declareAttackers 40
  let gRes := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[cl.id])) 40
  life gRes ⟨0⟩ == 24


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (5757, "follow all timing rules for cards played this way"),
  (5755, "may choose not to reveal it and instead leave it on top of your library"),
  (5682, "The reflexive triggered ability will trigger any time you lose control of that Equipment this turn"),
  (5561, "If the Hero token is destroyed, the Equipment stays on the battlefield"),
  (5654, "Hero token enters as a 1/1 creature, then the Equipment becomes attached to it"),
  (5649, "cares about how many turns you have taken"),
  (5474, "A creature attacks alone if it's the only creature declared as an attacker"),
  (5732, "Vivi Ornitier's first ability is a mana ability. It doesn't use the stack"),
  (5601, "two Traveling Chocobos, a land or Bird you control entering causes abilities to trigger three times"),
  (5661, "additional Frog token won't have any abilities the other tokens were created with"),
  (5497, "Cloud's last ability doesn't copy the triggered ability; it just causes the ability to trigger an additional time")
] == none

end Mtg.Engine.Tests.FinalFantasy

/-! ## Consolidated from `FinalFantasyCommander.lean` -/

/-!
# Magic: The Gathering—FINAL FANTASY Commander (FIC) card & mechanic live gameplay tests

Comprehensive live `Game` checks covering flagship FIC commanders and
multi-step cards:
- **`Cloud, Ex-SOLDIER`** (`6043`): ETB attaches Equipment, attacking draws per
  equipped attacker and creates two Treasures at power ≥ 7.
- **`Y'shtola, Night's Blessed`** (`6034`, `6035`): casting noncreature MV ≥ 3
  deals 2 damage to each opponent and gains 2 life; end step draws a card if a
  player lost 4+ life this turn.
- **`Celes, Rune Knight`** (`6049`): ETB discards 0 cards and draws 1; another
  creature entering from a graveyard puts a `+1/+1` counter on each creature
  you control.
- **`Coin of Fate`** (`940`, `1863`): exiling 2 creature cards and sacrificing
  Coin of Fate lets an opponent choose 1 exiled creature card for the bottom of
  library while returning the OTHER creature card (not the sacrificed Coin of
  Fate) to the battlefield tapped, and makes you the monarch.
- **`Rejoin the Fight`**: mills 3 cards, opponent chooses a creature card in
  your graveyard, and returns it to the battlefield under your control.
- **`Mog, Moogle Warrior`** (`5787`): APNAP optional discard-and-draw creates
  at most one 1/2 Moogle token when ≥ 1 creature card is discarded and puts at
  most one `+1/+1` counter on each Moogle when ≥ 1 noncreature card is
  discarded.
- **`Strago and Relm`** (`6045`): casts an exiled creature free immediately
  during resolution, granting it haste and an end-step sacrifice trigger.
- **`Squall, Gunblade Duelist`** (`5835`, `5956`): chooses a number as it
  enters; triggers only when an attacking creature has matching power or
  toughness, dealing damage equal to Squall's power (using LKI if Squall died).
- **`Kefka, Dancing Mad`** (`5794`, `6048`, `6052`): end step exiles a random
  card from each opponent's graveyard, lets you cast it free immediately, and
  causes its owner to lose life equal to its mana value.
- **`Yuna, Grand Summoner`** (`6075`): mana ability gives your next creature
  spell two additional `+1/+1` counters; dies trigger counts ALL counters on
  the dying permanent (not just `+1/+1`).
-/

namespace Mtg.Engine.Tests.FinalFantasyCommander

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FicRulingTests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def ficMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyCreaturesFic (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Cloud, Ex-SOLDIER` (`6043`) -/

#guard
  -- Cloud enters, attaches a +3/+0 Equipment (reaching power 7!), attacks -> draws 1 card and
  -- creates 2 Treasure tokens!
  let swordDef := fromOracle [
    "Buster Test",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +3/+0.",
    "Equip {2}"
  ]
  let g0 := everyColor (addToLibraryTop (addPermanent (addToHand ficMain cloudExSOLDIER ⟨0⟩) swordDef ⟨0⟩ ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 6
  let clH := handCardNamed g0 ⟨0⟩ "Cloud, Ex-SOLDIER"
  let gEtb := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast clH.id)) ⟨0⟩ .pay)
  let sw := namedPermanent gEtb "Buster Test"
  let gEq := Idle.settle (mustApply gEtb ⟨0⟩ (.target (.permanent sw.id))) 40
  let cloudBf := namedPermanent gEq "Cloud, Ex-SOLDIER"
  let pow7 := gEq.power cloudBf == 7
  let gAtk := mustApply (skipToPending gEq .declareAttackers 40) ⟨0⟩ (.declareAttackers #[cloudBf.id])
  let gAfterTrig := Idle.settle gAtk 40
  let drewOne := (gAfterTrig.handObjects ⟨0⟩).size == 1
  let twoTreasures := (gAfterTrig.battlefield.filter (fun o => gAfterTrig.hasSubtype o .treasure)).size == 2
  pow7 && drewOne && twoTreasures

/-! ## `Y'shtola, Night's Blessed` (`6034`, `6035`) -/

#guard
  -- 6034 / 6035: Casting two noncreature MV 3 spells triggers Y'shtola twice (4 life lost by ⟨1⟩,
  -- +4 life to ⟨0⟩) -> at beginning of end step, Y'shtola draws 1 card!
  let div3 := fromOracle ["Test Scroll", "{2}{U}", "Sorcery", "Scry 1."]
  let g0 := withBlueMana (addToLibraryTop (addToHand (addToHand (addPermanent ficMain yshtolaNightsBlessed ⟨0⟩ ⟨0⟩) div3 ⟨0⟩) div3 ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 8
  let s1 := handCardNamed g0 ⟨0⟩ "Test Scroll"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast s1.id)) ⟨0⟩ .pay) 40
  let s2 := handCardNamed g1 ⟨0⟩ "Test Scroll"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast s2.id)) ⟨0⟩ .pay) 40
  let pingAndGain := (g2.player ⟨1⟩).life == 16 && (g2.player ⟨0⟩).life == 24
  let handBeforeEnd := (g2.handObjects ⟨0⟩).size
  let gEnd := Idle.settle (skipTo g2 .end 80) 40
  let drewAtEnd := (gEnd.handObjects ⟨0⟩).size == handBeforeEnd + 1
  pingAndGain && drewAtEnd

/-! ## `Celes, Rune Knight` (`6049`) -/

#guard
  -- 6049: Celes enters, discarding 0 cards still draws 1 card; then returning a creature from
  -- graveyard onto battlefield triggers Celes to put a +1/+1 counter on each creature you control!
  let g0 := everyColor (addToLibraryTop (addToHand (addToGraveyard ficMain grizzlyBears ⟨0⟩) celesRuneKnight ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 6
  let celH := handCardNamed g0 ⟨0⟩ "Celes, Rune Knight"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast celH.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle g1 40
  let drew1 := (g2.handObjects ⟨0⟩).size == 1
  let bearGy := namedGraveyardCard g2 ⟨0⟩ "Grizzly Bears"
  let (g3, newBearId) := g2.putOntoBattlefield bearGy.id ⟨0⟩
  let g4 := Idle.settle ((g3.afterPermanentEnters (g3.object! newBearId)).receivePriority ⟨0⟩) 40
  let celesBuffed := (namedPermanent g4 "Celes, Rune Knight").status.plusOnePlusOne == 1
  let bearBuffed := (namedPermanent g4 "Grizzly Bears").status.plusOnePlusOne == 1
  drew1 && celesBuffed && bearBuffed

/-! ## `Coin of Fate` (`940`, `1863`) -/

#guard
  -- Coin of Fate: {3}{W}, {T}, Exile 2 creature cards from your graveyard, Sacrifice Coin of Fate:
  -- Opponent chooses Grizzly Bears -> Grizzly Bears goes to bottom of library, Hill Giant (NOT
  -- sacrificed Coin of Fate!) returns to battlefield tapped, and ⟨0⟩ becomes the monarch!
  let g0 := withWhiteMana (addPermanent (addToGraveyard (addToGraveyard ficMain grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) coinOfFate ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let coin := namedPermanent g0 "Coin of Fate"
  let bearGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let giantGy := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  let gAct0 := mustApply g0 ⟨0⟩ (.activate coin.id 0)
  let gPaid := if gAct0.pending == .activateManaAbilities ⟨0⟩ then mustApply gAct0 ⟨0⟩ .pay else gAct0
  let gAct1 :=
    match gPaid.pending with
    | .resolutionChoice _ _ => mustApply gPaid ⟨0⟩ (.choosePermanents #[bearGy.id, giantGy.id])
    | _ => gPaid
  let gRes0 := passBoth gAct1
  -- Opponent chooses Grizzly Bears to put on bottom of library!
  let bearEx := (exiledCopies gRes0 "Grizzly Bears")[0]!
  let gDone := Idle.settle (mustApply gRes0 ⟨1⟩ (.choosePermanents #[bearEx.id])) 40
  let giantReturnedTapped := onBattlefield gDone "Hill Giant" && (namedPermanent gDone "Hill Giant").status.tapped
  let bearInLib := gDone.objects.any (fun o => o.name == "Grizzly Bears" && o.zone == .library ⟨0⟩)
  let coinNotReturned := !onBattlefield gDone "Coin of Fate"
  let isMonarch := (gDone.player ⟨0⟩).isMonarch
  giantReturnedTapped && bearInLib && coinNotReturned && isMonarch

/-! ## `Rejoin the Fight` -/

#guard
  -- Rejoin the Fight mills 3 cards, opponent chooses a creature card in your graveyard, and it
  -- returns to the battlefield under your control!
  let g0 := withBlackMana (addToHand ficMain rejoinTheFight ⟨0⟩) ⟨0⟩ 8
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩
  let rtfH := handCardNamed g0 ⟨0⟩ "Rejoin the Fight"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rtfH.id)) ⟨0⟩ .pay)
  let bearGy := namedGraveyardCard g1 ⟨0⟩ "Grizzly Bears"
  let gDone := Idle.settle (mustApply g1 ⟨1⟩ (.choosePermanents #[bearGy.id])) 40
  onBattlefield gDone "Grizzly Bears"

/-! ## `Mog, Moogle Warrior` (`5787`) -/

#guard
  -- 5787: At end step, ⟨0⟩ discards a creature (Grizzly Bears) and ⟨1⟩ discards a noncreature (Mountain) ->
  -- both draw a card, ⟨0⟩ creates 1 Moogle token AND puts a +1/+1 counter on each Moogle ⟨0⟩ controls!
  let g0 := addPermanent ficMain mogMoogleWarrior ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 grizzlyBears ⟨0⟩) mountain ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) forest ⟨1⟩
  let gEnd := skipTo g0 .end 60
  let g1 := passBoth gEnd
  -- ⟨0⟩ accepts and discards Grizzly Bears; ⟨1⟩ accepts and discards Mountain!
  let g2 := mustApply g1 ⟨0⟩ .accept
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[(handCardNamed g2 ⟨0⟩ "Grizzly Bears").id])
  let g4 := mustApply g3 ⟨1⟩ .accept
  let g5 := Idle.settle (mustApply g4 ⟨1⟩ (.choosePermanents #[(handCardNamed g4 ⟨1⟩ "Mountain").id])) 40
  let moogles := g5.battlefield.filter (fun o => g5.hasSubtype o .moogle && g5.controlledBy o ⟨0⟩)
  let twoMoogles := moogles.size == 2
  let bothBuffed := moogles.all (·.status.plusOnePlusOne == 1)
  twoMoogles && bothBuffed

/-! ## `Strago and Relm` (`6045`) -/

#guard
  -- 6045: Strago and Relm's Sketch and Lore ({2}{R}, {T}) exiles from opponent's library until
  -- Grizzly Bears and lets you cast it free immediately -> enters with haste AND end-step sacrifice!
  let g0 := withRedMana (readyCreaturesFic (addToLibraryTop (addPermanent ficMain stragoAndRelm ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩)) ⟨0⟩ 4
  let sr := namedPermanent g0 "Strago and Relm"
  let gAct := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate sr.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let gTrig := passBoth gAct
  -- Cast the exiled Grizzly Bears free during resolution!
  let gCast :=
    match gTrig.pending with
    | .resolutionChoice _ _ =>
      let bearEx := (exiledCopies gTrig "Grizzly Bears")[0]!
      Idle.settle (mustApply gTrig ⟨0⟩ (.choosePermanents #[bearEx.id])) 40
    | _ => Idle.settle gTrig 40
  let bearBf := namedPermanent gCast "Grizzly Bears"
  let hasHaste := gCast.hasHaste bearBf
  let gEnd := Idle.settle (skipTo gCast .end 80) 40
  let sacdAtEnd := !onBattlefield gEnd "Grizzly Bears"
  hasHaste && sacdAtEnd

/-! ## `Squall, Gunblade Duelist` (`5835`, `5956`) -/

#guard
  -- 5956: Squall enters choosing 2 -> triggers when Grizzly Bears (2/2) attacks ⟨1⟩ (deals 3 damage),
  -- does NOT trigger when only Hill Giant (3/3) attacks ⟨1⟩!
  let g0 := everyColor (addPermanent (addPermanent (addToHand ficMain squallGunbladeDuelist ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let sqH := handCardNamed g0 ⟨0⟩ "Squall, Gunblade Duelist"
  let gCast := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sqH.id)) ⟨0⟩ .pay)
  -- Choose 2 as Squall enters!
  let gCh :=
    match gCast.pending with
    | .chooseReplacement _ choices =>
      let idx := (choices.findIdx? fun c => c.kind == .asEntersChooseNumber 2).getD 2
      Idle.settle (mustApply gCast ⟨0⟩ (.chooseMode idx)) 40
    | _ => Idle.settle gCast 40
  let gReady := readyCreaturesFic gCh
  -- Attack with Hill Giant (3/3) only -> Squall does NOT trigger (⟨1⟩ stays at 20 during declare attackers)!
  let gAtkHg := mustApply (skipToPending gReady .declareAttackers 40) ⟨0⟩ (.declareAttackers #[(namedPermanent gReady "Hill Giant").id])
  let noTrigFor3 := gAtkHg.stack.isEmpty
  -- Attack with Grizzly Bears (2/2) -> Squall triggers and deals 3 damage to ⟨1⟩!
  let gAtkBear := mustApply (skipToPending gReady .declareAttackers 40) ⟨0⟩ (.declareAttackers #[(namedPermanent gReady "Grizzly Bears").id])
  let gAfterTrig := Idle.settle gAtkBear 40
  let dealt3 := (gAfterTrig.player ⟨1⟩).life == 17
  noTrigFor3 && dealt3

/-! ## `Kefka, Dancing Mad` (`5794`, `6048`, `6052`) -/

#guard
  -- 6052 / 5794: At your end step, Kefka exiles a card at random from opponent's graveyard (Hill Giant,
  -- MV 4); casting it free puts Hill Giant onto your battlefield and causes ⟨1⟩ (its owner) to lose 4 life!
  let g0 := addPermanent (addToGraveyard ficMain hillGiant ⟨1⟩) kefkaDancingMad ⟨0⟩ ⟨0⟩
  let gEnd := passBoth (skipTo g0 .end 60)
  let gCast :=
    match gEnd.pending with
    | .resolutionChoice _ _ =>
      let hgEx := (exiledCopies gEnd "Hill Giant")[0]!
      Idle.settle (mustApply gEnd ⟨0⟩ (.choosePermanents #[hgEx.id])) 40
    | _ => Idle.settle gEnd 40
  let stoleGiant := onBattlefield gCast "Hill Giant" && gCast.controlledBy (namedPermanent gCast "Hill Giant") ⟨0⟩
  let oppLost4 := (gCast.player ⟨1⟩).life == 16
  stoleGiant && oppLost4

/-! ## `Yuna, Grand Summoner` (`6075`) -/

#guard
  -- 6075: Yuna's dies trigger counts ALL counters (2 +1/+1 + 1 shield = 3 total) on a dying creature
  -- you control and puts 3 +1/+1 counters on target creature!
  let g0 := addPermanent (addPermanent (addPermanent ficMain yunaGrandSummoner ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.recordPutCounters bear.id .plusOnePlusOne 2
  let g0 := g0.recordPutCounters bear.id .shield 1
  -- Sacrifice Grizzly Bears (bypasses shield counter!) -> Yuna's dies trigger targets Gray Ogre!
  let g1 := (g0.sacrificeToGraveyard (namedPermanent g0 "Grizzly Bears") "sac").receivePriority ⟨0⟩
  let ogre := namedPermanent g1 "Gray Ogre"
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent ogre.id))
  let g3 := passBoth g2
  let g4 :=
    match g3.pending with
    | .resolutionChoice _ _ => Idle.settle (mustApply g3 ⟨0⟩ .accept) 40
    | _ => Idle.settle g3 40
  (namedPermanent g4 "Gray Ogre").status.plusOnePlusOne == 3


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (6043, "attach an Equipment to Cloud"),
  (6034, "resolves before the spell that caused it to trigger"),
  (6035, "checks at the moment it would trigger to see if a player lost 4 or more life"),
  (6049, "choose to discard no cards and just draw a card"),
  (5787, "Additional creature cards discarded beyond the first won't result in additional Moogle tokens"),
  (6045, "cast the card while Strago and Relm's ability is resolving and still on the stack"),
  (5835, "use its power as it last existed on the battlefield"),
  (5956, "checks the power and toughness of the attacking creatures at the moment it would trigger"),
  (5794, "Cards you choose not to cast this way (or can't cast this way) remain in exile"),
  (6052, "choose which spells to cast (if any) as Kefka's last ability resolves"),
  (6075, "counts all counters that were on the permanent, not just +1/+1 counters")
] == none

end Mtg.Engine.Tests.FinalFantasyCommander
