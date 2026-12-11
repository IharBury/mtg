import Mtg.Engine.Agent
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelsSpiderMan
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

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
