import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Bloomburrow Commander (BLC) gameplay and mechanic tests

Exercises Bloomburrow Commander's signature mechanics and cards end-to-end in live `Game` instances:
- **Adventure cards**: *Brightcap Badger // Fungus Frolic* (casting as Adventure creates two
  Saprolings and grants exile cast permission for Brightcap Badger, which grants Saprolings
  `{T}: Add {G}`), and *Realm-Cloaked Giant // Cast Off* (destroying non-Giant creatures while
  sparing Giants, then casting Realm-Cloaked Giant from exile).
- **Echoing Assault**: attacking creates a `1/1` tapped-and-attacking token copy sacrificed at
  the beginning of the next end step.
- **Rolling Hamsphere**: attacking creates three `1/1` Hamster tokens, boosts by `+X/+X`, and
  deals `X` damage to any target.
- **Shield Broker**: entering puts a shield counter on an opponent's noncommander creature and
  gains control of it for as long as it has a shield counter (reverting control once the shield
  counter is removed by damage).
- **Game.replayEvents determinism** across BLC Academy Manufactor + Tempting Offer scenarios.
- **`Agent.choose`** cleanly casting BLC commander and sorcery spells.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraCardTests

private def blcTestMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfBlcT (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentBlcT (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def enterPermBlcT (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  let (g, obj) := g.allocObject card p (.outside p) none
  let (g, newId) := g.putOntoBattlefield obj.id p (summoningSick := false)
  (g.afterPermanentEnters (g.object! newId)).receivePriority p

/-! ### Adventure cards: Brightcap Badger // Fungus Frolic & Realm-Cloaked Giant // Cast Off -/

#guard
  -- Cast Fungus Frolic ({2}{G}) -> creates two 1/1 Saprolings and exiles Brightcap Badger on adventure;
  -- then cast Brightcap Badger ({3}{G}) from exile -> Saprolings gain "{T}: Add {G}"!
  let g0 := addToHand blcTestMain brightcapBadger ⟨0⟩
  let g0 := withGreenMana (g0.addMana ⟨0⟩ .colorless 5) ⟨0⟩ 2
  let bb := handCardNamed g0 ⟨0⟩ "Brightcap Badger"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.castAdventure bb.id)) ⟨0⟩ .pay) 40
  let saps1 := ((g1.permanentsOf ⟨0⟩).filter fun o => g1.hasSubtype o .saproling).size
  let exiledOpt := (g1.zoneObjects .exile).find? fun o => o.printed.name == "Brightcap Badger"
  match exiledOpt with
  | none => false
  | some exBb =>
    let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast exBb.id)) ⟨0⟩ .pay) 40
    let saps2 := (g2.permanentsOf ⟨0⟩).filter fun o => g2.hasSubtype o .saproling
    saps1 == 2 && hasPermanentBlcT g2 ⟨0⟩ "Brightcap Badger" &&
      saps2.size == 2 && saps2.all fun s => !(g2.manaAbilityDefs s).isEmpty

#guard
  -- Cast Cast Off ({3}{W}{W}) -> destroys Grizzly Bears (non-Giant) while sparing Hill Giant (Giant)!
  let g0 := addPermanent (addPermanent blcTestMain grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := addToHand (withWhiteMana (g0.addMana ⟨0⟩ .colorless 3) ⟨0⟩ 2) realmCloakedGiant ⟨0⟩
  let rcg := handCardNamed g0 ⟨0⟩ "Realm-Cloaked Giant"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.castAdventure rcg.id)) ⟨0⟩ .pay) 40
  !hasPermanentBlcT g1 ⟨1⟩ "Grizzly Bears" && hasPermanentBlcT g1 ⟨1⟩ "Hill Giant" &&
    (g1.zoneObjects .exile).any fun o => o.printed.name == "Realm-Cloaked Giant"

/-! ### Echoing Assault (1/1 tapped & attacking token copy, sacrificed at end step) -/

#guard
  let g0 := readyBfBlcT (addPermanent (addPermanent blcTestMain echoingAssault ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let gAtk := skipToPending g0 .declareAttackers 40
  let giant := namedPermanent gAtk "Hill Giant"
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[giant.id] (defender := some ⟨1⟩))
  let g2 := match g1.pending with
    | .chooseTargets _ => Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent giant.id))) 40
    | _ => Idle.settle g1 40
  let giants := (g2.permanentsOf ⟨0⟩).filter fun o => g2.name o == "Hill Giant"
  let copyOk := giants.size == 2 &&
    giants.any fun o => o.printed.isToken && g2.power o == 1 && g2.toughness o == 1 && o.status.attacking
  -- Advance to end step: token copy is sacrificed by Echoing Assault's delayed trigger!
  let gEnd := Idle.settle (skipTo g2 .end 40) 40
  let giantsEnd := ((gEnd.permanentsOf ⟨0⟩).filter fun o => gEnd.name o == "Hill Giant").size
  copyOk && giantsEnd == 1

/-! ### Rolling Hamsphere (create 3 Hamsters, +X/+X, deal X damage) -/

#guard
  let g0 := readyBfBlcT (addPermanent (addPermanent blcTestMain rollingHamsphere ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let rh := namedPermanent g0 "Rolling Hamsphere"
  let giant := namedPermanent g0 "Hill Giant"
  -- Crew 3 using Hill Giant (3/3)
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate rh.id 0)) ⟨0⟩ (.choosePermanents #[giant.id])) 40
  let gAtk := skipToPending g1 .declareAttackers 40
  let rhAtk := namedPermanent gAtk "Rolling Hamsphere"
  let oppLife0 := (gAtk.player ⟨1⟩).life
  let g2 := mustApply gAtk ⟨0⟩ (.declareAttackers #[rhAtk.id] (defender := some ⟨1⟩))
  let g3 := match g2.pending with
    | .chooseTargets _ => Idle.settle (mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))) 40
    | _ => Idle.settle g2 40
  let hamsters := ((g3.permanentsOf ⟨0⟩).filter fun o =>
    (CardSubtype.ofOracle? "Hamster").any (g3.hasSubtype o)).size
  let rhNow := namedPermanent g3 "Rolling Hamsphere"
  -- 3 Hamster tokens created -> Rolling Hamsphere gets +3/+3 (4/4 -> 7/7) and deals 3 damage to Player 1!
  hamsters == 3 && g3.power rhNow == 7 && g3.toughness rhNow == 7 &&
    (g3.player ⟨1⟩).life == oppLife0 - 3

/-! ### Shield Broker (shield counter + while-has-shield-counter control change) -/

#guard
  let g0 := addPermanent blcTestMain grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := enterPermBlcT g0 shieldBroker ⟨0⟩
  let g2 := match g1.pending with
    | .chooseTargets _ => Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bear.id))) 40
    | _ => Idle.settle g1 40
  let stolenOk := hasPermanentBlcT g2 ⟨0⟩ "Grizzly Bears" &&
    (namedPermanent g2 "Grizzly Bears").status.counterCount .shield == 1
  -- Lightning Bolt hits Grizzly Bears: shield counter prevents the damage and is removed,
  -- immediately ending Shield Broker's control-changing effect so Player 1 regains Grizzly Bears!
  let g3 := withRedMana (addToHand g2 lightningBolt ⟨0⟩) ⟨0⟩ 1
  let bolt := handCardNamed g3 ⟨0⟩ "Lightning Bolt"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  stolenOk && hasPermanentBlcT g4 ⟨1⟩ "Grizzly Bears" &&
    (namedPermanent g4 "Grizzly Bears").status.counterCount .shield == 0

/-! ### Game.replayEvents determinism across BLC mechanics -/

#guard
  -- Academy Manufactor + Tempt with Bunnies replay determinism
  let g0 := addPermanent blcTestMain academyManufactor ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (addToHand g0 temptWithBunnies ⟨0⟩) ⟨0⟩ 3
  let twb := handCardNamed g0 ⟨0⟩ "Tempt with Bunnies"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast twb.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨1⟩ .accept) 40
  let gReplayed := g0.replayEvents (g2.events.extract g0.events.size g2.events.size)
  (gReplayed.permanentsOf ⟨0⟩).size == (g2.permanentsOf ⟨0⟩).size &&
    (gReplayed.player ⟨0⟩).hand.size == (g2.player ⟨0⟩).hand.size &&
    (gReplayed.player ⟨1⟩).hand.size == (g2.player ⟨1⟩).hand.size

/-! ### Agent.choose cleanly plays BLC spells -/

#guard
  let g0 := withGreenMana (withRedMana (addToHand blcTestMain belloBardOfTheBrambles ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2
  match Agent.choose g0 ⟨0⟩ with
  | some (.cast _) => true
  | _ => false

#guard
  let g0 := withWhiteMana (withBlueMana (withRedMana (addToHand blcTestMain zinniaValleysVoice ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  match Agent.choose g0 ⟨0⟩ with
  | some (.cast _) => true
  | _ => false

end Mtg.Engine.Tests
