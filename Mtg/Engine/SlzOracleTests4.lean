import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Secret Lair Drop: The Zeta Set (SLZ) judge rulings (part 4)

Live `Game` checks for official Gatherer Oracle rulings on Colorless, Artifact,
and Land SLZ cards (`2481–2517`), plus shared SLZ rulings:
- `Chromatic Orrery` (`2481`), `Cloud Key` (`2482–2483`), `Clown Car` (`2484–2491`),
  `Darksteel Monolith` (`2492–2493`), `Eternity Vessel` (`2494–2496`),
  `Foundry Inspector` (`2497–2498`), `Jester's Cap` (`2499`), `Manifold Key` (`2500`),
  `Mycosynth Golem` (`2501–2503`), `Panoptic Mirror` (`2504–2510`),
  `Sensei's Divining Top` (`2511–2512`), `Ward of Bones` (`2513`),
  `Urborg, Tomb of Yawgmoth` (`2514–2517`), and `Mox Tantalite` (Suspend).
-/

namespace Mtg.Engine.SlzRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def slzMain4 : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2481–2517 — Colorless, Artifact, and Land SLZ cards -/

#guard (slzRuling 2481).comment.contains "at most five cards"
#guard (slzRuling 2482).comment.contains "generic mana"
#guard (slzRuling 2483).comment.contains "Cloud Key"
#guard (slzRuling 2484).comment.contains "large number"
#guard (slzRuling 2485).comment.contains "Clown Robot"
#guard (slzRuling 2486).comment.contains "six-sided die"
#guard (slzRuling 2487).comment.contains "whenever you roll a die"
#guard (slzRuling 2488).comment.contains "tell you to roll a die"
#guard (slzRuling 2489).comment.contains "modify the result"
#guard (slzRuling 2490).comment.contains "rerolled"
#guard (slzRuling 2491).comment.contains "0 or 7"
#guard (slzRuling 2492).comment.contains "timing rules"
#guard (slzRuling 2493).comment.contains "alternative cost of {0}"
#guard (slzRuling 2494).comment.contains "charge counters"
#guard (slzRuling 2495).comment.contains "gain or lose the necessary amount of life"
#guard (slzRuling 2496).comment.contains "Two-Headed Giant"
#guard (slzRuling 2497).comment.contains "choose the value for X first"
#guard (slzRuling 2498).comment.contains "locked in"
#guard (slzRuling 2499).comment.contains "must find three cards"
#guard (slzRuling 2500).comment.contains "become unblocked"
#guard (slzRuling 2501).comment.contains "put onto the stack"
#guard (slzRuling 2502).comment.contains "locked in"
#guard (slzRuling 2503).comment.contains "cumulative"
#guard (slzRuling 2504).comment.contains "Exile zone"
#guard (slzRuling 2505).comment.contains "X is 0"
#guard (slzRuling 2506).comment.contains "only once each upkeep"
#guard (slzRuling 2507).comment.contains "in response to the upkeep-triggered ability"
#guard (slzRuling 2508).comment.contains "mana value equal to X"
#guard (slzRuling 2509).comment.contains "both optional"
#guard (slzRuling 2510).comment.contains "split card"
#guard (slzRuling 2511).comment.contains "in response to its first ability"
#guard (slzRuling 2512).comment.contains "leaves the battlefield"
#guard (slzRuling 2513).comment.contains "can't play land cards"
#guard (slzRuling 2514).comment.contains "not on the battlefield"
#guard (slzRuling 2515).comment.contains "Land cards not on the battlefield"
#guard (slzRuling 2516).comment.contains "{T}: Add {B}"
#guard (slzRuling 2517).comment.contains "Magus of the Moon"

/- Ruling 2481 & CR 107.4c / 609.4b (`Chromatic Orrery`):
Chromatic Orrery lets you spend colorless mana as colored mana (e.g., cast Grizzly Bears
with {C}{C}), STILL requires actual {C} for {C} costs, and its {5},{T} ability draws a
card for each color among permanents you control (max 5; colorless artifacts don't add a color). -/
#guard
  let g0 := addPermanent (addToHand (slzMain4.addMana ⟨0⟩ .colorless 2) grizzlyBears ⟨0⟩)
    chromaticOrrery ⟨0⟩ ⟨0⟩
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) 20
  let castWithColorless := onBattlefield g1 "Grizzly Bears"
  -- Activate {5},{T}: draw for each color among permanents you control (only Green from Bears -> 1 card!)
  let g2 := g1.addMana ⟨0⟩ .colorless 5
  let orr := namedPermanent g2 "Chromatic Orrery"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate orr.id 1)) ⟨0⟩ .pay) 20
  let drew1Color := handSize g3 ⟨0⟩ == 1
  -- Must still pay actual {C} for a {C} cost (cannot pay {C} using only {G} even with Chromatic Orrery!)
  let colorlessCostSpell := fromOracle ["Colorless Test", "{C}", "Instant", "Draw a card."]
  let gC := addPermanent (addToHand (withGreenMana slzMain4 ⟨0⟩ 2) colorlessCostSpell ⟨0⟩)
    chromaticOrrery ⟨0⟩ ⟨0⟩
  let cSpell := handCardNamed gC ⟨0⟩ "Colorless Test"
  let gC1 := mustApply gC ⟨0⟩ (.cast cSpell.id)
  let gC2 := Idle.settle (mustApply gC1 ⟨0⟩ .pay) 10
  let cannotPayCWithG := (gC2.handObjects ⟨0⟩).any (·.name == "Colorless Test") && handSize gC2 ⟨0⟩ == 1
  castWithColorless && drew1Color && cannotPayCWithG

/- CR 107.4f & 609.4b (`Chromatic Orrery` + Phyrexian Suspend & colored Ward):
With Chromatic Orrery in play, a `Suspend 2—{U/P}` card can STILL be suspended by paying
2 life with 0 mana (CR 107.4f), OR by paying `{C}` as `{U}` when at 1 life (CR 609.4b);
and a colored `Ward {U}` cost can be paid with `{C}`. -/
#guard
  let phyrSusp := fromOracle ["Phyrexian Suspend Test", "{3}{U}", "Sorcery", "Suspend 2—{U/P}", "Draw a card."]
  let gBase := addPermanent (addToHand slzMain4 phyrSusp ⟨0⟩) chromaticOrrery ⟨0⟩ ⟨0⟩
  let ps := handCardNamed gBase ⟨0⟩ "Phyrexian Suspend Test"
  -- 1. 0 mana + 20 life: suspends via CR 107.4f (pays 2 life -> 18)
  let gPayLife := mustApply gBase ⟨0⟩ (.suspend ps.id)
  let payLifeOk :=
    gBase.hasGameStatePriorityAction ⟨0⟩ &&
    (gPayLife.player ⟨0⟩).life == 18 &&
    (gPayLife.zoneObjects .exile).any (fun o => o.name == "Phyrexian Suspend Test" && o.status.time == 2)
  -- 2. At 1 life (cannot pay 2 life) + {C} in pool: suspends via CR 609.4b ({C} as {U}, life stays 1)
  let g1Life := (gBase.loseLife ⟨0⟩ 19).addMana ⟨0⟩ .colorless 1
  let gPayC := mustApply g1Life ⟨0⟩ (.suspend ps.id)
  let payCOk :=
    g1Life.hasGameStatePriorityAction ⟨0⟩ &&
    (gPayC.player ⟨0⟩).life == 1 &&
    (gPayC.zoneObjects .exile).any (fun o => o.name == "Phyrexian Suspend Test" && o.status.time == 2)
  -- 3. At 1 life with 0 mana and no untapped mana sources (tap Orrery): cannot suspend
  let orrB := namedPermanent gBase "Chromatic Orrery"
  let gBroke := (gBase.loseLife ⟨0⟩ 19).becomeTapped orrB
  let brokeRejected := !gBroke.hasGameStatePriorityAction ⟨0⟩ && !(gBroke.apply ⟨0⟩ (.suspend ps.id)).isOk
  -- 4. Paying colored Ward {U} using {C} with Chromatic Orrery in play
  let wardCre := fromOracle ["Ward Blue Bear", "{1}{U}", "Creature — Bear", "2/2", "Ward {U}"]
  let gW0 := addPermanent (addPermanent (addToHand ((withRedMana slzMain4 ⟨0⟩ 1).addMana ⟨0⟩ .colorless 1)
    shock ⟨0⟩) chromaticOrrery ⟨0⟩ ⟨0⟩) wardCre ⟨1⟩ ⟨1⟩
  let sh := handCardNamed gW0 ⟨0⟩ "Shock"
  let wb := namedPermanent gW0 "Ward Blue Bear"
  let gW1 := passBoth (mustApply (proposeTargeted gW0 ⟨0⟩ sh.id (.permanent wb.id)) ⟨0⟩ .pay)
  let gW2 := Idle.settle (mustApply gW1 ⟨0⟩ .payGeneric) 20
  let wardWithCOk := !onBattlefield gW2 "Ward Blue Bear"
  payLifeOk && payCOk && brokeRejected && wardWithCOk

/- Rulings 2482–2483 (`Cloud Key`):
Choose card type (artifact/creature/enchantment/instant/sorcery) as it enters; spells of
that type cost {1} less (generic only) while mana value is unchanged. -/
#guard
  let g0 := addToHand (addToHand (withGreenMana slzMain4 ⟨0⟩ 4) cloudKey ⟨0⟩) grizzlyBears ⟨0⟩
  let ck := handCardNamed g0 ⟨0⟩ "Cloud Key"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ck.id)) ⟨0⟩ .pay)
  -- Choose Creature (index 1 in #[.artifact, .creature, .enchantment, .instant, .sorcery])
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode 1)) 20
  let bear := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  -- Grizzly Bears ({1}{G}) now costs only {G}!
  let g3 := mustApply g2 ⟨0⟩ (.cast bear.id)
  let reducedToG := g3.proposedSpell.get!.cost == ManaCost.ofColor .green
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .pay) 20
  reducedToG && onBattlefield g4 "Grizzly Bears"

/- Rulings 2484–2491 (`Clown Car`):
Cast for X=3 rolls 3 six-sided dice; every odd roll creates a 1/1 Clown Robot token and
every even roll puts a +1/+1 counter on Clown Car (so tokens + counters == 3!). -/
#guard
  let g0 := addToHand (withRedMana slzMain4 ⟨0⟩ 3) clownCar ⟨0⟩
  let cc := handCardNamed g0 ⟨0⟩ "Clown Car"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay) 40
  let ccBf := namedPermanent g1 "Clown Car"
  let robots := (g1.permanentsOf ⟨0⟩).filter fun o => g1.hasSubtype o (CardSubtype.ofName "Clown") && o.printed.isToken
  robots.size + ccBf.status.plusOnePlusOne == 3

/- Rulings 2492–2493 (`Darksteel Monolith`):
Once each turn you may pay {0} rather than the mana cost for a colorless spell you cast
from your hand; second colorless spell in the same turn cannot use {0}! -/
#guard
  let g0 := addPermanent (addToHand (addToHand slzMain4 solRing ⟨0⟩) eternityVessel ⟨0⟩)
    darksteelMonolith ⟨0⟩ ⟨0⟩
  let ev := handCardNamed g0 ⟨0⟩ "Eternity Vessel"
  -- Cast Eternity Vessel ({6}) for {0} via Darksteel Monolith!
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ev.id)) ⟨0⟩ (.announceAlternativeCast true)) 20
  let firstFreeOk := onBattlefield g1 "Eternity Vessel"
  -- Second colorless spell (Sol Ring, {1}) cannot use Darksteel Monolith's {0} alt cost;
  -- it proposes with cost {1} (no alt-cost prompt) and reverses back to hand on .pay with 0 mana!
  let sr := handCardNamed g1 ⟨0⟩ "Sol Ring"
  let g2 := mustApply g1 ⟨0⟩ (.cast sr.id)
  let secondCosts1 := g2.proposedSpell.get!.cost == ManaCost.ofGeneric 1
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 10
  let secondReversed := !onBattlefield g3 "Sol Ring" && (g3.handObjects ⟨0⟩).any (·.name == "Sol Ring")
  firstFreeOk && secondCosts1 && secondReversed

/- Rulings 2494–2495 (`Eternity Vessel`):
Enters with charge counters equal to your life total (20); after losing 7 life (to 13),
playing a land triggers Landfall, making your life total become 20 (gaining 7 life). -/
#guard
  let g0 := addToHand (addToHand (withRedMana slzMain4 ⟨0⟩ 6) eternityVessel ⟨0⟩) mountain ⟨0⟩
  let ev := handCardNamed g0 ⟨0⟩ "Eternity Vessel"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ev.id)) ⟨0⟩ .pay) 20
  let evBf := namedPermanent g1 "Eternity Vessel"
  let counters20 := evBf.status.charge == 20
  let g2 := g1.loseLife ⟨0⟩ 7
  let mtn := handCardNamed g2 ⟨0⟩ "Mountain"
  -- Play Mountain -> Landfall trigger asks whether to set life to charge counters (accept)
  let g3 := passBoth (mustApply g2 ⟨0⟩ (.playLand mtn.id))
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .accept) 20
  counters20 && (g4.player ⟨0⟩).life == 20

/- Ruling 2497 (`Foundry Inspector`) & Rulings 2501–2503 (`Mycosynth Golem`):
Foundry Inspector reduces X-cost artifact spell after X is chosen; Mycosynth Golem grants
affinity for artifacts to artifact creature spells on the stack. -/
#guard
  let g0 := addPermanent (addToHand (withRedMana slzMain4 ⟨0⟩ 3) clownCar ⟨0⟩)
    foundryInspector ⟨0⟩ ⟨0⟩
  let cc := handCardNamed g0 ⟨0⟩ "Clown Car"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ (.chooseX 4)
  -- X=4 reduced by {1} -> {3}
  let fiOk := g1.proposedSpell.get!.cost.genericCount == 3
  -- Mycosynth Golem: with 3 artifacts on board (Mycosynth Golem + Sol Ring + Ornithopter),
  -- Foundry Inspector ({3}) costs {0}!
  let gMg := addPermanent (addPermanent (addPermanent (addToHand slzMain4 foundryInspector ⟨0⟩)
    mycosynthGolem ⟨0⟩ ⟨0⟩) solRing ⟨0⟩ ⟨0⟩) ornithopter ⟨0⟩ ⟨0⟩
  let fiCard := handCardNamed gMg ⟨0⟩ "Foundry Inspector"
  let gMg1 := Idle.settle (mustApply gMg ⟨0⟩ (.cast fiCard.id)) 20
  fiOk && onBattlefield gMg1 "Foundry Inspector"

/- Rulings 2504–2509 (`Panoptic Mirror`):
Imprint exiles an instant/sorcery with MV X from hand; at beginning of your upkeep,
you may copy a card exiled with Panoptic Mirror and cast the copy without paying its mana cost! -/
#guard
  let g0 := addPermanent (addToHand (withRedMana slzMain4 ⟨0⟩ 2) lightningBolt ⟨0⟩)
    panopticMirror ⟨0⟩ ⟨0⟩
  let pm := namedPermanent g0 "Panoptic Mirror"
  -- Activate {X}, {T} with X=1 to imprint Lightning Bolt (MV 1; unique matching card in hand)
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate pm.id 0)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay)
  let g3 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 20
  let imprintedOk := (g3.zoneObjects .exile).any (·.name == "Lightning Bolt")
  -- Advance to P0's next upkeep -> Panoptic Mirror triggers!
  let gUp := passBoth (skipTo (skipTo (skipTo g3 .upkeep 60) .precombatMain 60) .upkeep 60)
  -- Accept copying the imprinted Lightning Bolt, then accept casting the copy targeting P1
  let gCopy := mustApply gUp ⟨0⟩ .accept
  let gCast := mustApply gCopy ⟨0⟩ .accept
  let gDone := Idle.settle (mustApply gCast ⟨0⟩ (.target (.player ⟨1⟩))) 30
  imprintedOk && (gDone.player ⟨1⟩).life == 17 &&
    (gDone.zoneObjects .exile).any (·.name == "Lightning Bolt")

/- Ruling 2513 (`Ward of Bones`):
Each opponent who controls more lands/creatures than you can't play land/creature cards. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent slzMain4 wardOfBones ⟨0⟩ ⟨0⟩)
    mountain ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g1 := skipTo g0 .precombatMain 60
  let g1 := addToHand (addToHand (withGreenMana g1 ⟨1⟩ 3) forest ⟨1⟩) grizzlyBears ⟨1⟩
  let fr := handCardNamed g1 ⟨1⟩ "Forest"
  let bear := handCardNamed g1 ⟨1⟩ "Grizzly Bears"
  -- P1 controls 1 land & 1 creature vs P0's 0 -> P1 cannot play lands OR cast creatures!
  !(g1.apply ⟨1⟩ (.playLand fr.id)).isOk && !(g1.apply ⟨1⟩ (.cast bear.id)).isOk

/- Rulings 2514–2517 (`Urborg, Tomb of Yawgmoth`):
Urborg makes every land on the battlefield a Swamp in addition to its other types
(gaining {T}: Add {B}); when Blood Moon / Magus of the Moon removes Urborg's abilities
(CR 613.8 dependency), Urborg does NOT turn lands into Swamps regardless of timestamps! -/
#guard
  let g0 := addPermanent (addPermanent slzMain4 urborgTombOfYawgmoth ⟨0⟩ ⟨0⟩) plains ⟨1⟩ ⟨1⟩
  let pl := namedPermanent g0 "Plains"
  let urbOk := g0.hasSubtype pl .swamp && g0.hasSubtype pl .plains &&
    (g0.manaAbilityDefs pl).any (fun d => d.output == .fixed #[.colored .black]) &&
    (g0.manaAbilityDefs pl).any (fun d => d.output == .fixed #[.colored .white])
  -- Add Blood Moon (nonbasic lands are Mountains, losing abilities) -> CR 613.8 dependency:
  -- Blood Moon applies before Urborg, stripping Urborg's static ability, so Plains is NOT a Swamp!
  let bloodMoon := fromOracle ["Blood Moon", "{2}{R}", "Enchantment", "Nonbasic lands are Mountains."]
  let gBm := addPermanent g0 bloodMoon ⟨0⟩ ⟨0⟩
  let plBm := namedPermanent gBm "Plains"
  let urbBm := namedPermanent gBm "Urborg, Tomb of Yawgmoth"
  let depOk := !gBm.hasSubtype plBm .swamp && gBm.hasSubtype urbBm .mountain &&
    !gBm.hasSubtype urbBm .swamp
  urbOk && depOk

/- Shared Suspend ruling (`Mox Tantalite`):
Cannot be cast from hand (no mana cost), can be suspended for {0} with 3 time counters! -/
#guard
  let g0 := addToHand slzMain4 moxTantalite ⟨0⟩
  let mt := handCardNamed g0 ⟨0⟩ "Mox Tantalite"
  let cantCast := !(g0.apply ⟨0⟩ (.cast mt.id)).isOk
  let g1 := mustApply g0 ⟨0⟩ (.suspend mt.id)
  let suspended := (g1.zoneObjects .exile).any fun o =>
    o.name == "Mox Tantalite" && o.status.time == 3
  cantCast && suspended

end Mtg.Engine.SlzRulingTests
