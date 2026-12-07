import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Secret Lair Drop: The Zeta Set (SLZ) judge rulings (part 3)

Live `Game` checks for official Gatherer Oracle rulings on Red, Green, and Multicolor SLZ cards:
- `Anger` (`2412`), `Cathartic Reunion` (`2413`), `Disintegrate` (`2414–2415`),
  `Fireball` (`2416–2419`), `Glimpse the Impossible` (`2420–2421`), `Imperial Recruiter` (`2422`),
  `Kazuul, Tyrant of the Cliffs` (`2423–2428`), `Mana Echoes` (`2429–2431`),
  `Pyroblast` (`2432–2433`), `Pyrokinesis` (`2434–2436`), `Simian Spirit Guide` (`2437`),
  `Vandalblast` (`2438–2441`), `Wheel of Misfortune` (`2442`)
- `Chatterstorm` (`2443–2447`), `Giant Spider` (`2448`), `Invigorate` (`2449–2450`),
  `Life from the Loam` / `Dredge` (`2451–2456`), `Nature's Claim` (`2457`),
  `Ruxa, Patient Professor` (`2458–2461`), `Scythecat Cub` (`2462`),
  `Wild Growth` (`2463`), `Wild Nacatl` (`2464`)
- `Dueling Grounds` (`2465`), `Garth One-Eye` (`2466–2471`),
  `The Jolly Balloon Man` (`2472–2474`), `Obeka, Brute Chronologist` (`2475–2478`),
  `Raffine, Scheming Seer` (`2479–2480`)
-/

namespace Mtg.Engine.SlzRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def slzMain3 : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2412–2442 — Red SLZ cards (`Anger`, `Disintegrate`, `Fireball`, `Glimpse the Impossible`, `Pyroblast`, `Vandalblast`, `Wheel of Misfortune`) -/

#guard (slzRuling 2412).comment.contains "timestamp"
#guard (slzRuling 2413).comment.contains "additional cost"
#guard (slzRuling 2414).comment.contains "can't regenerate"
#guard (slzRuling 2415).comment.contains "do not go to the graveyard"
#guard (slzRuling 2416).comment.contains "total cost of {7}{R}"
#guard (slzRuling 2417).comment.contains "zero targets"
#guard (slzRuling 2418).comment.contains "as Fireball resolves"
#guard (slzRuling 2419).comment.contains "greater than X"
#guard (slzRuling 2420).comment.contains "normal timing rules"
#guard (slzRuling 2421).comment.contains "remain in exile"
#guard (slzRuling 2422).comment.contains "all zones"
#guard (slzRuling 2423).comment.contains "once for each creature that attacks"
#guard (slzRuling 2424).comment.contains "option to pay {3}"
#guard (slzRuling 2425).comment.contains "declare attackers step"
#guard (slzRuling 2426).comment.contains "put on the stack first"
#guard (slzRuling 2427).comment.contains "multiplayer game"
#guard (slzRuling 2428).comment.contains "defending player"
#guard (slzRuling 2429).comment.contains "isn't a mana ability"
#guard (slzRuling 2430).comment.contains "shares a creature type with itself"
#guard (slzRuling 2431).comment.contains "five {C}"
#guard (slzRuling 2432).comment.contains "mode can't be changed"
#guard (slzRuling 2433).comment.contains "only on resolution"
#guard (slzRuling 2434).comment.contains "at least 1 damage"
#guard (slzRuling 2435).comment.contains "divide the damage as you cast"
#guard (slzRuling 2436).comment.contains "additional cost"
#guard (slzRuling 2437).comment.contains "before you begin paying costs"
#guard (slzRuling 2438).comment.contains "won't have any targets"
#guard (slzRuling 2439).comment.contains "hexproof"
#guard (slzRuling 2440).comment.contains "mana value of the spell remains unchanged"
#guard (slzRuling 2441).comment.contains "without paying its mana cost"
#guard (slzRuling 2442).comment.contains "4, 7, 7, and 7"

/- Ruling 2412 (`Anger`):
Creatures you control have haste while Anger is in your graveyard and you control a Mountain. -/
#guard
  let gNoMtn := addToGraveyard (addPermanent slzMain3 grizzlyBears ⟨0⟩ ⟨0⟩) anger ⟨0⟩
  let gWithMtn := addPermanent gNoMtn mountain ⟨0⟩ ⟨0⟩
  let b0 := namedPermanent gNoMtn "Grizzly Bears"
  let b1 := namedPermanent gWithMtn "Grizzly Bears"
  !(gNoMtn.currentKeywords b0).any (· == Keyword.haste) &&
    (gWithMtn.currentKeywords b1).any (· == Keyword.haste)

/- Rulings 2414–2415 (`Disintegrate`):
Marks target creature as can't be regenerated and exiles it instead of dying this turn,
so death triggers do not fire. -/
#guard
  let g0 := addPermanent (addToHand (withRedMana slzMain3 ⟨0⟩ 4) disintegrate ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let dis := handCardNamed g0 ⟨0⟩ "Disintegrate"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dis.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.target (.permanent bear.id))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .pay) 20
  !onBattlefield g2 "Grizzly Bears" && !inGraveyard g2 ⟨1⟩ "Grizzly Bears" &&
    (g2.zoneObjects .exile).any (·.name == "Grizzly Bears")

/- Rulings 2416–2419 (`Fireball`):
- X=5 with 3 targets costs {5}{R} + {2} = {7}{R} total, has MV 6, deals floor(5/3) = 1 to each!
- Casting with 0 targets is legal and deals no damage. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent
    (addToHand (withRedMana slzMain3 ⟨0⟩ 8) fireball ⟨0⟩)
    hillGiant ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let fb := handCardNamed g0 ⟨0⟩ "Fireball"
  let hg := namedPermanent g0 "Hill Giant"
  let cw := namedPermanent g0 "Craw Wurm"
  let gb := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast fb.id)) ⟨0⟩ (.chooseX 5)
  let g2 := mustApply g1 ⟨0⟩ (.targets #[.permanent hg.id, .permanent cw.id, .permanent gb.id])
  let totalCost := g2.proposedSpell.get!.cost
  let costIs7R := totalCost.genericCount == 7 && totalCost.manaValue == 8
  let stackSpell := g2.findObject? (g2.proposedSpell.get!.spellId) |>.get!
  let mvIs6 := g2.objectManaValue stackSpell == 6
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 20
  let dealt1Each :=
    (namedPermanent g3 "Hill Giant").status.damage == 1 &&
    (namedPermanent g3 "Craw Wurm").status.damage == 1 &&
    (namedPermanent g3 "Grizzly Bears").status.damage == 1
  -- Zero targets legal (decline when choosing optional/any-number targets)
  let gZero0 := addToHand (withRedMana slzMain3 ⟨0⟩ 3) fireball ⟨0⟩
  let fb0 := handCardNamed gZero0 ⟨0⟩ "Fireball"
  let gZero1 := mustApply (mustApply (mustApply gZero0 ⟨0⟩ (.cast fb0.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .decline
  let gZero2 := Idle.settle (mustApply gZero1 ⟨0⟩ .pay) 20
  costIs7R && mvIs6 && dealt1Each && (gZero2.player ⟨1⟩).life == 20

/- Rulings 2420–2421 (`Glimpse the Impossible`):
Exiles top 3 cards; playing one leaves only the remaining 2 in exile so at the next end
step only 2 cards go to graveyard and only 2 Eldrazi Spawn tokens are created! -/
#guard
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop
    (addToHand (withRedMana slzMain3 ⟨0⟩ 4) glimpseTheImpossible ⟨0⟩)
    mountain ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let gti := handCardNamed g0 ⟨0⟩ "Glimpse the Impossible"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gti.id)) ⟨0⟩ .pay) 20
  let exiled3 := (g1.zoneObjects .exile).size == 3
  -- Play the exiled Mountain during main phase
  let exMtn := (g1.zoneObjects .exile).find? (·.name == "Mountain") |>.get!
  let g2 := mustApply g1 ⟨0⟩ (.playLand exMtn.id)
  -- Advance through end step -> delayed trigger puts the 2 remaining exiled cards into GY and makes 2 Spawns!
  let g3 := Idle.settle (skipTo g2 .end 40) 40
  let spawns := (g3.permanentsOf ⟨0⟩).filter fun o =>
    g3.hasSubtype o .eldrazi && g3.hasSubtype o (CardSubtype.ofName "Spawn")
  exiled3 && onBattlefield g3 "Mountain" && spawns.size == 2 &&
    inGraveyard g3 ⟨0⟩ "Grizzly Bears" && inGraveyard g3 ⟨0⟩ "Hill Giant"

/- Rulings 2438–2441 (`Vandalblast` Overload):
Paying overload {4}{R} replaces "target" with "each", requires no targets, destroys an
opponent's hexproof artifact, and preserves Vandalblast's mana value (1). -/
#guard
  let hexArt := fromOracle ["Hex Idol", "{2}", "Artifact", "Hexproof"]
  let g0 := addPermanent (addPermanent (addToHand (withRedMana slzMain3 ⟨0⟩ 5)
    vandalblast ⟨0⟩) hexArt ⟨1⟩ ⟨1⟩) solRing ⟨0⟩ ⟨0⟩
  let vb := handCardNamed g0 ⟨0⟩ "Vandalblast"
  let g1 := mustApply g0 ⟨0⟩ (.cast vb.id)
  -- Choose Overload alternative cost ({4}{R}); no target prompt opens!
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let stackSpell := g2.findObject? (g2.proposedSpell.get!.spellId) |>.get!
  let mvStill1 := g2.objectManaValue stackSpell == 1
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 20
  mvStill1 && !onBattlefield g3 "Hex Idol" && onBattlefield g3 "Sol Ring"

/- Ruling 2442 (`Wheel of Misfortune`):
All players secretly choose a number; highest bidder(s) take that much damage;
every player who did NOT choose the lowest number wheels (discards hand, draws 7).
If all players choose the same number, all take damage and nobody wheels! -/
#guard
  let g0 := emptyHand slzMain3 ⟨1⟩
  let g0 := addToHand (addToHand (addToHand (withRedMana g0 ⟨0⟩ 3)
    wheelOfMisfortune ⟨0⟩) mountain ⟨0⟩) forest ⟨1⟩
  let wm := handCardNamed g0 ⟨0⟩ "Wheel of Misfortune"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast wm.id)) ⟨0⟩ .pay)
  -- P0 bids 5, P1 bids 2 -> P0 takes 5 damage and wheels (draws 7); P1 chose lowest (2) so keeps hand!
  let g2 := mustApply g1 ⟨0⟩ (.chooseX 5)
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.chooseX 2)) 40
  let diffBidOk := (g3.player ⟨0⟩).life == 15 && (g3.player ⟨1⟩).life == 20 &&
    handSize g3 ⟨0⟩ == 7 && handSize g3 ⟨1⟩ == 1
  -- Equal bids (4 and 4): both take 4 damage and NEITHER wheels!
  let gEq2 := mustApply g1 ⟨0⟩ (.chooseX 4)
  let gEq3 := Idle.settle (mustApply gEq2 ⟨1⟩ (.chooseX 4)) 40
  let tieBidOk := (gEq3.player ⟨0⟩).life == 16 && (gEq3.player ⟨1⟩).life == 16 &&
    handSize gEq3 ⟨0⟩ == 1 && handSize gEq3 ⟨1⟩ == 1
  diffBidOk && tieBidOk

/-! ## 2443–2464 — Green SLZ cards (`Chatterstorm`, `Invigorate`, `Dredge`, `Ruxa`, `Wild Growth`, `Wild Nacatl`) -/

#guard (slzRuling 2443).comment.contains "aren't cast"
#guard (slzRuling 2444).comment.contains "countered"
#guard (slzRuling 2445).comment.contains "individually"
#guard (slzRuling 2446).comment.contains "countered by anything that can counter a triggered ability"
#guard (slzRuling 2447).comment.contains "new targets"
#guard (slzRuling 2448).comment.contains "Reach"
#guard (slzRuling 2449).comment.contains "alternative cost of Invigorate"
#guard (slzRuling 2450).comment.contains "can't gain life"
#guard (slzRuling 2451).comment.contains "any card draw"
#guard (slzRuling 2452).comment.contains "not drawing a card"
#guard (slzRuling 2453).comment.contains "multiple dredge abilities"
#guard (slzRuling 2454).comment.contains "enough cards in your library"
#guard (slzRuling 2455).comment.contains "can't take any actions"
#guard (slzRuling 2456).comment.contains "one at a time"
#guard (slzRuling 2457).comment.contains "indestructible"
#guard (slzRuling 2458).comment.contains "no rules text at all"
#guard (slzRuling 2459).comment.contains "give any creatures an ability"
#guard (slzRuling 2460).comment.contains "Auras and Equipment"
#guard (slzRuling 2461).comment.contains "split damage assignment"
#guard (slzRuling 2462).comment.contains "equal to the number it already has"
#guard (slzRuling 2463).comment.contains "not an ability of the land"
#guard (slzRuling 2464).comment.contains "subtypes Mountain and Plains"

/- Rulings 2443–2447 (`Chatterstorm` Storm):
Casting 1 spell beforehand makes Chatterstorm's storm trigger create 1 copy -> 2 total Squirrels. -/
#guard
  let g0 := addToHand (addToHand (withRedMana (withGreenMana slzMain3 ⟨0⟩ 3) ⟨0⟩ 1)
    shock ⟨0⟩) chatterstorm ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let cs := handCardNamed g1 ⟨0⟩ "Chatterstorm"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast cs.id)) ⟨0⟩ .pay) 30
  let squirrels := (g2.permanentsOf ⟨0⟩).filter fun o => g2.hasSubtype o .squirrel && o.printed.isToken
  squirrels.size == 2

/- Rulings 2449–2450 (`Invigorate`):
With a Forest in play and 0 mana, you can pay the alternative cost (opponent gains 3 life);
if the opponent can't gain life, the alternative cost cannot be chosen! -/
#guard
  let g0 := addPermanent (addPermanent (addToHand slzMain3 invigorate ⟨0⟩)
    forest ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let inv := handCardNamed g0 ⟨0⟩ "Invigorate"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast inv.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent bear.id))
  let g2 := Idle.settle g1 20
  let bear2 := namedPermanent g2 "Grizzly Bears"
  let altOk := (g2.player ⟨1⟩).life == 23 && g2.power bear2 == 6 && g2.toughness bear2 == 6
  -- When opponent can't gain life, Invigorate cannot choose its alternative cost (goes straight
  -- to normal {2}{G} cast targeting, and reverses back to hand on .pay with 0 mana)!
  let noLifeGain := fromOracle ["No Life Gain Test", "{1}", "Enchantment", "Players can't gain life."]
  let gNoGain := addPermanent g0 noLifeGain ⟨1⟩ ⟨1⟩
  let inv2 := handCardNamed gNoGain ⟨0⟩ "Invigorate"
  let bearNoGain := namedPermanent gNoGain "Grizzly Bears"
  let gNoCast := mustApply gNoGain ⟨0⟩ (.cast inv2.id)
  let noAltOffered := !(gNoCast.apply ⟨0⟩ (.announceAlternativeCast true)).isOk
  let gNoTgt := mustApply gNoCast ⟨0⟩ (.target (.permanent bearNoGain.id))
  let gNoPay := Idle.settle (mustApply gNoTgt ⟨0⟩ .pay) 10
  let reversedToHand := (gNoPay.handObjects ⟨0⟩).any (·.name == "Invigorate") && (gNoPay.player ⟨1⟩).life == 20
  altOk && noAltOffered && reversedToHand

/- Rulings 2451–2456 (`Life from the Loam` Dredge):
Dredging replaces a draw by milling N cards and returning the dredge card to hand;
cannot dredge when library has fewer than N cards. -/
#guard
  let g0 := addToGraveyard slzMain3 lifeFromTheLoam ⟨0⟩
  let libBefore := (g0.player ⟨0⟩).library.size
  let lftl := namedGraveyardCard g0 ⟨0⟩ "Life from the Loam"
  let g1 := g0.draw ⟨0⟩ 1
  -- Pending chooseReplacement offers dredgeDraw for Life from the Loam and declineDredgeDraw
  let dredgeId : ReplacementId := { kind := .dredgeDraw lftl.id 3, object := some lftl.id }
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseReplacement dredgeId)) 20
  let dredgeOk := (g2.handObjects ⟨0⟩).any (·.name == "Life from the Loam") &&
    (g2.player ⟨0⟩).library.size == libBefore - 3 &&
    (g2.player ⟨0⟩).graveyard.size == 3
  -- With only 2 cards in library, Dredge 3 is NOT offered and normal draw occurs!
  let gSmall := addToLibraryTop (addToLibraryTop (emptyLibrary g0 ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let gSmall1 := gSmall.draw ⟨0⟩ 1
  let tooSmallOk := gSmall1.pending == .none && (gSmall1.player ⟨0⟩).library.size == 1 &&
    inGraveyard gSmall1 ⟨0⟩ "Life from the Loam"
  dredgeOk && tooSmallOk

/- Rulings 2458–2461 (`Ruxa, Patient Professor`):
Vanilla creatures (Grizzly Bears) get +1/+1 while creatures with abilities (Llanowar Elves)
do not; blocked vanilla creature may assign its full combat damage to defending player. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent slzMain3
    ruxaPatientProfessor ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let elf := namedPermanent g0 "Llanowar Elves"
  let giant := namedPermanent g0 "Hill Giant"
  let buffOk := g0.power bear == 3 && g0.toughness bear == 3 &&
    g0.power elf == 1 && g0.toughness elf == 1
  let gAtk := mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bear.id] (some ⟨1⟩))
  let gBlk := mustApply (skipToPending gAtk .declareBlockers 40) ⟨1⟩ (.declareBlockers #[(giant.id, bear.id)])
  let gDmg := skipToPending gBlk (.assignCombatDamage ⟨0⟩ true) 40
  -- Ruxa lets blocked vanilla Grizzly Bears assign all 3 damage to defending player!
  let gDone := skipTo (mustApply gDmg ⟨0⟩ (.assignCombatDamage #[{ source := bear.id, toPlayer := 3 }])) .postcombatMain 40
  buffOk && (gDone.player ⟨1⟩).life == 17

/- Ruling 2463 (`Wild Growth`):
Triggered mana ability adds {G} to the enchanted land's controller (even if enchanted
opponent's land) without using the stack. -/
#guard
  let g0 := addPermanent slzMain3 island ⟨1⟩ ⟨1⟩
  let isl := namedPermanent g0 "Island"
  let g1 := addAttachedAura g0 wildGrowth isl ⟨0⟩ ⟨0⟩
  let isl1 := namedPermanent g1 "Island"
  let g2 := mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ (.tapForMana isl1.id (.colored .blue))
  (g2.player ⟨1⟩).manaPool.get (.colored .blue) == 1 &&
    (g2.player ⟨1⟩).manaPool.get (.colored .green) == 1 &&
    (g2.player ⟨0⟩).manaPool.get (.colored .green) == 0 &&
    g2.stack.isEmpty

/-! ## 2465–2480 — Multicolor SLZ cards (`Dueling Grounds`, `Garth One-Eye`, `Obeka`, `Raffine`) -/

#guard (slzRuling 2465).comment.contains "all players"
#guard (slzRuling 2466).comment.contains "Gatherer"
#guard (slzRuling 2467).comment.contains "become tokens"
#guard (slzRuling 2468).comment.contains "choose that card name again"
#guard (slzRuling 2469).comment.contains "keeps track of card names chosen for itself"
#guard (slzRuling 2470).comment.contains "pay the costs"
#guard (slzRuling 2471).comment.contains "won't do anything"
#guard (slzRuling 2472).comment.contains "printed on the original creature"
#guard (slzRuling 2473).comment.contains "token"
#guard (slzRuling 2474).comment.contains "copying something else"
#guard (slzRuling 2475).comment.contains "exiled"
#guard (slzRuling 2476).comment.contains "cleanup step"
#guard (slzRuling 2477).comment.contains "next turn at the beginning of the end step"
#guard (slzRuling 2478).comment.contains "won't trigger again next turn"
#guard (slzRuling 2479).comment.contains "Connive X"
#guard (slzRuling 2480).comment.contains "Leader, Super-Genius"

/- Ruling 2465 (`Dueling Grounds`):
No more than one creature can attack each combat and no more than one can block. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent slzMain3
    duelingGrounds ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let b := namedPermanent g0 "Grizzly Bears"
  let hg := namedPermanent g0 "Hill Giant"
  let gAtk := skipToPending g0 .declareAttackers 40
  !(gAtk.apply ⟨0⟩ (.declareAttackers #[b.id, hg.id] (some ⟨1⟩))).isOk &&
    (gAtk.apply ⟨0⟩ (.declareAttackers #[b.id] (some ⟨1⟩))).isOk

/- Rulings 2467–2470 (`Garth One-Eye`):
Choosing Black Lotus creates a copy and casts it as a permanent spell copy that becomes a
Black Lotus token on the battlefield; Black Lotus cannot be chosen a second time by the same Garth! -/
#guard
  let g0 := addPermanent slzMain3 garthOneEye ⟨0⟩ ⟨0⟩
  let garth := namedPermanent g0 "Garth One-Eye"
  let g1 := passBoth (mustApply g0 ⟨0⟩ (.activate garth.id 0))
  -- Choose Black Lotus (index 5 in NamedCopyCard.all)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 5)
  -- Cast the Black Lotus copy for {0}
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 30
  let lotusOk := (g3.permanentsOf ⟨0⟩).any (fun o => o.name == "Black Lotus" && o.printed.isToken)
  -- Untap Garth and activate again: Black Lotus is no longer offered (only 5 options remain)!
  let g3u := g3.record (GameEvent.untapped g3.turnNumber (g3.snapshot (g3.object! garth.id)) (cause := .turnBased .untapAll))
  let g4 := passBoth (mustApply g3u ⟨0⟩ (.activate garth.id 0))
  let noLotusAgain :=
    match g4.pending with
    | .resolutionChoice _ (.chooseOption (.chooseNamedCopyCard _ opts)) =>
      opts.size == 5 && !opts.contains .blackLotus
    | _ => false
  lotusOk && noLotusAgain

/- Rulings 2475–2476 (`Obeka, Brute Chronologist`):
Ending the turn exiles all spells and abilities from the stack (even uncounterable spells
like Hullbreaker Horror) and skips straight to cleanup, advancing to opponent's turn! -/
#guard
  let g0 := addPermanent (addToHand (withBlueMana slzMain3 ⟨0⟩ 7) hullbreakerHorror ⟨0⟩)
    obekaBruteChronologist ⟨0⟩ ⟨0⟩
  let hh := handCardNamed g0 ⟨0⟩ "Hullbreaker Horror"
  let obeka := namedPermanent g0 "Obeka, Brute Chronologist"
  let turn0 := g0.turnNumber
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast hh.id)) ⟨0⟩ .pay
  -- With uncounterable Hullbreaker Horror on stack, activate Obeka and accept ending the turn!
  let g2 := passBoth (mustApply g1 ⟨0⟩ (.activate obeka.id 0))
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
  (g3.zoneObjects .exile).any (·.name == "Hullbreaker Horror") &&
    !onBattlefield g3 "Hullbreaker Horror" &&
    g3.turnNumber == turn0 + 1 && g3.activePlayer == ⟨1⟩

/- CR 725.1b–d (`Obeka, Brute Chronologist`):
Ending the turn checks state-based actions (725.1c) BEFORE removing creatures from combat
and expiring "until end of combat" effects (725.1d). An attacking 2/2 with 2 marked damage
kept at 2/3 by either an attacking-only static bonus or an "until end of combat" boost
survives 725.1c and has its damage cleared during the skipped-to cleanup step! -/
#guard
  -- Case 1: static "+0/+1" while attacking
  let atkBuff := fromOracle ["Attacking Shield", "{1}", "Enchantment",
    "Attacking creatures you control get +0/+1."]
  let g0 := addPermanent (addPermanent (addPermanent (addToHand slzMain3 shock ⟨1⟩)
    obekaBruteChronologist ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) atkBuff ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let obeka := namedPermanent g0 "Obeka, Brute Chronologist"
  let gAtk := withRedMana
    (mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bear.id] (some ⟨1⟩))) ⟨1⟩ 1
  -- Pass priority to opponent, opponent Shocks attacking 2/3 Bears for 2 damage, Shock resolves!
  let gP1 := mustApply gAtk ⟨0⟩ .pass
  let sh := handCardNamed gP1 ⟨1⟩ "Shock"
  let gShocked := passBoth (mustApply (proposeTargeted gP1 ⟨1⟩ sh.id (.permanent bear.id)) ⟨1⟩ .pay)
  let bearsAttackingAndDamaged :=
    gShocked.toughness (namedPermanent gShocked "Grizzly Bears") == 3 &&
    (namedPermanent gShocked "Grizzly Bears").status.damage == 2
  -- P0 activates Obeka and ends the turn during declare attackers
  let gEnd1 := Idle.settle (mustApply (passBoth (mustApply gShocked ⟨0⟩ (.activate obeka.id 0))) ⟨0⟩ .accept) 40
  let case1Survived := onBattlefield gEnd1 "Grizzly Bears" && gEnd1.activePlayer == ⟨1⟩
  -- Case 2: "until end of combat" +0/+1 boost
  let combatGuard := fromOracle ["Combat Guard", "{W}", "Instant",
    "Target creature gets +0/+1 until end of combat."]
  let g20 := addPermanent (addPermanent
    (addToHand (addToHand slzMain3 combatGuard ⟨0⟩) shock ⟨1⟩)
    obekaBruteChronologist ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bear2 := namedPermanent g20 "Grizzly Bears"
  let obeka2 := namedPermanent g20 "Obeka, Brute Chronologist"
  let g2Atk := withRedMana (withWhiteMana
    (mustApply (skipToPending g20 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bear2.id] (some ⟨1⟩)))
    ⟨0⟩ 1) ⟨1⟩ 1
  let cg := handCardNamed g2Atk ⟨0⟩ "Combat Guard"
  let g2Buffed := passBoth (mustApply (proposeTargeted g2Atk ⟨0⟩ cg.id (.permanent bear2.id)) ⟨0⟩ .pay)
  let g2P1 := mustApply g2Buffed ⟨0⟩ .pass
  let sh2 := handCardNamed g2P1 ⟨1⟩ "Shock"
  let g2Shocked := passBoth (mustApply (proposeTargeted g2P1 ⟨1⟩ sh2.id (.permanent bear2.id)) ⟨1⟩ .pay)
  let gEnd2 := Idle.settle (mustApply (passBoth (mustApply g2Shocked ⟨0⟩ (.activate obeka2.id 0))) ⟨0⟩ .accept) 40
  let case2Survived := onBattlefield gEnd2 "Grizzly Bears" && gEnd2.activePlayer == ⟨1⟩
  bearsAttackingAndDamaged && case1Survived && case2Survived

/- Ruling 2479 (`Raffine, Scheming Seer` — Connive X):
Attacking with 2 creatures triggers Raffine: target attacking creature connives 2
(draw 2, discard 2, +1/+1 counter for each nonland card discarded). -/
#guard
  let g0 := addToLibraryTop (addToLibraryTop (addPermanent (addPermanent slzMain3
    raffineSchemingSeer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) shock ⟨0⟩) mountain ⟨0⟩
  let raf := namedPermanent g0 "Raffine, Scheming Seer"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gAtk := mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[raf.id, bear.id] (some ⟨1⟩))
  -- Target Grizzly Bears with Raffine's trigger (X = 2 attacking creatures)
  let g1 := passBoth (mustApply gAtk ⟨0⟩ (.target (.permanent bear.id)))
  -- Discard the 2 drawn cards (Mountain + Shock -> 1 nonland -> 1 +1/+1 counter!)
  let c1 := (g1.handObjects ⟨0⟩)[0]!
  let g2 := mustApply g1 ⟨0⟩ (.discard c1.id)
  let c2 := (g2.handObjects ⟨0⟩)[0]!
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.discard c2.id)) 20
  let bear3 := namedPermanent g3 "Grizzly Bears"
  bear3.status.plusOnePlusOne == 1 && g3.power bear3 == 3

end Mtg.Engine.SlzRulingTests
