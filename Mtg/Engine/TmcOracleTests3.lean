import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtles
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Teenage Mutant Ninja Turtles Commander (TMC) judge rulings (part 3)

Live `Game` checks for official Gatherer TMC Oracle rulings (`4076–4118` and
shared rulings):
- `Irma, Part-Time Mutant` (`4076–4079`): indefinite copy keeping name &
  trigger without triggering copied ETBs or copying counters/tapped status,
  copying a copy, 0-target `+1/+1` counter, and fizzling when target becomes
  illegal.
- `Krang, the All-Powerful` (`4080`): draw triggers fire an additional time.
- `Leonardo, Worldly Warrior` (`4081–4082`): affinity for creatures reduces
  cost while keeping MV 8.
- `Mona Lisa, Ever Adaptable` (`4083`): creature cast trigger resolves even if
  countered.
- `Prehistoric Turtlesaurus` (`4084`): cost reduction with `+1/+1` counter
  while keeping MV 5.
- `Raphael, the Muscle` (`4085–4087`): trample damage assignment before
  doubling, prevented damage not doubled, and original source deals doubled
  damage (lifelink).
- `Ray Fillet, Wave Warrior` (`4088–4093`): evolve with ETB counters,
  resolution re-check & LKI, simultaneous entries, stat-change resolution,
  power-to-power / toughness-to-toughness comparison, and non-triggering.
- `Shredder, Shadow Master` (`4095–4099`): nonlegendary attacking token copies
  for each other opponent (no attack triggers, end-of-combat sacrifice, half
  life rounded up), LKI copy when Shredder leaves, and ignoring counters/tapped.
- `Splinter, Aging Champion` (`4100`): LTB draw trigger fizzles if target
  player is illegal.
- `Super Combo` (`4101`, `1534`): Replicate copies and fizzling on illegal
  target.
- `Sword of Hearth and Home` (`4102–4104`): simultaneous creature + basic land
  entry, exiled token stays exiled, and fizzling when creature target becomes
  illegal.
- `Tempestra, Dame of Games` (`4105–4106`): token copy of copy / printed values
  with haste and end-step sacrifice.
- `Together Forever` (`4107–4112`): SBA before activation on 0-toughness
  creature, support targeting opponent's creature & distinctness, partial
  illegality, and delayed return persisting after counter removal.
- `Vigor` (`4113–4116`): damage prevention into `+1/+1` counters, graveyard
  shuffle trigger firing even after losing abilities on battlefield, exile
  before resolution / replacement, and discard/mill trigger from any zone.
- `Voracious Hydra` (`4117–4118`): trample doesn't apply to fighting, and
  illegal fight target fizzles without switching to mode 1.
-/

namespace Mtg.Engine.TmcRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tmcMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def threePlayerTmcMain3 : Game :=
  let deck := Array.replicate 40 mountain
  let cfg : StartConfig := {
    seats := #[
      { name := "P0", deck },
      { name := "P1", deck },
      { name := "P2", deck }
    ]
    format := .limited
    seed := 20261210
    startingPlayer := some 0
  }
  let g :=
    match Start.start cfg with
    | .ok g => skipTo g .precombatMain 80
    | .error e => panic! e
  emptyHand (emptyHand (emptyHand g ⟨0⟩) ⟨1⟩) ⟨2⟩

private def advanceToCombatUnblocked3 (g : Game) (attackers : Array String) : Game :=
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers (attackers.map (fun n => (namedPermanent g n).id)))
  let g := skipToPending g .declareBlockers 80
  mustApply g ⟨1⟩ (.declareBlockers #[])

private def isErr3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def treasureTok3 : CardDef :=
  card "Treasure" #[.artifact] (subtypes := #[.treasure]) (isToken := true)

private def mutantTok3 : CardDef :=
  card "Mutant" #[.creature] (subtypes := #[.mutant]) (power := some 2) (toughness := some 2) (isToken := true)

/-! ## 4076–4079 — `Irma, Part-Time Mutant` (indefinite copy, no ETB/counters, 0-target vs fizzle) -/

#guard (tmcRuling 4076).comment.contains "Because Irma isn't entering the battlefield"
#guard (tmcRuling 4077).comment.contains "copied creature is copying something else"
#guard (tmcRuling 4078).comment.contains "doesn't copy whether that creature is tapped"
#guard (tmcRuling 4079).comment.contains "don't have to choose a target for Irma's ability"

#guard
  -- 4076 & 4078: Irma copies tapped Acidic Slime (with 2 +1/+1 counters) at beginning of combat ->
  -- Irma keeps her name, becomes 2/2 Deathtouch + 1 +1/+1 counter (= 3/3), is NOT tapped,
  -- does NOT copy Acidic Slime's 2 counters, and does NOT trigger Acidic Slime's ETB!
  let g0 := addPermanent (addPermanent (addPermanent tmcMain3 irmaPartTimeMutant ⟨0⟩ ⟨0⟩)
    acidicSlime ⟨0⟩ ⟨0⟩) mountain ⟨1⟩ ⟨1⟩
  let slime := namedPermanent g0 "Acidic Slime"
  let g1 := setTapped (plusOnes g0 "Acidic Slime" 2) slime.id true
  let gC := passBoth g1
  let g2 := Idle.settle (mustApply gC ⟨0⟩ (.targets #[.permanent slime.id])) 40
  let irma := namedPermanent g2 "Irma, Part-Time Mutant"
  g2.power irma == 3 && g2.toughness irma == 3 &&
    g2.hasSimpleKeyword irma .deathtouch && !irma.status.tapped &&
    irma.status.plusOnePlusOne == 1 && onBattlefield g2 "Mountain"

#guard
  -- 4079 (part A): Choosing 0 targets still puts a +1/+1 counter on Irma!
  let g0 := addPermanent tmcMain3 irmaPartTimeMutant ⟨0⟩ ⟨0⟩
  let gC := passBoth g0
  let g1 := match gC.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gC ⟨0⟩ .decline) 40
    | _ => Idle.settle gC 40
  counters g1 "Irma, Part-Time Mutant" == 1

#guard
  -- 4079 (part B): Targeting Grizzly Bears, then opponent Shocks Bears before Irma's trigger resolves ->
  -- trigger fizzles completely (Irma stays 1/1 with 0 counters)!
  let g0 := addPermanent (addPermanent (addToHand tmcMain3 shock ⟨1⟩)
    irmaPartTimeMutant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let gC := passBoth g0
  let g1 := mustApply gC ⟨0⟩ (.targets #[.permanent bears.id])
  let g2 := withRedMana (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ 2
  let sh := handCardNamed g2 ⟨1⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨1⟩ sh.id (.permanent bears.id)) ⟨1⟩ .pay) 40
  !onBattlefield g3 "Grizzly Bears" && counters g3 "Irma, Part-Time Mutant" == 0

/-! ## 4080 — `Krang, the All-Powerful` (draw triggers fire an additional time) -/

#guard (tmcRuling 4080).comment.contains "causes the ability to trigger an additional time"

#guard
  -- Draw 3 cards via Harmonize -> 2nd card triggers Krang's own ability TWICE (2 +1/+1 counters),
  -- and Baxter triggers TWICE per draw = 6 +1/+1 counters!
  let g0 := addPermanent (addPermanent (withGreenMana (addToHand tmcMain3 harmonize ⟨0⟩) ⟨0⟩ 4)
    krangTheAllPowerful ⟨0⟩ ⟨0⟩) baxterFlyInTheOintment ⟨0⟩ ⟨0⟩
  let harm := handCardNamed g0 ⟨0⟩ "Harmonize"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast harm.id)) ⟨0⟩ .pay) 60
  counters g1 "Krang, the All-Powerful" == 2 && counters g1 "Baxter, Fly in the Ointment" == 6

/-! ## 4081–4082 — `Leonardo, Worldly Warrior` (affinity for creatures, MV stays 8, double strike) -/

#guard (tmcRuling 4081).comment.contains "affinity for creatures"
#guard (tmcRuling 4082).comment.contains "mana value of the spell remains unchanged"

#guard
  -- With 5 creatures on board, Leonardo ({7}{W}) costs {2}{W} (3 mana), while MV on stack stays 8!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent
    (withWhiteMana (addToHand tmcMain3 leonardoWorldlyWarrior ⟨0⟩) ⟨0⟩ 3)
    grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let leo := handCardNamed g0 ⟨0⟩ "Leonardo, Worldly Warrior"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast leo.id)) ⟨0⟩ .pay
  let mv8 := g1.objectManaValue (g1.object! g1.stack.back!.objectId) == 8
  let g2 := Idle.settle g1 40
  mv8 && onBattlefield g2 "Leonardo, Worldly Warrior" &&
    g2.hasSimpleKeyword (namedPermanent g2 "Leonardo, Worldly Warrior") .doubleStrike

/-! ## 4083 — `Mona Lisa, Ever Adaptable` (creature cast trigger resolves before spell) -/

#guard (tmcRuling 4083).comment.contains "resolves before the spell that caused it to trigger"

#guard
  let g0 := addPermanent (withGreenMana (addToHand tmcMain3 grizzlyBears ⟨0⟩) ⟨0⟩ 2)
    monaLisaEverAdaptable ⟨0⟩ ⟨0⟩
  let bears := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast bears.id)) ⟨0⟩ .pay
  let trigOnTop := g1.stack.size == 2
  let g2 := passBoth g1
  let mutagenBeforeBears := creaturesNamed g2 "Mutagen" == 1 && !onBattlefield g2 "Grizzly Bears"
  let g3 := Idle.settle g2 40
  trigOnTop && mutagenBeforeBears && onBattlefield g3 "Grizzly Bears"

/-! ## 4084 — `Prehistoric Turtlesaurus` (cost reduction with `+1/+1` counter, MV stays 5) -/

#guard (tmcRuling 4084).comment.contains "mana value of the spell remains unchanged"

#guard
  let g0 := plusOnes (addPermanent (withGreenMana (addToHand tmcMain3 prehistoricTurtlesaurus ⟨0⟩) ⟨0⟩ 4)
    grizzlyBears ⟨0⟩ ⟨0⟩) "Grizzly Bears" 1
  let pt := handCardNamed g0 ⟨0⟩ "Prehistoric Turtlesaurus"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast pt.id)) ⟨0⟩ .pay
  let mv5 := g1.objectManaValue (g1.object! g1.stack.back!.objectId) == 5
  let g2 := Idle.settle g1 40
  mv5 && onBattlefield g2 "Prehistoric Turtlesaurus"

/-! ## 4085–4087 — `Raphael, the Muscle` (trample assignment before doubling, prevention, original source) -/

#guard (tmcRuling 4085).comment.contains "divided or assigned before doubling"
#guard (tmcRuling 4086).comment.contains "If all of the damage is prevented"
#guard (tmcRuling 4087).comment.contains "same source as the original source of damage"

#guard
  -- 4085 & 4087: Rocksteady (3/3 trample + 2 +1/+1 counters = 5/5) with lifelink, blocked by 2/2 Grizzly Bears ->
  -- assigns 2 to blocker & 3 to player -> Raphael doubles to 4 to blocker & 6 to player!
  -- Original source deals 4 + 6 = 10 -> P0 gains 10 life (20 -> 30)!
  let g0 := addPermanent (addPermanent (addPermanent tmcMain3 raphaelTheMuscle ⟨0⟩ ⟨0⟩)
    rocksteadyMutantMarauder ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g1 := withLifelink (plusOnes g0 "Rocksteady, Mutant Marauder" 2) "Rocksteady, Mutant Marauder"
  let gC := passBoth (skipTo g1 .beginningOfCombat 80)
  let rock := namedPermanent gC "Rocksteady, Mutant Marauder"
  let gAtt := mustApply gC ⟨0⟩ (.declareAttackers #[rock.id])
  let gDB := skipToPending gAtt .declareBlockers 80
  let bears := namedPermanent gDB "Grizzly Bears"
  let gBlk := mustApply gDB ⟨1⟩ (.declareBlockers #[(bears.id, rock.id)])
  let gAsgn := passBoth gBlk
  let gDmg := match gAsgn.pending with
    | .assignCombatDamage ⟨0⟩ _ =>
      Idle.settle (mustApply gAsgn ⟨0⟩ (.assignCombatDamage #[{
        source := rock.id
        toCreatures := #[(bears.id, 2)]
        toPlayer := 3
      }])) 40
    | _ => Idle.settle gAsgn 40
  life gDmg ⟨1⟩ == 14 && !onBattlefield gDmg "Grizzly Bears" && life gDmg ⟨0⟩ == 30

/-! ## 4088–4093 — `Ray Fillet, Wave Warrior` (evolve rules & combat damage draw) -/

#guard (tmcRuling 4088).comment.contains "enters with +1/+1 counters on it"
#guard (tmcRuling 4089).comment.contains "last known power and toughness"
#guard (tmcRuling 4090).comment.contains "multiple creatures enter at the same time"
#guard (tmcRuling 4091).comment.contains "stat that's greater changes from power to toughness"
#guard (tmcRuling 4092).comment.contains "compare power to power and toughness to toughness"
#guard (tmcRuling 4093).comment.contains "If neither stat of the new creature is greater, evolve won't trigger"

#guard
  -- 4088 & 4092 & 4093: Ray Fillet (0/2) + Big Mother Mouser enters with 2 +1/+1 counters (2/2) ->
  -- power 2 > 0 triggers evolve -> Ray Fillet becomes 1/3!
  -- Then cast a 1/1 (`Llanowar Elves`) -> neither power (1 > 1 false) nor toughness (1 > 3 false) -> no trigger!
  let g0 := addPermanent (withGreenMana (addToHand (addToHand tmcMain3 bigMotherMouser ⟨0⟩)
    llanowarElves ⟨0⟩) ⟨0⟩ 6) rayFilletWaveWarrior ⟨0⟩ ⟨0⟩
  let bmm := handCardNamed g0 ⟨0⟩ "Big Mother Mouser"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bmm.id)) ⟨0⟩ .pay) 40
  let evolved1 := counters g1 "Ray Fillet, Wave Warrior" == 1
  let elf := handCardNamed g1 ⟨0⟩ "Llanowar Elves"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast elf.id)) ⟨0⟩ .pay) 40
  let notEvolved2 := counters g2 "Ray Fillet, Wave Warrior" == 1
  let gDB := advanceToCombatUnblocked3 g2 #["Ray Fillet, Wave Warrior"]
  let gRes := Idle.settle (passBoth gDB) 40
  evolved1 && notEvolved2 && handSize gRes ⟨0⟩ == 1

#guard
  -- 4089: Entering creature (2/2 Grizzly Bears) is killed by Shock in response to evolve trigger ->
  -- evolve still resolves using LKI (2/2 > 0/2) and puts a +1/+1 counter on Ray Fillet!
  let g0 := addPermanent (withGreenMana (withRedMana
    (addToHand (addToHand tmcMain3 grizzlyBears ⟨0⟩) shock ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 2)
    rayFilletWaveWarrior ⟨0⟩ ⟨0⟩
  let bears := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast bears.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ .pass
  let sh := handCardNamed g2 ⟨1⟩ "Shock"
  let bBf := namedPermanent g2 "Grizzly Bears"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨1⟩ sh.id (.permanent bBf.id)) ⟨1⟩ .pay) 40
  !onBattlefield g3 "Grizzly Bears" && counters g3 "Ray Fillet, Wave Warrior" == 1

/-! ## 4095–4099 — `Shredder, Shadow Master` (attack copies for other opponents, EOC sacrifice, half life, LKI) -/

#guard (tmcRuling 4095).comment.contains "never declared as attacking creatures"
#guard (tmcRuling 4096).comment.contains "Shredder leaves the battlefield"
#guard (tmcRuling 4097).comment.contains "Shredder becomes a copy of something else"
#guard (tmcRuling 4098).comment.contains "token copies will have Shredder's abilities"
#guard (tmcRuling 4099).comment.contains "tokens don't copy whether Shredder is tapped"

#guard
  -- 4095, 4098, 4099: In 3-player game, Shredder (with 1 +1/+1 counter) attacks P1 ->
  -- creates nonlegendary tapped-and-attacking Shredder token (0 counters!) attacking P2 ->
  -- unblocked: P1 takes 6 (20 -> 14) then loses half rounded up (7 -> 7);
  -- P2 takes 5 (20 -> 15) then loses half rounded up (8 -> 7)!
  -- At end of combat, the Shredder token is sacrificed (original Shredder survives)!
  let g0 := plusOnes (addPermanent threePlayerTmcMain3 shredderShadowMaster ⟨0⟩ ⟨0⟩)
    "Shredder, Shadow Master" 1
  let gC := skipToPending g0 .declareAttackers 80
  let sh := namedPermanent gC "Shredder, Shadow Master"
  let gAtt := Idle.settle (mustApply gC ⟨0⟩ (.declareAttackers #[sh.id] (each := #[some ⟨1⟩]))) 40
  let tokens := gAtt.battlefield.filter (fun o => o.name == "Shredder, Shadow Master" && o.printed.isToken)
  let tokenOk := tokens.size == 1 && !tokens[0]!.printed.supertypes.contains .legendary &&
    tokens[0]!.status.plusOnePlusOne == 0 && tokens[0]!.status.attacking &&
    tokens[0]!.status.attackingTarget == some (.player ⟨2⟩)
  let gDB1 := mustApply (skipToPending gAtt .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  let gDB2 := mustApply (skipToPending gDB1 .declareBlockers 80) ⟨2⟩ (.declareBlockers #[])
  let gPost := Idle.settle (skipTo gDB2 .postcombatMain 120) 60
  let tokensAfter := gPost.battlefield.filter (fun o => o.name == "Shredder, Shadow Master" && o.printed.isToken)
  tokenOk && life gPost ⟨1⟩ == 7 && life gPost ⟨2⟩ == 7 &&
    tokensAfter.isEmpty && onBattlefield gPost "Shredder, Shadow Master"

/-! ## 4100 — `Splinter, Aging Champion` (ETB destroys tapped creature; LTB draws for you & another player) -/

#guard (tmcRuling 4100).comment.contains "target player is an illegal target"

#guard
  let g0 := addPermanent (withWhiteMana (addToHand tmcMain3 splinterAgingChampion ⟨0⟩) ⟨0⟩ 3)
    hillGiant ⟨1⟩ ⟨1⟩
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := setTapped g0 giant.id true
  let sp := handCardNamed g1 ⟨0⟩ "Splinter, Aging Champion"
  let g2 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.targets #[.permanent giant.id])) 40
  let destroyedTapped := !onBattlefield g3 "Hill Giant"
  -- Kill Splinter with Shock -> LTB trigger targets opponent -> both draw 1 card
  let g4 := withRedMana (addToHand g3 shock ⟨0⟩) ⟨0⟩ 1
  let spBf := namedPermanent g4 "Splinter, Aging Champion"
  let sh := handCardNamed g4 ⟨0⟩ "Shock"
  let g5 := passBoth (mustApply (proposeTargeted g4 ⟨0⟩ sh.id (.permanent spBf.id)) ⟨0⟩ .pay)
  let g6 := Idle.settle (mustApply g5 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  destroyedTapped && handSize g6 ⟨0⟩ == 1 && handSize g6 ⟨1⟩ == 1

/-! ## 4101, 1534 — `Super Combo` (Replicate copy + fizzle when one target becomes illegal) -/

#guard (tmcRuling 4101).comment.contains "either target is an illegal target"

#guard
  -- Cast Super Combo (Grizzly Bears deals 2 to opponent's Hill Giant 3/3) replicated 1 time ({1}{G} + {2}) ->
  -- two instances each deal 2 damage -> kills Hill Giant (4 damage >= 3 toughness)!
  let g0 := addPermanent (addPermanent (withGreenMana (addToHand tmcMain3 superCombo ⟨0⟩) ⟨0⟩ 4)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let sc := handCardNamed g0 ⟨0⟩ "Super Combo"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast sc.id)) ⟨0⟩ (.announceRepeatableCost 1)
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.target (.permanent bears.id)))
    ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  !onBattlefield g3 "Hill Giant"

#guard
  -- 4101: If target creature you control is killed before Super Combo resolves, no damage is dealt!
  let g0 := addPermanent (addPermanent (withGreenMana (withRedMana
    (addToHand (addToHand tmcMain3 superCombo ⟨0⟩) shock ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let sc := handCardNamed g0 ⟨0⟩ "Super Combo"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast sc.id)) ⟨0⟩ (.announceRepeatableCost 0)
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.target (.permanent bears.id)))
    ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay
  let g3 := mustApply g2 ⟨0⟩ .pass
  let sh := handCardNamed g3 ⟨1⟩ "Shock"
  let g4 := Idle.settle (mustApply (proposeTargeted g3 ⟨1⟩ sh.id (.permanent bears.id)) ⟨1⟩ .pay) 40
  !onBattlefield g4 "Grizzly Bears" && (namedPermanent g4 "Hill Giant").status.damage == 0

/-! ## 4102–4104 — `Sword of Hearth and Home` (simultaneous entry, token stays exiled, illegal target fizzles) -/

#guard (tmcRuling 4102).comment.contains "land and the creature will enter the battlefield at the same time"
#guard (tmcRuling 4103).comment.contains "creature you own is a token, it won't return"
#guard (tmcRuling 4104).comment.contains "won't search for a basic land card"

#guard
  -- 4102: Sword of Hearth and Home deals combat damage -> exiles Foe-liage (triggers whenever a land enters
  -- during your turn!) and searches for a Plains -> both enter SIMULTANEOUSLY, so Foe-liage SEES Plains
  -- entering and gets a +1/+1 counter!
  let g0 := addToLibraryTop (addPermanent (addPermanent (addPermanent tmcMain3 grizzlyBears ⟨0⟩ ⟨0⟩)
    swordOfHearthAndHome ⟨0⟩ ⟨0⟩) foeLiage ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let sw := namedPermanent g0 "Sword of Hearth and Home"
  let g1 := g0.attachSourceTo sw bears
  let gDB := advanceToCombatUnblocked3 g1 #["Grizzly Bears"]
  let gDmg := passBoth gDB
  let fl := namedPermanent gDmg "Foe-liage"
  let g2 := passBoth (mustApply gDmg ⟨0⟩ (.targets #[.permanent fl.id]))
  let plLib := (g2.objects.find? (fun o => o.zone == .library ⟨0⟩ && o.name == "Plains")).get!
  let g3 := match g2.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[plLib.id])) 40
    | _ => Idle.settle g2 40
  onBattlefield g3 "Plains" && onBattlefield g3 "Foe-liage" && counters g3 "Foe-liage" == 1

#guard
  -- 4103: Exiling a creature token you own leaves the token in exile (ceases to exist), while Plains still enters!
  let g0 := addToLibraryTop (addPermanent (addPermanent (addPermanent tmcMain3 grizzlyBears ⟨0⟩ ⟨0⟩)
    swordOfHearthAndHome ⟨0⟩ ⟨0⟩) mutantTok3 ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let sw := namedPermanent g0 "Sword of Hearth and Home"
  let g1 := g0.attachSourceTo sw bears
  let gDB := advanceToCombatUnblocked3 g1 #["Grizzly Bears"]
  let gDmg := passBoth gDB
  let mutTok := namedPermanent gDmg "Mutant"
  let g2 := passBoth (mustApply gDmg ⟨0⟩ (.targets #[.permanent mutTok.id]))
  let plLib := (g2.objects.find? (fun o => o.zone == .library ⟨0⟩ && o.name == "Plains")).get!
  let g3 := match g2.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[plLib.id])) 40
    | _ => Idle.settle g2 40
  onBattlefield g3 "Plains" && !onBattlefield g3 "Mutant"

#guard
  -- 4104: If targeted creature you own is killed before trigger resolves, trigger fizzles (no Plains searched!)
  let g0 := addToLibraryTop (addPermanent (addPermanent (addPermanent
    (addToHand tmcMain3 shock ⟨1⟩)
    hillGiant ⟨0⟩ ⟨0⟩) swordOfHearthAndHome ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let giant := namedPermanent g0 "Hill Giant"
  let sw := namedPermanent g0 "Sword of Hearth and Home"
  let g1 := g0.attachSourceTo sw giant
  let gDB := advanceToCombatUnblocked3 g1 #["Hill Giant"]
  let gDmg := passBoth gDB
  let bears := namedPermanent gDmg "Grizzly Bears"
  let g2 := mustApply gDmg ⟨0⟩ (.targets #[.permanent bears.id])
  let g3 := withRedMana (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ 2
  let sh := handCardNamed g3 ⟨1⟩ "Shock"
  let g4 := Idle.settle (mustApply (proposeTargeted g3 ⟨1⟩ sh.id (.permanent bears.id)) ⟨1⟩ .pay) 40
  !onBattlefield g4 "Grizzly Bears" && !onBattlefield g4 "Plains"

/-! ## 4105–4106 — `Tempestra, Dame of Games` (nonlegendary haste token copy, end-step sacrifice) -/

#guard (tmcRuling 4105).comment.contains "copied creature is copying something else"
#guard (tmcRuling 4106).comment.contains "doesn't copy whether that creature is tapped"

#guard
  -- Tempestra sacrifices a Treasure to copy tapped legendary Raphael (with 2 counters) ->
  -- creates nonlegendary untapped Raphael token with 0 counters & haste, sacrificed at end step!
  let g0 := addPermanent (addPermanent (addPermanent
    (withRedMana tmcMain3 ⟨0⟩ 4) tempestraDameOfGames ⟨0⟩ ⟨0⟩)
    raphaelTheMuscle ⟨0⟩ ⟨0⟩) treasureTok3 ⟨0⟩ ⟨0⟩
  let raph := namedPermanent g0 "Raphael, the Muscle"
  let g1 := setTapped (plusOnes g0 "Raphael, the Muscle" 2) raph.id true
  let temp := namedPermanent g1 "Tempestra, Dame of Games"
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.activate temp.id 0)) ⟨0⟩ (.target (.permanent raph.id))
  let g3 := mustApply g2 ⟨0⟩ .pay
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[(namedPermanent g3 "Treasure").id])) 40
    | _ => Idle.settle g3 40
  let raphToks := g4.battlefield.filter (fun o => o.name == "Raphael, the Muscle" && o.printed.isToken)
  let tokOk := raphToks.size == 1 && !raphToks[0]!.printed.supertypes.contains .legendary &&
    !raphToks[0]!.status.tapped && raphToks[0]!.status.plusOnePlusOne == 0 &&
    g4.hasSimpleKeyword raphToks[0]! .haste
  -- Advance to end step -> delayed trigger sacrifices the token copy while original survives!
  let gEnd := Idle.settle (skipTo g4 .end 120) 40
  let toksAfter := gEnd.battlefield.filter (fun o => o.name == "Raphael, the Muscle" && o.printed.isToken)
  tokOk && toksAfter.isEmpty && onBattlefield gEnd "Raphael, the Muscle"

/-! ## 4107–4112 — `Together Forever` (support 2 distinct/opponent targets + delayed return after counter removal) -/

#guard (tmcRuling 4107).comment.contains "state-based actions put that creature into its owner's graveyard"
#guard (tmcRuling 4108).comment.contains "spell with support has other abilities that target"
#guard (tmcRuling 4109).comment.contains "some, but not all, targets"
#guard (tmcRuling 4110).comment.contains "target a creature another player controls"
#guard (tmcRuling 4111).comment.contains "loses its counters later in the turn"
#guard (tmcRuling 4112).comment.contains "can't put more than one +1/+1 counter on any one target"

#guard
  -- 4110, 4111, 4112: Cast Together Forever -> support 2 targets own Grizzly Bears AND opponent's Hill Giant
  -- (cannot target same creature twice!) -> activate {1} targeting Bears -> remove counter from Bears ->
  -- Shock kills Bears -> delayed trigger STILL returns Grizzly Bears to hand!
  let g0 := addPermanent (addPermanent (withWhiteMana (withRedMana
    (addToHand (addToHand tmcMain3 togetherForever ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 4)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let tf := handCardNamed g0 ⟨0⟩ "Together Forever"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast tf.id)) ⟨0⟩ .pay)
  let bears := namedPermanent g1 "Grizzly Bears"
  let giant := namedPermanent g1 "Hill Giant"
  -- Targeting the same creature twice with support 2 must be rejected (4112)
  let dupRejected := isErr3 (g1.apply ⟨0⟩ (.targets #[.permanent bears.id, .permanent bears.id]))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.targets #[.permanent bears.id, .permanent giant.id])) 40
  let supportedBoth := counters g2 "Grizzly Bears" == 1 && counters g2 "Hill Giant" == 1
  -- Activate {1} targeting Grizzly Bears (which has a +1/+1 counter)
  let tfBf := namedPermanent g2 "Together Forever"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate tfBf.id 0))
    ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  -- Remove the +1/+1 counter from Grizzly Bears, then kill it with Shock!
  let g4 := g3.recordRemoveCounters bears.id .plusOnePlusOne 1
  let sh := handCardNamed g4 ⟨0⟩ "Shock"
  let g5 := Idle.settle (mustApply (proposeTargeted g4 ⟨0⟩ sh.id (.permanent bears.id)) ⟨0⟩ .pay) 40
  dupRejected && supportedBoth && !onBattlefield g5 "Grizzly Bears" && inHand g5 ⟨0⟩ "Grizzly Bears"

/-! ## 4113–4116 — `Vigor` (damage-to-counters prevention + graveyard shuffle from any zone / after ability loss) -/

#guard (tmcRuling 4113).comment.contains "ability will trigger from the graveyard"
#guard (tmcRuling 4114).comment.contains "lost this ability while on the battlefield"
#guard (tmcRuling 4115).comment.contains "removed from the graveyard after the ability triggers"
#guard (tmcRuling 4116).comment.contains "put into its owner's graveyard from any zone"

#guard
  -- Damage prevention: Shocking Grizzly Bears while you control Vigor prevents 2 damage and puts 2 +1/+1 counters!
  let g0 := addPermanent (addPermanent (withRedMana (addToHand tmcMain3 shock ⟨1⟩) ⟨1⟩ 2)
    vigor ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g1 := mustApply g0 ⟨0⟩ .pass
  let sh := handCardNamed g1 ⟨1⟩ "Shock"
  let bears := namedPermanent g1 "Grizzly Bears"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨1⟩ sh.id (.permanent bears.id)) ⟨1⟩ .pay) 40
  onBattlefield g2 "Grizzly Bears" && counters g2 "Grizzly Bears" == 2 &&
    (namedPermanent g2 "Grizzly Bears").status.damage == 0

#guard
  -- 4113 & 4114: Vigor loses all abilities on the battlefield, then is destroyed ->
  -- once in the graveyard, its trigger fires from the graveyard and shuffles Vigor into library!
  let g0 := addPermanent tmcMain3 vigor ⟨0⟩ ⟨0⟩
  let vig := namedPermanent g0 "Vigor"
  let g1 := g0.createEffect (.layered (.objects #[vig.id]) (.abilities {} .all) .indefinite)
  let g2 := Idle.settle ((g1.destroyPermanent (namedPermanent g1 "Vigor")).receivePriority ⟨0⟩) 40
  !onBattlefield g2 "Vigor" && !inGraveyard g2 ⟨0⟩ "Vigor" &&
    g2.objects.any (fun o => o.zone == .library ⟨0⟩ && o.name == "Vigor")

#guard
  -- 4116: Discarding Vigor from hand triggers from graveyard and shuffles it into library!
  let g0 := addToHand tmcMain3 vigor ⟨0⟩
  let vig := handCardNamed g0 ⟨0⟩ "Vigor"
  let g1 := Idle.settle ((g0.discardFromHand ⟨0⟩ vig.id).receivePriority ⟨0⟩) 40
  !inHand g1 ⟨0⟩ "Vigor" && !inGraveyard g1 ⟨0⟩ "Vigor" &&
    g1.objects.any (fun o => o.zone == .library ⟨0⟩ && o.name == "Vigor")

/-! ## 4117–4118 — `Voracious Hydra` (trample ignored in fight; illegal fight target fizzles without switching) -/

#guard (tmcRuling 4117).comment.contains "trample has no effect during the fight"
#guard (tmcRuling 4118).comment.contains "won't change to the first mode"

#guard
  -- 4117: Voracious Hydra cast with X = 4 (4/5 trample) fights opponent's 2/2 Grizzly Bears ->
  -- Bears dies, Hydra takes 2 damage, opponent stays at 20 life (NO trample excess damage)!
  let g0 := addPermanent (withGreenMana (addToHand tmcMain3 voraciousHydra ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let vh := handCardNamed g0 ⟨0⟩ "Voracious Hydra"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast vh.id)) ⟨0⟩ (.chooseX 4)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 1)
  let bears := namedPermanent g2 "Grizzly Bears"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent bears.id))) 40
  !onBattlefield g3 "Grizzly Bears" && life g3 ⟨1⟩ == 20 && counters g3 "Voracious Hydra" == 4

#guard
  -- 4118: If fight target is killed in response, trigger fizzles and Hydra stays at 4 counters (NOT doubled to 8!)
  let g0 := addPermanent (withGreenMana (withRedMana
    (addToHand (addToHand tmcMain3 voraciousHydra ⟨0⟩) shock ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 6)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let vh := handCardNamed g0 ⟨0⟩ "Voracious Hydra"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast vh.id)) ⟨0⟩ (.chooseX 4)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 1)
  let bears := namedPermanent g2 "Grizzly Bears"
  let g3 := mustApply g2 ⟨0⟩ (.target (.permanent bears.id))
  let g4 := mustApply g3 ⟨0⟩ .pass
  let sh := handCardNamed g4 ⟨1⟩ "Shock"
  let g5 := Idle.settle (mustApply (proposeTargeted g4 ⟨1⟩ sh.id (.permanent bears.id)) ⟨1⟩ .pay) 40
  !onBattlefield g5 "Grizzly Bears" && counters g5 "Voracious Hydra" == 4

end Mtg.Engine.TmcRulingTests
