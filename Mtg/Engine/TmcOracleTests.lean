import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtles
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from TmcOracleTests.lean
/-!
# Teenage Mutant Ninja Turtles Commander (TMC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Teenage Mutant
Ninja Turtles Commander* (TMC) is recorded in `uniqueOracleRulings`. Full TMC
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TMC rulings live in `Mtg.Engine.TmcOracleTests2`,
`Mtg.Engine.TmcOracleTests3`, and
`Mtg.Engine.Tests.TeenageMutantNinjaTurtlesCommander`.
-/

namespace Mtg.Engine.TmcRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6654
#guard uniqueTmcOracleRulingCount == 155
#guard uniqueTmcOracleRulings.all (fun r => (tmcRuling r.id).id == r.id)
#guard uniqueTmcOracleRulings.all (fun r => r.sets.any (· == "tmc"))
#guard (uniqueTmcOracleRulings.filter (fun r => r.id ≥ 4032)).size == 87

end Mtg.Engine.TmcRulingTests.Part1

-- Merged from TmcOracleTests2.lean
/-
# Engine behavior for Teenage Mutant Ninja Turtles Commander (TMC) judge rulings (part 2)

Live `Game` checks for official Gatherer TMC Oracle rulings (`4032–4075` and
shared rulings):
- `April O'Neil, Human Element` (`4032`): cast trigger resolves before the
  triggering spell, even if countered.
- `Partner—Character select` (`4033–4036`): two-commander start (98-card
  library), combined color identity (including `Leonardo, the Balance`'s WUBRG
  activated ability), losing partner mid-game, and disallowing mixing with other
  partner variants.
- `Arcade Cabinet` (`4037`): counter doubling interacts with counter-modifying
  replacements (`High Score`).
- `Bebop, Skull & Crossbones` & `Rocksteady, Mutant Marauder` (`4038–4045`,
  `4094`, `1969`): `Partner with` ETB search trigger (including targeting an
  opponent and Commander library search), mutual deck-construction pairing,
  separate per-commander tax (CR 903.8), and Bebop's resolution-time X draw &
  life loss.
- `Big Mother Mouser` (`4046`): LKI `+1/+1` counters before SBA 704.5q `-1 / -1`
  counter annihilation when dying.
- `Casey & Raph, Hotheads` (`4047–4048`): distinct-player modal targeting,
  `X = 0` when casting without paying mana cost, and timing rules for playing
  exiled lands until that player's next end step.
- `Casey Jones, Asphalt Hooligan` (`4049`): doubling power adds `+X/+0` at
  resolution, and any player may activate `{4}`.
- `City of Brass` (`4050–4052`): damage trigger on tap during casting, instant
  response before damage trigger resolves, and triggering on any tap effect.
- `Commander's Plate` (`4053–4055`): no commander grants no protection, two
  commanders use combined color identity, colorless commander grants protection
  from all five colors.
- `Corpsejack Menace` (`4056–4057`): doubles ETB `+1/+1` counters and stacks
  multiplicatively (`4x` with two copies).
- `Dimension X Pizzasaur` (`4058`): reflexive `"When you do"` trigger chooses
  target only after counters are placed.
- `Donatello, the Brains` (`4059–4060`): one extra Mutagen token per
  token-creation event with shared riders, and applying to opponent-controlled
  effects that have you create tokens.
- `Endless Foot Assault` (`4061–4062`, `1535`): Squad copies, tokens entering
  attacking don't fire attack triggers, and multiplayer triggers create a Ninja
  for every opponent.
- `Fast Forward` (`4063`), `Food Chain` (`4064–4065`), `Foot Chopper` (`4066`),
  `Here Comes a New Hero!` (`4067–4070`), `Heroes in a Half Shell` (`4071`),
  `Hidden Hideout` (`4072–4074`), and `High Score` (`4075`).
-/

namespace Mtg.Engine.TmcRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tmcMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def commanderTmcMain (cmds0 cmds1 : Array CardDef) (deckSize : Nat := 40) : Game :=
  let deck := Array.replicate deckSize mountain
  let cfg : StartConfig := {
    seats := #[
      { name := "P0", deck, commanders := cmds0, hasCommander := !cmds0.isEmpty },
      { name := "P1", deck, commanders := cmds1, hasCommander := !cmds1.isEmpty }
    ]
    format := .limited
    seed := 20261210
    startingPlayer := some 0
  }
  let g :=
    match Start.start cfg with
    | .ok g => skipTo g .precombatMain 80
    | .error e => panic! e
  emptyHand (emptyHand g ⟨0⟩) ⟨1⟩

private def threePlayerTmcMain : Game :=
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

private def advanceToCombatUnblocked (g : Game) (attackers : Array String) : Game :=
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers (attackers.map (fun n => (namedPermanent g n).id)))
  let g := skipToPending g .declareBlockers 80
  mustApply g ⟨1⟩ (.declareBlockers #[])

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def colorlessLegend : CardDef :=
  fromOracle [
    "Silent Construct",
    "{3}",
    "Legendary Artifact Creature — Construct",
    "3/3"
  ]

private def foodTok : CardDef :=
  card "Food" #[.artifact] (subtypes := #[.food]) (isToken := true)

private def colorDummy (nm : String) (col : Color) : CardDef :=
  card nm #[.creature] (manaCost := ManaCost.ofColor col) (power := some 1) (toughness := some 1)

/-! ## 4032 — `April O'Neil, Human Element` (cast trigger resolves before spell, even if countered) -/

#guard (tmcRuling 4032).comment.contains "resolves before the spell that caused it to trigger"

#guard
  let g0 := addPermanent
    (withBlueMana (withRedMana (addToHand (addToHand tmcMain shock ⟨0⟩) negate ⟨1⟩) ⟨0⟩ 2) ⟨1⟩ 3)
    aprilOneilHumanElement ⟨0⟩ ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  -- Cast trigger is above Shock on the stack
  let triggerOnTop := g1.stack.size == 2
  -- Player 0 passes; Player 1 counters Shock with Negate before April's trigger resolves
  let g2 := mustApply g1 ⟨0⟩ .pass
  let neg := handCardNamed g2 ⟨1⟩ "Negate"
  let shStackId := (g2.stack.find? (fun e => (g2.object! e.objectId).name == "Shock")).get!.objectId
  let g3 := mustApply (proposeTargeted g2 ⟨1⟩ neg.id (.card shStackId)) ⟨1⟩ .pay
  let g4 := Idle.settle g3 40
  -- Shock was countered (life still 20), yet April's trigger still created a Mutagen token
  -- (and opponent's Negate triggered April a second time, for 2 Mutagen tokens total)!
  triggerOnTop && life g4 ⟨1⟩ == 20 && creaturesNamed g4 "Mutagen" == 2

/-! ## 4033–4036 — `Partner—Character select` (command zone start, color identity, mid-game loss, no mixing) -/

#guard (tmcRuling 4033).comment.contains "remaining 98 cards of your deck"
#guard (tmcRuling 4034).comment.contains "If Leonardo, the Balance is one of your commanders"
#guard (tmcRuling 4035).comment.contains "Losing the ability during the game"
#guard (tmcRuling 4036).comment.contains "can't mix and match them with cards that have other partner abilities"

#guard
  -- 4033: Two commanders start in the command zone with a 98-card library (after drawing 7 = 91 in library)
  let deck98 := Array.replicate 98 island
  let cfg : StartConfig := {
    seats := #[
      { name := "P0", deck := deck98, commanders := #[donatelloTheBrains, splinterTheMentor], hasCommander := true },
      { name := "P1", deck := Array.replicate 99 mountain, commanders := #[raphaelTheMuscle], hasCommander := true }
    ]
    format := .limited
    seed := 20261210
    startingPlayer := some 0
  }
  let g := match Start.start cfg with | .ok g => g | .error e => panic! e
  let cmdObjs := g.objects.filter (fun o => o.zone == .command && o.owner == ⟨0⟩)
  let p0Total := (g.player ⟨0⟩).library.size + (g.player ⟨0⟩).hand.size
  cmdObjs.size == 2 && p0Total == 98

#guard
  -- 4034 & 4036: Deck construction validation for Partner—Character select
  let ubOk := (validateCommanderDeck #[donatelloTheBrains, splinterTheMentor]
    (Array.replicate 49 island ++ Array.replicate 49 swamp)).isOk
  let ubRejectsRed := isErr (validateCommanderDeck #[donatelloTheBrains, splinterTheMentor]
    (#[mountain] ++ Array.replicate 97 island))
  let leoWubrgOk := (validateCommanderDeck #[leonardoTheBalance, aprilOneilLiveOnTheScene]
    (#[plains, island, swamp, mountain, forest] ++ Array.replicate 93 plains)).isOk
  -- 4036: Cannot mix Partner—Character select with plain Partner or Partner with
  let mixPlainRejected := isErr (validateCommanderDeck #[donatelloTheBrains, dargoTheShipwrecker]
    (Array.replicate 98 island))
  let mixWithRejected := isErr (validateCommanderDeck #[donatelloTheBrains, bebopSkullAndCrossbones]
    (Array.replicate 98 island))
  ubOk && ubRejectsRed && leoWubrgOk && mixPlainRejected && mixWithRejected

#guard
  -- 4035: Losing abilities during the game doesn't stop a commander from being your commander
  let g0 := commanderTmcMain #[donatelloTheBrains, splinterTheMentor] #[raphaelTheMuscle]
  let g1 := everyColor g0 ⟨0⟩ 6
  let don := (g1.objects.find? (fun o => o.zone == .command && o.name == "Donatello, the Brains")).get!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast don.id)) ⟨0⟩ .pay) 40
  let donBf := namedPermanent g2 "Donatello, the Brains"
  let g3 := g2.createEffect (.layered (.objects #[donBf.id]) (.abilities {} .all) .indefinite)
  let donAfter := namedPermanent g3 "Donatello, the Brains"
  donAfter.isCommander &&
    !g3.hasKeyword donAfter (fun | .partnerLabel "Character select" => true | _ => false)

/-! ## 4037 — `Arcade Cabinet` (counter doubling interacts with `High Score`) -/

#guard (tmcRuling 4037).comment.contains "put a number of that kind of counters on it equal to the number it already has"

#guard
  -- Arcade Cabinet doubles 2 +1/+1 counters on Grizzly Bears (puts 2 more) ->
  -- with High Score on the battlefield, putting 2 counters becomes 2 + 1 = 3, for 5 total!
  let g0 := addPermanent (addPermanent
    (withGreenMana tmcMain ⟨0⟩ 4) arcadeCabinet ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g1 := addPermanent (plusOnes g0 "Grizzly Bears" 2) highScore ⟨0⟩ ⟨0⟩
  let g2 := addPermanent g1 foodTok ⟨0⟩ ⟨0⟩
  let cab := namedPermanent g2 "Arcade Cabinet"
  let bears := namedPermanent g2 "Grizzly Bears"
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.activate cab.id 0)) ⟨0⟩ (.target (.permanent bears.id))
  let g4 := mustApply g3 ⟨0⟩ .pay
  let g5 := match g4.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g4 ⟨0⟩ (.choosePermanents #[(namedPermanent g4 "Food").id])) 40
    | _ => Idle.settle g4 40
  counters g5 "Grizzly Bears" == 5

/-! ## 4038–4045, 4094, 1969 — `Bebop, Skull & Crossbones` & `Rocksteady, Mutant Marauder` -/

#guard (tmcRuling 4038).comment.contains "When this permanent enters, target player may search their library"
#guard (tmcRuling 4039).comment.contains "black and/or green in their color identities"
#guard (tmcRuling 4040).comment.contains "target player searches their library"
#guard (tmcRuling 4041).comment.contains "tracked separately"
#guard (tmcRuling 4042).comment.contains "designated as your commander, the named legendary creature card"
#guard (tmcRuling 4043).comment.contains "still triggers in a Commander game"
#guard (tmcRuling 4044).comment.contains "calculated only once, as Bebop's last ability resolves"
#guard (tmcRuling 4045).comment.contains "can't partner with any creature other than its designated partner"
#guard (tmcRuling 4094).comment.contains "Both commanders start in the command zone"

#guard
  -- 4039, 4042, 4045: Partner with deck validation (BG legal; red rejected; wrong partner rejected)
  let bgOk := (validateCommanderDeck #[bebopSkullAndCrossbones, rocksteadyMutantMarauder]
    (Array.replicate 49 swamp ++ Array.replicate 49 forest)).isOk
  let bgRejectsRed := isErr (validateCommanderDeck #[bebopSkullAndCrossbones, rocksteadyMutantMarauder]
    (#[mountain] ++ Array.replicate 97 swamp))
  let wrongPartner := isErr (validateCommanderDeck #[bebopSkullAndCrossbones, dargoTheShipwrecker]
    (Array.replicate 98 swamp))
  bgOk && bgRejectsRed && wrongPartner

#guard
  -- 4038, 4040, 4043: Bebop enters -> Partner with trigger targets opponent (who has Rocksteady in library)
  -- and puts Rocksteady into opponent's hand!
  let g0 := addToLibraryTop (withBlackMana (addToHand tmcMain bebopSkullAndCrossbones ⟨0⟩) ⟨0⟩ 4)
    rocksteadyMutantMarauder ⟨1⟩
  let bebop := handCardNamed g0 ⟨0⟩ "Bebop, Skull & Crossbones"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast bebop.id)) ⟨0⟩ .pay)
  -- Trigger asks for target player -> target opponent (⟨1⟩)
  let g2 := mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))
  let g3 := passBoth g2
  -- Opponent accepts optional search & chooses Rocksteady from library
  let g4 := match g3.pending with
    | .resolutionChoice ⟨1⟩ _ => mustApply g3 ⟨1⟩ .accept
    | _ => g3
  let rockLib := (g4.objects.find? (fun o => o.zone == .library ⟨1⟩ && o.name == "Rocksteady, Mutant Marauder")).get!
  let g5 := match g4.pending with
    | .resolutionChoice ⟨1⟩ _ => Idle.settle (mustApply g4 ⟨1⟩ (.choosePermanents #[rockLib.id])) 40
    | _ => Idle.settle g4 40
  inHand g5 ⟨1⟩ "Rocksteady, Mutant Marauder"

#guard
  -- 4041 & 1969: Independent per-commander tax (CR 903.8)
  -- Cast Bebop from command zone ({1}{B}), kill Bebop back to command zone ->
  -- Recasting Bebop costs {3}{B} (tax +2), while casting Rocksteady for the first time costs only {2}{G} (tax 0)!
  let g0 := commanderTmcMain #[bebopSkullAndCrossbones, rocksteadyMutantMarauder] #[raphaelTheMuscle]
  let g1 := withBlackMana (withGreenMana (withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 3) ⟨0⟩ 2
  let bebopCmd := (g1.objects.find? (fun o => o.zone == .command && o.name == "Bebop, Skull & Crossbones")).get!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast bebopCmd.id)) ⟨0⟩ .pay) 40
  -- Kill Bebop with Shock, then return Bebop to the command zone (testing independent per-commander tax CR 903.8)
  let bebopBf := namedPermanent g2 "Bebop, Skull & Crossbones"
  let sh := handCardNamed g2 ⟨0⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ sh.id (.permanent bebopBf.id)) ⟨0⟩ .pay) 40
  let bebopGy := namedGraveyardCard g3 ⟨0⟩ "Bebop, Skull & Crossbones"
  let g4 := (g3.move bebopGy.id .command none).1
  let bebopBackInCmd := g4.objects.any (fun o => o.zone == .command && o.name == "Bebop, Skull & Crossbones")
  -- Rocksteady casts for just {2}{G} (3 mana total, NO commander tax from Bebop!)
  let rockCmd := (g4.objects.find? (fun o => o.zone == .command && o.name == "Rocksteady, Mutant Marauder")).get!
  let rockCostNoTax := (g4.playManaCost rockCmd rockCmd.printed).manaValue == 3
  let bebopCmd2 := (g4.objects.find? (fun o => o.zone == .command && o.name == "Bebop, Skull & Crossbones")).get!
  let bebopCostWithTax := (g4.playManaCost bebopCmd2 bebopCmd2.printed).manaValue == 4
  let g5 := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.cast rockCmd.id)) ⟨0⟩ .pay) 40
  bebopBackInCmd && rockCostNoTax && bebopCostWithTax && onBattlefield g5 "Rocksteady, Mutant Marauder"

#guard
  -- 4044: Bebop combat damage trigger calculates X once at resolution (2 counters -> draw 2, lose 2 life)
  let g0 := addPermanent tmcMain bebopSkullAndCrossbones ⟨0⟩ ⟨0⟩
  let g1 := plusOnes g0 "Bebop, Skull & Crossbones" 2
  let gDB := advanceToCombatUnblocked g1 #["Bebop, Skull & Crossbones"]
  let gDmg := passBoth (passBoth gDB)
  let gRes := match gDmg.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply gDmg ⟨0⟩ .accept) 40
    | _ => Idle.settle gDmg 40
  handSize gRes ⟨0⟩ == 2 && life gRes ⟨0⟩ == 18 && life gRes ⟨1⟩ == 16

/-! ## 4046 — `Big Mother Mouser` (LKI `+1/+1` counters before SBA 704.5q `-1 / -1` annihilation) -/

#guard (tmcRuling 4046).comment.contains "before it got any -1/-1 counters"

#guard
  -- Big Mother Mouser has 3 +1/+1 counters -> gets 4 -1/-1 counters simultaneously -> dies at 0 toughness ->
  -- LKI still saw 3 +1/+1 counters before 704.5q annihilation -> creates 3 Robot tokens!
  let g0 := addPermanent tmcMain bigMotherMouser ⟨0⟩ ⟨0⟩
  let g1 := plusOnes g0 "Big Mother Mouser" 3
  let mouser := namedPermanent g1 "Big Mother Mouser"
  let g2 := Idle.settle ((g1.recordPutCounters mouser.id .minusOneMinusOne 4).receivePriority ⟨0⟩) 40
  !onBattlefield g2 "Big Mother Mouser" && creaturesNamed g2 "Robot" == 3

/-! ## 4047–4048 — `Casey & Raph, Hotheads` (distinct targets, X=0 free cast, land timing until next end step) -/

#guard (tmcRuling 4047).comment.contains "choose 0 as the value of X"
#guard (tmcRuling 4048).comment.contains "follow all timing rules for cards played this way"

#guard
  -- Distinct-player modal check + mode 1 exiles Mountain (playable on P0's main phase) + mode 2 gives P1 2 Treasures
  let g0 := addToLibraryTop (withRedMana (addToHand tmcMain caseyAndRaphHotheads ⟨0⟩) ⟨0⟩ 5) mountain ⟨0⟩
  let cr := handCardNamed g0 ⟨0⟩ "Casey & Raph, Hotheads"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast cr.id)) ⟨0⟩ .pay)
  -- Choose both modes (0 then 1)
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)
  -- Targeting same player twice must be rejected!
  let samePlayerRejected := isErr ((g2.apply ⟨0⟩ (.target (.player ⟨0⟩))).bind (fun gx => gx.apply ⟨0⟩ (.target (.player ⟨0⟩))))
  -- Target P0 for mode 1 (exile Mountain) and P1 for mode 2 (2 Treasures)
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let p1Treasures := (g3.permanentsOf ⟨1⟩).filter (·.name == "Treasure") |>.size
  let mEx := (g3.objects.find? (fun o => o.zone == .exile && o.name == "Mountain")).get!
  -- 4048: P0 can play the exiled Mountain during their main phase, but NOT if land play already used
  let blockedIfLandPlayed := isErr ((g3.recordLandPlayed ⟨0⟩).apply ⟨0⟩ (.playLand mEx.id))
  let g4 := mustApply g3 ⟨0⟩ (.playLand mEx.id)
  samePlayerRejected && p1Treasures == 2 && blockedIfLandPlayed && onBattlefield g4 "Mountain"

#guard
  -- 4047: Casting an {X} spell (`Here Comes a New Hero!`) from Casey & Raph exile without paying mana cost forces X = 0
  let g0 := addToLibraryTop (withRedMana (addToHand tmcMain caseyAndRaphHotheads ⟨0⟩) ⟨0⟩ 5)
    hereComesANewHero ⟨0⟩
  let cr := handCardNamed g0 ⟨0⟩ "Casey & Raph, Hotheads"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast cr.id)) ⟨0⟩ .pay)
  -- Choose only mode 0 (then decline choosing a second mode)
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .decline
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.player ⟨0⟩))) 40
  let hc := (g3.objects.find? (fun o => o.zone == .exile && o.name == "Here Comes a New Hero!")).get!
  let g4 := mustApply g3 ⟨0⟩ (.cast hc.id)
  -- Casting without paying mana cost locks X = 0 (cannot announce X = 2!)
  let xNonzeroRejected := isErr (g4.apply ⟨0⟩ (.chooseX 2))
  let g5 := mustApply (mustApply g4 ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .decline
  let g5b := match g5.pending with
    | .activateManaAbilities ⟨0⟩ => mustApply g5 ⟨0⟩ .pay
    | _ => g5
  let g6 := Idle.settle g5b 40
  xNonzeroRejected && handSize g6 ⟨0⟩ == 0 && inGraveyard g6 ⟨0⟩ "Here Comes a New Hero!"

/-! ## 4049 — `Casey Jones, Asphalt Hooligan` (double power = +X/+0 at resolution; any player may activate) -/

#guard (tmcRuling 4049).comment.contains "gets +X/+0, where X is his power"

#guard
  -- Opponent (player 1!) activates Casey Jones's {4} ability -> Casey Jones goes from 2/2 to 4/2
  let g0 := addPermanent (withRedMana tmcMain ⟨1⟩ 4) caseyJonesAsphaltHooligan ⟨0⟩ ⟨0⟩
  let g1 := mustApply g0 ⟨0⟩ .pass
  let cj := namedPermanent g1 "Casey Jones, Asphalt Hooligan"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨1⟩ (.activate cj.id 0)) ⟨1⟩ .pay) 40
  g2.power (namedPermanent g2 "Casey Jones, Asphalt Hooligan") == 4

/-! ## 4050–4052 — `City of Brass` (tap trigger on mana ability, instant response, any tap effect) -/

#guard (tmcRuling 4050).comment.contains "City of Brass's ability will resolve first"
#guard (tmcRuling 4051).comment.contains "respond to that ability by casting an instant"
#guard (tmcRuling 4052).comment.contains "no matter how the land becomes tapped"

#guard
  -- 4051: Tap City of Brass for {R} -> trigger goes on stack -> respond with Shock using that {R} ->
  -- Shock resolves BEFORE City of Brass deals 1 damage to you!
  let g0 := addPermanent (addToHand tmcMain shock ⟨0⟩) cityOfBrass ⟨0⟩ ⟨0⟩
  let cob := namedPermanent g0 "City of Brass"
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana cob.id (.colored .red))
  let trigStacked := g1.stack.size == 1 && life g1 ⟨0⟩ == 20
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := mustApply (proposeTargeted g1 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  -- Resolve Shock first (top of stack): opp drops to 18 while P0 is still at 20!
  let g3 := passBoth g2
  let shockFirst := life g3 ⟨1⟩ == 18 && life g3 ⟨0⟩ == 20 && g3.stack.size == 1
  let g4 := Idle.settle g3 40
  trigStacked && shockFirst && life g4 ⟨0⟩ == 19

#guard
  -- 4052: Tapping City of Brass via another effect (becomeTapped) still triggers damage!
  let g0 := addPermanent tmcMain cityOfBrass ⟨0⟩ ⟨0⟩
  let cob := namedPermanent g0 "City of Brass"
  let g1 := Idle.settle ((g0.becomeTapped cob).receivePriority ⟨0⟩) 40
  life g1 ⟨0⟩ == 19

/-! ## 4053–4055 — `Commander's Plate` (no commander, two commanders, colorless commander) -/

#guard (tmcRuling 4053).comment.contains "no commander, Commander's Plate grants no protection"
#guard (tmcRuling 4054).comment.contains "two commanders' combined color identity"
#guard (tmcRuling 4055).comment.contains "no colors in its color identity"

#guard
  -- 4053: No commander -> +3/+3, NO protection from red (Shock legally targets it)
  let g0 := addPermanent (addPermanent (withRedMana (addToHand tmcMain shock ⟨1⟩) ⟨1⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩) commandersPlate ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let plate := namedPermanent g0 "Commander's Plate"
  let g1 := g0.attachSourceTo plate bears
  let buffed := g1.power (namedPermanent g1 "Grizzly Bears") == 5 &&
    g1.toughness (namedPermanent g1 "Grizzly Bears") == 5
  let g2 := mustApply g1 ⟨0⟩ .pass
  let sh := handCardNamed g2 ⟨1⟩ "Shock"
  let shockAllowed := !isErr ((g2.apply ⟨1⟩ (.cast sh.id)).bind (fun gx => gx.apply ⟨1⟩ (.target (.permanent bears.id))))
  buffed && shockAllowed

#guard
  -- 4054: Two commanders (Donatello U + Splinter B -> UB) -> protection from W, R, G (not U or B)
  let g0 := commanderTmcMain #[donatelloTheBrains, splinterTheMentor] #[raphaelTheMuscle]
  let g1 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g0
    grizzlyBears ⟨0⟩ ⟨0⟩) commandersPlate ⟨0⟩ ⟨0⟩)
    (colorDummy "WhiteSrc" .white) ⟨1⟩ ⟨1⟩) (colorDummy "BlueSrc" .blue) ⟨1⟩ ⟨1⟩)
    (colorDummy "BlackSrc" .black) ⟨1⟩ ⟨1⟩) (colorDummy "RedSrc" .red) ⟨1⟩ ⟨1⟩)
    (colorDummy "GreenSrc" .green) ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g1 "Grizzly Bears"
  let plate := namedPermanent g1 "Commander's Plate"
  let g2 := g1.attachSourceTo plate bears
  let bearsAfter := namedPermanent g2 "Grizzly Bears"
  g2.protectedFrom bearsAfter (namedPermanent g2 "WhiteSrc") &&
    g2.protectedFrom bearsAfter (namedPermanent g2 "RedSrc") &&
    g2.protectedFrom bearsAfter (namedPermanent g2 "GreenSrc") &&
    !g2.protectedFrom bearsAfter (namedPermanent g2 "BlueSrc") &&
    !g2.protectedFrom bearsAfter (namedPermanent g2 "BlackSrc")

#guard
  -- 4055: Colorless commander -> protection from ALL 5 colors!
  let g0 := commanderTmcMain #[colorlessLegend] #[raphaelTheMuscle]
  let g1 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g0
    grizzlyBears ⟨0⟩ ⟨0⟩) commandersPlate ⟨0⟩ ⟨0⟩)
    (colorDummy "WhiteSrc" .white) ⟨1⟩ ⟨1⟩) (colorDummy "BlueSrc" .blue) ⟨1⟩ ⟨1⟩)
    (colorDummy "BlackSrc" .black) ⟨1⟩ ⟨1⟩) (colorDummy "RedSrc" .red) ⟨1⟩ ⟨1⟩)
    (colorDummy "GreenSrc" .green) ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g1 "Grizzly Bears"
  let plate := namedPermanent g1 "Commander's Plate"
  let g2 := g1.attachSourceTo plate bears
  let bearsAfter := namedPermanent g2 "Grizzly Bears"
  ["WhiteSrc", "BlueSrc", "BlackSrc", "RedSrc", "GreenSrc"].all fun nm =>
    g2.protectedFrom bearsAfter (namedPermanent g2 nm)

/-! ## 4056–4057 — `Corpsejack Menace` (doubles ETB `+1/+1` counters; stacks multiplicatively) -/

#guard (tmcRuling 4056).comment.contains "enters with twice that many instead"
#guard (tmcRuling 4057).comment.contains "four times the original number"

#guard
  -- One Corpsejack Menace: Big Mother Mouser (2 counters) enters with 4!
  let g0 := addPermanent (withGreenMana (addToHand tmcMain bigMotherMouser ⟨0⟩) ⟨0⟩ 4)
    corpsejackMenace ⟨0⟩ ⟨0⟩
  let m1 := handCardNamed g0 ⟨0⟩ "Big Mother Mouser"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast m1.id)) ⟨0⟩ .pay) 40
  let oneDoubles := counters g1 "Big Mother Mouser" == 4
  -- Two Corpsejack Menaces: another Big Mother Mouser enters with 2 * 2 * 2 = 8!
  let g2 := addPermanent (withGreenMana (addToHand g1 bigMotherMouser ⟨0⟩) ⟨0⟩ 4)
    corpsejackMenace ⟨0⟩ ⟨0⟩
  let m2 := handCardNamed g2 ⟨0⟩ "Big Mother Mouser"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast m2.id)) ⟨0⟩ .pay) 40
  let mousers := g3.battlefield.filter (·.name == "Big Mother Mouser")
  let has8 := mousers.any (·.status.plusOnePlusOne == 8)
  oneDoubles && has8

/-! ## 4058 — `Dimension X Pizzasaur` (reflexive `"When you do"` trigger chooses target after counters) -/

#guard (tmcRuling 4058).comment.contains "reflexive"

#guard
  -- Cast Dimension X Pizzasaur: ETB targets itself (+2/+2 counters -> 2 counters among permanents you control) ->
  -- reflexive trigger goes on stack and destroys opponent's Grizzly Bears (MV 2 ≤ 2)!
  let g0 := addPermanent (withBlackMana (addToHand tmcMain dimensionXPizzasaur ⟨0⟩) ⟨0⟩ 4)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let dp := handCardNamed g0 ⟨0⟩ "Dimension X Pizzasaur"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast dp.id)) ⟨0⟩ .pay)
  let dpBf := namedPermanent g1 "Dimension X Pizzasaur"
  let g2 := passBoth (mustApply g1 ⟨0⟩ (.target (.permanent dpBf.id)))
  -- Now reflexive trigger asks for up to one target creature with MV ≤ 2 -> choose opponent's Grizzly Bears!
  let bears := namedPermanent g2 "Grizzly Bears"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.targets #[.permanent bears.id])) 40
  counters g3 "Dimension X Pizzasaur" == 2 && !onBattlefield g3 "Grizzly Bears"

/-! ## 4059–4060 — `Donatello, the Brains` (1 extra Mutagen per event + riders + opponent's effect) -/

#guard (tmcRuling 4059).comment.contains "additional Mutagen token won't have any abilities"
#guard (tmcRuling 4060).comment.contains "don't need to control the spell or ability"

#guard
  -- 4059: Casey & Raph mode 2 creates 2 Treasures -> Donatello adds ONE Mutagen (not 2!)
  let g0 := addPermanent (withRedMana (addToHand tmcMain caseyAndRaphHotheads ⟨0⟩) ⟨0⟩ 5)
    donatelloTheBrains ⟨0⟩ ⟨0⟩
  let cr := handCardNamed g0 ⟨0⟩ "Casey & Raph, Hotheads"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast cr.id)) ⟨0⟩ .pay)
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .decline
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.player ⟨0⟩))) 40
  creaturesNamed g3 "Treasure" == 2 && creaturesNamed g3 "Mutagen" == 1

#guard
  -- 4060: Opponent casts Splinter & Leo choosing mode 1 targeting player 0 -> player 0 creates
  -- the 2/2 Mutant token AND Donatello adds a Mutagen token even though opponent controlled the trigger!
  let g0 := addPermanent (addToHand tmcMain splinterAndLeoFatherAndSon ⟨1⟩)
    donatelloTheBrains ⟨0⟩ ⟨0⟩
  let gP1 := withWhiteMana (skipTo (passBoth g0) .precombatMain 160) ⟨1⟩ 3
  let sl := handCardNamed gP1 ⟨1⟩ "Splinter & Leo, Father & Son"
  let g2 := passBoth (mustApply (mustApply gP1 ⟨1⟩ (.cast sl.id)) ⟨1⟩ .pay)
  let g3 := mustApply (mustApply g2 ⟨1⟩ (.chooseMode 0)) ⟨1⟩ .decline
  let g4 := Idle.settle (mustApply g3 ⟨1⟩ (.target (.player ⟨0⟩))) 40
  let p0Mutants := (g4.permanentsOf ⟨0⟩).filter (·.name == "Mutant") |>.size
  let p0Mutagens := (g4.permanentsOf ⟨0⟩).filter (·.name == "Mutagen") |>.size
  p0Mutants == 1 && p0Mutagens == 1

/-! ## 4061–4062, 1535 — `Endless Foot Assault` (Squad copies, entering attacking no attack trigger, multiplayer) -/

#guard (tmcRuling 4061).comment.contains "never declared as attacking creatures"
#guard (tmcRuling 4062).comment.contains "for each of your opponents, not just opponents that you attacked"

#guard
  -- 4062: In a 3-player game, attacking only P1 creates a tapped & attacking Ninja for BOTH P1 and P2!
  let g0 := addPermanent (addPermanent threePlayerTmcMain endlessFootAssault ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let gC := skipToPending g0 .declareAttackers 80
  let bears := namedPermanent gC "Grizzly Bears"
  let gAtt := Idle.settle (mustApply gC ⟨0⟩ (.declareAttackers #[bears.id] (each := #[some ⟨1⟩]))) 40
  let ninjas := gAtt.battlefield.filter (·.name == "Ninja")
  let attackingP1 := ninjas.any (fun n => n.status.attacking && n.status.attackingTarget == some (.player ⟨1⟩) && n.status.tapped)
  let attackingP2 := ninjas.any (fun n => n.status.attacking && n.status.attackingTarget == some (.player ⟨2⟩) && n.status.tapped)
  ninjas.size == 2 && attackingP1 && attackingP2

/-! ## 4063 — `Fast Forward` (cost reduction per opponent attacked, MV stays 5, goads opponent creatures) -/

#guard (tmcRuling 4063).comment.contains "mana value of the spell remains unchanged"

#guard
  -- Attack opponent with Grizzly Bears, then in postcombat main cast Fast Forward for {3}{R} (4 mana, MV still 5)
  let g0 := addPermanent (addPermanent (addToHand tmcMain fastForward ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let gDB := advanceToCombatUnblocked g0 #["Grizzly Bears"]
  let gPost := withRedMana (skipTo (passBoth gDB) .postcombatMain 80) ⟨0⟩ 4
  let ff := handCardNamed gPost ⟨0⟩ "Fast Forward"
  let g1 := mustApply (mustApply gPost ⟨0⟩ (.cast ff.id)) ⟨0⟩ .pay
  let mvOnStack := g1.objectManaValue (g1.object! g1.stack.back!.objectId) == 5
  let g2 := Idle.settle g1 40
  let giant := namedPermanent g2 "Hill Giant"
  mvOnStack && !giant.status.goadedBy.isEmpty

/-! ## 4064–4065 — `Food Chain` (creature-only mana, pays kicker/squad, not activated abilities) -/

#guard (tmcRuling 4064).comment.contains "additional costs to cast the spell"
#guard (tmcRuling 4065).comment.contains "not be used to pay costs imposed after"

#guard
  -- Exile Hill Giant (MV 4) to Food Chain -> adds 5 mana of chosen color (green) restricted to creature spells!
  -- Can cast Acidic Slime ({3}{G}{G} = 5), CANNOT cast Shock (instant)!
  let g0 := addPermanent (addPermanent (addToHand tmcMain acidicSlime ⟨0⟩)
    foodChain ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let fc := namedPermanent g0 "Food Chain"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility fc.id 0 (Array.replicate 5 (.colored .green)) #[giant.id])
  let exiledGiant := inExile g1 "Hill Giant"
  let pool5 := (g1.player ⟨0⟩).manaPool.total == 5
  -- Cannot spend Food Chain mana on Shock (instant, noncreature) even if red
  let gRed := addPermanent (addPermanent (addToHand tmcMain shock ⟨0⟩) foodChain ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let fcR := namedPermanent gRed "Food Chain"
  let bR := namedPermanent gRed "Grizzly Bears"
  let gR1 := mustApply gRed ⟨0⟩ (.activateManaAbility fcR.id 0 (Array.replicate 3 (.colored .red)) #[bR.id])
  let sh := handCardNamed gR1 ⟨0⟩ "Shock"
  let shockBlocked := match (proposeTargeted gR1 ⟨0⟩ sh.id (.player ⟨1⟩)).apply ⟨0⟩ .pay with
    | .error _ => true
    | .ok gx => gx.stack.isEmpty && inHand gx ⟨0⟩ "Shock"
  -- CAN spend the 5 green Food Chain mana to cast Acidic Slime ({3}{G}{G})!
  let slime := handCardNamed g1 ⟨0⟩ "Acidic Slime"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast slime.id)) ⟨0⟩ .pay) 40
  exiledGiant && pool5 && shockBlocked && onBattlefield g2 "Acidic Slime"

/-! ## 4066 — `Foot Chopper` (LKI power on sacrifice draws cards) -/

#guard (tmcRuling 4066).comment.contains "last existed on the battlefield"

#guard
  -- Foot Chopper ETB creates 1/1 Ninja and attaches (giving flying); put 2 +1/+1 counters on it (3/3),
  -- deal combat damage, choose to sacrifice -> draws 3 cards using LKI power 3!
  let g0 := withBlackMana (addToHand tmcMain footChopper ⟨0⟩) ⟨0⟩ 2
  let fc := handCardNamed g0 ⟨0⟩ "Foot Chopper"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast fc.id)) ⟨0⟩ .pay) 40
  let ninjaAttached := onBattlefield g1 "Ninja" && g1.hasSimpleKeyword (namedPermanent g1 "Ninja") .flying
  let g2 := plusOnes g1 "Ninja" 2
  let nj := namedPermanent g2 "Ninja"
  let g3 := g2.createEffect (.keywordsUntilEot nj.id #[.simple .haste])
  let gDB := advanceToCombatUnblocked g3 #["Ninja"]
  let gDmg := passBoth (passBoth gDB)
  let gRes := match gDmg.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply gDmg ⟨0⟩ .accept) 40
    | _ => Idle.settle gDmg 40
  ninjaAttached && !onBattlefield gRes "Ninja" && handSize gRes ⟨0⟩ == 3

/-! ## 4067–4070 — `Here Comes a New Hero!` (X=0 MV on battlefield, copies printed values & ETB triggers, not counters) -/

#guard (tmcRuling 4067).comment.contains "X is 0"
#guard (tmcRuling 4068).comment.contains "original characteristics of that token"
#guard (tmcRuling 4069).comment.contains "when [this creature] enters"
#guard (tmcRuling 4070).comment.contains "doesn't copy whether that creature is tapped"

#guard
  -- Voracious Hydra ({X}{G}{G}) has MV 2 on the battlefield even with 4 +1/+1 counters!
  -- Cast Here Comes a New Hero! with X = 2 targeting P0 and Voracious Hydra ->
  -- P0 draws 2 cards, and token copy of Voracious Hydra enters with 0 counters (not 4!) and isn't tapped!
  let g0 := addPermanent (withBlueMana (addToHand tmcMain hereComesANewHero ⟨0⟩) ⟨0⟩ 6)
    voraciousHydra ⟨0⟩ ⟨0⟩
  let vh := namedPermanent g0 "Voracious Hydra"
  let g1 := setTapped (plusOnes g0 "Voracious Hydra" 4) vh.id true
  let hc := handCardNamed g1 ⟨0⟩ "Here Comes a New Hero!"
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.cast hc.id)) ⟨0⟩ (.chooseX 2)
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ (.targets #[.permanent vh.id])
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .pay) 40
  let copies := g4.battlefield.filter (fun o => o.name == "Voracious Hydra" && o.printed.isToken)
  handSize g4 ⟨0⟩ == 2 && copies.size == 1 && copies[0]!.status.plusOnePlusOne == 0 && !copies[0]!.status.tapped

/-! ## 4071 — `Heroes in a Half Shell` (separate trigger per player dealt combat damage) -/

#guard (tmcRuling 4071).comment.contains "trigger for each of those players"

#guard
  -- 3-player game: Heroes in a Half Shell attacks P1, Leonardo attacks P2 -> triggers TWICE,
  -- putting 1 +1/+1 counter on each and drawing 2 cards!
  let g0 := addPermanent (addPermanent threePlayerTmcMain heroesInAHalfShell ⟨0⟩ ⟨0⟩)
    leonardoTheBalance ⟨0⟩ ⟨0⟩
  let gC := skipToPending g0 .declareAttackers 80
  let hhs := namedPermanent gC "Heroes in a Half Shell"
  let leo := namedPermanent gC "Leonardo, the Balance"
  let gAtt := mustApply gC ⟨0⟩ (.declareAttackers #[hhs.id, leo.id] (each := #[some ⟨1⟩, some ⟨2⟩]))
  let gDB1 := mustApply (skipToPending gAtt .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  let gDB2 := mustApply (skipToPending gDB1 .declareBlockers 80) ⟨2⟩ (.declareBlockers #[])
  let gRes := Idle.settle (skipTo gDB2 .postcombatMain 120) 60
  counters gRes "Heroes in a Half Shell" == 1 && counters gRes "Leonardo, the Balance" == 1 &&
    handSize gRes ⟨0⟩ == 2

/-! ## 4072–4074 — `Hidden Hideout` (no commander, two commanders, colorless commander) -/

#guard (tmcRuling 4072).comment.contains "don't have a commander, Hidden Hideout's first ability produces no mana"
#guard (tmcRuling 4073).comment.contains "combined color identities"
#guard (tmcRuling 4074).comment.contains "doesn't produce {C}"

#guard
  -- 4072: No commander -> produces no mana
  let g0 := addPermanent tmcMain hiddenHideout ⟨0⟩ ⟨0⟩
  let hh0 := namedPermanent g0 "Hidden Hideout"
  let noCmdColors := (g0.manaSources ⟨0⟩).find? (fun (o, _) => o.id == hh0.id) |>.map Prod.snd |>.getD #[]
  -- 4073: Two commanders (Donatello U + Splinter B -> UB) -> produces U and B only
  let g1 := addPermanent (commanderTmcMain #[donatelloTheBrains, splinterTheMentor] #[raphaelTheMuscle])
    hiddenHideout ⟨0⟩ ⟨0⟩
  let hh1 := namedPermanent g1 "Hidden Hideout"
  let ubColors := (g1.manaSources ⟨0⟩).find? (fun (o, _) => o.id == hh1.id) |>.map Prod.snd |>.getD #[]
  -- 4074: Colorless commander -> produces no mana (not {C})
  let g2 := addPermanent (commanderTmcMain #[colorlessLegend] #[raphaelTheMuscle])
    hiddenHideout ⟨0⟩ ⟨0⟩
  let hh2 := namedPermanent g2 "Hidden Hideout"
  let clessColors := (g2.manaSources ⟨0⟩).find? (fun (o, _) => o.id == hh2.id) |>.map Prod.snd |>.getD #[]
  noCmdColors.isEmpty &&
    ubColors.contains (.colored .blue) && ubColors.contains (.colored .black) &&
    !ubColors.contains (.colored .red) && clessColors.isEmpty

/-! ## 4075 — `High Score` (multiple copies stack additively; end-step greatest-power draw) -/

#guard (tmcRuling 4075).comment.contains "more than one High Score"

#guard
  -- Two High Scores: putting 1 +1/+1 counter via Arcade Cabinet ETB puts 1 + 1 + 1 = 3 counters!
  -- Then at end step, since Grizzly Bears (5/5) has greatest power, player 0 draws 2 cards (1 per High Score)!
  let g0 := addPermanent (addPermanent (addPermanent
    (withGreenMana (addToHand tmcMain arcadeCabinet ⟨0⟩) ⟨0⟩ 3)
    highScore ⟨0⟩ ⟨0⟩) highScore ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let cab := handCardNamed g0 ⟨0⟩ "Arcade Cabinet"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast cab.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.targets #[.permanent bears.id])) 40
  let stacked3 := counters g2 "Grizzly Bears" == 3
  let gEnd := Idle.settle (skipTo g2 .end 120) 60
  stacked3 && handSize gEnd ⟨0⟩ == 2

end Mtg.Engine.TmcRulingTests.Part2

-- Merged from TmcOracleTests3.lean
/-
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

namespace Mtg.Engine.TmcRulingTests.Part3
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

end Mtg.Engine.TmcRulingTests.Part3
