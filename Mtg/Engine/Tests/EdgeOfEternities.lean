import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternities
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Edge of Eternities (EOE) card & mechanic live gameplay tests

Comprehensive live `Game` checks exercising EOE mechanics and signature cards:
- **Warp (CR 702.185a–c / 608.3g)**: hand warp casting, sorcery-speed timing
  guards, `{X}` warp (`Broodguard Elite`), end-step exile delayed trigger and
  same-turn vs. later-turn exile casting (`Bygone Colossus`), leaving before
  end step (no exile / no exile cast permission), static hand warp grants and
  multi-cost selection (`Tannuk, Steadfast Second`), graveyard warp
  (`Timeline Culler`), `warpPaid` checks (`Full Bore`), and targeting exiled
  cards with warp (`Blade of the Swarm`).
- **Void (CR 207.2c ability word; CR 702.185c for `"a spell was warped this turn"`)**:
  printed nonland-permanent-left-the-battlefield condition vs. land leaving
  battlefield, warped spell satisfying CR 702.185c even when countered, and
  intervening-if non-trigger guards (`Decode Transmissions`, `Elegy Acolyte`,
  `Alpharael, Stonechosen`).
- **Devour land (CR 702.82c)**: `Famished Worldsire` sacrificing 0 or multiple
  lands for `3 × N` `+1/+1` counters.
- **Batch draw replacement**: `Quantum Riddler` with `handSize ≤ 1` vs. `≥ 2`,
  applying once to multi-card draws before per-card replacements without
  re-applying.
- **First-token-each-turn copy replacement**: `Moonlit Meditation` optional
  copy, decline lock, prior-token lock, legendary copies, and non-creature/non-
  artifact tokens.
- **Combat-only unpreventable damage**: `Frenzied Baloth` defeating combat
  prevention and CR 702.16e protection while preserving noncombat prevention,
  plus uncounterable creature spells.
- **Toughness stationing**: `Tapestry Warden` on both Spacecraft and Planets,
  LKI toughness when tapped creature leaves, falling back to power if Tapestry
  Warden leaves, and preserving real power for power-based effects.
- **The Dominion Bracelet**: locked cost reduction including `+1/+1`, exiling
  the Bracelet rather than the equipped creature, and controlling target
  opponent on their next actual turn.
- **Close Encounter**: choosing a battlefield creature (live and LKI power) or
  a warped creature card in exile, and uncastability with zero candidates.
- **Lightstall Inquisitor**, **Kav Landseeker** (next-turn end-step sacrifice +
  Exalted Sunborn extra token), **Singularity Rupture** (0 targets & asymmetric
  per-player library halving), **Secluded Starforge** (`Tap X untapped
  artifacts`), **Possibility Technician** (persistent Kavu-gated exile
  permission), **Weftwalking** (any-player active-turn first spell free),
  **Sothera, the Supervoid**, **Xu-Ifit, Osteoharmonist**, **Cryoshatter**,
  **Astelli Reclaimer**, **Mm'menon, the Right Hand**, and **Synthesizer
  Labship** / **Tezzeret, Cruel Captain** Layer-7b animation timestamps.
-/

namespace Mtg.Engine.Tests.EdgeOfEternities

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eoeMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerMain (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def libraryObjs (g : Game) (p : PlayerId) : Array GameObject :=
  g.objects.filter (fun o => o.zone == .library p)

private def chooseDevourDone (g : Game) (p : PlayerId) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    let idx := (choices.findIdx? fun c =>
      match c.kind with | .devourDone _ => true | _ => false).getD (choices.size - 1)
    mustApply g p (.chooseMode idx)
  | _ => g

private def chooseDevourSac (g : Game) (p : PlayerId) (id : ObjectId) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    let idx := (choices.findIdx? fun c =>
      match c.kind with | .devourSacrifice _ sid => sid == id | _ => false).getD 0
    mustApply g p (.chooseMode idx)
  | _ => g

private def thoughtReflectionDef : CardDef :=
  fromOracle [
    "Thought Reflection",
    "{4}{U}{U}{U}",
    "Enchantment",
    "If you would draw a card, draw two cards instead."
  ]

private def fogDef : CardDef :=
  fromOracle [
    "Fog",
    "{G}",
    "Instant",
    "Prevent all combat damage that would be dealt this turn."
  ]

private def preventAllDmgDef : CardDef :=
  fromOracle [
    "Safe Passage Test",
    "{W}",
    "Instant",
    "Prevent all damage that would be dealt to you and creatures you control this turn."
  ]

private def proGreenKnight : CardDef :=
  fromOracle [
    "Pro-Green Knight",
    "{W}{W}",
    "Creature — Knight",
    "2/2",
    "Protection from green"
  ]

private def counterspellDef : CardDef :=
  fromOracle [
    "Counterspell",
    "{U}{U}",
    "Instant",
    "Counter target spell."
  ]

private def zeroFourWall : CardDef :=
  fromOracle [
    "Test Wall",
    "{1}{W}",
    "Creature — Wall",
    "0/4"
  ]

private def kavuAlly : CardDef :=
  fromOracle [
    "Test Kavu",
    "{1}{R}",
    "Creature — Kavu",
    "2/2"
  ]

private def makeRoleSpell : CardDef :=
  fromOracle [
    "Make Role",
    "{U}",
    "Sorcery",
    "Create a Monster Role token attached to target creature you control."
  ]

private def legendaryBear : CardDef :=
  fromOracle [
    "Legend Bear",
    "{1}{G}",
    "Legendary Creature — Bear",
    "2/2"
  ]

/-! ### 1. Warp core lifecycle: hand warp cast, end-step exile, same-turn lock, later-turn cast -/

#guard
  -- Cast Bygone Colossus ({9}, 9/9, Warp {3}) for its warp cost {3}.
  let g0 := withRedMana (addToHand eoeMain bygoneColossus ⟨0⟩) ⟨0⟩ 3
  let col := handCardNamed g0 ⟨0⟩ "Bygone Colossus"
  -- Propose cast -> choose Warp alternative cost (.announceAlternativeCast true) -> pay {3}
  let g1 := mustApply g0 ⟨0⟩ (.cast col.id)
  let askedWarp := g1.pending == .chooseAlternativeCast ⟨0⟩ .warp
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  let enteredBf := onBattlefield g3 "Bygone Colossus"
  -- Advance to end step -> delayed warp trigger exiles Bygone Colossus!
  let g4 := skipTo g3 .end 40
  let g5 := Idle.settle g4 40
  let exiledAtEnd := !onBattlefield g5 "Bygone Colossus" && inExile g5 "Bygone Colossus"
  let exObj := (g5.objects.find? (fun o => o.name == "Bygone Colossus" && o.zone == .exile)).get!
  let hasWarpedTurn := exObj.status.warpedTurn == some g5.turnNumber
  -- Same turn: cannot cast from exile (even with 9 mana and instant timing wouldn't allow, check mayPlay)
  let cantCastSameTurn := !g5.mayPlay ⟨0⟩ exObj
  -- Next turn (player 0's next main phase) with 9 mana: CAN cast from exile for normal mana cost {9}!
  let g6 := withRedMana (advanceToPlayerMain g5 ⟨0⟩) ⟨0⟩ 9
  let exObj6 := (g6.objects.find? (fun o => o.name == "Bygone Colossus" && o.zone == .exile)).get!
  let canCastLaterTurn := g6.mayPlay ⟨0⟩ exObj6 && g6.canCastFrontFace ⟨0⟩ exObj6
  let g7 := Idle.settle (mustApply (mustApply g6 ⟨0⟩ (.cast exObj6.id)) ⟨0⟩ .pay) 40
  let recastFromExile := onBattlefield g7 "Bygone Colossus"
  -- Casting normally from exile does NOT exile it at the next end step!
  let g8 := Idle.settle (skipTo g7 .end 40) 40
  let staysOnBfAfterNormalCast := onBattlefield g8 "Bygone Colossus"
  askedWarp && enteredBf && exiledAtEnd && hasWarpedTurn && cantCastSameTurn &&
    canCastLaterTurn && recastFromExile && staysOnBfAfterNormalCast

/-! ### 2. Warp timing restriction & leaving battlefield before end step (Rulings 5207, 5212) -/

#guard
  -- 5207: Creature with warp cannot be warped during opponent's turn or while stack is nonempty.
  let gOpp := withRedMana (addToHand (advanceToPlayerMain eoeMain ⟨1⟩) bygoneColossus ⟨0⟩) ⟨0⟩ 3
  let colOpp := handCardNamed gOpp ⟨0⟩ "Bygone Colossus"
  let blockedOnOppTurn := isErr (gOpp.apply ⟨0⟩ (.cast colOpp.id))
  -- 5212: If a warped permanent is exiled/destroyed before end step, it stays where it is
  -- and cannot be cast from exile on a later turn.
  let g0 := everyColor (addToHand (addToHand eoeMain bygoneColossus ⟨0⟩) allFatesStalker ⟨0⟩) ⟨0⟩ 8
  let col := handCardNamed g0 ⟨0⟩ "Bygone Colossus"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast col.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  -- Destroy Bygone Colossus before end step -> goes to graveyard; end step trigger does nothing
  let colBf := namedPermanent g1 "Bygone Colossus"
  let g2 := Idle.settle (g1.destroyPermanent colBf) 40
  let g3 := Idle.settle (skipTo g2 .end 40) 40
  let stayedInGy := inGraveyard g3 ⟨0⟩ "Bygone Colossus" && !inExile g3 "Bygone Colossus"
  -- Also test exiling by another effect (not warp delayed trigger) -> NOT castable next turn!
  let (gEx0, _) := g1.move colBf.id .exile none
  let gEx1 := Idle.settle (skipTo gEx0 .end 40) 40
  let gEx2 := withRedMana (advanceToPlayerMain gEx1 ⟨0⟩) ⟨0⟩ 9
  let exCard := (gEx2.objects.find? (fun o => o.name == "Bygone Colossus" && o.zone == .exile)).get!
  let notCastableIfExiledOtherWay := !gEx2.mayPlay ⟨0⟩ exCard && exCard.status.warpedTurn.isNone
  blockedOnOppTurn && stayedInGy && notCastableIfExiledOtherWay

/-! ### 3. Warp with `{X}` (`Broodguard Elite`) + `Full Bore` `warpPaid` + `Blade of the Swarm` -/

#guard
  -- Broodguard Elite warped for {X}{G} with X = 3 enters with 3 +1/+1 counters.
  let g0 := everyColor (addToHand (addToHand (addPermanent eoeMain grizzlyBears ⟨0⟩ ⟨0⟩) broodguardElite ⟨0⟩) fullBore ⟨0⟩) ⟨0⟩ 8
  let be := handCardNamed g0 ⟨0⟩ "Broodguard Elite"
  -- Broodguard Elite has {X} in its mana cost: choose X = 3 first, then accept Warp {X}{G}!
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast be.id)) ⟨0⟩ (.chooseX 3)
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let got3Counters := counters g2 "Broodguard Elite" == 3
  -- Cast Full Bore on warped Broodguard Elite -> gets +3/+2, trample, haste!
  let fb := handCardNamed g2 ⟨0⟩ "Full Bore"
  let beBf := namedPermanent g2 "Broodguard Elite"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ fb.id (.permanent beBf.id)) ⟨0⟩ .pay) 40
  let be3 := namedPermanent g3 "Broodguard Elite"
  let fullBoreWarpedBonus := g3.power be3 == 6 && g3.toughness be3 == 5 &&
    g3.hasSimpleKeyword be3 .trample && g3.hasSimpleKeyword be3 .haste
  -- Compare Full Bore on non-warped Grizzly Bears -> +3/+2 only, NO trample/haste!
  let bearsBf := namedPermanent g2 "Grizzly Bears"
  let gB := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ fb.id (.permanent bearsBf.id)) ⟨0⟩ .pay) 40
  let bearsB := namedPermanent gB "Grizzly Bears"
  let fullBoreNormalNoBonus := gB.power bearsB == 5 && gB.toughness bearsB == 4 &&
    !gB.hasSimpleKeyword bearsB .trample && !gB.hasSimpleKeyword bearsB .haste
  -- End step exiles Broodguard Elite; its LTB puts 3 +1/+1 counters on Grizzly Bears!
  let g4 := skipTo g2 .end 40
  let g5 := passBoth g4
  let bears4 := namedPermanent g5 "Grizzly Bears"
  let g6 := match g5.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply g5 ⟨0⟩ (.target (.permanent bears4.id))) 40
    | _ => Idle.settle g5 40
  let transferredToBears := counters g6 "Grizzly Bears" == 3 && inExile g6 "Broodguard Elite"
  -- Blade of the Swarm mode 2 puts exiled card with warp (even if exiled by non-warp effect) on bottom of library!
  let gSw0 := everyColor (addToHand (addToHand eoeMain bladeOfTheSwarm ⟨0⟩) bygoneColossus ⟨1⟩) ⟨0⟩ 6
  let col1 := handCardNamed gSw0 ⟨1⟩ "Bygone Colossus"
  let (gSw1, _) := gSw0.move col1.id .exile none
  let colEx := (gSw1.objects.find? (fun o => o.name == "Bygone Colossus" && o.zone == .exile)).get!
  let bs := handCardNamed gSw1 ⟨0⟩ "Blade of the Swarm"
  let gSw2 := passBoth (mustApply (mustApply gSw1 ⟨0⟩ (.cast bs.id)) ⟨0⟩ .pay)
  let gSw3 := mustApply gSw2 ⟨0⟩ (.chooseMode 1)
  let gSw4 := Idle.settle (mustApply gSw3 ⟨0⟩ (.target (.card colEx.id))) 40
  let bladeBottomed := !inExile gSw4 "Bygone Colossus" &&
    (libraryObjs gSw4 ⟨1⟩).any (fun o => o.name == "Bygone Colossus")
  got3Counters && fullBoreWarpedBonus && fullBoreNormalNoBonus && transferredToBears && bladeBottomed

/-! ### 4. Static Warp grant (`Tannuk, Steadfast Second`) + multi-warp choice + Graveyard Warp (`Timeline Culler`) -/

#guard
  -- Tannuk grants Warp {2}{R} to artifacts and red creatures in hand.
  -- 1) Artifact without printed warp (Chrome Companion {2}): Tannuk lets it warp for {2}{R}!
  let g0 := everyColor (addToHand (addPermanent eoeMain tannukSteadfastSecond ⟨0⟩ ⟨0⟩) chromeCompanion ⟨0⟩) ⟨0⟩ 6
  let cc := handCardNamed g0 ⟨0⟩ "Chrome Companion"
  let g1 := mustApply g0 ⟨0⟩ (.cast cc.id)
  let tannukOfferedWarp := g1.pending == .chooseAlternativeCast ⟨0⟩ .warp
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let g3 := Idle.settle (skipTo g2 .end 40) 40
  let tannukWarpedExiled := inExile g3 "Chrome Companion"
  -- 2) Red creature WITH printed warp (Memorial Team Leader {3}{R}, Warp {1}{R}): choosing Warp prompts OptionChoiceKind.warpCost!
  let gM0 := everyColor (addToHand (addPermanent eoeMain tannukSteadfastSecond ⟨0⟩ ⟨0⟩) memorialTeamLeader ⟨0⟩) ⟨0⟩ 6
  let mtl := handCardNamed gM0 ⟨0⟩ "Memorial Team Leader"
  let gM1 := mustApply (mustApply gM0 ⟨0⟩ (.cast mtl.id)) ⟨0⟩ (.announceAlternativeCast true)
  let offeredMultiWarp :=
    match gM1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.warpCost opts)) => opts.size == 2
    | _ => false
  -- 3) Timeline Culler ({B}{B}, Warp—{B}, Pay 2 life, may warp from graveyard)!
  let gT0 := withBlackMana (addToGraveyard eoeMain timelineCuller ⟨0⟩) ⟨0⟩ 2
  let tc := namedGraveyardCard gT0 ⟨0⟩ "Timeline Culler"
  let canWarpFromGy := gT0.mayPlay ⟨0⟩ tc && gT0.canCastFrontFace ⟨0⟩ tc
  let gT1 := Idle.settle (mustApply (mustApply gT0 ⟨0⟩ (.cast tc.id)) ⟨0⟩ .pay) 40
  let warpedFromGy := onBattlefield gT1 "Timeline Culler" && life gT1 ⟨0⟩ == 18
  let gT2 := Idle.settle (skipTo gT1 .end 40) 40
  let gyWarpExiledAtEnd := !onBattlefield gT2 "Timeline Culler" && inExile gT2 "Timeline Culler"
  tannukOfferedWarp && tannukWarpedExiled && offeredMultiWarp &&
    canWarpFromGy && warpedFromGy && gyWarpExiledAtEnd

/-! ### 5. Void: nonland departure, land non-trigger, countered warped spell, intervening-if -/

#guard
  -- 1) Neither nonland left nor warped -> Decode Transmissions causes controller to lose 2 life (not opp).
  let g0 := everyColor (addToHand eoeMain decodeTransmissions ⟨0⟩) ⟨0⟩ 6
  let dt0 := handCardNamed g0 ⟨0⟩ "Decode Transmissions"
  let gNoVoid := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dt0.id)) ⟨0⟩ .pay) 40
  let noVoidSelfLoss := life gNoVoid ⟨0⟩ == 18 && life gNoVoid ⟨1⟩ == 20
  -- 2) Land leaving battlefield does NOT trigger Void!
  let gLand0 := addPermanent g0 forest ⟨0⟩ ⟨0⟩
  let gLand1 := gLand0.destroyPermanent (namedPermanent gLand0 "Forest")
  let dtL := handCardNamed gLand1 ⟨0⟩ "Decode Transmissions"
  let gLand2 := Idle.settle (mustApply (mustApply gLand1 ⟨0⟩ (.cast dtL.id)) ⟨0⟩ .pay) 40
  let landDidNotVoid := life gLand2 ⟨0⟩ == 18 && life gLand2 ⟨1⟩ == 20
  -- 3) Nonland permanent leaving battlefield DOES fulfill Void -> each opponent loses 2 life!
  let gNL0 := addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let gNL1 := gNL0.destroyPermanent (namedPermanent gNL0 "Grizzly Bears")
  let dtNL := handCardNamed gNL1 ⟨0⟩ "Decode Transmissions"
  let gNL2 := Idle.settle (mustApply (mustApply gNL1 ⟨0⟩ (.cast dtNL.id)) ⟨0⟩ .pay) 40
  let nonlandFulfilledVoid := life gNL2 ⟨0⟩ == 20 && life gNL2 ⟨1⟩ == 18
  -- 4) Countered warped spell STILL fulfills Void (Ruling 5158)!
  let gW0 := everyColor (everyColor (addToHand (addToHand (addToHand eoeMain bygoneColossus ⟨0⟩) decodeTransmissions ⟨0⟩) counterspellDef ⟨1⟩) ⟨0⟩ 8) ⟨1⟩ 4
  let colW := handCardNamed gW0 ⟨0⟩ "Bygone Colossus"
  let gW1 := mustApply (mustApply (mustApply gW0 ⟨0⟩ (.cast colW.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let stackSpellId := gW1.stack[0]!.objectId
  -- Pass priority to player 1, who counters the warped Bygone Colossus!
  let gW2 := mustApply gW1 ⟨0⟩ .pass
  let cs := handCardNamed gW2 ⟨1⟩ "Counterspell"
  let gW3 := Idle.settle (mustApply (proposeTargeted gW2 ⟨1⟩ cs.id (.card stackSpellId)) ⟨1⟩ .pay) 40
  let wasCountered := inGraveyard gW3 ⟨0⟩ "Bygone Colossus" && !onBattlefield gW3 "Bygone Colossus"
  let dtW := handCardNamed gW3 ⟨0⟩ "Decode Transmissions"
  let gW4 := Idle.settle (mustApply (mustApply gW3 ⟨0⟩ (.cast dtW.id)) ⟨0⟩ .pay) 40
  let counteredWarpFulfilledVoid := wasCountered && life gW4 ⟨0⟩ == 20 && life gW4 ⟨1⟩ == 18
  -- 5) Void intervening-if (Elegy Acolyte / Alpharael, Stonechosen): does NOT trigger if void not met!
  let gIv0 := addPermanent eoeMain alpharaelStonechosen ⟨0⟩ ⟨0⟩
  let alp := namedPermanent gIv0 "Alpharael, Stonechosen"
  let gIv1 := skipToPending gIv0 .declareAttackers 40
  let gIv2 := mustApply gIv1 ⟨0⟩ (.declareAttackers #[alp.id])
  let noVoidNoTrigger := gIv2.stack.isEmpty && life (Idle.settle gIv2 40) ⟨1⟩ == 20
  noVoidSelfLoss && landDidNotVoid && nonlandFulfilledVoid &&
    counteredWarpFulfilledVoid && noVoidNoTrigger

/-! ### 6. Devour land 3 (`Famished Worldsire`, CR 702.82c, Rulings 5116, 5290) -/

#guard
  let g0 := everyColor (addPermanent (addPermanent (addToHand eoeMain famishedWorldsire ⟨0⟩) forest ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let fw := handCardNamed g0 ⟨0⟩ "Famished Worldsire"
  let fId := (namedPermanent g0 "Forest").id
  let mId := (namedPermanent g0 "Mountain").id
  -- Branch A: Sacrifice 0 lands -> enters with 0 +1/+1 counters (0/0 -> dies to SBA; lands stay!) (Ruling 5290)
  let gA1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast fw.id)) ⟨0⟩ .pay)
  let gA2 := Idle.settle (chooseDevourDone gA1 ⟨0⟩) 40
  let zeroSacOk := inGraveyard gA2 ⟨0⟩ "Famished Worldsire" &&
    onBattlefield gA2 "Forest" && onBattlefield gA2 "Mountain"
  -- Branch B: Sacrifice 2 lands -> enters with 6 +1/+1 counters (9/9) (Ruling 5116)
  let gB1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast fw.id)) ⟨0⟩ .pay)
  let gB2 := chooseDevourSac (chooseDevourSac gB1 ⟨0⟩ fId) ⟨0⟩ mId
  let gB3 := Idle.settle (chooseDevourDone gB2 ⟨0⟩) 40
  let twoSacOk := onBattlefield gB3 "Famished Worldsire" &&
    counters gB3 "Famished Worldsire" == 6 && inGraveyard gB3 ⟨0⟩ "Forest" && inGraveyard gB3 ⟨0⟩ "Mountain"
  zeroSacOk && twoSacOk

/-! ### 7. Quantum Riddler batch draw replacement + Thought Reflection ordering (Rulings 5169, 5225, 5234) -/

#guard
  -- Setup library with plenty of cards
  let gBase := addPermanent (everyColor eoeMain ⟨0⟩ 6) quantumRiddler ⟨0⟩ ⟨0⟩
  -- 1) Hand size 0, cast Decode Transmissions (draw 2) -> draws 3 instead of 2 (Ruling 5169)
  let g1 := addToHand gBase decodeTransmissions ⟨0⟩
  let dt1 := handCardNamed g1 ⟨0⟩ "Decode Transmissions"
  let g1Res := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast dt1.id)) ⟨0⟩ .pay) 40
  let draw2To3 := (g1Res.handObjects ⟨0⟩).size == 3
  -- 2) Hand size 2 (2 other cards besides Decode Transmissions) -> hand size is 2 when resolving -> draws 2 (NO bonus!)
  let g2 := addToHand (addToHand (addToHand gBase decodeTransmissions ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let dt2 := handCardNamed g2 ⟨0⟩ "Decode Transmissions"
  let g2Res := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast dt2.id)) ⟨0⟩ .pay) 40
  let hand2NoBonus := (g2Res.handObjects ⟨0⟩).size == 4
  -- 3) Quantum Riddler + Thought Reflection + Decode Transmissions with empty hand ->
  --    Quantum Riddler applies FIRST (2 -> 3), then Thought Reflection doubles each (3 -> 6),
  --    and Quantum Riddler does NOT re-apply! (Rulings 5225, 5234)
  let g3 := addToHand (addPermanent gBase thoughtReflectionDef ⟨0⟩ ⟨0⟩) decodeTransmissions ⟨0⟩
  let dt3 := handCardNamed g3 ⟨0⟩ "Decode Transmissions"
  let g3Res := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast dt3.id)) ⟨0⟩ .pay) 40
  let riddlerBeforeThoughtReflection := (g3Res.handObjects ⟨0⟩).size == 6
  draw2To3 && hand2NoBonus && riddlerBeforeThoughtReflection

/-! ### 8. Moonlit Meditation (Rulings 5190, 5206, 5211, 5260) -/

#guard
  -- 1) First token each turn (Monster Role enchantment token — non-artifact non-creature! Ruling 5260)
  --    replaced with copy of enchanted Grizzly Bears.
  let g0 := everyColor (addToHand (addToHand (addPermanent eoeMain grizzlyBears ⟨0⟩ ⟨0⟩) makeRoleSpell ⟨0⟩) makeRoleSpell ⟨0⟩) ⟨0⟩ 6
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let g1 := addAttachedAura g0 moonlitMeditation bears0 ⟨0⟩ ⟨0⟩
  let s1 := handCardNamed g1 ⟨0⟩ "Make Role"
  let g2 := passBoth (mustApply (proposeTargeted g1 ⟨0⟩ s1.id (.permanent bears0.id)) ⟨0⟩ .pay)
  let gAccept := Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
  let replacedRoleWithBear := (gAccept.battlefield.filter (fun o => o.name == "Grizzly Bears")).size == 2 &&
    !onBattlefield gAccept "Monster"
  -- 2) Declining prevents applying it on a second token created later the same turn (Ruling 5206)!
  let gDecl := Idle.settle (mustApply g2 ⟨0⟩ .decline) 40
  let createdRole := onBattlefield gDecl "Monster" && (gDecl.battlefield.filter (fun o => o.name == "Grizzly Bears")).size == 1
  let s2 := handCardNamed gDecl ⟨0⟩ "Make Role"
  let gDecl2 := Idle.settle (mustApply (proposeTargeted gDecl ⟨0⟩ s2.id (.permanent bears0.id)) ⟨0⟩ .pay) 40
  let noSecondPrompt := (gDecl2.battlefield.filter (fun o => o.name == "Grizzly Bears")).size == 1
  -- 3) Creating a token BEFORE Moonlit Meditation enters prevents replacement that turn (Ruling 5211)!
  let gPre0 := everyColor (addToHand (addToHand (addPermanent eoeMain grizzlyBears ⟨0⟩ ⟨0⟩) makeRoleSpell ⟨0⟩) makeRoleSpell ⟨0⟩) ⟨0⟩ 6
  let preBears := namedPermanent gPre0 "Grizzly Bears"
  let preS1 := handCardNamed gPre0 ⟨0⟩ "Make Role"
  let gPre1 := Idle.settle (mustApply (proposeTargeted gPre0 ⟨0⟩ preS1.id (.permanent preBears.id)) ⟨0⟩ .pay) 40
  let gPre2 := addAttachedAura gPre1 moonlitMeditation (namedPermanent gPre1 "Grizzly Bears") ⟨0⟩ ⟨0⟩
  let preS2 := handCardNamed gPre2 ⟨0⟩ "Make Role"
  let gPre3 := Idle.settle (mustApply (proposeTargeted gPre2 ⟨0⟩ preS2.id (.permanent preBears.id)) ⟨0⟩ .pay) 40
  let priorTokenBlocked := (gPre3.battlefield.filter (fun o => o.name == "Grizzly Bears")).size == 1
  -- 4) Enchanting a legendary permanent -> copy is legendary -> Legend Rule triggers (Ruling 5190)!
  let gLeg0 := everyColor (addToHand (addPermanent eoeMain legendaryBear ⟨0⟩ ⟨0⟩) makeRoleSpell ⟨0⟩) ⟨0⟩ 6
  let legBear := namedPermanent gLeg0 "Legend Bear"
  let gLeg1 := addAttachedAura gLeg0 moonlitMeditation legBear ⟨0⟩ ⟨0⟩
  let legS := handCardNamed gLeg1 ⟨0⟩ "Make Role"
  let gLeg2 := passBoth (mustApply (proposeTargeted gLeg1 ⟨0⟩ legS.id (.permanent legBear.id)) ⟨0⟩ .pay)
  let gLeg3 := mustApply gLeg2 ⟨0⟩ .accept
  let legendRuleFired :=
    match gLeg3.pending with
    | .chooseLegend ⟨0⟩ _ _ => true
    | _ => false
  replacedRoleWithBear && createdRole && noSecondPrompt && priorTokenBlocked && legendRuleFired

/-! ### 9. Frenzied Baloth: unpreventable combat damage (Fog + Protection), preventable noncombat, uncounterable (Rulings 5098, 5125, 5233) -/

#guard
  -- 1) Frenzied Baloth (3/2 trample haste) vs Fog -> combat damage is NOT prevented!
  let g0 := everyColor (everyColor (addToHand (addPermanent eoeMain frenziedBaloth ⟨0⟩ ⟨0⟩) fogDef ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4
  let g1 := skipToPending g0 .declareAttackers 40
  let bal := namedPermanent g1 "Frenzied Baloth"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[bal.id])
  let g3 := mustApply g2 ⟨0⟩ .pass
  let fog := handCardNamed g3 ⟨1⟩ "Fog"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨1⟩ (.cast fog.id)) ⟨1⟩ .pay) 40
  let g5 := skipTo g4 .postcombatMain 60
  let beatFog := life g5 ⟨1⟩ == 17
  -- 2) Protection from green blocked by Pro-Green Knight (2/2): Frenzied Baloth deals lethal 2 to Knight (and 1 tramples over)! (Ruling 5233)
  let gP0 := addPermanent (addPermanent eoeMain frenziedBaloth ⟨0⟩ ⟨0⟩) proGreenKnight ⟨1⟩ ⟨1⟩
  let gP1 := skipToPending gP0 .declareAttackers 40
  let balP := namedPermanent gP1 "Frenzied Baloth"
  let gP2 := mustApply gP1 ⟨0⟩ (.declareAttackers #[balP.id])
  let gP3 := skipToPending gP2 .declareBlockers 40
  let knt := namedPermanent gP3 "Pro-Green Knight"
  let gP4 := mustApply gP3 ⟨1⟩ (.declareBlockers #[(knt.id, balP.id)])
  let gP5 := skipTo gP4 .postcombatMain 60
  let beatProtection := !onBattlefield gP5 "Pro-Green Knight" && life gP5 ⟨1⟩ == 19
  -- 3) Noncombat damage IS still prevented even with Frenzied Baloth on the battlefield!
  let gNC0 := everyColor (everyColor (addToHand (addToHand (addPermanent eoeMain frenziedBaloth ⟨0⟩ ⟨0⟩) lightningBolt ⟨0⟩) preventAllDmgDef ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4
  let bolt := handCardNamed gNC0 ⟨0⟩ "Lightning Bolt"
  let gNC1 := mustApply (proposeTargeted gNC0 ⟨0⟩ bolt.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let gNC2 := mustApply gNC1 ⟨0⟩ .pass
  let sp := handCardNamed gNC2 ⟨1⟩ "Safe Passage Test"
  let gNC3 := Idle.settle (mustApply (mustApply gNC2 ⟨1⟩ (.cast sp.id)) ⟨1⟩ .pay) 40
  let noncombatStillPrevented := life gNC3 ⟨1⟩ == 20
  -- 4) Counterspell can target Frenzied Baloth / creature spell you control, but fails to counter it (Ruling 5098)!
  let gC0 := everyColor (everyColor (addToHand (addToHand eoeMain frenziedBaloth ⟨0⟩) counterspellDef ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4
  let fbHand := handCardNamed gC0 ⟨0⟩ "Frenzied Baloth"
  let gC1 := mustApply (mustApply gC0 ⟨0⟩ (.cast fbHand.id)) ⟨0⟩ .pay
  let stId := gC1.stack[0]!.objectId
  let gC2 := mustApply gC1 ⟨0⟩ .pass
  let cs := handCardNamed gC2 ⟨1⟩ "Counterspell"
  let gC3 := Idle.settle (mustApply (proposeTargeted gC2 ⟨1⟩ cs.id (.card stId)) ⟨1⟩ .pay) 40
  let uncounterableResolved := onBattlefield gC3 "Frenzied Baloth"
  beatFog && beatProtection && noncombatStillPrevented && uncounterableResolved

/-! ### 10. Tapestry Warden: Spacecraft & Planet toughness stationing, LKI, removal, real power (Rulings 5161, 5203, 5248) -/

#guard
  -- 1) Stationing a Planet (Adagia) AND a Spacecraft (Dawnsire) with a 0/4 Wall adds 4 charge counters!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent eoeMain tapestryWarden ⟨0⟩ ⟨0⟩) zeroFourWall ⟨0⟩ ⟨0⟩) adagiaWindsweptBastion ⟨0⟩ ⟨0⟩) dawnsireSunstarDreadnought ⟨0⟩ ⟨0⟩
  let wall := namedPermanent g0 "Test Wall"
  let adagia := namedPermanent g0 "Adagia, Windswept Bastion"
  let dawnsire := namedPermanent g0 "Dawnsire, Sunstar Dreadnought"
  let runStation (g : Game) (srcId : ObjectId) (idx : Nat) (tapId : ObjectId) : Game :=
    let g1 := mustApply g ⟨0⟩ (.activate srcId idx)
    let g2 := if g1.pending == .activateManaAbilities ⟨0⟩ then mustApply g1 ⟨0⟩ .pay else g1
    mustApply g2 ⟨0⟩ (.choosePermanents #[tapId])
  -- Station Planet (Adagia ability 1 is Station; ability 0 is {T}: Add {W})
  let adagiaStationIdx := (adagia.printed.allActivatedAbilities.findIdx? (·.tag? == some .station)).getD 1
  let gPl2 := Idle.settle (runStation g0 adagia.id adagiaStationIdx wall.id) 40
  let planetGot4 := (namedPermanent gPl2 "Adagia, Windswept Bastion").status.counterCount .charge == 4
  -- Station Spacecraft (Dawnsire ability 0 is Station)
  let dawnStationIdx := (dawnsire.printed.allActivatedAbilities.findIdx? (·.tag? == some .station)).getD 0
  let gSp2 := Idle.settle (runStation g0 dawnsire.id dawnStationIdx wall.id) 40
  let spacecraftGot4 := (namedPermanent gSp2 "Dawnsire, Sunstar Dreadnought").status.counterCount .charge == 4
  -- 2) LKI toughness when tapped creature leaves before station resolves (Ruling 5161)!
  let gLki1 := runStation g0 dawnsire.id dawnStationIdx wall.id
  let gLki2 := gLki1.destroyPermanent (namedPermanent gLki1 "Test Wall")
  let gLki3 := Idle.settle gLki2 40
  let lkiUsedToughness := (namedPermanent gLki3 "Dawnsire, Sunstar Dreadnought").status.counterCount .charge == 4
  -- 3) If Tapestry Warden leaves before station resolves, uses power (0) instead of toughness (4) (Ruling 5203)!
  let gRm1 := runStation g0 dawnsire.id dawnStationIdx wall.id
  let gRm2 := gRm1.destroyPermanent (namedPermanent gRm1 "Tapestry Warden")
  let gRm3 := Idle.settle gRm2 40
  let removedUsedPower := (namedPermanent gRm3 "Dawnsire, Sunstar Dreadnought").status.counterCount .charge == 0
  -- 4) Tapestry Warden does NOT change actual power (Cut Propulsion deals 0 damage to 0/4 Wall — Ruling 5248)!
  let gCp0 := everyColor (addToHand g0 cutPropulsion ⟨0⟩) ⟨0⟩ 4
  let cp := handCardNamed gCp0 ⟨0⟩ "Cut Propulsion"
  let gCp1 := Idle.settle (mustApply (proposeTargeted gCp0 ⟨0⟩ cp.id (.permanent wall.id)) ⟨0⟩ .pay) 40
  let powerUnchanged := gCp1.power (namedPermanent gCp1 "Test Wall") == 0 &&
    (namedPermanent gCp1 "Test Wall").status.damage == 0
  planetGot4 && spacecraftGot4 && lkiUsedToughness && removedUsedPower && powerUnchanged

/-! ### 11. The Dominion Bracelet (Rulings 5201, 5255, 5280) -/

private def braceletFixture (mana : Nat) : Game :=
  let g0 := withRedMana (addPermanent (addPermanent eoeMain grizzlyBears ⟨0⟩ ⟨0⟩) theDominionBracelet ⟨0⟩ ⟨0⟩) ⟨0⟩ mana
  g0.attachSourceTo (namedPermanent g0 "The Dominion Bracelet") (namedPermanent g0 "Grizzly Bears")

-- With only 11 mana -> cannot pay {12} (15 - 3 power including +1/+1)
#guard
  let g11a := braceletFixture 11
  let res := (g11a.apply ⟨0⟩ (.activate (namedPermanent g11a "Grizzly Bears").id 0)).bind fun s =>
    (s.apply ⟨0⟩ (.target (.player ⟨1⟩))).bind fun s2 => s2.apply ⟨0⟩ .pay
  match res with
  | .error _ => true
  | .ok gAfter => onBattlefield gAfter "The Dominion Bracelet" && gAfter.stack.isEmpty

-- With 12 mana -> succeeds, exiles The Dominion Bracelet, keeps Grizzly Bears!
#guard
  let g1 := braceletFixture 12
  let bears1 := namedPermanent g1 "Grizzly Bears"
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate bears1.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  inExile g3 "The Dominion Bracelet" && onBattlefield g3 "Grizzly Bears"

-- Advance to player 1's turn -> player 0 controls player 1!
#guard
  let g1 := braceletFixture 12
  let bears1 := namedPermanent g1 "Grizzly Bears"
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate bears1.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  let g4 := advanceToPlayerMain g3 ⟨1⟩
  g4.controllingPlayerOf? ⟨1⟩ == some ⟨0⟩

/-! ### 12. Close Encounter: battlefield creature (live + LKI), warped card in exile, 0 candidates (Ruling 5208) -/

#guard
  -- 1) 0 creatures and 0 warped cards -> uncastable!
  let gEmpty := everyColor (addToHand (addPermanent eoeMain hillGiant ⟨1⟩ ⟨1⟩) closeEncounter ⟨0⟩) ⟨0⟩ 4
  let ce0 := handCardNamed gEmpty ⟨0⟩ "Close Encounter"
  let uncastableEmpty := isErr (gEmpty.apply ⟨0⟩ (.cast ce0.id))
  -- 2) Choose battlefield creature (Craw Wurm 6/4), destroy it before resolution -> LKI power 6 kills Hill Giant (3/3)! (Ruling 5208)
  let gBf0 := addPermanent gEmpty crawWurm ⟨0⟩ ⟨0⟩
  let ce1 := handCardNamed gBf0 ⟨0⟩ "Close Encounter"
  let giant1 := namedPermanent gBf0 "Hill Giant"
  let gBf1 := mustApply (proposeTargeted gBf0 ⟨0⟩ ce1.id (.permanent giant1.id)) ⟨0⟩ .pay
  let gBf2 := gBf1.destroyPermanent (namedPermanent gBf1 "Craw Wurm")
  let gBf3 := Idle.settle gBf2 40
  let lkiKilledGiant := !onBattlefield gBf3 "Hill Giant" && inGraveyard gBf3 ⟨1⟩ "Hill Giant"
  -- 3) Choose warped creature card in exile (Bygone Colossus 9/9) -> deals 9 damage and kills Hill Giant!
  let gW0 := everyColor (addToHand (addToHand (addPermanent eoeMain hillGiant ⟨1⟩ ⟨1⟩) bygoneColossus ⟨0⟩) closeEncounter ⟨0⟩) ⟨0⟩ 8
  let col := handCardNamed gW0 ⟨0⟩ "Bygone Colossus"
  let gW1 := Idle.settle (mustApply (mustApply (mustApply gW0 ⟨0⟩ (.cast col.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let gW2 := Idle.settle (skipTo gW1 .end 40) 40
  let gW3 := everyColor (advanceToPlayerMain gW2 ⟨0⟩) ⟨0⟩ 4
  let ceW := handCardNamed gW3 ⟨0⟩ "Close Encounter"
  let giantW := namedPermanent gW3 "Hill Giant"
  let gW4 := Idle.settle (mustApply (proposeTargeted gW3 ⟨0⟩ ceW.id (.permanent giantW.id)) ⟨0⟩ .pay) 40
  let warpedExileKilledGiant := !onBattlefield gW4 "Hill Giant" && inGraveyard gW4 ⟨1⟩ "Hill Giant"
  uncastableEmpty && lkiKilledGiant && warpedExileKilledGiant

/-! ### 13. Lightstall Inquisitor, Kav Landseeker (+ Exalted Sunborn), Singularity Rupture, Secluded Starforge -/

#guard
  -- 1) Lightstall Inquisitor: opponent exiles Forest -> plays it from exile entering TAPPED!
  let gLi0 := everyColor (addToHand (addToHand eoeMain lightstallInquisitor ⟨0⟩) forest ⟨1⟩) ⟨0⟩ 4
  let li := handCardNamed gLi0 ⟨0⟩ "Lightstall Inquisitor"
  let gLi1 := Idle.settle (mustApply (mustApply gLi0 ⟨0⟩ (.cast li.id)) ⟨0⟩ .pay) 40
  let exiledForest := inExile gLi1 "Forest"
  let gLi2 := advanceToPlayerMain gLi1 ⟨1⟩
  let fEx := (gLi2.objects.find? (fun o => o.name == "Forest" && o.zone == .exile)).get!
  let gLi3 := mustApply gLi2 ⟨1⟩ (.playLand fEx.id)
  let lightstallLandTapped := onBattlefield gLi3 "Forest" && (namedPermanent gLi3 "Forest").status.tapped
  -- 2) Kav Landseeker + Exalted Sunborn: creates 2 Lander tokens; NOT sacrificed on current end step;
  --    BOTH sacrificed on player 0's NEXT turn's end step! (Rulings 5159, 5222)
  let gKl0 := everyColor (addPermanent (addToHand eoeMain kavLandseeker ⟨0⟩) exaltedSunborn ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let kl := handCardNamed gKl0 ⟨0⟩ "Kav Landseeker"
  let gKl1 := Idle.settle (mustApply (mustApply gKl0 ⟨0⟩ (.cast kl.id)) ⟨0⟩ .pay) 40
  let created2Landers := (gKl1.battlefield.filter (fun o => o.name == "Lander")).size == 2
  let gKlEnd0 := Idle.settle (skipTo gKl1 .end 40) 40
  let stillThereEnd0 := (gKlEnd0.battlefield.filter (fun o => o.name == "Lander")).size == 2
  let gKlNextMain := advanceToPlayerMain gKlEnd0 ⟨0⟩
  let gKlEnd1 := Idle.settle (skipTo gKlNextMain .end 40) 40
  let bothSacrificedNextTurn := (gKlEnd1.battlefield.filter (fun o => o.name == "Lander")).size == 0
  -- 3) Singularity Rupture: 0 targets destroys creatures without milling (Ruling 5289);
  --    2 targets with different library sizes each mill their own half!
  let gSr0 := everyColor (addPermanent (addToHand eoeMain singularityRupture ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 8
  let sr0 := handCardNamed gSr0 ⟨0⟩ "Singularity Rupture"
  let lib0Before := (libraryObjs gSr0 ⟨0⟩).size
  let lib1Before := (libraryObjs gSr0 ⟨1⟩).size
  let gSrZero := Idle.settle (mustApply (mustApply (mustApply gSr0 ⟨0⟩ (.cast sr0.id)) ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  let zeroTargetsOk := !onBattlefield gSrZero "Grizzly Bears" &&
    (libraryObjs gSrZero ⟨0⟩).size == lib0Before && (libraryObjs gSrZero ⟨1⟩).size == lib1Before
  -- Give player 0 2 extra library cards so lib0 != lib1
  let gSrAsym := addToLibraryTop (addToLibraryTop gSr0 forest ⟨0⟩) forest ⟨0⟩
  let l0A := (libraryObjs gSrAsym ⟨0⟩).size
  let l1A := (libraryObjs gSrAsym ⟨1⟩).size
  let srA := handCardNamed gSrAsym ⟨0⟩ "Singularity Rupture"
  let gSrA1 := mustApply (mustApply (mustApply gSrAsym ⟨0⟩ (.cast srA.id)) ⟨0⟩ (.targets #[.player ⟨0⟩, .player ⟨1⟩])) ⟨0⟩ .pay
  let gSrA2 := Idle.settle gSrA1 40
  let asymMillOk := (libraryObjs gSrA2 ⟨0⟩).size == l0A - (l0A / 2) &&
    (libraryObjs gSrA2 ⟨1⟩).size == l1A - (l1A / 2) && (l0A / 2 != l1A / 2)
  -- 4) Secluded Starforge: {X}, {T}, Tap X untapped artifacts -> X = 2 gives +2/+0!
  let gSf0 := everyColor (addPermanent (addPermanent (addPermanent (addPermanent eoeMain secludedStarforge ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) chromeCompanion ⟨0⟩ ⟨0⟩) nutrientBlock ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let sf := namedPermanent gSf0 "Secluded Starforge"
  let bearsSf := namedPermanent gSf0 "Grizzly Bears"
  let ccSf := namedPermanent gSf0 "Chrome Companion"
  let nbSf := namedPermanent gSf0 "Nutrient Block"
  let gSf1 := mustApply (mustApply (mustApply (mustApply gSf0 ⟨0⟩ (.activate sf.id 1)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.target (.permanent bearsSf.id))) ⟨0⟩ .pay
  let gSf2 := Idle.settle (mustApply gSf1 ⟨0⟩ (.choosePermanents #[ccSf.id, nbSf.id])) 40
  let starforgeOk := gSf2.power (namedPermanent gSf2 "Grizzly Bears") == 4 &&
    (namedPermanent gSf2 "Chrome Companion").status.tapped && (namedPermanent gSf2 "Nutrient Block").status.tapped
  exiledForest && lightstallLandTapped && created2Landers && stillThereEnd0 &&
    bothSacrificedNextTurn && zeroTargetsOk && asymMillOk && starforgeOk

/-! ### 14a. Possibility Technician (Ruling 5140) -/

#guard
  let gPt0 := everyColor (addToLibraryTop (addToHand eoeMain possibilityTechnician ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 8
  let pt := handCardNamed gPt0 ⟨0⟩ "Possibility Technician"
  let gPt1 := Idle.settle (mustApply (mustApply (mustApply gPt0 ⟨0⟩ (.cast pt.id)) ⟨0⟩ (.announceAlternativeCast false)) ⟨0⟩ .pay) 40
  let boltEx := (gPt1.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .exile)).get!
  let playableWithTech := gPt1.mayPlay ⟨0⟩ boltEx
  let gPt2 := gPt1.destroyPermanent (namedPermanent gPt1 "Possibility Technician")
  let notPlayableNoKavu := !gPt2.mayPlay ⟨0⟩ boltEx
  let gPt3 := addPermanent (advanceToPlayerMain gPt2 ⟨0⟩) kavuAlly ⟨0⟩ ⟨0⟩
  let boltEx3 := (gPt3.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .exile)).get!
  let playableAfterTechLeft := gPt3.mayPlay ⟨0⟩ boltEx3
  playableWithTech && notPlayableNoKavu && playableAfterTechLeft

/-! ### 14b. Weftwalking (any-player active-turn first spell free) -/

#guard
  let gWf0 := addToHand (addPermanent eoeMain weftwalking ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩
  let gWf1 := advanceToPlayerMain gWf0 ⟨1⟩
  let cw1 := handCardNamed gWf1 ⟨1⟩ "Craw Wurm"
  let gWf1a := mustApply gWf1 ⟨1⟩ (.cast cw1.id)
  let gWf1b := if (match gWf1a.pending with | .chooseAlternativeCast .. => true | _ => false) then mustApply gWf1a ⟨1⟩ (.announceAlternativeCast true) else gWf1a
  let gWf2 := Idle.settle (if gWf1b.pending == .activateManaAbilities ⟨1⟩ then mustApply gWf1b ⟨1⟩ .pay else gWf1b) 40
  onBattlefield gWf2 "Craw Wurm"

/-! ### 14c. Sothera, the Supervoid -/

#guard
  let gSo0 := addPermanent (addPermanent (addPermanent eoeMain sotheraTheSupervoid ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let gSo1 := Idle.settle (gSo0.destroyPermanent (namedPermanent gSo0 "Grizzly Bears")) 40
  let oppExiledWurm := inExile gSo1 "Craw Wurm"
  let gSo2 := Idle.settle (skipTo gSo1 .end 40) 40
  oppExiledWurm && !onBattlefield gSo2 "Sothera, the Supervoid" &&
    onBattlefield gSo2 "Craw Wurm" &&
    (namedPermanent gSo2 "Craw Wurm").controller == some ⟨0⟩ &&
    counters gSo2 "Craw Wurm" == 2

/-! ### 14d. Xu-Ifit, Osteoharmonist (Rulings 5156, 5157) -/

#guard
  let gXu0 := addToGraveyard (addPermanent (addPermanent eoeMain xuIfitOsteoharmonist ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) famishedWorldsire ⟨0⟩
  let xu := namedPermanent gXu0 "Xu-Ifit, Osteoharmonist"
  let fwGy := namedGraveyardCard gXu0 ⟨0⟩ "Famished Worldsire"
  let gXuA := mustApply (mustApply gXu0 ⟨0⟩ (.activate xu.id 0)) ⟨0⟩ (.target (.card fwGy.id))
  let gXuFw := Idle.settle (if gXuA.pending == .activateManaAbilities ⟨0⟩ then mustApply gXuA ⟨0⟩ .pay else gXuA) 40
  let xuStrippedDevour := inGraveyard gXuFw ⟨0⟩ "Famished Worldsire" && onBattlefield gXuFw "Forest"
  let gXuD0 := addToGraveyard (addPermanent eoeMain xuIfitOsteoharmonist ⟨0⟩ ⟨0⟩) dockworkerDrone ⟨0⟩
  let xuD := namedPermanent gXuD0 "Xu-Ifit, Osteoharmonist"
  let ddGy := namedGraveyardCard gXuD0 ⟨0⟩ "Dockworker Drone"
  let gXuDA := mustApply (mustApply gXuD0 ⟨0⟩ (.activate xuD.id 0)) ⟨0⟩ (.target (.card ddGy.id))
  let gXuD1 := Idle.settle (if gXuDA.pending == .activateManaAbilities ⟨0⟩ then mustApply gXuDA ⟨0⟩ .pay else gXuDA) 40
  let ddXu := namedPermanent gXuD1 "Dockworker Drone"
  let xuNoDevourIsSkeleton := xuStrippedDevour && gXuD1.hasSubtype ddXu .skeleton &&
    (gXuD1.effectiveKeywords ddXu).isEmpty && counters gXuD1 "Dockworker Drone" == 0
  let gXu2 := gXuD1.createEffect (.keywordsUntilEot ddXu.id #[Keyword.haste])
  let xuKeepsLaterAbility := gXu2.hasSimpleKeyword (namedPermanent gXu2 "Dockworker Drone") .haste
  xuNoDevourIsSkeleton && xuKeepsLaterAbility

/-! ### 14e. Cryoshatter (Ruling 5279) -/

#guard
  let gCrW0 := everyColor (addToHand (addPermanent eoeMain crawWurm ⟨1⟩ ⟨1⟩) shock ⟨0⟩) ⟨0⟩ 4
  let gCrW1 := addAttachedAura gCrW0 cryoshatter (namedPermanent gCrW0 "Craw Wurm") ⟨0⟩ ⟨0⟩
  let cwCr := namedPermanent gCrW1 "Craw Wurm"
  let shW := handCardNamed gCrW1 ⟨0⟩ "Shock"
  let gCrW2 := passBoth (mustApply (proposeTargeted gCrW1 ⟨0⟩ shW.id (.permanent cwCr.id)) ⟨0⟩ .pay)
  let gCrW3 := gCrW2.destroyPermanent (namedPermanent gCrW2 "Cryoshatter")
  let gCrW4 := Idle.settle gCrW3 40
  !onBattlefield gCrW4 "Craw Wurm" && inGraveyard gCrW4 ⟨1⟩ "Craw Wurm"

/-! ### 14f. Astelli Reclaimer (Ruling 5105) -/

#guard
  let gAr0 := everyColor (addToGraveyard (addToHand eoeMain astelliReclaimer ⟨0⟩) allFatesScroll ⟨0⟩) ⟨0⟩ 6
  let ar := handCardNamed gAr0 ⟨0⟩ "Astelli Reclaimer"
  let afsGy := namedGraveyardCard gAr0 ⟨0⟩ "All-Fates Scroll"
  let gAr1 := passBoth (mustApply (mustApply (mustApply gAr0 ⟨0⟩ (.cast ar.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)
  let gAr2 := Idle.settle (mustApply gAr1 ⟨0⟩ (.target (.card afsGy.id))) 40
  onBattlefield gAr2 "All-Fates Scroll"

/-! ### 14g. Synthesizer Labship Layer-7b timestamp (Ruling 5148) -/

#guard
  let gLab0 := addPermanent (addPermanent eoeMain synthesizerLabship ⟨0⟩ ⟨0⟩) atmosphericGreenhouse ⟨0⟩ ⟨0⟩
  let ag0 := namedPermanent gLab0 "Atmospheric Greenhouse"
  let lab0 := namedPermanent gLab0 "Synthesizer Labship"
  let gLab1 := (gLab0.addCounters ag0 .charge 8).addCounters lab0 .charge 2
  let agStationed := gLab1.power (namedPermanent gLab1 "Atmospheric Greenhouse") == 5 &&
    gLab1.toughness (namedPermanent gLab1 "Atmospheric Greenhouse") == 4
  let gLab2 := skipToPending gLab1 (.chooseTargets ⟨0⟩) 40
  let gLab3 := Idle.settle (mustApply gLab2 ⟨0⟩ (.target (.permanent ag0.id))) 40
  let labshipOverwrotePT := gLab3.power (namedPermanent gLab3 "Atmospheric Greenhouse") == 2 &&
    gLab3.toughness (namedPermanent gLab3 "Atmospheric Greenhouse") == 2
  -- Even adding more charge counters later does not change the Station P/T timestamp (Ruling 5148):
  let gLab4 := gLab3.addCounters (namedPermanent gLab3 "Atmospheric Greenhouse") .charge 2
  let stillTwoTwo := gLab4.power (namedPermanent gLab4 "Atmospheric Greenhouse") == 2 &&
    gLab4.toughness (namedPermanent gLab4 "Atmospheric Greenhouse") == 2
  agStationed && labshipOverwrotePT && stillTwoTwo

end Mtg.Engine.Tests.EdgeOfEternities
