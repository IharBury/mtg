import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from PzaOracleTests.lean
/-!
# Teenage Mutant Ninja Turtles Source Material (PZA) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Teenage Mutant
Ninja Turtles Source Material* / *Borderless Source Material Cards* (PZA) is
recorded in `uniqueOracleRulings`. Full PZA catalog-to-ruling card-name coverage
and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for PZA rulings live in `Mtg.Engine.PzaOracleTests2`,
`Mtg.Engine.PzaOracleTests3`, and
`Mtg.Engine.Tests.TeenageMutantNinjaTurtlesSourceMaterial`.
-/

namespace Mtg.Engine.PzaRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6357
#guard uniquePzaOracleRulingCount == 73
#guard uniquePzaOracleRulings.all (fun r => (pzaRuling r.id).id == r.id)
#guard uniquePzaOracleRulings.all (fun r => r.sets.any (· == "pza"))
#guard (uniquePzaOracleRulings.filter (fun r => r.id ≥ 4119)).size == 52

end Mtg.Engine.PzaRulingTests.Part1

-- Merged from PzaOracleTests2.lean
/-
# Engine behavior for Teenage Mutant Ninja Turtles Source Material (PZA) judge rulings (part 2)

Live `Game` checks for official Gatherer PZA Oracle rulings (`4119–4142` and
shared rulings `159`, `3925`, `2009`, `2010`):
- `Teleportation Circle` (`159`, `3925`): end-step flicker creates a new object
  (Auras go to graveyard, Equipment unattaches, counters cease to exist) and
  flickered tokens cease to exist without returning.
- `Trouble in Pairs` (`4119–4124`): opponent extra turns created by a spell are
  skipped when they would begin (unless Trouble in Pairs left before then);
  triggering multiple times per turn across draw/cast/attack, across extra
  combat phases, when entering after the opponent's first draw/cast, and
  counting countered spells.
- `Cytoplast Manipulator` (`4125–4126`): control persists if the creature loses
  counters, stops being a creature, or Cytoplast Manipulator untaps; does
  nothing if Cytoplast Manipulator leaves the battlefield before resolution.
- `Ashcoat of the Shadow Swarm` (`4127–4128`): X is locked in at attack/block
  resolution; end-step mill 4 may return Rats freshly milled by this ability.
- `Plague of Vermin` (`4129–4133`): N-player repeated pass ending only after
  all N players in sequence starting with caster pay 0, life total cap,
  immediate life reduction & separate life-loss events, simultaneous token
  creation, and Two-Headed Giant per-teammate payment with shared team life.
- `All Will Be One` (`4134–4135`): triggers on spells/abilities, ETB counters,
  and infect/toxic combat damage; simultaneous toxic creatures dealing combat
  damage to one player trigger once for the combined total.
- `Silverclad Ferocidons` (`4136–4137`, `2009`, `2010`): simultaneous lethal
  damage destroys opponent creatures via SBA before sacrifice choice; APNAP
  choices visible to later opponents followed by simultaneous sacrifice;
  multi-blocker enrage triggers once and still resolves after lethal damage.
- `Doubling Season` (`4138–4142`): doubled tokens retain tapped-and-attacking
  riders, ETB counters double, planeswalkers enter with double loyalty while
  `+N` loyalty activation costs don't double, Battles enter with double defense
  counters, and 2/3 Doubling Seasons scale 4x/8x.
-/

namespace Mtg.Engine.PzaRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def pzaMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def threePlayerPzaMain : Game :=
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

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

/-- Advance idle actions until `g.step == s` and `g.activePlayer == p`. -/
private def skipToPlayerStep (g : Game) (p : PlayerId) (s : Step) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over then g
    else if g.step == s && g.activePlayer == p && g.pending == .none then g
    else skipToPlayerStep (applyIdle g) p s n

/-- Pass priority around the table until `g.pending != .none` (or fuel runs out). -/
private def passUntilPending (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else passUntilPending (mustApply g g.priority .pass) n

/-- Advance into the declare-attackers prompt (stopping right at `Pending.declareAttackers`). -/
private def toDeclareAttackers (g : Game) : Game :=
  passBoth (skipTo g .beginningOfCombat 80)

private def soldierTokenDef : CardDef :=
  fromOracle [
    "Soldier",
    "{W}",
    "Creature — Soldier",
    "1/1"
  ]

private def ratTokenSpec : TokenSpec :=
  TokenSpec.creature #[.rat] 1 1 (ColorSet.singleton .black)

private def extraTurnSpell : CardDef :=
  fromOracle [
    "Time Step",
    "{1}{U}",
    "Sorcery",
    "Take an extra turn after this one."
  ]

private def drawOneSpell : CardDef :=
  fromOracle [
    "Quick Draw",
    "{U}",
    "Instant",
    "Draw a card."
  ]

private def counterspellFixture : CardDef :=
  fromOracle [
    "Cancel Test",
    "{U}",
    "Instant",
    "Counter target spell."
  ]

private def extraCombatSpell : CardDef :=
  fromOracle [
    "Extra Assault",
    "{R}",
    "Sorcery",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

private def removeCountersSpell : CardDef :=
  fromOracle [
    "Cleanse Counters",
    "{W}",
    "Instant",
    "Remove all counters from target creature."
  ]

private def simpleRat : CardDef :=
  fromOracle [
    "Sewer Rat",
    "{B}",
    "Creature — Rat",
    "1/1"
  ]

private def simpleAura : CardDef :=
  fromOracle [
    "Test Blessing",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

private def lifeLossWatcher : CardDef :=
  fromOracle [
    "Pain Counter",
    "{B}",
    "Enchantment",
    "Whenever you lose life, put a charge counter on this enchantment."
  ]

private def toxicOneCreature : CardDef :=
  fromOracle [
    "Mite Alpha",
    "{W}",
    "Creature — Phyrexian Mite",
    "1/1",
    "Toxic 1"
  ]

private def toxicTwoCreature : CardDef :=
  fromOracle [
    "Mite Beta",
    "{1}{W}",
    "Creature — Phyrexian Mite",
    "1/1",
    "Toxic 2"
  ]

private def infectTwoCreature : CardDef :=
  fromOracle [
    "Blight Runner",
    "{1}{B}",
    "Creature — Phyrexian",
    "2/2",
    "Infect"
  ]

private def pyroclasmFixture : CardDef :=
  fromOracle [
    "Sweep Two",
    "{1}{R}",
    "Sorcery",
    "Sweep Two deals 2 damage to each creature."
  ]

private def tappedAttackingTokenSpell : CardDef :=
  fromOracle [
    "Rush Summon",
    "{1}{W}",
    "Instant",
    "Create a 1/1 white Soldier creature token that's tapped and attacking."
  ]

private def testPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker",
    "{2}{W}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 3",
    "+1: You gain 1 life."
  ]

private def testBattle : CardDef :=
  { name := "Invasion of Testing"
    manaCost := { symbols := #[.generic 2, .colored .red] }
    types := #[.battle]
    subtypes := #[.siege]
    defense := some 4 }

private def destroyEnchantmentSpell : CardDef :=
  fromOracle [
    "Disenchant Test",
    "{1}{W}",
    "Instant",
    "Destroy target enchantment."
  ]

private def putTwoCountersSpell : CardDef :=
  fromOracle [
    "Grow Two",
    "{G}",
    "Instant",
    "Put two +1/+1 counters on target creature."
  ]

/-! ## Shared `159`, `3925` — `Teleportation Circle` (flicker resets object, drops Aura/Equipment/counters; tokens vanish) -/

#guard (pzaRuling 159).comment.contains "If a token is exiled this way"
#guard (pzaRuling 3925).comment.contains "considered a new object"

#guard
  -- 3925: End-step flicker of an equipped, enchanted creature with a +1/+1 counter drops the Aura
  -- to graveyard, unattaches the Equipment on battlefield, removes the counter, and yields a new ObjectId.
  let g0 := addPermanent (addPermanent pzaMain teleportationCircle ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 shadowspear ⟨0⟩ ⟨0⟩
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let g0 := addAttachedAura g0 simpleAura bear0 ⟨0⟩ ⟨0⟩
  let g0 := equip g0 "Shadowspear" "Grizzly Bears"
  let g0 := plusOnes g0 "Grizzly Bears" 1
  let bearOldId := (namedPermanent g0 "Grizzly Bears").id
  let gEnd := passBoth (skipTo g0 .postcombatMain 40)
  let gTargeted :=
    match gEnd.pending with
    | .chooseTargets p => mustApply gEnd p (.target (.permanent bearOldId))
    | _ => gEnd
  let gDone := Idle.settle gTargeted 30
  let bearNew := namedPermanent gDone "Grizzly Bears"
  let spearAfter := namedPermanent gDone "Shadowspear"
  bearNew.id != bearOldId &&
    bearNew.status.plusOnePlusOne == 0 &&
    inGraveyard gDone ⟨0⟩ "Test Blessing" &&
    onBattlefield gDone "Shadowspear" &&
    spearAfter.attachedTo.isNone

#guard
  -- 159: Flickering a token with Teleportation Circle causes it to cease to exist and not return.
  let g0 := addPermanent pzaMain teleportationCircle ⟨0⟩ ⟨0⟩
  let (g0, tok) := g0.createToken ⟨0⟩ soldierTokenDef
  let gEnd := passBoth (skipTo g0 .postcombatMain 40)
  let gTargeted :=
    match gEnd.pending with
    | .chooseTargets p => mustApply gEnd p (.target (.permanent tok.id))
    | _ => gEnd
  let gDone := Idle.settle gTargeted 30
  !onBattlefield gDone "Soldier"

/-! ## `4119–4124` — `Trouble in Pairs` (extra-turn skip & leave-before-begin; multi-trigger; extra combat; late entry; countered spell) -/

#guard (pzaRuling 4119).comment.contains "turn created by a spell or ability"
#guard (pzaRuling 4120).comment.contains "not skipped until they would begin"
#guard (pzaRuling 4121).comment.contains "total of three times"
#guard (pzaRuling 4122).comment.contains "extra combat phases"
#guard (pzaRuling 4123).comment.contains "doesn't have to be on the battlefield to see the first"
#guard (pzaRuling 4124).comment.contains "still counts spells that were countered"

#guard
  -- 4119–4120: Opponent casts an extra-turn spell while Trouble in Pairs is on the battlefield.
  -- (a) Keeping Trouble in Pairs skips the opponent's extra turn so P0 takes the next turn.
  -- (b) Destroying Trouble in Pairs before the extra turn would begin lets P1 take their extra turn!
  let g0 := addPermanent pzaMain troubleInPairs ⟨0⟩ ⟨0⟩
  let gP1 := skipToPlayerStep g0 ⟨1⟩ .precombatMain 80
  let gP1 := everyColor (emptyHand gP1 ⟨1⟩) ⟨1⟩ 6
  let gExtra := resolved (castFra gP1 extraTurnSpell [] ⟨1⟩)
  let extraQueued := gExtra.extraTurns.size == 1
  -- (a) Trouble in Pairs stays -> next turn belongs to P0 (P1's extra turn was skipped!)
  let gNextKeep := skipTo (skipTo gExtra .end 40 |> passBoth) .precombatMain 80
  let skippedOk := gNextKeep.activePlayer == ⟨0⟩ && gNextKeep.extraTurns.isEmpty
  -- (b) Trouble in Pairs leaves before end of turn -> P1 takes their extra turn!
  let tipId := (namedPermanent gExtra "Trouble in Pairs").id
  let gPassToP0 := mustApply gExtra ⟨1⟩ .pass
  let gNoTip := resolved (castFra (everyColor gPassToP0 ⟨0⟩ 6) destroyEnchantmentSpell [.target (.permanent tipId)] ⟨0⟩)
  let gNextGone := skipTo (skipTo gNoTip .end 40 |> passBoth) .precombatMain 80
  let allowedAfterLeave := gNextGone.activePlayer == ⟨1⟩
  extraQueued && skippedOk && allowedAfterLeave

#guard
  -- 4121: On P1's turn, P1 draws their 2nd card, casts their 2nd spell, AND attacks P0 with
  -- two creatures -> Trouble in Pairs triggers 3 separate times (P0 draws 3 cards).
  let g0 := addPermanent pzaMain troubleInPairs ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let gP1 := skipToPlayerStep g0 ⟨1⟩ .precombatMain 80
  let gP1 := everyColor (emptyHand gP1 ⟨0⟩) ⟨1⟩ 10
  let h0 := handSize gP1 ⟨0⟩
  -- 1st spell draws P1's 2nd card of the turn (draw step was 1st!) -> Trouble in Pairs triggers #1 (hand -> 1)
  let g1 := resolved (castFra gP1 drawOneSpell [] ⟨1⟩)
  let afterSecondDraw := handSize g1 ⟨0⟩ == h0 + 1
  -- 2nd spell cast by P1 -> Trouble in Pairs triggers #2 (hand -> 2)
  let g2 := resolved (castFra g1 grizzlyBears [] ⟨1⟩)
  let afterSecondSpell := handSize g2 ⟨0⟩ == h0 + 2
  -- P1 attacks P0 with 2 creatures -> Trouble in Pairs triggers #3 (hand -> 3)
  let gAtk := toDeclareAttackers g2
  let bearId := (gAtk.battlefield.find? (fun o => o.name == "Grizzly Bears" && !o.status.summoningSick)).get!.id
  let giantId := (namedPermanent gAtk "Hill Giant").id
  let g3 := Idle.settle (mustApply gAtk ⟨1⟩ (.declareAttackers #[bearId, giantId])) 30
  let afterTwoAtk := handSize g3 ⟨0⟩ == h0 + 3
  afterSecondDraw && afterSecondSpell && afterTwoAtk

#guard
  -- 4122: Opponent attacks P0 with 2+ creatures twice in the same turn (extra combat phase)
  -- -> Trouble in Pairs triggers EACH time (2 draws).
  let g0 := addPermanent pzaMain troubleInPairs ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let gP1 := skipToPlayerStep g0 ⟨1⟩ .precombatMain 80
  let gP1 := toDeclareAttackers (everyColor (emptyHand gP1 ⟨0⟩) ⟨1⟩ 10)
  let bearId := (namedPermanent gP1 "Grizzly Bears").id
  let giantId := (namedPermanent gP1 "Hill Giant").id
  let h0 := handSize gP1 ⟨0⟩
  -- Combat 1: attack with 2 creatures -> draw #1
  let g1 := Idle.settle (mustApply gP1 ⟨1⟩ (.declareAttackers #[bearId, giantId])) 30
  let afterC1 := handSize g1 ⟨0⟩ == h0 + 1
  -- Postcombat main: cast extra combat spell (only 1st spell this turn!) -> extra combat phase
  let gPost := skipTo g1 .postcombatMain 40
  let gExtra := resolved (castFra gPost extraCombatSpell [] ⟨1⟩)
  let gAtk2 := toDeclareAttackers gExtra
  let g2 := Idle.settle (mustApply gAtk2 ⟨1⟩ (.declareAttackers #[bearId, giantId])) 30
  let afterC2 := handSize g2 ⟨0⟩ == h0 + 2
  afterC1 && afterC2

#guard
  -- 4123 & 4124: Opponent's 1st spell is countered AND Trouble in Pairs enters AFTER their 1st
  -- draw and 1st spell -> Trouble in Pairs STILL triggers on their 2nd draw and 2nd spell!
  let gP1 := skipToPlayerStep pzaMain ⟨1⟩ .precombatMain 80
  let gP1 := everyColor (everyColor (emptyHand gP1 ⟨0⟩) ⟨0⟩ 6) ⟨1⟩ 10
  -- P1 casts 1st spell (Grizzly Bears); P0 counters it before Trouble in Pairs is on battlefield
  let gCast1 := castFra gP1 grizzlyBears [] ⟨1⟩
  let spell1Id := gCast1.stack.back!.objectId
  let gPassToP0 := mustApply gCast1 ⟨1⟩ .pass
  let gCountered := resolved (castFra gPassToP0 counterspellFixture [.target (.card spell1Id)] ⟨0⟩)
  -- Now put Trouble in Pairs onto battlefield under P0's control (after P1's 1st draw and 1st spell!)
  let gTip := addPermanent (emptyHand gCountered ⟨0⟩) troubleInPairs ⟨0⟩ ⟨0⟩
  let h0 := handSize gTip ⟨0⟩
  -- P1 casts 2nd spell (Quick Draw, which ALSO draws P1's 2nd card of the turn!) -> 2 triggers (2nd spell + 2nd draw)!
  let gDone := resolved (castFra gTip drawOneSpell [] ⟨1⟩)
  handSize gDone ⟨0⟩ == h0 + 2

/-! ## `4125–4126` — `Cytoplast Manipulator` (control persistence & leave-before-resolve) -/

#guard (pzaRuling 4125).comment.contains "doesn't end if the creature loses all its +1/+1 counters"
#guard (pzaRuling 4126).comment.contains "leaves the battlefield before it resolves"

#guard
  -- 4125: Stealing a creature with a +1/+1 counter persists if counters are removed, if it stops
  -- being a creature, and if Cytoplast Manipulator untaps; ends when Manipulator leaves battlefield.
  let g0 := addPermanent (everyColor pzaMain ⟨0⟩ 10) cytoplastManipulator ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (plusOnes g0 "Cytoplast Manipulator" 2) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := plusOnes g0 "Grizzly Bears" 1
  let manipId := (namedPermanent g0 "Cytoplast Manipulator").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate manipId 0)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) 20
  let stolen := g1.controllerOf (namedPermanent g1 "Grizzly Bears") == some ⟨0⟩
  -- Remove all counters from stolen creature -> STILL controlled by P0
  let g2 := resolved (castFra g1 removeCountersSpell [.target (.permanent bearId)] ⟨0⟩)
  let afterNoCounters := (namedPermanent g2 "Grizzly Bears").status.plusOnePlusOne == 0 &&
    g2.controllerOf (namedPermanent g2 "Grizzly Bears") == some ⟨0⟩
  -- Turn stolen creature into noncreature -> STILL controlled by P0
  let g3 := g2.createEffect (.notACreature bearId)
  let afterNonCreature := !g3.isCreature (namedPermanent g3 "Grizzly Bears") &&
    g3.controllerOf (namedPermanent g3 "Grizzly Bears") == some ⟨0⟩
  -- Untap Cytoplast Manipulator -> STILL controlled by P0
  let g4 := g3.untapPermanent (namedPermanent g3 "Cytoplast Manipulator")
  let afterUntap := !(namedPermanent g4 "Cytoplast Manipulator").status.tapped &&
    g4.controllerOf (namedPermanent g4 "Grizzly Bears") == some ⟨0⟩
  -- Destroy Cytoplast Manipulator -> control returns to P1
  let g5 := resolved (castFra g4 lightningBolt [.target (.permanent manipId)] ⟨0⟩)
  let returnedAfterLeave := !onBattlefield g5 "Cytoplast Manipulator" &&
    g5.controllerOf (namedPermanent g5 "Grizzly Bears") == some ⟨1⟩
  stolen && afterNoCounters && afterNonCreature && afterUntap && returnedAfterLeave

#guard
  -- 4126: If Cytoplast Manipulator leaves the battlefield before its control-gain ability resolves,
  -- the ability does nothing and P1 keeps control of the target creature.
  let g0 := addPermanent (everyColor pzaMain ⟨0⟩ 10) cytoplastManipulator ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (plusOnes g0 "Cytoplast Manipulator" 2) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := plusOnes g0 "Grizzly Bears" 1
  let manipId := (namedPermanent g0 "Cytoplast Manipulator").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let gAct := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate manipId 0)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay
  -- In response, bolt Cytoplast Manipulator (2/2) so it dies before its ability resolves
  let gDone := resolved (castFra gAct lightningBolt [.target (.permanent manipId)] ⟨0⟩)
  !onBattlefield gDone "Cytoplast Manipulator" &&
    gDone.controllerOf (namedPermanent gDone "Grizzly Bears") == some ⟨1⟩

/-! ## `4127–4128` — `Ashcoat of the Shadow Swarm` (X locked at resolution; end-step mill can return milled Rats) -/

#guard (pzaRuling 4127).comment.contains "value of X is locked in as the first ability resolves"
#guard (pzaRuling 4128).comment.contains "may choose Rat creature cards milled with this ability"

#guard
  -- 4127: Ashcoat + 1 Sewer Rat (2 Rats total). Ashcoat attacks -> Sewer Rat gets +2/+2 (becomes 3/3).
  -- Killing Ashcoat afterwards does NOT shrink Sewer Rat (X=2 stays locked in!).
  let g0 := addPermanent (addPermanent (everyColor pzaMain ⟨0⟩ 6) ashcoatOfTheShadowSwarm ⟨0⟩ ⟨0⟩) simpleRat ⟨0⟩ ⟨0⟩
  let gAtk := toDeclareAttackers g0
  let ashId := (namedPermanent gAtk "Ashcoat of the Shadow Swarm").id
  let g1 := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[ashId])) 20
  let pumpedTo3 := power g1 "Sewer Rat" == 3 && toughness g1 "Sewer Rat" == 3
  -- Now add another Rat (3 Rats total) and kill Ashcoat -> Sewer Rat STILL has +2/+2 (3/3)!
  let g2 := resolved (castFra (addPermanent g1 simpleRat ⟨0⟩ ⟨0⟩) pathToExile [.target (.permanent ashId)] ⟨0⟩)
  let still3 := (g2.battlefield.filter (·.name == "Sewer Rat")).any (fun o => g2.power o == 3 && g2.toughness o == 3)
  pumpedTo3 && still3

#guard
  -- 4128: At beginning of end step, accept milling 4 cards (top 4 include 2 Sewer Rats) ->
  -- return both freshly milled Rat creature cards to hand!
  let g0 := addPermanent pzaMain ashcoatOfTheShadowSwarm ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 mountain ⟨0⟩) simpleRat ⟨0⟩) mountain ⟨0⟩) simpleRat ⟨0⟩
  let gEnd := passBoth (skipTo g0 .postcombatMain 40)
  let gRes := passBoth gEnd
  let gAcc :=
    match gRes.pending with
    | .resolutionChoice .. => mustApply gRes ⟨0⟩ .accept
    | _ => gRes
  let gDone :=
    match gAcc.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      Idle.settle (mustApply gAcc ⟨0⟩ (.choosePermanents spec.candidates)) 20
    | _ => Idle.settle gAcc 20
  ((gDone.handObjects ⟨0⟩).filter (·.name == "Sewer Rat")).size == 2

/-! ## `4129–4133` — `Plague of Vermin` (multi-pass N-player loop, life cap, separate losses, simultaneous tokens, 2HG) -/

#guard (pzaRuling 4129).comment.contains "all N players in sequence (starting with you)"
#guard (pzaRuling 4130).comment.contains "equal to or less than that player's life total"
#guard (pzaRuling 4131).comment.contains "three separate instances of losing life"
#guard (pzaRuling 4132).comment.contains "All the tokens enter at the same time"
#guard (pzaRuling 4133).comment.contains "Two-Headed Giant"

#guard
  -- 4129, 4130, 4131, 4132: 3-player game!
  -- Pass 1: P0 declines (0), P1 pays 2, P2 declines (0) — process continues!
  -- Pass 2: P0 (who declined on pass 1!) tries to pay 21 (>20, rejected per 4130!), then pays 1;
  --         P1 pays 1 (life immediately dropped to 18 on pass 1, now 17); P2 pays 1.
  -- Pass 3: P0 pays 1, P1 pays 1 (P1 paid 3 times -> 3 separate life-loss events -> Pain Counter = 3!), P2 declines (0).
  -- Pass 4: P0 declines (0), P1 declines (0), P2 declines (0) -> process stops!
  -- Totals: P0 paid 2 (2 Rats), P1 paid 4 (4 Rats), P2 paid 1 (1 Rat) — all created simultaneously!
  let g0 := addPermanent (everyColor threePlayerPzaMain ⟨0⟩ 10) lifeLossWatcher ⟨1⟩ ⟨1⟩
  let gCast := castFra g0 plagueOfVermin [] ⟨0⟩
  -- Pass priority around all 3 players to resolve Plague of Vermin
  let gRes := mustApply (mustApply (mustApply gCast ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  -- Pass 1: P0=0, P1=2, P2=0
  let p1 := mustApply gRes ⟨0⟩ .decline
  let p2 := mustApply p1 ⟨1⟩ (.chooseMode 2)
  let p1LifeAfterPass1 := life p2 ⟨1⟩ == 18
  let p3 := mustApply p2 ⟨2⟩ .decline
  -- Pass 2: P0 trying to pay 21 is rejected (4130); P0 pays 1, P1 pays 1, P2 pays 1
  let rejectOverpay := isErr (p3.apply ⟨0⟩ (.chooseMode 21))
  let p4 := mustApply p3 ⟨0⟩ (.chooseMode 1)
  let p5 := mustApply p4 ⟨1⟩ (.chooseMode 1)
  let p6 := mustApply p5 ⟨2⟩ (.chooseMode 1)
  -- Pass 3: P0 pays 1, P1 pays 1, P2 declines
  let p7 := mustApply p6 ⟨0⟩ (.chooseMode 1)
  let p8 := mustApply p7 ⟨1⟩ (.chooseMode 1)
  let p9 := mustApply p8 ⟨2⟩ .decline
  -- Pass 4: all 3 players decline in sequence starting with P0 -> stops and creates all tokens in one batch
  let p10 := mustApply p9 ⟨0⟩ .decline
  let p11 := mustApply p10 ⟨1⟩ .decline
  let gEnd := Idle.settle (mustApply p11 ⟨2⟩ .decline) 40
  let rats0 := ((gEnd.permanentsOf ⟨0⟩).filter (·.name == "Rat")).size
  let rats1 := ((gEnd.permanentsOf ⟨1⟩).filter (·.name == "Rat")).size
  let rats2 := ((gEnd.permanentsOf ⟨2⟩).filter (·.name == "Rat")).size
  -- 4131: P1 paid 3 separate times -> Pain Counter has 3 charge counters!
  let separateLosses := (namedPermanent gEnd "Pain Counter").status.charge == 3
  -- 4132: All 7 Rat token creation events share a single batchId (simultaneous entry!)
  let createdBatchIds := gEnd.events.filterMap fun e =>
    match e with
    | .rules _ (.zone (.created obj _)) _ b => if obj.name == "Rat" then b else none
    | _ => none
  let allSameBatch := createdBatchIds.size == 7 && createdBatchIds.all (· == createdBatchIds[0]!)
  p1LifeAfterPass1 && rejectOverpay &&
    life gEnd ⟨0⟩ == 18 && life gEnd ⟨1⟩ == 16 && life gEnd ⟨2⟩ == 19 &&
    rats0 == 2 && rats1 == 4 && rats2 == 1 &&
    separateLosses && allSameBatch

#guard
  -- 4133: Two-Headed Giant — P0 and teammate P1 BOTH get a chance to pay life; team life drops
  -- in between (30 -> 27 -> 25), and each teammate gets their own Rat tokens.
  let g0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let g0 := everyColor (emptyHand g0 ⟨0⟩) ⟨0⟩ 10
  let startLife := life g0 ⟨0⟩
  let gCast := castFra g0 plagueOfVermin [] ⟨0⟩
  -- Pass priority around the 2HG table until Plague of Vermin begins resolving
  let gRes := passUntilPending gCast 20
  -- Pass 1: P0 pays 3 (team life drops by 3 immediately!), P1 pays 2 (team life drops by 2 more!),
  -- P2 declines, P3 declines
  let s1 := mustApply gRes ⟨0⟩ (.chooseMode 3)
  let lifeAfterP0 := life s1 ⟨0⟩ == startLife - 3 && life s1 ⟨1⟩ == startLife - 3
  let s2 := mustApply s1 ⟨1⟩ (.chooseMode 2)
  let lifeAfterP1 := life s2 ⟨0⟩ == startLife - 5 && life s2 ⟨1⟩ == startLife - 5
  let s3 := mustApply s2 ⟨2⟩ .decline
  let s4 := mustApply s3 ⟨3⟩ .decline
  -- Pass 2: all 4 players decline -> done!
  let s5 := mustApply s4 ⟨0⟩ .decline
  let s6 := mustApply s5 ⟨1⟩ .decline
  let s7 := mustApply s6 ⟨2⟩ .decline
  let gEnd := Idle.settle (mustApply s7 ⟨3⟩ .decline) 40
  let rats0 := ((gEnd.permanentsOf ⟨0⟩).filter (·.name == "Rat")).size
  let rats1 := ((gEnd.permanentsOf ⟨1⟩).filter (·.name == "Rat")).size
  lifeAfterP0 && lifeAfterP1 && rats0 == 3 && rats1 == 2

/-! ## `4134–4135` — `All Will Be One` (spell/ETB/infect/toxic triggers; simultaneous toxic combines into 1 trigger) -/

#guard (pzaRuling 4134).comment.contains "toxic, infect, or wither"
#guard (pzaRuling 4135).comment.contains "ability triggers one time"

#guard
  -- 4134: All Will Be One triggers on: (a) a spell putting 2 +1/+1 counters on a creature (2 dmg),
  -- (b) a permanent entering with counters (Arcbound Ravager Modular 1 -> 1 dmg),
  -- (c) infect combat damage to a player (2 poison -> 2 dmg).
  let g0 := addPermanent (addPermanent (everyColor pzaMain ⟨0⟩ 10) allWillBeOne ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let life0 := life g0 ⟨1⟩
  -- (a) Grow Two puts 2 +1/+1 counters on Bear -> All Will Be One deals 2 to P1
  let g1 := passBoth (castFra g0 putTwoCountersSpell [.target (.permanent bearId)] ⟨0⟩)
  let g1 := Idle.settle (match g1.pending with
    | .chooseTargets p => mustApply g1 p (.target (.player ⟨1⟩))
    | _ => g1) 20
  let spellCountersOk := life g1 ⟨1⟩ == life0 - 2
  -- (b) Arcbound Ravager enters with 1 +1/+1 counter -> All Will Be One deals 1 more to P1
  let g2 := passBoth (castFra g1 arcboundRavager [] ⟨0⟩)
  let g2 := Idle.settle (match g2.pending with
    | .chooseTargets p => mustApply g2 p (.target (.player ⟨1⟩))
    | _ => g2) 20
  let etbCountersOk := life g2 ⟨1⟩ == life0 - 3
  -- (c) Infect 2/2 deals 2 combat damage to P1 (2 poison) -> All Will Be One deals 2 more to P1!
  let g3 := addPermanent g2 infectTwoCreature ⟨0⟩ ⟨0⟩
  let gAtk := toDeclareAttackers g3
  let infId := (namedPermanent gAtk "Blight Runner").id
  let g4 := mustApply gAtk ⟨0⟩ (.declareAttackers #[infId])
  let g4 := passBoth (mustApply (passBoth g4) ⟨1⟩ (.declareBlockers #[]))
  let g4 := Idle.settle (match g4.pending with
    | .chooseTargets p => mustApply g4 p (.target (.player ⟨1⟩))
    | _ => g4) 20
  let infectOk := (g4.player ⟨1⟩).poison == 2 && life g4 ⟨1⟩ == life0 - 5
  spellCountersOk && etbCountersOk && infectOk

#guard
  -- 4135: Two creatures with Toxic 1 and Toxic 2 deal combat damage to P1 simultaneously ->
  -- All Will Be One triggers ONCE for combined 3 damage (total life lost = 2 combat + 3 trigger = 5)!
  let g0 := addPermanent (addPermanent (addPermanent pzaMain allWillBeOne ⟨0⟩ ⟨0⟩) toxicOneCreature ⟨0⟩ ⟨0⟩) toxicTwoCreature ⟨0⟩ ⟨0⟩
  let gAtk := toDeclareAttackers g0
  let aId := (namedPermanent gAtk "Mite Alpha").id
  let bId := (namedPermanent gAtk "Mite Beta").id
  let life0 := life gAtk ⟨1⟩
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[aId, bId])
  let g2 := passBoth (mustApply (passBoth g1) ⟨1⟩ (.declareBlockers #[]))
  -- Exactly ONE All Will Be One trigger waiting/targeting (NOT two!)
  let onlyOneTrigger :=
    match g2.pending with
    | .chooseTargets _ => g2.waitingTriggers.isEmpty
    | _ => false
  let g3 := Idle.settle (match g2.pending with
    | .chooseTargets p => mustApply g2 p (.target (.player ⟨1⟩))
    | _ => g2) 20
  onlyOneTrigger && (g3.player ⟨1⟩).poison == 3 && life g3 ⟨1⟩ == life0 - 5

/-! ## `4136–4137` & shared `2009–2010` — `Silverclad Ferocidons` (SBA before sacrifice; APNAP simultaneous sacrifice; Enrage) -/

#guard (pzaRuling 4136).comment.contains "destroyed before that player chooses a permanent to sacrifice"
#guard (pzaRuling 4137).comment.contains "sacrificed at the same time"
#guard (pzaRuling 2009).comment.contains "enrage ability triggers only once"
#guard (pzaRuling 2010).comment.contains "leaves the battlefield before that ability resolves"

#guard
  -- 4136: Sweep Two deals 2 damage to Silverclad Ferocidons (8/5) and opponent's Grizzly Bears (2/2)
  -- simultaneously -> Bears dies via SBA BEFORE P1 chooses a permanent to sacrifice, leaving only Mountain!
  let g0 := addPermanent (addPermanent (addPermanent (everyColor pzaMain ⟨0⟩ 6) silvercladFerocidons ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) mountain ⟨1⟩ ⟨1⟩
  let g1 := Idle.settle (castFra g0 pyroclasmFixture [] ⟨0⟩) 30
  !onBattlefield g1 "Grizzly Bears" && !onBattlefield g1 "Mountain" && onBattlefield g1 "Silverclad Ferocidons"

#guard
  -- 4137: In a 3-player game on P1's turn, P0 controls Silverclad Ferocidons and bolts it:
  -- Active opponent P1 chooses first, then P2 chooses while P1's chosen permanent is STILL on the
  -- battlefield, and then BOTH chosen permanents are sacrificed simultaneously!
  let g0 := addPermanent (addPermanent (addPermanent threePlayerPzaMain silvercladFerocidons ⟨0⟩ ⟨0⟩) mountain ⟨1⟩ ⟨1⟩) forest ⟨1⟩ ⟨1⟩
  let g0 := addPermanent (addPermanent g0 island ⟨2⟩ ⟨2⟩) plains ⟨2⟩ ⟨2⟩
  -- Advance to P1's turn so P1 is active opponent and P2 is next opponent in turn order
  let gP1 := skipToPlayerStep g0 ⟨1⟩ .precombatMain 80
  let gP1 := everyColor gP1 ⟨0⟩ 6
  let feroId := (namedPermanent gP1 "Silverclad Ferocidons").id
  -- P1 and P2 pass priority around to P0, who bolts Ferocidons
  let gPassToP0 := mustApply (mustApply gP1 ⟨1⟩ .pass) ⟨2⟩ .pass
  let gCast := castFra gPassToP0 lightningBolt [.target (.permanent feroId)] ⟨0⟩
  -- Resolve Bolt, then resolve Enrage trigger -> P1 is prompted first!
  let gBoltRes := mustApply (mustApply (mustApply gCast ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  let gEnrageRes := passUntilPending gBoltRes 20
  let p1PromptedFirst := match gEnrageRes.pending with | .resolutionChoice p _ => p == ⟨1⟩ | _ => false
  let mtnId := (namedPermanent gEnrageRes "Mountain").id
  let islId := (namedPermanent gEnrageRes "Island").id
  let gAfterP1 := mustApply gEnrageRes ⟨1⟩ (.choosePermanents #[mtnId])
  -- P2 is now prompted while P1's Mountain is STILL on the battlefield (simultaneous sacrifice!)
  let p2PromptedWhileMtnLive :=
    (match gAfterP1.pending with | .resolutionChoice p _ => p == ⟨2⟩ | _ => false) &&
    onBattlefield gAfterP1 "Mountain"
  let gDone := Idle.settle (mustApply gAfterP1 ⟨2⟩ (.choosePermanents #[islId])) 30
  p1PromptedFirst && p2PromptedWhileMtnLive &&
    !onBattlefield gDone "Mountain" && !onBattlefield gDone "Island" &&
    onBattlefield gDone "Forest" && onBattlefield gDone "Plains"

#guard
  -- 2009 & 2010: Silverclad Ferocidons (8/5) blocked by two 3/3 creatures (6 total lethal damage
  -- dealt simultaneously) -> Enrage triggers ONLY ONCE and STILL resolves after Ferocidons dies!
  let g0 := addPermanent (addPermanent (addPermanent pzaMain silvercladFerocidons ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := addPermanent (addPermanent g0 mountain ⟨1⟩ ⟨1⟩) forest ⟨1⟩ ⟨1⟩
  let gAtk := toDeclareAttackers g0
  let feroId := (namedPermanent gAtk "Silverclad Ferocidons").id
  let giants := gAtk.battlefield.filter (·.name == "Hill Giant")
  let gBlk := passBoth (mustApply gAtk ⟨0⟩ (.declareAttackers #[feroId]))
  let gBlkd := mustApply gBlk ⟨1⟩ (.declareBlockers #[(giants[0]!.id, feroId), (giants[1]!.id, feroId)])
  -- Advance through combat damage -> Ferocidons dies AND 1 Giant dies; Enrage triggers ONLY ONCE
  -- and still resolves after Ferocidons leaves, causing P1 to sacrifice exactly 1 of their remaining 3 permanents!
  let gEnd := Idle.settle (passBoth gBlkd) 40
  let sacCount := (gEnd.events.filter fun
    | .rules _ (.zone (.moved _ _ .battlefield (.graveyard _) .sacrifice ..)) _ _ => true
    | _ => false).size
  !onBattlefield gEnd "Silverclad Ferocidons" &&
    (gEnd.permanentsOf ⟨1⟩).size == 2 && sacCount == 1

/-! ## `4138–4142` — `Doubling Season` (riders, ETB counters, planeswalker cost vs ETB, Battle defense, 2x/3x stacking) -/

#guard (pzaRuling 4138).comment.contains "tapped and attacking"
#guard (pzaRuling 4139).comment.contains "permanents that enter with counters"
#guard (pzaRuling 4140).comment.contains "counters are put on as a cost, not as an effect"
#guard (pzaRuling 4141).comment.contains "double the normal number of defense counters"
#guard (pzaRuling 4142).comment.contains "eight times the original number"

#guard
  -- 4138: Creating a tapped and attacking Soldier token with Doubling Season creates TWO tapped
  -- and attacking Soldier tokens!
  let g0 := addPermanent (everyColor pzaMain ⟨0⟩ 6) doublingSeason ⟨0⟩ ⟨0⟩
  let gCmb := toDeclareAttackers g0
  let gCmb := mustApply gCmb ⟨0⟩ (.declareAttackers #[])
  let gRes := resolved (castFra gCmb tappedAttackingTokenSpell [] ⟨0⟩)
  let soldiers := (gRes.permanentsOf ⟨0⟩).filter (·.name == "Soldier")
  soldiers.size == 2 && soldiers.all (fun s => s.status.tapped && s.status.attacking)

#guard
  -- 4139 & 4142: Doubling Season doubles ETB counters (Arcbound Ravager Modular 1 -> 2 counters);
  -- two Doubling Seasons -> 4x (4 counters, 4 tokens); three Doubling Seasons -> 8x (8 counters, 8 tokens)!
  let g1 := addPermanent (everyColor pzaMain ⟨0⟩ 10) doublingSeason ⟨0⟩ ⟨0⟩
  let g1Res := resolved (castFra g1 arcboundRavager [] ⟨0⟩)
  let oneDsOk := (namedPermanent g1Res "Arcbound Ravager").status.plusOnePlusOne == 2
  let g2 := addPermanent g1 doublingSeason ⟨0⟩ ⟨0⟩
  let g2Res := resolved (castFra g2 arcboundRavager [] ⟨0⟩)
  let twoDsCntOk := (namedPermanent g2Res "Arcbound Ravager").status.plusOnePlusOne == 4
  let g2Tok := g2.createKindTokens ⟨0⟩ ratTokenSpec 1
  let twoDsTokOk := ((g2Tok.permanentsOf ⟨0⟩).filter (·.name == "Rat")).size == 4
  let g3 := addPermanent g2 doublingSeason ⟨0⟩ ⟨0⟩
  let g3Res := resolved (castFra g3 arcboundRavager [] ⟨0⟩)
  let threeDsCntOk := (namedPermanent g3Res "Arcbound Ravager").status.plusOnePlusOne == 8
  let g3Tok := g3.createKindTokens ⟨0⟩ ratTokenSpec 1
  let threeDsTokOk := ((g3Tok.permanentsOf ⟨0⟩).filter (·.name == "Rat")).size == 8
  oneDsOk && twoDsCntOk && twoDsTokOk && threeDsCntOk && threeDsTokOk

#guard
  -- 4140: Planeswalker (printed loyalty 3) enters with 6 loyalty counters under Doubling Season,
  -- but activating its +1 loyalty ability (COST, not effect!) adds only 1 loyalty counter (6 -> 7, NOT 8!).
  let g0 := addPermanent (everyColor pzaMain ⟨0⟩ 10) doublingSeason ⟨0⟩ ⟨0⟩
  let g1 := resolved (castFra g0 testPlaneswalker [] ⟨0⟩)
  let enteredWith6 := loyaltyOf g1 "Test Walker" == 6
  let pwId := (namedPermanent g1 "Test Walker").id
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.activate pwId 0)) 20
  let costNotDoubled := loyaltyOf g2 "Test Walker" == 7
  enteredWith6 && costNotDoubled

#guard
  -- 4141: A Battle with printed defense 4 enters under Doubling Season with 8 defense counters!
  let g0 := addPermanent (addToHand pzaMain testBattle ⟨0⟩) doublingSeason ⟨0⟩ ⟨0⟩
  let bId := (handCardNamed g0 ⟨0⟩ "Invasion of Testing").id
  let (g1, newId) := g0.putOntoBattlefield bId ⟨0⟩
  let bObj := (g1.findObject? newId).get!
  bObj.status.counters.count .defense == 8

end Mtg.Engine.PzaRulingTests.Part2

-- Merged from PzaOracleTests3.lean
/-
# Engine behavior for Teenage Mutant Ninja Turtles Source Material (PZA) judge rulings (part 3)

Live `Game` checks for official Gatherer PZA Oracle rulings (`4143–4170`):
- `Rhythm of the Wild` (`4143–4151`): uncounterable creature spells can still be
  targeted by counterspells whose additional effects resolve; riot choices
  persist after losing riot; noncreature becoming creature later gets no ETB
  riot; noncreature entering as creature gets riot while creature entering as
  noncreature doesn't; replacement effect (no stack response); counter
  prevention forces haste; haste persists past EOT and control change; multiple
  riot instances offer independent choices; simultaneous leave of Rhythm of the
  Wild still grants riot.
- `Waves of Aggression` (`4152–4157`): retrace casts from graveyard with land
  discard; sorcery timing enforced; returns to graveyard on resolution or
  counter; active player has immediate priority to retrace again; untaps
  creatures that attacked in earlier combats; outside main phase untaps without
  adding extra phases.
- `Arcbound Ravager` (`4158`): dying to `−1/−1` counters uses pre-departure LKI
  `+1/+1` counters for Modular before SBA 704.5q annihilation.
- `Conqueror's Flail` (`4159–4161`): continuous color count updates (lethal
  damage & 0-toughness SBA); caps at `+5/+5`; activating Equip to move doesn't
  open a window for opponent spells on your turn.
- `Shadowspear` (`4162–4164`): `{1}` usable unequipped; only affects opponent
  permanents already present with those abilities at resolution; marked damage
  destroys formerly indestructible creature after resolution.
- `Sword of Sinew and Steel` (`4165`): full protection from black and red
  (blocking, targeting, attaching, damage) while allowing non-targeted black
  board wipes, plus combat damage planeswalker/artifact destruction.
- `Umezawa's Jitte` (`4166–4170`): modal choice made on activation; `−1/−1` mode
  requires target at activation; `+2/+2` mode legal while unequipped and does
  nothing if unequipped at resolution; moving Jitte pumps the newly equipped
  creature; leaving battlefield before resolution pumps the most recently
  equipped creature via LKI.
-/

namespace Mtg.Engine.PzaRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def pzaMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErr3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def counterAndDrawSpell : CardDef :=
  fromOracle [
    "Dismiss Test",
    "{1}{U}",
    "Instant",
    "Counter target spell. Draw a card."
  ]

private def destroyEnchantment3 : CardDef :=
  fromOracle [
    "Naturalize Test",
    "{1}{G}",
    "Instant",
    "Destroy target enchantment."
  ]

private def stealCreatureSpell : CardDef :=
  fromOracle [
    "Control Magic Test",
    "{2}{U}",
    "Sorcery",
    "Gain control of target creature."
  ]

private def animateArtifactsEnchantment : CardDef :=
  fromOracle [
    "Animate Gears",
    "{2}{U}",
    "Enchantment",
    "Each noncreature artifact is a 2/2 artifact creature."
  ]

private def animateEnchantmentsStatic : CardDef :=
  fromOracle [
    "Opalesce Test",
    "{2}{W}",
    "Enchantment",
    "Each other enchantment is a creature in addition to its other types and has base power and toughness 2/2."
  ]

private def animateArtifactSpell : CardDef :=
  fromOracle [
    "Wake Artifact",
    "{U}",
    "Instant",
    "Target artifact becomes a 2/2 artifact creature until end of turn."
  ]

private def plainArtifact : CardDef :=
  fromOracle [
    "Brass Bauble",
    "{1}",
    "Artifact"
  ]

private def impendingCreature : CardDef :=
  fromOracle [
    "Slumbering Giant",
    "{4}{R}",
    "Enchantment Creature — Giant",
    "5/5",
    "Impending 3—{1}{R}"
  ]

private def cantHavePlusOneEnchantment : CardDef :=
  { name := "No Counters Aura"
    manaCost := { symbols := #[.generic 2, .colored .white] }
    types := #[.enchantment]
    staticAbilities := #[.ruleModifying none (.game (.cantHaveCountersPutOn
      { zones := .battlefield, pred := .hasType .creature } (some .plusOnePlusOne)))] }

private def devourCreature : CardDef :=
  fromOracle [
    "Ravenous Devourer",
    "{2}{G}",
    "Creature — Beast",
    "2/2",
    "Devour 1"
  ]

private def giveFlashEnchantment : CardDef :=
  fromOracle [
    "Sorcery Flash Ward",
    "{2}{U}",
    "Enchantment",
    "You may cast sorcery spells as though they had flash."
  ]

private def minusCountersSpell : CardDef :=
  fromOracle [
    "Blight Drop",
    "{1}{B}",
    "Instant",
    "Put two -1/-1 counters on target creature."
  ]

private def artifactBear3 : CardDef :=
  fromOracle [
    "Chrome Bear",
    "{2}",
    "Artifact Creature — Bear",
    "2/2"
  ]

private def fiveColorPermanents : Array CardDef := #[
  fromOracle ["White Relic", "{W}", "Artifact"],
  fromOracle ["Blue Relic", "{U}", "Artifact"],
  fromOracle ["Black Relic", "{B}", "Artifact"],
  fromOracle ["Red Relic", "{R}", "Artifact"],
  fromOracle ["Green Relic", "{G}", "Artifact"]
]

private def goldMulticolorPerm : CardDef :=
  fromOracle ["Gold Idol", "{W}{U}{B}{R}{G}", "Artifact"]

private def indestructibleBear : CardDef :=
  fromOracle [
    "Steel Bear",
    "{2}{W}",
    "Creature — Bear",
    "2/2",
    "Indestructible"
  ]

private def hexproofBear : CardDef :=
  fromOracle [
    "Veiled Bear",
    "{2}{G}",
    "Creature — Bear",
    "2/2",
    "Hexproof"
  ]

private def grantIndestructibleSpell : CardDef :=
  fromOracle [
    "Shield Up",
    "{W}",
    "Instant",
    "Target creature gains indestructible until end of turn."
  ]

private def blackBlocker : CardDef :=
  fromOracle [
    "Black Knight Test",
    "{B}",
    "Creature — Knight",
    "2/2"
  ]

private def blackAura : CardDef :=
  fromOracle [
    "Dark Curse",
    "{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets -1/-1."
  ]

private def redSweepSpell : CardDef :=
  fromOracle [
    "Red Wave",
    "{1}{R}",
    "Sorcery",
    "Red Wave deals 2 damage to each creature."
  ]

private def blackKillSpell : CardDef :=
  fromOracle [
    "Dark Bolt",
    "{B}",
    "Instant",
    "Destroy target creature."
  ]

private def testWalker3 : CardDef :=
  fromOracle [
    "Target Walker",
    "{2}{W}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 3"
  ]

private def instantAttachSpell : CardDef :=
  fromOracle [
    "Magnetic Shift",
    "{R}",
    "Instant",
    "Attach target Equipment you control to target creature you control."
  ]

private def destroyArtifactSpell : CardDef :=
  fromOracle [
    "Shatter Test",
    "{1}{R}",
    "Instant",
    "Destroy target artifact."
  ]

private def toDeclareAttackers3 (g : Game) : Game :=
  passBoth (skipTo g .beginningOfCombat 80)

private def chooseRiotPlusOne (g : Game) (p : PlayerId) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? (fun c => match c.kind with | .riotPlusOneCounter _ => true | _ => false) with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

private def chooseRiotHaste (g : Game) (p : PlayerId) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? (fun c => match c.kind with | .riotHaste _ => true | _ => false) with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

/-! ## `4143–4151` — `Rhythm of the Wild` (uncounterable creatures; Riot replacement semantics) -/

#guard (pzaRuling 4143).comment.contains "additional effects of that spell or ability will still happen"
#guard (pzaRuling 4144).comment.contains "keeps its +1/+1 counter or haste even if it loses riot"
#guard (pzaRuling 4145).comment.contains "too late for the replacement effect to have any effect"
#guard (pzaRuling 4146).comment.contains "entering the battlefield as a creature will have riot"
#guard (pzaRuling 4147).comment.contains "Players can't respond to your choice"
#guard (pzaRuling 4148).comment.contains "can't have a +1/+1 counter put onto it, it gains haste"
#guard (pzaRuling 4149).comment.contains "gains haste indefinitely"
#guard (pzaRuling 4150).comment.contains "two instances of riot"
#guard (pzaRuling 4151).comment.contains "leaves the battlefield at the same time"

#guard
  -- 4143: Opponent can target P0's creature spell with Dismiss Test ("Counter target spell. Draw a card.");
  -- the creature spell isn't countered, resolves onto the battlefield, AND opponent still draws a card!
  let g0 := addPermanent (everyColor (everyColor pzaMain3 ⟨0⟩ 6) ⟨1⟩ 6) rhythmOfTheWild ⟨0⟩ ⟨0⟩
  let gCast := castFra g0 grizzlyBears [] ⟨0⟩
  let bearSpellId := gCast.stack.back!.objectId
  let hOpp0 := handSize gCast ⟨1⟩
  let gPass := mustApply gCast ⟨0⟩ .pass
  let gCtr := castFra gPass counterAndDrawSpell [.target (.card bearSpellId)] ⟨1⟩
  -- Resolve Dismiss Test -> P1 draws a card, Grizzly Bears stays on stack -> resolve Grizzly Bears -> choose Riot!
  let gAfterDismiss := passBoth gCtr
  let oppDrew := handSize gAfterDismiss ⟨1⟩ == hOpp0 + 1
  let bearStillOnStack := gAfterDismiss.stack.size == 1
  let gBearPrompt := passBoth gAfterDismiss
  let gBearIn := chooseRiotPlusOne gBearPrompt ⟨0⟩
  oppDrew && bearStillOnStack && onBattlefield gBearIn "Grizzly Bears" &&
    (namedPermanent gBearIn "Grizzly Bears").status.plusOnePlusOne == 1

#guard
  -- 4144, 4147, 4149: Riot is a replacement effect (no stack object for the choice; creature enters
  -- directly with +1/+1 counter or haste). After Rhythm of the Wild is destroyed (creature loses riot),
  -- it keeps its +1/+1 counter or haste, AND haste persists past end of turn and across control change!
  let g0 := addPermanent (everyColor (everyColor pzaMain3 ⟨0⟩ 10) ⟨1⟩ 10) rhythmOfTheWild ⟨0⟩ ⟨0⟩
  -- Creature 1 chooses +1/+1 counter; no stack trigger created (4147)
  let gC1 := chooseRiotPlusOne (passBoth (castFra g0 grizzlyBears [] ⟨0⟩)) ⟨0⟩
  let noStackAfterRiot := gC1.stack.isEmpty && gC1.waitingTriggers.isEmpty
  -- Creature 2 chooses haste
  let gC2 := chooseRiotHaste (passBoth (castFra gC1 hillGiant [] ⟨0⟩)) ⟨0⟩
  -- Destroy Rhythm of the Wild -> both lose Riot, yet Bear keeps +1/+1 counter and Giant keeps haste (4144)
  let rotwId := (namedPermanent gC2 "Rhythm of the Wild").id
  let gNoRotw := resolved (castFra gC2 destroyEnchantment3 [.target (.permanent rotwId)] ⟨0⟩)
  let bearKeptCounter := (namedPermanent gNoRotw "Grizzly Bears").status.plusOnePlusOne == 1
  let giantKeptHaste := gNoRotw.hasHaste (namedPermanent gNoRotw "Hill Giant") &&
    !gNoRotw.hasSimpleKeyword (namedPermanent gNoRotw "Hill Giant") (.mechanic .riot)
  -- Advance to P1's main phase (past end of turn) and have P1 steal Hill Giant -> STILL has haste (4149)!
  let gP1 := skipTo (passBoth gNoRotw) .precombatMain 60
  let giantId := (namedPermanent gP1 "Hill Giant").id
  let gStolen := resolved (castFra (everyColor gP1 ⟨1⟩ 6) stealCreatureSpell [.target (.permanent giantId)] ⟨1⟩)
  let stillHasteAfterEotAndSteal :=
    gStolen.controllerOf (namedPermanent gStolen "Hill Giant") == some ⟨1⟩ &&
    gStolen.hasHaste (namedPermanent gStolen "Hill Giant")
  noStackAfterRiot && bearKeptCounter && giantKeptHaste && stillHasteAfterEotAndSteal

#guard
  -- 4145 & 4146:
  -- (a) Plain artifact entering while Rhythm of the Wild is out gets NO riot; animating it later
  --     gives it riot in Layer 6, but too late for any counter or haste (4145).
  -- (b) With Animate Gears out, plain artifact enters AS A CREATURE -> DOES get riot (4146a)!
  -- (c) Impending creature cast for impending cost enters as noncreature enchantment -> NO riot (4146b)!
  let g0 := addPermanent (everyColor pzaMain3 ⟨0⟩ 10) rhythmOfTheWild ⟨0⟩ ⟨0⟩
  -- (a) Brass Bauble enters as noncreature -> no prompt, no counter, no haste
  let gA1 := resolved (castFra g0 plainArtifact [] ⟨0⟩)
  let baubleId := (namedPermanent gA1 "Brass Bauble").id
  let gA2 := resolved (castFra gA1 animateArtifactSpell [.target (.permanent baubleId)] ⟨0⟩)
  let baubleAfter := namedPermanent gA2 "Brass Bauble"
  let lateAnimateOk := gA2.hasSimpleKeyword baubleAfter (.mechanic .riot) &&
    baubleAfter.status.plusOnePlusOne == 0 && !gA2.hasHaste baubleAfter
  -- (b) Animate Gears makes noncreature artifacts enter as creatures -> Brass Bauble gets Riot!
  let gB0 := addPermanent g0 animateArtifactsEnchantment ⟨0⟩ ⟨0⟩
  let gB1 := passBoth (castFra gB0 plainArtifact [] ⟨0⟩)
  let promptedForAnimated := match gB1.pending with | .chooseReplacement .. => true | _ => false
  let gB2 := chooseRiotPlusOne gB1 ⟨0⟩
  let animatedGotCounter := (namedPermanent gB2 "Brass Bauble").status.plusOnePlusOne == 1
  -- (c) Slumbering Giant cast with Impending 3 enters as noncreature -> NO Riot prompt!
  let gC0 := addToHand g0 impendingCreature ⟨0⟩
  let slId := (handCardNamed gC0 ⟨0⟩ "Slumbering Giant").id
  let gC1 := passBoth (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast slId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)
  let impendingNoRiot := gC1.pending == .none &&
    !gC1.isCreature (namedPermanent gC1 "Slumbering Giant") &&
    (namedPermanent gC1 "Slumbering Giant").status.plusOnePlusOne == 0 &&
    !gC1.hasHaste (namedPermanent gC1 "Slumbering Giant")
  lateAnimateOk && promptedForAnimated && animatedGotCounter && impendingNoRiot

#guard
  -- 4148: When creatures can't have +1/+1 counters put on them, Riot automatically grants haste!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 6) rhythmOfTheWild ⟨0⟩ ⟨0⟩) cantHavePlusOneEnchantment ⟨1⟩ ⟨1⟩
  let g1 := passBoth (castFra g0 grizzlyBears [] ⟨0⟩)
  g1.pending == .none &&
    (namedPermanent g1 "Grizzly Bears").status.plusOnePlusOne == 0 &&
    g1.hasHaste (namedPermanent g1 "Grizzly Bears")

#guard
  -- 4150: Two Rhythm of the Wilds grant two instances of Riot ->
  -- (a) 2 +1/+1 counters, (b) 1 +1/+1 counter + haste, (c) haste twice.
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 10) rhythmOfTheWild ⟨0⟩ ⟨0⟩) rhythmOfTheWild ⟨0⟩ ⟨0⟩
  let gPrompt := passBoth (castFra g0 grizzlyBears [] ⟨0⟩)
  let gTwoCnt := chooseRiotPlusOne (chooseRiotPlusOne gPrompt ⟨0⟩) ⟨0⟩
  let gOneEach := chooseRiotHaste (chooseRiotPlusOne gPrompt ⟨0⟩) ⟨0⟩
  let gTwoHaste := chooseRiotHaste (chooseRiotHaste gPrompt ⟨0⟩) ⟨0⟩
  (namedPermanent gTwoCnt "Grizzly Bears").status.plusOnePlusOne == 2 &&
    !gTwoCnt.hasHaste (namedPermanent gTwoCnt "Grizzly Bears") &&
    (namedPermanent gOneEach "Grizzly Bears").status.plusOnePlusOne == 1 &&
    gOneEach.hasHaste (namedPermanent gOneEach "Grizzly Bears") &&
    (namedPermanent gTwoHaste "Grizzly Bears").status.plusOnePlusOne == 0 &&
    gTwoHaste.hasHaste (namedPermanent gTwoHaste "Grizzly Bears")

#guard
  -- 4151: Rhythm of the Wild (animated as a creature via Opalesce Test) leaves the battlefield
  -- as part of the entering creature's Devour replacement effect -> entering creature STILL gets Riot!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 10) animateEnchantmentsStatic ⟨0⟩ ⟨0⟩) rhythmOfTheWild ⟨0⟩ ⟨0⟩
  let rotwId := (namedPermanent g0 "Rhythm of the Wild").id
  let gPrompt := passBoth (castFra g0 devourCreature [] ⟨0⟩)
  -- First choose to devour Rhythm of the Wild (the only other creature -> devour finishes automatically),
  -- then choose Riot! Rhythm of the Wild leaves as part of the ETB replacement, yet Devourer STILL gets Riot!
  let gDevSac := mustApply gPrompt ⟨0⟩ (.choosePermanents #[rotwId])
  let gFinal := chooseRiotHaste gDevSac ⟨0⟩
  !onBattlefield gFinal "Rhythm of the Wild" &&
    onBattlefield gFinal "Ravenous Devourer" &&
    (namedPermanent gFinal "Ravenous Devourer").status.plusOnePlusOne == 1 &&
    gFinal.hasHaste (namedPermanent gFinal "Ravenous Devourer")

/-! ## `4152–4157` — `Waves of Aggression` (retrace cost/timing/repeat/priority; untap earlier attackers; non-main phase) -/

#guard (pzaRuling 4152).comment.contains "discard a land card in addition to any other costs"
#guard (pzaRuling 4153).comment.contains "follows the normal timing rules for its card type"
#guard (pzaRuling 4154).comment.contains "put back into your graveyard. You may use the retrace ability to cast it again"
#guard (pzaRuling 4155).comment.contains "active player has priority after the spell resolves"
#guard (pzaRuling 4156).comment.contains "not just those that attacked during the most recent combat phase"
#guard (pzaRuling 4157).comment.contains "No new phases are created"

#guard
  -- 4152 & 4153: Retrace casts Waves of Aggression from graveyard by discarding a land card;
  -- rejected without a land card in hand (4152), and rejected on opponent's turn (sorcery timing, 4153).
  let g0 := addToGraveyard (everyColor pzaMain3 ⟨0⟩ 10) wavesOfAggression ⟨0⟩
  let wId := (namedGraveyardCard g0 ⟨0⟩ "Waves of Aggression").id
  let noLandRejected := isErr3 (g0.apply ⟨0⟩ (.cast wId))
  let gWithLand := addToHand g0 mountain ⟨0⟩
  let landId := (handCardNamed gWithLand ⟨0⟩ "Mountain").id
  let gCast := mustApply (mustApply (mustApply gWithLand ⟨0⟩ (.cast wId)) ⟨0⟩ .pay) ⟨0⟩ (.discard landId)
  let castFromGyOk := gCast.stack.size == 1 && inGraveyard gCast ⟨0⟩ "Mountain"
  -- 4153: On opponent's turn, P0 cannot cast Waves of Aggression from graveyard via retrace
  let gOppTurn := skipTo (passBoth gWithLand) .precombatMain 60
  let gOppPass := mustApply (everyColor gOppTurn ⟨0⟩ 10) ⟨1⟩ .pass
  let wIdOpp := (namedGraveyardCard gOppPass ⟨0⟩ "Waves of Aggression").id
  let sorceryTimingBlocked := isErr3 (gOppPass.apply ⟨0⟩ (.cast wIdOpp))
  noLandRejected && castFromGyOk && sorceryTimingBlocked

#guard
  -- 4154 & 4155: After Waves of Aggression cast via retrace resolves, it returns to graveyard and
  -- active player P0 immediately has priority to retrace it again before P1 can act!
  let g0 := addToHand (addToHand (addToGraveyard (everyColor pzaMain3 ⟨0⟩ 15) wavesOfAggression ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let wId1 := (namedGraveyardCard g0 ⟨0⟩ "Waves of Aggression").id
  let mtnId := (handCardNamed g0 ⟨0⟩ "Mountain").id
  let gCast1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast wId1)) ⟨0⟩ .pay) ⟨0⟩ (.discard mtnId)
  let gRes1 := passBoth gCast1
  -- Active player P0 immediately holds priority AND Waves is back in P0's graveyard!
  let activeHasPriority := gRes1.priority == ⟨0⟩ && inGraveyard gRes1 ⟨0⟩ "Waves of Aggression"
  -- P0 immediately retraces it a second time discarding Forest!
  let wId2 := (namedGraveyardCard gRes1 ⟨0⟩ "Waves of Aggression").id
  let forId := (handCardNamed gRes1 ⟨0⟩ "Forest").id
  let gCast2 := mustApply (mustApply (mustApply gRes1 ⟨0⟩ (.cast wId2)) ⟨0⟩ .pay) ⟨0⟩ (.discard forId)
  let retracedAgain := gCast2.stack.size == 1 && !inGraveyard gCast2 ⟨0⟩ "Waves of Aggression"
  activeHasPriority && retracedAgain

#guard
  -- 4156: Bear attacks in Combat 1 (tapped). Waves #1 untaps Bear and grants Combat 2 + Main 3.
  -- Bear taps again (e.g., stays tapped via attack/tap) and does NOT attack in Combat 2 (Giant attacks instead).
  -- Waves #2 in Main 3 STILL untaps Bear because Bear attacked earlier this turn!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 20) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let gAtk1 := toDeclareAttackers3 g0
  let bearId := (namedPermanent gAtk1 "Grizzly Bears").id
  let giantId := (namedPermanent gAtk1 "Hill Giant").id
  let gC1 := Idle.settle (mustApply gAtk1 ⟨0⟩ (.declareAttackers #[bearId])) 20
  let gMain2 := skipTo gC1 .postcombatMain 40
  let gW1 := resolved (castFra gMain2 wavesOfAggression [] ⟨0⟩)
  -- Tap Bear manually before Combat 2, then attack ONLY with Giant in Combat 2
  let gTapBear := tapped gW1 "Grizzly Bears"
  let gAtk2 := toDeclareAttackers3 gTapBear
  let gC2 := Idle.settle (mustApply gAtk2 ⟨0⟩ (.declareAttackers #[giantId])) 20
  let gMain3 := skipTo gC2 .postcombatMain 40
  let bearTappedBeforeW2 := (namedPermanent gMain3 "Grizzly Bears").status.tapped
  let gW2 := resolved (castFra gMain3 wavesOfAggression [] ⟨0⟩)
  bearTappedBeforeW2 &&
    !(namedPermanent gW2 "Grizzly Bears").status.tapped &&
    !(namedPermanent gW2 "Hill Giant").status.tapped

#guard
  -- 4157: Casting Waves of Aggression during combat (not a main phase, via flash permission)
  -- untaps attackers that attacked this turn, but creates NO extra combat/main phases!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 15) grizzlyBears ⟨0⟩ ⟨0⟩) giveFlashEnchantment ⟨0⟩ ⟨0⟩
  let gAtk := toDeclareAttackers3 g0
  let bearId := (namedPermanent gAtk "Grizzly Bears").id
  let gDeclared := mustApply gAtk ⟨0⟩ (.declareAttackers #[bearId])
  let gW := resolved (castFra gDeclared wavesOfAggression [] ⟨0⟩)
  !(namedPermanent gW "Grizzly Bears").status.tapped && !gW.nextStepIsExtraCombat

/-! ## `4158` — `Arcbound Ravager` (Modular uses pre-departure +1/+1 counters when dying to −1/−1 counters) -/

#guard (pzaRuling 4158).comment.contains "equal to the number of +1/+1 counters on this creature before it left"

#guard
  -- 4158: Arcbound Ravager (0/0 with 2 +1/+1 counters) gets two -1/-1 counters put on it ->
  -- dies to 0 toughness + SBA 704.5q annihilation simultaneously -> Modular STILL puts 2 +1/+1 counters
  -- on target artifact creature (Chrome Bear)!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 10) arcboundRavager ⟨0⟩ ⟨0⟩) artifactBear3 ⟨0⟩ ⟨0⟩
  let g0 := plusOnes g0 "Arcbound Ravager" 2
  let ravId := (namedPermanent g0 "Arcbound Ravager").id
  let bearId := (namedPermanent g0 "Chrome Bear").id
  let g1 := passBoth (castFra g0 minusCountersSpell [.target (.permanent ravId)] ⟨0⟩)
  let g2 :=
    match g1.pending with
    | .chooseTargets p => mustApply g1 p (.target (.permanent bearId))
    | _ => g1
  let g3 := passBoth g2
  let g4 :=
    match g3.pending with
    | .resolutionChoice .. => Idle.settle (mustApply g3 ⟨0⟩ .accept) 20
    | _ => Idle.settle g3 20
  !onBattlefield g4 "Arcbound Ravager" &&
    (namedPermanent g4 "Chrome Bear").status.plusOnePlusOne == 2

/-! ## `4159–4161` — `Conqueror's Flail` (dynamic color pump & SBA; +5/+5 cap; Equip never detaches) -/

#guard (pzaRuling 4159).comment.contains "constantly updates as the number of colors"
#guard (pzaRuling 4160).comment.contains "can't give a creature more than +5/+5"
#guard (pzaRuling 4161).comment.contains "no time in between activating that ability and the resolution"

#guard
  -- 4159: Bear (2/2) equipped with Conqueror's Flail + White Relic + Blue Relic = +2/+2 -> 4/4.
  -- Bolt deals 3 damage (non-lethal on 4/4). Destroying White Relic drops Bear to 3/3 ->
  -- previously marked 3 damage is now lethal -> Bear is destroyed by SBA!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 10) grizzlyBears ⟨0⟩ ⟨0⟩) conquerorsFlail ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 fiveColorPermanents[0]! ⟨0⟩ ⟨0⟩) fiveColorPermanents[1]! ⟨0⟩ ⟨0⟩
  let g0 := equip g0 "Conqueror's Flail" "Grizzly Bears"
  -- Note: Grizzly Bears is green (1) + White Relic (2) + Blue Relic (3) -> +3/+3 = 5/5!
  let p5 := power g0 "Grizzly Bears" == 5 && toughness g0 "Grizzly Bears" == 5
  -- Mark 4 damage (2 bolts? Or 2 + 2 = 4 damage: 2x Shock) -> non-lethal on 5/5!
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g1 := resolved (castFra (resolved (castFra g0 shock [.target (.permanent bearId)] ⟨0⟩)) shock [.target (.permanent bearId)] ⟨0⟩)
  let aliveAt5 := onBattlefield g1 "Grizzly Bears"
  -- Destroy White Relic -> colors drop from 3 (G,W,U) to 2 (G,U) -> Bear becomes 4/4 with 4 marked damage -> dies!
  let wId := (namedPermanent g1 "White Relic").id
  let g2 := resolved (castFra g1 destroyArtifactSpell [.target (.permanent wId)] ⟨0⟩)
  p5 && aliveAt5 && !onBattlefield g2 "Grizzly Bears"

#guard
  -- 4160: All 5 colors + a 5-color gold artifact + colorless artifact -> cap is strictly +5/+5!
  let g0 := addPermanent (addPermanent pzaMain3 artifactBear3 ⟨0⟩ ⟨0⟩) conquerorsFlail ⟨0⟩ ⟨0⟩
  let g0 := fiveColorPermanents.foldl (fun g c => addPermanent g c ⟨0⟩ ⟨0⟩) g0
  let g0 := addPermanent (addPermanent g0 goldMulticolorPerm ⟨0⟩ ⟨0⟩) plainArtifact ⟨0⟩ ⟨0⟩
  let g1 := equip g0 "Conqueror's Flail" "Chrome Bear"
  power g1 "Chrome Bear" == 7 && toughness g1 "Chrome Bear" == 7

#guard
  -- 4161: Conqueror's Flail attached to Bear; P0 activates Equip targeting Giant;
  -- in response on P0's turn, P1 STILL cannot cast Lightning Bolt because Flail is still attached!
  let g0 := addPermanent (addPermanent (addPermanent (everyColor (everyColor pzaMain3 ⟨0⟩ 10) ⟨1⟩ 6) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) conquerorsFlail ⟨0⟩ ⟨0⟩
  let g0 := equip g0 "Conqueror's Flail" "Grizzly Bears"
  let flailId := (namedPermanent g0 "Conqueror's Flail").id
  let giantId := (namedPermanent g0 "Hill Giant").id
  let gAct := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate flailId 0)) ⟨0⟩ (.target (.permanent giantId))) ⟨0⟩ .pay
  let gP1Prio := addToHand (mustApply gAct ⟨0⟩ .pass) lightningBolt ⟨1⟩
  let boltId := (handCardNamed gP1Prio ⟨1⟩ "Lightning Bolt").id
  isErr3 (gP1Prio.apply ⟨1⟩ (.cast boltId))

/-! ## `4162–4164` — `Shadowspear` (unequipped activation; snapshot semantics; previously marked lethal damage) -/

#guard (pzaRuling 4162).comment.contains "whether or not it's equipped to a creature"
#guard (pzaRuling 4163).comment.contains "won't lose that ability unless you activate Shadowspear's second ability again"
#guard (pzaRuling 4164).comment.contains "damage previously dealt to a creature with indestructible may cause it to be destroyed"

#guard
  -- 4162 & 4164: Unequipped Shadowspear's {1} ability can be activated; Steel Bear (2/2 indestructible)
  -- that already took 3 damage from Lightning Bolt earlier this turn is destroyed once {1} resolves!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 10) shadowspear ⟨0⟩ ⟨0⟩) indestructibleBear ⟨1⟩ ⟨1⟩
  let sbId := (namedPermanent g0 "Steel Bear").id
  let spearId := (namedPermanent g0 "Shadowspear").id
  let g1 := resolved (castFra g0 lightningBolt [.target (.permanent sbId)] ⟨0⟩)
  let survivedBolt := onBattlefield g1 "Steel Bear" && (namedPermanent g1 "Shadowspear").attachedTo.isNone
  -- Activate Shadowspear's {1} ability (index 0) while unequipped -> Steel Bear loses indestructible and dies!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate spearId 0)) ⟨0⟩ .pay) 20
  survivedBolt && !onBattlefield g2 "Steel Bear"

#guard
  -- 4163: Permanent entering under opponent's control AFTER Shadowspear's {1} resolves keeps hexproof,
  -- AND an opponent's creature gaining indestructible AFTER Shadowspear's {1} resolves keeps indestructible!
  let g0 := addPermanent (addPermanent (everyColor (everyColor pzaMain3 ⟨0⟩ 10) ⟨1⟩ 10) shadowspear ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let spearId := (namedPermanent g0 "Shadowspear").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate spearId 0)) ⟨0⟩ .pay) 20
  -- Opponent's Veiled Bear (hexproof) enters AFTER resolution -> keeps hexproof!
  let g2 := addPermanent g1 hexproofBear ⟨1⟩ ⟨1⟩
  let newPermKeepsHexproof := g2.hasHexproof (namedPermanent g2 "Veiled Bear")
  -- Opponent gives Grizzly Bears indestructible AFTER resolution -> keeps indestructible!
  let g3 := resolved (castFra (mustApply g2 ⟨0⟩ .pass) grantIndestructibleSpell [.target (.permanent bearId)] ⟨1⟩)
  let laterGrantKeepsIndest := g3.hasIndestructible (namedPermanent g3 "Grizzly Bears")
  newPermKeepsHexproof && laterGrantKeepsIndest

/-! ## `4165` — `Sword of Sinew and Steel` (protection from black & red; non-targeted wipes; combat damage trigger) -/

#guard (pzaRuling 4165).comment.contains "Nothing other than these events is prevented or illegal"

#guard
  -- 4165: Equipped Grizzly Bears (+2/+2 = 4/4, pro black & red):
  -- (a) cannot be targeted by black spell (Dark Bolt),
  -- (b) red damage (Red Wave) is prevented,
  -- (c) cannot be blocked by black creature (Black Knight Test),
  -- (d) black Aura cannot enchant it,
  -- (e) combat damage to P1 triggers destruction of P1's planeswalker and artifact,
  -- (f) non-targeted black board wipe (Damnation) STILL destroys it!
  let g0 := addPermanent (addPermanent (everyColor (everyColor pzaMain3 ⟨0⟩ 10) ⟨1⟩ 10) grizzlyBears ⟨0⟩ ⟨0⟩) swordOfSinewAndSteel ⟨0⟩ ⟨0⟩
  let g0 := withLoyalty (addPermanent (addPermanent (addPermanent g0 blackBlocker ⟨1⟩ ⟨1⟩) testWalker3 ⟨1⟩ ⟨1⟩) plainArtifact ⟨1⟩ ⟨1⟩) "Target Walker" 3
  let g0 := equip g0 "Sword of Sinew and Steel" "Grizzly Bears"
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  -- (a) Cannot target with black kill spell
  let cantTargetBlack := castRejected g0 blackKillSpell [.target (.permanent bearId)] ⟨0⟩
  -- (b) Red non-targeting damage spell (Red Wave, 2 dmg) is prevented (0 damage marked)
  let gWave := resolved (castFra g0 redSweepSpell [] ⟨0⟩)
  let redDmgPrevented := (namedPermanent gWave "Grizzly Bears").status.damage == 0
  -- (d) Black Aura cannot legally enchant equipped creature
  let cantAttachBlackAura := castRejected g0 blackAura [.target (.permanent bearId)] ⟨0⟩
  -- (c) & (e) Black Knight cannot block equipped Bear; unblocked Bear hits P1 and destroys Target Walker & Brass Bauble!
  let gAtk := toDeclareAttackers3 g0
  let blkId := (namedPermanent gAtk "Black Knight Test").id
  let gBlk := passBoth (mustApply gAtk ⟨0⟩ (.declareAttackers #[bearId]))
  let blackBlockRejected := isErr3 (gBlk.apply ⟨1⟩ (.declareBlockers #[(blkId, bearId)]))
  let gDmg := passBoth (mustApply gBlk ⟨1⟩ (.declareBlockers #[]))
  let pwId := (namedPermanent gDmg "Target Walker").id
  let artId := (namedPermanent gDmg "Brass Bauble").id
  let gAfterT1 := match gDmg.pending with
    | .chooseTargets p => mustApply gDmg p (.target (.permanent pwId))
    | _ => gDmg
  let gAfterTrig := Idle.settle (match gAfterT1.pending with
    | .chooseTargets p => mustApply gAfterT1 p (.target (.permanent artId))
    | _ => gAfterT1) 20
  let trigDestroyedBoth := !onBattlefield gAfterTrig "Target Walker" && !onBattlefield gAfterTrig "Brass Bauble"
  -- (f) Damnation (non-targeting black destroy all creatures) STILL destroys equipped Bear!
  let gDamned := resolved (castFra g0 damnation [] ⟨0⟩)
  let nonTargetedBlackDestroys := !onBattlefield gDamned "Grizzly Bears"
  cantTargetBlack && redDmgPrevented && cantAttachBlackAura &&
    blackBlockRejected && trigDestroyedBoth && nonTargetedBlackDestroys

/-! ## `4166–4170` — `Umezawa's Jitte` (modal choice on activation; target required for −1/−1; unequipped/moved/LKI +2/+2) -/

#guard (pzaRuling 4166).comment.contains "choice is made when the ability is activated"
#guard (pzaRuling 4167).comment.contains "target creature must also be announced"
#guard (pzaRuling 4168).comment.contains "does nothing if the Jitte isn't equipped to a creature when the ability resolves"
#guard (pzaRuling 4169).comment.contains "bonus is given to the creature that is equipped when the ability resolves"
#guard (pzaRuling 4170).comment.contains "creature that was most recently equipped once the ability resolves"

#guard
  -- 4166, 4167, 4168: Jitte (unequipped, 2 charge counters):
  -- (a) Activating prompts modal choice immediately at activation (4166).
  -- (b) Choosing mode 1 ("-1/-1") requires announcing a target creature at activation (4167).
  -- (c) Choosing mode 0 ("+2/+2") is legal while unequipped and does nothing on resolution (4168).
  let g0 := addPermanent (addPermanent pzaMain3 umezawasJitte ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let jitteId := (namedPermanent g0 "Umezawa's Jitte").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := g0.recordPutCounters jitteId .charge 2
  -- (a) & (b): Mode 1 (-1/-1) announces target Grizzly Bears -> reduces it to 1/1
  let gAct1 := mustApply g0 ⟨0⟩ (.activate jitteId 0)
  let promptsModeOnAct := match gAct1.pending with | .chooseMode _ => true | _ => false
  let gMode1 := mustApply gAct1 ⟨0⟩ (.chooseMode 1)
  let promptsTgtForMinus := match gMode1.pending with | .chooseTargets .. => true | _ => false
  let gRes1 := Idle.settle (mustApply gMode1 ⟨0⟩ (.target (.permanent bearId))) 20
  let minusWorked := power gRes1 "Grizzly Bears" == 1 && toughness gRes1 "Grizzly Bears" == 1
  -- (c): Mode 0 (+2/+2) while unequipped resolves legally and does nothing
  let gAct0 := mustApply gRes1 ⟨0⟩ (.activate jitteId 0)
  let gRes0 := Idle.settle (mustApply gAct0 ⟨0⟩ (.chooseMode 0)) 20
  let unequippedNoop := (namedPermanent gRes0 "Umezawa's Jitte").status.charge == 0 &&
    power gRes0 "Grizzly Bears" == 1
  promptsModeOnAct && promptsTgtForMinus && minusWorked && unequippedNoop

#guard
  -- 4169: Jitte equipped to Bear activates "+2/+2" mode; in response, Magnetic Shift moves Jitte
  -- to Hill Giant -> when "+2/+2" resolves, Hill Giant gets +2/+2 (5/5) and Bear stays 2/2!
  let g0 := addPermanent (addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 6) umezawasJitte ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := equip g0 "Umezawa's Jitte" "Grizzly Bears"
  let jitteId := (namedPermanent g0 "Umezawa's Jitte").id
  let giantId := (namedPermanent g0 "Hill Giant").id
  let g0 := g0.recordPutCounters jitteId .charge 2
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate jitteId 0)) ⟨0⟩ (.chooseMode 0)
  -- In response, attach Jitte to Hill Giant
  let gMoved := resolved (castFra gAct instantAttachSpell [.target (.permanent jitteId), .target (.permanent giantId)] ⟨0⟩)
  power gMoved "Hill Giant" == 5 && toughness gMoved "Hill Giant" == 5 &&
    power gMoved "Grizzly Bears" == 2 && toughness gMoved "Grizzly Bears" == 2

#guard
  -- 4170: Jitte equipped to Bear activates "+2/+2" mode; in response, Shatter Test destroys Jitte ->
  -- when "+2/+2" resolves, Bear (the creature most recently equipped via LKI) STILL gets +2/+2 (4/4)!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 6) umezawasJitte ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := equip g0 "Umezawa's Jitte" "Grizzly Bears"
  let jitteId := (namedPermanent g0 "Umezawa's Jitte").id
  let g0 := g0.recordPutCounters jitteId .charge 2
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate jitteId 0)) ⟨0⟩ (.chooseMode 0)
  -- In response, destroy Jitte before "+2/+2" resolves
  let gDone := resolved (castFra gAct destroyArtifactSpell [.target (.permanent jitteId)] ⟨0⟩)
  !onBattlefield gDone "Umezawa's Jitte" &&
    power gDone "Grizzly Bears" == 4 && toughness gDone "Grizzly Bears" == 4

end Mtg.Engine.PzaRulingTests.Part3
