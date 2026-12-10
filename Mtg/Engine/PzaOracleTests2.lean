import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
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

namespace Mtg.Engine.PzaRulingTests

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

end Mtg.Engine.PzaRulingTests
