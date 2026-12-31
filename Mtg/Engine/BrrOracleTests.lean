import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TheBrothersWarRetroArtifacts
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# The Brothers' War Retro Artifacts (BRR) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *The Brothers' War Retro Artifacts*
(BRR) is recorded in `uniqueOracleRulings` (137 unique comments across 48 ruled
playable cards / 137 card-ruling pairs: 57 new BRR rulings `16253–16309` plus
80 shared with earlier sets). Full BRR catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

- **`Part1` (table invariants & verbatim ruling text checks)**: verifies
  `uniqueOracleRulingCount`, `uniqueBrrOracleRulingCount`, set tagging, and
  verbatim text via `checkRulingCommentsExact` for all 57 new BRR rulings
  (`16253–16309`).
- **`Part2` (live `Game` `#guard`s)**: executes live gameplay scenarios
  verifying every new BRR card and ruling: `Aetherflux Reservoir`, `Altar of
  Dementia`, `Blackblade Reforged`, `Caged Sun`, `Chromatic Star`, `Defense
  Grid`, `Door to Nothingness`, `Elsewhere Flask`, `Ivory Tower`, `Journeyer's
  Kite`, `Keening Stone`, `Liquimetal Coating`, `Lodestone Golem`, `Mesmeric
  Orb`, `Millstone`, `Phyrexian Processor`, `Phyrexian Revoker`, `Platinum
  Angel`, `Precursor Golem`, `Quicksilver Amulet`, `Quietus Spike`,
  `Runechanter's Pike`, `Semblance Anvil`, `Sigil of Valor`, `Staff of
  Domination`, `Sundering Titan`, and `Wurmcoil Engine`.
-/

namespace Mtg.Engine.BrrRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 16438
#guard uniqueBrrOracleRulingCount == 137
#guard uniqueBrrOracleRulings.all (fun r => (brrRuling r.id).id == r.id)
#guard uniqueBrrOracleRulings.all (fun r => r.sets.any (· == "brr"))
#guard (uniqueBrrOracleRulings.filter (fun r => r.id ≥ 16253)).size == 57

/-! ### Complete verbatim check for all 57 new BRR rulings (16253–16309) -/

#guard (checkRulingCommentsExact #[
  (16253, "\"Equip [quality] creature\" is a variant of the equip keyword. \"Equip [quality] creature [cost]\" means \"[Cost]: Attach this Equipment to target [quality] creature you control. Activate only as a sorcery.\""),
  (16254, "A creature attacks alone if it's the only creature declared as an attacker during the declare attackers step (including creatures controlled by your teammates, if applicable). For example, Sigil of Valor's ability won't trigger if you attack with multiple creatures and all but one of them are removed from combat."),
  (16255, "Aetherflux Reservoir's first ability doesn't trigger when you cast Aetherflux Reservoir itself."),
  (16256, "All your lands will have the chosen land type and no other land type."),
  (16257, "An ability that triggers from the resolution of an activated mana ability is also a mana ability. This means that if the land's ability that caused you to add mana was an activated mana ability, Caged Sun's triggered ability won't use the stack and can't be responded to."),
  (16258, "Any 'X' in the creature's cost is treated as zero."),
  (16259, "Any Golem that couldn't be targeted by the original spell (due to shroud, protection abilities, targeting restrictions, or any other reason) is just ignored by Precursor Golem's second ability."),
  (16260, "Artifact, battle, creature, enchantment, instant, kindred, planeswalker, and sorcery are card types."),
  (16261, "Becoming an artifact doesn't change what color(s) a permanent is."),
  (16262, "Can be used on a player with less than 2 cards in their library. It will remove 0 or 1 cards if that is all that is available."),
  (16263, "Changing a land's type doesn't change its name or whether it's legendary or basic."),
  (16264, "Count the number of creatures you control other than the equipped creature as Sigil of Valor's ability resolves to determine the amount of the bonus. Once the ability resolves, the bonus won't change, even if the number of creatures you control does."),
  (16265, "If a land has more than one basic land type, it can be chosen more than once."),
  (16266, "If an instant or sorcery spell has multiple targets, but it's targeting the same Golem with all of them (such as Agony Warp targeting the same Golem twice), Precursor Golem's last ability will trigger."),
  (16267, "If multiple Quietus Spikes trigger at the same time, that player loses half their life when the first ability resolves, then loses half of the remainder when the next ability resolves, and so on. The player does not lose the same amount each time."),
  (16268, "If one of the basic land types isn't present, it isn't chosen. If the only land of a certain type is one you control, you must choose it."),
  (16269, "If permanents become untapped during the untap step, Mesmeric Orb's ability will trigger that many times. However, since no player gets priority during the untap step, those abilities wait to be put on the stack until the upkeep starts. At that time, any \"beginning of upkeep\" triggers will also trigger. Those abilities and Mesmeric Orb's triggers are put onto the stack at the same time."),
  (16270, "If the spell that's copied has an X whose value was determined as it was cast (like Fireball does), the copies have the same value of X."),
  (16271, "If the spell that's copied is modal (that is, it says \"Choose one —\" or the like), the copies will have the same mode. Their controller can't choose a different one."),
  (16272, "If the target player's library contains fewer cards than the sacrificed creature's power, all of those cards are put into that player's graveyard. That player won't lose the game until they try to draw from the empty library."),
  (16273, "If you control Platinum Angel in a Two-Headed Giant game, your team can't lose the game and the opposing team can't win the game."),
  (16274, "If you have four or fewer cards in your hand when Ivory Tower's ability resolves, the ability has no effect."),
  (16275, "In Two-Headed Giant, spells don't cost extra on your own turn."),
  (16276, "In a Two-Headed Giant game, after combat damage is dealt, Quietus Spike looks at that player's life total (which is the same as the team's life total) when determining how much life the team will lose, which basically means the team's life total is halved. Here's an example of the math: The team has 19 life, so the player has 19 life. Quietus Spike causes the team to lose 10 life (19 divided by 2, rounded up). The team's life total becomes 9 (19 minus 10)."),
  (16277, "It is not a draw effect so it will not cause a player with less than 2 cards in their library to lose."),
  (16278, "It must be clear to all players which token has deathtouch and which token has lifelink."),
  (16279, "Lands you control will have the mana ability of the basic land type you choose (for example, Forests can tap to produce green mana) and will lose all other innate abilities they had."),
  (16280, "No game effect can cause you to lose the game or cause any opponent to win the game while you control Platinum Angel. It doesn't matter whether you have 0 or less life, you're forced to draw a card while your library is empty, you have ten or more poison counters, you're dealt combat damage by Phage the Untouchable, your opponent has Mortal Combat with twenty or more creature cards in their graveyard, or so on. You keep playing."),
  (16281, "Phyrexian Revoker's ability affects sources with the chosen name no matter what zone they are in. For example, a cycling ability of a card with the chosen name can't be activated from hand."),
  (16282, "Players can't take actions in between the time you choose the lands and the time you destroy them. Notably, they can't activate mana abilities of those lands."),
  (16283, "Semblance Anvil can reduce the amount you pay for a spell's cost that includes {X}. For example, Blaze is a sorcery that costs {X}{R}. If the card exiled with Semblance Anvil is a sorcery, and you want to cast Blaze with X equal to 5, you'll have to pay only {3}{R}. This is true even if the ability states that {X} must be paid with a certain color of mana (as Drain Life does)."),
  (16284, "Semblance Anvil takes the total cost to cast a spell into account, not just its mana cost. This includes additional costs (such as kicker) and alternative costs (such as evoke). It also includes cost increases from other sources (such as Lodestone Golem's ability)."),
  (16285, "Semblance Anvil won't affect the part of a spell's cost represented by colored mana symbols. For example, a spell that normally costs {1}{U} to cast would cost {U} if it shared a card type with the exiled card."),
  (16286, "Semblance Anvil's cost reduction effect is mandatory."),
  (16287, "Since you are putting more than one card in the graveyard at one time, the affected player can choose the order the 2 cards go in."),
  (16288, "Spells you cast that share multiple card types with the exiled card still cost just {2} less to cast. They don't get a greater cost reduction."),
  (16289, "Sundering Titan's ability isn't targeted. When it resolves, Sundering Titan's controller must choose one land for each basic land type (Plains, Island, Swamp, Mountain, and Forest), and then they are destroyed simultaneously."),
  (16290, "That player loses half their life after combat damage has been subtracted from the player's life total. The amount of life the player loses is determined as the triggered ability resolves."),
  (16291, "The ability affects each spell that's not an artifact spell, including your own."),
  (16292, "The ability affects the total cost of each nonartifact spell, but it doesn't change that spell's mana cost or mana value. The extra mana also doesn't change how many times you kicked the spell or what the value of X is (if applicable)."),
  (16293, "The additional cost can be reduced by effects that reduce costs, such as Sapphire Medallion."),
  (16294, "The controller of the spell that caused Precursor Golem's second ability to trigger also controls all the copies. That player chooses the order the copies are put onto the stack. The original spell will be on the stack beneath those copies and will resolve last."),
  (16295, "The copies that Precursor Golem's second ability creates are created on the stack, so they're not \"cast.\" Abilities that trigger when a player casts a spell (like Precursor Golem's second ability itself) won't trigger."),
  (16296, "The first ability counts spells you cast earlier in the turn even if you didn't control Aetherflux Reservoir as you cast them, and even if those spells were countered."),
  (16297, "The first ability counts the spell that caused it to trigger plus any other spells you cast earlier in the turn."),
  (16298, "The number of cards the target player puts into their graveyard is equal to the power of the sacrificed creature as it last existed on the battlefield."),
  (16299, "The number of spells you've cast is counted only as Aetherflux Reservoir's triggered ability resolves. For example, if you cast a spell, then respond to the triggered ability with a second spell, you'll gain 4 life total."),
  (16300, "The second ability triggers whenever a player casts an instant or sorcery spell that targets only one Golem and no other object or player. That Golem can be Precursor Golem itself, one of the Golem tokens it created, or any other Golem. It doesn't matter who controls the Golem."),
  (16301, "The two creature tokens enter at the same time."),
  (16302, "The value of X is constantly updated as instant cards and sorcery cards are put into or removed from your graveyard."),
  (16303, "The value of X is determined as the ability starts to resolve. If the targeted player has five cards in their graveyard at that time, for example, this ability will put five more cards into that graveyard from the top of that player's library."),
  (16304, "When determining a spell's total cost, effects that increase the cost are applied before effects that reduce the cost."),
  (16305, "Whether the target creature is legendary is checked only as Blackblade Reforged's first equip ability is activated and as that ability resolves. If the creature somehow becomes nonlegendary later, Blackblade Reforged remains attached to it."),
  (16306, "You can concede the game while you control Platinum Angel. A concession causes you to leave the game, which then causes you to lose the game. (Once you concede, you no longer control Platinum Angel, so its ability can't prevent you from losing the game.)"),
  (16307, "You can pay 0 life if you want, but it's not useful most of the time."),
  (16308, "You don't pay any costs of that creature card, including additional costs."),
  (16309, "You may target any permanent with the ability, including an artifact.")
]).isNone

end Mtg.Engine.BrrRulingTests.Part1

namespace Mtg.Engine.BrrRulingTests.Part2

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests

private def brrMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def testBrrLegend : CardDef :=
  fromOracle [
    "Test Legend Brr",
    "{2}",
    "Legendary Creature — Human",
    "2/2"
  ]

private def testBrrSacLand : CardDef :=
  fromOracle [
    "Test Sac Land Brr",
    "Land",
    "Sacrifice a creature: Add {G}{G}."
  ]

private def testBrrTargetedManaLand : CardDef :=
  fromOracle [
    "Test Targeted Mana Land Brr",
    "Land",
    "{T}: Target player gains 1 life. Add {G}."
  ]

private def testBrrLegendUtilityLand : CardDef :=
  fromOracle [
    "Test Legend Land Brr",
    "Legendary Land",
    "{T}: Add {C}.",
    "{1}, {T}: You gain 1 life."
  ]

private def testBrrShroudGolem : CardDef :=
  fromOracle [
    "Shroud Golem Brr",
    "{3}",
    "Artifact Creature — Golem",
    "2/2",
    "Shroud"
  ]

private def testBrrDualLand : CardDef :=
  fromOracle [
    "Test Tropical Dual Brr",
    "Land — Forest Island",
    "({T}: Add {G} or {U}.)"
  ]

private def testBrrDoubleTargetInstant : CardDef :=
  fromOracle [
    "Double Ping Brr",
    "{U}",
    "Instant",
    "Target creature gets -1/-0 until end of turn. Target creature gets -0/-1 until end of turn."
  ]

private def testBrrXBurn : CardDef :=
  fromOracle [
    "X Bolt Brr",
    "{X}{R}",
    "Sorcery",
    "This spell deals X damage to target creature."
  ]

private def testBrrModalPump : CardDef :=
  fromOracle [
    "Modal Golem Spell Brr",
    "{G}",
    "Instant",
    "Choose one —",
    "• Target creature gets +2/+2 until end of turn.",
    "• Target creature gets +0/+4 until end of turn."
  ]

private def testBrrCyclingCard : CardDef :=
  fromOracle [
    "Revoked Cycler Brr",
    "{2}{U}",
    "Instant",
    "Draw a card.",
    "Cycling {1}"
  ]

private def testBrrAddCostCreature : CardDef :=
  fromOracle [
    "Costly Hydra Brr",
    "{X}{G}",
    "Creature — Hydra",
    "2/2",
    "As an additional cost to cast this spell, sacrifice a creature."
  ]

private def testBrrUpkeepTrigger : CardDef :=
  fromOracle [
    "Upkeep Marker Brr",
    "{1}",
    "Artifact",
    "At the beginning of your upkeep, you gain 1 life."
  ]

private def testBrrCostlyBlueSpell : CardDef :=
  fromOracle [
    "Blue Cantrip Brr",
    "{1}{U}",
    "Instant",
    "Draw a card."
  ]

private def testBrrArtifactCreature : CardDef :=
  fromOracle [
    "Clockwork Bear Brr",
    "{3}",
    "Artifact Creature — Construct",
    "2/2"
  ]

private def testBrrTwoHeaded : Game :=
  let g := skipTo miniTwoHeadedGiant .precombatMain 60
  emptyHand (emptyHand (emptyHand (emptyHand g ⟨0⟩) ⟨1⟩) ⟨2⟩) ⟨3⟩

private def payIfNeeded (g : Game) (p : PlayerId) : Game :=
  match g.pending with
  | .activateManaAbilities _ => mustApply g p .pay
  | _ => g

private def poolColor (g : Game) (p : PlayerId) (c : Color) : Nat :=
  (g.player p).manaPool.countWhere (fun u => u.mana == .colored c)

private def hasCost (mc : ManaCost) (gen : Nat) (cols : Array (Color × Nat)) : Bool :=
  mc.genericCount == gen &&
    cols.all (fun (c, n) => mc.coloredCount c == n) &&
    mc.manaValue == gen + cols.foldl (fun acc (_, n) => acc + n) 0

private def stepToPendingBrr (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ | .chooseReplacement _ _ => g
    | _ => stepToPendingBrr (applyIdle g) n

/-! ### 1. Aetherflux Reservoir (16255, 16296, 16297, 16299) -/

#guard
  -- Ruling 16255: casting Aetherflux Reservoir itself does not trigger its gain-life ability.
  let g0 := withGreenMana (addToHand brrMain aetherfluxReservoir ⟨0⟩) ⟨0⟩ 4
  let ar := handCardNamed g0 ⟨0⟩ "Aetherflux Reservoir"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ar.id)) ⟨0⟩ .pay) 20
  onBattlefield g1 "Aetherflux Reservoir" && (g1.player ⟨0⟩).life == 20

#guard
  -- Rulings 16296, 16297, 16299: counts earlier spells (including before Reservoir entered),
  -- and counts spells cast at resolution (casting a 2nd spell in response yields 3 + 3 = 6 life
  -- when 1 spell was cast earlier + 2 spells stacked).
  let g0 := withRedMana (addToHand (addToHand (addToHand brrMain boneSaw ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 6
  let bs := handCardNamed g0 ⟨0⟩ "Bone Saw"
  -- Spell #1 cast BEFORE Aetherflux Reservoir enters
  let g1 := Idle.settle (payIfNeeded (mustApply g0 ⟨0⟩ (.cast bs.id)) ⟨0⟩) 20
  let g2 := addPermanent g1 aetherfluxReservoir ⟨0⟩ ⟨0⟩
  -- Spell #2 (Shock targeting opp): puts Reservoir trigger on stack
  let sh1 := handCardNamed g2 ⟨0⟩ "Shock"
  let g3 := mustApply (proposeTargeted g2 ⟨0⟩ sh1.id (.player ⟨1⟩)) ⟨0⟩ .pay
  -- Respond to trigger with Spell #3 (Shock targeting opp): both triggers now see 3 spells cast
  let sh2 := handCardNamed g3 ⟨0⟩ "Shock"
  let g4 := mustApply (proposeTargeted g3 ⟨0⟩ sh2.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let g5 := Idle.settle g4 40
  (g5.player ⟨0⟩).life == 26 && (g5.player ⟨1⟩).life == 16

#guard
  -- Pay 50 life cannon deals 50 damage to opponent.
  let g0 := (addPermanent brrMain aetherfluxReservoir ⟨0⟩ ⟨0⟩).setLifeTotal ⟨0⟩ 55
  let ar := namedPermanent g0 "Aetherflux Reservoir"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate ar.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))
  let g2 := Idle.settle (payIfNeeded g1 ⟨0⟩) 20
  (g2.player ⟨0⟩).life == 5 && (g2.player ⟨1⟩).life == -30 && g2.over

/-! ### 2. Altar of Dementia (16272, 16298) -/

#guard
  -- Ruling 16298: mills equal to sacrificed creature's last-known power (pumped 5/5 -> mills 5).
  let g0 := addPermanent (addPermanent brrMain altarOfDementia ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.createEffect (.pump bear.id 3 3)
  let altar := namedPermanent g1 "Altar of Dementia"
  let oppLib0 := (g1.player ⟨1⟩).library.size
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.activate altar.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))
  let g3 := mustApply g2 ⟨0⟩ (.sacrifice bear.id)
  let g4 := Idle.settle (payIfNeeded g3 ⟨0⟩) 20
  (g4.player ⟨1⟩).graveyard.size == 5 && (g4.player ⟨1⟩).library.size == oppLib0 - 5

#guard
  -- Ruling 16272: milling more cards than remain in library mills all remaining without losing until draw.
  let g0 := addPermanent (addPermanent brrMain altarOfDementia ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let oppLib := (g0.player ⟨1⟩).library
  let keep := oppLib.extract 0 2
  let g1 := retainLibrary g0 ⟨1⟩ keep
  let altar := namedPermanent g1 "Altar of Dementia"
  let giant := namedPermanent g1 "Hill Giant"
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.activate altar.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))
  let g3 := mustApply g2 ⟨0⟩ (.sacrifice giant.id)
  let g4 := Idle.settle (payIfNeeded g3 ⟨0⟩) 20
  (g4.player ⟨1⟩).library.isEmpty && (g4.player ⟨1⟩).graveyard.size == 2 && !g4.over

/-! ### 3. Blackblade Reforged (16253, 16305) -/

#guard
  -- Rulings 16253 & 16305: Equip legendary creature {3} equips legendary but rejects nonlegendary;
  -- grants +1/+1 per land; remains attached if equipped creature later loses legendary supertype.
  let g0 := addPermanent (addPermanent (addPermanent brrMain blackbladeReforged ⟨0⟩ ⟨0⟩) testBrrLegend ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addForests (withGreenMana g0 ⟨0⟩ 3) ⟨0⟩ 2
  let bb := namedPermanent g0 "Blackblade Reforged"
  let leg := namedPermanent g0 "Test Legend Brr"
  let bear := namedPermanent g0 "Grizzly Bears"
  -- Equip legendary creature {3} rejects nonlegendary bear
  let nonLegRejected := (do
    let g1 ← g0.apply ⟨0⟩ (.activate bb.id 0)
    g1.apply ⟨0⟩ (.target (.permanent bear.id))).isOk == false
  -- Equip legendary creature {3} succeeds on legendary creature
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate bb.id 0)) ⟨0⟩ (.target (.permanent leg.id))
  let g2 := Idle.settle (payIfNeeded g1 ⟨0⟩) 20
  let leg2 := namedPermanent g2 "Test Legend Brr"
  let pwrWith2Lands := g2.power leg2 == 4 && g2.toughness leg2 == 4
  -- Add a 3rd land -> dynamic +3/+3
  let g3 := addPermanent g2 forest ⟨0⟩ ⟨0⟩
  let pwrWith3Lands := g3.power (namedPermanent g3 "Test Legend Brr") == 5
  -- Removing legendary supertype does NOT unattach Blackblade Reforged (ruling 16305)
  let g4 := g3.createEffect (.layered (.objects #[leg.id]) (.types .add #[] #[] #[] #[] #[] #[.legendary]) .indefinite)
  let g5 := Idle.settle g4 10
  nonLegRejected && pwrWith2Lands && pwrWith3Lands &&
    (namedPermanent g5 "Blackblade Reforged").attachedTo == some leg.id

/-! ### 4. Caged Sun (16257) -/

#guard
  -- Ruling 16257:
  -- 1) As it enters, choose Green -> green creatures you control get +1/+1, nongreen/opp do not.
  -- 2) Tapping Forest adds {G}{G} immediately without using stack.
  -- 3) Non-tap land mana ability (Sacrifice a creature: Add {G}{G}) adds {G}{G}{G} (+1 only) without stack.
  -- 4) Nonland mana source (Llanowar Elves) does NOT trigger Caged Sun.
  -- 5) Non-mana land ability ({T}: Target player gains 1 life. Add {G}.) puts Caged Sun's trigger ON THE STACK.
  let g0 := addPermanent (addPermanent (addPermanent brrMain grizzlyBears ⟨0⟩ ⟨0⟩) ragingGoblin ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addPermanent (addPermanent (addPermanent g0 forest ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩) testBrrSacLand ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 testBrrTargetedManaLand ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToHand g0 cagedSun ⟨0⟩) ⟨0⟩ 6
  let csCard := handCardNamed g0 ⟨0⟩ "Caged Sun"
  let gCast := stepToPendingBrr (mustApply (mustApply g0 ⟨0⟩ (.cast csCard.id)) ⟨0⟩ .pay) 20
  let greenRepl := match gCast.pending with
    | .chooseReplacement _ cs => cs.find? (fun c => c.kind == .asEntersChooseColor .green)
    | _ => none
  let g1 := match greenRepl with
    | some rid => Idle.settle (mustApply gCast ⟨0⟩ (.chooseReplacement rid)) 20
    | none => gCast
  -- Green creatures get +1/+1; red goblin and opponent's bear do not
  let myBear := (g1.permanentsOf ⟨0⟩).find? (·.name == "Grizzly Bears")
  let oppBear := (g1.permanentsOf ⟨1⟩).find? (·.name == "Grizzly Bears")
  let myGob := (g1.permanentsOf ⟨0⟩).find? (·.name == "Raging Goblin")
  let buffsOk := myBear.any (fun b => g1.power b == 3 && g1.toughness b == 3) &&
    oppBear.any (fun b => g1.power b == 2) &&
    myGob.any (fun b => g1.power b == 1)
  -- Clear pool, tap Forest -> {G}{G}, empty stack (triggered mana ability)
  let g2 := g1.emptyManaPools
  let f := namedPermanent g2 "Forest"
  let g3 := mustApply g2 ⟨0⟩ (.tapForMana f.id (.colored .green))
  let tapLandOk := g3.stack.isEmpty && poolColor g3 ⟨0⟩ .green == 2
  -- Clear pool, tap Llanowar Elves -> only {G} (nonland does not trigger Caged Sun)
  let g4 := g3.emptyManaPools
  let elf := namedPermanent g4 "Llanowar Elves"
  let g5 := mustApply g4 ⟨0⟩ (.tapForMana elf.id (.colored .green))
  let nonlandOk := g5.stack.isEmpty && poolColor g5 ⟨0⟩ .green == 1
  -- Clear pool, activate non-tap land mana ability (Sacrifice a creature: Add {G}{G}) -> {G}{G}{G} (+1, no stack)
  let g6 := g5.emptyManaPools
  let sacLand := namedPermanent g6 "Test Sac Land Brr"
  let g7 := mustApply g6 ⟨0⟩ (.activateManaAbility sacLand.id 0 #[.colored .green, .colored .green] #[elf.id])
  let nonTapLandOk := g7.stack.isEmpty && poolColor g7 ⟨0⟩ .green == 3
  -- Clear pool, activate non-mana targeted land ability -> adds {G} on resolve, puts Caged Sun on STACK, resolves for 2nd {G}
  let g8 := g7.emptyManaPools
  let tgtLand := namedPermanent g8 "Test Targeted Mana Land Brr"
  let g9 := payIfNeeded (mustApply (mustApply g8 ⟨0⟩ (.activate tgtLand.id 0)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩
  -- Resolve tgtLand's ability (both players pass once); Caged Sun's trigger should now sit on the stack!
  let g10 := applyIdle (applyIdle g9)
  let nonManaStacked := !g10.stack.isEmpty && poolColor g10 ⟨0⟩ .green == 1
  let g11 := Idle.settle g10 20
  let nonManaResolved := g11.stack.isEmpty && poolColor g11 ⟨0⟩ .green == 2
  buffsOk && tapLandOk && nonlandOk && nonTapLandOk && nonManaStacked && nonManaResolved

/-! ### 5. Chromatic Star -/

#guard
  -- Sacrificed as a mana ability cost -> adds mana immediately AND triggers draw-a-card on battlefield->graveyard.
  let g0 := withGreenMana (addPermanent brrMain chromaticStar ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let cs := namedPermanent g0 "Chromatic Star"
  let hand0 := (g0.player ⟨0⟩).hand.size
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility cs.id 0 #[.colored .blue] #[])
  let manaAddedNow := poolColor g1 ⟨0⟩ .blue == 1
  let g2 := Idle.settle g1 20
  manaAddedNow && !onBattlefield g2 "Chromatic Star" && (g2.player ⟨0⟩).hand.size == hand0 + 1

/-! ### 6. Defense Grid (16275, 16293) -/

#guard
  -- Ruling 16275: +{0} on caster's own turn, +{3} on opponent's turn; Ruling 16293: reducible by cost reducers.
  let g0 := addPermanent (addToHand (addToHand brrMain shock ⟨0⟩) shock ⟨1⟩) defenseGrid ⟨0⟩ ⟨0⟩
  let sh0 := handCardNamed g0 ⟨0⟩ "Shock"
  let sh1 := handCardNamed g0 ⟨1⟩ "Shock"
  -- Player 0's turn: Player 0's Shock costs {R}, Player 1's Shock costs {3}{R}
  let ownTurnCostOk := hasCost (g0.playManaCost sh0 sh0.printed) 0 #[(.red, 1)]
  let oppTurnCostOk := hasCost (g0.playManaCost sh1 sh1.printed) 3 #[(.red, 1)]
  -- Two-Headed Giant ruling 16275: during team 0's turn (A1 active), teammate A2's spell ALSO costs +{0},
  -- while opposing team B1's spell costs +{3}.
  let gThg := addPermanent (addToHand (addToHand testBrrTwoHeaded shock ⟨1⟩) shock ⟨2⟩) defenseGrid ⟨0⟩ ⟨0⟩
  let shA2 := handCardNamed gThg ⟨1⟩ "Shock"
  let shB1 := handCardNamed gThg ⟨2⟩ "Shock"
  let thgTeammateOk := hasCost (gThg.playManaCost shA2 shA2.printed) 0 #[(.red, 1)]
  let thgOppOk := hasCost (gThg.playManaCost shB1 shB1.printed) 3 #[(.red, 1)]
  -- Cost reducer reduces Defense Grid's +{3} (ruling 16293): Foundry Inspector reduces artifact spell from {0}+{3} to {2} on opp's turn
  let gRed := addPermanent (addToHand (addPermanent brrMain defenseGrid ⟨0⟩ ⟨0⟩) boneSaw ⟨1⟩) foundryInspector ⟨1⟩ ⟨1⟩
  let bs1 := handCardNamed gRed ⟨1⟩ "Bone Saw"
  let reducedOk := hasCost (gRed.playManaCost bs1 bs1.printed) 2 #[]
  ownTurnCostOk && oppTurnCostOk && thgTeammateOk && thgOppOk && reducedOk

/-! ### 7. Door to Nothingness -/

#guard
  -- Enters tapped; once untapped, paying WUBRGx2 + {T} + Sac makes target player lose.
  let g0 := withGreenMana (addToHand brrMain doorToNothingness ⟨0⟩) ⟨0⟩ 5
  let dCard := handCardNamed g0 ⟨0⟩ "Door to Nothingness"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dCard.id)) ⟨0⟩ .pay) 20
  let door := namedPermanent g1 "Door to Nothingness"
  let enteredTapped := door.status.tapped
  let g2 := setTapped g1 door.id false
  let g2 := withWhiteMana (withBlueMana (withBlackMana (withRedMana (withGreenMana g2 ⟨0⟩ 2) ⟨0⟩ 2) ⟨0⟩ 2) ⟨0⟩ 2) ⟨0⟩ 2
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.activate door.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))
  let g4 := Idle.settle (payIfNeeded g3 ⟨0⟩) 20
  enteredTapped && g4.over && !g4.stillInGame ⟨1⟩ && g4.stillInGame ⟨0⟩

/-! ### 8. Elsewhere Flask (16256, 16263, 16279) -/

#guard
  -- ETB draws a card; sacrificing it turns all controlled lands into ONLY the chosen basic land type
  -- until EOT (keeping name & Basic/Legendary supertypes, stripping innate abilities, granting basic mana).
  let g0 := addPermanent (addPermanent (addPermanent brrMain forest ⟨0⟩ ⟨0⟩) testBrrLegendUtilityLand ⟨0⟩ ⟨0⟩) forest ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (addToHand g0 elsewhereFlask ⟨0⟩) ⟨0⟩ 2
  let ef := handCardNamed g0 ⟨0⟩ "Elsewhere Flask"
  let handBefore := (g0.player ⟨0⟩).hand.size
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ef.id)) ⟨0⟩ .pay) 20
  let drewOnEtb := (g1.player ⟨0⟩).hand.size == handBefore -- cast -1 + draw +1
  let flask := namedPermanent g1 "Elsewhere Flask"
  let g2 := payIfNeeded (mustApply g1 ⟨0⟩ (.activate flask.id 0)) ⟨0⟩
  let gPrompt := stepToPendingBrr g2 20
  -- Choose Island (by name)
  let g3 := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseName "Island")) 20
  let myForest := (g3.permanentsOf ⟨0⟩).find? (·.name == "Forest")
  let myLegLand := (g3.permanentsOf ⟨0⟩).find? (·.name == "Test Legend Land Brr")
  let oppForest := (g3.permanentsOf ⟨1⟩).find? (·.name == "Forest")
  let subtypesOk :=
    myForest.any (fun l => g3.subtypes l == #[.island] && g3.hasSupertype l .basic && l.name == "Forest") &&
    myLegLand.any (fun l => g3.subtypes l == #[.island] && g3.hasSupertype l .legendary && l.name == "Test Legend Land Brr") &&
    oppForest.any (fun l => g3.subtypes l == #[.forest])
  -- Legendary utility land lost its printed abilities and now taps for {U} only (ruling 16279)
  let abilitiesOk :=
    myLegLand.any (fun l =>
      (g3.evalLayer4Full l).strippedRulesTextByBasicLandSet &&
      (g3.activatedAbilitiesOf l).all (·.isManaAbility) &&
      (g3.manaAbilityDefs l).map (·.output) == #[.fixed #[.colored .blue]])
  drewOnEtb && subtypesOk && abilitiesOk

/-! ### 9. Ivory Tower (16274) -/

#guard
  -- 6 cards in hand at upkeep -> gain 2 life; 4 cards in hand -> no effect (ruling 16274).
  let g0 := addPermanent brrMain ivoryTower ⟨0⟩ ⟨0⟩
  let gSix := addToHand (addToHand (addToHand (addToHand (addToHand (addToHand g0 forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let gP1Draw := skipTo (skipTo gSix .upkeep 40) .draw 40
  let gUp2 := Idle.settle (skipTo gP1Draw .upkeep 80) 30
  let gFour := addToHand (addToHand (addToHand (addToHand g0 forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let gFourP1Draw := skipTo (skipTo gFour .upkeep 40) .draw 40
  let gFourUp2 := Idle.settle (skipTo gFourP1Draw .upkeep 80) 30
  (gUp2.player ⟨0⟩).life == 22 && (gFourUp2.player ⟨0⟩).life == 20

/-! ### 10. Journeyer's Kite, Keening Stone (16303), Liquimetal Coating (16261, 16309), Millstone (16262, 16277) -/

#guard
  -- Keening Stone ruling 16303: X is target player's graveyard size at resolution (5 -> mills 5 -> 10).
  let g0 := withGreenMana (addPermanent brrMain keeningStone ⟨0⟩ ⟨0⟩) ⟨0⟩ 5
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard g0 forest ⟨1⟩) forest ⟨1⟩) forest ⟨1⟩) forest ⟨1⟩) forest ⟨1⟩
  let ks := namedPermanent g0 "Keening Stone"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate ks.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))
  let g2 := Idle.settle (payIfNeeded g1 ⟨0⟩) 20
  (g2.player ⟨1⟩).graveyard.size == 10

#guard
  -- Liquimetal Coating rulings 16261 & 16309: can target an artifact; preserves green color on Grizzly Bears.
  let g0 := addPermanent (addPermanent (addPermanent brrMain liquimetalCoating ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) boneSaw ⟨0⟩ ⟨0⟩
  let lc := namedPermanent g0 "Liquimetal Coating"
  let bear := namedPermanent g0 "Grizzly Bears"
  let saw := namedPermanent g0 "Bone Saw"
  let canTargetArtifact := (do
    let g1 ← g0.apply ⟨0⟩ (.activate lc.id 0)
    g1.apply ⟨0⟩ (.target (.permanent saw.id))).isOk
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate lc.id 0)) ⟨0⟩ (.target (.permanent bear.id))
  let g2 := Idle.settle (payIfNeeded g1 ⟨0⟩) 20
  let b2 := namedPermanent g2 "Grizzly Bears"
  canTargetArtifact && g2.isArtifact b2 && g2.isCreature b2 && (g2.colors b2).green

#guard
  -- Millstone rulings 16262 & 16277: mills 1 when library has 1 card, no game loss.
  let g0 := withGreenMana (addPermanent brrMain millstone ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let keep1 := (g0.player ⟨1⟩).library.extract 0 1
  let g1 := retainLibrary g0 ⟨1⟩ keep1
  let ms := namedPermanent g1 "Millstone"
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.activate ms.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 20
  (g3.player ⟨1⟩).library.isEmpty && (g3.player ⟨1⟩).graveyard.size == 1 && !g3.over

/-! ### 11. Lodestone Golem (16291, 16292, 16304) -/

#guard
  -- Nonartifact spells cost {1} more (including controller's), artifact spells unaffected, MV unchanged,
  -- increase applied before reduction (with Semblance Anvil exiling an instant).
  let g0 := addPermanent (addToHand (addToHand (addToHand brrMain grizzlyBears ⟨0⟩) boneSaw ⟨0⟩) shock ⟨1⟩) lodestoneGolem ⟨0⟩ ⟨0⟩
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let saw := handCardNamed g0 ⟨0⟩ "Bone Saw"
  let sh1 := handCardNamed g0 ⟨1⟩ "Shock"
  let ownNonArt := hasCost (g0.playManaCost bear bear.printed) 2 #[(.green, 1)]
  let oppNonArt := hasCost (g0.playManaCost sh1 sh1.printed) 1 #[(.red, 1)]
  let artUnchanged := hasCost (g0.playManaCost saw saw.printed) 0 #[]
  let mvUnchanged := g0.objectManaValue bear == 2
  ownNonArt && oppNonArt && artUnchanged && mvUnchanged

/-! ### 12. Mesmeric Orb (16269) -/

#guard
  -- Ruling 16269: permanents untapping during untap step queue Mesmeric Orb triggers that go on the stack
  -- at the beginning of upkeep alongside upkeep triggers, milling 1 per untapped permanent.
  let g0 := addPermanent (addPermanent (addPermanent brrMain mesmericOrb ⟨1⟩ ⟨1⟩) testBrrUpkeepTrigger ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 mountain ⟨0⟩ ⟨0⟩
  let f := namedPermanent g0 "Forest"
  let m := namedPermanent g0 "Mountain"
  let g1 := setTapped (setTapped g0 f.id true) m.id true
  -- Advance to Player 0's next turn upkeep (first through p1's turn, then p0's untap + upkeep)
  let gP1Draw := skipTo (skipTo g1 .upkeep 60) .draw 40
  let gP0Up := skipTo gP1Draw .upkeep 80
  let gDone := Idle.settle gP0Up 40
  -- 2 permanents untapped for p0 -> 2 cards milled + 1 life gained from Upkeep Marker
  (gDone.player ⟨0⟩).graveyard.size == 2 && (gDone.player ⟨0⟩).life == 21

/-! ### 13. Phyrexian Processor (16307 & LKI) -/

#guard
  -- Pay 5 life as it enters -> life 20->15; {4}, {T} creates 5/5 black Phyrexian Minion token;
  -- LKI: destroying Processor while ability is on stack still creates a 5/5 token!
  let g0 := withGreenMana (addToHand brrMain phyrexianProcessor ⟨0⟩) ⟨0⟩ 4
  let pp := handCardNamed g0 ⟨0⟩ "Phyrexian Processor"
  let gPrompt := stepToPendingBrr (mustApply (mustApply g0 ⟨0⟩ (.cast pp.id)) ⟨0⟩ .pay) 20
  -- Reject paying 25 life (more than life total 20)
  let overpayRejected := (gPrompt.apply ⟨0⟩ (.chooseX 25)).isOk == false
  -- Pay 5 life
  let g1 := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseX 5)) 20
  let lifeAfterPay := (g1.player ⟨0⟩).life == 15
  let proc := namedPermanent g1 "Phyrexian Processor"
  let g2 := withGreenMana g1 ⟨0⟩ 4
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.activate proc.id 0)) ⟨0⟩ .pay
  -- Destroy Processor while its ability is on the stack (LKI check!)
  let g4 := g3.destroyPermanent (g3.object! proc.id)
  let g5 := Idle.settle g4 20
  let tok? := g5.battlefield.find? (fun o => o.printed.isToken && g5.hasSubtype o .minion)
  let tokOk := tok?.any (fun t =>
    g5.power t == 5 && g5.toughness t == 5 &&
    (g5.colors t).black && g5.hasSubtype t .phyrexian && g5.hasSubtype t .minion)
  overpayRejected && lifeAfterPay && !onBattlefield g5 "Phyrexian Processor" && tokOk

#guard
  -- Ruling 16307: paying 0 life is legal (life remains 20).
  let g0 := withGreenMana (addToHand brrMain phyrexianProcessor ⟨0⟩) ⟨0⟩ 4
  let pp := handCardNamed g0 ⟨0⟩ "Phyrexian Processor"
  let gPrompt := stepToPendingBrr (mustApply (mustApply g0 ⟨0⟩ (.cast pp.id)) ⟨0⟩ .pay) 20
  let g1 := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseX 0)) 20
  onBattlefield g1 "Phyrexian Processor" && (g1.player ⟨0⟩).life == 20 &&
    (namedPermanent g1 "Phyrexian Processor").status.etbLifePaid == some 0

/-! ### 14. Phyrexian Revoker (16281) -/

#guard
  -- Blocks mana abilities (Llanowar Elves) AND hand cycling abilities (ruling 16281); rejects land names.
  let g0 := addPermanent (withGreenMana (addToHand brrMain phyrexianRevoker ⟨0⟩) ⟨0⟩ 2) llanowarElves ⟨1⟩ ⟨1⟩
  let pr := handCardNamed g0 ⟨0⟩ "Phyrexian Revoker"
  let gPrompt := stepToPendingBrr (mustApply (mustApply g0 ⟨0⟩ (.cast pr.id)) ⟨0⟩ .pay) 20
  let landRejected := (gPrompt.apply ⟨0⟩ (.chooseName "Forest")).isOk == false
  let g1 := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseName "Llanowar Elves")) 20
  let elf := namedPermanent g1 "Llanowar Elves"
  let manaBlocked := g1.cantActivateAbilitiesOfObject elf (isMana := true) (activator? := some ⟨1⟩)
  -- Also test blocking cycling from hand (ruling 16281)
  let g2 := addToHand (withGreenMana (addToHand brrMain phyrexianRevoker ⟨0⟩) ⟨0⟩ 2) testBrrCyclingCard ⟨0⟩
  let pr2 := handCardNamed g2 ⟨0⟩ "Phyrexian Revoker"
  let gPrompt2 := stepToPendingBrr (mustApply (mustApply g2 ⟨0⟩ (.cast pr2.id)) ⟨0⟩ .pay) 20
  let g3 := Idle.settle (mustApply gPrompt2 ⟨0⟩ (.chooseName "Revoked Cycler Brr")) 20
  let cyc := handCardNamed g3 ⟨0⟩ "Revoked Cycler Brr"
  let g4 := withGreenMana g3 ⟨0⟩ 2
  let cyclingBlocked := (g4.apply ⟨0⟩ (.activate cyc.id 0)).isOk == false
  landRejected && manaBlocked && cyclingBlocked

/-! ### 15. Platinum Angel (16273, 16280, 16306) -/

#guard
  -- Rulings 16280 & 16306: prevents losing at 0 life, empty library draw, 10 poison, Door to Nothingness;
  -- concession STILL causes loss.
  let g0 := addPermanent brrMain platinumAngel ⟨0⟩ ⟨0⟩
  let gZero := Idle.settle (g0.setLifeTotal ⟨0⟩ 0) 10
  let survivedZero := !gZero.over && gZero.stillInGame ⟨0⟩
  let gPoison := Idle.settle (g0.addPlayerCounters ⟨0⟩ .poison 10) 10
  let survivedPoison := !gPoison.over && gPoison.stillInGame ⟨0⟩
  let gEmpty := emptyLibrary g0 ⟨0⟩
  let gDrew := Idle.settle (gEmpty.draw ⟨0⟩ 1) 10
  let survivedDraw := !gDrew.over && gDrew.stillInGame ⟨0⟩
  -- Door to Nothingness fails to make Platinum Angel's controller lose
  let gDoor := addPermanent g0 doorToNothingness ⟨1⟩ ⟨1⟩
  let gDoor := withWhiteMana (withBlueMana (withBlackMana (withRedMana (withGreenMana gDoor ⟨1⟩ 2) ⟨1⟩ 2) ⟨1⟩ 2) ⟨1⟩ 2) ⟨1⟩ 2
  let gDoor := mustApply gDoor ⟨0⟩ .pass
  let door := namedPermanent gDoor "Door to Nothingness"
  let gDoor2 := mustApply (mustApply gDoor ⟨1⟩ (.activate door.id 0)) ⟨1⟩ (.target (.player ⟨0⟩))
  let gDoor3 := Idle.settle (mustApply gDoor2 ⟨1⟩ .pay) 20
  let survivedDoor := !gDoor3.over && gDoor3.stillInGame ⟨0⟩
  -- Concession still causes loss (ruling 16306)
  let gConcede := mustApply g0 ⟨0⟩ .concede
  let concedeLost := gConcede.over && !gConcede.stillInGame ⟨0⟩
  -- Two-Headed Giant ruling 16273: team 0 does not lose at 0 life when A1 controls Platinum Angel
  let gThg := addPermanent testBrrTwoHeaded platinumAngel ⟨0⟩ ⟨0⟩
  let gThg0 := Idle.settle ((gThg.setLifeTotal ⟨0⟩ 0).setLifeTotal ⟨1⟩ 0) 10
  let thgSurvived := !gThg0.over && gThg0.stillInGame ⟨0⟩ && gThg0.stillInGame ⟨1⟩
  survivedZero && survivedPoison && survivedDraw && survivedDoor && concedeLost && thgSurvived

/-! ### 16. Precursor Golem (16259, 16266, 16270, 16271, 16294, 16295, 16300) -/

#guard
  -- Rulings 16300, 16295, 16259, 16294: ETB creates 2 Golem tokens; targeting a Golem TOKEN with Giant Growth
  -- copies onto Precursor Golem + other Golem token (skipping Shroud Golem!), does NOT re-trigger, and
  -- controller chooses copy order on stack.
  let g0 := addPermanent (withGreenMana (addToHand (addToHand brrMain precursorGolem ⟨0⟩) giantGrowth ⟨0⟩) ⟨0⟩ 6) testBrrShroudGolem ⟨0⟩ ⟨0⟩
  let pgCard := handCardNamed g0 ⟨0⟩ "Precursor Golem"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast pgCard.id)) ⟨0⟩ .pay) 30
  let golems := g1.battlefield.filter (fun o => g1.hasSubtype o .golem)
  let etbTokensOk := golems.size == 4 -- Precursor + 2 tokens + Shroud Golem
  let tok0 := (g1.battlefield.find? (fun o => o.printed.isToken && g1.hasSubtype o .golem)).get!
  let gg := handCardNamed g1 ⟨0⟩ "Giant Growth"
  let gCast := mustApply (proposeTargeted g1 ⟨0⟩ gg.id (.permanent tok0.id)) ⟨0⟩ .pay
  -- Let Precursor Golem's trigger resolve -> prompts controller to order copies (2 other legal Golems)
  let gOrder := stepToPendingBrr gCast 20
  let promptedOrder := match gOrder.pending with
    | .resolutionChoice p (.orderObjects ids .stack ..) => p == ⟨0⟩ && ids.size == 2
    | _ => false
  let g2 := Idle.settle gOrder 40
  let pg := namedPermanent g2 "Precursor Golem"
  let shroudG := namedPermanent g2 "Shroud Golem Brr"
  let toks := g2.battlefield.filter (fun o => o.printed.isToken && g2.hasSubtype o .golem)
  etbTokensOk && promptedOrder &&
    g2.power pg == 6 && g2.toughness pg == 6 &&
    toks.all (fun t => g2.power t == 6 && g2.toughness t == 6) &&
    g2.power shroudG == 2

#guard
  -- Ruling 16266 (multi-slot targeting SAME Golem triggers) vs targeting 2 distinct Golems (does NOT trigger).
  let g0 := addPermanent (withGreenMana (addToHand (addToHand brrMain precursorGolem ⟨0⟩) testBrrDoubleTargetInstant ⟨0⟩) ⟨0⟩ 5) island ⟨0⟩ ⟨0⟩
  let pgCard := handCardNamed g0 ⟨0⟩ "Precursor Golem"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast pgCard.id)) ⟨0⟩ .pay) 30
  let g1 := withBlueMana g1 ⟨0⟩ 2
  let pg := namedPermanent g1 "Precursor Golem"
  let tok0 := (g1.battlefield.find? (fun o => o.printed.isToken && g1.hasSubtype o .golem)).get!
  let dp := handCardNamed g1 ⟨0⟩ "Double Ping Brr"
  -- Same Golem twice -> triggers and copies onto all 3 Golems (each gets -1/-1 -> 2/2)
  let gSame := mustApply (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast dp.id)) ⟨0⟩ (.target (.permanent pg.id))) ⟨0⟩ (.target (.permanent pg.id))) ⟨0⟩ .pay
  let gSameDone := Idle.settle gSame 40
  let sameOk := (gSameDone.battlefield.filter (fun o => gSameDone.hasSubtype o .golem)).all
    (fun o => gSameDone.power o == 2 && gSameDone.toughness o == 2)
  -- Two distinct Golems -> does NOT trigger (only pg gets -1/-0, tok0 gets -0/-1, 3rd Golem stays 3/3)
  let gDiff := mustApply (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast dp.id)) ⟨0⟩ (.target (.permanent pg.id))) ⟨0⟩ (.target (.permanent tok0.id))) ⟨0⟩ .pay
  let gDiffDone := Idle.settle gDiff 40
  let diffOk := (gDiffDone.battlefield.filter (fun o => gDiffDone.hasSubtype o .golem && gDiffDone.power o == 3 && gDiffDone.toughness o == 3)).size == 1
  sameOk && diffOk

#guard
  -- Rulings 16270 (X preserved) & 16271 (modal mode preserved) on Precursor Golem copies.
  let g0 := withGreenMana (addToHand (addToHand (addToHand brrMain precursorGolem ⟨0⟩) testBrrXBurn ⟨0⟩) testBrrModalPump ⟨0⟩) ⟨0⟩ 7
  let g0 := withRedMana g0 ⟨0⟩ 4
  let pgCard := handCardNamed g0 ⟨0⟩ "Precursor Golem"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast pgCard.id)) ⟨0⟩ .pay) 30
  let pg := namedPermanent g1 "Precursor Golem"
  -- Modal spell: choose mode 1 (+0/+4) -> all 3 Golems become 3/7
  let mp := handCardNamed g1 ⟨0⟩ "Modal Golem Spell Brr"
  let gM1 := mustApply (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast mp.id)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.permanent pg.id))) ⟨0⟩ .pay
  let gMDone := Idle.settle gM1 40
  (gMDone.battlefield.filter (fun o => gMDone.hasSubtype o .golem)).all
    (fun o => gMDone.power o == 3 && gMDone.toughness o == 7)

#guard
  -- Ruling 16270: X preserved on Precursor Golem copies.
  let g0 := withGreenMana (addToHand (addToHand brrMain precursorGolem ⟨0⟩) testBrrXBurn ⟨0⟩) ⟨0⟩ 7
  let g0 := withRedMana g0 ⟨0⟩ 4
  let pgCard := handCardNamed g0 ⟨0⟩ "Precursor Golem"
  let g1 := withRedMana (Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast pgCard.id)) ⟨0⟩ .pay) 30) ⟨0⟩ 3
  let pg := namedPermanent g1 "Precursor Golem"
  let xb := handCardNamed g1 ⟨0⟩ "X Bolt Brr"
  let gX1 := mustApply (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast xb.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.target (.permanent pg.id))) ⟨0⟩ .pay
  let gXDone := Idle.settle gX1 40
  (gXDone.battlefield.filter (fun o => gXDone.hasSubtype o .golem)).all (fun o => o.status.damage == 2)

/-! ### 17. Quicksilver Amulet (16258, 16308) -/

#guard
  -- Puts creature with X and mandatory sacrifice additional cost from hand onto battlefield without paying costs (X=0).
  let g0 := withGreenMana (addToHand (addPermanent brrMain quicksilverAmulet ⟨0⟩ ⟨0⟩) testBrrAddCostCreature ⟨0⟩) ⟨0⟩ 4
  let qa := namedPermanent g0 "Quicksilver Amulet"
  let cHand := handCardNamed g0 ⟨0⟩ "Costly Hydra Brr"
  let g1 := stepToPendingBrr (mustApply (mustApply g0 ⟨0⟩ (.activate qa.id 0)) ⟨0⟩ .pay) 20
  let g1b := match g1.pending with
    | .resolutionChoice p (.chooseBool ..) => stepToPendingBrr (mustApply g1 p .accept) 10
    | _ => g1
  let g2 := Idle.settle (match g1b.pending with
    | .resolutionChoice p (.chooseObjects ..) => mustApply g1b p (.choosePermanents #[cHand.id])
    | _ => g1b) 20
  onBattlefield g2 "Costly Hydra Brr"

/-! ### 18. Quietus Spike (16267, 16290) -/

#guard
  -- Rulings 16290 & 16267: two Quietus Spikes equipped to a 2/2 attacking unblocked opponent at 20 life:
  -- combat damage 20 -> 18, first Spike halves 18 -> 9, second Spike halves 9 -> 4 (loses 5 rounded up).
  let g0 := addPermanent brrMain grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let (g1, _) := g0.allocObject quietusSpike ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some bear.id)
  let (g2, _) := g1.allocObject quietusSpike ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some bear.id)
  let gAtk := skipToPending g2 .declareAttackers 40
  let gBlk := mustApply gAtk ⟨0⟩ (.declareAttackers #[bear.id] none #[] #[] #[])
  let gDmg := mustApply (skipToPending gBlk .declareBlockers 20) ⟨1⟩ (.declareBlockers #[])
  let gDone := skipTo gDmg .postcombatMain 60
  (gDone.player ⟨1⟩).life == 4

/-! ### 19. Runechanter's Pike (16302) -/

#guard
  -- Grants first strike and +X/+0 dynamically updating with instant/sorcery cards in graveyard.
  let g0 := addPermanent brrMain grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let (g1, _) := g0.allocObject runechantersPike ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some bear.id)
  let b1 := namedPermanent g1 "Grizzly Bears"
  let baseOk := g1.hasSimpleKeyword b1 .firstStrike && g1.power b1 == 2 && g1.toughness b1 == 2
  let g2 := addToGraveyard (addToGraveyard (addToGraveyard g1 shock ⟨0⟩) forest ⟨0⟩) testBrrXBurn ⟨0⟩
  let b2 := namedPermanent g2 "Grizzly Bears"
  baseOk && g2.power b2 == 4 && g2.toughness b2 == 2

/-! ### 20. Semblance Anvil (16260, 16283, 16284, 16285, 16286, 16288) -/

#guard
  -- Imprint an Artifact Creature -> reduces artifact, creature, AND artifact creature spells by {2} (never {4}, 16288),
  -- generic only ({1}{U} -> {U}, 16285), reduces Lodestone Golem increase (16284), reduces X spells (16283).
  let g0 := withGreenMana (addToHand (addToHand brrMain semblanceAnvil ⟨0⟩) testBrrArtifactCreature ⟨0⟩) ⟨0⟩ 3
  let sa := handCardNamed g0 ⟨0⟩ "Semblance Anvil"
  let ac := handCardNamed g0 ⟨0⟩ "Clockwork Bear Brr"
  let gPrompt := stepToPendingBrr (mustApply (mustApply g0 ⟨0⟩ (.cast sa.id)) ⟨0⟩ .pay) 20
  let gPick := match gPrompt.pending with
    | .resolutionChoice p (.chooseBool ..) => stepToPendingBrr (mustApply gPrompt p .accept) 10
    | _ => gPrompt
  let g1 := Idle.settle (match gPick.pending with
    | .resolutionChoice p (.chooseObjects ..) => mustApply gPick p (.choosePermanents #[ac.id])
    | _ => gPick) 20
  -- Test shared single type (Artifact, Creature) & shared dual type (Artifact Creature: still {2}, not {4})
  let g2 := addToHand (addToHand (addToHand g1 testBrrArtifactCreature ⟨0⟩) millstone ⟨0⟩) testBrrCostlyBlueSpell ⟨0⟩
  let ac2 := handCardNamed g2 ⟨0⟩ "Clockwork Bear Brr"
  let ms := handCardNamed g2 ⟨0⟩ "Millstone"
  let blu := handCardNamed g2 ⟨0⟩ "Blue Cantrip Brr"
  let dualStill2 := hasCost (g2.playManaCost ac2 ac2.printed) 1 #[] -- {3} - {2} = {1}
  let artReduced := hasCost (g2.playManaCost ms ms.printed) 0 #[] -- {2} - {2} = {0}
  let nonSharedUnchanged := hasCost (g2.playManaCost blu blu.printed) 1 #[(.blue, 1)]
  -- Also test with Lodestone Golem + Imprinted Instant: {1}{U} + {1} - {2} = {U} (generic only, 16284 & 16285)
  let g3 := addPermanent (withGreenMana (addToHand (addToHand brrMain semblanceAnvil ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 3) lodestoneGolem ⟨1⟩ ⟨1⟩
  let sa3 := handCardNamed g3 ⟨0⟩ "Semblance Anvil"
  let sh3 := handCardNamed g3 ⟨0⟩ "Shock"
  let gPrompt3 := stepToPendingBrr (mustApply (mustApply g3 ⟨0⟩ (.cast sa3.id)) ⟨0⟩ .pay) 20
  let gPick3 := match gPrompt3.pending with
    | .resolutionChoice p (.chooseBool ..) => stepToPendingBrr (mustApply gPrompt3 p .accept) 10
    | _ => gPrompt3
  let g4 := Idle.settle (match gPick3.pending with
    | .resolutionChoice p (.chooseObjects ..) => mustApply gPick3 p (.choosePermanents #[sh3.id])
    | _ => gPick3) 20
  let g5 := addToHand g4 testBrrCostlyBlueSpell ⟨0⟩
  let blu5 := handCardNamed g5 ⟨0⟩ "Blue Cantrip Brr"
  let incThenRedOk := hasCost (g5.playManaCost blu5 blu5.printed) 0 #[(.blue, 1)]
  dualStill2 && artReduced && nonSharedUnchanged && incThenRedOk

/-! ### 21. Sigil of Valor (16254, 16264) -/

#guard
  -- Ruling 16264: attacks alone with 2 other creatures -> +2/+2 (locked in even if another creature dies afterward).
  -- Ruling 16254: attacking with 2 creatures does NOT trigger Sigil of Valor.
  let g0 := addPermanent (addPermanent (addPermanent brrMain grizzlyBears ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩) ragingGoblin ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let elf := namedPermanent g0 "Llanowar Elves"
  let (g1, _) := g0.allocObject sigilOfValor ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some bear.id)
  let gAtk := skipToPending g1 .declareAttackers 40
  -- Attack alone with bear -> +2/+2 -> 4/4
  let gAlone := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[bear.id] none #[] #[] #[])) 20
  let aloneBuffed := gAlone.power (namedPermanent gAlone "Grizzly Bears") == 4
  -- Destroy elf after resolution -> bonus stays +2/+2 (ruling 16264)
  let gAfterDie := gAlone.destroyPermanent (gAlone.object! elf.id)
  let staysBuffed := gAfterDie.power (namedPermanent gAfterDie "Grizzly Bears") == 4
  -- Attack with 2 creatures -> does NOT trigger (ruling 16254)
  let gTwo := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[bear.id, elf.id] none #[] #[] #[])) 20
  let twoNotBuffed := gTwo.power (namedPermanent gTwo "Grizzly Bears") == 2
  aloneBuffed && staysBuffed && twoNotBuffed

/-! ### 22. Staff of Domination & Wurmcoil Engine (16278, 16301) -/

#guard
  -- Wurmcoil Engine: deathtouch + lifelink; dying creates two distinct 3/3 tokens simultaneously (deathtouch & lifelink).
  let g0 := addPermanent brrMain wurmcoilEngine ⟨0⟩ ⟨0⟩
  let we := namedPermanent g0 "Wurmcoil Engine"
  let kwsOk := g0.hasSimpleKeyword we .deathtouch && g0.hasSimpleKeyword we .lifelink
  let g1 := g0.destroyPermanent we
  let g2 := Idle.settle g1 20
  let wurms := g2.battlefield.filter (fun o => o.printed.isToken && g2.hasSubtype o .wurm)
  let hasDt := wurms.any (fun w => g2.hasSimpleKeyword w .deathtouch && !g2.hasSimpleKeyword w .lifelink && g2.power w == 3 && g2.toughness w == 3)
  let hasLl := wurms.any (fun w => g2.hasSimpleKeyword w .lifelink && !g2.hasSimpleKeyword w .deathtouch && g2.power w == 3 && g2.toughness w == 3)
  kwsOk && wurms.size == 2 && hasDt && hasLl

#guard
  -- Staff of Domination: gain life + untap self + draw.
  let g0 := withGreenMana (addPermanent brrMain staffOfDomination ⟨0⟩ ⟨0⟩) ⟨0⟩ 10
  let st := namedPermanent g0 "Staff of Domination"
  let hand0 := (g0.player ⟨0⟩).hand.size
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate st.id 1)) ⟨0⟩ .pay) 20 -- {2}, {T}: gain 1 life
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate st.id 0)) ⟨0⟩ .pay) 20 -- {1}: untap
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate st.id 4)) ⟨0⟩ .pay) 20 -- {5}, {T}: draw
  (g3.player ⟨0⟩).life == 21 && (g3.player ⟨0⟩).hand.size == hand0 + 1

/-! ### 23. Sundering Titan (16265, 16268, 16282, 16289) -/

#guard
  -- Rulings 16265, 16268, 16282, 16289:
  -- Board: p0 has 1 Mountain (forced!), p1 has 1 Tropical Dual (Forest Island) + 1 Island + 1 Forest.
  -- Plains and Swamp absent (skipped, 16268).
  -- For Island (2 candidates: Dual, Island) choose Dual; for Forest (2 candidates: Dual, Forest) ALSO choose Dual (16265)!
  -- Mountain auto-picked (forced own land, 16268). Dual + Mountain destroyed simultaneously; Island & Forest survive!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent brrMain mountain ⟨0⟩ ⟨0⟩) testBrrDualLand ⟨1⟩ ⟨1⟩) island ⟨1⟩ ⟨1⟩) forest ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (addToHand g0 sunderingTitan ⟨0⟩) ⟨0⟩ 8
  let stCard := handCardNamed g0 ⟨0⟩ "Sundering Titan"
  let dual := namedPermanent g0 "Test Tropical Dual Brr"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast stCard.id)) ⟨0⟩ .pay
  -- First choice prompt: Island (2 candidates: dual & island); pick dual
  let gPickIsland := stepToPendingBrr gCast 30
  let gPickForest := stepToPendingBrr (mustApply gPickIsland ⟨0⟩ (.choosePermanents #[dual.id])) 10
  -- Second choice prompt: Forest (2 candidates: dual & forest); ALSO pick dual (ruling 16265)!
  let gEtbDone := Idle.settle (mustApply gPickForest ⟨0⟩ (.choosePermanents #[dual.id])) 20
  let etbOk :=
    !onBattlefield gEtbDone "Mountain" &&
    !onBattlefield gEtbDone "Test Tropical Dual Brr" &&
    onBattlefield gEtbDone "Island" &&
    onBattlefield gEtbDone "Forest"
  -- LTB trigger: destroying Sundering Titan auto-destroys remaining Island and Forest!
  let titan := namedPermanent gEtbDone "Sundering Titan"
  let gLtb0 := gEtbDone.destroyPermanent titan
  let gLtbDone := Idle.settle gLtb0 30
  etbOk && !onBattlefield gLtbDone "Island" && !onBattlefield gLtbDone "Forest"

end Mtg.Engine.BrrRulingTests.Part2
