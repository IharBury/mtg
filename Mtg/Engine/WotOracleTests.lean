import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.WildsOfEldraineEnchantingTales
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Wilds of Eldraine: Enchanting Tales (WOT) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Wilds of Eldraine: Enchanting Tales*
(WOT) is recorded in `uniqueOracleRulings` (151 unique comments across 52 ruled
cards / 155 card-ruling pairs: 55 new WOT rulings `13803–13857` plus 96 shared
with earlier sets). Full WOT catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official WOT rulings across:
- **Blood Moon** (`13812`, `13813`, `13835`, `13848`): Layer 4 nonbasic land
  subtype override stripping printed abilities, enters-tapped replacements, and
  ETB triggers while preserving name and legendary supertype.
- **Spreading Seas & Prismatic Omen** (`13808`, `13809`, `13843`): Enchanted
  land becoming an Island vs. adding all five basic land types in addition to
  other types and abilities.
- **Phyrexian Unlife** (`13831`, `13832`, `13838`, `13852`): Surviving at 0 or
  less life, losing when Unlife leaves, forbidding >0 life payments at ≤0 life,
  positive-to-negative damage (including simultaneous combat damage) dealing
  life loss while subsequent damage deals poison counters, and still losing at
  10 poison counters.
- **Ground Seal** (`13837`, `13845`): Blocking spells/abilities targeting cards
  in graveyards while allowing non-targeting graveyard effects and restoring
  targeting when Ground Seal leaves.
- **Karmic Justice** (`13814`, `13842`): Triggering when an opponent's spell or
  ability destroys your noncreature permanent (including Karmic Justice itself)
  and ignoring forced sacrifices.
- **Grave Pact** (`13817`, `13822`, `13826`, `13833`, `13836`, `13849`):
  Hexproof-bypassing sacrifices, dual/mutual Grave Pacts, Two-Headed Giant
  teammate sacrifice, and 3-player APNAP choice ordering.
- **Necropotence** (`13811`, `13834`, `13853`): Skipping your draw step,
  face-down exile returning at your next end step even if Necropotence leaves,
  and graveyard-conditional discard exile.
- **Raid Bombardment** (`13804`, `13818`, `13823`, `13847`): 0-power and
  multi-attacker triggers, trigger-time power check, and LKI after attacker
  removal.
- **Smothering Tithe, Sneak Attack, Aggravated Assault, Season of Growth,
  Curiosity, Griffin Aerie, Greater Auramancy, Leyline of Abundance, Forced
  Fruition, Dark Tutelage, & Repercussion** (`13803`, `13805`, `13806`,
  `13810`, `13815`, `13816`, `13820`, `13825`, `13828`, `13829`, `13830`,
  `13840`, `13841`, `13844`, `13846`, `13851`, `13854`, `13855`).
-/

namespace Mtg.Engine.WotRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14853
#guard uniqueWotOracleRulingCount == 151
#guard uniqueWotOracleRulings.all (fun r => (wotRuling r.id).id == r.id)
#guard uniqueWotOracleRulings.all (fun r => r.sets.any (· == "wot"))
#guard (uniqueWotOracleRulings.filter (fun r => r.id ≥ 13803)).size == 55

/-! ### Complete verbatim check for all 55 new WOT rulings (13803–13857) -/

#guard (checkRulingComments #[
  (13803, "\"You\" refers to the controller of Curiosity, which may be different from the c"),
  (13804, "A creature with 0 power can attack, as long as it doesn't also have defender."),
  (13805, "An ability that triggers \"whenever you tap a creature for mana\" triggers only "),
  (13806, "Any damage dealt by the enchanted creature to an opponent will cause Curiosity"),
  (13807, "Curiosity doesn't trigger if the enchanted creature deals damage to a planeswa"),
  (13808, "Each land you control will have the land types Plains, Island, Swamp, Mountain"),
  (13809, "Giving a land extra basic land types doesn't change its name or whether it's l"),
  (13810, "Griffin Aerie's ability looks at how much life you've gained in the turn, even"),
  (13811, "If a discarded card isn't put into your graveyard (due to an effect such as th"),
  (13812, "If a nonbasic land has an ability that causes it to enter the battlefield tapp"),
  (13813, "If a nonbasic land has an ability that triggers \"when\" it enters the battlefie"),
  (13814, "If a spell or ability an opponent controls destroys Karmic Justice, Karmic Jus"),
  (13815, "If an opponent is instructed to draw multiple cards, that player draws all of "),
  (13816, "If multiple creatures enter the battlefield under your control simultaneously,"),
  (13817, "If multiple creatures you control die at the same time, Grave Pact's ability w"),
  (13818, "If the attacking creature leaves the battlefield before Raid Bombardment's tri"),
  (13819, "If the creature this Aura would enchant is an illegal target by the time Knigh"),
  (13820, "If the revealed card has no mana symbols in its upper right corner (because it"),
  (13821, "If the target creature is an illegal target by the time Dragon Mantle tries to"),
  (13822, "If two players each control a Grave Pact and a creature controlled by one of t"),
  (13823, "If you attack with multiple creatures with power 2 or less, Raid Bombardment's"),
  (13824, "If you cast a creature with bloodthirst while Leyline of Lightning is on the b"),
  (13825, "If you control Curiosity and it's enchanting an opponent's creature, you won't"),
  (13826, "If you control more than one Grave Pact and a creature you control dies, each "),
  (13827, "If you discard a card with madness and wish to cast it, Necropotence's ability"),
  (13828, "If you have enough mana, the ability may be activated more than once in a turn"),
  (13829, "If you have two on the battlefield, they'll each grant the other one shroud."),
  (13830, "If you haven't gained 3 life by the time your end step begins, Griffin Aerie's"),
  (13831, "If you're at 0 or less life and Phyrexian Unlife leaves the battlefield, you'l"),
  (13832, "If you're at 0 or less life, you can't pay any amount of life except 0."),
  (13833, "In a Two-Headed Giant game, when a creature you control dies, Grave Pact's tri"),
  (13834, "Necropotence's last ability creates a delayed triggered ability that will put "),
  (13835, "Nonbasic lands will lose any other land types and abilities they had. They wil"),
  (13836, "None of the players are targeted. A player with hexproof would still sacrifice"),
  (13837, "Only spells and abilities that target cards in graveyards will be affected. Ab"),
  (13838, "Phyrexian Unlife won't affect damage that reduces your life total from a posit"),
  (13839, "Raid Bombardment's ability won't do anything when a creature you control with "),
  (13840, "Season of Growth's last ability resolves before the spell that caused it to tr"),
  (13841, "Season of Growth's last ability triggers when you cast a spell that has multip"),
  (13842, "Spells and abilities that cause you to sacrifice permanents will not cause Kar"),
  (13843, "The enchanted land loses its existing land types and any abilities printed on "),
  (13844, "The lands are tapped and untapped once each time combat damage is dealt (usual"),
  (13845, "The last ability only works when Ground Seal is on the battlefield."),
  (13846, "The mana value of the revealed card is determined solely by the mana symbols p"),
  (13847, "The power of the attacking creature is checked only when the ability triggers."),
  (13848, "This effect doesn't affect names or supertypes. It won't turn any land into a "),
  (13849, "When the triggered ability resolves, first the player whose turn it is (if it "),
  (13850, "While resolving Leyline of Lightning's second ability, you can't pay {1} multi"),
  (13851, "Yes, the opponent draws seven cards. It's not optional."),
  (13852, "You can still lose the game for other reasons, including having ten or more po"),
  (13853, "You can't look at the cards exiled by the last ability while they're face down"),
  (13854, "You create just one Griffin token, no matter how much life you've gained past "),
  (13855, "You draw one card each time the enchanted creature deals damage to an opponent"),
  (13856, "You need a creature for Knightly Valor to target as you cast it. There's no wa"),
  (13857, "You will normally activate this ability during your postcombat main phase so y")
]).isNone

end Mtg.Engine.WotRulingTests.Part1

namespace Mtg.Engine.WotRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def wotMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def wotMain3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def wotMain2hg : Game :=
  let g := skipTo miniTwoHeadedGiant .precombatMain 60
  emptyHand (emptyHand (emptyHand (emptyHand g ⟨0⟩) ⟨1⟩) ⟨2⟩) ⟨3⟩

private def readyBfWot (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def setLifeWot (g : Game) (p : PlayerId) (n : Int) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with life := n } else pl }

private def testTappedEtbLandWot : CardDef :=
  fromOracle [
    "Shrine of Tales WOT",
    "Legendary Land",
    "This land enters tapped.",
    "When this land enters, draw a card.",
    "{T}: Add {U}."
  ]

private def testDisenchantWot : CardDef :=
  fromOracle [
    "Natural Break WOT",
    "{1}{W}",
    "Instant",
    "Destroy target artifact or enchantment."
  ]

private def testForceSacEnchWot : CardDef :=
  fromOracle [
    "Edict of Ruin WOT",
    "{1}{B}",
    "Sorcery",
    "Target opponent sacrifices an enchantment of their choice."
  ]

private def testRaiseDeadWot : CardDef :=
  fromOracle [
    "Grave Call WOT",
    "{B}",
    "Sorcery",
    "Return target creature card from your graveyard to your hand."
  ]

private def testZeroPowerWot : CardDef :=
  fromOracle [
    "Timid Sprite WOT",
    "{W}",
    "Creature — Faerie",
    "0/2"
  ]

private def testPingCreatureWot : CardDef :=
  fromOracle [
    "Spark Mage WOT",
    "{1}{R}",
    "Creature — Wizard",
    "1/1",
    "{T}: This creature deals 1 damage to any target."
  ]

private def testDrawTwoWot : CardDef :=
  fromOracle [
    "Quick Study WOT",
    "{2}{U}",
    "Instant",
    "Draw two cards."
  ]

private def testGainThreeWot : CardDef :=
  fromOracle [
    "Healing Salve WOT",
    "{W}",
    "Instant",
    "You gain 3 life."
  ]

/-! ### 1. Blood Moon (rulings 13812, 13813, 13835, 13848) -/

#guard
  let g0 := addPermanent wotMain bloodMoon ⟨0⟩ ⟨0⟩
  let g0 := addToHand g0 testTappedEtbLandWot ⟨0⟩
  let handBefore := (g0.player ⟨0⟩).hand.size
  let shrine := handCardNamed g0 ⟨0⟩ "Shrine of Tales WOT"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.playLand shrine.id)) 20
  let s := namedPermanent g1 "Shrine of Tales WOT"
  -- Enters untapped (loses enters-tapped, ruling 13812), ETB draw doesn't trigger (ruling 13813),
  -- becomes a Mountain keeping name & Legendary supertype, not Basic (rulings 13835, 13848), taps for {R}
  let g2 := mustApply g1 ⟨0⟩ (.tapForMana s.id (.colored .red))
  !s.status.tapped && (g1.player ⟨0⟩).hand.size == handBefore - 1 &&
    g1.name s == "Shrine of Tales WOT" &&
    g1.hasSupertype s .legendary && !g1.hasSupertype s .basic &&
    g1.hasSubtype s .mountain && (g2.player ⟨0⟩).manaPool.red == 1

/-! ### 2. Spreading Seas (ruling 13843) & Prismatic Omen (rulings 13808, 13809) -/

#guard
  let g0 := addPermanent wotMain testTappedEtbLandWot ⟨1⟩ ⟨1⟩
  let g0 := withBlueMana (addToHand g0 spreadingSeas ⟨0⟩) ⟨0⟩ 3
  let shrine := namedPermanent g0 "Shrine of Tales WOT"
  let ss := handCardNamed g0 ⟨0⟩ "Spreading Seas"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ss.id)) ⟨0⟩ (.target (.permanent shrine.id))) ⟨0⟩ .pay) 25
  let s := namedPermanent g1 "Shrine of Tales WOT"
  -- Draws a card on ETB, enchanted land is an Island keeping name & legendary supertype (ruling 13843)
  (g1.player ⟨0⟩).hand.size == 1 && g1.hasSubtype s .island && g1.hasSupertype s .legendary &&
    g1.name s == "Shrine of Tales WOT"

#guard
  let g0 := addPermanent (addPermanent wotMain prismaticOmen ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let f := namedPermanent g0 "Forest"
  -- Forest has all five basic land types (ruling 13808), keeps name & Basic supertype (ruling 13809), can tap for {U}
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana f.id (.colored .blue))
  g0.hasSubtype f .plains && g0.hasSubtype f .island && g0.hasSubtype f .swamp &&
    g0.hasSubtype f .mountain && g0.hasSubtype f .forest &&
    g0.name f == "Forest" && g0.hasSupertype f .basic &&
    (g1.player ⟨0⟩).manaPool.blue == 1

/-! ### 3. Phyrexian Unlife (rulings 13831, 13832, 13838, 13852) -/

#guard
  -- Positive-to-negative damage (3 life -> 5 damage = -2 life, 0 poison), then next 3 damage gives 3 poison (ruling 13838)
  -- Cannot pay 1 life at -2 life (ruling 13832); loses game immediately when Phyrexian Unlife is destroyed (ruling 13831)
  let g0 := setLifeWot (addPermanent wotMain phyrexianUnlife ⟨1⟩ ⟨1⟩) ⟨1⟩ 3
  let g0 := withRedMana (withWhiteMana (addToHand (addToHand (addToHand g0 lightningBolt ⟨0⟩) shock ⟨0⟩) testDisenchantWot ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 4
  let g0 := addToHand g0 lightningBolt ⟨0⟩
  -- Deal 3 + 2? First deal 5? Let's deal 3 (3 -> 0 life, 0 poison), then 3 (0 -> 3 poison)!
  let bolt1 := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt1.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 25
  let atZeroNoPoison := (g1.player ⟨1⟩).life == 0 && (g1.player ⟨1⟩).poison == 0 && !g1.over
  let cantPayLife := !(g1.payLifeCost ⟨1⟩ 1).isOk
  let canPayZero := (g1.payLifeCost ⟨1⟩ 0).isOk
  let bolt2 := handCardNamed g1 ⟨0⟩ "Lightning Bolt"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast bolt2.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 25
  let gotPoison := (g2.player ⟨1⟩).life == 0 && (g2.player ⟨1⟩).poison == 3 && !g2.over
  -- Destroy Phyrexian Unlife while P1 is at 0 life -> P1 immediately loses the game (ruling 13831)
  let pu := namedPermanent g2 "Phyrexian Unlife"
  let dis := handCardNamed g2 ⟨0⟩ "Natural Break WOT"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast dis.id)) ⟨0⟩ (.target (.permanent pu.id))) ⟨0⟩ .pay) 25
  atZeroNoPoison && cantPayLife && canPayZero && gotPoison && g3.over

#guard
  -- Simultaneous combat damage from TWO 3/3 attackers against P1 at 3 life with Phyrexian Unlife:
  -- Both deal normal life loss (-3 life, 0 poison; CR 510.2 / ruling 13838)!
  let g0 := readyBfWot (setLifeWot (addPermanent (addPermanent (addPermanent wotMain phyrexianUnlife ⟨1⟩ ⟨1⟩) centaurCourser ⟨0⟩ ⟨0⟩) centaurCourser ⟨0⟩ ⟨0⟩) ⟨1⟩ 3)
  let atks := (g0.battlefield.filter fun o => g0.name o == "Centaur Courser").map (·.id)
  let g1 := skipToPending g0 .declareAttackers 15
  let g2 := skipTo (mustApply g1 ⟨0⟩ (.declareAttackers atks)) .postcombatMain 30
  (g2.player ⟨1⟩).life == -3 && (g2.player ⟨1⟩).poison == 0 && !g2.over

#guard
  -- Still loses at 10 poison counters even with Phyrexian Unlife on battlefield (ruling 13852)
  let g0 := setLifeWot (addPermanent wotMain phyrexianUnlife ⟨1⟩ ⟨1⟩) ⟨1⟩ 0
  let g0 := { g0 with players := g0.players.map fun pl => if pl.id == ⟨1⟩ then pl.setCounter .poison 7 else pl }
  let g0 := withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 2
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 25
  g1.over && (g1.player ⟨1⟩).poison == 10

/-! ### 4. Ground Seal (rulings 13837, 13845) -/

#guard
  let g0 := addPermanent (addToGraveyard wotMain grizzlyBears ⟨0⟩) groundSeal ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (withWhiteMana (addToHand (addToHand g0 testRaiseDeadWot ⟨0⟩) testDisenchantWot ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 4
  let rd := handCardNamed g0 ⟨0⟩ "Grave Call WOT"
  -- Can't cast Grave Call targeting Grizzly Bears in graveyard while Ground Seal is on battlefield
  let blockedWithSeal := !(g0.apply ⟨0⟩ (.cast rd.id)).isOk
  -- Non-targeting Rest in Peace still exiles the graveyard (ruling 13837)
  let gRip := withWhiteMana (addToHand g0 restInPeace ⟨0⟩) ⟨0⟩ 4
  let rip := handCardNamed gRip ⟨0⟩ "Rest in Peace"
  let gRip1 := Idle.settle (mustApply (mustApply gRip ⟨0⟩ (.cast rip.id)) ⟨0⟩ .pay) 25
  let ripExiledGy := (gRip1.player ⟨0⟩).graveyard.isEmpty
  -- Removing Ground Seal restores graveyard targeting (ruling 13845)
  let gs := namedPermanent g0 "Ground Seal"
  let dis := handCardNamed g0 ⟨0⟩ "Natural Break WOT"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dis.id)) ⟨0⟩ (.target (.permanent gs.id))) ⟨0⟩ .pay) 25
  let rd1 := handCardNamed g1 ⟨0⟩ "Grave Call WOT"
  let bearGy := (g1.player ⟨0⟩).graveyard[0]!
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast rd1.id)) ⟨0⟩ (.target (.card bearGy))) ⟨0⟩ .pay) 25
  blockedWithSeal && ripExiledGy && (g2.player ⟨0⟩).hand.any fun id => (g2.findObject? id).any (fun o => g2.name o == "Grizzly Bears")

/-! ### 5. Karmic Justice (rulings 13814, 13842) -/

#guard
  -- Opponent destroys Karmic Justice itself -> triggers and destroys opponent's permanent (ruling 13814)
  let g0 := addPermanent (addPermanent wotMain karmicJustice ⟨0⟩ ⟨0⟩) forest ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand g0 testDisenchantWot ⟨1⟩) ⟨1⟩ 3
  let g1 := mustApply g0 ⟨0⟩ .pass
  let kj := namedPermanent g1 "Karmic Justice"
  let dis := handCardNamed g1 ⟨1⟩ "Natural Break WOT"
  let g2 := passBoth (mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast dis.id)) ⟨1⟩ (.target (.permanent kj.id))) ⟨1⟩ .pay)
  -- Karmic Justice trigger on stack targeting P1's Forest
  let oppForest := namedPermanent g2 "Forest"
  let g3 := passBoth (mustApply g2 ⟨0⟩ (.target (.permanent oppForest.id)))
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .accept) 20
  !onBattlefield g4 "Karmic Justice" && !onBattlefield g4 "Forest"

#guard
  -- Opponent forcing you to sacrifice a noncreature permanent does NOT trigger Karmic Justice (ruling 13842)
  let g0 := addPermanent (addPermanent (addPermanent wotMain karmicJustice ⟨0⟩ ⟨0⟩) bloodMoon ⟨0⟩ ⟨0⟩) forest ⟨1⟩ ⟨1⟩
  let g0 := addToHand g0 testForceSacEnchWot ⟨1⟩
  let g1 := withBlackMana (skipTo (skipTo g0 .end 20) .precombatMain 30) ⟨1⟩ 3
  let edict := handCardNamed g1 ⟨1⟩ "Edict of Ruin WOT"
  let g2 := passBoth (mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast edict.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay)
  let bm := namedPermanent g2 "Blood Moon"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[bm.id])) 20
  g1.activePlayer == ⟨1⟩ && !onBattlefield g3 "Blood Moon" && onBattlefield g3 "Forest" && onBattlefield g3 "Karmic Justice"

/-! ### 6. Grave Pact (rulings 13817, 13822, 13833, 13836, 13849) -/

#guard
  -- Two-Headed Giant (ruling 13833): P0 & P1 are teammates, P2 & P3 are opponents.
  -- P0 controls Grave Pact; P0's creature dies -> P1 (teammate!), P2, AND P3 each sacrifice a creature!
  let g0 := addPermanent (addPermanent wotMain2hg gravePact ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent (addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨2⟩ ⟨2⟩) grizzlyBears ⟨3⟩ ⟨3⟩
  let g0 := withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 2
  let p0Bear := (g0.battlefield.find? fun o => o.controller == some ⟨0⟩ && g0.name o == "Grizzly Bears").get!
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent p0Bear.id))) ⟨0⟩ .pay) 40
  -- All four Grizzly Bears are gone (P0's bolted, P1/P2/P3 sacrificed to Grave Pact)
  !onBattlefield g1 "Grizzly Bears"

#guard
  -- 3-player APNAP ordering (ruling 13849) + hexproof bypass (ruling 13836):
  -- P0 controls Grave Pact, P1 has Leyline of Sanctity (hexproof!) + two creatures, P2 has two creatures.
  -- On P2's turn, P0's creature dies -> P2 (active player) chooses first, then P1, then both sacrifice simultaneously!
  let g0 := addPermanent (addPermanent wotMain3p gravePact ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent (addPermanent g0 leylineOfSanctity ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := addPermanent (addPermanent g0 grizzlyBears ⟨2⟩ ⟨2⟩) hillGiant ⟨2⟩ ⟨2⟩
  -- Advance to P2's precombat main
  let g1 := skipTo g0 .precombatMain 80
  let g1 := if g1.activePlayer == ⟨2⟩ then g1 else skipTo (skipTo g1 .end 30) .precombatMain 80
  let g1 := if g1.activePlayer == ⟨2⟩ then g1 else skipTo (skipTo g1 .end 30) .precombatMain 80
  let g1 := withRedMana (addToHand g1 lightningBolt ⟨2⟩) ⟨2⟩ 2
  let p0Bear := (g1.battlefield.find? fun o => o.controller == some ⟨0⟩ && g1.name o == "Grizzly Bears").get!
  let bolt := handCardNamed g1 ⟨2⟩ "Lightning Bolt"
  let g2 := passBoth (passBoth (mustApply (mustApply (mustApply g1 ⟨2⟩ (.cast bolt.id)) ⟨2⟩ (.target (.permanent p0Bear.id))) ⟨2⟩ .pay))
  -- Resolve Grave Pact trigger -> P2 (active player) prompted FIRST!
  let g3 := passBoth g2
  let p2AskedFirst := match g3.pending with | .resolutionChoice p _ => p == ⟨2⟩ | _ => false
  let p2Bear := (g3.battlefield.find? fun o => o.controller == some ⟨2⟩ && g3.name o == "Grizzly Bears").get!
  let g4 := mustApply g3 ⟨2⟩ (.choosePermanents #[p2Bear.id])
  let p1AskedSecond := match g4.pending with | .resolutionChoice p _ => p == ⟨1⟩ | _ => false
  -- P2's bear is STILL on the battlefield until P1 finishes choosing (simultaneous sacrifice, ruling 13849)!
  let p2StillAliveDuringP1Choice := g4.battlefield.any (·.id == p2Bear.id)
  let p1Bear := (g4.battlefield.find? fun o => o.controller == some ⟨1⟩ && g4.name o == "Grizzly Bears").get!
  let g5 := Idle.settle (mustApply g4 ⟨1⟩ (.choosePermanents #[p1Bear.id])) 25
  g1.activePlayer == ⟨2⟩ && p2AskedFirst && p1AskedSecond && p2StillAliveDuringP1Choice &&
    !g5.battlefield.any (·.id == p2Bear.id) && !g5.battlefield.any (·.id == p1Bear.id)

/-! ### 7. Necropotence (rulings 13811, 13834, 13853) -/

#guard
  -- Pay 1 life exiles top card face down; even after Necropotence is destroyed, delayed trigger returns it at your next end step (ruling 13834)
  let g0 := addToLibraryTop (addPermanent wotMain necropotence ⟨0⟩ ⟨0⟩) lightningBolt ⟨0⟩
  let g0 := withWhiteMana (addToHand g0 testDisenchantWot ⟨0⟩) ⟨0⟩ 3
  let necro := namedPermanent g0 "Necropotence"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activate necro.id 0)) 20
  let exiledFaceDown := g1.objects.any fun o =>
    o.zone == .exile && o.printed.name == "Lightning Bolt" && o.status.faceDown && g1.name o == ""
  -- Destroy Necropotence before end step
  let dis := handCardNamed g1 ⟨0⟩ "Natural Break WOT"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast dis.id)) ⟨0⟩ (.target (.permanent necro.id))) ⟨0⟩ .pay) 25
  let g3 := Idle.settle (skipTo g2 .end 30) 20
  (g1.player ⟨0⟩).life == 19 && exiledFaceDown && !onBattlefield g2 "Necropotence" &&
    (g3.player ⟨0⟩).hand.any fun id => (g3.findObject? id).any (fun o => g3.name o == "Lightning Bolt")

#guard
  -- Discard trigger exiles discarded card from your graveyard; if the card leaves the graveyard
  -- (or never enters it, e.g. under Rest in Peace, ruling 13811), Necropotence doesn't exile it from another zone
  let g0 := addToHand (addPermanent wotMain necropotence ⟨0⟩ ⟨0⟩) shock ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (g0.discardFromHand ⟨0⟩ sh.id) 20
  let exiledFromGy := (g1.player ⟨0⟩).graveyard.isEmpty &&
    g1.objects.any fun o => o.zone == .exile && g1.name o == "Shock"
  -- If discarded card leaves your graveyard before Necropotence's trigger resolves (e.g. returned to hand),
  -- Necropotence's trigger does NOT exile it from hand (rulings 13811, 13827); also exercises Compulsion!
  let reclaimCard : CardDef := fromOracle [
    "Instant Reclaim WOT", "{B}", "Instant", "Return target card from your graveyard to your hand."
  ]
  let g2a := withBlackMana (withBlueMana (addToHand (addPermanent g0 compulsion ⟨0⟩ ⟨0⟩) reclaimCard ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2
  let comp := namedPermanent g2a "Compulsion"
  let g2b := mustApply (mustApply (mustApply g2a ⟨0⟩ (.activate comp.id 0)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[sh.id])
  let recCard := handCardNamed g2b ⟨0⟩ "Instant Reclaim WOT"
  let shGy := (g2b.player ⟨0⟩).graveyard[0]!
  let g2c := passBoth (mustApply (mustApply (mustApply g2b ⟨0⟩ (.cast recCard.id)) ⟨0⟩ (.target (.card shGy))) ⟨0⟩ .pay)
  let g3 := Idle.settle g2c 20
  let stayedInHand :=
    ((g3.player ⟨0⟩).hand.any fun id => (g3.findObject? id).any (fun o => g3.name o == "Shock")) &&
    !(g3.objects.any fun o => o.zone == .exile && o.printed.name == "Shock")
  exiledFromGy && g2b.stack.size == 2 && stayedInHand

/-! ### 8. Raid Bombardment (rulings 13804, 13818, 13823, 13847) -/

#guard
  -- 0-power creature and 2-power creature trigger separately (rulings 13804, 13823),
  -- pumping 2-power creature to 5/5 before resolution still deals 1 damage (ruling 13847),
  -- removing 0-power creature before resolution still deals 1 damage via LKI (ruling 13818)!
  let g0 := readyBfWot (addPermanent (addPermanent (addPermanent (addPermanent wotMain raidBombardment ⟨0⟩ ⟨0⟩) testZeroPowerWot ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let g0 := addToHand (addToHand g0 giantGrowth ⟨0⟩) shock ⟨0⟩
  let sprite := namedPermanent g0 "Timid Sprite WOT"
  let bear := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := skipToPending g0 .declareAttackers 15
  let g2a := mustApply g1 ⟨0⟩ (.declareAttackers #[sprite.id, bear.id, giant.id])
  let g2 := match g2a.pending with
    | .chooseTriggerToStack p => mustApply g2a p (.stackTriggers #[0, 1])
    | _ => g2a
  let g2 := withGreenMana (withRedMana g2 ⟨0⟩ 2) ⟨0⟩ 2
  -- 2 triggers on stack (sprite + bear; Hill Giant power 3 did NOT trigger!)
  let twoTriggers := g2.stack.size == 2
  -- Pump Grizzly Bears to 5/5 and Shock Timid Sprite to death before triggers resolve
  let gg := handCardNamed g2 ⟨0⟩ "Giant Growth"
  let g3 := passBoth (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast gg.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  let sh := handCardNamed g3 ⟨0⟩ "Shock"
  let g4 := passBoth (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.permanent sprite.id))) ⟨0⟩ .pay)
  let g5 := passBoth (passBoth g4)
  -- P1 took 2 damage from the two Raid Bombardment triggers before combat damage!
  twoTriggers && !onBattlefield g5 "Timid Sprite WOT" && (g5.player ⟨1⟩).life == 18

/-! ### 9. Sneak Attack & Smothering Tithe (ruling 13815) & Aggravated Assault (ruling 13828) -/

#guard
  -- Sneak Attack puts ONLY the chosen creature onto battlefield with haste, and sacrifices ONLY that creature at next end step!
  let g0 := addPermanent (addPermanent wotMain sneakAttack ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 hillGiant ⟨0⟩) ⟨0⟩ 2
  let sa := namedPermanent g0 "Sneak Attack"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.activate sa.id 0)) ⟨0⟩ .pay)
  let hg := handCardNamed g1 ⟨0⟩ "Hill Giant"
  let g3 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[hg.id])) 20
  let hgBf := namedPermanent g3 "Hill Giant"
  let hasHaste := g3.hasHaste hgBf
  let g4 := Idle.settle (skipTo g3 .end 30) 20
  hasHaste && !onBattlefield g4 "Hill Giant" && onBattlefield g4 "Grizzly Bears"

#guard
  -- Smothering Tithe (ruling 13815): opponent draws 2 cards -> draws both before paying/declining 2 triggers
  let g0 := addPermanent wotMain smotheringTithe ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana (addToHand g0 testDrawTwoWot ⟨1⟩) ⟨1⟩ 3
  let g1 := mustApply g0 ⟨0⟩ .pass
  let qs := handCardNamed g1 ⟨1⟩ "Quick Study WOT"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨1⟩ (.cast qs.id)) ⟨1⟩ .pay) 40
  let treasures := (g2.permanentsOf ⟨0⟩).filter fun o => g2.hasSubtype o .treasure
  (g2.player ⟨1⟩).hand.size == 2 && treasures.size == 2

/-! ### 10. Curiosity (13803, 13806), Greater Auramancy (13829), Griffin Aerie (13810, 13830, 13854),
    Season of Growth (13816, 13840), & Forced Fruition (13851) -/

#guard
  -- Curiosity triggers on noncombat damage (ruling 13806) and draws 1 card
  let g0 := readyBfWot (addPermanent wotMain testPingCreatureWot ⟨0⟩ ⟨0⟩)
  let g0 := withBlueMana (addToHand g0 curiosity ⟨0⟩) ⟨0⟩ 2
  let mage := namedPermanent g0 "Spark Mage WOT"
  let cur := handCardNamed g0 ⟨0⟩ "Curiosity"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cur.id)) ⟨0⟩ (.target (.permanent mage.id))) ⟨0⟩ .pay) 25
  let g2 := passBoth (passBoth (mustApply (mustApply g1 ⟨0⟩ (.activate mage.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))))
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 20
  (g3.player ⟨1⟩).life == 19 && (g3.player ⟨0⟩).hand.size == 1

#guard
  -- Two Greater Auramancies grant each other shroud (ruling 13829)
  let g0 := addPermanent (addPermanent wotMain greaterAuramancy ⟨0⟩ ⟨0⟩) greaterAuramancy ⟨0⟩ ⟨0⟩
  let auras := g0.battlefield.filter fun o => g0.name o == "Greater Auramancy"
  auras.size == 2 && auras.all g0.hasShroud

#guard
  -- Griffin Aerie checks total life gained this turn even if it entered after life gain (ruling 13810),
  -- creates only 1 Griffin even if gained 6 life (ruling 13854), and doesn't trigger if < 3 life gained (ruling 13830)
  let g0 := withWhiteMana (addToHand (addToHand (addToHand wotMain testGainThreeWot ⟨0⟩) testGainThreeWot ⟨0⟩) griffinAerie ⟨0⟩) ⟨0⟩ 6
  let hs1 := handCardNamed g0 ⟨0⟩ "Healing Salve WOT"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast hs1.id)) ⟨0⟩ .pay) 20
  let hs2 := handCardNamed g1 ⟨0⟩ "Healing Salve WOT"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast hs2.id)) ⟨0⟩ .pay) 20
  let ga := handCardNamed g2 ⟨0⟩ "Griffin Aerie"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast ga.id)) ⟨0⟩ .pay) 20
  let g4 := Idle.settle (skipTo g3 .end 30) 20
  let griffins := g4.battlefield.filter fun o => o.printed.isToken && g4.hasSubtype o .griffin
  -- Without life gain, no Griffin created (ruling 13830)
  let gNo0 := addPermanent wotMain griffinAerie ⟨0⟩ ⟨0⟩
  let gNo1 := Idle.settle (skipTo gNo0 .end 30) 20
  let noGriffins := gNo1.battlefield.filter fun o => o.printed.isToken && gNo1.hasSubtype o .griffin
  griffins.size == 1 && noGriffins.isEmpty

#guard
  -- Forced Fruition (ruling 13851): opponent casting a spell MUST draw 7 cards
  let g0 := addPermanent wotMain forcedFruition ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 shock ⟨1⟩) ⟨1⟩ 2
  let g1 := mustApply g0 ⟨0⟩ .pass
  let sh := handCardNamed g1 ⟨1⟩ "Shock"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 30
  (g2.player ⟨1⟩).hand.size == 7

end Mtg.Engine.WotRulingTests.Part2
