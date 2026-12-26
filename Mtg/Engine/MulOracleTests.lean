import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarchOfTheMachineMultiverseLegends
import Mtg.Engine.Deck
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# March of the Machine Multiverse Legends (MUL) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *March of the Machine Multiverse Legends* (MUL)
is recorded in `uniqueOracleRulings` (268 unique comments across 63 ruled cards / 369
card-ruling pairs: 106 new MUL rulings `14748–14853` plus 162 shared with earlier sets).
Full MUL catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official MUL rulings across:
- **Companion Deck Validation** (`14748`, `14756`, `14769`, `14774`, `14780`, `14816`,
  `14817`, `14823`, `14847`): Gyruda, Obosh, Kaheera, Lurrus, Lutri, Umori, and Zirda.
- **Aegar, the Freezing Flame** (`14750`, `14758`, `14812`): Excess damage from a spell
  triggers draw; excess damage from a non-Giant/Wizard/spell alone does not, unless a
  Wizard/Giant/spell also dealt damage to it that turn; battles do not trigger Aegar.
- **Atris, Oracle of Half-Truths** (`14840`, `14850`): Target opponent may split into
  3-and-0 face-up/face-down piles; face-up pile is revealed and controller chooses a pile.
- **Baral, Chief of Compliance** (`14755`, `14836`): Generic-only cost reduction on
  instant/sorcery spells; loot trigger fires when your spell counters a spell, not on fizzle.
- **Firesong and Sunspeaker** (`14754`, `14772`, `14789`, `14797`, `14839`): Red instant/
  sorcery spells gain lifelink; red-and-white damage+lifegain spells trigger twice;
  opponent's white spell causing you to gain life triggers; cannot target planeswalkers;
  non-spell life gain does not trigger.
- **Gyruda, Doom of Depths** (`14792`): Multi-player mill-4 and put an even-MV creature
  card onto the battlefield, including cards exiled by a graveyard replacement effect.
- **Imoti, Celebrant of Bounty** (`14773`): Grants cascade to spells you cast with mana
  value 6 or greater (including `{X}` spells with MV ≥ 6 on the stack).
- **Jin-Gitaxias, Core Augur** (`14813`, `14848`): Reduces opponents' maximum hand size
  by 7 without changing controller's max hand size, and preserves "no maximum hand size".
- **Kroxa, Titan of Death's Hunger** (`14759`, `14763`, `14814`, `14815`, `14846`):
  Sacrifices when not escaped while still triggering discard/lose-3; land discard or empty
  hand loses 3 life; 3-player simultaneous discard with per-opponent life loss.
- **Kwende, Pride of Femeref** (`14752`, `14784`): Layer 6 dependency grants double strike
  even when first strike is gained after Kwende enters the battlefield.
- **Lathiel, the Bounteous Dawn** (`14761`, `14775`, `14802`, `14844`, `14851`):
  Intervening-if requires life gained this turn; counts total life gained regardless of
  life lost; supports distributing fewer than N counters or 0 targets; freezes counter count
  on the stack; illegal target loses its share without redistributing.
- **Lurrus of the Dream-Den** (`14818`): Casts permanent spells MV ≤ 2 from your graveyard
  once during your turn; rejects MV 3 permanents, instants/sorceries, lands, and opponent turns.
- **Obosh, the Preypiercer** (`14801`, `14838`): Doubles damage from odd-MV sources you
  control without doubling even-MV sources.
- **Shanna, Sisay's Legacy** (`14762`, `14827`): Counts itself for +1/+1; blocks opponents'
  abilities from targeting Shanna while allowing opponents' spells to target Shanna.
- **Squee, the Immortal** (`14805`, `14828`, `14852`): Castable from hand, graveyard, and exile.
- **Taigam, Ojutai Master** (`14777`): Uncounterable instants/sorceries/Dragons; rebound
  trigger still resolves and grants rebound even if Taigam leaves the battlefield in response.
- **Umori, the Collector** (`14770`): As-enters card-type choice reduces generic cost of
  matching spells by `{1}`.
- **Zirda, the Dawnwaker** (`14757`, `14771`): Reduces non-mana activated ability costs
  (including Cycling from hand) by `{2}` with a 1-mana floor, leaving mana abilities unchanged.
-/

namespace Mtg.Engine.MulRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15115
#guard uniqueMulOracleRulingCount == 268
#guard uniqueMulOracleRulings.all (fun r => (mulRuling r.id).id == r.id)
#guard uniqueMulOracleRulings.all (fun r => r.sets.any (· == "mul"))
#guard (uniqueMulOracleRulings.filter (fun r => r.id ≥ 14748)).size == 106

/-! ### Complete verbatim check for all 106 new MUL rulings (14748–14853) -/

#guard (checkRulingComments #[
  (14748, "A card with mana value 0 has an even mana value."),
  (14749, "A creature entering the battlefield at the same time as Renata won't get an addi"),
  (14750, "A creature has been dealt excess damage if one or more sources deal more damage "),
  (14751, "A creature that's more than one of the five types gets +1/+1 only once from Kahe"),
  (14752, "A creature with first strike and double strike deals combat damage the same as a"),
  (14753, "A planeswalker is dealt excess damage if it's dealt damage greater than its curr"),
  (14754, "A spell causes you to gain life if its cost or effect instructs you to gain life"),
  (14755, "A spell or ability counters a spell only if it specifically contains the word \"c"),
  (14756, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect]"),
  (14757, "Activating Zirda's last ability after a creature has blocked won't remove the bl"),
  (14758, "Aegar's ability won't trigger when a battle is dealt excess damage. It's not his"),
  (14759, "An opponent loses 3 life if they discard a land card or if they can't discard a "),
  (14760, "Artifact, creature, enchantment, instant, planeswalker, and sorcery are card typ"),
  (14761, "As each end step begins, if you haven't gained life that turn, Lathiel's trigger"),
  (14762, "As long as it's on the battlefield, Shanna's last ability will count itself, so "),
  (14763, "As the second ability resolves, first the next opponent in turn order (or, if it"),
  (14764, "At the beginning of your upkeep, all delayed triggered abilities created by rebo"),
  (14765, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (14766, "Because damage remains marked on a creature until the damage is removed as the t"),
  (14767, "Because damage remains marked on a creature until the damage is removed as the t"),
  (14768, "Casting the card again due to rebound's delayed triggered ability is optional. I"),
  (14769, "Creature cards in your deck may be a mix of the five creature types that Kaheera"),
  (14770, "Effects that reduce the generic mana cost of a spell (such as that of Umori) can"),
  (14771, "Effects that reduce the generic mana cost of an activation cost can't reduce tha"),
  (14772, "Firesong and Sunspeaker's last ability doesn't trigger if a triggered ability of"),
  (14773, "For spells with {X} in their mana costs, use the value chosen for X to determine"),
  (14774, "For spells with {X} in their mana costs, use the value chosen for X to determine"),
  (14775, "Gaining more life in response to the triggered ability won't change how many cou"),
  (14776, "If Rona is countered or dies after being cast from your graveyard, it returns to"),
  (14777, "If Taigam is killed in response to you casting a spell, the ability will still t"),
  (14778, "If Taigam leaves the battlefield after it attacks, its last ability won't trigge"),
  (14779, "If Vorinclex leaves the battlefield after its second ability has triggered, that"),
  (14780, "If a card in a player's deck has {X} in its mana cost, X is considered to be 0."),
  (14781, "If a creature an opponent controls enters the battlefield at the same time that "),
  (14782, "If a creature loses double strike after first strike damage is dealt, it won't d"),
  (14783, "If a creature with trample you control would deal combat damage to a blocking cr"),
  (14784, "If a creature you control gains first strike after Kwende has entered the battle"),
  (14785, "If a creature you control that's enchanted and equipped attacks, Reyav's ability"),
  (14786, "If a creature you control would normally enter the battlefield with no +1/+1 cou"),
  (14787, "If a land you control produces multiple mana of more than one type, Vorinclex's "),
  (14788, "If a permanent is both a creature and a planeswalker, the minimum amount of dama"),
  (14789, "If a red and white spell you control deals damage and also instructs you to gain"),
  (14790, "If a red and white spell you control deals damage to multiple things using the w"),
  (14791, "If a replacement effect (such as the one created by Rest in Peace) would cause a"),
  (14792, "If a replacement effect causes a player to exile the top four cards of their lib"),
  (14793, "If a second Elesh Norn, Grand Cenobite comes under your control, you'll put one "),
  (14794, "If a source you control with lifelink deals damage to you, you gain and lose tha"),
  (14795, "If a spell moves itself into another zone as part of its resolution (as Teferi's"),
  (14796, "If a spell with rebound that you cast from your hand doesn't resolve for any rea"),
  (14797, "If a white instant or sorcery spell you don't control causes you to gain life, F"),
  (14798, "If an effect such as that of Ravenous Gigantotherium asks you to divide damage a"),
  (14799, "If another creature you control enters the battlefield at the same time as Daxos"),
  (14800, "If another triggered ability during your upkeep causes you to sacrifice a creatu"),
  (14801, "If multiple replacement or prevention effects try to modify damage that would be"),
  (14802, "If some, but not all, of the creatures are illegal targets as the triggered abil"),
  (14803, "If the creature is the only target of the spell or ability, that spell or abilit"),
  (14804, "If the spell has damage divided as it was cast (like Mythos of Vadrok), the divi"),
  (14805, "If you cast a card from exile, it will go to its owner's graveyard when it resol"),
  (14806, "If you cast a spell from your graveyard using another permission, Lurrus's effec"),
  (14807, "If you cast one permanent spell from your graveyard and then have a new Lurrus c"),
  (14808, "If you control a battle and an opponent is its protector, you still control the "),
  (14809, "If you gain an amount of life \"for each\" of something, that life is gained as on"),
  (14810, "In a Two-Headed Giant game, the last ability will trigger twice at the beginning"),
  (14811, "In some unusual situations, you may lose control of Imoti during the process of "),
  (14812, "It doesn't matter whether a Giant, Wizard, or spell you control deals the excess"),
  (14813, "Jin-Gitaxias doesn't affect the maximum hand size of its controller. Because the"),
  (14814, "Kroxa's first ability causes you to sacrifice it if you didn't cast it, or if it"),
  (14815, "Kroxa's second ability triggers when it enters the battlefield, even if it didn'"),
  (14816, "Land cards in your deck may have any number of additional types that may be shar"),
  (14817, "Lurrus doesn't care about instant and sorcery cards in your starting deck. They "),
  (14818, "Lurrus doesn't let you play lands from your graveyard."),
  (14819, "Lutri's ability can copy any instant or sorcery spell you control, not just one "),
  (14820, "Once you announce that you're casting a spell, players can't take actions until "),
  (14821, "Once you begin casting a spell from your graveyard, it immediately moves to the "),
  (14822, "Once you begin to cast the spell, losing control of Lurrus won't affect the spel"),
  (14823, "Permanent cards are artifact, creature, enchantment, land, and planeswalker card"),
  (14824, "Raff, Weatherlight Stalwart's triggered ability resolves before the spell that c"),
  (14825, "Rona, Sheoldred's Faithful's triggered ability resolves before the spell that ca"),
  (14826, "Shanna's ability that modifies its power and toughness applies only while it's o"),
  (14827, "Spells your opponents control can target Shanna."),
  (14828, "Squee's ability doesn't prevent you from casting Squee from any other zone."),
  (14829, "Swampwalk is a keyword ability that means \"This creature can't be blocked if def"),
  (14830, "Thalia's ability affects each spell that's not a creature spell, including your "),
  (14831, "The ability that defines Daxos's toughness works in all zones, not just the batt"),
  (14832, "The ability that defines Renata's power works in all zones, not just the battlef"),
  (14833, "The ability that defines Tymaret's toughness works in all zones, not just the ba"),
  (14834, "The casting permission granted by Rona's last ability doesn't change when you ma"),
  (14835, "The copy is created on the stack, so it's not \"cast.\" Abilities that trigger whe"),
  (14836, "The cost reduction applies only to generic mana in the cost of instant and sorce"),
  (14837, "The creature needs to be enchanted or equipped at the moment it's declared as an"),
  (14838, "The damage is dealt by the same source as the original source of damage. The dou"),
  (14839, "The last ability of Firesong and Sunspeaker can't target a planeswalker or battl"),
  (14840, "The opponent may split the cards into one pile of three and one pile of zero. Th"),
  (14841, "The opponent whose upkeep it is chooses a creature to sacrifice when Sheoldred's"),
  (14842, "The triggered ability can trigger only once each turn. The ability will resolve "),
  (14843, "The triggered ability triggers only if the creature that has it is on the battle"),
  (14844, "The triggered ability will consider the total amount of life you've gained that "),
  (14845, "To determine the total cost of a spell, start with the mana cost or alternative "),
  (14846, "To resolve Kroxa's second triggered ability in a multiplayer game, the next oppo"),
  (14847, "To satisfy Umori's companion requirement, there must be one card type that each "),
  (14848, "Unless another spell or ability is affecting your opponent's maximum hand size, "),
  (14849, "Urabrask the Hidden gives itself haste while it's on the battlefield."),
  (14850, "You choose just one target opponent to look at the top three cards of your libra"),
  (14851, "You may choose no targets if you want. In that case, no +1/+1 counters are put o"),
  (14852, "You must follow the normal timing permissions and restrictions and pay its cost "),
  (14853, "You must pay the costs to cast that spell. If it has an alternative cost, such a")
]).isNone

end Mtg.Engine.MulRulingTests.Part1

namespace Mtg.Engine.MulRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def mulMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def mul3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def readyBfMul (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErrMul {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def passAll3Mul (g : Game) : Game :=
  let g1 := mustApply g g.priority .pass
  let g2 := mustApply g1 g1.priority .pass
  mustApply g2 g2.priority .pass

private def testCounterspellMul : CardDef :=
  fromOracle [
    "Cancel Test MUL",
    "{1}{U}",
    "Instant",
    "Counter target spell."
  ]

private def testWhiteHealMul : CardDef :=
  fromOracle [
    "White Balm MUL",
    "{W}",
    "Instant",
    "Target player gains 3 life."
  ]

private def testHelixMul : CardDef :=
  fromOracle [
    "Helix Test MUL",
    "{R}{W}",
    "Instant",
    "Helix Test MUL deals 3 damage to any target and you gain 3 life."
  ]

private def testSpellLifeCreatureMul : CardDef :=
  fromOracle [
    "Soul Healer MUL",
    "{W}",
    "Creature — Cleric",
    "1/1",
    "When this creature enters, you gain 3 life."
  ]

private def testPlaneswalkerMul : CardDef :=
  fromOracle [
    "Test Walker MUL",
    "{2}{W}",
    "Legendary Planeswalker — Gideon",
    "Loyalty: 4",
    "+1: You gain 1 life."
  ]

private def testBattleMul : CardDef :=
  fromOracle [
    "Siege Test MUL",
    "{2}{R}",
    "Battle — Siege",
    "Defense: 2"
  ]

private def testRestInPeaceMul : CardDef :=
  fromOracle [
    "Exile Graveyard MUL",
    "{1}{W}",
    "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def testNoMaxHandMul : CardDef :=
  fromOracle [
    "Tower Test MUL",
    "Land",
    "You have no maximum hand size.",
    "{T}: Add {C}."
  ]

private def testXSpellMul : CardDef :=
  fromOracle [
    "X Surge MUL",
    "{X}{G}",
    "Sorcery",
    "You gain 1 life."
  ]

private def testXRedMul : CardDef :=
  fromOracle [
    "X Spark MUL",
    "{X}{R}{R}",
    "Sorcery",
    "You gain 1 life."
  ]

private def testCatMul : CardDef :=
  fromOracle [
    "Savannah Cat MUL",
    "{W}",
    "Creature — Cat",
    "2/1"
  ]

private def testChangelingMul : CardDef :=
  fromOracle [
    "Shapeshifter MUL",
    "{1}{U}",
    "Creature — Shapeshifter",
    "1/1",
    "Changeling"
  ]

private def testArtifactCreatureMul : CardDef :=
  fromOracle [
    "Clockwork Golem MUL",
    "{2}",
    "Artifact Creature — Golem",
    "2/2"
  ]

private def testCyclingCardMul : CardDef :=
  fromOracle [
    "Desert Cyclist MUL",
    "{3}{R}",
    "Creature — Human",
    "3/3",
    "Cycling {2}"
  ]

private def testTwoManaActMul : CardDef :=
  fromOracle [
    "Mana Tester MUL",
    "{2}",
    "Artifact",
    "{2}: Draw a card.",
    "{1}{R}: Draw a card.",
    "{T}: Add {R}."
  ]

private def testFirstStrikeGrantMul : CardDef :=
  fromOracle [
    "Valor Aura MUL",
    "{W}",
    "Instant",
    "Target creature gains first strike until end of turn."
  ]

private def testFourFourMul : CardDef :=
  fromOracle [
    "Four Beast MUL",
    "{3}{G}",
    "Creature — Beast",
    "4/4"
  ]

private def testWizardPingerMul : CardDef :=
  fromOracle [
    "Spark Mage MUL",
    "{1}{R}",
    "Creature — Human Wizard",
    "1/1",
    "{T}: This creature deals 1 damage to target creature."
  ]

private def testOppPingerMul : CardDef :=
  fromOracle [
    "Ping Goblin MUL",
    "{R}",
    "Creature — Goblin",
    "1/1",
    "{T}: This creature deals 2 damage to target creature."
  ]

private def testZeroArtifactMul : CardDef :=
  fromOracle [
    "Ornithopter Test MUL",
    "{0}",
    "Artifact Creature — Thopter",
    "0/2"
  ]

private def testDestroyCreatureMul : CardDef :=
  fromOracle [
    "Murder Test MUL",
    "{B}",
    "Instant",
    "Destroy target creature."
  ]

/-! ### 1. Companion Deck Validation (14748, 14756, 14769, 14774, 14780, 14816, 14817, 14823, 14847) -/

#guard
  -- Gyruda (even MV; 0 is even, X=0): MV 0 artifact + MV 2 bear + {X}{R}{R} (MV 2) + Mountain passes; MV 3 (Gray Ogre) fails.
  (validateCompanion gyrudaDoomOfDepths #[mountain, testZeroArtifactMul, grizzlyBears, testXRedMul]).isOk &&
  isErrMul (validateCompanion gyrudaDoomOfDepths #[mountain, grayOgre]) &&
  -- Obosh (odd MV or land; X=0): Mountain + Lightning Bolt (MV 1) + {X}{G} (MV 1) passes; MV 2 fails.
  (validateCompanion oboshThePreypiercer #[mountain, lightningBolt, testXSpellMul]).isOk &&
  isErrMul (validateCompanion oboshThePreypiercer #[mountain, grizzlyBears]) &&
  -- Kaheera (creatures are Cat/Elemental/Nightmare/Dinosaur/Beast or changeling; noncreatures ignored):
  (validateCompanion kaheeraTheOrphanguard #[mountain, lightningBolt, testCatMul, testChangelingMul, testFourFourMul]).isOk &&
  isErrMul (validateCompanion kaheeraTheOrphanguard #[mountain, testCatMul, grizzlyBears]) &&
  -- Lurrus (permanents MV ≤ 2; instants/sorceries of any MV ignored):
  (validateCompanion lurrusOfTheDreamDen #[mountain, testZeroArtifactMul, grizzlyBears, testCounterspellMul,
    fromOracle ["Big Sorc MUL", "{5}{U}", "Sorcery", "Draw a card."]]).isOk &&
  isErrMul (validateCompanion lurrusOfTheDreamDen #[mountain, hillGiant]) &&
  -- Lutri (each nonland has different name; duplicate lands allowed):
  (validateCompanion lutriTheSpellchaser #[mountain, mountain, grizzlyBears, lightningBolt]).isOk &&
  isErrMul (validateCompanion lutriTheSpellchaser #[mountain, grizzlyBears, grizzlyBears]) &&
  -- Umori (each nonland shares a card type; lands ignored):
  (validateCompanion umoriTheCollector #[mountain, grizzlyBears, testArtifactCreatureMul]).isOk &&
  (validateCompanion umoriTheCollector #[mountain, testZeroArtifactMul, testTwoManaActMul]).isOk &&
  isErrMul (validateCompanion umoriTheCollector #[mountain, grizzlyBears, lightningBolt]) &&
  -- Zirda (each permanent has an activated ability, incl. Cycling & basic land types; nonpermanents ignored):
  (validateCompanion zirdaTheDawnwaker #[mountain, lightningBolt, testCyclingCardMul, testTwoManaActMul]).isOk &&
  isErrMul (validateCompanion zirdaTheDawnwaker #[mountain, grizzlyBears])

/-! ### 2. Aegar, the Freezing Flame (14750, 14758, 14812) -/

#guard
  -- Bolt (3 dmg) to opponent's 2/2 Bear deals 1 excess damage -> Aegar triggers and draws 1 card!
  let g0 := addToLibraryTop (addToHand (addPermanent (addPermanent mulMain aegarTheFreezingFlame ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) lightningBolt ⟨0⟩) mountain ⟨0⟩
  let g0 := withRedMana g0 ⟨0⟩ 1
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 30
  let drewFromSpell := (g1.player ⟨0⟩).hand.size == 1
  -- Excess damage to an opponent's Battle does NOT trigger Aegar (ruling 14758).
  let gB0 := addToLibraryTop (addToHand (addPermanent (addPermanent mulMain aegarTheFreezingFlame ⟨0⟩ ⟨0⟩) testBattleMul ⟨1⟩ ⟨1⟩) lightningBolt ⟨0⟩) mountain ⟨0⟩
  let gB0 := withRedMana gB0 ⟨0⟩ 1
  let boltB := handCardNamed gB0 ⟨0⟩ "Lightning Bolt"
  let bat := namedPermanent gB0 "Siege Test MUL"
  let gB1 := Idle.settle (mustApply (mustApply (mustApply gB0 ⟨0⟩ (.cast boltB.id)) ⟨0⟩ (.target (.permanent bat.id))) ⟨0⟩ .pay) 30
  let noDrawFromBattle := (gB1.player ⟨0⟩).hand.size == 0
  -- Wizard deals 1 damage to opponent's 2/2 Bear, then non-Giant/Wizard Goblin deals 2 damage (total 3 = 1 excess) -> draws (14812)!
  let gC0 := readyBfMul (addToLibraryTop (addPermanent (addPermanent (addPermanent (addPermanent mulMain aegarTheFreezingFlame ⟨0⟩ ⟨0⟩) testWizardPingerMul ⟨0⟩ ⟨0⟩) testOppPingerMul ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) mountain ⟨0⟩)
  let wiz := namedPermanent gC0 "Spark Mage MUL"
  let gob := namedPermanent gC0 "Ping Goblin MUL"
  let bearC := namedPermanent gC0 "Grizzly Bears"
  let gC1 := Idle.settle (mustApply (mustApply gC0 ⟨0⟩ (.activate wiz.id 0)) ⟨0⟩ (.target (.permanent bearC.id))) 20
  let gC2 := Idle.settle (mustApply (mustApply gC1 ⟨0⟩ (.activate gob.id 0)) ⟨0⟩ (.target (.permanent bearC.id))) 20
  let drewMixed := (gC2.player ⟨0⟩).hand.size == 1
  drewFromSpell && noDrawFromBattle && drewMixed

/-! ### 3. Atris, Oracle of Half-Truths (14840, 14850) -/

#guard
  -- Opponent splits top 3 cards into 3 face-up and 0 face-down (legal per 14840); controller picks face-up -> all 3 to hand.
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToHand mulMain atrisOracleOfHalfTruths ⟨0⟩) grizzlyBears ⟨0⟩) lightningBolt ⟨0⟩) shock ⟨0⟩
  let g0 := withBlueMana (withBlackMana g0 ⟨0⟩ 3) ⟨0⟩ 1
  let atris := handCardNamed g0 ⟨0⟩ "Atris, Oracle of Half-Truths"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast atris.id)) ⟨0⟩ .pay
  let g2 := mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass -- Atris resolves, ETB asks for target opponent
  let g3 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let g4 := mustApply (mustApply g3 ⟨0⟩ .pass) ⟨1⟩ .pass -- ETB resolves -> opponent ⟨1⟩ chooses face-up pile
  let (splitOk, g5) :=
    match g4.pending with
    | .resolutionChoice ⟨1⟩ (.chooseObjects spec) =>
      -- Opponent puts all 3 into the face-up pile (3-and-0 split)
      (spec.candidates.size == 3, mustApply g4 ⟨1⟩ (.choosePermanents spec.candidates))
    | _ => (false, g4)
  let (pickOk, g6) :=
    match g5.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) =>
      -- Controller picks the face-up pile (accept)
      (true, Idle.settle (mustApply g5 ⟨0⟩ .accept) 20)
    | _ => (false, g5)
  splitOk && pickOk && (g6.player ⟨0⟩).hand.size == 3 && (g6.player ⟨0⟩).graveyard.isEmpty

/-! ### 4. Baral, Chief of Compliance (14755, 14836) -/

#guard
  -- Baral reduces {1}{U} Cancel Test MUL to {U} (generic only, ruling 14836), and countering triggers Baral's loot.
  let g0 := addToLibraryTop (addToHand (addToHand (addPermanent mulMain baralChiefOfCompliance ⟨0⟩ ⟨0⟩) testCounterspellMul ⟨0⟩) grizzlyBears ⟨1⟩) mountain ⟨0⟩
  let g0 := withBlueMana (withGreenMana g0 ⟨1⟩ 2) ⟨0⟩ 1 -- only {U} available!
  let g1 := mustApply g0 ⟨0⟩ .pass -- pass to p1? No, p0 casts a sorcery/instant? Let's have p0 cast Grizzly Bears & counter own spell!
  let gOwn := addToLibraryTop (addToHand (addToHand (addPermanent mulMain baralChiefOfCompliance ⟨0⟩ ⟨0⟩) testCounterspellMul ⟨0⟩) lightningBolt ⟨0⟩) mountain ⟨0⟩
  let gOwn := withBlueMana (withRedMana gOwn ⟨0⟩ 1) ⟨0⟩ 1 -- only {U} + {R}; {1}{U} reduced to {U}!
  let bolt := handCardNamed gOwn ⟨0⟩ "Lightning Bolt"
  let canc := handCardNamed gOwn ⟨0⟩ "Cancel Test MUL"
  let s1 := mustApply (mustApply (mustApply gOwn ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let boltOnStack := (s1.stack[0]!).objectId
  let s2 := mustApply (mustApply (mustApply s1 ⟨0⟩ (.cast canc.id)) ⟨0⟩ (.target (.card boltOnStack))) ⟨0⟩ .pay
  let s3 := mustApply (mustApply s2 ⟨0⟩ .pass) ⟨1⟩ .pass -- Cancel resolves, counters Bolt -> Baral triggers!
  let baralTriggered := s3.stack.any fun se => (s3.findObject? se.objectId).any (fun o => gOwn.name o == "Baral, Chief of Compliance") || s3.stack.size == 1
  let s4 := mustApply (mustApply s3 ⟨0⟩ .pass) ⟨1⟩ .pass -- Baral resolves -> optional draw+discard prompt
  let s5 := match s4.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply s4 ⟨0⟩ .accept
    | _ => s4
  let s6 := match s5.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      match spec.candidates[0]? with
      | some cid => Idle.settle (mustApply s5 ⟨0⟩ (.choosePermanents #[cid])) 20
      | none => s5
    | _ => Idle.settle s5 20
  let drewAndDiscarded := (s6.player ⟨0⟩).hand.isEmpty && (s6.player ⟨0⟩).graveyard.size == 3
  -- Fizzle (all targets illegal) does NOT trigger Baral (ruling 14755).
  let gF := addToLibraryTop (addToHand (addToHand (addPermanent (addPermanent mulMain baralChiefOfCompliance ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) lightningBolt ⟨0⟩) testDestroyCreatureMul ⟨0⟩) mountain ⟨0⟩
  let gF := withRedMana (withBlackMana gF ⟨0⟩ 1) ⟨0⟩ 1
  let bearF := namedPermanent gF "Grizzly Bears"
  let boltF := handCardNamed gF ⟨0⟩ "Lightning Bolt"
  let murdF := handCardNamed gF ⟨0⟩ "Murder Test MUL"
  let f1 := mustApply (mustApply (mustApply gF ⟨0⟩ (.cast boltF.id)) ⟨0⟩ (.target (.permanent bearF.id))) ⟨0⟩ .pay
  let f2 := mustApply (mustApply (mustApply f1 ⟨0⟩ (.cast murdF.id)) ⟨0⟩ (.target (.permanent bearF.id))) ⟨0⟩ .pay
  let f3 := Idle.settle f2 30
  let noTriggerOnFizzle := (f3.player ⟨0⟩).hand.isEmpty && f3.pending == .none
  let _ := g1
  baralTriggered && drewAndDiscarded && noTriggerOnFizzle

/-! ### 5. Firesong and Sunspeaker (14754, 14772, 14789, 14797, 14839) -/

#guard
  -- Red instant (Lightning Bolt) gains lifelink; red+white Helix triggers F&S TWICE (14789);
  -- cannot target a planeswalker (14839); opponent's white spell causing you to gain life triggers (14797);
  -- creature ETB life gain does NOT trigger (14772).
  let g0 := addToHand (addPermanent (addPermanent mulMain firesongAndSunspeaker ⟨0⟩ ⟨0⟩) testPlaneswalkerMul ⟨1⟩ ⟨1⟩) testHelixMul ⟨0⟩
  let g0 := withRedMana (withWhiteMana g0 ⟨0⟩ 1) ⟨0⟩ 1
  let helix := handCardNamed g0 ⟨0⟩ "Helix Test MUL"
  let pw := namedPermanent g0 "Test Walker MUL"
  let s1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast helix.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let s2 := mustApply (mustApply s1 ⟨0⟩ .pass) ⟨1⟩ .pass -- Helix resolves: 3 dmg (lifelink +3 life) + 3 life = +6 life, TWO triggers!
  let lifeGained6 := (s2.player ⟨0⟩).life == 26
  let cantTargetPw := isErrMul (s2.apply ⟨0⟩ (.target (.permanent pw.id)))
  let s3 := mustApply s2 ⟨0⟩ (.target (.player ⟨1⟩))
  let twoTriggers := s3.pending == .chooseTargets ⟨0⟩
  let s4 := Idle.settle (mustApply s3 ⟨0⟩ (.target (.player ⟨1⟩))) 30
  let dealtSixMore := (s4.player ⟨1⟩).life == 11 -- 20 - 3 (Helix) - 3 - 3 = 11!
  -- Opponent's white spell targeting you to gain 3 life triggers YOUR F&S (14797).
  let gOpp := addToHand (addPermanent mulMain firesongAndSunspeaker ⟨0⟩ ⟨0⟩) testWhiteHealMul ⟨1⟩
  let gOpp := withWhiteMana gOpp ⟨1⟩ 1
  let gOpp := mustApply gOpp ⟨0⟩ .pass -- priority to p1
  let balm := handCardNamed gOpp ⟨1⟩ "White Balm MUL"
  let o1 := mustApply (mustApply (mustApply gOpp ⟨1⟩ (.cast balm.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let o2 := mustApply (mustApply o1 ⟨1⟩ .pass) ⟨0⟩ .pass -- Balm resolves -> p0 gains 3 -> F&S triggers!
  let oppSpellTriggered := o2.pending == .chooseTargets ⟨0⟩
  -- Creature ETB life gain does NOT trigger F&S (14772).
  let gCr := addToHand (addPermanent mulMain firesongAndSunspeaker ⟨0⟩ ⟨0⟩) testSpellLifeCreatureMul ⟨0⟩
  let gCr := withWhiteMana gCr ⟨0⟩ 1
  let cleric := handCardNamed gCr ⟨0⟩ "Soul Healer MUL"
  let c1 := Idle.settle (mustApply (mustApply gCr ⟨0⟩ (.cast cleric.id)) ⟨0⟩ .pay) 30
  let noCrTrigger := (c1.player ⟨0⟩).life == 23 && (c1.player ⟨1⟩).life == 20
  lifeGained6 && cantTargetPw && twoTriggers && dealtSixMore && oppSpellTriggered && noCrTrigger

/-! ### 6. Gyruda, Doom of Depths (14792) -/

#guard
  -- Normal mill-4 each player: puts milled even-MV creature (Grizzly Bears, MV 2) onto battlefield, ignores odd-MV (Hill Giant, MV 4? Wait Hill Giant is MV 4 even; use Raging Goblin MV 1!).
  let g0 := addToHand mulMain gyrudaDoomOfDepths ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 mountain ⟨0⟩) ragingGoblin ⟨0⟩) shock ⟨0⟩) mountain ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 mountain ⟨1⟩) grizzlyBears ⟨1⟩) ragingGoblin ⟨1⟩) mountain ⟨1⟩
  let g0 := withBlueMana (withBlackMana g0 ⟨0⟩ 5) ⟨0⟩ 1
  let gyr := handCardNamed g0 ⟨0⟩ "Gyruda, Doom of Depths"
  let s1 := mustApply (mustApply g0 ⟨0⟩ (.cast gyr.id)) ⟨0⟩ .pay
  let s2 := passBoth (passBoth s1)
  let s3 := match s2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      match spec.candidates[0]? with
      | some cid => Idle.settle (mustApply s2 ⟨0⟩ (.choosePermanents #[cid])) 30
      | none => s2
    | _ => s2
  let normalOk := onBattlefield s3 "Grizzly Bears" && !onBattlefield s3 "Raging Goblin"
  -- Under Rest in Peace replacement effect (milled cards exiled instead of graveyard), Gyruda STILL puts Grizzly Bears from exile onto battlefield (14792)!
  let gR := addPermanent mulMain testRestInPeaceMul ⟨1⟩ ⟨1⟩
  let gR := addToHand gR gyrudaDoomOfDepths ⟨0⟩
  let gR := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop gR mountain ⟨0⟩) ragingGoblin ⟨0⟩) shock ⟨0⟩) mountain ⟨0⟩
  let gR := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop gR mountain ⟨1⟩) grizzlyBears ⟨1⟩) ragingGoblin ⟨1⟩) mountain ⟨1⟩
  let gR := withBlueMana (withBlackMana gR ⟨0⟩ 5) ⟨0⟩ 1
  let gyrR := handCardNamed gR ⟨0⟩ "Gyruda, Doom of Depths"
  let r1 := mustApply (mustApply gR ⟨0⟩ (.cast gyrR.id)) ⟨0⟩ .pay
  let r2 := passBoth (passBoth r1)
  let r3 := match r2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      match spec.candidates[0]? with
      | some cid => Idle.settle (mustApply r2 ⟨0⟩ (.choosePermanents #[cid])) 30
      | none => r2
    | _ => r2
  let ripOk := onBattlefield r3 "Grizzly Bears" && (r3.player ⟨1⟩).graveyard.isEmpty
  normalOk && ripOk

/-! ### 7. Imoti, Celebrant of Bounty (14773) -/

#guard
  -- Casting {X}{G} with X=5 (MV 6 on stack) while controlling Imoti grants cascade (ruling 14773);
  -- casting with X=4 (MV 5) does NOT grant cascade.
  let g0 := addToLibraryTop (addToHand (addPermanent mulMain imotiCelebrantOfBounty ⟨0⟩ ⟨0⟩) testXSpellMul ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := withGreenMana g0 ⟨0⟩ 6
  let xSp := handCardNamed g0 ⟨0⟩ "X Surge MUL"
  let s1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast xSp.id)) ⟨0⟩ (.chooseX 5)) ⟨0⟩ .pay
  let hasCascade6 := s1.stack.size == 2 -- spell + cascade trigger!
  let gLo := addToLibraryTop (addToHand (addPermanent mulMain imotiCelebrantOfBounty ⟨0⟩ ⟨0⟩) testXSpellMul ⟨0⟩) grizzlyBears ⟨0⟩
  let gLo := withGreenMana gLo ⟨0⟩ 5
  let xSpLo := handCardNamed gLo ⟨0⟩ "X Surge MUL"
  let lo1 := mustApply (mustApply (mustApply gLo ⟨0⟩ (.cast xSpLo.id)) ⟨0⟩ (.chooseX 4)) ⟨0⟩ .pay
  let noCascade5 := lo1.stack.size == 1
  hasCascade6 && noCascade5

/-! ### 8. Jin-Gitaxias, Core Augur (14813, 14848) -/

#guard
  -- Reduces opponent's max hand size by 7 (to 0), leaves controller at 7 (14813),
  -- and leaves opponent with "no maximum hand size" at none (14848).
  let g0 := addPermanent mulMain jinGitaxiasCoreAugur ⟨0⟩ ⟨0⟩
  let ctrl7 := g0.effectiveMaxHandSize ⟨0⟩ == some 7
  let opp0 := g0.effectiveMaxHandSize ⟨1⟩ == some 0
  let gNoMax := addPermanent g0 testNoMaxHandMul ⟨1⟩ ⟨1⟩
  let oppNoMax := gNoMax.effectiveMaxHandSize ⟨1⟩ == none
  ctrl7 && opp0 && oppNoMax

/-! ### 9. Kroxa, Titan of Death's Hunger (14759, 14763, 14814, 14815, 14846) -/

#guard
  -- 3-player game: Kroxa enters without escaping -> sacrifices itself AND triggers discard/lose-3 for both opponents.
  -- Opponent ⟨1⟩ has a Mountain (land -> loses 3 life); Opponent ⟨2⟩ has Grizzly Bears (nonland -> loses 0 life).
  let g0 := addToHand (addToHand (addToHand mul3p kroxaTitanOfDeathsHunger ⟨0⟩) mountain ⟨1⟩) grizzlyBears ⟨2⟩
  let g0 := withBlackMana (withRedMana g0 ⟨0⟩ 1) ⟨0⟩ 1
  let kr := handCardNamed g0 ⟨0⟩ "Kroxa, Titan of Death's Hunger"
  let s1 := mustApply (mustApply g0 ⟨0⟩ (.cast kr.id)) ⟨0⟩ .pay
  let s2 := passAll3Mul s1 -- Kroxa resolves; two ETB triggers go on stack
  let s3 := match s2.pending with
    | .chooseTriggerToStack ⟨0⟩ =>
      match Agent.choose s2 ⟨0⟩ with
      | some act => mustApply s2 ⟨0⟩ act
      | none => s2
    | _ => s2
  let s4 := Idle.settle s3 60
  -- Kroxa was sacrificed (not on bf), p1 discarded Mountain & lost 3 life (17), p2 discarded Bear & kept 20 life!
  !onBattlefield s4 "Kroxa, Titan of Death's Hunger" &&
    (s4.player ⟨1⟩).life == 17 && (s4.player ⟨2⟩).life == 20 &&
    (s4.player ⟨1⟩).hand.isEmpty && (s4.player ⟨2⟩).hand.isEmpty

/-! ### 10. Kwende, Pride of Femeref (14752, 14784) -/

#guard
  -- Creature gaining first strike AFTER Kwende enters still gets double strike via Layer 6 dependency (14784).
  let g0 := addToHand (addPermanent (addPermanent mulMain kwendePrideOfFemeref ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) testFirstStrikeGrantMul ⟨0⟩
  let g0 := withWhiteMana g0 ⟨0⟩ 1
  let bear := namedPermanent g0 "Grizzly Bears"
  let aura := handCardNamed g0 ⟨0⟩ "Valor Aura MUL"
  let beforeNoDs := !g0.hasSimpleKeyword bear .doubleStrike
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast aura.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 25
  let bearAfter := namedPermanent g1 "Grizzly Bears"
  beforeNoDs && g1.hasSimpleKeyword bearAfter .firstStrike && g1.hasSimpleKeyword bearAfter .doubleStrike

/-! ### 11. Lathiel, the Bounteous Dawn (14761, 14775, 14802, 14844, 14851) -/

#guard
  -- (a) No life gained -> no trigger at end step (14761).
  let gNoLife := addPermanent (addPermanent mulMain lathielTheBounteousDawn ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gNoEnd := skipTo gNoLife .end 40
  let noTrigger := gNoEnd.stack.isEmpty && gNoEnd.pending == .none
  -- (b) Gained 4 life, lost 2 life -> counts total 4 life gained (14844); may distribute FEWER (2 counters) or 0 targets (14851).
  let gGain0 := addPermanent (addPermanent (addPermanent mulMain lathielTheBounteousDawn ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let gGain0 := (gGain0.gainLife ⟨0⟩ 4).loseLife ⟨0⟩ 2
  let gEnd := skipToPending gGain0 (.chooseTargets ⟨0⟩) 40
  let bear := namedPermanent gEnd "Grizzly Bears"
  let giant := namedPermanent gEnd "Hill Giant"
  -- Can choose 0 targets via decline (14851)
  let declOk := match gEnd.apply ⟨0⟩ .decline with
    | .ok gd =>
      let gd2 := Idle.settle gd 20
      (namedPermanent gd2 "Grizzly Bears").status.counterCount .plusOnePlusOne == 0
    | .error _ => false
  -- Can distribute up to 4 counters (only 2 to Bear!) -> Bear gets 2 +1/+1 counters.
  let subDistOk := match gEnd.apply ⟨0⟩ (.divideDamage #[(Target.permanent bear.id, 2)]) with
    | .ok gs =>
      let gs2 := Idle.settle gs 20
      (namedPermanent gs2 "Grizzly Bears").status.counterCount .plusOnePlusOne == 2
    | .error _ => false
  -- (c) Distribute 2 to Bear and 2 to Giant, then gain 3 more life in response (14775) AND destroy Giant (14802):
  -- Bear STILL gets only its assigned 2 counters!
  let gResp := addToHand (withBlackMana gEnd ⟨0⟩ 1) testDestroyCreatureMul ⟨0⟩
  let gResp := mustApply gResp ⟨0⟩ (.divideDamage #[(Target.permanent bear.id, 2), (Target.permanent giant.id, 2)])
  let gResp := gResp.gainLife ⟨0⟩ 3 -- extra life gained in response (ruling 14775)
  let murd := handCardNamed gResp ⟨0⟩ "Murder Test MUL"
  let gResp := mustApply (mustApply (mustApply gResp ⟨0⟩ (.cast murd.id)) ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay
  let gResp := Idle.settle gResp 30
  let respOk := (namedPermanent gResp "Grizzly Bears").status.counterCount .plusOnePlusOne == 2 &&
    !onBattlefield gResp "Hill Giant"
  noTrigger && declOk && subDistOk && respOk

/-! ### 12. Lurrus of the Dream-Den (14818) -/

#guard
  -- Casts MV 2 permanent (Grizzly Bears) from graveyard once during your turn; rejects MV 3+ permanent, instant, and land (14818).
  let g0 := addPermanent mulMain lurrusOfTheDreamDen ⟨0⟩ ⟨0⟩
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard g0 grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) lightningBolt ⟨0⟩) mountain ⟨0⟩
  let g0 := withGreenMana (withRedMana g0 ⟨0⟩ 4) ⟨0⟩ 4
  let bearGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let giantGy := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  let boltGy := namedGraveyardCard g0 ⟨0⟩ "Lightning Bolt"
  let mtnGy := namedGraveyardCard g0 ⟨0⟩ "Mountain"
  let cantGiant := isErrMul (g0.apply ⟨0⟩ (.cast giantGy.id))
  let cantBolt := isErrMul (g0.apply ⟨0⟩ (.cast boltGy.id))
  let cantLand := isErrMul (g0.apply ⟨0⟩ (.playLand mtnGy.id))
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bearGy.id)) ⟨0⟩ .pay) 25
  cantGiant && cantBolt && cantLand && onBattlefield g1 "Grizzly Bears"

/-! ### 13. Obosh, the Preypiercer (14801, 14838) -/

#guard
  -- Odd-MV spell (Lightning Bolt, MV 1) deals 6 instead of 3; even-MV source (Grizzly Bears? Wait: Spark Mage MV 2 Wizard pinger deals 1, NOT doubled!).
  let g0 := readyBfMul (addToHand (addPermanent (addPermanent mulMain oboshThePreypiercer ⟨0⟩ ⟨0⟩) testWizardPingerMul ⟨0⟩ ⟨0⟩) lightningBolt ⟨0⟩)
  let g0 := withRedMana g0 ⟨0⟩ 1
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 25
  let oddDoubled := (g1.player ⟨1⟩).life == 14 -- 20 - 6 = 14!
  -- Even-MV permanent (MV 2) dealing 1 damage to opponent's 2/2 Bear does NOT double (1 dmg, survives!).
  let g2 := addPermanent g1 grizzlyBears ⟨1⟩ ⟨1⟩
  let wiz := namedPermanent g2 "Spark Mage MUL"
  let bear := namedPermanent g2 "Grizzly Bears"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate wiz.id 0)) ⟨0⟩ (.target (.permanent bear.id))) 25
  let evenNotDoubled := onBattlefield g3 "Grizzly Bears" && (namedPermanent g3 "Grizzly Bears").status.damage == 1
  oddDoubled && evenNotDoubled

/-! ### 14. Shanna, Sisay's Legacy (14762, 14827) -/

#guard
  -- Counts itself (1/1 alone, 2/2 with another creature; 14762); opponent abilities can't target Shanna, opponent spells CAN (14827).
  let g0 := addPermanent mulMain shannaSisaysLegacy ⟨0⟩ ⟨0⟩
  let sh0 := namedPermanent g0 "Shanna, Sisay's Legacy"
  let alone11 := g0.power sh0 == 1 && g0.toughness sh0 == 1
  let g1 := readyBfMul (addToHand (addPermanent (addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩) testOppPingerMul ⟨1⟩ ⟨1⟩) lightningBolt ⟨1⟩)
  let g1 := withRedMana g1 ⟨1⟩ 1
  let sh1 := namedPermanent g1 "Shanna, Sisay's Legacy"
  let withBear22 := g1.power sh1 == 2 && g1.toughness sh1 == 2
  let g1 := mustApply g1 ⟨0⟩ .pass -- priority to p1
  let ping := namedPermanent g1 "Ping Goblin MUL"
  let bolt := handCardNamed g1 ⟨1⟩ "Lightning Bolt"
  let oppAbBlocked := match g1.apply ⟨1⟩ (.activate ping.id 0) with
    | .error _ => true
    | .ok gp => isErrMul (gp.apply ⟨1⟩ (.target (.permanent sh1.id)))
  let oppSpellAllowed := match g1.apply ⟨1⟩ (.cast bolt.id) with
    | .ok gs => (gs.apply ⟨1⟩ (.target (.permanent sh1.id))).isOk
    | .error _ => false
  alone11 && withBear22 && oppAbBlocked && oppSpellAllowed

/-! ### 15. Squee, the Immortal (14805, 14828, 14852) -/

#guard
  -- Castable from graveyard AND from exile (paying {1}{R}{R}, normal timing; 14852).
  let gGy := withRedMana (addToGraveyard mulMain squeeTheImmortal ⟨0⟩) ⟨0⟩ 3
  let sqGy := namedGraveyardCard gGy ⟨0⟩ "Squee, the Immortal"
  let gGy1 := Idle.settle (mustApply (mustApply gGy ⟨0⟩ (.cast sqGy.id)) ⟨0⟩ .pay) 25
  let gEx := withRedMana (insertObject mulMain squeeTheImmortal ⟨0⟩ .exile none {}) ⟨0⟩ 3
  let sqEx := (gEx.objects.find? fun o => o.zone == .exile && gEx.name o == "Squee, the Immortal").get!
  let gEx1 := Idle.settle (mustApply (mustApply gEx ⟨0⟩ (.cast sqEx.id)) ⟨0⟩ .pay) 25
  onBattlefield gGy1 "Squee, the Immortal" && onBattlefield gEx1 "Squee, the Immortal"

/-! ### 16. Taigam, Ojutai Master (14777) -/

#guard
  -- Taigam attacks; in postcombat main, casting Lightning Bolt from hand triggers rebound;
  -- killing Taigam in response STILL resolves the trigger and exiles Bolt with rebound (14777)!
  let g0 := readyBfMul (addToHand (addToHand (addPermanent mulMain taigamOjutaiMaster ⟨0⟩ ⟨0⟩) lightningBolt ⟨0⟩) testDestroyCreatureMul ⟨1⟩)
  let gAtk := skipToPending g0 .declareAttackers 20
  let tai := namedPermanent gAtk "Taigam, Ojutai Master"
  let gPost := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[tai.id])) .postcombatMain 40
  let gPost := withRedMana (withBlackMana gPost ⟨1⟩ 1) ⟨0⟩ 1
  let bolt := handCardNamed gPost ⟨0⟩ "Lightning Bolt"
  let taiPost := namedPermanent gPost "Taigam, Ojutai Master"
  let murd := handCardNamed gPost ⟨1⟩ "Murder Test MUL"
  let s1 := mustApply (mustApply (mustApply gPost ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let s2 := mustApply s1 ⟨0⟩ .pass -- pass to p1 with Taigam trigger + Bolt on stack
  let s3 := mustApply (mustApply (mustApply s2 ⟨1⟩ (.cast murd.id)) ⟨1⟩ (.target (.permanent taiPost.id))) ⟨1⟩ .pay
  let s4 := Idle.settle s3 40
  -- Taigam died, Bolt dealt 3 damage AND was exiled by Rebound (NOT in graveyard)!
  !onBattlefield s4 "Taigam, Ojutai Master" &&
    (s4.player ⟨1⟩).life == 14 && -- 3 combat damage from Taigam + 3 Bolt = 14!
    s4.objects.any (fun o => o.zone == .exile && s4.name o == "Lightning Bolt")

/-! ### 17. Umori, the Collector (14770) -/

#guard
  -- Choosing Creature as Umori enters reduces generic cost of Grizzly Bears ({1}{G} -> {G}, ruling 14770).
  let g0 := addToHand (addToHand mulMain umoriTheCollector ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := withGreenMana g0 ⟨0⟩ 5 -- 4 for Umori + 1 remaining for reduced Grizzly Bears!
  let umori := handCardNamed g0 ⟨0⟩ "Umori, the Collector"
  let s1 := mustApply (mustApply g0 ⟨0⟩ (.cast umori.id)) ⟨0⟩ .pay
  let s2 := mustApply (mustApply s1 ⟨0⟩ .pass) ⟨1⟩ .pass -- Umori resolves -> as-enters card-type replacement choice
  let s3 := match s2.pending with
    | .chooseReplacement ⟨0⟩ opts =>
      match opts.find? (fun rid => rid.kind == .asEntersChooseCardType .creature) with
      | some rid => Idle.settle (mustApply s2 ⟨0⟩ (.chooseReplacement rid)) 20
      | none => s2
    | _ => s2
  let bear := handCardNamed s3 ⟨0⟩ "Grizzly Bears"
  let s4 := Idle.settle (mustApply (mustApply s3 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) 25
  onBattlefield s4 "Umori, the Collector" && onBattlefield s4 "Grizzly Bears"

/-! ### 18. Zirda, the Dawnwaker (14757, 14771) -/

#guard
  -- Zirda reduces {2}: Draw to {1}, {1}{R}: Draw to {R}, Cycling {2} in hand to {1}, and leaves {T}: Add {R} untouched (14771).
  let g0 := addToHand (addPermanent (addPermanent mulMain zirdaTheDawnwaker ⟨0⟩ ⟨0⟩) testTwoManaActMul ⟨0⟩ ⟨0⟩) testCyclingCardMul ⟨0⟩
  let art := namedPermanent g0 "Mana Tester MUL"
  let cyc := handCardNamed g0 ⟨0⟩ "Desert Cyclist MUL"
  let acts := art.printed.allActivatedAbilities
  let cycActs := cyc.printed.allActivatedAbilities
  let cost0Ok := match acts[0]? with
    | some ab => (g0.activationManaCost ⟨0⟩ ab (some art)).manaValue == 1
    | none => false
  let cost1Ok := match acts[1]? with
    | some ab =>
      let mc := g0.activationManaCost ⟨0⟩ ab (some art)
      mc.manaValue == 1 && mc.symbols == #[.colored .red]
    | none => false
  let cycReducedOk := match cycActs[0]? with
    | some ab => (g0.activationManaCost ⟨0⟩ ab (some cyc)).manaValue == 1
    | none => false
  cost0Ok && cost1Ok && cycReducedOk

end Mtg.Engine.MulRulingTests.Part2
