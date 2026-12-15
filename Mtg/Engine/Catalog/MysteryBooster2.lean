import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.MysteryBoosterCommanderAcorn
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Mystery Booster 2 catalog

Oracle characteristics for every unique playable card in
*Mystery Booster 2* (MB2), including Alchemy and playtest cards.
Each new card is defined by its official Gatherer Oracle text, and every
rules line is modeled: no card keeps a line as printed text. Reprints
already defined in earlier catalog modules are reused directly.

Source: Gatherer set `MB2` (https://gatherer.wizards.com/sets/MB2; 382
English entries: 91 reprints, 170 new regular and Alchemy cards, and 121
new playtest cards). When Scryfall does not match Gatherer, Gatherer is
authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aGirlAndHerDogs : CardDef :=
  fromOracle [
    "A Girl and Her Dogs",
    "{4}{W}",
    "Creature — Human",
    "3/3",
    "When A Girl and Her Dogs enters the battlefield and at the beginning of your upkeep, create a 1/1 white legendary Dog creature token and name it.",
    "Whenever A Girl and Her Dogs attacks, it gets +1/+1 until end of turn for each legendary creature you control."
  ]

def abbotOfTheSacredMeeple : CardDef :=
  fromOracle [
    "Abbot of the Sacred Meeple",
    "{1}{W}",
    "Creature — Human Monk",
    "2/2",
    "Sinecure (This creature can occupy a space two spaces higher on the Monk Track than its power.)",
    "Once on each of your odd-numbered (beige) production phases, you may spend two additional sheep when constructing a building. If you do, you may activate the lesser production ability of any building of prestige 5 or lower you control. Exceptions: Apiary, Cobbler (but not Shoemaker), Wainwright."
  ]

def abruptDecay : CardDef :=
  fromOracle [
    "Abrupt Decay",
    "{B}{G}",
    "Instant",
    "This spell can't be countered.",
    "Destroy target nonland permanent with mana value 3 or less."
  ]

def aetherVial : CardDef :=
  fromOracle [
    "Aether Vial",
    "{1}",
    "Artifact",
    "At the beginning of your upkeep, you may put a charge counter on this artifact.",
    "{T}: You may put a creature card with mana value equal to the number of charge counters on this artifact from your hand onto the battlefield."
  ]

def alberixTheTradePlanet : CardDef :=
  fromOracle [
    "Alberix, the Trade Planet",
    "{2}{U}{U}",
    "World Enchantment",
    "Planet (When this permanent enters, exile the top five cards of your library as its resources.)",
    "Trade Routes — At the beginning of your precombat main phase, choose one —",
    "• Discard a card. If you do, put two of Alberix's resources into its owner's hand.",
    "• Exile the top card of your library as a resource."
  ]

def allStarKicker : CardDef :=
  fromOracle [
    "All-Star Kicker",
    "{1}{R}",
    "Creature — Orc Athlete",
    "2/2",
    "Assist kicker {3} (You and up to one other player can spend mana to pay this kicker cost.)",
    "When All-Star Kicker enters the battlefield, your team may pass the ball. Then if All-Star Kicker was kicked, creatures your team controls get +1/+1 and gain haste until end of turn. (To pass the ball, one of the players on your team gives a permanent or card in hand to another player on your team.)"
  ]

def anaxAndCymedeAndKynaiosAndTiro : CardDef :=
  fromOracle [
    "Anax and Cymede & Kynaios and Tiro",
    "{1}{R}{G}{W}{U}",
    "Legendary Creature — Human Soldier",
    "3/8",
    "First strike, vigilance",
    "Heroic — Whenever you cast a spell that targets Anax and Cymede & Kynaios and Tiro, draw a card. Each player may put a land card from their hand onto the battlefield, then each opponent who didn't draws a card."
  ]

def ancientGrudge : CardDef :=
  fromOracle [
    "Ancient Grudge",
    "{1}{R}",
    "Instant",
    "Destroy target artifact.",
    "Flashback {G} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def ancientStirrings : CardDef :=
  fromOracle [
    "Ancient Stirrings",
    "{G}",
    "Sorcery",
    "Look at the top five cards of your library. You may reveal a colorless card from among them and put it into your hand. Then put the rest on the bottom of your library in any order."
  ]

def arcanumThings : CardDef :=
  fromOracle [
    "Arcanum Things",
    "{1}{W}",
    "Artifact — Equipment",
    "Equipped creature has flying.",
    "Equip {2}",
    "Equipment swap {2}{W} ({2}{W}: Exchange this Equipment with an Equipment card in your hand. If this Equipment was attached to a creature, attach the new Equipment to that creature.)"
  ]

def archonOfEmeria : CardDef :=
  fromOracle [
    "Archon of Emeria",
    "{2}{W}",
    "Creature — Archon",
    "2/3",
    "Flying",
    "Each player can't cast more than one spell each turn.",
    "Nonbasic lands your opponents control enter tapped."
  ]

def arena : CardDef :=
  fromOracle [
    "Arena",
    "Land",
    "{3}, {T}: Tap target creature you control and target creature of an opponent's choice they control. Those creatures fight each other. (Each deals damage equal to its power to the other.)"
  ]

def avacynsCollarTheSymbolOfHerChurch : CardDef :=
  fromOracle [
    "Avacyn's Collar, the Symbol of Her Church",
    "{1}{W}",
    "Artifact — Equipment",
    "Equipped creature can't attack, block, or transform, and its activated abilities can't be activated.",
    "Shackle {3} ({3}: Attach to target creature you don't control. Shackle only as a sorcery.)"
  ]

def backToBasics : CardDef :=
  fromOracle [
    "Back to Basics",
    "{2}{U}",
    "Enchantment",
    "Nonbasic lands don't untap during their controllers' untap steps."
  ]

def basaltMonolith : CardDef :=
  fromOracle [
    "Basalt Monolith",
    "{3}",
    "Artifact",
    "This artifact doesn't untap during your untap step.",
    "{T}: Add {C}{C}{C}.",
    "{3}: Untap this artifact."
  ]

def basiliskGate : CardDef :=
  fromOracle [
    "Basilisk Gate",
    "Land — Gate",
    "{T}: Add {C}.",
    "{2}, {T}: Target creature gets +X/+X until end of turn, where X is the number of Gates you control. Activate only as a sorcery."
  ]

def baskingRootwalla : CardDef :=
  fromOracle [
    "Basking Rootwalla",
    "{G}",
    "Creature — Lizard",
    "1/1",
    "{1}{G}: This creature gets +2/+2 until end of turn. Activate only once each turn.",
    "Madness {0} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def blackVise : CardDef :=
  fromOracle [
    "Black Vise",
    "{1}",
    "Artifact",
    "As this artifact enters, choose an opponent.",
    "At the beginning of the chosen player's upkeep, this artifact deals X damage to that player, where X is the number of cards in their hand minus 4."
  ]

def blazingRootwalla : CardDef :=
  fromOracle [
    "Blazing Rootwalla",
    "{R}",
    "Creature — Lizard",
    "1/1",
    "{R}: This creature gets +2/+0 until end of turn. Activate only once each turn.",
    "Madness {0} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def blurryVisionary : CardDef :=
  fromOracle [
    "Blurry Visionary",
    "{3}{U}",
    "Creature — Human Wizard",
    "3/2",
    "When Blurry Visionary enters the battlefield, look at the top two cards of your library and put them back-to-back in the same sleeve with either card in front. They become a modal double-faced card for the rest of the game. Then put that card into your hand. (You can play either face of that double-faced card. Make sure to reset it when the game ends.)"
  ]

def bolshackDragon : CardDef :=
  fromOracle [
    "Bolshack Dragon",
    "{5}{R}",
    "Creature — Armored Dragon",
    "6/6",
    "Double strike",
    "While attacking, this creature gets +1 power for each red card in your graveyard."
  ]

def boltfire : CardDef :=
  fromOracle [
    "Boltfire",
    "{R}",
    "Sorcery",
    "Boltfire deals 2 damage to any target.",
    "Flashforward {4}{R} (You may cast this card from exile for its flashforward cost. Then put it on the bottom of your library.)"
  ]

def boulderJockey : CardDef :=
  fromOracle [
    "Boulder Jockey",
    "{2}{R}{D}",
    "Creature — Goblin",
    "4/4",
    "({D} is a land drop. You may give up one potential land drop this turn to pay for {D}.)",
    "Whenever Boulder Jockey attacks, you may pay {D}. If you do, create a 3/3 colorless Construct artifact creature token named Boulder that's tapped and attacking. Sacrifice that token at the beginning of the next end step."
  ]

def brigidWhosSeenSomeStuff : CardDef :=
  fromOracle [
    "Brigid, Who's Seen Some Stuff",
    "{2}{W}{W}",
    "Legendary Creature — Kithkin Archer",
    "3/3",
    "Vigilance",
    "Nimble (This creature can't be blocked by creatures with power 3 or greater.)",
    "Kithkin you control have thoughtweft. (A creature with thoughtweft has all printed keyword abilities of other creatures you control with thoughtweft.)"
  ]

def builtBear : CardDef :=
  fromOracle [
    "Built Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Legacy (During deckbuilding, circle any number of the following. You can spend 1 point for free. For every 2 points spent beyond that, increase this card's mana cost by {1}.)",
    "1 point each → Flash; deathtouch; reach; vigilance; or ward {2}",
    "2 points → {T}: Add one mana of any color.",
    "3 points each → +1/+1; or +0/+2",
    "4 points → When this creature enters the battlefield, draw a card."
  ]

def cabalCoffers : CardDef :=
  fromOracle [
    "Cabal Coffers",
    "Land",
    "{2}, {T}: Add {B} for each Swamp you control."
  ]

def cabalRitual : CardDef :=
  fromOracle [
    "Cabal Ritual",
    "{1}{B}",
    "Instant",
    "Add {B}{B}{B}.",
    "Threshold — Add {B}{B}{B}{B}{B} instead if there are seven or more cards in your graveyard."
  ]

def callFromTheGrave : CardDef :=
  fromOracle [
    "Call from the Grave",
    "{2}{B}",
    "Sorcery",
    "Put a random creature from a random graveyard into play under your control. Call from the Grave deals to you an amount of damage equal to that creature's casting cost."
  ]

def cantQuiteRecall : CardDef :=
  fromOracle [
    "Can't Quite Recall",
    "{U}",
    "Instant",
    "Forbidden (This card can't be in your starting deck. Yes, you read that right. You need to figure out a way to get it into the game without it being in your deck.)",
    "Target player draws three cards."
  ]

def catchOfTheDay : CardDef :=
  fromOracle [
    "Catch of the Day",
    "{5}{U}",
    "Creature — Serpent",
    "?/?",
    "As Catch of the Day enters the battlefield, choose one for each of the following.",
    "Keyword → Vigilance; ward {3}; or islandwalk.",
    "Whenever this creature attacks → Scry 2; goad target creature an opponent controls; or tap target creature an opponent controls.",
    "Size → 6/2; 4/4; or 2/6."
  ]

def chainLightning : CardDef :=
  fromOracle [
    "Chain Lightning",
    "{R}",
    "Sorcery",
    "Chain Lightning deals 3 damage to any target. Then that player or that permanent's controller may pay {R}{R}. If the player does, they may copy this spell and may choose a new target for that copy."
  ]

def championOfTheHareish : CardDef :=
  fromOracle [
    "Champion of the Hareish",
    "{W}",
    "Creature — Rabbit Soldier",
    "1/1",
    "Buddy list (As this creature enters, if any of its creature types isn't on your buddy list, write one of them on your buddy list.)",
    "Whenever another creature enters the battlefield under your control, put a +1/+1 counter on Champion of the Hareish if one of that creature's creature types is on your buddy list. Otherwise, write one of its creature types on your buddy list."
  ]

def chatzukMightyGuitarist : CardDef :=
  fromOracle [
    "Chatzuk, Mighty Guitarist",
    "{1}{G}{W}",
    "Legendary Creature — Human Bard",
    "2/2",
    "Banding (Just ask around until you find someone who knows.)",
    "Creature spells you cast with banding cost {2} less to cast.",
    "Whenever two or more creatures you control attack in a band, each creature in that band gets +1/+1 until end of turn for each creature in that band."
  ]

def cheaFriendToMaybeTooMany : CardDef :=
  fromOracle [
    "Chea, Friend to Maybe Too Many",
    "{1}{W}{B}{G}",
    "Legendary Creature — Human Wizard",
    "2/4",
    "Familiar spells you cast have flash. (Bats, Birds, Cats, Dragons, Faeries, Foxes, Frogs, Imps, Lizards, and Spiders are familiars, as well as any creature with \"Familiar\" in its name.)",
    "{T}: Add X {G} and each opponent loses X life, where X is the number of familiars you control."
  ]

def cleaverBlow : CardDef :=
  fromOracle [
    "Cleaver Blow",
    "{1}{B}",
    "Instant",
    "Multicleave {1} (You may pay an additional {1} any number of times as you cast this spell. For each time you do, choose a paired set of square brackets and remove the words in between.)",
    "Destroy target [nonblack] creature [with mana value 3 or less] [an opponent controls]. You [and its controller each] draw a card [and lose 2 life]. Create a [tapped] 1/1 white Spirit creature token with flying."
  ]

def collectorOuphe : CardDef :=
  fromOracle [
    "Collector Ouphe",
    "{1}{G}",
    "Creature — Ouphe",
    "2/2",
    "Activated abilities of artifacts can't be activated."
  ]

def cometStellarPup : CardDef :=
  fromOracle [
    "Comet, Stellar Pup",
    "{2}{R}{W}",
    "Legendary Planeswalker — Comet",
    "0: Roll a six-sided die.",
    "1 or 2 — [+2], then create two 1/1 green Squirrel creature tokens. They gain haste until end of turn.",
    "3 — [−1], then return a card with mana value 2 or less from your graveyard to your hand.",
    "4 or 5 — Comet deals damage equal to the number of loyalty counters on him to a creature or player, then [−2].",
    "6 — [+1], and you may activate Comet's loyalty ability two more times this turn.",
    "Loyalty: 5"
  ]

def commonBlackRemoval : CardDef :=
  fromOracle [
    "Common Black Removal",
    "{2}{B}{B}",
    "Instant",
    "Choose one. Destroy target creature, then —",
    "• Create a Food token.",
    "• Create a Treasure token.",
    "• Put a menace counter on a creature you control.",
    "• That creature's controller mills cards equal to its power."
  ]

def contagion : CardDef :=
  fromOracle [
    "Contagion",
    "{3}{B}{B}",
    "Instant",
    "You may pay 1 life and exile a black card from your hand rather than pay this spell's mana cost.",
    "Distribute two -2/-1 counters among one or two target creatures."
  ]

def containmentPriest : CardDef :=
  fromOracle [
    "Containment Priest",
    "{1}{W}",
    "Creature — Human Cleric",
    "2/2",
    "Flash",
    "If a nontoken creature would enter and it wasn't cast, exile it instead."
  ]

def contamination : CardDef :=
  fromOracle [
    "Contamination",
    "{2}{B}",
    "Enchantment",
    "At the beginning of your upkeep, sacrifice this enchantment unless you sacrifice a creature.",
    "If a land is tapped for mana, it produces {B} instead of any other type and amount."
  ]

def controlOfTheCourt : CardDef :=
  fromOracle [
    "Control of the Court",
    "{1}{R}",
    "Sorcery",
    "Draw four cards, then discard three cards at random."
  ]

def counterbalance : CardDef :=
  fromOracle [
    "Counterbalance",
    "{U}{U}",
    "Enchantment",
    "Whenever an opponent casts a spell, you may reveal the top card of your library. If you do, counter that spell if it has the same mana value as the revealed card."
  ]

def crackdown : CardDef :=
  fromOracle [
    "Crackdown",
    "{2}{W}",
    "Enchantment",
    "Nonwhite creatures with power 3 or greater don't untap during their controllers' untap steps."
  ]

def creepyCrawler : CardDef :=
  fromOracle [
    "Creepy Crawler",
    "{3}{B}",
    "Creature — Spider",
    "2/4",
    "Menace, reach",
    "Whenever Creepy Crawler deals combat damage to a player who is afraid of you, that player discards a card and you draw a card. (An opponent is afraid of you if a Horror, Nightmare, enchantment, or face-down creature you control entered the battlefield or attacked them this turn.)"
  ]

def cunningWish : CardDef :=
  fromOracle [
    "Cunning Wish",
    "{2}{U}",
    "Instant",
    "You may reveal an instant card you own from outside the game and put it into your hand. Exile Cunning Wish."
  ]

def dackFayden : CardDef :=
  fromOracle [
    "Dack Fayden",
    "{1}{U}{R}",
    "Legendary Planeswalker — Dack",
    "+1: Target player draws two cards, then discards two cards.",
    "−2: Gain control of target artifact.",
    "−6: You get an emblem with \"Whenever you cast a spell that targets one or more permanents, gain control of those permanents.\"",
    "Loyalty: 3"
  ]

def dairyCow : CardDef :=
  fromOracle [
    "Dairy Cow",
    "{G}",
    "Creature — Cow",
    "2/1",
    "Grazing type (This creature enters the battlefield with five milk counters on it for each Forest and/or Plant you control.)"
  ]

def dakmorSorceress : CardDef :=
  fromOracle [
    "Dakmor Sorceress",
    "{5}{B}",
    "Creature — Human Wizard Sorcerer",
    "*/4",
    "Dakmor Sorceress's power is equal to the number of Swamps you control."
  ]

def deadRingers : CardDef :=
  fromOracle [
    "Dead Ringers",
    "{4}{B}",
    "Sorcery",
    "Destroy two target nonblack creatures unless either one is a color the other isn't. They can't be regenerated."
  ]

def deathsShadow : CardDef :=
  fromOracle [
    "Death's Shadow",
    "{B}",
    "Creature — Avatar",
    "13/13",
    "This creature gets -X/-X, where X is your life total."
  ]

def deathriteShaman : CardDef :=
  fromOracle [
    "Deathrite Shaman",
    "{B/G}",
    "Creature — Elf Shaman",
    "1/2",
    "{T}: Exile target land card from a graveyard. Add one mana of any color. (Activate only as an instant.)",
    "{B}, {T}: Exile target instant or sorcery card from a graveyard. Each opponent loses 2 life.",
    "{G}, {T}: Exile target creature card from a graveyard. You gain 2 life."
  ]

def defenderOfTheQueue : CardDef :=
  fromOracle [
    "Defender of the Queue",
    "{3}{W}",
    "Creature — Centaur Soldier",
    "3/3",
    "Positioning (As this creature enters, lock your creatures in order from left to right for as long as you control a creature with positioning. Each time a creature enters or comes under your control, position it to the left or right of another creature you control.)",
    "Adjacent creatures to the left and right of Defender of the Queue get +1/+1 and have vigilance."
  ]

def demonicConsultation : CardDef :=
  fromOracle [
    "Demonic Consultation",
    "{B}",
    "Instant",
    "Choose a card name. Exile the top six cards of your library, then reveal cards from the top of your library until you reveal a card with the chosen name. Put that card into your hand and exile all other cards revealed this way."
  ]

def displacerKitten : CardDef :=
  fromOracle [
    "Displacer Kitten",
    "{3}{U}",
    "Creature — Cat Beast",
    "2/2",
    "Avoidance — Whenever you cast a noncreature spell, exile up to one target nonland permanent you control, then return that card to the battlefield under its owner's control."
  ]

def dontWorryAboutIt : CardDef :=
  fromOracle [
    "Don't Worry About It",
    "{1}{G}{U}",
    "Enchantment — Aura",
    "Enchant card in your hand (This Aura remains on the battlefield. If you play enchanted card or it otherwise leaves your hand, put this Aura into the graveyard.)",
    "Enchanted card costs {1} less to cast.",
    "When you cast enchanted card, copy it."
  ]

def dragonsApproach : CardDef :=
  fromOracle [
    "Dragon's Approach",
    "{2}{R}",
    "Sorcery",
    "Dragon's Approach deals 3 damage to each opponent. You may exile this spell and four cards named Dragon's Approach from your graveyard. If you do, search your library for a Dragon creature card, put it onto the battlefield, then shuffle.",
    "A deck can have any number of cards named Dragon's Approach."
  ]

def dragonsRageChanneler : CardDef :=
  fromOracle [
    "Dragon's Rage Channeler",
    "{R}",
    "Creature — Human Shaman",
    "1/1",
    "Whenever you cast a noncreature spell, surveil 1. (Look at the top card of your library. You may put that card into your graveyard.)",
    "Delirium — As long as there are four or more card types among cards in your graveyard, this creature gets +2/+2, has flying, and attacks each combat if able."
  ]

def dryadArbor : CardDef :=
  fromOracle [
    "Dryad Arbor",
    "Land Creature — Forest Dryad",
    "1/1",
    "Color indicator: Green",
    "(This land isn't a spell, it's affected by summoning sickness, and it has \"{T}: Add {G}.\")"
  ]

def duelistsConvocationInternational : CardDef :=
  fromOracle [
    "Duelists' Convocation International",
    "{2}{U}",
    "Enchantment",
    "When Duelists' Convocation International enters the battlefield, choose a 10-digit number at random and write it down.",
    "Whenever you play a land or cast a spell, if it shares a mana value with one or more uncrossed digits in the chosen number, cross out one of those digits and draw a card. Then if all ten digits are crossed out, you win the game."
  ]

def dwarvenConfluencer : CardDef :=
  fromOracle [
    "Dwarven Confluencer",
    "{2}{R}",
    "Creature — Dwarf",
    "1/1",
    "{T}: Destroy target nontoken land. Its controller creates a Mana Confluence token. (It's a land with \"{T}, Pay 1 life: Add one mana of any color.\")"
  ]

def eaterOfTheDead : CardDef :=
  fromOracle [
    "Eater of the Dead",
    "{4}{B}",
    "Creature — Horror",
    "3/4",
    "{0}: If this creature is tapped, exile target creature card from a graveyard and untap this creature."
  ]

def elvishReclaimer : CardDef :=
  fromOracle [
    "Elvish Reclaimer",
    "{G}",
    "Creature — Elf Warrior",
    "1/2",
    "This creature gets +2/+2 as long as there are three or more land cards in your graveyard.",
    "{2}, {T}, Sacrifice a land: Search your library for a land card, put it onto the battlefield tapped, then shuffle."
  ]

def elvishSpiritGuide : CardDef :=
  fromOracle [
    "Elvish Spirit Guide",
    "{2}{G}",
    "Creature — Elf Spirit",
    "2/2",
    "Exile this card from your hand: Add {G}."
  ]

def energyFlux : CardDef :=
  fromOracle [
    "Energy Flux",
    "{2}{U}",
    "Enchantment",
    "All artifacts have \"At the beginning of your upkeep, sacrifice this artifact unless you pay {2}.\""
  ]

def ensnaringBridge : CardDef :=
  fromOracle [
    "Ensnaring Bridge",
    "{3}",
    "Artifact",
    "Creatures with power greater than the number of cards in your hand can't attack."
  ]

def environmentalSciences : CardDef :=
  fromOracle [
    "Environmental Sciences",
    "{2}",
    "Sorcery — Lesson",
    "Search your library for a basic land card, reveal it, put it into your hand, then shuffle. You gain 2 life."
  ]

def equilibrium : CardDef :=
  fromOracle [
    "Equilibrium",
    "{1}{U}{U}",
    "Enchantment",
    "Whenever you cast a creature spell, you may pay {1}. If you do, return target creature to its owner's hand."
  ]

def erhnamDjinn : CardDef :=
  fromOracle [
    "Erhnam Djinn",
    "{3}{G}",
    "Creature — Djinn",
    "4/5",
    "At the beginning of your upkeep, target non-Wall creature an opponent controls gains forestwalk until your next upkeep. (It can't be blocked as long as defending player controls a Forest.)"
  ]

def erraticPortal : CardDef :=
  fromOracle [
    "Erratic Portal",
    "{4}",
    "Artifact",
    "{1}, {T}: Return target creature to its owner's hand unless its controller pays {1}."
  ]

def essenceOfAjani : CardDef :=
  fromOracle [
    "Essence of Ajani",
    "{2}{W}",
    "Emblem",
    "(As this spell resolves, put it into the command zone.)",
    "Whenever you cast a spell, you gain 1 life."
  ]

def etherswornCanonist : CardDef :=
  fromOracle [
    "Ethersworn Canonist",
    "{1}{W}",
    "Artifact Creature — Human Cleric",
    "2/2",
    "Each player who has cast a nonartifact spell this turn can't cast additional nonartifact spells."
  ]

def fetchingGarden : CardDef :=
  fromOracle [
    "Fetching Garden",
    "Land — Forest Plains",
    "({T}: Add {G} or {W}.)",
    "Fetching Garden enters the battlefield tapped if it was played from your hand."
  ]

def finalFortune : CardDef :=
  fromOracle [
    "Final Fortune",
    "{R}{R}",
    "Instant",
    "Take an extra turn after this one. At the beginning of that turn's end step, you lose the game."
  ]

def flankingLicid : CardDef :=
  fromOracle [
    "Flanking Licid",
    "{1}{R}",
    "Summon Licid",
    "1/1",
    "{R}, {T}: Flanking Licid loses this ability and becomes a creature enchantment that reads \"Enchanted creature gains flanking\" instead of a creature. Move Flanking Licid onto target creature. You may pay {R} to end this effect."
  ]

def flavorDisaster : CardDef :=
  fromOracle [
    "Flavor Disaster",
    "{4}{G}",
    "Enchantment Creature — Elemental Pirate",
    "4/3",
    "Reach",
    "When Flavor Disaster enters the battlefield or when it's turned face up, target creature gets +X/+X until end of turn, where X is Flavor Disaster's power.",
    "Negamorph {1}{G} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its negamorph cost and put a -1/-1 counter on it.)"
  ]

def fludgeGunkGuardian : CardDef :=
  fromOracle [
    "Fludge, Gunk Guardian",
    "{3}{B}{G}",
    "Legendary Creature — Slug Ooze",
    "5/5",
    "Whenever Fludge, Gunk Guardian or another Slug, Ooze, Fungus, or Mutant enters the battlefield under your control, each opponent shuffles three Gunk cards into their library. (Gunk is a colorless sorcery card with no mana cost that has cycling {4}.)"
  ]

def foil : CardDef :=
  fromOracle [
    "Foil",
    "{2}{U}{U}",
    "Instant",
    "You may discard an Island card and another card rather than pay this spell's mana cost.",
    "Counter target spell."
  ]

def forestBear : CardDef :=
  fromOracle [
    "Forest Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2"
  ]

def forsakenCrossroads : CardDef :=
  fromOracle [
    "Forsaken Crossroads",
    "Land",
    "Forsaken Crossroads enters the battlefield tapped.",
    "As Forsaken Crossroads enters the battlefield, choose a color.",
    "When Forsaken Crossroads enters the battlefield, scry 1. If you weren't the starting player, you may untap Forsaken Crossroads instead.",
    "{T}: Add one mana of the chosen color."
  ]

def friarball : CardDef :=
  fromOracle [
    "Friarball",
    "{3}{W}",
    "Sorcery",
    "Create a 2/2 white Monk creature token.",
    "Coststorm (When you cast this spell, copy it for each different mana value among other spells and lands you've played this turn.)"
  ]

def futureSight : CardDef :=
  fromOracle [
    "Future Sight",
    "{2}{U}{U}{U}",
    "Enchantment",
    "Play with the top card of your library revealed.",
    "You may play lands and cast spells from the top of your library."
  ]

def gerrardWeatherlightHero : CardDef :=
  fromOracle [
    "Gerrard, Weatherlight Hero",
    "{2}{R}{W}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "First strike",
    "When Gerrard dies, exile it and return to the battlefield all artifact and creature cards in your graveyard that were put there from the battlefield this turn."
  ]

def ghostQuarter : CardDef :=
  fromOracle [
    "Ghost Quarter",
    "Land",
    "{T}: Add {C}.",
    "{T}, Sacrifice this land: Destroy target land. Its controller may search their library for a basic land card, put it onto the battlefield, then shuffle."
  ]

def gitaxianProbe : CardDef :=
  fromOracle [
    "Gitaxian Probe",
    "{U/P}",
    "Sorcery",
    "({U/P} can be paid with either {U} or 2 life.)",
    "Look at target player's hand.",
    "Draw a card."
  ]

def giverOfRunes : CardDef :=
  fromOracle [
    "Giver of Runes",
    "{W}",
    "Creature — Kor Cleric",
    "1/2",
    "{T}: Another target creature you control gains protection from colorless or from the color of your choice until end of turn."
  ]

def gladeOfThePumpSpells : CardDef :=
  fromOracle [
    "Glade of the Pump Spells",
    "{2}{G}",
    "Land",
    "(You have to pay {2}{G} to play this land as your land drop. It's green.)",
    "When Glade of the Pump Spells enters the battlefield, up to one target creature gets +2/+2 and gains trample until end of turn.",
    "{T}: Add {G}{G}."
  ]

def glimpseTheUnthinkable : CardDef :=
  fromOracle [
    "Glimpse, the Unthinkable",
    "{2}{U}{B}",
    "Legendary Creature — Illusion Rogue",
    "4/5",
    "Shroud (This creature can't be the target of spells or abilities.)",
    "Glimpse, the Unthinkable can't be chosen.",
    "The name Glimpse, the Unthinkable can't be chosen."
  ]

def gobland : CardDef :=
  fromOracle [
    "Gobland",
    "Land Creature — Mountain Goblin",
    "2/1",
    "Color indicator: Red",
    "(Gobland isn't a spell, it's affected by summoning sickness, and it has \"{T}: Add {R}.\")",
    "Gobland can't block."
  ]

def goblinCharbelcher : CardDef :=
  fromOracle [
    "Goblin Charbelcher",
    "{4}",
    "Artifact",
    "{3}, {T}: Reveal cards from the top of your library until you reveal a land card. This artifact deals damage equal to the number of nonland cards revealed this way to any target. If the revealed land card was a Mountain, this artifact deals double that damage instead. Put the revealed cards on the bottom of your library in any order."
  ]

def goblinGuide : CardDef :=
  fromOracle [
    "Goblin Guide",
    "{R}",
    "Creature — Goblin Scout",
    "2/2",
    "Haste",
    "Whenever this creature attacks, defending player reveals the top card of their library. If it's a land card, that player puts it into their hand."
  ]

def goblinKing : CardDef :=
  fromOracle [
    "Goblin King",
    "{1}{R}{R}",
    "Creature — Goblin",
    "2/2",
    "Other Goblins get +1/+1 and have mountainwalk."
  ]

def goblinLackey : CardDef :=
  fromOracle [
    "Goblin Lackey",
    "{R}",
    "Creature — Goblin",
    "1/1",
    "Whenever this creature deals damage to a player, you may put a Goblin permanent card from your hand onto the battlefield."
  ]

def goblinRecruiter : CardDef :=
  fromOracle [
    "Goblin Recruiter",
    "{1}{R}",
    "Creature — Goblin",
    "1/1",
    "When this creature enters, search your library for any number of Goblin cards, reveal them, then shuffle and put those cards on top in any order."
  ]

def goblinSettler : CardDef :=
  fromOracle [
    "Goblin Settler",
    "{3}{R}",
    "Creature — Goblin",
    "1/1",
    "When this creature enters, destroy target land."
  ]

def grafdiggersCage : CardDef :=
  fromOracle [
    "Grafdigger's Cage",
    "{1}",
    "Artifact",
    "Creature cards in graveyards and libraries can't enter the battlefield.",
    "Players can't cast spells from graveyards or libraries."
  ]

def grindingStation : CardDef :=
  fromOracle [
    "Grinding Station",
    "{2}",
    "Artifact",
    "{T}, Sacrifice an artifact: Target player mills three cards.",
    "Whenever an artifact enters, you may untap this artifact."
  ]

def gush : CardDef :=
  fromOracle [
    "Gush",
    "{4}{U}",
    "Instant",
    "You may return two Islands you control to their owner's hand rather than pay this spell's mana cost.",
    "Draw two cards."
  ]

def halvingSeason : CardDef :=
  fromOracle [
    "Halving Season",
    "{4}{B}",
    "Enchantment",
    "If an opponent would create one or more tokens, they create half that many of each of those kinds of tokens instead, rounded down.",
    "If an opponent would put one or more counters on a permanent or player, they put half that many of each of those kinds of counters on that permanent or player instead, rounded down."
  ]

def heartOfADuelist : CardDef :=
  fromOracle [
    "Heart of a Duelist",
    "{1}{U}",
    "Enchantment",
    "You may draw cards from anywhere in your library. (You don't get to look at them or reorder them while doing so.)",
    "When Heart of a Duelist enters the battlefield, draw a card."
  ]

def hishOfTheSnakeCult : CardDef :=
  fromOracle [
    "Hish of the Snake Cult",
    "{2}{B}{G}{U}",
    "Legendary Creature — Snake",
    "2/5",
    "Nagas and Serpents you control are Snakes. (We'll errata this to be true.)",
    "Snakes you control have daunt, deathtouch, and poisonous 2. (A creature with daunt can't be blocked by creatures with power 2 or less. Whenever a creature with poisonous 2 deals combat damage to a player, that player gets two poison counters.)"
  ]

def hogaakArisenNecropolis : CardDef :=
  fromOracle [
    "Hogaak, Arisen Necropolis",
    "{5}{B/G}{B/G}",
    "Legendary Creature — Avatar",
    "8/8",
    "You can't spend mana to cast this spell.",
    "Convoke, delve (Each creature you tap while casting this spell pays for {1} or one mana of that creature's color. Each card you exile from your graveyard pays for {1}.)",
    "You may cast this card from your graveyard.",
    "Trample"
  ]

def hollowOne : CardDef :=
  fromOracle [
    "Hollow One",
    "{5}",
    "Artifact Creature — Golem",
    "4/4",
    "This spell costs {2} less to cast for each card you've cycled or discarded this turn.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def hoodwink : CardDef :=
  fromOracle [
    "Hoodwink",
    "{1}{U}",
    "Instant",
    "Return target artifact, enchantment, or land to its owner's hand."
  ]

def hostageTaker : CardDef :=
  fromOracle [
    "Hostage Taker",
    "{2}{U}{B}",
    "Creature — Human Pirate",
    "2/3",
    "When this creature enters, exile another target creature or artifact until this creature leaves the battlefield. You may cast that card for as long as it remains exiled, and mana of any type can be spent to cast that spell."
  ]

def hullbreacher : CardDef :=
  fromOracle [
    "Hullbreacher",
    "{2}{U}",
    "Creature — Merfolk Pirate",
    "3/2",
    "Flash",
    "If an opponent would draw a card except the first one they draw in each of their draw steps, instead you create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def huntingCheetah : CardDef :=
  fromOracle [
    "Hunting Cheetah",
    "{2}{G}",
    "Creature — Cat",
    "2/3",
    "Whenever this creature deals damage to an opponent, you may search your library for a Forest card, reveal that card, put it into your hand, then shuffle."
  ]

def hydroblast : CardDef :=
  fromOracle [
    "Hydroblast",
    "{U}",
    "Instant",
    "Choose one —",
    "• Counter target spell if it's red.",
    "• Destroy target permanent if it's red."
  ]

def iceFangCoatl : CardDef :=
  fromOracle [
    "Ice-Fang Coatl",
    "{G}{U}",
    "Snow Creature — Snake",
    "1/1",
    "Flash",
    "Flying",
    "When this creature enters, draw a card.",
    "This creature has deathtouch as long as you control at least three other snow permanents."
  ]

def immersturmBattlefield : CardDef :=
  fromOracle [
    "Immersturm Battlefield",
    "{1}{R}",
    "Enchantment — Realm",
    "Hosted creatures get +2/+0 and have haste.",
    "Host {1}{R} ({1}{R}: Host target creature at this Realm. A Realm can host any number of creatures. Host only as a sorcery.)"
  ]

def indicate : CardDef :=
  fromOracle [
    "Indicate",
    "{0}",
    "Sorcery",
    "Target permanent."
  ]

def intangibleVibes : CardDef :=
  fromOracle [
    "Intangible Vibes",
    "{1}{W}",
    "Enchantment",
    "All creatures are tokens. (They're considered tokens for spells and abilities. After a creature leaves the battlefield, it ceases to exist.)"
  ]

def ionaShieldOfEmeria : CardDef :=
  fromOracle [
    "Iona, Shield of Emeria",
    "{6}{W}{W}{W}",
    "Legendary Creature — Angel",
    "7/7",
    "Flying",
    "As Iona enters, choose a color.",
    "Your opponents can't cast spells of the chosen color."
  ]

def isochronScepter : CardDef :=
  fromOracle [
    "Isochron Scepter",
    "{2}",
    "Artifact",
    "Imprint — When this artifact enters, you may exile an instant card with mana value 2 or less from your hand.",
    "{2}, {T}: You may copy the exiled card. If you do, you may cast the copy without paying its mana cost."
  ]

def jaceBeleren : CardDef :=
  fromOracle [
    "Jace Beleren",
    "{1}{U}{U}",
    "Legendary Planeswalker — Jace",
    "+2: Each player draws a card.",
    "−1: Target player draws a card.",
    "−10: Target player mills twenty cards.",
    "Loyalty: 3"
  ]

def jeskaiBaller : CardDef :=
  fromOracle [
    "Jeskai Baller",
    "{2}{W}",
    "Creature — Human Athlete",
    "2/3",
    "When you cast this spell, create a 1/1 white Athlete creature token.",
    "Rebound (If you cast this spell from your hand, exile it as it resolves. At the beginning of your next upkeep, you may cast this card from exile without paying its mana cost.)"
  ]

def jundEmOut : CardDef :=
  fromOracle [
    "Jund 'Em Out",
    "{B}{R}{G}",
    "Sorcery",
    "Retrace (Sorry, no room for reminder text.)",
    "Choose one at random. Create a copy of the chosen card. You may cast the copy without paying its mana cost.",
    "• Abrupt Decay",
    "• Blightning",
    "• Bloodbraid Elf",
    "• Lightning Bolt",
    "• Liliana of the Veil",
    "• Tarmogoyf"
  ]

def karnLegacyReforged : CardDef :=
  fromOracle [
    "Karn, Legacy Reforged",
    "{5}",
    "Legendary Artifact Creature — Golem",
    "*/*",
    "Karn's power and toughness are each equal to the greatest mana value among artifacts you control.",
    "At the beginning of your upkeep, add {C} for each artifact you control. This mana can't be spent to cast nonartifact spells. Until end of turn, you don't lose this mana as steps and phases end."
  ]

def karnTheGreatCreator : CardDef :=
  fromOracle [
    "Karn, the Great Creator",
    "{4}",
    "Legendary Planeswalker — Karn",
    "Activated abilities of artifacts your opponents control can't be activated.",
    "+1: Until your next turn, up to one target noncreature artifact becomes an artifact creature with power and toughness each equal to its mana value.",
    "−2: You may reveal an artifact card you own from outside the game or choose a face-up artifact card you own in exile. Put that card into your hand.",
    "Loyalty: 5"
  ]

def katakiWarsWage : CardDef :=
  fromOracle [
    "Kataki, War's Wage",
    "{1}{W}",
    "Legendary Creature — Spirit",
    "2/1",
    "All artifacts have \"At the beginning of your upkeep, sacrifice this artifact unless you pay {1}.\""
  ]

def keeperOfTheCrown : CardDef :=
  fromOracle [
    "Keeper of the Crown",
    "{2}{L}",
    "Creature — Human Noble",
    "3/4",
    "Color indicator: Green",
    "({L} can be paid with one mana from a legendary source.)",
    "Other legendary creatures you control get +1/+1 and have indestructible.",
    "//ADV//",
    "Coronation of the Wilds",
    "{2}{G}",
    "Sorcery — Adventure",
    "Target creature you control becomes a legendary Noble in addition to its other types and gains \"{T}: Add one mana of any color.\"",
    "Draw a card."
  ]

def kerugaTheMacrosage : CardDef :=
  fromOracle [
    "Keruga, the Macrosage",
    "{3}{G/U}{G/U}",
    "Legendary Creature — Dinosaur Hippo",
    "5/4",
    "Companion — Your starting deck contains only cards with mana value 3 or greater and land cards. (If this card is your chosen companion, you may put it into your hand from outside the game for {3} as a sorcery.)",
    "When Keruga enters, draw a card for each other permanent you control with mana value 3 or greater."
  ]

def kingsAssassin : CardDef :=
  fromOracle [
    "King's Assassin",
    "{1}{B}{B}",
    "Creature — Human Assassin",
    "1/1",
    "{T}: Destroy target tapped creature. Activate only during your turn, before attackers are declared."
  ]

def kitchenFinks : CardDef :=
  fromOracle [
    "Kitchen Finks",
    "{1}{G/W}{G/W}",
    "Creature — Ouphe",
    "3/2",
    "When this creature enters, you gain 2 life.",
    "Persist (When this creature dies, if it had no -1/-1 counters on it, return it to the battlefield under its owner's control with a -1/-1 counter on it.)"
  ]

def knightOfLostCauses : CardDef :=
  fromOracle [
    "Knight of Lost Causes",
    "{W}{W}",
    "Creature — Human Knight",
    "2/2",
    "Vigilance",
    "As long as you are way behind, Knight of Lost Causes gets +3/+3 and has indestructible. (You are way behind if, at any point during this turn, an opponent had 10 or more life than you, controlled at least three more creatures than you, or had at least three more cards in hand than you.)"
  ]

def koboldsOfKherKeep : CardDef :=
  fromOracle [
    "Kobolds of Kher Keep",
    "{0}",
    "Creature — Kobold",
    "0/1",
    "Color indicator: Red"
  ]

def kozilekCompleated : CardDef :=
  fromOracle [
    "Kozilek, Compleated",
    "{8}{C/P}{C/P}",
    "Legendary Creature — Phyrexian Eldrazi",
    "12/12",
    "({C/P} can be paid with either {C} or 2 life.)",
    "When you cast this spell, each opponent gets two poison counters, then each opponent with more than two cards in hand discards cards equal to the difference.",
    "Annihinfect (Whenever this creature attacks, defending player sacrifices a permanent for each poison counter they have.)"
  ]

def krarkClanIronworks : CardDef :=
  fromOracle [
    "Krark-Clan Ironworks",
    "{4}",
    "Artifact",
    "Sacrifice an artifact: Add {C}{C}."
  ]

def laviniaAzoriusRenegade : CardDef :=
  fromOracle [
    "Lavinia, Azorius Renegade",
    "{W}{U}",
    "Legendary Creature — Human Soldier",
    "2/2",
    "Each opponent can't cast noncreature spells with mana value greater than the number of lands that player controls.",
    "Whenever an opponent casts a spell, if no mana was spent to cast it, counter that spell."
  ]

def lazotepArchway : CardDef :=
  fromOracle [
    "Lazotep Archway",
    "Land",
    "Lazotep Archway enters the battlefield tapped.",
    "{T}: Add {W} or {B}.",
    "Eternalize {3}{W}{B} ({3}{W}{B}, Exile this card from your graveyard: Create a token that's a copy of it, except it's a 4/4 black Zombie creature and loses all other card types. Eternalize only as a sorcery. And don't forget it still enters tapped)"
  ]

def leylineOfSanctity : CardDef :=
  fromOracle [
    "Leyline of Sanctity",
    "{2}{W}{W}",
    "Enchantment",
    "If this card is in your opening hand, you may begin the game with it on the battlefield.",
    "You have hexproof. (You can't be the target of spells or abilities your opponents control.)"
  ]

def leylineOfTheVoid : CardDef :=
  fromOracle [
    "Leyline of the Void",
    "{2}{B}{B}",
    "Enchantment",
    "If this card is in your opening hand, you may begin the game with it on the battlefield.",
    "If a card would be put into an opponent's graveyard from anywhere, exile it instead."
  ]

def lichsDuelMastery : CardDef :=
  fromOracle [
    "Lich's Duel Mastery",
    "{3}{B}{B}{B}",
    "Legendary Enchantment",
    "Hexproof",
    "When Lich's Duel Mastery enters the battlefield, exile the top five cards of your library face down as shields.",
    "If you would lose life, instead put one of your shields into your hand. If you can't, sacrifice Lich's Duel Mastery.",
    "When Lich's Duel Mastery leaves the battlefield, you lose the game."
  ]

def lifeningElemental : CardDef :=
  fromOracle [
    "Lifening Elemental",
    "{5}{B}",
    "Creature — Vampire Elemental",
    "4/6",
    "Lifelink",
    "Splice onto instant or sorcery {1}{B} (As you cast an instant or sorcery spell, you may reveal this card from your hand and pay its splice cost. If you do, add this card's abilities to that spell. It's still an instant or sorcery spell.)"
  ]

def lifetap : CardDef :=
  fromOracle [
    "Lifetap",
    "{U}{U}",
    "Enchantment",
    "Whenever a Forest an opponent controls becomes tapped, you gain 1 life."
  ]

def lilianasOtherContract : CardDef :=
  fromOracle [
    "Liliana's Other Contract",
    "{4}{B}",
    "Enchantment",
    "When Liliana's Other Contract enters the battlefield, you draw three cards and you lose 3 life.",
    "If you would lose the game, instead exile Liliana's Other Contract, then return it to the battlefield transformed under your control.",
    "//",
    "Liliana's Undead Minion",
    "Legendary Planeswalker — You",
    "You can't lose the game.",
    "+1: Each opponent loses 1 life.",
    "−4: Destroy target creature.",
    "Loyalty: 5"
  ]

def limDulsVault : CardDef :=
  fromOracle [
    "Lim-Dûl's Vault",
    "{U}{B}",
    "Instant",
    "Look at the top five cards of your library. As many times as you choose, you may pay 1 life, put those cards on the bottom of your library in any order, then look at the top five cards of your library. Then shuffle and put the last cards you looked at this way on top in any order."
  ]

def lotusPetal : CardDef :=
  fromOracle [
    "Lotus Petal",
    "{0}",
    "Artifact",
    "{T}, Sacrifice this artifact: Add one mana of any color."
  ]

def lutriPauperOtter : CardDef :=
  fromOracle [
    "Lutri, Pauper Otter",
    "{3}{U/R}{U/R}",
    "Legendary Creature — Elemental Otter",
    "3/4",
    "Companion — Your starting deck contains no cards with a silver, gold, orange, or purple expansion symbol. (If this card is your chosen companion, you may put it into your hand from outside the game for {3} as a sorcery.)",
    "When Lutri, Pauper Otter enters the battlefield, discard your hand, then draw three cards."
  ]

def luxiorIgnited : CardDef :=
  fromOracle [
    "Luxior, Ignited",
    "{4}",
    "Legendary Artifact Planeswalker — Equipment Luxior",
    "Equipped creature gets +1/+1 for each counter on Luxior, Ignited.",
    "+1: Attach this Equipment to up to one target creature you control.",
    "−2: Equipped creature gets +2/+2 and gains double strike until end of turn.",
    "Loyalty: 1"
  ]

def madlands : CardDef :=
  fromOracle [
    "Madlands",
    "Land",
    "Madlands enters the battlefield tapped.",
    "{T}: Add {B} or {R}.",
    "Madness {0} (If you discard this card, discard it into exile. When you do, play it for its madness cost or put it into your graveyard. You can play a land only during your turn and only if you have an available land play remaining.)"
  ]

def maestrosTotallySafeHideout : CardDef :=
  fromOracle [
    "Maestros' Totally Safe Hideout",
    "Land",
    "Land casualty 2 (As this land enters, you may sacrifice a creature with power 2 or greater. If you do, create a token that's a copy of this land.)",
    "Maestros' Totally Safe Hideout enters the battlefield tapped.",
    "{T}: Add {U}, {B}, or {R}."
  ]

def magusOfTheChains : CardDef :=
  fromOracle [
    "Magus of the Chains",
    "{1}{B}",
    "Creature — Human Wizard",
    "2/2",
    "If a player would draw a card except the first one they draw in each of their draw steps, that player discards a card instead. If the player discards a card this way, they draw a card. If the player doesn't discard a card this way, they mill a card."
  ]

def manaFlare : CardDef :=
  fromOracle [
    "Mana Flare",
    "{2}{R}",
    "Enchantment",
    "Whenever a player taps a land for mana, that player adds one mana of any type that land produced."
  ]

def manaShort : CardDef :=
  fromOracle [
    "Mana Short",
    "{2}{U}",
    "Instant",
    "Tap all lands target player controls and that player loses all unspent mana."
  ]

def manabond : CardDef :=
  fromOracle [
    "Manabond",
    "{G}",
    "Enchantment",
    "At the beginning of your end step, you may reveal your hand and put all land cards from it onto the battlefield. If you do, discard your hand."
  ]

def mapToLorthossTemple : CardDef :=
  fromOracle [
    "Map to Lorthos's Temple",
    "{U}",
    "Enchantment — Quest",
    "Whenever you complete one of the following objectives, check it off. If all three are checked off, sacrifice Map to Lorthos's Temple. If you do, create a Lorthos, the Tidemaker token.",
    "□ Diving Gear — An artifact enters the battlefield under your control.",
    "□ Merfolk — A Merfolk enters the battlefield under your control.",
    "□ Ritual — You cast an instant or sorcery spell."
  ]

def marchesasSurpriseParty : CardDef :=
  fromOracle [
    "Marchesa's Surprise Party",
    "Conspiracy — Secret Mission",
    "(Start the game with this conspiracy face up in the command zone. Before the game, secretly choose one of the following. During your end step, if you meet the condition, you may reveal your choice and turn this card face down. When you do, collect the reward.)",
    "• You've cast three or more spells this turn.",
    "• An opponent lost 6 or more life this turn.",
    "• There are nine or more cards in your graveyard.",
    "Reward — Draw a card."
  ]

def meanderedTowershell : CardDef :=
  fromOracle [
    "Meandered Towershell",
    "{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has islandwalk and \"Whenever this creature attacks, exile it and Meandered Towershell. Return it to the battlefield under your control tapped and attacking at the beginning of the declare attackers step on your next turn, then return Meandered Towershell to the battlefield under its owner's control attached to that creature.\""
  ]

def meekstone : CardDef :=
  fromOracle [
    "Meekstone",
    "{1}",
    "Artifact",
    "Creatures with power 3 or greater don't untap during their controllers' untap steps."
  ]

def memnite : CardDef :=
  fromOracle [
    "Memnite",
    "{0}",
    "Artifact Creature — Construct",
    "1/1"
  ]

def microscope : CardDef :=
  fromOracle [
    "Microscope",
    "{2}",
    "Artifact",
    "{T}: Surveil 1.",
    "{T}: Target permanent card in a graveyard becomes a 0/0 black Germ creature in addition to its other colors and types until end of turn. (This effect ends if it leaves the graveyard.)"
  ]

def minscAndBooTimelessHeroes : CardDef :=
  fromOracle [
    "Minsc & Boo, Timeless Heroes",
    "{2}{R}{G}",
    "Legendary Planeswalker — Minsc",
    "When Minsc & Boo enters and at the beginning of your upkeep, you may create Boo, a legendary 1/1 red Hamster creature token with trample and haste.",
    "+1: Put three +1/+1 counters on up to one target creature with trample or haste.",
    "−2: Sacrifice a creature. When you do, Minsc & Boo deals X damage to any target, where X is that creature's power. If the sacrificed creature was a Hamster, draw X cards.",
    "Minsc & Boo, Timeless Heroes can be your commander.",
    "Loyalty: 3"
  ]

def mirrisGuile : CardDef :=
  fromOracle [
    "Mirri's Guile",
    "{G}",
    "Enchantment",
    "At the beginning of your upkeep, you may look at the top three cards of your library, then put them back in any order."
  ]

def mishrasBauble : CardDef :=
  fromOracle [
    "Mishra's Bauble",
    "{0}",
    "Artifact",
    "{T}, Sacrifice this artifact: Look at the top card of target player's library. Draw a card at the beginning of the next turn's upkeep."
  ]

def mothersYamazaki : CardDef :=
  fromOracle [
    "Mothers Yamazaki",
    "{2}{R}{W}",
    "Legendary Creature — Human Samurai",
    "2/2",
    "Partner with itself (When this enters, target player may put Mothers Yamazaki into their hand from their library, then shuffle. A Commander deck can include two of this card, and they can be your commanders.)",
    "As long as you control exactly two permanents named Mothers Yamazaki, the \"legend rule\" doesn't apply to them, and Samurai you control get +2/+2 and have vigilance and haste."
  ]

def moxPoison : CardDef :=
  fromOracle [
    "Mox Poison",
    "{0}",
    "Artifact",
    "{T}: Add one mana of any color. You get two poison counters."
  ]

def muragandaEldrazi : CardDef :=
  fromOracle [
    "Muraganda Eldrazi",
    "{4}{W}",
    "Creature — Eldrazi Dinosaur",
    "6/5",
    "Devoid (This card has no color.)",
    "Deworded (This creature counts as having no abilities.)",
    "When you cast this spell, put a primeval counter on target creature. (A creature with a primeval counter loses all abilities and can't gain abilities.)"
  ]

def mysticalDispute : CardDef :=
  fromOracle [
    "Mystical Dispute",
    "{2}{U}",
    "Instant",
    "This spell costs {2} less to cast if it targets a blue spell.",
    "Counter target spell unless its controller pays {3}."
  ]

def nalathniDragon : CardDef :=
  fromOracle [
    "Nalathni Dragon",
    "{2}{R}{R}",
    "Creature — Dragon",
    "1/1",
    "Flying; banding (Any creatures with banding, and up to one without, can attack in a band. Bands are blocked as a group. If any creatures with banding you control are blocking or being blocked by a creature, you divide that creature's combat damage, not its controller, among any of the creatures it's being blocked by or is blocking.)",
    "{R}: This creature gets +1/+0 until end of turn. If this ability has been activated four or more times this turn, sacrifice this creature at the beginning of the next end step."
  ]

def narodTheBeigeFlower : CardDef :=
  fromOracle [
    "Narod, the Beige Flower",
    "{W}{U}{B}",
    "Legendary Creature — Plant Rogue",
    "0/5",
    "Each creature assigns combat damage equal to its mana value rather than its power."
  ]

def narsetParterOfVeils : CardDef :=
  fromOracle [
    "Narset, Parter of Veils",
    "{1}{U}{U}",
    "Legendary Planeswalker — Narset",
    "Each opponent can't draw more than one card each turn.",
    "−2: Look at the top four cards of your library. You may reveal a noncreature, nonland card from among them and put it into your hand. Put the rest on the bottom of your library in a random order.",
    "Loyalty: 5"
  ]

def naturalOrder : CardDef :=
  fromOracle [
    "Natural Order",
    "{2}{G}{G}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice a green creature.",
    "Search your library for a green creature card, put it onto the battlefield, then shuffle."
  ]

def naturalize2 : CardDef :=
  fromOracle [
    "Naturalize 2",
    "{1}{G}",
    "Instant",
    "Destroy target artifact, enchantment, emblem, or gameplay tracker. (Trackers include play aids such as dungeons, city's blessing, and monarch. When you destroy it, the associated object or designation is removed from the game.)"
  ]

def newMasterOfArms : CardDef :=
  fromOracle [
    "New Master of Arms",
    "{2}{W}",
    "Creature — Human Soldier",
    "2/2",
    "First strike",
    "Prevent all combat damage that would be dealt by blocking creatures that are tapped.",
    "{1}{W}: Tap target creature blocking New Master of Arms."
  ]

def nightOfTheFlyingMerfolk : CardDef :=
  fromOracle [
    "Night of the Flying Merfolk",
    "{2}{U}",
    "Enchantment — Saga",
    "Bedtime story (Don't put a lore counter on this Saga as it enters. Put a lore counter on it at the beginning of your end step rather than your main phase. Sacrifice after III.)",
    "I — Create two 1/1 blue Merfolk creature tokens.",
    "II — Put a flying counter on each tapped creature you control.",
    "III — Draw a card for each creature you control that dealt combat damage to a player this turn."
  ]

def noRegretsEgret : CardDef :=
  fromOracle [
    "No-Regrets Egret",
    "{1}{U}",
    "Creature — Bird Scout",
    "2/2",
    "Flying",
    "Any time you could mulligan and No-Regrets Egret is in your hand, you may reveal No-Regrets Egret. If you do, look at the top two cards of your library. (Put those cards back in the same order. You can still mulligan.)"
  ]

def nobleOx : CardDef :=
  fromOracle [
    "Noble Ox",
    "{3}{W}",
    "Creature — Noble Ox",
    "2/4",
    "Flash",
    "When Noble Ox enters the battlefield, all unblocked creatures attacking you become blocked by Noble Ox.",
    "Noble Ox can block any number of creatures."
  ]

def nomadsEnKor : CardDef :=
  fromOracle [
    "Nomads en-Kor",
    "{W}",
    "Creature — Kor Nomad Soldier",
    "1/1",
    "{0}: The next 1 damage that would be dealt to this creature this turn is dealt to target creature you control instead."
  ]

def norwoodPriestess : CardDef :=
  fromOracle [
    "Norwood Priestess",
    "{2}{G}{G}",
    "Creature — Elf Druid",
    "1/1",
    "{T}: You may put a green creature card from your hand onto the battlefield. Activate only during your turn, before attackers are declared."
  ]

def oKagachiVengefulKami : CardDef :=
  fromOracle [
    "O-Kagachi, Vengeful Kami",
    "{1}{W}{U}{B}{R}{G}",
    "Legendary Creature — Dragon Spirit",
    "6/6",
    "Flying, trample",
    "Whenever O-Kagachi deals combat damage to a player, if that player attacked you during their last turn, exile target nonland permanent that player controls."
  ]

def oathOfDruids : CardDef :=
  fromOracle [
    "Oath of Druids",
    "{1}{G}",
    "Enchantment",
    "At the beginning of each player's upkeep, that player chooses target player who controls more creatures than they do and is their opponent. The first player may reveal cards from the top of their library until they reveal a creature card. If the first player does, that player puts that card onto the battlefield and all other cards revealed this way into their graveyard."
  ]

def oddricLunarMarquis : CardDef :=
  fromOracle [
    "Oddric, Lunar Marquis",
    "{2}{B}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "At the beginning of each combat, creatures you control gain banding until end of turn if a creature you control has banding. The same is true for changeling, devoid, fear, flanking, horsemanship, ingest, intimidate, landwalk, shroud, tantrum, wither, and the activated ability \"Sacrifice this creature: Add {C}.\""
  ]

def omenpathToNaya : CardDef :=
  fromOracle [
    "Omenpath to Naya",
    "Land — Omenpath",
    "Vanishing 4 (This land enters the battlefield with four time counters on it. At the beginning of your upkeep, remove a time counter from it. When the last is removed, sacrifice it.)",
    "{T}: Add {R}, {G}, or {W}."
  ]

def omnipresentImpostor : CardDef :=
  fromOracle [
    "Omnipresent Impostor",
    "{2}",
    "Basic Creature — Shapeshifter",
    "2/1",
    "Changeling",
    "Omnipresent Impostor has all card names.",
    "As you search your library for one or more cards, you may choose Omnipresent Impostor as one of those cards. (For example, if you search for two land cards, you may find Omnipresent Impostor and a land card.)"
  ]

def onceUponATime : CardDef :=
  fromOracle [
    "Once Upon a Time",
    "{1}{G}",
    "Instant",
    "If this spell is the first spell you've cast this game, you may cast it without paying its mana cost.",
    "Look at the top five cards of your library. You may reveal a creature or land card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def orbOfOrigin : CardDef :=
  fromOracle [
    "Orb of Origin",
    "{0}",
    "Poly Artifact",
    "{2}: Add one mana of any color.",
    "Other noncreature artifacts are mono and continuous. (Each activated ability of mono artifacts costs an additional {T} to activate if its cost doesn't already include {T}. As long as a continuous artifact is tapped, it loses all abilities.)"
  ]

def pactOfNegation : CardDef :=
  fromOracle [
    "Pact of Negation",
    "{0}",
    "Instant",
    "Color indicator: Blue",
    "Counter target spell.",
    "At the beginning of your next upkeep, pay {3}{U}{U}. If you don't, you lose the game."
  ]

def panglacialShinobi : CardDef :=
  fromOracle [
    "Panglacial Shinobi",
    "{2}{U}",
    "Creature — Wurm Ninja",
    "1/3",
    "Library ninjutsu {1}{U} ({1}{U}, Shuffle an unblocked attacker you control into its owner's library: Put this card onto the battlefield from your library tapped and attacking. Activate only while searching your library.)",
    "Whenever Panglacial Shinobi deals combat damage to a player, draw a card."
  ]

def paradoxicalOutcome : CardDef :=
  fromOracle [
    "Paradoxical Outcome",
    "{3}{U}",
    "Instant",
    "Return any number of target nonland, nontoken permanents you control to their owners' hands. Draw a card for each card returned to your hand this way."
  ]

def penumbraUmbra : CardDef :=
  fromOracle [
    "Penumbra Umbra",
    "{1}{G}",
    "Enchantment — Aura",
    "Enchant creature you control",
    "When Penumbra Umbra is put into a graveyard from the battlefield, create a token that's a copy of enchanted creature, except the token is black.",
    "Umbra armor (If enchanted creature would be destroyed, instead remove all damage from it and destroy this Aura.)"
  ]

def phyrexianSeedling : CardDef :=
  fromOracle [
    "Phyrexian Seedling",
    "{2}{G}",
    "Creature — Phyrexian Plant",
    "0/0",
    "Phyrexian Seedling enters the battlefield with a +1/+1 counter on it.",
    "Proliferatelink (Damage dealt by this creature also causes you to proliferate that many times. You proliferate before checking for lethal damage on creatures.)"
  ]

def pinchyMcStingbutt : CardDef :=
  fromOracle [
    "Pinchy McStingbutt",
    "{2}{B}",
    "Creature — Scorpion",
    "1/3",
    "Deathtouch",
    "Whenever Pinchy McStingbutt deals combat damage to a player, conjure a card named Death of a Thousand Stings, Lethal Sting, or Stinging Shot at random into your hand and reveal it. (Treat conjured cards like cards.)"
  ]

def plainWalker : CardDef :=
  fromOracle [
    "Plain Walker",
    "{2}{W}",
    "Creature — Kithkin Rogue",
    "2/3",
    "Plainswalk",
    "Planeswalkerwalk (This creature can't be blocked as long as defending player controls a planeswalker.)",
    "Whenever Plain Walker deals combat damage to a player or planeswalker, planeswalk. (If you're playing Planechase, proceed to the next plane.)"
  ]

def planeswalkerificate : CardDef :=
  fromOracle [
    "Planeswalkerificate",
    "{2}{R}{R}",
    "Enchantment — Aura",
    "Enchant creature you control",
    "Enchanted creature is a planeswalker in addition to its other types. Its toughness becomes its loyalty. (You change its toughness to activate loyalty abilities. Damage lowers toughness. Toughness doesn't heal at end of turn.) It can't block and gains the following abilities —",
    "+1: Add {R}{R}.",
    "−1: Exile the top card of your library. You may play it this turn.",
    "−X: This planeswalker deals X damage to any target."
  ]

def plantASapling : CardDef :=
  fromOracle [
    "Plant a Sapling",
    "{G}",
    "Sorcery",
    "Search your library for a basic land card, reveal it, put it into your hand, then shuffle this spell into its owner's library transformed. (For playtesting purposes, put it into its sleeve upside down.)",
    "//",
    "Fully-Grown Treefolk",
    "{G}",
    "Creature — Treefolk",
    "*/*",
    "(You can't cast this face unless it's been transformed by the front face.)",
    "Fully-Grown Treefolk's power and toughness are each equal to the number of lands you control."
  ]

def pokeyTheScallywagg : CardDef :=
  fromOracle [
    "Pokey, the Scallywagg",
    "{U}{R}",
    "Legendary Creature — Brushwagg Pirate",
    "2/2",
    "Menace",
    "If you would flip a coin, you may instead roll a d20. 1−10 is tails and 11−20 is heads. (It counts as rolling a die, not flipping a coin.)",
    "If you would roll a d20, you may instead flip a coin. Tails is 1 and heads is 20. (It counts as flipping a coin, not rolling a die.)"
  ]

def powerMatrix : CardDef :=
  fromOracle [
    "Power Matrix",
    "{4}",
    "Artifact",
    "{T}: Target creature gets +1/+1 and gains flying, first strike, and trample until end of turn."
  ]

def pox : CardDef :=
  fromOracle [
    "Pox",
    "{B}{B}{B}",
    "Sorcery",
    "Each player loses a third of their life, then discards a third of the cards in their hand, then sacrifices a third of the creatures they control of their choice, then sacrifices a third of the lands they control of their choice. Round up each time."
  ]

def processingPlant : CardDef :=
  fromOracle [
    "Processing Plant",
    "Land — Ulamog's Power-Plant",
    "Processing Plant enters the battlefield tapped.",
    "When Processing Plant enters the battlefield, you may put a card an opponent owns from exile into that player's graveyard. If you do, untap Processing Plant. Otherwise, exile the top card of each opponent's library.",
    "{T}: Add {W}, {U}, {B}, or {C}."
  ]

def pyromancy101 : CardDef :=
  fromOracle [
    "Pyromancy 101",
    "{R}",
    "Sorcery — Lesson",
    "Pyromancy 101 deals 1 damage to any target.",
    "Teach {1}{R} (Then exile this spell taught to a creature you control. For as long as this card remains exiled, that creature has \"{T}: Copy the exiled card. You may cast the copy for its teach cost.\")"
  ]

def questingCosplayer : CardDef :=
  fromOracle [
    "Questing Cosplayer",
    "{1}{G}",
    "Creature — Human Bard",
    "1/1",
    "When Questing Cosplayer enters the battlefield, create a Questing Role token and attach it to target creature. (If you control another Role on it, put that one into the graveyard. Enchanted creature has all the abilities of Questing Beast.)"
  ]

def rainOfDaggers : CardDef :=
  fromOracle [
    "Rain of Daggers",
    "{4}{B}{B}",
    "Sorcery",
    "Destroy all creatures target opponent controls. You lose 2 life for each creature destroyed this way."
  ]

def relicOfProgenitus : CardDef :=
  fromOracle [
    "Relic of Progenitus",
    "{1}",
    "Artifact",
    "{T}: Target player exiles a card from their graveyard.",
    "{1}, Exile this artifact: Exile all graveyards. Draw a card."
  ]

def reset : CardDef :=
  fromOracle [
    "Reset",
    "{U}{U}",
    "Instant",
    "Cast this spell only during an opponent's turn after their upkeep step.",
    "Untap all lands you control."
  ]

def rinAndSeriInseparabler : CardDef :=
  fromOracle [
    "Rin and Seri, Inseparabler",
    "{R/G}{G/W}",
    "Legendary Creature — Dog Cat Scientist",
    "3/2",
    "All Cats you control are Dogs in addition to their other types.",
    "All Dogs you control are Cats in addition to their other types.",
    "Cats and Dogs you control have haste."
  ]

def rishadanPort : CardDef :=
  fromOracle [
    "Rishadan Port",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}: Tap target land."
  ]

def riteOfFlame : CardDef :=
  fromOracle [
    "Rite of Flame",
    "{R}",
    "Sorcery",
    "Add {R}{R}, then add {R} for each card named Rite of Flame in each graveyard."
  ]

def ruination : CardDef :=
  fromOracle [
    "Ruination",
    "{3}{R}",
    "Sorcery",
    "Destroy all nonbasic lands."
  ]

def ruleWithAnEvenHand : CardDef :=
  fromOracle [
    "Rule with an Even Hand",
    "Conspiracy",
    "(Start the game with this conspiracy face up in the command zone.)",
    "You can't attack with an odd number of creatures.",
    "Whenever you attack, double target creature's power until end of turn."
  ]

def runedTerror : CardDef :=
  fromOracle [
    "Runed Terror",
    "{6}",
    "Artifact Creature — Elemental Champion",
    "6/6",
    "Instead of taking turns as normal, players take their phases sequentially. (For example, you take your beginning phase as the active player, then the next player in turn order becomes the active player and takes their beginning phase. After each player had a beginning phase, do the same for first main, combat phase, second main, ending phase, and then beginning phase again. If this creature leaves the battlefield, the active player continues their turn as normal.)"
  ]

def ruskoClockmaker : CardDef :=
  fromOracle [
    "Rusko, Clockmaker",
    "{2}{U}{B}",
    "Legendary Creature — Human Artificer",
    "3/3",
    "When Rusko, Clockmaker enters the battlefield, conjure a card named Midnight Clock onto the battlefield.",
    "Whenever you cast a noncreature spell, put an hour counter on each permanent you control named Midnight Clock. Each opponent loses 1 life and you gain 1 life."
  ]

def sanguineBrushstroke : CardDef :=
  fromOracle [
    "Sanguine Brushstroke",
    "{1}{B}{B}",
    "Enchantment",
    "When Sanguine Brushstroke enters the battlefield, create a Blood token and conjure a card named Blood Artist onto the battlefield.",
    "Whenever you sacrifice a Blood token, each opponent loses 1 life and you gain 1 life."
  ]

def scalelordReckoner : CardDef :=
  fromOracle [
    "Scalelord Reckoner",
    "{3}{W}{W}",
    "Creature — Dragon",
    "4/4",
    "Flying",
    "Whenever a Dragon you control becomes the target of a spell or ability an opponent controls, destroy target nonland permanent that player controls."
  ]

def searchElemental : CardDef :=
  fromOracle [
    "Search Elemental",
    "{U}",
    "Creature — Elemental",
    "1/1",
    "Whenever you search your library, scry 1.",
    "Scryfall — Whenever you scry, put a +1/+1 counter on Search Elemental. It can't be blocked this turn."
  ]

def seedtime : CardDef :=
  fromOracle [
    "Seedtime",
    "{1}{G}",
    "Instant",
    "Cast this spell only during your turn.",
    "Take an extra turn after this one if an opponent cast a blue spell this turn."
  ]

def seekerOfSkybreak : CardDef :=
  fromOracle [
    "Seeker of Skybreak",
    "{1}{G}",
    "Creature — Elf",
    "2/1",
    "{T}: Untap target creature."
  ]

def serenity : CardDef :=
  fromOracle [
    "Serenity",
    "{1}{W}",
    "Enchantment",
    "At the beginning of your upkeep, destroy all artifacts and enchantments. They can't be regenerated."
  ]

def serraTheBenevolent : CardDef :=
  fromOracle [
    "Serra the Benevolent",
    "{2}{W}{W}",
    "Legendary Planeswalker — Serra",
    "+2: Creatures you control with flying get +1/+1 until end of turn.",
    "−3: Create a 4/4 white Angel creature token with flying and vigilance.",
    "−6: You get an emblem with \"If you control a creature, damage that would reduce your life total to less than 1 reduces it to 1 instead.\"",
    "Loyalty: 4"
  ]

def serumPowder : CardDef :=
  fromOracle [
    "Serum Powder",
    "{3}",
    "Artifact",
    "{T}: Add {C}.",
    "Any time you could mulligan and this card is in your hand, you may exile all the cards from your hand, then draw that many cards. (You can do this in addition to taking mulligans.)"
  ]

def sigardianEvangel : CardDef :=
  fromOracle [
    "Sigardian Evangel",
    "{1}{W}",
    "Creature — Human Cleric",
    "3/1",
    "When Sigardian Evangel enters the battlefield, conjure a card named Sigardian Evangel into your hand. Discard that card at the beginning of the next end step.",
    "When Sigardian Evangel enters the battlefield, tap target permanent you don't control."
  ]

def sliverOfHope : CardDef :=
  fromOracle [
    "Sliver of Hope",
    "{3}{W}",
    "Creature — Sliver",
    "3/3",
    "Slivers you control have hope. (Prevent all damage that would be dealt to attacking creatures with hope.)"
  ]

def slumberingWaterways : CardDef :=
  fromOracle [
    "Slumbering Waterways",
    "Land",
    "Slumbering Waterways enters the battlefield tapped.",
    "{T}: Add {G} or {U}.",
    "Flying, vigilance, trample"
  ]

def smokestack : CardDef :=
  fromOracle [
    "Smokestack",
    "{4}",
    "Artifact",
    "At the beginning of your upkeep, you may put a soot counter on this artifact.",
    "At the beginning of each player's upkeep, that player sacrifices a permanent of their choice for each soot counter on this artifact."
  ]

def snapJudgment : CardDef :=
  fromOracle [
    "Snap Judgment",
    "{4}{R}",
    "Instant",
    "The player who wins this game also wins the match. (A player may concede the game at any time. If the game ends while this spell is on the stack, it never resolves.)",
    "Cycling {1}"
  ]

def snowCoveredForest : CardDef :=
  fromOracle [
    "Snow-Covered Forest",
    "Basic Snow Land — Forest",
    "({T}: Add {G}.)"
  ]

def snowCoveredIsland : CardDef :=
  fromOracle [
    "Snow-Covered Island",
    "Basic Snow Land — Island",
    "({T}: Add {U}.)"
  ]

def snowCoveredMountain : CardDef :=
  fromOracle [
    "Snow-Covered Mountain",
    "Basic Snow Land — Mountain",
    "({T}: Add {R}.)"
  ]

def snowCoveredPlains : CardDef :=
  fromOracle [
    "Snow-Covered Plains",
    "Basic Snow Land — Plains",
    "({T}: Add {W}.)"
  ]

def snowCoveredSwamp : CardDef :=
  fromOracle [
    "Snow-Covered Swamp",
    "Basic Snow Land — Swamp",
    "({T}: Add {B}.)"
  ]

def snowCoveredWastes : CardDef :=
  fromOracle [
    "Snow-Covered Wastes",
    "Basic Snow Land",
    "{T}: Add {C}."
  ]

def soulOfTheros : CardDef :=
  fromOracle [
    "Soul of Theros",
    "{4}{W}{W}",
    "Creature — Avatar",
    "6/6",
    "Vigilance",
    "{4}{W}{W}: Creatures you control get +2/+2 and gain first strike and lifelink until end of turn.",
    "{4}{W}{W}, Exile this card from your graveyard: Creatures you control get +2/+2 and gain first strike and lifelink until end of turn."
  ]

def sphinxOfTheSteelWind : CardDef :=
  fromOracle [
    "Sphinx of the Steel Wind",
    "{5}{W}{U}{B}",
    "Artifact Creature — Sphinx",
    "6/6",
    "Flying, first strike, vigilance, lifelink, protection from red and from green"
  ]

def spikeWeaver : CardDef :=
  fromOracle [
    "Spike Weaver",
    "{2}{G}{G}",
    "Creature — Spike",
    "0/0",
    "This creature enters with three +1/+1 counters on it.",
    "{2}, Remove a +1/+1 counter from this creature: Put a +1/+1 counter on target creature.",
    "{1}, Remove a +1/+1 counter from this creature: Prevent all combat damage that would be dealt this turn."
  ]

def spiritOfTheLabyrinth : CardDef :=
  fromOracle [
    "Spirit of the Labyrinth",
    "{1}{W}",
    "Enchantment Creature — Spirit",
    "3/1",
    "Each player can't draw more than one card each turn."
  ]

def spuzzemStrategist : CardDef :=
  fromOracle [
    "Spuzzem Strategist",
    "{3}{G}",
    "Creature — Spuzzem Advisor",
    "4/4",
    "You make all choices for Spuzzems you control."
  ]

def startingTownNPC : CardDef :=
  fromOracle [
    "Starting Town NPC",
    "{2}{G}",
    "Creature — Human Peasant",
    "3/3",
    "Each creature card in your hand has a {1}{G} Adventure sorcery named Fetch Herbs with \"You gain 2 life.\" (You may cast it as the Adventure for {1}{G}. Then exile it, and you may cast the creature later from exile.)",
    "Each creature card you cast from exile enters the battlefield with an additional +1/+1 counter on it."
  ]

def staticOrb : CardDef :=
  fromOracle [
    "Static Orb",
    "{3}",
    "Artifact",
    "As long as this artifact is untapped, players can't untap more than two permanents during their untap steps."
  ]

def stifle : CardDef :=
  fromOracle [
    "Stifle",
    "{U}",
    "Instant",
    "Counter target activated or triggered ability. (Mana abilities can't be targeted.)"
  ]

def stoneDrake : CardDef :=
  fromOracle [
    "Stone Drake",
    "{3}{U}{B}",
    "Creature — Drake",
    "4/4",
    "Flying",
    "When Stone Drake enters the battlefield, choose one —",
    "• Distract — Tap target land. Draw a card.",
    "• Enthrall — Target player discards a card for each spell you've cast this turn."
  ]

def stonySilence : CardDef :=
  fromOracle [
    "Stony Silence",
    "{1}{W}",
    "Enchantment",
    "Activated abilities of artifacts can't be activated."
  ]

def streetWraith : CardDef :=
  fromOracle [
    "Street Wraith",
    "{3}{B}{B}",
    "Creature — Wraith",
    "3/4",
    "Swampwalk (This creature can't be blocked as long as defending player controls a Swamp.)",
    "Cycling—Pay 2 life. (Pay 2 life, Discard this card: Draw a card.)"
  ]

def subgoyf : CardDef :=
  fromOracle [
    "Subgoyf",
    "{1}{U}",
    "Artifact Creature — Lhurgoyf",
    "*/1+*",
    "Subgoyf's power and toughness are each equal to the number of different subtypes other than creature types among cards in all graveyards and its toughness is equal to that number plus 1. (Subtypes include but are absolutely not limited to: Plains, Equipment, Aura, Arcane, Jace, Curse, Urza's, Ulamog's, etc.)"
  ]

def summonersPact : CardDef :=
  fromOracle [
    "Summoner's Pact",
    "{0}",
    "Instant",
    "Color indicator: Green",
    "Search your library for a green creature card, reveal it, put it into your hand, then shuffle.",
    "At the beginning of your next upkeep, pay {2}{G}{G}. If you don't, you lose the game."
  ]

def swordOfTheMeek : CardDef :=
  fromOracle [
    "Sword of the Meek",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+2.",
    "Equip {2}",
    "Whenever a 1/1 creature you control enters, you may return this card from your graveyard to the battlefield, then attach it to that creature."
  ]

def taxTaker : CardDef :=
  fromOracle [
    "Tax Taker",
    "{W}",
    "Creature — Rat Advisor",
    "1/2",
    "Whenever an opponent pays a tax from a spell or permanent you control, create a number of Treasure tokens equal to the amount of mana they paid. (This happens each time a spell you control or an ability of a permanent you control causes an opponent to pay extra mana. Cards that can tax opponents include Mana Tithe, Esper Sentinel, and Ghostly Prison.)"
  ]

def teferiDruidOfArgoth : CardDef :=
  fromOracle [
    "Teferi, Druid of Argoth",
    "{2}{G}{G}{G}",
    "Legendary Creature — Human Druid",
    "3/4",
    "Flash",
    "Creature cards you own that aren't on the battlefield have flash.",
    "Each opponent can cast spells only any time they could cast a sorcery."
  ]

def teferiHeroOfDominaria : CardDef :=
  fromOracle [
    "Teferi, Hero of Dominaria",
    "{3}{W}{U}",
    "Legendary Planeswalker — Teferi",
    "+1: Draw a card. At the beginning of the next end step, untap up to two lands.",
    "−3: Put target nonland permanent into its owner's library third from the top.",
    "−8: You get an emblem with \"Whenever you draw a card, exile target permanent an opponent controls.\"",
    "Loyalty: 4"
  ]

def teferiTimeRaveler : CardDef :=
  fromOracle [
    "Teferi, Time Raveler",
    "{1}{W}{U}",
    "Legendary Planeswalker — Teferi",
    "Each opponent can cast spells only any time they could cast a sorcery.",
    "+1: Until your next turn, you may cast sorcery spells as though they had flash.",
    "−3: Return up to one target artifact, creature, or enchantment to its owner's hand. Draw a card.",
    "Loyalty: 4"
  ]

def temporaryTruce : CardDef :=
  fromOracle [
    "Temporary Truce",
    "{1}{W}",
    "Sorcery",
    "Each player may draw up to two cards. For each card less than two a player draws this way, that player gains 2 life."
  ]

def temurElevator : CardDef :=
  fromOracle [
    "Temur Elevator",
    "Land",
    "Ascend (If you control ten or more permanents, you get the city's blessing for the rest of the game.)",
    "{T}: Add {G}, {U}, or {R}. If you don't have the city's blessing, you lose 1 life."
  ]

def tenaciousPup : CardDef :=
  fromOracle [
    "Tenacious Pup",
    "{G}",
    "Creature — Wolf",
    "1/2",
    "When Tenacious Pup enters the battlefield, you gain 1 life. You get a one-time boon with \"When you cast a creature spell, that creature enters the battlefield with an additional +1/+1 counter, trample counter, and vigilance counter on it.\""
  ]

def tendrilsOfAgony : CardDef :=
  fromOracle [
    "Tendrils of Agony",
    "{2}{B}{B}",
    "Sorcery",
    "Target player loses 2 life and you gain 2 life.",
    "Storm (When you cast this spell, copy it for each spell cast before it this turn. You may choose new targets for the copies.)"
  ]

def terryPinTurboturtle : CardDef :=
  fromOracle [
    "Terry Pin, Turboturtle",
    "{2}{U}{R}",
    "Legendary Creature — Turtle Athlete",
    "4/3",
    "Flash",
    "Haste",
    "You may ignore the words \"Activate only as a sorcery\" while activating abilities."
  ]

def thassasOracle : CardDef :=
  fromOracle [
    "Thassa's Oracle",
    "{U}{U}",
    "Creature — Merfolk Wizard",
    "1/3",
    "When this creature enters, look at the top X cards of your library, where X is your devotion to blue. Put up to one of them on top of your library and the rest on the bottom of your library in a random order. If X is greater than or equal to the number of cards in your library, you win the game. (Each {U} in the mana costs of permanents you control counts toward your devotion to blue.)"
  ]

def theColossalDreadmaw : CardDef :=
  fromOracle [
    "The Colossal Dreadmaw",
    "{4}{G}{G}",
    "Legendary Creature — Dinosaur",
    "6/6",
    "Trample",
    "You may cast creature cards from your hand as though they were the card Colossal Dreadmaw. (They become Colossal Dreadmaws.)"
  ]

def theHeronMoon : CardDef :=
  fromOracle [
    "The Heron Moon",
    "Legendary Land",
    "{T}: Add {C}.",
    "{1}, {T}: Exile the bottom card of target opponent's library.",
    "Whenever one or more cards an opponent owns are put into exile, put a release counter on The Heron Moon. Then if it has thirteen or more release counters on it, sacrifice it and create a copy of Emrakul, the Promised End. Cast it without paying its mana cost."
  ]

def theManyDeedsOfBelzenlok : CardDef :=
  fromOracle [
    "The Many Deeds of Belzenlok",
    "{1}{B}",
    "Enchantment — Saga",
    "I — Exile up to one target Saga card from a graveyard. Copy its chapter I ability.",
    "II — Exile up to one target Saga card from a graveyard. Copy its chapter II ability.",
    "III — Exile up to one target Saga card from a graveyard. Copy its chapter III ability."
  ]

def theRack : CardDef :=
  fromOracle [
    "The Rack",
    "{1}",
    "Artifact",
    "As this artifact enters, choose an opponent.",
    "At the beginning of the chosen player's upkeep, this artifact deals X damage to that player, where X is 3 minus the number of cards in their hand."
  ]

def there : CardDef :=
  fromOracle [
    "There",
    "{U}",
    "Instant — Lesson",
    "Exile target creature you control, then return it to the battlefield under its owner's control.",
    "//SPLIT//",
    "They're",
    "{1}{U}",
    "Instant — Lesson",
    "Up to three target creatures can't be blocked this turn.",
    "//SPLIT//",
    "Their",
    "{2}{U}",
    "Instant — Lesson",
    "Target opponent gains control of target creature you control."
  ]

def thopterFoundry : CardDef :=
  fromOracle [
    "Thopter Foundry",
    "{W/B}{U}",
    "Artifact",
    "{1}, Sacrifice a nontoken artifact: Create a 1/1 blue Thopter artifact creature token with flying. You gain 1 life."
  ]

def thornbiteStaff : CardDef :=
  fromOracle [
    "Thornbite Staff",
    "{2}",
    "Kindred Artifact — Shaman Equipment",
    "Equipped creature has \"{2}, {T}: This creature deals 1 damage to any target\" and \"Whenever a creature dies, untap this creature.\"",
    "Whenever a Shaman creature enters, you may attach this Equipment to it.",
    "Equip {4}"
  ]

def tinderWall : CardDef :=
  fromOracle [
    "Tinder Wall",
    "{G}",
    "Creature — Plant Wall",
    "0/3",
    "Defender (This creature can't attack.)",
    "Sacrifice this creature: Add {R}{R}.",
    "{R}, Sacrifice this creature: It deals 2 damage to target creature it's blocking."
  ]

def tinker : CardDef :=
  fromOracle [
    "Tinker",
    "{2}{U}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice an artifact.",
    "Search your library for an artifact card, put that card onto the battlefield, then shuffle."
  ]

def tlDR : CardDef :=
  fromOracle [
    "TL;DR",
    "{B}{B}",
    "Instant",
    "Exile target creature if it has any abilities other than keywords. (Flying, protection, and partner are all keywords. See rule 702 for details. Landfall and scry aren't keywords; they're an ability word and a keyword action respectively. Yes, there's a difference.)"
  ]

def toddlersRage : CardDef :=
  fromOracle [
    "Toddler's Rage",
    "{1}{R}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "Enchanted creature gets +2/+1 and has tantrum. (It's like trample but for blocking.)"
  ]

def tooferKeeperOfTheFullGrip : CardDef :=
  fromOracle [
    "Toofer, Keeper of the Full Grip",
    "{1}{B}",
    "Legendary Creature — Human Gamer",
    "2/1",
    "Whenever a spell you control causes you to gain card advantage, each opponent loses 2 life. (You gain card advantage each time a spell you control resolves and you end up having more cards relative to your opponents than before that spell resolved. Divination, Annihilate, and Wrath of God can all be card advantage. And remember: tokens aren't cards)"
  ]

def toralfsDisciple : CardDef :=
  fromOracle [
    "Toralf's Disciple",
    "{2}{R}",
    "Creature — Human Warrior",
    "3/3",
    "Haste",
    "Whenever Toralf's Disciple attacks, conjure four cards named Lightning Bolt into your library, then shuffle."
  ]

def tormodsCrypt : CardDef :=
  fromOracle [
    "Tormod's Crypt",
    "{0}",
    "Artifact",
    "{T}, Sacrifice this artifact: Exile target player's graveyard."
  ]

def torporOrb : CardDef :=
  fromOracle [
    "Torpor Orb",
    "{2}",
    "Artifact",
    "Creatures entering don't cause abilities to trigger."
  ]

def towerOfTheMagistrate : CardDef :=
  fromOracle [
    "Tower of the Magistrate",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}: Target creature gains protection from artifacts until end of turn."
  ]

def transcendentMaster : CardDef :=
  fromOracle [
    "Transcendent Master",
    "{1}{W}{W}",
    "Creature — Human Cleric Avatar",
    "3/3",
    "Level up {1} ({1}: Put a level counter on this. Level up only as a sorcery.)",
    "LEVEL 6-11",
    "6/6",
    "Lifelink",
    "LEVEL 12+",
    "9/9",
    "Lifelink, indestructible"
  ]

def triumphOfFerocity : CardDef :=
  fromOracle [
    "Triumph of Ferocity",
    "{2}{G}",
    "Enchantment",
    "At the beginning of your upkeep, draw a card if you control the creature with the greatest power or tied for the greatest power."
  ]

def tsabosWeb : CardDef :=
  fromOracle [
    "Tsabo's Web",
    "{2}",
    "Artifact",
    "When this artifact enters, draw a card.",
    "Each land with an activated ability that isn't a mana ability doesn't untap during its controller's untap step."
  ]

def twoByFour : CardDef :=
  fromOracle [
    "Two by Four",
    "{1}{U}",
    "Instant",
    "Choose one or both —",
    "• Put a base power 4 counter on target creature.",
    "• Put a base toughness 4 counter on target creature."
  ]

def umbralMantle : CardDef :=
  fromOracle [
    "Umbral Mantle",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature has \"{3}, {Q}: This creature gets +2/+2 until end of turn.\" ({Q} is the untap symbol.)",
    "Equip {0}"
  ]

def underConstructionSkyscraper : CardDef :=
  fromOracle [
    "Under-Construction Skyscraper",
    "Land",
    "Level up {1} ({1}: Put a level counter on this. Level up only as a sorcery.)",
    "{T}: Add {C}.",
    "LEVEL 1-7",
    "{T}: Add {W}, {B}, {G}, or {C}.",
    "LEVEL 8+",
    "{T}: Add {W}, {B}, {G}, or {C}. Scry 1."
  ]

def unnaturalSelection : CardDef :=
  fromOracle [
    "Unnatural Selection",
    "{1}{U}",
    "Enchantment",
    "{1}: Choose a creature type other than Wall. Target creature becomes that type until end of turn."
  ]

def uroTitanOfNaturesWrath : CardDef :=
  fromOracle [
    "Uro, Titan of Nature's Wrath",
    "{1}{G}{U}",
    "Legendary Creature — Elder Giant",
    "6/6",
    "When Uro enters, sacrifice it unless it escaped.",
    "Whenever Uro enters or attacks, you gain 3 life and draw a card, then you may put a land card from your hand onto the battlefield.",
    "Escape—{G}{G}{U}{U}, Exile five other cards from your graveyard. (You may cast this card from your graveyard for its escape cost.)"
  ]

def urzasBauble : CardDef :=
  fromOracle [
    "Urza's Bauble",
    "{0}",
    "Artifact",
    "{T}, Sacrifice this artifact: Look at a card at random in target player's hand. You draw a card at the beginning of the next turn's upkeep."
  ]

def urzasSaga : CardDef :=
  fromOracle [
    "Urza's Saga",
    "Enchantment Land — Urza's Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — This Saga gains \"{T}: Add {C}.\"",
    "II — This Saga gains \"{2}, {T}: Create a 0/0 colorless Construct artifact creature token with 'This token gets +1/+1 for each artifact you control.'\"",
    "III — Search your library for an artifact card with mana cost {0} or {1}, put it onto the battlefield, then shuffle."
  ]

def valueTown : CardDef :=
  fromOracle [
    "Value Town",
    "Land — Town",
    "Value Town enters the battlefield tapped.",
    "{T}: Add {U} or {R}.",
    "//ADV//",
    "Take a Trip to . . .",
    "{4}{U}{R}",
    "Sorcery — Adventure",
    "Draw two cards. This spell deals 2 damage to each opponent. (Then exile this card. You may play the land later from exile.)"
  ]

def veteranExplorer : CardDef :=
  fromOracle [
    "Veteran Explorer",
    "{G}",
    "Creature — Human Soldier Scout",
    "1/1",
    "When this creature dies, each player may search their library for up to two basic land cards, put them onto the battlefield, then shuffle."
  ]

def vuzzleSpaceship : CardDef :=
  fromOracle [
    "Vuzzle Spaceship",
    "{4}{R}{R}",
    "Artifact Creature — Construct",
    "0/0",
    "Spaceship 6 (This creature enters with six +1/+1 counters. If it would be dealt damage, remove that many +1/+1 counters instead. Its abilities are active as long as it has at least that many +1/+1 counters.)",
    "Thrusters 6 → Flying",
    "Lasers 3 → Whenever Vuzzle Spaceship attacks, it deals 1 damage to any target."
  ]

def wasteland : CardDef :=
  fromOracle [
    "Wasteland",
    "Land",
    "{T}: Add {C}.",
    "{T}, Sacrifice this land: Destroy target nonbasic land."
  ]

def werewhat : CardDef :=
  fromOracle [
    "Werewhat",
    "{3}{G}",
    "Creature — Werewolf",
    "4/3",
    "Daybound",
    "As Werewhat enters the battlefield, you may exile a creature card from your graveyard or hand. If you do, that card becomes this creature's back face and that back face has nightbound. If you exiled a card from your hand this way, draw a card."
  ]

def whiteout : CardDef :=
  fromOracle [
    "Whiteout",
    "{1}{G}",
    "Instant",
    "All creatures lose flying until end of turn.",
    "Sacrifice a snow land: Return this card from your graveyard to your hand."
  ]

def whosThatPraetor : CardDef :=
  fromOracle [
    "Who's That Praetor?",
    "{6}",
    "Sorcery",
    "Choose one at random. Create a token that's a copy of the chosen card.",
    "• Elesh Norn, Mother of Machines",
    "• Jin-Gitaxias, Progress Tyrant",
    "• Sheoldred, the Apocalypse",
    "• Urabrask, Heretic Praetor",
    "• Vorinclex, Monstrous Raider",
    "• Ebon Praetor"
  ]

def wisedraftersWill : CardDef :=
  fromOracle [
    "Wisedrafter's Will",
    "{U}",
    "Enchantment",
    "Your opponents play with their hands revealed.",
    "{U}, Sacrifice Wisedrafter's Will: Draw a card.",
    "{U}{U}, Sacrifice Wisedrafter's Will: Counter target spell."
  ]

def wish : CardDef :=
  fromOracle [
    "Wish",
    "{2}{R}",
    "Sorcery",
    "You may play a card you own from outside the game this turn."
  ]

def wormholeWarp : CardDef :=
  fromOracle [
    "Wormhole Warp",
    "{2}{R}",
    "Instant",
    "Exile target creature an opponent controls. That player reveals cards from their sideboard at random until they reveal a nonland card. They may cast that card without paying its mana cost."
  ]

def worstFears : CardDef :=
  fromOracle [
    "Worst Fears",
    "{7}{B}",
    "Sorcery",
    "You control target player during that player's next turn. Exile Worst Fears. (You see all cards that player could see and make all decisions for them.)"
  ]

def wowzerTheAspirational : CardDef :=
  fromOracle [
    "Wowzer, the Aspirational",
    "{C}{W}{U}{B}{R}{G}{S}",
    "Legendary Snow Creature — Wurm",
    "10/10",
    "Whenever Wowzer, the Aspirational attacks, if you have an {E}, control a Blood, a Clue, a Food, a Map, a Powerstone, and a Treasure, are the monarch, and have the city's blessing and the initiative, you win the game."
  ]

def wrathOfLeknif : CardDef :=
  fromOracle [
    "Wrath of Leknif",
    "{1}{W}{W}{U}",
    "Sorcery",
    "Destroy all creatures. They can't be regenerated. Untap up to four lands you control."
  ]

def wrennAndOne : CardDef :=
  fromOracle [
    "Wrenn and One",
    "Land Planeswalker — Wrenn",
    "Color indicator: Green",
    "+1: Wrenn and One gains \"{T}: Add {G}\" until your next turn.",
    "−1: Create a 1/1 green Squirrel creature token.",
    "−4: You get an emblem with \"At the beginning of your precombat main phase, add {G} for each creature you control.\"",
    "Loyalty: 1"
  ]

def xantchaSleeperAgent : CardDef :=
  fromOracle [
    "Xantcha, Sleeper Agent",
    "{1}{B}{R}",
    "Legendary Creature — Phyrexian Minion",
    "5/5",
    "Xantcha enters under the control of an opponent of your choice.",
    "Xantcha attacks each combat if able and can't attack its owner or planeswalkers its owner controls.",
    "{3}: Xantcha's controller loses 2 life and you draw a card. Any player may activate this ability."
  ]

def yawgmothsDayPlanner : CardDef :=
  fromOracle [
    "Yawgmoth's Day Planner",
    "{3}{B}",
    "Artifact",
    "{T}, Pay 2 life: Add {B}{B}.",
    "You may cast spells from your graveyard. Only mana produced by abilities that caused you to lose life may be spent to cast spells this way. (Damage causes loss of life.)",
    "If a card would be put into your graveyard from anywhere, exile it instead."
  ]

def yorionSkyNomad : CardDef :=
  fromOracle [
    "Yorion, Sky Nomad",
    "{3}{W/U}{W/U}",
    "Legendary Creature — Bird Serpent",
    "4/5",
    "Companion — Your starting deck contains at least twenty cards more than the minimum deck size. (If this card is your chosen companion, you may put it into your hand from outside the game for {3} as a sorcery.)",
    "Flying",
    "When Yorion enters, exile any number of other nonland permanents you own and control. Return those cards to the battlefield at the beginning of the next end step."
  ]

def youCompleatMe : CardDef :=
  fromOracle [
    "You Compleat Me",
    "{1}{B}{B}",
    "Sorcery",
    "If your life total is greater than 10, it becomes 10. For the rest of the game, your maximum life total is 10. You get an emblem with \"Pay 2 life: Add one mana of any color\" and \"At the beginning of your upkeep, you draw a card and you lose 1 life.\""
  ]

def yourWishIsMyCommand : CardDef :=
  fromOracle [
    "Your Wish Is My Command",
    "{1}{U}",
    "Sorcery",
    "You may cast an instant or sorcery spell from your sideboard. If you cast a modal spell this way, you may choose an additional mode. (A modal spell lets you choose one or more modes from a bulleted list.)"
  ]

def zoneOfFlame : CardDef :=
  fromOracle [
    "Zone of Flame",
    "{4}{R}{R}{R}",
    "Enchantment — Aura",
    "Enchant zone (Battlefield, command, exile, and stack are shared zones. Each player has their own graveyard, hand, and library zones.)",
    "Whenever one or more cards enter or leave enchanted zone, Zone of Flame deals 1 damage to each opponent. (Tokens aren't cards.)"
  ]

/-- Every unique card in *Mystery Booster 2* (MB2). -/
@[irreducible, noinline] def mysteryBooster2Cards : Array CardDef := #[
  aGirlAndHerDogs,
  abbotOfTheSacredMeeple,
  abruptDecay,
  aetherVial,
  alberixTheTradePlanet,
  allStarKicker,
  anaxAndCymedeAndKynaiosAndTiro,
  ancientGrudge,
  ancientStirrings,
  arcaneLighthouse,
  arcaneSignet,
  arcanumThings,
  archonOfEmeria,
  arena,
  ashBarrens,
  avacynsCollarTheSymbolOfHerChurch,
  backToBasics,
  ballLightning,
  basaltMonolith,
  basiliskGate,
  baskingRootwalla,
  blackVise,
  blazingRootwalla,
  blurryVisionary,
  bojukaBog,
  bolassCitadel,
  bolshackDragon,
  boltfire,
  boulderJockey,
  brainFreeze,
  brainstorm,
  brigidWhosSeenSomeStuff,
  builtBear,
  cabalCoffers,
  cabalRitual,
  callFromTheGrave,
  cantQuiteRecall,
  captainSisay,
  catchOfTheDay,
  catharCommando,
  catharsCrusade,
  chainLightning,
  chainOfVapor,
  championOfTheHareish,
  chatzukMightyGuitarist,
  cheaFriendToMaybeTooMany,
  cityOfBrass,
  cleaverBlow,
  collectedCompany,
  collectorOuphe,
  colossalDreadmaw,
  cometStellarPup,
  commandTower,
  commonBlackRemoval,
  consider,
  contagion,
  containmentPriest,
  contamination,
  controlOfTheCourt,
  counterbalance,
  counterspell,
  crackdown,
  crashingFootfalls,
  creepyCrawler,
  cullingTheWeak,
  cunningWish,
  dackFayden,
  dairyCow,
  dakmorSorceress,
  darkRitual,
  darksteelCitadel,
  dayOfJudgment,
  daze,
  deadRingers,
  deafeningSilence,
  deathsShadow,
  deathriteShaman,
  defenderOfTheQueue,
  demonicConsultation,
  displacerKitten,
  dontWorryAboutIt,
  doomsday,
  dragonsApproach,
  dragonsRageChanneler,
  dryadArbor,
  duelistsConvocationInternational,
  dwarvenConfluencer,
  eaterOfTheDead,
  echoOfEons,
  elvishReclaimer,
  elvishSpiritGuide,
  energyFlux,
  engineeredExplosives,
  ensnaringBridge,
  environmentalSciences,
  equilibrium,
  erhnamDjinn,
  erraticPortal,
  essenceOfAjani,
  etherswornCanonist,
  expressiveIteration,
  faerieMacabre,
  faithlessLooting,
  fetchingGarden,
  finalFortune,
  flankingLicid,
  flavorDisaster,
  flickeringWard,
  fludgeGunkGuardian,
  flusterstorm,
  foil,
  forestBear,
  forsakenCrossroads,
  friarball,
  futureSight,
  gerrardWeatherlightHero,
  ghostQuarter,
  gitaxianProbe,
  giverOfRunes,
  gixYawgmothPraetor,
  gladeOfThePumpSpells,
  glimpseTheUnthinkable,
  gobland,
  goblinCharbelcher,
  goblinGuide,
  goblinKing,
  goblinLackey,
  goblinRecruiter,
  goblinSettler,
  grafdiggersCage,
  greaterGood,
  grindingStation,
  gush,
  halvingSeason,
  heartOfADuelist,
  hishOfTheSnakeCult,
  hogaakArisenNecropolis,
  hollowOne,
  hoodwink,
  hostageTaker,
  hullbreacher,
  huntingCheetah,
  hydroblast,
  iceFangCoatl,
  immersturmBattlefield,
  indicate,
  intangibleVibes,
  ionaShieldOfEmeria,
  isochronScepter,
  jaceBeleren,
  jeskaiBaller,
  jundEmOut,
  karnLegacyReforged,
  karnTheGreatCreator,
  katakiWarsWage,
  keeperOfTheCrown,
  kenrithTheReturnedKing,
  kerugaTheMacrosage,
  kingsAssassin,
  kitchenFinks,
  knightOfLostCauses,
  koboldsOfKherKeep,
  kozilekCompleated,
  krarkClanIronworks,
  laviniaAzoriusRenegade,
  lazotepArchway,
  leylineOfSanctity,
  leylineOfTheVoid,
  lichsDuelMastery,
  lifeningElemental,
  lifetap,
  lightningGreaves,
  lilianasOtherContract,
  limDulsVault,
  lotusPetal,
  lutriPauperOtter,
  luxiorIgnited,
  maddeningHex,
  madlands,
  maestrosTotallySafeHideout,
  magusOfTheChains,
  manaFlare,
  manaShort,
  manabond,
  mapToLorthossTemple,
  marchesasSurpriseParty,
  meanderedTowershell,
  meekstone,
  memnite,
  mentalMisstep,
  merchantScroll,
  microscope,
  mindTwist,
  mindbreakTrap,
  minscAndBooTimelessHeroes,
  mirrisGuile,
  mirriWeatherlightDuelist,
  mishrasBauble,
  mothersYamazaki,
  moxPoison,
  multaniYavimayasAvatar,
  muragandaEldrazi,
  mutilate,
  mysticSanctuary,
  mysticalDispute,
  nalathniDragon,
  narodTheBeigeFlower,
  narsetParterOfVeils,
  naturalOrder,
  naturalize2,
  naturesClaim,
  newMasterOfArms,
  nightOfTheFlyingMerfolk,
  noRegretsEgret,
  nobleOx,
  nomadsEnKor,
  norwoodPriestess,
  noxiousRevival,
  oKagachiVengefulKami,
  oathOfDruids,
  oddricLunarMarquis,
  omenpathToNaya,
  omnipresentImpostor,
  onceUponATime,
  oracleOfTheAlpha,
  orbOfOrigin,
  pactOfNegation,
  panglacialShinobi,
  paradoxicalOutcome,
  pathToExile,
  penumbraUmbra,
  phyrexianSeedling,
  pinchyMcStingbutt,
  pitilessPlunderer,
  plainWalker,
  planeswalkerificate,
  plantASapling,
  pokeyTheScallywagg,
  ponder,
  powerMatrix,
  pox,
  preordain,
  prismaticEnding,
  processingPlant,
  proteusStaff,
  pyroblast,
  pyromancy101,
  questingCosplayer,
  rainOfDaggers,
  ratColony,
  reflectingPool,
  relentlessAssault,
  relicOfProgenitus,
  reliquaryTower,
  reset,
  restInPeace,
  rinAndSeriInseparabler,
  rishadanPort,
  riteOfFlame,
  rotHulk,
  ruination,
  ruleWithAnEvenHand,
  runedTerror,
  ruskoClockmaker,
  sakuraTribeElder,
  sanguineBrushstroke,
  sarkhanFireblood,
  scalelordReckoner,
  searchElemental,
  seedtime,
  seekerOfSkybreak,
  sengirVampire,
  senseisDiviningTop,
  serenity,
  serraTheBenevolent,
  serumPowder,
  showAndTell,
  sigardianEvangel,
  simianSpiritGuide,
  skyclaveApparition,
  sliverOfHope,
  slumberingWaterways,
  smokestack,
  snapJudgment,
  snowCoveredForest,
  snowCoveredIsland,
  snowCoveredMountain,
  snowCoveredPlains,
  snowCoveredSwamp,
  snowCoveredWastes,
  snuffOut,
  solRing,
  soulOfTheros,
  spellPierce,
  sphinxOfTheSteelWind,
  spikeWeaver,
  spiritOfTheLabyrinth,
  spuzzemStrategist,
  squeeGoblinNabob,
  standstill,
  startingTownNPC,
  staticOrb,
  stifle,
  stitchersSupplier,
  stoneDrake,
  stonySilence,
  streetWraith,
  subgoyf,
  summonersPact,
  swordOfTheMeek,
  swordsToPlowshares,
  tarnishedCitadel,
  taxTaker,
  teferiDruidOfArgoth,
  teferiHeroOfDominaria,
  teferiTimeRaveler,
  temporalManipulation,
  temporaryTruce,
  temurElevator,
  tenaciousPup,
  tendrilsOfAgony,
  terryPinTurboturtle,
  thassasOracle,
  theColossalDreadmaw,
  theHeronMoon,
  theManyDeedsOfBelzenlok,
  theRack,
  there,
  thespiansStage,
  thopterFoundry,
  thornbiteStaff,
  thoughtVessel,
  throesOfChaos,
  tinderWall,
  tinker,
  titaniaProtectorOfArgoth,
  tlDR,
  toddlersRage,
  tooferKeeperOfTheFullGrip,
  toralfsDisciple,
  tormodsCrypt,
  torporOrb,
  towerOfTheMagistrate,
  transcendentMaster,
  treasureCruise,
  triumphOfFerocity,
  tsabosWeb,
  twoByFour,
  umbralMantle,
  underConstructionSkyscraper,
  underworldBreach,
  unholyHeat,
  unnaturalSelection,
  uroTitanOfNaturesWrath,
  urzasBauble,
  urzasSaga,
  urzaLordHighArtificer,
  valueTown,
  veilOfSummer,
  veteranExplorer,
  vuzzleSpaceship,
  walkingBallista,
  wasteland,
  werewhat,
  whiteout,
  whosThatPraetor,
  windsOfChange,
  wisedraftersWill,
  wish,
  wishclawTalisman,
  wormholeWarp,
  worstFears,
  wowzerTheAspirational,
  wrathOfLeknif,
  wrennAndOne,
  xantchaSleeperAgent,
  yawgmothsDayPlanner,
  yorionSkyNomad,
  youCompleatMe,
  yourWishIsMyCommand,
  zombieMaster,
  zoneOfFlame
]

end Mtg.Engine.Catalog
