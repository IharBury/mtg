import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.StarTrekCommander

/-!
# Mystery Booster Commander Edition catalog

Oracle characteristics for every card in Mystery Booster Commander Edition
(MBC). Each new card is defined by its official Gatherer printed text;
reprints already present in `RealityFractureCommander` or `StarTrekCommander`
are reused directly.

Source: Gatherer set `MBC` (https://gatherer.wizards.com/sets/MBC).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def arzakon : CardDef :=
  fromOracle [
    "Arzakon",
    "{W}{U}{B}{R}{G}",
    "Legendary Planeswalker — Arzakon",
    "+2: Arzakon deals 3 damage to any other target.",
    "−3: Create a Black Lotus token. (It's a {0} artifact with \"{T}, Sacrifice this token: Add three mana of any one color.\")",
    "−7: Each player shuffles their hand and graveyard into their library, then draws seven cards.",
    "Arzakon can be your commander.",
    "Loyalty: 4"
  ]

def ashayasEnduringBond : CardDef :=
  fromOracle [
    "Ashaya's Enduring Bond",
    "{1}{R}{G}",
    "Legendary Sorcery",
    "(You may cast a legendary sorcery only if you control a legendary creature or planeswalker.)",
    "Discover X, where X is the amount of mana spent to cast this spell. (Exile cards from the top of your library until you exile a nonland card with that mana value or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)",
    "Ashaya's Enduring Bond can be your commander."
  ]

def autumnWillowHarmony : CardDef :=
  fromOracle [
    "Autumn Willow, Harmony",
    "{3}{G}{G}",
    "Legendary Creature — Avatar",
    "3/3",
    "Hexproof",
    "When Autumn Willow enters, create a 1/1 green Forest Dryad land creature token. (It's affected by summoning sickness.)",
    "Whenever you tap a land creature for mana, add an additional {G}."
  ]

def balefangTheUnslayable : CardDef :=
  fromOracle [
    "Balefang the Unslayable",
    "{3}{R}{R}",
    "Legendary Creature — Demon Dragon",
    "5/5",
    "Flying, trample, protection from Angels and from Archons",
    "Players can't gain life.",
    "When Balefang enters, target opponent creates a tapped Baneslayer Angel token. The token is goaded for the rest of the game. (It's a {3}{W}{W} 5/5 Angel creature with flying, first strike, lifelink, and protection from Demons and from Dragons.)"
  ]

def blorTheImpervious : CardDef :=
  fromOracle [
    "Blor the Impervious",
    "{3}{G}{G}",
    "Legendary Creature — Frog Warrior",
    "3/3",
    "Trample, hexproof, indestructible"
  ]

def bossUramonShadowsReach : CardDef :=
  fromOracle [
    "Boss Uramon, Shadow's Reach",
    "{3}{B}",
    "Legendary Creature — Human Rogue",
    "2/2",
    "Shadow (This creature can block or be blocked by only creatures with shadow.)",
    "Attacking Ninjas and Rogues you control have deathtouch.",
    "Whenever one or more Ninjas and/or Rogues you control deal combat damage to a player, create a 1/1 black Rat Rogue creature token."
  ]

def chaosWarp : CardDef :=
  fromOracle [
    "Chaos Warp",
    "{2}{R}",
    "Instant",
    "The owner of target permanent shuffles it into their library, then reveals the top card of their library. If it's a permanent card, they put it onto the battlefield."
  ]

def chiefMagistrateOfMercadia : CardDef :=
  fromOracle [
    "Chief Magistrate of Mercadia",
    "{4}{R}{W}",
    "Legendary Creature — Human Noble",
    "3/3",
    "When Chief Magistrate of Mercadia enters, you become the monarch.",
    "At the beginning of your upkeep, create a 2/1 red Goblin creature token with haste. Then if you're the monarch, for each creature token you control, create a token that's a copy of it."
  ]

def chiraAllIn : CardDef :=
  fromOracle [
    "Chira, All In",
    "{3}{R}",
    "Legendary Creature — Human Rogue",
    "3/3",
    "Whenever you discard one or more cards at random, select one or more targets at random, choose one or more modes at random, flip one or more coins, or roll one or more dice, put a +1/+1 counter on Chira and create a tapped Treasure token."
  ]

def davvolEvincarOfRath : CardDef :=
  fromOracle [
    "Davvol, Evincar of Rath",
    "{2}{B}{G}",
    "Legendary Creature — Phyrexian Noble",
    "2/2",
    "Whenever another creature you control enters, you lose 1 life and add {B}."
  ]

def dragonsSmile : CardDef :=
  fromOracle [
    "Dragon's Smile",
    "{5}{R}{R}",
    "Legendary Artifact — Vehicle",
    "4/5",
    "Flying",
    "Once during each of your turns, you may pay {0} rather than pay the mana cost for a spell you cast from exile.",
    "Whenever Dragon's Smile deals combat damage to a player, that player exiles that many cards from the top of their library. You may play those cards this turn.",
    "Crew 3"
  ]

def dustToDust : CardDef :=
  fromOracle [
    "Dust to Dust",
    "{1}{W}{W}",
    "Sorcery",
    "Exile two target artifacts."
  ]

def dyfedTheGuidingHand : CardDef :=
  fromOracle [
    "Dyfed, the Guiding Hand",
    "{3}{U}{U}",
    "Legendary Planeswalker — Dyfed",
    "+1: Create two tapped Powerstone tokens. (They're artifacts with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")",
    "−X: Untap X target artifacts.",
    "−6: Search your library for an artifact card, put it onto the battlefield, then shuffle.",
    "Dyfed, the Guiding Hand can be your commander.",
    "Loyalty: 4"
  ]

def ekthiContaminatorPriest : CardDef :=
  fromOracle [
    "Ekthi, Contaminator Priest",
    "{3}{W}",
    "Legendary Creature — Phyrexian Cleric",
    "3/3",
    "Other Phyrexians you control get +1/+1.",
    "Each Equipment you control has living weapon. (Whenever an Equipment you control enters, create a 0/0 black Phyrexian Germ creature token, then attach that Equipment to it.)"
  ]

def eldaConjurerOfSpectacle : CardDef :=
  fromOracle [
    "Elda, Conjurer of Spectacle",
    "{2}{G}{W}",
    "Legendary Creature — Human Wizard",
    "2/2",
    "The first nonlegendary creature spell you cast each turn has demonstrate. (When you cast that spell, you may copy it. If you do, choose an opponent to also copy it. Each copy becomes a token.)"
  ]

def ferozUlgrothasWarden : CardDef :=
  fromOracle [
    "Feroz, Ulgrotha's Warden",
    "{3}{G}{W}{U}",
    "Legendary Planeswalker — Feroz",
    "+2: Create two 1/1 blue Bird creature tokens with flying.",
    "0: Draw a card. You may put a permanent card with mana value 4 or less from your hand onto the battlefield.",
    "−7: Create a Feroz's Ban token. (It's a {6} artifact with \"Creature spells cost {2} more to cast.\")",
    "Feroz, Ulgrotha's Warden can be your commander.",
    "Loyalty: 5"
  ]

def flitwingLyevDetective : CardDef :=
  fromOracle [
    "Flitwing, Lyev Detective",
    "{2}{U}",
    "Legendary Creature — Faerie Detective",
    "1/1",
    "Flying",
    "If you would create one or more tokens, you may create that many Clue tokens instead. (They're artifacts with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def glavaFiveAdventsMage : CardDef :=
  fromOracle [
    "Glava, Five-Advents Mage",
    "{5}{G}{G}",
    "Legendary Creature — Human Wizard",
    "5/5",
    "Whenever you cast a permanent spell with {X} in its mana cost or activate an ability with {X} in its activation cost that isn't a mana ability, you may have the value of X become 5. Do this only once each turn."
  ]

def grakkThePacifist : CardDef :=
  fromOracle [
    "Grakk the Pacifist",
    "{1}{W}",
    "Legendary Creature — Orc",
    "4/3",
    "Grakk can't attack or block.",
    "Whenever you cast an Aura spell that targets a creature an opponent controls, draw a card. This ability triggers only once each turn."
  ]

def grandmotherGoby : CardDef :=
  fromOracle [
    "Grandmother Goby",
    "{2}{U}{U}",
    "Legendary Creature — Merfolk Wizard",
    "2/2",
    "Whenever you cast a noncreature spell, counter that spell. Create a number of 1/1 blue Merfolk creature tokens equal to the amount of mana spent to cast that spell."
  ]

def greensleeves : CardDef :=
  fromOracle [
    "Greensleeves",
    "{4}{G}{G}",
    "Legendary Planeswalker — Greensleeves",
    "+2: Create a Giant Badger token. (It's a {1}{G}{G} 2/2 Badger creature with \"Whenever this token blocks, it gets +2/+2 until end of turn.\")",
    "−3: Mill three cards. Put all permanent cards from among them into your hand.",
    "−8: Until end of turn, creatures you control have base power and toughness 8/8 and gain trample.",
    "Greensleeves can be your commander.",
    "Loyalty: 5"
  ]

def grizzlegomHurloonHero : CardDef :=
  fromOracle [
    "Grizzlegom, Hurloon Hero",
    "{5}{R}{G}",
    "Legendary Creature — Minotaur Warrior",
    "4/4",
    "Rulebreaker — A deck with this commander can have any land cards.",
    "Whenever Grizzlegom attacks, create a 1/1 white Soldier creature token for each Plains you control. Draw a card for each Island you control. Each opponent loses 1 life for each Swamp you control. Put a +1/+1 counter on Grizzlegom for each Mountain you control. You gain 1 life for each Forest you control."
  ]

def gusthaEbbasdotter : CardDef :=
  fromOracle [
    "Gustha Ebbasdotter",
    "{3}{U}{U}",
    "Legendary Creature — Human Wizard",
    "3/3",
    "Protection from red",
    "Whenever you cast your first spell during each opponent's turn, draw three cards, then put two cards from your hand on top of your library in any order."
  ]

def homerTheHermit : CardDef :=
  fromOracle [
    "Homer, the Hermit",
    "{B}{G}{U}",
    "Legendary Creature — Crab Druid",
    "0/9",
    "Landfall — Whenever a land you control enters, any number of target players each mill X cards, where X is twice the number of Crabs, Lobsters, Nautiluses, Starfish, and/or Trilobites you control."
  ]

def istvanButcherOfEln : CardDef :=
  fromOracle [
    "Istvan, Butcher of Eln",
    "{1}{B}{B}{B}",
    "Legendary Creature — Human",
    "1/3",
    "Istvan attacks each combat if able.",
    "Prevent all damage that would be dealt to Istvan by creatures.",
    "Whenever a creature an opponent controls dies, put two +1/+1 counters on Istvan."
  ]

def itazuraLingeringWick : CardDef :=
  fromOracle [
    "Itazura, Lingering Wick",
    "{2}{U}{R}",
    "Legendary Creature — Spirit",
    "1/5",
    "At the beginning of your upkeep, exile the top three cards of your library. Each opponent secretly chooses a number 0 or greater. Then those numbers are revealed. Choose an opponent with the highest number. Itazura deals that much damage to them, then they may cast a spell from among those cards without paying its mana cost. You put a card from among them that wasn't cast this way into your hand."
  ]

def jabsMistressOfMockery : CardDef :=
  fromOracle [
    "Jabs, Mistress of Mockery",
    "{2}{R}",
    "Legendary Creature — Human Rogue",
    "2/3",
    "If a triggered ability of a permanent you control but don't own triggers, that ability triggers an additional time."
  ]

def jandorFortunedTraveler : CardDef :=
  fromOracle [
    "Jandor, Fortuned Traveler",
    "{1}{R}{G}{W}",
    "Legendary Creature — Human Citizen",
    "2/4",
    "Each Beast, Camel, Horse, Elephant, and Wolf creature you control is a Mount in addition to its other types and has saddle 2. (Tap any number of other creatures you control with total power 2 or more: That Mount becomes saddled until end of turn. Saddle only as a sorcery.)",
    "Whenever a saddled creature you control attacks, it gets +2/+2 until end of turn. Draw a card. Create a Food token."
  ]

def jeweledAmulet : CardDef :=
  fromOracle [
    "Jeweled Amulet",
    "{0}",
    "Artifact",
    "{1}, {T}: Put a charge counter on this artifact. Note the type of mana spent to pay this activation cost. Activate only if there are no charge counters on this artifact.",
    "{T}, Remove a charge counter from this artifact: Add one mana of this artifact's last noted type."
  ]

def jovenAndChandler : CardDef :=
  fromOracle [
    "Joven and Chandler",
    "{2}{R}{R}{R}",
    "Legendary Creature — Human Rogue",
    "3/3",
    "Whenever an artifact is put into a graveyard from the battlefield, put a number of +1/+1 counters equal to that artifact's mana value on Joven and Chandler.",
    "{R}{R}{R}, {T}: Gain control of target artifact until end of turn. Untap it. It gains haste until end of turn."
  ]

def kurokiThiefOfTalents : CardDef :=
  fromOracle [
    "Kuroki, Thief of Talents",
    "{4}{B}",
    "Legendary Creature — Spirit",
    "4/4",
    "Menace",
    "At the beginning of your end step, target opponent may draw four cards. If they do, look at that player's hand and you may cast a spell from their hand without paying its mana cost. If they don't, put two +1/+1 counters on Kuroki."
  ]

def lynaVeilOfVengeance : CardDef :=
  fromOracle [
    "Lyna, Veil of Vengeance",
    "{W}{U}{B}",
    "Legendary Creature — Soltari Cleric",
    "2/3",
    "Shadow (This creature can block or be blocked by only creatures with shadow.)",
    "Whenever a creature you control with shadow deals combat damage to a player, draw a card.",
    "{3}: Put a shadow counter on another target creature. Activate only as a sorcery."
  ]

def massimoTheMagician : CardDef :=
  fromOracle [
    "Massimo, the Magician",
    "{U}{R}{W}",
    "Legendary Creature — Cat Wizard",
    "3/2",
    "Whenever Massimo or another creature you control enters, exile up to one target instant or sorcery card with mana value 1 from your graveyard. If a card is exiled this way, that creature gains \"Whenever this creature deals combat damage to a player, copy the exiled card. You may cast the copy without paying its mana cost.\""
  ]

def matocLavamancer : CardDef :=
  fromOracle [
    "Matoc, Lavamancer",
    "{3}{R}",
    "Legendary Creature — Human Barbarian Wizard",
    "2/3",
    "Whenever a source you control deals damage, if at least one permanent or player was dealt exactly 2 of that damage, exile the top card of your library. You may play it until the end of your next turn.",
    "{R}, {T}, Exile two cards from your graveyard: Matoc deals 2 damage to any other target."
  ]

def maularTheNextEvolution : CardDef :=
  fromOracle [
    "Maular, the Next Evolution",
    "{5}{G}{G}",
    "Legendary Creature — Dinosaur Mutant",
    "10/10",
    "Rulebreaker — A deck with this commander can have creature cards with mana value 7 or greater of any color identity and any basic land cards.",
    "Whenever a creature you control with mana value 7 or greater attacks, double its power and toughness until end of turn."
  ]

def meatsqueakHoardLord : CardDef :=
  fromOracle [
    "Meatsqueak, Hoard Lord",
    "{2}{G}",
    "Legendary Creature — Squirrel",
    "2/3",
    "Whenever another creature dies, create a Food token. This ability triggers only once each turn. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "For every seven Foods you control, Squirrels you control get +3/+3."
  ]

def missHighwater : CardDef :=
  fromOracle [
    "Miss Highwater",
    "{2}{B}{B}",
    "Legendary Creature — Demon Advisor",
    "5/3",
    "Menace",
    "Whenever Miss Highwater deals combat damage to a player who doesn't have a contract counter, they may discard their hand. If they do, they draw seven cards and get a contract counter. For as long as they have a contract counter, when they lose the game, for each artifact and creature they controlled, create a token that's a copy of it."
  ]

def nephilimEpochal : CardDef :=
  fromOracle [
    "Nephilim Epochal",
    "{U/R}{R/G}{G/W}{W/B}",
    "Legendary Creature — Elder Nephilim",
    "4/4",
    "When Nephilim Epochal enters, search your library for a Nephilim card, reveal it, put it into your hand, then shuffle.",
    "Nephilim you control get +1/+1 for each other Nephilim you control and can't be blocked by monocolored creatures."
  ]

def niveaBelovedBattlemage : CardDef :=
  fromOracle [
    "Nivea, Beloved Battlemage",
    "{2}{W}",
    "Legendary Creature — Human Wizard Warrior",
    "3/1",
    "Whenever a creature you control becomes blocked, you may untap it and remove it from combat.",
    "{5}{W}{W}{W}, Sacrifice Nivea: Create an Akroma, Angel of Wrath token. (She's a {5}{W}{W}{W} legendary 6/6 Angel creature with flying, first strike, vigilance, trample, haste, and protection from black and from red.)"
  ]

def olagAndMiauNewFriends : CardDef :=
  fromOracle [
    "Olag and Miau, New Friends",
    "{W}{B}{G}",
    "Legendary Creature — Zombie Cat",
    "3/3",
    "Whenever another Zombie you control enters, put a +1/+1 counter on target Cat you control.",
    "Whenever another Cat you control enters, put a +1/+1 counter on target Zombie you control.",
    "At the beginning of your end step, each opponent loses life equal to the number of tapped Cats and/or Zombies you control."
  ]

def olindaTheOblivious : CardDef :=
  fromOracle [
    "Olinda the Oblivious",
    "{3}{B}",
    "Legendary Creature — Skunk Rogue",
    "3/3",
    "Whenever Olinda enters or attacks, for each opponent, put an odor counter on up to one target creature that player controls without an odor counter on it. Each of those creatures has \"At the beginning of your upkeep, you lose 2 life\" for as long as it has an odor counter on it. (They continue to smell after Olinda has left the battlefield.)"
  ]

def rikalaHomaridKing : CardDef :=
  fromOracle [
    "Rikala, Homarid King",
    "{1}{G}{U}",
    "Legendary Creature — Lobster Noble",
    "0/4",
    "At the beginning of your upkeep, put a tide counter on Rikala. Then if there are four or more tide counters on Rikala, remove them.",
    "Creatures you control get +1/+0 for each tide counter on Rikala.",
    "Whenever you tap an Island for mana, if there are three or more tide counters on Rikala, add an additional {U}."
  ]

def sahirVisitorInDarkness : CardDef :=
  fromOracle [
    "Sahir, Visitor in Darkness",
    "{1}{B}{B}",
    "Legendary Creature — Human Wizard",
    "3/3",
    "Eminence — At the beginning of your upkeep, Sahir deals 1 damage to you. This ability triggers only if Sahir is in the command zone or on the battlefield.",
    "Whenever a source you control deals exactly 1 damage to you and whenever a spell or ability you control causes you to lose exactly 1 life, put a +1/+1 counter on Sahir. If this is the second time this ability has resolved this turn, draw a card."
  ]

def sashAndWaistcoatUnmen : CardDef :=
  fromOracle [
    "Sash and Waistcoat, Unmen",
    "{1}{U}",
    "Legendary Creature — Insect Rogue",
    "2/2",
    "Whenever a face-down creature attacks one of your opponents, it can't be blocked this combat.",
    "{3}: Manifest the top card of your library. Any player may activate this ability but only as a sorcery. (To manifest a card, put it onto the battlefield face down as a 2/2 creature. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def seleniaTheCursedHeart : CardDef :=
  fromOracle [
    "Selenia, the Cursed Heart",
    "{4}{W}{B}",
    "Legendary Creature — Angel Warrior",
    "2/5",
    "Flying, lifelink",
    "If you would gain life, you gain twice that much life instead.",
    "When Selenia dies, create a legendary black Aura Curse enchantment token named Selenia's Curse attached to target opponent. The token has enchant player and \"If enchanted player would lose life, they lose twice that much life instead.\""
  ]

def selumaLightOfAysen : CardDef :=
  fromOracle [
    "Seluma, Light of Aysen",
    "{4}{W}",
    "Legendary Creature — Angel Warrior",
    "4/4",
    "Rulebreaker — A deck with this commander can have Angel cards of any color identity and any basic land cards.",
    "Flying",
    "Whenever Seluma deals combat damage to a player, return target Angel creature card from your graveyard to the battlefield."
  ]

def sifaGrent : CardDef :=
  fromOracle [
    "Sifa Grent",
    "{3}{B}{R}",
    "Legendary Planeswalker — Sifa",
    "Whenever a creature dies, target opponent loses 1 life and you gain 1 life.",
    "+1: Goad up to two target creatures.",
    "−6: Each opponent exiles the top two cards of their library. Until end of turn, you may play those cards without paying their mana costs.",
    "Sifa Grent can be your commander.",
    "Loyalty: 4"
  ]

def theEverforger : CardDef :=
  fromOracle [
    "The Everforger",
    "{6}",
    "Legendary Artifact Creature — Construct",
    "4/5",
    "Rulebreaker — A deck with this commander can have artifact creature and Equipment cards of any color identity and any basic land cards.",
    "Whenever you cast an artifact creature or Equipment spell, you may copy that spell. Do this only once each turn. (The copy becomes a token.)"
  ]

def theMadcapJester : CardDef :=
  fromOracle [
    "The Madcap Jester",
    "{1}{U}{B}{R}",
    "Legendary Creature — Clown Wizard",
    "3/2",
    "Whenever The Madcap Jester attacks, each opponent exiles the top card of their library.",
    "Whenever a spell or ability you control causes one or more cards to be exiled from an opponent's library, you may play those cards until the end of your next turn. Mana of any type can be spent to cast spells this way."
  ]

def theMuckslingerGang : CardDef :=
  fromOracle [
    "The Muckslinger Gang",
    "{1}{B}{R}{G}",
    "Legendary Creature — Goblin Lizard Beast",
    "3/3",
    "Each other creature you control gets +3/+3 as long as it's not attacking or blocking.",
    "Creature spells you control and creature cards you own in any zone other than the battlefield or the stack get +3/+3."
  ]

def theUnluckiestPlaneswalker : CardDef :=
  fromOracle [
    "The Unluckiest Planeswalker",
    "{2}{R}",
    "Legendary Planeswalker",
    "Rulebreaker — A deck with this commander can have Aura cards of any color identity and any basic land cards.",
    "+1: Add one mana of any color. When you spend this mana to cast an Aura spell this turn, create a 1/1 red Gremlin creature token.",
    "−3: Discard your hand, then draw cards equal to twice the number of Auras you control. For each Aura attached to you, attach it to an opponent of your choice.",
    "The Unluckiest Planeswalker can be your commander.",
    "Loyalty: 4"
  ]

def theWeaverKing : CardDef :=
  fromOracle [
    "The Weaver King",
    "{4}{U}{B}",
    "Legendary Creature — Horror Wizard",
    "3/6",
    "Shadow (This creature can block or be blocked by only creatures with shadow.)",
    "Whenever The Weaver King deals combat damage to a player, they mill that many cards. Then for each opponent, put a creature card from that player's graveyard that was put there from their library this turn onto the battlefield under your control."
  ]

def thomilTheDestroyer : CardDef :=
  fromOracle [
    "Thomil, the Destroyer",
    "{3}{B}{B}",
    "Legendary Planeswalker — Thomil",
    "+2: Create a 2/2 black Zombie creature token.",
    "0: You may sacrifice a creature. If you do, add {B}{B}{B}.",
    "−5: Create a Lord of the Pit token. (It's a {4}{B}{B}{B} 7/7 Demon creature with flying, trample, and \"At the beginning of your upkeep, sacrifice another creature. If you can't, this token deals 7 damage to you.\")",
    "Thomil, the Destroyer can be your commander.",
    "Loyalty: 4"
  ]

def tolabowLochRascal : CardDef :=
  fromOracle [
    "Tolabow, Loch Rascal",
    "{2}{U}{U}",
    "Legendary Creature — Otter",
    "3/2",
    "Rulebreaker — If Tolabow, Loch Rascal is your commander, the color identity of instant and sorcery cards in your deck can include one color of your choice not in your commander's color identity, and your deck can have any basic land cards.",
    "Whenever you cast an instant or sorcery spell, create a 1/1 blue and red Otter creature token with prowess. (Whenever you cast a noncreature spell, it gets +1/+1 until end of turn.)"
  ]

def tresserhornsLordReturned : CardDef :=
  fromOracle [
    "Tresserhorn's Lord, Returned",
    "{2}{U}{B}{R}",
    "Legendary Creature — Zombie Noble",
    "10/4",
    "Trample, indestructible",
    "When Tresserhorn's Lord enters, sacrifice him unless you sacrifice three creatures, pay 3 life, and have target opponent draw three cards.",
    "Whenever you sacrifice a creature, draw a card."
  ]

def tsaganRaiderWarlord : CardDef :=
  fromOracle [
    "Tsagan, Raider Warlord",
    "{R}{W}{B}",
    "Legendary Creature — Dinosaur Berserker",
    "1/4",
    "Double strike",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "Whenever Tsagan attacks, creatures you control get +1/+0 until end of turn for each creature you control with first strike or double strike.",
    "Max speed — Tsagan has deathtouch and other creatures you control have first strike."
  ]

def uugguuTheOmniplasm : CardDef :=
  fromOracle [
    "Uugguu, the Omniplasm",
    "{B}{G}{U}",
    "Legendary Creature — Ooze",
    "2/2",
    "Whenever another nontoken Ooze creature you control dies, create two tokens that are copies of that creature, except they're 2/2 and they aren't legendary."
  ]

def valkoIndorian : CardDef :=
  fromOracle [
    "Valko Indorian",
    "{3}{B}",
    "Legendary Creature — Human Wizard",
    "2/4",
    "Rulebreaker — A deck with this commander can have Phyrexian cards of any color identity and any basic land cards.",
    "Phyrexian creatures you control have menace and lifelink."
  ]

def venserVisionaryTraveler : CardDef :=
  fromOracle [
    "Venser, Visionary Traveler",
    "{3}{W}{U}",
    "Legendary Planeswalker — Venser",
    "Each nontoken creature you control that wasn't cast from your hand enters with two additional +1/+1 counters on it.",
    "+1: Exile up to one other target permanent you control. At the beginning of the next end step, return that card to the battlefield under its owner's control.",
    "−2: For each opponent, return up to one target nonland permanent that player controls to its owner's hand.",
    "Venser, Visionary Traveler can be your commander.",
    "Loyalty: 4"
  ]

def whtzTheBibliophile : CardDef :=
  fromOracle [
    "Whtz, the Bibliophile",
    "{1}{W}{U}",
    "Legendary Creature — Homunculus",
    "1/3",
    "Rulebreaker — A deck with this commander has no maximum deck size.",
    "{3}, {T}: You draw a card and gain 1 life. This ability costs {3} less to activate if you had 200 or more cards in your starting deck."
  ]

def worzelTheProtector : CardDef :=
  fromOracle [
    "Worzel, the Protector",
    "{1}{W}{W}{W}",
    "Legendary Planeswalker — Worzel",
    "0: Create a 1/1 white Cat creature token with \"{T}: Put a loyalty counter on each planeswalker you control.\"",
    "−1: Look at the top six cards of your library. You may reveal a planeswalker or basic Plains card from among them and put it into your hand. Put the rest on the bottom of your library in a random order.",
    "−8: Create ten Scryb Sprites tokens. (They're {G} 1/1 Faerie creatures with flying.)",
    "Worzel, the Protector can be your commander.",
    "Loyalty: 4"
  ]

def yumeChroniclerOfValor : CardDef :=
  fromOracle [
    "Yume, Chronicler of Valor",
    "{1}{W}",
    "Legendary Creature — Human Druid",
    "1/2",
    "The first spell you cast during each of your turns has assist. When you cast that spell, if another player spent mana to cast it, you and that player each draw a card. (As you cast a spell with assist, you may choose another player. They may pay some or all of the generic mana in the spell's cost.)"
  ]

def zagorkaMotherOfSanctum : CardDef :=
  fromOracle [
    "Zagorka, Mother of Sanctum",
    "{1}{G}{U}{R}",
    "Legendary Creature — Human Peasant",
    "4/2",
    "Vigilance, trample",
    "At the beginning of your end step, each player may create a tapped land token named Sanctum with \"{T}: Add one mana of any color.\" Each opponent who does can't attack you during their next turn."
  ]

/-- Every Mystery Booster Commander Edition (MBC) card in the catalog. -/
@[irreducible, noinline] def mysteryBoosterCommanderCards : Array CardDef :=
  #[
    arzakon,
    ashayasEnduringBond,
    autumnWillowHarmony,
    balefangTheUnslayable,
    blorTheImpervious,
    bossUramonShadowsReach,
    chaosWarp,
    chiefMagistrateOfMercadia,
    chiraAllIn,
    chromaticLantern,
    davvolEvincarOfRath,
    dragonsSmile,
    dustToDust,
    dyfedTheGuidingHand,
    ekthiContaminatorPriest,
    eldaConjurerOfSpectacle,
    exoticOrchard,
    fellwarStone,
    ferozUlgrothasWarden,
    flitwingLyevDetective,
    glavaFiveAdventsMage,
    grakkThePacifist,
    grandmotherGoby,
    greensleeves,
    grizzlegomHurloonHero,
    gusthaEbbasdotter,
    homerTheHermit,
    istvanButcherOfEln,
    itazuraLingeringWick,
    jabsMistressOfMockery,
    jandorFortunedTraveler,
    jeweledAmulet,
    jovenAndChandler,
    kurokiThiefOfTalents,
    lynaVeilOfVengeance,
    massimoTheMagician,
    matocLavamancer,
    maularTheNextEvolution,
    meatsqueakHoardLord,
    mindStone,
    missHighwater,
    nephilimEpochal,
    niveaBelovedBattlemage,
    olagAndMiauNewFriends,
    olindaTheOblivious,
    pathOfAncestry,
    rikalaHomaridKing,
    sahirVisitorInDarkness,
    sashAndWaistcoatUnmen,
    seleniaTheCursedHeart,
    selumaLightOfAysen,
    sifaGrent,
    swiftfootBoots,
    theEverforger,
    theMadcapJester,
    theMuckslingerGang,
    theUnluckiestPlaneswalker,
    theWeaverKing,
    thomilTheDestroyer,
    thoughtVessel,
    tolabowLochRascal,
    tresserhornsLordReturned,
    tsaganRaiderWarlord,
    uugguuTheOmniplasm,
    valkoIndorian,
    venserVisionaryTraveler,
    whtzTheBibliophile,
    worzelTheProtector,
    yumeChroniclerOfValor,
    zagorkaMotherOfSanctum
  ]

end Mtg.Engine.Catalog
