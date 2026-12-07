import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.SpecialGuests

/-!
# Secret Lair x MSCHF: The Zeta Set (SLZ) catalog

Oracle characteristics for every unique card in Secret Lair Drop: The Zeta Set
(SLZ). Each new card is defined by its official Gatherer printed text; reprints
already present in existing set catalogs are reused directly.

Source: Gatherer set `SLZ` (https://gatherer.wizards.com/sets/SLZ).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def allThatGlitters : CardDef :=
  fromOracle [
    "All That Glitters",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 for each artifact and/or enchantment you control."
  ]

def eerieInterlude : CardDef :=
  fromOracle [
    "Eerie Interlude",
    "{2}{W}",
    "Instant",
    "Exile any number of target creatures you control. Return those cards to the battlefield under their owner's control at the beginning of the next end step."
  ]

def generousGift : CardDef :=
  fromOracle [
    "Generous Gift",
    "{2}{W}",
    "Instant",
    "Destroy target permanent. Its controller creates a 3/3 green Elephant creature token."
  ]

def landTax : CardDef :=
  fromOracle [
    "Land Tax",
    "{W}",
    "Enchantment",
    "At the beginning of your upkeep, if an opponent controls more lands than you, you may search your library for up to three basic land cards, reveal them, put them into your hand, then shuffle."
  ]

def motherOfRunes : CardDef :=
  fromOracle [
    "Mother of Runes",
    "{W}",
    "Creature — Human Cleric",
    "1/1",
    "{T}: Target creature you control gains protection from the color of your choice until end of turn."
  ]

def savannahLions : CardDef :=
  fromOracle [
    "Savannah Lions",
    "{W}",
    "Creature — Cat",
    "2/1"
  ]

def serraAngel : CardDef :=
  fromOracle [
    "Serra Angel",
    "{3}{W}{W}",
    "Creature — Angel",
    "4/4",
    "Flying",
    "Vigilance (Attacking doesn't cause this creature to tap.)"
  ]

def splitUp : CardDef :=
  fromOracle [
    "Split Up",
    "{1}{W}{W}",
    "Sorcery",
    "Choose one —",
    "• Destroy all tapped creatures.",
    "• Destroy all untapped creatures."
  ]

def whiteSunsZenith : CardDef :=
  fromOracle [
    "White Sun's Zenith",
    "{X}{W}{W}{W}",
    "Instant",
    "Create X 2/2 white Cat creature tokens. Shuffle White Sun's Zenith into its owner's library."
  ]

def chainOfVapor : CardDef :=
  fromOracle [
    "Chain of Vapor",
    "{U}",
    "Instant",
    "Return target nonland permanent to its owner's hand. Then that permanent's controller may sacrifice a land of their choice. If the player does, they may copy this spell and may choose a new target for that copy."
  ]

def clone : CardDef :=
  fromOracle [
    "Clone",
    "{3}{U}",
    "Creature — Shapeshifter",
    "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

def digThroughTime : CardDef :=
  fromOracle [
    "Dig Through Time",
    "{6}{U}{U}",
    "Instant",
    "Delve (Each card you exile from your graveyard while casting this spell pays for {1}.)",
    "Look at the top seven cards of your library. Put two of them into your hand and the rest on the bottom of your library in any order."
  ]

def ghostlyFlicker : CardDef :=
  fromOracle [
    "Ghostly Flicker",
    "{2}{U}",
    "Instant",
    "Exile two target artifacts, creatures, and/or lands you control, then return those cards to the battlefield under your control."
  ]

def highTide : CardDef :=
  fromOracle [
    "High Tide",
    "{U}",
    "Instant",
    "Until end of turn, whenever a player taps an Island for mana, that player adds an additional {U}."
  ]

def hullbreakerHorror : CardDef :=
  fromOracle [
    "Hullbreaker Horror",
    "{5}{U}{U}",
    "Creature — Kraken Horror",
    "7/8",
    "Flash",
    "This spell can't be countered.",
    "Whenever you cast a spell, choose up to one —",
    "• Return target spell you don't control to its owner's hand.",
    "• Return target nonland permanent to its owner's hand."
  ]

def imprisonedInTheMoon : CardDef :=
  fromOracle [
    "Imprisoned in the Moon",
    "{2}{U}",
    "Enchantment — Aura",
    "Enchant creature, land, or planeswalker",
    "Enchanted permanent is a colorless land with \"{T}: Add {C}\" and loses all other card types and abilities."
  ]

def laboratoryManiac : CardDef :=
  fromOracle [
    "Laboratory Maniac",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/2",
    "If you would draw a card while your library has no cards in it, you win the game instead."
  ]

def mentalMisstep : CardDef :=
  fromOracle [
    "Mental Misstep",
    "{U/P}",
    "Instant",
    "({U/P} can be paid with either {U} or 2 life.)",
    "Counter target spell with mana value 1."
  ]

def merchantScroll : CardDef :=
  fromOracle [
    "Merchant Scroll",
    "{1}{U}",
    "Sorcery",
    "Search your library for a blue instant card, reveal that card, put it into your hand, then shuffle."
  ]

def merfolkOfThePearlTrident : CardDef :=
  fromOracle [
    "Merfolk of the Pearl Trident",
    "{U}",
    "Creature — Merfolk",
    "1/1"
  ]

def mulldrifter : CardDef :=
  fromOracle [
    "Mulldrifter",
    "{4}{U}",
    "Creature — Elemental",
    "2/2",
    "Flying",
    "When this creature enters, draw two cards.",
    "Evoke {2}{U} (You may cast this spell for its evoke cost. If you do, it's sacrificed when it enters.)"
  ]

def narcomoeba : CardDef :=
  fromOracle [
    "Narcomoeba",
    "{1}{U}",
    "Creature — Illusion",
    "1/1",
    "Flying",
    "When this card is put into your graveyard from your library, you may put it onto the battlefield."
  ]

def anOfferYouCantRefuse : CardDef :=
  fromOracle [
    "An Offer You Can't Refuse",
    "{U}",
    "Instant",
    "Counter target noncreature spell. Its controller creates two Treasure tokens. (They're artifacts with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def powerSink : CardDef :=
  fromOracle [
    "Power Sink",
    "{X}{U}",
    "Instant",
    "Counter target spell unless its controller pays {X}. If that player doesn't, they tap all lands with mana abilities they control and lose all unspent mana."
  ]

def quicksilverElemental : CardDef :=
  fromOracle [
    "Quicksilver Elemental",
    "{3}{U}{U}",
    "Creature — Elemental",
    "3/4",
    "{U}: This creature gains all activated abilities of target creature until end of turn. (If any of the abilities use that creature's name, use this creature's name instead.)",
    "You may spend blue mana as though it were mana of any color to pay the activation costs of this creature's abilities."
  ]

def spellPierce : CardDef :=
  fromOracle [
    "Spell Pierce",
    "{U}",
    "Instant",
    "Counter target noncreature spell unless its controller pays {2}."
  ]

def thoughtScour : CardDef :=
  fromOracle [
    "Thought Scour",
    "{U}",
    "Instant",
    "Target player mills two cards.",
    "Draw a card."
  ]

def thrummingbird : CardDef :=
  fromOracle [
    "Thrummingbird",
    "{1}{U}",
    "Creature — Phyrexian Bird Horror",
    "1/1",
    "Flying",
    "Whenever this creature deals combat damage to a player, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def windfall : CardDef :=
  fromOracle [
    "Windfall",
    "{2}{U}",
    "Sorcery",
    "Each player discards their hand, then draws cards equal to the greatest number of cards a player discarded this way."
  ]

def animateDead : CardDef :=
  fromOracle [
    "Animate Dead",
    "{1}{B}",
    "Enchantment — Aura",
    "Enchant creature card in a graveyard",
    "When this Aura enters, if it's on the battlefield, it loses \"enchant creature card in a graveyard\" and gains \"enchant creature put onto the battlefield with this Aura.\" Return enchanted creature card to the battlefield under your control and attach this Aura to it. When this Aura leaves the battlefield, that creature's controller sacrifices it.",
    "Enchanted creature gets -1/-0."
  ]

def cauldronFamiliar : CardDef :=
  fromOracle [
    "Cauldron Familiar",
    "{B}",
    "Creature — Cat",
    "1/1",
    "When this creature enters, each opponent loses 1 life and you gain 1 life.",
    "Sacrifice a Food: Return this card from your graveyard to the battlefield."
  ]

def cruelReality : CardDef :=
  fromOracle [
    "Cruel Reality",
    "{5}{B}{B}",
    "Enchantment — Aura Curse",
    "Enchant player",
    "At the beginning of enchanted player's upkeep, that player sacrifices a creature or planeswalker of their choice. If the player can't, they lose 5 life."
  ]

def cutDown : CardDef :=
  fromOracle [
    "Cut Down",
    "{B}",
    "Instant",
    "Destroy target creature with total power and toughness 5 or less."
  ]

def darkRitual : CardDef :=
  fromOracle [
    "Dark Ritual",
    "{B}",
    "Instant",
    "Add {B}{B}{B}."
  ]

def doomsday : CardDef :=
  fromOracle [
    "Doomsday",
    "{B}{B}{B}",
    "Sorcery",
    "Search your library and graveyard for five cards and exile the rest. Put the chosen cards on top of your library in any order. You lose half your life, rounded up."
  ]

def duress : CardDef :=
  fromOracle [
    "Duress",
    "{B}",
    "Sorcery",
    "Target opponent reveals their hand. You choose a noncreature, nonland card from it. That player discards that card."
  ]

def feedTheSwarm : CardDef :=
  fromOracle [
    "Feed the Swarm",
    "{1}{B}",
    "Sorcery",
    "Destroy target creature or enchantment an opponent controls. You lose life equal to that permanent's mana value."
  ]

def goForTheThroat : CardDef :=
  fromOracle [
    "Go for the Throat",
    "{1}{B}",
    "Instant",
    "Destroy target nonartifact creature."
  ]

def grayMerchantOfAsphodel : CardDef :=
  fromOracle [
    "Gray Merchant of Asphodel",
    "{3}{B}{B}",
    "Creature — Zombie",
    "2/4",
    "When this creature enters, each opponent loses X life, where X is your devotion to black. You gain life equal to the life lost this way. (Each {B} in the mana costs of permanents you control counts toward your devotion to black.)"
  ]

def hypnoticSpecter : CardDef :=
  fromOracle [
    "Hypnotic Specter",
    "{1}{B}{B}",
    "Creature — Specter",
    "2/2",
    "Flying",
    "Whenever this creature deals damage to an opponent, that player discards a card at random."
  ]

def impsMischief : CardDef :=
  fromOracle [
    "Imp's Mischief",
    "{1}{B}",
    "Instant",
    "Change the target of target spell with a single target. You lose life equal to that spell's mana value."
  ]

def lordSkitterSewerKing : CardDef :=
  fromOracle [
    "Lord Skitter, Sewer King",
    "{2}{B}",
    "Legendary Creature — Rat Noble",
    "3/3",
    "Whenever another Rat you control enters, exile up to one target card from an opponent's graveyard.",
    "At the beginning of combat on your turn, create a 1/1 black Rat creature token with \"This token can't block.\""
  ]

def mortuary : CardDef :=
  fromOracle [
    "Mortuary",
    "{3}{B}",
    "Enchantment",
    "Whenever a creature is put into your graveyard from the battlefield, put that card on top of your library."
  ]

def sengirVampire : CardDef :=
  fromOracle [
    "Sengir Vampire",
    "{3}{B}{B}",
    "Creature — Vampire",
    "4/4",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "Whenever a creature dealt damage by this creature this turn dies, put a +1/+1 counter on this creature."
  ]

def unearth : CardDef :=
  fromOracle [
    "Unearth",
    "{B}",
    "Sorcery",
    "Return target creature card with mana value 3 or less from your graveyard to the battlefield.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def vitoThornOfTheDuskRose : CardDef :=
  fromOracle [
    "Vito, Thorn of the Dusk Rose",
    "{2}{B}",
    "Legendary Creature — Vampire Cleric",
    "1/3",
    "Whenever you gain life, target opponent loses that much life.",
    "{3}{B}{B}: Creatures you control gain lifelink until end of turn."
  ]

def anger : CardDef :=
  fromOracle [
    "Anger",
    "{3}{R}",
    "Creature — Incarnation",
    "2/2",
    "Haste",
    "As long as this card is in your graveyard and you control a Mountain, creatures you control have haste."
  ]

def catharticReunion : CardDef :=
  fromOracle [
    "Cathartic Reunion",
    "{1}{R}",
    "Sorcery",
    "As an additional cost to cast this spell, discard two cards.",
    "Draw three cards."
  ]

def disintegrate : CardDef :=
  fromOracle [
    "Disintegrate",
    "{X}{R}",
    "Sorcery",
    "Disintegrate deals X damage to any target. If it's a creature, it can't be regenerated this turn, and if it would die this turn, exile it instead."
  ]

def fireball : CardDef :=
  fromOracle [
    "Fireball",
    "{X}{R}",
    "Sorcery",
    "This spell costs {1} more to cast for each target beyond the first.",
    "Fireball deals X damage divided evenly, rounded down, among any number of targets."
  ]

def glimpseTheImpossible : CardDef :=
  fromOracle [
    "Glimpse the Impossible",
    "{2}{R}",
    "Sorcery",
    "Exile the top three cards of your library. You may play those cards this turn. At the beginning of the next end step, if any of those cards remain exiled, put them into your graveyard, then create a 0/1 colorless Eldrazi Spawn creature token for each card put into your graveyard this way. Those tokens have \"Sacrifice this token: Add {C}.\""
  ]

def gutShot : CardDef :=
  fromOracle [
    "Gut Shot",
    "{R/P}",
    "Instant",
    "({R/P} can be paid with either {R} or 2 life.)",
    "Gut Shot deals 1 damage to any target."
  ]

def imperialRecruiter : CardDef :=
  fromOracle [
    "Imperial Recruiter",
    "{2}{R}",
    "Creature — Human Advisor",
    "1/1",
    "When this creature enters, search your library for a creature card with power 2 or less, reveal it, put it into your hand, then shuffle."
  ]

def kazuulTyrantOfTheCliffs : CardDef :=
  fromOracle [
    "Kazuul, Tyrant of the Cliffs",
    "{3}{R}{R}",
    "Legendary Creature — Ogre Warrior",
    "5/4",
    "Whenever a creature an opponent controls attacks, if you're the defending player, create a 3/3 red Ogre creature token unless that creature's controller pays {3}."
  ]

def manaEchoes : CardDef :=
  fromOracle [
    "Mana Echoes",
    "{2}{R}{R}",
    "Enchantment",
    "Whenever a creature enters, you may add an amount of {C} equal to the number of creatures you control that share a creature type with it."
  ]

def priceOfProgress : CardDef :=
  fromOracle [
    "Price of Progress",
    "{1}{R}",
    "Instant",
    "Price of Progress deals damage to each player equal to twice the number of nonbasic lands that player controls."
  ]

def pyroblast : CardDef :=
  fromOracle [
    "Pyroblast",
    "{R}",
    "Instant",
    "Choose one —",
    "• Counter target spell if it's blue.",
    "• Destroy target permanent if it's blue."
  ]

def pyrokinesis : CardDef :=
  fromOracle [
    "Pyrokinesis",
    "{4}{R}{R}",
    "Instant",
    "You may exile a red card from your hand rather than pay this spell's mana cost.",
    "Pyrokinesis deals 4 damage divided as you choose among any number of target creatures."
  ]

def simianSpiritGuide : CardDef :=
  fromOracle [
    "Simian Spirit Guide",
    "{2}{R}",
    "Creature — Ape Spirit",
    "2/2",
    "Exile this card from your hand: Add {R}."
  ]

def vandalblast : CardDef :=
  fromOracle [
    "Vandalblast",
    "{R}",
    "Sorcery",
    "Destroy target artifact you don't control.",
    "Overload {4}{R} (You may cast this spell for its overload cost. If you do, change \"target\" in its text to \"each.\")"
  ]

def wheelOfMisfortune : CardDef :=
  fromOracle [
    "Wheel of Misfortune",
    "{2}{R}",
    "Sorcery",
    "Each player secretly chooses a number 0 or greater, then all players reveal those numbers simultaneously and determine the highest and lowest numbers revealed this way. Wheel of Misfortune deals damage equal to the highest number to each player who chose that number. Each player who didn't choose the lowest number discards their hand, then draws seven cards."
  ]

def birdsOfParadise : CardDef :=
  fromOracle [
    "Birds of Paradise",
    "{G}",
    "Creature — Bird",
    "0/1",
    "Flying",
    "{T}: Add one mana of any color."
  ]

def chatterstorm : CardDef :=
  fromOracle [
    "Chatterstorm",
    "{1}{G}",
    "Sorcery",
    "Create a 1/1 green Squirrel creature token.",
    "Storm (When you cast this spell, copy it for each spell cast before it this turn.)"
  ]

def colossalDreadmaw : CardDef :=
  fromOracle [
    "Colossal Dreadmaw",
    "{4}{G}{G}",
    "Creature — Dinosaur",
    "6/6",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def gigantosaurus : CardDef :=
  fromOracle [
    "Gigantosaurus",
    "{G}{G}{G}{G}{G}",
    "Creature — Dinosaur",
    "10/10"
  ]

def hornetQueen : CardDef :=
  fromOracle [
    "Hornet Queen",
    "{4}{G}{G}{G}",
    "Creature — Insect",
    "2/2",
    "Flying, deathtouch",
    "When this creature enters, create four 1/1 green Insect creature tokens with flying and deathtouch."
  ]

def invigorate : CardDef :=
  fromOracle [
    "Invigorate",
    "{2}{G}",
    "Instant",
    "If you control a Forest, rather than pay this spell's mana cost, you may have an opponent gain 3 life.",
    "Target creature gets +4/+4 until end of turn."
  ]

def lifeFromTheLoam : CardDef :=
  fromOracle [
    "Life from the Loam",
    "{1}{G}",
    "Sorcery",
    "Return up to three target land cards from your graveyard to your hand.",
    "Dredge 3 (If you would draw a card, you may mill three cards instead. If you do, return this card from your graveyard to your hand.)"
  ]

def naturesClaim : CardDef :=
  fromOracle [
    "Nature's Claim",
    "{G}",
    "Instant",
    "Destroy target artifact or enchantment. Its controller gains 4 life."
  ]

def ruxaPatientProfessor : CardDef :=
  fromOracle [
    "Ruxa, Patient Professor",
    "{2}{G}{G}",
    "Legendary Creature — Bear Druid",
    "4/4",
    "Whenever Ruxa enters or attacks, return target creature card with no abilities from your graveyard to your hand.",
    "Creatures you control with no abilities get +1/+1.",
    "For each creature you control with no abilities, you may have that creature assign its combat damage as though it weren't blocked."
  ]

def scythecatCub : CardDef :=
  fromOracle [
    "Scythecat Cub",
    "{1}{G}",
    "Creature — Cat",
    "2/2",
    "Trample",
    "Landfall — Whenever a land you control enters, put a +1/+1 counter on target creature you control. If this is the second time this ability has resolved this turn, double the number of +1/+1 counters on that creature instead."
  ]

def wildGrowth : CardDef :=
  fromOracle [
    "Wild Growth",
    "{G}",
    "Enchantment — Aura",
    "Enchant land",
    "Whenever enchanted land is tapped for mana, its controller adds an additional {G}."
  ]

def wildNacatl : CardDef :=
  fromOracle [
    "Wild Nacatl",
    "{G}",
    "Creature — Cat Warrior",
    "1/1",
    "This creature gets +1/+1 as long as you control a Mountain.",
    "This creature gets +1/+1 as long as you control a Plains."
  ]

def balefulStrix : CardDef :=
  fromOracle [
    "Baleful Strix",
    "{U}{B}",
    "Artifact Creature — Bird",
    "1/1",
    "Flying, deathtouch",
    "When this creature enters, draw a card."
  ]

def duelingGrounds : CardDef :=
  fromOracle [
    "Dueling Grounds",
    "{1}{G}{W}",
    "Enchantment",
    "No more than one creature can attack each combat.",
    "No more than one creature can block each combat."
  ]

def garthOneEye : CardDef :=
  fromOracle [
    "Garth One-Eye",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Human Wizard",
    "5/5",
    "{T}: Choose a card name that hasn't been chosen from among Disenchant, Braingeyser, Terror, Shivan Dragon, Regrowth, and Black Lotus. Create a copy of the card with the chosen name. You may cast the copy. (You still pay its costs.)"
  ]

def theJollyBalloonMan : CardDef :=
  fromOracle [
    "The Jolly Balloon Man",
    "{1}{R}{W}",
    "Legendary Creature — Human Clown",
    "1/4",
    "Haste",
    "{1}, {T}: Create a token that's a copy of another target creature you control, except it's a 1/1 red Balloon creature in addition to its other colors and types and it has flying and haste. Sacrifice it at the beginning of the next end step. Activate only as a sorcery."
  ]

def obekaBruteChronologist : CardDef :=
  fromOracle [
    "Obeka, Brute Chronologist",
    "{1}{U}{B}{R}",
    "Legendary Creature — Ogre Wizard",
    "3/4",
    "{T}: The player whose turn it is may end the turn. (Exile all spells and abilities from the stack. The player whose turn it is discards down to their maximum hand size. Damage wears off, and \"this turn\" and \"until end of turn\" effects end.)"
  ]

def raffineSchemingSeer : CardDef :=
  fromOracle [
    "Raffine, Scheming Seer",
    "{W}{U}{B}",
    "Legendary Creature — Sphinx Demon",
    "1/4",
    "Flying, ward {1}",
    "Whenever you attack, target attacking creature connives X, where X is the number of attacking creatures. (Draw X cards, then discard X cards. Put a +1/+1 counter on that creature for each nonland card discarded this way.)"
  ]

def ashnodsAltar : CardDef :=
  fromOracle [
    "Ashnod's Altar",
    "{3}",
    "Artifact",
    "Sacrifice a creature: Add {C}{C}."
  ]

def chromaticOrrery : CardDef :=
  fromOracle [
    "Chromatic Orrery",
    "{7}",
    "Legendary Artifact",
    "You may spend mana as though it were mana of any color.",
    "{T}: Add {C}{C}{C}{C}{C}.",
    "{5}, {T}: Draw a card for each color among permanents you control."
  ]

def cloudKey : CardDef :=
  fromOracle [
    "Cloud Key",
    "{3}",
    "Artifact",
    "As this artifact enters, choose artifact, creature, enchantment, instant, or sorcery.",
    "Spells you cast of the chosen type cost {1} less to cast."
  ]

def clownCar : CardDef :=
  fromOracle [
    "Clown Car",
    "{X}",
    "Artifact — Vehicle",
    "1/1",
    "When this Vehicle enters, roll X six-sided dice. For each odd result, create a 1/1 white Clown Robot artifact creature token. For each even result, put a +1/+1 counter on this Vehicle.",
    "Crew 2"
  ]

def copperTablet : CardDef :=
  fromOracle [
    "Copper Tablet",
    "{2}",
    "Artifact",
    "At the beginning of each player's upkeep, this artifact deals 1 damage to that player."
  ]

def darksteelMonolith : CardDef :=
  fromOracle [
    "Darksteel Monolith",
    "{8}",
    "Artifact",
    "Indestructible",
    "Once each turn, you may pay {0} rather than pay the mana cost for a colorless spell you cast from your hand."
  ]

def eternityVessel : CardDef :=
  fromOracle [
    "Eternity Vessel",
    "{6}",
    "Artifact",
    "This artifact enters with X charge counters on it, where X is your life total.",
    "Landfall — Whenever a land you control enters, you may have your life total become the number of charge counters on this artifact."
  ]

def foundryInspector : CardDef :=
  fromOracle [
    "Foundry Inspector",
    "{3}",
    "Artifact Creature — Construct",
    "3/2",
    "Artifact spells you cast cost {1} less to cast."
  ]

def jestersCap : CardDef :=
  fromOracle [
    "Jester's Cap",
    "{4}",
    "Artifact",
    "{2}, {T}, Sacrifice this artifact: Search target player's library for three cards and exile them. Then that player shuffles."
  ]

def manifoldKey : CardDef :=
  fromOracle [
    "Manifold Key",
    "{1}",
    "Artifact",
    "{1}, {T}: Untap another target artifact.",
    "{3}, {T}: Target creature can't be blocked this turn."
  ]

def moxTantalite : CardDef :=
  fromOracle [
    "Mox Tantalite",
    "Artifact",
    "Suspend 3—{0} (Rather than cast this card from your hand, pay {0} and exile it with three time counters on it. At the beginning of your upkeep, remove a time counter. When the last is removed, you may cast it without paying its mana cost.)",
    "{T}: Add one mana of any color."
  ]

def mycosynthGolem : CardDef :=
  fromOracle [
    "Mycosynth Golem",
    "{11}",
    "Artifact Creature — Golem",
    "4/5",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)",
    "Artifact creature spells you cast have affinity for artifacts. (They cost {1} less to cast for each artifact you control.)"
  ]

def ornithopter : CardDef :=
  fromOracle [
    "Ornithopter",
    "{0}",
    "Artifact Creature — Thopter",
    "0/2",
    "Flying"
  ]

def panopticMirror : CardDef :=
  fromOracle [
    "Panoptic Mirror",
    "{5}",
    "Artifact",
    "Imprint — {X}, {T}: You may exile an instant or sorcery card with mana value X from your hand.",
    "At the beginning of your upkeep, you may copy a card exiled with this artifact. If you do, you may cast the copy without paying its mana cost."
  ]

def roguesGloves : CardDef :=
  fromOracle [
    "Rogue's Gloves",
    "{2}",
    "Artifact — Equipment",
    "Whenever equipped creature deals combat damage to a player, you may draw a card.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def senseisDiviningTop : CardDef :=
  fromOracle [
    "Sensei's Divining Top",
    "{1}",
    "Artifact",
    "{1}: Look at the top three cards of your library, then put them back in any order.",
    "{T}: Draw a card, then put this artifact on top of its owner's library."
  ]

def soulGuideLantern : CardDef :=
  fromOracle [
    "Soul-Guide Lantern",
    "{1}",
    "Artifact",
    "When this artifact enters, exile target card from a graveyard.",
    "{T}, Sacrifice this artifact: Exile each opponent's graveyard.",
    "{1}, {T}, Sacrifice this artifact: Draw a card."
  ]

def wardOfBones : CardDef :=
  fromOracle [
    "Ward of Bones",
    "{6}",
    "Artifact",
    "Each opponent who controls more creatures than you can't cast creature spells. The same is true for artifacts and enchantments.",
    "Each opponent who controls more lands than you can't play lands."
  ]

def oboroPalaceInTheClouds : CardDef :=
  fromOracle [
    "Oboro, Palace in the Clouds",
    "Legendary Land",
    "{T}: Add {U}.",
    "{1}: Return Oboro to its owner's hand."
  ]

def urborgTombOfYawgmoth : CardDef :=
  fromOracle [
    "Urborg, Tomb of Yawgmoth",
    "Legendary Land",
    "Each land is a Swamp in addition to its other land types."
  ]

/-- Every unique card in Secret Lair x MSCHF: The Zeta Set (SLZ). -/
@[irreducible, noinline] def theZetaSetCards : Array CardDef := #[
  allThatGlitters, dispatch, eerieInterlude, generousGift,
  landTax, motherOfRunes, pathToExile, returnToDust,
  savannahLions, serraAngel, splitUp, whiteSunsZenith,
  brainstorm, chainOfVapor, clone, digThroughTime,
  ghostlyFlicker, highTide, hullbreakerHorror, imprisonedInTheMoon,
  laboratoryManiac, mentalMisstep, merchantScroll, merfolkOfThePearlTrident,
  mulldrifter, narcomoeba, anOfferYouCantRefuse, powerSink,
  quicksilverElemental, spellPierce, thoughtScour, thrummingbird,
  windfall, animateDead, cauldronFamiliar, cruelReality,
  cutDown, darkRitual, doomsday, duress,
  feedTheSwarm, goForTheThroat, grayMerchantOfAsphodel, hypnoticSpecter,
  impsMischief, lordSkitterSewerKing, mortuary, nightsWhisper,
  sengirVampire, tragicSlip, unearth, vitoThornOfTheDuskRose,
  yargleGluttonOfUrborg, anger, catharticReunion, disintegrate,
  fireball, glimpseTheImpossible, gutShot, guttersnipe,
  imperialRecruiter, kazuulTyrantOfTheCliffs, lightningBolt, manaEchoes,
  priceOfProgress, pyroblast, pyrokinesis, simianSpiritGuide,
  vandalblast, wheelOfMisfortune, birdsOfParadise, chatterstorm,
  colossalDreadmaw, cultivate, giantSpider, gigantosaurus,
  grizzlyBears, hornetQueen, invigorate, lifeFromTheLoam,
  llanowarElves, naturesClaim, ruxaPatientProfessor, scuteSwarm,
  scythecatCub, wildGrowth, wildNacatl, balefulStrix,
  duelingGrounds, garthOneEye, theJollyBalloonMan, obekaBruteChronologist,
  raffineSchemingSeer, arcaneSignet, ashnodsAltar, chromaticLantern,
  chromaticOrrery, chromeMox, cloudKey, clownCar,
  copperTablet, darksteelMonolith, eternityVessel, foundryInspector,
  jestersCap, manifoldKey, moxTantalite, mycosynthGolem,
  ornithopter, panopticMirror, roguesGloves, senseisDiviningTop,
  skullclamp, solRing, soulGuideLantern, thoughtVessel,
  wardOfBones, commandTower, oboroPalaceInTheClouds, reliquaryTower,
  urborgTombOfYawgmoth
]

end Mtg.Engine.Catalog
