import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Catalog.MurdersAtKarlovManor
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TarkirDragonstormCommander

/-!
# Ravnica: Clue Edition catalog

Oracle characteristics for every unique playable card in *Ravnica: Clue Edition*
(CLU). Each new card is defined by its official Gatherer Oracle text, and every rules
line is modeled: no card keeps a line as printed text. Reprints already defined in
earlier catalog modules are reused directly.

Source: Gatherer set `CLU` (https://gatherer.wizards.com/sets/CLU; 288 English entries
deduplicating to 268 unique playable Oracle cards: 174 new cards including 5 Split cards,
plus 94 reprints). When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aegisOfTheLegion : CardDef :=
  fromOracle [
    "Aegis of the Legion",
    "{R}{W}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1 and has mentor. (Whenever it attacks, put a +1/+1 counter on target attacking creature with lesser power.)",
    "Whenever equipped creature mentors a creature, put a shield counter on that creature. (If that creature would be dealt damage or destroyed, remove a shield counter from it instead.)",
    "Equip {3}"
  ]

def afterlifeInsurance : CardDef :=
  fromOracle [
    "Afterlife Insurance",
    "{1}{W/B}",
    "Instant",
    "Creatures you control gain afterlife 1 until end of turn. Draw a card. (When a creature with afterlife 1 dies, create a 1/1 white and black Spirit creature token with flying.)"
  ]

def amzuSwarmsHunger : CardDef :=
  fromOracle [
    "Amzu, Swarm's Hunger",
    "{3}{B}{G}",
    "Legendary Creature — Insect Shaman",
    "3/3",
    "Flying, menace",
    "Other Insects you control have menace.",
    "Whenever one or more cards leave your graveyard, you may create a 1/1 black and green Insect creature token, then put a number of +1/+1 counters on it equal to the greatest mana value among those cards. Do this only once each turn."
  ]

def apothecaryWhite : CardDef :=
  fromOracle [
    "Apothecary White",
    "{3}{W}",
    "Legendary Creature — Human Cleric",
    "3/4",
    "Vigilance",
    "Whenever you attack, you create a Food token for each player being attacked. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "{W}, {T}, Tap X untapped Foods you control: Create X 1/1 white Human creature tokens."
  ]

def azoriusArrester : CardDef :=
  fromOracle [
    "Azorius Arrester",
    "{1}{W}",
    "Creature — Human Soldier",
    "2/1",
    "When this creature enters, detain target creature an opponent controls. (Until your next turn, that creature can't attack or block and its activated abilities can't be activated.)"
  ]

def azoriusJusticiar : CardDef :=
  fromOracle [
    "Azorius Justiciar",
    "{2}{W}{W}",
    "Creature — Human Wizard",
    "2/2",
    "When this creature enters, detain up to two target creatures your opponents control. (Until your next turn, those creatures can't attack or block and their activated abilities can't be activated.)"
  ]

def ballroom : CardDef :=
  fromOracle [
    "Ballroom",
    "Land",
    "This land enters tapped.",
    "{T}: Add {W} or {B}.",
    "{4}, {T}: Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def basilicaScreecher : CardDef :=
  fromOracle [
    "Basilica Screecher",
    "{1}{B}",
    "Creature — Bat",
    "1/2",
    "Flying",
    "Extort (Whenever you cast a spell, you may pay {W/B}. If you do, each opponent loses 1 life and you gain that much life.)"
  ]

def battlefrontKrushok : CardDef :=
  fromOracle [
    "Battlefront Krushok",
    "{4}{G}",
    "Creature — Beast",
    "3/4",
    "This creature can't be blocked by more than one creature.",
    "Each creature you control with a +1/+1 counter on it can't be blocked by more than one creature."
  ]

def billiardRoom : CardDef :=
  fromOracle [
    "Billiard Room",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B} or {R}.",
    "{4}, {T}: Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def bladeJuggler : CardDef :=
  fromOracle [
    "Blade Juggler",
    "{4}{B}",
    "Creature — Human Rogue",
    "3/2",
    "Spectacle {2}{B} (You may cast this spell for its spectacle cost rather than its mana cost if an opponent lost life this turn.)",
    "When this creature enters, it deals 1 damage to you and you draw a card."
  ]

def borosGarrison : CardDef :=
  fromOracle [
    "Boros Garrison",
    "Land",
    "This land enters tapped.",
    "When this land enters, return a land you control to its owner's hand.",
    "{T}: Add {R}{W}."
  ]

def borosStrikeCaptain : CardDef :=
  fromOracle [
    "Boros Strike-Captain",
    "{1}{R/W}{R/W}",
    "Creature — Minotaur Soldier",
    "3/3",
    "Battalion — Whenever this creature and at least two other creatures attack, exile the top card of your library. During any turn you attacked with three or more creatures, you may play that card."
  ]

def carnageInterpreter : CardDef :=
  fromOracle [
    "Carnage Interpreter",
    "{1}{B/R}{B/R}",
    "Creature — Devil Detective",
    "3/3",
    "When this creature enters, discard your hand, then investigate four times. (To investigate, create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "As long as you have one or fewer cards in hand, this creature gets +2/+2 and has menace."
  ]

def chainwhipCyclops : CardDef :=
  fromOracle [
    "Chainwhip Cyclops",
    "{4}{R}",
    "Creature — Cyclops Warrior",
    "4/4",
    "{3}{R}: Target creature can't block this turn."
  ]

def chemistersInsight : CardDef :=
  fromOracle [
    "Chemister's Insight",
    "{3}{U}",
    "Instant",
    "Draw two cards.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

def clanDefiance : CardDef :=
  fromOracle [
    "Clan Defiance",
    "{X}{R}{G}",
    "Sorcery",
    "Choose one or more —",
    "• Clan Defiance deals X damage to target creature with flying.",
    "• Clan Defiance deals X damage to target creature without flying.",
    "• Clan Defiance deals X damage to target player or planeswalker."
  ]

def codeOfConstraint : CardDef :=
  fromOracle [
    "Code of Constraint",
    "{2}{U}",
    "Instant",
    "Target creature gets -4/-0 until end of turn.",
    "Draw a card.",
    "Addendum — If you cast this spell during your main phase, tap that creature and it doesn't untap during its controller's next untap step."
  ]

def commanderMustard : CardDef :=
  fromOracle [
    "Commander Mustard",
    "{3}{R}{W}",
    "Legendary Creature — Human Soldier",
    "5/5",
    "Vigilance",
    "Other Soldiers you control have vigilance, trample, and haste.",
    "{2}{R}{W}: Until end of turn, Soldiers you control gain \"Whenever this creature attacks, it deals 1 damage to defending player.\""
  ]

def conclaveEvangelist : CardDef :=
  fromOracle [
    "Conclave Evangelist",
    "{3}{G/W}{G/W}",
    "Creature — Elephant Cleric",
    "4/4",
    "Myriad (Whenever this creature attacks, for each opponent other than defending player, you may create a token copy that's tapped and attacking that player or a planeswalker they control. Exile the tokens at end of combat.)",
    "Whenever this creature deals combat damage to a player, create a token that's a copy of this creature."
  ]

def conservatory : CardDef :=
  fromOracle [
    "Conservatory",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G} or {W}.",
    "{4}, {T}: Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def corporealProjection : CardDef :=
  fromOracle [
    "Corporeal Projection",
    "{U}{R}",
    "Sorcery",
    "Target creature you control gains myriad until end of turn. (Whenever it attacks, for each opponent other than defending player, you may create a token copy that's tapped and attacking that player or a planeswalker they control. Exile the tokens at end of combat.)",
    "Overload {3}{U}{U}{R}{R} (You may cast this spell for its overload cost. If you do, change \"target\" in its text to \"each.\")"
  ]

def corpseChurn : CardDef :=
  fromOracle [
    "Corpse Churn",
    "{1}{B}",
    "Instant",
    "Mill three cards, then you may return a creature card from your graveyard to your hand. (To mill three cards, put the top three cards of your library into your graveyard.)"
  ]

def cosmotronicWave : CardDef :=
  fromOracle [
    "Cosmotronic Wave",
    "{3}{R}",
    "Sorcery",
    "Cosmotronic Wave deals 1 damage to each creature your opponents control. Creatures your opponents control can't block this turn."
  ]

def covetousElegy : CardDef :=
  fromOracle [
    "Covetous Elegy",
    "{4}{W}{B}",
    "Sorcery",
    "Each player chooses up to two creatures they control, then sacrifices the rest. Then you create a tapped Treasure token for each creature your opponents control."
  ]

def curseOfChains : CardDef :=
  fromOracle [
    "Curse of Chains",
    "{1}{W/U}",
    "Enchantment — Aura",
    "Enchant creature",
    "At the beginning of each upkeep, tap enchanted creature."
  ]

def daggerCaster : CardDef :=
  fromOracle [
    "Dagger Caster",
    "{3}{R}",
    "Creature — Lizard Rogue",
    "2/3",
    "When this creature enters, it deals 1 damage to each opponent and 1 damage to each creature your opponents control."
  ]

def daggerclawImp : CardDef :=
  fromOracle [
    "Daggerclaw Imp",
    "{2}{B}",
    "Creature — Imp",
    "3/1",
    "Flying",
    "This creature can't block."
  ]

def deposeDeploy : CardDef :=
  fromOracle [
    "Depose",
    "{1}{W/U}",
    "Instant",
    "Tap target creature.",
    "Draw a card.",
    "//SPLIT//",
    "Deploy",
    "{2}{W}{U}",
    "Instant",
    "Create two 1/1 colorless Thopter artifact creature tokens with flying, then you gain 1 life for each creature you control."
  ]

def deputizedProtester : CardDef :=
  fromOracle [
    "Deputized Protester",
    "{2}{R}",
    "Creature — Human Warrior",
    "2/1",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Melee (Whenever this creature attacks, it gets +1/+1 until end of turn for each opponent you attacked this combat.)"
  ]

def dimirGuildmage : CardDef :=
  fromOracle [
    "Dimir Guildmage",
    "{U/B}{U/B}",
    "Creature — Human Wizard",
    "2/2",
    "({U/B} can be paid with either {U} or {B}.)",
    "{3}{U}: Target player draws a card. Activate only as a sorcery.",
    "{3}{B}: Target player discards a card. Activate only as a sorcery."
  ]

def dimirStrandcatcher : CardDef :=
  fromOracle [
    "Dimir Strandcatcher",
    "{2}{U/B}{U/B}",
    "Creature — Faerie Rogue",
    "3/3",
    "Flying",
    "Whenever you attack, surveil X, where X is the number of opponents being attacked.",
    "At the beginning of each end step, if three or more cards were put into your graveyard from anywhere other than the battlefield this turn, draw a card."
  ]

def diningRoom : CardDef :=
  fromOracle [
    "Dining Room",
    "Land",
    "This land enters tapped.",
    "{T}: Add {R} or {G}.",
    "{4}, {T}: Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def directCurrent : CardDef :=
  fromOracle [
    "Direct Current",
    "{1}{R}{R}",
    "Sorcery",
    "Direct Current deals 2 damage to any target.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

def discoveryDispersal : CardDef :=
  fromOracle [
    "Discovery",
    "{1}{U/B}",
    "Sorcery",
    "Surveil 2, then draw a card. (To surveil 2, look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "//SPLIT//",
    "Dispersal",
    "{3}{U}{B}",
    "Instant",
    "Each opponent returns a nonland permanent they control with the greatest mana value among permanents they control to its owner's hand, then discards a card."
  ]

def doomedTraveler : CardDef :=
  fromOracle [
    "Doomed Traveler",
    "{W}",
    "Creature — Human Soldier",
    "1/1",
    "When this creature dies, create a 1/1 white Spirit creature token with flying."
  ]

def duskmantleSeer : CardDef :=
  fromOracle [
    "Duskmantle Seer",
    "{2}{U}{B}",
    "Creature — Vampire Wizard",
    "4/4",
    "Flying",
    "At the beginning of your upkeep, each player reveals the top card of their library, loses life equal to that card's mana value, then puts it into their hand."
  ]

def ecstaticElectromancer : CardDef :=
  fromOracle [
    "Ecstatic Electromancer",
    "{1}{U/R}{U/R}",
    "Creature — Goblin Wizard",
    "2/3",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "Whenever this creature enters or attacks, you may discard a card. If you do, draw a card."
  ]

def emissaryGreen : CardDef :=
  fromOracle [
    "Emissary Green",
    "{4}{G}",
    "Legendary Creature — Human Advisor",
    "3/3",
    "Whenever Emissary Green attacks, starting with you, each player votes for profit or security. You create a number of Treasure tokens equal to twice the number of profit votes. Put a number of +1/+1 counters on each creature you control equal to the number of security votes."
  ]

def enforcerGriffin : CardDef :=
  fromOracle [
    "Enforcer Griffin",
    "{4}{W}",
    "Creature — Griffin",
    "3/4",
    "Flying"
  ]

def enragedCeratok : CardDef :=
  fromOracle [
    "Enraged Ceratok",
    "{2}{G}{G}",
    "Creature — Rhino",
    "4/4",
    "This creature can't be blocked by creatures with power 2 or less."
  ]

def erraticVisionary : CardDef :=
  fromOracle [
    "Erratic Visionary",
    "{1}{U}",
    "Creature — Human Wizard",
    "1/3",
    "{1}{U}, {T}: Draw a card, then discard a card."
  ]

def finaleOfGlory : CardDef :=
  fromOracle [
    "Finale of Glory",
    "{X}{W}{W}",
    "Sorcery",
    "Create X 2/2 white Soldier creature tokens with vigilance. If X is 10 or more, also create X 4/4 white Angel creature tokens with flying and vigilance."
  ]

def fireUrchin : CardDef :=
  fromOracle [
    "Fire Urchin",
    "{1}{R}",
    "Creature — Elemental",
    "1/3",
    "Trample",
    "Whenever you cast an instant or sorcery spell, this creature gets +1/+0 until end of turn."
  ]

def firefistStriker : CardDef :=
  fromOracle [
    "Firefist Striker",
    "{1}{R}",
    "Creature — Human Soldier",
    "2/1",
    "Battalion — Whenever this creature and at least two other creatures attack, target creature can't block this turn."
  ]

def firemaneAvenger : CardDef :=
  fromOracle [
    "Firemane Avenger",
    "{2}{R}{W}",
    "Creature — Angel",
    "3/3",
    "Flying",
    "Battalion — Whenever this creature and at least two other creatures attack, this creature deals 3 damage to any target and you gain 3 life."
  ]

def firespout : CardDef :=
  fromOracle [
    "Firespout",
    "{2}{R/G}",
    "Sorcery",
    "Firespout deals 3 damage to each creature without flying if {R} was spent to cast this spell and 3 damage to each creature with flying if {G} was spent to cast this spell. (Do both if {R}{G} was spent.)"
  ]

def footlightFiend : CardDef :=
  fromOracle [
    "Footlight Fiend",
    "{B/R}",
    "Creature — Devil",
    "1/1",
    "When this creature dies, it deals 1 damage to any target."
  ]

def frenziedGorespawn : CardDef :=
  fromOracle [
    "Frenzied Gorespawn",
    "{3}{B}{R}",
    "Creature — Horror",
    "4/4",
    "When this creature enters, for each opponent, goad target creature that player controls. (Until your next turn, those creatures attack each combat if able and attack a player other than you if able.)",
    "Whenever one or more creatures attack one of your opponents, those creatures gain menace until end of turn."
  ]

def freshFacedRecruit : CardDef :=
  fromOracle [
    "Fresh-Faced Recruit",
    "{1}{R/W}",
    "Creature — Human Soldier",
    "2/1",
    "During your turn, this creature has first strike."
  ]

def frostburnWeird : CardDef :=
  fromOracle [
    "Frostburn Weird",
    "{U/R}{U/R}",
    "Creature — Weird",
    "1/4",
    "{U/R}: This creature gets +1/-1 until end of turn."
  ]

def fungalRebirth : CardDef :=
  fromOracle [
    "Fungal Rebirth",
    "{2}{G}",
    "Instant",
    "Return target permanent card from your graveyard to your hand. If a creature died this turn, create two 1/1 green Saproling creature tokens."
  ]

def furiousSpinesplitter : CardDef :=
  fromOracle [
    "Furious Spinesplitter",
    "{2}{R/G}{R/G}",
    "Creature — Ogre Warrior",
    "3/3",
    "Trample",
    "At the beginning of your end step, put a +1/+1 counter on this creature for each opponent who was dealt damage this turn."
  ]

def giftOfStrength : CardDef :=
  fromOracle [
    "Gift of Strength",
    "{1}{G}",
    "Instant",
    "Target creature gets +3/+3 and gains reach until end of turn."
  ]

def glorifierOfDusk : CardDef :=
  fromOracle [
    "Glorifier of Dusk",
    "{3}{W}{W}",
    "Creature — Vampire Soldier",
    "4/4",
    "Pay 2 life: This creature gains flying until end of turn.",
    "Pay 2 life: This creature gains vigilance until end of turn."
  ]

def goblinWizardry : CardDef :=
  fromOracle [
    "Goblin Wizardry",
    "{3}{R}",
    "Instant",
    "Create two 1/1 red Goblin Wizard creature tokens with prowess. (Whenever you cast a noncreature spell, they get +1/+1 until end of turn.)"
  ]

def godsWilling : CardDef :=
  fromOracle [
    "Gods Willing",
    "{W}",
    "Instant",
    "Target creature you control gains protection from the color of your choice until end of turn. (It can't be blocked, targeted, dealt damage, enchanted, or equipped by anything of that color.)",
    "Scry 1."
  ]

def golgariGuildmage : CardDef :=
  fromOracle [
    "Golgari Guildmage",
    "{B/G}{B/G}",
    "Creature — Elf Shaman",
    "2/2",
    "{4}{B}, Sacrifice a creature: Return target creature card from your graveyard to your hand.",
    "{4}{G}: Put a +1/+1 counter on target creature."
  ]

def gravelHideGoblin : CardDef :=
  fromOracle [
    "Gravel-Hide Goblin",
    "{1}{R}",
    "Creature — Goblin Shaman",
    "2/1",
    "{3}{G}: This creature gets +2/+2 until end of turn."
  ]

def gurmagSwiftwing : CardDef :=
  fromOracle [
    "Gurmag Swiftwing",
    "{1}{B}",
    "Creature — Bat",
    "1/2",
    "Flying, first strike, haste"
  ]

def hall : CardDef :=
  fromOracle [
    "Hall",
    "Land",
    "This land enters tapped.",
    "{T}: Add {R} or {W}.",
    "{4}, {T}: Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def havocJester : CardDef :=
  fromOracle [
    "Havoc Jester",
    "{4}{R}",
    "Creature — Devil",
    "5/5",
    "Whenever you sacrifice a permanent, this creature deals 1 damage to any target."
  ]

def headlinerScarlett : CardDef :=
  fromOracle [
    "Headliner Scarlett",
    "{3}{R}",
    "Legendary Creature — Human Warlock",
    "3/3",
    "Haste",
    "When Headliner Scarlett enters, creatures target player controls can't block this turn.",
    "At the beginning of your upkeep, exile the top card of your library face down. You may look at and play that card this turn."
  ]

def heliumSquirter : CardDef :=
  fromOracle [
    "Helium Squirter",
    "{4}{U}",
    "Creature — Beast Mutant",
    "0/0",
    "Graft 3 (This creature enters with three +1/+1 counters on it. Whenever another creature enters, you may move a +1/+1 counter from this creature onto it.)",
    "{1}: Target creature with a +1/+1 counter on it gains flying until end of turn."
  ]

def heraldOfIlharg : CardDef :=
  fromOracle [
    "Herald of Ilharg",
    "{2}{R}{G}",
    "Creature — Boar Beast",
    "3/3",
    "Trample",
    "Whenever you cast a creature spell, put two +1/+1 counters on this creature. If that spell has mana value 5 or greater, this creature deals damage equal to the number of counters on it to each opponent."
  ]

def hypersonicDragon : CardDef :=
  fromOracle [
    "Hypersonic Dragon",
    "{3}{U}{R}",
    "Creature — Dragon",
    "4/4",
    "Flying, haste",
    "You may cast sorcery spells as though they had flash. (You may cast them any time you could cast an instant.)"
  ]

def incriminatingImpetus : CardDef :=
  fromOracle [
    "Incriminating Impetus",
    "{2}{B/R}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, suspect enchanted creature. (It has menace and can't block.)",
    "Enchanted creature gets +2/+2 and is goaded. (It attacks each combat if able and attacks a player other than you if able.)"
  ]

def incubationIncongruity : CardDef :=
  fromOracle [
    "Incubation",
    "{G/U}",
    "Sorcery",
    "Look at the top five cards of your library. You may reveal a creature card from among them and put it into your hand. Put the rest on the bottom of your library in a random order.",
    "//SPLIT//",
    "Incongruity",
    "{1}{G}{U}",
    "Instant",
    "Exile target creature. That creature's controller creates a 3/3 green Frog Lizard creature token."
  ]

def infest : CardDef :=
  fromOracle [
    "Infest",
    "{1}{B}{B}",
    "Sorcery",
    "All creatures get -2/-2 until end of turn."
  ]

def integrityIntervention : CardDef :=
  fromOracle [
    "Integrity",
    "{R/W}",
    "Instant",
    "Target creature gets +2/+2 until end of turn.",
    "//SPLIT//",
    "Intervention",
    "{2}{R}{W}",
    "Instant",
    "Intervention deals 3 damage to any target and you gain 3 life."
  ]

def jeeringHomunculus : CardDef :=
  fromOracle [
    "Jeering Homunculus",
    "{1}{U}",
    "Creature — Homunculus",
    "0/4",
    "When this creature enters, you may goad target creature. (Until your next turn, that creature attacks each combat if able and attacks a player other than you if able.)"
  ]

def kitchen : CardDef :=
  fromOracle [
    "Kitchen",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G} or {U}.",
    "{4}, {T}: Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def kraulHarpooner : CardDef :=
  fromOracle [
    "Kraul Harpooner",
    "{1}{G}",
    "Creature — Insect Warrior",
    "3/2",
    "Reach",
    "Undergrowth — When this creature enters, choose up to one target creature you don't control with flying. This creature gets +X/+0 until end of turn, where X is the number of creature cards in your graveyard, then you may have this creature fight that creature."
  ]

def kraulWarrior : CardDef :=
  fromOracle [
    "Kraul Warrior",
    "{1}{G}",
    "Creature — Insect Warrior",
    "2/2",
    "{5}{G}: This creature gets +3/+3 until end of turn."
  ]

def kronchWrangler : CardDef :=
  fromOracle [
    "Kronch Wrangler",
    "{1}{G}",
    "Creature — Human Warrior",
    "2/1",
    "Trample",
    "Whenever a creature you control with power 4 or greater enters, put a +1/+1 counter on this creature."
  ]

def laviniaOfTheTenth : CardDef :=
  fromOracle [
    "Lavinia of the Tenth",
    "{3}{W}{U}",
    "Legendary Creature — Human Soldier",
    "4/4",
    "Protection from red",
    "When Lavinia enters, detain each nonland permanent your opponents control with mana value 4 or less. (Until your next turn, those permanents can't attack or block and their activated abilities can't be activated.)"
  ]

def laviniaFoilToConspiracy : CardDef :=
  fromOracle [
    "Lavinia, Foil to Conspiracy",
    "{1}{W/U}{W/U}",
    "Legendary Creature — Human Detective",
    "2/3",
    "Vigilance",
    "Whenever you cast your second spell each turn, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "{T}: Add {C}{C}. Activate only during an opponent's turn."
  ]

def lawRuneEnforcer : CardDef :=
  fromOracle [
    "Law-Rune Enforcer",
    "{W}",
    "Creature — Human Soldier",
    "1/2",
    "{1}, {T}: Tap target creature with mana value 2 or greater."
  ]

def leapfrog : CardDef :=
  fromOracle [
    "Leapfrog",
    "{2}{U}",
    "Creature — Frog",
    "3/1",
    "This creature has flying as long as you've cast an instant or sorcery spell this turn."
  ]

def library : CardDef :=
  fromOracle [
    "Library",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U} or {R}.",
    "{4}, {T}: Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def livingLightning : CardDef :=
  fromOracle [
    "Living Lightning",
    "{3}{R}",
    "Creature — Elemental Shaman",
    "3/2",
    "When this creature dies, return target instant or sorcery card from your graveyard to your hand."
  ]

def lonisGeneticsExpert : CardDef :=
  fromOracle [
    "Lonis, Genetics Expert",
    "{1}{G/U}{G/U}",
    "Legendary Creature — Snake Elf Detective",
    "1/2",
    "Evolve (Whenever a creature you control enters, if that creature has greater power or toughness than this creature, put a +1/+1 counter on this creature.)",
    "Whenever one or more +1/+1 counters are put on Lonis, investigate that many times.",
    "Whenever you sacrifice a Clue, put a +1/+1 counter on another target creature you control."
  ]

def lounge : CardDef :=
  fromOracle [
    "Lounge",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B} or {G}.",
    "{4}, {T}: Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def masterBiomancer : CardDef :=
  fromOracle [
    "Master Biomancer",
    "{2}{G}{U}",
    "Creature — Elf Wizard",
    "2/4",
    "Each other creature you control enters with a number of additional +1/+1 counters on it equal to this creature's power and as a Mutant in addition to its other types."
  ]

def mastermindPlum : CardDef :=
  fromOracle [
    "Mastermind Plum",
    "{2}{B}",
    "Legendary Creature — Human Wizard",
    "2/2",
    "Whenever Mastermind Plum attacks, exile up to one target card from a graveyard. If an artifact card was exiled this way, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Whenever you cast a spell, if mana from a Treasure was spent to cast it, you draw a card and you lose 1 life."
  ]

def mausoleumTurnkey : CardDef :=
  fromOracle [
    "Mausoleum Turnkey",
    "{3}{B}",
    "Creature — Ogre Rogue",
    "3/2",
    "When this creature enters, return target creature card of an opponent's choice from your graveyard to your hand."
  ]

def memoryVampire : CardDef :=
  fromOracle [
    "Memory Vampire",
    "{4}{U}{B}",
    "Creature — Vampire Detective",
    "4/4",
    "Flying",
    "Whenever this creature deals combat damage to a player, any number of target players each mill that many cards. Then you may collect evidence 9. When you do, you may cast target nonland card from defending player's graveyard without paying its mana cost."
  ]

def mightyLeap : CardDef :=
  fromOracle [
    "Mighty Leap",
    "{1}{W}",
    "Instant",
    "Target creature gets +2/+2 and gains flying until end of turn."
  ]

def nissasJudgment : CardDef :=
  fromOracle [
    "Nissa's Judgment",
    "{4}{G}",
    "Sorcery",
    "Support 2. (Put a +1/+1 counter on each of up to two target creatures.)",
    "Choose up to one target creature an opponent controls. Each creature you control with a +1/+1 counter on it deals damage equal to its power to that creature."
  ]

def ordruunMentor : CardDef :=
  fromOracle [
    "Ordruun Mentor",
    "{2}{R/W}",
    "Creature — Minotaur Soldier",
    "3/2",
    "Mentor (Whenever this creature attacks, put a +1/+1 counter on target attacking creature with lesser power.)",
    "Whenever you attack a player, target creature that's attacking that player gains first strike until end of turn."
  ]

def orneryGoblin : CardDef :=
  fromOracle [
    "Ornery Goblin",
    "{1}{R}",
    "Creature — Goblin Warrior",
    "2/1",
    "Whenever this creature blocks or becomes blocked by a creature, this creature deals 1 damage to that creature."
  ]

def orzhovGuildmage : CardDef :=
  fromOracle [
    "Orzhov Guildmage",
    "{W/B}{W/B}",
    "Creature — Human Wizard",
    "2/2",
    "{2}{W}: Target player gains 1 life.",
    "{2}{B}: Each player loses 1 life."
  ]

def orzhovRacketeers : CardDef :=
  fromOracle [
    "Orzhov Racketeers",
    "{4}{B}",
    "Creature — Human Rogue",
    "3/2",
    "Whenever this creature deals combat damage to a player, that player discards a card.",
    "Afterlife 2 (When this creature dies, create two 1/1 white and black Spirit creature tokens with flying.)"
  ]

def oust : CardDef :=
  fromOracle [
    "Oust",
    "{W}",
    "Sorcery",
    "Put target creature into its owner's library second from the top. Its controller gains 3 life."
  ]

def passwallAdept : CardDef :=
  fromOracle [
    "Passwall Adept",
    "{1}{U}",
    "Creature — Human Wizard",
    "1/3",
    "{2}{U}: Target creature can't be blocked this turn."
  ]

def pitFight : CardDef :=
  fromOracle [
    "Pit Fight",
    "{1}{R/G}",
    "Instant",
    "Target creature you control fights another target creature. (Each deals damage equal to its power to the other.)"
  ]

def pitilessGorgon : CardDef :=
  fromOracle [
    "Pitiless Gorgon",
    "{1}{B/G}{B/G}",
    "Creature — Gorgon",
    "2/2",
    "Deathtouch"
  ]

def portalManipulator : CardDef :=
  fromOracle [
    "Portal Manipulator",
    "{2}{W/U}{W/U}",
    "Creature — Human Wizard",
    "3/2",
    "Flash",
    "When this creature enters during the declare attackers step, choose target player and any number of target attacking creatures their opponents control. Those creatures are now attacking that player."
  ]

def predatoryImpetus : CardDef :=
  fromOracle [
    "Predatory Impetus",
    "{4}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +3/+3, must be blocked if able, and is goaded. (It attacks each combat if able and attacks a player other than you if able.)"
  ]

def psychicImpetus : CardDef :=
  fromOracle [
    "Psychic Impetus",
    "{2}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 and is goaded. (It attacks each combat if able and attacks a player other than you if able.)",
    "Whenever enchanted creature attacks, you scry 2."
  ]

def pyrewildShaman : CardDef :=
  fromOracle [
    "Pyrewild Shaman",
    "{2}{R}",
    "Creature — Goblin Shaman",
    "3/1",
    "Bloodrush — {1}{R}, Discard this card: Target attacking creature gets +3/+1 until end of turn.",
    "Whenever one or more creatures you control deal combat damage to a player, if this card is in your graveyard, you may pay {3}. If you do, return this card to your hand."
  ]

def rakdosShredFreak : CardDef :=
  fromOracle [
    "Rakdos Shred-Freak",
    "{B/R}{B/R}",
    "Creature — Human Berserker",
    "2/1",
    "Haste"
  ]

def rakdosTrumpeter : CardDef :=
  fromOracle [
    "Rakdos Trumpeter",
    "{1}{B}",
    "Creature — Human Shaman",
    "1/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "{3}{R}: This creature gets +2/+0 until end of turn."
  ]

def rakdosTheShowstopper : CardDef :=
  fromOracle [
    "Rakdos, the Showstopper",
    "{4}{B}{R}",
    "Legendary Creature — Demon",
    "6/6",
    "Flying, trample",
    "When Rakdos enters, flip a coin for each creature that isn't a Demon, Devil, or Imp. Destroy each creature whose coin comes up tails."
  ]

def rallyToBattle : CardDef :=
  fromOracle [
    "Rally to Battle",
    "{3}{W}",
    "Instant",
    "Creatures you control get +1/+3 until end of turn. Untap them."
  ]

def reduceToAshes : CardDef :=
  fromOracle [
    "Reduce to Ashes",
    "{4}{R}",
    "Sorcery",
    "Reduce to Ashes deals 5 damage to target creature. If that creature would die this turn, exile it instead."
  ]

def repeal : CardDef :=
  fromOracle [
    "Repeal",
    "{X}{U}",
    "Instant",
    "Return target nonland permanent with mana value X to its owner's hand.",
    "Draw a card."
  ]

def rescuerSphinx : CardDef :=
  fromOracle [
    "Rescuer Sphinx",
    "{2}{U}{U}",
    "Creature — Sphinx",
    "3/2",
    "Flying",
    "As this creature enters, you may return a nonland permanent you control to its owner's hand. If you do, this creature enters with a +1/+1 counter on it."
  ]

def resonanceTechnician : CardDef :=
  fromOracle [
    "Resonance Technician",
    "{3}{U/R}{U/R}",
    "Creature — Weird Detective",
    "4/4",
    "Flying",
    "When this creature enters, you may discard a card. If you do, investigate twice.",
    "{T}, Tap X untapped artifacts you control: Copy target instant or sorcery spell you control with mana value X. You may choose new targets for the copy."
  ]

def ribbonsOfNight : CardDef :=
  fromOracle [
    "Ribbons of Night",
    "{4}{B}",
    "Sorcery",
    "Ribbons of Night deals 4 damage to target creature and you gain 4 life. If {U} was spent to cast this spell, draw a card."
  ]

def ripscalePredator : CardDef :=
  fromOracle [
    "Ripscale Predator",
    "{4}{R}{R}",
    "Creature — Dinosaur",
    "6/5",
    "Menace (This creature can't be blocked except by two or more creatures.)"
  ]

def roamingGhostlight : CardDef :=
  fromOracle [
    "Roaming Ghostlight",
    "{3}{U}{U}",
    "Creature — Spirit",
    "3/2",
    "Flying",
    "When this creature enters, return up to one target non-Spirit creature to its owner's hand."
  ]

def rocCharger : CardDef :=
  fromOracle [
    "Roc Charger",
    "{2}{W}",
    "Creature — Bird",
    "1/3",
    "Flying",
    "Whenever this creature attacks, target attacking creature without flying gains flying until end of turn."
  ]

def roofstalkerWight : CardDef :=
  fromOracle [
    "Roofstalker Wight",
    "{1}{B}",
    "Creature — Zombie",
    "2/1",
    "{1}{U}: This creature gains flying until end of turn."
  ]

def rootbornDefenses : CardDef :=
  fromOracle [
    "Rootborn Defenses",
    "{2}{W}",
    "Instant",
    "Populate. Creatures you control gain indestructible until end of turn. (To populate, create a token that's a copy of a creature token you control.)"
  ]

def sagesRowSavant : CardDef :=
  fromOracle [
    "Sage's Row Savant",
    "{1}{U}",
    "Creature — Vedalken Wizard",
    "2/1",
    "When this creature enters, scry 2."
  ]

def sauroformHybrid : CardDef :=
  fromOracle [
    "Sauroform Hybrid",
    "{1}{G}",
    "Creature — Human Lizard Warrior",
    "2/2",
    "{4}{G}{G}: Adapt 4. (If this creature has no +1/+1 counters on it, put four +1/+1 counters on it.)"
  ]

def scuttlegator : CardDef :=
  fromOracle [
    "Scuttlegator",
    "{4}{G/U}{G/U}",
    "Creature — Crab Turtle Crocodile",
    "6/6",
    "Defender",
    "{6}{G/U}{G/U}: Adapt 3. (If this creature has no +1/+1 counters on it, put three +1/+1 counters on it.)",
    "As long as this creature has a +1/+1 counter on it, it can attack as though it didn't have defender."
  ]

def scuttlingSentinel : CardDef :=
  fromOracle [
    "Scuttling Sentinel",
    "{1}{G/U}{G/U}",
    "Creature — Crab Elf",
    "3/2",
    "Flash",
    "Vigilance",
    "When this creature enters, put a +1/+1 counter on another target creature you control. Until end of turn, that creature becomes a blue Crab in addition to its other types and gains hexproof. (It can't be the target of spells or abilities your opponents control.)"
  ]

def secretPassage : CardDef :=
  fromOracle [
    "Secret Passage",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U} or {B}.",
    "{4}, {T}: Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def selesnyaGuildmage : CardDef :=
  fromOracle [
    "Selesnya Guildmage",
    "{G/W}{G/W}",
    "Creature — Elf Wizard",
    "2/2",
    "{3}{G}: Create a 1/1 green Saproling creature token.",
    "{3}{W}: Creatures you control get +1/+1 until end of turn."
  ]

def selesnyaSanctuary : CardDef :=
  fromOracle [
    "Selesnya Sanctuary",
    "Land",
    "This land enters tapped.",
    "When this land enters, return a land you control to its owner's hand.",
    "{T}: Add {G}{W}."
  ]

def sellerOfSongbirds : CardDef :=
  fromOracle [
    "Seller of Songbirds",
    "{2}{W}",
    "Creature — Human",
    "1/2",
    "When this creature enters, create a 1/1 white Bird creature token with flying."
  ]

def senatorPeacock : CardDef :=
  fromOracle [
    "Senator Peacock",
    "{3}{U}{U}",
    "Legendary Creature — Human Advisor",
    "3/4",
    "Artifacts you control are Clues in addition to their other types and have \"{2}, Sacrifice this artifact: Draw a card.\"",
    "Whenever you sacrifice a Clue, target creature can't be blocked this turn."
  ]

def seraphOfTheScales : CardDef :=
  fromOracle [
    "Seraph of the Scales",
    "{2}{W}{B}",
    "Creature — Angel",
    "4/3",
    "Flying",
    "{W}: This creature gains vigilance until end of turn.",
    "{B}: This creature gains deathtouch until end of turn.",
    "Afterlife 2 (When this creature dies, create two 1/1 white and black Spirit creature tokens with flying.)"
  ]

def skitterEel : CardDef :=
  fromOracle [
    "Skitter Eel",
    "{3}{U}",
    "Creature — Fish Crab",
    "3/3",
    "{2}{U}: Adapt 2. (If this creature has no +1/+1 counters on it, put two +1/+1 counters on it.)"
  ]

def slipOutTheBack : CardDef :=
  fromOracle [
    "Slip Out the Back",
    "{U}",
    "Instant",
    "Put a +1/+1 counter on target creature. It phases out. (Treat it and anything attached to it as though they don't exist until its controller's next turn.)"
  ]

def sludgeTitan : CardDef :=
  fromOracle [
    "Sludge Titan",
    "{4}{B/G}{B/G}",
    "Creature — Zombie Giant",
    "6/6",
    "Trample",
    "Whenever this creature enters or attacks, mill five cards. You may put a creature card and/or a land card from among them into your hand."
  ]

def snakeform : CardDef :=
  fromOracle [
    "Snakeform",
    "{2}{G/U}",
    "Instant",
    "Until end of turn, target creature loses all abilities and becomes a green Snake with base power and toughness 1/1.",
    "Draw a card."
  ]

def snowDay : CardDef :=
  fromOracle [
    "Snow Day",
    "{4}{U}{U}",
    "Instant",
    "Tap up to two target creatures. Those creatures don't untap during their controller's next untap step.",
    "Draw two cards, then discard a card."
  ]

def spawnOfMayhem : CardDef :=
  fromOracle [
    "Spawn of Mayhem",
    "{2}{B}{B}",
    "Creature — Demon",
    "4/4",
    "Spectacle {1}{B}{B} (You may cast this spell for its spectacle cost rather than its mana cost if an opponent lost life this turn.)",
    "Flying, trample",
    "At the beginning of your upkeep, this creature deals 1 damage to each player. Then if you have 10 or less life, put a +1/+1 counter on this creature."
  ]

def stampedeSurfer : CardDef :=
  fromOracle [
    "Stampede Surfer",
    "{3}{R/G}{R/G}",
    "Creature — Human Warrior",
    "4/4",
    "Haste",
    "Whenever this creature attacks, for each opponent, you create a 2/2 green Boar creature token that's tapped and attacking that opponent."
  ]

def statusStatue : CardDef :=
  fromOracle [
    "Status",
    "{B/G}",
    "Instant",
    "Target creature gets +1/+1 and gains deathtouch until end of turn.",
    "//SPLIT//",
    "Statue",
    "{2}{B}{G}",
    "Instant",
    "Destroy target artifact, creature, or enchantment."
  ]

def steepleCreeper : CardDef :=
  fromOracle [
    "Steeple Creeper",
    "{2}{G}",
    "Creature — Frog Snake",
    "4/2",
    "{3}{U}: This creature gains flying until end of turn."
  ]

def stormbloodBerserker : CardDef :=
  fromOracle [
    "Stormblood Berserker",
    "{1}{R}",
    "Creature — Human Berserker",
    "1/1",
    "Bloodthirst 2 (If an opponent was dealt damage this turn, this creature enters with two +1/+1 counters on it.)",
    "Menace (This creature can't be blocked except by two or more creatures.)"
  ]

def streetSpasm : CardDef :=
  fromOracle [
    "Street Spasm",
    "{X}{R}",
    "Instant",
    "Street Spasm deals X damage to target creature without flying you don't control.",
    "Overload {X}{X}{R}{R} (You may cast this spell for its overload cost. If you do, change \"target\" in its text to \"each.\")"
  ]

def study : CardDef :=
  fromOracle [
    "Study",
    "Land",
    "This land enters tapped.",
    "{T}: Add {W} or {U}.",
    "{4}, {T}: Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def stuntDouble : CardDef :=
  fromOracle [
    "Stunt Double",
    "{3}{U}",
    "Creature — Shapeshifter",
    "0/0",
    "Flash",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

def sumalaRumblers : CardDef :=
  fromOracle [
    "Sumala Rumblers",
    "{2}{G/W}{G/W}",
    "Creature — Wurm",
    "*/4",
    "Sumala Rumblers's power is equal to the number of creatures you control.",
    "Myriad (Whenever this creature attacks, for each opponent other than defending player, you may create a token copy that's tapped and attacking that player or a planeswalker they control. Exile the tokens at end of combat.)"
  ]

def suppressorSkyguard : CardDef :=
  fromOracle [
    "Suppressor Skyguard",
    "{2}{W}{U}",
    "Creature — Human Knight",
    "2/4",
    "Flying",
    "Whenever a player attacks you, if that player has another opponent who isn't being attacked, prevent all combat damage that would be dealt to you this combat."
  ]

def syndicOfTithes : CardDef :=
  fromOracle [
    "Syndic of Tithes",
    "{1}{W}",
    "Creature — Human Cleric",
    "2/2",
    "Extort (Whenever you cast a spell, you may pay {W/B}. If you do, each opponent loses 1 life and you gain that much life.)"
  ]

def syndicateEnforcer : CardDef :=
  fromOracle [
    "Syndicate Enforcer",
    "{3}{B}",
    "Creature — Human Rogue",
    "3/2",
    "Extort (Whenever you cast a spell, you may pay {W/B}. If you do, each opponent loses 1 life and you gain that much life.)"
  ]

def syndicateHeavy : CardDef :=
  fromOracle [
    "Syndicate Heavy",
    "{2}{W/B}{W/B}",
    "Creature — Giant Rogue",
    "4/4",
    "Extort (Whenever you cast a spell, you may pay {W/B}. If you do, each opponent loses 1 life and you gain that much life.)",
    "At the beginning of each end step, if you gained 4 or more life this turn, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def syndicateMessenger : CardDef :=
  fromOracle [
    "Syndicate Messenger",
    "{3}{W}",
    "Creature — Bird",
    "2/3",
    "Flying",
    "Afterlife 1 (When this creature dies, create a 1/1 white and black Spirit creature token with flying.)"
  ]

def tandemTactics : CardDef :=
  fromOracle [
    "Tandem Tactics",
    "{1}{W}",
    "Instant",
    "Up to two target creatures each get +1/+2 until end of turn. You gain 2 life."
  ]

def territorialBoar : CardDef :=
  fromOracle [
    "Territorial Boar",
    "{1}{G}",
    "Creature — Boar",
    "2/2",
    "Whenever a creature you control with power 4 or greater enters, this creature gets +1/+1 and gains vigilance until end of turn."
  ]

def thrashingMossdog : CardDef :=
  fromOracle [
    "Thrashing Mossdog",
    "{3}{G}",
    "Creature — Plant Dog",
    "3/3",
    "Reach (This creature can block creatures with flying.)",
    "Scavenge {4}{G}{G} ({4}{G}{G}, Exile this card from your graveyard: Put a number of +1/+1 counters equal to this card's power on target creature. Scavenge only as a sorcery.)"
  ]

def thunderDrake : CardDef :=
  fromOracle [
    "Thunder Drake",
    "{3}{U}",
    "Creature — Elemental Drake",
    "2/3",
    "Flying",
    "Whenever you cast your second spell each turn, put a +1/+1 counter on this creature."
  ]

def tithebearerGiant : CardDef :=
  fromOracle [
    "Tithebearer Giant",
    "{5}{B}",
    "Creature — Giant Warrior",
    "4/5",
    "When this creature enters, you draw a card and you lose 1 life."
  ]

def toweringThunderfist : CardDef :=
  fromOracle [
    "Towering Thunderfist",
    "{4}{R}",
    "Creature — Giant Soldier",
    "4/4",
    "{W}: This creature gains vigilance until end of turn."
  ]

def transluminant : CardDef :=
  fromOracle [
    "Transluminant",
    "{1}{G}",
    "Creature — Dryad Shaman",
    "2/2",
    "{W}, Sacrifice this creature: Create a 1/1 white Spirit creature token with flying at the beginning of the next end step."
  ]

def tribuneOfRot : CardDef :=
  fromOracle [
    "Tribune of Rot",
    "{1}{B/G}{B/G}",
    "Creature — Elf Shaman",
    "3/3",
    "Whenever this creature attacks, mill two cards. For each creature card milled this way, create a 1/1 green Saproling creature token."
  ]

def trostaniDiscordant : CardDef :=
  fromOracle [
    "Trostani Discordant",
    "{3}{G}{W}",
    "Legendary Creature — Dryad",
    "1/4",
    "Other creatures you control get +1/+1.",
    "When Trostani enters, create two 1/1 white Soldier creature tokens with lifelink.",
    "At the beginning of your end step, each player gains control of all creatures they own."
  ]

def trustedPegasus : CardDef :=
  fromOracle [
    "Trusted Pegasus",
    "{2}{W}",
    "Creature — Pegasus",
    "2/2",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "Whenever this creature attacks, target attacking creature without flying gains flying until end of turn."
  ]

def turnToFrog : CardDef :=
  fromOracle [
    "Turn to Frog",
    "{1}{U}",
    "Instant",
    "Until end of turn, target creature loses all abilities and becomes a blue Frog with base power and toughness 1/1."
  ]

def turnToMist : CardDef :=
  fromOracle [
    "Turn to Mist",
    "{1}{W/U}",
    "Instant",
    "Exile target creature. Return that card to the battlefield under its owner's control at the beginning of the next end step."
  ]

def turretOgre : CardDef :=
  fromOracle [
    "Turret Ogre",
    "{3}{R}",
    "Creature — Ogre Warrior",
    "4/3",
    "Reach (This creature can block creatures with flying.)",
    "When this creature enters, if you control another creature with power 4 or greater, this creature deals 2 damage to each opponent."
  ]

def twilightPanther : CardDef :=
  fromOracle [
    "Twilight Panther",
    "{W}",
    "Creature — Cat Spirit",
    "1/2",
    "{B}: This creature gains deathtouch until end of turn."
  ]

def undercoverButler : CardDef :=
  fromOracle [
    "Undercover Butler",
    "{2}{U/B}",
    "Creature — Human Rogue",
    "2/3",
    "Whenever this creature attacks the player with the most life or tied for most life, it can't be blocked this turn."
  ]

def underrealmLich : CardDef :=
  fromOracle [
    "Underrealm Lich",
    "{3}{B}{G}",
    "Creature — Zombie Elf Shaman",
    "4/3",
    "If you would draw a card, instead look at the top three cards of your library, then put one into your hand and the rest into your graveyard.",
    "Pay 4 life: This creature gains indestructible until end of turn. Tap it."
  ]

def unrulyKrasis : CardDef :=
  fromOracle [
    "Unruly Krasis",
    "{1}{G}{U}",
    "Creature — Shark Octopus Lizard",
    "4/4",
    "Trample",
    "Whenever this creature attacks, you may have the base power and toughness of another target creature you control become X/X until end of turn, where X is this creature's power.",
    "{3}{G}{U}: Adapt 3. (If this creature has no +1/+1 counters on it, put three +1/+1 counters on it.)"
  ]

def urbisProtector : CardDef :=
  fromOracle [
    "Urbis Protector",
    "{4}{W}{W}",
    "Creature — Human Cleric",
    "1/1",
    "When this creature enters, create a 4/4 white Angel creature token with flying."
  ]

def utvaraScalper : CardDef :=
  fromOracle [
    "Utvara Scalper",
    "{1}{R}",
    "Creature — Goblin Scout",
    "1/2",
    "Flying",
    "This creature attacks each combat if able."
  ]

def vernadiShieldmate : CardDef :=
  fromOracle [
    "Vernadi Shieldmate",
    "{1}{G/W}",
    "Creature — Human Soldier",
    "2/2",
    "Vigilance"
  ]

def vindictiveVampire : CardDef :=
  fromOracle [
    "Vindictive Vampire",
    "{3}{B}",
    "Creature — Vampire",
    "2/3",
    "Whenever another creature you control dies, this creature deals 1 damage to each opponent and you gain 1 life."
  ]

def vinesOfTheRecluse : CardDef :=
  fromOracle [
    "Vines of the Recluse",
    "{G}",
    "Instant",
    "Target creature gets +1/+2 and gains reach until end of turn. Untap it. (A creature with reach can block creatures with flying.)"
  ]

def vizkopaVampire : CardDef :=
  fromOracle [
    "Vizkopa Vampire",
    "{2}{W/B}",
    "Creature — Vampire",
    "3/1",
    "Lifelink"
  ]

def warScreecher : CardDef :=
  fromOracle [
    "War Screecher",
    "{1}{W}",
    "Creature — Bird",
    "1/3",
    "Flying",
    "{5}{W}, {T}: Other creatures you control get +1/+1 until end of turn."
  ]

def watcherInTheMist : CardDef :=
  fromOracle [
    "Watcher in the Mist",
    "{3}{U}{U}",
    "Creature — Spirit",
    "3/4",
    "Flying",
    "When this creature enters, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def whisperAgent : CardDef :=
  fromOracle [
    "Whisper Agent",
    "{1}{U/B}{U/B}",
    "Creature — Human Rogue",
    "3/2",
    "Flash",
    "When this creature enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def wildsize : CardDef :=
  fromOracle [
    "Wildsize",
    "{2}{G}",
    "Instant",
    "Target creature gets +2/+2 and gains trample until end of turn.",
    "Draw a card."
  ]

def wildwoodPatrol : CardDef :=
  fromOracle [
    "Wildwood Patrol",
    "{2}{G}",
    "Creature — Centaur Scout",
    "4/2",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def wojekBodyguard : CardDef :=
  fromOracle [
    "Wojek Bodyguard",
    "{2}{R}",
    "Creature — Human Soldier",
    "3/3",
    "Mentor (Whenever this creature attacks, put a +1/+1 counter on target attacking creature with lesser power.)",
    "This creature can't attack or block alone."
  ]

def yevasForcemage : CardDef :=
  fromOracle [
    "Yeva's Forcemage",
    "{2}{G}",
    "Creature — Elf Shaman",
    "2/2",
    "When this creature enters, target creature gets +2/+2 until end of turn."
  ]

def ravnicaClueEditionCards : Array CardDef := #[
  aegisOfTheLegion, affectionateIndrik, afterlifeInsurance, ajanisPridemate,
  amzuSwarmsHunger, angelOfVitality, apothecaryWhite, azoriusArrester,
  azoriusChancery, azoriusGuildgate, azoriusJusticiar, azoriusSignet,
  ballroom, bandTogether, basilicaScreecher, battlefrontKrushok,
  beastWhisperer, billiardRoom, bladeJuggler, bloodCrypt,
  borosGarrison, borosGuildgate, borosSignet, borosStrikeCaptain,
  breedingPool, candlestick, carnageInterpreter, chainwhipCyclops,
  challengerTroll, chemistersInsight, clanDefiance, cloudkinSeer,
  codeOfConstraint, colossalMajesty, commanderMustard, conclaveEvangelist,
  conclaveTribunal, conservatory, consider, coordinatedAssault,
  corporealProjection, corpseChurn, cosmotronicWave, councilsJudgment,
  covetousElegy, curseOfChains, daggerCaster, daggerclawImp,
  deadbridgeChant, deadlyDispute, deadlyRiposte, dealGoneBad,
  deposeDeploy, deputizedProtester, dimirAqueduct, dimirGuildgate,
  dimirGuildmage, dimirSignet, dimirStrandcatcher, diningRoom,
  directCurrent, discoveryDispersal, doomedTraveler, duskmantleSeer,
  duskshellCrawler, ecstaticElectromancer, emissaryGreen, enforcerGriffin,
  enragedCeratok, erraticVisionary, finaleOfGlory, fireUrchin,
  firefistStriker, firemaneAvenger, firespout, fleshbagMarauder,
  footlightFiend, forbiddenAlchemy, forest, frenziedGoblin,
  frenziedGorespawn, freshFacedRecruit, frostburnWeird, fungalRebirth,
  furiousSpinesplitter, giantAdephage, giftOfStrength, glorifierOfDusk,
  goblinWizardry, godlessShrine, godsWilling, golgariGuildgate,
  golgariGuildmage, golgariRotFarm, golgariSignet, gorgingVulture,
  gravelHideGoblin, gruulGuildgate, gruulSignet, gruulTurf,
  gurmagSwiftwing, hall, hallowedFountain, havocJester,
  headlinerScarlett, heliumSquirter, heraldOfIlharg, hydroidKrasis,
  hypersonicDragon, incriminatingImpetus, incubationIncongruity, infest,
  integrityIntervention, island, ivyLaneDenizen, izzetBoilerworks,
  izzetGuildgate, izzetSignet, jeeringHomunculus, kitchen,
  knife, kraulHarpooner, kraulWarrior, krenkosCommand,
  kronchWrangler, laviniaFoilToConspiracy, laviniaOfTheTenth, lawRuneEnforcer,
  leadPipe, leapfrog, library, lightUpTheStage,
  lightningBolt, livingLightning, lonisGeneticsExpert, lounge,
  martialImpetus, maskedBlackguard, masterBiomancer, mastermindPlum,
  mausoleumTurnkey, memoryVampire, mightyLeap, mountain,
  nissasJudgment, ordruunMentor, orneryGoblin, orzhovBasilica,
  orzhovGuildgate, orzhovGuildmage, orzhovRacketeers, orzhovSignet,
  oust, overcome, overgrownTomb, owlFamiliar,
  parasiticImpetus, parhelionPatrol, passwallAdept, pitFight,
  pitilessGorgon, plains, portalManipulator, predatoryImpetus,
  psychicImpetus, pyrewildShaman, rakdosCarnarium, rakdosGuildgate,
  rakdosShredFreak, rakdosSignet, rakdosTheShowstopper, rakdosTrumpeter,
  rallyToBattle, rapidHybridization, reduceToAshes, repeal,
  rescuerSphinx, resonanceTechnician, ribbonsOfNight, ripscalePredator,
  roamingGhostlight, rocCharger, roofstalkerWight, rootbornDefenses,
  rope, sacredFoundry, sagesRowSavant, sauroformHybrid,
  scuttlegator, scuttlingSentinel, secretPassage, selesnyaGuildgate,
  selesnyaGuildmage, selesnyaSanctuary, selesnyaSignet, sellerOfSongbirds,
  senatorPeacock, seraphOfTheScales, shinyImpetus, simicGrowthChamber,
  simicGuildgate, simicSignet, skitterEel, slipOutTheBack,
  sludgeTitan, snakeform, snowDay, spawnOfMayhem,
  spellgorgerWeird, stampedeSurfer, statusStatue, steamVents,
  steepleCreeper, stompingGround, stormbloodBerserker, streetSpasm,
  study, stuntDouble, sumalaRumblers, sunhomeStalwart,
  suppressorSkyguard, supremeVerdict, swamp, syndicOfTithes,
  syndicateEnforcer, syndicateHeavy, syndicateMessenger, tandemTactics,
  templeGarden, territorialBoar, thiefOfSanity, thrashingMossdog,
  thrivingBluff, thrivingGrove, thrivingHeath, thrivingIsle,
  thrivingMoor, thunderDrake, tithebearerGiant, toweringThunderfist,
  transluminant, tribuneOfRot, trostaniDiscordant, trustedPegasus,
  turnToFrog, turnToMist, turretOgre, twilightPanther,
  undercoverButler, underrealmLich, unrulyKrasis, urbisProtector,
  utvaraScalper, venomousHierophant, vernadiShieldmate, vernalSovereign,
  vindictiveVampire, vinesOfTheRecluse, vizkopaVampire, warScreecher,
  watcherInTheMist, wateryGrave, whisperAgent, wildsize,
  wildwoodPatrol, wojekBodyguard, wrench, yevasForcemage
]

end Mtg.Engine.Catalog
