import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.Duskmourn
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.Fallout
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.LorwynEclipsed
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionBreakingNews
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.RavnicaRemastered
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Wilds of Eldraine Commander catalog

Oracle characteristics for every unique playable card in *Wilds of
Eldraine Commander* (WOC). Each new card is defined by its official Gatherer
Oracle text, and every rules line is modeled: no card keeps a line
as printed text. Reprints already defined in earlier catalog modules
are reused directly.

Source: Gatherer set `WOC` (https://gatherer.wizards.com/sets/WOC; 172 English
entries deduplicating to 143 unique playable Oracle cards: 65 new cards,
plus 78 reprints).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def alelaCunningConqueror : CardDef :=
  fromOracle [
    "Alela, Cunning Conqueror",
    "{2}{U}{B}",
    "Legendary Creature — Faerie Warlock",
    "2/4",
    "Flying",
    "Whenever you cast your first spell during each opponent's turn, create a 1/1 black Faerie Rogue creature token with flying.",
    "Whenever one or more Faeries you control deal combat damage to a player, goad target creature that player controls."
  ]

def ancestralMask : CardDef :=
  fromOracle [
    "Ancestral Mask",
    "{2}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 for each other enchantment on the battlefield."
  ]

def archmageOfEchoes : CardDef :=
  fromOracle [
    "Archmage of Echoes",
    "{4}{U}",
    "Creature — Faerie Wizard",
    "4/4",
    "Flying, ward {2}",
    "Whenever you cast a Faerie or Wizard permanent spell, copy it. (The copy becomes a token.)"
  ]

def auraGnarlid : CardDef :=
  fromOracle [
    "Aura Gnarlid",
    "{2}{G}",
    "Creature — Beast",
    "2/2",
    "Creatures with power less than this creature's power can't block it.",
    "This creature gets +1/+1 for each Aura on the battlefield."
  ]

def bearUmbra : CardDef :=
  fromOracle [
    "Bear Umbra",
    "{2}{G}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 and has \"Whenever this creature attacks, untap all lands you control.\"",
    "Umbra armor (If enchanted creature would be destroyed, instead remove all damage from it and destroy this Aura.)"
  ]

def blightwingBandit : CardDef :=
  fromOracle [
    "Blightwing Bandit",
    "{3}{B}",
    "Creature — Faerie Rogue",
    "2/2",
    "Flying, deathtouch",
    "Whenever you cast your first spell during each opponent's turn, look at the top card of that player's library, then exile it face down. You may play that card for as long as it remains exiled, and mana of any type can be spent to cast it."
  ]

def brenardGingerSculptor : CardDef :=
  fromOracle [
    "Brenard, Ginger Sculptor",
    "{1}{G}{W}{U}",
    "Legendary Creature — Human Artificer",
    "3/3",
    "Each creature you control that's a Food or a Golem gets +2/+2 and has trample.",
    "Whenever another nontoken creature you control dies, you may exile it. If you do, create a token that's a copy of that creature, except it's a 1/1 Food Golem artifact creature in addition to its other types and it has \"{2}, {T}, Sacrifice this token: You gain 3 life.\""
  ]

def carefulCultivation : CardDef :=
  fromOracle [
    "Careful Cultivation",
    "{2}{G}",
    "Enchantment — Aura",
    "Enchant artifact or creature",
    "As long as enchanted permanent is a creature, it gets +1/+3 and has reach and \"{T}: Add {G}{G}.\"",
    "Channel — {1}{G}, Discard this card: Create a 1/1 green Human Monk creature token with \"{T}: Add {G}.\""
  ]

def celestialArchon : CardDef :=
  fromOracle [
    "Celestial Archon",
    "{3}{W}{W}",
    "Enchantment Creature — Archon",
    "4/4",
    "Bestow {5}{W}{W} (If you cast this card for its bestow cost, it's an Aura spell with enchant creature. It becomes a creature again if it's not attached.)",
    "Flying, first strike",
    "Enchanted creature gets +4/+4 and has flying and first strike."
  ]

def cloudOfFaeries : CardDef :=
  fromOracle [
    "Cloud of Faeries",
    "{1}{U}",
    "Creature — Faerie",
    "1/1",
    "Flying",
    "When this creature enters, untap up to two lands.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def courtOfArdenvale : CardDef :=
  fromOracle [
    "Court of Ardenvale",
    "{2}{W}{W}",
    "Enchantment",
    "When this enchantment enters, you become the monarch.",
    "At the beginning of your upkeep, return target permanent card with mana value 3 or less from your graveyard to your hand. If you're the monarch, return that permanent card to the battlefield instead."
  ]

def courtOfEmbereth : CardDef :=
  fromOracle [
    "Court of Embereth",
    "{2}{R}{R}",
    "Enchantment",
    "When this enchantment enters, you become the monarch.",
    "At the beginning of your upkeep, create a 3/1 red Knight creature token. Then if you're the monarch, this enchantment deals X damage to each opponent, where X is the number of creatures you control."
  ]

def courtOfGarenbrig : CardDef :=
  fromOracle [
    "Court of Garenbrig",
    "{1}{G}{G}",
    "Enchantment",
    "When this enchantment enters, you become the monarch.",
    "At the beginning of your upkeep, distribute two +1/+1 counters among up to two target creatures. Then if you're the monarch, double the number of +1/+1 counters on each creature you control."
  ]

def courtOfLocthwain : CardDef :=
  fromOracle [
    "Court of Locthwain",
    "{2}{B}{B}",
    "Enchantment",
    "When this enchantment enters, you become the monarch.",
    "At the beginning of your upkeep, exile the top card of target opponent's library. You may play that card for as long as it remains exiled, and mana of any type can be spent to cast it. If you're the monarch, until end of turn, you may cast a spell from among cards exiled with this enchantment without paying its mana cost."
  ]

def courtOfVantress : CardDef :=
  fromOracle [
    "Court of Vantress",
    "{2}{U}{U}",
    "Enchantment",
    "When this enchantment enters, you become the monarch.",
    "At the beginning of your upkeep, choose up to one other target enchantment or artifact. If you're the monarch, you may create a token that's a copy of it. If you're not the monarch, you may have this enchantment become a copy of it, except it has this ability."
  ]

def daybreakCoronet : CardDef :=
  fromOracle [
    "Daybreak Coronet",
    "{W}{W}",
    "Enchantment — Aura",
    "Enchant creature with another Aura attached to it",
    "Enchanted creature gets +3/+3 and has first strike, vigilance, and lifelink. (Damage dealt by the creature also causes its controller to gain that much life.)"
  ]

def destinySpinner : CardDef :=
  fromOracle [
    "Destiny Spinner",
    "{1}{G}",
    "Enchantment Creature — Human",
    "2/3",
    "Creature and enchantment spells you control can't be countered.",
    "{3}{G}: Target land you control becomes an X/X Elemental creature with trample and haste until end of turn, where X is the number of enchantments you control. It's still a land."
  ]

def eidolonOfBlossoms : CardDef :=
  fromOracle [
    "Eidolon of Blossoms",
    "{2}{G}{G}",
    "Enchantment Creature — Spirit",
    "2/2",
    "Constellation — Whenever this creature or another enchantment you control enters, draw a card."
  ]

def ellivereOfTheWildCourt : CardDef :=
  fromOracle [
    "Ellivere of the Wild Court",
    "{2}{G}{W}",
    "Legendary Creature — Human Knight",
    "4/4",
    "Whenever Ellivere enters or attacks, create a Virtuous Role token attached to another target creature you control. (If you control another Role on it, put that one into the graveyard. Enchanted creature gets +1/+1 for each enchantment you control.)",
    "Whenever an enchanted creature you control deals combat damage to a player, draw a card."
  ]

def enchantresssPresence : CardDef :=
  fromOracle [
    "Enchantress's Presence",
    "{2}{G}",
    "Enchantment",
    "Whenever you cast an enchantment spell, draw a card."
  ]

def faerieBladecrafter : CardDef :=
  fromOracle [
    "Faerie Bladecrafter",
    "{2}{B}",
    "Creature — Faerie Rogue",
    "2/2",
    "Flying",
    "Whenever one or more Faeries you control deal combat damage to a player, put a +1/+1 counter on this creature.",
    "When this creature dies, each opponent loses X life and you gain X life, where X is its power."
  ]

def faerieConclave : CardDef :=
  fromOracle [
    "Faerie Conclave",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U}.",
    "{1}{U}: This land becomes a 2/1 blue Faerie creature with flying until end of turn. It's still a land."
  ]

def faerieFormation : CardDef :=
  fromOracle [
    "Faerie Formation",
    "{4}{U}",
    "Creature — Faerie",
    "5/4",
    "Flying",
    "{3}{U}: Create a 1/1 blue Faerie creature token with flying. Draw a card."
  ]

def giantInheritance : CardDef :=
  fromOracle [
    "Giant Inheritance",
    "{4}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +5/+5 and has \"Whenever this creature attacks, create a Monster Role token attached to up to one target attacking creature.\" (Enchanted creature gets +1/+1 and has trample.)",
    "When this Aura is put into a graveyard from the battlefield, return it to its owner's hand."
  ]

def glenElendraArchmage : CardDef :=
  fromOracle [
    "Glen Elendra Archmage",
    "{3}{U}",
    "Creature — Faerie Wizard",
    "2/2",
    "Flying",
    "{U}, Sacrifice this creature: Counter target noncreature spell.",
    "Persist (When this creature dies, if it had no -1/-1 counters on it, return it to the battlefield under its owner's control with a -1/-1 counter on it.)"
  ]

def glenElendraLiege : CardDef :=
  fromOracle [
    "Glen Elendra Liege",
    "{1}{U/B}{U/B}{U/B}",
    "Creature — Faerie Knight",
    "2/3",
    "Flying",
    "Other blue creatures you control get +1/+1.",
    "Other black creatures you control get +1/+1."
  ]

def gylwainCastingDirector : CardDef :=
  fromOracle [
    "Gylwain, Casting Director",
    "{1}{G}{W}",
    "Legendary Creature — Human Bard",
    "2/3",
    "Whenever Gylwain or another nontoken creature you control enters, choose one —",
    "• Create a Royal Role token attached to that creature.",
    "• Create a Sorcerer Role token attached to that creature.",
    "• Create a Monster Role token attached to that creature."
  ]

def haloForager : CardDef :=
  fromOracle [
    "Halo Forager",
    "{1}{U}{B}",
    "Creature — Faerie Rogue",
    "3/1",
    "Flying",
    "When this creature enters, you may pay {X}. When you do, you may cast target instant or sorcery card with mana value X from a graveyard without paying its mana cost. If that spell would be put into a graveyard, exile it instead."
  ]

def indomitableMight : CardDef :=
  fromOracle [
    "Indomitable Might",
    "{3}{G}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "Enchanted creature gets +3/+3.",
    "Enchanted creature's controller may have it assign its combat damage as though it weren't blocked."
  ]

def jukaiNaturalist : CardDef :=
  fromOracle [
    "Jukai Naturalist",
    "{G}{W}",
    "Enchantment Creature — Human Monk",
    "2/2",
    "Lifelink",
    "Enchantment spells you cast cost {1} less to cast."
  ]

def keepWatch : CardDef :=
  fromOracle [
    "Keep Watch",
    "{2}{U}",
    "Instant",
    "Draw a card for each attacking creature."
  ]

def knickknackOuphe : CardDef :=
  fromOracle [
    "Knickknack Ouphe",
    "{X}{G}",
    "Creature — Ouphe",
    "1/1",
    "This creature enters with X +1/+1 counters on it.",
    "When this creature enters, reveal the top X cards of your library. You may put any number of Aura cards with mana value X or less from among them onto the battlefield. Then put all cards revealed this way that weren't put onto the battlefield on the bottom of your library in a random order."
  ]

def korvoldGleefulGlutton : CardDef :=
  fromOracle [
    "Korvold, Gleeful Glutton",
    "{5}{B}{R}{G}",
    "Legendary Creature — Dragon Noble",
    "4/4",
    "This spell costs {1} less to cast for each card type among permanents you've sacrificed this turn.",
    "Flying, trample, haste",
    "Whenever Korvold deals combat damage to a player, put X +1/+1 counters on Korvold and draw X cards, where X is the number of permanent types among cards in your graveyard."
  ]

def liberatedLivestock : CardDef :=
  fromOracle [
    "Liberated Livestock",
    "{5}{W}",
    "Creature — Cat Bird Ox",
    "4/6",
    "When this creature dies, create a 1/1 white Cat creature token with lifelink, a 1/1 white Bird creature token with flying, and a 2/4 white Ox creature token. For each of those tokens, you may put an Aura card from your hand and/or graveyard onto the battlefield attached to it."
  ]

def malleableImpostor : CardDef :=
  fromOracle [
    "Malleable Impostor",
    "{3}{U}",
    "Creature — Faerie Shapeshifter",
    "0/0",
    "Flash",
    "Flying",
    "You may have this creature enter as a copy of a creature an opponent controls, except it's a Faerie Shapeshifter in addition to its other types and it has flying."
  ]

def nettlingNuisance : CardDef :=
  fromOracle [
    "Nettling Nuisance",
    "{2}{B}",
    "Creature — Faerie Rogue",
    "3/1",
    "Flying",
    "Whenever one or more Faeries you control deal combat damage to a player, that player creates a 4/2 red Pirate creature token with \"This token can't block.\" The token is goaded for the rest of the game. (It attacks each combat if able and attacks a player other than you if able.)"
  ]

def nightmareUnmaking : CardDef :=
  fromOracle [
    "Nightmare Unmaking",
    "{3}{B}{B}",
    "Sorcery",
    "Choose one —",
    "• Exile each creature with power greater than the number of cards in your hand.",
    "• Exile each creature with power less than the number of cards in your hand."
  ]

def nymrisOonasTrickster : CardDef :=
  fromOracle [
    "Nymris, Oona's Trickster",
    "{3}{U}{B}",
    "Legendary Creature — Faerie Knight",
    "1/6",
    "Flash",
    "Flying",
    "Whenever you cast your first spell during each opponent's turn, look at the top two cards of your library. Put one of those cards into your hand and the other into your graveyard."
  ]

def oonaQueenOfTheFae : CardDef :=
  fromOracle [
    "Oona, Queen of the Fae",
    "{3}{U/B}{U/B}{U/B}",
    "Legendary Creature — Faerie Wizard",
    "5/5",
    "Flying",
    "{X}{U/B}: Choose a color. Target opponent exiles the top X cards of their library. For each card of the chosen color exiled this way, create a 1/1 blue and black Faerie Rogue creature token with flying."
  ]

def oxDrover : CardDef :=
  fromOracle [
    "Ox Drover",
    "{3}{W}",
    "Creature — Human Peasant",
    "4/4",
    "Vigilance",
    "This creature can't be blocked by Oxen.",
    "Whenever this creature enters or attacks, target opponent creates a 2/4 white Ox creature token and you draw a card."
  ]

def pollenbrightWings : CardDef :=
  fromOracle [
    "Pollenbright Wings",
    "{4}{G}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has flying.",
    "Whenever enchanted creature deals combat damage to a player, create that many 1/1 green Saproling creature tokens."
  ]

def quickling : CardDef :=
  fromOracle [
    "Quickling",
    "{1}{U}",
    "Creature — Faerie Rogue",
    "2/2",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Flying",
    "When this creature enters, sacrifice it unless you return another creature you control to its owner's hand."
  ]

def recklessSpite : CardDef :=
  fromOracle [
    "Reckless Spite",
    "{1}{B}{B}",
    "Instant",
    "Destroy two target nonblack creatures. You lose 5 life."
  ]

def retether : CardDef :=
  fromOracle [
    "Retether",
    "{3}{W}",
    "Sorcery",
    "Return each Aura card from your graveyard to the battlefield. Only creatures can be enchanted this way. (Aura cards that can't enchant a creature on the battlefield remain in your graveyard.)"
  ]

def sanctumWeaver : CardDef :=
  fromOracle [
    "Sanctum Weaver",
    "{1}{G}",
    "Enchantment Creature — Dryad",
    "0/2",
    "{T}: Add X mana of any one color, where X is the number of enchantments you control."
  ]

def scionOfOona : CardDef :=
  fromOracle [
    "Scion of Oona",
    "{2}{U}",
    "Creature — Faerie Soldier",
    "1/1",
    "Flash",
    "Flying",
    "Other Faerie creatures you control get +1/+1.",
    "Other Faeries you control have shroud. (They can't be the targets of spells or abilities.)"
  ]

def secludedGlen : CardDef :=
  fromOracle [
    "Secluded Glen",
    "Land",
    "As this land enters, you may reveal a Faerie card from your hand. If you don't, this land enters tapped.",
    "{T}: Add {U} or {B}."
  ]

def setessanChampion : CardDef :=
  fromOracle [
    "Setessan Champion",
    "{2}{G}",
    "Creature — Human Warrior",
    "1/3",
    "Constellation — Whenever an enchantment you control enters, put a +1/+1 counter on this creature and draw a card."
  ]

def shadowPuppeteers : CardDef :=
  fromOracle [
    "Shadow Puppeteers",
    "{6}{U}",
    "Creature — Faerie Wizard",
    "4/4",
    "Flying, ward {2}",
    "When this creature enters, create two 1/1 black Faerie Rogue creature tokens with flying.",
    "Whenever a creature you control with flying attacks, you may have it become a red Dragon with base power and toughness 4/4 in addition to its other colors and types until end of turn."
  ]

def sionaCaptainOfThePyleas : CardDef :=
  fromOracle [
    "Siona, Captain of the Pyleas",
    "{1}{G}{W}",
    "Legendary Creature — Human Soldier",
    "2/2",
    "When Siona enters, look at the top seven cards of your library. You may reveal an Aura card from among them and put it into your hand. Put the rest on the bottom of your library in a random order.",
    "Whenever an Aura you control becomes attached to a creature you control, create a 1/1 white Human Soldier creature token."
  ]

def snakeUmbra : CardDef :=
  fromOracle [
    "Snake Umbra",
    "{2}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and has \"Whenever this creature deals damage to an opponent, you may draw a card.\"",
    "Umbra armor (If enchanted creature would be destroyed, instead remove all damage from it and destroy this Aura.)"
  ]

def snap : CardDef :=
  fromOracle [
    "Snap",
    "{1}{U}",
    "Instant",
    "Return target creature to its owner's hand. Untap up to two lands."
  ]

def sowerOfTemptation : CardDef :=
  fromOracle [
    "Sower of Temptation",
    "{2}{U}{U}",
    "Creature — Faerie Wizard",
    "2/2",
    "Flying",
    "When this creature enters, gain control of target creature for as long as this creature remains on the battlefield."
  ]

def spectralSteel : CardDef :=
  fromOracle [
    "Spectral Steel",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2.",
    "{1}{W}, Exile this card from your graveyard: Return another target Aura or Equipment card from your graveyard to your hand."
  ]

def sylvanRanger : CardDef :=
  fromOracle [
    "Sylvan Ranger",
    "{1}{G}",
    "Creature — Elf Scout Ranger",
    "1/1",
    "When this creature enters, you may search your library for a basic land card, reveal it, put it into your hand, then shuffle."
  ]

def tegwyllsScouring : CardDef :=
  fromOracle [
    "Tegwyll's Scouring",
    "{4}{B}{B}",
    "Sorcery",
    "You may cast this spell as though it had flash by tapping three untapped creatures you control with flying in addition to paying its other costs.",
    "Destroy all creatures. Create three 1/1 black Faerie Rogue creature tokens with flying."
  ]

def tegwyllDukeOfSplendor : CardDef :=
  fromOracle [
    "Tegwyll, Duke of Splendor",
    "{1}{U}{B}",
    "Legendary Creature — Faerie Noble",
    "2/3",
    "Flying, deathtouch",
    "Other Faeries you control get +1/+1.",
    "Whenever another Faerie you control dies, you draw a card and you lose 1 life."
  ]

def theoreticalDuplication : CardDef :=
  fromOracle [
    "Theoretical Duplication",
    "{2}{U}",
    "Instant",
    "Whenever a nontoken creature an opponent controls enters this turn, create a token that's a copy of that creature."
  ]

def thrillingEncore : CardDef :=
  fromOracle [
    "Thrilling Encore",
    "{4}{B}",
    "Instant",
    "Put onto the battlefield under your control all creature cards in all graveyards that were put there from the battlefield this turn."
  ]

def throneOfEldraine : CardDef :=
  fromOracle [
    "Throne of Eldraine",
    "{5}",
    "Legendary Artifact",
    "As Throne of Eldraine enters, choose a color.",
    "{T}: Add four mana of the chosen color. Spend this mana only to cast monocolored spells of that color.",
    "{3}, {T}: Draw two cards. Spend only mana of the chosen color to activate this ability."
  ]

def timberPaladin : CardDef :=
  fromOracle [
    "Timber Paladin",
    "{1}{G}",
    "Artifact Creature — Knight",
    "1/1",
    "As long as this creature is enchanted by exactly one Aura, it has base power and toughness 3/3.",
    "As long as this creature is enchanted by exactly two Auras, it has base power and toughness 5/5 and vigilance.",
    "As long as this creature is enchanted by three or more Auras, it has base power and toughness 10/10, vigilance, and trample."
  ]

def titheTaker : CardDef :=
  fromOracle [
    "Tithe Taker",
    "{1}{W}",
    "Creature — Human Soldier",
    "2/1",
    "During your turn, spells your opponents cast cost {1} more to cast and abilities your opponents activate cost {1} more to activate unless they're mana abilities.",
    "Afterlife 1 (When this creature dies, create a 1/1 white and black Spirit creature token with flying.)"
  ]

def umbraMystic : CardDef :=
  fromOracle [
    "Umbra Mystic",
    "{2}{W}",
    "Creature — Human Wizard",
    "2/2",
    "Auras attached to permanents you control have umbra armor. (If an enchanted permanent you control would be destroyed, instead remove all damage from it and destroy an Aura attached to it.)"
  ]

def verdantEmbrace : CardDef :=
  fromOracle [
    "Verdant Embrace",
    "{3}{G}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +3/+3 and has \"At the beginning of each upkeep, create a 1/1 green Saproling creature token.\""
  ]

def vituGhaziTheCityTree : CardDef :=
  fromOracle [
    "Vitu-Ghazi, the City-Tree",
    "Land",
    "{T}: Add {C}.",
    "{2}{G}{W}, {T}: Create a 1/1 green Saproling creature token."
  ]

/-- Every unique playable card in *Wilds of Eldraine Commander* (WOC). -/
@[irreducible, noinline] def wildsOfEldraineCommanderCards : Array CardDef :=
  #[
    ajanisChosen, alelaCunningConqueror, ancestralMask, angelicDestiny,
    arcaneDenial, arcaneSignet, archmageOfEchoes, archonOfSunsGrace,
    auraGnarlid, austereCommand, bearUmbra, blightwingBandit,
    bojukaBog, brazenBorrower, brenardGingerSculptor, canopyVista,
    carefulCultivation, castleArdenvale, celestialArchon, chokedEstuary,
    cloudOfFaeries, commandTower, consider, courtOfArdenvale,
    courtOfEmbereth, courtOfGarenbrig, courtOfLocthwain, courtOfVantress,
    danithaCapashenParagon, darkwaterCatacombs, daybreakCoronet, destinySpinner,
    digThroughTime, dimirAqueduct, dimirSignet, distantMelody,
    eidolonOfBlossoms, eidolonOfCountlessBattles, ellivereOfTheWildCourt, enchantresssPresence,
    etherealArmor, exoticOrchard, factOrFiction, faerieBladecrafter,
    faerieConclave, faerieFormation, faerieSeer, fellwarStone,
    fertileGround, fortifiedVillage, franticSearch, generousGift,
    giantInheritance, glenElendraArchmage, glenElendraLiege, gylwainCastingDirector,
    hallOfHeliodsGenerosity, haloForager, hullbreakerHorror, hypnoticSprite,
    illusionistsGambit, indomitableMight, jukaiNaturalist, keepWatch,
    kenrithsTransformation, kindredDominance, knickknackOuphe, korSpiritdancer,
    korvoldGleefulGlutton, krosanVerge, liberatedLivestock, loamcrafterFaun,
    malleableImpostor, mantleOfTheAncients, midnightClock, mindStone,
    misleadingSignpost, myriadLandscape, nettlingNuisance, nightmareUnmaking,
    nightveilSprite, nymrisOonasTrickster, oonaQueenOfTheFae, opt,
    oxDrover, paradiseDruid, pathOfAncestry, perplexingTest,
    pollenbrightWings, puppeteerClique, quickling, rankleMasterOfPranks,
    realityShift, realmCloakedGiant, recklessSpite, reconnaissanceMission,
    reflectionsOfLittjara, repulse, retether, rishkarsExpertise,
    runAwayTogether, sagesReverie, sanctumWeaver, scionOfOona,
    secludedGlen, setessanChampion, shadowPuppeteers, shalaiVoiceOfPlenty,
    sionaCaptainOfThePyleas, snakeUmbra, snap, solRing,
    songbirdsBlessing, sowerOfTemptation, spectralSteel, starfieldMystic,
    sunTitan, sungrassPrairie, sunkenHollow, swordsToPlowshares,
    sylvanRanger, taintedIsle, talismanOfDominance, tegwyllsScouring,
    tegwyllDukeOfSplendor, templeOfDeceit, templeOfPlenty, templeOfTheFalseGod,
    theoreticalDuplication, thrillingEncore, throneOfEldraine, timberPaladin,
    timelyWard, titheTaker, transcendentEnvoy, umbraMystic,
    unfinishedBusiness, utopiaSprawl, verdantEmbrace, vituGhaziTheCityTree,
    warbriarBlessing, wayfarersBauble, windsOfRath
  ]

end Mtg.Engine.Catalog
