import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.LorwynEclipsed
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Modern Horizons 3 Commander catalog

Oracle characteristics for every unique playable card in *Modern Horizons 3 Commander*
(M3C). Each new card is defined by its official Gatherer Oracle text, and every
rules line is modeled: no card keeps a line as printed text. Reprints already
defined in earlier catalog modules are reused directly.

Source: Gatherer set `M3C` (https://gatherer.wizards.com/sets/M3C; 396 English
entries deduplicating to 320 unique Oracle cards: 137 new cards including split card
*Find // Finality* plus 183 reprints). When Scryfall does not match Gatherer,
Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aetherRefinery : CardDef :=
  fromOracle [
    "Aether Refinery",
    "{4}{R}{R}",
    "Artifact",
    "If you would get one or more {E} (energy counters), you get twice that many {E} instead.",
    "{T}: You get {E}, then you may pay one or more {E}. If you do, create an X/X black Aetherborn creature token, where X is the amount of {E} paid this way."
  ]

def aethergeodeMiner : CardDef :=
  fromOracle [
    "Aethergeode Miner",
    "{1}{W}",
    "Creature — Dwarf Scout",
    "3/1",
    "Whenever this creature attacks, you get {E}{E} (two energy counters).",
    "Pay {E}{E}: Exile this creature, then return it to the battlefield under its owner's control."
  ]

def aethersphereHarvester : CardDef :=
  fromOracle [
    "Aethersphere Harvester",
    "{3}",
    "Artifact — Vehicle",
    "3/5",
    "Flying",
    "When this Vehicle enters, you get {E}{E} (two energy counters).",
    "Pay {E}: This Vehicle gains lifelink until end of turn.",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def aetherstormRoc : CardDef :=
  fromOracle [
    "Aetherstorm Roc",
    "{2}{W}{W}",
    "Creature — Bird",
    "3/3",
    "Flying",
    "Whenever this creature or another creature you control enters, you get {E} (an energy counter).",
    "Whenever this creature attacks, you may pay {E}{E}. If you do, put a +1/+1 counter on it and tap up to one target creature defending player controls."
  ]

def aggressiveBiomancy : CardDef :=
  fromOracle [
    "Aggressive Biomancy",
    "{X}{X}{G}{U}",
    "Sorcery",
    "Create X tokens that are copies of target creature you control, except they have \"When this token enters, it fights up to one target creature you don't control.\""
  ]

def altarOfTheGoyf : CardDef :=
  fromOracle [
    "Altar of the Goyf",
    "{5}",
    "Kindred Artifact — Lhurgoyf",
    "Whenever a creature you control attacks alone, it gets +X/+X until end of turn, where X is the number of card types among cards in all graveyards.",
    "Lhurgoyf creatures you control have trample."
  ]

def angelicAberration : CardDef :=
  fromOracle [
    "Angelic Aberration",
    "{5}{W}",
    "Creature — Eldrazi Angel",
    "4/4",
    "Devoid (This card has no color.)",
    "Flying, vigilance",
    "When this creature enters, sacrifice any number of creatures each with base power or toughness 1 or less. Create that many 4/4 colorless Eldrazi Angel creature tokens with flying and vigilance."
  ]

def apexDevastator : CardDef :=
  fromOracle [
    "Apex Devastator",
    "{8}{G}{G}",
    "Creature — Chimera Hydra",
    "10/10",
    "Cascade, cascade, cascade, cascade (When you cast this spell, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order. Multiple instances of cascade each trigger separately.)"
  ]

def artisanOfKozilek : CardDef :=
  fromOracle [
    "Artisan of Kozilek",
    "{9}",
    "Creature — Eldrazi",
    "10/9",
    "When you cast this spell, you may return target creature card from your graveyard to the battlefield.",
    "Annihilator 2 (Whenever this creature attacks, defending player sacrifices two permanents of their choice.)"
  ]

def auroraShifter : CardDef :=
  fromOracle [
    "Aurora Shifter",
    "{1}{U}",
    "Creature — Shapeshifter",
    "1/3",
    "Whenever this creature deals combat damage to a player, you get that many {E}.",
    "At the beginning of combat on your turn, you may pay {E}{E}. When you do, this creature becomes a copy of another target creature you control, except it has this ability and \"Whenever this creature deals combat damage to a player, you get that many {E}.\""
  ]

def azlaskTheSwellingScourge : CardDef :=
  fromOracle [
    "Azlask, the Swelling Scourge",
    "{3}",
    "Legendary Creature — Eldrazi",
    "2/2",
    "Whenever Azlask or another colorless creature you control dies, you get an experience counter.",
    "{W}{U}{B}{R}{G}: Creatures you control get +X/+X until end of turn, where X is the number of experience counters you have. Scions and Spawns you control gain indestructible and annihilator 1 until end of turn."
  ]

def barrowgoyf : CardDef :=
  fromOracle [
    "Barrowgoyf",
    "{2}{B}",
    "Creature — Lhurgoyf",
    "*/1+*",
    "Deathtouch, lifelink",
    "Barrowgoyf's power is equal to the number of card types among cards in all graveyards and its toughness is equal to that number plus 1.",
    "Whenever this creature deals combat damage to a player, you may mill that many cards. If you do, you may put a creature card from among them into your hand."
  ]

def benthicAnomaly : CardDef :=
  fromOracle [
    "Benthic Anomaly",
    "{6}{U}",
    "Creature — Eldrazi Serpent",
    "7/8",
    "Devoid (This card has no color.)",
    "When you cast this spell, for each opponent, choose a creature that player controls. Create a token that's a copy of one of those creatures, except its power is equal to the total power of those creatures, its toughness is equal to the total toughness of those creatures, and it's a colorless Eldrazi creature."
  ]

def bismuthMindrender : CardDef :=
  fromOracle [
    "Bismuth Mindrender",
    "{3}{B}",
    "Creature — Eldrazi",
    "4/3",
    "Devoid (This card has no color.)",
    "Menace",
    "Whenever this creature deals combat damage to a player, that player exiles cards from the top of their library until they exile a nonland card. You may cast that card by paying life equal to the spell's mana value rather than paying its mana cost."
  ]

def blasterHulk : CardDef :=
  fromOracle [
    "Blaster Hulk",
    "{6}{R}{R}",
    "Artifact Creature — Pirate",
    "8/8",
    "This spell costs {1} less to cast for each {E} (energy counter) you've paid or lost this turn.",
    "Haste",
    "Whenever this creature attacks, you get {E}{E}, then you may pay eight {E}. When you do, this creature deals 8 damage divided as you choose among up to eight targets."
  ]

def bloodbraidChallenger : CardDef :=
  fromOracle [
    "Bloodbraid Challenger",
    "{3}{R}{G}",
    "Creature — Elf Berserker",
    "4/3",
    "Cascade",
    "Haste",
    "Escape—{3}{R}{G}, Exile three other cards from your graveyard. (You may cast this card from your graveyard for its escape cost.)"
  ]

def brawn : CardDef :=
  fromOracle [
    "Brawn",
    "{3}{G}",
    "Creature — Incarnation",
    "3/3",
    "Trample",
    "As long as this card is in your graveyard and you control a Forest, creatures you control have trample."
  ]

def broodmateTyrant : CardDef :=
  fromOracle [
    "Broodmate Tyrant",
    "{4}{B}{R}{G}",
    "Creature — Dragon",
    "5/5",
    "Flying",
    "When this creature enters, create a 5/5 red Dragon creature token with flying.",
    "Encore {5}{B}{R}{G}"
  ]

def caythFamedMechanist : CardDef :=
  fromOracle [
    "Cayth, Famed Mechanist",
    "{1}{U}{R}{W}",
    "Legendary Creature — Dwarf Artificer",
    "3/3",
    "Fabricate 1 (When this creature enters, put a +1/+1 counter on it or create a 1/1 colorless Servo artifact creature token.)",
    "Other nontoken creatures you control have fabricate 1.",
    "{2}, {T}: Choose one —",
    "• Populate.",
    "• Proliferate."
  ]

def chitteringDispatcher : CardDef :=
  fromOracle [
    "Chittering Dispatcher",
    "{2}{G}",
    "Creature — Eldrazi Drone",
    "2/3",
    "Devoid (This card has no color.)",
    "Myriad",
    "When this creature leaves the battlefield, create a 0/1 colorless Eldrazi Spawn creature token with \"Sacrifice this token: Add {C}.\""
  ]

def cloudpost : CardDef :=
  fromOracle [
    "Cloudpost",
    "Land — Locus",
    "This land enters tapped.",
    "{T}: Add {C} for each Locus on the battlefield."
  ]

def coalitionRelic : CardDef :=
  fromOracle [
    "Coalition Relic",
    "{3}",
    "Artifact",
    "{T}: Add one mana of any color.",
    "{T}: Put a charge counter on this artifact.",
    "At the beginning of your first main phase, remove all charge counters from this artifact. Add one mana of any color for each charge counter removed this way."
  ]

def conversionApparatus : CardDef :=
  fromOracle [
    "Conversion Apparatus",
    "{3}",
    "Artifact",
    "{T}: Add {C}.",
    "{3}, {T}: You get {E}{E}{E} (three energy counters).",
    "{T}, Pay {E}{E}{E}: Add three mana in any combination of colors."
  ]

def copyLand : CardDef :=
  fromOracle [
    "Copy Land",
    "{2}{U}",
    "Enchantment",
    "You may have this enchantment enter as a copy of any land on the battlefield, except it's an enchantment in addition to its other types."
  ]

def coramTheUndertaker : CardDef :=
  fromOracle [
    "Coram, the Undertaker",
    "{1}{B}{R}{G}",
    "Legendary Creature — Human Warrior",
    "0/5",
    "Coram gets +X/+0, where X is the greatest power among creature cards in all graveyards.",
    "Whenever Coram attacks, each player mills a card.",
    "During each of your turns, you may play a land and cast a spell from among cards in graveyards that were put there from libraries this turn."
  ]

def corruptedCrossroads : CardDef :=
  fromOracle [
    "Corrupted Crossroads",
    "Land",
    "{T}: Add {C}. ({C} represents colorless mana.)",
    "{T}, Pay 1 life: Add one mana of any color. Spend this mana only to cast a spell with devoid."
  ]

def deepfathomSkulker : CardDef :=
  fromOracle [
    "Deepfathom Skulker",
    "{5}{U}",
    "Creature — Eldrazi",
    "4/4",
    "Devoid (This card has no color.)",
    "Whenever a creature you control deals combat damage to a player, you may draw a card.",
    "{3}{C}: Target creature can't be blocked this turn. ({C} represents colorless mana.)"
  ]

def desertOfTheIndomitable : CardDef :=
  fromOracle [
    "Desert of the Indomitable",
    "Land — Desert",
    "This land enters tapped.",
    "{T}: Add {G}.",
    "Cycling {1}{G} ({1}{G}, Discard this card: Draw a card.)"
  ]

def desertWarfare : CardDef :=
  fromOracle [
    "Desert Warfare",
    "{3}{G}",
    "Enchantment",
    "Whenever you sacrifice a Desert and whenever a Desert card is put into your graveyard from your hand or library, put that card onto the battlefield under your control at the beginning of your next end step.",
    "At the beginning of combat on your turn, if you control five or more Deserts, create that many 1/1 red, green, and white Sand Warrior creature tokens. They gain haste."
  ]

def disaTheRestless : CardDef :=
  fromOracle [
    "Disa the Restless",
    "{2}{B}{R}{G}",
    "Legendary Creature — Human Scout",
    "5/6",
    "Whenever a Lhurgoyf permanent card is put into your graveyard from anywhere other than the battlefield, put it onto the battlefield.",
    "Whenever one or more creatures you control deal combat damage to a player, create a Tarmogoyf token."
  ]

def dreamstoneHedron : CardDef :=
  fromOracle [
    "Dreamstone Hedron",
    "{6}",
    "Artifact",
    "{T}: Add {C}{C}{C}.",
    "{3}, {T}, Sacrifice this artifact: Draw three cards."
  ]

def drownInDreams : CardDef :=
  fromOracle [
    "Drown in Dreams",
    "{X}{2}{U}",
    "Instant",
    "Choose one. If you control a commander as you cast this spell, you may choose both instead.",
    "• Target player draws X cards.",
    "• Target player mills twice X cards."
  ]

def drownerOfHope : CardDef :=
  fromOracle [
    "Drowner of Hope",
    "{5}{U}",
    "Creature — Eldrazi",
    "5/5",
    "Devoid (This card has no color.)",
    "When this creature enters, create two 1/1 colorless Eldrazi Scion creature tokens. They have \"Sacrifice this token: Add {C}.\"",
    "Sacrifice an Eldrazi Scion: Tap target creature."
  ]

def dryadOfTheIlysianGrove : CardDef :=
  fromOracle [
    "Dryad of the Ilysian Grove",
    "{2}{G}",
    "Enchantment Creature — Nymph Dryad",
    "2/4",
    "You may play an additional land on each of your turns.",
    "Lands you control are every basic land type in addition to their other types."
  ]

def eldraziConfluence : CardDef :=
  fromOracle [
    "Eldrazi Confluence",
    "{2}{C}{C}",
    "Instant",
    "Choose three. You may choose the same mode more than once.",
    "• Target creature gets +3/-3 until end of turn.",
    "• Exile target nonland permanent, then return it to the battlefield tapped under its owner's control.",
    "• Create a 1/1 colorless Eldrazi Scion creature token with \"Sacrifice this token: Add {C}.\""
  ]

def eldraziDisplacer : CardDef :=
  fromOracle [
    "Eldrazi Displacer",
    "{2}{W}",
    "Creature — Eldrazi",
    "3/3",
    "Devoid (This card has no color.)",
    "{2}{C}: Exile another target creature, then return it to the battlefield tapped under its owner's control. ({C} represents colorless mana.)"
  ]

def eldraziMonument : CardDef :=
  fromOracle [
    "Eldrazi Monument",
    "{5}",
    "Artifact",
    "Creatures you control get +1/+1 and have flying and indestructible.",
    "At the beginning of your upkeep, sacrifice a creature. If you can't, sacrifice this artifact."
  ]

def eldritchImmunity : CardDef :=
  fromOracle [
    "Eldritch Immunity",
    "{C}",
    "Kindred Instant — Eldrazi",
    "Target creature you control gains protection from each color until end of turn.",
    "Overload {4}{C} (You may cast this spell for its overload cost. If you do, change \"target\" in its text to \"each.\")"
  ]

def elvishRejuvenator : CardDef :=
  fromOracle [
    "Elvish Rejuvenator",
    "{2}{G}",
    "Creature — Elf Druid",
    "1/1",
    "When this creature enters, look at the top five cards of your library. You may put a land card from among them onto the battlefield tapped. Put the rest on the bottom of your library in a random order."
  ]

def endbringer : CardDef :=
  fromOracle [
    "Endbringer",
    "{5}{C}",
    "Creature — Eldrazi",
    "5/5",
    "Untap this creature during each other player's untap step.",
    "{T}: This creature deals 1 damage to any target.",
    "{C}, {T}: Target creature can't attack or block this turn.",
    "{C}{C}, {T}: Draw a card."
  ]

def eternalWitness : CardDef :=
  fromOracle [
    "Eternal Witness",
    "{1}{G}{G}",
    "Creature — Human Shaman",
    "2/1",
    "When this creature enters, you may return target card from your graveyard to your hand."
  ]

def evacuation : CardDef :=
  fromOracle [
    "Evacuation",
    "{3}{U}{U}",
    "Instant",
    "Return all creatures to their owners' hands."
  ]

def exterminatorMagmarch : CardDef :=
  fromOracle [
    "Exterminator Magmarch",
    "{2}{B}{R}",
    "Artifact Creature — Phyrexian Construct",
    "5/3",
    "Whenever you cast an instant or sorcery spell that targets only a single nonland permanent an opponent controls, if another opponent controls one or more nonland permanents that spell could target, choose one of those permanents. Copy that spell. The copy targets the chosen permanent.",
    "{1}{B}: Regenerate this creature."
  ]

def filigreeRacer : CardDef :=
  fromOracle [
    "Filigree Racer",
    "{3}{R}",
    "Artifact — Vehicle",
    "5/5",
    "When this Vehicle enters, you get {E}{E}{E}{E} (four energy counters).",
    "Whenever this Vehicle attacks, you may pay {E}{E}. When you do, target instant or sorcery card in your graveyard gains jump-start until end of turn. (You may cast that card from your graveyard by discarding a card in addition to paying its other costs. Then exile it.)",
    "Crew 1"
  ]

def findFinality : CardDef :=
  fromOracle [
    "Find",
    "{B/G}{B/G}",
    "Sorcery",
    "Return up to two target creature cards from your graveyard to your hand.",
    "//SPLIT//",
    "Finality",
    "{4}{B}{G}",
    "Sorcery",
    "You may put two +1/+1 counters on a creature you control. Then all creatures get -4/-4 until end of turn."
  ]

def floriferousVinewall : CardDef :=
  fromOracle [
    "Floriferous Vinewall",
    "{1}{G}",
    "Creature — Plant Wall",
    "0/2",
    "Defender",
    "When this creature enters, look at the top six cards of your library. You may reveal a land card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def garrukApexPredator : CardDef :=
  fromOracle [
    "Garruk, Apex Predator",
    "{5}{B}{G}",
    "Legendary Planeswalker — Garruk",
    "Loyalty: 5",
    "+1: Destroy another target planeswalker.",
    "+1: Create a 3/3 black Beast creature token with deathtouch.",
    "−3: Destroy target creature. You gain life equal to its toughness.",
    "−8: Target opponent gets an emblem with \"Whenever a creature attacks you, it gets +5/+5 and gains trample until end of turn.\""
  ]

def glimmerpost : CardDef :=
  fromOracle [
    "Glimmerpost",
    "Land — Locus",
    "When this land enters, you gain 1 life for each Locus on the battlefield.",
    "{T}: Add {C}."
  ]

def gluttonousHellkite : CardDef :=
  fromOracle [
    "Gluttonous Hellkite",
    "{X}{X}{B}{R}{G}",
    "Creature — Dragon",
    "3/3",
    "When you cast this spell, each player sacrifices X creatures. This creature enters with two +1/+1 counters on it for each creature sacrificed this way.",
    "Flying, trample"
  ]

def gontisAetherHeart : CardDef :=
  fromOracle [
    "Gonti's Aether Heart",
    "{6}",
    "Legendary Artifact",
    "Whenever Gonti's Aether Heart or another artifact you control enters, you get {E}{E} (two energy counters).",
    "Pay eight {E}, Exile Gonti's Aether Heart: Take an extra turn after this one."
  ]

def hashepOasis : CardDef :=
  fromOracle [
    "Hashep Oasis",
    "Land — Desert",
    "{T}: Add {C}.",
    "{T}, Pay 1 life: Add {G}.",
    "{1}{G}{G}, {T}, Sacrifice a Desert: Target creature gets +3/+3 until end of turn. Activate only as a sorcery."
  ]

def hiddenCataract : CardDef :=
  fromOracle [
    "Hidden Cataract",
    "Land — Cave",
    "This land enters tapped.",
    "{T}: Add {U}.",
    "{4}{U}, {T}, Sacrifice this land: Discover 4. Activate only as a sorcery. (Exile cards from the top of your library until you exile a nonland card with mana value 4 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def hiddenNursery : CardDef :=
  fromOracle [
    "Hidden Nursery",
    "Land — Cave",
    "This land enters tapped.",
    "{T}: Add {G}.",
    "{4}{G}, {T}, Sacrifice this land: Discover 4. Activate only as a sorcery. (Exile cards from the top of your library until you exile a nonland card with mana value 4 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def hideousTaskmaster : CardDef :=
  fromOracle [
    "Hideous Taskmaster",
    "{6}{R}",
    "Creature — Eldrazi",
    "7/2",
    "Devoid (This card has no color.)",
    "When you cast this spell, for each opponent, gain control of up to one target creature that player controls until end of turn. Untap those creatures. They gain trample, haste, and annihilator 1 until end of turn.",
    "Trample, haste, annihilator 1 (Whenever this creature attacks, defending player sacrifices a permanent of their choice.)"
  ]

def horizonOfProgress : CardDef :=
  fromOracle [
    "Horizon of Progress",
    "Land",
    "{T}, Pay 1 life: Add one mana of any type that a land you control could produce.",
    "{3}, {T}: You may put a land card from your hand onto the battlefield tapped.",
    "{1}, {T}, Sacrifice this land: Draw a card."
  ]

def hourOfPromise : CardDef :=
  fromOracle [
    "Hour of Promise",
    "{4}{G}",
    "Sorcery",
    "Search your library for up to two land cards, put them onto the battlefield tapped, then shuffle. Then if you control three or more Deserts, create two 2/2 black Zombie creature tokens."
  ]

def hourglassOfTheLost : CardDef :=
  fromOracle [
    "Hourglass of the Lost",
    "{2}{W}",
    "Artifact",
    "{T}: Add {W}. Put a time counter on this artifact.",
    "{T}, Remove X time counters from this artifact and exile it: Return each nonland permanent card with mana value X from your graveyard to the battlefield. Activate only as a sorcery."
  ]

def hydraBroodmaster : CardDef :=
  fromOracle [
    "Hydra Broodmaster",
    "{4}{G}{G}",
    "Creature — Hydra",
    "7/7",
    "{X}{X}{G}: Monstrosity X. (If this creature isn't monstrous, put X +1/+1 counters on it and it becomes monstrous.)",
    "When this creature becomes monstrous, create X X/X green Hydra creature tokens."
  ]

def infestedThrinax : CardDef :=
  fromOracle [
    "Infested Thrinax",
    "{3}{B}{G}",
    "Creature — Lizard",
    "4/4",
    "Flash",
    "When this creature enters, until end of turn, whenever a nontoken creature you control dies, create a number of 1/1 green Saproling creature tokens equal to that creature's power."
  ]

def inversionBehemoth : CardDef :=
  fromOracle [
    "Inversion Behemoth",
    "{2}{C}{C}",
    "Creature — Eldrazi",
    "2/9",
    "At the beginning of combat on your turn, switch the power and toughness of each of any number of target creatures until end of turn."
  ]

def izoniThousandEyed : CardDef :=
  fromOracle [
    "Izoni, Thousand-Eyed",
    "{2}{B}{B}{G}{G}",
    "Legendary Creature — Elf Shaman",
    "2/3",
    "Undergrowth — When Izoni enters, create a 1/1 black and green Insect creature token for each creature card in your graveyard.",
    "{B}{G}, Sacrifice another creature: You gain 1 life and draw a card."
  ]

def izzetBoilerworks : CardDef :=
  fromOracle [
    "Izzet Boilerworks",
    "Land",
    "This land enters tapped.",
    "When this land enters, return a land you control to its owner's hand.",
    "{T}: Add {U}{R}."
  ]

def jyotiMoagAncient : CardDef :=
  fromOracle [
    "Jyoti, Moag Ancient",
    "{2}{G}{U}",
    "Legendary Creature — Elemental",
    "2/4",
    "When Jyoti enters, create a 1/1 green Forest Dryad land creature token for each time you've cast your commander from the command zone this game. (They're affected by summoning sickness.)",
    "At the beginning of each combat, land creatures you control get +X/+X until end of turn, where X is Jyoti's power."
  ]

def kolaghansCommand : CardDef :=
  fromOracle [
    "Kolaghan's Command",
    "{1}{B}{R}",
    "Instant",
    "Choose two —",
    "• Return target creature card from your graveyard to your hand.",
    "• Target player discards a card.",
    "• Destroy target artifact.",
    "• Kolaghan's Command deals 2 damage to any target."
  ]

def kozileksReturn : CardDef :=
  fromOracle [
    "Kozilek's Return",
    "{2}{R}",
    "Instant",
    "Devoid (This card has no color.)",
    "Kozilek's Return deals 2 damage to each creature.",
    "Whenever you cast an Eldrazi creature spell with mana value 7 or greater, you may exile this card from your graveyard. If you do, this card deals 5 damage to each creature."
  ]

def lairOfTheHydra : CardDef :=
  fromOracle [
    "Lair of the Hydra",
    "Land",
    "If you control two or more other lands, this land enters tapped.",
    "{T}: Add {G}.",
    "{X}{G}: Until end of turn, this land becomes an X/X green Hydra creature. It's still a land. X can't be 0."
  ]

def lazotepQuarry : CardDef :=
  fromOracle [
    "Lazotep Quarry",
    "Land — Desert",
    "{T}: Add {C}.",
    "{T}, Sacrifice a creature: Add one mana of any color.",
    "{X}{2}, {T}, Sacrifice a Desert: Exile target creature card with mana value X from your graveyard. Create a token that's a copy of it, except it's a 4/4 black Zombie. Activate only as a sorcery."
  ]

def lhurgoyf : CardDef :=
  fromOracle [
    "Lhurgoyf",
    "{2}{G}{G}",
    "Creature — Lhurgoyf",
    "*/1+*",
    "Lhurgoyf's power is equal to the number of creature cards in all graveyards and its toughness is equal to that number plus 1."
  ]

def localizedDestruction : CardDef :=
  fromOracle [
    "Localized Destruction",
    "{3}{W}{W}",
    "Sorcery",
    "You get {E} (an energy counter), then you may pay one or more {E}. If you do, each creature you control with power equal to the amount of {E} paid this way gains indestructible until end of turn.",
    "Destroy all creatures."
  ]

def lushOasis : CardDef :=
  fromOracle [
    "Lush Oasis",
    "Land — Desert",
    "This land enters tapped.",
    "When this land enters, it deals 1 damage to target opponent.",
    "{T}: Add {G} or {U}."
  ]

def magusOfTheCandelabra : CardDef :=
  fromOracle [
    "Magus of the Candelabra",
    "{G}",
    "Creature — Human Wizard",
    "1/2",
    "{X}, {T}: Untap X target lands."
  ]

def manaReflection : CardDef :=
  fromOracle [
    "Mana Reflection",
    "{4}{G}{G}",
    "Enchantment",
    "If you tap a permanent for mana, it produces twice as much of that mana instead."
  ]

def marchFromVelisVel : CardDef :=
  fromOracle [
    "March from Velis Vel",
    "{2}{U}",
    "Sorcery",
    "Choose a nonbasic land type. Each land you control of that type becomes a copy of target creature you control until end of turn and gains haste until end of turn.",
    "Flashback {4}{U} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def morophonTheBoundless : CardDef :=
  fromOracle [
    "Morophon, the Boundless",
    "{7}",
    "Legendary Creature — Shapeshifter",
    "6/6",
    "Changeling (This card is every creature type.)",
    "As Morophon enters, choose a creature type.",
    "Spells of the chosen type you cast cost {W}{U}{B}{R}{G} less to cast. This effect reduces only the amount of colored mana you pay.",
    "Other creatures you control of the chosen type get +1/+1."
  ]

def mortivore : CardDef :=
  fromOracle [
    "Mortivore",
    "{2}{B}{B}",
    "Creature — Lhurgoyf",
    "*/*",
    "Mortivore's power and toughness are each equal to the number of creature cards in all graveyards.",
    "{B}: Regenerate this creature. (The next time this creature would be destroyed this turn, instead tap it, remove it from combat, and heal all damage on it.)"
  ]

def mutatedCultist : CardDef :=
  fromOracle [
    "Mutated Cultist",
    "{2}{B}",
    "Creature — Eldrazi Horror",
    "1/3",
    "Devoid (This card has no color.)",
    "When you cast this spell, remove all counters from up to one target permanent or opponent. The next spell you cast this turn costs {1} less to cast for each counter removed this way.",
    "Deathtouch"
  ]

def mysticForge : CardDef :=
  fromOracle [
    "Mystic Forge",
    "{4}",
    "Artifact",
    "You may look at the top card of your library any time.",
    "You may cast artifact spells and colorless spells from the top of your library.",
    "{T}, Pay 1 life: Exile the top card of your library."
  ]

def necrogoyf : CardDef :=
  fromOracle [
    "Necrogoyf",
    "{3}{B}{B}",
    "Creature — Lhurgoyf",
    "*/4",
    "Necrogoyf's power is equal to the number of creature cards in all graveyards.",
    "At the beginning of each player's upkeep, that player discards a card.",
    "Madness {1}{B}{B} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def nissaStewardOfElements : CardDef :=
  fromOracle [
    "Nissa, Steward of Elements",
    "{X}{G}{U}",
    "Legendary Planeswalker — Nissa",
    "Loyalty: X",
    "+2: Scry 2.",
    "0: Look at the top card of your library. If it's a land card or a creature card with mana value less than or equal to the number of loyalty counters on Nissa, you may put that card onto the battlefield.",
    "−6: Untap up to two target lands you control. They become 5/5 Elemental creatures with flying and haste until end of turn. They're still lands."
  ]

def oblivionSower : CardDef :=
  fromOracle [
    "Oblivion Sower",
    "{6}",
    "Creature — Eldrazi",
    "5/8",
    "When you cast this spell, target opponent exiles the top four cards of their library, then you may put any number of land cards that player owns from exile onto the battlefield under your control."
  ]

def oblivionStone : CardDef :=
  fromOracle [
    "Oblivion Stone",
    "{3}",
    "Artifact",
    "{4}, {T}: Put a fate counter on target permanent.",
    "{5}, {T}, Sacrifice this artifact: Destroy each nonland permanent without a fate counter on it, then remove all fate counters from all permanents."
  ]

def omoQueenOfVesuva : CardDef :=
  fromOracle [
    "Omo, Queen of Vesuva",
    "{2}{G/U}",
    "Legendary Creature — Shapeshifter Noble",
    "1/5",
    "Whenever Omo enters or attacks, put an everything counter on each of up to one target land and up to one target creature.",
    "Each land with an everything counter on it is every land type in addition to its other types.",
    "Each nonland creature with an everything counter on it is every creature type."
  ]

def overclockedElectromancer : CardDef :=
  fromOracle [
    "Overclocked Electromancer",
    "{2}{R}",
    "Creature — Lizard Wizard",
    "2/2",
    "At the beginning of combat on your turn, you may pay {E}{E}{E}. If you do, put a +1/+1 counter on this creature.",
    "Whenever this creature attacks, double its power until end of turn.",
    "Whenever this creature deals combat damage to a creature, if that creature was dealt excess damage this turn, you get X {E}, where X is that excess damage."
  ]

def planarNexus : CardDef :=
  fromOracle [
    "Planar Nexus",
    "Land",
    "This land is every nonbasic land type. (Nonbasic land types include Cave, Desert, Gate, Lair, Locus, Mine, Power-Plant, Sphere, Tower, and Urza's.)",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color."
  ]

def poisonDartFrog : CardDef :=
  fromOracle [
    "Poison Dart Frog",
    "{1}{G}",
    "Creature — Frog",
    "1/1",
    "Reach",
    "{T}: Add one mana of any color.",
    "{2}: This creature gains deathtouch until end of turn."
  ]

def polygoyf : CardDef :=
  fromOracle [
    "Polygoyf",
    "{2}{G}",
    "Creature — Lhurgoyf",
    "*/1+*",
    "Trample, myriad (Whenever this creature attacks, for each opponent other than defending player, you may create a token copy that's tapped and attacking that player or a planeswalker they control. Exile the tokens at end of combat.)",
    "Polygoyf's power is equal to the number of card types among cards in all graveyards and its toughness is equal to that number plus 1."
  ]

def pyrogoyf : CardDef :=
  fromOracle [
    "Pyrogoyf",
    "{3}{R}",
    "Creature — Lhurgoyf",
    "*/1+*",
    "Pyrogoyf's power is equal to the number of card types among cards in all graveyards and its toughness is equal to that number plus 1.",
    "Whenever this creature or another Lhurgoyf creature you control enters, that creature deals damage equal to its power to any target."
  ]

def rampantFrogantua : CardDef :=
  fromOracle [
    "Rampant Frogantua",
    "{2}{G}",
    "Creature — Frog",
    "3/3",
    "Trample",
    "This creature gets +10/+10 for each player who has lost the game.",
    "Whenever this creature deals combat damage to a player, you may mill that many cards. Put any number of land cards from among them onto the battlefield tapped."
  ]

def ramunapExcavator : CardDef :=
  fromOracle [
    "Ramunap Excavator",
    "{2}{G}",
    "Creature — Snake Cleric",
    "2/3",
    "You may play lands from your graveyard."
  ]

def razorfieldRipper : CardDef :=
  fromOracle [
    "Razorfield Ripper",
    "{2}{W}",
    "Artifact Creature — Equipment Rhino",
    "3/3",
    "Whenever this creature or equipped creature attacks, you get {E} (an energy counter), then it gets +X/+X until end of turn, where X is the amount of {E} you have.",
    "Reconfigure—Pay {2} or {E}{E}{E}. (Pay {2} or {E}{E}{E}: Attach to target creature you control; or unattach from a creature. Reconfigure only as a sorcery. While attached, this isn't a creature.)"
  ]

def riveteersCharm : CardDef :=
  fromOracle [
    "Riveteers Charm",
    "{B}{R}{G}",
    "Instant",
    "Choose one —",
    "• Target opponent sacrifices a creature or planeswalker they control with the greatest mana value among creatures and planeswalkers they control.",
    "• Exile the top three cards of your library. Until your next end step, you may play those cards.",
    "• Exile target player's graveyard."
  ]

def ruinsOfOranRief : CardDef :=
  fromOracle [
    "Ruins of Oran-Rief",
    "Land",
    "This land enters tapped.",
    "{T}: Add {C}. ({C} represents colorless mana.)",
    "{T}: Put a +1/+1 counter on target colorless creature that entered this turn."
  ]

def sageOfTheMaze : CardDef :=
  fromOracle [
    "Sage of the Maze",
    "{2}{G}",
    "Creature — Elf Wizard",
    "1/3",
    "{T}: Add two mana in any combination of colors.",
    "{T}: Until end of turn, target land you control becomes an X/X Citizen creature with haste in addition to its other types, where X is twice the number of Gates you control. Activate only as a sorcery.",
    "Tap an untapped Gate you control: Untap this creature."
  ]

def salvationColossus : CardDef :=
  fromOracle [
    "Salvation Colossus",
    "{6}{W}{W}",
    "Artifact Creature — Construct",
    "9/9",
    "Flying, vigilance, trample",
    "Whenever you attack, other creatures you control get +2/+2 and gain indestructible until end of turn.",
    "Unearth—Pay eight {E}. (Pay eight energy counters: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def satyaAetherfluxGenius : CardDef :=
  fromOracle [
    "Satya, Aetherflux Genius",
    "{1}{U}{R}{W}",
    "Legendary Creature — Human Artificer",
    "3/5",
    "Menace, haste",
    "Whenever Satya attacks, create a tapped and attacking token that's a copy of up to one other target nontoken creature you control. You get {E}{E} (two energy counters). At the beginning of the next end step, sacrifice that token unless you pay an amount of {E} equal to its mana value."
  ]

def sawhornNemesis : CardDef :=
  fromOracle [
    "Sawhorn Nemesis",
    "{3}{R}",
    "Creature — Dinosaur",
    "2/4",
    "As this creature enters, choose a player.",
    "If a source would deal damage to the chosen player or a permanent they control, it deals double that damage instead."
  ]

def seersSundial : CardDef :=
  fromOracle [
    "Seer's Sundial",
    "{4}",
    "Artifact",
    "Landfall — Whenever a land you control enters, you may pay {2}. If you do, draw a card."
  ]

def selectiveObliteration : CardDef :=
  fromOracle [
    "Selective Obliteration",
    "{3}{C}{C}",
    "Sorcery",
    "Each player chooses a color. Then exile each permanent unless it's colorless or it's only the color its controller chose."
  ]

def shrineOfTheForsakenGods : CardDef :=
  fromOracle [
    "Shrine of the Forsaken Gods",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add {C}{C}. Spend this mana only to cast colorless spells. Activate only if you control seven or more lands."
  ]

def siegeGangLieutenant : CardDef :=
  fromOracle [
    "Siege-Gang Lieutenant",
    "{3}{R}",
    "Creature — Goblin",
    "2/2",
    "Lieutenant — At the beginning of combat on your turn, if you control your commander, create two 1/1 red Goblin creature tokens. Those tokens gain haste until end of turn.",
    "{2}, Sacrifice a Goblin: This creature deals 1 damage to any target."
  ]

def sifterOfSkulls : CardDef :=
  fromOracle [
    "Sifter of Skulls",
    "{3}{B}",
    "Creature — Eldrazi",
    "4/3",
    "Devoid (This card has no color.)",
    "Whenever another nontoken creature you control dies, create a 1/1 colorless Eldrazi Scion creature token. It has \"Sacrifice this token: Add {C}.\" ({C} represents colorless mana.)"
  ]

def silverquillLecturer : CardDef :=
  fromOracle [
    "Silverquill Lecturer",
    "{4}{W}",
    "Creature — Kor Wizard",
    "3/3",
    "Creature spells you cast have demonstrate. (Whenever you cast a creature spell, you may copy it. If you do, choose an opponent to also copy it. Each copy becomes a token.)"
  ]

def sireOfStagnation : CardDef :=
  fromOracle [
    "Sire of Stagnation",
    "{4}{U}{B}",
    "Creature — Eldrazi",
    "5/7",
    "Devoid (This card has no color.)",
    "Whenever a land an opponent controls enters, that player exiles the top two cards of their library and you draw two cards."
  ]

def skitteringInvasion : CardDef :=
  fromOracle [
    "Skittering Invasion",
    "{7}",
    "Kindred Sorcery — Eldrazi",
    "Create five 0/1 colorless Eldrazi Spawn creature tokens. They have \"Sacrifice this token: Add {C}.\""
  ]

def skullwinder : CardDef :=
  fromOracle [
    "Skullwinder",
    "{2}{G}",
    "Creature — Snake",
    "1/3",
    "Deathtouch",
    "When this creature enters, return target card from your graveyard to your hand, then choose an opponent. That player returns a card from their graveyard to their hand."
  ]

def spawnbedProtector : CardDef :=
  fromOracle [
    "Spawnbed Protector",
    "{7}",
    "Creature — Eldrazi",
    "6/8",
    "At the beginning of your end step, return up to one target Eldrazi creature card from your graveyard to your hand. Create two 1/1 colorless Eldrazi Scion creature tokens with \"Sacrifice this token: Add {C}.\""
  ]

def spawningBed : CardDef :=
  fromOracle [
    "Spawning Bed",
    "Land",
    "{T}: Add {C}.",
    "{6}, {T}, Sacrifice this land: Create three 1/1 colorless Eldrazi Scion creature tokens. They have \"Sacrifice this token: Add {C}.\""
  ]

def sphinxOfTheRevelation : CardDef :=
  fromOracle [
    "Sphinx of the Revelation",
    "{3}{W}{U}",
    "Artifact Creature — Sphinx",
    "4/5",
    "Flying, lifelink",
    "Whenever you gain life, you get that many {E} (energy counters).",
    "{W}{U}{U}, {T}, Pay X {E}: Draw X cards."
  ]

def stoneIdolGenerator : CardDef :=
  fromOracle [
    "Stone Idol Generator",
    "{5}",
    "Artifact",
    "Whenever a creature you control attacks, you get {E} (an energy counter).",
    "{T}, Pay six {E}: Create a 6/12 colorless Construct artifact creature token with trample. Activate only as a sorcery."
  ]

def sufferThePast : CardDef :=
  fromOracle [
    "Suffer the Past",
    "{X}{B}",
    "Instant",
    "Exile X target cards from target player's graveyard. For each card exiled this way, that player loses 1 life and you gain 1 life."
  ]

def sunkenPalace : CardDef :=
  fromOracle [
    "Sunken Palace",
    "Land — Cave",
    "This land enters tapped.",
    "{T}: Add {U}.",
    "{1}{U}, {T}, Exile seven cards from your graveyard: Add {U}. When you spend this mana to cast a spell or activate an ability, copy that spell or ability. You may choose new targets for the copy. (Mana abilities can't be copied.)"
  ]

def sylvanScrying : CardDef :=
  fromOracle [
    "Sylvan Scrying",
    "{1}{G}",
    "Sorcery",
    "Search your library for a land card, reveal it, put it into your hand, then shuffle."
  ]

def tarmogoyfNest : CardDef :=
  fromOracle [
    "Tarmogoyf Nest",
    "{2}{G}",
    "Kindred Enchantment — Lhurgoyf Aura",
    "Enchant land",
    "Enchanted land has \"{1}{G}, {T}: Create a Tarmogoyf token.\" (It's a {1}{G} Lhurgoyf creature with \"Tarmogoyf's power is equal to the number of card types among cards in all graveyards and its toughness is equal to that number plus 1.\")"
  ]

def tectonicEdge : CardDef :=
  fromOracle [
    "Tectonic Edge",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}, Sacrifice this land: Destroy target nonbasic land. Activate only if an opponent controls four or more lands."
  ]

def temptWithMayhem : CardDef :=
  fromOracle [
    "Tempt with Mayhem",
    "{1}{R}{R}",
    "Instant",
    "Tempting offer — Choose target instant or sorcery spell. Each opponent may copy that spell and may choose new targets for the copy they control. You copy that spell once plus an additional time for each opponent who copied the spell this way. You may choose new targets for the copies you control."
  ]

def tendoIceBridge : CardDef :=
  fromOracle [
    "Tendo Ice Bridge",
    "Land",
    "This land enters with a charge counter on it.",
    "{T}: Add {C}.",
    "{T}, Remove a charge counter from this land: Add one mana of any color."
  ]

def terastodon : CardDef :=
  fromOracle [
    "Terastodon",
    "{6}{G}{G}",
    "Creature — Elephant",
    "9/9",
    "When this creature enters, you may destroy up to three target noncreature permanents. For each permanent put into a graveyard this way, its controller creates a 3/3 green Elephant creature token."
  ]

def tombOfTheSpiritDragon : CardDef :=
  fromOracle [
    "Tomb of the Spirit Dragon",
    "Land",
    "{T}: Add {C}.",
    "{2}, {T}: You gain 1 life for each colorless creature you control."
  ]

def trenchpost : CardDef :=
  fromOracle [
    "Trenchpost",
    "Land — Locus",
    "{T}: Add {C}.",
    "{3}, {T}: Target player mills a card for each Locus you control."
  ]

def twinsOfDiscord : CardDef :=
  fromOracle [
    "Twins of Discord",
    "{7}",
    "Creature — Eldrazi",
    "8/6",
    "Whenever you attack, choose odd or even. Creatures with mana value of that quality can't block this turn. (Zero is even.)",
    "Each other colorless creature you control has bloodthirst 2. (If an opponent was dealt damage this turn, that creature enters with two additional +1/+1 counters on it.)"
  ]

def uginTheIneffable : CardDef :=
  fromOracle [
    "Ugin, the Ineffable",
    "{6}",
    "Legendary Planeswalker — Ugin",
    "Loyalty: 4",
    "Colorless spells you cast cost {2} less to cast.",
    "+1: Exile the top card of your library face down and look at it. Create a 2/2 colorless Spirit creature token. When that token leaves the battlefield, put the exiled card into your hand.",
    "−3: Destroy target permanent that's one or more colors."
  ]

def uginsInsight : CardDef :=
  fromOracle [
    "Ugin's Insight",
    "{3}{U}{U}",
    "Sorcery",
    "Scry X, where X is the greatest mana value among permanents you control, then draw three cards."
  ]

def ulalekFusedAtrocity : CardDef :=
  fromOracle [
    "Ulalek, Fused Atrocity",
    "{C/W}{C/U}{C/B}{C/R}{C/G}",
    "Legendary Creature — Eldrazi",
    "2/5",
    "Devoid (This card has no color.)",
    "Whenever you cast an Eldrazi spell, you may pay {C}{C}. If you do, copy all spells you control, then copy all other activated and triggered abilities you control. You may choose new targets for the copies. (Mana abilities can't be copied.)"
  ]

def ulamogsCrusher : CardDef :=
  fromOracle [
    "Ulamog's Crusher",
    "{8}",
    "Creature — Eldrazi",
    "8/8",
    "Annihilator 2 (Whenever this creature attacks, defending player sacrifices two permanents of their choice.)",
    "This creature attacks each combat if able."
  ]

def ulamogsDreadsire : CardDef :=
  fromOracle [
    "Ulamog's Dreadsire",
    "{10}",
    "Creature — Eldrazi",
    "10/10",
    "Vigilance",
    "Ward—Sacrifice a permanent with mana value 1 or greater.",
    "{T}: Create a 10/10 colorless Eldrazi creature token."
  ]

def ulamogsNullifier : CardDef :=
  fromOracle [
    "Ulamog's Nullifier",
    "{2}{U}{B}",
    "Creature — Eldrazi Processor",
    "2/3",
    "Devoid (This card has no color.)",
    "Flash",
    "Flying",
    "When this creature enters, you may put two cards your opponents own from exile into their owners' graveyards. If you do, counter target spell."
  ]

def ulvenwaldHydra : CardDef :=
  fromOracle [
    "Ulvenwald Hydra",
    "{4}{G}{G}",
    "Creature — Hydra",
    "*/*",
    "Reach",
    "Ulvenwald Hydra's power and toughness are each equal to the number of lands you control.",
    "When this creature enters, you may search your library for a land card, put it onto the battlefield tapped, then shuffle."
  ]

def urbanEvolution : CardDef :=
  fromOracle [
    "Urban Evolution",
    "{3}{G}{U}",
    "Sorcery",
    "Draw three cards. You may play an additional land this turn."
  ]

def urzasMine : CardDef :=
  fromOracle [
    "Urza's Mine",
    "Land — Urza's Mine",
    "{T}: Add {C}. If you control an Urza's Power-Plant and an Urza's Tower, add {C}{C} instead."
  ]

def urzasPowerPlant : CardDef :=
  fromOracle [
    "Urza's Power Plant",
    "Land — Urza's Power-Plant",
    "{T}: Add {C}. If you control an Urza's Mine and an Urza's Tower, add {C}{C} instead."
  ]

def urzasTower : CardDef :=
  fromOracle [
    "Urza's Tower",
    "Land — Urza's Tower",
    "{T}: Add {C}. If you control an Urza's Mine and an Urza's Power-Plant, add {C}{C}{C} instead."
  ]

def vesuva : CardDef :=
  fromOracle [
    "Vesuva",
    "Land",
    "You may have this land enter tapped as a copy of any land on the battlefield."
  ]

def vileRedeemer : CardDef :=
  fromOracle [
    "Vile Redeemer",
    "{2}{G}",
    "Creature — Eldrazi",
    "3/3",
    "Devoid (This card has no color.)",
    "Flash",
    "When you cast this spell, you may pay {C}. If you do, create a 1/1 colorless Eldrazi Scion creature token for each nontoken creature that died under your control this turn. Those tokens have \"Sacrifice this token: Add {C}.\""
  ]

def volatileFault : CardDef :=
  fromOracle [
    "Volatile Fault",
    "Land — Cave",
    "{T}: Add {C}.",
    "{1}, {T}, Sacrifice this land: Destroy target nonbasic land an opponent controls. That player may search their library for a basic land card, put it onto the battlefield, then shuffle. You create a Treasure token."
  ]

def wonderscapeSage : CardDef :=
  fromOracle [
    "Wonderscape Sage",
    "{1}{U}",
    "Creature — Moonfolk Wizard",
    "1/3",
    "Flying",
    "{T}, Return a land you control to its owner's hand: Draw a card. Then discard a card unless that land had a nonbasic land type."
  ]

def yavimayaCradleOfGrowth : CardDef :=
  fromOracle [
    "Yavimaya, Cradle of Growth",
    "Legendary Land",
    "Each land is a Forest in addition to its other land types."
  ]

def ziatoraTheIncinerator : CardDef :=
  fromOracle [
    "Ziatora, the Incinerator",
    "{3}{B}{R}{G}",
    "Legendary Creature — Demon Dragon",
    "6/6",
    "Flying",
    "At the beginning of your end step, you may sacrifice another creature. When you do, Ziatora deals damage equal to that creature's power to any target and you create three Treasure tokens."
  ]

/-- Every unique playable card in *Modern Horizons 3 Commander* (M3C). -/
def modernHorizons3CommanderCards : Array CardDef := #[
  acidicSlime, adarkarWastes, aetherHub, aetherRefinery,
  aethergeodeMiner, aethersphereHarvester, aethersquallAncient, aetherstormRoc,
  aethertideWhale, aetherworksMarvel, aggressiveBiomancy, akromasWill,
  allIsDust, altarOfTheGoyf, ancientStirrings, angelOfInvention,
  angelicAberration, anger, apexDevastator, arcaneDenial,
  arcaneSignet, archonOfCruelty, artisanOfKozilek, ashBarrens,
  auroraShifter, austereCommand, avengerOfZendikar, awakeningZone,
  azlaskTheSwellingScourge, azoriusChancery, barrowgoyf, basiliskGate,
  battlefieldForge, beastWithin, benthicAnomaly, bidentOfThassa,
  bismuthMindrender, bituminousBlast, blastZone, blasterHulk,
  bloodbraidChallenger, bloodbraidElf, bondersEnclave, brawn,
  broodmateTyrant, brudicladTelchorEngineer, brushland, burnishedHart,
  canyonSlough, cascadingCataracts, castleVantress, cavesOfKoilos,
  caythFamedMechanist, chandrasIgnition, chitteringDispatcher, chromaticLantern,
  cinderGlade, cloudpost, coalitionRelic, combustibleGearhulk,
  commandTower, confiscationCoup, conversionApparatus, copyLand,
  coramTheUndertaker, corruptedCrossroads, covetedJewel, cribSwap,
  curseOfTheSwine, dakmorSalvage, darkDepths, deadbridgeChant,
  deathreapRitual, decoctionModule, deepfathomSkulker, demolitionField,
  desertOfTheIndomitable, desertOfTheMindful, desertWarfare, disaTheRestless,
  dreamrootCascade, dreamstoneHedron, drownInDreams, drownerOfHope,
  dryadOfTheIlysianGrove, elderDeepFiend, eldraziConfluence, eldraziConscription,
  eldraziDisplacer, eldraziMonument, eldraziTemple, eldritchImmunity,
  elvishRejuvenator, endbringer, eraOfInnovation, eternalWitness,
  eurekaMoment, evacuation, everflowingChalice, evolvingWilds,
  exoticOrchard, expeditionMap, exterminatorMagmarch, faithlessLooting,
  farewell, filigreeRacer, finalAct, finaleOfRevelation,
  findFinality, floodedGrove, floriferousVinewall, fogBank,
  forgottenCave, forsakenMonument, frostboilSnarl, furycalmSnarl,
  garrukApexPredator, garruksUprising, glimmerOfGenius, glimmerpost,
  gluttonousHellkite, goldspanDragon, gontisAetherHeart, grappleWithThePast,
  graveshifter, grenzoHavocRaiser, grislySalvage, gristTheHungerTide,
  growthSpiral, harmonize, hashepOasis, hedronArchive,
  heraldsHorn, hiddenCataract, hiddenNursery, hideousTaskmaster,
  horizonOfProgress, hourOfPromise, hourglassOfTheLost, hydraBroodmaster,
  hydroidKrasis, idolOfOblivion, ignobleHierarch, imprisonedInTheMoon,
  infestedThrinax, inversionBehemoth, izoniThousandEyed, izzetBoilerworks,
  junjiTheMidnightSky, jyotiMoagAncient, karplusanForest, kessigWolfRun,
  kolaghansCommand, kozileksReturn, lairOfTheHydra, lazotepQuarry,
  legionLoyalty, lhurgoyf, lightningGreaves, lightningRunner,
  lilianaDeathsMajesty, llanowarWastes, localizedDestruction, lumberingFalls,
  lushOasis, maelstromPulse, magusOfTheCandelabra, manaReflection,
  marchFromVelisVel, maskwoodNexus, midnightClock, mirageMirror,
  morophonTheBoundless, mortivore, mossfireValley, mutatedCultist,
  myrBattlesphere, myriadLandscape, mysticForge, mysticGate,
  mysticMonastery, necrogoyf, nissaStewardOfElements, oblivionSower,
  oblivionStone, omoQueenOfVesuva, opalPalace, overclockedElectromancer,
  overflowingBasin, pathOfAncestry, planarNexus, poisonDartFrog,
  polygoyf, pongify, portTown, prairieStream,
  professionalFaceBreaker, propaganda, pyrogoyf, quandrixCampus,
  ragingRavine, rampagingBaloths, rampantFrogantua, rampantGrowth,
  ramunapExcavator, razorfieldRipper, reliquaryTower, replicationTechnique,
  returnOfTheWildspeaker, rishkarsExpertise, riveteersCharm, riveteersOverlook,
  ruinsOfOranRief, sageOfTheMaze, sakuraTribeElder, salvationColossus,
  satyaAetherfluxGenius, satyrWayfinder, savageLands, sawhornNemesis,
  scuteSwarm, secludedCourtyard, seersSundial, selectiveObliteration,
  selvalaHeartOfTheWilds, shadowbloodRidge, shelteredThicket, shivanReef,
  shrineOfTheForsakenGods, siegeGangLieutenant, sifterOfSkulls, silverquillLecturer,
  simicGrowthChamber, simicGuildgate, sireOfStagnation, skitteringInvasion,
  skullwinder, skyclaveApparition, smolderingMarsh, solRing,
  solemnSimulacrum, spawnbedProtector, spawningBed, sphinxOfTheRevelation,
  stitchersSupplier, stoneIdolGenerator, sufferThePast, sulfurousSprings,
  summaryDismissal, sunkenPalace, swordsToPlowshares, sylvanScrying,
  syphonMind, syrKonradTheGrim, taintedPeak, taintedWood,
  talismanOfConviction, talismanOfCreativity, talismanOfCuriosity, talismanOfDominance,
  talismanOfImpulse, talismanOfIndulgence, talismanOfProgress, talismanOfResilience,
  talonGatesOfMadara, tarmogoyfNest, tatyovaBenthicDruid, tectonicEdge,
  templeOfAbandon, templeOfEnlightenment, templeOfEpiphany, templeOfMalady,
  templeOfMalice, templeOfMystery, templeOfSilence, templeOfTriumph,
  temptWithMayhem, tendoIceBridge, terastodon, terminate,
  terramorphicExpanse, tezzeretsGambit, theReaverCleaver, thespiansStage,
  thornwoodFalls, tombOfTheSpiritDragon, tranquilThicket, treasureCruise,
  trenchpost, twinsOfDiscord, uginTheIneffable, uginsInsight,
  ulalekFusedAtrocity, ulamogsCrusher, ulamogsDreadsire, ulamogsNullifier,
  ulvenwaldHydra, unclaimedTerritory, undergroundRiver, urbanEvolution,
  uroTitanOfNaturesWrath, urzasMine, urzasPowerPlant, urzasTower,
  vesuva, vileRedeemer, vineglimmerSnarl, viridescentBog,
  vivienReid, volatileFault, warpingWail, wastes,
  wayfarersBauble, whirlerVirtuoso, wonderscapeSage, worldBreaker,
  yavimayaCoast, yavimayaCradleOfGrowth, yavimayaElder, ziatoraTheIncinerator
]

end Mtg.Engine.Catalog
