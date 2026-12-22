import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Catalog.TheZetaSet

/-!
# The Lost Caverns of Ixalan Commander catalog

Oracle characteristics for every unique playable card in *The Lost Caverns of Ixalan
Commander* (LCC). Each new card is defined by its official Gatherer Oracle text, and
every rules line is modeled: no card keeps a line as printed text. Reprints
already defined in earlier catalog modules are reused directly.

Source: Gatherer set `LCC` (https://gatherer.wizards.com/sets/LCC; 380 English entries
deduplicating to 313 unique playable Oracle cards: 149 new cards including 5 Craft
transforming DFCs, 1 Adventure card, 1 Split Aftermath card, 1 Leveler, and 1 Saga,
plus 164 reprints). When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def admiralBeckettBrass : CardDef :=
  fromOracle [
    "Admiral Beckett Brass",
    "{1}{U}{B}{R}",
    "Legendary Creature — Human Pirate",
    "3/3",
    "Other Pirates you control get +1/+1.",
    "At the beginning of your end step, gain control of target nonland permanent controlled by a player who was dealt combat damage by three or more Pirates this turn."
  ]

def admiralBrassUnsinkable : CardDef :=
  fromOracle [
    "Admiral Brass, Unsinkable",
    "{2}{U}{B}{R}",
    "Legendary Creature — Human Pirate",
    "3/3",
    "When Admiral Brass enters, mill four cards.",
    "At the beginning of combat on your turn, you may return target Pirate creature card from your graveyard to the battlefield with a finality counter on it. It has base power and toughness 4/4. It gains haste until end of turn. (If a creature with a finality counter on it would die, exile it instead.)"
  ]

def altarOfTheWretched : CardDef :=
  fromOracle [
    "Altar of the Wretched",
    "{2}{B}",
    "Artifact",
    "When this artifact enters, you may sacrifice a nontoken creature. If you do, draw X cards, then mill X cards, where X is that creature's power.",
    "Craft with one or more creatures {2}{B}{B}",
    "{2}{B}: Return this card from your graveyard to your hand.",
    "//",
    "Wretched Bonemass",
    "Creature — Skeleton Horror",
    "*/*",
    "Color indicator: Black",
    "Wretched Bonemass's power and toughness are each equal to the total power of the exiled cards used to craft it.",
    "This creature has flying as long as an exiled card used to craft it has flying. The same is true for first strike, double strike, deathtouch, haste, hexproof, indestructible, lifelink, menace, protection, reach, trample, and vigilance."
  ]

def amuletOfVigor : CardDef :=
  fromOracle [
    "Amulet of Vigor",
    "{1}",
    "Artifact",
    "Whenever a permanent you control enters tapped, untap it."
  ]

def apexAltisaur : CardDef :=
  fromOracle [
    "Apex Altisaur",
    "{7}{G}{G}",
    "Creature — Dinosaur",
    "10/10",
    "When this creature enters, it fights up to one target creature you don't control.",
    "Enrage — Whenever this creature is dealt damage, it fights up to one target creature you don't control."
  ]

def archOfOrazca : CardDef :=
  fromOracle [
    "Arch of Orazca",
    "Land",
    "Ascend (If you control ten or more permanents, you get the city's blessing for the rest of the game.)",
    "{T}: Add {C}.",
    "{5}, {T}: Draw a card. Activate only if you have the city's blessing."
  ]

def armMountedAnchor : CardDef :=
  fromOracle [
    "Arm-Mounted Anchor",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2 and has menace.",
    "Whenever equipped creature deals combat damage to a player, draw two cards. Then discard two cards unless you discard a Pirate card.",
    "Equip {2}. This ability costs {2} less to activate if you have one or fewer cards in hand."
  ]

def atzocanSeer : CardDef :=
  fromOracle [
    "Atzocan Seer",
    "{1}{G}{W}",
    "Creature — Human Druid",
    "2/3",
    "{T}: Add one mana of any color.",
    "Sacrifice this creature: Return target Dinosaur card from your graveyard to your hand."
  ]

def azureFleetAdmiral : CardDef :=
  fromOracle [
    "Azure Fleet Admiral",
    "{3}{U}",
    "Creature — Human Pirate",
    "3/3",
    "When this creature enters, you become the monarch.",
    "This creature can't be blocked by creatures the monarch controls."
  ]

def bellowingAegisaur : CardDef :=
  fromOracle [
    "Bellowing Aegisaur",
    "{5}{W}",
    "Creature — Dinosaur",
    "3/5",
    "Enrage — Whenever this creature is dealt damage, put a +1/+1 counter on each other creature you control."
  ]

def benthicBiomancer : CardDef :=
  fromOracle [
    "Benthic Biomancer",
    "{U}",
    "Creature — Merfolk Wizard Mutant",
    "1/1",
    "{1}{U}: Adapt 1. (If this creature has no +1/+1 counters on it, put a +1/+1 counter on it.)",
    "Whenever one or more +1/+1 counters are put on this creature, draw a card, then discard a card."
  ]

def bladeOfTheBloodchief : CardDef :=
  fromOracle [
    "Blade of the Bloodchief",
    "{1}",
    "Artifact — Equipment",
    "Whenever a creature dies, put a +1/+1 counter on equipped creature. If equipped creature is a Vampire, put two +1/+1 counters on it instead.",
    "Equip {1}"
  ]

def bloodMoney : CardDef :=
  fromOracle [
    "Blood Money",
    "{5}{B}{B}",
    "Sorcery",
    "Destroy all creatures. For each nontoken creature destroyed this way, you create a tapped Treasure token."
  ]

def bloodlineNecromancer : CardDef :=
  fromOracle [
    "Bloodline Necromancer",
    "{4}{B}",
    "Creature — Vampire Wizard",
    "3/2",
    "Lifelink",
    "When this creature enters, you may return target Vampire or Wizard creature card from your graveyard to the battlefield."
  ]

def bloodtracker : CardDef :=
  fromOracle [
    "Bloodtracker",
    "{3}{B}",
    "Creature — Vampire Wizard",
    "2/2",
    "Flying",
    "{B}, Pay 2 life: Put a +1/+1 counter on this creature.",
    "When this creature leaves the battlefield, draw a card for each +1/+1 counter on it."
  ]

def broadsideBombardiers : CardDef :=
  fromOracle [
    "Broadside Bombardiers",
    "{2}{R}",
    "Creature — Goblin Pirate",
    "2/2",
    "Menace, haste",
    "Boast — Sacrifice another creature or artifact: This creature deals damage equal to 2 plus the sacrificed permanent's mana value to any target. (Activate only if this creature attacked this turn and only once each turn.)"
  ]

def bronzebeakForagers : CardDef :=
  fromOracle [
    "Bronzebeak Foragers",
    "{3}{W}",
    "Creature — Dinosaur",
    "3/4",
    "When this creature enters, for each opponent, exile up to one target nonland permanent that player controls until this creature leaves the battlefield.",
    "{X}{W}: Put target card with mana value X exiled with this creature into its owner's graveyard. You gain X life."
  ]

def butcherOfMalakir : CardDef :=
  fromOracle [
    "Butcher of Malakir",
    "{5}{B}{B}",
    "Creature — Vampire Warrior",
    "5/4",
    "Flying",
    "Whenever this creature or another creature you control dies, each opponent sacrifices a creature of their choice."
  ]

def bygoneMarvels : CardDef :=
  fromOracle [
    "Bygone Marvels",
    "{G}{G}",
    "Sorcery",
    "Descend 8 — When you cast this spell, if there are eight or more permanent cards in your graveyard, copy this spell twice. You may choose new targets for the copies.",
    "Return target permanent card from your graveyard to your hand. Exile Bygone Marvels."
  ]

def carmenCruelSkymarcher : CardDef :=
  fromOracle [
    "Carmen, Cruel Skymarcher",
    "{3}{W}{B}",
    "Legendary Creature — Vampire Soldier",
    "2/2",
    "Flying",
    "Whenever a player sacrifices a permanent, put a +1/+1 counter on Carmen and you gain 1 life.",
    "Whenever Carmen attacks, return up to one target permanent card with mana value less than or equal to Carmen's power from your graveyard to the battlefield."
  ]

def chaliceOfTheVoid : CardDef :=
  fromOracle [
    "Chalice of the Void",
    "{X}{X}",
    "Artifact",
    "This artifact enters with X charge counters on it.",
    "Whenever a player casts a spell with mana value equal to the number of charge counters on this artifact, counter that spell."
  ]

def championOfDusk : CardDef :=
  fromOracle [
    "Champion of Dusk",
    "{3}{B}{B}",
    "Creature — Vampire Knight",
    "4/4",
    "When this creature enters, you draw X cards and you lose X life, where X is the number of Vampires you control."
  ]

def charismaticConqueror : CardDef :=
  fromOracle [
    "Charismatic Conqueror",
    "{1}{W}",
    "Creature — Vampire Soldier",
    "2/2",
    "Vigilance",
    "Whenever an artifact or creature an opponent controls enters untapped, they may tap that permanent. If they don't, you create a 1/1 white Vampire creature token with lifelink."
  ]

def clavilenoFirstOfTheBlessed : CardDef :=
  fromOracle [
    "Clavileño, First of the Blessed",
    "{1}{W}{B}",
    "Legendary Creature — Vampire Cleric",
    "2/2",
    "Whenever you attack, target attacking Vampire that isn't a Demon becomes a Demon in addition to its other types. It gains \"When this creature dies, draw a card and create a tapped 4/3 white and black Vampire Demon creature token with flying.\""
  ]

def coatOfArms : CardDef :=
  fromOracle [
    "Coat of Arms",
    "{5}",
    "Artifact",
    "Each creature gets +1/+1 for each other creature on the battlefield that shares at least one creature type with it. (For example, if two Goblin Warriors and a Goblin Shaman are on the battlefield, each gets +2/+2.)"
  ]

def coercivePortal : CardDef :=
  fromOracle [
    "Coercive Portal",
    "{4}",
    "Artifact",
    "Will of the council — At the beginning of your upkeep, starting with you, each player votes for carnage or homage. If carnage gets more votes, sacrifice this artifact and destroy all nonland permanents. If homage gets more votes or the vote is tied, draw a card."
  ]

def coerciveRecruiter : CardDef :=
  fromOracle [
    "Coercive Recruiter",
    "{4}{R}",
    "Creature — Orc Pirate",
    "4/3",
    "Whenever this creature or another Pirate you control enters, gain control of target creature until end of turn. Untap that creature. Until end of turn, it gains haste and becomes a Pirate in addition to its other types."
  ]

def commitMemory : CardDef :=
  fromOracle [
    "Commit",
    "{3}{U}",
    "Instant",
    "Put target spell or nonland permanent into its owner's library second from the top.",
    "//SPLIT//",
    "Memory",
    "{4}{U}{U}",
    "Sorcery",
    "Aftermath (Cast this spell only from your graveyard. Then exile it.)",
    "Each player shuffles their hand and graveyard into their library, then draws seven cards."
  ]

def contestOfClaws : CardDef :=
  fromOracle [
    "Contest of Claws",
    "{1}{G}",
    "Sorcery",
    "Target creature you control deals damage equal to its power to another target creature. If excess damage was dealt this way, discover X, where X is that excess damage. (Exile cards from the top of your library until you exile a nonland card with that mana value or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def coralhelmCommander : CardDef :=
  fromOracle [
    "Coralhelm Commander",
    "{U}{U}",
    "Creature — Merfolk Soldier",
    "2/2",
    "Level up {1} ({1}: Put a level counter on this. Level up only as a sorcery.)",
    "LEVEL 2-3",
    "3/3",
    "Flying",
    "LEVEL 4+",
    "4/4",
    "Flying",
    "Other Merfolk creatures you control get +1/+1."
  ]

def cordialVampire : CardDef :=
  fromOracle [
    "Cordial Vampire",
    "{B}{B}",
    "Creature — Vampire",
    "1/1",
    "Whenever this creature or another creature dies, put a +1/+1 counter on each Vampire you control."
  ]

def cruelCelebrant : CardDef :=
  fromOracle [
    "Cruel Celebrant",
    "{W}{B}",
    "Creature — Vampire",
    "1/2",
    "Whenever this creature or another creature or planeswalker you control dies, each opponent loses 1 life and you gain 1 life."
  ]

def daringSaboteur : CardDef :=
  fromOracle [
    "Daring Saboteur",
    "{1}{U}",
    "Creature — Human Pirate",
    "2/1",
    "{2}{U}: This creature can't be blocked this turn.",
    "Whenever this creature deals combat damage to a player, you may draw a card. If you do, discard a card."
  ]

def deathgorgeScavenger : CardDef :=
  fromOracle [
    "Deathgorge Scavenger",
    "{2}{G}",
    "Creature — Dinosaur",
    "3/2",
    "Whenever this creature enters or attacks, you may exile target card from a graveyard. If a creature card is exiled this way, you gain 2 life. If a noncreature card is exiled this way, this creature gets +1/+1 until end of turn."
  ]

def deeprootElite : CardDef :=
  fromOracle [
    "Deeproot Elite",
    "{1}{G}",
    "Creature — Merfolk Warrior",
    "1/1",
    "Whenever another Merfolk you control enters, put a +1/+1 counter on target Merfolk you control."
  ]

def deeprootHistorian : CardDef :=
  fromOracle [
    "Deeproot Historian",
    "{3}{G}",
    "Creature — Merfolk Druid",
    "3/3",
    "Merfolk and Druid cards in your graveyard have retrace. (You may cast cards with retrace from your graveyard by discarding a land card in addition to paying their other costs.)"
  ]

def deeprootWaters : CardDef :=
  fromOracle [
    "Deeproot Waters",
    "{2}{U}",
    "Enchantment",
    "Whenever you cast a Merfolk spell, create a 1/1 blue Merfolk creature token with hexproof. (A creature with hexproof can't be the target of spells or abilities your opponents control.)"
  ]

def departedDeckhand : CardDef :=
  fromOracle [
    "Departed Deckhand",
    "{1}{U}",
    "Creature — Spirit Pirate",
    "2/2",
    "When this creature becomes the target of a spell, sacrifice it.",
    "This creature can't be blocked except by Spirits.",
    "{3}{U}: Another target creature you control can't be blocked this turn except by Spirits."
  ]

def dinosaurEgg : CardDef :=
  fromOracle [
    "Dinosaur Egg",
    "{1}{G}",
    "Creature — Dinosaur Egg",
    "0/3",
    "Evolve (Whenever a creature you control enters, if that creature has greater power or toughness than this creature, put a +1/+1 counter on this creature.)",
    "When this creature dies, you may discover X, where X is its toughness."
  ]

def donAndresTheRenegade : CardDef :=
  fromOracle [
    "Don Andres, the Renegade",
    "{1}{U}{B}{R}",
    "Legendary Creature — Vampire Pirate",
    "4/3",
    "Each creature you control but don't own gets +2/+2, has menace and deathtouch, and is a Pirate in addition to its other types.",
    "Whenever you cast a noncreature spell you don't own, create two tapped Treasure tokens."
  ]

def dranaLiberatorOfMalakir : CardDef :=
  fromOracle [
    "Drana, Liberator of Malakir",
    "{1}{B}{B}",
    "Legendary Creature — Vampire Ally",
    "2/3",
    "Flying, first strike",
    "Whenever Drana deals combat damage to a player, put a +1/+1 counter on each attacking creature you control."
  ]

def duskLegionSergeant : CardDef :=
  fromOracle [
    "Dusk Legion Sergeant",
    "{1}{B}",
    "Creature — Vampire Soldier",
    "2/2",
    "Menace",
    "{1}{B}, Sacrifice this creature: Each nontoken Vampire creature you control gains persist until end of turn. (When it dies, if it had no -1/-1 counters on it, return it to the battlefield under its owner's control with a -1/-1 counter on it.)"
  ]

def duskLegionZealot : CardDef :=
  fromOracle [
    "Dusk Legion Zealot",
    "{1}{B}",
    "Creature — Vampire Soldier",
    "1/1",
    "When this creature enters, you draw a card and you lose 1 life."
  ]

def elendasHierophant : CardDef :=
  fromOracle [
    "Elenda's Hierophant",
    "{2}{W}",
    "Creature — Vampire Cleric",
    "1/1",
    "Flying",
    "Whenever you gain life, put a +1/+1 counter on this creature.",
    "When this creature dies, create X 1/1 white Vampire creature tokens with lifelink, where X is its power."
  ]

def elendaTheDuskRose : CardDef :=
  fromOracle [
    "Elenda, the Dusk Rose",
    "{2}{W}{B}",
    "Legendary Creature — Vampire Knight",
    "1/1",
    "Lifelink",
    "Whenever another creature dies, put a +1/+1 counter on Elenda.",
    "When Elenda dies, create X 1/1 white Vampire creature tokens with lifelink, where X is Elenda's power."
  ]

def emperorMihailIi : CardDef :=
  fromOracle [
    "Emperor Mihail II",
    "{1}{U}{U}",
    "Legendary Creature — Merfolk Noble",
    "3/3",
    "You may look at the top card of your library any time.",
    "You may cast Merfolk spells from the top of your library.",
    "Whenever you cast a Merfolk spell, you may pay {1}. If you do, create a 1/1 blue Merfolk creature token."
  ]

def etchingsOfTheChosen : CardDef :=
  fromOracle [
    "Etchings of the Chosen",
    "{1}{W}{B}",
    "Enchantment",
    "As this enchantment enters, choose a creature type.",
    "Creatures you control of the chosen type get +1/+1.",
    "{1}, Sacrifice a creature of the chosen type: Target creature you control gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def exquisiteBlood : CardDef :=
  fromOracle [
    "Exquisite Blood",
    "{4}{B}",
    "Enchantment",
    "Whenever an opponent loses life, you gain that much life."
  ]

def eyeOfOjerTaq : CardDef :=
  fromOracle [
    "Eye of Ojer Taq",
    "{3}",
    "Artifact",
    "{T}: Add one mana of any color.",
    "Craft with two that share a card type {6} ({6}, Exile this artifact, Exile the two from among other permanents you control and/or cards from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Apex Observatory",
    "Artifact",
    "This artifact enters tapped. As it enters, choose a card type shared among two exiled cards used to craft it.",
    "{T}: The next spell you cast this turn of the chosen type can be cast without paying its mana cost."
  ]

def fathomFleetCaptain : CardDef :=
  fromOracle [
    "Fathom Fleet Captain",
    "{1}{B}",
    "Creature — Human Pirate",
    "2/1",
    "Menace",
    "Whenever this creature attacks, if you control another nontoken Pirate, you may pay {2}. If you do, create a 2/2 black Pirate creature token with menace."
  ]

def fistOfSuns : CardDef :=
  fromOracle [
    "Fist of Suns",
    "{3}",
    "Artifact",
    "You may pay {W}{U}{B}{R}{G} rather than pay the mana cost for spells you cast."
  ]

def franciscoFowlMarauder : CardDef :=
  fromOracle [
    "Francisco, Fowl Marauder",
    "{1}{B}",
    "Legendary Creature — Bird Pirate",
    "0/1",
    "Flying",
    "Francisco can't block.",
    "Whenever one or more Pirates you control deal damage to a player, Francisco explores.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def fromTheRubble : CardDef :=
  fromOracle [
    "From the Rubble",
    "{4}{W}{W}",
    "Enchantment",
    "As this enchantment enters, choose a creature type.",
    "At the beginning of your end step, return target creature card of the chosen type from your graveyard to the battlefield with a finality counter on it. (If a creature with a finality counter on it would die, exile it instead.)"
  ]

def gemcutterBuccaneer : CardDef :=
  fromOracle [
    "Gemcutter Buccaneer",
    "{3}{R}",
    "Creature — Orc Pirate Artificer",
    "1/3",
    "Whenever this creature or another Pirate you control enters, create a tapped Treasure token.",
    "Treasures you control are Equipment in addition to their other types and have \"Equipped creature gets +2/+0,\" equip Pirate {1}, and equip {3}."
  ]

def ghostOfRamirezDepietro : CardDef :=
  fromOracle [
    "Ghost of Ramirez DePietro",
    "{2}{U}",
    "Legendary Creature — Spirit Pirate",
    "2/3",
    "Ghost of Ramirez DePietro can't be blocked by creatures with toughness 3 or greater.",
    "Whenever Ghost of Ramirez DePietro deals combat damage to a player, choose up to one target card in a graveyard that was discarded or put there from a library this turn. Put that card into its owner's hand.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def glassCastHeart : CardDef :=
  fromOracle [
    "Glass-Cast Heart",
    "{2}{B}",
    "Artifact",
    "Whenever one or more Vampires you control attack, create a Blood token. (It's an artifact with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")",
    "{B}, {T}, Pay 1 life: Create a 1/1 white and black Vampire creature token with lifelink.",
    "{B}{B}, {T}, Sacrifice this artifact and thirteen Blood tokens: Each opponent loses 13 life and you gain 13 life."
  ]

def hakbalOfTheSurgingSoul : CardDef :=
  fromOracle [
    "Hakbal of the Surging Soul",
    "{2}{G}{U}",
    "Legendary Creature — Merfolk Scout",
    "3/3",
    "At the beginning of combat on your turn, each Merfolk creature you control explores. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on the exploring creature, then put the card back or put it into your graveyard.)",
    "Whenever Hakbal attacks, you may put a land card from your hand onto the battlefield. If you don't, draw a card."
  ]

def heirloomBlade : CardDef :=
  fromOracle [
    "Heirloom Blade",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +3/+1.",
    "Whenever equipped creature dies, you may reveal cards from the top of your library until you reveal a creature card that shares a creature type with it. Put that card into your hand and the rest on the bottom of your library in a random order.",
    "Equip {1}"
  ]

def heraldOfSecretStreams : CardDef :=
  fromOracle [
    "Herald of Secret Streams",
    "{3}{U}",
    "Creature — Merfolk Warrior",
    "2/3",
    "Creatures you control with +1/+1 counters on them can't be blocked."
  ]

def iconOfAncestry : CardDef :=
  fromOracle [
    "Icon of Ancestry",
    "{3}",
    "Artifact",
    "As this artifact enters, choose a creature type.",
    "Creatures you control of the chosen type get +1/+1.",
    "{3}, {T}: Look at the top three cards of your library. You may reveal a creature card of the chosen type from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def illustriousWanderglyph : CardDef :=
  fromOracle [
    "Illustrious Wanderglyph",
    "{4}{W}",
    "Artifact Creature — Golem",
    "2/2",
    "Ascend (If you control ten or more permanents, you get the city's blessing for the rest of the game.)",
    "Other artifact creatures you control get +2/+2 as long as you have the city's blessing.",
    "At the beginning of each upkeep, create a 1/1 colorless Gnome artifact creature token."
  ]

def kariZevSkyshipRaider : CardDef :=
  fromOracle [
    "Kari Zev, Skyship Raider",
    "{1}{R}",
    "Legendary Creature — Human Pirate",
    "1/3",
    "First strike, menace",
    "Whenever Kari Zev attacks, create Ragavan, a legendary 2/1 red Monkey creature token. Ragavan enters tapped and attacking. Exile that token at end of combat."
  ]

def kindredBoon : CardDef :=
  fromOracle [
    "Kindred Boon",
    "{2}{W}{W}",
    "Enchantment",
    "As this enchantment enters, choose a creature type.",
    "{1}{W}: Put a divinity counter on target creature you control of the chosen type.",
    "Each creature you control with a divinity counter on it has indestructible."
  ]

def kingNarfisBetrayal : CardDef :=
  fromOracle [
    "King Narfi's Betrayal",
    "{1}{U}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Each player mills four cards. Then you may exile a creature or planeswalker card from each graveyard.",
    "II, III — Until end of turn, you may cast spells from among cards exiled with this Saga, and you may spend mana as though it were mana of any color to cast those spells."
  ]

def kinjallisSunwing : CardDef :=
  fromOracle [
    "Kinjalli's Sunwing",
    "{2}{W}",
    "Creature — Dinosaur",
    "2/3",
    "Flying",
    "Creatures your opponents control enter tapped."
  ]

def kiorasFollower : CardDef :=
  fromOracle [
    "Kiora's Follower",
    "{G}{U}",
    "Creature — Merfolk",
    "2/2",
    "{T}: Untap another target permanent."
  ]

def kopalaWardenOfWaves : CardDef :=
  fromOracle [
    "Kopala, Warden of Waves",
    "{1}{U}{U}",
    "Legendary Creature — Merfolk Wizard",
    "2/2",
    "Spells your opponents cast that target a Merfolk you control cost {2} more to cast.",
    "Abilities your opponents activate that target a Merfolk you control cost {2} more to activate."
  ]

def kumenaTyrantOfOrazca : CardDef :=
  fromOracle [
    "Kumena, Tyrant of Orazca",
    "{1}{G}{U}",
    "Legendary Creature — Merfolk Shaman",
    "2/4",
    "Tap another untapped Merfolk you control: Kumena can't be blocked this turn.",
    "Tap three untapped Merfolk you control: Draw a card.",
    "Tap five untapped Merfolk you control: Put a +1/+1 counter on each Merfolk you control."
  ]

def legionLieutenant : CardDef :=
  fromOracle [
    "Legion Lieutenant",
    "{W}{B}",
    "Creature — Vampire Knight",
    "2/2",
    "Other Vampires you control get +1/+1."
  ]

def llanowarReborn : CardDef :=
  fromOracle [
    "Llanowar Reborn",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G}.",
    "Graft 1 (This land enters with a +1/+1 counter on it. Whenever a creature enters, you may move a +1/+1 counter from this land onto it.)"
  ]

def majesticHeliopterus : CardDef :=
  fromOracle [
    "Majestic Heliopterus",
    "{3}{W}",
    "Creature — Dinosaur",
    "2/2",
    "Flying",
    "Whenever this creature attacks, another target Dinosaur you control gains flying until end of turn."
  ]

def maraudingRaptor : CardDef :=
  fromOracle [
    "Marauding Raptor",
    "{1}{R}",
    "Creature — Dinosaur",
    "2/3",
    "Creature spells you cast cost {1} less to cast.",
    "Whenever another creature you control enters, this creature deals 2 damage to it. If a Dinosaur is dealt damage this way, this creature gets +2/+0 until end of turn."
  ]

def marchOfTheCanonized : CardDef :=
  fromOracle [
    "March of the Canonized",
    "{X}{W}{W}",
    "Enchantment",
    "When this enchantment enters, create X 1/1 white Vampire creature tokens with lifelink.",
    "At the beginning of your upkeep, if your devotion to white and black is seven or greater, create a 4/3 white and black Vampire Demon creature token with flying."
  ]

def martyrOfDusk : CardDef :=
  fromOracle [
    "Martyr of Dusk",
    "{1}{W}",
    "Creature — Vampire Soldier",
    "2/1",
    "When this creature dies, create a 1/1 white Vampire creature token with lifelink."
  ]

def masterOfDarkRites : CardDef :=
  fromOracle [
    "Master of Dark Rites",
    "{B}",
    "Creature — Vampire Cleric",
    "1/1",
    "{T}, Sacrifice another creature: Add {B}{B}{B}. Spend this mana only to cast Vampire, Cleric, and/or Demon spells."
  ]

def masterOfThePearlTrident : CardDef :=
  fromOracle [
    "Master of the Pearl Trident",
    "{U}{U}",
    "Creature — Merfolk",
    "2/2",
    "Other Merfolk creatures you control get +1/+1 and have islandwalk. (They can't be blocked as long as defending player controls an Island.)"
  ]

def mavrenFeinDuskApostle : CardDef :=
  fromOracle [
    "Mavren Fein, Dusk Apostle",
    "{2}{W}",
    "Legendary Creature — Vampire Cleric",
    "2/2",
    "Whenever one or more nontoken Vampires you control attack, create a 1/1 white Vampire creature token with lifelink."
  ]

def merchantRaiders : CardDef :=
  fromOracle [
    "Merchant Raiders",
    "{3}{U}",
    "Creature — Human Pirate",
    "2/4",
    "Whenever this creature or another Pirate you control enters, tap up to one target creature. That creature doesn't untap during its controller's untap step for as long as you control this creature."
  ]

def merfolkMistbinder : CardDef :=
  fromOracle [
    "Merfolk Mistbinder",
    "{G}{U}",
    "Creature — Merfolk Shaman",
    "2/2",
    "Other Merfolk you control get +1/+1."
  ]

def merfolkSkydiver : CardDef :=
  fromOracle [
    "Merfolk Skydiver",
    "{G}{U}",
    "Creature — Merfolk Mutant",
    "1/1",
    "Flying",
    "When this creature enters, put a +1/+1 counter on target creature you control.",
    "{3}{G}{U}: Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def merfolkSovereign : CardDef :=
  fromOracle [
    "Merfolk Sovereign",
    "{1}{U}{U}",
    "Creature — Merfolk Noble",
    "2/2",
    "Other Merfolk creatures you control get +1/+1.",
    "{T}: Target Merfolk creature can't be blocked this turn."
  ]

def merrowReejerey : CardDef :=
  fromOracle [
    "Merrow Reejerey",
    "{2}{U}",
    "Creature — Merfolk Soldier",
    "2/2",
    "Other Merfolk creatures you control get +1/+1.",
    "Whenever you cast a Merfolk spell, you may tap or untap target permanent."
  ]

def mimicVat : CardDef :=
  fromOracle [
    "Mimic Vat",
    "{3}",
    "Artifact",
    "Imprint — Whenever a nontoken creature dies, you may exile that card. If you do, return each other card exiled with this artifact to its owner's graveyard.",
    "{3}, {T}: Create a token that's a copy of a card exiled with this artifact. It gains haste. Exile it at the beginning of the next end step."
  ]

def mistDancer : CardDef :=
  fromOracle [
    "Mist Dancer",
    "{4}{U}",
    "Creature — Merfolk Wizard",
    "3/3",
    "Flying",
    "Other Merfolk you control get +1/+0 and have flying.",
    "Encore {5}{U}{U} ({5}{U}{U}, Exile this card from your graveyard: For each opponent, create a token copy that attacks that opponent this turn if able. They gain haste. Sacrifice them at the beginning of the next end step. Activate only as a sorcery.)"
  ]

def nephaliaDrownyard : CardDef :=
  fromOracle [
    "Nephalia Drownyard",
    "Land",
    "{T}: Add {C}.",
    "{1}{U}{B}, {T}: Target player mills three cards."
  ]

def newBlood : CardDef :=
  fromOracle [
    "New Blood",
    "{2}{B}{B}",
    "Sorcery",
    "As an additional cost to cast this spell, tap an untapped Vampire you control.",
    "Gain control of target creature. Change the text of that creature by replacing all instances of one creature type with Vampire."
  ]

def oathswornVampire : CardDef :=
  fromOracle [
    "Oathsworn Vampire",
    "{1}{B}",
    "Creature — Vampire Knight",
    "2/2",
    "This creature enters tapped.",
    "You may cast this card from your graveyard if you gained life this turn."
  ]

def oliviasWrath : CardDef :=
  fromOracle [
    "Olivia's Wrath",
    "{4}{B}",
    "Sorcery",
    "Each non-Vampire creature gets -X/-X until end of turn, where X is the number of Vampires you control."
  ]

def orderOfSacredDusk : CardDef :=
  fromOracle [
    "Order of Sacred Dusk",
    "{6}{W}{B}",
    "Creature — Vampire Knight",
    "5/5",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Flying, lifelink, haste",
    "Exalted (Whenever a creature you control attacks alone, that creature gets +1/+1 until end of turn.)",
    "Other Vampires you control have exalted."
  ]

def oreRichStalactite : CardDef :=
  fromOracle [
    "Ore-Rich Stalactite",
    "{1}{R}",
    "Artifact",
    "{T}: Add {R}. Spend this mana only to cast an instant or sorcery spell.",
    "Craft with four or more red instant and/or sorcery cards {3}{R}{R} ({3}{R}{R}, Exile this artifact, Exile the four or more from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Cosmium Catalyst",
    "Artifact",
    "Color indicator: Red",
    "{1}{R}, {T}: Choose an exiled card used to craft this artifact at random. You may cast that card without paying its mana cost."
  ]

def otepecHuntmaster : CardDef :=
  fromOracle [
    "Otepec Huntmaster",
    "{1}{R}",
    "Creature — Human Shaman",
    "1/2",
    "Dinosaur spells you cast cost {1} less to cast.",
    "{T}: Target Dinosaur gains haste until end of turn."
  ]

def pactOfTheSerpent : CardDef :=
  fromOracle [
    "Pact of the Serpent",
    "{1}{B}{B}",
    "Sorcery",
    "Choose a creature type. Target player draws X cards and loses X life, where X is the number of creatures they control of the chosen type."
  ]

def paleontologistsPickAxe : CardDef :=
  fromOracle [
    "Paleontologist's Pick-Axe",
    "{2}",
    "Artifact — Equipment",
    "Whenever equipped creature attacks, draw a card, then discard a card.",
    "Equip {1}",
    "Craft with one or more creatures {5} ({5}, Exile this artifact, Exile one or more creatures you control and/or creature cards from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Dinosaur Headdress",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target creature you control.",
    "As this Equipment becomes attached to a creature, choose an exiled creature card used to craft this Equipment.",
    "Equipped creature is a copy of the last chosen card.",
    "Equip {2}"
  ]

def pantlazaSunFavored : CardDef :=
  fromOracle [
    "Pantlaza, Sun-Favored",
    "{2}{R}{G}{W}",
    "Legendary Creature — Dinosaur",
    "4/4",
    "Whenever Pantlaza or another Dinosaur you control enters, you may discover X, where X is that creature's toughness. Do this only once each turn. (Exile cards from the top of your library until you exile a nonland card with that mana value or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def patronOfTheVein : CardDef :=
  fromOracle [
    "Patron of the Vein",
    "{4}{B}{B}",
    "Creature — Vampire Shaman",
    "4/4",
    "Flying",
    "When this creature enters, destroy target creature an opponent controls.",
    "Whenever a creature an opponent controls dies, exile it and put a +1/+1 counter on each Vampire you control."
  ]

def promiseOfAclazotz : CardDef :=
  fromOracle [
    "Promise of Aclazotz",
    "{1}{B}",
    "Enchantment",
    "At the beginning of your end step, you may sacrifice a non-Demon creature. If you do, populate. (Create a token that's a copy of a creature token you control.)",
    "//ADV//",
    "Foul Rebirth",
    "{2}{B}",
    "Sorcery — Adventure",
    "Sacrifice a non-Demon creature. If you do, create a 4/3 white and black Vampire Demon creature token with flying."
  ]

def quartzwoodCrasher : CardDef :=
  fromOracle [
    "Quartzwood Crasher",
    "{2}{R}{R}{G}",
    "Creature — Dinosaur Beast",
    "6/6",
    "Trample",
    "Whenever one or more creatures you control with trample deal combat damage to a player, create an X/X green Dinosaur Beast creature token with trample, where X is the amount of damage those creatures dealt to that player."
  ]

def radiantDestiny : CardDef :=
  fromOracle [
    "Radiant Destiny",
    "{2}{W}",
    "Enchantment",
    "Ascend (If you control ten or more permanents, you get the city's blessing for the rest of the game.)",
    "As this enchantment enters, choose a creature type.",
    "Creatures you control of the chosen type get +1/+1. As long as you have the city's blessing, they also have vigilance."
  ]

def ragingRegisaur : CardDef :=
  fromOracle [
    "Raging Regisaur",
    "{2}{R}{G}",
    "Creature — Dinosaur",
    "4/4",
    "Whenever this creature attacks, it deals 1 damage to any target."
  ]

def ragingSwordtooth : CardDef :=
  fromOracle [
    "Raging Swordtooth",
    "{3}{R}{G}",
    "Creature — Dinosaur",
    "5/5",
    "Trample",
    "When this creature enters, it deals 1 damage to each other creature."
  ]

def ramirezDepietroPillager : CardDef :=
  fromOracle [
    "Ramirez DePietro, Pillager",
    "{2}{U}{B}",
    "Legendary Creature — Human Pirate",
    "4/3",
    "When Ramirez DePietro enters, you lose 2 life and create two Treasure tokens.",
    "Whenever one or more Pirates you control deal combat damage to a player, exile the top card of that player's library. You may cast that card for as long as it remains exiled."
  ]

def rampagingBrontodon : CardDef :=
  fromOracle [
    "Rampaging Brontodon",
    "{5}{G}{G}",
    "Creature — Dinosaur",
    "7/7",
    "Trample",
    "Whenever this creature attacks, it gets +1/+1 until end of turn for each land you control."
  ]

def rangingRaptors : CardDef :=
  fromOracle [
    "Ranging Raptors",
    "{2}{G}",
    "Creature — Dinosaur",
    "2/3",
    "Enrage — Whenever this creature is dealt damage, you may search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def ravenform : CardDef :=
  fromOracle [
    "Ravenform",
    "{2}{U}",
    "Sorcery",
    "Exile target artifact or creature. Its controller creates a 1/1 blue Bird creature token with flying.",
    "Foretell {U} (During your turn, you may pay {2} and exile this card from your hand face down. Cast it on a later turn for its foretell cost.)"
  ]

def redemptionChoir : CardDef :=
  fromOracle [
    "Redemption Choir",
    "{2}{W}{W}",
    "Creature — Vampire Cleric",
    "3/3",
    "Lifelink",
    "Coven — Whenever this creature enters or attacks, if you control three or more creatures with different powers, return target permanent card with mana value 3 or less from your graveyard to the battlefield."
  ]

def regalBehemoth : CardDef :=
  fromOracle [
    "Regal Behemoth",
    "{4}{G}{G}",
    "Creature — Dinosaur",
    "5/5",
    "Trample",
    "When this creature enters, you become the monarch.",
    "Whenever you tap a land for mana while you're the monarch, add an additional one mana of any color."
  ]

def regisaurAlpha : CardDef :=
  fromOracle [
    "Regisaur Alpha",
    "{3}{R}{G}",
    "Creature — Dinosaur",
    "4/4",
    "Other Dinosaurs you control have haste.",
    "When this creature enters, create a 3/3 green Dinosaur creature token with trample."
  ]

def ruinousIntrusion : CardDef :=
  fromOracle [
    "Ruinous Intrusion",
    "{3}{G}",
    "Instant",
    "Exile target artifact or enchantment. Put X +1/+1 counters on target creature you control, where X is the mana value of the permanent exiled this way."
  ]

def runicArmasaur : CardDef :=
  fromOracle [
    "Runic Armasaur",
    "{1}{G}{G}",
    "Creature — Dinosaur",
    "2/5",
    "Whenever an opponent activates an ability of a creature or land that isn't a mana ability, you may draw a card."
  ]

def sageOfFables : CardDef :=
  fromOracle [
    "Sage of Fables",
    "{2}{U}",
    "Creature — Merfolk Wizard",
    "2/2",
    "Each other Wizard creature you control enters with an additional +1/+1 counter on it.",
    "{2}, Remove a +1/+1 counter from a creature you control: Draw a card."
  ]

def scionOfCalamity : CardDef :=
  fromOracle [
    "Scion of Calamity",
    "{3}{G}{G}",
    "Creature — Dinosaur",
    "5/5",
    "Myriad (Whenever this creature attacks, for each opponent other than defending player, you may create a token copy that's tapped and attacking that player or a planeswalker they control. Exile the tokens at end of combat.)",
    "Whenever this creature deals combat damage to a player, destroy target artifact or enchantment that player controls."
  ]

def seafloorOracle : CardDef :=
  fromOracle [
    "Seafloor Oracle",
    "{2}{U}{U}",
    "Creature — Merfolk Wizard",
    "2/3",
    "Whenever a Merfolk you control deals combat damage to a player, draw a card."
  ]

def shiftingCeratops : CardDef :=
  fromOracle [
    "Shifting Ceratops",
    "{2}{G}{G}",
    "Creature — Dinosaur",
    "5/4",
    "This spell can't be countered.",
    "Protection from blue (This creature can't be blocked, targeted, dealt damage, enchanted, or equipped by anything blue.)",
    "{G}: This creature gains your choice of reach, trample, or haste until end of turn."
  ]

def singerOfSwiftRivers : CardDef :=
  fromOracle [
    "Singer of Swift Rivers",
    "{1}{G}{U}",
    "Creature — Merfolk Shaman",
    "3/2",
    "Flash",
    "When this creature enters, put a shield counter on another target creature you control. (If it would be dealt damage or destroyed, remove a shield counter from it instead.)",
    "You may cast Merfolk spells as though they had flash."
  ]

def sirenStormtamer : CardDef :=
  fromOracle [
    "Siren Stormtamer",
    "{U}",
    "Creature — Siren Pirate Wizard",
    "1/1",
    "Flying",
    "{U}, Sacrifice this creature: Counter target spell or ability that targets you or a creature you control."
  ]

def skeletonCrew : CardDef :=
  fromOracle [
    "Skeleton Crew",
    "{3}{B}",
    "Creature — Skeleton Pirate",
    "3/3",
    "Each other creature you control that's a Skeleton or Pirate gets +1/+1.",
    "Whenever one or more creature cards leave your graveyard, create a 2/2 black Skeleton Pirate creature token. (This ability triggers only from the battlefield.)",
    "{5}{B}: Return this card from your graveyard to the battlefield tapped."
  ]

def sorinLordOfInnistrad : CardDef :=
  fromOracle [
    "Sorin, Lord of Innistrad",
    "{2}{W}{B}",
    "Legendary Planeswalker — Sorin",
    "Loyalty: 3",
    "+1: Create a 1/1 black Vampire creature token with lifelink.",
    "−2: You get an emblem with \"Creatures you control get +1/+0.\"",
    "−6: Destroy up to three target creatures and/or other planeswalkers. Return each card put into a graveyard this way to the battlefield under your control."
  ]

def stonybrookBanneret : CardDef :=
  fromOracle [
    "Stonybrook Banneret",
    "{1}{U}",
    "Creature — Merfolk Wizard",
    "1/1",
    "Islandwalk (This creature can't be blocked as long as defending player controls an Island.)",
    "Merfolk spells and Wizard spells you cast cost {1} less to cast."
  ]

def stormFleetNegotiator : CardDef :=
  fromOracle [
    "Storm Fleet Negotiator",
    "{2}{U}",
    "Creature — Siren Pirate",
    "2/2",
    "Flying",
    "Parley — Whenever this creature attacks, each player reveals the top card of their library. For each nonland card revealed this way, you create a Map token. Then each player draws a card. (A Map token is an artifact with \"{1}, {T}, Sacrifice this token: Target creature you control explores. Activate only as a sorcery.\")"
  ]

def strionicResonator : CardDef :=
  fromOracle [
    "Strionic Resonator",
    "{2}",
    "Artifact",
    "{2}, {T}: Copy target triggered ability you control. You may choose new targets for the copy. (A triggered ability uses the words \"when,\" \"whenever,\" or \"at.\")"
  ]

def sunfrillImitator : CardDef :=
  fromOracle [
    "Sunfrill Imitator",
    "{2}{G}",
    "Creature — Dinosaur",
    "3/3",
    "Whenever this creature attacks, you may have it become a copy of another target Dinosaur you control, except its name is Sunfrill Imitator and it has this ability."
  ]

def surgespanner : CardDef :=
  fromOracle [
    "Surgespanner",
    "{2}{U}{U}",
    "Creature — Merfolk Wizard",
    "2/2",
    "Whenever this creature becomes tapped, you may pay {1}{U}. If you do, return target permanent to its owner's hand."
  ]

def svyelunOfSeaAndSky : CardDef :=
  fromOracle [
    "Svyelun of Sea and Sky",
    "{1}{U}{U}",
    "Legendary Creature — Merfolk God",
    "3/4",
    "Svyelun has indestructible as long as you control at least two other Merfolk.",
    "Whenever Svyelun attacks, draw a card.",
    "Other Merfolk you control have ward {1}. (Whenever another Merfolk you control becomes the target of a spell or ability an opponent controls, counter it unless that player pays {1}.)"
  ]

def templeAltisaur : CardDef :=
  fromOracle [
    "Temple Altisaur",
    "{4}{W}",
    "Creature — Dinosaur",
    "3/4",
    "If a source would deal damage to another Dinosaur you control, prevent all but 1 of that damage."
  ]

def templeBell : CardDef :=
  fromOracle [
    "Temple Bell",
    "{3}",
    "Artifact",
    "{T}: Each player draws a card."
  ]

def tetzinGnomeChampion : CardDef :=
  fromOracle [
    "Tetzin, Gnome Champion",
    "{U}{R}{W}",
    "Legendary Artifact Creature — Gnome",
    "2/2",
    "Whenever Tetzin or another double-faced artifact you control enters, mill three cards. You may put an artifact card from among them into your hand.",
    "Craft with six artifacts {4} ({4}, Exile this artifact, Exile the six from among other permanents you control and/or cards from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "The Golden-Gear Colossus",
    "Legendary Artifact Creature — Gnome",
    "6/6",
    "Color indicator: White, Blue, Red",
    "Vigilance, trample",
    "Whenever The Golden-Gear Colossus enters or attacks, transform up to one other target double-faced artifact you control. Create two 1/1 colorless Gnome artifact creature tokens."
  ]

def thassaGodOfTheSea : CardDef :=
  fromOracle [
    "Thassa, God of the Sea",
    "{2}{U}",
    "Legendary Enchantment Creature — God",
    "5/5",
    "Indestructible",
    "As long as your devotion to blue is less than five, Thassa isn't a creature. (Each {U} in the mana costs of permanents you control counts toward your devotion to blue.)",
    "At the beginning of your upkeep, scry 1.",
    "{1}{U}: Target creature you control can't be blocked this turn."
  ]

def theGrimCaptainsLocker : CardDef :=
  fromOracle [
    "The Grim Captain's Locker",
    "{3}{B}",
    "Legendary Artifact",
    "{T}: Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)",
    "{T}: Until end of turn, each creature card in your graveyard gains \"Escape—{3}{B}, Exile four other cards from your graveyard.\" (You may cast a card with escape from your graveyard for its escape cost.)"
  ]

def theIndomitable : CardDef :=
  fromOracle [
    "The Indomitable",
    "{2}{U}{U}",
    "Legendary Artifact — Vehicle",
    "6/6",
    "Trample",
    "Whenever a creature you control deals combat damage to a player, draw a card.",
    "Crew 3",
    "You may cast this card from your graveyard as long as you control three or more tapped Pirates and/or Vehicles."
  ]

def thunderherdMigration : CardDef :=
  fromOracle [
    "Thunderherd Migration",
    "{1}{G}",
    "Sorcery",
    "As an additional cost to cast this spell, reveal a Dinosaur card from your hand or pay {1}.",
    "Search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def timestreamNavigator : CardDef :=
  fromOracle [
    "Timestream Navigator",
    "{1}{U}",
    "Creature — Human Pirate Wizard",
    "1/1",
    "Ascend (If you control ten or more permanents, you get the city's blessing for the rest of the game.)",
    "{2}{U}{U}, {T}, Put this creature on the bottom of its owner's library: Take an extra turn after this one. Activate only if you have the city's blessing."
  ]

def timotharBaronOfBats : CardDef :=
  fromOracle [
    "Timothar, Baron of Bats",
    "{4}{B}{B}",
    "Legendary Creature — Vampire Noble",
    "4/4",
    "Ward—Discard a card.",
    "Whenever another nontoken Vampire you control dies, you may pay {1} and exile it. If you do, create a 1/1 black Bat creature token with flying. It gains \"When this token deals combat damage to a player, sacrifice it and return the exiled card to the battlefield tapped.\""
  ]

def tishanaVoiceOfThunder : CardDef :=
  fromOracle [
    "Tishana, Voice of Thunder",
    "{5}{G}{U}",
    "Legendary Creature — Merfolk Shaman",
    "*/*",
    "Tishana's power and toughness are each equal to the number of cards in your hand.",
    "You have no maximum hand size.",
    "When Tishana enters, draw a card for each creature you control."
  ]

def topographyTracker : CardDef :=
  fromOracle [
    "Topography Tracker",
    "{2}{G}",
    "Creature — Merfolk Scout",
    "2/2",
    "When this creature enters, create a Map token. (It's an artifact with \"{1}, {T}, Sacrifice this token: Target creature you control explores. Activate only as a sorcery.\")",
    "If a creature you control would explore, instead it explores, then it explores again."
  ]

def tributaryInstructor : CardDef :=
  fromOracle [
    "Tributary Instructor",
    "{3}{G}",
    "Creature — Merfolk Shaman",
    "4/4",
    "Mentor (Whenever this creature attacks, put a +1/+1 counter on target attacking creature with lesser power.)",
    "Whenever a creature you control with a +1/+1 counter on it dies, draw a card."
  ]

def voldarenEstate : CardDef :=
  fromOracle [
    "Voldaren Estate",
    "Land",
    "{T}: Add {C}.",
    "{T}, Pay 1 life: Add one mana of any color. Spend this mana only to cast a Vampire spell.",
    "{5}, {T}: Create a Blood token. This ability costs {1} less to activate for each Vampire you control. (It's an artifact with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")"
  ]

def vonaButcherOfMagan : CardDef :=
  fromOracle [
    "Vona, Butcher of Magan",
    "{3}{W}{B}",
    "Legendary Creature — Vampire Knight",
    "4/4",
    "Vigilance, lifelink",
    "{T}, Pay 7 life: Destroy target nonland permanent. Activate only during your turn."
  ]

def vorelOfTheHullClade : CardDef :=
  fromOracle [
    "Vorel of the Hull Clade",
    "{1}{G}{U}",
    "Legendary Creature — Human Merfolk",
    "1/4",
    "{G}{U}, {T}: Double the number of each kind of counter on target artifact, creature, or land."
  ]

def wakeningSunsAvatar : CardDef :=
  fromOracle [
    "Wakening Sun's Avatar",
    "{5}{W}{W}{W}",
    "Creature — Dinosaur Avatar",
    "7/7",
    "When this creature enters, if you cast it from your hand, destroy all non-Dinosaur creatures."
  ]

def warkiteMarauder : CardDef :=
  fromOracle [
    "Warkite Marauder",
    "{1}{U}",
    "Creature — Human Pirate",
    "2/1",
    "Flying",
    "Whenever this creature attacks, target creature defending player controls loses all abilities and has base power and toughness 0/1 until end of turn."
  ]

def waytaTrainerProdigy : CardDef :=
  fromOracle [
    "Wayta, Trainer Prodigy",
    "{R}{G}{W}",
    "Legendary Creature — Human Warrior",
    "1/5",
    "Haste",
    "{2}{G}, {T}: Target creature you control fights another target creature. This ability costs {2} less to activate if it targets two creatures you control.",
    "If a creature you control being dealt damage causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

def waywardSwordtooth : CardDef :=
  fromOracle [
    "Wayward Swordtooth",
    "{2}{G}",
    "Creature — Dinosaur",
    "5/5",
    "Ascend (If you control ten or more permanents, you get the city's blessing for the rest of the game.)",
    "You may play an additional land on each of your turns.",
    "This creature can't attack or block unless you have the city's blessing."
  ]

def wrathfulRaptors : CardDef :=
  fromOracle [
    "Wrathful Raptors",
    "{4}{R}",
    "Creature — Dinosaur",
    "5/5",
    "Trample",
    "Whenever a Dinosaur you control is dealt damage, it deals that much damage to any target that isn't a Dinosaur."
  ]

def xavierSalInfestedCaptain : CardDef :=
  fromOracle [
    "Xavier Sal, Infested Captain",
    "{B}{G}{U}",
    "Legendary Creature — Human Fungus Pirate",
    "3/3",
    "{T}, Remove a counter from another permanent you control: Populate. Activate only as a sorcery. (Create a token that's a copy of a creature token you control.)",
    "{T}, Sacrifice another creature: Proliferate. Activate only as a sorcery. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def xenagosGodOfRevels : CardDef :=
  fromOracle [
    "Xenagos, God of Revels",
    "{3}{R}{G}",
    "Legendary Enchantment Creature — God",
    "6/5",
    "Indestructible",
    "As long as your devotion to red and green is less than seven, Xenagos isn't a creature.",
    "At the beginning of combat on your turn, another target creature you control gains haste and gets +X/+X until end of turn, where X is that creature's power."
  ]

def xolatoyacTheSmilingFlood : CardDef :=
  fromOracle [
    "Xolatoyac, the Smiling Flood",
    "{4}{G}{U}",
    "Legendary Creature — Salamander Serpent",
    "6/6",
    "Whenever Xolatoyac enters or attacks, put a flood counter on target land. That land is an Island in addition to its other types for as long as it has a flood counter on it.",
    "At the beginning of your end step, untap each permanent you control with a counter on it."
  ]

def zacamaPrimalCalamity : CardDef :=
  fromOracle [
    "Zacama, Primal Calamity",
    "{6}{R}{G}{W}",
    "Legendary Creature — Elder Dinosaur",
    "9/9",
    "Reach, vigilance, trample",
    "When Zacama enters, if you cast it, untap all lands you control.",
    "{2}{R}: Zacama deals 3 damage to target creature.",
    "{2}{G}: Destroy target artifact or enchantment.",
    "{2}{W}: You gain 3 life."
  ]

def zaraRenegadeRecruiter : CardDef :=
  fromOracle [
    "Zara, Renegade Recruiter",
    "{3}{U}{R}",
    "Legendary Creature — Human Pirate",
    "4/3",
    "Flying",
    "Whenever Zara attacks, look at defending player's hand. You may put a creature card from it onto the battlefield under your control tapped and attacking that player or a planeswalker they control. Return that creature to its owner's hand at the beginning of the next end step."
  ]

def zeganaUtopianSpeaker : CardDef :=
  fromOracle [
    "Zegana, Utopian Speaker",
    "{2}{G}{U}",
    "Legendary Creature — Merfolk Wizard",
    "4/4",
    "When Zegana enters, if you control another creature with a +1/+1 counter on it, draw a card.",
    "{4}{G}{U}: Adapt 4. (If this creature has no +1/+1 counters on it, put four +1/+1 counters on it.)",
    "Each creature you control with a +1/+1 counter on it has trample."
  ]

/-- All 313 unique playable cards from *The Lost Caverns of Ixalan Commander* (LCC). -/
@[irreducible, noinline] def lostCavernsOfIxalanCommanderCards : Array CardDef := #[
  admiralBeckettBrass, admiralBrassUnsinkable, aetherize, akromasWill,
  alchemistsRefuge, altarOfTheWretched, amphinMutineer, amuletOfVigor,
  angrathsMarauders, apexAltisaur, arcaneSignet, archOfOrazca,
  archaeomancersMap, armMountedAnchor, atzocanSeer, austereCommand,
  azureFleetAdmiral, beastWithin, bellowingAegisaur, benthicBiomancer,
  bidentOfThassa, blackMarketConnections, bladeOfTheBloodchief, blasphemousAct,
  bloodArtist, bloodMoney, bloodghast, bloodlineNecromancer,
  bloodtracker, bojukaBog, branchingEvolution, breechesBrazenPlunderer,
  broadsideBombardiers, bronzebeakForagers, butcherOfMalakir, bygoneMarvels,
  canopyVista, captainLanneryStorm, captivatingCrew, carmenCruelSkymarcher,
  chaliceOfTheVoid, championOfDusk, chandrasIgnition, chaosWarp,
  charismaticConqueror, chimilTheInnerSun, chokedEstuary, chromaticOrrery,
  cinderGlade, clavilenoFirstOfTheBlessed, clifftopRetreat, coatOfArms,
  coercivePortal, coerciveRecruiter, coldEyedSelkie, colossusHammer,
  commandTower, commandersSphere, commitMemory, contestOfClaws,
  coralhelmCommander, cordialVampire, corsairCaptain, crosswayTroublemakers,
  cruelCelebrant, crumblingNecropolis, cultivate, curiousAltisaur,
  curseOfTheSwine, damn, daringSaboteur, deathgorgeScavenger,
  deeprootElite, deeprootHistorian, deeprootWaters, departedDeckhand,
  descendantsPath, desolateLighthouse, dimirSignet, dinosaurEgg,
  direFleetDaredevil, direFleetRavager, distantMelody, donAndresTheRenegade,
  dranaLiberatorOfMalakir, droverOfTheMighty, duskLegionSergeant, duskLegionZealot,
  elendasHierophant, elendaTheDuskRose, emperorMihailIi, etaliPrimalStorm,
  etchingsOfTheChosen, evacuation, everflowingChalice, evolutionSage,
  evolvingWilds, exoticOrchard, expeditionMap, explore,
  exquisiteBlood, eyeOfOjerTaq, faithlessLooting, falkenrathNoble,
  farseek, fathomFleetCaptain, feedTheSwarm, fieryConfluence,
  fistOfSuns, forebodingRuins, fortifiedVillage, franciscoFowlMarauder,
  fromTheRubble, frostboilSnarl, furycalmSnarl, gameTrail,
  geierReachSanitarium, gemcutterBuccaneer, generousGift, ghostOfRamirezDepietro,
  glassCastHeart, growthSpiral, hakbalOfTheSurgingSoul, hardenedScales,
  heirloomBlade, heraldOfSecretStreams, heraldsHorn, hinterlandHarbor,
  hostageTaker, iconOfAncestry, illustriousWanderglyph, indulgentAristocrat,
  inspiringCall, isolatedChapel, izzetSignet, jungleShrine,
  kariZevSkyshipRaider, karnsBastion, kessigWolfRun, kindredBoon,
  kindredDiscovery, kingNarfisBetrayal, kinjallisSunwing, kiorasFollower,
  kodamasReach, kopalaWardenOfWaves, kumenaTyrantOfOrazca, legionLieutenant,
  lethalScheme, lifecraftersBestiary, lightningGreaves, llanowarReborn,
  majesticHeliopterus, malcolmKeenEyedNavigator, maraudingRaptor, marchOfTheCanonized,
  martyrOfDusk, masterOfDarkRites, masterOfThePearlTrident, mavrenFeinDuskApostle,
  merchantRaiders, merfolkMistbinder, merfolkSkydiver, merfolkSovereign,
  merrowReejerey, metallicMimic, migrationPath, mimicVat,
  mindStone, mistDancer, mosswortBridge, myriadLandscape,
  nephaliaDrownyard, newBlood, nighthawkScavenger, oathswornVampire,
  oliviasWrath, orderOfSacredDusk, oreRichStalactite, orzhovBasilica,
  orzhovSignet, otepecHuntmaster, pactOfTheSerpent, paleontologistsPickAxe,
  pantlazaSunFavored, pathOfAncestry, pathToExile, patronOfTheVein,
  pitilessPlunderer, portRazer, portOfKarfell, primeSpeakerZegana,
  prismariCommand, progenitorsIcon, promiseOfAclazotz, quandrixCommand,
  quartzwoodCrasher, radiantDestiny, ragingRegisaur, ragingSwordtooth,
  rakdosCharm, rakdosSignet, ramirezDepietroPillager, rampagingBrontodon,
  rampantGrowth, rangingRaptors, rapidHybridization, ravenform,
  realmwalker, redemptionChoir, reflectionsOfLittjara, regalBehemoth,
  regisaurAlpha, reliquaryTower, returnOfTheWildspeaker, returnToDust,
  rhythmOfTheWild, ripjawRaptor, ripplesOfPotential, rishkarsExpertise,
  roguesPassage, ruinousIntrusion, runicArmasaur, sageOfFables,
  sanctumSeeker, savageStomp, scionOfCalamity, seafloorOracle,
  secludedCourtyard, sharedAnimosity, shiftingCeratops, shineshadowSnarl,
  simicAscendancy, simicGrowthChamber, simicSignet, singerOfSwiftRivers,
  sirenStormtamer, skeletonCrew, smolderingMarsh, solRing,
  sorinLordOfInnistrad, spectralSailor, stonybrookBanneret, stormFleetNegotiator,
  strionicResonator, sulfurFalls, sunfrillImitator, sunkenHollow,
  surgespanner, svyelunOfSeaAndSky, swiftfootBoots, swordsToPlowshares,
  taintedField, talismanOfHierarchy, tatyovaBenthicDruid, templeAltisaur,
  templeBell, templeOfMystery, templeOfSilence, templeOfTheFalseGod,
  terramorphicExpanse, tetzinGnomeChampion, thassaGodOfTheSea, theGrimCaptainsLocker,
  theIndomitable, thievingSkydiver, thoughtVessel, thrivingBluff,
  thrivingGrove, thrivingHeath, thrivingIsle, thrivingMoor,
  thunderherdMigration, thunderingSpineback, timestreamNavigator, timotharBaronOfBats,
  tishanaVoiceOfThunder, topiaryStomper, topographyTracker, tributaryInstructor,
  twilightProphet, unclaimedTerritory, utterEnd, vanquishersBanner,
  vaultOfTheArchangel, verdantSunsAvatar, villageRites, vineglimmerSnarl,
  visceraSeer, voldarenEstate, vonaButcherOfMagan, vorelOfTheHullClade,
  wakeningSunsAvatar, warkiteMarauder, waveGoodbye, wayfarersBauble,
  waytaTrainerProdigy, waywardSwordtooth, weddingRing, welcomingVampire,
  whispersilkCloak, windbriskHeights, windfall, wornPowerstone,
  wrathfulRaptors, xavierSalInfestedCaptain, xenagosGodOfRevels, xolatoyacTheSmilingFlood,
  yahenniUndyingPartisan, zacamaPrimalCalamity, zaraRenegadeRecruiter, zeganaUtopianSpeaker,
  zetalpaPrimalDawn
]

end Mtg.Engine.Catalog
