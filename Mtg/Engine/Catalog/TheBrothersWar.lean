import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# The Brothers' War catalog

Oracle characteristics for every unique playable card in *The Brothers' War*
(BRO). Each new card is defined by its official Gatherer Oracle text, and
every rules line is modeled: no card keeps a line as printed text. Reprints
already defined in earlier catalog modules are reused directly. The three
melded back faces (`Mishra, Lost to Phyrexia`, `Titania, Gaea Incarnate`,
and `Urza, Planeswalker`) live in `Mtg.Engine.Card.NamedCards` (`NamedMeldCard`).

Source: Gatherer set `BRO` (https://gatherer.wizards.com/sets/BRO; 387 English
entries deduplicating to 280 unique Oracle names: 277 unique playable Oracle
cards — 230 new cards plus 47 reprints including the 5 basic lands — plus
3 melded back faces). When Scryfall does not match Gatherer, Gatherer is
authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aeronautCavalry : CardDef :=
  fromOracle [
    "Aeronaut Cavalry",
    "{4}{W}",
    "Creature — Human Soldier",
    "3/4",
    "Flying",
    "When this creature enters, put a +1/+1 counter on another target Soldier you control."
  ]

def aeronautsWings : CardDef :=
  fromOracle [
    "Aeronaut's Wings",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+0 and has flying.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def airMarshal : CardDef :=
  fromOracle [
    "Air Marshal",
    "{1}{U}",
    "Creature — Human Soldier",
    "2/1",
    "{3}: Target Soldier gains flying until end of turn."
  ]

def airliftChaplain : CardDef :=
  fromOracle [
    "Airlift Chaplain",
    "{2}{W}",
    "Creature — Human Cleric",
    "1/1",
    "Flying",
    "When this creature enters, mill three cards. You may put a Plains card or a creature card with mana value 3 or less from among the cards milled this way into your hand. If you don't, put a +1/+1 counter on this creature. (To mill a card, put the top card of your library into your graveyard.)"
  ]

def alloyAnimist : CardDef :=
  fromOracle [
    "Alloy Animist",
    "{G}",
    "Creature — Human Druid",
    "1/1",
    "{2}{G}: Until end of turn, target noncreature artifact you control becomes a 4/4 artifact creature."
  ]

def ambushParatrooper : CardDef :=
  fromOracle [
    "Ambush Paratrooper",
    "{1}{W}",
    "Creature — Human Soldier",
    "1/2",
    "Flash",
    "Flying",
    "{5}: Creatures you control get +1/+1 until end of turn."
  ]

def arbalestEngineers : CardDef :=
  fromOracle [
    "Arbalest Engineers",
    "{1}{R}{G}",
    "Creature — Human Artificer",
    "2/2",
    "When this creature enters, choose one —",
    "• This creature deals 1 damage to any target.",
    "• Put a +1/+1 counter on target creature. It gains trample and haste until end of turn.",
    "• Create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def arcaneProxy : CardDef :=
  fromOracle [
    "Arcane Proxy",
    "{7}",
    "Artifact Creature — Wizard",
    "4/3",
    "Prototype {1}{U}{U} — 2/1 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "When this creature enters, if you cast it, exile target instant or sorcery card with mana value less than or equal to this creature's power from your graveyard. Copy that card. You may cast the copy without paying its mana cost."
  ]

def argivianAvenger : CardDef :=
  fromOracle [
    "Argivian Avenger",
    "{6}",
    "Artifact Creature — Shapeshifter",
    "5/5",
    "{1}: Until end of turn, this creature gets -1/-1 and gains your choice of flying, vigilance, deathtouch, or haste."
  ]

def argothSanctumOfNature : CardDef :=
  fromOracle [
    "Argoth, Sanctum of Nature",
    "Land",
    "This land enters tapped unless you control a legendary green creature.",
    "{T}: Add {G}.",
    "{2}{G}{G}, {T}: Create a 2/2 green Bear creature token, then mill three cards. Activate only as a sorcery.",
    "(Melds with Titania, Voice of Gaea.)"
  ]

def argothianOpportunist : CardDef :=
  fromOracle [
    "Argothian Opportunist",
    "{2}{G}",
    "Creature — Human Scout",
    "3/2",
    "When this creature enters, create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def argothianSprite : CardDef :=
  fromOracle [
    "Argothian Sprite",
    "{1}{G}",
    "Creature — Faerie",
    "2/2",
    "This creature can't be blocked by artifact creatures.",
    "{7}: Put two +1/+1 counters on this creature."
  ]

def armsRace : CardDef :=
  fromOracle [
    "Arms Race",
    "{3}{R}",
    "Enchantment",
    "{3}{R}: You may put an artifact card from your hand onto the battlefield. That artifact gains haste. Sacrifice it at the beginning of the next end step."
  ]

def artificersDragon : CardDef :=
  fromOracle [
    "Artificer's Dragon",
    "{6}",
    "Artifact Creature — Dragon",
    "4/4",
    "Flying",
    "{R}: Artifact creatures you control get +1/+0 until end of turn.",
    "Unearth {3}{R}{R} ({3}{R}{R}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def ashnodsHarvester : CardDef :=
  fromOracle [
    "Ashnod's Harvester",
    "{2}",
    "Artifact Creature — Construct",
    "3/1",
    "Whenever this creature attacks, exile target card from a graveyard.",
    "Unearth {1}{B} ({1}{B}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def ashnodsIntervention : CardDef :=
  fromOracle [
    "Ashnod's Intervention",
    "{B}",
    "Instant",
    "Until end of turn, target creature gets +2/+0 and gains \"When this creature dies or is put into exile from the battlefield, return it to its owner's hand.\""
  ]

def ashnodFleshMechanist : CardDef :=
  fromOracle [
    "Ashnod, Flesh Mechanist",
    "{B}",
    "Legendary Creature — Human Artificer",
    "1/1",
    "Deathtouch",
    "Whenever Ashnod attacks, you may sacrifice another creature. If you do, create a tapped Powerstone token.",
    "{5}, Exile a creature card from your graveyard: Create a tapped 3/3 colorless Zombie artifact creature token."
  ]

def autonomousAssembler : CardDef :=
  fromOracle [
    "Autonomous Assembler",
    "{5}",
    "Artifact Creature — Assembly-Worker",
    "4/5",
    "Prototype {1}{W} — 2/2 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "Vigilance",
    "{1}, {T}: Put a +1/+1 counter on target Assembly-Worker you control."
  ]

def batteryBearer : CardDef :=
  fromOracle [
    "Battery Bearer",
    "{2}{G}{U}",
    "Creature — Human Artificer",
    "3/4",
    "Creatures you control have \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\"",
    "Whenever you cast an artifact spell with mana value 6 or greater, draw a card."
  ]

def battlefieldButcher : CardDef :=
  fromOracle [
    "Battlefield Butcher",
    "{2}{B}",
    "Creature — Human Soldier",
    "1/4",
    "{5}, {T}: Each opponent loses 2 life. This ability costs {1} less to activate for each creature card in your graveyard."
  ]

def bladecoilSerpent : CardDef :=
  fromOracle [
    "Bladecoil Serpent",
    "{X}{6}",
    "Artifact Creature — Serpent",
    "5/4",
    "When this creature enters, for each {U}{U} spent to cast it, draw a card.",
    "When this creature enters, for each {B}{B} spent to cast it, each opponent discards a card.",
    "When this creature enters, for each {R}{R} spent to cast it, it gets +1/+0 and gains trample and haste until end of turn."
  ]

def blanchwoodProwler : CardDef :=
  fromOracle [
    "Blanchwood Prowler",
    "{1}{G}",
    "Creature — Elemental",
    "1/1",
    "When this creature enters, mill three cards. You may put a land card from among the cards milled this way into your hand. If you don't, put a +1/+1 counter on this creature. (To mill a card, put the top card of your library into your graveyard.)"
  ]

def blitzAutomaton : CardDef :=
  fromOracle [
    "Blitz Automaton",
    "{7}",
    "Artifact Creature — Construct",
    "6/4",
    "Prototype {2}{R} — 3/2 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "Haste"
  ]

def boulderbranchGolem : CardDef :=
  fromOracle [
    "Boulderbranch Golem",
    "{7}",
    "Artifact Creature — Golem",
    "6/5",
    "Prototype {3}{G} — 3/3 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "When this creature enters, you gain life equal to its power."
  ]

def burrowingRazormaw : CardDef :=
  fromOracle [
    "Burrowing Razormaw",
    "{2}{G}",
    "Creature — Beast",
    "4/2",
    "When this creature dies, mill four cards. (Put the top four cards of your library into your graveyard.)"
  ]

def calamitysWake : CardDef :=
  fromOracle [
    "Calamity's Wake",
    "{1}{W}",
    "Instant",
    "Exile all graveyards. Players can't cast noncreature spells this turn. Exile Calamity's Wake."
  ]

def carrionLocust : CardDef :=
  fromOracle [
    "Carrion Locust",
    "{2}{B}",
    "Creature — Insect Horror",
    "2/1",
    "Flying",
    "When this creature enters, exile target card from an opponent's graveyard. If it was a creature card, that player loses 1 life."
  ]

def citanulStalwart : CardDef :=
  fromOracle [
    "Citanul Stalwart",
    "{G}",
    "Creature — Elf Druid Soldier",
    "1/1",
    "{T}, Tap an untapped artifact or creature you control: Add one mana of any color."
  ]

def clayChampion : CardDef :=
  fromOracle [
    "Clay Champion",
    "{X}{4}",
    "Artifact Creature — Construct",
    "2/2",
    "This creature enters with three +1/+1 counters on it for each {G}{G} spent to cast it.",
    "When this creature enters, choose up to two other target creatures you control. For each {W}{W} spent to cast this creature, put a +1/+1 counter on each of them."
  ]

def clayRevenant : CardDef :=
  fromOracle [
    "Clay Revenant",
    "{1}",
    "Artifact Creature — Golem",
    "1/2",
    "This creature enters tapped.",
    "{2}{B}: Return this card from your graveyard to your hand."
  ]

def coastalBulwark : CardDef :=
  fromOracle [
    "Coastal Bulwark",
    "{2}",
    "Artifact Creature — Wall",
    "1/3",
    "Defender",
    "This creature gets +2/+0 as long as you control an Island.",
    "{2}, {T}: Surveil 1. (Look at the top card of your library. You may put that card into your graveyard.)"
  ]

def combatCourier : CardDef :=
  fromOracle [
    "Combat Courier",
    "{1}",
    "Artifact Creature — Construct",
    "1/1",
    "{2}, Sacrifice this creature: Draw a card.",
    "Unearth {U} ({U}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def combatThresher : CardDef :=
  fromOracle [
    "Combat Thresher",
    "{7}",
    "Artifact Creature — Construct",
    "3/3",
    "Prototype {2}{W} — 1/1 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "Double strike",
    "When this creature enters, draw a card."
  ]

def conscriptedInfantry : CardDef :=
  fromOracle [
    "Conscripted Infantry",
    "{2}{R}",
    "Creature — Human Soldier",
    "3/1",
    "When this creature dies, create a 1/1 colorless Soldier artifact creature token."
  ]

def corrupt : CardDef :=
  fromOracle [
    "Corrupt",
    "{5}{B}",
    "Sorcery",
    "Corrupt deals damage to any target equal to the number of Swamps you control. You gain life equal to the damage dealt this way."
  ]

def cradleClearcutter : CardDef :=
  fromOracle [
    "Cradle Clearcutter",
    "{6}",
    "Artifact Creature — Golem",
    "3/6",
    "Prototype {2}{G} — 1/3 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "{T}: Add an amount of {G} equal to this creature's power."
  ]

def deathbloomRitualist : CardDef :=
  fromOracle [
    "Deathbloom Ritualist",
    "{3}{B}{G}",
    "Creature — Elf Warlock",
    "3/5",
    "{T}: Add X mana of any one color, where X is the number of creature cards in your graveyard."
  ]

def defabricate : CardDef :=
  fromOracle [
    "Defabricate",
    "{1}{U}",
    "Instant",
    "Choose one —",
    "• Counter target artifact or enchantment spell. If that spell is countered this way, exile it instead of putting it into its owner's graveyard.",
    "• Counter target activated or triggered ability."
  ]

def depthChargeColossus : CardDef :=
  fromOracle [
    "Depth Charge Colossus",
    "{9}",
    "Artifact Creature — Dreadnought",
    "9/9",
    "Prototype {4}{U}{U} — 6/6 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "This creature doesn't untap during your untap step.",
    "{3}: Untap this creature."
  ]

def desynchronize : CardDef :=
  fromOracle [
    "Desynchronize",
    "{4}{U}",
    "Instant",
    "Target nonland permanent's owner puts it on their choice of the top or bottom of their library. Scry 2."
  ]

def disciplesOfGix : CardDef :=
  fromOracle [
    "Disciples of Gix",
    "{4}{B}{B}",
    "Creature — Phyrexian Human",
    "4/4",
    "When this creature enters, search your library for up to three artifact cards, put them into your graveyard, then shuffle."
  ]

def draconicDestiny : CardDef :=
  fromOracle [
    "Draconic Destiny",
    "{1}{R}{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and has flying, haste, and \"{1}: This creature gets +1/+0 until end of turn.\" It's a Dragon in addition to its other types.",
    "When enchanted creature dies, return this card to its owner's hand."
  ]

def drafnaFounderOfLatNam : CardDef :=
  fromOracle [
    "Drafna, Founder of Lat-Nam",
    "{1}{U}",
    "Legendary Creature — Human Artificer Advisor",
    "2/1",
    "{1}{U}: Return target artifact you control to its owner's hand.",
    "{3}, {T}: Copy target artifact spell you control. (The copy becomes a token.)"
  ]

def dreamsOfSteelAndOil : CardDef :=
  fromOracle [
    "Dreams of Steel and Oil",
    "{B}",
    "Sorcery",
    "Target opponent reveals their hand. You choose an artifact or creature card from it, then choose an artifact or creature card from their graveyard. Exile the chosen cards."
  ]

def dredgingClaw : CardDef :=
  fromOracle [
    "Dredging Claw",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+0 and has menace. (It can't be blocked except by two or more creatures.)",
    "Whenever a creature enters from your graveyard, you may attach this Equipment to it.",
    "Equip {1}{B} ({1}{B}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def dwarvenForgeChanter : CardDef :=
  fromOracle [
    "Dwarven Forge-Chanter",
    "{1}{R}",
    "Creature — Dwarf Wizard",
    "1/3",
    "Ward—Pay 2 life. (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays 2 life.)",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)"
  ]

def emergencyWeld : CardDef :=
  fromOracle [
    "Emergency Weld",
    "{1}{B}",
    "Sorcery",
    "Return target artifact or creature card from your graveyard to your hand. Create a 1/1 colorless Soldier artifact creature token."
  ]

def energyRefractor : CardDef :=
  fromOracle [
    "Energy Refractor",
    "{2}",
    "Artifact",
    "When this artifact enters, draw a card.",
    "{2}: Add one mana of any color."
  ]

def epicConfrontation : CardDef :=
  fromOracle [
    "Epic Confrontation",
    "{1}{G}",
    "Sorcery",
    "Target creature you control gets +1/+2 until end of turn. It fights target creature you don't control. (Each deals damage equal to its power to the other.)"
  ]

def evangelOfSynthesis : CardDef :=
  fromOracle [
    "Evangel of Synthesis",
    "{U}{B}",
    "Creature — Phyrexian Human Cleric",
    "2/3",
    "When this creature enters, draw a card, then discard a card.",
    "As long as you've drawn two or more cards this turn, this creature gets +1/+0 and has menace."
  ]

def excavationExplosion : CardDef :=
  fromOracle [
    "Excavation Explosion",
    "{2}{R}",
    "Sorcery",
    "Excavation Explosion deals 3 damage to any target. Create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def fadeFromHistory : CardDef :=
  fromOracle [
    "Fade from History",
    "{2}{G}{G}",
    "Sorcery",
    "Each player who controls an artifact or enchantment creates a 2/2 green Bear creature token. Then destroy all artifacts and enchantments."
  ]

def fallajiArchaeologist : CardDef :=
  fromOracle [
    "Fallaji Archaeologist",
    "{1}{U}",
    "Creature — Human Scout",
    "0/3",
    "When this creature enters, mill three cards. You may put a noncreature, nonland card from among the cards milled this way into your hand. If you don't, put a +1/+1 counter on this creature. (To mill a card, put the top card of your library into your graveyard.)"
  ]

def fallajiChaindancer : CardDef :=
  fromOracle [
    "Fallaji Chaindancer",
    "{3}{R}",
    "Creature — Human Soldier",
    "2/4",
    "{2}: This creature gains double strike until end of turn."
  ]

def fallajiDragonEngine : CardDef :=
  fromOracle [
    "Fallaji Dragon Engine",
    "{8}",
    "Artifact Creature — Dragon",
    "5/5",
    "Prototype {2}{R} — 1/3 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "Flying",
    "{2}: This creature gets +1/+0 until end of turn."
  ]

def fallajiExcavation : CardDef :=
  fromOracle [
    "Fallaji Excavation",
    "{3}{G}{G}",
    "Sorcery",
    "Create three tapped Powerstone tokens. You gain 3 life. (The tokens are artifacts with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def fallajiVanguard : CardDef :=
  fromOracle [
    "Fallaji Vanguard",
    "{2}{R}{W}",
    "Creature — Human Soldier",
    "2/3",
    "First strike",
    "Whenever this creature or another creature you control enters, target creature gets +2/+0 until end of turn."
  ]

def fatefulHandoff : CardDef :=
  fromOracle [
    "Fateful Handoff",
    "{3}{B}",
    "Sorcery",
    "Draw cards equal to the mana value of target artifact or creature you control. An opponent gains control of that permanent."
  ]

def faunaShaman : CardDef :=
  fromOracle [
    "Fauna Shaman",
    "{1}{G}",
    "Creature — Elf Shaman",
    "2/2",
    "{G}, {T}, Discard a creature card: Search your library for a creature card, reveal it, put it into your hand, then shuffle."
  ]

def feldonRonomExcavator : CardDef :=
  fromOracle [
    "Feldon, Ronom Excavator",
    "{1}{R}",
    "Legendary Creature — Human Artificer",
    "2/2",
    "Haste",
    "Feldon can't block.",
    "Whenever Feldon is dealt damage, exile that many cards from the top of your library. Choose one of them. Until the end of your next turn, you may play that card."
  ]

def flowOfKnowledge : CardDef :=
  fromOracle [
    "Flow of Knowledge",
    "{4}{U}",
    "Instant",
    "Draw a card for each Island you control, then discard two cards."
  ]

def fogOfWar : CardDef :=
  fromOracle [
    "Fog of War",
    "{2}{G}",
    "Instant",
    "You gain 1 life for each creature on the battlefield. Prevent all combat damage that would be dealt this turn by creatures with power 3 or less."
  ]

def forgingTheAnchor : CardDef :=
  fromOracle [
    "Forging the Anchor",
    "{2}{U}",
    "Sorcery",
    "Look at the top five cards of your library. You may reveal any number of artifact cards from among them and put the revealed cards into your hand. Put the rest on the bottom of your library in a random order."
  ]

def fortifiedBeachhead : CardDef :=
  fromOracle [
    "Fortified Beachhead",
    "Land",
    "As this land enters, you may reveal a Soldier card from your hand. This land enters tapped unless you revealed a Soldier card this way or you control a Soldier.",
    "{T}: Add {W} or {U}.",
    "{5}, {T}: Soldiers you control get +1/+1 until end of turn."
  ]

def gaeasCourser : CardDef :=
  fromOracle [
    "Gaea's Courser",
    "{4}{G}",
    "Creature — Centaur Soldier",
    "4/5",
    "Whenever this creature attacks, if there are three or more creature cards in your graveyard, draw a card."
  ]

def gaeasGift : CardDef :=
  fromOracle [
    "Gaea's Gift",
    "{1}{G}",
    "Instant",
    "Put a +1/+1 counter on target creature you control. It gains reach, trample, hexproof, and indestructible until end of turn. (It can't be the target of spells or abilities your opponents control. Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def geologyEnthusiast : CardDef :=
  fromOracle [
    "Geology Enthusiast",
    "{3}{U}{U}",
    "Creature — Human Artificer",
    "2/5",
    "At the beginning of your end step, create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")",
    "{6}: Draw a card and put a +1/+1 counter on this creature."
  ]

def gixsCaress : CardDef :=
  fromOracle [
    "Gix's Caress",
    "{2}{B}",
    "Sorcery",
    "Target opponent reveals their hand. You choose a nonland card from it. That player discards that card.",
    "Create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def gixsCommand : CardDef :=
  fromOracle [
    "Gix's Command",
    "{3}{B}{B}",
    "Sorcery",
    "Choose two —",
    "• Put two +1/+1 counters on up to one creature. It gains lifelink until end of turn.",
    "• Destroy each creature with power 2 or less.",
    "• Return up to two creature cards from your graveyard to your hand.",
    "• Each opponent sacrifices a creature with the greatest power among creatures they control."
  ]

def gixianInfiltrator : CardDef :=
  fromOracle [
    "Gixian Infiltrator",
    "{1}{B}",
    "Creature — Phyrexian Human",
    "2/1",
    "Whenever you sacrifice another permanent, put a +1/+1 counter on this creature."
  ]

def gixianPuppeteer : CardDef :=
  fromOracle [
    "Gixian Puppeteer",
    "{3}{B}",
    "Creature — Phyrexian Warlock",
    "4/3",
    "Whenever you draw your second card each turn, each opponent loses 2 life and you gain 2 life.",
    "When this creature dies, return another target creature card with mana value 3 or less from your graveyard to the battlefield."
  ]

def gixianSkullflayer : CardDef :=
  fromOracle [
    "Gixian Skullflayer",
    "{2}{B}",
    "Creature — Phyrexian Human Assassin",
    "2/3",
    "At the beginning of your upkeep, if there are three or more creature cards in your graveyard, put a +1/+1 counter on this creature."
  ]

def gnarlrootPallbearer : CardDef :=
  fromOracle [
    "Gnarlroot Pallbearer",
    "{4}{G}{G}",
    "Creature — Treefolk Druid",
    "5/5",
    "Trample",
    "When this creature enters, target creature gets +X/+X until end of turn, where X is the number of creature cards in your graveyard."
  ]

def gnawingVermin : CardDef :=
  fromOracle [
    "Gnawing Vermin",
    "{B}",
    "Creature — Rat",
    "1/1",
    "When this creature enters, target player mills two cards.",
    "When this creature dies, target creature you don't control gets -1/-1 until end of turn."
  ]

def goblinBlastRunner : CardDef :=
  fromOracle [
    "Goblin Blast-Runner",
    "{R}",
    "Creature — Goblin",
    "1/2",
    "This creature gets +2/+0 and has menace as long as you sacrificed a permanent this turn."
  ]

def goringWarplow : CardDef :=
  fromOracle [
    "Goring Warplow",
    "{6}",
    "Artifact Creature — Construct",
    "5/4",
    "Prototype {1}{B} — 1/1 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "Deathtouch"
  ]

def greatDesertProspector : CardDef :=
  fromOracle [
    "Great Desert Prospector",
    "{4}{W}",
    "Creature — Human Artificer",
    "3/2",
    "When this creature enters, create a tapped Powerstone token for each other creature you control. (They're artifacts with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def gruesomeRealization : CardDef :=
  fromOracle [
    "Gruesome Realization",
    "{1}{B}{B}",
    "Sorcery",
    "Choose one —",
    "• You draw two cards and you lose 2 life.",
    "• Creatures your opponents control get -1/-1 until end of turn."
  ]

def gurglingAnointer : CardDef :=
  fromOracle [
    "Gurgling Anointer",
    "{2}{B}",
    "Creature — Phyrexian Horror",
    "1/3",
    "Flying",
    "Whenever you draw your second card each turn, put a +1/+1 counter on this creature.",
    "When this creature dies, return another target creature card with mana value less than or equal to this creature's power from your graveyard to the battlefield."
  ]

def gwennaEyesOfGaea : CardDef :=
  fromOracle [
    "Gwenna, Eyes of Gaea",
    "{2}{G}",
    "Legendary Creature — Elf Druid Scout",
    "2/3",
    "{T}: Add two mana in any combination of colors. Spend this mana only to cast creature spells or activate abilities of creature sources.",
    "Whenever you cast a creature spell with power 5 or greater, put a +1/+1 counter on Gwenna and untap it."
  ]

def hajarLoyalBodyguard : CardDef :=
  fromOracle [
    "Hajar, Loyal Bodyguard",
    "{R}{G}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "Sacrifice Hajar: Legendary creatures you control get +1/+0 and gain indestructible until end of turn."
  ]

def hallOfTagsin : CardDef :=
  fromOracle [
    "Hall of Tagsin",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color.",
    "{4}, {T}: Create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def harbinVanguardAviator : CardDef :=
  fromOracle [
    "Harbin, Vanguard Aviator",
    "{W}{U}",
    "Legendary Creature — Human Soldier",
    "3/2",
    "Flying",
    "Whenever you attack with five or more Soldiers, creatures you control get +1/+1 and gain flying until end of turn."
  ]

def heavyweightDemolisher : CardDef :=
  fromOracle [
    "Heavyweight Demolisher",
    "{7}",
    "Artifact Creature — Construct",
    "8/6",
    "Menace",
    "At the beginning of your upkeep, tap this creature unless you pay {3}.",
    "Unearth {6}{R}{R} ({6}{R}{R}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def heroOfTheDunes : CardDef :=
  fromOracle [
    "Hero of the Dunes",
    "{3}{W}{B}",
    "Creature — Human Soldier",
    "3/2",
    "When this creature enters, return target artifact or creature card with mana value 3 or less from your graveyard to the battlefield.",
    "Creatures you control with mana value 3 or less get +1/+0."
  ]

def hoardingRecluse : CardDef :=
  fromOracle [
    "Hoarding Recluse",
    "{3}{G}",
    "Creature — Spider",
    "2/3",
    "Reach, deathtouch",
    "When this creature dies, put up to one other target card from a graveyard on the bottom of its owner's library."
  ]

def hornedStoneseeker : CardDef :=
  fromOracle [
    "Horned Stoneseeker",
    "{1}{R}",
    "Creature — Lizard",
    "2/2",
    "Menace",
    "When this creature enters, create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")",
    "When this creature leaves the battlefield, sacrifice a Powerstone."
  ]

def hostileNegotiations : CardDef :=
  fromOracle [
    "Hostile Negotiations",
    "{3}{B}",
    "Instant",
    "Exile the top three cards of your library in a face-down pile, then exile the top three cards of your library in another face-down pile. Look at the cards in each pile, then turn a pile of your choice face up. An opponent chooses one of those piles. Put that pile into your hand and the other into your graveyard. You lose 3 life."
  ]

def hulkingMetamorph : CardDef :=
  fromOracle [
    "Hulking Metamorph",
    "{9}",
    "Artifact Creature — Shapeshifter",
    "7/7",
    "Prototype {2}{U}{U} — 3/3 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "You may have this creature enter as a copy of an artifact or creature you control, except it's an artifact creature in addition to its other types, and its power and toughness are equal to this creature's power and toughness."
  ]

def hurkylsFinalMeditation : CardDef :=
  fromOracle [
    "Hurkyl's Final Meditation",
    "{4}{U}{U}{U}",
    "Instant",
    "During turns other than yours, this spell costs {3} more to cast.",
    "Return all nonland permanents to their owners' hands. End the turn. (Exile all spells and abilities from the stack, including this card. The player whose turn it is discards down to their maximum hand size. Damage wears off, and \"this turn\" and \"until end of turn\" effects end.)"
  ]

def hurkylMasterWizard : CardDef :=
  fromOracle [
    "Hurkyl, Master Wizard",
    "{1}{U}{U}",
    "Legendary Creature — Human Wizard Advisor",
    "2/4",
    "At the beginning of your end step, if you've cast a noncreature spell this turn, reveal the top five cards of your library. For each card type among noncreature spells you've cast this turn, you may put a card of that type from among the revealed cards into your hand. Put the rest on the bottom of your library in a random order."
  ]

def inTheTrenches : CardDef :=
  fromOracle [
    "In the Trenches",
    "{1}{W}{W}",
    "Enchantment",
    "Creatures you control get +1/+1.",
    "{5}{W}: Exile target nonland permanent you don't control until this enchantment leaves the battlefield. Activate only as a sorcery and only once."
  ]

def involuntaryCooldown : CardDef :=
  fromOracle [
    "Involuntary Cooldown",
    "{3}{U}",
    "Sorcery",
    "Tap up to two target artifacts and/or creatures. Put two stun counters on each of them. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def ironCrawCrusher : CardDef :=
  fromOracle [
    "Iron-Craw Crusher",
    "{7}",
    "Artifact Creature — Wurm",
    "4/6",
    "Prototype {2}{G}{G} — 2/5 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "Whenever this creature attacks, target attacking creature gets +X/+0 until end of turn, where X is this creature's power."
  ]

def junkyardGenius : CardDef :=
  fromOracle [
    "Junkyard Genius",
    "{1}{B}{R}",
    "Creature — Human Artificer",
    "2/2",
    "When this creature enters, create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")",
    "{1}{B}{R}, Sacrifice another creature or artifact: Until end of turn, other creatures you control get +1/+0 and gain menace and haste."
  ]

def kaylasCommand : CardDef :=
  fromOracle [
    "Kayla's Command",
    "{1}{W}{W}",
    "Sorcery",
    "Choose two —",
    "• Create a 2/2 colorless Construct artifact creature token.",
    "• Put a +1/+1 counter on a creature you control. It gains double strike until end of turn.",
    "• Search your library for a basic Plains card, reveal it, put it into your hand, then shuffle.",
    "• You gain 2 life and scry 2."
  ]

def kaylasReconstruction : CardDef :=
  fromOracle [
    "Kayla's Reconstruction",
    "{X}{W}{W}{W}",
    "Sorcery",
    "Look at the top seven cards of your library. Put up to X artifact and/or creature cards with mana value 3 or less from among them onto the battlefield. Put the rest on the bottom of your library in a random order."
  ]

def keeperOfTheCadence : CardDef :=
  fromOracle [
    "Keeper of the Cadence",
    "{4}{U}",
    "Creature — Human Wizard",
    "2/5",
    "{3}: Put target artifact, instant, or sorcery card from a graveyard on the bottom of its owner's library."
  ]

def killZoneAcrobat : CardDef :=
  fromOracle [
    "Kill-Zone Acrobat",
    "{2}{B}",
    "Creature — Human Soldier",
    "3/2",
    "Whenever this creature attacks, you may sacrifice another creature or artifact. If you do, this creature gains flying until end of turn."
  ]

def koilosRoc : CardDef :=
  fromOracle [
    "Koilos Roc",
    "{4}{U}",
    "Creature — Bird",
    "3/3",
    "Flash",
    "Flying",
    "When this creature enters, create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def layDownArms : CardDef :=
  fromOracle [
    "Lay Down Arms",
    "{W}",
    "Sorcery",
    "Exile target creature with mana value less than or equal to the number of Plains you control. Its controller gains 3 life."
  ]

def levitatingStatue : CardDef :=
  fromOracle [
    "Levitating Statue",
    "{2}",
    "Artifact",
    "Flying",
    "Whenever you cast a noncreature spell, put a +1/+1 counter on this artifact.",
    "{2}: This artifact becomes a 1/1 Construct artifact creature until end of turn."
  ]

def liberatorUrzasBattlethopter : CardDef :=
  fromOracle [
    "Liberator, Urza's Battlethopter",
    "{3}",
    "Legendary Artifact Creature — Thopter",
    "1/2",
    "Flash",
    "Flying",
    "You may cast colorless spells and artifact spells as though they had flash.",
    "Whenever you cast a spell, if the amount of mana spent to cast that spell is greater than Liberator's power, put a +1/+1 counter on Liberator."
  ]

def loransEscape : CardDef :=
  fromOracle [
    "Loran's Escape",
    "{W}",
    "Instant",
    "Target artifact or creature gains hexproof and indestructible until end of turn. Scry 1."
  ]

def loranDiscipleOfHistory : CardDef :=
  fromOracle [
    "Loran, Disciple of History",
    "{3}{W}",
    "Legendary Creature — Human Artificer",
    "3/3",
    "Whenever Loran or another legendary creature you control enters, return target artifact card from your graveyard to your hand."
  ]

def machineOverMatter : CardDef :=
  fromOracle [
    "Machine Over Matter",
    "{1}{U}",
    "Instant",
    "This spell costs {1} less to cast if you control an artifact creature.",
    "Return target nonland permanent to its owner's hand."
  ]

def maskOfTheJadecrafter : CardDef :=
  fromOracle [
    "Mask of the Jadecrafter",
    "{2}",
    "Artifact",
    "{X}, {T}, Sacrifice this artifact: Create an X/X colorless Golem artifact creature token. Activate only as a sorcery.",
    "Unearth {2}{G} ({2}{G}: Return this card from your graveyard to the battlefield. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def massProduction : CardDef :=
  fromOracle [
    "Mass Production",
    "{5}{W}",
    "Sorcery",
    "Create four 1/1 colorless Soldier artifact creature tokens."
  ]

def mechanizedWarfare : CardDef :=
  fromOracle [
    "Mechanized Warfare",
    "{1}{R}{R}",
    "Enchantment",
    "If a red or artifact source you control would deal damage to an opponent or a permanent an opponent controls, it deals that much damage plus 1 instead."
  ]

def meticulousExcavation : CardDef :=
  fromOracle [
    "Meticulous Excavation",
    "{W}",
    "Enchantment",
    "{2}{W}: Return target permanent you control to its owner's hand. If it has unearth, instead exile it, then return that card to its owner's hand. Activate only during your turn."
  ]

def mightstonesAnimation : CardDef :=
  fromOracle [
    "Mightstone's Animation",
    "{3}{U}",
    "Enchantment — Aura",
    "Enchant artifact",
    "When this Aura enters, draw a card.",
    "Enchanted artifact is a creature with base power and toughness 4/4 in addition to its other types."
  ]

def militaryDiscipline : CardDef :=
  fromOracle [
    "Military Discipline",
    "{W}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "When this Aura enters, enchanted creature gains first strike until end of turn.",
    "Enchanted creature gets +1/+0."
  ]

def mineWorker : CardDef :=
  fromOracle [
    "Mine Worker",
    "{2}",
    "Artifact Creature — Assembly-Worker",
    "2/1",
    "{T}: You gain 1 life. If you control creatures named Power Plant Worker and Tower Worker, you gain 3 life instead."
  ]

def miserysShadow : CardDef :=
  fromOracle [
    "Misery's Shadow",
    "{1}{B}",
    "Creature — Shade",
    "2/2",
    "If a creature an opponent controls would die, exile it instead.",
    "{1}: This creature gets +1/+1 until end of turn."
  ]

def mishrasCommand : CardDef :=
  fromOracle [
    "Mishra's Command",
    "{X}{R}",
    "Sorcery",
    "Choose two —",
    "• Choose target player. They may discard up to X cards. Then they draw a card for each card discarded this way.",
    "• This spell deals X damage to target creature.",
    "• This spell deals X damage to target planeswalker.",
    "• Target creature gets +X/+0 and gains haste until end of turn."
  ]

def mishrasDomination : CardDef :=
  fromOracle [
    "Mishra's Domination",
    "{1}{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "As long as you control enchanted creature, it gets +2/+2. Otherwise, it can't block."
  ]

def mishrasFoundry : CardDef :=
  fromOracle [
    "Mishra's Foundry",
    "Land",
    "{T}: Add {C}.",
    "{2}: This land becomes a 2/2 Assembly-Worker artifact creature until end of turn. It's still a land.",
    "{1}, {T}: Target attacking Assembly-Worker gets +2/+2 until end of turn."
  ]

def mishrasJuggernaut : CardDef :=
  fromOracle [
    "Mishra's Juggernaut",
    "{5}",
    "Artifact Creature — Juggernaut",
    "5/3",
    "Trample",
    "This creature attacks each combat if able.",
    "Unearth {5}{R} ({5}{R}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def mishrasOnslaught : CardDef :=
  fromOracle [
    "Mishra's Onslaught",
    "{3}{R}",
    "Instant",
    "Choose one —",
    "• Create two 1/1 colorless Soldier artifact creature tokens.",
    "• Creatures you control get +2/+0 until end of turn."
  ]

def mishrasResearchDesk : CardDef :=
  fromOracle [
    "Mishra's Research Desk",
    "{1}",
    "Artifact",
    "{1}, {T}, Sacrifice this artifact: Exile the top two cards of your library. Choose one of them. Until the end of your next turn, you may play that card.",
    "Unearth {1}{R} ({1}{R}: Return this card from your graveyard to the battlefield. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def mishraClaimedByGix : CardDef :=
  fromOracle [
    "Mishra, Claimed by Gix",
    "{2}{B}{R}",
    "Legendary Creature — Phyrexian Human Artificer",
    "3/5",
    "Whenever you attack, each opponent loses X life and you gain X life, where X is the number of attacking creatures. If Mishra, Claimed by Gix and a creature named Phyrexian Dragon Engine are attacking, and you both own and control them, exile them, then meld them into Mishra, Lost to Phyrexia. It enters tapped and attacking."
  ]

def mishraExcavationProdigy : CardDef :=
  fromOracle [
    "Mishra, Excavation Prodigy",
    "{2}{R}",
    "Legendary Creature — Human Artificer",
    "2/1",
    "Haste",
    "{1}, {T}, Discard a card: Draw a card.",
    "Whenever you discard one or more artifact cards, add {R}{R}. This ability triggers only once each turn."
  ]

def mishraTamerOfMakFawa : CardDef :=
  fromOracle [
    "Mishra, Tamer of Mak Fawa",
    "{3}{B}{R}",
    "Legendary Creature — Human Artificer",
    "4/4",
    "Permanents you control have \"Ward—Sacrifice a permanent.\"",
    "Each artifact card in your graveyard has unearth {1}{B}{R}. ({1}{B}{R}: Return the card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def momentOfDefiance : CardDef :=
  fromOracle [
    "Moment of Defiance",
    "{2}{B}",
    "Instant",
    "Target creature gets +2/+1 and gains lifelink until end of turn.",
    "Draw a card."
  ]

def monasterySwiftspear : CardDef :=
  fromOracle [
    "Monastery Swiftspear",
    "{R}",
    "Creature — Human Monk",
    "1/2",
    "Haste",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)"
  ]

def myrelShieldOfArgive : CardDef :=
  fromOracle [
    "Myrel, Shield of Argive",
    "{3}{W}",
    "Legendary Creature — Human Soldier",
    "3/4",
    "During your turn, your opponents can't cast spells or activate abilities of artifacts, creatures, or enchantments.",
    "Whenever Myrel attacks, create X 1/1 colorless Soldier artifact creature tokens, where X is the number of Soldiers you control."
  ]

def noOneLeftBehind : CardDef :=
  fromOracle [
    "No One Left Behind",
    "{4}{B}",
    "Sorcery",
    "This spell costs {3} less to cast if it targets a creature card with mana value 3 or less.",
    "Return target creature card from your graveyard to the battlefield."
  ]

def overTheTop : CardDef :=
  fromOracle [
    "Over the Top",
    "{5}{R}{R}",
    "Sorcery",
    "Each player reveals a number of cards from the top of their library equal to the number of nonland permanents they control, puts all permanent cards they revealed this way onto the battlefield, and puts the rest into their graveyard."
  ]

def overwhelmingRemorse : CardDef :=
  fromOracle [
    "Overwhelming Remorse",
    "{4}{B}",
    "Instant",
    "This spell costs {1} less to cast for each creature card in your graveyard.",
    "Exile target creature or planeswalker."
  ]

def penregonStrongbull : CardDef :=
  fromOracle [
    "Penregon Strongbull",
    "{2}{R}",
    "Creature — Minotaur",
    "2/3",
    "{1}, Sacrifice an artifact: This creature gets +1/+1 until end of turn and deals 1 damage to each opponent."
  ]

def perimeterPatrol : CardDef :=
  fromOracle [
    "Perimeter Patrol",
    "{2}{G}",
    "Creature — Human Soldier",
    "3/3",
    "Whenever an artifact you control enters, this creature gets +1/+0 until end of turn."
  ]

def phalanxVanguard : CardDef :=
  fromOracle [
    "Phalanx Vanguard",
    "{1}{W}",
    "Creature — Human Soldier",
    "2/2",
    "Vigilance",
    "Whenever an artifact you control enters, this creature gets +1/+0 until end of turn."
  ]

def phyrexianDragonEngine : CardDef :=
  fromOracle [
    "Phyrexian Dragon Engine",
    "{3}",
    "Artifact Creature — Phyrexian Dragon",
    "2/2",
    "Double strike",
    "When this creature enters from your graveyard, you may discard your hand. If you do, draw three cards.",
    "Unearth {3}{R}{R}",
    "(Melds with Mishra, Claimed by Gix.)"
  ]

def phyrexianFleshgorger : CardDef :=
  fromOracle [
    "Phyrexian Fleshgorger",
    "{7}",
    "Artifact Creature — Phyrexian Wurm",
    "7/5",
    "Prototype {1}{B}{B} — 3/3 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "Menace, lifelink",
    "Ward—Pay life equal to this creature's power."
  ]

def platoonDispenser : CardDef :=
  fromOracle [
    "Platoon Dispenser",
    "{5}",
    "Artifact Creature — Construct",
    "4/6",
    "At the beginning of your end step, if you control two or more other creatures, draw a card.",
    "{3}{W}: Create a 1/1 colorless Soldier artifact creature token.",
    "Unearth {2}{W}{W}"
  ]

def portalToPhyrexia : CardDef :=
  fromOracle [
    "Portal to Phyrexia",
    "{9}",
    "Artifact",
    "When this artifact enters, each opponent sacrifices three creatures of their choice.",
    "At the beginning of your upkeep, put target creature card from a graveyard onto the battlefield under your control. It's a Phyrexian in addition to its other types."
  ]

def powerPlantWorker : CardDef :=
  fromOracle [
    "Power Plant Worker",
    "{5}",
    "Artifact Creature — Assembly-Worker",
    "4/4",
    "{3}: This creature gets +2/+2 until end of turn. If you control creatures named Mine Worker and Tower Worker, put two +1/+1 counters on this creature instead. Activate only once each turn."
  ]

def powerstoneEngineer : CardDef :=
  fromOracle [
    "Powerstone Engineer",
    "{1}{W}",
    "Creature — Human Artificer",
    "2/1",
    "When this creature dies, create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def prisonSentence : CardDef :=
  fromOracle [
    "Prison Sentence",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, scry 2.",
    "Enchanted creature can't attack or block, and its activated abilities can't be activated."
  ]

def pyrrhicBlast : CardDef :=
  fromOracle [
    "Pyrrhic Blast",
    "{3}{R}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice a creature.",
    "Pyrrhic Blast deals damage equal to the sacrificed creature's power to any target. Draw a card."
  ]

def queenKaylaBinKroog : CardDef :=
  fromOracle [
    "Queen Kayla bin-Kroog",
    "{1}{R}{W}",
    "Legendary Creature — Human Noble",
    "2/3",
    "{4}, {T}: Discard all the cards in your hand, then draw that many cards. You may choose an artifact or creature card with mana value 1 you discarded this way, then do the same for artifact or creature cards with mana values 2 and 3. Return those cards to the battlefield. Activate only as a sorcery."
  ]

def ravenousGigamole : CardDef :=
  fromOracle [
    "Ravenous Gigamole",
    "{3}{B}",
    "Creature — Mole Horror",
    "2/3",
    "When this creature enters, mill three cards. You may put a creature card from among the cards milled this way into your hand. If you don't, put a +1/+1 counter on this creature. (To mill a card, put the top card of your library into your graveyard.)"
  ]

def razeToTheGround : CardDef :=
  fromOracle [
    "Raze to the Ground",
    "{2}{R}",
    "Sorcery",
    "This spell can't be countered.",
    "Destroy target artifact. If its mana value was 1 or less, draw a card."
  ]

def recommission : CardDef :=
  fromOracle [
    "Recommission",
    "{1}{W}",
    "Sorcery",
    "Return target artifact or creature card with mana value 3 or less from your graveyard to the battlefield. If a creature enters this way, it enters with an additional +1/+1 counter on it."
  ]

def reconstructedThopter : CardDef :=
  fromOracle [
    "Reconstructed Thopter",
    "{3}",
    "Artifact Creature — Thopter",
    "2/1",
    "Flying",
    "Unearth {2} ({2}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def repairAndRecharge : CardDef :=
  fromOracle [
    "Repair and Recharge",
    "{3}{W}{W}",
    "Sorcery",
    "Return target artifact, enchantment, or planeswalker card from your graveyard to the battlefield. Create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def rescueRetriever : CardDef :=
  fromOracle [
    "Rescue Retriever",
    "{3}{W}{W}",
    "Creature — Dog Soldier",
    "3/3",
    "Flash",
    "When this creature enters, put a +1/+1 counter on each other Soldier you control.",
    "Prevent all damage that would be dealt to other attacking Soldiers you control."
  ]

def retrievalAgent : CardDef :=
  fromOracle [
    "Retrieval Agent",
    "{3}{U}",
    "Creature — Human Soldier",
    "2/5",
    "{2}: This creature gets +1/-1 until end of turn."
  ]

def rocHunter : CardDef :=
  fromOracle [
    "Roc Hunter",
    "{1}{R}",
    "Creature — Human Soldier",
    "3/1",
    "Reach"
  ]

def rootwireAmalgam : CardDef :=
  fromOracle [
    "Rootwire Amalgam",
    "{5}",
    "Artifact Creature — Golem",
    "5/5",
    "Prototype {1}{G} — 2/3 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "{3}{G}{G}, Sacrifice this creature: Create an X/X colorless Golem artifact creature token, where X is three times this creature's power. It gains haste until end of turn. Activate only as a sorcery."
  ]

def rustGoliath : CardDef :=
  fromOracle [
    "Rust Goliath",
    "{10}",
    "Artifact Creature — Construct",
    "10/10",
    "Prototype {3}{G}{G} — 3/5 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "Reach, trample"
  ]

def saheeliFiligreeMaster : CardDef :=
  fromOracle [
    "Saheeli, Filigree Master",
    "{2}{U}{R}",
    "Legendary Planeswalker — Saheeli",
    "Loyalty: 3",
    "+1: Scry 1. You may tap an untapped artifact you control. If you do, draw a card.",
    "−2: Create two 1/1 colorless Thopter artifact creature tokens with flying. They gain haste until end of turn.",
    "−4: You get an emblem with \"Artifact creatures you control get +1/+1\" and \"Artifact spells you cast cost {1} less to cast.\""
  ]

def sardianCliffstomper : CardDef :=
  fromOracle [
    "Sardian Cliffstomper",
    "{1}{R}",
    "Creature — Minotaur Barbarian",
    "0/4",
    "As long as it's your turn and you control four or more Mountains, this creature gets +X/+0, where X is the number of Mountains you control."
  ]

def sarinthGreatwurm : CardDef :=
  fromOracle [
    "Sarinth Greatwurm",
    "{4}{R}{G}",
    "Creature — Wurm",
    "7/6",
    "Trample",
    "Whenever a land enters, create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def sarinthSteelseeker : CardDef :=
  fromOracle [
    "Sarinth Steelseeker",
    "{1}{G}",
    "Creature — Human Artificer Scout",
    "1/2",
    "Whenever an artifact you control enters, look at the top card of your library. If it's a land card, you may reveal it and put it into your hand. If you don't put the card into your hand, you may put it into your graveyard."
  ]

def scatterRay : CardDef :=
  fromOracle [
    "Scatter Ray",
    "{1}{U}",
    "Instant",
    "Counter target artifact or creature spell unless its controller pays {4}."
  ]

def scrapworkCohort : CardDef :=
  fromOracle [
    "Scrapwork Cohort",
    "{4}",
    "Artifact Creature — Soldier",
    "3/1",
    "When this creature enters, create a 1/1 colorless Soldier artifact creature token.",
    "Unearth {2}{W} ({2}{W}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def scrapworkMutt : CardDef :=
  fromOracle [
    "Scrapwork Mutt",
    "{2}",
    "Artifact Creature — Dog",
    "2/1",
    "When this creature enters, you may discard a card. If you do, draw a card.",
    "Unearth {1}{R} ({1}{R}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def scrapworkRager : CardDef :=
  fromOracle [
    "Scrapwork Rager",
    "{4}",
    "Artifact Creature — Phyrexian Horror",
    "2/2",
    "When this creature enters, you draw a card and you lose 1 life.",
    "Unearth {3}{B} ({3}{B}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def shootDown : CardDef :=
  fromOracle [
    "Shoot Down",
    "{3}{G}",
    "Sorcery",
    "Exile target artifact, enchantment, or creature with flying."
  ]

def siblingRivalry : CardDef :=
  fromOracle [
    "Sibling Rivalry",
    "{3}{R}",
    "Sorcery",
    "Gain control of target artifact or creature until end of turn. Untap it. It gains haste until end of turn. Create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def siegeVeteran : CardDef :=
  fromOracle [
    "Siege Veteran",
    "{2}{W}",
    "Creature — Human Soldier",
    "2/2",
    "At the beginning of combat on your turn, put a +1/+1 counter on target creature you control.",
    "Whenever another nontoken Soldier you control dies, create a 1/1 colorless Soldier artifact creature token."
  ]

def simianSimulacrum : CardDef :=
  fromOracle [
    "Simian Simulacrum",
    "{3}",
    "Artifact Creature — Ape",
    "2/1",
    "When this creature enters, put two +1/+1 counters on target creature you control.",
    "Unearth {2}{G}{G} ({2}{G}{G}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def skitterbeamBattalion : CardDef :=
  fromOracle [
    "Skitterbeam Battalion",
    "{9}",
    "Artifact Creature — Construct",
    "4/4",
    "Prototype {3}{R}{R} — 2/2 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "Trample, haste",
    "When this creature enters, if you cast it, create two tokens that are copies of it."
  ]

def skystrikeOfficer : CardDef :=
  fromOracle [
    "Skystrike Officer",
    "{2}{U}",
    "Creature — Human Soldier",
    "2/3",
    "Flying",
    "Whenever this creature attacks, create a 1/1 colorless Soldier artifact creature token.",
    "Tap three untapped Soldiers you control: Draw a card."
  ]

def slagstoneRefinery : CardDef :=
  fromOracle [
    "Slagstone Refinery",
    "{4}",
    "Artifact",
    "Whenever this artifact or another nontoken artifact you control is put into a graveyard from the battlefield or is put into exile from the battlefield, create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def soulPartition : CardDef :=
  fromOracle [
    "Soul Partition",
    "{1}{W}",
    "Instant",
    "Exile target nonland permanent. For as long as that card remains exiled, its owner may play it. A spell cast by an opponent this way costs {2} more to cast."
  ]

def spectrumSentinel : CardDef :=
  fromOracle [
    "Spectrum Sentinel",
    "{1}",
    "Artifact Creature — Soldier",
    "1/2",
    "Protection from multicolored (This creature can't be blocked, targeted, dealt damage, enchanted, or equipped by anything multicolored.)",
    "Whenever a nonbasic land an opponent controls enters, you gain 1 life."
  ]

def splittingThePowerstone : CardDef :=
  fromOracle [
    "Splitting the Powerstone",
    "{2}{U}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice an artifact.",
    "Create two tapped Powerstone tokens. If the sacrificed artifact was legendary, draw a card. (The tokens are artifacts with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def spotterThopter : CardDef :=
  fromOracle [
    "Spotter Thopter",
    "{8}",
    "Artifact Creature — Thopter",
    "4/5",
    "Prototype {3}{U} — 2/3 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "Flying",
    "When this creature enters, scry X, where X is its power."
  ]

def staticNet : CardDef :=
  fromOracle [
    "Static Net",
    "{3}{W}",
    "Enchantment",
    "When this enchantment enters, exile target nonland permanent an opponent controls until this enchantment leaves the battlefield.",
    "When this enchantment enters, you gain 2 life and create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def steelExemplar : CardDef :=
  fromOracle [
    "Steel Exemplar",
    "{5}",
    "Artifact Creature — Wizard",
    "4/4",
    "Trample",
    "This creature enters with two +1/+1 counters on it unless two or more colors of mana were spent to cast it."
  ]

def steelSeraph : CardDef :=
  fromOracle [
    "Steel Seraph",
    "{6}",
    "Artifact Creature — Angel",
    "5/4",
    "Prototype {1}{W}{W} — 3/3 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "Flying",
    "At the beginning of combat on your turn, target creature you control gains your choice of flying, vigilance, or lifelink until end of turn."
  ]

def sternLesson : CardDef :=
  fromOracle [
    "Stern Lesson",
    "{2}{U}",
    "Instant",
    "Draw two cards, then discard a card. Create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def stoneRetrievalUnit : CardDef :=
  fromOracle [
    "Stone Retrieval Unit",
    "{4}",
    "Artifact Creature — Construct",
    "2/3",
    "When this creature enters, create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def suChiCaveGuard : CardDef :=
  fromOracle [
    "Su-Chi Cave Guard",
    "{8}",
    "Artifact Creature — Construct",
    "8/8",
    "Vigilance",
    "Ward {4} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {4}.)",
    "When this creature dies, add eight {C}. Until end of turn, you don't lose this mana as steps and phases end."
  ]

def supplyDrop : CardDef :=
  fromOracle [
    "Supply Drop",
    "{3}",
    "Artifact",
    "Flash",
    "When this artifact enters, target creature you control gets +2/+2 until end of turn.",
    "{4}, {T}, Sacrifice this artifact: Draw a card."
  ]

def surgeEngine : CardDef :=
  fromOracle [
    "Surge Engine",
    "{2}",
    "Artifact Creature — Construct",
    "3/2",
    "Defender",
    "{U}: This creature loses defender and gains \"This creature can't be blocked.\"",
    "{2}{U}: This creature becomes blue and has base power and toughness 5/4. Activate only if this creature doesn't have defender.",
    "{4}{U}{U}: Draw three cards. Activate only if this creature is blue and only once."
  ]

def survivorOfKorlis : CardDef :=
  fromOracle [
    "Survivor of Korlis",
    "{W}",
    "Creature — Human Soldier",
    "1/1",
    "First strike",
    "{1}{W}, Exile this card from your graveyard: Scry 2."
  ]

def swiftgearDrake : CardDef :=
  fromOracle [
    "Swiftgear Drake",
    "{5}",
    "Artifact Creature — Drake",
    "2/4",
    "Flying, haste",
    "When this creature enters, put up to one target card from a graveyard on the bottom of its owner's library."
  ]

def symmetryMatrix : CardDef :=
  fromOracle [
    "Symmetry Matrix",
    "{4}",
    "Artifact",
    "Whenever a creature you control with power equal to its toughness enters, you may pay {1}. If you do, draw a card."
  ]

def takeFlight : CardDef :=
  fromOracle [
    "Take Flight",
    "{3}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+0 and has flying and \"Whenever this creature attacks, draw a card.\""
  ]

def tawnossTinkering : CardDef :=
  fromOracle [
    "Tawnos's Tinkering",
    "{3}{G}",
    "Instant",
    "Put two +1/+1 counters on target artifact, creature, or land you control. Untap that permanent. If it isn't a creature, it becomes a 0/0 creature in addition to its other types."
  ]

def tawnosTheToymaker : CardDef :=
  fromOracle [
    "Tawnos, the Toymaker",
    "{3}{G}{U}",
    "Legendary Creature — Human Artificer",
    "3/5",
    "Whenever you cast a Beast or Bird creature spell, you may copy it, except the copy is an artifact in addition to its other types. (The copy becomes a token.)"
  ]

def teethingWurmlet : CardDef :=
  fromOracle [
    "Teething Wurmlet",
    "{G}",
    "Creature — Wurm",
    "1/1",
    "This creature has deathtouch as long as you control three or more artifacts.",
    "Whenever an artifact you control enters, you gain 1 life. If this is the first time this ability has resolved this turn, put a +1/+1 counter on this creature."
  ]

def teferiTemporalPilgrim : CardDef :=
  fromOracle [
    "Teferi, Temporal Pilgrim",
    "{3}{U}{U}",
    "Legendary Planeswalker — Teferi",
    "Loyalty: 4",
    "Whenever you draw a card, put a loyalty counter on Teferi.",
    "0: Draw a card.",
    "−2: Create a 2/2 blue Spirit creature token with vigilance and \"Whenever you draw a card, put a +1/+1 counter on this token.\"",
    "−12: Target opponent chooses a permanent they control and returns it to its owner's hand. Then they shuffle each nonland permanent they control into its owner's library."
  ]

def terisianMindbreaker : CardDef :=
  fromOracle [
    "Terisian Mindbreaker",
    "{7}",
    "Artifact Creature — Juggernaut",
    "6/4",
    "Whenever this creature attacks, defending player mills half their library, rounded up.",
    "Unearth {1}{U}{U}{U} ({1}{U}{U}{U}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def terrorBallista : CardDef :=
  fromOracle [
    "Terror Ballista",
    "{7}",
    "Artifact Creature — Construct",
    "5/3",
    "Menace",
    "Whenever this creature attacks, you may sacrifice another creature. When you do, destroy target creature an opponent controls.",
    "Unearth {3}{B}{B} ({3}{B}{B}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def theFallOfKroog : CardDef :=
  fromOracle [
    "The Fall of Kroog",
    "{4}{R}{R}",
    "Sorcery",
    "Choose target opponent. Destroy target land that player controls. The Fall of Kroog deals 3 damage to that player and 1 damage to each creature they control."
  ]

def theMightstoneAndWeakstone : CardDef :=
  fromOracle [
    "The Mightstone and Weakstone",
    "{5}",
    "Legendary Artifact — Powerstone",
    "When The Mightstone and Weakstone enters, choose one —",
    "• Draw two cards.",
    "• Target creature gets -5/-5 until end of turn.",
    "{T}: Add {C}{C}. This mana can't be spent to cast nonartifact spells.",
    "(Melds with Urza, Lord Protector.)"
  ]

def theStasisCoffin : CardDef :=
  fromOracle [
    "The Stasis Coffin",
    "{3}",
    "Legendary Artifact",
    "{2}, {T}, Exile The Stasis Coffin: You gain protection from everything until your next turn."
  ]

def theStoneBrain : CardDef :=
  fromOracle [
    "The Stone Brain",
    "{2}",
    "Legendary Artifact",
    "{2}, {T}, Exile The Stone Brain: Choose a card name. Search target opponent's graveyard, hand, and library for up to four cards with that name and exile them. That player shuffles, then draws a card for each card exiled from their hand this way. Activate only as a sorcery."
  ]

def theTemporalAnchor : CardDef :=
  fromOracle [
    "The Temporal Anchor",
    "{3}{U}{U}{U}",
    "Legendary Artifact",
    "At the beginning of your upkeep, scry 2.",
    "Whenever you choose to put one or more cards on the bottom of your library while scrying, exile that many cards from the bottom of your library.",
    "During your turn, you may play cards exiled with The Temporal Anchor."
  ]

def thirdPathSavant : CardDef :=
  fromOracle [
    "Third Path Savant",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/3",
    "{7}: Draw two cards."
  ]

def thranPowerSuit : CardDef :=
  fromOracle [
    "Thran Power Suit",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1 for each Aura and Equipment attached to it and has ward {2}. (Whenever equipped creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def thranSpider : CardDef :=
  fromOracle [
    "Thran Spider",
    "{3}",
    "Artifact Creature — Spider",
    "2/4",
    "Reach",
    "When this creature enters, you and target opponent each create a tapped Powerstone token.",
    "{7}: Look at the top four cards of your library. You may reveal an artifact card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def thranVigil : CardDef :=
  fromOracle [
    "Thran Vigil",
    "{1}{B}",
    "Enchantment",
    "Whenever one or more artifact and/or creature cards leave your graveyard during your turn, put a +1/+1 counter on target creature you control."
  ]

def thraxodemon : CardDef :=
  fromOracle [
    "Thraxodemon",
    "{1}{B}",
    "Creature — Demon",
    "2/2",
    "{3}, {T}, Sacrifice another creature or artifact: Draw a card."
  ]

def titaniasCommand : CardDef :=
  fromOracle [
    "Titania's Command",
    "{4}{G}{G}",
    "Sorcery",
    "Choose two —",
    "• Exile target player's graveyard. You gain 1 life for each card exiled this way.",
    "• Search your library for up to two land cards, put them onto the battlefield tapped, then shuffle.",
    "• Create two 2/2 green Bear creature tokens.",
    "• Put two +1/+1 counters on each creature you control."
  ]

def titaniaVoiceOfGaea : CardDef :=
  fromOracle [
    "Titania, Voice of Gaea",
    "{1}{G}{G}",
    "Legendary Creature — Elemental",
    "3/4",
    "Reach",
    "Whenever one or more land cards are put into your graveyard from anywhere, you gain 2 life.",
    "At the beginning of your upkeep, if there are four or more land cards in your graveyard and you both own and control Titania, Voice of Gaea and a land named Argoth, Sanctum of Nature, exile them, then meld them into Titania, Gaea Incarnate."
  ]

def tocasiasOnulet : CardDef :=
  fromOracle [
    "Tocasia's Onulet",
    "{5}",
    "Artifact Creature — Construct",
    "4/4",
    "When this creature leaves the battlefield, you gain 2 life.",
    "Unearth {3}{W} ({3}{W}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def tocasiaDigSiteMentor : CardDef :=
  fromOracle [
    "Tocasia, Dig Site Mentor",
    "{1}{G}{W}{U}",
    "Legendary Creature — Human Artificer",
    "4/3",
    "Creatures you control have vigilance and \"{T}: Surveil 1.\" (To surveil 1, look at the top card of your library. You may put that card into your graveyard.)",
    "{2}{G}{G}{W}{W}{U}{U}, Exile this card from your graveyard: Return any number of target artifact cards with total mana value 10 or less from your graveyard to the battlefield. Activate only as a sorcery."
  ]

def tomakulHonorGuard : CardDef :=
  fromOracle [
    "Tomakul Honor Guard",
    "{1}{G}",
    "Creature — Human Soldier",
    "3/1",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)"
  ]

def tomakulScrapsmith : CardDef :=
  fromOracle [
    "Tomakul Scrapsmith",
    "{2}{R}",
    "Creature — Human Artificer",
    "2/1",
    "When this creature enters, mill three cards. You may put an artifact card from among the cards milled this way into your hand. If you don't, put a +1/+1 counter on this creature. (To mill a card, put the top card of your library into your graveyard.)"
  ]

def towerWorker : CardDef :=
  fromOracle [
    "Tower Worker",
    "{3}",
    "Artifact Creature — Assembly-Worker",
    "1/3",
    "Reach",
    "{T}: Add {C}. If you control creatures named Mine Worker and Power Plant Worker, add {C}{C}{C} instead."
  ]

def transmograntAltar : CardDef :=
  fromOracle [
    "Transmogrant Altar",
    "{3}",
    "Artifact",
    "{B}, {T}, Sacrifice a creature: Add {C}{C}{C}.",
    "{2}, {T}, Sacrifice a creature: Create a 3/3 colorless Zombie artifact creature token. Activate only as a sorcery."
  ]

def transmograntsCrown : CardDef :=
  fromOracle [
    "Transmogrant's Crown",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+0.",
    "Whenever equipped creature dies, draw a card.",
    "Equip {2} or {B}"
  ]

def trenchStalker : CardDef :=
  fromOracle [
    "Trench Stalker",
    "{4}{B}",
    "Creature — Beast Horror",
    "4/5",
    "As long as you've drawn two or more cards this turn, this creature has deathtouch and lifelink."
  ]

def tyrantOfKherRidges : CardDef :=
  fromOracle [
    "Tyrant of Kher Ridges",
    "{4}{R}{R}",
    "Creature — Dragon",
    "4/5",
    "Flying",
    "When this creature enters, it deals 4 damage to any target.",
    "{R}: This creature gets +1/+0 until end of turn."
  ]

def unionOfTheThirdPath : CardDef :=
  fromOracle [
    "Union of the Third Path",
    "{2}{W}",
    "Instant",
    "Draw a card, then you gain life equal to the number of cards in your hand."
  ]

def unleashShell : CardDef :=
  fromOracle [
    "Unleash Shell",
    "{3}{R}{R}",
    "Instant",
    "Unleash Shell deals 5 damage to target creature or planeswalker and 2 damage to that permanent's controller."
  ]

def urzasCommand : CardDef :=
  fromOracle [
    "Urza's Command",
    "{2}{U}{U}",
    "Instant",
    "Choose two —",
    "• Creatures you don't control get -2/-0 until end of turn.",
    "• Create a tapped Powerstone token.",
    "• Create a tapped 0/0 colorless Construct artifact creature token with \"This token gets +1/+1 for each artifact you control.\"",
    "• Scry 1, then draw a card."
  ]

def urzasRebuff : CardDef :=
  fromOracle [
    "Urza's Rebuff",
    "{1}{U}{U}",
    "Instant",
    "Choose one —",
    "• Counter target spell.",
    "• Tap up to two target creatures."
  ]

def urzasSylex : CardDef :=
  fromOracle [
    "Urza's Sylex",
    "{3}",
    "Legendary Artifact",
    "{2}{W}{W}, {T}, Exile Urza's Sylex: Each player chooses six lands they control. Destroy all other permanents. Activate only as a sorcery.",
    "When Urza's Sylex is put into exile from the battlefield, you may pay {2}. If you do, search your library for a planeswalker card, reveal it, put it into your hand, then shuffle."
  ]

def urzaLordProtector : CardDef :=
  fromOracle [
    "Urza, Lord Protector",
    "{1}{W}{U}",
    "Legendary Creature — Human Artificer",
    "2/4",
    "Artifact, instant, and sorcery spells you cast cost {1} less to cast.",
    "{7}: If you both own and control Urza, Lord Protector and an artifact named The Mightstone and Weakstone, exile them, then meld them into Urza, Planeswalker. Activate only as a sorcery."
  ]

def urzaPowerstoneProdigy : CardDef :=
  fromOracle [
    "Urza, Powerstone Prodigy",
    "{2}{U}",
    "Legendary Creature — Human Artificer",
    "1/3",
    "Vigilance",
    "{1}, {T}: Draw a card, then discard a card.",
    "Whenever you discard one or more artifact cards, create a tapped Powerstone token. This ability triggers only once each turn. (The token is an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def urzaPrinceOfKroog : CardDef :=
  fromOracle [
    "Urza, Prince of Kroog",
    "{2}{W}{U}",
    "Legendary Creature — Human Artificer",
    "2/3",
    "Artifact creatures you control get +2/+2.",
    "{6}: Create a token that's a copy of target artifact you control, except it's a 1/1 Soldier creature in addition to its other types."
  ]

def veteransPowerblade : CardDef :=
  fromOracle [
    "Veteran's Powerblade",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+0.",
    "Equip Soldier {W}",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def visionsOfPhyrexia : CardDef :=
  fromOracle [
    "Visions of Phyrexia",
    "{2}{R}{R}",
    "Enchantment",
    "At the beginning of your upkeep, exile the top card of your library. You may play that card this turn.",
    "At the beginning of your end step, if you didn't play a card from exile this turn, create a tapped Powerstone token. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def warlordsElite : CardDef :=
  fromOracle [
    "Warlord's Elite",
    "{2}{W}",
    "Creature — Human Soldier",
    "4/4",
    "As an additional cost to cast this spell, tap two untapped artifacts, creatures, and/or lands you control."
  ]

def wastefulHarvest : CardDef :=
  fromOracle [
    "Wasteful Harvest",
    "{2}{G}",
    "Instant",
    "Mill five cards. You may put a permanent card from among the cards milled this way into your hand. (To mill a card, put the top card of your library into your graveyard.)"
  ]

def weakstonesSubjugation : CardDef :=
  fromOracle [
    "Weakstone's Subjugation",
    "{U}",
    "Enchantment — Aura",
    "Enchant artifact or creature",
    "When this Aura enters, you may pay {3}. If you do, tap enchanted permanent.",
    "Enchanted permanent doesn't untap during its controller's untap step."
  ]

def whirlingStrike : CardDef :=
  fromOracle [
    "Whirling Strike",
    "{1}{R}",
    "Instant",
    "Target creature gets +2/+0 and gains first strike and trample until end of turn."
  ]

def wingCommando : CardDef :=
  fromOracle [
    "Wing Commando",
    "{2}{U}",
    "Creature — Human Soldier",
    "2/2",
    "Flying",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)"
  ]

def woodcallerAutomaton : CardDef :=
  fromOracle [
    "Woodcaller Automaton",
    "{10}",
    "Artifact Creature — Construct",
    "8/8",
    "Prototype {2}{G}{G} — 3/3 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "When this creature enters, if you cast it, untap target land you control. It becomes a Treefolk creature with haste and base power and toughness equal to this creature's power and toughness. It's still a land."
  ]

def yotianDissident : CardDef :=
  fromOracle [
    "Yotian Dissident",
    "{G}{W}",
    "Creature — Human Artificer",
    "1/1",
    "Whenever an artifact you control enters, put a +1/+1 counter on target creature you control."
  ]

def yotianFrontliner : CardDef :=
  fromOracle [
    "Yotian Frontliner",
    "{1}",
    "Artifact Creature — Soldier",
    "1/1",
    "Whenever this creature attacks, another target creature you control gets +1/+1 until end of turn.",
    "Unearth {W} ({W}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def yotianMedic : CardDef :=
  fromOracle [
    "Yotian Medic",
    "{2}{W}",
    "Creature — Human Cleric Soldier",
    "1/4",
    "Lifelink"
  ]

def yotianTactician : CardDef :=
  fromOracle [
    "Yotian Tactician",
    "{2}{W}{U}",
    "Creature — Human Soldier",
    "3/4",
    "Other Soldiers you control get +1/+1."
  ]

def zephyrSentinel : CardDef :=
  fromOracle [
    "Zephyr Sentinel",
    "{1}{U}",
    "Creature — Human Soldier",
    "2/1",
    "Flash",
    "Flying",
    "When this creature enters, return up to one other target creature you control to its owner's hand. If it was a Soldier, put a +1/+1 counter on this creature."
  ]

/-- Every unique playable card in *The Brothers' War* (BRO). -/
@[irreducible, noinline] def theBrothersWarCards : Array CardDef := #[
  aeronautCavalry,
  aeronautsWings,
  airMarshal,
  airliftChaplain,
  alloyAnimist,
  ambushParatrooper,
  arbalestEngineers,
  arcaneProxy,
  argivianAvenger,
  argothSanctumOfNature,
  argothianOpportunist,
  argothianSprite,
  armsRace,
  artificersDragon,
  ashnodsHarvester,
  ashnodsIntervention,
  ashnodFleshMechanist,
  audacity,
  autonomousAssembler,
  awakenTheWoods,
  batteryBearer,
  battlefieldButcher,
  battlefieldForge,
  bitterReunion,
  bladecoilSerpent,
  blanchwoodArmor,
  blanchwoodProwler,
  blastZone,
  blitzAutomaton,
  boulderbranchGolem,
  brotherhoodsEnd,
  brushland,
  burrowingRazormaw,
  bushwhack,
  calamitysWake,
  carrionLocust,
  citanulStalwart,
  cityscapeLeveler,
  clayChampion,
  clayRevenant,
  coastalBulwark,
  combatCourier,
  combatThresher,
  conscriptedInfantry,
  corrupt,
  cradleClearcutter,
  curate,
  deadlyRiposte,
  deathbloomRitualist,
  defabricate,
  demolitionField,
  depthChargeColossus,
  desynchronize,
  diabolicIntent,
  disciplesOfGix,
  disenchant,
  disfigure,
  draconicDestiny,
  drafnaFounderOfLatNam,
  dreamsOfSteelAndOil,
  dredgingClaw,
  dwarvenForgeChanter,
  emergencyWeld,
  energyRefractor,
  epicConfrontation,
  evangelOfSynthesis,
  evolvingWilds,
  excavationExplosion,
  fadeFromHistory,
  fallajiArchaeologist,
  fallajiChaindancer,
  fallajiDragonEngine,
  fallajiExcavation,
  fallajiVanguard,
  fatefulHandoff,
  faunaShaman,
  feldonRonomExcavator,
  flowOfKnowledge,
  fogOfWar,
  forest,
  forgingTheAnchor,
  fortifiedBeachhead,
  gaeasCourser,
  gaeasGift,
  geologyEnthusiast,
  giantCindermaw,
  giantGrowth,
  gixsCaress,
  gixsCommand,
  gixYawgmothPraetor,
  gixianInfiltrator,
  gixianPuppeteer,
  gixianSkullflayer,
  gnarlrootPallbearer,
  gnawingVermin,
  goForTheThroat,
  goblinBlastRunner,
  goblinFirebomb,
  goringWarplow,
  greatDesertProspector,
  gruesomeRealization,
  gurglingAnointer,
  gwennaEyesOfGaea,
  hajarLoyalBodyguard,
  hallOfTagsin,
  harbinVanguardAviator,
  haywireMite,
  heavyweightDemolisher,
  heroOfTheDunes,
  hoardingRecluse,
  hornedStoneseeker,
  hostileNegotiations,
  hulkingMetamorph,
  hurkylsFinalMeditation,
  hurkylMasterWizard,
  inTheTrenches,
  involuntaryCooldown,
  ironCrawCrusher,
  island,
  junkyardGenius,
  kaylasCommand,
  kaylasReconstruction,
  keeperOfTheCadence,
  killZoneAcrobat,
  koilosRoc,
  latNamAdept,
  layDownArms,
  legionsToAshes,
  levitatingStatue,
  liberatorUrzasBattlethopter,
  llanowarWastes,
  loranOfTheThirdPath,
  loransEscape,
  loranDiscipleOfHistory,
  machineOverMatter,
  maskOfTheJadecrafter,
  massProduction,
  mechanizedWarfare,
  meticulousExcavation,
  mightstonesAnimation,
  militaryDiscipline,
  mineWorker,
  miserysShadow,
  mishrasCommand,
  mishrasDomination,
  mishrasFoundry,
  mishrasJuggernaut,
  mishrasOnslaught,
  mishrasResearchDesk,
  mishraClaimedByGix,
  mishraExcavationProdigy,
  mishraTamerOfMakFawa,
  momentOfDefiance,
  monasterySwiftspear,
  mountain,
  myrelShieldOfArgive,
  noOneLeftBehind,
  obliteratingBolt,
  obstinateBaloth,
  oneWithTheMultiverse,
  overTheTop,
  overwhelmingRemorse,
  painfulQuandary,
  penregonStrongbull,
  perennialBehemoth,
  perimeterPatrol,
  phalanxVanguard,
  phyrexianDragonEngine,
  phyrexianFleshgorger,
  plains,
  platoonDispenser,
  portalToPhyrexia,
  powerPlantWorker,
  powerstoneEngineer,
  powerstoneFracture,
  prisonSentence,
  pyrrhicBlast,
  queenKaylaBinKroog,
  ravenousGigamole,
  razeToTheGround,
  razorlashTransmogrant,
  recommission,
  reconstructedThopter,
  recruitmentOfficer,
  repairAndRecharge,
  rescueRetriever,
  retrievalAgent,
  rocHunter,
  rootwireAmalgam,
  rustGoliath,
  saheeliFiligreeMaster,
  sardianCliffstomper,
  sarinthGreatwurm,
  sarinthSteelseeker,
  scatterRay,
  scrapworkCohort,
  scrapworkMutt,
  scrapworkRager,
  shootDown,
  siblingRivalry,
  siegeVeteran,
  simianSimulacrum,
  skitterbeamBattalion,
  skyfisherSpider,
  skystrikeOfficer,
  slagstoneRefinery,
  soulPartition,
  spectrumSentinel,
  splittingThePowerstone,
  spotterThopter,
  staticNet,
  steelExemplar,
  steelSeraph,
  sternLesson,
  stoneRetrievalUnit,
  suChiCaveGuard,
  supplyDrop,
  surgeEngine,
  survivorOfKorlis,
  swamp,
  swiftgearDrake,
  symmetryMatrix,
  takeFlight,
  tawnossTinkering,
  tawnosTheToymaker,
  teethingWurmlet,
  teferiTemporalPilgrim,
  terisianMindbreaker,
  terrorBallista,
  theFallOfKroog,
  theMightstoneAndWeakstone,
  theStasisCoffin,
  theStoneBrain,
  theTemporalAnchor,
  thirdPathIconoclast,
  thirdPathSavant,
  thopterArchitect,
  thopterMechanic,
  thranPowerSuit,
  thranSpider,
  thranVigil,
  thraxodemon,
  titaniasCommand,
  titaniaVoiceOfGaea,
  tocasiasDigSite,
  tocasiasOnulet,
  tocasiasWelcome,
  tocasiaDigSiteMentor,
  tomakulHonorGuard,
  tomakulScrapsmith,
  towerWorker,
  transmograntAltar,
  transmograntsCrown,
  trenchStalker,
  tyrantOfKherRidges,
  undergroundRiver,
  unionOfTheThirdPath,
  unleashShell,
  urzasCommand,
  urzasRebuff,
  urzasSylex,
  urzaLordProtector,
  urzaPowerstoneProdigy,
  urzaPrinceOfKroog,
  veteransPowerblade,
  visionsOfPhyrexia,
  warlordsElite,
  wastefulHarvest,
  weakstonesSubjugation,
  whirlingStrike,
  wingCommando,
  woodcallerAutomaton,
  yotianDissident,
  yotianFrontliner,
  yotianMedic,
  yotianTactician,
  zephyrSentinel
]

end Mtg.Engine.Catalog
