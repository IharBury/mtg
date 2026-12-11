import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander

/-!
# Edge of Eternities catalog

Oracle characteristics for every unique card in *Edge of Eternities* (EOE).
Each new card is defined by its official Gatherer Oracle text, and every rules
line is modeled: no card keeps a line as printed text. Reprints already defined
in earlier catalog modules are reused directly.

Source: Gatherer set `EOE` (https://gatherer.wizards.com/sets/EOE; 374 English
printings deduplicating to 266 unique Oracle cards). When Scryfall does not
match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def adagiaWindsweptBastion : CardDef :=
  fromOracle [
    "Adagia, Windswept Bastion",
    "Land — Planet",
    "This land enters tapped.",
    "{T}: Add {W}.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Planet. Station only as a sorcery.)",
    "12+ | {3}{W}, {T}: Create a token that's a copy of target artifact or enchantment you control, except it's legendary. Activate only as a sorcery."
  ]

def allFatesScroll : CardDef :=
  fromOracle [
    "All-Fates Scroll",
    "{3}",
    "Artifact",
    "{T}: Add one mana of any color.",
    "{7}, {T}, Sacrifice this artifact: Draw X cards, where X is the number of differently named lands you control."
  ]

def allFatesStalker : CardDef :=
  fromOracle [
    "All-Fates Stalker",
    "{3}{W}",
    "Creature — Drix Assassin",
    "2/3",
    "When this creature enters, exile up to one target non-Assassin creature until this creature leaves the battlefield.",
    "Warp {1}{W} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def alpharaelDreamingAcolyte : CardDef :=
  fromOracle [
    "Alpharael, Dreaming Acolyte",
    "{1}{U}{B}",
    "Legendary Creature — Human Cleric",
    "2/3",
    "When Alpharael enters, draw two cards. Then discard two cards unless you discard an artifact card.",
    "During your turn, Alpharael has deathtouch."
  ]

def alpharaelStonechosen : CardDef :=
  fromOracle [
    "Alpharael, Stonechosen",
    "{3}{B}{B}",
    "Legendary Creature — Human Cleric",
    "3/3",
    "Ward-Discard a card at random.",
    "Void — Whenever Alpharael attacks, if a nonland permanent left the battlefield this turn or a spell was warped this turn, defending player loses half their life, rounded up."
  ]

def annul : CardDef :=
  fromOracle [
    "Annul",
    "{U}",
    "Instant",
    "Counter target artifact or enchantment spell."
  ]

def anticausalVestige : CardDef :=
  fromOracle [
    "Anticausal Vestige",
    "{6}",
    "Creature — Eldrazi",
    "7/5",
    "When this creature leaves the battlefield, draw a card, then you may put a permanent card with mana value less than or equal to the number of lands you control from your hand onto the battlefield tapped.",
    "Warp {4} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def archenemysCharm : CardDef :=
  fromOracle [
    "Archenemy's Charm",
    "{B}{B}{B}",
    "Instant",
    "Choose one —",
    "• Exile target creature or planeswalker.",
    "• Return one or two target creature and/or planeswalker cards from your graveyard to your hand.",
    "• Put two +1/+1 counters on target creature you control. It gains lifelink until end of turn."
  ]

def astelliReclaimer : CardDef :=
  fromOracle [
    "Astelli Reclaimer",
    "{3}{W}{W}",
    "Creature — Angel Warrior",
    "5/4",
    "Flying",
    "When this creature enters, return target noncreature, nonland permanent card with mana value X or less from your graveyard to the battlefield, where X is the amount of mana spent to cast this creature.",
    "Warp {2}{W}"
  ]

def atmosphericGreenhouse : CardDef :=
  fromOracle [
    "Atmospheric Greenhouse",
    "{4}{G}",
    "Artifact — Spacecraft",
    "When this Spacecraft enters, put a +1/+1 counter on each creature you control.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 8+.)",
    "8+ | [5/4] Flying, trample"
  ]

def atomicMicrosizer : CardDef :=
  fromOracle [
    "Atomic Microsizer",
    "{U}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+0.",
    "Whenever equipped creature attacks, choose up to one target creature. That creature can't be blocked this turn and has base power and toughness 1/1 until end of turn.",
    "Equip {2}"
  ]

def auxiliaryBoosters : CardDef :=
  fromOracle [
    "Auxiliary Boosters",
    "{4}{W}",
    "Artifact — Equipment",
    "When this Equipment enters, create a 2/2 colorless Robot artifact creature token and attach this Equipment to it.",
    "Equipped creature gets +1/+2 and has flying.",
    "Equip {3} ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def beamsawProspector : CardDef :=
  fromOracle [
    "Beamsaw Prospector",
    "{1}{B}",
    "Creature — Human Artificer",
    "2/1",
    "When this creature dies, create a Lander token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")"
  ]

def beyondTheQuiet : CardDef :=
  fromOracle [
    "Beyond the Quiet",
    "{3}{W}{W}",
    "Sorcery",
    "Exile all creatures and Spacecraft."
  ]

def bioengineeredFuture : CardDef :=
  fromOracle [
    "Bioengineered Future",
    "{1}{G}{G}",
    "Enchantment",
    "When this enchantment enters, create a Lander token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")",
    "Each creature you control enters with an additional +1/+1 counter on it for each land that entered the battlefield under your control this turn."
  ]

def biomechanEngineer : CardDef :=
  fromOracle [
    "Biomechan Engineer",
    "{G}{U}",
    "Creature — Insect Artificer",
    "2/2",
    "When this creature enters, create a Lander token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")",
    "{8}: Draw two cards and create a 2/2 colorless Robot artifact creature token."
  ]

def biosynthicBurst : CardDef :=
  fromOracle [
    "Biosynthic Burst",
    "{1}{G}",
    "Instant",
    "Put a +1/+1 counter on target creature you control. It gains reach, trample, and indestructible until end of turn. Untap it. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def biotechSpecialist : CardDef :=
  fromOracle [
    "Biotech Specialist",
    "{R}{G}",
    "Creature — Insect Scientist",
    "1/3",
    "When this creature enters, create a Lander token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")",
    "Whenever you sacrifice an artifact, this creature deals 2 damage to target opponent."
  ]

def bladeOfTheSwarm : CardDef :=
  fromOracle [
    "Blade of the Swarm",
    "{3}{B}",
    "Creature — Insect Assassin",
    "3/1",
    "When this creature enters, choose one —",
    "• Put two +1/+1 counters on this creature.",
    "• Put target exiled card with warp on the bottom of its owner's library."
  ]

def bloomingStinger : CardDef :=
  fromOracle [
    "Blooming Stinger",
    "{1}{G}",
    "Creature — Plant Scorpion",
    "2/2",
    "Deathtouch",
    "When this creature enters, another target creature you control gains deathtouch until end of turn."
  ]

def bombard : CardDef :=
  fromOracle [
    "Bombard",
    "{2}{R}",
    "Instant",
    "Bombard deals 4 damage to target creature."
  ]

def brightspearZealot : CardDef :=
  fromOracle [
    "Brightspear Zealot",
    "{2}{W}",
    "Creature — Human Soldier",
    "2/4",
    "Vigilance",
    "This creature gets +2/+0 as long as you've cast two or more spells this turn."
  ]

def broodguardElite : CardDef :=
  fromOracle [
    "Broodguard Elite",
    "{X}{G}{G}",
    "Creature — Insect Knight",
    "0/0",
    "This creature enters with X +1/+1 counters on it.",
    "When this creature leaves the battlefield, put its counters on target creature you control.",
    "Warp {X}{G} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def bygoneColossus : CardDef :=
  fromOracle [
    "Bygone Colossus",
    "{9}",
    "Artifact Creature — Robot Giant",
    "9/9",
    "Warp {3} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def cerebralDownload : CardDef :=
  fromOracle [
    "Cerebral Download",
    "{4}{U}",
    "Instant",
    "Surveil X, where X is the number of artifacts you control. Then draw three cards. (To surveil X, look at the top X cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def choraleOfTheVoid : CardDef :=
  fromOracle [
    "Chorale of the Void",
    "{3}{B}",
    "Enchantment — Aura",
    "Enchant creature you control",
    "Whenever enchanted creature attacks, put target creature card from defending player's graveyard onto the battlefield under your control tapped and attacking.",
    "Void — At the beginning of your end step, sacrifice this Aura unless a nonland permanent left the battlefield this turn or a spell was warped this turn."
  ]

def chromeCompanion : CardDef :=
  fromOracle [
    "Chrome Companion",
    "{2}",
    "Artifact Creature — Dog",
    "2/1",
    "Whenever this creature becomes tapped, you gain 1 life.",
    "{2}, {T}: Put target card from a graveyard on the bottom of its owner's library."
  ]

def closeEncounter : CardDef :=
  fromOracle [
    "Close Encounter",
    "{1}{G}",
    "Instant",
    "As an additional cost to cast this spell, choose a creature you control or a warped creature card you own in exile.",
    "Close Encounter deals damage equal to the power of the chosen creature or card to target creature."
  ]

def cloudsculptTechnician : CardDef :=
  fromOracle [
    "Cloudsculpt Technician",
    "{2}{U}",
    "Creature — Jellyfish Artificer",
    "1/4",
    "Flying",
    "As long as you control an artifact, this creature gets +1/+0."
  ]

def codecrackerHound : CardDef :=
  fromOracle [
    "Codecracker Hound",
    "{2}{U}",
    "Creature — Dog",
    "2/1",
    "When this creature enters, look at the top two cards of your library. Put one into your hand and the other into your graveyard.",
    "Warp {2}{U} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def cometCrawler : CardDef :=
  fromOracle [
    "Comet Crawler",
    "{2}{B}",
    "Creature — Insect Horror",
    "2/3",
    "Lifelink",
    "Whenever this creature attacks, you may sacrifice another creature or artifact. If you do, this creature gets +2/+0 until end of turn."
  ]

def commandBridge : CardDef :=
  fromOracle [
    "Command Bridge",
    "Land",
    "This land enters tapped.",
    "When this land enters, sacrifice it unless you tap an untapped permanent you control.",
    "{T}: Add one mana of any color."
  ]

def consultTheStarCharts : CardDef :=
  fromOracle [
    "Consult the Star Charts",
    "{1}{U}",
    "Instant",
    "Kicker {1}{U} (You may pay an additional {1}{U} as you cast this spell.)",
    "Look at the top X cards of your library, where X is the number of lands you control. Put one of those cards into your hand. If this spell was kicked, put two of those cards into your hand instead. Put the rest on the bottom of your library in a random order."
  ]

def cosmogoyf : CardDef :=
  fromOracle [
    "Cosmogoyf",
    "{B}{G}",
    "Creature — Elemental Lhurgoyf",
    "*/1+*",
    "Cosmogoyf's power is equal to the number of cards you own in exile and its toughness is equal to that number plus 1."
  ]

def cosmograndZenith : CardDef :=
  fromOracle [
    "Cosmogrand Zenith",
    "{2}{W}",
    "Creature — Human Soldier",
    "2/4",
    "Whenever you cast your second spell each turn, choose one —",
    "• Create two 1/1 white Human Soldier creature tokens.",
    "• Put a +1/+1 counter on each creature you control."
  ]

def cryogenRelic : CardDef :=
  fromOracle [
    "Cryogen Relic",
    "{1}{U}",
    "Artifact",
    "When this artifact enters or leaves the battlefield, draw a card.",
    "{1}{U}, Sacrifice this artifact: Put a stun counter on up to one target tapped creature. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def cryoshatter : CardDef :=
  fromOracle [
    "Cryoshatter",
    "{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets -5/-0.",
    "When enchanted creature becomes tapped or is dealt damage, destroy it."
  ]

def cutPropulsion : CardDef :=
  fromOracle [
    "Cut Propulsion",
    "{2}{R}",
    "Instant",
    "Target creature deals damage to itself equal to its power. If that creature has flying, it deals twice that much damage to itself instead."
  ]

def darkEndurance : CardDef :=
  fromOracle [
    "Dark Endurance",
    "{1}{B}",
    "Instant",
    "This spell costs {1} less to cast if it targets a blocking creature.",
    "Target creature gets +2/+0 and gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def dauntlessScrapbot : CardDef :=
  fromOracle [
    "Dauntless Scrapbot",
    "{3}",
    "Artifact Creature — Robot",
    "3/1",
    "When this creature enters, exile each opponent's graveyard. Create a Lander token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")"
  ]

def dawnsireSunstarDreadnought : CardDef :=
  fromOracle [
    "Dawnsire, Sunstar Dreadnought",
    "{5}",
    "Legendary Artifact — Spacecraft",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 20+.)",
    "10+ | Whenever you attack, Dawnsire deals 100 damage to up to one target creature or planeswalker.",
    "20+ | [20/20] Flying"
  ]

def dawnstrikeVanguard : CardDef :=
  fromOracle [
    "Dawnstrike Vanguard",
    "{5}{W}",
    "Creature — Human Knight",
    "4/5",
    "Lifelink",
    "At the beginning of your end step, if you control two or more tapped creatures, put a +1/+1 counter on each creature you control other than this creature."
  ]

def debrisFieldCrusher : CardDef :=
  fromOracle [
    "Debris Field Crusher",
    "{4}{R}",
    "Artifact — Spacecraft",
    "When this Spacecraft enters, it deals 3 damage to any target.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 8+.)",
    "8+ | [1/5] Flying",
    "{1}{R}: This Spacecraft gets +2/+0 until end of turn."
  ]

def decodeTransmissions : CardDef :=
  fromOracle [
    "Decode Transmissions",
    "{2}{B}",
    "Sorcery",
    "You draw two cards and lose 2 life.",
    "Void — If a nonland permanent left the battlefield this turn or a spell was warped this turn, instead you draw two cards and each opponent loses 2 life."
  ]

def depressurize : CardDef :=
  fromOracle [
    "Depressurize",
    "{1}{B}",
    "Instant",
    "Target creature gets -3/-0 until end of turn. Then if that creature's power is 0 or less, destroy it."
  ]

def desculptingBlast : CardDef :=
  fromOracle [
    "Desculpting Blast",
    "{1}{U}",
    "Instant",
    "Return target nonland permanent to its owner's hand. If it was attacking, create a 1/1 colorless Drone artifact creature token with flying and \"This token can block only creatures with flying.\""
  ]

def devastatingOnslaught : CardDef :=
  fromOracle [
    "Devastating Onslaught",
    "{X}{X}{R}",
    "Sorcery",
    "Create X tokens that are copies of target artifact or creature you control. Those tokens gain haste until end of turn. Sacrifice them at the beginning of the next end step."
  ]

def diplomaticRelations : CardDef :=
  fromOracle [
    "Diplomatic Relations",
    "{2}{G}",
    "Instant",
    "Target creature you control gets +1/+0 and gains vigilance until end of turn. It deals damage equal to its power to target creature an opponent controls."
  ]

def divertDisaster : CardDef :=
  fromOracle [
    "Divert Disaster",
    "{1}{U}",
    "Instant",
    "Counter target spell unless its controller pays {2}. If they do, you create a Lander token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")"
  ]

def dockworkerDrone : CardDef :=
  fromOracle [
    "Dockworker Drone",
    "{1}{W}",
    "Artifact Creature — Robot",
    "1/1",
    "This creature enters with a +1/+1 counter on it.",
    "When this creature dies, put its counters on target creature you control."
  ]

def drillTooDeep : CardDef :=
  fromOracle [
    "Drill Too Deep",
    "{1}{R}",
    "Instant",
    "Choose one —",
    "• Put five charge counters on target Spacecraft or Planet you control.",
    "• Destroy target artifact."
  ]

def drixFatemaker : CardDef :=
  fromOracle [
    "Drix Fatemaker",
    "{3}{G}",
    "Creature — Drix Wizard",
    "3/2",
    "When this creature enters, put a +1/+1 counter on target creature.",
    "Each creature you control with a +1/+1 counter on it has trample.",
    "Warp {1}{G} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def dualSunAdepts : CardDef :=
  fromOracle [
    "Dual-Sun Adepts",
    "{2}{W}",
    "Creature — Human Soldier",
    "2/2",
    "Double strike",
    "{5}: Creatures you control get +1/+1 until end of turn."
  ]

def dualSunTechnique : CardDef :=
  fromOracle [
    "Dual-Sun Technique",
    "{1}{W}",
    "Instant",
    "Target creature you control gains double strike until end of turn. If it has a +1/+1 counter on it, draw a card."
  ]

def dubiousDelicacy : CardDef :=
  fromOracle [
    "Dubious Delicacy",
    "{2}{B}",
    "Artifact — Food",
    "Flash",
    "When this artifact enters, up to one target creature gets -3/-3 until end of turn.",
    "{2}, {T}, Sacrifice this artifact: You gain 3 life.",
    "{2}, {T}, Sacrifice this artifact: Target opponent loses 3 life."
  ]

def dyadrineSynthesisAmalgam : CardDef :=
  fromOracle [
    "Dyadrine, Synthesis Amalgam",
    "{X}{G}{W}",
    "Legendary Artifact Creature — Construct",
    "0/1",
    "Trample",
    "Dyadrine enters with a number of +1/+1 counters on it equal to the amount of mana spent to cast it.",
    "Whenever you attack, you may remove a +1/+1 counter from each of two creatures you control. If you do, draw a card and create a 2/2 colorless Robot artifact creature token."
  ]

def edgeRover : CardDef :=
  fromOracle [
    "Edge Rover",
    "{G}",
    "Artifact Creature — Robot Scout",
    "2/2",
    "Reach",
    "When this creature dies, each player creates a Lander token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")"
  ]

def elegyAcolyte : CardDef :=
  fromOracle [
    "Elegy Acolyte",
    "{2}{B}{B}",
    "Creature — Human Cleric",
    "4/4",
    "Lifelink",
    "Whenever one or more creatures you control deal combat damage to a player, you draw a card and lose 1 life.",
    "Void — At the beginning of your end step, if a nonland permanent left the battlefield this turn or a spell was warped this turn, create a 2/2 colorless Robot artifact creature token."
  ]

def embraceOblivion : CardDef :=
  fromOracle [
    "Embrace Oblivion",
    "{B}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice an artifact or creature.",
    "Destroy target creature or Spacecraft."
  ]

def emergencyEject : CardDef :=
  fromOracle [
    "Emergency Eject",
    "{2}{W}",
    "Instant",
    "Destroy target nonland permanent. Its controller creates a Lander token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")"
  ]

def emissaryEscort : CardDef :=
  fromOracle [
    "Emissary Escort",
    "{1}{U}",
    "Artifact Creature — Robot Soldier",
    "0/4",
    "This creature gets +X/+0, where X is the greatest mana value among other artifacts you control."
  ]

def entropicBattlecruiser : CardDef :=
  fromOracle [
    "Entropic Battlecruiser",
    "{3}{B}",
    "Artifact — Spacecraft",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 8+.)",
    "1+ | Whenever an opponent discards a card, they lose 3 life.",
    "8+ | [3/10] Flying, deathtouch",
    "Whenever this Spacecraft attacks, each opponent discards a card. Each opponent who can't loses 3 life."
  ]

def eumidianTerrabotanist : CardDef :=
  fromOracle [
    "Eumidian Terrabotanist",
    "{1}{G}",
    "Creature — Insect Druid",
    "2/3",
    "Landfall — Whenever a land you control enters, you gain 1 life."
  ]

def eusocialEngineering : CardDef :=
  fromOracle [
    "Eusocial Engineering",
    "{3}{G}{G}",
    "Enchantment",
    "Landfall — Whenever a land you control enters, create a 2/2 colorless Robot artifact creature token.",
    "Warp {1}{G} (You may cast this card from your hand for its warp cost. Exile this enchantment at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def evendoWakingHaven : CardDef :=
  fromOracle [
    "Evendo, Waking Haven",
    "Land — Planet",
    "This land enters tapped.",
    "{T}: Add {G}.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Planet. Station only as a sorcery.)",
    "12+ | {G}, {T}: Add {G} for each creature you control."
  ]

def exaltedSunborn : CardDef :=
  fromOracle [
    "Exalted Sunborn",
    "{3}{W}{W}",
    "Creature — Angel Wizard",
    "4/5",
    "Flying, lifelink",
    "If one or more tokens would be created under your control, twice that many of those tokens are created instead.",
    "Warp {1}{W} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def exosuitSavior : CardDef :=
  fromOracle [
    "Exosuit Savior",
    "{2}{W}",
    "Creature — Human Soldier",
    "2/2",
    "Flying",
    "When this creature enters, return up to one other target permanent you control to its owner's hand."
  ]

def extinguisherBattleship : CardDef :=
  fromOracle [
    "Extinguisher Battleship",
    "{8}",
    "Artifact — Spacecraft",
    "When this Spacecraft enters, destroy target noncreature permanent. Then this Spacecraft deals 4 damage to each creature.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 5+.)",
    "5+ | [10/10] Flying, trample"
  ]

def fallersFaithful : CardDef :=
  fromOracle [
    "Faller's Faithful",
    "{2}{B}",
    "Creature — Human Wizard",
    "3/1",
    "When this creature enters, destroy up to one other target creature. If that creature wasn't dealt damage this turn, its controller draws two cards."
  ]

def famishedWorldsire : CardDef :=
  fromOracle [
    "Famished Worldsire",
    "{5}{G}{G}{G}",
    "Creature — Leviathan",
    "0/0",
    "Ward {3}",
    "Devour land 3 (As this creature enters, you may sacrifice any number of lands. It enters with three times that many +1/+1 counters on it.)",
    "When this creature enters, look at the top X cards of your library, where X is this creature's power. Put any number of land cards from among them onto the battlefield tapped, then shuffle."
  ]

def fellGravship : CardDef :=
  fromOracle [
    "Fell Gravship",
    "{2}{B}",
    "Artifact — Spacecraft",
    "When this Spacecraft enters, mill three cards, then return a creature or Spacecraft card from your graveyard to your hand.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 8+.)",
    "8+ | [3/2] Flying, lifelink"
  ]

def flightDeckCoordinator : CardDef :=
  fromOracle [
    "Flight-Deck Coordinator",
    "{2}{W}",
    "Creature — Human Soldier",
    "3/3",
    "At the beginning of your end step, if you control two or more tapped creatures, you gain 2 life."
  ]

def focusFire : CardDef :=
  fromOracle [
    "Focus Fire",
    "{W}",
    "Instant",
    "Focus Fire deals X damage to target attacking or blocking creature, where X is 2 plus the number of creatures and/or Spacecraft you control."
  ]

def frenziedBaloth : CardDef :=
  fromOracle [
    "Frenzied Baloth",
    "{G}{G}",
    "Creature — Beast",
    "3/2",
    "This spell can't be countered.",
    "Trample, haste",
    "Creature spells you control can't be countered.",
    "Combat damage can't be prevented."
  ]

def frontlineWarRager : CardDef :=
  fromOracle [
    "Frontline War-Rager",
    "{2}{R}",
    "Creature — Kavu Soldier",
    "2/3",
    "At the beginning of your end step, if you control two or more tapped creatures, put a +1/+1 counter on this creature."
  ]

def fullBore : CardDef :=
  fromOracle [
    "Full Bore",
    "{R}",
    "Instant",
    "Target creature you control gets +3/+2 until end of turn. If that creature was cast for its warp cost, it also gains trample and haste until end of turn."
  ]

def fungalColossus : CardDef :=
  fromOracle [
    "Fungal Colossus",
    "{6}{G}",
    "Creature — Fungus Beast",
    "5/5",
    "This spell costs {X} less to cast, where X is the number of differently named lands you control."
  ]

def galacticWayfarer : CardDef :=
  fromOracle [
    "Galactic Wayfarer",
    "{2}{G}",
    "Creature — Human Scout",
    "3/3",
    "When this creature enters, create a Lander token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")"
  ]

def galvanizingSawship : CardDef :=
  fromOracle [
    "Galvanizing Sawship",
    "{5}{R}",
    "Artifact — Spacecraft",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 3+.)",
    "3+ | [6/5] Flying, haste"
  ]

def genePollinator : CardDef :=
  fromOracle [
    "Gene Pollinator",
    "{G}",
    "Artifact Creature — Robot Insect",
    "1/2",
    "{T}, Tap an untapped permanent you control: Add one mana of any color."
  ]

def genemorphImago : CardDef :=
  fromOracle [
    "Genemorph Imago",
    "{G}{U}",
    "Creature — Insect Druid",
    "1/3",
    "Flying",
    "Landfall — Whenever a land you control enters, target creature has base power and toughness 3/3 until end of turn. If you control six or more lands, that creature has base power and toughness 6/6 until end of turn instead."
  ]

def germinatingWurm : CardDef :=
  fromOracle [
    "Germinating Wurm",
    "{4}{G}",
    "Creature — Plant Wurm",
    "5/5",
    "When this creature enters, you gain 2 life.",
    "Warp {1}{G} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def gigastormTitan : CardDef :=
  fromOracle [
    "Gigastorm Titan",
    "{4}{U}",
    "Creature — Elemental",
    "4/4",
    "This spell costs {3} less to cast if you've cast another spell this turn."
  ]

def glacierGodmaw : CardDef :=
  fromOracle [
    "Glacier Godmaw",
    "{5}{G}{G}",
    "Creature — Leviathan",
    "6/6",
    "Trample",
    "When this creature enters, create a Lander token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")",
    "Landfall — Whenever a land you control enters, creatures you control get +1/+1 and gain vigilance and haste until end of turn."
  ]

def gravbladeHeavy : CardDef :=
  fromOracle [
    "Gravblade Heavy",
    "{3}{B}",
    "Creature — Human Soldier",
    "3/4",
    "As long as you control an artifact, this creature gets +1/+0 and has deathtouch."
  ]

def gravkill : CardDef :=
  fromOracle [
    "Gravkill",
    "{3}{B}",
    "Instant",
    "Exile target creature or Spacecraft."
  ]

def gravpackMonoist : CardDef :=
  fromOracle [
    "Gravpack Monoist",
    "{2}{B}",
    "Creature — Human Scout",
    "2/1",
    "Flying",
    "When this creature dies, create a tapped 2/2 colorless Robot artifact creature token."
  ]

def haliyaAscendantCadet : CardDef :=
  fromOracle [
    "Haliya, Ascendant Cadet",
    "{2}{G}{W}{W}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "Whenever Haliya enters or attacks, put a +1/+1 counter on target creature you control.",
    "Whenever one or more creatures you control with +1/+1 counters on them deal combat damage to a player, draw a card."
  ]

def haliyaGuidedByLight : CardDef :=
  fromOracle [
    "Haliya, Guided by Light",
    "{2}{W}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "Whenever Haliya or another creature or artifact you control enters, you gain 1 life.",
    "At the beginning of your end step, draw a card if you've gained 3 or more life this turn.",
    "Warp {W} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def hardlightContainment : CardDef :=
  fromOracle [
    "Hardlight Containment",
    "{W}",
    "Enchantment — Aura",
    "Enchant artifact you control",
    "When this Aura enters, exile target creature an opponent controls until this Aura leaves the battlefield.",
    "Enchanted permanent has ward {1}."
  ]

def harmoniousGrovestrider : CardDef :=
  fromOracle [
    "Harmonious Grovestrider",
    "{3}{G}{G}",
    "Creature — Beast",
    "*/*",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "Harmonious Grovestrider's power and toughness are each equal to the number of lands you control."
  ]

def hemosymbicMite : CardDef :=
  fromOracle [
    "Hemosymbic Mite",
    "{G}",
    "Creature — Mite",
    "1/1",
    "Whenever this creature becomes tapped, another target creature you control gets +X/+X until end of turn, where X is this creature's power."
  ]

def honor : CardDef :=
  fromOracle [
    "Honor",
    "{W}",
    "Sorcery",
    "Put a +1/+1 counter on target creature.",
    "Draw a card."
  ]

def honoredKnightCaptain : CardDef :=
  fromOracle [
    "Honored Knight-Captain",
    "{1}{W}",
    "Creature — Human Advisor Knight",
    "1/1",
    "When this creature enters, create a 1/1 white Human Soldier creature token.",
    "{4}{W}{W}, Sacrifice this creature: Search your library for an Equipment card, put it onto the battlefield, then shuffle."
  ]

def hullcarver : CardDef :=
  fromOracle [
    "Hullcarver",
    "{B}",
    "Artifact Creature — Robot Assassin",
    "1/1",
    "Deathtouch"
  ]

def hylderblade : CardDef :=
  fromOracle [
    "Hylderblade",
    "{B}",
    "Artifact — Equipment",
    "Equipped creature gets +3/+1.",
    "Void — At the beginning of your end step, if a nonland permanent left the battlefield this turn or a spell was warped this turn, attach this Equipment to target creature you control.",
    "Equip {4} ({4}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def hymnOfTheFaller : CardDef :=
  fromOracle [
    "Hymn of the Faller",
    "{1}{B}",
    "Sorcery",
    "Surveil 1, then you draw a card and lose 1 life. (To surveil 1, look at the top card of your library. You may put it into your graveyard.)",
    "Void — If a nonland permanent left the battlefield this turn or a spell was warped this turn, draw another card."
  ]

def icecaveCrasher : CardDef :=
  fromOracle [
    "Icecave Crasher",
    "{3}{G}",
    "Creature — Beast",
    "4/4",
    "Trample",
    "Landfall — Whenever a land you control enters, this creature gets +1/+0 until end of turn."
  ]

def icetillExplorer : CardDef :=
  fromOracle [
    "Icetill Explorer",
    "{2}{G}{G}",
    "Creature — Insect Scout",
    "2/4",
    "You may play an additional land on each of your turns.",
    "You may play lands from your graveyard.",
    "Landfall — Whenever a land you control enters, mill a card."
  ]

def illvoiGaleblade : CardDef :=
  fromOracle [
    "Illvoi Galeblade",
    "{U}",
    "Creature — Jellyfish Warrior",
    "1/1",
    "Flash",
    "Flying",
    "{2}, Sacrifice this creature: Draw a card."
  ]

def illvoiInfiltrator : CardDef :=
  fromOracle [
    "Illvoi Infiltrator",
    "{2}{U}",
    "Creature — Jellyfish Rogue",
    "1/3",
    "This creature can't be blocked if you've cast two or more spells this turn.",
    "Whenever this creature deals combat damage to a player, draw a card."
  ]

def illvoiLightJammer : CardDef :=
  fromOracle [
    "Illvoi Light Jammer",
    "{1}{U}",
    "Artifact — Equipment",
    "Flash",
    "When this Equipment enters, attach it to target creature you control. That creature gains hexproof until end of turn. (It can't be the target of spells or abilities your opponents control.)",
    "Equipped creature gets +1/+2.",
    "Equip {3}"
  ]

def illvoiOperative : CardDef :=
  fromOracle [
    "Illvoi Operative",
    "{1}{U}",
    "Creature — Jellyfish Rogue",
    "2/1",
    "Whenever you cast your second spell each turn, put a +1/+1 counter on this creature."
  ]

def infiniteGuidelineStation : CardDef :=
  fromOracle [
    "Infinite Guideline Station",
    "{W}{U}{B}{R}{G}",
    "Legendary Artifact — Spacecraft",
    "When Infinite Guideline Station enters, create a tapped 2/2 colorless Robot artifact creature token for each multicolored permanent you control.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 12+.)",
    "12+ | [7/15] Flying",
    "Whenever Infinite Guideline Station attacks, draw a card for each multicolored permanent you control."
  ]

def insatiableSkittermaw : CardDef :=
  fromOracle [
    "Insatiable Skittermaw",
    "{2}{B}",
    "Creature — Insect Horror",
    "2/2",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Void — At the beginning of your end step, if a nonland permanent left the battlefield this turn or a spell was warped this turn, put a +1/+1 counter on this creature."
  ]

def interceptorMechan : CardDef :=
  fromOracle [
    "Interceptor Mechan",
    "{2}{B}{R}",
    "Artifact Creature — Robot",
    "2/2",
    "Flying",
    "When this creature enters, return target artifact or creature card from your graveyard to your hand.",
    "Void — At the beginning of your end step, if a nonland permanent left the battlefield this turn or a spell was warped this turn, put a +1/+1 counter on this creature."
  ]

def intrepidTenderfoot : CardDef :=
  fromOracle [
    "Intrepid Tenderfoot",
    "{1}{G}",
    "Creature — Insect Citizen",
    "2/2",
    "{3}: Put a +1/+1 counter on this creature. Activate only as a sorcery."
  ]

def invasiveManeuvers : CardDef :=
  fromOracle [
    "Invasive Maneuvers",
    "{1}{R}",
    "Instant",
    "Invasive Maneuvers deals 3 damage to target creature. It deals 5 damage instead if you control a Spacecraft."
  ]

def kavLandseeker : CardDef :=
  fromOracle [
    "Kav Landseeker",
    "{3}{R}",
    "Creature — Kavu Soldier",
    "4/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When this creature enters, create a Lander token. At the beginning of the end step on your next turn, sacrifice that token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")"
  ]

def kavaronHarrier : CardDef :=
  fromOracle [
    "Kavaron Harrier",
    "{R}",
    "Artifact Creature — Robot Soldier",
    "2/1",
    "Whenever this creature attacks, you may pay {2}. If you do, create a 2/2 colorless Robot artifact creature token that's tapped and attacking. Sacrifice that token at end of combat."
  ]

def kavaronSkywarden : CardDef :=
  fromOracle [
    "Kavaron Skywarden",
    "{4}{R}",
    "Creature — Kavu Soldier",
    "4/5",
    "Reach",
    "Void — At the beginning of your end step, if a nonland permanent left the battlefield this turn or a spell was warped this turn, put a +1/+1 counter on this creature."
  ]

def kavaronTurbodrone : CardDef :=
  fromOracle [
    "Kavaron Turbodrone",
    "{2}{R}",
    "Artifact Creature — Robot Scout",
    "2/3",
    "{T}: Target creature you control gets +1/+1 and gains haste until end of turn. Activate only as a sorcery."
  ]

def kavaronMemorialWorld : CardDef :=
  fromOracle [
    "Kavaron, Memorial World",
    "Land — Planet",
    "This land enters tapped.",
    "{T}: Add {R}.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Planet. Station only as a sorcery.)",
    "12+ | {1}{R}, {T}, Sacrifice a land: Create a 2/2 colorless Robot artifact creature token, then creatures you control get +1/+0 and gain haste until end of turn."
  ]

def knightLuminary : CardDef :=
  fromOracle [
    "Knight Luminary",
    "{3}{W}",
    "Creature — Human Knight",
    "3/2",
    "When this creature enters, create a 1/1 white Human Soldier creature token.",
    "Warp {1}{W} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def larvalScoutlander : CardDef :=
  fromOracle [
    "Larval Scoutlander",
    "{2}{G}",
    "Artifact — Spacecraft",
    "When this Spacecraft enters, you may sacrifice a land or Lander. If you do, search your library for up to two basic land cards, put them onto the battlefield tapped, then shuffle.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 7+.)",
    "7+ | [3/3] Flying"
  ]

def lashwhipPredator : CardDef :=
  fromOracle [
    "Lashwhip Predator",
    "{4}{G}{G}",
    "Creature — Plant Beast",
    "5/7",
    "This spell costs {2} less to cast if your opponents control three or more creatures.",
    "Reach"
  ]

def lightlessEvangel : CardDef :=
  fromOracle [
    "Lightless Evangel",
    "{1}{B}",
    "Creature — Vampire Cleric",
    "2/2",
    "Whenever you sacrifice another creature or artifact, put a +1/+1 counter on this creature."
  ]

def lightstallInquisitor : CardDef :=
  fromOracle [
    "Lightstall Inquisitor",
    "{W}",
    "Creature — Angel Wizard",
    "2/1",
    "Vigilance",
    "When this creature enters, each opponent exiles a card from their hand and may play that card for as long as it remains exiled. Each spell cast this way costs {1} more to cast. Each land played this way enters tapped."
  ]

def lithobraking : CardDef :=
  fromOracle [
    "Lithobraking",
    "{2}{R}",
    "Instant",
    "Create a Lander token. Then you may sacrifice an artifact. When you do, Lithobraking deals 2 damage to each creature. (A Lander token is an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")"
  ]

def loadingZone : CardDef :=
  fromOracle [
    "Loading Zone",
    "{3}{G}",
    "Enchantment",
    "If one or more counters would be put on a creature, Spacecraft, or Planet you control, twice that many of each of those kinds of counters are put on it instead.",
    "Warp {G} (You may cast this card from your hand for its warp cost. Exile this enchantment at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def lostInSpace : CardDef :=
  fromOracle [
    "Lost in Space",
    "{3}{U}",
    "Instant",
    "Target artifact or creature's owner puts it on their choice of the top or bottom of their library. Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def lumenClassFrigate : CardDef :=
  fromOracle [
    "Lumen-Class Frigate",
    "{1}{W}",
    "Artifact — Spacecraft",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 12+.)",
    "2+ | Other creatures you control get +1/+1.",
    "12+ | [3/5] Flying, lifelink"
  ]

def luxknightBreacher : CardDef :=
  fromOracle [
    "Luxknight Breacher",
    "{3}{W}",
    "Creature — Human Knight",
    "2/2",
    "This creature enters with a +1/+1 counter on it for each other creature and/or artifact you control."
  ]

def mechanAssembler : CardDef :=
  fromOracle [
    "Mechan Assembler",
    "{4}{U}",
    "Artifact Creature — Robot Artificer",
    "4/4",
    "Whenever another artifact you control enters, create a 2/2 colorless Robot artifact creature token. This ability triggers only once each turn."
  ]

def mechanNavigator : CardDef :=
  fromOracle [
    "Mechan Navigator",
    "{1}{U}",
    "Artifact Creature — Robot Pilot",
    "2/1",
    "Whenever this creature becomes tapped, draw a card, then discard a card."
  ]

def mechanShieldmate : CardDef :=
  fromOracle [
    "Mechan Shieldmate",
    "{1}{U}",
    "Artifact Creature — Robot Soldier",
    "3/2",
    "Defender",
    "As long as an artifact entered the battlefield under your control this turn, this creature can attack as though it didn't have defender."
  ]

def mechanozoa : CardDef :=
  fromOracle [
    "Mechanozoa",
    "{4}{U}{U}",
    "Artifact Creature — Robot Jellyfish",
    "5/5",
    "When this creature enters, tap target artifact or creature an opponent controls and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Warp {2}{U} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def meldedMoxite : CardDef :=
  fromOracle [
    "Melded Moxite",
    "{1}{R}",
    "Artifact",
    "When this artifact enters, you may discard a card. If you do, draw two cards.",
    "{3}, Sacrifice this artifact: Create a tapped 2/2 colorless Robot artifact creature token."
  ]

def meltstriderEulogist : CardDef :=
  fromOracle [
    "Meltstrider Eulogist",
    "{2}{G}",
    "Creature — Insect Soldier",
    "3/3",
    "Whenever a creature you control with a +1/+1 counter on it dies, draw a card."
  ]

def meltstridersGear : CardDef :=
  fromOracle [
    "Meltstrider's Gear",
    "{G}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature gets +2/+1 and has reach.",
    "Equip {5} ({5}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def meltstridersResolve : CardDef :=
  fromOracle [
    "Meltstrider's Resolve",
    "{G}",
    "Enchantment — Aura",
    "Enchant creature you control",
    "When this Aura enters, enchanted creature fights up to one target creature an opponent controls. (Each deals damage equal to its power to the other.)",
    "Enchanted creature gets +0/+2 and can't be blocked by more than one creature."
  ]

def memorialTeamLeader : CardDef :=
  fromOracle [
    "Memorial Team Leader",
    "{3}{R}",
    "Creature — Kavu Soldier",
    "4/3",
    "During your turn, other creatures you control get +1/+0.",
    "Warp {1}{R} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def memorialVault : CardDef :=
  fromOracle [
    "Memorial Vault",
    "{3}{R}",
    "Artifact",
    "{T}, Sacrifice another artifact: Exile the top X cards of your library, where X is one plus the mana value of the sacrificed artifact. You may play those cards this turn."
  ]

def mentalModulation : CardDef :=
  fromOracle [
    "Mental Modulation",
    "{1}{U}",
    "Instant",
    "This spell costs {1} less to cast during your turn.",
    "Tap target artifact or creature.",
    "Draw a card."
  ]

def mightformHarmonizer : CardDef :=
  fromOracle [
    "Mightform Harmonizer",
    "{2}{G}{G}",
    "Creature — Insect Druid",
    "4/4",
    "Landfall — Whenever a land you control enters, double the power of target creature you control until end of turn.",
    "Warp {2}{G} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def mmmenonUthrosExile : CardDef :=
  fromOracle [
    "Mm'menon, Uthros Exile",
    "{1}{U}{R}",
    "Legendary Creature — Jellyfish Advisor",
    "1/3",
    "Flying",
    "Whenever an artifact you control enters, put a +1/+1 counter on target creature."
  ]

def mmmenonTheRightHand : CardDef :=
  fromOracle [
    "Mm'menon, the Right Hand",
    "{3}{U}{U}",
    "Legendary Creature — Jellyfish Advisor",
    "3/4",
    "Flying",
    "You may look at the top card of your library any time.",
    "You may cast artifact spells from the top of your library.",
    "Artifacts you control have \"{T}: Add {U}. Spend this mana only to cast a spell from anywhere other than your hand.\""
  ]

def molecularModifier : CardDef :=
  fromOracle [
    "Molecular Modifier",
    "{2}{R}",
    "Creature — Kavu Artificer",
    "2/2",
    "At the beginning of combat on your turn, target creature you control gets +1/+0 and gains first strike until end of turn."
  ]

def monoistCircuitFeeder : CardDef :=
  fromOracle [
    "Monoist Circuit-Feeder",
    "{4}{B}{B}",
    "Artifact Creature — Nautilus",
    "4/4",
    "Flying",
    "When this creature enters, until end of turn, target creature you control gets +X/+0 and target creature an opponent controls gets -0/-X, where X is the number of artifacts you control."
  ]

def monoistSentry : CardDef :=
  fromOracle [
    "Monoist Sentry",
    "{B}",
    "Artifact Creature — Robot",
    "4/1",
    "Defender"
  ]

def moonlitMeditation : CardDef :=
  fromOracle [
    "Moonlit Meditation",
    "{2}{U}",
    "Enchantment — Aura",
    "Enchant artifact or creature you control",
    "The first time you would create one or more tokens each turn, you may instead create that many tokens that are copies of enchanted permanent."
  ]

def mouthOfTheStorm : CardDef :=
  fromOracle [
    "Mouth of the Storm",
    "{6}{U}",
    "Creature — Elemental",
    "6/6",
    "Flying",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "When this creature enters, creatures your opponents control get -3/-0 until your next turn."
  ]

def mutinousMassacre : CardDef :=
  fromOracle [
    "Mutinous Massacre",
    "{3}{B}{B}{R}{R}",
    "Sorcery",
    "Choose odd or even. Destroy each creature with mana value of the chosen quality. Then gain control of all creatures until end of turn. Untap them. They gain haste until end of turn. (Zero is even.)"
  ]

def nanoformSentinel : CardDef :=
  fromOracle [
    "Nanoform Sentinel",
    "{2}{U}",
    "Artifact Creature — Robot",
    "3/2",
    "Whenever this creature becomes tapped, untap another target permanent. This ability triggers only once each turn."
  ]

def nebulaDragon : CardDef :=
  fromOracle [
    "Nebula Dragon",
    "{6}{R}",
    "Creature — Dragon",
    "4/4",
    "Flying",
    "When this creature enters, it deals 3 damage to any target."
  ]

def novaHellkite : CardDef :=
  fromOracle [
    "Nova Hellkite",
    "{3}{R}{R}",
    "Creature — Dragon",
    "4/5",
    "Flying, haste",
    "When this creature enters, it deals 1 damage to target creature an opponent controls.",
    "Warp {2}{R} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def nutrientBlock : CardDef :=
  fromOracle [
    "Nutrient Block",
    "{1}",
    "Artifact — Food",
    "Indestructible (Effects that say \"destroy\" don't destroy this artifact.)",
    "{2}, {T}, Sacrifice this artifact: You gain 3 life.",
    "When this artifact is put into a graveyard from the battlefield, draw a card."
  ]

def orbitalPlunge : CardDef :=
  fromOracle [
    "Orbital Plunge",
    "{3}{R}",
    "Sorcery",
    "Orbital Plunge deals 6 damage to target creature. If excess damage was dealt this way, create a Lander token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")"
  ]

def oreplatePangolin : CardDef :=
  fromOracle [
    "Oreplate Pangolin",
    "{1}{R}",
    "Artifact Creature — Robot Pangolin",
    "2/2",
    "Whenever another artifact you control enters, you may pay {1}. If you do, put a +1/+1 counter on this creature."
  ]

def ouroboroid : CardDef :=
  fromOracle [
    "Ouroboroid",
    "{2}{G}{G}",
    "Creature — Plant Wurm",
    "1/3",
    "At the beginning of combat on your turn, put X +1/+1 counters on each creature you control, where X is this creature's power."
  ]

def painForAll : CardDef :=
  fromOracle [
    "Pain for All",
    "{2}{R}",
    "Enchantment — Aura",
    "Enchant creature you control",
    "When this Aura enters, enchanted creature deals damage equal to its power to any other target.",
    "Whenever enchanted creature is dealt damage, it deals that much damage to each opponent."
  ]

def perigeeBeckoner : CardDef :=
  fromOracle [
    "Perigee Beckoner",
    "{4}{B}",
    "Creature — Horror",
    "4/5",
    "When this creature enters, until end of turn, another target creature you control gets +2/+0 and gains \"When this creature dies, return it to the battlefield tapped under its owner's control.\"",
    "Warp {1}{B} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def pinnacleEmissary : CardDef :=
  fromOracle [
    "Pinnacle Emissary",
    "{1}{U}{R}",
    "Artifact Creature — Robot",
    "3/3",
    "Whenever you cast an artifact spell, create a 1/1 colorless Drone artifact creature token with flying and \"This token can block only creatures with flying.\"",
    "Warp {U/R} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def pinnacleKillShip : CardDef :=
  fromOracle [
    "Pinnacle Kill-Ship",
    "{7}",
    "Artifact — Spacecraft",
    "When this Spacecraft enters, it deals 10 damage to up to one target creature.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 7+.)",
    "7+ | [7/7] Flying"
  ]

def pinnacleStarcage : CardDef :=
  fromOracle [
    "Pinnacle Starcage",
    "{1}{W}{W}",
    "Artifact",
    "When this artifact enters, exile all artifacts and creatures with mana value 2 or less until this artifact leaves the battlefield.",
    "{6}{W}{W}: Put each card exiled with this artifact into its owner's graveyard, then create a 2/2 colorless Robot artifact creature token for each card put into a graveyard this way. Sacrifice this artifact."
  ]

def plasmaBolt : CardDef :=
  fromOracle [
    "Plasma Bolt",
    "{R}",
    "Sorcery",
    "Plasma Bolt deals 2 damage to any target.",
    "Void — Plasma Bolt deals 3 damage instead if a nonland permanent left the battlefield this turn or a spell was warped this turn."
  ]

def possibilityTechnician : CardDef :=
  fromOracle [
    "Possibility Technician",
    "{2}{R}",
    "Creature — Kavu Artificer",
    "3/3",
    "Whenever this creature or another Kavu you control enters, exile the top card of your library. For as long as that card remains exiled, you may play it if you control a Kavu.",
    "Warp {1}{R} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def pullThroughTheWeft : CardDef :=
  fromOracle [
    "Pull Through the Weft",
    "{3}{G}{G}",
    "Sorcery",
    "Return up to two target nonland permanent cards from your graveyard to your hand, then return up to two target land cards from your graveyard to the battlefield tapped."
  ]

def pulsarSquadronAce : CardDef :=
  fromOracle [
    "Pulsar Squadron Ace",
    "{1}{W}",
    "Creature — Human Pilot",
    "1/2",
    "When this creature enters, look at the top five cards of your library. You may reveal a Spacecraft card from among them and put it into your hand. Put the rest on the bottom of your library in a random order. If you didn't put a card into your hand this way, put a +1/+1 counter on this creature."
  ]

def quantumRiddler : CardDef :=
  fromOracle [
    "Quantum Riddler",
    "{3}{U}{U}",
    "Creature — Sphinx",
    "4/6",
    "Flying",
    "When this creature enters, draw a card.",
    "As long as you have one or fewer cards in hand, if you would draw one or more cards, you draw that many cards plus one instead.",
    "Warp {1}{U}"
  ]

def radiantStrike : CardDef :=
  fromOracle [
    "Radiant Strike",
    "{3}{W}",
    "Instant",
    "Destroy target artifact or tapped creature. You gain 3 life."
  ]

def ragostDeftGastronaut : CardDef :=
  fromOracle [
    "Ragost, Deft Gastronaut",
    "{R}{W}",
    "Legendary Creature — Lobster Citizen",
    "2/2",
    "Artifacts you control are Foods in addition to their other types and have \"{2}, {T}, Sacrifice this artifact: You gain 3 life.\"",
    "{1}, {T}, Sacrifice a Food: Ragost deals 3 damage to each opponent.",
    "At the beginning of each end step, if you gained life this turn, untap Ragost."
  ]

def raybladeTrooper : CardDef :=
  fromOracle [
    "Rayblade Trooper",
    "{2}{W}",
    "Creature — Human Soldier",
    "2/2",
    "When this creature enters, put a +1/+1 counter on target creature you control.",
    "Whenever a nontoken creature you control with a +1/+1 counter on it dies, create a 1/1 white Human Soldier creature token.",
    "Warp {1}{W} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def redTigerMechan : CardDef :=
  fromOracle [
    "Red Tiger Mechan",
    "{3}{R}",
    "Artifact Creature — Robot Cat",
    "3/3",
    "Haste",
    "Warp {1}{R} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def remnantElemental : CardDef :=
  fromOracle [
    "Remnant Elemental",
    "{1}{R}",
    "Creature — Elemental",
    "0/4",
    "Reach",
    "Landfall — Whenever a land you control enters, this creature gets +2/+0 until end of turn."
  ]

def requiemMonolith : CardDef :=
  fromOracle [
    "Requiem Monolith",
    "{2}{B}",
    "Artifact",
    "{T}: Until end of turn, target creature gains \"Whenever this creature is dealt damage, you draw that many cards and lose that much life.\" That creature's controller may have this artifact deal 1 damage to it. Activate only as a sorcery."
  ]

def rerouteSystems : CardDef :=
  fromOracle [
    "Reroute Systems",
    "{W}",
    "Instant",
    "Choose one —",
    "• Target artifact or creature gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)",
    "• Reroute Systems deals 2 damage to target tapped creature."
  ]

def rescueSkiff : CardDef :=
  fromOracle [
    "Rescue Skiff",
    "{5}{W}",
    "Artifact — Spacecraft",
    "When this Spacecraft enters, return target creature or enchantment card from your graveyard to the battlefield.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 10+.)",
    "10+ | [5/6] Flying"
  ]

def rigForWar : CardDef :=
  fromOracle [
    "Rig for War",
    "{1}{R}",
    "Instant",
    "Target creature gets +3/+0 and gains reach and first strike until end of turn."
  ]

def rovingActuator : CardDef :=
  fromOracle [
    "Roving Actuator",
    "{3}{R}",
    "Artifact Creature — Robot",
    "3/4",
    "Void — When this creature enters, if a nonland permanent left the battlefield this turn or a spell was warped this turn, exile up to one target instant or sorcery card with mana value 2 or less from your graveyard. Copy it. You may cast the copy without paying its mana cost."
  ]

def ruinousRampage : CardDef :=
  fromOracle [
    "Ruinous Rampage",
    "{1}{R}{R}",
    "Sorcery",
    "Choose one —",
    "• Ruinous Rampage deals 3 damage to each opponent.",
    "• Exile all artifacts with mana value 3 or less."
  ]

def rustHarvester : CardDef :=
  fromOracle [
    "Rust Harvester",
    "{R}",
    "Artifact Creature — Robot",
    "1/1",
    "Menace",
    "{2}, {T}, Exile an artifact card from your graveyard: Put a +1/+1 counter on this creature, then it deals damage equal to its power to any target."
  ]

def samisCuriosity : CardDef :=
  fromOracle [
    "Sami's Curiosity",
    "{G}",
    "Sorcery",
    "You gain 2 life. Create a Lander token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")"
  ]

def samiShipsEngineer : CardDef :=
  fromOracle [
    "Sami, Ship's Engineer",
    "{2}{R}{W}",
    "Legendary Creature — Human Artificer",
    "2/4",
    "At the beginning of your end step, if you control two or more tapped creatures, create a tapped 2/2 colorless Robot artifact creature token."
  ]

def samiWildcatCaptain : CardDef :=
  fromOracle [
    "Sami, Wildcat Captain",
    "{4}{R}{W}",
    "Legendary Creature — Human Artificer Rogue",
    "4/4",
    "Double strike, vigilance",
    "Spells you cast have affinity for artifacts. (They cost {1} less to cast for each artifact you control.)"
  ]

def scourForScrap : CardDef :=
  fromOracle [
    "Scour for Scrap",
    "{3}{U}",
    "Instant",
    "Choose one or both —",
    "• Search your library for an artifact card, reveal it, put it into your hand, then shuffle.",
    "• Return target artifact card from your graveyard to your hand."
  ]

def scoutForSurvivors : CardDef :=
  fromOracle [
    "Scout for Survivors",
    "{2}{W}",
    "Sorcery",
    "Return up to three target creature cards with total mana value 3 or less from your graveyard to the battlefield. Put a +1/+1 counter on each of them."
  ]

def scroungeForEternity : CardDef :=
  fromOracle [
    "Scrounge for Eternity",
    "{2}{B}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice an artifact or creature.",
    "Return target creature or Spacecraft card with mana value 5 or less from your graveyard to the battlefield. Then create a Lander token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")"
  ]

def seamRip : CardDef :=
  fromOracle [
    "Seam Rip",
    "{W}",
    "Enchantment",
    "When this enchantment enters, exile target nonland permanent an opponent controls with mana value 2 or less until this enchantment leaves the battlefield."
  ]

def secludedStarforge : CardDef :=
  fromOracle [
    "Secluded Starforge",
    "Land",
    "{T}: Add {C}.",
    "{2}, {T}, Tap X untapped artifacts you control: Target creature gets +X/+0 until end of turn. Activate only as a sorcery.",
    "{5}, {T}: Create a 2/2 colorless Robot artifact creature token."
  ]

def seedshipAgrarian : CardDef :=
  fromOracle [
    "Seedship Agrarian",
    "{3}{G}",
    "Creature — Insect Scientist",
    "3/3",
    "Whenever this creature becomes tapped, create a Lander token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")",
    "Landfall — Whenever a land you control enters, put a +1/+1 counter on this creature."
  ]

def seedshipBroodtender : CardDef :=
  fromOracle [
    "Seedship Broodtender",
    "{B}{G}",
    "Creature — Insect Citizen",
    "2/3",
    "When this creature enters, mill three cards. (Put the top three cards of your library into your graveyard.)",
    "{3}{B}{G}, Sacrifice this creature: Return target creature or Spacecraft card from your graveyard to the battlefield. Activate only as a sorcery."
  ]

def seedshipImpact : CardDef :=
  fromOracle [
    "Seedship Impact",
    "{1}{G}",
    "Instant",
    "Destroy target artifact or enchantment. If its mana value was 2 or less, create a Lander token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")"
  ]

def selfcraftMechan : CardDef :=
  fromOracle [
    "Selfcraft Mechan",
    "{3}{U}",
    "Artifact Creature — Robot Artificer",
    "3/4",
    "When this creature enters, you may sacrifice an artifact. When you do, put a +1/+1 counter on target creature and draw a card."
  ]

def shatteredWings : CardDef :=
  fromOracle [
    "Shattered Wings",
    "{2}{G}",
    "Sorcery",
    "Destroy target artifact, enchantment, or creature with flying. Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def singularityRupture : CardDef :=
  fromOracle [
    "Singularity Rupture",
    "{3}{U}{B}{B}",
    "Sorcery",
    "Destroy all creatures, then any number of target players each mill half their library, rounded down."
  ]

def sinisterCryologist : CardDef :=
  fromOracle [
    "Sinister Cryologist",
    "{2}{U}",
    "Creature — Jellyfish Wizard",
    "2/3",
    "When this creature enters, target creature an opponent controls gets -3/-0 until end of turn.",
    "Warp {U} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def skystinger : CardDef :=
  fromOracle [
    "Skystinger",
    "{2}{G}",
    "Creature — Insect Warrior",
    "3/3",
    "Reach",
    "Whenever this creature blocks a creature with flying, this creature gets +5/+0 until end of turn."
  ]

def slagdrillScrapper : CardDef :=
  fromOracle [
    "Slagdrill Scrapper",
    "{R}",
    "Artifact Creature — Robot Scout",
    "1/2",
    "{2}, {T}, Sacrifice another artifact or land: Draw a card."
  ]

def sledgeClassSeedship : CardDef :=
  fromOracle [
    "Sledge-Class Seedship",
    "{2}{G}",
    "Artifact — Spacecraft",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 7+.)",
    "7+ | [4/5] Flying",
    "Whenever this Spacecraft attacks, you may put a creature card from your hand onto the battlefield."
  ]

def sotheraTheSupervoid : CardDef :=
  fromOracle [
    "Sothera, the Supervoid",
    "{2}{B}{B}",
    "Legendary Enchantment",
    "Whenever a creature you control dies, each opponent chooses a creature they control and exiles it.",
    "At the beginning of your end step, if a player controls no creatures, sacrifice Sothera, then put a creature card exiled with it onto the battlefield under your control with two additional +1/+1 counters on it."
  ]

def spaceTimeAnomaly : CardDef :=
  fromOracle [
    "Space-Time Anomaly",
    "{2}{W}{U}",
    "Sorcery",
    "Target player mills cards equal to your life total."
  ]

def specimenFreighter : CardDef :=
  fromOracle [
    "Specimen Freighter",
    "{5}{U}",
    "Artifact — Spacecraft",
    "When this Spacecraft enters, return up to two target non-Spacecraft creatures to their owners' hands.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 9+.)",
    "9+ | [4/7] Flying",
    "Whenever this Spacecraft attacks, defending player mills four cards."
  ]

def squiresLightblade : CardDef :=
  fromOracle [
    "Squire's Lightblade",
    "{W}",
    "Artifact — Equipment",
    "Flash",
    "When this Equipment enters, attach it to target creature you control. That creature gains first strike until end of turn.",
    "Equipped creature gets +1/+0.",
    "Equip {3}"
  ]

def starbreachWhale : CardDef :=
  fromOracle [
    "Starbreach Whale",
    "{4}{U}",
    "Creature — Whale",
    "3/5",
    "Flying",
    "When this creature enters, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "Warp {1}{U} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def starfieldShepherd : CardDef :=
  fromOracle [
    "Starfield Shepherd",
    "{3}{W}{W}",
    "Creature — Angel",
    "3/2",
    "Flying",
    "When this creature enters, search your library for a basic Plains card or a creature card with mana value 1 or less, reveal it, put it into your hand, then shuffle.",
    "Warp {1}{W} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def starfieldVocalist : CardDef :=
  fromOracle [
    "Starfield Vocalist",
    "{3}{U}",
    "Creature — Human Bard",
    "3/4",
    "If a permanent entering the battlefield causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time.",
    "Warp {1}{U} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def starfighterPilot : CardDef :=
  fromOracle [
    "Starfighter Pilot",
    "{1}{W}",
    "Creature — Human Pilot",
    "2/2",
    "Whenever this creature becomes tapped, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def starportSecurity : CardDef :=
  fromOracle [
    "Starport Security",
    "{W}",
    "Artifact Creature — Robot Soldier",
    "1/1",
    "{3}{W}, {T}: Tap another target creature. This ability costs {2} less to activate if you control a creature with a +1/+1 counter on it."
  ]

def starwinder : CardDef :=
  fromOracle [
    "Starwinder",
    "{5}{U}{U}",
    "Creature — Leviathan",
    "7/7",
    "Whenever a creature you control deals combat damage to a player, you may draw that many cards.",
    "Warp {2}{U}{U} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def stationMonitor : CardDef :=
  fromOracle [
    "Station Monitor",
    "{W}{U}",
    "Creature — Lizard Artificer",
    "2/2",
    "Whenever you cast your second spell each turn, create a 1/1 colorless Drone artifact creature token with flying and \"This token can block only creatures with flying.\""
  ]

def steelswarmOperator : CardDef :=
  fromOracle [
    "Steelswarm Operator",
    "{1}{U}",
    "Artifact Creature — Robot Soldier",
    "1/1",
    "Flying",
    "{T}: Add {U}. Spend this mana only to cast an artifact spell.",
    "{T}: Add {U}{U}. Spend this mana only to activate abilities of artifact sources."
  ]

def sunsetSaboteur : CardDef :=
  fromOracle [
    "Sunset Saboteur",
    "{1}{B}",
    "Creature — Human Rogue",
    "4/1",
    "Menace",
    "Ward-Discard a card.",
    "Whenever this creature attacks, put a +1/+1 counter on target creature an opponent controls."
  ]

def sunstarChaplain : CardDef :=
  fromOracle [
    "Sunstar Chaplain",
    "{1}{W}",
    "Creature — Human Cleric",
    "3/2",
    "At the beginning of your end step, if you control two or more tapped creatures, put a +1/+1 counter on target creature you control.",
    "{2}, Remove a +1/+1 counter from a creature you control: Tap target artifact or creature."
  ]

def sunstarExpansionist : CardDef :=
  fromOracle [
    "Sunstar Expansionist",
    "{1}{W}",
    "Creature — Human Knight",
    "2/3",
    "When this creature enters, if an opponent controls more lands than you, create a Lander token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")",
    "Landfall — Whenever a land you control enters, this creature gets +1/+0 until end of turn."
  ]

def sunstarLightsmith : CardDef :=
  fromOracle [
    "Sunstar Lightsmith",
    "{3}{W}",
    "Creature — Human Artificer",
    "3/3",
    "Whenever you cast your second spell each turn, put a +1/+1 counter on this creature and draw a card."
  ]

def surveyMechan : CardDef :=
  fromOracle [
    "Survey Mechan",
    "{4}",
    "Artifact Creature — Robot",
    "1/3",
    "Flying",
    "Hexproof (This creature can't be the target of spells or abilities your opponents control.)",
    "{10}, Sacrifice this creature: It deals 3 damage to any target. Target player draws three cards and gains 3 life. This ability costs {X} less to activate, where X is the number of differently named lands you control."
  ]

def susurSecundiVoidAltar : CardDef :=
  fromOracle [
    "Susur Secundi, Void Altar",
    "Land — Planet",
    "This land enters tapped.",
    "{T}: Add {B}.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Planet. Station only as a sorcery.)",
    "12+ | {1}{B}, {T}, Pay 2 life, Sacrifice a creature: Draw cards equal to the sacrificed creature's power. Activate only as a sorcery."
  ]

def susurianDirgecraft : CardDef :=
  fromOracle [
    "Susurian Dirgecraft",
    "{4}{B}",
    "Artifact — Spacecraft",
    "When this Spacecraft enters, each opponent sacrifices a nontoken creature of their choice.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 7+.)",
    "7+ | [4/3] Flying"
  ]

def susurianVoidborn : CardDef :=
  fromOracle [
    "Susurian Voidborn",
    "{2}{B}",
    "Creature — Vampire Soldier",
    "2/2",
    "Whenever this creature or another creature or artifact you control dies, target opponent loses 1 life and you gain 1 life.",
    "Warp {B} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def swarmCuller : CardDef :=
  fromOracle [
    "Swarm Culler",
    "{3}{B}",
    "Creature — Insect Warrior",
    "2/4",
    "Flying",
    "Whenever this creature becomes tapped, you may sacrifice another creature or artifact. If you do, draw a card."
  ]

def synthesizerLabship : CardDef :=
  fromOracle [
    "Synthesizer Labship",
    "{U}",
    "Artifact — Spacecraft",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 9+.)",
    "2+ | At the beginning of combat on your turn, up to one other target artifact you control becomes an artifact creature with base power and toughness 2/2 and gains flying until end of turn.",
    "9+ | [4/4] Flying, vigilance"
  ]

def syrVondamSunstarExemplar : CardDef :=
  fromOracle [
    "Syr Vondam, Sunstar Exemplar",
    "{W}{B}",
    "Legendary Creature — Human Knight",
    "2/2",
    "Vigilance, menace",
    "Whenever another creature you control dies or is put into exile, put a +1/+1 counter on Syr Vondam and you gain 1 life.",
    "When Syr Vondam dies or is put into exile while its power is 4 or greater, destroy up to one target nonland permanent."
  ]

def syrVondamTheLucent : CardDef :=
  fromOracle [
    "Syr Vondam, the Lucent",
    "{2}{W}{B}{B}",
    "Legendary Creature — Human Knight",
    "4/4",
    "Deathtouch, lifelink",
    "Whenever Syr Vondam enters or attacks, other creatures you control get +1/+0 and gain deathtouch until end of turn."
  ]

def systemsOverride : CardDef :=
  fromOracle [
    "Systems Override",
    "{2}{R}",
    "Sorcery",
    "Gain control of target artifact or creature until end of turn. Untap that permanent. It gains haste until end of turn. If it's a Spacecraft, put ten charge counters on it. If you do, remove ten charge counters from it at the beginning of the next end step."
  ]

def tannukMemorialEnsign : CardDef :=
  fromOracle [
    "Tannuk, Memorial Ensign",
    "{1}{R}{G}",
    "Legendary Creature — Kavu Pilot",
    "2/4",
    "Landfall — Whenever a land you control enters, Tannuk deals 1 damage to each opponent. If this is the second time this ability has resolved this turn, draw a card."
  ]

def tannukSteadfastSecond : CardDef :=
  fromOracle [
    "Tannuk, Steadfast Second",
    "{2}{R}{R}",
    "Legendary Creature — Kavu Pilot",
    "3/5",
    "Other creatures you control have haste.",
    "Artifact cards and red creature cards in your hand have warp {2}{R}. (You may cast a card from your hand for its warp cost. Exile that permanent at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def tapestryWarden : CardDef :=
  fromOracle [
    "Tapestry Warden",
    "{3}{G}",
    "Artifact Creature — Robot Soldier",
    "3/4",
    "Vigilance",
    "Each creature you control with toughness greater than its power assigns combat damage equal to its toughness rather than its power.",
    "Each creature you control with toughness greater than its power stations permanents using its toughness rather than its power."
  ]

def temporalIntervention : CardDef :=
  fromOracle [
    "Temporal Intervention",
    "{2}{B}",
    "Sorcery",
    "Void — This spell costs {2} less to cast if a nonland permanent left the battlefield this turn or a spell was warped this turn.",
    "Target opponent reveals their hand. You choose a nonland card from it. That player discards that card."
  ]

def terminalVelocity : CardDef :=
  fromOracle [
    "Terminal Velocity",
    "{4}{R}{R}",
    "Sorcery",
    "You may put an artifact or creature card from your hand onto the battlefield. That permanent gains haste, \"When this permanent leaves the battlefield, it deals damage equal to its mana value to each creature,\" and \"At the beginning of your end step, sacrifice this permanent.\""
  ]

def terrapactIntimidator : CardDef :=
  fromOracle [
    "Terrapact Intimidator",
    "{1}{R}",
    "Creature — Kavu Scout",
    "2/1",
    "When this creature enters, target opponent may have you create two Lander tokens. If they don't, put two +1/+1 counters on this creature. (A Lander token is an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")"
  ]

def terrasymbiosis : CardDef :=
  fromOracle [
    "Terrasymbiosis",
    "{2}{G}",
    "Enchantment",
    "Whenever you put one or more +1/+1 counters on a creature you control, you may draw that many cards. Do this only once each turn."
  ]

def territorialBruntar : CardDef :=
  fromOracle [
    "Territorial Bruntar",
    "{4}{R}{R}",
    "Creature — Beast",
    "6/6",
    "Reach",
    "Landfall — Whenever a land you control enters, exile cards from the top of your library until you exile a nonland card. You may cast that card this turn."
  ]

def tezzeretCruelCaptain : CardDef :=
  fromOracle [
    "Tezzeret, Cruel Captain",
    "{3}",
    "Legendary Planeswalker — Tezzeret",
    "Loyalty: 4",
    "Whenever an artifact you control enters, put a loyalty counter on Tezzeret.",
    "0: Untap target artifact or creature. If it's an artifact creature, put a +1/+1 counter on it.",
    "−3: Search your library for an artifact card with mana value 1 or less, reveal it, put it into your hand, then shuffle.",
    "−7: You get an emblem with \"At the beginning of combat on your turn, put three +1/+1 counters on target artifact you control. If it's not a creature, it becomes a 0/0 Robot artifact creature.\""
  ]

def thaumatonTorpedo : CardDef :=
  fromOracle [
    "Thaumaton Torpedo",
    "{1}",
    "Artifact",
    "{6}, {T}, Sacrifice this artifact: Destroy target nonland permanent. This ability costs {3} less to activate if you attacked with a Spacecraft this turn."
  ]

def thawbringer : CardDef :=
  fromOracle [
    "Thawbringer",
    "{2}{G}",
    "Creature — Insect Scout",
    "4/2",
    "When this creature enters or dies, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def theDominionBracelet : CardDef :=
  fromOracle [
    "The Dominion Bracelet",
    "{2}",
    "Legendary Artifact — Equipment",
    "Equipped creature gets +1/+1 and has \"{15}, Exile The Dominion Bracelet: You control target opponent during their next turn. This ability costs {X} less to activate, where X is this creature's power. Activate only as a sorcery.\" (You see all cards that player could see and make all decisions for them.)",
    "Equip {1}"
  ]

def theEndstone : CardDef :=
  fromOracle [
    "The Endstone",
    "{7}",
    "Legendary Artifact",
    "Whenever you play a land or cast a spell, draw a card.",
    "At the beginning of your end step, your life total becomes half your starting life total, rounded up."
  ]

def theEternityElevator : CardDef :=
  fromOracle [
    "The Eternity Elevator",
    "{5}",
    "Legendary Artifact — Spacecraft",
    "{T}: Add {C}{C}{C}.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery.)",
    "20+ | {T}: Add X mana of any one color, where X is the number of charge counters on The Eternity Elevator."
  ]

def theSeriema : CardDef :=
  fromOracle [
    "The Seriema",
    "{1}{W}{W}",
    "Legendary Artifact — Spacecraft",
    "When The Seriema enters, search your library for a legendary creature card, reveal it, put it into your hand, then shuffle.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 7+.)",
    "7+ | [5/5] Flying",
    "Other tapped legendary creatures you control have indestructible."
  ]

def thrummingHivepool : CardDef :=
  fromOracle [
    "Thrumming Hivepool",
    "{6}",
    "Artifact",
    "Affinity for Slivers (This spell costs {1} less to cast for each Sliver you control.)",
    "Slivers you control have double strike and haste.",
    "At the beginning of your upkeep, create two 1/1 colorless Sliver creature tokens."
  ]

def timelineCuller : CardDef :=
  fromOracle [
    "Timeline Culler",
    "{B}{B}",
    "Creature — Drix Warlock",
    "2/2",
    "Haste",
    "You may cast this card from your graveyard using its warp ability.",
    "Warp-{B}, Pay 2 life. (You may cast this card from your hand or graveyard for its warp cost. If you do, exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def tractorBeam : CardDef :=
  fromOracle [
    "Tractor Beam",
    "{2}{U}{U}",
    "Enchantment — Aura",
    "Enchant creature or Spacecraft",
    "When this Aura enters, tap enchanted permanent.",
    "You control enchanted permanent.",
    "Enchanted permanent doesn't untap during its controller's untap step."
  ]

def tragicTrajectory : CardDef :=
  fromOracle [
    "Tragic Trajectory",
    "{B}",
    "Sorcery",
    "Target creature gets -2/-2 until end of turn.",
    "Void — That creature gets -10/-10 until end of turn instead if a nonland permanent left the battlefield this turn or a spell was warped this turn."
  ]

def unravel : CardDef :=
  fromOracle [
    "Unravel",
    "{1}{U}{U}",
    "Instant",
    "Counter target spell. If the amount of mana spent to cast that spell was less than its mana value, you draw a card."
  ]

def uthrosPsionicist : CardDef :=
  fromOracle [
    "Uthros Psionicist",
    "{2}{U}",
    "Creature — Jellyfish Scientist",
    "2/4",
    "The second spell you cast each turn costs {2} less to cast."
  ]

def uthrosScanship : CardDef :=
  fromOracle [
    "Uthros Scanship",
    "{3}{U}",
    "Artifact — Spacecraft",
    "When this Spacecraft enters, draw two cards, then discard a card.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 8+.)",
    "8+ | [4/4] Flying"
  ]

def uthrosTitanicGodcore : CardDef :=
  fromOracle [
    "Uthros, Titanic Godcore",
    "Land — Planet",
    "This land enters tapped.",
    "{T}: Add {U}.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Planet. Station only as a sorcery.)",
    "12+ | {U}, {T}: Add {U} for each artifact you control."
  ]

def vaultguardTrooper : CardDef :=
  fromOracle [
    "Vaultguard Trooper",
    "{4}{R}",
    "Creature — Kavu Soldier",
    "5/5",
    "At the beginning of your end step, if you control two or more tapped creatures, you may discard your hand. If you do, draw two cards."
  ]

def virulentSilencer : CardDef :=
  fromOracle [
    "Virulent Silencer",
    "{3}",
    "Artifact Creature — Robot Assassin",
    "2/3",
    "Whenever a nontoken artifact creature you control deals combat damage to a player, that player gets two poison counters. (A player with ten or more poison counters loses the game.)"
  ]

def virusBeetle : CardDef :=
  fromOracle [
    "Virus Beetle",
    "{1}{B}",
    "Artifact Creature — Insect",
    "1/1",
    "When this creature enters, each opponent discards a card."
  ]

def voidforgedTitan : CardDef :=
  fromOracle [
    "Voidforged Titan",
    "{4}{B}",
    "Artifact Creature — Robot Warrior",
    "5/4",
    "Void — At the beginning of your end step, if a nonland permanent left the battlefield this turn or a spell was warped this turn, you draw a card and lose 1 life."
  ]

def voteOut : CardDef :=
  fromOracle [
    "Vote Out",
    "{3}{B}",
    "Sorcery",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Destroy target creature."
  ]

def warmakerGunship : CardDef :=
  fromOracle [
    "Warmaker Gunship",
    "{2}{R}",
    "Artifact — Spacecraft",
    "When this Spacecraft enters, it deals damage equal to the number of artifacts you control to target creature an opponent controls.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 6+.)",
    "6+ | [4/3] Flying"
  ]

def weaponsManufacturing : CardDef :=
  fromOracle [
    "Weapons Manufacturing",
    "{1}{R}",
    "Enchantment",
    "Whenever a nontoken artifact you control enters, create a colorless artifact token named Munitions with \"When this token leaves the battlefield, it deals 2 damage to any target.\""
  ]

def wedgelightRammer : CardDef :=
  fromOracle [
    "Wedgelight Rammer",
    "{3}{W}",
    "Artifact — Spacecraft",
    "When this Spacecraft enters, create a 2/2 colorless Robot artifact creature token.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 9+.)",
    "9+ | [3/4] Flying, first strike"
  ]

def weftbladeEnhancer : CardDef :=
  fromOracle [
    "Weftblade Enhancer",
    "{5}{W}",
    "Creature — Drix Artificer",
    "3/4",
    "When this creature enters, put a +1/+1 counter on each of up to two target creatures.",
    "Warp {2}{W} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def weftstalkerArdent : CardDef :=
  fromOracle [
    "Weftstalker Ardent",
    "{2}{R}",
    "Creature — Drix Artificer",
    "2/3",
    "Whenever another creature or artifact you control enters, this creature deals 1 damage to each opponent.",
    "Warp {R} (You may cast this card from your hand for its warp cost. Exile this creature at the beginning of the next end step, then you may cast it from exile on a later turn.)"
  ]

def weftwalking : CardDef :=
  fromOracle [
    "Weftwalking",
    "{4}{U}{U}",
    "Enchantment",
    "When this enchantment enters, if you cast it, shuffle your hand and graveyard into your library, then draw seven cards.",
    "The first spell each player casts during each of their turns may be cast without paying its mana cost."
  ]

def wurmwallSweeper : CardDef :=
  fromOracle [
    "Wurmwall Sweeper",
    "{2}",
    "Artifact — Spacecraft",
    "When this Spacecraft enters, surveil 2.",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 4+.)",
    "4+ | [2/2] Flying"
  ]

def xuIfitOsteoharmonist : CardDef :=
  fromOracle [
    "Xu-Ifit, Osteoharmonist",
    "{1}{B}{B}",
    "Legendary Creature — Human Wizard",
    "2/3",
    "{T}: Return target creature card from your graveyard to the battlefield. It's a Skeleton in addition to its other types and has no abilities. Activate only as a sorcery."
  ]

def zealousDisplay : CardDef :=
  fromOracle [
    "Zealous Display",
    "{2}{W}",
    "Instant",
    "Creatures you control get +2/+0 until end of turn. If it's not your turn, untap those creatures."
  ]

def zeroPointBallad : CardDef :=
  fromOracle [
    "Zero Point Ballad",
    "{X}{B}",
    "Sorcery",
    "Destroy all creatures with toughness X or less. You lose X life. If X is 6 or more, return a creature card put into a graveyard this way to the battlefield under your control."
  ]

def zookeeperMechan : CardDef :=
  fromOracle [
    "Zookeeper Mechan",
    "{1}{R}",
    "Artifact Creature — Robot",
    "1/3",
    "{T}: Add {R}.",
    "{6}{R}: Target creature you control gets +4/+0 until end of turn. Activate only as a sorcery."
  ]

/-- Every unique Oracle card in *Edge of Eternities* (EOE). -/
@[irreducible, noinline] def edgeOfEternitiesCards : Array CardDef := #[
  adagiaWindsweptBastion,
  allFatesScroll,
  allFatesStalker,
  alpharaelDreamingAcolyte,
  alpharaelStonechosen,
  annul,
  anticausalVestige,
  archenemysCharm,
  astelliReclaimer,
  atmosphericGreenhouse,
  atomicMicrosizer,
  auxiliaryBoosters,
  banishingLight,
  beamsawProspector,
  beyondTheQuiet,
  bioengineeredFuture,
  biomechanEngineer,
  biosynthicBurst,
  biotechSpecialist,
  bladeOfTheSwarm,
  bloomingStinger,
  bombard,
  breedingPool,
  brightspearZealot,
  broodguardElite,
  bygoneColossus,
  cerebralDownload,
  choraleOfTheVoid,
  chromeCompanion,
  closeEncounter,
  cloudsculptTechnician,
  codecrackerHound,
  cometCrawler,
  commandBridge,
  consultTheStarCharts,
  cosmogoyf,
  cosmograndZenith,
  cryogenRelic,
  cryoshatter,
  cutPropulsion,
  darkEndurance,
  dauntlessScrapbot,
  dawnsireSunstarDreadnought,
  dawnstrikeVanguard,
  debrisFieldCrusher,
  decodeTransmissions,
  depressurize,
  desculptingBlast,
  devastatingOnslaught,
  diplomaticRelations,
  divertDisaster,
  dockworkerDrone,
  drillTooDeep,
  drixFatemaker,
  dualSunAdepts,
  dualSunTechnique,
  dubiousDelicacy,
  dyadrineSynthesisAmalgam,
  edgeRover,
  elegyAcolyte,
  embraceOblivion,
  emergencyEject,
  emissaryEscort,
  entropicBattlecruiser,
  eumidianTerrabotanist,
  eusocialEngineering,
  evendoWakingHaven,
  exaltedSunborn,
  exosuitSavior,
  extinguisherBattleship,
  fallersFaithful,
  famishedWorldsire,
  fellGravship,
  flightDeckCoordinator,
  focusFire,
  forest,
  frenziedBaloth,
  frontlineWarRager,
  fullBore,
  fungalColossus,
  galacticWayfarer,
  galvanizingSawship,
  genePollinator,
  genemorphImago,
  germinatingWurm,
  gigastormTitan,
  glacierGodmaw,
  godlessShrine,
  gravbladeHeavy,
  gravkill,
  gravpackMonoist,
  haliyaAscendantCadet,
  haliyaGuidedByLight,
  hardlightContainment,
  harmoniousGrovestrider,
  hemosymbicMite,
  honor,
  honoredKnightCaptain,
  hullcarver,
  hylderblade,
  hymnOfTheFaller,
  icecaveCrasher,
  icetillExplorer,
  illvoiGaleblade,
  illvoiInfiltrator,
  illvoiLightJammer,
  illvoiOperative,
  infiniteGuidelineStation,
  insatiableSkittermaw,
  interceptorMechan,
  intrepidTenderfoot,
  invasiveManeuvers,
  island,
  kavLandseeker,
  kavaronHarrier,
  kavaronSkywarden,
  kavaronTurbodrone,
  kavaronMemorialWorld,
  knightLuminary,
  larvalScoutlander,
  lashwhipPredator,
  lightlessEvangel,
  lightstallInquisitor,
  lithobraking,
  loadingZone,
  lostInSpace,
  lumenClassFrigate,
  luxknightBreacher,
  mechanAssembler,
  mechanNavigator,
  mechanShieldmate,
  mechanozoa,
  meldedMoxite,
  meltstriderEulogist,
  meltstridersGear,
  meltstridersResolve,
  memorialTeamLeader,
  memorialVault,
  mentalModulation,
  mightformHarmonizer,
  mmmenonUthrosExile,
  mmmenonTheRightHand,
  molecularModifier,
  monoistCircuitFeeder,
  monoistSentry,
  moonlitMeditation,
  mountain,
  mouthOfTheStorm,
  mutinousMassacre,
  nanoformSentinel,
  nebulaDragon,
  novaHellkite,
  nutrientBlock,
  orbitalPlunge,
  oreplatePangolin,
  ouroboroid,
  painForAll,
  perigeeBeckoner,
  pinnacleEmissary,
  pinnacleKillShip,
  pinnacleStarcage,
  plains,
  plasmaBolt,
  possibilityTechnician,
  pullThroughTheWeft,
  pulsarSquadronAce,
  quantumRiddler,
  radiantStrike,
  ragostDeftGastronaut,
  raybladeTrooper,
  redTigerMechan,
  remnantElemental,
  requiemMonolith,
  rerouteSystems,
  rescueSkiff,
  rigForWar,
  rovingActuator,
  ruinousRampage,
  rustHarvester,
  sacredFoundry,
  samisCuriosity,
  samiShipsEngineer,
  samiWildcatCaptain,
  scourForScrap,
  scoutForSurvivors,
  scroungeForEternity,
  seamRip,
  secludedStarforge,
  seedshipAgrarian,
  seedshipBroodtender,
  seedshipImpact,
  selfcraftMechan,
  shatteredWings,
  singularityRupture,
  sinisterCryologist,
  skystinger,
  slagdrillScrapper,
  sledgeClassSeedship,
  sotheraTheSupervoid,
  spaceTimeAnomaly,
  specimenFreighter,
  squiresLightblade,
  starbreachWhale,
  starfieldShepherd,
  starfieldVocalist,
  starfighterPilot,
  starportSecurity,
  starwinder,
  stationMonitor,
  steelswarmOperator,
  stompingGround,
  sunsetSaboteur,
  sunstarChaplain,
  sunstarExpansionist,
  sunstarLightsmith,
  surveyMechan,
  susurSecundiVoidAltar,
  susurianDirgecraft,
  susurianVoidborn,
  swamp,
  swarmCuller,
  synthesizerLabship,
  syrVondamSunstarExemplar,
  syrVondamTheLucent,
  systemsOverride,
  tannukMemorialEnsign,
  tannukSteadfastSecond,
  tapestryWarden,
  temporalIntervention,
  terminalVelocity,
  terrapactIntimidator,
  terrasymbiosis,
  territorialBruntar,
  tezzeretCruelCaptain,
  thaumatonTorpedo,
  thawbringer,
  theDominionBracelet,
  theEndstone,
  theEternityElevator,
  theSeriema,
  thrummingHivepool,
  timelineCuller,
  tractorBeam,
  tragicTrajectory,
  umbralCollarZealot,
  unravel,
  uthrosPsionicist,
  uthrosScanship,
  uthrosTitanicGodcore,
  vaultguardTrooper,
  virulentSilencer,
  virusBeetle,
  voidforgedTitan,
  voteOut,
  warmakerGunship,
  wateryGrave,
  weaponsManufacturing,
  wedgelightRammer,
  weftbladeEnhancer,
  weftstalkerArdent,
  weftwalking,
  wurmwallSweeper,
  xuIfitOsteoharmonist,
  zealousDisplay,
  zeroPointBallad,
  zookeeperMechan
]

end Mtg.Engine.Catalog
