import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Aetherdrift catalog

Oracle characteristics for every unique playable card in
*Aetherdrift* (DFT). Each new card is defined by its official Gatherer
Oracle text, and every rules line is modeled: no card keeps a line as printed
text. Reprints already defined in earlier catalog modules (the five basic lands,
`Bloodfell Caves`, `Bloodghast`, `Blossoming Sands`, `Dismal Backwater`, `Jungle Hollow`, `Lightning Strike`, `Locust Spray`, `Rugged Highlands`, `Scoured Barrens`, `Spell Pierce`, `Stock Up`, `Swiftwater Cliffs`, `Thornwood Falls`, `Tranquil Cove`, and `Wind-Scarred Crag`) are reused directly.

Source: Gatherer set `DFT` (https://gatherer.wizards.com/sets/DFT; 543 English
printings deduplicating to 276 unique playable Oracle cards). When Scryfall
does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aatchikEmeraldRadian : CardDef :=
  fromOracle [
    "Aatchik, Emerald Radian",
    "{3}{B}{B}{G}",
    "Legendary Creature — Insect Druid",
    "3/3",
    "When Aatchik enters, create a 1/1 green Insect creature token for each artifact and/or creature card in your graveyard.",
    "Whenever another Insect you control dies, put a +1/+1 counter on Aatchik. Each opponent loses 1 life."
  ]

def adrenalineJockey : CardDef :=
  fromOracle [
    "Adrenaline Jockey",
    "{2}{R}",
    "Creature — Minotaur Pilot",
    "3/3",
    "Whenever a player casts a spell, if it's not their turn, this creature deals 4 damage to them.",
    "Whenever you activate an exhaust ability, put a +1/+1 counter on this creature."
  ]

def aetherSyphon : CardDef :=
  fromOracle [
    "Aether Syphon",
    "{1}{U}{U}",
    "Artifact",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "{2}, {T}: Draw a card.",
    "Max speed — Whenever you draw a card, each opponent mills two cards. (Each opponent puts the top two cards of their library into their graveyard.)"
  ]

def aetherjacket : CardDef :=
  fromOracle [
    "Aetherjacket",
    "{3}",
    "Artifact Creature — Thopter",
    "2/1",
    "Flying, vigilance",
    "{2}, {T}, Sacrifice this creature: Destroy another target artifact. Activate only as a sorcery."
  ]

def afterburnerExpert : CardDef :=
  fromOracle [
    "Afterburner Expert",
    "{2}{G}",
    "Creature — Goblin Artificer",
    "4/2",
    "Exhaust — {2}{G}{G}: Put two +1/+1 counters on this creature. (Activate each exhaust ability only once.)",
    "Whenever you activate an exhaust ability, return this card from your graveyard to the battlefield."
  ]

def agonasaurRex : CardDef :=
  fromOracle [
    "Agonasaur Rex",
    "{3}{G}{G}",
    "Creature — Dinosaur",
    "8/8",
    "Trample",
    "Cycling {2}{G} ({2}{G}, Discard this card: Draw a card.)",
    "When you cycle this card, put two +1/+1 counters on up to one target creature or Vehicle. It gains trample and indestructible until end of turn."
  ]

def airResponseUnit : CardDef :=
  fromOracle [
    "Air Response Unit",
    "{2}{W}",
    "Artifact — Vehicle",
    "3/3",
    "Flying, vigilance",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def alacrianArmory : CardDef :=
  fromOracle [
    "Alacrian Armory",
    "{3}{W}",
    "Artifact",
    "Creatures you control get +0/+1 and have vigilance.",
    "At the beginning of combat on your turn, choose up to one target Mount or Vehicle you control. Until end of turn, that permanent becomes saddled if it's a Mount and becomes an artifact creature if it's a Vehicle."
  ]

def alacrianJaguar : CardDef :=
  fromOracle [
    "Alacrian Jaguar",
    "{4}{G}",
    "Creature — Cat Mount",
    "4/4",
    "Vigilance",
    "Whenever this creature attacks while saddled, it gets +2/+2 until end of turn.",
    "Saddle 1 (Tap any number of other creatures you control with total power 1 or more: This Mount becomes saddled until end of turn. Saddle only as a sorcery.)"
  ]

def amonkhetRaceway : CardDef :=
  fromOracle [
    "Amonkhet Raceway",
    "Land",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "{T}: Add {C}.",
    "Max speed — {T}: Target creature gains haste until end of turn."
  ]

def ancientVendetta : CardDef :=
  fromOracle [
    "Ancient Vendetta",
    "{3}{B}",
    "Sorcery",
    "Choose a card name. Search target opponent's graveyard, hand, and library for up to four cards with that name and exile them. Then that player shuffles."
  ]

def apocalypseRunner : CardDef :=
  fromOracle [
    "Apocalypse Runner",
    "{2}{B}{R}",
    "Artifact — Vehicle",
    "6/5",
    "{T}: Target creature you control with power 2 or less gains lifelink until end of turn and can't be blocked this turn.",
    "Crew 3 (Tap any number of creatures you control with total power 3 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def autarchMammoth : CardDef :=
  fromOracle [
    "Autarch Mammoth",
    "{4}{G}{G}",
    "Creature — Elephant Mount",
    "5/5",
    "When this creature enters and whenever it attacks while saddled, create a 3/3 green Elephant creature token.",
    "Saddle 5 (Tap any number of other creatures you control with total power 5 or more: This Mount becomes saddled until end of turn. Saddle only as a sorcery.)"
  ]

def avishkarRaceway : CardDef :=
  fromOracle [
    "Avishkar Raceway",
    "Land",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "{T}: Add {C}.",
    "Max speed — {3}, {T}, Discard a card: Draw a card."
  ]

def backOnTrack : CardDef :=
  fromOracle [
    "Back on Track",
    "{4}{B}",
    "Sorcery",
    "Return target creature or Vehicle card from your graveyard to the battlefield. Create a 1/1 colorless Pilot creature token with \"This token saddles Mounts and crews Vehicles as though its power were 2 greater.\""
  ]

def basriTomorrowsChampion : CardDef :=
  fromOracle [
    "Basri, Tomorrow's Champion",
    "{W}",
    "Legendary Creature — Human Knight",
    "2/1",
    "{W}, {T}, Exert Basri: Create a 1/1 white Cat creature token with lifelink. (An exerted creature won't untap during your next untap step.)",
    "Cycling {2}{W} ({2}{W}, Discard this card: Draw a card.)",
    "When you cycle this card, Cats you control gain hexproof and indestructible until end of turn."
  ]

def beastriderVanguard : CardDef :=
  fromOracle [
    "Beastrider Vanguard",
    "{1}{G}",
    "Creature — Human Knight",
    "2/2",
    "{4}{G}: Look at the top three cards of your library. You may reveal a permanent card from among them and put it into your hand. Put the rest on the bottom of your library in any order."
  ]

def bestowGreatness : CardDef :=
  fromOracle [
    "Bestow Greatness",
    "{2}{G}",
    "Instant",
    "Target creature gets +4/+4 and gains trample until end of turn."
  ]

def bleachboneVerge : CardDef :=
  fromOracle [
    "Bleachbone Verge",
    "Land",
    "{T}: Add {B}.",
    "{T}: Add {W}. Activate only if you control a Plains or a Swamp."
  ]

def boomScholar : CardDef :=
  fromOracle [
    "Boom Scholar",
    "{1}{R}{G}",
    "Creature — Goblin Advisor",
    "3/3",
    "Exhaust abilities of other permanents you control cost {2} less to activate.",
    "Exhaust — {4}{R}{G}: Creatures and Vehicles you control gain trample until end of turn. Put two +1/+1 counters on this creature. (Activate each exhaust ability only once.)"
  ]

def boommobile : CardDef :=
  fromOracle [
    "Boommobile",
    "{2}{R}{R}",
    "Artifact — Vehicle",
    "5/5",
    "When this Vehicle enters, add four mana of any one color. Spend this mana only to activate abilities.",
    "Exhaust — {X}{2}{R}: This Vehicle deals X damage to any target. Put a +1/+1 counter on this Vehicle. (Activate each exhaust ability only once.)",
    "Crew 2"
  ]

def boostedSloop : CardDef :=
  fromOracle [
    "Boosted Sloop",
    "{1}{U}{R}",
    "Artifact — Vehicle",
    "3/3",
    "Menace",
    "Whenever you attack, draw a card, then discard a card.",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def bounceOff : CardDef :=
  fromOracle [
    "Bounce Off",
    "{U}",
    "Instant",
    "Return target creature or Vehicle to its owner's hand."
  ]

def brightfieldGlider : CardDef :=
  fromOracle [
    "Brightfield Glider",
    "{W}",
    "Creature — Possum Mount",
    "1/1",
    "Vigilance",
    "Whenever this creature attacks while saddled, it gets +1/+2 and gains flying until end of turn.",
    "Saddle 3 (Tap any number of other creatures you control with total power 3 or more: This Mount becomes saddled until end of turn. Saddle only as a sorcery.)"
  ]

def brightfieldMustang : CardDef :=
  fromOracle [
    "Brightfield Mustang",
    "{3}{W}",
    "Creature — Horse Mount",
    "3/3",
    "Whenever this creature attacks while saddled, untap it and put a +1/+1 counter on it.",
    "Saddle 1 (Tap any number of other creatures you control with total power 1 or more: This Mount becomes saddled until end of turn. Saddle only as a sorcery.)"
  ]

def brightglassGearhulk : CardDef :=
  fromOracle [
    "Brightglass Gearhulk",
    "{G}{G}{W}{W}",
    "Artifact Creature — Construct",
    "4/4",
    "First strike, trample",
    "When this creature enters, you may search your library for up to two artifact, creature, and/or enchantment cards with mana value 1 or less, reveal them, put them into your hand, then shuffle."
  ]

def broadcastRambler : CardDef :=
  fromOracle [
    "Broadcast Rambler",
    "{4}{W}",
    "Artifact — Vehicle",
    "5/4",
    "When this Vehicle enters, create a 1/1 colorless Thopter artifact creature token with flying.",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def broadsideBarrage : CardDef :=
  fromOracle [
    "Broadside Barrage",
    "{1}{U}{R}",
    "Instant",
    "Broadside Barrage deals 5 damage to target creature or planeswalker. Draw a card, then discard a card."
  ]

def brokenWings : CardDef :=
  fromOracle [
    "Broken Wings",
    "{2}{G}",
    "Instant",
    "Destroy target artifact, enchantment, or creature with flying."
  ]

def broodheartEngine : CardDef :=
  fromOracle [
    "Broodheart Engine",
    "{B}{G}",
    "Artifact",
    "At the beginning of your upkeep, surveil 1.",
    "{2}{B}{G}, {T}, Sacrifice this artifact: Return target creature or Vehicle card from your graveyard to the battlefield. Activate only as a sorcery."
  ]

def bulwarkOx : CardDef :=
  fromOracle [
    "Bulwark Ox",
    "{1}{W}",
    "Creature — Ox Mount",
    "2/2",
    "Whenever this creature attacks while saddled, put a +1/+1 counter on target creature.",
    "Sacrifice this creature: Creatures you control with counters on them gain hexproof and indestructible until end of turn.",
    "Saddle 1 (Tap any number of other creatures you control with total power 1 or more: This Mount becomes saddled until end of turn. Saddle only as a sorcery.)"
  ]

def burnerRocket : CardDef :=
  fromOracle [
    "Burner Rocket",
    "{1}{R}",
    "Artifact — Vehicle",
    "3/1",
    "Flash",
    "When this Vehicle enters, target creature you control gets +2/+0 and gains trample until end of turn.",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def burnoutBashtronaut : CardDef :=
  fromOracle [
    "Burnout Bashtronaut",
    "{R}",
    "Creature — Goblin Warrior",
    "1/1",
    "Menace",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "{2}: This creature gets +1/+0 until end of turn.",
    "Max speed — This creature has double strike."
  ]

def caelornaCoralTyrant : CardDef :=
  fromOracle [
    "Caelorna, Coral Tyrant",
    "{1}{U}",
    "Legendary Creature — Octopus",
    "0/8"
  ]

def cameraLauncher : CardDef :=
  fromOracle [
    "Camera Launcher",
    "{3}",
    "Artifact Creature — Construct",
    "2/2",
    "Exhaust — {3}: Put a +1/+1 counter on this creature. Create a 1/1 colorless Thopter artifact creature token with flying. (Activate each exhaust ability only once.)"
  ]

def canyonVaulter : CardDef :=
  fromOracle [
    "Canyon Vaulter",
    "{1}{W}",
    "Creature — Kor Pilot",
    "3/1",
    "Whenever this creature saddles a Mount or crews a Vehicle during your main phase, that Mount or Vehicle gains flying until end of turn."
  ]

def captainHowlerSeaScourge : CardDef :=
  fromOracle [
    "Captain Howler, Sea Scourge",
    "{2}{U}{R}",
    "Legendary Creature — Shark Pirate",
    "5/4",
    "Ward—{2}, Pay 2 life.",
    "Whenever you discard one or more cards, target creature gets +2/+0 until end of turn for each card discarded this way. Whenever that creature deals combat damage to a player this turn, you draw a card."
  ]

def caradoraHeartOfAlacria : CardDef :=
  fromOracle [
    "Caradora, Heart of Alacria",
    "{2}{G}{W}",
    "Legendary Creature — Human Knight",
    "4/2",
    "When Caradora enters, you may search your library for a Mount or Vehicle card, reveal it, put it into your hand, then shuffle.",
    "If one or more +1/+1 counters would be put on a creature or Vehicle you control, that many plus one +1/+1 counters are put on it instead."
  ]

def carrionCruiser : CardDef :=
  fromOracle [
    "Carrion Cruiser",
    "{2}{B}",
    "Artifact — Vehicle",
    "3/2",
    "When this Vehicle enters, mill two cards. Then return a creature or Vehicle card from your graveyard to your hand. (To mill two cards, put the top two cards of your library into your graveyard.)",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def chandraSparkHunter : CardDef :=
  fromOracle [
    "Chandra, Spark Hunter",
    "{3}{R}",
    "Legendary Planeswalker — Chandra",
    "Loyalty: 4",
    "At the beginning of combat on your turn, choose up to one target Vehicle you control. Until end of turn, it becomes an artifact creature and gains haste.",
    "+2: You may sacrifice an artifact or discard a card. If you do, draw a card.",
    "0: Create a 3/2 colorless Vehicle artifact token with crew 1.",
    "−7: You get an emblem with \"Whenever an artifact you control enters, this emblem deals 3 damage to any target.\""
  ]

def chitinGravestalker : CardDef :=
  fromOracle [
    "Chitin Gravestalker",
    "{5}{B}",
    "Creature — Insect Warrior",
    "5/4",
    "This spell costs {1} less to cast for each artifact and/or creature card in your graveyard.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def clamorousIronclad : CardDef :=
  fromOracle [
    "Clamorous Ironclad",
    "{3}{R}",
    "Artifact — Vehicle",
    "6/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Crew 3 (Tap any number of creatures you control with total power 3 or more: This Vehicle becomes an artifact creature until end of turn.)",
    "Cycling {R} ({R}, Discard this card: Draw a card.)"
  ]

def cloudspireCaptain : CardDef :=
  fromOracle [
    "Cloudspire Captain",
    "{2}{W}",
    "Creature — Human Pilot",
    "2/3",
    "Mounts and Vehicles you control get +1/+1.",
    "This creature saddles Mounts and crews Vehicles as though its power were 2 greater."
  ]

def cloudspireCoordinator : CardDef :=
  fromOracle [
    "Cloudspire Coordinator",
    "{R}{W}",
    "Creature — Human Pilot",
    "3/1",
    "When this creature enters, scry 2.",
    "{T}: Create X 1/1 colorless Pilot creature tokens, where X is the number of Mounts and/or Vehicles that entered the battlefield under your control this turn. The tokens have \"This token saddles Mounts and crews Vehicles as though its power were 2 greater.\""
  ]

def cloudspireSkycycle : CardDef :=
  fromOracle [
    "Cloudspire Skycycle",
    "{2}{R}{W}",
    "Artifact — Vehicle",
    "2/3",
    "Flying",
    "When this Vehicle enters, distribute two +1/+1 counters among one or two other target Vehicles and/or creatures you control.",
    "Crew 1"
  ]

def coalstokeGearhulk : CardDef :=
  fromOracle [
    "Coalstoke Gearhulk",
    "{1}{B}{B}{R}{R}",
    "Artifact Creature — Construct",
    "5/4",
    "Menace, deathtouch",
    "When this creature enters, put target creature card with mana value 4 or less from a graveyard onto the battlefield under your control with a finality counter on it. That creature gains menace, deathtouch, and haste. At the beginning of your next end step, exile that creature."
  ]

def collisionCourse : CardDef :=
  fromOracle [
    "Collision Course",
    "{1}{W}",
    "Sorcery",
    "Choose one —",
    "• Collision Course deals X damage to target creature, where X is the number of permanents you control that are creatures and/or Vehicles.",
    "• Destroy target artifact."
  ]

def countOnLuck : CardDef :=
  fromOracle [
    "Count on Luck",
    "{R}{R}{R}",
    "Enchantment",
    "At the beginning of your upkeep, exile the top card of your library. You may play that card this turn."
  ]

def countryRoads : CardDef :=
  fromOracle [
    "Country Roads",
    "Land",
    "This land enters tapped unless you control a Mount or Vehicle.",
    "{T}: Add {W}.",
    "{1}{W}, {T}, Sacrifice this land: Create a 1/1 colorless Pilot creature token with \"This token saddles Mounts and crews Vehicles as though its power were 2 greater.\" Activate only as a sorcery."
  ]

def crashAndBurn : CardDef :=
  fromOracle [
    "Crash and Burn",
    "{3}{R}",
    "Instant",
    "Choose one —",
    "• Destroy target Vehicle.",
    "• Crash and Burn deals 6 damage to target creature or planeswalker."
  ]

def cryptcallerChariot : CardDef :=
  fromOracle [
    "Cryptcaller Chariot",
    "{3}{B}",
    "Artifact — Vehicle",
    "5/5",
    "Menace",
    "Whenever you discard one or more cards, create that many tapped 2/2 black Zombie creature tokens.",
    "Crew 2"
  ]

def curseclothWrappings : CardDef :=
  fromOracle [
    "Cursecloth Wrappings",
    "{2}{B}{B}",
    "Artifact",
    "Zombies you control get +1/+1.",
    "{T}: Target creature card in your graveyard gains embalm until end of turn. The embalm cost is equal to its mana cost. (Exile that card and pay its embalm cost: Create a token that's a copy of it, except it's a white Zombie in addition to its other types and has no mana cost. Embalm only as a sorcery.)"
  ]

def darettiRocketeerEngineer : CardDef :=
  fromOracle [
    "Daretti, Rocketeer Engineer",
    "{4}{R}",
    "Legendary Creature — Goblin Artificer",
    "*/5",
    "Daretti's power is equal to the greatest mana value among artifacts you control.",
    "Whenever Daretti enters or attacks, choose target artifact card in your graveyard. You may sacrifice an artifact. If you do, return the chosen card to the battlefield."
  ]

def daringMechanic : CardDef :=
  fromOracle [
    "Daring Mechanic",
    "{2}{W}",
    "Creature — Human Artificer",
    "3/3",
    "{3}{W}: Put a +1/+1 counter on target Mount or Vehicle."
  ]

def deathlessPilot : CardDef :=
  fromOracle [
    "Deathless Pilot",
    "{1}{B}",
    "Creature — Zombie Pilot",
    "2/2",
    "This creature saddles Mounts and crews Vehicles as though its power were 2 greater.",
    "{3}{B}: Return this card from your graveyard to your hand."
  ]

def debrisBeetle : CardDef :=
  fromOracle [
    "Debris Beetle",
    "{2}{B}{G}",
    "Artifact — Vehicle",
    "6/6",
    "Trample",
    "When this Vehicle enters, each opponent loses 3 life and you gain 3 life.",
    "Crew 2"
  ]

def defendTheRider : CardDef :=
  fromOracle [
    "Defend the Rider",
    "{G}",
    "Instant",
    "Choose one —",
    "• Target permanent you control gains hexproof and indestructible until end of turn.",
    "• Create a 1/1 colorless Pilot creature token with \"This token saddles Mounts and crews Vehicles as though its power were 2 greater.\""
  ]

def demonicJunker : CardDef :=
  fromOracle [
    "Demonic Junker",
    "{6}{B}",
    "Artifact — Vehicle",
    "4/3",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)",
    "When this Vehicle enters, for each player, destroy up to one target creature that player controls. If a creature you controlled was destroyed this way, put two +1/+1 counters on this Vehicle.",
    "Crew 2"
  ]

def detentionChariot : CardDef :=
  fromOracle [
    "Detention Chariot",
    "{4}{W}{W}",
    "Artifact — Vehicle",
    "6/6",
    "When this Vehicle enters, exile target artifact or creature an opponent controls until this Vehicle leaves the battlefield.",
    "Crew 3 (Tap any number of creatures you control with total power 3 or more: This Vehicle becomes an artifact creature until end of turn.)",
    "Cycling {W} ({W}, Discard this card: Draw a card.)"
  ]

def districtMascot : CardDef :=
  fromOracle [
    "District Mascot",
    "{G}",
    "Creature — Dog Mount",
    "0/0",
    "This creature enters with a +1/+1 counter on it.",
    "{1}{G}, Remove two +1/+1 counters from this creature: Destroy target artifact.",
    "Whenever this creature attacks while saddled, put a +1/+1 counter on it.",
    "Saddle 1"
  ]

def diversionUnit : CardDef :=
  fromOracle [
    "Diversion Unit",
    "{1}{U}",
    "Artifact Creature — Robot",
    "2/1",
    "Flying",
    "{U}, Sacrifice this creature: Counter target instant or sorcery spell unless its controller pays {3}."
  ]

def draconauticsEngineer : CardDef :=
  fromOracle [
    "Draconautics Engineer",
    "{1}{R}",
    "Creature — Goblin Artificer",
    "2/2",
    "Exhaust — {R}: Other creatures you control gain haste until end of turn. Put a +1/+1 counter on this creature. (Activate each exhaust ability only once.)",
    "Exhaust — {3}{R}: Create a 4/4 red Dinosaur Dragon creature token with flying."
  ]

def dracosaurAuxiliary : CardDef :=
  fromOracle [
    "Dracosaur Auxiliary",
    "{4}{R}{R}",
    "Creature — Dinosaur Dragon Mount",
    "4/4",
    "Flying, haste",
    "Whenever this creature attacks while saddled, it deals 2 damage to any target.",
    "Saddle 3 (Tap any number of other creatures you control with total power 3 or more: This Mount becomes saddled until end of turn. Saddle only as a sorcery.)"
  ]

def dredgersInsight : CardDef :=
  fromOracle [
    "Dredger's Insight",
    "{1}{G}",
    "Enchantment",
    "Whenever one or more artifact and/or creature cards leave your graveyard, you gain 1 life.",
    "When this enchantment enters, mill four cards. You may put an artifact, creature, or land card from among the milled cards into your hand. (To mill four cards, put the top four cards of your library into your graveyard.)"
  ]

def duneDrifter : CardDef :=
  fromOracle [
    "Dune Drifter",
    "{X}{W}{B}",
    "Artifact — Vehicle",
    "3/3",
    "When this Vehicle enters, return target artifact or creature card with mana value X or less from your graveyard to the battlefield.",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def dynamiteDiver : CardDef :=
  fromOracle [
    "Dynamite Diver",
    "{R}",
    "Creature — Goblin Pilot",
    "1/1",
    "This creature saddles Mounts and crews Vehicles as though its power were 2 greater.",
    "When this creature dies, it deals 1 damage to any target."
  ]

def earthrumbler : CardDef :=
  fromOracle [
    "Earthrumbler",
    "{4}{G}",
    "Artifact — Vehicle",
    "7/6",
    "Vigilance, trample",
    "Exile an artifact or creature card from your graveyard: This Vehicle becomes an artifact creature until end of turn.",
    "Crew 3 (Tap any number of creatures you control with total power 3 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def elvishRefueler : CardDef :=
  fromOracle [
    "Elvish Refueler",
    "{2}{G}",
    "Creature — Elf Druid",
    "2/3",
    "During your turn, as long as you haven't activated an exhaust ability this turn, you may activate exhaust abilities as though they haven't been activated.",
    "Exhaust — {1}{G}: Put a +1/+1 counter on this creature. (Activate each exhaust ability only once.)"
  ]

def embalmedAscendant : CardDef :=
  fromOracle [
    "Embalmed Ascendant",
    "{1}{W}{B}",
    "Creature — Zombie",
    "1/2",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "When this creature enters, create a 2/2 black Zombie creature token.",
    "Max speed — Whenever a creature you control dies, each opponent loses 1 life and you gain 1 life."
  ]

def endriderCatalyzer : CardDef :=
  fromOracle [
    "Endrider Catalyzer",
    "{1}{R}",
    "Creature — Human Warrior",
    "3/1",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "Max speed — {T}: Add {R}{R}."
  ]

def endriderSpikespitter : CardDef :=
  fromOracle [
    "Endrider Spikespitter",
    "{3}{R}",
    "Creature — Human Mercenary",
    "3/4",
    "Reach",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "Max speed — At the beginning of your upkeep, exile the top card of your library. You may play that card this turn."
  ]

def engineRat : CardDef :=
  fromOracle [
    "Engine Rat",
    "{B}",
    "Creature — Zombie Rat",
    "1/1",
    "Deathtouch",
    "{5}{B}: Each opponent loses 2 life."
  ]

def explosiveGetaway : CardDef :=
  fromOracle [
    "Explosive Getaway",
    "{3}{R}{W}",
    "Sorcery",
    "Exile up to one target artifact or creature. Return it to the battlefield under its owner's control at the beginning of the next end step.",
    "Explosive Getaway deals 4 damage to each creature."
  ]

def fangGuardian : CardDef :=
  fromOracle [
    "Fang Guardian",
    "{3}{G}",
    "Creature — Ape Druid",
    "4/2",
    "Flash",
    "When this creature enters, another target creature or Vehicle you control gets +2/+2 until end of turn."
  ]

def fangDruidSummoner : CardDef :=
  fromOracle [
    "Fang-Druid Summoner",
    "{3}{G}",
    "Creature — Ape Druid",
    "2/4",
    "Reach",
    "When this creature enters, you may search your library and/or graveyard for a creature card with no abilities, reveal it, and put it into your hand. If you search your library this way, shuffle."
  ]

def farFortuneEndBoss : CardDef :=
  fromOracle [
    "Far Fortune, End Boss",
    "{2}{B}{R}",
    "Legendary Creature — Human Mercenary",
    "4/5",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "Whenever you attack, Far Fortune deals 1 damage to each opponent.",
    "Max speed — If a source you control would deal damage to an opponent or a permanent an opponent controls, it deals that much damage plus 1 instead."
  ]

def fearlessSwashbuckler : CardDef :=
  fromOracle [
    "Fearless Swashbuckler",
    "{1}{U}{R}",
    "Creature — Fish Pirate",
    "3/3",
    "Haste",
    "Vehicles you control have haste.",
    "Whenever you attack, if a Pirate and a Vehicle attacked this combat, draw three cards, then discard two cards."
  ]

def floodTheEngine : CardDef :=
  fromOracle [
    "Flood the Engine",
    "{2}{U}",
    "Enchantment — Aura",
    "Enchant creature or Vehicle",
    "When this Aura enters, tap enchanted permanent.",
    "Enchanted permanent loses all abilities and doesn't untap during its controller's untap step."
  ]

def foulRoads : CardDef :=
  fromOracle [
    "Foul Roads",
    "Land",
    "This land enters tapped unless you control a Mount or Vehicle.",
    "{T}: Add {B}.",
    "{1}{B}, {T}, Sacrifice this land: Create a 1/1 colorless Pilot creature token with \"This token saddles Mounts and crews Vehicles as though its power were 2 greater.\" Activate only as a sorcery."
  ]

def fuelTheFlames : CardDef :=
  fromOracle [
    "Fuel the Flames",
    "{2}{R}",
    "Instant",
    "Fuel the Flames deals 2 damage to each creature.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def fullThrottle : CardDef :=
  fromOracle [
    "Full Throttle",
    "{4}{R}{R}",
    "Sorcery",
    "After this main phase, there are two additional combat phases.",
    "At the beginning of each combat this turn, untap all creatures that attacked this turn."
  ]

def gallantStrike : CardDef :=
  fromOracle [
    "Gallant Strike",
    "{1}{W}",
    "Instant",
    "Destroy target creature with toughness 4 or greater.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def gasGuzzler : CardDef :=
  fromOracle [
    "Gas Guzzler",
    "{B}",
    "Creature — Vampire Rogue",
    "2/1",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "This creature enters tapped.",
    "Max speed — {B}, Sacrifice another creature or Vehicle: Draw a card."
  ]

def gastalBlockbuster : CardDef :=
  fromOracle [
    "Gastal Blockbuster",
    "{2}{R}",
    "Creature — Human Berserker",
    "3/2",
    "When this creature enters, you may sacrifice a creature or Vehicle. When you do, destroy target artifact an opponent controls."
  ]

def gastalRaider : CardDef :=
  fromOracle [
    "Gastal Raider",
    "{2}{B}",
    "Creature — Vampire Rogue",
    "2/1",
    "Start your engines!",
    "When this creature enters, target opponent reveals their hand. You choose an instant or sorcery card from it. That player discards that card.",
    "Max speed — This creature gets +1/+1 and has menace."
  ]

def gastalThrillroller : CardDef :=
  fromOracle [
    "Gastal Thrillroller",
    "{2}{R}",
    "Artifact — Vehicle",
    "4/2",
    "Trample, haste",
    "When this Vehicle enters, it becomes an artifact creature until end of turn.",
    "Crew 2",
    "{2}{R}, Discard a card: Return this card from your graveyard to the battlefield with a finality counter on it. Activate only as a sorcery."
  ]

def gastalThrillseeker : CardDef :=
  fromOracle [
    "Gastal Thrillseeker",
    "{B}{R}",
    "Creature — Lizard Berserker",
    "2/3",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "When this creature enters, it deals 1 damage to target opponent and you gain 1 life.",
    "Max speed — This creature has deathtouch and haste."
  ]

def gearseekerSerpent : CardDef :=
  fromOracle [
    "Gearseeker Serpent",
    "{5}{U}{U}",
    "Creature — Serpent",
    "5/6",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)",
    "{5}{U}: This creature can't be blocked this turn."
  ]

def gildedGhoda : CardDef :=
  fromOracle [
    "Gilded Ghoda",
    "{1}{R}",
    "Creature — Horse Mount",
    "2/2",
    "Whenever this creature attacks while saddled, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Saddle 1 (Tap any number of other creatures you control with total power 1 or more: This Mount becomes saddled until end of turn. Saddle only as a sorcery.)"
  ]

def glitchGhostSurveyor : CardDef :=
  fromOracle [
    "Glitch Ghost Surveyor",
    "{2}{U}",
    "Creature — Spirit Scout",
    "2/2",
    "Flying",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "Max speed — {3}, Exile this card from your graveyard: Draw a card."
  ]

def gloryheathLynx : CardDef :=
  fromOracle [
    "Gloryheath Lynx",
    "{1}{W}",
    "Creature — Cat Mount",
    "2/3",
    "Lifelink",
    "Whenever this creature attacks while saddled, search your library for a basic Plains card, reveal it, put it into your hand, then shuffle.",
    "Saddle 2 (Tap any number of other creatures you control with total power 2 or more: This Mount becomes saddled until end of turn. Saddle only as a sorcery.)"
  ]

def goblinSurveyor : CardDef :=
  fromOracle [
    "Goblin Surveyor",
    "{2}{R}",
    "Creature — Goblin Scout",
    "3/2",
    "Trample",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "Max speed — {3}, Exile this card from your graveyard: Draw a card."
  ]

def gontiNightMinister : CardDef :=
  fromOracle [
    "Gonti, Night Minister",
    "{2}{B}{B}",
    "Legendary Creature — Aetherborn Rogue",
    "3/4",
    "Whenever a player casts a spell they don't own, that player creates a Treasure token.",
    "Whenever a creature deals combat damage to one of your opponents, its controller looks at the top card of that opponent's library and exiles it face down. They may play that card for as long as it remains exiled. Mana of any type can be spent to cast a spell this way."
  ]

def greasewrenchGoblin : CardDef :=
  fromOracle [
    "Greasewrench Goblin",
    "{R}",
    "Creature — Goblin Artificer",
    "2/1",
    "Exhaust — {2}{R}: Discard up to two cards, then draw that many cards. Put a +1/+1 counter on this creature. (Activate each exhaust ability only once.)"
  ]

def greenbeltGuardian : CardDef :=
  fromOracle [
    "Greenbelt Guardian",
    "{1}{G}",
    "Creature — Elf Ranger",
    "2/2",
    "{G}: Target creature gains trample until end of turn.",
    "Exhaust — {3}{G}: Put three +1/+1 counters on this creature. (Activate each exhaust ability only once.)"
  ]

def grimBauble : CardDef :=
  fromOracle [
    "Grim Bauble",
    "{B}",
    "Artifact",
    "When this artifact enters, target creature an opponent controls gets -2/-2 until end of turn.",
    "{2}{B}, {T}, Sacrifice this artifact: Surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def grimJavelineer : CardDef :=
  fromOracle [
    "Grim Javelineer",
    "{2}{B}",
    "Creature — Human Warrior",
    "3/2",
    "Whenever you attack, target attacking creature gets +1/+0 until end of turn. When that creature dies this turn, surveil 1. (Look at the top card of your library. You may put that card into your graveyard.)"
  ]

def guardianSunmare : CardDef :=
  fromOracle [
    "Guardian Sunmare",
    "{3}{W}{W}",
    "Creature — Horse Mount",
    "5/5",
    "Ward {2}",
    "Whenever this creature attacks while saddled, search your library for a nonland permanent card with mana value 3 or less, put it onto the battlefield, then shuffle.",
    "Saddle 4"
  ]

def guidelightMatrix : CardDef :=
  fromOracle [
    "Guidelight Matrix",
    "{2}",
    "Artifact",
    "When this artifact enters, draw a card.",
    "{2}, {T}: Target Mount you control becomes saddled until end of turn. Activate only as a sorcery.",
    "{2}, {T}: Target Vehicle you control becomes an artifact creature until end of turn."
  ]

def guidelightOptimizer : CardDef :=
  fromOracle [
    "Guidelight Optimizer",
    "{1}{U}",
    "Artifact Creature — Robot",
    "2/1",
    "{T}: Add {U}. Spend this mana only to cast an artifact spell or activate an ability."
  ]

def guidelightPathmaker : CardDef :=
  fromOracle [
    "Guidelight Pathmaker",
    "{4}{W}{U}",
    "Artifact — Vehicle",
    "6/5",
    "Vigilance",
    "When this Vehicle enters, you may search your library for an artifact card and reveal it. Put it onto the battlefield if its mana value is 2 or less. Otherwise, put it into your hand. If you search your library this way, shuffle.",
    "Crew 2"
  ]

def guidelightSynergist : CardDef :=
  fromOracle [
    "Guidelight Synergist",
    "{3}{W}",
    "Artifact Creature — Robot Artificer",
    "0/4",
    "Flying",
    "This creature gets +1/+0 for each artifact you control."
  ]

def hauntTheNetwork : CardDef :=
  fromOracle [
    "Haunt the Network",
    "{3}{U}{B}",
    "Sorcery",
    "Choose target opponent. Create two 1/1 colorless Thopter artifact creature tokens with flying. Then the chosen player loses X life and you gain X life, where X is the number of artifacts you control."
  ]

def hauntedHellride : CardDef :=
  fromOracle [
    "Haunted Hellride",
    "{1}{U}{B}",
    "Artifact — Vehicle",
    "3/3",
    "Whenever you attack, target creature you control gets +1/+0 and gains deathtouch until end of turn. Untap it.",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def hazardOfTheDunes : CardDef :=
  fromOracle [
    "Hazard of the Dunes",
    "{3}{G}",
    "Creature — Wurm",
    "4/4",
    "Reach, trample",
    "Exhaust — {6}{G}: Put three +1/+1 counters on this creature. (Activate each exhaust ability only once.)"
  ]

def hazoretGodseeker : CardDef :=
  fromOracle [
    "Hazoret, Godseeker",
    "{1}{R}",
    "Legendary Creature — God",
    "5/3",
    "Indestructible, haste",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "{1}, {T}: Target creature with power 2 or less can't be blocked this turn.",
    "Hazoret can't attack or block unless you have max speed."
  ]

def hellishSideswipe : CardDef :=
  fromOracle [
    "Hellish Sideswipe",
    "{B}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice an artifact or creature.",
    "Destroy target creature or Vehicle. If the sacrificed permanent was a Vehicle, draw a card."
  ]

def hourOfVictory : CardDef :=
  fromOracle [
    "Hour of Victory",
    "{2}{B}",
    "Enchantment",
    "Start your engines!",
    "When this enchantment enters, create a 2/2 black Zombie creature token.",
    "Max speed — {1}{B}, Sacrifice this enchantment: Search your library for a card, put it into your hand, then shuffle. Activate only as a sorcery."
  ]

def howlersHeavy : CardDef :=
  fromOracle [
    "Howler's Heavy",
    "{3}{U}",
    "Creature — Seal Pirate",
    "3/4",
    "Cycling {1}{U} ({1}{U}, Discard this card: Draw a card.)",
    "When you cycle this card, target creature or Vehicle an opponent controls gets -3/-0 until end of turn."
  ]

def howlsquadHeavy : CardDef :=
  fromOracle [
    "Howlsquad Heavy",
    "{2}{R}",
    "Creature — Goblin Mercenary",
    "2/3",
    "Start your engines!",
    "Other Goblins you control have haste.",
    "At the beginning of combat on your turn, create a 1/1 red Goblin creature token. That token attacks this combat if able.",
    "Max speed — {T}: Add {R} for each Goblin you control."
  ]

def hulldrifter : CardDef :=
  fromOracle [
    "Hulldrifter",
    "{3}{U}{U}",
    "Artifact — Vehicle",
    "3/2",
    "Flying",
    "When this Vehicle enters, draw two cards.",
    "Crew 3 (Tap any number of creatures you control with total power 3 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def interfaceAce : CardDef :=
  fromOracle [
    "Interface Ace",
    "{1}{W}",
    "Artifact Creature — Robot Pilot",
    "0/4",
    "This creature saddles Mounts and crews Vehicles using its toughness rather than its power.",
    "Whenever this creature becomes tapped during your turn, untap it. This ability triggers only once each turn."
  ]

def intimidationTactics : CardDef :=
  fromOracle [
    "Intimidation Tactics",
    "{B}",
    "Sorcery",
    "Target opponent reveals their hand. You choose an artifact or creature card from it. Exile that card.",
    "Cycling {3} ({3}, Discard this card: Draw a card.)"
  ]

def jibbirikOmnivore : CardDef :=
  fromOracle [
    "Jibbirik Omnivore",
    "{1}{G}",
    "Creature — Beast",
    "3/2"
  ]

def kalakscionHungerTyrant : CardDef :=
  fromOracle [
    "Kalakscion, Hunger Tyrant",
    "{1}{B}{B}",
    "Legendary Creature — Crocodile",
    "7/2"
  ]

def keenBuccaneer : CardDef :=
  fromOracle [
    "Keen Buccaneer",
    "{2}{U}",
    "Creature — Octopus Pirate",
    "2/3",
    "Vigilance",
    "Exhaust — {1}{U}: Draw a card, then discard a card. Put a +1/+1 counter on this creature. (Activate each exhaust ability only once.)"
  ]

def ketramoseTheNewDawn : CardDef :=
  fromOracle [
    "Ketramose, the New Dawn",
    "{1}{W}{B}",
    "Legendary Creature — God",
    "4/4",
    "Menace, lifelink, indestructible",
    "Ketramose can't attack or block unless there are seven or more cards in exile.",
    "Whenever one or more cards are put into exile from graveyards and/or the battlefield during your turn, you draw a card and lose 1 life."
  ]

def kickoffCelebrations : CardDef :=
  fromOracle [
    "Kickoff Celebrations",
    "{1}{R}",
    "Enchantment",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "When this enchantment enters, you may discard a card. If you do, draw two cards.",
    "Max speed — Sacrifice this enchantment: Creatures and Vehicles you control gain haste until end of turn."
  ]

def kolodinTriumphCaster : CardDef :=
  fromOracle [
    "Kolodin, Triumph Caster",
    "{R}{W}",
    "Legendary Creature — Human Pilot",
    "2/3",
    "Mounts and Vehicles you control have haste.",
    "Whenever a Mount you control enters, it becomes saddled until end of turn.",
    "Whenever a Vehicle you control enters, it becomes an artifact creature until end of turn."
  ]

def lagorinSoulOfAlacria : CardDef :=
  fromOracle [
    "Lagorin, Soul of Alacria",
    "{G}{W}",
    "Legendary Creature — Beast Mount",
    "1/1",
    "Flying",
    "Whenever Lagorin attacks while saddled, put a +1/+1 counter on each of up to two target Mounts and/or Vehicles.",
    "Saddle 1 (Tap any number of other creatures you control with total power 1 or more: This Mount becomes saddled until end of turn. Saddle only as a sorcery.)"
  ]

def leoninSurveyor : CardDef :=
  fromOracle [
    "Leonin Surveyor",
    "{1}{W}",
    "Creature — Cat Scout",
    "2/2",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "During your turn, this creature has first strike.",
    "Max speed — {3}, Exile this card from your graveyard: Draw a card."
  ]

def lifecraftEngine : CardDef :=
  fromOracle [
    "Lifecraft Engine",
    "{3}",
    "Artifact — Vehicle",
    "4/4",
    "As this Vehicle enters, choose a creature type.",
    "Vehicle creatures you control are the chosen creature type in addition to their other types.",
    "Each creature you control of the chosen type other than this Vehicle gets +1/+1.",
    "Crew 3"
  ]

def lightshieldParry : CardDef :=
  fromOracle [
    "Lightshield Parry",
    "{W}",
    "Instant",
    "Target creature gets +2/+2 until end of turn.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def lightwheelEnhancements : CardDef :=
  fromOracle [
    "Lightwheel Enhancements",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature or Vehicle",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "Enchanted permanent gets +1/+1 and has vigilance.",
    "Max speed — You may cast this card from your graveyard."
  ]

def lootThePathfinder : CardDef :=
  fromOracle [
    "Loot, the Pathfinder",
    "{2}{G}{U}{R}",
    "Legendary Creature — Beast Noble",
    "2/4",
    "Double strike, vigilance, haste",
    "Exhaust — {G}, {T}: Add three mana of any one color. (Activate each exhaust ability only once.)",
    "Exhaust — {U}, {T}: Draw three cards.",
    "Exhaust — {R}, {T}: Loot deals 3 damage to any target."
  ]

def lotusguardDisciple : CardDef :=
  fromOracle [
    "Lotusguard Disciple",
    "{2}{W}",
    "Creature — Bird Cleric",
    "2/2",
    "Flying",
    "When this creature enters, target creature or Vehicle gains lifelink and indestructible until end of turn."
  ]

def loxodonSurveyor : CardDef :=
  fromOracle [
    "Loxodon Surveyor",
    "{2}{G}",
    "Creature — Elephant Scout",
    "3/3",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "Max speed — {3}, Exile this card from your graveyard: Draw a card."
  ]

def lumberingWorldwagon : CardDef :=
  fromOracle [
    "Lumbering Worldwagon",
    "{2}{G}",
    "Artifact — Vehicle",
    "*/4",
    "This Vehicle's power is equal to the number of lands you control.",
    "Whenever this Vehicle enters or attacks, you may search your library for a basic land card, put it onto the battlefield tapped, then shuffle.",
    "Crew 4"
  ]

def magmakinArtillerist : CardDef :=
  fromOracle [
    "Magmakin Artillerist",
    "{2}{R}",
    "Creature — Elemental Pirate",
    "1/4",
    "Whenever you discard one or more cards, this creature deals that much damage to each opponent.",
    "Cycling {1}{R} ({1}{R}, Discard this card: Draw a card.)",
    "When you cycle this card, it deals 1 damage to each opponent."
  ]

def maraudingMako : CardDef :=
  fromOracle [
    "Marauding Mako",
    "{R}",
    "Creature — Shark Pirate",
    "1/1",
    "Whenever you discard one or more cards, put that many +1/+1 counters on this creature.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def marchOfTheWorldOoze : CardDef :=
  fromOracle [
    "March of the World Ooze",
    "{3}{G}{G}{G}",
    "Enchantment",
    "Creatures you control have base power and toughness 6/6 and are Oozes in addition to their other types.",
    "Whenever an opponent casts a spell, if it's not their turn, you create a 3/3 green Elephant creature token."
  ]

def marketbackWalker : CardDef :=
  fromOracle [
    "Marketback Walker",
    "{X}{X}",
    "Artifact Creature — Construct",
    "0/0",
    "This creature enters with X +1/+1 counters on it.",
    "{4}: Put a +1/+1 counter on this creature.",
    "When this creature dies, draw a card for each +1/+1 counter on it."
  ]

def marshalsPathcruiser : CardDef :=
  fromOracle [
    "Marshals' Pathcruiser",
    "{3}",
    "Artifact — Vehicle",
    "6/5",
    "When this Vehicle enters, search your library for a basic land card, reveal it, put it into your hand, then shuffle.",
    "Exhaust — {W}{U}{B}{R}{G}: This Vehicle becomes an artifact creature. Put two +1/+1 counters on it. (Activate each exhaust ability only once.)",
    "Crew 5"
  ]

def maximumOverdrive : CardDef :=
  fromOracle [
    "Maximum Overdrive",
    "{1}{B}",
    "Instant",
    "Put a +1/+1 counter on target creature. It gains deathtouch and indestructible until end of turn."
  ]

def memoryGuardian : CardDef :=
  fromOracle [
    "Memory Guardian",
    "{4}{U}",
    "Artifact Creature — Robot Artificer",
    "3/4",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)",
    "Flying"
  ]

def mendicantCoreGuidelight : CardDef :=
  fromOracle [
    "Mendicant Core, Guidelight",
    "{W}{U}",
    "Legendary Artifact Creature — Robot",
    "*/3",
    "Mendicant Core's power is equal to the number of artifacts you control.",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "Max speed — Whenever you cast an artifact spell, you may pay {1}. If you do, copy it. (The copy becomes a token.)"
  ]

def midnightMangler : CardDef :=
  fromOracle [
    "Midnight Mangler",
    "{1}{U}",
    "Artifact — Vehicle",
    "3/3",
    "During turns other than yours, this Vehicle is an artifact creature.",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def migratingKetradon : CardDef :=
  fromOracle [
    "Migrating Ketradon",
    "{4}{G}{G}",
    "Creature — Dinosaur",
    "6/6",
    "Reach",
    "When this creature enters, you gain 4 life.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def mimeoplasmReveredOne : CardDef :=
  fromOracle [
    "Mimeoplasm, Revered One",
    "{X}{B}{G}{U}",
    "Legendary Creature — Ooze",
    "0/0",
    "As Mimeoplasm enters, exile up to X creature cards from your graveyard. It enters with three +1/+1 counters on it for each creature card exiled this way.",
    "{2}: Mimeoplasm becomes a copy of target creature card exiled with it, except it's 0/0 and has this ability."
  ]

def mindspringMerfolk : CardDef :=
  fromOracle [
    "Mindspring Merfolk",
    "{U}",
    "Creature — Merfolk Wizard",
    "1/1",
    "Exhaust — {X}{U}{U}, {T}: Draw X cards. Put a +1/+1 counter on each Merfolk creature you control. (Activate each exhaust ability only once.)"
  ]

def moltTender : CardDef :=
  fromOracle [
    "Molt Tender",
    "{G}",
    "Creature — Insect Druid",
    "1/1",
    "{T}: Mill a card. (Put the top card of your library into your graveyard.)",
    "{T}, Exile a card from your graveyard: Add one mana of any color."
  ]

def momentumBreaker : CardDef :=
  fromOracle [
    "Momentum Breaker",
    "{1}{B}",
    "Enchantment",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "When this enchantment enters, each opponent sacrifices a creature or Vehicle of their choice. Each opponent who can't discards a card.",
    "{2}, Sacrifice this enchantment: You gain life equal to your speed."
  ]

def monumentToEndurance : CardDef :=
  fromOracle [
    "Monument to Endurance",
    "{3}",
    "Artifact",
    "Whenever you discard a card, choose one that hasn't been chosen this turn —",
    "• Draw a card.",
    "• Create a Treasure token.",
    "• Each opponent loses 3 life."
  ]

def muYanlingWindRider : CardDef :=
  fromOracle [
    "Mu Yanling, Wind Rider",
    "{2}{U}{U}",
    "Legendary Creature — Human Wizard Pilot",
    "2/4",
    "When Mu Yanling enters, create a 3/2 colorless Vehicle artifact token with crew 1.",
    "Vehicles you control have flying.",
    "Whenever one or more creatures you control with flying deal combat damage to a player, draw a card."
  ]

def muragandaRaceway : CardDef :=
  fromOracle [
    "Muraganda Raceway",
    "Land",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "{T}: Add {C}.",
    "Max speed — {T}: Add {C}{C}."
  ]

def mutantSurveyor : CardDef :=
  fromOracle [
    "Mutant Surveyor",
    "{2}{B}",
    "Creature — Mutant Scout",
    "2/3",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "{2}: This creature gets +1/+1 until end of turn.",
    "Max speed — {3}, Exile this card from your graveyard: Draw a card."
  ]

def nestingBot : CardDef :=
  fromOracle [
    "Nesting Bot",
    "{W}",
    "Artifact Creature — Robot",
    "1/1",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "When this creature dies, create a 1/1 colorless Servo artifact creature token.",
    "Max speed — This creature gets +1/+0."
  ]

def nightMarket : CardDef :=
  fromOracle [
    "Night Market",
    "Land",
    "This land enters tapped. As it enters, choose a color.",
    "{T}: Add one mana of the chosen color.",
    "Cycling {3} ({3}, Discard this card: Draw a card.)"
  ]

def nimbleThopterist : CardDef :=
  fromOracle [
    "Nimble Thopterist",
    "{3}{U}",
    "Creature — Vedalken Artificer",
    "3/2",
    "When this creature enters, create a 1/1 colorless Thopter artifact creature token with flying."
  ]

def oildeepGearhulk : CardDef :=
  fromOracle [
    "Oildeep Gearhulk",
    "{U}{U}{B}{B}",
    "Artifact Creature — Construct",
    "4/4",
    "Lifelink, ward {1}",
    "When this creature enters, look at target player's hand. You may choose a card from it. If you do, that player discards that card, then draws a card."
  ]

def oozePatrol : CardDef :=
  fromOracle [
    "Ooze Patrol",
    "{3}{G}",
    "Creature — Ooze",
    "2/2",
    "When this creature enters, mill two cards, then put a +1/+1 counter on this creature for each artifact and/or creature card in your graveyard. (To mill two cards, put the top two cards of your library into your graveyard.)"
  ]

def outpaceOblivion : CardDef :=
  fromOracle [
    "Outpace Oblivion",
    "{2}{R}",
    "Enchantment",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "When this enchantment enters, it deals 5 damage to up to one target creature or planeswalker.",
    "{2}, Sacrifice this enchantment: It deals 2 damage to each player who doesn't have max speed."
  ]

def oviyaAutomechArtisan : CardDef :=
  fromOracle [
    "Oviya, Automech Artisan",
    "{3}{G}",
    "Legendary Creature — Human Artificer",
    "1/2",
    "Each creature that's attacking one of your opponents has trample.",
    "{G}, {T}: You may put a creature or Vehicle card from your hand onto the battlefield. If you put an artifact onto the battlefield this way, put two +1/+1 counters on it."
  ]

def pacesetterParagon : CardDef :=
  fromOracle [
    "Pacesetter Paragon",
    "{2}{R}",
    "Creature — Human Pilot",
    "2/3",
    "Exhaust — {2}{R}: Put a +1/+1 counter on this creature. It gains double strike until end of turn. (Activate each exhaust ability only once.)"
  ]

def pactdollTerror : CardDef :=
  fromOracle [
    "Pactdoll Terror",
    "{3}{B}",
    "Artifact Creature — Toy",
    "3/4",
    "Whenever this creature or another artifact you control enters, each opponent loses 1 life and you gain 1 life."
  ]

def pedalToTheMetal : CardDef :=
  fromOracle [
    "Pedal to the Metal",
    "{X}{R}",
    "Instant",
    "Target creature gets +X/+0 and gains first strike until end of turn."
  ]

def perilousSnare : CardDef :=
  fromOracle [
    "Perilous Snare",
    "{2}{W}",
    "Artifact",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "When this artifact enters, exile target nonland permanent an opponent controls until this artifact leaves the battlefield.",
    "Max speed — {T}: Put a +1/+1 counter on target creature or Vehicle you control. Activate only as a sorcery."
  ]

def pitAutomaton : CardDef :=
  fromOracle [
    "Pit Automaton",
    "{2}",
    "Artifact Creature — Construct",
    "0/4",
    "Defender",
    "{T}: Add {C}{C}. Spend this mana only to activate abilities.",
    "{2}, {T}: When you next activate an exhaust ability that isn't a mana ability this turn, copy it. You may choose new targets for the copy."
  ]

def plowThrough : CardDef :=
  fromOracle [
    "Plow Through",
    "{G}",
    "Sorcery",
    "Choose one —",
    "• Target creature you control fights target creature an opponent controls. (Each deals damage equal to its power to the other.)",
    "• Destroy target Vehicle."
  ]

def pointTheWay : CardDef :=
  fromOracle [
    "Point the Way",
    "{G}",
    "Enchantment",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "{3}{G}, Sacrifice this enchantment: Search your library for up to X basic land cards, where X is your speed. Put those cards onto the battlefield tapped, then shuffle."
  ]

def possessionEngine : CardDef :=
  fromOracle [
    "Possession Engine",
    "{3}{U}{U}",
    "Artifact — Vehicle",
    "5/5",
    "When this Vehicle enters, gain control of target creature an opponent controls for as long as you control this Vehicle. That creature can't attack or block for as long as you control this Vehicle.",
    "Crew 3"
  ]

def potholeMole : CardDef :=
  fromOracle [
    "Pothole Mole",
    "{2}{G}",
    "Creature — Mole",
    "2/3",
    "When this creature enters, mill three cards, then you may return a land card from your graveyard to your hand. (To mill three cards, put the top three cards of your library into your graveyard.)"
  ]

def prideOfTheRoad : CardDef :=
  fromOracle [
    "Pride of the Road",
    "{3}{W}",
    "Creature — Zombie Cat Warrior",
    "2/5",
    "Vigilance",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "Max speed — At the beginning of combat on your turn, target creature or Vehicle you control gains double strike until end of turn."
  ]

def prowcatcherSpecialist : CardDef :=
  fromOracle [
    "Prowcatcher Specialist",
    "{1}{R}",
    "Creature — Goblin Warrior",
    "2/1",
    "Haste",
    "Exhaust — {3}{R}: Put two +1/+1 counters on this creature. (Activate each exhaust ability only once.)"
  ]

def pushTheLimit : CardDef :=
  fromOracle [
    "Push the Limit",
    "{5}{R}{R}",
    "Sorcery",
    "Return all Mount and Vehicle cards from your graveyard to the battlefield. Sacrifice them at the beginning of the next end step.",
    "Vehicles you control become artifact creatures until end of turn. Creatures you control gain haste until end of turn."
  ]

def pyrewoodGearhulk : CardDef :=
  fromOracle [
    "Pyrewood Gearhulk",
    "{2}{R}{R}{G}{G}",
    "Artifact Creature — Construct",
    "7/7",
    "Vigilance, menace",
    "When this creature enters, other creatures you control get +2/+2 and gain vigilance and menace until end of turn. Damage can't be prevented this turn."
  ]

def quagFeast : CardDef :=
  fromOracle [
    "Quag Feast",
    "{1}{B}",
    "Sorcery",
    "Choose target creature, planeswalker, or Vehicle. Mill two cards, then destroy the chosen permanent if its mana value is less than or equal to the number of cards in your graveyard."
  ]

def racersScoreboard : CardDef :=
  fromOracle [
    "Racers' Scoreboard",
    "{4}",
    "Artifact",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "When this artifact enters, draw two cards, then discard a card.",
    "Max speed — Spells you cast cost {1} less to cast."
  ]

def radiantLotus : CardDef :=
  fromOracle [
    "Radiant Lotus",
    "{6}",
    "Artifact",
    "{T}, Sacrifice one or more artifacts: Choose a color. Target player adds three mana of the chosen color for each artifact sacrificed this way. (Activate only as an instant.)"
  ]

def rangersAetherhive : CardDef :=
  fromOracle [
    "Rangers' Aetherhive",
    "{1}{G}{U}",
    "Artifact — Vehicle",
    "3/5",
    "Vigilance",
    "Whenever you activate an exhaust ability, create a 1/1 colorless Thopter artifact creature token with flying.",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def rangersRefueler : CardDef :=
  fromOracle [
    "Rangers' Refueler",
    "{1}{U}",
    "Artifact — Vehicle",
    "3/3",
    "Whenever you activate an exhaust ability, draw a card.",
    "Exhaust — {4}: This Vehicle becomes an artifact creature. Put a +1/+1 counter on it. (Activate each exhaust ability only once.)",
    "Crew 2"
  ]

def recklessVelocitaur : CardDef :=
  fromOracle [
    "Reckless Velocitaur",
    "{3}{R}",
    "Creature — Minotaur Pilot",
    "3/3",
    "Whenever this creature saddles a Mount or crews a Vehicle during your main phase, that Mount or Vehicle gets +2/+0 and gains trample until end of turn."
  ]

def redshiftRocketeerChief : CardDef :=
  fromOracle [
    "Redshift, Rocketeer Chief",
    "{R}{G}",
    "Legendary Creature — Goblin Pilot",
    "2/3",
    "Vigilance",
    "{T}: Add X mana of any one color, where X is Redshift's power. Spend this mana only to activate abilities.",
    "Exhaust — {10}{R}{G}: Put any number of permanent cards from your hand onto the battlefield. (Activate each exhaust ability only once.)"
  ]

def reefRoads : CardDef :=
  fromOracle [
    "Reef Roads",
    "Land",
    "This land enters tapped unless you control a Mount or Vehicle.",
    "{T}: Add {U}.",
    "{1}{U}, {T}, Sacrifice this land: Create a 1/1 colorless Pilot creature token with \"This token saddles Mounts and crews Vehicles as though its power were 2 greater.\" Activate only as a sorcery."
  ]

def regalImperiosaur : CardDef :=
  fromOracle [
    "Regal Imperiosaur",
    "{1}{G}{G}",
    "Creature — Dinosaur",
    "5/4",
    "Other Dinosaurs you control get +1/+1."
  ]

def repurposingBay : CardDef :=
  fromOracle [
    "Repurposing Bay",
    "{2}{U}",
    "Artifact",
    "{2}, {T}, Sacrifice another artifact: Search your library for an artifact card with mana value equal to 1 plus the sacrificed artifact's mana value, put that card onto the battlefield, then shuffle. Activate only as a sorcery."
  ]

def ridesEnd : CardDef :=
  fromOracle [
    "Ride's End",
    "{4}{W}",
    "Instant",
    "This spell costs {3} less to cast if it targets a tapped permanent.",
    "Exile target creature or Vehicle."
  ]

def ripclawWrangler : CardDef :=
  fromOracle [
    "Ripclaw Wrangler",
    "{3}{B}",
    "Artifact — Vehicle",
    "4/3",
    "When this Vehicle enters, each opponent discards a card.",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def riptideGearhulk : CardDef :=
  fromOracle [
    "Riptide Gearhulk",
    "{1}{W}{W}{U}{U}",
    "Artifact Creature — Construct",
    "2/5",
    "Double strike",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "When this creature enters, for each opponent, put up to one target nonland permanent that player controls into its owner's library third from the top."
  ]

def riseFromTheWreck : CardDef :=
  fromOracle [
    "Rise from the Wreck",
    "{2}{G}",
    "Sorcery",
    "Return up to one target creature card, up to one target Mount card, up to one target Vehicle card, and up to one target creature card with no abilities from your graveyard to your hand."
  ]

def risenNecroregent : CardDef :=
  fromOracle [
    "Risen Necroregent",
    "{4}{B}",
    "Creature — Zombie Cat Knight",
    "5/4",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "Max speed — At the beginning of your end step, create a 2/2 black Zombie creature token."
  ]

def riskyShortcut : CardDef :=
  fromOracle [
    "Risky Shortcut",
    "{2}{B}",
    "Sorcery",
    "Draw two cards. Each player loses 2 life."
  ]

def riverchurnMonument : CardDef :=
  fromOracle [
    "Riverchurn Monument",
    "{1}{U}",
    "Artifact",
    "{1}, {T}: Any number of target players each mill two cards. (Each of them puts the top two cards of their library into their graveyard.)",
    "Exhaust — {2}{U}{U}, {T}: Any number of target players each mill cards equal to the number of cards in their graveyard. (Activate each exhaust ability only once.)"
  ]

def riverpyreVerge : CardDef :=
  fromOracle [
    "Riverpyre Verge",
    "Land",
    "{T}: Add {R}.",
    "{T}: Add {U}. Activate only if you control an Island or a Mountain."
  ]

def roadRage : CardDef :=
  fromOracle [
    "Road Rage",
    "{R}",
    "Instant",
    "Road Rage deals X damage to target creature or planeswalker, where X is 2 plus the number of Mounts and Vehicles you control."
  ]

def roadsideAssistance : CardDef :=
  fromOracle [
    "Roadside Assistance",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature or Vehicle",
    "When this Aura enters, create a 1/1 colorless Pilot creature token with \"This token saddles Mounts and crews Vehicles as though its power were 2 greater.\"",
    "Enchanted permanent gets +1/+1 and has lifelink."
  ]

def roadsideBlowout : CardDef :=
  fromOracle [
    "Roadside Blowout",
    "{2}{U}",
    "Sorcery",
    "This spell costs {2} less to cast if it targets a permanent with mana value 1.",
    "Return target creature or Vehicle an opponent controls to its owner's hand.",
    "Draw a card."
  ]

def rocketeerBoostbuggy : CardDef :=
  fromOracle [
    "Rocketeer Boostbuggy",
    "{R}{G}",
    "Artifact — Vehicle",
    "3/2",
    "Whenever this Vehicle attacks, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Exhaust — {3}: This Vehicle becomes an artifact creature. Put a +1/+1 counter on it. (Activate each exhaust ability only once.)",
    "Crew 1"
  ]

def rockyRoads : CardDef :=
  fromOracle [
    "Rocky Roads",
    "Land",
    "This land enters tapped unless you control a Mount or Vehicle.",
    "{T}: Add {R}.",
    "{1}{R}, {T}, Sacrifice this land: Create a 1/1 colorless Pilot creature token with \"This token saddles Mounts and crews Vehicles as though its power were 2 greater.\" Activate only as a sorcery."
  ]

def roverBlades : CardDef :=
  fromOracle [
    "Rover Blades",
    "{3}",
    "Artifact — Equipment Vehicle",
    "2/2",
    "Double strike",
    "Equipped creature has double strike.",
    "Equip {4}",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn. Creatures can't be attached to other permanents.)"
  ]

def runOver : CardDef :=
  fromOracle [
    "Run Over",
    "{1}{G}",
    "Instant",
    "This spell costs {1} less to cast if it targets a Mount or Vehicle you control.",
    "Target creature you control deals damage equal to its power to target creature an opponent controls."
  ]

def sabSunenLuxaEmbodied : CardDef :=
  fromOracle [
    "Sab-Sunen, Luxa Embodied",
    "{3}{G}{U}",
    "Legendary Creature — God",
    "6/6",
    "Reach, trample, indestructible",
    "Sab-Sunen can't attack or block unless it has an even number of counters on it. (Zero is even.)",
    "At the beginning of your first main phase, put a +1/+1 counter on Sab-Sunen. Then if it has an odd number of counters on it, draw two cards."
  ]

def sabotageStrategist : CardDef :=
  fromOracle [
    "Sabotage Strategist",
    "{2}{U}{U}",
    "Creature — Vedalken Ranger",
    "2/2",
    "Flying, vigilance",
    "Whenever one or more creatures attack you, those creatures get -1/-0 until end of turn.",
    "Exhaust — {5}{U}{U}: Put three +1/+1 counters on this creature. (Activate each exhaust ability only once.)"
  ]

def salvationEngine : CardDef :=
  fromOracle [
    "Salvation Engine",
    "{4}{W}",
    "Artifact — Vehicle",
    "6/10",
    "Other artifact creatures you control get +2/+2.",
    "Whenever this Vehicle attacks, return up to one target artifact card from your graveyard to the battlefield.",
    "Crew 6"
  ]

def samutTheDrivingForce : CardDef :=
  fromOracle [
    "Samut, the Driving Force",
    "{3}{R}{G}{W}",
    "Legendary Creature — Human Warrior Cleric",
    "4/5",
    "First strike, vigilance, haste",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "Other creatures you control get +X/+0, where X is your speed.",
    "Noncreature spells you cast cost {X} less to cast, where X is your speed."
  ]

def scrapCompactor : CardDef :=
  fromOracle [
    "Scrap Compactor",
    "{1}",
    "Artifact",
    "{3}, {T}, Sacrifice this artifact: It deals 3 damage to target creature.",
    "{6}, {T}, Sacrifice this artifact: Destroy target creature or Vehicle."
  ]

def scroungingSkyray : CardDef :=
  fromOracle [
    "Scrounging Skyray",
    "{1}{U}",
    "Creature — Fish Pirate",
    "1/2",
    "Flying",
    "Whenever you discard one or more cards, put that many +1/+1 counters on this creature.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def shefetArchfiend : CardDef :=
  fromOracle [
    "Shefet Archfiend",
    "{5}{B}{B}",
    "Creature — Demon",
    "5/5",
    "Flying",
    "When this creature enters, all other creatures get -2/-2 until end of turn.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def silkenStrength : CardDef :=
  fromOracle [
    "Silken Strength",
    "{1}{G}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature or Vehicle",
    "When this Aura enters, untap enchanted permanent.",
    "Enchanted permanent gets +1/+2 and has reach."
  ]

def sitaVarmaMaskedRacer : CardDef :=
  fromOracle [
    "Sita Varma, Masked Racer",
    "{G}{U}",
    "Legendary Creature — Human Rogue",
    "2/3",
    "Exhaust — {X}{G}{G}{U}: Put X +1/+1 counters on Sita Varma. Then you may have the base power and toughness of each other creature you control become equal to Sita Varma's power until end of turn. (Activate each exhaust ability only once.)"
  ]

def skyboxFerry : CardDef :=
  fromOracle [
    "Skybox Ferry",
    "{5}",
    "Artifact — Vehicle",
    "4/4",
    "Flying",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def skycrash : CardDef :=
  fromOracle [
    "Skycrash",
    "{1}{R}",
    "Instant",
    "Destroy target artifact.",
    "Cycling {R} ({R}, Discard this card: Draw a card.)"
  ]

def skyseersChariot : CardDef :=
  fromOracle [
    "Skyseer's Chariot",
    "{1}{W}",
    "Artifact — Vehicle",
    "3/3",
    "Flying",
    "As this Vehicle enters, choose a nonland card name.",
    "Activated abilities of sources with the chosen name cost {2} more to activate.",
    "Crew 2"
  ]

def skyserpentSeeker : CardDef :=
  fromOracle [
    "Skyserpent Seeker",
    "{G}{U}",
    "Creature — Snake",
    "1/1",
    "Flying, deathtouch",
    "Exhaust — {4}: Reveal cards from the top of your library until you reveal two land cards. Put those land cards onto the battlefield tapped and the rest on the bottom of your library in a random order. Put a +1/+1 counter on this creature. (Activate each exhaust ability only once.)"
  ]

def skystreakEngineer : CardDef :=
  fromOracle [
    "Skystreak Engineer",
    "{1}{U}",
    "Creature — Human Pilot",
    "1/3",
    "Flying",
    "Exhaust — {4}{U}: Put two +1/+1 counters on this creature. (Activate each exhaust ability only once.)"
  ]

def slickImitator : CardDef :=
  fromOracle [
    "Slick Imitator",
    "{1}{U}",
    "Creature — Ooze",
    "1/3",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "Max speed — {1}, Sacrifice this creature: Copy target spell you control. You may choose new targets for the copy. (A copy of a permanent spell becomes a token.)"
  ]

def spectacularPileup : CardDef :=
  fromOracle [
    "Spectacular Pileup",
    "{3}{W}{W}",
    "Sorcery",
    "All creatures and Vehicles lose indestructible until end of turn, then destroy all creatures and Vehicles.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def spectralInterference : CardDef :=
  fromOracle [
    "Spectral Interference",
    "{1}{U}",
    "Instant",
    "Counter target artifact or creature spell unless its controller pays {4}."
  ]

def spikeshellHarrier : CardDef :=
  fromOracle [
    "Spikeshell Harrier",
    "{4}{U}",
    "Artifact Creature — Robot Turtle",
    "4/4",
    "When this creature enters, return target creature or Vehicle an opponent controls to its owner's hand. If that opponent's speed is greater than each other player's speed, reduce that opponent's speed by 1. This effect can't reduce their speed below 1."
  ]

def spinOut : CardDef :=
  fromOracle [
    "Spin Out",
    "{1}{B}{B}",
    "Instant",
    "Destroy target creature or Vehicle."
  ]

def spireMechcycle : CardDef :=
  fromOracle [
    "Spire Mechcycle",
    "{4}{R}",
    "Artifact — Vehicle",
    "5/4",
    "Haste",
    "Exhaust — Tap another untapped Mount or Vehicle you control: This Vehicle becomes an artifact creature. Put a +1/+1 counter on it for each Mount and/or Vehicle you control other than this Vehicle. (Activate each exhaust ability only once.)",
    "Crew 2"
  ]

def spotcycleScouter : CardDef :=
  fromOracle [
    "Spotcycle Scouter",
    "{1}{W}",
    "Artifact — Vehicle",
    "3/2",
    "When this Vehicle enters, scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def stallOut : CardDef :=
  fromOracle [
    "Stall Out",
    "{1}{U}",
    "Sorcery",
    "Tap target creature or Vehicle, then put three stun counters on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def stampedingScurryfoot : CardDef :=
  fromOracle [
    "Stampeding Scurryfoot",
    "{G}",
    "Creature — Mouse",
    "1/1",
    "Exhaust — {3}{G}: Put a +1/+1 counter on this creature. Create a 3/3 green Elephant creature token. (Activate each exhaust ability only once.)"
  ]

def startingColumn : CardDef :=
  fromOracle [
    "Starting Column",
    "{3}",
    "Artifact",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "{T}: Add one mana of any color.",
    "Max speed — {T}, Sacrifice this artifact: Draw two cards, then discard a card."
  ]

def streakingOilgorger : CardDef :=
  fromOracle [
    "Streaking Oilgorger",
    "{4}{B}",
    "Creature — Vampire",
    "3/3",
    "Flying, haste",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "Max speed — This creature has lifelink."
  ]

def sunbillowVerge : CardDef :=
  fromOracle [
    "Sunbillow Verge",
    "Land",
    "{T}: Add {W}.",
    "{T}: Add {R}. Activate only if you control a Mountain or a Plains."
  ]

def sundialDawnTyrant : CardDef :=
  fromOracle [
    "Sundial, Dawn Tyrant",
    "{1}{W}",
    "Legendary Artifact Creature — Construct",
    "3/3"
  ]

def swiftwingAssailant : CardDef :=
  fromOracle [
    "Swiftwing Assailant",
    "{3}{W}",
    "Creature — Bird Warrior",
    "3/3",
    "Flying",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "Max speed — This creature gets +0/+1 and has vigilance."
  ]

def syphonFuel : CardDef :=
  fromOracle [
    "Syphon Fuel",
    "{4}{B}",
    "Instant",
    "Target creature gets -6/-6 until end of turn. You gain 2 life."
  ]

def terrianWorldTyrant : CardDef :=
  fromOracle [
    "Terrian, World Tyrant",
    "{2}{G}{G}{G}",
    "Legendary Creature — Dinosaur Ooze",
    "9/7"
  ]

def theAetherspark : CardDef :=
  fromOracle [
    "The Aetherspark",
    "{4}",
    "Legendary Artifact Planeswalker — Equipment",
    "Loyalty: 4",
    "As long as The Aetherspark is attached to a creature, The Aetherspark can't be attacked and has \"Whenever equipped creature deals combat damage during your turn, put that many loyalty counters on The Aetherspark.\"",
    "+1: Attach The Aetherspark to up to one target creature you control. Put a +1/+1 counter on that creature.",
    "−5: Draw two cards.",
    "−10: Add ten mana of any one color."
  ]

def theLastRide : CardDef :=
  fromOracle [
    "The Last Ride",
    "{B}",
    "Legendary Artifact — Vehicle",
    "13/13",
    "The Last Ride gets -X/-X, where X is your life total.",
    "{2}{B}, Pay 2 life: Draw a card.",
    "Crew 2"
  ]

def theSpeedDemon : CardDef :=
  fromOracle [
    "The Speed Demon",
    "{3}{B}{B}",
    "Legendary Creature — Demon",
    "5/5",
    "Flying, trample",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "At the beginning of your end step, you draw X cards and lose X life, where X is your speed."
  ]

def thopterFabricator : CardDef :=
  fromOracle [
    "Thopter Fabricator",
    "{2}{U}",
    "Artifact — Vehicle",
    "4/4",
    "Flying",
    "Whenever you draw your second card each turn, create a 1/1 colorless Thopter artifact creature token with flying.",
    "Crew 2"
  ]

def thunderheadGunner : CardDef :=
  fromOracle [
    "Thunderhead Gunner",
    "{4}{R}",
    "Creature — Shark Pirate",
    "4/5",
    "Reach",
    "Discard a card: Draw a card. Activate only as a sorcery and only once each turn."
  ]

def thunderingBroodwagon : CardDef :=
  fromOracle [
    "Thundering Broodwagon",
    "{2}{B}{B}{G}{G}",
    "Artifact — Vehicle",
    "6/5",
    "Reach, menace",
    "When this Vehicle enters, destroy target nonland permanent an opponent controls with mana value 4 or less.",
    "Crew 3",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def thunderousVelocipede : CardDef :=
  fromOracle [
    "Thunderous Velocipede",
    "{1}{G}{G}",
    "Artifact — Vehicle",
    "5/5",
    "Trample",
    "Each other Vehicle and creature you control enters with an additional +1/+1 counter on it if its mana value is 4 or less. Otherwise, it enters with three additional +1/+1 counters on it.",
    "Crew 3"
  ]

def ticketTortoise : CardDef :=
  fromOracle [
    "Ticket Tortoise",
    "{2}",
    "Artifact Creature — Turtle",
    "3/1",
    "Defender",
    "When this creature enters, if an opponent controls more lands than you, you create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def tradeTheHelm : CardDef :=
  fromOracle [
    "Trade the Helm",
    "{4}{U}",
    "Sorcery",
    "Exchange control of target artifact or creature you control and target artifact or creature an opponent controls.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def transitMage : CardDef :=
  fromOracle [
    "Transit Mage",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/2",
    "When this creature enters, you may search your library for an artifact card with mana value 4 or 5, reveal it, put it into your hand, then shuffle."
  ]

def tripUp : CardDef :=
  fromOracle [
    "Trip Up",
    "{3}{U}",
    "Instant",
    "Target nonland permanent's owner puts it on their choice of the top or bottom of their library.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def tuneUp : CardDef :=
  fromOracle [
    "Tune Up",
    "{3}{W}",
    "Sorcery",
    "Return target artifact card from your graveyard to the battlefield. If it's a Vehicle, it becomes an artifact creature."
  ]

def tyroxSauridTyrant : CardDef :=
  fromOracle [
    "Tyrox, Saurid Tyrant",
    "{1}{R}",
    "Legendary Creature — Dinosaur Warrior",
    "4/1"
  ]

def unstoppablePlan : CardDef :=
  fromOracle [
    "Unstoppable Plan",
    "{2}{U}",
    "Enchantment",
    "At the beginning of your end step, untap all nonland permanents you control."
  ]

def unswervingSloth : CardDef :=
  fromOracle [
    "Unswerving Sloth",
    "{3}{W}{W}",
    "Creature — Sloth Mount",
    "5/5",
    "Whenever this creature attacks while saddled, it gains indestructible until end of turn. Untap all creatures you control.",
    "Saddle 4 (Tap any number of other creatures you control with total power 4 or more: This Mount becomes saddled until end of turn. Saddle only as a sorcery.)"
  ]

def valorsFlagship : CardDef :=
  fromOracle [
    "Valor's Flagship",
    "{4}{W}{W}{W}",
    "Legendary Artifact — Vehicle",
    "7/7",
    "Flying, first strike, lifelink",
    "Crew 3",
    "Cycling {X}{2}{W} ({X}{2}{W}, Discard this card: Draw a card.)",
    "When you cycle this card, create X 1/1 colorless Pilot creature tokens with \"This token saddles Mounts and crews Vehicles as though its power were 2 greater.\""
  ]

def veloheartBike : CardDef :=
  fromOracle [
    "Veloheart Bike",
    "{2}{G}",
    "Artifact — Vehicle",
    "4/2",
    "When this Vehicle enters, you gain 2 life.",
    "{T}: Add one mana of any color.",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def venomsacLagac : CardDef :=
  fromOracle [
    "Venomsac Lagac",
    "{1}{G}",
    "Creature — Lizard Mount",
    "2/1",
    "Deathtouch",
    "Whenever this creature attacks while saddled, it gets +0/+3 until end of turn.",
    "Saddle 2 (Tap any number of other creatures you control with total power 2 or more: This Mount becomes saddled until end of turn. Saddle only as a sorcery.)"
  ]

def veteranBeastrider : CardDef :=
  fromOracle [
    "Veteran Beastrider",
    "{1}{G}{W}",
    "Creature — Human Knight",
    "3/4",
    "At the beginning of your end step, untap each creature you control.",
    "{2}{G}{W}: Creatures you control get +1/+1 until end of turn."
  ]

def vnwxtVerboseHost : CardDef :=
  fromOracle [
    "Vnwxt, Verbose Host",
    "{1}{U}",
    "Legendary Creature — Homunculus",
    "0/4",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "You have no maximum hand size.",
    "Max speed — If you would draw a card, draw two cards instead."
  ]

def voyageHome : CardDef :=
  fromOracle [
    "Voyage Home",
    "{5}{W}{U}",
    "Sorcery",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)",
    "You draw three cards and gain 3 life."
  ]

def voyagerGlidecar : CardDef :=
  fromOracle [
    "Voyager Glidecar",
    "{W}",
    "Artifact — Vehicle",
    "2/3",
    "When this Vehicle enters, scry 1.",
    "Tap three other untapped creatures you control: Until end of turn, this Vehicle becomes an artifact creature and gains flying. Put a +1/+1 counter on it.",
    "Crew 1"
  ]

def voyagerQuickwelder : CardDef :=
  fromOracle [
    "Voyager Quickwelder",
    "{2}{W}",
    "Artifact Creature — Robot Artificer",
    "2/4",
    "Artifact spells you cast cost {1} less to cast."
  ]

def walkingSarcophagus : CardDef :=
  fromOracle [
    "Walking Sarcophagus",
    "{2}",
    "Artifact Creature — Zombie Cat",
    "2/1",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "Max speed — This creature gets +1/+2."
  ]

def wastewoodVerge : CardDef :=
  fromOracle [
    "Wastewood Verge",
    "Land",
    "{T}: Add {G}.",
    "{T}: Add {B}. Activate only if you control a Swamp or a Forest."
  ]

def waxenShapethief : CardDef :=
  fromOracle [
    "Waxen Shapethief",
    "{3}{U}",
    "Creature — Shapeshifter",
    "0/0",
    "Flash",
    "You may have this creature enter as a copy of an artifact or creature you control.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def webstrikeElite : CardDef :=
  fromOracle [
    "Webstrike Elite",
    "{G}{G}",
    "Creature — Insect Archer",
    "3/3",
    "Reach",
    "Cycling {X}{G}{G} ({X}{G}{G}, Discard this card: Draw a card.)",
    "When you cycle this card, destroy up to one target artifact or enchantment with mana value X."
  ]

def wickerfolkIndomitable : CardDef :=
  fromOracle [
    "Wickerfolk Indomitable",
    "{3}{B}",
    "Artifact Creature — Scarecrow",
    "4/3",
    "You may cast this card from your graveyard by paying 2 life and sacrificing an artifact or creature in addition to paying its other costs."
  ]

def wildRoads : CardDef :=
  fromOracle [
    "Wild Roads",
    "Land",
    "This land enters tapped unless you control a Mount or Vehicle.",
    "{T}: Add {G}.",
    "{1}{G}, {T}, Sacrifice this land: Create a 1/1 colorless Pilot creature token with \"This token saddles Mounts and crews Vehicles as though its power were 2 greater.\" Activate only as a sorcery."
  ]

def willowrushVerge : CardDef :=
  fromOracle [
    "Willowrush Verge",
    "Land",
    "{T}: Add {U}.",
    "{T}: Add {G}. Activate only if you control a Forest or an Island."
  ]

def winterCursedRider : CardDef :=
  fromOracle [
    "Winter, Cursed Rider",
    "{U}{B}",
    "Legendary Creature — Human Warlock",
    "3/2",
    "Ward—Pay 2 life.",
    "Artifacts you control have \"Ward—Pay 2 life.\"",
    "Exhaust — {2}{U}{B}, {T}, Exile X artifact cards from your graveyard: Each other nonartifact creature gets -X/-X until end of turn. (Activate each exhaust ability only once.)"
  ]

def wreckRemover : CardDef :=
  fromOracle [
    "Wreck Remover",
    "{4}",
    "Artifact Creature — Construct",
    "3/4",
    "Whenever this creature enters or attacks, exile up to one target card from a graveyard. You gain 1 life.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def wreckageWickerfolk : CardDef :=
  fromOracle [
    "Wreckage Wickerfolk",
    "{1}{B}",
    "Artifact Creature — Scarecrow",
    "1/3",
    "Flying",
    "When this creature enters, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def wretchedDoll : CardDef :=
  fromOracle [
    "Wretched Doll",
    "{1}{B}",
    "Artifact Creature — Toy",
    "3/1",
    "{B}, {T}: Surveil 1. (Look at the top card of your library. You may put that card into your graveyard.)"
  ]

def zahurGlorysPast : CardDef :=
  fromOracle [
    "Zahur, Glory's Past",
    "{W}{B}",
    "Legendary Creature — Zombie Cat Warrior",
    "3/2",
    "Start your engines! (If you have no speed, it starts at 1. It increases once on each of your turns when an opponent loses life. Max speed is 4.)",
    "Sacrifice another creature: Surveil 1. Activate only once each turn.",
    "Max speed — Whenever a nontoken creature you control dies, create a tapped 2/2 black Zombie creature token."
  ]

/-- Every unique playable card in *Aetherdrift* (DFT). -/
@[irreducible, noinline] def aetherdriftCards : Array CardDef := #[
  aatchikEmeraldRadian, adrenalineJockey, aetherSyphon, aetherjacket,
  afterburnerExpert, agonasaurRex, airResponseUnit, alacrianArmory,
  alacrianJaguar, amonkhetRaceway, ancientVendetta, apocalypseRunner,
  autarchMammoth, avishkarRaceway, backOnTrack, basriTomorrowsChampion,
  beastriderVanguard, bestowGreatness, bleachboneVerge, bloodfellCaves,
  bloodghast, blossomingSands, boomScholar, boommobile,
  boostedSloop, bounceOff, brightfieldGlider, brightfieldMustang,
  brightglassGearhulk, broadcastRambler, broadsideBarrage, brokenWings,
  broodheartEngine, bulwarkOx, burnerRocket, burnoutBashtronaut,
  caelornaCoralTyrant, cameraLauncher, canyonVaulter, captainHowlerSeaScourge,
  caradoraHeartOfAlacria, carrionCruiser, chandraSparkHunter, chitinGravestalker,
  clamorousIronclad, cloudspireCaptain, cloudspireCoordinator, cloudspireSkycycle,
  coalstokeGearhulk, collisionCourse, countOnLuck, countryRoads,
  crashAndBurn, cryptcallerChariot, curseclothWrappings, darettiRocketeerEngineer,
  daringMechanic, deathlessPilot, debrisBeetle, defendTheRider,
  demonicJunker, detentionChariot, dismalBackwater, districtMascot,
  diversionUnit, draconauticsEngineer, dracosaurAuxiliary, dredgersInsight,
  duneDrifter, dynamiteDiver, earthrumbler, elvishRefueler,
  embalmedAscendant, endriderCatalyzer, endriderSpikespitter, engineRat,
  explosiveGetaway, fangGuardian, fangDruidSummoner, farFortuneEndBoss,
  fearlessSwashbuckler, floodTheEngine, forest, foulRoads,
  fuelTheFlames, fullThrottle, gallantStrike, gasGuzzler,
  gastalBlockbuster, gastalRaider, gastalThrillroller, gastalThrillseeker,
  gearseekerSerpent, gildedGhoda, glitchGhostSurveyor, gloryheathLynx,
  goblinSurveyor, gontiNightMinister, greasewrenchGoblin, greenbeltGuardian,
  grimBauble, grimJavelineer, guardianSunmare, guidelightMatrix,
  guidelightOptimizer, guidelightPathmaker, guidelightSynergist, hauntTheNetwork,
  hauntedHellride, hazardOfTheDunes, hazoretGodseeker, hellishSideswipe,
  hourOfVictory, howlersHeavy, howlsquadHeavy, hulldrifter,
  interfaceAce, intimidationTactics, island, jibbirikOmnivore,
  jungleHollow, kalakscionHungerTyrant, keenBuccaneer, ketramoseTheNewDawn,
  kickoffCelebrations, kolodinTriumphCaster, lagorinSoulOfAlacria, leoninSurveyor,
  lifecraftEngine, lightningStrike, lightshieldParry, lightwheelEnhancements,
  locustSpray, lootThePathfinder, lotusguardDisciple, loxodonSurveyor,
  lumberingWorldwagon, magmakinArtillerist, maraudingMako, marchOfTheWorldOoze,
  marketbackWalker, marshalsPathcruiser, maximumOverdrive, memoryGuardian,
  mendicantCoreGuidelight, midnightMangler, migratingKetradon, mimeoplasmReveredOne,
  mindspringMerfolk, moltTender, momentumBreaker, monumentToEndurance,
  mountain, muYanlingWindRider, muragandaRaceway, mutantSurveyor,
  nestingBot, nightMarket, nimbleThopterist, oildeepGearhulk,
  oozePatrol, outpaceOblivion, oviyaAutomechArtisan, pacesetterParagon,
  pactdollTerror, pedalToTheMetal, perilousSnare, pitAutomaton,
  plains, plowThrough, pointTheWay, possessionEngine,
  potholeMole, prideOfTheRoad, prowcatcherSpecialist, pushTheLimit,
  pyrewoodGearhulk, quagFeast, racersScoreboard, radiantLotus,
  rangersAetherhive, rangersRefueler, recklessVelocitaur, redshiftRocketeerChief,
  reefRoads, regalImperiosaur, repurposingBay, ridesEnd,
  ripclawWrangler, riptideGearhulk, riseFromTheWreck, risenNecroregent,
  riskyShortcut, riverchurnMonument, riverpyreVerge, roadRage,
  roadsideAssistance, roadsideBlowout, rocketeerBoostbuggy, rockyRoads,
  roverBlades, ruggedHighlands, runOver, sabSunenLuxaEmbodied,
  sabotageStrategist, salvationEngine, samutTheDrivingForce, scouredBarrens,
  scrapCompactor, scroungingSkyray, shefetArchfiend, silkenStrength,
  sitaVarmaMaskedRacer, skyboxFerry, skycrash, skyseersChariot,
  skyserpentSeeker, skystreakEngineer, slickImitator, spectacularPileup,
  spectralInterference, spellPierce, spikeshellHarrier, spinOut,
  spireMechcycle, spotcycleScouter, stallOut, stampedingScurryfoot,
  startingColumn, stockUp, streakingOilgorger, sunbillowVerge,
  sundialDawnTyrant, swamp, swiftwaterCliffs, swiftwingAssailant,
  syphonFuel, terrianWorldTyrant, theAetherspark, theLastRide,
  theSpeedDemon, thopterFabricator, thornwoodFalls, thunderheadGunner,
  thunderingBroodwagon, thunderousVelocipede, ticketTortoise, tradeTheHelm,
  tranquilCove, transitMage, tripUp, tuneUp,
  tyroxSauridTyrant, unstoppablePlan, unswervingSloth, valorsFlagship,
  veloheartBike, venomsacLagac, veteranBeastrider, vnwxtVerboseHost,
  voyageHome, voyagerGlidecar, voyagerQuickwelder, walkingSarcophagus,
  wastewoodVerge, waxenShapethief, webstrikeElite, wickerfolkIndomitable,
  wildRoads, willowrushVerge, windScarredCrag, winterCursedRider,
  wreckRemover, wreckageWickerfolk, wretchedDoll, zahurGlorysPast
]

end Mtg.Engine.Catalog
