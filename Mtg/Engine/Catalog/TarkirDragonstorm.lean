import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.StarTrekCommander

/-!
# Tarkir: Dragonstorm catalog

Oracle characteristics for every unique playable card in
*Tarkir: Dragonstorm* (TDM). Each new card is defined by its official Gatherer
Oracle text, and every rules line is modeled: no card keeps a line as printed
text. Reprints already defined in earlier catalog modules (the five basic lands,
`Duty Beyond Death`, `Evolving Wilds`, `Frontier Bivouac`, `Knockout Maneuver`,
`Mystic Monastery`, `Nomad Outpost`, `Opulent Palace`, `Sandsteppe Citadel`,
and `Windcrag Siege`) are reused directly.

Source: Gatherer set `TDM` (https://gatherer.wizards.com/sets/TDM; 451 English
printings deduplicating to 276 unique playable Oracle cards). When Scryfall
does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def abzanDevotee : CardDef :=
  fromOracle [
    "Abzan Devotee",
    "{1}{B}",
    "Creature — Dog Cleric",
    "2/1",
    "{1}: Add {W}, {B}, or {G}. Activate only once each turn.",
    "{2}{B}: Return this card from your graveyard to your hand."
  ]

def abzanMonument : CardDef :=
  fromOracle [
    "Abzan Monument",
    "{2}",
    "Artifact",
    "When this artifact enters, search your library for a basic Plains, Swamp, or Forest card, reveal it, put it into your hand, then shuffle.",
    "{1}{W}{B}{G}, {T}, Sacrifice this artifact: Create an X/X white Spirit creature token, where X is the greatest toughness among creatures you control. Activate only as a sorcery."
  ]

def adornedCrocodile : CardDef :=
  fromOracle [
    "Adorned Crocodile",
    "{4}{B}",
    "Creature — Crocodile",
    "5/3",
    "When this creature dies, create a 2/2 black Zombie Druid creature token.",
    "Renew — {B}, Exile this card from your graveyard: Put a +1/+1 counter on target creature. Activate only as a sorcery."
  ]

def aegisSculptor : CardDef :=
  fromOracle [
    "Aegis Sculptor",
    "{3}{U}",
    "Creature — Bird Wizard",
    "2/3",
    "Flying",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "At the beginning of your upkeep, you may exile two cards from your graveyard. If you do, put a +1/+1 counter on this creature."
  ]

def agentOfKotis : CardDef :=
  fromOracle [
    "Agent of Kotis",
    "{1}{U}",
    "Creature — Human Rogue",
    "2/1",
    "Renew — {3}{U}, Exile this card from your graveyard: Put two +1/+1 counters on target creature. Activate only as a sorcery."
  ]

def aggressiveNegotiations : CardDef :=
  fromOracle [
    "Aggressive Negotiations",
    "{2}{B}",
    "Sorcery",
    "Target opponent reveals their hand. You choose a nonland card from it and exile that card. Put a +1/+1 counter on up to one target creature you control."
  ]

def ainokWayfarer : CardDef :=
  fromOracle [
    "Ainok Wayfarer",
    "{1}{G}",
    "Creature — Dog Scout",
    "1/1",
    "When this creature enters, mill three cards. You may put a land card from among them into your hand. If you don't, put a +1/+1 counter on this creature. (To mill three cards, put the top three cards of your library into your graveyard.)"
  ]

def alchemistsAssistant : CardDef :=
  fromOracle [
    "Alchemist's Assistant",
    "{1}{B}",
    "Creature — Monkey",
    "2/1",
    "Lifelink",
    "Renew — {1}{B}, Exile this card from your graveyard: Put a lifelink counter on target creature. Activate only as a sorcery."
  ]

def aleshasLegacy : CardDef :=
  fromOracle [
    "Alesha's Legacy",
    "{1}{B}",
    "Instant",
    "Target creature you control gains deathtouch and indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def allOutAssault : CardDef :=
  fromOracle [
    "All-Out Assault",
    "{2}{R}{W}{B}",
    "Enchantment",
    "Creatures you control get +1/+1 and have deathtouch.",
    "When this enchantment enters, if it's your main phase, there is an additional combat phase after this phase followed by an additional main phase. When you next attack this turn, untap each creature you control."
  ]

def amblingStormshell : CardDef :=
  fromOracle [
    "Ambling Stormshell",
    "{3}{U}{U}",
    "Creature — Turtle",
    "5/9",
    "Ward {2}",
    "Whenever this creature attacks, put three stun counters on it and draw three cards. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Whenever you cast a Turtle spell, untap this creature."
  ]

def anafenzaUnyieldingLineage : CardDef :=
  fromOracle [
    "Anafenza, Unyielding Lineage",
    "{2}{W}",
    "Legendary Creature — Spirit Soldier",
    "2/2",
    "Flash",
    "First strike",
    "Whenever another nontoken creature you control dies, Anafenza endures 2. (Put two +1/+1 counters on it or create a 2/2 white Spirit creature token.)"
  ]

def arashinSunshield : CardDef :=
  fromOracle [
    "Arashin Sunshield",
    "{3}{W}",
    "Creature — Human Warrior",
    "3/4",
    "When this creature enters, exile up to two target cards from a single graveyard.",
    "{W}, {T}: Tap target creature."
  ]

def armamentDragon : CardDef :=
  fromOracle [
    "Armament Dragon",
    "{3}{W}{B}{G}",
    "Creature — Dragon",
    "3/4",
    "Flying",
    "When this creature enters, distribute three +1/+1 counters among one, two, or three target creatures you control."
  ]

def attunedHunter : CardDef :=
  fromOracle [
    "Attuned Hunter",
    "{2}{G}",
    "Creature — Human Ranger",
    "3/3",
    "Trample",
    "Whenever one or more cards leave your graveyard during your turn, put a +1/+1 counter on this creature."
  ]

def auroralProcession : CardDef :=
  fromOracle [
    "Auroral Procession",
    "{G}{U}",
    "Instant",
    "Return target card from your graveyard to your hand."
  ]

def avengerOfTheFallen : CardDef :=
  fromOracle [
    "Avenger of the Fallen",
    "{2}{B}",
    "Creature — Human Warrior",
    "2/4",
    "Deathtouch",
    "Mobilize X, where X is the number of creature cards in your graveyard. (Whenever this creature attacks, create X tapped and attacking 1/1 red Warrior creature tokens. Sacrifice them at the beginning of the next end step.)"
  ]

def awakenTheHonoredDead : CardDef :=
  fromOracle [
    "Awaken the Honored Dead",
    "{B}{G}{U}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Destroy target nonland permanent.",
    "II — Mill three cards.",
    "III — You may discard a card. When you do, return target creature or land card from your graveyard to your hand."
  ]

def barrensteppeSiege : CardDef :=
  fromOracle [
    "Barrensteppe Siege",
    "{2}{W}{B}",
    "Enchantment",
    "As this enchantment enters, choose Abzan or Mardu.",
    "• Abzan — At the beginning of your end step, put a +1/+1 counter on each creature you control.",
    "• Mardu — At the beginning of your end step, if a creature died under your control this turn, each opponent sacrifices a creature of their choice."
  ]

def bearerOfGlory : CardDef :=
  fromOracle [
    "Bearer of Glory",
    "{1}{W}",
    "Creature — Human Soldier",
    "2/1",
    "During your turn, this creature has first strike.",
    "{4}{W}: Creatures you control get +1/+1 until end of turn."
  ]

def betorKinToAll : CardDef :=
  fromOracle [
    "Betor, Kin to All",
    "{2}{W}{B}{G}",
    "Legendary Creature — Spirit Dragon",
    "5/7",
    "Flying",
    "At the beginning of your end step, if creatures you control have total toughness 10 or greater, draw a card. Then if creatures you control have total toughness 20 or greater, untap each creature you control. Then if creatures you control have total toughness 40 or greater, each opponent loses half their life, rounded up."
  ]

def bewilderingBlizzard : CardDef :=
  fromOracle [
    "Bewildering Blizzard",
    "{4}{U}{U}",
    "Instant",
    "Draw three cards. Creatures your opponents control get -3/-0 until end of turn."
  ]

def bloodfellCaves : CardDef :=
  fromOracle [
    "Bloodfell Caves",
    "Land",
    "This land enters tapped.",
    "When this land enters, you gain 1 life.",
    "{T}: Add {B} or {R}."
  ]

def bloomvineRegent : CardDef :=
  fromOracle [
    "Bloomvine Regent",
    "{3}{G}{G}",
    "Creature — Dragon",
    "4/5",
    "Flying",
    "Whenever this creature or another Dragon you control enters, you gain 3 life.",
    "//OMEN//",
    "Claim Territory",
    "{2}{G}",
    "Sorcery — Omen",
    "Search your library for up to two basic Forest cards, reveal them, put one onto the battlefield tapped and the other into your hand, then shuffle. (Also shuffle this card.)"
  ]

def blossomingSands : CardDef :=
  fromOracle [
    "Blossoming Sands",
    "Land",
    "This land enters tapped.",
    "When this land enters, you gain 1 life.",
    "{T}: Add {G} or {W}."
  ]

def boneCairnButcher : CardDef :=
  fromOracle [
    "Bone-Cairn Butcher",
    "{1}{R}{W}{B}",
    "Creature — Demon",
    "4/4",
    "Mobilize 2 (Whenever this creature attacks, create two tapped and attacking 1/1 red Warrior creature tokens. Sacrifice them at the beginning of the next end step.)",
    "Attacking tokens you control have deathtouch."
  ]

def boulderbornDragon : CardDef :=
  fromOracle [
    "Boulderborn Dragon",
    "{5}",
    "Artifact Creature — Dragon",
    "3/3",
    "Flying, vigilance",
    "Whenever this creature attacks, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def breachingDragonstorm : CardDef :=
  fromOracle [
    "Breaching Dragonstorm",
    "{4}{R}",
    "Enchantment",
    "When this enchantment enters, exile cards from the top of your library until you exile a nonland card. You may cast it without paying its mana cost if that spell's mana value is 8 or less. If you don't, put that card into your hand.",
    "When a Dragon you control enters, return this enchantment to its owner's hand."
  ]

def callTheSpiritDragons : CardDef :=
  fromOracle [
    "Call the Spirit Dragons",
    "{W}{U}{B}{R}{G}",
    "Enchantment",
    "Dragons you control have indestructible.",
    "At the beginning of your upkeep, for each color, put a +1/+1 counter on a Dragon you control of that color. If you put +1/+1 counters on five Dragons this way, you win the game."
  ]

def causticExhale : CardDef :=
  fromOracle [
    "Caustic Exhale",
    "{B}",
    "Instant",
    "As an additional cost to cast this spell, behold a Dragon or pay {1}. (To behold a Dragon, choose a Dragon you control or reveal a Dragon card from your hand.)",
    "Target creature gets -3/-3 until end of turn."
  ]

def championOfDusan : CardDef :=
  fromOracle [
    "Champion of Dusan",
    "{2}{G}",
    "Creature — Human Warrior",
    "4/2",
    "Trample",
    "Renew — {1}{G}, Exile this card from your graveyard: Put a +1/+1 counter and a trample counter on target creature. Activate only as a sorcery."
  ]

def channeledDragonfire : CardDef :=
  fromOracle [
    "Channeled Dragonfire",
    "{R}",
    "Sorcery",
    "Channeled Dragonfire deals 2 damage to any target.",
    "Harmonize {5}{R}{R} (You may cast this card from your graveyard for its harmonize cost. You may tap a creature you control to reduce that cost by {X}, where X is its power. Then exile this spell.)"
  ]

def clarionConqueror : CardDef :=
  fromOracle [
    "Clarion Conqueror",
    "{2}{W}",
    "Creature — Dragon",
    "3/3",
    "Flying",
    "Activated abilities of artifacts, creatures, and planeswalkers can't be activated."
  ]

def constrictorSage : CardDef :=
  fromOracle [
    "Constrictor Sage",
    "{4}{U}",
    "Creature — Snake Wizard",
    "4/4",
    "When this creature enters, tap target creature an opponent controls and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Renew — {2}{U}, Exile this card from your graveyard: Tap target creature an opponent controls and put a stun counter on it. Activate only as a sorcery."
  ]

def coordinatedManeuver : CardDef :=
  fromOracle [
    "Coordinated Maneuver",
    "{1}{W}",
    "Instant",
    "Choose one —",
    "• Coordinated Maneuver deals damage equal to the number of creatures you control to target creature or planeswalker.",
    "• Destroy target enchantment."
  ]

def coriMountainMonastery : CardDef :=
  fromOracle [
    "Cori Mountain Monastery",
    "Land",
    "This land enters tapped unless you control a Plains or an Island.",
    "{T}: Add {R}.",
    "{3}{R}, {T}: Exile the top card of your library. Until the end of your next turn, you may play that card."
  ]

def coriMountainStalwart : CardDef :=
  fromOracle [
    "Cori Mountain Stalwart",
    "{1}{R}{W}",
    "Creature — Human Monk",
    "3/3",
    "Flurry — Whenever you cast your second spell each turn, this creature deals 2 damage to each opponent and you gain 2 life."
  ]

def coriSteelCutter : CardDef :=
  fromOracle [
    "Cori-Steel Cutter",
    "{1}{R}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1 and has trample and haste.",
    "Flurry — Whenever you cast your second spell each turn, create a 1/1 white Monk creature token with prowess. You may attach this Equipment to it. (Whenever you cast a noncreature spell, the token gets +1/+1 until end of turn.)",
    "Equip {1}{R}"
  ]

def corrodingDragonstorm : CardDef :=
  fromOracle [
    "Corroding Dragonstorm",
    "{1}{B}",
    "Enchantment",
    "When this enchantment enters, each opponent loses 2 life and you gain 2 life. Surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "When a Dragon you control enters, return this enchantment to its owner's hand."
  ]

def craterhoofBehemoth : CardDef :=
  fromOracle [
    "Craterhoof Behemoth",
    "{5}{G}{G}{G}",
    "Creature — Beast",
    "5/5",
    "Haste",
    "When this creature enters, creatures you control gain trample and get +X/+X until end of turn, where X is the number of creatures you control."
  ]

def cruelTruths : CardDef :=
  fromOracle [
    "Cruel Truths",
    "{3}{B}",
    "Instant",
    "Surveil 2, then draw two cards. You lose 2 life. (To surveil 2, look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def dalkovanEncampment : CardDef :=
  fromOracle [
    "Dalkovan Encampment",
    "Land",
    "This land enters tapped unless you control a Swamp or a Mountain.",
    "{T}: Add {W}.",
    "{2}{W}, {T}: Whenever you attack this turn, create two 1/1 red Warrior creature tokens that are tapped and attacking. Sacrifice them at the beginning of the next end step."
  ]

def dalkovanPackbeasts : CardDef :=
  fromOracle [
    "Dalkovan Packbeasts",
    "{2}{W}",
    "Creature — Ox",
    "0/4",
    "Vigilance",
    "Mobilize 3 (Whenever this creature attacks, create three tapped and attacking 1/1 red Warrior creature tokens. Sacrifice them at the beginning of the next end step.)"
  ]

def deathBegetsLife : CardDef :=
  fromOracle [
    "Death Begets Life",
    "{5}{B}{G}{U}",
    "Sorcery",
    "Destroy all creatures and enchantments. Draw a card for each permanent destroyed this way."
  ]

def defibrillatingCurrent : CardDef :=
  fromOracle [
    "Defibrillating Current",
    "{2/R}{2/W}{2/B}",
    "Sorcery",
    "Defibrillating Current deals 4 damage to target creature or planeswalker and you gain 2 life."
  ]

def deltaBloodflies : CardDef :=
  fromOracle [
    "Delta Bloodflies",
    "{1}{B}",
    "Creature — Insect",
    "1/2",
    "Flying",
    "Whenever this creature attacks, if you control a creature with a counter on it, each opponent loses 1 life."
  ]

def descendantOfStorms : CardDef :=
  fromOracle [
    "Descendant of Storms",
    "{W}",
    "Creature — Human Soldier",
    "2/1",
    "Whenever this creature attacks, you may pay {1}{W}. If you do, it endures 1. (Put a +1/+1 counter on it or create a 1/1 white Spirit creature token.)"
  ]

def desperateMeasures : CardDef :=
  fromOracle [
    "Desperate Measures",
    "{B}",
    "Instant",
    "Target creature gets +1/-1 until end of turn. When it dies under your control this turn, draw two cards."
  ]

def devotedDuelist : CardDef :=
  fromOracle [
    "Devoted Duelist",
    "{1}{R}",
    "Creature — Goblin Monk",
    "2/1",
    "Haste",
    "Flurry — Whenever you cast your second spell each turn, this creature deals 1 damage to each opponent."
  ]

def dirgurIslandDragon : CardDef :=
  fromOracle [
    "Dirgur Island Dragon",
    "{5}{U}",
    "Creature — Dragon",
    "4/4",
    "Flying",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "//OMEN//",
    "Skimming Strike",
    "{1}{U}",
    "Instant — Omen",
    "Tap up to one target creature. Draw a card. (Then shuffle this card into its owner's library.)"
  ]

def dismalBackwater : CardDef :=
  fromOracle [
    "Dismal Backwater",
    "Land",
    "This land enters tapped.",
    "When this land enters, you gain 1 life.",
    "{T}: Add {U} or {B}."
  ]

def dispellingExhale : CardDef :=
  fromOracle [
    "Dispelling Exhale",
    "{1}{U}",
    "Instant",
    "As an additional cost to cast this spell, you may behold a Dragon. (You may choose a Dragon you control or reveal a Dragon card from your hand.)",
    "Counter target spell unless its controller pays {2}. If a Dragon was beheld, counter that spell unless its controller pays {4} instead."
  ]

def disruptiveStormbrood : CardDef :=
  fromOracle [
    "Disruptive Stormbrood",
    "{4}{G}",
    "Creature — Dragon",
    "3/3",
    "Flying",
    "When this creature enters, destroy up to one target artifact or enchantment.",
    "//OMEN//",
    "Petty Revenge",
    "{1}{B}",
    "Sorcery — Omen",
    "Destroy target creature with power 3 or less. (Then shuffle this card into its owner's library.)"
  ]

def dracogenesis : CardDef :=
  fromOracle [
    "Dracogenesis",
    "{6}{R}{R}",
    "Enchantment",
    "You may cast Dragon spells without paying their mana costs."
  ]

def dragonSniper : CardDef :=
  fromOracle [
    "Dragon Sniper",
    "{G}",
    "Creature — Human Archer",
    "1/1",
    "Reach, vigilance, deathtouch"
  ]

def dragonsPrey : CardDef :=
  fromOracle [
    "Dragon's Prey",
    "{2}{B}",
    "Instant",
    "This spell costs {2} more to cast if it targets a Dragon.",
    "Destroy target creature."
  ]

def dragonbackAssault : CardDef :=
  fromOracle [
    "Dragonback Assault",
    "{3}{G}{U}{R}",
    "Enchantment",
    "When this enchantment enters, it deals 3 damage to each creature and each planeswalker.",
    "Landfall — Whenever a land you control enters, create a 4/4 red Dragon creature token with flying."
  ]

def dragonbackLancer : CardDef :=
  fromOracle [
    "Dragonback Lancer",
    "{3}{W}",
    "Creature — Human Soldier",
    "3/3",
    "Flying",
    "Mobilize 1 (Whenever this creature attacks, create a tapped and attacking 1/1 red Warrior creature token. Sacrifice it at the beginning of the next end step.)"
  ]

def dragonbroodsRelic : CardDef :=
  fromOracle [
    "Dragonbroods' Relic",
    "{1}{G}",
    "Artifact",
    "{T}, Tap an untapped creature you control: Add one mana of any color.",
    "{3}{W}{U}{B}{R}{G}, Sacrifice this artifact: Create a 4/4 Dragon creature token named Reliquary Dragon that's all colors. It has flying, lifelink, and \"When this token enters, it deals 3 damage to any target.\" Activate only as a sorcery."
  ]

def dragonclawStrike : CardDef :=
  fromOracle [
    "Dragonclaw Strike",
    "{2/G}{2/U}{2/R}",
    "Sorcery",
    "Double the power and toughness of target creature you control until end of turn. Then it fights up to one target creature an opponent controls. (Each deals damage equal to its power to the other.)"
  ]

def dragonfireBlade : CardDef :=
  fromOracle [
    "Dragonfire Blade",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2 and has hexproof from monocolored.",
    "Equip {4}. This ability costs {1} less to activate for each color of the creature it targets."
  ]

def dragonologist : CardDef :=
  fromOracle [
    "Dragonologist",
    "{2}{U}",
    "Creature — Human Wizard",
    "1/3",
    "When this creature enters, look at the top six cards of your library. You may reveal an instant, sorcery, or Dragon card from among them and put it into your hand. Put the rest on the bottom of your library in a random order.",
    "Untapped Dragons you control have hexproof."
  ]

def dragonstormForecaster : CardDef :=
  fromOracle [
    "Dragonstorm Forecaster",
    "{U}",
    "Creature — Human Scout",
    "0/3",
    "{2}, {T}: Search your library for a card named Dragonstorm Globe or Boulderborn Dragon, reveal it, put it into your hand, then shuffle."
  ]

def dragonstormGlobe : CardDef :=
  fromOracle [
    "Dragonstorm Globe",
    "{3}",
    "Artifact",
    "Each Dragon you control enters with an additional +1/+1 counter on it.",
    "{T}: Add one mana of any color."
  ]

def dusyutEarthcarver : CardDef :=
  fromOracle [
    "Dusyut Earthcarver",
    "{5}{G}",
    "Creature — Elephant Druid",
    "4/4",
    "Reach",
    "When this creature enters, it endures 3. (Put three +1/+1 counters on it or create a 3/3 white Spirit creature token.)"
  ]

def effortlessMaster : CardDef :=
  fromOracle [
    "Effortless Master",
    "{2}{U}{R}",
    "Creature — Orc Monk",
    "4/3",
    "Vigilance",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "This creature enters with two +1/+1 counters on it if you've cast two or more spells this turn."
  ]

def elspethStormSlayer : CardDef :=
  fromOracle [
    "Elspeth, Storm Slayer",
    "{3}{W}{W}",
    "Legendary Planeswalker — Elspeth",
    "Loyalty: 5",
    "If one or more tokens would be created under your control, twice that many of those tokens are created instead.",
    "+1: Create a 1/1 white Soldier creature token.",
    "0: Put a +1/+1 counter on each creature you control. Those creatures gain flying until your next turn.",
    "−3: Destroy target creature an opponent controls with mana value 3 or greater."
  ]

def embermouthSentinel : CardDef :=
  fromOracle [
    "Embermouth Sentinel",
    "{2}",
    "Artifact Creature — Chimera",
    "2/1",
    "When this creature enters, you may search your library for a basic land card, reveal it, then shuffle and put that card on top. If you control a Dragon, put that card onto the battlefield tapped instead."
  ]

def encroachingDragonstorm : CardDef :=
  fromOracle [
    "Encroaching Dragonstorm",
    "{3}{G}",
    "Enchantment",
    "When this enchantment enters, search your library for up to two basic land cards, put them onto the battlefield tapped, then shuffle.",
    "When a Dragon you control enters, return this enchantment to its owner's hand."
  ]

def equilibriumAdept : CardDef :=
  fromOracle [
    "Equilibrium Adept",
    "{3}{R}",
    "Creature — Dog Monk",
    "2/4",
    "When this creature enters, exile the top card of your library. Until the end of your next turn, you may play that card.",
    "Flurry — Whenever you cast your second spell each turn, this creature gains double strike until end of turn."
  ]

def eshkiDragonclaw : CardDef :=
  fromOracle [
    "Eshki Dragonclaw",
    "{1}{G}{U}{R}",
    "Legendary Creature — Human Warrior",
    "4/4",
    "Vigilance, trample, ward {1}",
    "At the beginning of combat on your turn, if you've cast both a creature spell and a noncreature spell this turn, draw a card and put two +1/+1 counters on Eshki Dragonclaw."
  ]

def essenceAnchor : CardDef :=
  fromOracle [
    "Essence Anchor",
    "{2}{U}",
    "Artifact",
    "At the beginning of your upkeep, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)",
    "{T}: Create a 2/2 black Zombie Druid creature token. Activate only during your turn and only if a card left your graveyard this turn."
  ]

def fangkeepersFamiliar : CardDef :=
  fromOracle [
    "Fangkeeper's Familiar",
    "{1}{B}{G}{U}",
    "Creature — Snake",
    "3/3",
    "Flash",
    "When this creature enters, choose one —",
    "• You gain 3 life and surveil 3. (Look at the top three cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "• Destroy target enchantment.",
    "• Counter target creature spell."
  ]

def felotharDawnOfTheAbzan : CardDef :=
  fromOracle [
    "Felothar, Dawn of the Abzan",
    "{W}{B}{G}",
    "Legendary Creature — Human Warrior",
    "3/3",
    "Trample",
    "Whenever Felothar enters or attacks, you may sacrifice a nonland permanent. When you do, put a +1/+1 counter on each creature you control."
  ]

def feralDeathgorger : CardDef :=
  fromOracle [
    "Feral Deathgorger",
    "{5}{B}",
    "Creature — Dragon",
    "3/5",
    "Flying, deathtouch",
    "When this creature enters, exile up to two target cards from a single graveyard.",
    "//OMEN//",
    "Dusk Sight",
    "{1}{B}",
    "Sorcery — Omen",
    "Put a +1/+1 counter on up to one target creature. Draw a card. (Then shuffle this card into its owner's library.)"
  ]

def fireRimForm : CardDef :=
  fromOracle [
    "Fire-Rim Form",
    "{1}{R}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "When this Aura enters, enchanted creature gains first strike until end of turn.",
    "Enchanted creature gets +2/+0."
  ]

def flameholdGrappler : CardDef :=
  fromOracle [
    "Flamehold Grappler",
    "{U}{R}{W}",
    "Creature — Human Monk",
    "3/3",
    "First strike",
    "When this creature enters, copy the next spell you cast this turn when you cast it. You may choose new targets for the copy. (A copy of a permanent spell becomes a token.)"
  ]

def fleetingEffigy : CardDef :=
  fromOracle [
    "Fleeting Effigy",
    "{R}",
    "Creature — Elemental",
    "2/2",
    "Haste",
    "At the beginning of your end step, return this creature to its owner's hand. (Return it only if it's on the battlefield.)",
    "{2}{R}: This creature gets +2/+0 until end of turn."
  ]

def focusTheMind : CardDef :=
  fromOracle [
    "Focus the Mind",
    "{4}{U}",
    "Instant",
    "This spell costs {2} less to cast if you've cast another spell this turn.",
    "Draw three cards, then discard a card."
  ]

def formationBreaker : CardDef :=
  fromOracle [
    "Formation Breaker",
    "{1}{G}",
    "Creature — Beast",
    "2/1",
    "Creatures with power less than this creature's power can't block it.",
    "As long as you control a creature with a counter on it, this creature gets +1/+2."
  ]

def fortressKinGuard : CardDef :=
  fromOracle [
    "Fortress Kin-Guard",
    "{1}{W}",
    "Creature — Dog Soldier",
    "1/2",
    "When this creature enters, it endures 1. (Put a +1/+1 counter on it or create a 1/1 white Spirit creature token.)"
  ]

def freshStart : CardDef :=
  fromOracle [
    "Fresh Start",
    "{1}{U}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "Enchanted creature gets -5/-0 and loses all abilities."
  ]

def frontlineRush : CardDef :=
  fromOracle [
    "Frontline Rush",
    "{R}{W}",
    "Instant",
    "Choose one —",
    "• Create two 1/1 red Goblin creature tokens.",
    "• Target creature gets +X/+X until end of turn, where X is the number of creatures you control."
  ]

def frostcliffSiege : CardDef :=
  fromOracle [
    "Frostcliff Siege",
    "{1}{U}{R}",
    "Enchantment",
    "As this enchantment enters, choose Jeskai or Temur.",
    "• Jeskai — Whenever one or more creatures you control deal combat damage to a player, draw a card.",
    "• Temur — Creatures you control get +1/+0 and have trample and haste."
  ]

def furiousForebear : CardDef :=
  fromOracle [
    "Furious Forebear",
    "{1}{W}",
    "Creature — Spirit Warrior",
    "3/1",
    "Whenever a creature you control dies while this card is in your graveyard, you may pay {1}{W}. If you do, return this card from your graveyard to your hand."
  ]

def glacialDragonhunt : CardDef :=
  fromOracle [
    "Glacial Dragonhunt",
    "{U}{R}",
    "Sorcery",
    "Draw a card, then you may discard a card. When you discard a nonland card this way, Glacial Dragonhunt deals 3 damage to target creature.",
    "Harmonize {4}{U}{R} (You may cast this card from your graveyard for its harmonize cost. You may tap a creature you control to reduce that cost by {X}, where X is its power. Then exile this spell.)"
  ]

def glacierwoodSiege : CardDef :=
  fromOracle [
    "Glacierwood Siege",
    "{1}{G}{U}",
    "Enchantment",
    "As this enchantment enters, choose Temur or Sultai.",
    "• Temur — Whenever you cast an instant or sorcery spell, target player mills four cards.",
    "• Sultai — You may play lands from your graveyard."
  ]

def greatArashinCity : CardDef :=
  fromOracle [
    "Great Arashin City",
    "Land",
    "This land enters tapped unless you control a Forest or a Plains.",
    "{T}: Add {B}.",
    "{1}{B}, {T}, Exile a creature card from your graveyard: Create a 1/1 white Spirit creature token."
  ]

def gurmagNightwatch : CardDef :=
  fromOracle [
    "Gurmag Nightwatch",
    "{2/B}{2/G}{2/U}",
    "Creature — Human Ranger",
    "3/3",
    "When this creature enters, look at the top three cards of your library. You may put one of those cards back on top of your library. Put the rest into your graveyard."
  ]

def gurmagRakshasa : CardDef :=
  fromOracle [
    "Gurmag Rakshasa",
    "{4}{B}{B}",
    "Creature — Demon",
    "5/5",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When this creature enters, target creature an opponent controls gets -2/-2 until end of turn and target creature you control gets +2/+2 until end of turn."
  ]

def hardenedTactician : CardDef :=
  fromOracle [
    "Hardened Tactician",
    "{1}{W}{B}",
    "Creature — Human Warrior",
    "2/4",
    "{1}, Sacrifice a token: Draw a card."
  ]

def herdHeirloom : CardDef :=
  fromOracle [
    "Herd Heirloom",
    "{1}{G}",
    "Artifact",
    "{T}: Add one mana of any color. Spend this mana only to cast a creature spell.",
    "{T}: Until end of turn, target creature you control with power 4 or greater gains trample and \"Whenever this creature deals combat damage to a player, draw a card.\""
  ]

def heritageReclamation : CardDef :=
  fromOracle [
    "Heritage Reclamation",
    "{1}{G}",
    "Instant",
    "Choose one —",
    "• Destroy target artifact.",
    "• Destroy target enchantment.",
    "• Exile up to one target card from a graveyard. Draw a card."
  ]

def highspireBellRinger : CardDef :=
  fromOracle [
    "Highspire Bell-Ringer",
    "{2}{U}",
    "Creature — Djinn Monk",
    "1/4",
    "Flying",
    "The second spell you cast each turn costs {1} less to cast."
  ]

def hollowmurkSiege : CardDef :=
  fromOracle [
    "Hollowmurk Siege",
    "{B}{G}",
    "Enchantment",
    "As this enchantment enters, choose Sultai or Abzan.",
    "• Sultai — Whenever a counter is put on a creature you control, draw a card. This ability triggers only once each turn.",
    "• Abzan — Whenever you attack, put a +1/+1 counter on target attacking creature. It gains menace until end of turn."
  ]

def hostOfTheHereafter : CardDef :=
  fromOracle [
    "Host of the Hereafter",
    "{2}{B}{G}",
    "Creature — Zombie Warlock",
    "2/2",
    "This creature enters with two +1/+1 counters on it.",
    "Whenever this creature or another creature you control dies, if it had counters on it, put its counters on up to one target creature you control."
  ]

def humblingElder : CardDef :=
  fromOracle [
    "Humbling Elder",
    "{U}",
    "Creature — Human Monk",
    "1/2",
    "Flash",
    "When this creature enters, target creature an opponent controls gets -2/-0 until end of turn."
  ]

def hundredBattleVeteran : CardDef :=
  fromOracle [
    "Hundred-Battle Veteran",
    "{3}{B}",
    "Creature — Zombie Warrior",
    "4/2",
    "As long as there are three or more different kinds of counters among creatures you control, this creature gets +2/+4.",
    "You may cast this card from your graveyard. If you do, it enters with a finality counter on it. (If a creature with a finality counter on it would die, exile it instead.)"
  ]

def iceridgeSerpent : CardDef :=
  fromOracle [
    "Iceridge Serpent",
    "{4}{U}",
    "Creature — Serpent",
    "3/3",
    "When this creature enters, return target creature an opponent controls to its owner's hand."
  ]

def inevitableDefeat : CardDef :=
  fromOracle [
    "Inevitable Defeat",
    "{1}{R}{W}{B}",
    "Instant",
    "This spell can't be countered.",
    "Exile target nonland permanent. Its controller loses 3 life and you gain 3 life."
  ]

def inspiritedVanguard : CardDef :=
  fromOracle [
    "Inspirited Vanguard",
    "{4}{G}",
    "Creature — Human Soldier",
    "3/2",
    "Whenever this creature enters or attacks, it endures 2. (Put two +1/+1 counters on it or create a 2/2 white Spirit creature token.)"
  ]

def iridescentTiger : CardDef :=
  fromOracle [
    "Iridescent Tiger",
    "{4}{R}",
    "Creature — Cat",
    "3/4",
    "When this creature enters, if you cast it, add {W}{U}{B}{R}{G}."
  ]

def jadeCastSentinel : CardDef :=
  fromOracle [
    "Jade-Cast Sentinel",
    "{4}",
    "Artifact Creature — Ape Snake",
    "1/5",
    "Reach",
    "{2}, {T}: Put target card from a graveyard on the bottom of its owner's library."
  ]

def jeskaiBrushmaster : CardDef :=
  fromOracle [
    "Jeskai Brushmaster",
    "{1}{U}{R}{W}",
    "Creature — Orc Monk",
    "2/4",
    "Double strike",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)"
  ]

def jeskaiDevotee : CardDef :=
  fromOracle [
    "Jeskai Devotee",
    "{1}{R}",
    "Creature — Orc Monk",
    "2/2",
    "Flurry — Whenever you cast your second spell each turn, this creature gets +1/+1 until end of turn.",
    "{1}: Add {U}, {R}, or {W}. Activate only once each turn."
  ]

def jeskaiMonument : CardDef :=
  fromOracle [
    "Jeskai Monument",
    "{2}",
    "Artifact",
    "When this artifact enters, search your library for a basic Island, Mountain, or Plains card, reveal it, put it into your hand, then shuffle.",
    "{1}{U}{R}{W}, {T}, Sacrifice this artifact: Create two 1/1 white Bird creature tokens with flying. Activate only as a sorcery."
  ]

def jeskaiRevelation : CardDef :=
  fromOracle [
    "Jeskai Revelation",
    "{4}{U}{R}{W}",
    "Instant",
    "Return target spell or permanent to its owner's hand. Jeskai Revelation deals 4 damage to any target. Create two 1/1 white Monk creature tokens with prowess. Draw two cards. You gain 4 life."
  ]

def jeskaiShrinekeeper : CardDef :=
  fromOracle [
    "Jeskai Shrinekeeper",
    "{2}{U}{R}{W}",
    "Creature — Dragon",
    "3/3",
    "Flying, haste",
    "Whenever this creature deals combat damage to a player, you gain 1 life and draw a card."
  ]

def jungleHollow : CardDef :=
  fromOracle [
    "Jungle Hollow",
    "Land",
    "This land enters tapped.",
    "When this land enters, you gain 1 life.",
    "{T}: Add {B} or {G}."
  ]

def karakykGuardian : CardDef :=
  fromOracle [
    "Karakyk Guardian",
    "{3}{G}{U}{R}",
    "Creature — Dragon",
    "6/5",
    "Flying, vigilance, trample",
    "This creature has hexproof as long as it hasn't dealt damage yet. (It can't be the target of spells or abilities your opponents control.)"
  ]

def kheruGoldkeeper : CardDef :=
  fromOracle [
    "Kheru Goldkeeper",
    "{1}{B}{G}{U}",
    "Creature — Dragon",
    "3/3",
    "Flying",
    "Whenever one or more cards leave your graveyard during your turn, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Renew — {2}{B}{G}{U}, Exile this card from your graveyard: Put two +1/+1 counters and a flying counter on target creature. Activate only as a sorcery."
  ]

def kinTreeNurturer : CardDef :=
  fromOracle [
    "Kin-Tree Nurturer",
    "{2}{B}",
    "Creature — Human Druid",
    "2/1",
    "Lifelink",
    "When this creature enters, it endures 1. (Put a +1/+1 counter on it or create a 1/1 white Spirit creature token.)"
  ]

def kinTreeSeverance : CardDef :=
  fromOracle [
    "Kin-Tree Severance",
    "{2/W}{2/B}{2/G}",
    "Instant",
    "Exile target permanent with mana value 3 or greater."
  ]

def kishlaSkimmer : CardDef :=
  fromOracle [
    "Kishla Skimmer",
    "{G}{U}",
    "Creature — Bird Scout",
    "2/2",
    "Flying",
    "Whenever a card leaves your graveyard during your turn, draw a card. This ability triggers only once each turn."
  ]

def kishlaTrawlers : CardDef :=
  fromOracle [
    "Kishla Trawlers",
    "{2}{U}",
    "Creature — Human Citizen",
    "3/2",
    "When this creature enters, you may exile a creature card from your graveyard. When you do, return target instant or sorcery card from your graveyard to your hand."
  ]

def kishlaVillage : CardDef :=
  fromOracle [
    "Kishla Village",
    "Land",
    "This land enters tapped unless you control an Island or a Swamp.",
    "{T}: Add {G}.",
    "{3}{G}, {T}: Surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def kotisTheFangkeeper : CardDef :=
  fromOracle [
    "Kotis, the Fangkeeper",
    "{1}{B}{G}{U}",
    "Legendary Creature — Zombie Warrior",
    "2/1",
    "Indestructible",
    "Whenever Kotis deals combat damage to a player, exile the top X cards of their library, where X is the amount of damage dealt. You may cast any number of spells with mana value X or less from among them without paying their mana costs."
  ]

def krotiqNestguard : CardDef :=
  fromOracle [
    "Krotiq Nestguard",
    "{2}{G}",
    "Creature — Insect",
    "4/4",
    "Defender",
    "{2}{G}: This creature can attack this turn as though it didn't have defender."
  ]

def krumarInitiate : CardDef :=
  fromOracle [
    "Krumar Initiate",
    "{1}{B}",
    "Creature — Human Cleric",
    "2/2",
    "{X}{B}, {T}, Pay X life: This creature endures X. Activate only as a sorcery. (Put X +1/+1 counters on it or create an X/X white Spirit creature token.)"
  ]

def lasydProwler : CardDef :=
  fromOracle [
    "Lasyd Prowler",
    "{2}{G}{G}",
    "Creature — Snake Ranger",
    "5/5",
    "When this creature enters, you may mill cards equal to the number of lands you control.",
    "Renew — {1}{G}, Exile this card from your graveyard: Put X +1/+1 counters on target creature, where X is the number of land cards in your graveyard. Activate only as a sorcery."
  ]

def lieInWait : CardDef :=
  fromOracle [
    "Lie in Wait",
    "{B}{G}{U}",
    "Sorcery",
    "Return target creature card from your graveyard to your hand. Lie in Wait deals damage equal to that card's power to target creature."
  ]

def lightfootTechnique : CardDef :=
  fromOracle [
    "Lightfoot Technique",
    "{1}{W}",
    "Instant",
    "Put a +1/+1 counter on target creature. It gains flying and indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def lotuslightDancers : CardDef :=
  fromOracle [
    "Lotuslight Dancers",
    "{2}{B}{G}{U}",
    "Creature — Zombie Bard",
    "3/6",
    "Lifelink",
    "When this creature enters, search your library for a black card, a green card, and a blue card. Put those cards into your graveyard, then shuffle."
  ]

def loxodonBattlePriest : CardDef :=
  fromOracle [
    "Loxodon Battle Priest",
    "{4}{W}",
    "Creature — Elephant Cleric",
    "3/5",
    "At the beginning of combat on your turn, put a +1/+1 counter on another target creature you control."
  ]

def maelstromOfTheSpiritDragon : CardDef :=
  fromOracle [
    "Maelstrom of the Spirit Dragon",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add one mana of any color. Spend this mana only to cast a Dragon spell or an Omen spell.",
    "{4}, {T}, Sacrifice this land: Search your library for a Dragon card, reveal it, put it into your hand, then shuffle."
  ]

def magmaticHellkite : CardDef :=
  fromOracle [
    "Magmatic Hellkite",
    "{2}{R}{R}",
    "Creature — Dragon",
    "4/5",
    "Flying",
    "When this creature enters, destroy target nonbasic land an opponent controls. Its controller searches their library for a basic land card, puts it onto the battlefield tapped with a stun counter on it, then shuffles. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def mammothBellow : CardDef :=
  fromOracle [
    "Mammoth Bellow",
    "{2}{G}{U}{R}",
    "Sorcery",
    "Create a 5/5 green Elephant creature token.",
    "Harmonize {5}{G}{U}{R} (You may cast this card from your graveyard for its harmonize cost. You may tap a creature you control to reduce that cost by {X}, where X is its power. Then exile this spell.)"
  ]

def marangRiverRegent : CardDef :=
  fromOracle [
    "Marang River Regent",
    "{4}{U}{U}",
    "Creature — Dragon",
    "6/7",
    "Flying",
    "When this creature enters, return up to two other target nonland permanents to their owners' hands.",
    "//OMEN//",
    "Coil and Catch",
    "{3}{U}",
    "Instant — Omen",
    "Draw three cards, then discard a card. (Then shuffle this card into its owner's library.)"
  ]

def marduDevotee : CardDef :=
  fromOracle [
    "Mardu Devotee",
    "{W}",
    "Creature — Human Scout",
    "1/2",
    "When this creature enters, scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)",
    "{1}: Add {R}, {W}, or {B}. Activate only once each turn."
  ]

def marduMonument : CardDef :=
  fromOracle [
    "Mardu Monument",
    "{2}",
    "Artifact",
    "When this artifact enters, search your library for a basic Mountain, Plains, or Swamp card, reveal it, put it into your hand, then shuffle.",
    "{2}{R}{W}{B}, {T}, Sacrifice this artifact: Create three 1/1 red Warrior creature tokens. They gain menace and haste until end of turn. Activate only as a sorcery. (A creature with menace can't be blocked except by two or more creatures.)"
  ]

def marduSiegebreaker : CardDef :=
  fromOracle [
    "Mardu Siegebreaker",
    "{1}{R}{W}{B}",
    "Creature — Human Warrior",
    "4/4",
    "Deathtouch, haste",
    "When this creature enters, exile up to one other target creature you control until this creature leaves the battlefield.",
    "Whenever this creature attacks, for each opponent, create a tapped token that's a copy of the exiled card attacking that opponent. At the beginning of your next end step, sacrifice those tokens."
  ]

def marshalOfTheLost : CardDef :=
  fromOracle [
    "Marshal of the Lost",
    "{2}{W}{B}",
    "Creature — Orc Warrior",
    "3/3",
    "Deathtouch",
    "Whenever you attack, target creature gets +X/+X until end of turn, where X is the number of attacking creatures."
  ]

def meticulousArtisan : CardDef :=
  fromOracle [
    "Meticulous Artisan",
    "{3}{R}",
    "Creature — Djinn Artificer",
    "3/3",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "When this creature enters, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def mistriseVillage : CardDef :=
  fromOracle [
    "Mistrise Village",
    "Land",
    "This land enters tapped unless you control a Mountain or a Forest.",
    "{T}: Add {U}.",
    "{U}, {T}: The next spell you cast this turn can't be countered."
  ]

def moltenExhale : CardDef :=
  fromOracle [
    "Molten Exhale",
    "{1}{R}",
    "Sorcery",
    "You may cast this spell as though it had flash if you behold a Dragon as an additional cost to cast it. (To behold a Dragon, choose a Dragon you control or reveal a Dragon card from your hand.)",
    "Molten Exhale deals 4 damage to target creature or planeswalker."
  ]

def monasteryMessenger : CardDef :=
  fromOracle [
    "Monastery Messenger",
    "{2/U}{2/R}{2/W}",
    "Creature — Bird Scout",
    "2/3",
    "Flying, vigilance",
    "When this creature enters, put up to one target noncreature, nonland card from your graveyard on top of your library."
  ]

def moxJasper : CardDef :=
  fromOracle [
    "Mox Jasper",
    "{0}",
    "Legendary Artifact",
    "{T}: Add one mana of any color. Activate only if you control a Dragon."
  ]

def nagaFleshcrafter : CardDef :=
  fromOracle [
    "Naga Fleshcrafter",
    "{3}{U}",
    "Creature — Snake Shapeshifter",
    "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield.",
    "Renew — {2}{U}, Exile this card from your graveyard: Put a +1/+1 counter on target nonlegendary creature you control. Each other creature you control becomes a copy of that creature until end of turn. Activate only as a sorcery."
  ]

def narsetsRebuke : CardDef :=
  fromOracle [
    "Narset's Rebuke",
    "{4}{R}",
    "Instant",
    "Narset's Rebuke deals 5 damage to target creature. Add {U}{R}{W}. If that creature would die this turn, exile it instead."
  ]

def narsetJeskaiWaymaster : CardDef :=
  fromOracle [
    "Narset, Jeskai Waymaster",
    "{U}{R}{W}",
    "Legendary Creature — Human Monk",
    "3/4",
    "At the beginning of your end step, you may discard your hand. If you do, draw cards equal to the number of spells you've cast this turn."
  ]

def naturesRhythm : CardDef :=
  fromOracle [
    "Nature's Rhythm",
    "{X}{G}{G}",
    "Sorcery",
    "Search your library for a creature card with mana value X or less, put it onto the battlefield, then shuffle.",
    "Harmonize {X}{G}{G}{G}{G} (You may cast this card from your graveyard for its harmonize cost. You may tap a creature you control to reduce that cost by an amount of generic mana equal to its power. Then exile this spell.)"
  ]

def nerivHeartOfTheStorm : CardDef :=
  fromOracle [
    "Neriv, Heart of the Storm",
    "{1}{R}{W}{B}",
    "Legendary Creature — Spirit Dragon",
    "4/5",
    "Flying",
    "If a creature you control that entered this turn would deal damage, it deals twice that much damage instead."
  ]

def newWayForward : CardDef :=
  fromOracle [
    "New Way Forward",
    "{2}{U}{R}{W}",
    "Instant",
    "The next time a source of your choice would deal damage to you this turn, prevent that damage. When damage is prevented this way, New Way Forward deals that much damage to that source's controller and you draw that many cards."
  ]

def nightbladeBrigade : CardDef :=
  fromOracle [
    "Nightblade Brigade",
    "{2}{B}",
    "Creature — Goblin Soldier",
    "1/3",
    "Deathtouch",
    "Mobilize 1 (Whenever this creature attacks, create a tapped and attacking 1/1 red Warrior creature token. Sacrifice it at the beginning of the next end step.)",
    "When this creature enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def osseousExhale : CardDef :=
  fromOracle [
    "Osseous Exhale",
    "{1}{W}",
    "Instant",
    "As an additional cost to cast this spell, you may behold a Dragon. (You may choose a Dragon you control or reveal a Dragon card from your hand.)",
    "Osseous Exhale deals 5 damage to target attacking or blocking creature. If a Dragon was beheld, you gain 2 life."
  ]

def overwhelmingSurge : CardDef :=
  fromOracle [
    "Overwhelming Surge",
    "{2}{R}",
    "Instant",
    "Choose one or both —",
    "• Overwhelming Surge deals 3 damage to target creature.",
    "• Destroy target noncreature artifact."
  ]

def perennation : CardDef :=
  fromOracle [
    "Perennation",
    "{3}{W}{B}{G}",
    "Sorcery",
    "Return target permanent card from your graveyard to the battlefield with a hexproof counter and an indestructible counter on it."
  ]

def piercingExhale : CardDef :=
  fromOracle [
    "Piercing Exhale",
    "{1}{G}",
    "Instant",
    "As an additional cost to cast this spell, you may behold a Dragon. (You may choose a Dragon you control or reveal a Dragon card from your hand.)",
    "Target creature you control deals damage equal to its power to target creature or planeswalker. If a Dragon was beheld, surveil 2."
  ]

def poisedPractitioner : CardDef :=
  fromOracle [
    "Poised Practitioner",
    "{2}{W}",
    "Creature — Human Monk",
    "2/3",
    "Flurry — Whenever you cast your second spell each turn, put a +1/+1 counter on this creature. Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def purgingStormbrood : CardDef :=
  fromOracle [
    "Purging Stormbrood",
    "{4}{B}",
    "Creature — Dragon",
    "4/4",
    "Flying",
    "Ward—Pay 2 life.",
    "When this creature enters, remove all counters from up to one target creature.",
    "//OMEN//",
    "Absorb Essence",
    "{1}{W}",
    "Instant — Omen",
    "Target creature gets +2/+2 and gains lifelink and hexproof until end of turn. (Then shuffle this card into its owner's library.)"
  ]

def qarsiRevenant : CardDef :=
  fromOracle [
    "Qarsi Revenant",
    "{1}{B}{B}",
    "Creature — Vampire",
    "3/3",
    "Flying, deathtouch, lifelink",
    "Renew — {2}{B}, Exile this card from your graveyard: Put a flying counter, a deathtouch counter, and a lifelink counter on target creature. Activate only as a sorcery."
  ]

def rainveilRejuvenator : CardDef :=
  fromOracle [
    "Rainveil Rejuvenator",
    "{3}{G}",
    "Creature — Elephant Druid",
    "2/4",
    "When this creature enters, you may mill three cards. (You may put the top three cards of your library into your graveyard.)",
    "{T}: Add an amount of {G} equal to this creature's power."
  ]

def rakshasasBargain : CardDef :=
  fromOracle [
    "Rakshasa's Bargain",
    "{2/B}{2/G}{2/U}",
    "Instant",
    "Look at the top four cards of your library. Put two of them into your hand and the rest into your graveyard."
  ]

def rallyTheMonastery : CardDef :=
  fromOracle [
    "Rally the Monastery",
    "{3}{W}",
    "Instant",
    "This spell costs {2} less to cast if you've cast another spell this turn.",
    "Choose one —",
    "• Create two 1/1 white Monk creature tokens with prowess.",
    "• Up to two target creatures you control each get +2/+2 until end of turn.",
    "• Destroy target creature with power 4 or greater."
  ]

def rebelliousStrike : CardDef :=
  fromOracle [
    "Rebellious Strike",
    "{1}{W}",
    "Instant",
    "Target creature gets +3/+0 until end of turn.",
    "Draw a card."
  ]

def rediscoverTheWay : CardDef :=
  fromOracle [
    "Rediscover the Way",
    "{U}{R}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II — Look at the top three cards of your library. Put one of them into your hand and the rest on the bottom of your library in any order.",
    "III — Whenever you cast a noncreature spell this turn, target creature you control gains double strike until end of turn."
  ]

def reigningVictor : CardDef :=
  fromOracle [
    "Reigning Victor",
    "{2/R}{2/W}{2/B}",
    "Creature — Orc Warrior",
    "3/3",
    "Mobilize 1 (Whenever this creature attacks, create a tapped and attacking 1/1 red Warrior creature token. Sacrifice it at the beginning of the next end step.)",
    "When this creature enters, target creature gets +1/+0 and gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def reputableMerchant : CardDef :=
  fromOracle [
    "Reputable Merchant",
    "{2/W}{2/B}{2/G}",
    "Creature — Human Citizen",
    "2/2",
    "When this creature enters or dies, put a +1/+1 counter on target creature you control."
  ]

def rescueLeopard : CardDef :=
  fromOracle [
    "Rescue Leopard",
    "{2}{R}",
    "Creature — Cat",
    "4/2",
    "Whenever this creature becomes tapped, you may discard a card. If you do, draw a card."
  ]

def reverberatingSummons : CardDef :=
  fromOracle [
    "Reverberating Summons",
    "{1}{R}",
    "Enchantment",
    "At the beginning of each combat, if you've cast two or more spells this turn, this enchantment becomes a 3/3 Monk creature with haste in addition to its other types until end of turn.",
    "{1}{R}, Discard your hand, Sacrifice this enchantment: Draw two cards."
  ]

def revivalOfTheAncestors : CardDef :=
  fromOracle [
    "Revival of the Ancestors",
    "{1}{W}{B}{G}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Create three 1/1 white Spirit creature tokens.",
    "II — Distribute three +1/+1 counters among one, two, or three target creatures you control.",
    "III — Creatures you control gain trample and lifelink until end of turn."
  ]

def rilingDawnbreaker : CardDef :=
  fromOracle [
    "Riling Dawnbreaker",
    "{4}{W}",
    "Creature — Dragon",
    "3/4",
    "Flying, vigilance",
    "At the beginning of combat on your turn, another target creature you control gets +1/+0 until end of turn.",
    "//OMEN//",
    "Signaling Roar",
    "{1}{W}",
    "Sorcery — Omen",
    "Create a 2/2 white Soldier creature token. (Then shuffle this card into its owner's library.)"
  ]

def ringingStrikeMastery : CardDef :=
  fromOracle [
    "Ringing Strike Mastery",
    "{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, tap enchanted creature.",
    "Enchanted creature doesn't untap during its controller's untap step.",
    "Enchanted creature has \"{5}: Untap this creature.\""
  ]

def riteOfRenewal : CardDef :=
  fromOracle [
    "Rite of Renewal",
    "{3}{G}",
    "Sorcery",
    "Return up to two target permanent cards from your graveyard to your hand. Target player shuffles up to four target cards from their graveyard into their library. Exile Rite of Renewal."
  ]

def riverwalkTechnique : CardDef :=
  fromOracle [
    "Riverwalk Technique",
    "{3}{U}",
    "Instant",
    "Choose one —",
    "• The owner of target nonland permanent puts it on their choice of the top or bottom of their library.",
    "• Counter target noncreature spell."
  ]

def riverwheelSweep : CardDef :=
  fromOracle [
    "Riverwheel Sweep",
    "{2/U}{2/R}{2/W}",
    "Sorcery",
    "Tap target creature. Put three stun counters on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Exile the top two cards of your library. Choose one of them. Until the end of your next turn, you may play that card."
  ]

def roamersRoutine : CardDef :=
  fromOracle [
    "Roamer's Routine",
    "{2}{G}",
    "Sorcery",
    "Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.",
    "Harmonize {4}{G} (You may cast this card from your graveyard for its harmonize cost. You may tap a creature you control to reduce that cost by {X}, where X is its power. Then exile this spell.)"
  ]

def roarOfEndlessSong : CardDef :=
  fromOracle [
    "Roar of Endless Song",
    "{2}{G}{U}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II — Create a 5/5 green Elephant creature token.",
    "III — Double the power and toughness of each creature you control until end of turn."
  ]

def roilingDragonstorm : CardDef :=
  fromOracle [
    "Roiling Dragonstorm",
    "{1}{U}",
    "Enchantment",
    "When this enchantment enters, draw two cards, then discard a card.",
    "When a Dragon you control enters, return this enchantment to its owner's hand."
  ]

def rotCurseRakshasa : CardDef :=
  fromOracle [
    "Rot-Curse Rakshasa",
    "{1}{B}",
    "Creature — Demon",
    "5/5",
    "Trample",
    "Decayed (This creature can't block. When it attacks, sacrifice it at end of combat.)",
    "Renew — {X}{B}{B}, Exile this card from your graveyard: Put a decayed counter on each of X target creatures. Activate only as a sorcery."
  ]

def ruggedHighlands : CardDef :=
  fromOracle [
    "Rugged Highlands",
    "Land",
    "This land enters tapped.",
    "When this land enters, you gain 1 life.",
    "{T}: Add {R} or {G}."
  ]

def runescaleStormbrood : CardDef :=
  fromOracle [
    "Runescale Stormbrood",
    "{3}{R}",
    "Creature — Dragon",
    "2/4",
    "Flying",
    "Whenever you cast a noncreature spell or a Dragon spell, this creature gets +2/+0 until end of turn.",
    "//OMEN//",
    "Chilling Screech",
    "{1}{U}",
    "Instant — Omen",
    "Counter target spell with mana value 2 or less. (Then shuffle this card into its owner's library.)"
  ]

def sageOfTheFang : CardDef :=
  fromOracle [
    "Sage of the Fang",
    "{2}{G}",
    "Creature — Human Druid",
    "2/2",
    "When this creature enters, put a +1/+1 counter on target creature.",
    "Renew — {3}{G}, Exile this card from your graveyard: Put a +1/+1 counter on target creature, then double the number of +1/+1 counters on that creature. Activate only as a sorcery."
  ]

def sageOfTheSkies : CardDef :=
  fromOracle [
    "Sage of the Skies",
    "{2}{W}",
    "Creature — Human Monk",
    "2/3",
    "When you cast this spell, if you've cast another spell this turn, copy this spell. (The copy becomes a token.)",
    "Flying, lifelink"
  ]

def saguPummeler : CardDef :=
  fromOracle [
    "Sagu Pummeler",
    "{3}{G}",
    "Creature — Beast",
    "4/4",
    "Reach",
    "Renew — {4}{G}, Exile this card from your graveyard: Put two +1/+1 counters and a reach counter on target creature. Activate only as a sorcery."
  ]

def saguWildling : CardDef :=
  fromOracle [
    "Sagu Wildling",
    "{4}{G}",
    "Creature — Dragon",
    "3/3",
    "Flying",
    "When this creature enters, you gain 3 life.",
    "//OMEN//",
    "Roost Seek",
    "{G}",
    "Sorcery — Omen",
    "Search your library for a basic land card, reveal it, put it into your hand, then shuffle. (Also shuffle this card.)"
  ]

def saltRoadPackbeast : CardDef :=
  fromOracle [
    "Salt Road Packbeast",
    "{5}{W}",
    "Creature — Beast",
    "4/3",
    "Affinity for creatures (This spell costs {1} less to cast for each creature you control.)",
    "When this creature enters, draw a card."
  ]

def saltRoadSkirmish : CardDef :=
  fromOracle [
    "Salt Road Skirmish",
    "{3}{B}",
    "Sorcery",
    "Destroy target creature. Create two 1/1 red Warrior creature tokens. They gain haste until end of turn. Sacrifice them at the beginning of the next end step."
  ]

def sandskitterOutrider : CardDef :=
  fromOracle [
    "Sandskitter Outrider",
    "{3}{B}",
    "Creature — Goblin Soldier",
    "2/1",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When this creature enters, it endures 2. (Put two +1/+1 counters on it or create a 2/2 white Spirit creature token.)"
  ]

def sarkhansResolve : CardDef :=
  fromOracle [
    "Sarkhan's Resolve",
    "{1}{G}",
    "Instant",
    "Choose one —",
    "• Target creature gets +3/+3 until end of turn.",
    "• Destroy target creature with flying."
  ]

def sarkhanDragonAscendant : CardDef :=
  fromOracle [
    "Sarkhan, Dragon Ascendant",
    "{1}{R}",
    "Legendary Creature — Human Druid",
    "2/2",
    "When Sarkhan enters, you may behold a Dragon. If you do, create a Treasure token. (To behold a Dragon, choose a Dragon you control or reveal a Dragon card from your hand.)",
    "Whenever a Dragon you control enters, put a +1/+1 counter on Sarkhan. Until end of turn, Sarkhan becomes a Dragon in addition to his other types and gains flying."
  ]

def scavengerRegent : CardDef :=
  fromOracle [
    "Scavenger Regent",
    "{3}{B}",
    "Creature — Dragon",
    "4/4",
    "Flying",
    "Ward—Discard a card.",
    "//OMEN//",
    "Exude Toxin",
    "{X}{B}{B}",
    "Sorcery — Omen",
    "Each non-Dragon creature gets -X/-X until end of turn. (Then shuffle this card into its owner's library.)"
  ]

def scouredBarrens : CardDef :=
  fromOracle [
    "Scoured Barrens",
    "Land",
    "This land enters tapped.",
    "When this land enters, you gain 1 life.",
    "{T}: Add {W} or {B}."
  ]

def seizeOpportunity : CardDef :=
  fromOracle [
    "Seize Opportunity",
    "{2}{R}",
    "Instant",
    "Choose one —",
    "• Exile the top two cards of your library. Until the end of your next turn, you may play those cards.",
    "• Up to two target creatures each get +2/+1 until end of turn."
  ]

def severancePriest : CardDef :=
  fromOracle [
    "Severance Priest",
    "{W}{B}{G}",
    "Creature — Djinn Cleric",
    "3/3",
    "Deathtouch",
    "When this creature enters, target opponent reveals their hand. You may choose a nonland card from it. If you do, exile that card.",
    "When this creature leaves the battlefield, the exiled card's owner creates an X/X white Spirit creature token, where X is the mana value of the exiled card."
  ]

def shikoParagonOfTheWay : CardDef :=
  fromOracle [
    "Shiko, Paragon of the Way",
    "{2}{U}{R}{W}",
    "Legendary Creature — Spirit Dragon",
    "4/5",
    "Flying, vigilance",
    "When Shiko enters, exile target nonland card with mana value 3 or less from your graveyard. Copy it, then you may cast the copy without paying its mana cost. (A copy of a permanent spell becomes a token.)"
  ]

def shockBrigade : CardDef :=
  fromOracle [
    "Shock Brigade",
    "{1}{R}",
    "Creature — Goblin Soldier",
    "1/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Mobilize 1 (Whenever this creature attacks, create a tapped and attacking 1/1 red Warrior creature token. Sacrifice it at the beginning of the next end step.)"
  ]

def shockingSharpshooter : CardDef :=
  fromOracle [
    "Shocking Sharpshooter",
    "{1}{R}",
    "Creature — Human Archer",
    "1/3",
    "Reach",
    "Whenever another creature you control enters, this creature deals 1 damage to target opponent."
  ]

def sibsigAppraiser : CardDef :=
  fromOracle [
    "Sibsig Appraiser",
    "{2}{U}",
    "Creature — Zombie Advisor",
    "2/1",
    "When this creature enters, look at the top two cards of your library. Put one of them into your hand and the other into your graveyard."
  ]

def sidisiRegentOfTheMire : CardDef :=
  fromOracle [
    "Sidisi, Regent of the Mire",
    "{1}{B}",
    "Legendary Creature — Zombie Snake Warlock",
    "1/3",
    "{T}, Sacrifice a creature you control with mana value X other than Sidisi: Return target creature card with mana value X plus 1 from your graveyard to the battlefield. Activate only as a sorcery."
  ]

def sinkholeSurveyor : CardDef :=
  fromOracle [
    "Sinkhole Surveyor",
    "{1}{B}",
    "Creature — Bird Scout",
    "1/3",
    "Flying",
    "Whenever this creature attacks, you lose 1 life and this creature endures 1. (Put a +1/+1 counter on it or create a 1/1 white Spirit creature token.)"
  ]

def skirmishRhino : CardDef :=
  fromOracle [
    "Skirmish Rhino",
    "{W}{B}{G}",
    "Creature — Rhino",
    "3/4",
    "Trample",
    "When this creature enters, each opponent loses 2 life and you gain 2 life."
  ]

def smileAtDeath : CardDef :=
  fromOracle [
    "Smile at Death",
    "{3}{W}{W}",
    "Enchantment",
    "At the beginning of your upkeep, return up to two target creature cards with power 2 or less from your graveyard to the battlefield. Put a +1/+1 counter on each of those creatures."
  ]

def snakeskinVeil : CardDef :=
  fromOracle [
    "Snakeskin Veil",
    "{G}",
    "Instant",
    "Put a +1/+1 counter on target creature you control. It gains hexproof until end of turn. (It can't be the target of spells or abilities your opponents control.)"
  ]

def snowmeltStag : CardDef :=
  fromOracle [
    "Snowmelt Stag",
    "{3}{U}",
    "Creature — Elemental Elk",
    "2/5",
    "Vigilance",
    "During your turn, this creature has base power and toughness 5/2.",
    "{5}{U}{U}: This creature can't be blocked this turn."
  ]

def songcrafterMage : CardDef :=
  fromOracle [
    "Songcrafter Mage",
    "{G}{U}{R}",
    "Creature — Human Bard",
    "3/2",
    "Flash",
    "When this creature enters, target instant or sorcery card in your graveyard gains harmonize until end of turn. Its harmonize cost is equal to its mana cost. (You may cast that card from your graveyard for its harmonize cost. You may tap a creature you control to reduce that cost by {X}, where X is its power. Then exile the spell.)"
  ]

def sonicShrieker : CardDef :=
  fromOracle [
    "Sonic Shrieker",
    "{2}{R}{W}{B}",
    "Creature — Dragon",
    "4/4",
    "Flying",
    "When this creature enters, it deals 2 damage to any target and you gain 2 life. If a player is dealt damage this way, they discard a card."
  ]

def spectralDenial : CardDef :=
  fromOracle [
    "Spectral Denial",
    "{X}{U}",
    "Instant",
    "This spell costs {1} less to cast for each creature you control with power 4 or greater.",
    "Counter target spell unless its controller pays {X}."
  ]

def stadiumHeadliner : CardDef :=
  fromOracle [
    "Stadium Headliner",
    "{R}",
    "Creature — Goblin Warrior",
    "1/1",
    "Mobilize 1 (Whenever this creature attacks, create a tapped and attacking 1/1 red Warrior creature token. Sacrifice it at the beginning of the next end step.)",
    "{1}{R}, Sacrifice this creature: It deals damage equal to the number of creatures you control to target creature."
  ]

def stalwartSuccessor : CardDef :=
  fromOracle [
    "Stalwart Successor",
    "{1}{B}{G}",
    "Creature — Human Warrior",
    "3/2",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever one or more counters are put on a creature you control, if it's the first time counters have been put on that creature this turn, put a +1/+1 counter on that creature."
  ]

def starryEyedSkyrider : CardDef :=
  fromOracle [
    "Starry-Eyed Skyrider",
    "{2}{W}",
    "Creature — Human Scout",
    "1/3",
    "Flying",
    "Whenever this creature attacks, another target creature you control gains flying until end of turn.",
    "Attacking tokens you control have flying."
  ]

def staticSnare : CardDef :=
  fromOracle [
    "Static Snare",
    "{4}{W}",
    "Enchantment",
    "Flash",
    "This spell costs {1} less to cast for each attacking creature.",
    "When this enchantment enters, exile target artifact or creature an opponent controls until this enchantment leaves the battlefield."
  ]

def stillnessInMotion : CardDef :=
  fromOracle [
    "Stillness in Motion",
    "{1}{U}",
    "Enchantment",
    "At the beginning of your upkeep, mill three cards. Then if your library has no cards in it, exile this enchantment and put five cards from your graveyard on top of your library in any order."
  ]

def stormbeaconBlade : CardDef :=
  fromOracle [
    "Stormbeacon Blade",
    "{1}{W}",
    "Artifact — Equipment",
    "Equipped creature gets +3/+0.",
    "Whenever equipped creature attacks, draw a card if you control three or more attacking creatures.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def stormplainDetainment : CardDef :=
  fromOracle [
    "Stormplain Detainment",
    "{2}{W}",
    "Enchantment",
    "When this enchantment enters, exile target nonland permanent an opponent controls until this enchantment leaves the battlefield."
  ]

def stormscaleScion : CardDef :=
  fromOracle [
    "Stormscale Scion",
    "{4}{R}{R}",
    "Creature — Dragon",
    "4/4",
    "Flying",
    "Other Dragons you control get +1/+1.",
    "Storm (When you cast this spell, copy it for each spell cast before it this turn. Copies become tokens.)"
  ]

def stormshriekFeral : CardDef :=
  fromOracle [
    "Stormshriek Feral",
    "{4}{R}",
    "Creature — Dragon",
    "3/3",
    "Flying, haste",
    "{1}{R}: This creature gets +1/+0 until end of turn.",
    "//OMEN//",
    "Flush Out",
    "{1}{R}",
    "Sorcery — Omen",
    "Discard a card. If you do, draw two cards. (Then shuffle this card into its owner's library.)"
  ]

def strategicBetrayal : CardDef :=
  fromOracle [
    "Strategic Betrayal",
    "{1}{B}",
    "Sorcery",
    "Target opponent exiles a creature they control and their graveyard."
  ]

def sultaiDevotee : CardDef :=
  fromOracle [
    "Sultai Devotee",
    "{1}{G}",
    "Creature — Zombie Snake Druid",
    "2/1",
    "Deathtouch",
    "{1}: Add {B}, {G}, or {U}. Activate only once each turn."
  ]

def sultaiMonument : CardDef :=
  fromOracle [
    "Sultai Monument",
    "{2}",
    "Artifact",
    "When this artifact enters, search your library for a basic Swamp, Forest, or Island card, reveal it, put it into your hand, then shuffle.",
    "{2}{B}{G}{U}, {T}, Sacrifice this artifact: Create two 2/2 black Zombie Druid creature tokens. Activate only as a sorcery."
  ]

def summitIntimidator : CardDef :=
  fromOracle [
    "Summit Intimidator",
    "{3}{R}",
    "Creature — Yeti",
    "4/3",
    "Reach",
    "When this creature enters, target creature can't block this turn."
  ]

def sunpearlKirin : CardDef :=
  fromOracle [
    "Sunpearl Kirin",
    "{1}{W}",
    "Creature — Kirin",
    "2/1",
    "Flash",
    "Flying",
    "When this creature enters, return up to one other target nonland permanent you control to its owner's hand. If it was a token, draw a card."
  ]

def sunsetStrikemaster : CardDef :=
  fromOracle [
    "Sunset Strikemaster",
    "{1}{R}",
    "Creature — Human Monk",
    "3/1",
    "{T}: Add {R}.",
    "{2}{R}, {T}, Sacrifice this creature: It deals 6 damage to target creature with flying."
  ]

def surrakElusiveHunter : CardDef :=
  fromOracle [
    "Surrak, Elusive Hunter",
    "{2}{G}",
    "Legendary Creature — Human Warrior",
    "4/3",
    "This spell can't be countered.",
    "Trample",
    "Whenever a creature you control or a creature spell you control becomes the target of a spell or ability an opponent controls, draw a card."
  ]

def swiftwaterCliffs : CardDef :=
  fromOracle [
    "Swiftwater Cliffs",
    "Land",
    "This land enters tapped.",
    "When this land enters, you gain 1 life.",
    "{T}: Add {U} or {R}."
  ]

def synchronizedCharge : CardDef :=
  fromOracle [
    "Synchronized Charge",
    "{1}{G}",
    "Sorcery",
    "Distribute two +1/+1 counters among one or two target creatures you control. Creatures you control with counters on them gain vigilance and trample until end of turn.",
    "Harmonize {4}{G} (You may cast this card from your graveyard for its harmonize cost. You may tap a creature you control to reduce that cost by {X}, where X is its power. Then exile this spell.)"
  ]

def taigamMasterOpportunist : CardDef :=
  fromOracle [
    "Taigam, Master Opportunist",
    "{1}{U}",
    "Legendary Creature — Human Monk",
    "2/2",
    "Flurry — Whenever you cast your second spell each turn, copy it, then exile the spell you cast with four time counters on it. If it doesn't have suspend, it gains suspend. (At the beginning of its owner's upkeep, they remove a time counter. When the last is removed, they may play it without paying its mana cost. If it's a creature, it has haste.)"
  ]

def teemingDragonstorm : CardDef :=
  fromOracle [
    "Teeming Dragonstorm",
    "{3}{W}",
    "Enchantment",
    "When this enchantment enters, create two 2/2 white Soldier creature tokens.",
    "When a Dragon you control enters, return this enchantment to its owner's hand."
  ]

def tempestHawk : CardDef :=
  fromOracle [
    "Tempest Hawk",
    "{2}{W}",
    "Creature — Bird",
    "2/2",
    "Flying",
    "Whenever this creature deals combat damage to a player, you may search your library for a card named Tempest Hawk, reveal it, put it into your hand, then shuffle.",
    "A deck can have any number of cards named Tempest Hawk."
  ]

def temurBattlecrier : CardDef :=
  fromOracle [
    "Temur Battlecrier",
    "{G}{U}{R}",
    "Creature — Orc Ranger",
    "4/3",
    "During your turn, spells you cast cost {1} less to cast for each creature you control with power 4 or greater."
  ]

def temurDevotee : CardDef :=
  fromOracle [
    "Temur Devotee",
    "{1}{U}",
    "Creature — Human Druid",
    "3/3",
    "Defender",
    "{1}: Add {G}, {U}, or {R}. Activate only once each turn."
  ]

def temurMonument : CardDef :=
  fromOracle [
    "Temur Monument",
    "{2}",
    "Artifact",
    "When this artifact enters, search your library for a basic Forest, Island, or Mountain card, reveal it, put it into your hand, then shuffle.",
    "{3}{G}{U}{R}, {T}, Sacrifice this artifact: Create a 5/5 green Elephant creature token. Activate only as a sorcery."
  ]

def temurTawnyback : CardDef :=
  fromOracle [
    "Temur Tawnyback",
    "{2/G}{2/U}{2/R}",
    "Creature — Beast",
    "4/3",
    "When this creature enters, draw a card, then discard a card."
  ]

def tersaLightshatter : CardDef :=
  fromOracle [
    "Tersa Lightshatter",
    "{2}{R}",
    "Legendary Creature — Orc Wizard",
    "3/3",
    "Haste",
    "When Tersa Lightshatter enters, discard up to two cards, then draw that many cards.",
    "Whenever Tersa Lightshatter attacks, if there are seven or more cards in your graveyard, exile a card at random from your graveyard. You may play that card this turn."
  ]

def tevalArbiterOfVirtue : CardDef :=
  fromOracle [
    "Teval, Arbiter of Virtue",
    "{2}{B}{G}{U}",
    "Legendary Creature — Spirit Dragon",
    "6/6",
    "Flying, lifelink",
    "Spells you cast have delve. (Each card you exile from your graveyard while casting those spells pays for {1}.)",
    "Whenever you cast a spell, you lose life equal to its mana value."
  ]

def theSibsigCeremony : CardDef :=
  fromOracle [
    "The Sibsig Ceremony",
    "{B}{B}{B}",
    "Legendary Enchantment",
    "Creature spells you cast cost {2} less to cast.",
    "Whenever a creature you control enters, if you cast it, destroy that creature, then create a 2/2 black Zombie Druid creature token."
  ]

def thornwoodFalls : CardDef :=
  fromOracle [
    "Thornwood Falls",
    "Land",
    "This land enters tapped.",
    "When this land enters, you gain 1 life.",
    "{T}: Add {G} or {U}."
  ]

def thunderOfUnity : CardDef :=
  fromOracle [
    "Thunder of Unity",
    "{R}{W}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — You draw two cards and you lose 2 life.",
    "II, III — Whenever a creature you control enters this turn, each opponent loses 1 life and you gain 1 life."
  ]

def tradeRouteEnvoy : CardDef :=
  fromOracle [
    "Trade Route Envoy",
    "{3}{G}",
    "Creature — Dog Soldier",
    "4/3",
    "When this creature enters, draw a card if you control a creature with a counter on it. If you don't draw a card this way, put a +1/+1 counter on this creature."
  ]

def tranquilCove : CardDef :=
  fromOracle [
    "Tranquil Cove",
    "Land",
    "This land enters tapped.",
    "When this land enters, you gain 1 life.",
    "{T}: Add {W} or {U}."
  ]

def travelingBotanist : CardDef :=
  fromOracle [
    "Traveling Botanist",
    "{1}{G}",
    "Creature — Dog Scout",
    "2/3",
    "Whenever this creature becomes tapped, look at the top card of your library. If it's a land card, you may reveal it and put it into your hand. If you don't put the card into your hand, you may put it into your graveyard."
  ]

def twinBolt : CardDef :=
  fromOracle [
    "Twin Bolt",
    "{1}{R}",
    "Instant",
    "Twin Bolt deals 2 damage divided as you choose among one or two targets."
  ]

def twinmawStormbrood : CardDef :=
  fromOracle [
    "Twinmaw Stormbrood",
    "{5}{W}",
    "Creature — Dragon",
    "5/4",
    "Flying",
    "When this creature enters, you gain 5 life.",
    "//OMEN//",
    "Charring Bite",
    "{1}{R}",
    "Sorcery — Omen",
    "Charring Bite deals 5 damage to target creature without flying. (Then shuffle this card into its owner's library.)"
  ]

def uginEyeOfTheStorms : CardDef :=
  fromOracle [
    "Ugin, Eye of the Storms",
    "{7}",
    "Legendary Planeswalker — Ugin",
    "Loyalty: 7",
    "When you cast this spell, exile up to one target permanent that's one or more colors.",
    "Whenever you cast a colorless spell, exile up to one target permanent that's one or more colors.",
    "+2: You gain 3 life and draw a card.",
    "0: Add {C}{C}{C}.",
    "−11: Search your library for any number of colorless nonland cards, exile them, then shuffle. Until end of turn, you may cast those cards without paying their mana costs."
  ]

def unburiedEarthcarver : CardDef :=
  fromOracle [
    "Unburied Earthcarver",
    "{1}{B}",
    "Creature — Human Warrior",
    "2/2",
    "{2}, Sacrifice another creature: Put a +1/+1 counter on this creature."
  ]

def underfootUnderdogs : CardDef :=
  fromOracle [
    "Underfoot Underdogs",
    "{2}{R}",
    "Creature — Goblin Warrior",
    "1/2",
    "When this creature enters, create a 1/1 red Goblin creature token.",
    "{1}, {T}: Target creature you control with power 2 or less can't be blocked this turn."
  ]

def undergrowthLeopard : CardDef :=
  fromOracle [
    "Undergrowth Leopard",
    "{1}{G}",
    "Creature — Cat",
    "2/2",
    "Vigilance",
    "{1}, Sacrifice this creature: Destroy target artifact or enchantment."
  ]

def unendingWhisper : CardDef :=
  fromOracle [
    "Unending Whisper",
    "{U}",
    "Sorcery",
    "Draw a card.",
    "Harmonize {5}{U} (You may cast this card from your graveyard for its harmonize cost. You may tap a creature you control to reduce that cost by {X}, where X is its power. Then exile this spell.)"
  ]

def unitedBattlefront : CardDef :=
  fromOracle [
    "United Battlefront",
    "{3}{W}",
    "Sorcery",
    "Look at the top seven cards of your library. Put up to two noncreature, nonland permanent cards with mana value 3 or less from among them onto the battlefield. Put the rest on the bottom of your library in a random order."
  ]

def unrootedAncestor : CardDef :=
  fromOracle [
    "Unrooted Ancestor",
    "{2}{B}",
    "Creature — Spirit Cleric",
    "3/2",
    "Flash",
    "{1}, Sacrifice another creature: This creature gains indestructible until end of turn. Tap it. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def unsparingBoltcaster : CardDef :=
  fromOracle [
    "Unsparing Boltcaster",
    "{2}{R}",
    "Creature — Ogre Wizard",
    "3/3",
    "When this creature enters, it deals 5 damage to target creature an opponent controls that was dealt damage this turn."
  ]

def urenisRebuff : CardDef :=
  fromOracle [
    "Ureni's Rebuff",
    "{1}{U}",
    "Sorcery",
    "Return target creature to its owner's hand.",
    "Harmonize {5}{U} (You may cast this card from your graveyard for its harmonize cost. You may tap a creature you control to reduce that cost by {X}, where X is its power. Then exile this spell.)"
  ]

def ureniTheSongUnending : CardDef :=
  fromOracle [
    "Ureni, the Song Unending",
    "{5}{G}{U}{R}",
    "Legendary Creature — Spirit Dragon",
    "10/10",
    "Flying, protection from white and from black",
    "When Ureni enters, it deals X damage divided as you choose among any number of target creatures and/or planeswalkers your opponents control, where X is the number of lands you control."
  ]

def veneratedStormsinger : CardDef :=
  fromOracle [
    "Venerated Stormsinger",
    "{3}{B}",
    "Creature — Orc Cleric",
    "3/3",
    "Mobilize 1 (Whenever this creature attacks, create a tapped and attacking 1/1 red Warrior creature token. Sacrifice it at the beginning of the next end step.)",
    "Whenever this creature or another creature you control dies, each opponent loses 1 life and you gain 1 life."
  ]

def veteranIceClimber : CardDef :=
  fromOracle [
    "Veteran Ice Climber",
    "{1}{U}",
    "Creature — Human Scout",
    "1/3",
    "Vigilance",
    "This creature can't be blocked.",
    "Whenever this creature attacks, up to one target player mills cards equal to this creature's power. (They put that many cards from the top of their library into their graveyard.)"
  ]

def voiceOfVictory : CardDef :=
  fromOracle [
    "Voice of Victory",
    "{1}{W}",
    "Creature — Human Bard",
    "1/3",
    "Mobilize 2 (Whenever this creature attacks, create two tapped and attacking 1/1 red Warrior creature tokens. Sacrifice them at the beginning of the next end step.)",
    "Your opponents can't cast spells during your turn."
  ]

def wailOfWar : CardDef :=
  fromOracle [
    "Wail of War",
    "{2}{B}",
    "Instant",
    "Choose one —",
    "• Creatures target opponent controls get -1/-1 until end of turn.",
    "• Return up to two target creature cards from your graveyard to your hand."
  ]

def warEffort : CardDef :=
  fromOracle [
    "War Effort",
    "{3}{R}",
    "Enchantment",
    "Creatures you control get +1/+0.",
    "Whenever you attack, create a 1/1 red Warrior creature token that's tapped and attacking. Sacrifice it at the beginning of the next end step."
  ]

def wardenOfTheGrove : CardDef :=
  fromOracle [
    "Warden of the Grove",
    "{2}{G}",
    "Creature — Hydra",
    "2/2",
    "At the beginning of your end step, put a +1/+1 counter on this creature.",
    "Whenever another nontoken creature you control enters, it endures X, where X is the number of counters on this creature. (Put X +1/+1 counters on the creature that entered or create an X/X white Spirit creature token.)"
  ]

def watcherOfTheWayside : CardDef :=
  fromOracle [
    "Watcher of the Wayside",
    "{3}",
    "Artifact Creature — Golem",
    "3/2",
    "When this creature enters, target player mills two cards. You gain 2 life. (To mill two cards, a player puts the top two cards of their library into their graveyard.)"
  ]

def wayspeakerBodyguard : CardDef :=
  fromOracle [
    "Wayspeaker Bodyguard",
    "{3}{W}",
    "Creature — Orc Monk",
    "3/4",
    "When this creature enters, return target nonland permanent card with mana value 2 or less from your graveyard to your hand.",
    "Flurry — Whenever you cast your second spell each turn, tap target creature an opponent controls."
  ]

def whirlwingStormbrood : CardDef :=
  fromOracle [
    "Whirlwing Stormbrood",
    "{4}{U}",
    "Creature — Dragon",
    "4/3",
    "Flash",
    "Flying",
    "You may cast sorcery spells and Dragon spells as though they had flash.",
    "//OMEN//",
    "Dynamic Soar",
    "{2}{G}",
    "Sorcery — Omen",
    "Put three +1/+1 counters on target creature you control. (Then shuffle this card into its owner's library.)"
  ]

def wildRide : CardDef :=
  fromOracle [
    "Wild Ride",
    "{R}",
    "Sorcery",
    "Target creature gets +3/+0 and gains haste until end of turn.",
    "Harmonize {4}{R} (You may cast this card from your graveyard for its harmonize cost. You may tap a creature you control to reduce that cost by {X}, where X is its power. Then exile this spell.)"
  ]

def windScarredCrag : CardDef :=
  fromOracle [
    "Wind-Scarred Crag",
    "Land",
    "This land enters tapped.",
    "When this land enters, you gain 1 life.",
    "{T}: Add {R} or {W}."
  ]

def wingbladeDisciple : CardDef :=
  fromOracle [
    "Wingblade Disciple",
    "{2}{U}",
    "Creature — Human Monk",
    "2/2",
    "Flying",
    "Flurry — Whenever you cast your second spell each turn, create a 1/1 white Bird creature token with flying."
  ]

def wingspanStride : CardDef :=
  fromOracle [
    "Wingspan Stride",
    "{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and has flying.",
    "{2}{U}: Return this Aura to its owner's hand."
  ]

def winternightStories : CardDef :=
  fromOracle [
    "Winternight Stories",
    "{2}{U}",
    "Sorcery",
    "Draw three cards. Then discard two cards unless you discard a creature card.",
    "Harmonize {4}{U} (You may cast this card from your graveyard for its harmonize cost. You may tap a creature you control to reduce that cost by {X}, where X is its power. Then exile this spell.)"
  ]

def worthyCost : CardDef :=
  fromOracle [
    "Worthy Cost",
    "{B}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice a creature.",
    "Exile target creature or planeswalker."
  ]

def yathanRoadwatcher : CardDef :=
  fromOracle [
    "Yathan Roadwatcher",
    "{1}{W}{B}{G}",
    "Creature — Human Scout",
    "3/3",
    "When this creature enters, if you cast it, mill four cards. When you do, return target creature card with mana value 3 or less from your graveyard to the battlefield."
  ]

def yathanTombguard : CardDef :=
  fromOracle [
    "Yathan Tombguard",
    "{2}{B}",
    "Creature — Human Warrior",
    "2/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever a creature you control with a counter on it deals combat damage to a player, you draw a card and you lose 1 life."
  ]

def zurgosVanguard : CardDef :=
  fromOracle [
    "Zurgo's Vanguard",
    "{2}{R}",
    "Creature — Dog Soldier",
    "*/3",
    "Mobilize 1 (Whenever this creature attacks, create a tapped and attacking 1/1 red Warrior creature token. Sacrifice it at the beginning of the next end step.)",
    "Zurgo's Vanguard's power is equal to the number of creatures you control."
  ]

def zurgoThundersDecree : CardDef :=
  fromOracle [
    "Zurgo, Thunder's Decree",
    "{R}{W}{B}",
    "Legendary Creature — Orc Warrior",
    "2/4",
    "Mobilize 2 (Whenever this creature attacks, create two tapped and attacking 1/1 red Warrior creature tokens. Sacrifice them at the beginning of the next end step.)",
    "During your end step, Warrior tokens you control have \"This token can't be sacrificed.\""
  ]

/-- Every unique playable card in *Tarkir: Dragonstorm* (TDM). -/
@[irreducible, noinline] def tarkirDragonstormCards : Array CardDef := #[
  abzanDevotee, abzanMonument, adornedCrocodile, aegisSculptor,
  agentOfKotis, aggressiveNegotiations, ainokWayfarer, alchemistsAssistant,
  aleshasLegacy, allOutAssault, amblingStormshell, anafenzaUnyieldingLineage,
  arashinSunshield, armamentDragon, attunedHunter, auroralProcession,
  avengerOfTheFallen, awakenTheHonoredDead, barrensteppeSiege, bearerOfGlory,
  betorKinToAll, bewilderingBlizzard, bloodfellCaves, bloomvineRegent,
  blossomingSands, boneCairnButcher, boulderbornDragon, breachingDragonstorm,
  callTheSpiritDragons, causticExhale, championOfDusan, channeledDragonfire,
  clarionConqueror, constrictorSage, coordinatedManeuver, coriMountainMonastery,
  coriMountainStalwart, coriSteelCutter, corrodingDragonstorm, craterhoofBehemoth,
  cruelTruths, dalkovanEncampment, dalkovanPackbeasts, deathBegetsLife,
  defibrillatingCurrent, deltaBloodflies, descendantOfStorms, desperateMeasures,
  devotedDuelist, dirgurIslandDragon, dismalBackwater, dispellingExhale,
  disruptiveStormbrood, dracogenesis, dragonSniper, dragonsPrey,
  dragonbackAssault, dragonbackLancer, dragonbroodsRelic, dragonclawStrike,
  dragonfireBlade, dragonologist, dragonstormForecaster, dragonstormGlobe,
  dusyutEarthcarver, dutyBeyondDeath, effortlessMaster, elspethStormSlayer,
  embermouthSentinel, encroachingDragonstorm, equilibriumAdept, eshkiDragonclaw,
  essenceAnchor, evolvingWilds, fangkeepersFamiliar, felotharDawnOfTheAbzan,
  feralDeathgorger, fireRimForm, flameholdGrappler, fleetingEffigy,
  focusTheMind, forest, formationBreaker, fortressKinGuard,
  freshStart, frontierBivouac, frontlineRush, frostcliffSiege,
  furiousForebear, glacialDragonhunt, glacierwoodSiege, greatArashinCity,
  gurmagNightwatch, gurmagRakshasa, hardenedTactician, herdHeirloom,
  heritageReclamation, highspireBellRinger, hollowmurkSiege, hostOfTheHereafter,
  humblingElder, hundredBattleVeteran, iceridgeSerpent, inevitableDefeat,
  inspiritedVanguard, iridescentTiger, island, jadeCastSentinel,
  jeskaiBrushmaster, jeskaiDevotee, jeskaiMonument, jeskaiRevelation,
  jeskaiShrinekeeper, jungleHollow, karakykGuardian, kheruGoldkeeper,
  kinTreeNurturer, kinTreeSeverance, kishlaSkimmer, kishlaTrawlers,
  kishlaVillage, knockoutManeuver, kotisTheFangkeeper, krotiqNestguard,
  krumarInitiate, lasydProwler, lieInWait, lightfootTechnique,
  lotuslightDancers, loxodonBattlePriest, maelstromOfTheSpiritDragon, magmaticHellkite,
  mammothBellow, marangRiverRegent, marduDevotee, marduMonument,
  marduSiegebreaker, marshalOfTheLost, meticulousArtisan, mistriseVillage,
  moltenExhale, monasteryMessenger, mountain, moxJasper,
  mysticMonastery, nagaFleshcrafter, narsetsRebuke, narsetJeskaiWaymaster,
  naturesRhythm, nerivHeartOfTheStorm, newWayForward, nightbladeBrigade,
  nomadOutpost, opulentPalace, osseousExhale, overwhelmingSurge,
  perennation, piercingExhale, plains, poisedPractitioner,
  purgingStormbrood, qarsiRevenant, rainveilRejuvenator, rakshasasBargain,
  rallyTheMonastery, rebelliousStrike, rediscoverTheWay, reigningVictor,
  reputableMerchant, rescueLeopard, reverberatingSummons, revivalOfTheAncestors,
  rilingDawnbreaker, ringingStrikeMastery, riteOfRenewal, riverwalkTechnique,
  riverwheelSweep, roamersRoutine, roarOfEndlessSong, roilingDragonstorm,
  rotCurseRakshasa, ruggedHighlands, runescaleStormbrood, sageOfTheFang,
  sageOfTheSkies, saguPummeler, saguWildling, saltRoadPackbeast,
  saltRoadSkirmish, sandskitterOutrider, sandsteppeCitadel, sarkhansResolve,
  sarkhanDragonAscendant, scavengerRegent, scouredBarrens, seizeOpportunity,
  severancePriest, shikoParagonOfTheWay, shockBrigade, shockingSharpshooter,
  sibsigAppraiser, sidisiRegentOfTheMire, sinkholeSurveyor, skirmishRhino,
  smileAtDeath, snakeskinVeil, snowmeltStag, songcrafterMage,
  sonicShrieker, spectralDenial, stadiumHeadliner, stalwartSuccessor,
  starryEyedSkyrider, staticSnare, stillnessInMotion, stormbeaconBlade,
  stormplainDetainment, stormscaleScion, stormshriekFeral, strategicBetrayal,
  sultaiDevotee, sultaiMonument, summitIntimidator, sunpearlKirin,
  sunsetStrikemaster, surrakElusiveHunter, swamp, swiftwaterCliffs,
  synchronizedCharge, taigamMasterOpportunist, teemingDragonstorm, tempestHawk,
  temurBattlecrier, temurDevotee, temurMonument, temurTawnyback,
  tersaLightshatter, tevalArbiterOfVirtue, theSibsigCeremony, thornwoodFalls,
  thunderOfUnity, tradeRouteEnvoy, tranquilCove, travelingBotanist,
  twinBolt, twinmawStormbrood, uginEyeOfTheStorms, unburiedEarthcarver,
  underfootUnderdogs, undergrowthLeopard, unendingWhisper, unitedBattlefront,
  unrootedAncestor, unsparingBoltcaster, urenisRebuff, ureniTheSongUnending,
  veneratedStormsinger, veteranIceClimber, voiceOfVictory, wailOfWar,
  warEffort, wardenOfTheGrove, watcherOfTheWayside, wayspeakerBodyguard,
  whirlwingStormbrood, wildRide, windScarredCrag, windcragSiege,
  wingbladeDisciple, wingspanStride, winternightStories, worthyCost,
  yathanRoadwatcher, yathanTombguard, zurgosVanguard, zurgoThundersDecree
]

end Mtg.Engine.Catalog
