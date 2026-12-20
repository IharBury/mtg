import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Fallout catalog

Oracle characteristics for every unique playable card in *Magic: The Gathering—Fallout*
(PIP). Each new card is defined by its official Gatherer Oracle text, and every rules
line is modeled: no card keeps a line as printed text. Reprints already defined in
earlier catalog modules are reused directly.

Source: Gatherer set `PIP` (https://gatherer.wizards.com/sets/PIP; 540 English entries
deduplicating to 336 unique Oracle cards: 175 new cards including 1 Split Fuse card and
1 Adventure card, plus 161 reprints). When Scryfall does not match Gatherer, Gatherer
is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def acquiredMutation : CardDef :=
  fromOracle [
    "Acquired Mutation",
    "{2}{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 and is goaded. (It attacks each combat if able and attacks a player other than you if able.)",
    "Whenever enchanted creature attacks, defending player gets two rad counters."
  ]

def agentFrankHorrigan : CardDef :=
  fromOracle [
    "Agent Frank Horrigan",
    "{5}{B}{G}",
    "Legendary Creature — Mutant Warrior",
    "8/6",
    "Trample",
    "Agent Frank Horrigan has indestructible as long as it attacked this turn.",
    "Whenever Agent Frank Horrigan enters or attacks, proliferate twice. (To proliferate, choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def agilityBobblehead : CardDef :=
  fromOracle [
    "Agility Bobblehead",
    "{3}",
    "Artifact — Bobblehead",
    "{T}: Add one mana of any color.",
    "{3}, {T}: Up to X target creatures you control each gain haste until end of turn and can't be blocked this turn except by creatures with haste, where X is the number of Bobbleheads you control as you activate this ability."
  ]

def almostPerfect : CardDef :=
  fromOracle [
    "Almost Perfect",
    "{4}{G}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has base power and toughness 9/10 and has indestructible."
  ]

def alphaDeathclaw : CardDef :=
  fromOracle [
    "Alpha Deathclaw",
    "{4}{B}{G}",
    "Creature — Lizard Mutant",
    "6/6",
    "Menace, trample",
    "When this creature enters or becomes monstrous, destroy target permanent.",
    "{5}{B}{G}: Monstrosity 4. (If this creature isn't monstrous, put four +1/+1 counters on it and it becomes monstrous.)"
  ]

def animalFriend : CardDef :=
  fromOracle [
    "Animal Friend",
    "{1}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has \"Whenever this creature attacks, create a 1/1 green Squirrel creature token. Put a +1/+1 counter on that token for each Aura and Equipment attached to this creature other than Animal Friend.\""
  ]

def aradeshTheFounder : CardDef :=
  fromOracle [
    "Aradesh, the Founder",
    "{2}{W}",
    "Legendary Creature — Human Soldier",
    "1/4",
    "Enlist (As this creature attacks, you may tap a nonattacking creature you control without summoning sickness. When you do, add its power to this creature's until end of turn.)",
    "Whenever a creature you control attacks, if it enlisted a creature this combat, the creature that attacked gains double strike until end of turn. If that creature's power is 4 or greater, draw a card."
  ]

def arcadeGannon : CardDef :=
  fromOracle [
    "Arcade Gannon",
    "{2}{W}{U}",
    "Legendary Creature — Human Doctor",
    "2/3",
    "{T}: Draw a card, then discard a card. Put a quest counter on Arcade Gannon.",
    "For Auld Lang Syne — Once during each of your turns, you may cast an artifact or Human spell from your graveyard with mana value less than or equal to the number of quest counters on Arcade Gannon."
  ]

def armoryPaladin : CardDef :=
  fromOracle [
    "Armory Paladin",
    "{1}{R}{W}",
    "Creature — Human Knight",
    "3/3",
    "Trample",
    "Whenever you cast an Aura or Equipment spell, exile the top card of your library. You may play that card until the end of your next turn."
  ]

def assaultronDominator : CardDef :=
  fromOracle [
    "Assaultron Dominator",
    "{1}{R}",
    "Artifact Creature — Robot",
    "2/2",
    "When this creature enters, you get {E}{E} (two energy counters).",
    "Whenever an artifact creature you control attacks, you may pay {E}. If you do, put your choice of a +1/+1, first strike, or trample counter on that creature."
  ]

def assembleTheLegion : CardDef :=
  fromOracle [
    "Assemble the Legion",
    "{3}{R}{W}",
    "Enchantment",
    "At the beginning of your upkeep, put a muster counter on this enchantment. Then create a 1/1 red and white Soldier creature token with haste for each muster counter on this enchantment."
  ]

def atomize : CardDef :=
  fromOracle [
    "Atomize",
    "{2}{B}{G}",
    "Instant",
    "Destroy target nonland permanent. Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def automatedAssemblyLine : CardDef :=
  fromOracle [
    "Automated Assembly Line",
    "{1}{W}",
    "Artifact",
    "Whenever one or more artifact creatures you control deal combat damage to a player, you get {E} (an energy counter).",
    "Pay {E}{E}{E}: Create a tapped 3/3 colorless Robot artifact creature token."
  ]

def ayulaQueenAmongBears : CardDef :=
  fromOracle [
    "Ayula, Queen Among Bears",
    "{1}{G}",
    "Legendary Creature — Bear",
    "2/2",
    "Whenever another Bear you control enters, choose one —",
    "• Put two +1/+1 counters on target Bear.",
    "• Target Bear you control fights target creature you don't control."
  ]

def battleOfHooverDam : CardDef :=
  fromOracle [
    "Battle of Hoover Dam",
    "{3}{W}",
    "Enchantment",
    "As this enchantment enters, choose NCR or Legion.",
    "• NCR — At the beginning of your end step, return target creature card with mana value 3 or less from your graveyard to the battlefield with a finality counter on it.",
    "• Legion — Whenever a creature you control dies, put two +1/+1 counters on target creature you control."
  ]

def behemothOfVault0 : CardDef :=
  fromOracle [
    "Behemoth of Vault 0",
    "{6}",
    "Artifact Creature — Robot",
    "6/6",
    "Trample",
    "When this creature enters, you get {E}{E}{E}{E} (four energy counters).",
    "When this creature dies, you may pay an amount of {E} equal to target nonland permanent's mana value. When you do, destroy that permanent."
  ]

def bighornerRancher : CardDef :=
  fromOracle [
    "Bighorner Rancher",
    "{4}{G}",
    "Creature — Human Ranger",
    "2/5",
    "Vigilance",
    "{T}: Add an amount of {G} equal to the greatest power among creatures you control.",
    "Sacrifice this creature: You gain life equal to the greatest toughness among other creatures you control."
  ]

def blackMarket : CardDef :=
  fromOracle [
    "Black Market",
    "{3}{B}{B}",
    "Enchantment",
    "Whenever a creature dies, put a charge counter on this enchantment.",
    "At the beginning of your first main phase, add {B} for each charge counter on this enchantment."
  ]

def bloatflySwarm : CardDef :=
  fromOracle [
    "Bloatfly Swarm",
    "{3}{B}",
    "Creature — Insect Mutant",
    "0/0",
    "Flying",
    "This creature enters with five +1/+1 counters on it.",
    "If damage would be dealt to this creature while it has a +1/+1 counter on it, prevent that damage, remove that many +1/+1 counters from it, then give each player a rad counter for each +1/+1 counter removed this way."
  ]

def bloodforgedBattleAxe : CardDef :=
  fromOracle [
    "Bloodforged Battle-Axe",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+0.",
    "Whenever equipped creature deals combat damage to a player, create a token that's a copy of this Equipment.",
    "Equip {2}"
  ]

def boomerScrapper : CardDef :=
  fromOracle [
    "Boomer Scrapper",
    "{1}{B}{R}",
    "Creature — Human Soldier",
    "1/1",
    "Whenever this creature enters or attacks, you lose 1 life and create a Junk token. (It's an artifact with \"{T}, Sacrifice this token: Exile the top card of your library. You may play that card this turn. Activate only as a sorcery.\")",
    "Whenever a token you control leaves the battlefield, put a +1/+1 counter on this creature."
  ]

def bottleCapBlast : CardDef :=
  fromOracle [
    "Bottle-Cap Blast",
    "{4}{R}",
    "Instant",
    "Improvise (Your artifacts can help cast this spell. Each artifact you tap after you're done activating mana abilities pays for {1}.)",
    "Bottle-Cap Blast deals 5 damage to any target. If excess damage was dealt to a permanent this way, create that many tapped Treasure tokens. (They're artifacts with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def brassKnuckles : CardDef :=
  fromOracle [
    "Brass Knuckles",
    "{4}",
    "Artifact — Equipment",
    "When you cast this spell, copy it. (The copy becomes a token.)",
    "Equipped creature has double strike as long as two or more Equipment are attached to it.",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def breakDown : CardDef :=
  fromOracle [
    "Break Down",
    "{2}{G}",
    "Instant",
    "Destroy target artifact or enchantment. Create a Junk token. (It's an artifact with \"{T}, Sacrifice this token: Exile the top card of your library. You may play that card this turn. Activate only as a sorcery.\")"
  ]

def brotherhoodOutcast : CardDef :=
  fromOracle [
    "Brotherhood Outcast",
    "{2}{W}",
    "Creature — Human Soldier",
    "3/2",
    "When this creature enters, choose one —",
    "• Return target Aura or Equipment card with mana value 3 or less from your graveyard to the battlefield.",
    "• Put a shield counter on target creature. (If it would be dealt damage or destroyed, remove a shield counter from it instead.)"
  ]

def brotherhoodScribe : CardDef :=
  fromOracle [
    "Brotherhood Scribe",
    "{1}{W}",
    "Creature — Human Artificer",
    "1/3",
    "Metalcraft — {T}: You get {E} (an energy counter). Activate only if you control three or more artifacts.",
    "Whenever you get one or more {E} during your turn, creatures you control get +1/+1 until end of turn."
  ]

def brotherhoodVertibird : CardDef :=
  fromOracle [
    "Brotherhood Vertibird",
    "{3}",
    "Artifact — Vehicle",
    "*/4",
    "Flying",
    "Brotherhood Vertibird's power is equal to the number of artifacts you control.",
    "Crew 2 (Tap any number of creatures you control with total power 2 or greater: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def butchDeLoriaTunnelSnake : CardDef :=
  fromOracle [
    "Butch DeLoria, Tunnel Snake",
    "{1}{B}",
    "Legendary Creature — Human Rogue",
    "2/2",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Tunnel Snakes Rule! — Whenever Butch DeLoria attacks, it gets +1/+1 until end of turn for each other Rogue and/or Snake you control.",
    "{1}{B}: Put a menace counter on another target creature. It becomes a Rogue in addition to its other types."
  ]

def camp : CardDef :=
  fromOracle [
    "C.A.M.P.",
    "{3}",
    "Artifact — Fortification",
    "Whenever fortified land is tapped for mana, put a +1/+1 counter on target creature you control. If that creature shares a color with the mana that land produced, create a Junk token. (It's an artifact with \"{T}, Sacrifice this token: Exile the top card of your library. You may play that card this turn. Activate only as a sorcery.\")",
    "Fortify {3} ({3}: Attach to target land you control. Fortify only as a sorcery.)"
  ]

def caesarLegionsEmperor : CardDef :=
  fromOracle [
    "Caesar, Legion's Emperor",
    "{1}{R}{W}{B}",
    "Legendary Creature — Human Soldier",
    "4/4",
    "Whenever you attack, you may sacrifice another creature. When you do, choose two —",
    "• Create two 1/1 red and white Soldier creature tokens with haste that are tapped and attacking.",
    "• You draw a card and you lose 1 life.",
    "• Caesar deals damage equal to the number of creature tokens you control to target opponent."
  ]

def caitCageBrawler : CardDef :=
  fromOracle [
    "Cait, Cage Brawler",
    "{R}{G}",
    "Legendary Creature — Human Warrior",
    "1/1",
    "During your turn, Cait has indestructible.",
    "Whenever Cait attacks, you and defending player each draw a card, then discard a card. Put two +1/+1 counters on Cait if you discarded the card with the greatest mana value among those cards or tied for greatest."
  ]

def captainOfTheWatch : CardDef :=
  fromOracle [
    "Captain of the Watch",
    "{4}{W}{W}",
    "Creature — Human Soldier",
    "3/3",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "Other Soldier creatures you control get +1/+1 and have vigilance.",
    "When this creature enters, create three 1/1 white Soldier creature tokens."
  ]

def cassHandOfVengeance : CardDef :=
  fromOracle [
    "Cass, Hand of Vengeance",
    "{2}{R}{W}",
    "Legendary Creature — Human Ranger",
    "4/3",
    "Vigilance",
    "Whenever Cass or another creature you control dies, if it was enchanted or equipped, return any number of Aura cards that were attached to it from your graveyard to the battlefield attached to target creature, then attach any number of Equipment that were attached to it to that creature."
  ]

def cathedralAcolyte : CardDef :=
  fromOracle [
    "Cathedral Acolyte",
    "{1}{G}",
    "Creature — Human Cleric",
    "1/2",
    "Each creature you control with a counter on it has ward {1}. (Whenever it becomes the target of a spell or ability an opponent controls, counter it unless that player pays {1}.)",
    "{T}: Put a +1/+1 counter on target creature that entered this turn."
  ]

def charismaBobblehead : CardDef :=
  fromOracle [
    "Charisma Bobblehead",
    "{3}",
    "Artifact — Bobblehead",
    "{T}: Add one mana of any color.",
    "{4}, {T}: Create X 1/1 white Soldier creature tokens, where X is the number of Bobbleheads you control. Activate only as a sorcery."
  ]

def codsworthHandyHelper : CardDef :=
  fromOracle [
    "Codsworth, Handy Helper",
    "{2}{W}",
    "Legendary Artifact Creature — Robot",
    "2/3",
    "Commanders you control have ward {2}.",
    "{T}: Add {W}{W}. Spend this mana only to cast Aura and/or Equipment spells.",
    "{T}: Attach target Aura or Equipment you control to target creature you control. Activate only as a sorcery."
  ]

def colonelAutumn : CardDef :=
  fromOracle [
    "Colonel Autumn",
    "{1}{W}{B}",
    "Legendary Creature — Human Soldier",
    "2/3",
    "Lifelink",
    "Exploit (When this creature enters, you may sacrifice a creature.)",
    "Other legendary creatures you control have exploit.",
    "Whenever a creature you control exploits a creature, put a +1/+1 counter on each creature you control."
  ]

def commanderSofiaDaguerre : CardDef :=
  fromOracle [
    "Commander Sofia Daguerre",
    "{3}{W}",
    "Legendary Creature — Human Pilot",
    "1/3",
    "Flash",
    "Crash Landing — When Commander Sofia Daguerre enters, destroy up to one target legendary permanent. That permanent's controller creates a Junk token. (It's an artifact with \"{T}, Sacrifice this token: Exile the top card of your library. You may play that card this turn. Activate only as a sorcery.\")"
  ]

def contaminatedDrink : CardDef :=
  fromOracle [
    "Contaminated Drink",
    "{X}{U}{B}",
    "Instant",
    "Draw X cards, then you get half X rad counters, rounded up."
  ]

def craigBooneNovacGuard : CardDef :=
  fromOracle [
    "Craig Boone, Novac Guard",
    "{1}{R}{W}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "Reach, lifelink",
    "One for My Baby — Whenever you attack with two or more creatures, put two quest counters on Craig Boone. When you do, Craig Boone deals damage equal to the number of quest counters on it to up to one target creature unless that creature's controller has Craig Boone deal that much damage to them."
  ]

def crimsonCaravaneer : CardDef :=
  fromOracle [
    "Crimson Caravaneer",
    "{2}{R}",
    "Creature — Human Scout",
    "1/2",
    "Double strike, trample",
    "Whenever this creature deals combat damage to a player, create a Junk token. (It's an artifact with \"{T}, Sacrifice this token: Exile the top card of your library. You may play that card this turn. Activate only as a sorcery.\")"
  ]

def crucibleOfWorlds : CardDef :=
  fromOracle [
    "Crucible of Worlds",
    "{3}",
    "Artifact",
    "You may play lands from your graveyard."
  ]

def crushContraband : CardDef :=
  fromOracle [
    "Crush Contraband",
    "{3}{W}",
    "Instant",
    "Choose one or both —",
    "• Exile target artifact.",
    "• Exile target enchantment."
  ]

def curieEmergentIntelligence : CardDef :=
  fromOracle [
    "Curie, Emergent Intelligence",
    "{1}{U}",
    "Legendary Artifact Creature — Robot",
    "1/3",
    "Whenever Curie deals combat damage to a player, draw cards equal to its base power.",
    "{1}{U}, Exile another nontoken artifact creature you control: Curie becomes a copy of the exiled creature, except it has \"Whenever this creature deals combat damage to a player, draw cards equal to its base power.\""
  ]

def desdemonaFreedomsEdge : CardDef :=
  fromOracle [
    "Desdemona, Freedom's Edge",
    "{2}{R}{W}",
    "Legendary Creature — Human Rogue",
    "3/4",
    "Vigilance",
    "Whenever Desdemona attacks, target creature card in your graveyard that's an artifact or that has mana value 3 or less gains escape until end of turn. The escape cost is equal to its mana cost plus exile two other cards from your graveyard. (You may cast it from your graveyard for its escape cost this turn.)"
  ]

def diamondCity : CardDef :=
  fromOracle [
    "Diamond City",
    "Land",
    "This land enters with a shield counter on it. (If it would be dealt damage or destroyed, remove a shield counter from it instead.)",
    "{T}: Add {C}.",
    "{T}: Move a shield counter from this land onto target creature. Activate only if two or more creatures entered the battlefield under your control this turn."
  ]

def dogmeatEverLoyal : CardDef :=
  fromOracle [
    "Dogmeat, Ever Loyal",
    "{R}{G}{W}",
    "Legendary Creature — Dog",
    "3/3",
    "When Dogmeat enters, mill five cards, then return an Aura or Equipment card from your graveyard to your hand.",
    "Whenever a creature you control that's enchanted or equipped attacks, create a Junk token. (It's an artifact with \"{T}, Sacrifice this token: Exile the top card of your library. You may play that card this turn. Activate only as a sorcery.\")"
  ]

def drMadisonLi : CardDef :=
  fromOracle [
    "Dr. Madison Li",
    "{U}{R}{W}",
    "Legendary Creature — Human Scientist",
    "2/3",
    "Whenever you cast an artifact spell, you get {E} (an energy counter).",
    "{T}, Pay {E}: Target creature gets +1/+0 and gains trample and haste until end of turn.",
    "{T}, Pay {E}{E}{E}: Draw a card.",
    "{T}, Pay {E}{E}{E}{E}{E}: Return target artifact card from your graveyard to the battlefield tapped."
  ]

def duchessWaywardTavernkeep : CardDef :=
  fromOracle [
    "Duchess, Wayward Tavernkeep",
    "{3}{R}",
    "Legendary Creature — Human Citizen",
    "4/3",
    "Hunters for Hire — Whenever a creature you control deals combat damage to a player, put a quest counter on it.",
    "{1}, Remove a quest counter from a permanent you control: Create a Junk token. (It's an artifact with \"{T}, Sacrifice this token: Exile the top card of your library. You may play that card this turn. Activate only as a sorcery.\")"
  ]

def edELonesomeEyebot : CardDef :=
  fromOracle [
    "ED-E, Lonesome Eyebot",
    "{3}",
    "Legendary Artifact Creature — Robot",
    "2/1",
    "Flying",
    "ED-E My Love — Whenever you attack, if the number of attacking creatures is greater than the number of quest counters on ED-E, put a quest counter on it.",
    "{2}, Sacrifice ED-E: Draw a card, then draw an additional card for each quest counter on ED-E."
  ]

def elderArthurMaxson : CardDef :=
  fromOracle [
    "Elder Arthur Maxson",
    "{1}{W}{B}",
    "Legendary Creature — Human Knight",
    "4/2",
    "Creature tokens you control have training. (Whenever a creature token you control attacks with another creature with greater power, put a +1/+1 counter on that token.)",
    "Blind Betrayal — Sacrifice another creature: Elder Arthur Maxson gains indestructible until end of turn."
  ]

def elderOwynLyons : CardDef :=
  fromOracle [
    "Elder Owyn Lyons",
    "{2}{W}{U}",
    "Legendary Creature — Human Knight",
    "3/3",
    "Artifacts you control have ward {1}. (Whenever an artifact you control becomes the target of a spell or ability an opponent controls, counter it unless that player pays {1}.)",
    "When Elder Owyn Lyons enters or dies, return target artifact card from your graveyard to your hand."
  ]

def electrosiphon : CardDef :=
  fromOracle [
    "Electrosiphon",
    "{U}{U}{R}",
    "Instant",
    "Counter target spell. You get an amount of {E} (energy counters) equal to its mana value."
  ]

def enduranceBobblehead : CardDef :=
  fromOracle [
    "Endurance Bobblehead",
    "{3}",
    "Artifact — Bobblehead",
    "{T}: Add one mana of any color.",
    "{3}, {T}: Up to X target creatures you control get +1/+0 and gain indestructible until end of turn, where X is the number of Bobbleheads you control as you activate this ability. Activate only as a sorcery."
  ]

def entrapmentManeuver : CardDef :=
  fromOracle [
    "Entrapment Maneuver",
    "{3}{W}",
    "Instant",
    "Target player sacrifices an attacking creature of their choice. You create X 1/1 white Soldier creature tokens, where X is that creature's toughness."
  ]

def expertLevelSafe : CardDef :=
  fromOracle [
    "Expert-Level Safe",
    "{2}",
    "Artifact",
    "When this artifact enters, exile the top two cards of your library face down.",
    "{1}, {T}: You and target opponent each secretly choose 1, 2, or 3. Then those choices are revealed. If they match, sacrifice this artifact and put all cards exiled with it into their owners' hands. Otherwise, exile the top card of your library face down."
  ]

def feralGhoul : CardDef :=
  fromOracle [
    "Feral Ghoul",
    "{2}{B}",
    "Creature — Zombie Mutant",
    "2/2",
    "Menace",
    "Whenever another creature you control dies, put a +1/+1 counter on this creature.",
    "When this creature dies, each opponent gets a number of rad counters equal to its power."
  ]

def ferventCharge : CardDef :=
  fromOracle [
    "Fervent Charge",
    "{1}{R}{W}{B}",
    "Enchantment",
    "Whenever a creature you control attacks, it gets +2/+2 until end of turn."
  ]

def frayingSanity : CardDef :=
  fromOracle [
    "Fraying Sanity",
    "{2}{U}",
    "Enchantment — Aura Curse",
    "Enchant player",
    "At the beginning of each end step, enchanted player mills X cards, where X is the number of cards put into their graveyard from anywhere this turn."
  ]

def garyClone : CardDef :=
  fromOracle [
    "Gary Clone",
    "{1}{W}",
    "Creature — Human Citizen",
    "1/3",
    "Squad {2} (As an additional cost to cast this spell, you may pay {2} any number of times. When this creature enters, create that many tokens that are copies of it.)",
    "Whenever this creature attacks, each creature you control named Gary Clone gets +1/+0 until end of turn."
  ]

def gemrazer : CardDef :=
  fromOracle [
    "Gemrazer",
    "{3}{G}",
    "Creature — Beast",
    "4/4",
    "Mutate {1}{G}{G} (If you cast this spell for its mutate cost, put it over or under target non-Human creature you own. They mutate into the creature on top plus all abilities from under it.)",
    "Reach, trample",
    "Whenever this creature mutates, destroy target artifact or enchantment an opponent controls."
  ]

def generalsEnforcer : CardDef :=
  fromOracle [
    "General's Enforcer",
    "{W}{B}",
    "Creature — Human Soldier",
    "2/3",
    "Legendary Humans you control have indestructible.",
    "{2}{W}{B}: Exile target card from a graveyard. If it was a creature card, create a 1/1 white Human Soldier creature token."
  ]

def glowingOne : CardDef :=
  fromOracle [
    "Glowing One",
    "{2}{G}",
    "Creature — Zombie Mutant",
    "2/2",
    "Deathtouch",
    "Whenever this creature deals combat damage to a player, they get four rad counters.",
    "Whenever a player mills a nonland card, you gain 1 life."
  ]

def grimReapersSprint : CardDef :=
  fromOracle [
    "Grim Reaper's Sprint",
    "{4}{R}",
    "Enchantment — Aura",
    "Morbid — This spell costs {3} less to cast if a creature died this turn.",
    "Enchant creature",
    "When this Aura enters, untap each creature you control. If it's your main phase, there is an additional combat phase after this phase.",
    "Enchanted creature gets +2/+2 and has haste."
  ]

def gunnerConscript : CardDef :=
  fromOracle [
    "Gunner Conscript",
    "{1}{G}",
    "Creature — Human Mercenary",
    "2/2",
    "Trample",
    "This creature gets +1/+1 for each Aura and Equipment attached to it.",
    "When this creature dies, if it was enchanted, create a Junk token.",
    "When this creature dies, if it was equipped, create a Junk token."
  ]

def heliosOne : CardDef :=
  fromOracle [
    "HELIOS One",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}: You get {E} (an energy counter).",
    "{3}, {T}, Pay X {E}, Sacrifice this land: Destroy target nonland permanent with mana value X. Activate only as a sorcery."
  ]

def hancockGhoulishMayor : CardDef :=
  fromOracle [
    "Hancock, Ghoulish Mayor",
    "{2}{B}",
    "Legendary Creature — Zombie Mutant Advisor",
    "2/1",
    "Each other creature you control that's a Zombie or Mutant gets +X/+X, where X is the number of counters on Hancock.",
    "Undying (When this creature dies, if it had no +1/+1 counters on it, return it to the battlefield under its owner's control with a +1/+1 counter on it.)"
  ]

def haroldAndBobFirstNumens : CardDef :=
  fromOracle [
    "Harold and Bob, First Numens",
    "{2}{G}",
    "Legendary Creature — Treefolk Mutant",
    "3/3",
    "Reach, vigilance",
    "When Harold and Bob dies, if it was a creature, return it to the battlefield. It's an Aura enchantment with enchant Forest you control and \"Enchanted Forest has '{T}: Add three mana of any one color. You get two rad counters.'\" Harold and Bob loses all other abilities."
  ]

def ianTheReckless : CardDef :=
  fromOracle [
    "Ian the Reckless",
    "{1}{R}",
    "Legendary Creature — Human Warrior",
    "2/1",
    "Whenever Ian the Reckless attacks, if it's modified, you may have it deal damage equal to its power to you and any target. (Equipment, Auras you control, and counters are modifications.)"
  ]

def idolized : CardDef :=
  fromOracle [
    "Idolized",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has \"Whenever this creature attacks alone, it gets +X/+X until end of turn, where X is the number of nonland permanents you control.\""
  ]

def impassionedOrator : CardDef :=
  fromOracle [
    "Impassioned Orator",
    "{1}{W}",
    "Creature — Human Cleric",
    "2/2",
    "Whenever another creature you control enters, you gain 1 life."
  ]

def infestingRadroach : CardDef :=
  fromOracle [
    "Infesting Radroach",
    "{2}{B}",
    "Creature — Insect Mutant",
    "2/2",
    "Flying",
    "This creature can't block.",
    "Whenever this creature deals combat damage to a player, they get that many rad counters.",
    "Whenever an opponent mills a nonland card, if this creature is in your graveyard, you may return it to your hand."
  ]

def intelligenceBobblehead : CardDef :=
  fromOracle [
    "Intelligence Bobblehead",
    "{3}",
    "Artifact — Bobblehead",
    "{T}: Add one mana of any color.",
    "{5}, {T}: Draw X cards, where X is the number of Bobbleheads you control."
  ]

def inventoryManagement : CardDef :=
  fromOracle [
    "Inventory Management",
    "{R}{W}",
    "Instant",
    "Split second (As long as this spell is on the stack, players can't cast spells or activate abilities that aren't mana abilities.)",
    "For each Aura and Equipment you control, you may attach it to a creature you control."
  ]

def jamesWanderingDad : CardDef :=
  fromOracle [
    "James, Wandering Dad",
    "{2}{U}",
    "Legendary Creature — Human Scientist",
    "2/4",
    "{T}: Add {C}{C}. Spend this mana only to activate abilities.",
    "//ADV//",
    "Follow Him",
    "{X}{U}{U}",
    "Instant — Adventure",
    "Investigate X times. (Then exile this card. You may cast the creature later from exile.)"
  ]

def jasonBrightGlowingProphet : CardDef :=
  fromOracle [
    "Jason Bright, Glowing Prophet",
    "{2}{U}",
    "Legendary Creature — Zombie Mutant Advisor",
    "2/3",
    "Whenever a Zombie or Mutant you control dies, if its power was different from its base power, draw a card.",
    "Come Fly With Me — {2}, Sacrifice a creature: Put a +1/+1 counter on target creature you control. It gains flying until end of turn."
  ]

def junkJet : CardDef :=
  fromOracle [
    "Junk Jet",
    "{1}{R}",
    "Artifact — Equipment",
    "When this Equipment enters, create a Junk token. (It's an artifact with \"{T}, Sacrifice this token: Exile the top card of your library. You may play that card this turn. Activate only as a sorcery.\")",
    "{3}, Sacrifice another artifact: Double equipped creature's power until end of turn.",
    "Equip {1}"
  ]

def junktown : CardDef :=
  fromOracle [
    "Junktown",
    "Land",
    "{T}: Add {C}.",
    "{4}{R}, {T}, Sacrifice this land: Create three Junk tokens. (They're artifacts with \"{T}, Sacrifice this token: Exile the top card of your library. You may play that card this turn. Activate only as a sorcery.\")"
  ]

def keeperOfTheAccord : CardDef :=
  fromOracle [
    "Keeper of the Accord",
    "{3}{W}",
    "Creature — Human Soldier",
    "3/4",
    "At the beginning of each opponent's end step, if that player controls more creatures than you, create a 1/1 white Soldier creature token.",
    "At the beginning of each opponent's end step, if that player controls more lands than you, you may search your library for a basic Plains card, put it onto the battlefield tapped, then shuffle."
  ]

def kelloggDangerousMind : CardDef :=
  fromOracle [
    "Kellogg, Dangerous Mind",
    "{1}{B}{R}",
    "Legendary Creature — Human Mercenary",
    "3/2",
    "First strike, haste",
    "Whenever Kellogg attacks, create a Treasure token.",
    "Sacrifice five Treasures: Gain control of target creature for as long as you control Kellogg. Activate only as a sorcery."
  ]

def legateLaniusCaesarsAce : CardDef :=
  fromOracle [
    "Legate Lanius, Caesar's Ace",
    "{2}{B}{R}",
    "Legendary Creature — Human Soldier",
    "2/2",
    "Decimate — When Legate Lanius enters, each opponent sacrifices a tenth of the creatures they control of their choice, rounded up.",
    "Whenever an opponent sacrifices a creature, put a +1/+1 counter on Legate Lanius."
  ]

def libertyPrimeRecharged : CardDef :=
  fromOracle [
    "Liberty Prime, Recharged",
    "{2}{U}{R}{W}",
    "Legendary Artifact Creature — Robot",
    "8/8",
    "Vigilance, trample, haste",
    "Whenever Liberty Prime attacks or blocks, sacrifice it unless you pay {E}{E} (two energy counters).",
    "{2}, {T}, Sacrifice an artifact: You get {E}{E} and draw a card."
  ]

def lilyBowenRagingGrandma : CardDef :=
  fromOracle [
    "Lily Bowen, Raging Grandma",
    "{3}{G}",
    "Legendary Creature — Mutant Warrior",
    "0/0",
    "Vigilance",
    "Lily Bowen enters with two +1/+1 counters on it.",
    "At the beginning of your upkeep, double the number of +1/+1 counters on Lily Bowen if its power is 16 or less. Otherwise, remove all but one +1/+1 counter from it, then you gain 1 life for each +1/+1 counter removed this way."
  ]

def luckBobblehead : CardDef :=
  fromOracle [
    "Luck Bobblehead",
    "{3}",
    "Artifact — Bobblehead",
    "{T}: Add one mana of any color.",
    "{1}, {T}: Roll X six-sided dice, where X is the number of Bobbleheads you control. Create a tapped Treasure token for each even result. If you rolled 6 exactly seven times, you win the game."
  ]

def lumberingMegasloth : CardDef :=
  fromOracle [
    "Lumbering Megasloth",
    "{10}{G}{G}",
    "Creature — Sloth Mutant",
    "8/8",
    "This spell costs {1} less to cast for each counter among players and permanents.",
    "Trample",
    "This creature enters tapped."
  ]

def maccreadyLamplightMayor : CardDef :=
  fromOracle [
    "MacCready, Lamplight Mayor",
    "{W}{B}",
    "Legendary Creature — Human Advisor",
    "1/3",
    "Whenever a creature you control with power 2 or less attacks, it gains skulk until end of turn. (It can't be blocked by creatures with greater power.)",
    "Whenever a creature with power 4 or greater attacks you, its controller loses 2 life and you gain 2 life."
  ]

def mantleOfTheAncients : CardDef :=
  fromOracle [
    "Mantle of the Ancients",
    "{3}{W}{W}",
    "Enchantment — Aura",
    "Enchant creature you control",
    "When this Aura enters, return any number of target Aura and/or Equipment cards from your graveyard to the battlefield attached to enchanted creature.",
    "Enchanted creature gets +1/+1 for each Aura and Equipment attached to it."
  ]

def marcusMutantMayor : CardDef :=
  fromOracle [
    "Marcus, Mutant Mayor",
    "{3}{G}{U}",
    "Legendary Creature — Mutant Advisor",
    "4/4",
    "Vigilance, trample",
    "Whenever a creature you control deals combat damage to a player, draw a card if that creature has a +1/+1 counter on it. If it doesn't, put a +1/+1 counter on it."
  ]

def mariposaMilitaryBase : CardDef :=
  fromOracle [
    "Mariposa Military Base",
    "Land",
    "You may have this land enter tapped. If you do, you get two rad counters.",
    "{T}: Add {C}.",
    "{5}, {T}: Draw a card. This ability costs {1} less to activate for each rad counter you have."
  ]

def masterworkOfIngenuity : CardDef :=
  fromOracle [
    "Masterwork of Ingenuity",
    "{1}",
    "Artifact — Equipment",
    "You may have this Equipment enter as a copy of any Equipment on the battlefield."
  ]

def megatonsFate : CardDef :=
  fromOracle [
    "Megaton's Fate",
    "{5}{R}",
    "Sorcery",
    "Choose one —",
    "• Disarm — Destroy target artifact. Create four Treasure tokens.",
    "• Detonate — Megaton's Fate deals 8 damage to each creature. Each player gets four rad counters."
  ]

def mirelurkQueen : CardDef :=
  fromOracle [
    "Mirelurk Queen",
    "{4}{U}",
    "Creature — Crab Mutant",
    "4/4",
    "Vigilance",
    "When this creature enters, target player gets two rad counters.",
    "Whenever one or more nonland cards are milled, draw a card, then put a +1/+1 counter on this creature. This ability triggers only once each turn."
  ]

def misterGutsy : CardDef :=
  fromOracle [
    "Mister Gutsy",
    "{2}",
    "Artifact Creature — Robot Soldier",
    "1/1",
    "Whenever you cast an Aura or Equipment spell, put a +1/+1 counter on this creature.",
    "When this creature dies, create X Junk tokens, where X is the number of +1/+1 counters on it. (They're artifacts with \"{T}, Sacrifice this token: Exile the top card of your library. You may play that card this turn. Activate only as a sorcery.\")"
  ]

def moiraBrownGuideAuthor : CardDef :=
  fromOracle [
    "Moira Brown, Guide Author",
    "{1}{R}{W}",
    "Legendary Creature — Human Citizen",
    "2/3",
    "When Moira Brown enters, create a colorless Book Equipment artifact token named Wasteland Survival Guide with \"Equipped creature gets +1/+1 for each quest counter among permanents you control\" and equip {1}.",
    "Whenever you attack, put a quest counter on target nonland permanent you control."
  ]

def mortuaryMire : CardDef :=
  fromOracle [
    "Mortuary Mire",
    "Land",
    "This land enters tapped.",
    "When this land enters, you may put target creature card from your graveyard on top of your library.",
    "{T}: Add {B}."
  ]

def mrHousePresidentAndCeo : CardDef :=
  fromOracle [
    "Mr. House, President and CEO",
    "{R}{W}{B}",
    "Legendary Artifact Creature — Human",
    "0/4",
    "Whenever you roll a 4 or higher, create a 3/3 colorless Robot artifact creature token. If you rolled 6 or higher, instead create that token and a Treasure token.",
    "{4}, {T}: Roll a six-sided die plus an additional six-sided die for each mana from Treasures spent to activate this ability."
  ]

def mutationalAdvantage : CardDef :=
  fromOracle [
    "Mutational Advantage",
    "{1}{G}{U}",
    "Instant",
    "Permanents you control with counters on them gain hexproof and indestructible until end of turn. Prevent all damage that would be dealt to those permanents this turn. Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def mysteriousStranger : CardDef :=
  fromOracle [
    "Mysterious Stranger",
    "{2}{R}{R}",
    "Creature — Human Rogue",
    "3/2",
    "Flash",
    "When this creature enters, for each graveyard with an instant or sorcery card in it, exile target instant or sorcery card from that graveyard. If two or more cards are exiled this way, choose one of them at random and copy it. You may cast the copy without paying its mana cost."
  ]

def nerdRage : CardDef :=
  fromOracle [
    "Nerd Rage",
    "{2}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, draw two cards.",
    "Enchanted creature has \"You have no maximum hand size\" and \"Whenever this creature attacks, if you have ten or more cards in hand, it gets +10/+10 until end of turn.\""
  ]

def nickValentinePrivateEye : CardDef :=
  fromOracle [
    "Nick Valentine, Private Eye",
    "{2}{U}",
    "Legendary Artifact Creature — Synth Detective",
    "2/2",
    "Nick Valentine can't be blocked except by artifact creatures.",
    "Whenever Nick Valentine or another artifact creature you control dies, you may investigate. (To investigate, create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def nightkinAmbusher : CardDef :=
  fromOracle [
    "Nightkin Ambusher",
    "{2}{U}{B}",
    "Creature — Mutant Warrior",
    "4/4",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "When this creature enters, target player gets four rad counters.",
    "This creature can't be blocked as long as defending player has a rad counter."
  ]

def nuclearFallout : CardDef :=
  fromOracle [
    "Nuclear Fallout",
    "{X}{B}{B}",
    "Sorcery",
    "Each creature gets twice -X/-X until end of turn. Each player gets X rad counters."
  ]

def nukaColaVendingMachine : CardDef :=
  fromOracle [
    "Nuka-Cola Vending Machine",
    "{3}",
    "Artifact",
    "{1}, {T}: Create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Whenever you sacrifice a Food, create a tapped Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def nukaNukeLauncher : CardDef :=
  fromOracle [
    "Nuka-Nuke Launcher",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +3/+0 and has intimidate. (It can't be blocked except by artifact creatures and/or creatures that share a color with it.)",
    "Whenever equipped creature attacks, until the end of defending player's next turn, that player gets two rad counters whenever they cast a spell.",
    "Equip {3}"
  ]

def openTheVaults : CardDef :=
  fromOracle [
    "Open the Vaults",
    "{4}{W}{W}",
    "Sorcery",
    "Return all artifact and enchantment cards from all graveyards to the battlefield under their owners' control. (Auras with nothing to enchant remain in graveyards.)"
  ]

def overencumbered : CardDef :=
  fromOracle [
    "Overencumbered",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant opponent",
    "When this Aura enters, enchanted opponent creates a Clue token, a Food token, and a Junk token.",
    "At the beginning of combat on enchanted opponent's turn, that player may pay {1} for each artifact they control. If they don't, creatures can't attack this combat."
  ]

def overseerOfVault76 : CardDef :=
  fromOracle [
    "Overseer of Vault 76",
    "{2}{W}",
    "Legendary Creature — Human Advisor",
    "3/3",
    "First Contact — Whenever Overseer of Vault 76 or another creature you control with power 3 or less enters, put a quest counter on Overseer of Vault 76.",
    "At the beginning of combat on your turn, you may remove three quest counters from among permanents you control. When you do, put a +1/+1 counter on each creature you control and they gain vigilance until end of turn."
  ]

def paladinDanseSteelMaverick : CardDef :=
  fromOracle [
    "Paladin Danse, Steel Maverick",
    "{2}{W}",
    "Legendary Artifact Creature — Synth Knight",
    "3/3",
    "Vigilance, lifelink",
    "Exile Paladin Danse: Each creature you control that's an artifact or Human gains indestructible until end of turn."
  ]

def paladinElizabethTaggerdy : CardDef :=
  fromOracle [
    "Paladin Elizabeth Taggerdy",
    "{1}{R}{W}",
    "Legendary Creature — Human Knight",
    "3/2",
    "Battalion — Whenever Paladin Elizabeth Taggerdy and at least two other creatures attack, draw a card, then you may put a creature card with mana value X or less from your hand onto the battlefield tapped and attacking, where X is Paladin Elizabeth Taggerdy's power."
  ]

def perceptionBobblehead : CardDef :=
  fromOracle [
    "Perception Bobblehead",
    "{3}",
    "Artifact — Bobblehead",
    "{T}: Add one mana of any color.",
    "{3}, {T}: Look at the top X cards of your library, where X is the number of Bobbleheads you control. You may cast a spell with mana value 3 or less from among them without paying its mana cost. Put the rest on the bottom of your library in a random order."
  ]

def pipBoy3000 : CardDef :=
  fromOracle [
    "Pip-Boy 3000",
    "{1}",
    "Artifact — Equipment",
    "Whenever equipped creature attacks, choose one —",
    "• Sort Inventory — Draw a card, then discard a card.",
    "• Pick a Perk — Put a +1/+1 counter on that creature.",
    "• Check Map — Untap up to two target lands.",
    "Equip {2}"
  ]

def piperWrightPublickReporter : CardDef :=
  fromOracle [
    "Piper Wright, Publick Reporter",
    "{1}{U}",
    "Legendary Creature — Human Detective",
    "1/2",
    "Whenever Piper Wright deals combat damage to a player, investigate that many times. (To investigate, create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Whenever you sacrifice a Clue, put a +1/+1 counter on target creature you control."
  ]

def plasmaCaster : CardDef :=
  fromOracle [
    "Plasma Caster",
    "{1}{R}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Whenever equipped creature attacks, you get {E}{E} (two energy counters).",
    "Pay {E}{E}: Choose target creature that's blocking equipped creature. Flip a coin. If you win the flip, exile the chosen creature. Otherwise, this Equipment deals 1 damage to it.",
    "Equip {2}"
  ]

def powderGanger : CardDef :=
  fromOracle [
    "Powder Ganger",
    "{2}{R}",
    "Creature — Human Rogue",
    "2/2",
    "Squad {2} (As an additional cost to cast this spell, you may pay {2} any number of times. When this creature enters, create that many tokens that are copies of it.)",
    "When this creature enters, destroy up to one target artifact."
  ]

def powerFist : CardDef :=
  fromOracle [
    "Power Fist",
    "{1}{G}",
    "Artifact — Equipment",
    "Equipped creature has trample and \"Whenever this creature deals combat damage to a player, put that many +1/+1 counters on it.\"",
    "Equip {2}"
  ]

def preWarFormalwear : CardDef :=
  fromOracle [
    "Pre-War Formalwear",
    "{2}{W}",
    "Artifact — Equipment",
    "When this Equipment enters, return target creature card with mana value 3 or less from your graveyard to the battlefield and attach this Equipment to it.",
    "Equipped creature gets +2/+2 and has vigilance.",
    "Equip {3}"
  ]

def prestonGarveyMinuteman : CardDef :=
  fromOracle [
    "Preston Garvey, Minuteman",
    "{2}{R}{G}{W}",
    "Legendary Creature — Human Soldier",
    "4/4",
    "At the beginning of combat on your turn, create a green Aura enchantment token named Settlement attached to up to one target land you control. It has enchant land and \"Enchanted land has '{T}: Add one mana of any color.'\"",
    "Whenever Preston Garvey attacks, untap each enchanted permanent you control."
  ]

def radstorm : CardDef :=
  fromOracle [
    "Radstorm",
    "{3}{U}",
    "Instant",
    "Storm (When you cast this spell, copy it for each spell cast before it this turn.)",
    "Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def rampagingYaoGuai : CardDef :=
  fromOracle [
    "Rampaging Yao Guai",
    "{X}{G}{G}{G}",
    "Creature — Bear Mutant",
    "2/2",
    "Vigilance, trample",
    "This creature enters with X +1/+1 counters on it.",
    "When this creature enters, destroy any number of target artifacts and/or enchantments with total mana value X or less."
  ]

def raulTroubleShooter : CardDef :=
  fromOracle [
    "Raul, Trouble Shooter",
    "{1}{U}{B}",
    "Legendary Creature — Zombie Mutant Rogue",
    "1/4",
    "Once during each of your turns, you may cast a spell from among cards in your graveyard that were milled this turn.",
    "{T}: Each player mills a card. (They each put the top card of their library into their graveyard.)"
  ]

def ravagesOfWar : CardDef :=
  fromOracle [
    "Ravages of War",
    "{3}{W}",
    "Sorcery",
    "Destroy all lands."
  ]

def reconCraftTheta : CardDef :=
  fromOracle [
    "Recon Craft Theta",
    "{4}",
    "Artifact — Vehicle",
    "4/4",
    "Flying",
    "When this Vehicle enters, create a 0/0 blue Alien creature token. Put a +1/+1 counter on it.",
    "Whenever this Vehicle attacks, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)",
    "Crew 2"
  ]

def redDeathShipwrecker : CardDef :=
  fromOracle [
    "Red Death, Shipwrecker",
    "{U}{R}",
    "Legendary Creature — Crab Mutant",
    "1/3",
    "Alluring Eyes — {T}: Goad target creature an opponent controls. That player draws a card. You add {R}. (Until your next turn, that creature attacks each combat if able and attacks a player other than you if able.)"
  ]

def rexCyberHound : CardDef :=
  fromOracle [
    "Rex, Cyber-Hound",
    "{1}{W}{U}",
    "Legendary Artifact Creature — Robot Dog",
    "2/2",
    "Whenever Rex deals combat damage to a player, they mill two cards and you get {E}{E} (two energy counters).",
    "Pay {E}{E}: Choose target creature card in a graveyard. Exile it with a brain counter on it. Activate only as a sorcery.",
    "Rex has all activated abilities of all cards in exile with brain counters on them."
  ]

def roadsideReliquary : CardDef :=
  fromOracle [
    "Roadside Reliquary",
    "Land",
    "{T}: Add {C}.",
    "{2}, {T}, Sacrifice this land: Draw a card if you control an artifact. Draw a card if you control an enchantment."
  ]

def robobrainWarMind : CardDef :=
  fromOracle [
    "Robobrain War Mind",
    "{3}{U}",
    "Artifact Creature — Robot",
    "*/5",
    "Robobrain War Mind's power is equal to the number of cards in your hand.",
    "When this creature enters, you get an amount of {E} (energy counters) equal to the number of artifact creatures you control.",
    "Whenever this creature attacks, you may pay {E}{E}{E}. If you do, draw a card."
  ]

def roseCutthroatRaider : CardDef :=
  fromOracle [
    "Rose, Cutthroat Raider",
    "{2}{R}{R}",
    "Legendary Artifact Creature — Robot",
    "3/2",
    "First strike",
    "Raid — At end of combat on your turn, if you attacked this turn, create a Junk token for each opponent you attacked. (It's an artifact with \"{T}, Sacrifice this token: Exile the top card of your library. You may play that card this turn. Activate only as a sorcery.\")",
    "Whenever you sacrifice a Junk, add {R}."
  ]

def ruthlessRadrat : CardDef :=
  fromOracle [
    "Ruthless Radrat",
    "{1}{B}{B}",
    "Creature — Rat Mutant",
    "2/2",
    "Squad—Exile four cards from your graveyard. (As an additional cost to cast this spell, you may pay its squad cost any number of times. When this creature enters, create that many tokens that are copies of it.)",
    "Menace (This creature can't be blocked except by two or more creatures.)"
  ]

def screechingScorchbeast : CardDef :=
  fromOracle [
    "Screeching Scorchbeast",
    "{4}{B}{B}",
    "Creature — Bat Mutant",
    "5/5",
    "Flying, menace",
    "Whenever this creature attacks, each player gets two rad counters.",
    "Whenever one or more nonland cards are milled, you may create that many 2/2 black Zombie Mutant creature tokens. Do this only once each turn."
  ]

def securitronSquadron : CardDef :=
  fromOracle [
    "Securitron Squadron",
    "{1}{W}",
    "Artifact Creature — Robot",
    "2/2",
    "Squad {3} (As an additional cost to cast this spell, you may pay {3} any number of times. When this creature enters, create that many tokens that are copies of it.)",
    "Vigilance",
    "Whenever a creature token you control enters, put a +1/+1 counter on it."
  ]

def sentinelSarahLyons : CardDef :=
  fromOracle [
    "Sentinel Sarah Lyons",
    "{3}{R}{W}",
    "Legendary Creature — Human Knight",
    "4/4",
    "Haste",
    "As long as an artifact entered the battlefield under your control this turn, creatures you control get +2/+2.",
    "Battalion — Whenever Sentinel Sarah Lyons and at least two other creatures attack, Sentinel Sarah Lyons deals damage equal to the number of artifacts you control to target player."
  ]

def sentryBot : CardDef :=
  fromOracle [
    "Sentry Bot",
    "{4}{W}",
    "Artifact Creature — Robot",
    "2/5",
    "Flash",
    "This spell costs {1} less to cast for each creature attacking you.",
    "When this creature enters, you get {E} for each creature attacking you.",
    "At the beginning of combat on your turn, you may pay {E}{E}{E}. If you do, put a +1/+1 counter on each creature you control."
  ]

def shaunFatherOfSynths : CardDef :=
  fromOracle [
    "Shaun, Father of Synths",
    "{3}{U}{R}",
    "Legendary Creature — Human Scientist",
    "3/4",
    "Whenever you attack, you may create a tapped and attacking token that's a copy of target attacking legendary creature you control other than Shaun, except it's not legendary and it's a Synth artifact creature in addition to its other types.",
    "When Shaun leaves the battlefield, exile all Synth tokens you control."
  ]

def sierraNukasBiggestFan : CardDef :=
  fromOracle [
    "Sierra, Nuka's Biggest Fan",
    "{3}{W}",
    "Legendary Creature — Human Citizen",
    "3/4",
    "The Nuka-Cola Challenge — Whenever one or more creatures you control deal combat damage to a player, put a quest counter on Sierra and create a Food token.",
    "Whenever you sacrifice a Food, target creature you control gets +X/+X until end of turn, where X is the number of quest counters on Sierra."
  ]

def silverShroudCostume : CardDef :=
  fromOracle [
    "Silver Shroud Costume",
    "{2}",
    "Artifact — Equipment",
    "Flash",
    "When this Equipment enters, attach it to target creature you control. That creature gains shroud until end of turn. (It can't be the target of spells or abilities.)",
    "Equipped creature can't be blocked.",
    "Equip {3}"
  ]

def singleCombat : CardDef :=
  fromOracle [
    "Single Combat",
    "{3}{W}{W}",
    "Sorcery",
    "Each player chooses a creature or planeswalker they control, then sacrifices the rest. Players can't cast creature or planeswalker spells until the end of your next turn."
  ]

def stickyFingers : CardDef :=
  fromOracle [
    "Sticky Fingers",
    "{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has menace and \"Whenever this creature deals combat damage to a player, create a Treasure token.\" (It can't be blocked except by two or more creatures. The token is an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "When enchanted creature dies, draw a card."
  ]

def stolenStrategy : CardDef :=
  fromOracle [
    "Stolen Strategy",
    "{4}{R}",
    "Enchantment",
    "At the beginning of your upkeep, exile the top card of each opponent's library. Until end of turn, you may cast spells from among those exiled cards, and you may spend mana as though it were mana of any color to cast those spells."
  ]

def strengthBobblehead : CardDef :=
  fromOracle [
    "Strength Bobblehead",
    "{3}",
    "Artifact — Bobblehead",
    "{T}: Add one mana of any color.",
    "{3}, {T}: Put X +1/+1 counters on target creature, where X is the number of Bobbleheads you control. Activate only as a sorcery."
  ]

def strongBack : CardDef :=
  fromOracle [
    "Strong Back",
    "{2}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Equip abilities you activate that target enchanted creature cost {3} less to activate.",
    "Aura spells you cast that target enchanted creature cost {3} less to cast.",
    "Enchanted creature gets +2/+2 for each Aura and Equipment attached to it."
  ]

def strongTheBrutishThespian : CardDef :=
  fromOracle [
    "Strong, the Brutish Thespian",
    "{4}{G}{G}",
    "Legendary Creature — Mutant Berserker",
    "7/7",
    "Ward {2}",
    "Enrage — Whenever Strong is dealt damage, you get three rad counters and put three +1/+1 counters on Strong.",
    "You gain life rather than lose life from radiation."
  ]

def struggleForProjectPurity : CardDef :=
  fromOracle [
    "Struggle for Project Purity",
    "{3}{U}",
    "Enchantment",
    "As this enchantment enters, choose Brotherhood or Enclave.",
    "• Brotherhood — At the beginning of your upkeep, each opponent draws a card. You draw a card for each card drawn this way.",
    "• Enclave — Whenever a player attacks you with one or more creatures, that player gets twice that many rad counters."
  ]

def superMutantScavenger : CardDef :=
  fromOracle [
    "Super Mutant Scavenger",
    "{4}{G}",
    "Creature — Mutant Warrior",
    "5/5",
    "Trample",
    "When this creature enters or dies, return up to one target Aura or Equipment card from your graveyard to your hand."
  ]

def survivorsMedKit : CardDef :=
  fromOracle [
    "Survivor's Med Kit",
    "{1}",
    "Artifact",
    "{1}, {T}: Choose one that hasn't been chosen —",
    "• Stimpak — Draw a card.",
    "• Fancy Lads Snack Cakes — Create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "• RadAway — Target player loses all rad counters. Sacrifice this artifact."
  ]

def synthEradicator : CardDef :=
  fromOracle [
    "Synth Eradicator",
    "{2}{R}",
    "Artifact Creature — Synth Soldier",
    "3/3",
    "Haste",
    "Whenever this creature attacks, exile the top card of your library. You may get {E}{E} (two energy counters). If you don't, you may play that card this turn.",
    "{T}, Pay {E}{E}{E}: This creature deals 3 damage to any target."
  ]

def synthInfiltrator : CardDef :=
  fromOracle [
    "Synth Infiltrator",
    "{3}{U}{U}",
    "Artifact Creature — Synth",
    "0/0",
    "Improvise (Your artifacts can help cast this spell. Each artifact you tap after you're done activating mana abilities pays for {1}.)",
    "You may have this creature enter as a copy of any creature on the battlefield, except it's a Synth artifact creature in addition to its other types."
  ]

def t45PowerArmor : CardDef :=
  fromOracle [
    "T-45 Power Armor",
    "{2}",
    "Artifact — Equipment",
    "When this Equipment enters, you get {E}{E} (two energy counters).",
    "Equipped creature gets +3/+3 and doesn't untap during its controller's untap step.",
    "At the beginning of your upkeep, you may pay {E}. If you do, untap equipped creature, then put your choice of a menace, trample, or lifelink counter on it.",
    "Equip {3}"
  ]

def tatoFarmer : CardDef :=
  fromOracle [
    "Tato Farmer",
    "{2}{G}",
    "Creature — Zombie Mutant Peasant",
    "1/4",
    "Landfall — Whenever a land you control enters, you may get two rad counters.",
    "{T}: Put target land card in a graveyard that was milled this turn onto the battlefield tapped under your control."
  ]

def theMasterTranscendent : CardDef :=
  fromOracle [
    "The Master, Transcendent",
    "{1}{B}{G}{U}",
    "Legendary Artifact Creature — Mutant",
    "2/4",
    "When The Master enters, target player gets two rad counters.",
    "{T}: Put target creature card in a graveyard that was milled this turn onto the battlefield under your control. It's a green Mutant with base power and toughness 3/3. (It loses its other colors and creature types.)"
  ]

def theMotherlodeExcavator : CardDef :=
  fromOracle [
    "The Motherlode, Excavator",
    "{3}{R}{R}",
    "Legendary Artifact Creature — Robot",
    "5/5",
    "When The Motherlode enters, choose target opponent. You get an amount of {E} (energy counters) equal to the number of nonbasic lands that player controls.",
    "Whenever The Motherlode attacks, you may pay {E}{E}{E}{E}. When you do, destroy target nonbasic land defending player controls, and creatures that player controls without flying can't block this turn."
  ]

def theNiptonLottery : CardDef :=
  fromOracle [
    "The Nipton Lottery",
    "{2}{B}{R}",
    "Sorcery",
    "Choose a creature at random. You gain control of that creature until end of turn. Untap it. It gains haste until end of turn. Then destroy all other creatures."
  ]

def thePrydwenSteelFlagship : CardDef :=
  fromOracle [
    "The Prydwen, Steel Flagship",
    "{4}{W}{W}",
    "Legendary Artifact — Vehicle",
    "6/6",
    "Flying",
    "Whenever another nontoken artifact you control enters, create a 2/2 white Human Knight creature token with \"This token gets +2/+2 as long as an artifact entered the battlefield under your control this turn.\"",
    "Crew 2"
  ]

def theWiseMothman : CardDef :=
  fromOracle [
    "The Wise Mothman",
    "{1}{B}{G}{U}",
    "Legendary Creature — Insect Mutant",
    "3/3",
    "Flying",
    "Whenever The Wise Mothman enters or attacks, each player gets a rad counter.",
    "Whenever one or more nonland cards are milled, put a +1/+1 counter on each of up to X target creatures, where X is the number of nonland cards milled this way."
  ]

def threeDogGalaxyNewsDj : CardDef :=
  fromOracle [
    "Three Dog, Galaxy News DJ",
    "{1}{R}{W}",
    "Legendary Creature — Human Bard",
    "1/5",
    "Whenever you attack, you may pay {2} and sacrifice an Aura attached to Three Dog. When you sacrifice an Aura this way, for each other attacking creature you control, create a token that's a copy of that Aura attached to that creature."
  ]

def thrillKillDisciple : CardDef :=
  fromOracle [
    "Thrill-Kill Disciple",
    "{2}{R}",
    "Creature — Human Mercenary",
    "3/2",
    "Squad—{1}, Discard a card. (As an additional cost to cast this spell, you may pay its squad cost any number of times. When this creature enters, create that many tokens that are copies of it.)",
    "When this creature dies, create a Junk token."
  ]

def vats : CardDef :=
  fromOracle [
    "V.A.T.S.",
    "{2}{B}{B}",
    "Instant",
    "Split second (As long as this spell is on the stack, players can't cast spells or activate abilities that aren't mana abilities.)",
    "Choose any number of target creatures with equal toughness. Destroy the chosen creatures."
  ]

def vault101BirthdayParty : CardDef :=
  fromOracle [
    "Vault 101: Birthday Party",
    "{3}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Create a 1/1 white Human Soldier creature token and a Food token. (A Food token is an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "II, III — You may put an Aura or Equipment card from your hand or graveyard onto the battlefield. If an Equipment is put onto the battlefield this way, you may attach it to a creature you control."
  ]

def vault112SadisticSimulation : CardDef :=
  fromOracle [
    "Vault 112: Sadistic Simulation",
    "{2}{U}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II — Tap up to one target creature and put a stun counter on it. You get {E}{E} (two energy counters).",
    "III — Pay any amount of {E}. If you paid one or more {E} this way, shuffle your library, then exile that many cards from the top. You may play one of those cards without paying its mana cost."
  ]

def vault11VotersDilemma : CardDef :=
  fromOracle [
    "Vault 11: Voter's Dilemma",
    "{2}{W}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — For each opponent, you create a 1/1 white Human Soldier creature token.",
    "II, III — Each player secretly votes for up to one creature, then those votes are revealed. If no creature got votes, each player draws a card. Otherwise, destroy each creature with the most votes or tied for most votes."
  ]

def vault12TheNecropolis : CardDef :=
  fromOracle [
    "Vault 12: The Necropolis",
    "{4}{B}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Each player gets three rad counters.",
    "II — Create X 2/2 black Zombie Mutant creature tokens, where X is the total number of rad counters among players.",
    "III — Put two +1/+1 counters on each creature you control that's a Zombie or Mutant."
  ]

def vault13DwellersJourney : CardDef :=
  fromOracle [
    "Vault 13: Dweller's Journey",
    "{3}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — For each player, exile up to one other target enchantment or creature that player controls until this Saga leaves the battlefield.",
    "II — You gain 2 life and scry 2.",
    "III — Return two cards exiled with this Saga to the battlefield under their owners' control and put the rest on the bottom of their owners' libraries."
  ]

def vault21HouseGambit : CardDef :=
  fromOracle [
    "Vault 21: House Gambit",
    "{1}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II — Discard a card, then draw a card.",
    "III — Reveal up to five nonland cards from your hand. For each of those cards that has the same mana value as another card revealed this way, create a Treasure token."
  ]

def vault75MiddleSchool : CardDef :=
  fromOracle [
    "Vault 75: Middle School",
    "{2}{W}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Exile all creatures with power 4 or greater.",
    "II, III — Put a +1/+1 counter on each creature you control."
  ]

def vault87ForcedEvolution : CardDef :=
  fromOracle [
    "Vault 87: Forced Evolution",
    "{3}{G}{U}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Gain control of target non-Mutant creature for as long as you control this Saga.",
    "II — Put a +1/+1 counter on target creature you control. It becomes a Mutant in addition to its other types.",
    "III — Draw cards equal to the greatest power among Mutants you control."
  ]

def veronicaDissidentScribe : CardDef :=
  fromOracle [
    "Veronica, Dissident Scribe",
    "{2}{R}",
    "Legendary Creature — Human Artificer Rogue",
    "3/3",
    "Menace",
    "Whenever Veronica attacks, you may discard a card. If you do, draw a card.",
    "Whenever you discard one or more nonland cards for the first time each turn, create a Junk token. (It's an artifact with \"{T}, Sacrifice this token: Exile the top card of your library. You may play that card this turn. Activate only as a sorcery.\")"
  ]

def vexingRadgull : CardDef :=
  fromOracle [
    "Vexing Radgull",
    "{1}{U}",
    "Creature — Bird Mutant",
    "1/2",
    "Flying",
    "Whenever this creature deals combat damage to a player, that player gets two rad counters if they don't have any rad counters. Otherwise, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def wastelandRaider : CardDef :=
  fromOracle [
    "Wasteland Raider",
    "{2}{B}{B}",
    "Creature — Human Mercenary",
    "4/3",
    "Squad {2} (As an additional cost to cast this spell, you may pay {2} any number of times. When this creature enters, create that many tokens that are copies of it.)",
    "When this creature enters, each player sacrifices a creature of their choice."
  ]

def watchfulRadstag : CardDef :=
  fromOracle [
    "Watchful Radstag",
    "{2}{G}",
    "Creature — Elk Mutant",
    "2/2",
    "Evolve (Whenever a creature you control enters, if that creature has greater power or toughness than this creature, put a +1/+1 counter on this creature.)",
    "Whenever this creature evolves, create a token that's a copy of it."
  ]

def wearTear : CardDef :=
  fromOracle [
    "Wear",
    "{1}{R}",
    "Instant",
    "Destroy target artifact.",
    "Fuse (You may cast one or both halves of this card from your hand.)",
    "//SPLIT//",
    "Tear",
    "{W}",
    "Instant",
    "Destroy target enchantment.",
    "Fuse (You may cast one or both halves of this card from your hand.)"
  ]

def wellRested : CardDef :=
  fromOracle [
    "Well Rested",
    "{1}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has \"Whenever this creature becomes untapped, put two +1/+1 counters on it, then you gain 2 life and draw a card. This ability triggers only once each turn.\""
  ]

def whiteGloveGourmand : CardDef :=
  fromOracle [
    "White Glove Gourmand",
    "{2}{W}{B}",
    "Creature — Human Noble",
    "2/2",
    "When this creature enters, create two 1/1 white Human Soldier creature tokens.",
    "At the beginning of your end step, if another Human died under your control this turn, create a Food token."
  ]

def wildWasteland : CardDef :=
  fromOracle [
    "Wild Wasteland",
    "{2}{R}",
    "Enchantment",
    "Skip your draw step.",
    "At the beginning of your upkeep, exile the top two cards of your library. You may play those cards this turn."
  ]

def windingConstrictor : CardDef :=
  fromOracle [
    "Winding Constrictor",
    "{B}{G}",
    "Creature — Snake",
    "2/3",
    "If one or more counters would be put on an artifact or creature you control, that many plus one of each of those kinds of counters are put on that permanent instead.",
    "If you would get one or more counters, you get that many plus one of each of those kinds of counters instead."
  ]

def yesManPersonalSecuritron : CardDef :=
  fromOracle [
    "Yes Man, Personal Securitron",
    "{2}{W}",
    "Legendary Artifact Creature — Robot",
    "2/2",
    "{T}: Target opponent gains control of Yes Man. When they do, you draw two cards and put a quest counter on Yes Man. Activate only during your turn.",
    "Wild Card — When Yes Man leaves the battlefield, its owner creates a tapped 1/1 white Soldier creature token for each quest counter on it."
  ]

def youngDeathclaws : CardDef :=
  fromOracle [
    "Young Deathclaws",
    "{2}{B}{G}",
    "Creature — Lizard Mutant",
    "4/2",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Each creature card in your graveyard has scavenge. The scavenge cost is equal to its mana cost. (Exile a creature card from your graveyard and pay its mana cost: Put a number of +1/+1 counters equal to that card's power on target creature. Scavenge only as a sorcery.)"
  ]

def falloutCards : Array CardDef := #[
  abundantGrowth, acquiredMutation, agentFrankHorrigan, agilityBobblehead,
  allThatGlitters, almostPerfect, alphaDeathclaw, anguishedUnmaking,
  animalFriend, aradeshTheFounder, arcadeGannon, arcaneSignet,
  armoryPaladin, ashBarrens, assaultronDominator, assembleTheLegion,
  atomize, austereCommand, automatedAssemblyLine, ayulaQueenAmongBears,
  basiliskCollar, bastionOfRemembrance, battleOfHooverDam, behemothOfVault0,
  behemothSledge, bighornerRancher, biomassMutation, blackMarket,
  blasphemousAct, bloatflySwarm, bloodforgedBattleAxe, boomerScrapper,
  bottleCapBlast, branchingEvolution, brassKnuckles, breakDown,
  brotherhoodOutcast, brotherhoodScribe, brotherhoodVertibird, buriedRuin,
  butchDeLoriaTunnelSnake, camp, caesarLegionsEmperor, caitCageBrawler,
  canopyVista, canyonSlough, captainOfTheWatch, cassHandOfVengeance,
  casualtiesOfWar, cathedralAcolyte, championsHelm, chaosWarp,
  charismaBobblehead, cinderGlade, clifftopRetreat, codsworthHandyHelper,
  colonelAutumn, commandTower, commanderSofiaDaguerre, contagionClasp,
  contaminatedDrink, corpsejackMenace, craigBooneNovacGuard, crimsonCaravaneer,
  crucibleOfWorlds, crushContraband, cultivate, curieEmergentIntelligence,
  darkwaterCatacombs, deadlyDispute, desdemonaFreedomsEdge, desolateMire,
  diamondCity, dispatch, dogmeatEverLoyal, drMadisonLi,
  dragonskullSummit, drownedCatacomb, duchessWaywardTavernkeep, edELonesomeEyebot,
  elderArthurMaxson, elderOwynLyons, electrosiphon, enduranceBobblehead,
  entrapmentManeuver, everflowingChalice, evolvingWilds, exoticOrchard,
  expertLevelSafe, explorersScope, farewell, farseek,
  feralGhoul, ferrousLake, fertileGround, ferventCharge,
  fetidPools, findFinality, fireshrieker, forest,
  frayingSanity, garyClone, gemrazer, generalsEnforcer,
  glacialFortress, glimmerOfGenius, glowingOne, graveTitan,
  grimReapersSprint, guardianProject, gunnerConscript, hancockGhoulishMayor,
  hardenedScales, harmonize, haroldAndBobFirstNumens, heliosOne,
  heroicIntervention, heroicReinforcements, hinterlandHarbor, hornetQueen,
  hourOfReckoning, hullbreakerHorror, ianTheReckless, idolized,
  impassionedOrator, inexorableTide, infestingRadroach, inspiringCall,
  intangibleVirtue, intelligenceBobblehead, inventoryManagement, irrigatedFarmland,
  island, isolatedChapel, jamesWanderingDad, jasonBrightGlowingProphet,
  jungleShrine, junkJet, junktown, keeperOfTheAccord,
  kelloggDangerousMind, legateLaniusCaesarsAce, lethalScheme, libertyPrimeRecharged,
  lightningGreaves, lilyBowenRagingGrandma, lordOfTheUndead, loyalApprentice,
  luckBobblehead, lumberingMegasloth, maccreadyLamplightMayor, mantleOfTheAncients,
  marcusMutantMayor, mariposaMilitaryBase, marshalsAnthem, martialCoup,
  masterworkOfIngenuity, mechanizedProduction, megatonsFate, memorialToGlory,
  mindStone, mirelurkQueen, misterGutsy, moiraBrownGuideAuthor,
  morbidOpportunist, mortuaryMire, mossfireValley, mountain,
  mrHousePresidentAndCeo, mutationalAdvantage, myriadLandscape, mysteriousStranger,
  mysticForge, mysticMonastery, nerdRage, nestingGrounds,
  nickValentinePrivateEye, nightkinAmbusher, nomadOutpost, nuclearFallout,
  nukaColaVendingMachine, nukaNukeLauncher, oneWithTheMachine, openTheVaults,
  opulentPalace, overencumbered, overflowingBasin, overseerOfVault76,
  paladinDanseSteelMaverick, paladinElizabethTaggerdy, panharmonicon, pathOfAncestry,
  pathToExile, perceptionBobblehead, pipBoy3000, piperWrightPublickReporter,
  pitilessPlunderer, plains, plasmaCaster, powderGanger,
  powerFist, prairieStream, preWarFormalwear, prestonGarveyMinuteman,
  puresteelPaladin, putrefy, radstorm, rampagingYaoGuai,
  rampantGrowth, rancor, raulTroubleShooter, ravagesOfWar,
  razortideBridge, reconCraftTheta, redDeathShipwrecker, rexCyberHound,
  roadsideReliquary, robobrainWarMind, roguesPassage, rootboundCrag,
  roseCutthroatRaider, ruinousUltimatum, rustvaleBridge, ruthlessRadrat,
  scatteredGroves, scavengerGrounds, screechingScorchbeast, secureTheWastes,
  securitronSquadron, sentinelSarahLyons, sentryBot, shadowbloodRidge,
  shaunFatherOfSynths, shelteredThicket, sierraNukasBiggestFan, silverShroudCostume,
  silverbluffBridge, singleCombat, skullclamp, skycloudExpanse,
  smolderingMarsh, solRing, solemnSimulacrum, spireOfIndustry,
  squirrelNest, steelOverseer, stickyFingers, stolenStrategy,
  strengthBobblehead, strongBack, strongTheBrutishThespian, struggleForProjectPurity,
  sulfurFalls, sungrassPrairie, sunkenHollow, sunpetalGrove,
  sunscorchedDivide, superMutantScavenger, survivorsMedKit, swamp,
  swiftfootBoots, swordsToPlowshares, synthEradicator, synthInfiltrator,
  t45PowerArmor, taintedField, taintedIsle, taintedPeak,
  taintedWood, talismanOfConviction, talismanOfCreativity, talismanOfCuriosity,
  talismanOfDominance, talismanOfHierarchy, talismanOfIndulgence, talismanOfProgress,
  talismanOfResilience, tarmogoyf, tatoFarmer, templeOfAbandon,
  templeOfDeceit, templeOfEnlightenment, templeOfEpiphany, templeOfMalady,
  templeOfMalice, templeOfMystery, templeOfPlenty, templeOfSilence,
  templeOfTheFalseGod, templeOfTriumph, terramorphicExpanse, theMasterTranscendent,
  theMotherlodeExcavator, theNiptonLottery, thePrydwenSteelFlagship, theWiseMothman,
  thirstForKnowledge, thoughtVessel, threeDogGalaxyNewsDj, thrillKillDisciple,
  tirelessTracker, treasureVault, unexpectedWindfall, vats,
  valorousStance, vandalblast, vault101BirthdayParty, vault112SadisticSimulation,
  vault11VotersDilemma, vault12TheNecropolis, vault13DwellersJourney, vault21HouseGambit,
  vault75MiddleSchool, vault87ForcedEvolution, veronicaDissidentScribe, vexingRadgull,
  vigor, viridescentBog, wakeThePast, walkingBallista,
  warRoom, wasteland, wastelandRaider, watchfulRadstag,
  wayfarersBauble, wearTear, wellRested, whirlerRogue,
  whiteGloveGourmand, wildGrowth, wildWasteland, windbriskHeights,
  windingConstrictor, woodlandCemetery, yesManPersonalSecuritron, youngDeathclaws
]

end Mtg.Engine.Catalog
