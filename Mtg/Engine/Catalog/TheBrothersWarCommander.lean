import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.CommanderMasters
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.LostCavernsOfIxalanCommander
import Mtg.Engine.Catalog.MarchOfTheMachineCommander
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.RavnicaRemastered
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# The Brothers' War Commander catalog

Oracle characteristics for every unique playable card in *The Brothers' War
Commander* (BRC). Each new card is defined by its official Gatherer Oracle
text, and every rules line is modeled: no card keeps a line as printed text.
Reprints already defined in earlier catalog modules are reused directly.

Source: Gatherer set `BRC` (https://gatherer.wizards.com/sets/BRC; 209 English
entries — including retro-frame and extended-art printings — deduplicating to
176 unique playable Oracle cards: 52 new cards plus 124 reprints). When
Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def alelaArtfulProvocateur : CardDef :=
  fromOracle [
    "Alela, Artful Provocateur",
    "{1}{W}{U}{B}",
    "Legendary Creature — Faerie Warlock",
    "2/3",
    "Flying, deathtouch, lifelink",
    "Other creatures you control with flying get +1/+0.",
    "Whenever you cast an artifact or enchantment spell, create a 1/1 blue Faerie creature token with flying."
  ]

def armixFiligreeThrasher : CardDef :=
  fromOracle [
    "Armix, Filigree Thrasher",
    "{2}{B}",
    "Legendary Artifact Creature — Golem",
    "3/2",
    "Whenever Armix attacks, you may discard a card. When you do, target creature defending player controls gets -X/-X until end of turn, where X is the number of artifacts you control plus the number of artifact cards in your graveyard.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def ashnodTheUncaring : CardDef :=
  fromOracle [
    "Ashnod the Uncaring",
    "{2}{U}{B}{R}",
    "Legendary Creature — Human Artificer",
    "1/4",
    "Deathtouch",
    "Whenever you activate an ability of an artifact or creature that isn't a mana ability, if one or more permanents were sacrificed to activate it, you may copy that ability. You may choose new targets for the copy. (Sacrificing an artifact for mana to activate an ability doesn't count.)"
  ]

def audaciousReshapers : CardDef :=
  fromOracle [
    "Audacious Reshapers",
    "{2}{R}",
    "Creature — Human Artificer",
    "3/3",
    "{T}, Sacrifice an artifact: Reveal cards from the top of your library until you reveal an artifact card. Put that card onto the battlefield and the rest on the bottom of your library in a random order. This creature deals damage to you equal to the number of cards revealed this way."
  ]

def blastFurnaceHellkite : CardDef :=
  fromOracle [
    "Blast-Furnace Hellkite",
    "{7}{R}{R}",
    "Creature — Dragon",
    "5/5",
    "Artifact offering (You may cast this spell as though it had flash by sacrificing an artifact and paying the difference in mana costs between this and the sacrificed artifact. Mana cost includes color.)",
    "Flying, double strike",
    "Creatures attacking your opponents have double strike."
  ]

def chromeCourier : CardDef :=
  fromOracle [
    "Chrome Courier",
    "{1}{W}{U}",
    "Artifact Creature — Thopter",
    "1/1",
    "Flying",
    "When this creature enters, reveal the top two cards of your library. Put one of them into your hand and the other into your graveyard. If you put an artifact card into your hand this way, you gain 3 life."
  ]

def cranialPlating : CardDef :=
  fromOracle [
    "Cranial Plating",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+0 for each artifact you control.",
    "{B}{B}: Attach this Equipment to target creature you control.",
    "Equip {1}"
  ]

def digsiteEngineer : CardDef :=
  fromOracle [
    "Digsite Engineer",
    "{2}{W}",
    "Creature — Dwarf Artificer",
    "3/3",
    "Whenever you cast an artifact spell, you may pay {2}. If you do, create a 0/0 colorless Construct artifact creature token with \"This token gets +1/+1 for each artifact you control.\""
  ]

def discipleOfCaelusNin : CardDef :=
  fromOracle [
    "Disciple of Caelus Nin",
    "{4}{W}",
    "Creature — Human Wizard",
    "3/4",
    "When this creature enters, starting with you, each player chooses up to five permanents they control. All permanents other than this creature that weren't chosen this way phase out.",
    "Permanents can't phase in."
  ]

def drossforgeBridge : CardDef :=
  fromOracle [
    "Drossforge Bridge",
    "Artifact Land",
    "This land enters tapped.",
    "Indestructible",
    "{T}: Add {B} or {R}."
  ]

def etchedChampion : CardDef :=
  fromOracle [
    "Etched Champion",
    "{3}",
    "Artifact Creature — Soldier",
    "2/2",
    "Metalcraft — This creature has protection from each color as long as you control three or more artifacts."
  ]

def executionersCapsule : CardDef :=
  fromOracle [
    "Executioner's Capsule",
    "{B}",
    "Artifact",
    "{1}{B}, {T}, Sacrifice this artifact: Destroy target nonblack creature."
  ]

def faridEnterprisingSalvager : CardDef :=
  fromOracle [
    "Farid, Enterprising Salvager",
    "{2}{R}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "Whenever a nontoken artifact you control is put into a graveyard from the battlefield, create a colorless artifact token named Scrap.",
    "{1}{R}, Sacrifice an artifact: Choose one —",
    "• Put a +1/+1 counter on Farid. It gains menace until end of turn.",
    "• Goad target creature.",
    "• Discard a card, then draw a card."
  ]

def gethLordOfTheVault : CardDef :=
  fromOracle [
    "Geth, Lord of the Vault",
    "{4}{B}{B}",
    "Legendary Creature — Phyrexian Zombie",
    "5/5",
    "Intimidate (This creature can't be blocked except by artifact creatures and/or creatures that share a color with it.)",
    "{X}{B}: Put target artifact or creature card with mana value X from an opponent's graveyard onto the battlefield tapped under your control. Then that player mills X cards."
  ]

def glintRaker : CardDef :=
  fromOracle [
    "Glint Raker",
    "{3}{U}",
    "Creature — Drake",
    "1/3",
    "Flying",
    "This creature gets +X/+0, where X is the greatest mana value among artifacts you control.",
    "Whenever this creature deals combat damage to a player, you may reveal that many cards from the top of your library. Put an artifact card revealed this way into your hand and the rest into your graveyard."
  ]

def heraldOfAnguish : CardDef :=
  fromOracle [
    "Herald of Anguish",
    "{5}{B}{B}",
    "Creature — Demon",
    "5/5",
    "Improvise (Your artifacts can help cast this spell. Each artifact you tap after you're done activating mana abilities pays for {1}.)",
    "Flying",
    "At the beginning of your end step, each opponent discards a card.",
    "{1}{B}, Sacrifice an artifact: Target creature gets -2/-2 until end of turn."
  ]

def hexavus : CardDef :=
  fromOracle [
    "Hexavus",
    "{6}",
    "Artifact Creature — Construct",
    "0/0",
    "Flying",
    "This creature enters with six +1/+1 counters on it.",
    "{1}, Remove a +1/+1 counter from this creature: Put a flying counter on another target creature.",
    "{1}, Remove a counter from another creature you control: Put a +1/+1 counter on this creature."
  ]

def indomitableArchangel : CardDef :=
  fromOracle [
    "Indomitable Archangel",
    "{2}{W}{W}",
    "Creature — Angel",
    "4/4",
    "Flying",
    "Metalcraft — Artifacts you control have shroud as long as you control three or more artifacts. (An artifact with shroud can't be the target of spells or abilities.)"
  ]

def kaylasMusicBox : CardDef :=
  fromOracle [
    "Kayla's Music Box",
    "{2}",
    "Legendary Artifact",
    "{W}, {T}: Look at the top card of your library, then exile it face down. (You may look at it any time.)",
    "{T}: Until end of turn, you may play cards you own exiled with Kayla's Music Box."
  ]

def liquimetalTorque : CardDef :=
  fromOracle [
    "Liquimetal Torque",
    "{2}",
    "Artifact",
    "{T}: Add {C}.",
    "{T}: Target nonland permanent becomes an artifact in addition to its other types until end of turn."
  ]

def lithoformEngine : CardDef :=
  fromOracle [
    "Lithoform Engine",
    "{4}",
    "Legendary Artifact",
    "{2}, {T}: Copy target activated or triggered ability you control. You may choose new targets for the copy.",
    "{3}, {T}: Copy target instant or sorcery spell you control. You may choose new targets for the copy.",
    "{4}, {T}: Copy target permanent spell you control. (The copy becomes a token.)"
  ]

def machineGodsEffigy : CardDef :=
  fromOracle [
    "Machine God's Effigy",
    "{4}",
    "Artifact",
    "You may have this artifact enter as a copy of any creature on the battlefield, except it's an artifact and it has \"{T}: Add {U}.\" (It's not a creature.)",
    "{T}: Add {U}."
  ]

def marchOfProgress : CardDef :=
  fromOracle [
    "March of Progress",
    "{2}{U}",
    "Sorcery",
    "Choose target artifact creature you control. For each creature chosen this way, create a token that's a copy of it.",
    "Overload {6}{U} (You may cast this spell for its overload cost. If you do, change its text by replacing all instances of \"target\" with \"each.\")"
  ]

def marionetteMaster : CardDef :=
  fromOracle [
    "Marionette Master",
    "{4}{B}{B}",
    "Creature — Human Artificer",
    "1/3",
    "Fabricate 3 (When this creature enters, put three +1/+1 counters on it or create three 1/1 colorless Servo artifact creature tokens.)",
    "Whenever an artifact you control is put into a graveyard from the battlefield, target opponent loses life equal to this creature's power."
  ]

def mirrorworks : CardDef :=
  fromOracle [
    "Mirrorworks",
    "{5}",
    "Artifact",
    "Whenever another nontoken artifact you control enters, you may pay {2}. If you do, create a token that's a copy of that artifact."
  ]

def mishraEminentOne : CardDef :=
  fromOracle [
    "Mishra, Eminent One",
    "{2}{U}{B}{R}",
    "Legendary Creature — Human Artificer",
    "5/4",
    "At the beginning of combat on your turn, create a token that's a copy of target noncreature artifact you control, except its name is Mishra's Warform and it's a 4/4 Construct artifact creature in addition to its other types. It gains haste until end of turn. Sacrifice it at the beginning of the next end step."
  ]

def mistvaultBridge : CardDef :=
  fromOracle [
    "Mistvault Bridge",
    "Artifact Land",
    "This land enters tapped.",
    "Indestructible",
    "{T}: Add {U} or {B}."
  ]

def mnemonicSphere : CardDef :=
  fromOracle [
    "Mnemonic Sphere",
    "{1}{U}",
    "Artifact",
    "{1}{U}, Sacrifice this artifact: Draw two cards.",
    "Channel — {U}, Discard this card: Draw a card."
  ]

def muzzioVisionaryArchitect : CardDef :=
  fromOracle [
    "Muzzio, Visionary Architect",
    "{1}{U}{U}",
    "Legendary Creature — Human Artificer",
    "1/3",
    "{3}{U}, {T}: Look at the top X cards of your library, where X is the greatest mana value among artifacts you control. You may put an artifact card from among them onto the battlefield. Put the rest on the bottom of your library in any order."
  ]

def mycosynthWellspring : CardDef :=
  fromOracle [
    "Mycosynth Wellspring",
    "{2}",
    "Artifact",
    "When this artifact enters or is put into a graveyard from the battlefield, you may search your library for a basic land card, reveal it, put it into your hand, then shuffle."
  ]

def nihilSpellbomb : CardDef :=
  fromOracle [
    "Nihil Spellbomb",
    "{1}",
    "Artifact",
    "{T}, Sacrifice this artifact: Exile target player's graveyard.",
    "When this artifact is put into a graveyard from the battlefield, you may pay {B}. If you do, draw a card."
  ]

def oniCultAnvil : CardDef :=
  fromOracle [
    "Oni-Cult Anvil",
    "{B}{R}",
    "Artifact",
    "Whenever one or more artifacts you control leave the battlefield during your turn, create a 1/1 colorless Construct artifact creature token. This ability triggers only once each turn.",
    "{T}, Sacrifice an artifact: This artifact deals 1 damage to each opponent. You gain 1 life."
  ]

def rootpathPurifier : CardDef :=
  fromOracle [
    "Rootpath Purifier",
    "{3}{G}",
    "Creature — Elf Druid",
    "3/4",
    "Lands you control and land cards in your library are basic."
  ]

def sanwellAvengerAce : CardDef :=
  fromOracle [
    "Sanwell, Avenger Ace",
    "{1}{W}",
    "Legendary Creature — Human Pilot",
    "3/1",
    "As long as an artifact creature you control is attacking, prevent all damage that would be dealt to Sanwell.",
    "Whenever Sanwell becomes tapped, exile the top six cards of your library. You may cast a Vehicle or artifact creature spell from among them. Then put the rest on the bottom of your library in a random order."
  ]

def sardianAvenger : CardDef :=
  fromOracle [
    "Sardian Avenger",
    "{1}{R}",
    "Creature — Goblin Warrior",
    "1/1",
    "First strike, trample",
    "Whenever this creature attacks, it gets +X/+0 until end of turn, where X is the number of artifacts your opponents control.",
    "Whenever an artifact an opponent controls is put into a graveyard from the battlefield, this creature deals 1 damage to that player."
  ]

def scavengedBrawler : CardDef :=
  fromOracle [
    "Scavenged Brawler",
    "{6}",
    "Artifact Creature — Construct",
    "4/4",
    "Flying, vigilance, trample, lifelink",
    "{5}, Exile this card from your graveyard: Choose target creature. Put four +1/+1 counters, a flying counter, a vigilance counter, a trample counter, and a lifelink counter on that creature. Activate only as a sorcery."
  ]

def servoSchematic : CardDef :=
  fromOracle [
    "Servo Schematic",
    "{2}",
    "Artifact",
    "When this artifact enters or is put into a graveyard from the battlefield, create a 1/1 colorless Servo artifact creature token."
  ]

def sharuumTheHegemon : CardDef :=
  fromOracle [
    "Sharuum the Hegemon",
    "{3}{W}{U}{B}",
    "Legendary Artifact Creature — Sphinx",
    "5/5",
    "Flying",
    "When Sharuum enters, you may return target artifact card from your graveyard to the battlefield."
  ]

def silasRennSeekerAdept : CardDef :=
  fromOracle [
    "Silas Renn, Seeker Adept",
    "{1}{U}{B}",
    "Legendary Artifact Creature — Human",
    "2/2",
    "Deathtouch",
    "Whenever Silas Renn deals combat damage to a player, choose target artifact card in your graveyard. You may cast that card this turn.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def slobadGoblinTinkerer : CardDef :=
  fromOracle [
    "Slobad, Goblin Tinkerer",
    "{1}{R}",
    "Legendary Creature — Goblin Artificer",
    "1/2",
    "Sacrifice an artifact: Target artifact gains indestructible until end of turn."
  ]

def smeltingVat : CardDef :=
  fromOracle [
    "Smelting Vat",
    "{4}",
    "Artifact",
    "{1}, {T}, Sacrifice another artifact: Reveal the top eight cards of your library. Put up to two noncreature artifact cards with total mana value less than or equal to the sacrificed artifact's mana value from among them onto the battlefield and the rest on the bottom of your library in a random order."
  ]

def staffOfTitania : CardDef :=
  fromOracle [
    "Staff of Titania",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +X/+X, where X is the number of Forests you control.",
    "Whenever equipped creature attacks, create a 1/1 green Forest Dryad land creature token. (It's affected by summoning sickness.)",
    "Equip {3}"
  ]

def tawnosSolemnSurvivor : CardDef :=
  fromOracle [
    "Tawnos, Solemn Survivor",
    "{1}{U}",
    "Legendary Creature — Human Artificer",
    "1/3",
    "{2}, {T}: Create a token that's a copy of up to one target artifact token you control. Mill two cards.",
    "{1}{W}{U}{B}, {T}, Sacrifice two artifact tokens, Exile an artifact or creature card from your graveyard: Create a token that's a copy of the exiled card, except it's an artifact in addition to its other types. Activate only as a sorcery."
  ]

def terisiaresDevastation : CardDef :=
  fromOracle [
    "Terisiare's Devastation",
    "{X}{2}{B}{B}",
    "Sorcery",
    "You lose X life and create X tapped Powerstone tokens. Then all creatures get -1/-1 until end of turn for each artifact you control. (The tokens are artifacts with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

def theArchimandrite : CardDef :=
  fromOracle [
    "The Archimandrite",
    "{2}{U}{R}{W}",
    "Legendary Creature — Human Advisor",
    "0/5",
    "At the beginning of your upkeep, you gain X life, where X is the number of cards in your hand minus 4.",
    "Whenever you gain life, each Advisor, Artificer, and Monk you control gains vigilance and gets +X/+0 until end of turn, where X is the amount of life you gained.",
    "Tap three untapped Advisors, Artificers, and/or Monks you control: Draw a card."
  ]

def theBrothersWar : CardDef :=
  fromOracle [
    "The Brothers' War",
    "{3}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Create two tapped Powerstone tokens.",
    "II — Choose two target players. Until your next turn, each creature they control attacks the other chosen player each combat if able.",
    "III — This Saga deals X damage to any target and X damage to any other target, where X is the number of artifacts you control."
  ]

def thopterShop : CardDef :=
  fromOracle [
    "Thopter Shop",
    "{3}",
    "Artifact",
    "Whenever one or more artifact creatures you control die, draw a card. This ability triggers only once each turn.",
    "{2}{W}, {T}: Create a 1/1 colorless Thopter artifact creature token with flying."
  ]

def urzasWorkshop : CardDef :=
  fromOracle [
    "Urza's Workshop",
    "Land — Urza's",
    "{T}: Add {C}.",
    "Metalcraft — {T}: Add {C} for each Urza's land you control. Activate only if you control three or more artifacts."
  ]

def urzaChiefArtificer : CardDef :=
  fromOracle [
    "Urza, Chief Artificer",
    "{3}{W}{U}{B}",
    "Legendary Creature — Human Artificer",
    "4/5",
    "Affinity for artifact creatures (This spell costs {1} less to cast for each artifact creature you control.)",
    "Artifact creatures you control have menace.",
    "At the beginning of your end step, create a 0/0 colorless Construct artifact creature token with \"This token gets +1/+1 for each artifact you control.\""
  ]

def wireSurgeons : CardDef :=
  fromOracle [
    "Wire Surgeons",
    "{4}{B}{B}",
    "Creature — Human Artificer",
    "6/5",
    "Fear (This creature can't be blocked except by artifact creatures and/or black creatures.)",
    "Each artifact creature card in your graveyard has encore. Its encore cost is equal to its mana cost. (Exile it and pay its mana cost: For each opponent, create a token copy that attacks that opponent this turn if able. They gain haste. Sacrifice them at the beginning of the next end step. Activate only as a sorcery.)"
  ]

def wondrousCrucible : CardDef :=
  fromOracle [
    "Wondrous Crucible",
    "{7}",
    "Artifact",
    "Permanents you control have ward {2}.",
    "At the beginning of your end step, mill two cards, then exile a nonland card at random from your graveyard. Copy it. You may cast the copy without paying its mana cost. (A copy of a permanent spell becomes a token.)"
  ]

def wreckHunter : CardDef :=
  fromOracle [
    "Wreck Hunter",
    "{B}{B}",
    "Creature — Human Artificer",
    "2/2",
    "Flash",
    "When this creature enters, choose target player. You create a tapped Powerstone token for each nonland card in that player's graveyard that was put there from the battlefield this turn. (It's an artifact with \"{T}: Add {C}. This mana can't be spent to cast a nonartifact spell.\")"
  ]

/-- Every unique playable card in *The Brothers' War Commander* (BRC). -/
@[irreducible, noinline] def theBrothersWarCommanderCards : Array CardDef := #[
  abrade, alelaArtfulProvocateur, ancientDen, angelOfTheRuins,
  arcaneSanctum, arcaneSignet, armixFiligreeThrasher, ashBarrens,
  ashnodTheUncaring, audaciousReshapers, austereCommand, azoriusChancery,
  azoriusSignet, balefulStrix, bedevil, bidentOfThassa,
  blasphemousAct, blastFurnaceHellkite, bojukaBog, bronzeGuardian,
  brudicladTelchorEngineer, buriedRuin, chaosWarp, chiefOfTheFoundry,
  chromeCourier, commandTower, commandersSphere, cranialPlating,
  crumblingNecropolis, cursedMirror, darksteelCitadel, darksteelJuggernaut,
  darkwaterCatacombs, despark, digsiteEngineer, dimirAqueduct,
  dimirSignet, discipleOfCaelusNin, dreamstoneHedron, drossforgeBridge,
  emryLurkerOfTheLoch, etchedChampion, etheriumSculptor, etherswornAdjudicator,
  evolvingWilds, executionersCapsule, exoticOrchard, expressiveIteration,
  factOrFiction, fainTheBroker, faithlessLooting, faridEnterprisingSalvager,
  feedTheSwarm, fellwarStone, filigreeAttendant, gethLordOfTheVault,
  glintRaker, goldmireBridge, greatFurnace, hedronArchive,
  hellkiteIgniter, heraldOfAnguish, hexavus, ichorWellspring,
  idolOfOblivion, indomitableArchangel, island, izzetBoilerworks,
  jhoiraWeatherlightCaptain, kaylasMusicBox, liquimetalTorque, lithoformEngine,
  losheelClockworkScholar, machineGodsEffigy, marchOfProgress, marionetteMaster,
  masterTransmuter, masterOfEtherium, metalworkColossus, mindStone,
  mirrorworks, mishraEminentOne, mistvaultBridge, mnemonicSphere,
  mountain, muzzioVisionaryArchitect, mycosynthWellspring, myrBattlesphere,
  myriadLandscape, nihilSpellbomb, noxiousGearhulk, oblivionStone,
  oneWithTheMachine, oniCultAnvil, orzhovBasilica, orzhovSignet,
  padeemConsulOfInnovation, pathOfAncestry, phyrexianRebirth, plains,
  prairieStream, preordain, propheticPrism, rakdosCarnarium,
  rakdosSignet, razortideBridge, relicOfProgenitus, reliquaryTower,
  riverOfTears, rootpathPurifier, saiMasterThopterist, sanwellAvengerAce,
  sardianAvenger, scavengedBrawler, scholarOfNewHorizons, seatOfTheSynod,
  servoSchematic, shadowbloodRidge, shardingSphinx, sharuumTheHegemon,
  shimmerDragon, silasRennSeekerAdept, silverbluffBridge, skullclamp,
  skycloudExpanse, slobadGoblinTinkerer, smeltingVat, smolderingMarsh,
  solRing, solemnSimulacrum, sphinxsRevelation, spineOfIshSah,
  spireOfIndustry, staffOfTitania, steelHellkite, steelOverseer,
  strionicResonator, sunkenHollow, swamp, swiftfootBoots,
  swordsToPlowshares, tawnosSolemnSurvivor, temperedSteel, templeOfDeceit,
  templeOfEnlightenment, templeOfEpiphany, templeOfMalice, templeOfSilence,
  terisiaresDevastation, terramorphicExpanse, tesharAncestorsApostle, theArchimandrite,
  theBrothersWar, thirstForKnowledge, thopterShop, thopterSpyNetwork,
  thoughtMonitor, thoughtVessel, thoughtcast, thranDynamo,
  titaniaNaturesForce, tradingPost, traxosScourgeOfKroog, unbreakableFormation,
  urzasRuinousBlast, urzasWorkshop, urzaChiefArtificer, vaultOfWhispers,
  vedalkenHumiliator, vindicate, wayfarersBauble, whirlerRogue,
  wireSurgeons, wondrousCrucible, workshopElders, wreckHunter
]

end Mtg.Engine.Catalog
