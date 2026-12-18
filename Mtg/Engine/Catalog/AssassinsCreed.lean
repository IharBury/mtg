import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Assassin's Creed catalog

Oracle characteristics for every unique playable card in *Magic: The Gathering—Assassin's Creed*
(ACR). Each new card is defined by its official Gatherer Oracle text, and every
rules line is modeled: no card keeps a line as printed text. Reprints already
defined in earlier catalog modules are reused directly.

Source: Gatherer set `ACR` (https://gatherer.wizards.com/sets/ACR; 302 English
entries deduplicating to 138 unique Oracle cards: 119 new cards plus 19 reprints).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def abstergoEntertainment : CardDef :=
  fromOracle [
    "Abstergo Entertainment",
    "Legendary Land",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color.",
    "{3}, {T}, Exile Abstergo Entertainment: Return up to one target historic card from your graveyard to your hand, then exile all graveyards. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def achillesDavenport : CardDef :=
  fromOracle [
    "Achilles Davenport",
    "{2}{U}{B}",
    "Legendary Creature — Human Assassin",
    "3/3",
    "Freerunning {U}{B} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Other Assassins you control get +1/+1."
  ]

def adrestia : CardDef :=
  fromOracle [
    "Adrestia",
    "{3}",
    "Legendary Artifact — Vehicle",
    "4/3",
    "Islandwalk (This creature can't be blocked as long as defending player controls an Island.)",
    "Whenever Adrestia attacks, if an Assassin crewed it this turn, draw a card. Adrestia becomes an Assassin in addition to its other types until end of turn.",
    "Crew 1"
  ]

def adewaleBreakerOfChains : CardDef :=
  fromOracle [
    "Adéwalé, Breaker of Chains",
    "{1}{U}{B}",
    "Legendary Creature — Human Assassin Pirate",
    "4/1",
    "When Adéwalé enters, reveal the top six cards of your library. Put an Assassin, Pirate, or Vehicle card from among them into your hand and the rest on the bottom of your library in a random order.",
    "Whenever a Vehicle you control deals combat damage to a player, you may return this card from your graveyard to your hand."
  ]

def alexiosDeimosOfKosmos : CardDef :=
  fromOracle [
    "Alexios, Deimos of Kosmos",
    "{3}{R}",
    "Legendary Creature — Human Berserker",
    "4/4",
    "Trample",
    "Alexios attacks each combat if able, can't be sacrificed, and can't attack its owner.",
    "At the beginning of each player's upkeep, that player gains control of Alexios, untaps it, and puts a +1/+1 counter on it. It gains haste until end of turn."
  ]

def altairIbnLaahad : CardDef :=
  fromOracle [
    "Altaïr Ibn-La'Ahad",
    "{R}{W}{B}",
    "Legendary Creature — Human Assassin",
    "3/3",
    "First strike",
    "Whenever Altaïr attacks, exile up to one target Assassin creature card from your graveyard with a memory counter on it. Then for each creature card you own in exile with a memory counter on it, create a tapped and attacking token that's a copy of it. Exile those tokens at end of combat."
  ]

def appleOfEdenIsuRelic : CardDef :=
  fromOracle [
    "Apple of Eden, Isu Relic",
    "{4}",
    "Legendary Artifact",
    "{T}, Pay 4 life, Sacrifice Apple of Eden: Look at target opponent's hand and exile those cards face down. You may play those cards this turn, and mana of any type can be spent to cast them. Until end of turn, whenever you play a land or cast a spell this way, its owner draws a card. At the beginning of the next end step, return the exiled cards to their owner's hand. Activate only as a sorcery."
  ]

def arbaazMir : CardDef :=
  fromOracle [
    "Arbaaz Mir",
    "{R}{W}",
    "Legendary Creature — Human Assassin",
    "2/2",
    "Whenever Arbaaz Mir or another nontoken historic permanent you control enters, Arbaaz Mir deals 1 damage to each opponent and you gain 1 life. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def arnoDorian : CardDef :=
  fromOracle [
    "Arno Dorian",
    "{2}{B}{R}",
    "Legendary Creature — Human Assassin",
    "3/3",
    "Deathtouch",
    "Other Assassins you control get +2/+0.",
    "Disguise {B}{R} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def assassinDen : CardDef :=
  fromOracle [
    "Assassin Den",
    "{3}{U}",
    "Creature — Wall",
    "2/4",
    "Defender (This creature can't attack.)",
    "{3}{U}: Put a +1/+1 counter on target creature you control. It can't be blocked this turn. Activate only as a sorcery."
  ]

def assassinGauntlet : CardDef :=
  fromOracle [
    "Assassin Gauntlet",
    "{2}{U}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to up to one target creature you control. Tap all creatures target opponent controls.",
    "Equipped creature gets +1/+1 and has \"Whenever this creature deals combat damage to a player, draw a card, then discard a card.\"",
    "Equip {2}"
  ]

def assassinInitiate : CardDef :=
  fromOracle [
    "Assassin Initiate",
    "{B}",
    "Creature — Human Assassin",
    "1/1",
    "{1}: This creature gains your choice of flying, deathtouch, or lifelink until end of turn."
  ]

def auditoreAmbush : CardDef :=
  fromOracle [
    "Auditore Ambush",
    "{2}{U}{B}",
    "Sorcery",
    "Choose one or both —",
    "• Return target creature to its owner's hand.",
    "• Target player searches their library and/or graveyard for a card named Ezio, Blade of Vengeance, reveals it, and puts it into their hand. If they search their library this way, they shuffle."
  ]

def avelineDeGrandpre : CardDef :=
  fromOracle [
    "Aveline de Grandpré",
    "{2}{G}{G}",
    "Legendary Creature — Human Assassin",
    "3/3",
    "Deathtouch",
    "Whenever a creature you control with deathtouch deals combat damage to a player, put that many +1/+1 counters on that creature.",
    "Disguise {B}{G} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def ayaOfAlexandria : CardDef :=
  fromOracle [
    "Aya of Alexandria",
    "{2}{R}{W}",
    "Legendary Creature — Human Assassin",
    "4/3",
    "Menace, lifelink",
    "Whenever a historic creature you control deals combat damage to a player, create a 1/1 black Assassin creature token with menace. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def balladOfTheBlackFlag : CardDef :=
  fromOracle [
    "Ballad of the Black Flag",
    "{1}{U}{U}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I, II, III — Mill three cards. You may put a historic card from among them into your hand. (Artifacts, legendaries, and Sagas are historic.)",
    "IV — Historic spells you cast this turn cost {2} less to cast."
  ]

def basimIbnIshaq : CardDef :=
  fromOracle [
    "Basim Ibn Ishaq",
    "{U}{B}",
    "Legendary Creature — Human Assassin",
    "2/2",
    "Whenever you cast a historic spell, draw a card. Basim Ibn Ishaq can't be blocked this turn. This ability triggers only once each turn. (Artifacts, legendaries, and Sagas are historic.)",
    "Whenever Basim Ibn Ishaq deals combat damage to a player, put a +1/+1 counter on it."
  ]

def battlefieldImprovisation : CardDef :=
  fromOracle [
    "Battlefield Improvisation",
    "{1}{W}",
    "Instant",
    "Target creature gets +2/+2 until end of turn. If that creature is attacking, you may attach any number of Equipment you control to it."
  ]

def bayekOfSiwa : CardDef :=
  fromOracle [
    "Bayek of Siwa",
    "{3}{R}{W}",
    "Legendary Creature — Human Assassin",
    "3/4",
    "Double strike",
    "During your turn, other historic creatures you control have double strike.",
    "Disguise {1}{R}{W} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def becomeAnonymous : CardDef :=
  fromOracle [
    "Become Anonymous",
    "{2}{U}{U}",
    "Instant",
    "Exile target nontoken creature you own and the top two cards of your library in a face-down pile, shuffle that pile, then cloak those cards. They enter tapped. (To cloak a card, put it onto the battlefield face down as a 2/2 creature with ward {2}. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def bleedingEffect : CardDef :=
  fromOracle [
    "Bleeding Effect",
    "{2}{W}{B}",
    "Enchantment",
    "At the beginning of combat on your turn, creatures you control gain flying until end of turn if a creature card in your graveyard has flying. The same is true for first strike, double strike, deathtouch, hexproof, indestructible, lifelink, menace, reach, trample, and vigilance."
  ]

def brotherhoodAmbushers : CardDef :=
  fromOracle [
    "Brotherhood Ambushers",
    "{4}{B}",
    "Creature — Human Assassin",
    "6/3",
    "Freerunning {3}{B} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)"
  ]

def brotherhoodHeadquarters : CardDef :=
  fromOracle [
    "Brotherhood Headquarters",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add one mana of any color. Spend this mana only to cast an Assassin spell or a spell that has freerunning, or to activate an ability of an Assassin source."
  ]

def brotherhoodPatriarch : CardDef :=
  fromOracle [
    "Brotherhood Patriarch",
    "{3}{B}",
    "Creature — Human Assassin",
    "4/1",
    "When this creature dies, each opponent loses 2 life and you gain 2 life."
  ]

def brotherhoodRegalia : CardDef :=
  fromOracle [
    "Brotherhood Regalia",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature has ward {2}, is an Assassin in addition to its other types, and can't be blocked.",
    "Equip legendary creature {1}",
    "Equip {3} ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def brotherhoodSpy : CardDef :=
  fromOracle [
    "Brotherhood Spy",
    "{1}{U}",
    "Creature — Human Assassin",
    "1/3",
    "At the beginning of combat on your turn, if you control a legendary Assassin, this creature gets +1/+0 until end of turn and can't be blocked this turn."
  ]

def bureauHeadmaster : CardDef :=
  fromOracle [
    "Bureau Headmaster",
    "{R}{W}",
    "Creature — Human Assassin",
    "2/2",
    "Equipment spells you cast cost {1} less to cast.",
    "Equip abilities you activate cost {1} less to activate."
  ]

def caduceusStaffOfHermes : CardDef :=
  fromOracle [
    "Caduceus, Staff of Hermes",
    "{2}{W}",
    "Legendary Artifact — Equipment",
    "Equipped creature has lifelink.",
    "As long as you have 30 or more life, equipped creature gets +5/+5 and has indestructible and \"Prevent all damage that would be dealt to this creature.\"",
    "Equip {W}{W}"
  ]

def chainAssassination : CardDef :=
  fromOracle [
    "Chain Assassination",
    "{2}{B}{B}",
    "Instant",
    "Freerunning {1}{B} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Destroy target creature. If another creature died this turn, draw a card."
  ]

def cleopatraExiledPharaoh : CardDef :=
  fromOracle [
    "Cleopatra, Exiled Pharaoh",
    "{2}{B}{G}",
    "Legendary Creature — Human Noble",
    "2/4",
    "Allies — At the beginning of your end step, put a +1/+1 counter on each of up to two other target legendary creatures.",
    "Betrayal — Whenever a legendary creature with counters on it dies, draw a card for each counter on it. You lose 2 life."
  ]

def conspiracy : CardDef :=
  fromOracle [
    "Conspiracy",
    "{3}{B}{B}",
    "Enchantment",
    "As this enchantment enters, choose a creature type.",
    "Creatures you control are the chosen type. The same is true for creature spells you control and creature cards you own that aren't on the battlefield."
  ]

def coverOfDarkness : CardDef :=
  fromOracle [
    "Cover of Darkness",
    "{1}{B}",
    "Enchantment",
    "As this enchantment enters, choose a creature type.",
    "Creatures of the chosen type have fear. (They can't be blocked except by artifact creatures and/or black creatures.)"
  ]

def crystalSkullIsuSpyglass : CardDef :=
  fromOracle [
    "Crystal Skull, Isu Spyglass",
    "{2}{U}{U}",
    "Legendary Artifact",
    "You may look at the top card of your library any time.",
    "You may play historic lands and cast historic spells from the top of your library. (Artifacts, legendaries, and Sagas are historic.)",
    "{T}: Add {U}."
  ]

def desmondMiles : CardDef :=
  fromOracle [
    "Desmond Miles",
    "{1}{B}",
    "Legendary Creature — Human Assassin",
    "1/3",
    "Menace",
    "Desmond Miles gets +1/+0 for each other Assassin you control and each Assassin card in your graveyard.",
    "Whenever Desmond Miles deals combat damage to a player, surveil X, where X is the amount of damage it dealt to that player."
  ]

def desynchronization : CardDef :=
  fromOracle [
    "Desynchronization",
    "{2}{U}{U}",
    "Instant",
    "Return each nonland permanent that's not historic to its owner's hand. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def detainedByLegionnaires : CardDef :=
  fromOracle [
    "Detained by Legionnaires",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't attack or block."
  ]

def distractTheGuards : CardDef :=
  fromOracle [
    "Distract the Guards",
    "{1}{W}{W}",
    "Sorcery",
    "Freerunning {1}{W} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Create three 1/1 white Human Rogue creature tokens."
  ]

def eagleVision : CardDef :=
  fromOracle [
    "Eagle Vision",
    "{4}{U}",
    "Sorcery",
    "Freerunning {1}{U} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Draw three cards."
  ]

def edwardKenway : CardDef :=
  fromOracle [
    "Edward Kenway",
    "{2}{U}{B}{R}",
    "Legendary Creature — Human Assassin Pirate",
    "5/5",
    "At the beginning of your end step, create a Treasure token for each tapped Assassin, Pirate, and/or Vehicle you control.",
    "Whenever a Vehicle you control deals combat damage to a player, look at the top card of that player's library, then exile it face down. You may play that card for as long as it remains exiled."
  ]

def eivorBattleReady : CardDef :=
  fromOracle [
    "Eivor, Battle-Ready",
    "{3}{R}{W}",
    "Legendary Creature — Human Assassin Warrior",
    "5/5",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "Haste (This creature can attack as soon as it comes under your control.)",
    "Whenever Eivor attacks, it deals damage equal to the number of Equipment you control to each opponent."
  ]

def eivorWolfKissed : CardDef :=
  fromOracle [
    "Eivor, Wolf-Kissed",
    "{3}{R}{G}{W}",
    "Legendary Creature — Human Assassin Warrior",
    "7/6",
    "Trample, haste",
    "Whenever Eivor deals combat damage to a player, you mill that many cards. You may put a Saga card and/or a land card from among them onto the battlefield."
  ]

def escapeDetection : CardDef :=
  fromOracle [
    "Escape Detection",
    "{1}{U}{U}",
    "Instant",
    "Freerunning—Return a blue creature you control to its owner's hand. (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Return target creature to its owner's hand.",
    "Draw a card."
  ]

def escarpmentFortress : CardDef :=
  fromOracle [
    "Escarpment Fortress",
    "{4}{W}",
    "Creature — Wall",
    "3/5",
    "Defender (This creature can't attack.)",
    "Reach (This creature can block creatures with flying.)",
    "Other creatures you control get +1/+0.",
    "Whenever you attack with two or more creatures, draw a card."
  ]

def evieFrye : CardDef :=
  fromOracle [
    "Evie Frye",
    "{1}{U}",
    "Legendary Creature — Human Assassin",
    "2/1",
    "Partner with Jacob Frye (When this creature enters, target player may put Jacob into their hand from their library, then shuffle.)",
    "{1}, {T}: Draw a card, then discard a card. When you discard a creature card this way, target creature you control can't be blocked this turn."
  ]

def excaliburSwordOfEden : CardDef :=
  fromOracle [
    "Excalibur, Sword of Eden",
    "{12}",
    "Legendary Artifact — Equipment",
    "This spell costs {X} less to cast, where X is the total mana value of historic permanents you control. (Artifacts, legendaries, and Sagas are historic.)",
    "Equipped creature gets +10/+0 and has vigilance.",
    "Equip legendary creature {2}"
  ]

def ezioAuditoreDaFirenze : CardDef :=
  fromOracle [
    "Ezio Auditore da Firenze",
    "{1}{B}",
    "Legendary Creature — Human Assassin",
    "3/2",
    "Menace",
    "Assassin spells you cast have freerunning {B}{B}. (You may cast a spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Whenever Ezio deals combat damage to a player, you may pay {W}{U}{B}{R}{G} if that player has 10 or less life. When you do, that player loses the game."
  ]

def ezioBladeOfVengeance : CardDef :=
  fromOracle [
    "Ezio, Blade of Vengeance",
    "{3}{U}{B}",
    "Legendary Creature — Human Assassin",
    "5/5",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "Whenever an Assassin you control deals combat damage to a player, draw a card."
  ]

def ezioBrashNovice : CardDef :=
  fromOracle [
    "Ezio, Brash Novice",
    "{1}{R/W}",
    "Legendary Creature — Human",
    "1/1",
    "Whenever Ezio attacks, put a +1/+1 counter on it.",
    "As long as Ezio has two or more counters on it, it has first strike and is an Assassin in addition to its other types."
  ]

def fallOfTheFirstCivilization : CardDef :=
  fromOracle [
    "Fall of the First Civilization",
    "{2}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — You and target opponent each draw two cards.",
    "II — Exile target artifact an opponent controls.",
    "III — Each player chooses three nonland permanents they control. Destroy all other nonland permanents."
  ]

def fieryIslet : CardDef :=
  fromOracle [
    "Fiery Islet",
    "Land",
    "{T}, Pay 1 life: Add {U} or {R}.",
    "{1}, {T}, Sacrifice this land: Draw a card."
  ]

def haviTheAllFather : CardDef :=
  fromOracle [
    "Havi, the All-Father",
    "{3}{R}{G}{W}",
    "Legendary Creature — God Warrior",
    "6/6",
    "Havi has indestructible as long as there are four or more historic cards in your graveyard. (Artifacts, legendaries, and Sagas are historic.)",
    "Sage Project — Whenever Havi or another legendary creature you control dies, return target legendary creature card with lesser mana value from your graveyard to the battlefield tapped."
  ]

def haystack : CardDef :=
  fromOracle [
    "Haystack",
    "{1}{W}",
    "Artifact",
    "{2}, {T}: Target creature you control phases out. (Treat it and anything attached to it as though they don't exist until your next turn.)"
  ]

def haythamKenway : CardDef :=
  fromOracle [
    "Haytham Kenway",
    "{2}{W}{U}",
    "Legendary Creature — Human Knight",
    "3/3",
    "Protection from Assassins",
    "Other Knights you control get +2/+2 and have protection from Assassins.",
    "When Haytham Kenway enters, for each opponent, exile up to one target creature that player controls until Haytham Kenway leaves the battlefield."
  ]

def headsplitter : CardDef :=
  fromOracle [
    "Headsplitter",
    "{1}{R}",
    "Artifact — Equipment",
    "When this Equipment enters, create a 1/1 black Assassin creature token with menace, then attach this Equipment to it.",
    "Equipped creature gets +1/+0.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def hemlockVial : CardDef :=
  fromOracle [
    "Hemlock Vial",
    "{1}{B}",
    "Artifact",
    "When this artifact enters, you draw a card and you lose 1 life.",
    "{B}, {T}, Sacrifice this artifact: Each equipped creature and Equipment you control gains deathtouch until end of turn."
  ]

def hiddenBlade : CardDef :=
  fromOracle [
    "Hidden Blade",
    "{2}",
    "Artifact — Equipment",
    "Flash",
    "When this Equipment enters, attach it to target creature you control. If that creature is an Assassin, it gains deathtouch until end of turn.",
    "Equipped creature gets +1/+0 and has first strike.",
    "Equip {2}"
  ]

def hiddenFootblade : CardDef :=
  fromOracle [
    "Hidden Footblade",
    "{R}",
    "Artifact — Equipment",
    "Flash",
    "When this Equipment enters, attach it to target creature you control. That creature gains first strike until end of turn.",
    "Equipped creature gets +1/+0 and has haste.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def hiredBlade : CardDef :=
  fromOracle [
    "Hired Blade",
    "{2}{B}",
    "Creature — Human Assassin",
    "3/2",
    "Flash (You may cast this spell any time you could cast an instant.)"
  ]

def hookblade : CardDef :=
  fromOracle [
    "Hookblade",
    "{1}{W}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature gets +1/+0.",
    "During your turn, equipped creature has flying.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def hookbladeVeteran : CardDef :=
  fromOracle [
    "Hookblade Veteran",
    "{U}",
    "Creature — Human Assassin",
    "1/2",
    "During your turn, this creature has flying. (It can't be blocked except by creatures with flying or reach.)"
  ]

def huntersBow : CardDef :=
  fromOracle [
    "Hunter's Bow",
    "{1}{G}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target creature you control. That creature deals damage equal to its power to up to one target creature you don't control.",
    "Equipped creature has reach and ward {2}.",
    "Equip {1}"
  ]

def jackdaw : CardDef :=
  fromOracle [
    "Jackdaw",
    "{1}{U}{R}",
    "Legendary Artifact — Vehicle",
    "4/4",
    "Whenever Jackdaw deals combat damage to a player, you may discard your hand. If you do, draw a card for each artifact you control.",
    "Crew 3"
  ]

def jacobFrye : CardDef :=
  fromOracle [
    "Jacob Frye",
    "{2}{B}",
    "Legendary Creature — Human Assassin",
    "3/2",
    "Partner with Evie Frye (When this creature enters, target player may put Evie into their hand from their library, then shuffle.)",
    "Whenever one or more Assassins you control deal combat damage to a player, exile up to one target Assassin card or card with freerunning from your graveyard. If you do, copy it. You may cast the copy."
  ]

def kassandraEagleBearer : CardDef :=
  fromOracle [
    "Kassandra, Eagle Bearer",
    "{1}{R}{W}",
    "Legendary Creature — Human Assassin Warrior",
    "2/2",
    "Haste",
    "When Kassandra enters, search your graveyard, hand, and library for a card named The Spear of Leonidas, put it onto the battlefield, then shuffle.",
    "Whenever a creature you control with a legendary Equipment attached to it deals combat damage to a player, draw a card."
  ]

def keenEyedRaven : CardDef :=
  fromOracle [
    "Keen-Eyed Raven",
    "{2}{W}",
    "Creature — Bird",
    "2/2",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "When this creature enters, put a +1/+1 counter on another target creature you control."
  ]

def labyrinthAdversary : CardDef :=
  fromOracle [
    "Labyrinth Adversary",
    "{3}{R}",
    "Creature — Minotaur",
    "4/3",
    "Trample (This creature can deal excess combat damage to the player it's attacking.)",
    "Whenever you attack, you may pay {1}{R}. When you do, target creature can't block this turn."
  ]

def laylaHassan : CardDef :=
  fromOracle [
    "Layla Hassan",
    "{3}{W}",
    "Legendary Creature — Human Assassin",
    "3/4",
    "First strike",
    "When Layla Hassan enters and whenever one or more Assassins you control deal combat damage to a player, return target historic card from your graveyard to your hand."
  ]

def leonardoDaVinci : CardDef :=
  fromOracle [
    "Leonardo da Vinci",
    "{2}{U}",
    "Legendary Creature — Human Artificer",
    "3/3",
    "{3}{U}{U}: Until end of turn, Thopters you control have base power and toughness X/X, where X is the number of cards in your hand.",
    "{2}{U}, {T}: Draw a card, then discard a card. If the discarded card was an artifact card, exile it from your graveyard. If you do, create a token that's a copy of it, except it's a 0/2 Thopter artifact creature with flying in addition to its other types."
  ]

def loyalInventor : CardDef :=
  fromOracle [
    "Loyal Inventor",
    "{2}{U}",
    "Creature — Human Artificer",
    "2/3",
    "Vigilance",
    "When this creature enters, you may search your library for an artifact card, reveal it, then shuffle. Put that card into your hand if you control an Assassin. Otherwise, put that card on top of your library."
  ]

def lydiaFrye : CardDef :=
  fromOracle [
    "Lydia Frye",
    "{2}{U/B}",
    "Legendary Creature — Human Assassin",
    "3/2",
    "Lydia Frye can't be blocked by creatures with power 3 or greater.",
    "At the beginning of your end step, surveil X, where X is the number of tapped Assassins you control. (Look at the top X cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def maryReadAndAnneBonny : CardDef :=
  fromOracle [
    "Mary Read and Anne Bonny",
    "{1}{U}{R}",
    "Legendary Creature — Human Assassin Pirate",
    "3/3",
    "Haste",
    "{T}: Draw a card, then discard a card.",
    "Whenever you discard an Island, Pirate, or Vehicle card, create a tapped Treasure token."
  ]

def mercilessHarlequin : CardDef :=
  fromOracle [
    "Merciless Harlequin",
    "{2}{B}",
    "Creature — Human Assassin",
    "2/1",
    "Freerunning {1}{B} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "When this creature enters, you draw a card and you lose 1 life."
  ]

def misthiossFury : CardDef :=
  fromOracle [
    "Misthios's Fury",
    "{1}{R}",
    "Instant",
    "Misthios's Fury deals 3 damage to target creature. If you control an Equipment, Misthios's Fury also deals 2 damage to that creature's controller."
  ]

def mjolnirStormHammer : CardDef :=
  fromOracle [
    "Mjölnir, Storm Hammer",
    "{4}",
    "Legendary Artifact — Equipment",
    "When Mjölnir enters, attach it to target legendary creature you control.",
    "Whenever equipped creature attacks, tap target creature defending player controls and put a stun counter on it. Then Mjölnir deals damage to each opponent equal to the number of tapped creatures that opponent controls.",
    "Equip {4}"
  ]

def monasteryRaid : CardDef :=
  fromOracle [
    "Monastery Raid",
    "{2}{R}",
    "Sorcery",
    "Freerunning {X}{R} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Exile the top two cards of your library. If this spell's freerunning cost was paid, exile the top X cards of your library instead. You may play the exiled cards until the end of your next turn."
  ]

def nurturingPeatland : CardDef :=
  fromOracle [
    "Nurturing Peatland",
    "Land",
    "{T}, Pay 1 life: Add {B} or {G}.",
    "{1}, {T}, Sacrifice this land: Draw a card."
  ]

def originOfTheHiddenOnes : CardDef :=
  fromOracle [
    "Origin of the Hidden Ones",
    "{3}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — This Saga deals 4 damage to any target.",
    "II — Create two 1/1 black Assassin creature tokens with menace.",
    "III — Whenever an Assassin you control attacks this turn, create a 1/1 black Assassin creature token with menace that's tapped and attacking."
  ]

def overpoweringAttack : CardDef :=
  fromOracle [
    "Overpowering Attack",
    "{3}{R}{R}",
    "Sorcery",
    "Freerunning {2}{R} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Untap all creatures you control that attacked this turn. If it's your main phase, there is an additional combat phase after this phase, followed by an additional main phase."
  ]

def palazzoArchers : CardDef :=
  fromOracle [
    "Palazzo Archers",
    "{2}{G}",
    "Creature — Human Archer",
    "2/3",
    "Reach",
    "Whenever a creature with flying attacks you or a planeswalker you control, this creature deals damage equal to its power to that creature."
  ]

def pettyLarceny : CardDef :=
  fromOracle [
    "Petty Larceny",
    "{3}{B}",
    "Sorcery",
    "Freerunning {1}{B} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Look at the top two cards of target opponent's library and exile those cards face down. You may play those cards for as long as they remain exiled, and mana of any type can be spent to cast them. Create a Treasure token."
  ]

def phantomBlade : CardDef :=
  fromOracle [
    "Phantom Blade",
    "{4}{B}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to up to one target creature you control. Destroy up to one other target creature.",
    "Equipped creature gets +1/+1 and has menace. (It can't be blocked except by two or more creatures.)",
    "Equip {2}"
  ]

def poisonBladeMentor : CardDef :=
  fromOracle [
    "Poison-Blade Mentor",
    "{1}{B}",
    "Creature — Human Assassin",
    "2/1",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "Whenever this creature attacks, another target Assassin you control gains deathtouch until end of turn."
  ]

def ratonhnhaketon : CardDef :=
  fromOracle [
    "Ratonhnhaké:ton",
    "{W}{U}{B}",
    "Legendary Creature — Human Assassin",
    "3/3",
    "As long as Ratonhnhaké:ton hasn't dealt damage yet, it has hexproof and can't be blocked.",
    "Whenever Ratonhnhaké:ton deals combat damage to a player, create a 1/1 black Assassin creature token with menace. When you do, return target Equipment card from your graveyard to the battlefield, then attach it to that token."
  ]

def ravenClanWarAxe : CardDef :=
  fromOracle [
    "Raven Clan War-Axe",
    "{1}{R}{W}",
    "Artifact — Equipment",
    "When this Equipment enters, you may search your library and/or graveyard for a card named Eivor, Battle-Ready, reveal it, and put it into your hand. If you search your library this way, shuffle.",
    "Equipped creature gets +2/+0 and has trample.",
    "Equip {2}"
  ]

def reconnaissance : CardDef :=
  fromOracle [
    "Reconnaissance",
    "{W}",
    "Enchantment",
    "{0}: Remove target attacking creature you control from combat and untap it. (If you activate during end of combat, the creature will untap after it deals combat damage.)"
  ]

def reconstructHistory : CardDef :=
  fromOracle [
    "Reconstruct History",
    "{2}{R}{W}",
    "Sorcery",
    "Return up to one target artifact card, up to one target enchantment card, up to one target instant card, up to one target sorcery card, and up to one target planeswalker card from your graveyard to your hand.",
    "Exile Reconstruct History."
  ]

def restartSequence : CardDef :=
  fromOracle [
    "Restart Sequence",
    "{3}{B}",
    "Sorcery",
    "Freerunning {1}{B} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Return target creature card from your graveyard to the battlefield."
  ]

def rooftopBypass : CardDef :=
  fromOracle [
    "Rooftop Bypass",
    "{1}{U}{B}",
    "Enchantment",
    "Whenever one or more nontoken creatures you control deal combat damage to a player, create a 1/1 black Assassin creature token with menace. (It can't be blocked except by two or more creatures.)"
  ]

def roshanHiddenMagister : CardDef :=
  fromOracle [
    "Roshan, Hidden Magister",
    "{3}{B}",
    "Legendary Creature — Human Assassin",
    "4/4",
    "Other creatures you control are Assassins in addition to their other types. The same is true for creature spells you control and creature cards you own that aren't on the battlefield.",
    "Face-down creatures you control have menace.",
    "Whenever a permanent you control is turned face up, you draw a card and you lose 1 life."
  ]

def royalAssassin : CardDef :=
  fromOracle [
    "Royal Assassin",
    "{1}{B}{B}",
    "Creature — Human Assassin",
    "1/1",
    "{T}: Destroy target tapped creature."
  ]

def senuKeenEyedProtector : CardDef :=
  fromOracle [
    "Senu, Keen-Eyed Protector",
    "{1}{W}",
    "Legendary Creature — Bird Scout",
    "2/1",
    "Flying, vigilance",
    "{T}, Exile Senu: You gain 2 life and scry 2.",
    "When a legendary creature you control attacks and isn't blocked, if this card is exiled, put it onto the battlefield attacking."
  ]

def settlementBlacksmith : CardDef :=
  fromOracle [
    "Settlement Blacksmith",
    "{2}{W}",
    "Creature — Human Artificer",
    "3/3",
    "When this creature enters, if you control an Equipment, draw a card."
  ]

def shaoJun : CardDef :=
  fromOracle [
    "Shao Jun",
    "{1}{U}{R}",
    "Legendary Creature — Human Assassin",
    "3/3",
    "Leap Strike — During your turn, Shao Jun has flying and first strike.",
    "Rope Dart — Tap two untapped artifacts you control: Shao Jun deals 1 damage to each opponent."
  ]

def shaunAndRebeccaAgents : CardDef :=
  fromOracle [
    "Shaun & Rebecca, Agents",
    "{1}{G}{W}{U}",
    "Legendary Creature — Human Assassin Scientist",
    "4/4",
    "Vigilance",
    "When Shaun & Rebecca enters, search your graveyard, hand, and library for a card named The Animus and put it onto the battlefield, then shuffle.",
    "{T}: Add {C}. When you do, mill two cards."
  ]

def shayCormac : CardDef :=
  fromOracle [
    "Shay Cormac",
    "{W}{B}",
    "Legendary Creature — Human Knight Rogue",
    "1/1",
    "{1}: Permanents your opponents control lose hexproof, indestructible, protection, shroud, and ward until end of turn.",
    "Whenever a creature an opponent controls becomes the target of a spell or ability you control, put a bounty counter on that creature.",
    "Whenever a creature with a bounty counter on it dies, put two +1/+1 counters on Shay Cormac."
  ]

def sigurdJarlOfRavensthorpe : CardDef :=
  fromOracle [
    "Sigurd, Jarl of Ravensthorpe",
    "{R}{G}{W}",
    "Legendary Creature — Human Warrior",
    "3/3",
    "Vigilance, trample, lifelink",
    "Boast — {1}: Put a lore counter on target Saga you control or remove one from it. (Activate only if this creature attacked this turn and only once each turn.)",
    "Whenever you put a lore counter on a Saga you control, put a +1/+1 counter on up to one other target creature."
  ]

def silentClearing : CardDef :=
  fromOracle [
    "Silent Clearing",
    "Land",
    "{T}, Pay 1 life: Add {W} or {B}.",
    "{1}, {T}, Sacrifice this land: Draw a card."
  ]

def smokeBomb : CardDef :=
  fromOracle [
    "Smoke Bomb",
    "{3}",
    "Artifact",
    "Flash",
    "All creatures have shroud. (They can't be the targets of spells or abilities.)",
    "At the beginning of your upkeep, sacrifice this artifact. When you do, target creature you control can't be blocked this turn."
  ]

def sokratesAthenianTeacher : CardDef :=
  fromOracle [
    "Sokrates, Athenian Teacher",
    "{1}{W}{U}",
    "Legendary Creature — Human Advisor",
    "0/4",
    "Defender",
    "Sokrates has hexproof as long as it's untapped.",
    "Sokratic Dialogue — {T}: Until end of turn, target creature gains \"If this creature would deal combat damage to a player, prevent that damage. This creature's controller and that player each draw half that many cards, rounded down.\""
  ]

def spartanVeteran : CardDef :=
  fromOracle [
    "Spartan Veteran",
    "{R}",
    "Creature — Human Soldier",
    "1/1",
    "During your turn, this creature has first strike. (It deals combat damage before creatures without first strike.)",
    "{2}: This creature gets +1/+0 until end of turn."
  ]

def staffOfEdenVaultsKey : CardDef :=
  fromOracle [
    "Staff of Eden, Vault's Key",
    "{6}",
    "Legendary Artifact",
    "When Staff of Eden enters, put target legendary permanent card not named Staff of Eden, Vault's Key from a graveyard onto the battlefield under your control.",
    "{T}: Draw a card for each permanent you control but don't own."
  ]

def stoneQuarry : CardDef :=
  fromOracle [
    "Stone Quarry",
    "Land",
    "This land enters tapped.",
    "{T}: Add {R} or {W}."
  ]

def submergedBoneyard : CardDef :=
  fromOracle [
    "Submerged Boneyard",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U} or {B}."
  ]

def surtrFieryJotun : CardDef :=
  fromOracle [
    "Surtr, Fiery Jötun",
    "{3}{R}{R}",
    "Legendary Creature — Giant God Warrior",
    "5/5",
    "Trample (This creature can deal excess combat damage to the player it's attacking.)",
    "Whenever you cast a historic spell, Surtr deals 3 damage to any target. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def swordOfFeastAndFamine : CardDef :=
  fromOracle [
    "Sword of Feast and Famine",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2 and has protection from black and from green.",
    "Whenever equipped creature deals combat damage to a player, that player discards a card and you untap all lands you control.",
    "Equip {2}"
  ]

def taxCollector : CardDef :=
  fromOracle [
    "Tax Collector",
    "{1}{W}",
    "Creature — Human Advisor",
    "2/2",
    "When this creature enters, choose one —",
    "• Tax — Until your next turn, spells your opponents cast cost {1} more to cast.",
    "• Arrest — Detain target creature an opponent controls. (Until your next turn, that creature can't attack or block and its activated abilities can't be activated.)"
  ]

def templarKnight : CardDef :=
  fromOracle [
    "Templar Knight",
    "{1}{W}",
    "Creature — Human Knight",
    "3/1",
    "Vigilance",
    "{W}, Tap five untapped attacking creatures you control named Templar Knight: Search your library for a legendary artifact card, put it onto the battlefield, then shuffle.",
    "A deck can have any number of cards named Templar Knight."
  ]

def temporalTrespass : CardDef :=
  fromOracle [
    "Temporal Trespass",
    "{8}{U}{U}{U}",
    "Sorcery",
    "Delve (Each card you exile from your graveyard while casting this spell pays for {1}.)",
    "Take an extra turn after this one. Exile Temporal Trespass."
  ]

def theAesirEscapeValhalla : CardDef :=
  fromOracle [
    "The Aesir Escape Valhalla",
    "{2}{G}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter.)",
    "I — Exile a permanent card from your graveyard. You gain life equal to its mana value.",
    "II — Put a number of +1/+1 counters on target creature you control equal to the mana value of the exiled card.",
    "III — Return this Saga and the exiled card to their owner's hand."
  ]

def theAnimus : CardDef :=
  fromOracle [
    "The Animus",
    "{2}",
    "Legendary Artifact",
    "At the beginning of your end step, exile up to one target legendary creature card from a graveyard with a memory counter on it.",
    "{T}: Until your next turn, target legendary creature you control becomes a copy of target creature card in exile with a memory counter on it. Activate only as a sorcery."
  ]

def theCapitolineTriad : CardDef :=
  fromOracle [
    "The Capitoline Triad",
    "{10}",
    "Legendary Creature — God Artificer",
    "7/7",
    "Those Who Came Before — This spell costs {1} less to cast for each historic card in your graveyard. (Artifacts, legendaries, and Sagas are historic.)",
    "Exile any number of historic cards from your graveyard with total mana value 30 or greater: You get an emblem with \"Creatures you control have base power and toughness 9/9.\""
  ]

def theRevelationsOfEzio : CardDef :=
  fromOracle [
    "The Revelations of Ezio",
    "{2}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Destroy target tapped creature an opponent controls.",
    "II — Whenever an Assassin you control attacks this turn, put a +1/+1 counter on it.",
    "III — Return target Assassin creature card from your graveyard to the battlefield with an additional +1/+1 counter on it."
  ]

def theSpearOfLeonidas : CardDef :=
  fromOracle [
    "The Spear of Leonidas",
    "{2}{R}",
    "Legendary Artifact — Equipment",
    "Whenever equipped creature attacks, choose one —",
    "• Bull Rush — It gains double strike until end of turn.",
    "• Summon — Create Phobos, a legendary 3/2 red Horse creature token.",
    "• Revelation — Discard two cards, then draw two cards.",
    "Equip {2}"
  ]

def toweringViewpoint : CardDef :=
  fromOracle [
    "Towering Viewpoint",
    "{2}",
    "Artifact Creature — Wall",
    "0/4",
    "Defender, reach",
    "Leap of Faith — {3}: Target creature gains flying until end of turn."
  ]

def tranquilize : CardDef :=
  fromOracle [
    "Tranquilize",
    "{1}{U}",
    "Sorcery",
    "Tap target creature an opponent controls and put three stun counters on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def viewpointSynchronization : CardDef :=
  fromOracle [
    "Viewpoint Synchronization",
    "{4}{G}",
    "Sorcery",
    "Freerunning {2}{G} (You may cast this spell for its freerunning cost if you dealt combat damage to a player this turn with an Assassin or commander.)",
    "Search your library for up to three basic land cards and reveal them. Put two of them onto the battlefield tapped and the other into your hand, then shuffle."
  ]

def waterloggedGrove : CardDef :=
  fromOracle [
    "Waterlogged Grove",
    "Land",
    "{T}, Pay 1 life: Add {G} or {U}.",
    "{1}, {T}, Sacrifice this land: Draw a card."
  ]

def whatMustBeDone : CardDef :=
  fromOracle [
    "What Must Be Done",
    "{3}{W}{W}",
    "Sorcery",
    "Choose one —",
    "• Let the World Burn — Destroy all artifacts and creatures.",
    "• Release Juno — Return target historic permanent card from your graveyard to the battlefield. It enters with two additional +1/+1 counters on it if it's a creature. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def yggdrasilRebirthEngine : CardDef :=
  fromOracle [
    "Yggdrasil, Rebirth Engine",
    "{3}",
    "Legendary Artifact",
    "When Yggdrasil enters, exile all creature cards from your graveyard.",
    "{T}: Exile the top three cards of your library.",
    "{4}, {T}: Put a creature card exiled with Yggdrasil onto the battlefield under your control. It gains haste until end of turn. Activate only as a sorcery."
  ]

/-- Every unique playable card in *Magic: The Gathering—Assassin's Creed* (ACR). -/
def assassinsCreedCards : Array CardDef := #[
  abstergoEntertainment, achillesDavenport, adrestia, adewaleBreakerOfChains,
  alexiosDeimosOfKosmos, altairIbnLaahad, appleOfEdenIsuRelic, arbaazMir,
  arnoDorian, assassinDen, assassinGauntlet, assassinInitiate,
  assassinsTrophy, auditoreAmbush, avelineDeGrandpre, ayaOfAlexandria,
  balladOfTheBlackFlag, basimIbnIshaq, battlefieldImprovisation, bayekOfSiwa,
  becomeAnonymous, blackMarketConnections, bleedingEffect, brotherhoodAmbushers,
  brotherhoodHeadquarters, brotherhoodPatriarch, brotherhoodRegalia, brotherhoodSpy,
  bureauHeadmaster, caduceusStaffOfHermes, catharticReunion, chainAssassination,
  cleopatraExiledPharaoh, coastalPiracy, conspiracy, coverOfDarkness,
  crystalSkullIsuSpyglass, desmondMiles, desynchronization, detainedByLegionnaires,
  distractTheGuards, eagleVision, edwardKenway, eivorBattleReady,
  eivorWolfKissed, escapeDetection, escarpmentFortress, evieFrye,
  excaliburSwordOfEden, ezioAuditoreDaFirenze, ezioBladeOfVengeance, ezioBrashNovice,
  fallOfTheFirstCivilization, fatalPush, fieryIslet, forest,
  goForTheThroat, haviTheAllFather, haystack, haythamKenway,
  headsplitter, hemlockVial, hiddenBlade, hiddenFootblade,
  hiredBlade, hookblade, hookbladeVeteran, huntersBow,
  island, jackdaw, jacobFrye, kassandraEagleBearer,
  keenEyedRaven, labyrinthAdversary, laylaHassan, leonardoDaVinci,
  loyalInventor, lydiaFrye, maryReadAndAnneBonny, mercilessHarlequin,
  misthiossFury, mjolnirStormHammer, monasteryRaid, mortify,
  mountain, murder, nurturingPeatland, originOfTheHiddenOnes,
  overpoweringAttack, palazzoArchers, pathToExile, pettyLarceny,
  phantomBlade, plains, poisonBladeMentor, propaganda,
  ratonhnhaketon, ravenClanWarAxe, reconnaissance, reconstructHistory,
  restInPeace, restartSequence, rooftopBypass, roshanHiddenMagister,
  royalAssassin, senuKeenEyedProtector, settlementBlacksmith, shaoJun,
  shaunAndRebeccaAgents, shayCormac, sigurdJarlOfRavensthorpe, silentClearing,
  smokeBomb, sokratesAthenianTeacher, spartanVeteran, staffOfEdenVaultsKey,
  stoneQuarry, submergedBoneyard, sunbakedCanyon, surtrFieryJotun,
  swamp, swordOfFeastAndFamine, swordOfLightAndShadow, taxCollector,
  templarKnight, temporalTrespass, terminate, theAesirEscapeValhalla,
  theAnimus, theCapitolineTriad, theRevelationsOfEzio, theSpearOfLeonidas,
  toweringViewpoint, tranquilize, viewpointSynchronization, waterloggedGrove,
  whatMustBeDone, yggdrasilRebirthEngine
]

end Mtg.Engine.Catalog
