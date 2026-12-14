import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Aetherdrift
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.EdgeOfEternities
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Foundations Jumpstart catalog

Oracle characteristics for every unique playable card in
*Foundations Jumpstart* (J25). Each new card is defined by its official
Gatherer Oracle text, and every rules line is modeled: no card keeps a line as
printed text. Reprints already defined in earlier catalog modules are reused
directly.

Source: Gatherer set `J25` (https://gatherer.wizards.com/sets/J25; 779 English
entries deduplicating to 768 unique playable Oracle cards: 111 reprints and 657
new cards, with *Brothers Yamazaki* Oracle text sourced from Gatherer `CHK` due
to a null-text Gatherer `J25` entry). When Scryfall does not match Gatherer,
Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def abandonReason : CardDef :=
  fromOracle [
    "Abandon Reason",
    "{2}{R}",
    "Instant",
    "Up to two target creatures each get +1/+0 and gain first strike until end of turn. (They deal combat damage before creatures without first strike.)",
    "Madness {1}{R} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def academyJourneymage : CardDef :=
  fromOracle [
    "Academy Journeymage",
    "{4}{U}",
    "Creature — Human Wizard",
    "3/2",
    "This spell costs {1} less to cast if you control a Wizard.",
    "When this creature enters, return target creature an opponent controls to its owner's hand."
  ]

def adventureAwaits : CardDef :=
  fromOracle [
    "Adventure Awaits",
    "{1}{G}",
    "Sorcery",
    "Look at the top five cards of your library. You may reveal a creature card from among them and put it into your hand. Put the rest on the bottom of your library in a random order. If you didn't put a card into your hand this way, draw a card."
  ]

def adventurousImpulse : CardDef :=
  fromOracle [
    "Adventurous Impulse",
    "{G}",
    "Sorcery",
    "Look at the top three cards of your library. You may reveal a creature or land card from among them and put it into your hand. Put the rest on the bottom of your library in any order."
  ]

def advocateOfTheBeast : CardDef :=
  fromOracle [
    "Advocate of the Beast",
    "{2}{G}",
    "Creature — Elf Shaman",
    "2/3",
    "At the beginning of your end step, put a +1/+1 counter on target Beast creature you control."
  ]

def aerialGuide : CardDef :=
  fromOracle [
    "Aerial Guide",
    "{2}{U}",
    "Creature — Drake",
    "2/2",
    "Flying",
    "Whenever this creature attacks, another target attacking creature gains flying until end of turn."
  ]

def aetherChanneler : CardDef :=
  fromOracle [
    "Aether Channeler",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/1",
    "When this creature enters, choose one —",
    "• Create a 1/1 white Bird creature token with flying.",
    "• Return another target nonland permanent to its owner's hand.",
    "• Draw a card."
  ]

def aggressiveInstinct : CardDef :=
  fromOracle [
    "Aggressive Instinct",
    "{1}{G}",
    "Sorcery",
    "Target creature you control deals damage equal to its power to target creature you don't control."
  ]

def agonizingSyphon : CardDef :=
  fromOracle [
    "Agonizing Syphon",
    "{3}{B}",
    "Sorcery",
    "Agonizing Syphon deals 3 damage to any target and you gain 3 life."
  ]

def ahnCropCrasher : CardDef :=
  fromOracle [
    "Ahn-Crop Crasher",
    "{2}{R}",
    "Creature — Minotaur Warrior",
    "3/2",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)",
    "You may exert this creature as it attacks. When you do, target creature can't block this turn. (An exerted creature won't untap during your next untap step.)"
  ]

def ainokArtillerist : CardDef :=
  fromOracle [
    "Ainok Artillerist",
    "{2}{G}",
    "Creature — Dog Archer",
    "4/1",
    "This creature has reach as long as it has a +1/+1 counter on it. (It can block creatures with flying.)"
  ]

def ainokGuide : CardDef :=
  fromOracle [
    "Ainok Guide",
    "{1}{G}",
    "Creature — Dog Scout",
    "1/1",
    "When this creature enters, choose one —",
    "• Put a +1/+1 counter on this creature.",
    "• Search your library for a basic land card, reveal it, then shuffle and put that card on top."
  ]

def airElemental : CardDef :=
  fromOracle [
    "Air Elemental",
    "{3}{U}{U}",
    "Creature — Elemental",
    "4/4",
    "Flying"
  ]

def ajanisPridemate : CardDef :=
  fromOracle [
    "Ajani's Pridemate",
    "{1}{W}",
    "Creature — Cat Soldier",
    "2/2",
    "Whenever you gain life, put a +1/+1 counter on this creature."
  ]

def ajaniAdversaryOfTyrants : CardDef :=
  fromOracle [
    "Ajani, Adversary of Tyrants",
    "{2}{W}{W}",
    "Legendary Planeswalker — Ajani",
    "Loyalty: 4",
    "+1: Put a +1/+1 counter on each of up to two target creatures.",
    "−2: Return target creature card with mana value 2 or less from your graveyard to the battlefield.",
    "−7: You get an emblem with \"At the beginning of your end step, create three 1/1 white Cat creature tokens with lifelink.\""
  ]

def akroanCrusader : CardDef :=
  fromOracle [
    "Akroan Crusader",
    "{R}",
    "Creature — Human Soldier",
    "1/1",
    "Heroic — Whenever you cast a spell that targets this creature, create a 1/1 red Soldier creature token with haste. (It can attack and {T} as soon as it comes under your control.)"
  ]

def akroanSkyguard : CardDef :=
  fromOracle [
    "Akroan Skyguard",
    "{1}{W}",
    "Creature — Human Soldier",
    "1/1",
    "Flying",
    "Heroic — Whenever you cast a spell that targets this creature, put a +1/+1 counter on this creature."
  ]

def alchemistsGift : CardDef :=
  fromOracle [
    "Alchemist's Gift",
    "{B}",
    "Instant",
    "Target creature gets +1/+1 and gains your choice of deathtouch or lifelink until end of turn. (Any amount of damage a creature with deathtouch deals to a creature is enough to destroy it. Damage dealt by a creature with lifelink also causes its controller to gain that much life.)"
  ]

def ambassadorOak : CardDef :=
  fromOracle [
    "Ambassador Oak",
    "{3}{G}",
    "Creature — Treefolk Warrior",
    "3/3",
    "When this creature enters, create a 1/1 green Elf Warrior creature token."
  ]

def ancestralBlade : CardDef :=
  fromOracle [
    "Ancestral Blade",
    "{1}{W}",
    "Artifact — Equipment",
    "When this Equipment enters, create a 1/1 white Soldier creature token, then attach this Equipment to it.",
    "Equipped creature gets +1/+1.",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def anepVizierOfHazoret : CardDef :=
  fromOracle [
    "Anep, Vizier of Hazoret",
    "{2}{R}",
    "Legendary Creature — Jackal Warrior",
    "4/2",
    "Trample",
    "You may exert Anep as it attacks. When you do, exile the top two cards of your library. Until the end of your next turn, you may play those cards. (An exerted creature won't untap during your next untap step.)"
  ]

def angelOfMercy : CardDef :=
  fromOracle [
    "Angel of Mercy",
    "{4}{W}",
    "Creature — Angel",
    "3/3",
    "Flying",
    "When this creature enters, you gain 3 life."
  ]

def angelOfVitality : CardDef :=
  fromOracle [
    "Angel of Vitality",
    "{2}{W}",
    "Creature — Angel",
    "2/2",
    "Flying",
    "If you would gain life, you gain that much life plus 1 instead.",
    "This creature gets +2/+2 as long as you have 25 or more life."
  ]

def angelicCub : CardDef :=
  fromOracle [
    "Angelic Cub",
    "{1}{W}",
    "Creature — Cat Angel",
    "1/1",
    "Whenever this creature becomes the target of a spell or ability for the first time each turn, put a +1/+1 counter on it.",
    "As long as this creature has three or more +1/+1 counters on it, it has flying."
  ]

def angelicEdict : CardDef :=
  fromOracle [
    "Angelic Edict",
    "{4}{W}",
    "Sorcery",
    "Exile target creature or enchantment."
  ]

def angelicGift : CardDef :=
  fromOracle [
    "Angelic Gift",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, draw a card.",
    "Enchanted creature has flying."
  ]

def anjesRavager : CardDef :=
  fromOracle [
    "Anje's Ravager",
    "{2}{R}",
    "Creature — Vampire Berserker",
    "3/3",
    "This creature attacks each combat if able.",
    "Whenever this creature attacks, discard your hand, then draw three cards.",
    "Madness {1}{R} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def apheliaViperWhisperer : CardDef :=
  fromOracle [
    "Aphelia, Viper Whisperer",
    "{1}{B}",
    "Legendary Creature — Gorgon Assassin",
    "1/3",
    "Deathtouch",
    "Whenever Aphelia attacks, you may pay {1}{B/G}. If you do, create a 1/1 black Snake creature token with deathtouch.",
    "{4}{B}: Until end of turn, whenever one or more Gorgons and/or Snakes you control deal combat damage to a player, that player loses half their life, rounded up."
  ]

def arborArmament : CardDef :=
  fromOracle [
    "Arbor Armament",
    "{G}",
    "Instant",
    "Put a +1/+1 counter on target creature. That creature gains reach until end of turn. (It can block creatures with flying.)"
  ]

def archfiendsVessel : CardDef :=
  fromOracle [
    "Archfiend's Vessel",
    "{B}",
    "Creature — Human Cleric",
    "1/1",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "When this creature enters, if it entered from your graveyard or you cast it from your graveyard, exile it. If you do, create a 5/5 black Demon creature token with flying."
  ]

def archonOfFallingStars : CardDef :=
  fromOracle [
    "Archon of Falling Stars",
    "{4}{W}{W}",
    "Creature — Archon",
    "4/4",
    "Flying",
    "When this creature dies, you may return target enchantment card from your graveyard to the battlefield."
  ]

def arenaAthlete : CardDef :=
  fromOracle [
    "Arena Athlete",
    "{1}{R}",
    "Creature — Human",
    "2/1",
    "Heroic — Whenever you cast a spell that targets this creature, target creature an opponent controls can't block this turn."
  ]

def argivianPhalanx : CardDef :=
  fromOracle [
    "Argivian Phalanx",
    "{5}{W}",
    "Creature — Human Kor Soldier",
    "4/4",
    "Affinity for creatures (This spell costs {1} less to cast for each creature you control.)",
    "Vigilance (Attacking doesn't cause this creature to tap.)"
  ]

def armorcraftJudge : CardDef :=
  fromOracle [
    "Armorcraft Judge",
    "{3}{G}",
    "Creature — Elf Artificer",
    "3/3",
    "When this creature enters, draw a card for each creature you control with a +1/+1 counter on it."
  ]

def armoredKincaller : CardDef :=
  fromOracle [
    "Armored Kincaller",
    "{2}{G}",
    "Creature — Dinosaur",
    "3/3",
    "When this creature enters, you may reveal a Dinosaur card from your hand. If you do or if you control another Dinosaur, you gain 3 life."
  ]

def armyOfTheDamned : CardDef :=
  fromOracle [
    "Army of the Damned",
    "{5}{B}{B}{B}",
    "Sorcery",
    "Create thirteen tapped 2/2 black Zombie creature tokens.",
    "Flashback {7}{B}{B}{B} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def arrogantOutlaw : CardDef :=
  fromOracle [
    "Arrogant Outlaw",
    "{2}{B}",
    "Creature — Vampire Noble",
    "3/2",
    "When this creature enters, if an opponent lost life this turn, each opponent loses 2 life and you gain 2 life."
  ]

def audaciousThief : CardDef :=
  fromOracle [
    "Audacious Thief",
    "{2}{B}",
    "Creature — Human Rogue",
    "2/2",
    "Whenever this creature attacks, you draw a card and you lose 1 life."
  ]

def audacity : CardDef :=
  fromOracle [
    "Audacity",
    "{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+0 and has trample. (It can deal excess combat damage to the player or planeswalker it's attacking.)",
    "When this Aura is put into a graveyard from the battlefield, draw a card."
  ]

def augurOfBolas : CardDef :=
  fromOracle [
    "Augur of Bolas",
    "{1}{U}",
    "Creature — Merfolk Wizard",
    "1/3",
    "When this creature enters, look at the top three cards of your library. You may reveal an instant or sorcery card from among them and put it into your hand. Put the rest on the bottom of your library in any order."
  ]

def avenReedstalker : CardDef :=
  fromOracle [
    "Aven Reedstalker",
    "{3}{U}",
    "Creature — Bird Warrior",
    "2/3",
    "Flash",
    "Flying"
  ]

def avernaTheChaosBloom : CardDef :=
  fromOracle [
    "Averna, the Chaos Bloom",
    "{G}{U}{R}",
    "Legendary Creature — Elemental Shaman",
    "4/2",
    "As you cascade, you may put a land card from among the exiled cards onto the battlefield tapped. (Do this after the last card is exiled but before deciding whether to cast a nonland card.)"
  ]

def azureDrake : CardDef :=
  fromOracle [
    "Azure Drake",
    "{3}{U}",
    "Creature — Drake",
    "2/4",
    "Flying"
  ]

def balothGorger : CardDef :=
  fromOracle [
    "Baloth Gorger",
    "{2}{G}{G}",
    "Creature — Beast",
    "4/4",
    "Kicker {4} (You may pay an additional {4} as you cast this spell.)",
    "If this creature was kicked, it enters with three +1/+1 counters on it."
  ]

def balothWoodcrasher : CardDef :=
  fromOracle [
    "Baloth Woodcrasher",
    "{4}{G}{G}",
    "Creature — Beast",
    "4/4",
    "Landfall — Whenever a land you control enters, this creature gets +4/+4 and gains trample until end of turn. (It can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def balustradeSpy : CardDef :=
  fromOracle [
    "Balustrade Spy",
    "{3}{B}",
    "Creature — Vampire Rogue",
    "2/3",
    "Flying",
    "When this creature enters, target player reveals cards from the top of their library until they reveal a land card, then puts those cards into their graveyard."
  ]

def bandTogether : CardDef :=
  fromOracle [
    "Band Together",
    "{2}{G}",
    "Instant",
    "Up to two target creatures you control each deal damage equal to their power to another target creature."
  ]

def banisherPriest : CardDef :=
  fromOracle [
    "Banisher Priest",
    "{1}{W}{W}",
    "Creature — Human Cleric",
    "2/2",
    "When this creature enters, exile target creature an opponent controls until this creature leaves the battlefield."
  ]

def basrisAcolyte : CardDef :=
  fromOracle [
    "Basri's Acolyte",
    "{2}{W}{W}",
    "Creature — Cat Cleric",
    "2/3",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "When this creature enters, put a +1/+1 counter on each of up to two other target creatures you control."
  ]

def basrisLieutenant : CardDef :=
  fromOracle [
    "Basri's Lieutenant",
    "{3}{W}",
    "Creature — Human Knight",
    "3/4",
    "Vigilance, protection from multicolored",
    "When this creature enters, put a +1/+1 counter on target creature you control.",
    "Whenever this creature or another creature you control dies, if it had a +1/+1 counter on it, create a 2/2 white Knight creature token with vigilance."
  ]

def basrisSolidarity : CardDef :=
  fromOracle [
    "Basri's Solidarity",
    "{1}{W}",
    "Sorcery",
    "Put a +1/+1 counter on each creature you control."
  ]

def batheInDragonfire : CardDef :=
  fromOracle [
    "Bathe in Dragonfire",
    "{2}{R}",
    "Sorcery",
    "Bathe in Dragonfire deals 4 damage to target creature."
  ]

def battleCryGoblin : CardDef :=
  fromOracle [
    "Battle Cry Goblin",
    "{1}{R}",
    "Creature — Goblin",
    "2/2",
    "{1}{R}: Goblins you control get +1/+0 and gain haste until end of turn.",
    "Pack tactics — Whenever this creature attacks, if you attacked with creatures with total power 6 or greater this combat, create a 1/1 red Goblin creature token that's tapped and attacking."
  ]

def battleRattleShaman : CardDef :=
  fromOracle [
    "Battle-Rattle Shaman",
    "{3}{R}",
    "Creature — Goblin Shaman",
    "2/2",
    "At the beginning of combat on your turn, you may have target creature get +2/+0 until end of turn."
  ]

def battlefieldPromotion : CardDef :=
  fromOracle [
    "Battlefield Promotion",
    "{1}{W}",
    "Instant",
    "Put a +1/+1 counter on target creature. That creature gains first strike until end of turn. You gain 2 life. (A creature with first strike deals combat damage before creatures without first strike.)"
  ]

def battlefieldScavenger : CardDef :=
  fromOracle [
    "Battlefield Scavenger",
    "{1}{R}",
    "Creature — Jackal Rogue",
    "2/2",
    "You may exert this creature as it attacks. (It won't untap during your next untap step.)",
    "Whenever you exert a creature, you may discard a card. If you do, draw a card."
  ]

def belligerentGuest : CardDef :=
  fromOracle [
    "Belligerent Guest",
    "{2}{R}",
    "Creature — Vampire",
    "3/2",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "Whenever this creature deals combat damage to a player, create a Blood token. (It's an artifact with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")"
  ]

def bigPlay : CardDef :=
  fromOracle [
    "Big Play",
    "{1}{G}",
    "Instant",
    "Target creature gets +2/+2 and gains reach until end of turn. Put a +1/+1 counter on it. (A creature with reach can block creatures with flying.)"
  ]

def biogenicUpgrade : CardDef :=
  fromOracle [
    "Biogenic Upgrade",
    "{4}{G}{G}",
    "Sorcery",
    "Distribute three +1/+1 counters among one, two, or three target creatures, then double the number of +1/+1 counters on each of those creatures."
  ]

def bishopsSoldier : CardDef :=
  fromOracle [
    "Bishop's Soldier",
    "{1}{W}",
    "Creature — Vampire Soldier",
    "2/2",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)"
  ]

def biteDown : CardDef :=
  fromOracle [
    "Bite Down",
    "{1}{G}",
    "Instant",
    "Target creature you control deals damage equal to its power to target creature or planeswalker you don't control."
  ]

def bituminousBlast : CardDef :=
  fromOracle [
    "Bituminous Blast",
    "{3}{B}{R}",
    "Instant",
    "Cascade (When you cast this spell, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order.)",
    "Bituminous Blast deals 4 damage to target creature."
  ]

def bleedDry : CardDef :=
  fromOracle [
    "Bleed Dry",
    "{2}{B}{B}",
    "Instant",
    "Target creature gets -13/-13 until end of turn. If that creature would die this turn, exile it instead."
  ]

def blinkOfAnEye : CardDef :=
  fromOracle [
    "Blink of an Eye",
    "{1}{U}",
    "Instant",
    "Kicker {1}{U} (You may pay an additional {1}{U} as you cast this spell.)",
    "Return target nonland permanent to its owner's hand. If this spell was kicked, draw a card."
  ]

def bloodBeckoning : CardDef :=
  fromOracle [
    "Blood Beckoning",
    "{B}",
    "Sorcery",
    "Kicker {3} (You may pay an additional {3} as you cast this spell.)",
    "Return target creature card from your graveyard to your hand. If this spell was kicked, instead return two target creature cards from your graveyard to your hand."
  ]

def bloodBurglar : CardDef :=
  fromOracle [
    "Blood Burglar",
    "{1}{B}",
    "Creature — Vampire Rogue",
    "2/2",
    "During your turn, this creature has lifelink. (Damage dealt by this creature also causes you to gain that much life.)"
  ]

def bloodFeud : CardDef :=
  fromOracle [
    "Blood Feud",
    "{4}{R}{R}",
    "Sorcery",
    "Target creature fights another target creature. (Each deals damage equal to its power to the other.)"
  ]

def bloodFountain : CardDef :=
  fromOracle [
    "Blood Fountain",
    "{B}",
    "Artifact",
    "When this artifact enters, create a Blood token. (It's an artifact with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")",
    "{3}{B}, {T}, Sacrifice this artifact: Return up to two target creature cards from your graveyard to your hand."
  ]

def bloodHypnotist : CardDef :=
  fromOracle [
    "Blood Hypnotist",
    "{2}{R}",
    "Creature — Vampire",
    "3/3",
    "This creature can't block.",
    "Whenever you sacrifice one or more Blood tokens, target creature can't block this turn. This ability triggers only once each turn."
  ]

def bloodbraidElf : CardDef :=
  fromOracle [
    "Bloodbraid Elf",
    "{2}{R}{G}",
    "Creature — Elf Berserker",
    "3/2",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)",
    "Cascade (When you cast this spell, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order.)"
  ]

def bloodfireExpert : CardDef :=
  fromOracle [
    "Bloodfire Expert",
    "{2}{R}",
    "Creature — Efreet Monk",
    "3/1",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)"
  ]

def bloodgiftDemon : CardDef :=
  fromOracle [
    "Bloodgift Demon",
    "{3}{B}{B}",
    "Creature — Demon",
    "5/4",
    "Flying",
    "At the beginning of your upkeep, target player draws a card and loses 1 life."
  ]

def bloodlustInciter : CardDef :=
  fromOracle [
    "Bloodlust Inciter",
    "{R}",
    "Creature — Human Warrior",
    "1/1",
    "{T}: Target creature gains haste until end of turn. (It can attack and {T} this turn.)"
  ]

def bloodthirstyAerialist : CardDef :=
  fromOracle [
    "Bloodthirsty Aerialist",
    "{1}{B}{B}",
    "Creature — Vampire Rogue",
    "2/3",
    "Flying",
    "Whenever you gain life, put a +1/+1 counter on this creature."
  ]

def bloodtitheCollector : CardDef :=
  fromOracle [
    "Bloodtithe Collector",
    "{4}{B}",
    "Creature — Vampire Noble",
    "3/4",
    "Flying",
    "When this creature enters, if an opponent lost life this turn, each opponent discards a card."
  ]

def boggartBrute : CardDef :=
  fromOracle [
    "Boggart Brute",
    "{2}{R}",
    "Creature — Goblin Warrior",
    "3/2",
    "Menace (This creature can't be blocked except by two or more creatures.)"
  ]

def boldwyrIntimidator : CardDef :=
  fromOracle [
    "Boldwyr Intimidator",
    "{5}{R}{R}",
    "Creature — Giant Warrior",
    "5/5",
    "Cowards can't block Warriors.",
    "{R}: Target creature becomes a Coward until end of turn.",
    "{2}{R}: Target creature becomes a Warrior until end of turn."
  ]

def bondOfFlourishing : CardDef :=
  fromOracle [
    "Bond of Flourishing",
    "{1}{G}",
    "Sorcery",
    "Look at the top three cards of your library. You may reveal a permanent card from among them and put it into your hand. Put the rest on the bottom of your library in any order. You gain 3 life."
  ]

def bonecallerCleric : CardDef :=
  fromOracle [
    "Bonecaller Cleric",
    "{1}{B}",
    "Creature — Human Cleric",
    "2/1",
    "{3}{B}, Sacrifice this creature: Return target creature card from your graveyard to the battlefield. Activate only as a sorcery."
  ]

def bonecladNecromancer : CardDef :=
  fromOracle [
    "Boneclad Necromancer",
    "{3}{B}{B}",
    "Creature — Human Wizard",
    "3/3",
    "When this creature enters, you may exile target creature card from a graveyard. If you do, create a 2/2 black Zombie creature token."
  ]

def bountyOfSkemfar : CardDef :=
  fromOracle [
    "Bounty of Skemfar",
    "{2}{G}",
    "Sorcery",
    "Reveal the top six cards of your library. You may put up to one land card from among them onto the battlefield tapped and up to one Elf card from among them into your hand. Put the rest on the bottom of your library in a random order."
  ]

def brauliosOfPheresBand : CardDef :=
  fromOracle [
    "Braulios of Pheres Band",
    "{3}{G}{G}",
    "Legendary Creature — Centaur Scout",
    "*/*",
    "Braulios's power and toughness are each equal to the number of lands you control.",
    "Whenever Braulios attacks, draw a card, then you may put a land card from your hand onto the battlefield."
  ]

def breachingHippocamp : CardDef :=
  fromOracle [
    "Breaching Hippocamp",
    "{3}{U}",
    "Creature — Horse Fish",
    "3/2",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "When this creature enters, untap another target creature you control."
  ]

def briarbridgeTracker : CardDef :=
  fromOracle [
    "Briarbridge Tracker",
    "{2}{G}",
    "Creature — Human Scout",
    "2/3",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "When this creature enters, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "As long as you control a token, this creature gets +2/+0."
  ]

def brightmare : CardDef :=
  fromOracle [
    "Brightmare",
    "{2}{W}",
    "Creature — Unicorn",
    "2/3",
    "When this creature enters, tap up to one target creature. You gain life equal to that creature's power."
  ]

def brigoneSoldierOfMeletis : CardDef :=
  fromOracle [
    "Brigone, Soldier of Meletis",
    "{1}{W}",
    "Legendary Creature — Human Soldier",
    "2/2",
    "Vigilance",
    "Heroic — Whenever you cast a spell that targets Brigone, put a +1/+1 counter on Brigone.",
    "{T}, Remove a +1/+1 counter from Brigone: Draw a card."
  ]

def brimazKingOfOreskos : CardDef :=
  fromOracle [
    "Brimaz, King of Oreskos",
    "{1}{W}{W}",
    "Legendary Creature — Cat Soldier",
    "3/4",
    "Vigilance",
    "Whenever Brimaz attacks, create a 1/1 white Cat Soldier creature token with vigilance that's attacking.",
    "Whenever Brimaz blocks a creature, create a 1/1 white Cat Soldier creature token with vigilance that's blocking that creature."
  ]

def brinebornCutthroat : CardDef :=
  fromOracle [
    "Brineborn Cutthroat",
    "{1}{U}",
    "Creature — Merfolk Pirate",
    "2/1",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Whenever you cast a spell during an opponent's turn, put a +1/+1 counter on this creature."
  ]

def brothersYamazaki : CardDef :=
  fromOracle [
    "Brothers Yamazaki",
    "{2}{R}",
    "Legendary Creature — Human Samurai",
    "2/1",
    "Bushido 1 (Whenever this creature blocks or becomes blocked, it gets +1/+1 until end of turn.)",
    "If there are exactly two permanents named Brothers Yamazaki on the battlefield, the \"legend rule\" doesn't apply to them.",
    "Each other creature named Brothers Yamazaki gets +2/+2 and has haste."
  ]

def brushstrider : CardDef :=
  fromOracle [
    "Brushstrider",
    "{1}{G}",
    "Creature — Beast",
    "3/1",
    "Vigilance (Attacking doesn't cause this creature to tap.)"
  ]

def bruteStrength : CardDef :=
  fromOracle [
    "Brute Strength",
    "{1}{R}",
    "Instant",
    "Target creature gets +3/+1 and gains trample until end of turn. (It can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def buryInBooks : CardDef :=
  fromOracle [
    "Bury in Books",
    "{4}{U}",
    "Instant",
    "This spell costs {2} less to cast if it targets an attacking creature.",
    "Put target creature into its owner's library second from the top."
  ]

def bushwhack : CardDef :=
  fromOracle [
    "Bushwhack",
    "{G}",
    "Sorcery",
    "Choose one —",
    "• Search your library for a basic land card, reveal it, put it into your hand, then shuffle.",
    "• Target creature you control fights target creature you don't control. (Each deals damage equal to its power to the other.)"
  ]

def bywayCourier : CardDef :=
  fromOracle [
    "Byway Courier",
    "{2}{G}",
    "Creature — Human Scout",
    "3/2",
    "When this creature dies, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def cageOfHands : CardDef :=
  fromOracle [
    "Cage of Hands",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't attack or block.",
    "{1}{W}: Return this Aura to its owner's hand."
  ]

def canopyBaloth : CardDef :=
  fromOracle [
    "Canopy Baloth",
    "{3}{G}",
    "Creature — Beast",
    "4/3",
    "Landfall — Whenever a land you control enters, this creature gets +2/+2 until end of turn."
  ]

def captivatingUnicorn : CardDef :=
  fromOracle [
    "Captivating Unicorn",
    "{4}{W}",
    "Creature — Unicorn",
    "4/4",
    "Constellation — Whenever an enchantment you control enters, tap target creature an opponent controls."
  ]

def captureSphere : CardDef :=
  fromOracle [
    "Capture Sphere",
    "{3}{U}",
    "Enchantment — Aura",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Enchant creature",
    "When this Aura enters, tap enchanted creature.",
    "Enchanted creature doesn't untap during its controller's untap step."
  ]

def carnelianOrbOfDragonkind : CardDef :=
  fromOracle [
    "Carnelian Orb of Dragonkind",
    "{2}{R}",
    "Artifact",
    "{T}: Add {R}. If that mana is spent on a Dragon creature spell, it gains haste until end of turn."
  ]

def cartoucheOfKnowledge : CardDef :=
  fromOracle [
    "Cartouche of Knowledge",
    "{1}{U}",
    "Enchantment — Aura Cartouche",
    "Enchant creature you control",
    "When this Aura enters, draw a card.",
    "Enchanted creature gets +1/+1 and has flying."
  ]

def cartoucheOfSolidarity : CardDef :=
  fromOracle [
    "Cartouche of Solidarity",
    "{W}",
    "Enchantment — Aura Cartouche",
    "Enchant creature you control",
    "When this Aura enters, create a 1/1 white Warrior creature token with vigilance.",
    "Enchanted creature gets +1/+1 and has first strike. (It deals combat damage before creatures without first strike.)"
  ]

def cartoucheOfZeal : CardDef :=
  fromOracle [
    "Cartouche of Zeal",
    "{R}",
    "Enchantment — Aura Cartouche",
    "Enchant creature you control",
    "When this Aura enters, target creature can't block this turn.",
    "Enchanted creature gets +1/+1 and has haste. (It can attack and {T} no matter when it came under your control.)"
  ]

def cavalierOfGales : CardDef :=
  fromOracle [
    "Cavalier of Gales",
    "{2}{U}{U}{U}",
    "Creature — Elemental Knight",
    "5/5",
    "Flying",
    "When this creature enters, draw three cards, then put two cards from your hand on top of your library in any order.",
    "When this creature dies, shuffle it into its owner's library, then scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)"
  ]

def caveOfTemptation : CardDef :=
  fromOracle [
    "Cave of Temptation",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color.",
    "{4}, {T}, Sacrifice this land: Put two +1/+1 counters on target creature. Activate only as a sorcery."
  ]

def celestialEnforcer : CardDef :=
  fromOracle [
    "Celestial Enforcer",
    "{2}{W}",
    "Creature — Human Cleric",
    "2/3",
    "{1}{W}, {T}: Tap target creature. Activate only if you control a creature with flying."
  ]

def celestialUnicorn : CardDef :=
  fromOracle [
    "Celestial Unicorn",
    "{2}{W}",
    "Creature — Unicorn",
    "3/2",
    "Whenever you gain life, put a +1/+1 counter on this creature."
  ]

def chandrasSpitfire : CardDef :=
  fromOracle [
    "Chandra's Spitfire",
    "{2}{R}",
    "Creature — Elemental",
    "1/3",
    "Flying",
    "Whenever an opponent is dealt noncombat damage, this creature gets +3/+0 until end of turn."
  ]

def charmbreakerDevils : CardDef :=
  fromOracle [
    "Charmbreaker Devils",
    "{5}{R}",
    "Creature — Devil",
    "4/4",
    "At the beginning of your upkeep, return an instant or sorcery card at random from your graveyard to your hand.",
    "Whenever you cast an instant or sorcery spell, this creature gets +4/+0 until end of turn."
  ]

def cherishedHatchling : CardDef :=
  fromOracle [
    "Cherished Hatchling",
    "{1}{G}",
    "Creature — Dinosaur",
    "2/1",
    "When this creature dies, you may cast Dinosaur spells this turn as though they had flash, and whenever you cast a Dinosaur spell this turn, it gains \"When this creature enters, you may have it fight another target creature.\""
  ]

def chiefOfTheFoundry : CardDef :=
  fromOracle [
    "Chief of the Foundry",
    "{3}",
    "Artifact Creature — Construct",
    "2/3",
    "Other artifact creatures you control get +1/+1."
  ]

def chillingTrap : CardDef :=
  fromOracle [
    "Chilling Trap",
    "{U}",
    "Instant",
    "Target creature gets -4/-0 until end of turn. If you control a Wizard, draw a card."
  ]

def chokingTethers : CardDef :=
  fromOracle [
    "Choking Tethers",
    "{3}{U}",
    "Instant",
    "Tap up to four target creatures.",
    "Cycling {1}{U} ({1}{U}, Discard this card: Draw a card.)",
    "When you cycle this card, you may tap target creature."
  ]

def chosenByHeliod : CardDef :=
  fromOracle [
    "Chosen by Heliod",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, draw a card.",
    "Enchanted creature gets +0/+2."
  ]

def chromeProwler : CardDef :=
  fromOracle [
    "Chrome Prowler",
    "{2}{U}",
    "Artifact Creature — Phyrexian Cat",
    "3/2",
    "Flash",
    "When this creature enters, tap target creature an opponent controls."
  ]

def cleonMerryChampion : CardDef :=
  fromOracle [
    "Cleon, Merry Champion",
    "{2}{R}",
    "Legendary Creature — Human Soldier",
    "2/2",
    "Double strike",
    "Heroic — Whenever you cast a spell that targets Cleon, exile the top card of your library. You may play that card until the end of your next turn."
  ]

def cliffhavenKitesail : CardDef :=
  fromOracle [
    "Cliffhaven Kitesail",
    "{1}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature has flying.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def cloudkinSeer : CardDef :=
  fromOracle [
    "Cloudkin Seer",
    "{2}{U}",
    "Creature — Elemental Wizard",
    "2/1",
    "Flying",
    "When this creature enters, draw a card."
  ]

def coatWithVenom : CardDef :=
  fromOracle [
    "Coat with Venom",
    "{B}",
    "Instant",
    "Target creature gets +1/+2 and gains deathtouch until end of turn. (Any amount of damage it deals to a creature is enough to destroy it.)"
  ]

def concentrate : CardDef :=
  fromOracle [
    "Concentrate",
    "{2}{U}{U}",
    "Sorcery",
    "Draw three cards."
  ]

def conclaveTribunal : CardDef :=
  fromOracle [
    "Conclave Tribunal",
    "{3}{W}",
    "Enchantment",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "When this enchantment enters, exile target nonland permanent an opponent controls until this enchantment leaves the battlefield."
  ]

def contractKilling : CardDef :=
  fromOracle [
    "Contract Killing",
    "{3}{B}{B}",
    "Sorcery",
    "Destroy target creature. Create two Treasure tokens. (They're artifacts with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def coordinatedAssault : CardDef :=
  fromOracle [
    "Coordinated Assault",
    "{R}",
    "Instant",
    "Up to two target creatures each get +1/+0 and gain first strike until end of turn. (They deal combat damage before creatures without first strike.)"
  ]

def creepingBloodsucker : CardDef :=
  fromOracle [
    "Creeping Bloodsucker",
    "{1}{B}",
    "Creature — Vampire",
    "1/2",
    "At the beginning of your upkeep, this creature deals 1 damage to each opponent. You gain life equal to the damage dealt this way."
  ]

def crimsonWisps : CardDef :=
  fromOracle [
    "Crimson Wisps",
    "{R}",
    "Instant",
    "Target creature becomes red and gains haste until end of turn. (It can attack and {T} this turn.)",
    "Draw a card."
  ]

def crookedCustodian : CardDef :=
  fromOracle [
    "Crooked Custodian",
    "{1}{B}",
    "Creature — Ogre Rogue",
    "3/2",
    "This creature enters tapped."
  ]

def crosswayTroublemakers : CardDef :=
  fromOracle [
    "Crossway Troublemakers",
    "{5}{B}",
    "Creature — Vampire",
    "5/5",
    "Attacking Vampires you control have deathtouch and lifelink. (Any amount of damage they deal to a creature is enough to destroy it. Damage dealt by those creatures also causes their controller to gain that much life.)",
    "Whenever a Vampire you control dies, you may pay 2 life. If you do, draw a card."
  ]

def cruelWitness : CardDef :=
  fromOracle [
    "Cruel Witness",
    "{2}{U}{U}",
    "Creature — Bird Horror",
    "3/3",
    "Flying",
    "Whenever you cast a noncreature spell, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def crystacean : CardDef :=
  fromOracle [
    "Crystacean",
    "{3}{U}",
    "Creature — Crab",
    "1/6",
    "Flash (You may cast this spell any time you could cast an instant.)"
  ]

def cyclopsElectromancer : CardDef :=
  fromOracle [
    "Cyclops Electromancer",
    "{4}{R}",
    "Creature — Cyclops Wizard",
    "4/2",
    "When this creature enters, it deals X damage to target creature an opponent controls, where X is the number of instant and sorcery cards in your graveyard."
  ]

def cynetteJellyDrover : CardDef :=
  fromOracle [
    "Cynette, Jelly Drover",
    "{3}{U}",
    "Legendary Creature — Human Wizard",
    "2/2",
    "When Cynette enters or dies, create a 1/1 blue Jellyfish creature token with flying.",
    "Creatures you control with flying get +1/+1."
  ]

def darkBargain : CardDef :=
  fromOracle [
    "Dark Bargain",
    "{3}{B}",
    "Instant",
    "Look at the top three cards of your library. Put two of them into your hand and the other into your graveyard. Dark Bargain deals 2 damage to you."
  ]

def darkSupplicant : CardDef :=
  fromOracle [
    "Dark Supplicant",
    "{B}",
    "Creature — Human Cleric",
    "1/1",
    "{T}, Sacrifice three Clerics: Search your graveyard, hand, and/or library for a card named Scion of Darkness and put it onto the battlefield. If you search your library this way, shuffle."
  ]

def dauntlessOnslaught : CardDef :=
  fromOracle [
    "Dauntless Onslaught",
    "{2}{W}",
    "Instant",
    "Up to two target creatures each get +2/+2 until end of turn."
  ]

def dauntlessUnity : CardDef :=
  fromOracle [
    "Dauntless Unity",
    "{1}{W}",
    "Instant",
    "Kicker {1}{W} (You may pay an additional {1}{W} as you cast this spell.)",
    "Creatures you control get +1/+1 until end of turn. If this spell was kicked, those creatures get +2/+1 until end of turn instead."
  ]

def dawnwingMarshal : CardDef :=
  fromOracle [
    "Dawnwing Marshal",
    "{1}{W}",
    "Creature — Cat Soldier",
    "2/2",
    "Flying",
    "{4}{W}: Creatures you control get +1/+1 until end of turn."
  ]

def daybreakChaplain : CardDef :=
  fromOracle [
    "Daybreak Chaplain",
    "{1}{W}",
    "Creature — Human Cleric",
    "1/3",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)"
  ]

def daybreakCombatants : CardDef :=
  fromOracle [
    "Daybreak Combatants",
    "{2}{R}",
    "Creature — Human Warrior",
    "2/2",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)",
    "When this creature enters, target creature gets +2/+0 until end of turn."
  ]

def deadlyRiposte : CardDef :=
  fromOracle [
    "Deadly Riposte",
    "{1}{W}",
    "Instant",
    "Deadly Riposte deals 3 damage to target tapped creature and you gain 2 life."
  ]

def dealGoneBad : CardDef :=
  fromOracle [
    "Deal Gone Bad",
    "{3}{B}",
    "Instant",
    "Target creature gets -3/-3 until end of turn. Target player mills three cards. (They put the top three cards of their library into their graveyard.)"
  ]

def deepwoodDenizen : CardDef :=
  fromOracle [
    "Deepwood Denizen",
    "{2}{G}",
    "Creature — Elf Warrior",
    "3/2",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "{5}{G}, {T}: Draw a card. This ability costs {1} less to activate for each +1/+1 counter on creatures you control."
  ]

def defendTheCampus : CardDef :=
  fromOracle [
    "Defend the Campus",
    "{3}{W}",
    "Instant",
    "Choose one —",
    "• Creatures you control get +1/+1 until end of turn.",
    "• Destroy target creature with power 4 or greater."
  ]

def defendTheCelestus : CardDef :=
  fromOracle [
    "Defend the Celestus",
    "{2}{G}{G}",
    "Instant",
    "Distribute three +1/+1 counters among one, two, or three target creatures you control."
  ]

def defenestrate : CardDef :=
  fromOracle [
    "Defenestrate",
    "{2}{B}",
    "Instant",
    "Destroy target creature without flying."
  ]

def defiantStrike : CardDef :=
  fromOracle [
    "Defiant Strike",
    "{W}",
    "Instant",
    "Target creature gets +1/+0 until end of turn.",
    "Draw a card."
  ]

def delightfulDiscovery : CardDef :=
  fromOracle [
    "Delightful Discovery",
    "{4}{U}",
    "Instant",
    "This spell costs {1} less to cast for each spell your opponents have cast this turn.",
    "Scry 2, then draw two cards. (To scry 2, look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)"
  ]

def desertOfTheFervent : CardDef :=
  fromOracle [
    "Desert of the Fervent",
    "Land — Desert",
    "This land enters tapped.",
    "{T}: Add {R}.",
    "Cycling {1}{R} ({1}{R}, Discard this card: Draw a card.)"
  ]

def desperateLunge : CardDef :=
  fromOracle [
    "Desperate Lunge",
    "{1}{W}",
    "Instant",
    "Target creature gets +2/+2 and gains flying until end of turn. You gain 2 life."
  ]

def destructiveDigger : CardDef :=
  fromOracle [
    "Destructive Digger",
    "{2}{R}",
    "Creature — Goblin",
    "3/2",
    "{3}, {T}, Sacrifice an artifact or land: Draw a card."
  ]

def devouringSwarm : CardDef :=
  fromOracle [
    "Devouring Swarm",
    "{1}{B}{B}",
    "Creature — Insect",
    "2/1",
    "Flying",
    "Sacrifice a creature: This creature gets +1/+1 until end of turn."
  ]

def dionusElvishArchdruid : CardDef :=
  fromOracle [
    "Dionus, Elvish Archdruid",
    "{3}{G}",
    "Legendary Creature — Elf Druid",
    "3/3",
    "Elves you control have \"Whenever this creature becomes tapped during your turn, untap it and put a +1/+1 counter on it. This ability triggers only once each turn.\""
  ]

def direFleetHoarder : CardDef :=
  fromOracle [
    "Dire Fleet Hoarder",
    "{1}{B}",
    "Creature — Human Pirate",
    "2/1",
    "When this creature dies, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def diregrafScavenger : CardDef :=
  fromOracle [
    "Diregraf Scavenger",
    "{3}{B}",
    "Creature — Zombie Bear",
    "2/3",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "When this creature enters, exile up to one target card from a graveyard. If a creature card was exiled this way, each opponent loses 2 life and you gain 2 life."
  ]

def disfigure : CardDef :=
  fromOracle [
    "Disfigure",
    "{B}",
    "Instant",
    "Target creature gets -2/-2 until end of turn."
  ]

def divineArrow : CardDef :=
  fromOracle [
    "Divine Arrow",
    "{1}{W}",
    "Instant",
    "Divine Arrow deals 4 damage to target attacking or blocking creature."
  ]

def divineFavor : CardDef :=
  fromOracle [
    "Divine Favor",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, you gain 3 life.",
    "Enchanted creature gets +1/+3."
  ]

def doomedDissenter : CardDef :=
  fromOracle [
    "Doomed Dissenter",
    "{1}{B}",
    "Creature — Human",
    "1/1",
    "When this creature dies, create a 2/2 black Zombie creature token."
  ]

def doomedNecromancer : CardDef :=
  fromOracle [
    "Doomed Necromancer",
    "{2}{B}",
    "Creature — Human Cleric Mercenary",
    "2/2",
    "{B}, {T}, Sacrifice this creature: Return target creature card from your graveyard to the battlefield."
  ]

def dragUnder : CardDef :=
  fromOracle [
    "Drag Under",
    "{2}{U}",
    "Sorcery",
    "Return target creature to its owner's hand.",
    "Draw a card."
  ]

def dragonHatchling : CardDef :=
  fromOracle [
    "Dragon Hatchling",
    "{1}{R}",
    "Creature — Dragon",
    "0/1",
    "Flying",
    "{R}: This creature gets +1/+0 until end of turn."
  ]

def dragonWhelp : CardDef :=
  fromOracle [
    "Dragon Whelp",
    "{2}{R}{R}",
    "Creature — Dragon",
    "2/3",
    "Flying",
    "{R}: This creature gets +1/+0 until end of turn. If this ability has been activated four or more times this turn, sacrifice this creature at the beginning of the next end step."
  ]

def dragonsFire : CardDef :=
  fromOracle [
    "Dragon's Fire",
    "{1}{R}",
    "Instant",
    "As an additional cost to cast this spell, you may reveal a Dragon card from your hand or choose a Dragon you control.",
    "Dragon's Fire deals 3 damage to target creature or planeswalker. If you revealed a Dragon card or chose a Dragon as you cast this spell, Dragon's Fire deals damage equal to the power of that card or creature instead."
  ]

def draugrThoughtThief : CardDef :=
  fromOracle [
    "Draugr Thought-Thief",
    "{2}{U}",
    "Creature — Zombie Rogue",
    "3/2",
    "When this creature enters, look at the top card of target player's library. You may put that card into their graveyard."
  ]

def dreadfulApathy : CardDef :=
  fromOracle [
    "Dreadful Apathy",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't attack or block.",
    "{2}{W}: Exile enchanted creature."
  ]

def dreadhordeArcanist : CardDef :=
  fromOracle [
    "Dreadhorde Arcanist",
    "{1}{R}",
    "Creature — Zombie Wizard",
    "1/3",
    "Trample",
    "Whenever this creature attacks, you may cast target instant or sorcery card with mana value less than or equal to this creature's power from your graveyard without paying its mana cost. If that spell would be put into your graveyard, exile it instead."
  ]

def dreadhound : CardDef :=
  fromOracle [
    "Dreadhound",
    "{4}{B}{B}",
    "Creature — Demon Dog",
    "6/6",
    "When this creature enters, mill three cards. (Put the top three cards of your library into your graveyard.)",
    "Whenever a creature dies or a creature card is put into a graveyard from a library, each opponent loses 1 life."
  ]

def dropkickBomber : CardDef :=
  fromOracle [
    "Dropkick Bomber",
    "{2}{R}",
    "Creature — Goblin Warrior",
    "2/3",
    "Other Goblins you control get +1/+1.",
    "{R}: Until end of turn, another target Goblin you control gains flying and \"When this creature deals combat damage, sacrifice it.\""
  ]

def drossHopper : CardDef :=
  fromOracle [
    "Dross Hopper",
    "{1}{B}",
    "Creature — Phyrexian Insect Horror",
    "2/1",
    "Sacrifice a creature: This creature gains flying until end of turn."
  ]

def droverOfTheMighty : CardDef :=
  fromOracle [
    "Drover of the Mighty",
    "{1}{G}",
    "Creature — Human Druid",
    "1/1",
    "This creature gets +2/+2 as long as you control a Dinosaur.",
    "{T}: Add one mana of any color."
  ]

def drowsingTyrannodon : CardDef :=
  fromOracle [
    "Drowsing Tyrannodon",
    "{1}{G}",
    "Creature — Dinosaur",
    "3/3",
    "Defender (This creature can't attack.)",
    "As long as you control a creature with power 4 or greater, this creature can attack as though it didn't have defender."
  ]

def druidOfTheAnima : CardDef :=
  fromOracle [
    "Druid of the Anima",
    "{1}{G}",
    "Creature — Elf Druid",
    "1/1",
    "{T}: Add {R}, {G}, or {W}."
  ]

def durableCoilbug : CardDef :=
  fromOracle [
    "Durable Coilbug",
    "{1}{B}",
    "Creature — Insect",
    "2/2",
    "{4}{B}: Return this card from your graveyard to your hand."
  ]

def duskMangler : CardDef :=
  fromOracle [
    "Dusk Mangler",
    "{5}{B}{B}",
    "Creature — Horror",
    "5/4",
    "As an additional cost to cast this spell, sacrifice a creature, discard a card, or pay 4 life.",
    "When this creature enters, each opponent sacrifices a creature of their choice, discards a card, and loses 4 life."
  ]

def dwynensElite : CardDef :=
  fromOracle [
    "Dwynen's Elite",
    "{1}{G}",
    "Creature — Elf Warrior",
    "2/2",
    "When this creature enters, if you control another Elf, create a 1/1 green Elf Warrior creature token."
  ]

def eagerConstruct : CardDef :=
  fromOracle [
    "Eager Construct",
    "{2}",
    "Artifact Creature — Construct",
    "2/2",
    "When this creature enters, each player may scry 1. (To scry 1, look at the top card of your library, then you may put that card on the bottom.)"
  ]

def eerieSoultender : CardDef :=
  fromOracle [
    "Eerie Soultender",
    "{2}{B}",
    "Creature — Spirit Cleric",
    "3/1",
    "When this creature enters, mill three cards. (Put the top three cards of your library into your graveyard.)",
    "{4}{B}, Exile this card from your graveyard: Return another target creature card from your graveyard to your hand."
  ]

def eidolonOfAstralWinds : CardDef :=
  fromOracle [
    "Eidolon of Astral Winds",
    "{2}{W}",
    "Enchantment Creature — Spirit",
    "2/4",
    "Vigilance",
    "Constellation — Whenever this creature or another enchantment you control enters, choose target creature you control. Until end of turn, that creature has base power and toughness 4/4 and gains flying."
  ]

def elderfangDisciple : CardDef :=
  fromOracle [
    "Elderfang Disciple",
    "{1}{B}",
    "Creature — Elf Cleric",
    "1/1",
    "When this creature enters, each opponent discards a card."
  ]

def eliteSkirmisher : CardDef :=
  fromOracle [
    "Elite Skirmisher",
    "{2}{W}",
    "Creature — Human Soldier",
    "3/1",
    "Heroic — Whenever you cast a spell that targets this creature, you may tap target creature."
  ]

def emberhornMinotaur : CardDef :=
  fromOracle [
    "Emberhorn Minotaur",
    "{3}{R}",
    "Creature — Minotaur Warrior",
    "4/3",
    "You may exert this creature as it attacks. When you do, it gets +1/+1 and gains menace until end of turn. (An exerted creature won't untap during your next untap step. A creature with menace can't be blocked except by two or more creatures.)"
  ]

def endlessCockroaches : CardDef :=
  fromOracle [
    "Endless Cockroaches",
    "{1}{B}{B}",
    "Creature — Insect",
    "1/1",
    "When this creature dies, return it to its owner's hand."
  ]

def enlistedWurm : CardDef :=
  fromOracle [
    "Enlisted Wurm",
    "{4}{G}{W}",
    "Creature — Wurm",
    "5/5",
    "Cascade (When you cast this spell, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order.)"
  ]

def entomberExarch : CardDef :=
  fromOracle [
    "Entomber Exarch",
    "{2}{B}{B}",
    "Creature — Phyrexian Cleric",
    "2/2",
    "When this creature enters, choose one —",
    "• Return target creature card from your graveyard to your hand.",
    "• Target opponent reveals their hand. You choose a noncreature card from it. That player discards that card."
  ]

def epicureOfBlood : CardDef :=
  fromOracle [
    "Epicure of Blood",
    "{4}{B}",
    "Creature — Vampire",
    "4/4",
    "Whenever you gain life, each opponent loses 1 life."
  ]

def eternalTaskmaster : CardDef :=
  fromOracle [
    "Eternal Taskmaster",
    "{1}{B}",
    "Creature — Zombie",
    "2/3",
    "This creature enters tapped.",
    "Whenever this creature attacks, you may pay {2}{B}. If you do, return target creature card from your graveyard to your hand."
  ]

def everethViceroyOfPlunder : CardDef :=
  fromOracle [
    "Evereth, Viceroy of Plunder",
    "{2}{B}",
    "Legendary Creature — Vampire Soldier",
    "2/2",
    "Flying",
    "Sacrifice another creature or artifact: Put a +1/+1 counter on Evereth. If the sacrificed permanent was a Treasure, Evereth gains lifelink until end of turn. Activate only as a sorcery.",
    "When Evereth dies, you may pay {1}{B/R}. When you do, Evereth deals damage equal to its power to each opponent."
  ]

def exclusionMage : CardDef :=
  fromOracle [
    "Exclusion Mage",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/2",
    "When this creature enters, return target creature an opponent controls to its owner's hand."
  ]

def expeditionChampion : CardDef :=
  fromOracle [
    "Expedition Champion",
    "{2}{R}",
    "Creature — Human Warrior",
    "2/3",
    "This creature gets +2/+0 as long as you control another Warrior."
  ]

def expeditionDiviner : CardDef :=
  fromOracle [
    "Expedition Diviner",
    "{3}{U}",
    "Creature — Merfolk Wizard",
    "3/2",
    "Flying",
    "As long as you control another Wizard, this creature has \"When this creature dies, draw a card.\""
  ]

def expeditionRaptor : CardDef :=
  fromOracle [
    "Expedition Raptor",
    "{3}{W}{W}",
    "Creature — Bird",
    "2/2",
    "Flying",
    "When this creature enters, support 2. (Put a +1/+1 counter on each of up to two other target creatures.)"
  ]

def expeditionSkulker : CardDef :=
  fromOracle [
    "Expedition Skulker",
    "{1}{B}",
    "Creature — Vampire Rogue",
    "2/2",
    "This creature has deathtouch as long as you control another Rogue. (Any amount of damage it deals to a creature is enough to destroy it.)"
  ]

def expendableLackey : CardDef :=
  fromOracle [
    "Expendable Lackey",
    "{U}",
    "Creature — Human Citizen",
    "1/1",
    "{1}{U}, Exile this card from your graveyard: Create a 1/1 blue Fish creature token with \"This token can't be blocked.\" Activate only as a sorcery."
  ]

def experimentalAviator : CardDef :=
  fromOracle [
    "Experimental Aviator",
    "{3}{U}{U}",
    "Creature — Human Artificer",
    "0/3",
    "Flying",
    "When this creature enters, create two 1/1 colorless Thopter artifact creature tokens with flying."
  ]

def extinguishTheLight : CardDef :=
  fromOracle [
    "Extinguish the Light",
    "{2}{B}{B}",
    "Instant",
    "Destroy target creature or planeswalker. If its mana value was 3 or less, you gain 3 life."
  ]

def eyeCollector : CardDef :=
  fromOracle [
    "Eye Collector",
    "{B}",
    "Creature — Faerie",
    "1/1",
    "Flying",
    "Whenever this creature deals combat damage to a player, each player mills a card. (Each player puts the top card of their library into their graveyard.)"
  ]

def fadingHope : CardDef :=
  fromOracle [
    "Fading Hope",
    "{U}",
    "Instant",
    "Return target creature to its owner's hand. If its mana value was 3 or less, scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def faerieSeer : CardDef :=
  fromOracle [
    "Faerie Seer",
    "{U}",
    "Creature — Faerie Wizard",
    "1/1",
    "Flying",
    "When this creature enters, scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)"
  ]

def faerieVandal : CardDef :=
  fromOracle [
    "Faerie Vandal",
    "{1}{U}",
    "Creature — Faerie Rogue",
    "1/2",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Flying",
    "Whenever you draw your second card each turn, put a +1/+1 counter on this creature."
  ]

def faithsFetters : CardDef :=
  fromOracle [
    "Faith's Fetters",
    "{3}{W}",
    "Enchantment — Aura",
    "Enchant permanent",
    "When this Aura enters, you gain 4 life.",
    "Enchanted permanent can't attack or block, and its activated abilities can't be activated unless they're mana abilities."
  ]

def faithfulPikemaster : CardDef :=
  fromOracle [
    "Faithful Pikemaster",
    "{3}{W}",
    "Creature — Rhino Monk Soldier",
    "3/4",
    "When this creature enters, scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)",
    "As long as it's your turn, this creature has first strike."
  ]

def fakeYourOwnDeath : CardDef :=
  fromOracle [
    "Fake Your Own Death",
    "{1}{B}",
    "Instant",
    "Until end of turn, target creature gets +2/+0 and gains \"When this creature dies, return it to the battlefield tapped under its owner's control and you create a Treasure token.\" (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def falkenrathCelebrants : CardDef :=
  fromOracle [
    "Falkenrath Celebrants",
    "{4}{R}",
    "Creature — Vampire",
    "4/4",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When this creature enters, create two Blood tokens. (They're artifacts with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")"
  ]

def falkenrathMarauders : CardDef :=
  fromOracle [
    "Falkenrath Marauders",
    "{3}{R}{R}",
    "Creature — Vampire Warrior",
    "2/2",
    "Flying",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)",
    "Whenever this creature deals combat damage to a player, put two +1/+1 counters on it."
  ]

def falkenrathNoble : CardDef :=
  fromOracle [
    "Falkenrath Noble",
    "{3}{B}",
    "Creature — Vampire Noble",
    "2/2",
    "Flying",
    "Whenever this creature or another creature dies, target player loses 1 life and you gain 1 life."
  ]

def fanaticalFirebrand : CardDef :=
  fromOracle [
    "Fanatical Firebrand",
    "{R}",
    "Creature — Goblin Pirate",
    "1/1",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)",
    "{T}, Sacrifice this creature: It deals 1 damage to any target."
  ]

def fathomFleetFirebrand : CardDef :=
  fromOracle [
    "Fathom Fleet Firebrand",
    "{1}{R}",
    "Creature — Human Pirate",
    "2/2",
    "{1}{R}: This creature gets +1/+0 until end of turn."
  ]

def favoredHoplite : CardDef :=
  fromOracle [
    "Favored Hoplite",
    "{W}",
    "Creature — Human Soldier",
    "1/2",
    "Heroic — Whenever you cast a spell that targets this creature, put a +1/+1 counter on this creature and prevent all damage that would be dealt to it this turn."
  ]

def favoredOfIroas : CardDef :=
  fromOracle [
    "Favored of Iroas",
    "{2}{W}",
    "Creature — Human Soldier",
    "2/2",
    "Constellation — Whenever an enchantment you control enters, this creature gains double strike until end of turn. (It deals both first-strike and regular combat damage.)"
  ]

def felidarSovereign : CardDef :=
  fromOracle [
    "Felidar Sovereign",
    "{4}{W}{W}",
    "Creature — Cat Beast",
    "4/6",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "At the beginning of your upkeep, if you have 40 or more life, you win the game."
  ]

def fencingAce : CardDef :=
  fromOracle [
    "Fencing Ace",
    "{1}{W}",
    "Creature — Human Soldier",
    "1/1",
    "Double strike (This creature deals both first-strike and regular combat damage.)"
  ]

def fiendishDuo : CardDef :=
  fromOracle [
    "Fiendish Duo",
    "{4}{R}{R}",
    "Creature — Devil",
    "5/5",
    "First strike (This creature deals combat damage before creatures without first strike.)",
    "If a source would deal damage to an opponent, it deals double that damage to that player instead."
  ]

def fierceWitchstalker : CardDef :=
  fromOracle [
    "Fierce Witchstalker",
    "{2}{G}{G}",
    "Creature — Wolf",
    "4/4",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "When this creature enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def fieryFall : CardDef :=
  fromOracle [
    "Fiery Fall",
    "{5}{R}",
    "Instant",
    "Fiery Fall deals 5 damage to target creature.",
    "Basic landcycling {1}{R} ({1}{R}, Discard this card: Search your library for a basic land card, reveal it, put it into your hand, then shuffle.)"
  ]

def filigreeAttendant : CardDef :=
  fromOracle [
    "Filigree Attendant",
    "{2}{U}{U}",
    "Artifact Creature — Homunculus",
    "*/3",
    "Flying",
    "Filigree Attendant's power is equal to the number of artifacts you control."
  ]

def fireProphecy : CardDef :=
  fromOracle [
    "Fire Prophecy",
    "{1}{R}",
    "Instant",
    "Fire Prophecy deals 3 damage to target creature. You may put a card from your hand on the bottom of your library. If you do, draw a card."
  ]

def firebrandArcher : CardDef :=
  fromOracle [
    "Firebrand Archer",
    "{1}{R}",
    "Creature — Human Archer",
    "2/1",
    "Whenever you cast a noncreature spell, this creature deals 1 damage to each opponent."
  ]

def fireshrieker : CardDef :=
  fromOracle [
    "Fireshrieker",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature has double strike. (It deals both first-strike and regular combat damage.)",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def firespitterWhelp : CardDef :=
  fromOracle [
    "Firespitter Whelp",
    "{2}{R}",
    "Creature — Dragon",
    "2/2",
    "Flying",
    "Whenever you cast a noncreature or Dragon spell, this creature deals 1 damage to each opponent."
  ]

def fissureWizard : CardDef :=
  fromOracle [
    "Fissure Wizard",
    "{1}{R}",
    "Creature — Goblin Wizard",
    "2/1",
    "When this creature enters, you may discard a card. If you do, draw a card."
  ]

def flameBlessedBolt : CardDef :=
  fromOracle [
    "Flame-Blessed Bolt",
    "{R}",
    "Instant",
    "Flame-Blessed Bolt deals 2 damage to target creature or planeswalker. If that creature or planeswalker would die this turn, exile it instead."
  ]

def flamesOfTheFirebrand : CardDef :=
  fromOracle [
    "Flames of the Firebrand",
    "{2}{R}",
    "Sorcery",
    "Flames of the Firebrand deals 3 damage divided as you choose among one, two, or three targets."
  ]

def fling : CardDef :=
  fromOracle [
    "Fling",
    "{1}{R}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice a creature.",
    "Fling deals damage equal to the sacrificed creature's power to any target."
  ]

def flutterfox : CardDef :=
  fromOracle [
    "Flutterfox",
    "{1}{W}",
    "Creature — Fox",
    "2/2",
    "As long as you control an artifact or enchantment, this creature has flying."
  ]

def forTheFamily : CardDef :=
  fromOracle [
    "For the Family",
    "{G}",
    "Instant",
    "Target creature gets +2/+2 until end of turn. If you control four or more creatures, that creature gets +4/+4 until end of turn instead."
  ]

def forgottenCave : CardDef :=
  fromOracle [
    "Forgotten Cave",
    "Land",
    "This land enters tapped.",
    "{T}: Add {R}.",
    "Cycling {R} ({R}, Discard this card: Draw a card.)"
  ]

def foulPlay : CardDef :=
  fromOracle [
    "Foul Play",
    "{1}{B}",
    "Sorcery",
    "Destroy target creature with power 2 or less. Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def fretworkColony : CardDef :=
  fromOracle [
    "Fretwork Colony",
    "{1}{B}",
    "Creature — Insect",
    "1/1",
    "This creature can't block.",
    "At the beginning of your upkeep, put a +1/+1 counter on this creature and you lose 1 life."
  ]

def frontlineHeroism : CardDef :=
  fromOracle [
    "Frontline Heroism",
    "{2}{R}",
    "Enchantment",
    "When this enchantment enters, create a 1/1 red Soldier creature token with haste.",
    "Whenever you cast a spell that targets only a single creature you control, create a 1/1 red Soldier creature token with haste, then copy that spell. The copy targets that token."
  ]

def frostTrickster : CardDef :=
  fromOracle [
    "Frost Trickster",
    "{2}{U}",
    "Creature — Bird Wizard",
    "2/2",
    "Flying",
    "When this creature enters, tap target creature an opponent controls. That creature doesn't untap during its controller's next untap step."
  ]

def fumulusTheInfestation : CardDef :=
  fromOracle [
    "Fumulus, the Infestation",
    "{3}{B}",
    "Legendary Creature — Vampire Insect",
    "2/2",
    "Flying, deathtouch",
    "Whenever a player sacrifices a nontoken creature, create a 1/1 black Insect creature token with flying.",
    "Whenever an Insect, Leech, Slug, or Worm you control attacks, defending player loses 1 life and you gain 1 life."
  ]

def fungalPlots : CardDef :=
  fromOracle [
    "Fungal Plots",
    "{1}{G}",
    "Enchantment",
    "{1}{G}, Exile a creature card from your graveyard: Create a 1/1 green Saproling creature token.",
    "Sacrifice two Saprolings: You gain 2 life and draw a card."
  ]

def furiousReprisal : CardDef :=
  fromOracle [
    "Furious Reprisal",
    "{3}{R}",
    "Sorcery",
    "Furious Reprisal deals 2 damage to each of two targets."
  ]

def fusionElemental : CardDef :=
  fromOracle [
    "Fusion Elemental",
    "{W}{U}{B}{R}{G}",
    "Creature — Elemental",
    "8/8"
  ]

def garruksPackleader : CardDef :=
  fromOracle [
    "Garruk's Packleader",
    "{4}{G}",
    "Creature — Beast",
    "4/4",
    "Whenever another creature you control with power 3 or greater enters, you may draw a card."
  ]

def garrukCallerOfBeasts : CardDef :=
  fromOracle [
    "Garruk, Caller of Beasts",
    "{4}{G}{G}",
    "Legendary Planeswalker — Garruk",
    "Loyalty: 4",
    "+1: Reveal the top five cards of your library. Put all creature cards revealed this way into your hand and the rest on the bottom of your library in any order.",
    "−3: You may put a green creature card from your hand onto the battlefield.",
    "−7: You get an emblem with \"Whenever you cast a creature spell, you may search your library for a creature card, put it onto the battlefield, then shuffle.\""
  ]

def gavonySilversmith : CardDef :=
  fromOracle [
    "Gavony Silversmith",
    "{3}{W}",
    "Creature — Human Soldier",
    "2/3",
    "When this creature enters, put a +1/+1 counter on each of up to two target creatures."
  ]

def generalKreatTheBoltbringer : CardDef :=
  fromOracle [
    "General Kreat, the Boltbringer",
    "{2}{R}",
    "Legendary Creature — Goblin Soldier",
    "2/2",
    "Whenever one or more Goblins you control attack, create a 1/1 red Goblin creature token that's tapped and attacking.",
    "Whenever another creature you control enters, General Kreat deals 1 damage to each opponent."
  ]

def generousPup : CardDef :=
  fromOracle [
    "Generous Pup",
    "{1}{W}",
    "Creature — Dog",
    "2/2",
    "Vigilance",
    "Whenever one or more +1/+1 counters are put on this creature, put a +1/+1 counter on each other creature you control. This ability triggers only once each turn."
  ]

def ghirapurGuide : CardDef :=
  fromOracle [
    "Ghirapur Guide",
    "{2}{G}",
    "Creature — Elf Scout",
    "3/2",
    "{2}{G}: Target creature you control can't be blocked by creatures with power 2 or less this turn."
  ]

def ghituEncampment : CardDef :=
  fromOracle [
    "Ghitu Encampment",
    "Land",
    "This land enters tapped.",
    "{T}: Add {R}.",
    "{1}{R}: This land becomes a 2/1 red Warrior creature with first strike until end of turn. It's still a land. (It deals combat damage before creatures without first strike.)"
  ]

def giadaFontOfHope : CardDef :=
  fromOracle [
    "Giada, Font of Hope",
    "{1}{W}",
    "Legendary Creature — Angel",
    "2/2",
    "Flying, vigilance",
    "Each other Angel you control enters with an additional +1/+1 counter on it for each Angel you already control.",
    "{T}: Add {W}. Spend this mana only to cast an Angel spell."
  ]

def giantOpportunity : CardDef :=
  fromOracle [
    "Giant Opportunity",
    "{2}{G}",
    "Sorcery",
    "You may sacrifice two Foods. If you do, create a 7/7 green Giant creature token. Otherwise, create three Food tokens. (They're artifacts with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def giftOfFangs : CardDef :=
  fromOracle [
    "Gift of Fangs",
    "{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 as long as it's a Vampire. Otherwise, it gets -2/-2."
  ]

def giftOfTheGargantuan : CardDef :=
  fromOracle [
    "Gift of the Gargantuan",
    "{2}{G}",
    "Sorcery",
    "Look at the top four cards of your library. You may reveal a creature card and/or a land card from among them and put the revealed cards into your hand. Put the rest on the bottom of your library in any order."
  ]

def gildedScuttler : CardDef :=
  fromOracle [
    "Gilded Scuttler",
    "{2}{U}",
    "Artifact Creature — Crab",
    "1/3",
    "This creature can't be blocked.",
    "When this creature enters, tap target creature an opponent controls and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def gingerbrute : CardDef :=
  fromOracle [
    "Gingerbrute",
    "{1}",
    "Artifact Creature — Food Golem",
    "1/1",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)",
    "{1}: This creature can't be blocked this turn except by creatures with haste.",
    "{2}, {T}, Sacrifice this creature: You gain 3 life."
  ]

def girdForBattle : CardDef :=
  fromOracle [
    "Gird for Battle",
    "{W}",
    "Sorcery",
    "Put a +1/+1 counter on each of up to two target creatures."
  ]

def glimmerbell : CardDef :=
  fromOracle [
    "Glimmerbell",
    "{1}{U}",
    "Creature — Elemental Jellyfish",
    "1/3",
    "Flying",
    "{1}{U}: Untap this creature."
  ]

def gloryBearers : CardDef :=
  fromOracle [
    "Glory Bearers",
    "{3}{W}",
    "Enchantment Creature — Human Cleric",
    "3/4",
    "Whenever another creature you control attacks, it gets +0/+1 until end of turn."
  ]

def gnarlidColony : CardDef :=
  fromOracle [
    "Gnarlid Colony",
    "{1}{G}",
    "Creature — Beast",
    "2/2",
    "Kicker {2}{G} (You may pay an additional {2}{G} as you cast this spell.)",
    "If this creature was kicked, it enters with two +1/+1 counters on it.",
    "Each creature you control with a +1/+1 counter on it has trample. (It can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def gnawingZombie : CardDef :=
  fromOracle [
    "Gnawing Zombie",
    "{1}{B}",
    "Creature — Zombie",
    "1/3",
    "{1}{B}, Sacrifice a creature: Target player loses 1 life and you gain 1 life."
  ]

def goForth : CardDef :=
  fromOracle [
    "Go Forth",
    "{G}",
    "Instant",
    "Choose one —",
    "• Search your library for a basic land card, reveal it, put it into your hand, then shuffle.",
    "• Target creature gets +2/+2 until end of turn."
  ]

def goblinArsonist : CardDef :=
  fromOracle [
    "Goblin Arsonist",
    "{R}",
    "Creature — Goblin Shaman",
    "1/1",
    "When this creature dies, you may have it deal 1 damage to any target."
  ]

def goblinDarkDwellers : CardDef :=
  fromOracle [
    "Goblin Dark-Dwellers",
    "{3}{R}{R}",
    "Creature — Goblin",
    "4/4",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When this creature enters, you may cast target instant or sorcery card with mana value 3 or less from your graveyard without paying its mana cost. If that spell would be put into your graveyard, exile it instead."
  ]

def goblinFireslinger : CardDef :=
  fromOracle [
    "Goblin Fireslinger",
    "{R}",
    "Creature — Goblin Warrior",
    "1/1",
    "{T}: This creature deals 1 damage to target player or planeswalker."
  ]

def goblinGoliath : CardDef :=
  fromOracle [
    "Goblin Goliath",
    "{4}{R}{R}",
    "Creature — Goblin Mutant",
    "5/4",
    "When this creature enters, create a number of 1/1 red Goblin creature tokens equal to the number of opponents you have.",
    "{3}{R}, {T}: If a source you control would deal damage to an opponent this turn, it deals double that damage to that player instead."
  ]

def goblinRabblemaster : CardDef :=
  fromOracle [
    "Goblin Rabblemaster",
    "{2}{R}",
    "Creature — Goblin Warrior",
    "2/2",
    "Other Goblin creatures you control attack each combat if able.",
    "At the beginning of combat on your turn, create a 1/1 red Goblin creature token with haste.",
    "Whenever this creature attacks, it gets +1/+0 until end of turn for each other attacking Goblin."
  ]

def goblinResearcher : CardDef :=
  fromOracle [
    "Goblin Researcher",
    "{3}{R}",
    "Creature — Goblin Wizard",
    "3/3",
    "When this creature enters, exile the top card of your library. During any turn you attacked with this creature, you may play that card."
  ]

def goblinSmuggler : CardDef :=
  fromOracle [
    "Goblin Smuggler",
    "{2}{R}",
    "Creature — Goblin Rogue",
    "2/2",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)",
    "{T}: Another target creature with power 2 or less can't be blocked this turn."
  ]

def goblinSurprise : CardDef :=
  fromOracle [
    "Goblin Surprise",
    "{2}{R}",
    "Instant",
    "Choose one —",
    "• Creatures you control get +2/+0 until end of turn.",
    "• Create two 1/1 red Goblin creature tokens."
  ]

def goblinTrailblazer : CardDef :=
  fromOracle [
    "Goblin Trailblazer",
    "{1}{R}",
    "Creature — Goblin Pirate",
    "2/1",
    "Menace (This creature can't be blocked except by two or more creatures.)"
  ]

def godsend : CardDef :=
  fromOracle [
    "Godsend",
    "{1}{W}{W}",
    "Legendary Artifact — Equipment",
    "Equipped creature gets +3/+3.",
    "Whenever equipped creature blocks or becomes blocked by one or more creatures, you may exile one of those creatures.",
    "Your opponents can't cast spells with the same name as a card exiled with Godsend.",
    "Equip {3}"
  ]

def goldenTailDisciple : CardDef :=
  fromOracle [
    "Golden-Tail Disciple",
    "{2}{W}",
    "Enchantment Creature — Fox Monk",
    "2/3",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)"
  ]

def gomaFadaVanguard : CardDef :=
  fromOracle [
    "Goma Fada Vanguard",
    "{1}{R}",
    "Creature — Human Warrior",
    "2/2",
    "Whenever this creature attacks, target creature an opponent controls with power less than or equal to the number of Warriors you control can't block this turn."
  ]

def goremand : CardDef :=
  fromOracle [
    "Goremand",
    "{4}{B}{B}",
    "Creature — Demon",
    "5/5",
    "As an additional cost to cast this spell, sacrifice a creature.",
    "Flying",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "When this creature enters, each opponent sacrifices a creature."
  ]

def gorexTheTombshell : CardDef :=
  fromOracle [
    "Gorex, the Tombshell",
    "{6}{B}{B}",
    "Legendary Creature — Zombie Turtle",
    "4/4",
    "As an additional cost to cast this spell, you may exile any number of creature cards from your graveyard. This spell costs {2} less to cast for each card exiled this way.",
    "Deathtouch",
    "Whenever Gorex attacks or dies, choose a card at random exiled with Gorex and put that card into its owner's hand."
  ]

def gorgingVulture : CardDef :=
  fromOracle [
    "Gorging Vulture",
    "{2}{B}",
    "Creature — Bird",
    "2/2",
    "Flying",
    "When this creature enters, mill four cards. You gain 1 life for each creature card milled this way. (To mill four cards, put the top four cards of your library into your graveyard.)"
  ]

def gorgonFlail : CardDef :=
  fromOracle [
    "Gorgon Flail",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1 and has deathtouch. (Any amount of damage it deals to a creature is enough to destroy that creature.)",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def gornogTheRedReaper : CardDef :=
  fromOracle [
    "Gornog, the Red Reaper",
    "{2}{R}",
    "Legendary Creature — Minotaur Warrior",
    "2/3",
    "Haste",
    "Cowards can't block Warriors.",
    "Whenever one or more Warriors you control attack a player, target creature that player controls becomes a Coward.",
    "Attacking Warriors you control get +X/+0, where X is the number of Cowards your opponents control."
  ]

def graveStrength : CardDef :=
  fromOracle [
    "Grave Strength",
    "{1}{B}",
    "Sorcery",
    "Choose target creature. Mill three cards, then put a +1/+1 counter on that creature for each creature card in your graveyard. (To mill three cards, put the top three cards of your library into your graveyard.)"
  ]

def gravebladeMarauder : CardDef :=
  fromOracle [
    "Graveblade Marauder",
    "{2}{B}",
    "Creature — Human Warrior",
    "1/4",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "Whenever this creature deals combat damage to a player, that player loses life equal to the number of creature cards in your graveyard."
  ]

def gravedigger : CardDef :=
  fromOracle [
    "Gravedigger",
    "{3}{B}",
    "Creature — Zombie",
    "2/2",
    "When this creature enters, you may return target creature card from your graveyard to your hand."
  ]

def grazingGladehart : CardDef :=
  fromOracle [
    "Grazing Gladehart",
    "{2}{G}",
    "Creature — Antelope",
    "2/2",
    "Landfall — Whenever a land you control enters, you may gain 2 life."
  ]

def greenwoodSentinel : CardDef :=
  fromOracle [
    "Greenwood Sentinel",
    "{1}{G}",
    "Creature — Elf Scout",
    "2/2",
    "Vigilance (Attacking doesn't cause this creature to tap.)"
  ]

def grimBounty : CardDef :=
  fromOracle [
    "Grim Bounty",
    "{2}{B}{B}",
    "Sorcery",
    "Destroy target creature or planeswalker. Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def groundswell : CardDef :=
  fromOracle [
    "Groundswell",
    "{G}",
    "Instant",
    "Target creature gets +2/+2 until end of turn.",
    "Landfall — If you had a land enter the battlefield under your control this turn, that creature gets +4/+4 until end of turn instead."
  ]

def guardianIdol : CardDef :=
  fromOracle [
    "Guardian Idol",
    "{2}",
    "Artifact",
    "This artifact enters tapped.",
    "{T}: Add {C}.",
    "{2}: This artifact becomes a 2/2 Golem artifact creature until end of turn."
  ]

def gustOfWind : CardDef :=
  fromOracle [
    "Gust of Wind",
    "{3}{U}",
    "Sorcery",
    "This spell costs {2} less to cast if you control a creature with flying.",
    "Return target nonland permanent you don't control to its owner's hand.",
    "Draw a card."
  ]

def harvesterOfSouls : CardDef :=
  fromOracle [
    "Harvester of Souls",
    "{4}{B}{B}",
    "Creature — Demon",
    "5/5",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "Whenever another nontoken creature dies, you may draw a card."
  ]

def hauntingFigment : CardDef :=
  fromOracle [
    "Haunting Figment",
    "{1}{U}",
    "Creature — Illusion",
    "2/1",
    "Vigilance",
    "This creature can't be blocked as long as you've cast an instant or sorcery spell this turn."
  ]

def heartsOnFire : CardDef :=
  fromOracle [
    "Hearts on Fire",
    "{1}{R}",
    "Instant",
    "One or two target creatures each get +2/+1 until end of turn."
  ]

def heartstabberMosquito : CardDef :=
  fromOracle [
    "Heartstabber Mosquito",
    "{3}{B}",
    "Creature — Insect",
    "2/2",
    "Kicker {2}{B} (You may pay an additional {2}{B} as you cast this spell.)",
    "Flying",
    "When this creature enters, if it was kicked, destroy target creature."
  ]

def heirOfTheAncientFang : CardDef :=
  fromOracle [
    "Heir of the Ancient Fang",
    "{2}{G}",
    "Creature — Snake Samurai",
    "2/3",
    "This creature enters with a +1/+1 counter on it if you control a modified creature. (Equipment, Auras you control, and counters are modifications.)"
  ]

def hellkiteWhelp : CardDef :=
  fromOracle [
    "Hellkite Whelp",
    "{4}{R}",
    "Creature — Dragon",
    "3/3",
    "Flying",
    "Whenever this creature attacks, it deals 1 damage to target creature defending player controls."
  ]

def heraldOfWar : CardDef :=
  fromOracle [
    "Herald of War",
    "{3}{W}{W}",
    "Creature — Angel",
    "3/3",
    "Flying",
    "Whenever this creature attacks, put a +1/+1 counter on it.",
    "Angel spells and Human spells you cast cost {1} less to cast for each +1/+1 counter on this creature."
  ]

def heraldOfTheSun : CardDef :=
  fromOracle [
    "Herald of the Sun",
    "{4}{W}{W}",
    "Creature — Angel",
    "4/4",
    "Flying",
    "{3}{W}: Put a +1/+1 counter on another target creature with flying."
  ]

def heroOfTheGames : CardDef :=
  fromOracle [
    "Hero of the Games",
    "{2}{R}",
    "Creature — Human Soldier",
    "3/2",
    "Whenever you cast a spell that targets this creature, creatures you control get +1/+0 until end of turn."
  ]

def hexgoldHoverwings : CardDef :=
  fromOracle [
    "Hexgold Hoverwings",
    "{3}{W}",
    "Artifact — Equipment",
    "For Mirrodin! (When this Equipment enters, create a 2/2 red Rebel creature token, then attach this to it.)",
    "Equipped creature has flying.",
    "Creatures you control that are equipped get +1/+0.",
    "Equip {2}{W}"
  ]

def highRiseSawjack : CardDef :=
  fromOracle [
    "High-Rise Sawjack",
    "{2}{G}",
    "Creature — Elf Citizen",
    "2/3",
    "Reach (This creature can block creatures with flying.)",
    "Whenever this creature blocks a creature with flying, this creature gets +2/+0 until end of turn."
  ]

def hinterlandSanctifier : CardDef :=
  fromOracle [
    "Hinterland Sanctifier",
    "{W}",
    "Creature — Rabbit Cleric",
    "1/2",
    "Whenever another creature you control enters, you gain 1 life."
  ]

def hoodedBlightfang : CardDef :=
  fromOracle [
    "Hooded Blightfang",
    "{2}{B}",
    "Creature — Snake",
    "1/4",
    "Deathtouch",
    "Whenever a creature you control with deathtouch attacks, each opponent loses 1 life and you gain 1 life.",
    "Whenever a creature you control with deathtouch deals damage to a planeswalker, destroy that planeswalker."
  ]

def howlingBanshee : CardDef :=
  fromOracle [
    "Howling Banshee",
    "{2}{B}{B}",
    "Creature — Spirit",
    "3/3",
    "Flying",
    "When this creature enters, each player loses 3 life."
  ]

def hungryMegasloth : CardDef :=
  fromOracle [
    "Hungry Megasloth",
    "{2}{G}",
    "Creature — Sloth Beast",
    "3/3",
    "Reach (This creature can block creatures with flying.)",
    "{2}, {T}: Put a +1/+1 counter on this creature."
  ]

def huntersEdge : CardDef :=
  fromOracle [
    "Hunter's Edge",
    "{3}{G}",
    "Sorcery",
    "Put a +1/+1 counter on target creature you control. Then that creature deals damage equal to its power to target creature you don't control."
  ]

def hurskaSweetTooth : CardDef :=
  fromOracle [
    "Hurska Sweet-Tooth",
    "{2}{G}",
    "Legendary Creature — Bear",
    "3/3",
    "Whenever Hurska attacks, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Whenever you gain life, you may pay {G/W}. When you do, target creature gets +X/+X until end of turn, where X is the amount of life you gained."
  ]

def impeccableTiming : CardDef :=
  fromOracle [
    "Impeccable Timing",
    "{1}{W}",
    "Instant",
    "Impeccable Timing deals 3 damage to target attacking or blocking creature."
  ]

def incorrigibleYouths : CardDef :=
  fromOracle [
    "Incorrigible Youths",
    "{3}{R}{R}",
    "Creature — Vampire",
    "4/3",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)",
    "Madness {2}{R} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def indomitableWill : CardDef :=
  fromOracle [
    "Indomitable Will",
    "{1}{W}",
    "Enchantment — Aura",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Enchant creature",
    "Enchanted creature gets +1/+2."
  ]

def infuriate : CardDef :=
  fromOracle [
    "Infuriate",
    "{R}",
    "Instant",
    "Target creature gets +3/+2 until end of turn."
  ]

def ingeniousLeonin : CardDef :=
  fromOracle [
    "Ingenious Leonin",
    "{4}{W}",
    "Creature — Cat Soldier",
    "4/4",
    "{3}{W}: Put a +1/+1 counter on another target attacking creature you control. If that creature is a Cat, it gains first strike until end of turn. (It deals combat damage before creatures without first strike.)"
  ]

def insatiableAppetite : CardDef :=
  fromOracle [
    "Insatiable Appetite",
    "{1}{G}",
    "Instant",
    "You may sacrifice a Food. If you do, target creature gets +5/+5 until end of turn. Otherwise, that creature gets +3/+3 until end of turn."
  ]

def insolentNeonate : CardDef :=
  fromOracle [
    "Insolent Neonate",
    "{R}",
    "Creature — Vampire",
    "1/1",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Discard a card, Sacrifice this creature: Draw a card."
  ]

def inspiringOverseer : CardDef :=
  fromOracle [
    "Inspiring Overseer",
    "{2}{W}",
    "Creature — Angel Cleric",
    "2/1",
    "Flying",
    "When this creature enters, you gain 1 life and draw a card."
  ]

def invigoratedRampage : CardDef :=
  fromOracle [
    "Invigorated Rampage",
    "{1}{R}",
    "Instant",
    "Choose one —",
    "• Target creature gets +4/+0 and gains trample until end of turn.",
    "• Two target creatures each get +2/+0 and gain trample until end of turn."
  ]

def invigoratingSurge : CardDef :=
  fromOracle [
    "Invigorating Surge",
    "{2}{G}",
    "Instant",
    "Put a +1/+1 counter on target creature you control, then double the number of +1/+1 counters on that creature."
  ]

def ipnuRivulet : CardDef :=
  fromOracle [
    "Ipnu Rivulet",
    "Land — Desert",
    "{T}: Add {C}.",
    "{T}, Pay 1 life: Add {U}.",
    "{1}{U}, {T}, Sacrifice a Desert: Target player mills four cards. (They put the top four cards of their library into their graveyard.)"
  ]

def isarethTheAwakener : CardDef :=
  fromOracle [
    "Isareth the Awakener",
    "{1}{B}{B}",
    "Legendary Creature — Human Wizard",
    "3/3",
    "Deathtouch",
    "Whenever Isareth attacks, you may pay {X}. When you do, return target creature card with mana value X from your graveyard to the battlefield with a corpse counter on it. If that creature would leave the battlefield, exile it instead of putting it anywhere else."
  ]

def ivoraInsatiableHeir : CardDef :=
  fromOracle [
    "Ivora, Insatiable Heir",
    "{1}{R}",
    "Legendary Creature — Vampire Warrior",
    "1/1",
    "Trample",
    "When Ivora enters and whenever it deals combat damage to a player, create a Blood token. (It's an artifact with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")",
    "Whenever you discard a card, put a +1/+1 counter on Ivora."
  ]

def ivyLaneDenizen : CardDef :=
  fromOracle [
    "Ivy Lane Denizen",
    "{3}{G}",
    "Creature — Elf Warrior",
    "2/3",
    "Whenever another green creature you control enters, put a +1/+1 counter on target creature."
  ]

def ixallisDiviner : CardDef :=
  fromOracle [
    "Ixalli's Diviner",
    "{1}{G}",
    "Creature — Human Druid",
    "0/3",
    "When this creature enters, it explores. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on this creature, then put the card back or put it into your graveyard.)"
  ]

def jadelightRanger : CardDef :=
  fromOracle [
    "Jadelight Ranger",
    "{1}{G}{G}",
    "Creature — Merfolk Scout Ranger",
    "2/1",
    "When this creature enters, it explores, then it explores again. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on this creature, then put the card back or put it into your graveyard. Then repeat this process.)"
  ]

def jayasFirenado : CardDef :=
  fromOracle [
    "Jaya's Firenado",
    "{4}{R}",
    "Sorcery",
    "Jaya's Firenado deals 5 damage to target creature or planeswalker. Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def jiangYangguWildcrafter : CardDef :=
  fromOracle [
    "Jiang Yanggu, Wildcrafter",
    "{2}{G}",
    "Legendary Planeswalker — Yanggu",
    "Loyalty: 3",
    "Each creature you control with a +1/+1 counter on it has \"{T}: Add one mana of any color.\"",
    "−1: Put a +1/+1 counter on target creature."
  ]

def jubilantMascot : CardDef :=
  fromOracle [
    "Jubilant Mascot",
    "{2}{W}",
    "Creature — Homunculus",
    "1/1",
    "At the beginning of combat on your turn, you may pay {3}{W}. If you do, support 2. (Put a +1/+1 counter on each of up to two other target creatures.)"
  ]

def jungleDelver : CardDef :=
  fromOracle [
    "Jungle Delver",
    "{G}",
    "Creature — Merfolk Warrior",
    "1/1",
    "{3}{G}: Put a +1/+1 counter on this creature."
  ]

def kabiraCrossroads : CardDef :=
  fromOracle [
    "Kabira Crossroads",
    "Land",
    "This land enters tapped.",
    "When this land enters, you gain 2 life.",
    "{T}: Add {W}."
  ]

def kapshoKitefins : CardDef :=
  fromOracle [
    "Kapsho Kitefins",
    "{4}{U}{U}",
    "Creature — Fish",
    "3/3",
    "Flying",
    "Whenever this creature or another creature you control enters, tap target creature an opponent controls."
  ]

def karganIntimidator : CardDef :=
  fromOracle [
    "Kargan Intimidator",
    "{1}{R}",
    "Creature — Human Warrior",
    "3/1",
    "Cowards can't block Warriors.",
    "{1}: Choose one that hasn't been chosen this turn —",
    "• This creature gets +1/+1 until end of turn.",
    "• Target creature becomes a Coward until end of turn.",
    "• Target Warrior gains trample until end of turn."
  ]

def kazanduNectarpot : CardDef :=
  fromOracle [
    "Kazandu Nectarpot",
    "{1}{G}",
    "Creature — Insect",
    "1/3",
    "Landfall — Whenever a land you control enters, you gain 1 life."
  ]

def kazanduStomper : CardDef :=
  fromOracle [
    "Kazandu Stomper",
    "{5}{G}",
    "Creature — Beast",
    "6/5",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "When this creature enters, return up to two lands you control to their owner's hand."
  ]

def keldonRaider : CardDef :=
  fromOracle [
    "Keldon Raider",
    "{2}{R}{R}",
    "Creature — Human Warrior",
    "4/3",
    "When this creature enters, you may discard a card. If you do, draw a card."
  ]

def killingGlare : CardDef :=
  fromOracle [
    "Killing Glare",
    "{X}{B}",
    "Instant",
    "Destroy target creature with power X or less."
  ]

def kilnFiend : CardDef :=
  fromOracle [
    "Kiln Fiend",
    "{1}{R}",
    "Creature — Elemental Beast",
    "1/2",
    "Whenever you cast an instant or sorcery spell, this creature gets +3/+0 until end of turn."
  ]

def kindledFury : CardDef :=
  fromOracle [
    "Kindled Fury",
    "{R}",
    "Instant",
    "Target creature gets +1/+0 and gains first strike until end of turn. (It deals combat damage before creatures without first strike.)"
  ]

def kingOfThePride : CardDef :=
  fromOracle [
    "King of the Pride",
    "{2}{W}",
    "Creature — Cat",
    "2/1",
    "Other Cats you control get +2/+1."
  ]

def kodamaOfTheWestTree : CardDef :=
  fromOracle [
    "Kodama of the West Tree",
    "{2}{G}",
    "Legendary Creature — Spirit",
    "3/3",
    "Reach",
    "Modified creatures you control have trample. (Equipment, Auras you control, and counters are modifications.)",
    "Whenever a modified creature you control deals combat damage to a player, search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def komasFaithful : CardDef :=
  fromOracle [
    "Koma's Faithful",
    "{2}{B}",
    "Creature — Elf Cleric",
    "3/1",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "When this creature dies, each player mills three cards. (They each put the top three cards of their library into their graveyard.)"
  ]

def krenkosCommand : CardDef :=
  fromOracle [
    "Krenko's Command",
    "{1}{R}",
    "Sorcery",
    "Create two 1/1 red Goblin creature tokens."
  ]

def krenkoTinStreetKingpin : CardDef :=
  fromOracle [
    "Krenko, Tin Street Kingpin",
    "{2}{R}",
    "Legendary Creature — Goblin",
    "1/2",
    "Whenever Krenko attacks, put a +1/+1 counter on it, then create a number of 1/1 red Goblin creature tokens equal to Krenko's power."
  ]

def krosanTusker : CardDef :=
  fromOracle [
    "Krosan Tusker",
    "{5}{G}{G}",
    "Creature — Boar Beast",
    "6/5",
    "Cycling {2}{G} ({2}{G}, Discard this card: Draw a card.)",
    "When you cycle this card, you may search your library for a basic land card, reveal that card, put it into your hand, then shuffle. (Do this before you draw.)"
  ]

def krovikanMist : CardDef :=
  fromOracle [
    "Krovikan Mist",
    "{1}{U}",
    "Creature — Illusion",
    "*/*",
    "Flying",
    "Krovikan Mist's power and toughness are each equal to the number of Illusions on the battlefield."
  ]

def kruinStriker : CardDef :=
  fromOracle [
    "Kruin Striker",
    "{1}{R}",
    "Creature — Human Warrior",
    "2/1",
    "Whenever another creature you control enters, this creature gets +1/+0 and gains trample until end of turn. (It can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def kujarSeedsculptor : CardDef :=
  fromOracle [
    "Kujar Seedsculptor",
    "{1}{G}",
    "Creature — Elf Druid",
    "1/2",
    "When this creature enters, put a +1/+1 counter on target creature you control."
  ]

def latNamAdept : CardDef :=
  fromOracle [
    "Lat-Nam Adept",
    "{3}{U}",
    "Creature — Human Wizard",
    "3/3",
    "Whenever you draw your second card each turn, put a +1/+1 counter on this creature."
  ]

def leoninScimitar : CardDef :=
  fromOracle [
    "Leonin Scimitar",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def leoninVanguard : CardDef :=
  fromOracle [
    "Leonin Vanguard",
    "{W}",
    "Creature — Cat Soldier",
    "1/1",
    "At the beginning of combat on your turn, if you control three or more creatures, this creature gets +1/+1 until end of turn and you gain 1 life."
  ]

def leoninOfTheLostPride : CardDef :=
  fromOracle [
    "Leonin of the Lost Pride",
    "{1}{W}",
    "Creature — Cat Warrior",
    "3/1",
    "When this creature dies, exile target card from an opponent's graveyard."
  ]

def lightOfHope : CardDef :=
  fromOracle [
    "Light of Hope",
    "{W}",
    "Instant",
    "Choose one —",
    "• You gain 4 life.",
    "• Destroy target enchantment.",
    "• Put a +1/+1 counter on target creature."
  ]

def lightOfTheLegion : CardDef :=
  fromOracle [
    "Light of the Legion",
    "{4}{W}{W}",
    "Creature — Angel",
    "5/5",
    "Flying",
    "Mentor (Whenever this creature attacks, put a +1/+1 counter on target attacking creature with lesser power.)",
    "When this creature dies, put a +1/+1 counter on each white creature you control."
  ]

def lightTheWay : CardDef :=
  fromOracle [
    "Light the Way",
    "{W}",
    "Instant",
    "Choose one —",
    "• Put a +1/+1 counter on target creature or Vehicle. Untap it.",
    "• Return target permanent you control to its owner's hand."
  ]

def lightwalker : CardDef :=
  fromOracle [
    "Lightwalker",
    "{1}{W}",
    "Creature — Human Warrior",
    "2/1",
    "This creature has flying as long as it has a +1/+1 counter on it."
  ]

def llanowarVisionary : CardDef :=
  fromOracle [
    "Llanowar Visionary",
    "{2}{G}",
    "Creature — Elf Druid",
    "2/2",
    "When this creature enters, draw a card.",
    "{T}: Add {G}."
  ]

def lockedInTheCemetery : CardDef :=
  fromOracle [
    "Locked in the Cemetery",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, if there are five or more cards in your graveyard, tap enchanted creature.",
    "Enchanted creature doesn't untap during its controller's untap step."
  ]

def lordOfTheUnreal : CardDef :=
  fromOracle [
    "Lord of the Unreal",
    "{U}{U}",
    "Creature — Human Wizard",
    "2/2",
    "Illusion creatures you control get +1/+1 and have hexproof. (They can't be the targets of spells or abilities your opponents control.)"
  ]

def maceOfTheValiant : CardDef :=
  fromOracle [
    "Mace of the Valiant",
    "{2}{W}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1 for each charge counter on this Equipment and has vigilance. (Attacking doesn't cause it to tap.)",
    "Whenever a creature you control enters, put a charge counter on this Equipment.",
    "Equip {3}"
  ]

def maelstromColossus : CardDef :=
  fromOracle [
    "Maelstrom Colossus",
    "{8}",
    "Artifact Creature — Golem",
    "7/7",
    "Cascade (When you cast this spell, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order.)"
  ]

def majesticMetamorphosis : CardDef :=
  fromOracle [
    "Majestic Metamorphosis",
    "{2}{U}",
    "Instant",
    "Until end of turn, target artifact or creature becomes a 4/4 Angel artifact creature and gains flying.",
    "Draw a card."
  ]

def makeAStand : CardDef :=
  fromOracle [
    "Make a Stand",
    "{2}{W}",
    "Instant",
    "Creatures you control get +1/+0 and gain indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy them.)"
  ]

def malcatorsWatcher : CardDef :=
  fromOracle [
    "Malcator's Watcher",
    "{1}{U}",
    "Artifact Creature — Phyrexian Drone",
    "1/1",
    "Flying, vigilance",
    "When this creature dies, draw a card."
  ]

def malfunction : CardDef :=
  fromOracle [
    "Malfunction",
    "{3}{U}",
    "Enchantment — Aura",
    "Enchant artifact or creature",
    "When this Aura enters, tap enchanted permanent.",
    "Enchanted permanent doesn't untap during its controller's untap step."
  ]

def maraleafRider : CardDef :=
  fromOracle [
    "Maraleaf Rider",
    "{1}{G}",
    "Creature — Elf Knight",
    "3/1",
    "Sacrifice a Food: Target creature blocks this creature this turn if able."
  ]

def markovBlademaster : CardDef :=
  fromOracle [
    "Markov Blademaster",
    "{1}{R}{R}",
    "Creature — Vampire Warrior",
    "1/1",
    "Double strike (This creature deals both first-strike and regular combat damage.)",
    "Whenever this creature deals combat damage to a player, put a +1/+1 counter on it."
  ]

def markovEnforcer : CardDef :=
  fromOracle [
    "Markov Enforcer",
    "{4}{R}{R}",
    "Creature — Vampire Soldier",
    "6/6",
    "Whenever this creature or another Vampire you control enters, this creature fights up to one target creature an opponent controls.",
    "Whenever a creature dealt damage by this creature this turn dies, create a Blood token. (It's an artifact with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")"
  ]

def markovRetribution : CardDef :=
  fromOracle [
    "Markov Retribution",
    "{2}{R}",
    "Sorcery",
    "Choose one or both —",
    "• Creatures you control get +1/+0 until end of turn.",
    "• Target Vampire you control deals damage equal to its power to another target creature."
  ]

def markovWarlord : CardDef :=
  fromOracle [
    "Markov Warlord",
    "{5}{R}",
    "Creature — Vampire Warrior",
    "4/4",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)",
    "When this creature enters, up to two target creatures can't block this turn."
  ]

def marwynTheNurturer : CardDef :=
  fromOracle [
    "Marwyn, the Nurturer",
    "{2}{G}",
    "Legendary Creature — Elf Druid",
    "1/1",
    "Whenever another Elf you control enters, put a +1/+1 counter on Marwyn.",
    "{T}: Add an amount of {G} equal to Marwyn's power."
  ]

def maskedBlackguard : CardDef :=
  fromOracle [
    "Masked Blackguard",
    "{1}{B}",
    "Creature — Human Rogue",
    "2/1",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "{2}{B}: This creature gets +1/+1 until end of turn."
  ]

def maulOfTheSkyclaves : CardDef :=
  fromOracle [
    "Maul of the Skyclaves",
    "{2}{W}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature gets +2/+2 and has flying and first strike.(It deals combat damage before creatures without first strike.)",
    "Equip {2}{W}{W}"
  ]

def memorialToGenius : CardDef :=
  fromOracle [
    "Memorial to Genius",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U}.",
    "{4}{U}, {T}, Sacrifice this land: Draw two cards."
  ]

def memorialToGlory : CardDef :=
  fromOracle [
    "Memorial to Glory",
    "Land",
    "This land enters tapped.",
    "{T}: Add {W}.",
    "{3}{W}, {T}, Sacrifice this land: Create two 1/1 white Soldier creature tokens."
  ]

def merfolkBranchwalker : CardDef :=
  fromOracle [
    "Merfolk Branchwalker",
    "{1}{G}",
    "Creature — Merfolk Scout",
    "2/1",
    "When this creature enters, it explores. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on this creature, then put the card back or put it into your graveyard.)"
  ]

def merfolkPupil : CardDef :=
  fromOracle [
    "Merfolk Pupil",
    "{1}{U}",
    "Creature — Merfolk Wizard",
    "1/1",
    "When this creature enters, draw a card, then discard a card.",
    "{1}{U}, Exile this card from your graveyard: Draw a card, then discard a card."
  ]

def mesaUnicorn : CardDef :=
  fromOracle [
    "Mesa Unicorn",
    "{1}{W}",
    "Creature — Unicorn",
    "2/2",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)"
  ]

def metalspinnersPuzzleknot : CardDef :=
  fromOracle [
    "Metalspinner's Puzzleknot",
    "{2}",
    "Artifact",
    "When this artifact enters, you draw a card and you lose 1 life.",
    "{2}{B}, Sacrifice this artifact: You draw a card and you lose 1 life."
  ]

def midnightAssassin : CardDef :=
  fromOracle [
    "Midnight Assassin",
    "{2}{B}",
    "Creature — Vampire Assassin",
    "1/2",
    "Flying",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)"
  ]

def mightOfTheMasses : CardDef :=
  fromOracle [
    "Might of the Masses",
    "{G}",
    "Instant",
    "Target creature gets +1/+1 until end of turn for each creature you control."
  ]

def militantInquisitor : CardDef :=
  fromOracle [
    "Militant Inquisitor",
    "{2}{W}",
    "Creature — Human Cleric",
    "2/3",
    "This creature gets +1/+0 for each Equipment you control."
  ]

def minotaurSureshot : CardDef :=
  fromOracle [
    "Minotaur Sureshot",
    "{2}{R}",
    "Creature — Minotaur Archer",
    "2/3",
    "Reach (This creature can block creatures with flying.)",
    "{1}{R}: This creature gets +1/+0 until end of turn."
  ]

def mirranBardiche : CardDef :=
  fromOracle [
    "Mirran Bardiche",
    "{4}{W}",
    "Artifact — Equipment",
    "For Mirrodin! (When this Equipment enters, create a 2/2 red Rebel creature token, then attach this to it.)",
    "Equipped creature gets +2/+1 and has vigilance.",
    "Equip {3}{W} ({3}{W}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def moanOfTheUnhallowed : CardDef :=
  fromOracle [
    "Moan of the Unhallowed",
    "{2}{B}{B}",
    "Sorcery",
    "Create two 2/2 black Zombie creature tokens.",
    "Flashback {5}{B}{B} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def moggFlunkies : CardDef :=
  fromOracle [
    "Mogg Flunkies",
    "{1}{R}",
    "Creature — Goblin",
    "3/3",
    "This creature can't attack or block alone."
  ]

def momentOfCraving : CardDef :=
  fromOracle [
    "Moment of Craving",
    "{1}{B}",
    "Instant",
    "Target creature gets -2/-2 until end of turn. You gain 2 life."
  ]

def momentOfHeroism : CardDef :=
  fromOracle [
    "Moment of Heroism",
    "{1}{W}",
    "Instant",
    "Target creature gets +2/+2 and gains lifelink until end of turn. (Damage dealt by the creature also causes its controller to gain that much life.)"
  ]

def momentOfTriumph : CardDef :=
  fromOracle [
    "Moment of Triumph",
    "{W}",
    "Instant",
    "Target creature gets +2/+2 until end of turn. You gain 2 life."
  ]

def moodmarkPainter : CardDef :=
  fromOracle [
    "Moodmark Painter",
    "{2}{B}{B}",
    "Creature — Human Shaman",
    "2/3",
    "Undergrowth — When this creature enters, target creature gains menace and gets +X/+0 until end of turn, where X is the number of creature cards in your graveyard. (It can't be blocked except by two or more creatures.)"
  ]

def moonCircuitHacker : CardDef :=
  fromOracle [
    "Moon-Circuit Hacker",
    "{1}{U}",
    "Enchantment Creature — Human Ninja",
    "2/1",
    "Ninjutsu {U} ({U}, Return an unblocked attacker you control to hand: Put this card onto the battlefield from your hand tapped and attacking.)",
    "Whenever this creature deals combat damage to a player, you may draw a card. If you do, discard a card unless this creature entered this turn."
  ]

def moonsnareSpecialist : CardDef :=
  fromOracle [
    "Moonsnare Specialist",
    "{3}{U}",
    "Creature — Human Ninja",
    "2/2",
    "Ninjutsu {2}{U} ({2}{U}, Return an unblocked attacker you control to hand: Put this card onto the battlefield from your hand tapped and attacking.)",
    "When this creature enters, return up to one target creature to its owner's hand."
  ]

def morkrutBehemoth : CardDef :=
  fromOracle [
    "Morkrut Behemoth",
    "{4}{B}",
    "Creature — Zombie Giant",
    "7/6",
    "As an additional cost to cast this spell, sacrifice a creature or pay {1}{B}.",
    "Menace (This creature can't be blocked except by two or more creatures.)"
  ]

def morkrutNecropod : CardDef :=
  fromOracle [
    "Morkrut Necropod",
    "{5}{B}",
    "Creature — Slug Horror",
    "7/7",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever this creature attacks or blocks, sacrifice another creature or land."
  ]

def mowuLoyalCompanion : CardDef :=
  fromOracle [
    "Mowu, Loyal Companion",
    "{3}{G}",
    "Legendary Creature — Dog",
    "3/3",
    "Vigilance, trample",
    "If one or more +1/+1 counters would be put on Mowu, that many plus one +1/+1 counters are put on it instead."
  ]

def muYanlingSkyDancer : CardDef :=
  fromOracle [
    "Mu Yanling, Sky Dancer",
    "{1}{U}{U}",
    "Legendary Planeswalker — Yanling",
    "Loyalty: 2",
    "+2: Until your next turn, up to one target creature gets -2/-0 and loses flying.",
    "−3: Create a 4/4 blue Elemental Bird creature token with flying.",
    "−8: You get an emblem with \"Islands you control have '{T}: Draw a card.'\""
  ]

def murasaRanger : CardDef :=
  fromOracle [
    "Murasa Ranger",
    "{3}{G}",
    "Creature — Human Warrior Ranger",
    "3/3",
    "Landfall — Whenever a land you control enters, you may pay {3}{G}. If you do, put two +1/+1 counters on this creature."
  ]

def murder : CardDef :=
  fromOracle [
    "Murder",
    "{1}{B}{B}",
    "Instant",
    "Destroy target creature."
  ]

def museDrake : CardDef :=
  fromOracle [
    "Muse Drake",
    "{3}{U}",
    "Creature — Drake",
    "1/3",
    "Flying",
    "When this creature enters, draw a card."
  ]

def myrEnforcer : CardDef :=
  fromOracle [
    "Myr Enforcer",
    "{7}",
    "Artifact Creature — Myr",
    "4/4",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)"
  ]

def mysticSkyfish : CardDef :=
  fromOracle [
    "Mystic Skyfish",
    "{2}{U}",
    "Creature — Fish",
    "3/1",
    "Whenever you draw your second card each turn, this creature gains flying until end of turn."
  ]

def nabanDeanOfIteration : CardDef :=
  fromOracle [
    "Naban, Dean of Iteration",
    "{1}{U}",
    "Legendary Creature — Human Wizard",
    "2/1",
    "If a Wizard you control entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

def nadirKraken : CardDef :=
  fromOracle [
    "Nadir Kraken",
    "{1}{U}{U}",
    "Creature — Kraken",
    "2/3",
    "Whenever you draw a card, you may pay {1}. If you do, put a +1/+1 counter on this creature and create a 1/1 blue Tentacle creature token."
  ]

def naiadOfHiddenCoves : CardDef :=
  fromOracle [
    "Naiad of Hidden Coves",
    "{2}{U}",
    "Enchantment Creature — Nymph",
    "2/3",
    "During turns other than yours, spells you cast cost {1} less to cast."
  ]

def nantukoHusk : CardDef :=
  fromOracle [
    "Nantuko Husk",
    "{2}{B}",
    "Creature — Zombie Insect",
    "2/2",
    "Sacrifice a creature: This creature gets +2/+2 until end of turn."
  ]

def nazarTheVelvetFang : CardDef :=
  fromOracle [
    "Nazar, the Velvet Fang",
    "{3}{B}",
    "Legendary Creature — Vampire Warlock",
    "3/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever you gain life, put a feeding counter on Nazar.",
    "Whenever Nazar attacks, you may remove three feeding counters from it. If you do, you draw three cards and you lose 3 life."
  ]

def necropolisRegent : CardDef :=
  fromOracle [
    "Necropolis Regent",
    "{3}{B}{B}{B}",
    "Creature — Vampire",
    "6/5",
    "Flying",
    "Whenever a creature you control deals combat damage to a player, put that many +1/+1 counters on it."
  ]

def necroticWound : CardDef :=
  fromOracle [
    "Necrotic Wound",
    "{B}",
    "Instant",
    "Undergrowth — Target creature gets -X/-X until end of turn, where X is the number of creature cards in your graveyard. If that creature would die this turn, exile it instead."
  ]

def neerdivDeviousDiver : CardDef :=
  fromOracle [
    "Neerdiv, Devious Diver",
    "{2}{U}",
    "Legendary Creature — Merfolk Rogue",
    "2/2",
    "Whenever Neerdiv becomes tapped, target player mills cards equal to its power.",
    "Whenever you cast a spell from your graveyard or activate an ability of a card in your graveyard, draw a card and put a +1/+1 counter on Neerdiv."
  ]

def nefCropEntangler : CardDef :=
  fromOracle [
    "Nef-Crop Entangler",
    "{1}{R}",
    "Creature — Human Warrior",
    "2/1",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "You may exert this creature as it attacks. When you do, it gets +1/+2 until end of turn. (An exerted creature won't untap during your next untap step.)"
  ]

def networkDisruptor : CardDef :=
  fromOracle [
    "Network Disruptor",
    "{U}",
    "Artifact Creature — Moonfolk Rogue",
    "1/1",
    "Flying",
    "When this creature enters, tap target permanent."
  ]

def nightveilSprite : CardDef :=
  fromOracle [
    "Nightveil Sprite",
    "{1}{U}",
    "Creature — Faerie Rogue",
    "1/2",
    "Flying",
    "Whenever this creature attacks, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def ninjaOfTheDeepHours : CardDef :=
  fromOracle [
    "Ninja of the Deep Hours",
    "{3}{U}",
    "Creature — Human Ninja",
    "2/2",
    "Ninjutsu {1}{U} ({1}{U}, Return an unblocked attacker you control to hand: Put this card onto the battlefield from your hand tapped and attacking.)",
    "Whenever this creature deals combat damage to a player, you may draw a card."
  ]

def nullpriestOfOblivion : CardDef :=
  fromOracle [
    "Nullpriest of Oblivion",
    "{1}{B}",
    "Creature — Vampire Cleric",
    "2/1",
    "Kicker {3}{B} (You may pay an additional {3}{B} as you cast this spell.)",
    "Lifelink",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When this creature enters, if it was kicked, return target creature card from your graveyard to the battlefield."
  ]

def nykthosParagon : CardDef :=
  fromOracle [
    "Nykthos Paragon",
    "{4}{W}{W}",
    "Enchantment Creature — Human Soldier",
    "4/6",
    "Whenever you gain life, you may put that many +1/+1 counters on each creature you control. Do this only once each turn."
  ]

def obstinateBaloth : CardDef :=
  fromOracle [
    "Obstinate Baloth",
    "{2}{G}{G}",
    "Creature — Beast",
    "4/4",
    "When this creature enters, you gain 4 life.",
    "If a spell or ability an opponent controls causes you to discard this card, put it onto the battlefield instead of putting it into your graveyard."
  ]

def ojutaiExemplars : CardDef :=
  fromOracle [
    "Ojutai Exemplars",
    "{2}{W}{W}",
    "Creature — Human Monk",
    "4/4",
    "Whenever you cast a noncreature spell, choose one —",
    "• Tap target creature.",
    "• This creature gains first strike and lifelink until end of turn.",
    "• Exile this creature, then return it to the battlefield tapped under its owner's control."
  ]

def omenOfTheSea : CardDef :=
  fromOracle [
    "Omen of the Sea",
    "{1}{U}",
    "Enchantment",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "When this enchantment enters, scry 2, then draw a card.",
    "{2}{U}, Sacrifice this enchantment: Scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)"
  ]

def oneirophage : CardDef :=
  fromOracle [
    "Oneirophage",
    "{3}{U}",
    "Creature — Squid Illusion",
    "1/2",
    "Flying",
    "Whenever you draw a card, put a +1/+1 counter on this creature."
  ]

def openFire : CardDef :=
  fromOracle [
    "Open Fire",
    "{2}{R}",
    "Instant",
    "Open Fire deals 3 damage to any target."
  ]

def opportunity : CardDef :=
  fromOracle [
    "Opportunity",
    "{4}{U}{U}",
    "Instant",
    "Target player draws four cards."
  ]

def oranRiefOoze : CardDef :=
  fromOracle [
    "Oran-Rief Ooze",
    "{2}{G}",
    "Creature — Ooze",
    "2/2",
    "When this creature enters, put a +1/+1 counter on target creature you control.",
    "Whenever this creature attacks, put a +1/+1 counter on each attacking creature with a +1/+1 counter on it."
  ]

def orchardStrider : CardDef :=
  fromOracle [
    "Orchard Strider",
    "{4}{G}{G}",
    "Creature — Treefolk",
    "6/4",
    "When this creature enters, create two Food tokens. (They're artifacts with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Basic landcycling {1}{G} ({1}{G}, Discard this card: Search your library for a basic land card, reveal it, put it into your hand, then shuffle.)"
  ]

def organHoarder : CardDef :=
  fromOracle [
    "Organ Hoarder",
    "{3}{U}",
    "Creature — Zombie",
    "3/2",
    "When this creature enters, look at the top three cards of your library, then put one of them into your hand and the rest into your graveyard."
  ]

def orochiMergeKeeper : CardDef :=
  fromOracle [
    "Orochi Merge-Keeper",
    "{1}{G}",
    "Creature — Snake Druid",
    "1/1",
    "{T}: Add {G}.",
    "As long as this creature is modified, it has \"{T}: Add {G}{G}.\" (Equipment, Auras you control, and counters are modifications.)"
  ]

def outflank : CardDef :=
  fromOracle [
    "Outflank",
    "{W}",
    "Instant",
    "Outflank deals damage to target attacking or blocking creature equal to the number of creatures you control."
  ]

def overcome : CardDef :=
  fromOracle [
    "Overcome",
    "{3}{G}{G}",
    "Sorcery",
    "Creatures you control get +2/+2 and gain trample until end of turn. (Each of those creatures can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def overflowingInsight : CardDef :=
  fromOracle [
    "Overflowing Insight",
    "{4}{U}{U}{U}",
    "Sorcery",
    "Target player draws seven cards."
  ]

def overwhelm : CardDef :=
  fromOracle [
    "Overwhelm",
    "{5}{G}{G}",
    "Sorcery",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Creatures you control get +3/+3 until end of turn."
  ]

def owlFamiliar : CardDef :=
  fromOracle [
    "Owl Familiar",
    "{1}{U}",
    "Creature — Bird",
    "1/1",
    "Flying",
    "When this creature enters, draw a card, then discard a card."
  ]

def ozoxTheClatteringKing : CardDef :=
  fromOracle [
    "Ozox, the Clattering King",
    "{2}{B}",
    "Legendary Creature — Skeleton Noble",
    "3/2",
    "Ozox can't block.",
    "When Ozox dies, create Jumblebones, a legendary 2/1 black Skeleton creature token with \"Jumblebones can't block\" and \"When Jumblebones leaves the battlefield, return target card named Ozox, the Clattering King from your graveyard to your hand.\""
  ]

def padeemConsulOfInnovation : CardDef :=
  fromOracle [
    "Padeem, Consul of Innovation",
    "{3}{U}",
    "Legendary Creature — Vedalken Artificer",
    "1/4",
    "Artifacts you control have hexproof. (They can't be the targets of spells or abilities your opponents control.)",
    "At the beginning of your upkeep, if you control the artifact with the greatest mana value or tied for the greatest mana value, draw a card."
  ]

def paladinOfTheBloodstained : CardDef :=
  fromOracle [
    "Paladin of the Bloodstained",
    "{3}{W}",
    "Creature — Vampire Knight",
    "3/2",
    "When this creature enters, create a 1/1 white Vampire creature token with lifelink."
  ]

def parhelionPatrol : CardDef :=
  fromOracle [
    "Parhelion Patrol",
    "{3}{W}",
    "Creature — Human Knight",
    "2/3",
    "Flying",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "Mentor (Whenever this creature attacks, put a +1/+1 counter on target attacking creature with lesser power.)"
  ]

def patchworkAutomaton : CardDef :=
  fromOracle [
    "Patchwork Automaton",
    "{2}",
    "Artifact Creature — Construct",
    "1/1",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "Whenever you cast an artifact spell, put a +1/+1 counter on this creature."
  ]

def pathmakerInitiate : CardDef :=
  fromOracle [
    "Pathmaker Initiate",
    "{1}{R}",
    "Creature — Human Wizard",
    "2/1",
    "{T}: Target creature with power 2 or less can't be blocked this turn."
  ]

def patronOfTheValiant : CardDef :=
  fromOracle [
    "Patron of the Valiant",
    "{3}{W}{W}",
    "Creature — Angel",
    "4/4",
    "Flying",
    "When this creature enters, put a +1/+1 counter on each creature you control with a +1/+1 counter on it."
  ]

def persistentSpecimen : CardDef :=
  fromOracle [
    "Persistent Specimen",
    "{B}",
    "Creature — Skeleton",
    "1/1",
    "{2}{B}: Return this card from your graveyard to the battlefield tapped."
  ]

def pestermite : CardDef :=
  fromOracle [
    "Pestermite",
    "{2}{U}",
    "Creature — Faerie Rogue",
    "2/1",
    "Flash",
    "Flying",
    "When this creature enters, you may tap or untap target permanent."
  ]

def phantasmalForm : CardDef :=
  fromOracle [
    "Phantasmal Form",
    "{2}{U}",
    "Instant",
    "Until end of turn, up to two target creatures each have base power and toughness 3/3, gain flying, and become blue Illusions in addition to their other colors and types.",
    "Draw a card."
  ]

def phantasmalShieldback : CardDef :=
  fromOracle [
    "Phantasmal Shieldback",
    "{U}",
    "Creature — Turtle Illusion",
    "1/3",
    "When this creature becomes the target of a spell or ability, sacrifice it.",
    "When this creature dies, draw a card."
  ]

def phantomNinja : CardDef :=
  fromOracle [
    "Phantom Ninja",
    "{1}{U}{U}",
    "Creature — Illusion Ninja",
    "2/2",
    "This creature can't be blocked."
  ]

def pharikasChosen : CardDef :=
  fromOracle [
    "Pharika's Chosen",
    "{B}",
    "Creature — Snake",
    "1/1",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)"
  ]

def pigmentStorm : CardDef :=
  fromOracle [
    "Pigment Storm",
    "{3}{R}{R}",
    "Sorcery",
    "Pigment Storm deals 5 damage to target creature. Excess damage is dealt to that creature's controller instead."
  ]

def pilferingImp : CardDef :=
  fromOracle [
    "Pilfering Imp",
    "{B}",
    "Creature — Imp",
    "1/1",
    "Flying",
    "{1}{B}, {T}, Sacrifice this creature: Target opponent reveals their hand. You choose a nonland card from it. That player discards that card. Activate only as a sorcery."
  ]

def plagonLordOfTheBeach : CardDef :=
  fromOracle [
    "Plagon, Lord of the Beach",
    "{2}{U}",
    "Legendary Creature — Starfish Wizard",
    "0/3",
    "When Plagon enters, draw a card for each creature you control with toughness greater than its power.",
    "{W/U}: Target creature you control assigns combat damage equal to its toughness rather than its power this turn."
  ]

def plateArmor : CardDef :=
  fromOracle [
    "Plate Armor",
    "{2}{W}",
    "Artifact — Equipment",
    "Equipped creature gets +3/+3 and has ward {1}. (Whenever equipped creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {1}.)",
    "Equip {3}. This ability costs {1} less to activate for each other Equipment you control. ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def playWithFire : CardDef :=
  fromOracle [
    "Play with Fire",
    "{R}",
    "Instant",
    "Play with Fire deals 2 damage to any target. If a player is dealt damage this way, scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def polJamaarIllusionist : CardDef :=
  fromOracle [
    "Pol Jamaar, Illusionist",
    "{4}{U}{U}",
    "Legendary Creature — Human Illusion Wizard",
    "4/5",
    "Flying",
    "When Pol Jamaar enters, choose a creature type. Draw a card for each creature you control of that type."
  ]

def powerstoneFracture : CardDef :=
  fromOracle [
    "Powerstone Fracture",
    "{1}{B}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice an artifact or creature.",
    "Destroy target creature or planeswalker."
  ]

def predatorsStrike : CardDef :=
  fromOracle [
    "Predator's Strike",
    "{1}{G}",
    "Instant",
    "Target creature gets +3/+3 and gains trample until end of turn. (It can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def pridemalkin : CardDef :=
  fromOracle [
    "Pridemalkin",
    "{2}{G}",
    "Creature — Cat",
    "2/1",
    "When this creature enters, put a +1/+1 counter on target creature you control.",
    "Each creature you control with a +1/+1 counter on it has trample. (It can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def priestOfGix : CardDef :=
  fromOracle [
    "Priest of Gix",
    "{2}{B}",
    "Creature — Phyrexian Human Cleric Minion",
    "2/1",
    "When this creature enters, add {B}{B}{B}."
  ]

def primevalBounty : CardDef :=
  fromOracle [
    "Primeval Bounty",
    "{5}{G}",
    "Enchantment",
    "Whenever you cast a creature spell, create a 3/3 green Beast creature token.",
    "Whenever you cast a noncreature spell, put three +1/+1 counters on target creature you control.",
    "Landfall — Whenever a land you control enters, you gain 3 life."
  ]

def primevalHerald : CardDef :=
  fromOracle [
    "Primeval Herald",
    "{3}{G}",
    "Creature — Elf Scout",
    "3/1",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "Whenever this creature enters or attacks, you may search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def propheticPrism : CardDef :=
  fromOracle [
    "Prophetic Prism",
    "{2}",
    "Artifact",
    "When this artifact enters, draw a card.",
    "{1}, {T}: Add one mana of any color."
  ]

def prosperousThief : CardDef :=
  fromOracle [
    "Prosperous Thief",
    "{2}{U}",
    "Creature — Human Ninja",
    "3/2",
    "Ninjutsu {1}{U} ({1}{U}, Return an unblocked attacker you control to hand: Put this card onto the battlefield from your hand tapped and attacking.)",
    "Whenever one or more Ninja or Rogue creatures you control deal combat damage to a player, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def psemillaMeletianPoet : CardDef :=
  fromOracle [
    "Psemilla, Meletian Poet",
    "{2}{W}",
    "Legendary Creature — Human Bard",
    "1/1",
    "Whenever you cast your first enchantment spell each turn, create a 2/2 white Nymph enchantment creature token.",
    "At the beginning of each combat, if you control five or more enchantments, Psemilla gets +4/+4 and gains lifelink until end of turn. (Damage dealt by this creature also causes you to gain that much life.)"
  ]

def purpleCrystalCrab : CardDef :=
  fromOracle [
    "Purple-Crystal Crab",
    "{1}{U}",
    "Creature — Crab",
    "1/1",
    "When this creature dies, draw a card."
  ]

def pyrophobia : CardDef :=
  fromOracle [
    "Pyrophobia",
    "{1}{R}",
    "Sorcery",
    "Pyrophobia deals 3 damage to target creature. Cowards can't block this turn."
  ]

def qalaAjanisPridemate : CardDef :=
  fromOracle [
    "Qala, Ajani's Pridemate",
    "{3}{W}",
    "Legendary Creature — Cat Warrior",
    "3/3",
    "Whenever Qala attacks, other attacking creatures you control get +X/+0 until end of turn, where X is the number of counters on Qala.",
    "Whenever you gain life, put a +1/+1 counter on Qala.",
    "{3}{W}: You gain 1 life."
  ]

def quirionBeastcaller : CardDef :=
  fromOracle [
    "Quirion Beastcaller",
    "{1}{G}",
    "Creature — Dryad Warrior",
    "2/2",
    "Whenever you cast a creature spell, put a +1/+1 counter on this creature.",
    "When this creature dies, distribute X +1/+1 counters among any number of target creatures you control, where X is the number of +1/+1 counters on this creature."
  ]

def raiseTheAlarm : CardDef :=
  fromOracle [
    "Raise the Alarm",
    "{1}{W}",
    "Instant",
    "Create two 1/1 white Soldier creature tokens."
  ]

def rallyOfWings : CardDef :=
  fromOracle [
    "Rally of Wings",
    "{1}{W}",
    "Instant",
    "Untap all creatures you control. Creatures you control with flying get +2/+2 until end of turn."
  ]

def razorgrassInvoker : CardDef :=
  fromOracle [
    "Razorgrass Invoker",
    "{3}{G}",
    "Creature — Elf Scout",
    "4/3",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "{8}: This creature and up to one other target creature each get +3/+3 until end of turn."
  ]

def readTheBones : CardDef :=
  fromOracle [
    "Read the Bones",
    "{2}{B}",
    "Sorcery",
    "Scry 2, then draw two cards. You lose 2 life. (To scry 2, look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)"
  ]

def realmSeekers : CardDef :=
  fromOracle [
    "Realm Seekers",
    "{4}{G}{G}",
    "Creature — Elf Scout",
    "0/0",
    "This creature enters with X +1/+1 counters on it, where X is the total number of cards in all players' hands.",
    "{2}{G}, Remove a +1/+1 counter from this creature: Search your library for a land card, reveal it, put it into your hand, then shuffle."
  ]

def reaperFromTheAbyss : CardDef :=
  fromOracle [
    "Reaper from the Abyss",
    "{3}{B}{B}{B}",
    "Creature — Demon",
    "6/6",
    "Flying",
    "Morbid — At the beginning of each end step, if a creature died this turn, destroy target non-Demon creature."
  ]

def recklessAmplimancer : CardDef :=
  fromOracle [
    "Reckless Amplimancer",
    "{1}{G}",
    "Creature — Elf Druid",
    "2/2",
    "{4}{G}: Double this creature's power and toughness until end of turn."
  ]

def recruitmentOfficer : CardDef :=
  fromOracle [
    "Recruitment Officer",
    "{W}",
    "Creature — Human Soldier",
    "2/1",
    "{3}{W}: Look at the top four cards of your library. You may reveal a creature card with mana value 3 or less from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def recumbentBliss : CardDef :=
  fromOracle [
    "Recumbent Bliss",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't attack or block.",
    "At the beginning of your upkeep, you may gain 1 life."
  ]

def relicAxe : CardDef :=
  fromOracle [
    "Relic Axe",
    "{2}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature gets +1/+1. If it's a Warrior, it gets +2/+1 instead.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def reliefCaptain : CardDef :=
  fromOracle [
    "Relief Captain",
    "{2}{W}{W}",
    "Creature — Kor Knight Ally",
    "3/2",
    "When this creature enters, support 3. (Put a +1/+1 counter on each of up to three other target creatures.)"
  ]

def remand : CardDef :=
  fromOracle [
    "Remand",
    "{1}{U}",
    "Instant",
    "Counter target spell. If that spell is countered this way, put it into its owner's hand instead of into that player's graveyard.",
    "Draw a card."
  ]

def renegadeTactics : CardDef :=
  fromOracle [
    "Renegade Tactics",
    "{R}",
    "Sorcery",
    "Target creature can't block this turn.",
    "Draw a card."
  ]

def repelTheDarkness : CardDef :=
  fromOracle [
    "Repel the Darkness",
    "{2}{W}",
    "Instant",
    "Tap up to two target creatures.",
    "Draw a card."
  ]

def resistanceReunited : CardDef :=
  fromOracle [
    "Resistance Reunited",
    "{1}{W}",
    "Instant",
    "Target creature gets +2/+2 until end of turn.",
    "Equipped creatures you control gain indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy them.)"
  ]

def resistanceSkywarden : CardDef :=
  fromOracle [
    "Resistance Skywarden",
    "{3}{R}{R}",
    "Creature — Ogre Rebel",
    "5/5",
    "Reach (This creature can block creatures with flying.)",
    "Menace (This creature can't be blocked except by two or more creatures.)"
  ]

def retreatToKazandu : CardDef :=
  fromOracle [
    "Retreat to Kazandu",
    "{2}{G}",
    "Enchantment",
    "Landfall — Whenever a land you control enters, choose one —",
    "• Put a +1/+1 counter on target creature.",
    "• You gain 2 life."
  ]

def revTitheExtractor : CardDef :=
  fromOracle [
    "Rev, Tithe Extractor",
    "{3}{B}",
    "Legendary Creature — Human Rogue",
    "3/3",
    "Whenever you attack, target creature gains deathtouch until end of turn.",
    "Whenever one or more creatures you control deal combat damage to a player, create a Treasure token, then look at the top card of that player's library and exile it face down. You may cast that card for as long as it remains exiled. (A Treasure token is an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def revitalize : CardDef :=
  fromOracle [
    "Revitalize",
    "{1}{W}",
    "Instant",
    "You gain 3 life.",
    "Draw a card."
  ]

def revokeDemise : CardDef :=
  fromOracle [
    "Revoke Demise",
    "{4}{B}",
    "Sorcery",
    "This spell costs {2} less to cast if it targets a creature card with mana value 3 or less.",
    "Return target creature card from your graveyard to the battlefield. You gain 2 life."
  ]

def righteousValkyrie : CardDef :=
  fromOracle [
    "Righteous Valkyrie",
    "{2}{W}",
    "Creature — Angel Cleric",
    "2/4",
    "Flying",
    "Whenever another Angel or Cleric you control enters, you gain life equal to that creature's toughness.",
    "As long as you have at least 7 life more than your starting life total, creatures you control get +2/+2."
  ]

def rodolfDuskbringer : CardDef :=
  fromOracle [
    "Rodolf Duskbringer",
    "{5}{B}",
    "Legendary Creature — Vampire Angel",
    "4/4",
    "Flying, deathtouch, lifelink",
    "Whenever you gain life, Rodolf Duskbringer gains indestructible until end of turn.",
    "At the beginning of your end step, you may pay {1}{W/B}. When you do, return target creature card with mana value X or less from your graveyard to the battlefield, where X is the amount of life you gained this turn."
  ]

def roilEruption : CardDef :=
  fromOracle [
    "Roil Eruption",
    "{1}{R}",
    "Sorcery",
    "Kicker {5} (You may pay an additional {5} as you cast this spell.)",
    "Roil Eruption deals 3 damage to any target. If this spell was kicked, it deals 5 damage instead."
  ]

def ronomUnicorn : CardDef :=
  fromOracle [
    "Ronom Unicorn",
    "{1}{W}",
    "Creature — Unicorn",
    "2/2",
    "Sacrifice this creature: Destroy target enchantment."
  ]

def runAshore : CardDef :=
  fromOracle [
    "Run Ashore",
    "{4}{U}{U}",
    "Instant",
    "Choose one or both —",
    "• The owner of target nonland permanent puts it on their choice of the top or bottom of their library.",
    "• Return target nonland permanent to its owner's hand."
  ]

def ruthlessKnave : CardDef :=
  fromOracle [
    "Ruthless Knave",
    "{2}{B}",
    "Creature — Orc Pirate",
    "3/2",
    "{2}{B}, Sacrifice a creature: Create two Treasure tokens. (They're artifacts with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Sacrifice three Treasures: Draw a card."
  ]

def ruthlessTechnomancer : CardDef :=
  fromOracle [
    "Ruthless Technomancer",
    "{3}{B}",
    "Creature — Human Wizard",
    "2/4",
    "When this creature enters, you may sacrifice another creature you control. If you do, create a number of Treasure tokens equal to that creature's power.",
    "{2}{B}, Sacrifice X artifacts: Return target creature card with power X or less from your graveyard to the battlefield. X can't be 0."
  ]

def sanctumSeeker : CardDef :=
  fromOracle [
    "Sanctum Seeker",
    "{2}{B}{B}",
    "Creature — Vampire Knight",
    "3/4",
    "Whenever a Vampire you control attacks, each opponent loses 1 life and you gain 1 life."
  ]

def sandsteppeOutcast : CardDef :=
  fromOracle [
    "Sandsteppe Outcast",
    "{2}{W}",
    "Creature — Human Warrior",
    "2/1",
    "When this creature enters, choose one —",
    "• Put a +1/+1 counter on this creature.",
    "• Create a 1/1 white Spirit creature token with flying."
  ]

def sandstormCrasher : CardDef :=
  fromOracle [
    "Sandstorm Crasher",
    "{3}{R}",
    "Creature — Minotaur Berserker Wizard",
    "3/4",
    "Trample",
    "You may exert this creature as it attacks. When you do, create a tapped and attacking token that's a copy of target creature you control. Sacrifice the token at the beginning of the next end step. (An exerted creature won't untap during your next untap step.)"
  ]

def sangromancer : CardDef :=
  fromOracle [
    "Sangromancer",
    "{2}{B}{B}",
    "Creature — Vampire Shaman",
    "3/3",
    "Flying",
    "Whenever a creature an opponent controls dies, you may gain 3 life.",
    "Whenever an opponent discards a card, you may gain 3 life."
  ]

def saprolingMigration : CardDef :=
  fromOracle [
    "Saproling Migration",
    "{1}{G}",
    "Sorcery",
    "Kicker {4} (You may pay an additional {4} as you cast this spell.)",
    "Create two 1/1 green Saproling creature tokens. If this spell was kicked, create four of those tokens instead."
  ]

def sarkhansRage : CardDef :=
  fromOracle [
    "Sarkhan's Rage",
    "{4}{R}",
    "Instant",
    "Sarkhan's Rage deals 5 damage to any target. If you control no Dragons, Sarkhan's Rage deals 2 damage to you."
  ]

def sarkhanFireblood : CardDef :=
  fromOracle [
    "Sarkhan, Fireblood",
    "{1}{R}{R}",
    "Legendary Planeswalker — Sarkhan",
    "Loyalty: 3",
    "+1: You may discard a card. If you do, draw a card.",
    "+1: Add two mana in any combination of colors. Spend this mana only to cast Dragon spells.",
    "−7: Create four 5/5 red Dragon creature tokens with flying."
  ]

def satyrHoplite : CardDef :=
  fromOracle [
    "Satyr Hoplite",
    "{R}",
    "Creature — Satyr Soldier",
    "1/1",
    "Heroic — Whenever you cast a spell that targets this creature, put a +1/+1 counter on this creature."
  ]

def saurianSymbiote : CardDef :=
  fromOracle [
    "Saurian Symbiote",
    "{3}{G}",
    "Creature — Fungus Dinosaur",
    "2/3",
    "Reach (This creature can block creatures with flying.)",
    "When this creature enters, choose one —",
    "• Put a +1/+1 counter on this creature.",
    "• Create a 1/1 green Saproling creature token."
  ]

def savageStomp : CardDef :=
  fromOracle [
    "Savage Stomp",
    "{2}{G}",
    "Sorcery",
    "This spell costs {2} less to cast if it targets a Dinosaur you control.",
    "Put a +1/+1 counter on target creature you control. Then that creature fights target creature you don't control. (Each deals damage equal to its power to the other.)"
  ]

def scavengedBlade : CardDef :=
  fromOracle [
    "Scavenged Blade",
    "{1}{R}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature gets +2/+0.",
    "Equip {2}{R} ({2}{R}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def scholarOfCombustion : CardDef :=
  fromOracle [
    "Scholar of Combustion",
    "{3}{R}",
    "Creature — Human Wizard",
    "3/2",
    "When this creature enters, exile up to one target instant or sorcery card from your graveyard. You may cast that card until the end of your next turn. (You still pay its costs. Timing rules still apply.)"
  ]

def scionOfDarkness : CardDef :=
  fromOracle [
    "Scion of Darkness",
    "{5}{B}{B}{B}",
    "Creature — Avatar",
    "6/6",
    "Trample",
    "Whenever this creature deals combat damage to a player, you may put target creature card from that player's graveyard onto the battlefield under your control.",
    "Cycling {3} ({3}, Discard this card: Draw a card.)"
  ]

def scionOfOpulence : CardDef :=
  fromOracle [
    "Scion of Opulence",
    "{2}{R}",
    "Creature — Vampire Noble",
    "3/1",
    "Whenever this creature or another nontoken Vampire you control dies, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "{R}, Sacrifice two artifacts: Exile the top card of your library. You may play that card this turn."
  ]

def scionOfTheSwarm : CardDef :=
  fromOracle [
    "Scion of the Swarm",
    "{3}{B}{B}",
    "Creature — Vampire Cleric",
    "3/3",
    "Flying",
    "Whenever you gain life, put a +1/+1 counter on this creature."
  ]

def scourgeOfTheUndercity : CardDef :=
  fromOracle [
    "Scourge of the Undercity",
    "{1}{B}",
    "Creature — Gorgon Vampire",
    "2/1",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "When this creature enters, another target creature you control gains lifelink until end of turn."
  ]

def screamingSwarm : CardDef :=
  fromOracle [
    "Screaming Swarm",
    "{5}{U}",
    "Creature — Bird Horror",
    "4/4",
    "Flying",
    "Whenever you attack with one or more creatures, target player mills that many cards. (To mill a card, a player puts the top card of their library into their graveyard.)",
    "{2}{U}: Put this card from your graveyard into your library second from the top."
  ]

def searchPartyCaptain : CardDef :=
  fromOracle [
    "Search Party Captain",
    "{3}{W}",
    "Creature — Human Soldier",
    "2/2",
    "This spell costs {1} less to cast for each creature you attacked with this turn.",
    "When this creature enters, draw a card."
  ]

def serpentAssassin : CardDef :=
  fromOracle [
    "Serpent Assassin",
    "{3}{B}{B}",
    "Creature — Snake Assassin",
    "2/2",
    "When this creature enters, you may destroy target nonblack creature."
  ]

def serpentineAmbush : CardDef :=
  fromOracle [
    "Serpentine Ambush",
    "{1}{U}",
    "Instant",
    "Until end of turn, target creature becomes a blue Serpent with base power and toughness 5/5."
  ]

def serrasEmbrace : CardDef :=
  fromOracle [
    "Serra's Embrace",
    "{2}{W}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 and has flying and vigilance. (Attacking doesn't cause it to tap.)"
  ]

def servantOfTheScale : CardDef :=
  fromOracle [
    "Servant of the Scale",
    "{G}",
    "Creature — Human Soldier",
    "0/0",
    "This creature enters with a +1/+1 counter on it.",
    "When this creature dies, put X +1/+1 counters on target creature you control, where X is the number of +1/+1 counters on this creature."
  ]

def severedStrands : CardDef :=
  fromOracle [
    "Severed Strands",
    "{1}{B}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice a creature.",
    "You gain life equal to the sacrificed creature's toughness. Destroy target creature an opponent controls."
  ]

def shamblingGhast : CardDef :=
  fromOracle [
    "Shambling Ghast",
    "{B}",
    "Creature — Zombie",
    "1/1",
    "When this creature dies, choose one —",
    "• Target creature an opponent controls gets -1/-1 until end of turn.",
    "• Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def shardlessOutlander : CardDef :=
  fromOracle [
    "Shardless Outlander",
    "{7}",
    "Artifact Creature — Construct Scout",
    "6/5",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "Basic landcycling {2} ({2}, Discard this card: Search your library for a basic land card, reveal it, put it into your hand, then shuffle.)"
  ]

def shieldMare : CardDef :=
  fromOracle [
    "Shield Mare",
    "{1}{W}{W}",
    "Creature — Horse",
    "2/3",
    "This creature can't be blocked by red creatures.",
    "When this creature enters or becomes the target of a spell or ability an opponent controls, you gain 3 life."
  ]

def shimmerDragon : CardDef :=
  fromOracle [
    "Shimmer Dragon",
    "{4}{U}{U}",
    "Creature — Dragon",
    "5/6",
    "Flying",
    "As long as you control four or more artifacts, this creature has hexproof. (It can't be the target of spells or abilities your opponents control.)",
    "Tap two untapped artifacts you control: Draw a card."
  ]

def shipwreckDowser : CardDef :=
  fromOracle [
    "Shipwreck Dowser",
    "{3}{U}{U}",
    "Creature — Merfolk Wizard",
    "3/3",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "When this creature enters, return target instant or sorcery card from your graveyard to your hand."
  ]

def shoreKeeper : CardDef :=
  fromOracle [
    "Shore Keeper",
    "{U}",
    "Creature — Trilobite",
    "0/3",
    "{7}{U}, {T}, Sacrifice this creature: Draw three cards."
  ]

def shorecomberCrab : CardDef :=
  fromOracle [
    "Shorecomber Crab",
    "{U}",
    "Creature — Crab",
    "0/4"
  ]

def shoulderToShoulder : CardDef :=
  fromOracle [
    "Shoulder to Shoulder",
    "{2}{W}",
    "Sorcery",
    "Support 2. (Put a +1/+1 counter on each of up to two target creatures.)",
    "Draw a card."
  ]

def shroofusSproutsire : CardDef :=
  fromOracle [
    "Shroofus Sproutsire",
    "{2}{G}",
    "Legendary Creature — Saproling",
    "1/1",
    "Trample",
    "Whenever a Saproling you control deals combat damage to a player, create that many 1/1 green Saproling creature tokens."
  ]

def sigiledStarfish : CardDef :=
  fromOracle [
    "Sigiled Starfish",
    "{1}{U}",
    "Creature — Starfish",
    "0/3",
    "{T}: Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def skemfarShadowsage : CardDef :=
  fromOracle [
    "Skemfar Shadowsage",
    "{3}{B}",
    "Creature — Elf Cleric",
    "2/5",
    "When this creature enters, choose one —",
    "• Each opponent loses X life, where X is the greatest number of creatures you control that have a creature type in common.",
    "• You gain X life, where X is the greatest number of creatures you control that have a creature type in common."
  ]

def skyEelSchool : CardDef :=
  fromOracle [
    "Sky-Eel School",
    "{3}{U}{U}",
    "Creature — Fish",
    "3/3",
    "Flying",
    "When this creature enters, draw a card, then discard a card."
  ]

def skyclavePickAxe : CardDef :=
  fromOracle [
    "Skyclave Pick-Axe",
    "{G}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target creature you control.",
    "Landfall — Whenever a land you control enters, equipped creature gets +2/+2 until end of turn.",
    "Equip {2}{G} ({2}{G}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def skymarchBloodletter : CardDef :=
  fromOracle [
    "Skymarch Bloodletter",
    "{2}{B}",
    "Creature — Vampire Soldier",
    "2/2",
    "Flying",
    "When this creature enters, target opponent loses 1 life and you gain 1 life."
  ]

def slimebind : CardDef :=
  fromOracle [
    "Slimebind",
    "{1}{U}",
    "Enchantment — Aura",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Enchant creature",
    "Enchanted creature gets -4/-0."
  ]

def slimyPiper : CardDef :=
  fromOracle [
    "Slimy Piper",
    "{1}{G}",
    "Creature — Fungus Bard",
    "2/1",
    "Whenever this creature attacks, it gets +1/+1 until end of turn. If you control four or more creatures, it gets +2/+2 and gains indestructible until end of turn instead. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def slinzaTheSpikedStampede : CardDef :=
  fromOracle [
    "Slinza, the Spiked Stampede",
    "{4}{G}",
    "Legendary Creature — Beast",
    "5/5",
    "Beast spells you cast cost {2} less to cast.",
    "Each other Beast creature you control enters with an additional +1/+1 counter on it.",
    "Whenever Slinza or another creature with power 4 or greater enters, you may pay {1}{R/G}. When you do, Slinza fights target creature you don't control."
  ]

def smokeShroud : CardDef :=
  fromOracle [
    "Smoke Shroud",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and has flying.",
    "When a Ninja you control enters, you may return this card from your graveyard to the battlefield attached to that creature."
  ]

def snappingGnarlid : CardDef :=
  fromOracle [
    "Snapping Gnarlid",
    "{1}{G}",
    "Creature — Beast",
    "2/2",
    "Landfall — Whenever a land you control enters, this creature gets +1/+1 until end of turn."
  ]

def somberwaldBeastmaster : CardDef :=
  fromOracle [
    "Somberwald Beastmaster",
    "{6}{G}",
    "Creature — Human Ranger",
    "1/1",
    "When this creature enters, create a 2/2 green Wolf creature token, a 3/3 green Beast creature token, and a 4/4 green Beast creature token.",
    "Creature tokens you control have deathtouch. (Any amount of damage they deal to a creature is enough to destroy it.)"
  ]

def soulRead : CardDef :=
  fromOracle [
    "Soul Read",
    "{3}{U}",
    "Instant",
    "Choose one —",
    "• Counter target spell unless its controller pays {4}.",
    "• Draw two cards."
  ]

def soulSear : CardDef :=
  fromOracle [
    "Soul Sear",
    "{2}{R}",
    "Instant",
    "Soul Sear deals 5 damage to target creature or planeswalker. That permanent loses indestructible until end of turn."
  ]

def sparktongueDragon : CardDef :=
  fromOracle [
    "Sparktongue Dragon",
    "{3}{R}{R}",
    "Creature — Dragon",
    "3/3",
    "Flying",
    "When this creature enters, you may pay {2}{R}. When you do, it deals 3 damage to any target."
  ]

def speakeasyServer : CardDef :=
  fromOracle [
    "Speakeasy Server",
    "{4}{W}",
    "Creature — Bird Citizen",
    "3/3",
    "Flying",
    "When this creature enters, you gain 1 life for each other creature you control."
  ]

def speakerOfTheHeavens : CardDef :=
  fromOracle [
    "Speaker of the Heavens",
    "{W}",
    "Creature — Human Cleric",
    "1/1",
    "Vigilance, lifelink (Attacking doesn't cause this creature to tap. Damage dealt by this creature also causes you to gain that much life.)",
    "{T}: Create a 4/4 white Angel creature token with flying. Activate only if you have at least 7 life more than your starting life total and only as a sorcery."
  ]

def spectralSailor : CardDef :=
  fromOracle [
    "Spectral Sailor",
    "{U}",
    "Creature — Spirit Pirate",
    "1/1",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Flying",
    "{3}{U}: Draw a card."
  ]

def spellgorgerWeird : CardDef :=
  fromOracle [
    "Spellgorger Weird",
    "{2}{R}",
    "Creature — Weird",
    "2/2",
    "Whenever you cast a noncreature spell, put a +1/+1 counter on this creature."
  ]

def sphinxOfEnlightenment : CardDef :=
  fromOracle [
    "Sphinx of Enlightenment",
    "{4}{U}{U}",
    "Creature — Sphinx",
    "5/5",
    "Flying",
    "When this creature enters, target opponent draws a card and you draw three cards."
  ]

def spinedTyrranax : CardDef :=
  fromOracle [
    "Spined Tyrranax",
    "{4}{G}",
    "Creature — Dinosaur Beast",
    "5/5",
    "At the beginning of combat on your turn, you may pay {2}{G}. When you do, put a +1/+1 counter on target creature. That creature gains trample until end of turn. (It can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def spiritedCompanion : CardDef :=
  fromOracle [
    "Spirited Companion",
    "{1}{W}",
    "Enchantment Creature — Dog",
    "1/1",
    "When this creature enters, draw a card."
  ]

def sporeSwarm : CardDef :=
  fromOracle [
    "Spore Swarm",
    "{3}{G}",
    "Instant",
    "Create three 1/1 green Saproling creature tokens."
  ]

def sporecrownThallid : CardDef :=
  fromOracle [
    "Sporecrown Thallid",
    "{1}{G}",
    "Creature — Fungus",
    "2/2",
    "Each other creature you control that's a Fungus or Saproling gets +1/+1."
  ]

def sporemound : CardDef :=
  fromOracle [
    "Sporemound",
    "{3}{G}{G}",
    "Creature — Fungus",
    "3/3",
    "Landfall — Whenever a land you control enters, create a 1/1 green Saproling creature token."
  ]

def spriteNoble : CardDef :=
  fromOracle [
    "Sprite Noble",
    "{1}{U}{U}",
    "Creature — Faerie Noble",
    "2/2",
    "Flying",
    "Other creatures you control with flying get +0/+1.",
    "{T}: Other creatures you control with flying get +1/+0 until end of turn."
  ]

def squadCaptain : CardDef :=
  fromOracle [
    "Squad Captain",
    "{4}{W}",
    "Creature — Human Soldier",
    "2/2",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "This creature enters with a +1/+1 counter on it for each other creature you control."
  ]

def stalwartValkyrie : CardDef :=
  fromOracle [
    "Stalwart Valkyrie",
    "{3}{W}",
    "Creature — Angel Warrior",
    "3/2",
    "You may pay {1}{W} and exile a creature card from your graveyard rather than pay this spell's mana cost.",
    "Flying"
  ]

def starPupil : CardDef :=
  fromOracle [
    "Star Pupil",
    "{W}",
    "Creature — Human Wizard",
    "0/0",
    "This creature enters with a +1/+1 counter on it.",
    "When this creature dies, put its counters on target creature you control."
  ]

def starlightSnare : CardDef :=
  fromOracle [
    "Starlight Snare",
    "{2}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, tap enchanted creature.",
    "Enchanted creature doesn't untap during its controller's untap step."
  ]

def starlitMantle : CardDef :=
  fromOracle [
    "Starlit Mantle",
    "{1}{U}",
    "Enchantment — Aura",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Enchant creature you control",
    "When this Aura enters, enchanted creature gains hexproof until end of turn. (It can't be the target of spells or abilities your opponents control.)",
    "Enchanted creature gets +1/+1."
  ]

def starnheimCourser : CardDef :=
  fromOracle [
    "Starnheim Courser",
    "{2}{W}",
    "Creature — Pegasus",
    "2/2",
    "Flying",
    "Artifact and enchantment spells you cast cost {1} less to cast."
  ]

def starnheimMemento : CardDef :=
  fromOracle [
    "Starnheim Memento",
    "{3}",
    "Artifact",
    "{T}: Add {W}.",
    "{1}{W}, {T}: Target creature gets +1/+1 and gains flying until end of turn. Activate only as a sorcery."
  ]

def steadfastSentry : CardDef :=
  fromOracle [
    "Steadfast Sentry",
    "{2}{W}",
    "Creature — Human Soldier",
    "3/2",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "When this creature dies, put a +1/+1 counter on target creature you control."
  ]

def steadfastUnicorn : CardDef :=
  fromOracle [
    "Steadfast Unicorn",
    "{W}",
    "Creature — Unicorn",
    "1/2",
    "{3}{W}: Creatures you control get +1/+1 and gain vigilance until end of turn. Activate only during your turn. (Attacking doesn't cause them to tap.)"
  ]

def stingingLionfish : CardDef :=
  fromOracle [
    "Stinging Lionfish",
    "{1}{U}",
    "Enchantment Creature — Fish",
    "2/1",
    "Whenever you cast your first spell during each opponent's turn, you may tap or untap target nonland permanent."
  ]

def stitchedDrake : CardDef :=
  fromOracle [
    "Stitched Drake",
    "{1}{U}{U}",
    "Creature — Zombie Drake",
    "3/4",
    "As an additional cost to cast this spell, exile a creature card from your graveyard.",
    "Flying"
  ]

def stolenVitality : CardDef :=
  fromOracle [
    "Stolen Vitality",
    "{1}{R}",
    "Instant",
    "Target creature gets +3/+1 until end of turn. If it's your turn, that creature gains trample until end of turn. Otherwise, it gains first strike until end of turn. (A creature with trample can deal excess combat damage to the player or planeswalker it's attacking. A creature with first strike deals combat damage before creatures without first strike.)"
  ]

def stolenByTheFae : CardDef :=
  fromOracle [
    "Stolen by the Fae",
    "{X}{U}{U}",
    "Sorcery",
    "Return target creature with mana value X to its owner's hand. You create X 1/1 blue Faerie creature tokens with flying."
  ]

def stoneHavenOutfitter : CardDef :=
  fromOracle [
    "Stone Haven Outfitter",
    "{1}{W}",
    "Creature — Kor Artificer Ally",
    "2/2",
    "Equipped creatures you control get +1/+1.",
    "Whenever an equipped creature you control dies, draw a card."
  ]

def stonyStrength : CardDef :=
  fromOracle [
    "Stony Strength",
    "{G}",
    "Instant",
    "Put a +1/+1 counter on target creature you control. Untap that creature."
  ]

def strongholdConfessor : CardDef :=
  fromOracle [
    "Stronghold Confessor",
    "{B}",
    "Creature — Human Cleric",
    "1/1",
    "Kicker {3} (You may pay an additional {3} as you cast this spell.)",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "If this creature was kicked, it enters with two +1/+1 counters on it."
  ]

def subtleStrike : CardDef :=
  fromOracle [
    "Subtle Strike",
    "{1}{B}",
    "Instant",
    "Choose one or both —",
    "• Target creature gets -1/-1 until end of turn.",
    "• Put a +1/+1 counter on target creature."
  ]

def suddenInsight : CardDef :=
  fromOracle [
    "Sudden Insight",
    "{4}{U}{U}",
    "Instant",
    "Draw a card for each different mana value among nonland cards in your graveyard."
  ]

def sunbladeSamurai : CardDef :=
  fromOracle [
    "Sunblade Samurai",
    "{4}{W}",
    "Enchantment Creature — Human Samurai",
    "4/4",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "Channel — {2}, Discard this card: Search your library for a basic Plains card, reveal it, put it into your hand, then shuffle. You gain 2 life."
  ]

def sungracePegasus : CardDef :=
  fromOracle [
    "Sungrace Pegasus",
    "{1}{W}",
    "Creature — Pegasus",
    "1/2",
    "Flying",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)"
  ]

def sunhomeStalwart : CardDef :=
  fromOracle [
    "Sunhome Stalwart",
    "{1}{W}",
    "Creature — Human Soldier",
    "2/2",
    "First strike (This creature deals combat damage before creatures without first strike.)",
    "Mentor (Whenever this creature attacks, put a +1/+1 counter on target attacking creature with lesser power.)"
  ]

def sunmanePegasus : CardDef :=
  fromOracle [
    "Sunmane Pegasus",
    "{3}{W}",
    "Creature — Pegasus",
    "2/3",
    "Flying",
    "{1}{W}: This creature gains vigilance and lifelink until end of turn. (Attacking doesn't cause it to tap. Damage dealt by it also causes you to gain that much life.)"
  ]

def sunspearShikari : CardDef :=
  fromOracle [
    "Sunspear Shikari",
    "{1}{W}",
    "Creature — Cat Soldier",
    "2/2",
    "As long as this creature is equipped, it has first strike and lifelink. (It deals combat damage before creatures without first strike. Damage dealt by it also causes you to gain that much life.)"
  ]

def supremeWill : CardDef :=
  fromOracle [
    "Supreme Will",
    "{2}{U}",
    "Instant",
    "Choose one —",
    "• Counter target spell unless its controller pays {3}.",
    "• Look at the top four cards of your library. Put one of them into your hand and the rest on the bottom of your library in any order."
  ]

def sutinaSpeakerOfTheTajuru : CardDef :=
  fromOracle [
    "Sutina, Speaker of the Tajuru",
    "{2}{G}",
    "Legendary Creature — Elf Scout",
    "2/2",
    "When Sutina enters, search your library for a basic land card, put it onto the battlefield tapped, then shuffle.",
    "Whenever Sutina attacks, you may return a land you control to its owner's hand. When you do, put a +1/+1 counter on target creature."
  ]

def swarmOfBloodflies : CardDef :=
  fromOracle [
    "Swarm of Bloodflies",
    "{4}{B}",
    "Creature — Insect",
    "0/0",
    "Flying",
    "This creature enters with two +1/+1 counters on it.",
    "Whenever another creature dies, put a +1/+1 counter on this creature."
  ]

def swiftResponse : CardDef :=
  fromOracle [
    "Swift Response",
    "{1}{W}",
    "Instant",
    "Destroy target tapped creature."
  ]

def syrElenoraTheDiscerning : CardDef :=
  fromOracle [
    "Syr Elenora, the Discerning",
    "{3}{U}{U}",
    "Legendary Creature — Human Knight",
    "*/4",
    "Syr Elenora's power is equal to the number of cards in your hand.",
    "When Syr Elenora enters, draw a card.",
    "Spells your opponents cast that target Syr Elenora cost {2} more to cast."
  ]

def taboraxHopesDemise : CardDef :=
  fromOracle [
    "Taborax, Hope's Demise",
    "{2}{B}",
    "Legendary Creature — Demon Cleric",
    "2/2",
    "Flying",
    "Taborax has lifelink as long as it has five or more +1/+1 counters on it.",
    "Whenever another nontoken creature you control dies, put a +1/+1 counter on Taborax. If that creature was a Cleric, you may draw a card. If you do, you lose 1 life."
  ]

def taekoThePatientAvalanche : CardDef :=
  fromOracle [
    "Taeko, the Patient Avalanche",
    "{3}{U}",
    "Legendary Creature — Turtle Ninja",
    "4/5",
    "Taeko enters tapped.",
    "Whenever another creature you control leaves the battlefield, if it didn't die, scry 1 and put a +1/+1 counter on Taeko.",
    "Whenever Taeko attacks, you may pay {U/B}. When you do, target attacking creature can't be blocked this turn."
  ]

def tailSwipe : CardDef :=
  fromOracle [
    "Tail Swipe",
    "{G}",
    "Instant",
    "Choose target creature you control and target creature you don't control. If you cast this spell during your main phase, the creature you control gets +1/+1 until end of turn. Then those creatures fight each other. (Each deals damage equal to its power to the other.)"
  ]

def tajuruPathwarden : CardDef :=
  fromOracle [
    "Tajuru Pathwarden",
    "{4}{G}",
    "Creature — Elf Warrior Ally",
    "5/4",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def teferisAgelessInsight : CardDef :=
  fromOracle [
    "Teferi's Ageless Insight",
    "{2}{U}{U}",
    "Legendary Enchantment",
    "If you would draw a card except the first one you draw in each of your draw steps, draw two cards instead."
  ]

def tenacity : CardDef :=
  fromOracle [
    "Tenacity",
    "{3}{W}",
    "Instant",
    "Creatures you control get +1/+1 and gain lifelink until end of turn. Untap those creatures. (Damage dealt by those creatures also causes you to gain that much life.)"
  ]

def territorialScythecat : CardDef :=
  fromOracle [
    "Territorial Scythecat",
    "{2}{G}",
    "Creature — Cat",
    "2/1",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "Landfall — Whenever a land you control enters, put a +1/+1 counter on this creature."
  ]

def tethmosHighPriest : CardDef :=
  fromOracle [
    "Tethmos High Priest",
    "{2}{W}",
    "Creature — Cat Cleric",
    "2/3",
    "Heroic — Whenever you cast a spell that targets this creature, return target creature card with mana value 2 or less from your graveyard to the battlefield."
  ]

def thievesGuildEnforcer : CardDef :=
  fromOracle [
    "Thieves' Guild Enforcer",
    "{B}",
    "Creature — Human Rogue",
    "1/1",
    "Flash",
    "Whenever this creature or another Rogue you control enters, each opponent mills two cards.",
    "As long as an opponent has eight or more cards in their graveyard, this creature gets +2/+1 and has deathtouch."
  ]

def thievesTools : CardDef :=
  fromOracle [
    "Thieves' Tools",
    "{1}{B}",
    "Artifact — Equipment",
    "When this Equipment enters, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Equipped creature can't be blocked as long as its power is 3 or less.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def thirstingBloodlord : CardDef :=
  fromOracle [
    "Thirsting Bloodlord",
    "{2}{B}{B}",
    "Creature — Vampire",
    "3/3",
    "Other Vampires you control get +1/+1."
  ]

def thopterArchitect : CardDef :=
  fromOracle [
    "Thopter Architect",
    "{3}{W}",
    "Creature — Human Artificer",
    "2/3",
    "Whenever an artifact you control enters, target creature gains flying until end of turn."
  ]

def thopterMechanic : CardDef :=
  fromOracle [
    "Thopter Mechanic",
    "{1}{U}",
    "Creature — Human Artificer",
    "2/1",
    "Whenever you draw your second card each turn, put a +1/+1 counter on this creature.",
    "When this creature dies, create a 1/1 colorless Thopter artifact creature token with flying."
  ]

def thornwealdArcher : CardDef :=
  fromOracle [
    "Thornweald Archer",
    "{1}{G}",
    "Creature — Elf Archer",
    "2/1",
    "Reach (This creature can block creatures with flying.)",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)"
  ]

def thrashingBrontodon : CardDef :=
  fromOracle [
    "Thrashing Brontodon",
    "{1}{G}{G}",
    "Creature — Dinosaur",
    "3/4",
    "{1}, Sacrifice this creature: Destroy target artifact or enchantment."
  ]

def thryxTheSuddenStorm : CardDef :=
  fromOracle [
    "Thryx, the Sudden Storm",
    "{3}{U}{U}",
    "Legendary Creature — Elemental Giant",
    "4/5",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Flying",
    "Spells you cast with mana value 5 or greater cost {1} less to cast and can't be countered."
  ]

def thunderingSpineback : CardDef :=
  fromOracle [
    "Thundering Spineback",
    "{5}{G}{G}",
    "Creature — Dinosaur",
    "5/5",
    "Other Dinosaurs you control get +1/+1.",
    "{5}{G}: Create a 3/3 green Dinosaur creature token with trample. (It can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def thuridMareOfDestiny : CardDef :=
  fromOracle [
    "Thurid, Mare of Destiny",
    "{2}{W}{W}",
    "Legendary Creature — Pegasus",
    "2/4",
    "Flying, lifelink",
    "Whenever you cast a Pegasus, Unicorn, or Horse creature spell, copy it. (The copy becomes a token.)",
    "Other Pegasi, Unicorns, and Horses you control get +1/+1."
  ]

def tideSkimmer : CardDef :=
  fromOracle [
    "Tide Skimmer",
    "{3}{U}",
    "Creature — Drake",
    "2/3",
    "Flying",
    "Whenever you attack with two or more creatures with flying, draw a card."
  ]

def tidepoolTurtle : CardDef :=
  fromOracle [
    "Tidepool Turtle",
    "{3}{U}",
    "Creature — Turtle",
    "2/5",
    "{2}{U}: Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def timeToFeed : CardDef :=
  fromOracle [
    "Time to Feed",
    "{2}{G}",
    "Sorcery",
    "Choose target creature an opponent controls. When that creature dies this turn, you gain 3 life. Target creature you control fights that creature. (Each deals damage equal to its power to the other.)"
  ]

def tirelessProvisioner : CardDef :=
  fromOracle [
    "Tireless Provisioner",
    "{2}{G}",
    "Creature — Elf Scout",
    "3/2",
    "Landfall — Whenever a land you control enters, create a Food token or a Treasure token. (Food is an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\" Treasure is an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def titansStrength : CardDef :=
  fromOracle [
    "Titan's Strength",
    "{R}",
    "Instant",
    "Target creature gets +3/+1 until end of turn. Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def tolarianKraken : CardDef :=
  fromOracle [
    "Tolarian Kraken",
    "{4}{U}{U}",
    "Creature — Kraken",
    "4/6",
    "Whenever you draw a card, you may pay {1}. When you do, you may tap or untap target creature."
  ]

def topiaryStomper : CardDef :=
  fromOracle [
    "Topiary Stomper",
    "{1}{G}{G}",
    "Creature — Plant Dinosaur",
    "4/4",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "When this creature enters, search your library for a basic land card, put it onto the battlefield tapped, then shuffle.",
    "This creature can't attack or block unless you control seven or more lands."
  ]

def tormentOfScarabs : CardDef :=
  fromOracle [
    "Torment of Scarabs",
    "{3}{B}",
    "Enchantment — Aura Curse",
    "Enchant player",
    "At the beginning of enchanted player's upkeep, that player loses 3 life unless they sacrifice a nonland permanent of their choice or discard a card."
  ]

def toughCookie : CardDef :=
  fromOracle [
    "Tough Cookie",
    "{1}{G}",
    "Artifact Creature — Food Golem",
    "2/2",
    "When this creature enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "{2}{G}: Until end of turn, target noncreature artifact you control becomes a 4/4 artifact creature.",
    "{2}, {T}, Sacrifice this creature: You gain 3 life."
  ]

def toweringWaveMystic : CardDef :=
  fromOracle [
    "Towering-Wave Mystic",
    "{1}{U}",
    "Creature — Merfolk Wizard",
    "2/1",
    "Whenever this creature deals damage, target player mills that many cards."
  ]

def trailOfCrumbs : CardDef :=
  fromOracle [
    "Trail of Crumbs",
    "{1}{G}",
    "Enchantment",
    "When this enchantment enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Whenever you sacrifice a Food, you may pay {1}. If you do, look at the top two cards of your library. You may reveal a permanent card from among them and put it into your hand. Put the rest on the bottom of your library in any order."
  ]

def treasureKeeper : CardDef :=
  fromOracle [
    "Treasure Keeper",
    "{4}",
    "Artifact Creature — Construct",
    "3/3",
    "When this creature dies, reveal cards from the top of your library until you reveal a nonland card with mana value 3 or less. You may cast that card without paying its mana cost. Put all revealed cards not cast this way on the bottom of your library in a random order."
  ]

def trialOfKnowledge : CardDef :=
  fromOracle [
    "Trial of Knowledge",
    "{3}{U}",
    "Enchantment",
    "When this enchantment enters, draw three cards, then discard a card.",
    "When a Cartouche you control enters, return this enchantment to its owner's hand."
  ]

def trialOfZeal : CardDef :=
  fromOracle [
    "Trial of Zeal",
    "{2}{R}",
    "Enchantment",
    "When this enchantment enters, it deals 3 damage to any target.",
    "When a Cartouche you control enters, return this enchantment to its owner's hand."
  ]

def triplicateSpirits : CardDef :=
  fromOracle [
    "Triplicate Spirits",
    "{4}{W}{W}",
    "Sorcery",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Create three 1/1 white Spirit creature tokens with flying."
  ]

def trueheartTwins : CardDef :=
  fromOracle [
    "Trueheart Twins",
    "{4}{R}",
    "Creature — Jackal Warrior",
    "4/4",
    "You may exert this creature as it attacks. (It won't untap during your next untap step.)",
    "Whenever you exert a creature, creatures you control get +1/+0 until end of turn."
  ]

def trustyRetriever : CardDef :=
  fromOracle [
    "Trusty Retriever",
    "{3}{W}",
    "Creature — Dog",
    "2/3",
    "When this creature enters, choose one —",
    "• Put a +1/+1 counter on this creature.",
    "• Return target artifact or enchantment card from your graveyard to your hand."
  ]

def tukatongueThallid : CardDef :=
  fromOracle [
    "Tukatongue Thallid",
    "{G}",
    "Creature — Fungus",
    "1/1",
    "When this creature dies, create a 1/1 green Saproling creature token."
  ]

def twinferno : CardDef :=
  fromOracle [
    "Twinferno",
    "{1}{R}",
    "Instant",
    "Choose one —",
    "• When you cast your next instant or sorcery spell this turn, copy that spell. You may choose new targets for the copy.",
    "• Target creature you control gains double strike until end of turn. (It deals both first-strike and regular combat damage.)"
  ]

def typhoidRats : CardDef :=
  fromOracle [
    "Typhoid Rats",
    "{B}",
    "Creature — Rat",
    "1/1",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)"
  ]

def tyvarKell : CardDef :=
  fromOracle [
    "Tyvar Kell",
    "{2}{G}{G}",
    "Legendary Planeswalker — Tyvar",
    "Loyalty: 3",
    "Elves you control have \"{T}: Add {B}.\"",
    "+1: Put a +1/+1 counter on up to one target Elf. Untap it. It gains deathtouch until end of turn.",
    "0: Create a 1/1 green Elf Warrior creature token.",
    "−6: You get an emblem with \"Whenever you cast an Elf spell, it gains haste until end of turn and you draw two cards.\""
  ]

def ukudCobra : CardDef :=
  fromOracle [
    "Ukud Cobra",
    "{3}{B}",
    "Creature — Snake",
    "2/5",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)"
  ]

def ulcerate : CardDef :=
  fromOracle [
    "Ulcerate",
    "{B}",
    "Instant",
    "Target creature gets -3/-3 until end of turn. You lose 3 life."
  ]

def uncomfortableChill : CardDef :=
  fromOracle [
    "Uncomfortable Chill",
    "{2}{U}",
    "Instant",
    "Creatures your opponents control get -2/-0 until end of turn.",
    "Draw a card."
  ]

def undeadButler : CardDef :=
  fromOracle [
    "Undead Butler",
    "{1}{B}",
    "Creature — Zombie",
    "1/2",
    "When this creature enters, mill three cards. (Put the top three cards of your library into your graveyard.)",
    "When this creature dies, you may exile it. When you do, return target creature card from your graveyard to your hand."
  ]

def undercellarMyconid : CardDef :=
  fromOracle [
    "Undercellar Myconid",
    "{2}{G}",
    "Creature — Fungus",
    "1/2",
    "Whenever this creature enters or dies, create a 1/1 green Saproling creature token.",
    "{T}: Add one mana of any color."
  ]

def undercityScrounger : CardDef :=
  fromOracle [
    "Undercity Scrounger",
    "{2}{B}",
    "Artifact Creature — Human Rogue",
    "1/4",
    "{T}: Create a Treasure token. Activate only if a creature died this turn. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def undergrowthChampion : CardDef :=
  fromOracle [
    "Undergrowth Champion",
    "{1}{G}{G}",
    "Creature — Elemental",
    "2/2",
    "If damage would be dealt to this creature while it has a +1/+1 counter on it, prevent that damage and remove a +1/+1 counter from this creature.",
    "Landfall — Whenever a land you control enters, put a +1/+1 counter on this creature."
  ]

def underseaInvader : CardDef :=
  fromOracle [
    "Undersea Invader",
    "{4}{U}{U}",
    "Creature — Giant Rogue",
    "5/6",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "This creature enters tapped."
  ]

def universalSolvent : CardDef :=
  fromOracle [
    "Universal Solvent",
    "{1}",
    "Artifact",
    "{7}, {T}, Sacrifice this artifact: Destroy target permanent."
  ]

def unleashFury : CardDef :=
  fromOracle [
    "Unleash Fury",
    "{1}{R}",
    "Instant",
    "Double the power of target creature until end of turn."
  ]

def unstoppableOgre : CardDef :=
  fromOracle [
    "Unstoppable Ogre",
    "{2}{R}",
    "Artifact Creature — Ogre Warrior",
    "4/1",
    "When this creature enters, target creature can't block this turn."
  ]

def urdnanDromokaWarrior : CardDef :=
  fromOracle [
    "Urdnan, Dromoka Warrior",
    "{1}{W}",
    "Legendary Creature — Human Warrior",
    "1/1",
    "When Urdnan enters, put a +1/+1 counter on target creature.",
    "Whenever you attack, target attacking creature with a +1/+1 counter on it gains first strike until end of turn. If that creature has two or more +1/+1 counters on it, it gains double strike until end of turn instead."
  ]

def urgeToFeed : CardDef :=
  fromOracle [
    "Urge to Feed",
    "{B}{B}",
    "Instant",
    "Target creature gets -3/-3 until end of turn. You may tap any number of untapped Vampire creatures you control. If you do, put a +1/+1 counter on each of those Vampires."
  ]

def valkyrieHarbinger : CardDef :=
  fromOracle [
    "Valkyrie Harbinger",
    "{4}{W}{W}",
    "Creature — Angel Cleric",
    "4/5",
    "Flying",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "At the beginning of each end step, if you gained 4 or more life this turn, create a 4/4 white Angel creature token with flying and vigilance."
  ]

def valkyriesSword : CardDef :=
  fromOracle [
    "Valkyrie's Sword",
    "{1}{W}",
    "Artifact — Equipment",
    "When this Equipment enters, you may pay {4}{W}. If you do, create a 4/4 white Angel Warrior creature token with flying and vigilance, then attach this Equipment to it.",
    "Equipped creature gets +2/+1.",
    "Equip {3}"
  ]

def vampireNighthawk : CardDef :=
  fromOracle [
    "Vampire Nighthawk",
    "{1}{B}{B}",
    "Creature — Vampire Shaman",
    "2/3",
    "Flying",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)"
  ]

def vampireScrivener : CardDef :=
  fromOracle [
    "Vampire Scrivener",
    "{4}{B}",
    "Creature — Vampire Warlock",
    "2/2",
    "Flying",
    "Whenever you gain life during your turn, put a +1/+1 counter on this creature.",
    "Whenever you lose life during your turn, put a +1/+1 counter on this creature."
  ]

def vampireOfTheDireMoon : CardDef :=
  fromOracle [
    "Vampire of the Dire Moon",
    "{B}",
    "Creature — Vampire",
    "1/1",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)"
  ]

def vampiricFury : CardDef :=
  fromOracle [
    "Vampiric Fury",
    "{1}{R}",
    "Instant",
    "Vampire creatures you control get +2/+0 and gain first strike until end of turn. (They deal combat damage before creatures without first strike.)"
  ]

def vaultOfWhispers : CardDef :=
  fromOracle [
    "Vault of Whispers",
    "Artifact Land",
    "{T}: Add {B}."
  ]

def veneratedLoxodon : CardDef :=
  fromOracle [
    "Venerated Loxodon",
    "{4}{W}",
    "Creature — Elephant Cleric",
    "4/4",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "When this creature enters, put a +1/+1 counter on each creature that convoked it."
  ]

def venomousHierophant : CardDef :=
  fromOracle [
    "Venomous Hierophant",
    "{3}{B}",
    "Creature — Gorgon Cleric",
    "3/3",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "When this creature enters, mill three cards. (Put the top three cards of your library into your graveyard.)"
  ]

def verdelothTheAncient : CardDef :=
  fromOracle [
    "Verdeloth the Ancient",
    "{4}{G}{G}",
    "Legendary Creature — Treefolk",
    "4/7",
    "Kicker {X} (You may pay an additional {X} as you cast this spell.)",
    "Saproling creatures and other Treefolk creatures get +1/+1.",
    "When Verdeloth enters, if it was kicked, create X 1/1 green Saproling creature tokens."
  ]

def vexingGull : CardDef :=
  fromOracle [
    "Vexing Gull",
    "{2}{U}",
    "Creature — Bird",
    "2/2",
    "Flash",
    "Flying"
  ]

def viciousConquistador : CardDef :=
  fromOracle [
    "Vicious Conquistador",
    "{B}",
    "Creature — Vampire Soldier",
    "1/2",
    "Whenever this creature attacks, each opponent loses 1 life."
  ]

def vilisBrokerOfBlood : CardDef :=
  fromOracle [
    "Vilis, Broker of Blood",
    "{5}{B}{B}{B}",
    "Legendary Creature — Demon",
    "8/8",
    "Flying",
    "{B}, Pay 2 life: Target creature gets -1/-1 until end of turn.",
    "Whenever you lose life, draw that many cards. (Damage causes loss of life.)"
  ]

def violentOutburst : CardDef :=
  fromOracle [
    "Violent Outburst",
    "{1}{R}{G}",
    "Instant",
    "Cascade (When you cast this spell, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order.)",
    "Creatures you control get +1/+0 until end of turn."
  ]

def voiceOfTheWoods : CardDef :=
  fromOracle [
    "Voice of the Woods",
    "{3}{G}{G}",
    "Creature — Elf",
    "2/2",
    "Tap five untapped Elves you control: Create a 7/7 green Elemental creature token with trample. (It can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def volleyVeteran : CardDef :=
  fromOracle [
    "Volley Veteran",
    "{3}{R}",
    "Creature — Goblin Warrior",
    "4/2",
    "When this creature enters, it deals damage to target creature an opponent controls equal to the number of Goblins you control."
  ]

def voraciousGreatshark : CardDef :=
  fromOracle [
    "Voracious Greatshark",
    "{3}{U}{U}",
    "Creature — Shark",
    "5/4",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "When this creature enters, counter target artifact or creature spell."
  ]

def vraskasFinisher : CardDef :=
  fromOracle [
    "Vraska's Finisher",
    "{2}{B}",
    "Creature — Gorgon Assassin",
    "3/2",
    "When this creature enters, destroy target creature or planeswalker an opponent controls that was dealt damage this turn."
  ]

def wailingGhoul : CardDef :=
  fromOracle [
    "Wailing Ghoul",
    "{1}{B}",
    "Creature — Zombie",
    "1/3",
    "When this creature enters, mill two cards. (Put the top two cards of your library into your graveyard.)"
  ]

def wakedancer : CardDef :=
  fromOracle [
    "Wakedancer",
    "{2}{B}",
    "Creature — Human Shaman",
    "2/2",
    "Morbid — When this creature enters, if a creature died this turn, create a 2/2 black Zombie creature token."
  ]

def wakerOfWaves : CardDef :=
  fromOracle [
    "Waker of Waves",
    "{5}{U}{U}",
    "Creature — Whale",
    "7/7",
    "Creatures your opponents control get -1/-0.",
    "{1}{U}, Discard this card: Look at the top two cards of your library. Put one of them into your hand and the other into your graveyard."
  ]

def wallOfLostThoughts : CardDef :=
  fromOracle [
    "Wall of Lost Thoughts",
    "{1}{U}",
    "Creature — Wall",
    "0/4",
    "Defender (This creature can't attack.)",
    "When this creature enters, target player mills four cards. (They put the top four cards of their library into their graveyard.)"
  ]

def warbriarBlessing : CardDef :=
  fromOracle [
    "Warbriar Blessing",
    "{1}{G}",
    "Enchantment — Aura",
    "Enchant creature you control",
    "When this Aura enters, enchanted creature fights up to one target creature you don't control. (Each deals damage equal to its power to the other.)",
    "Enchanted creature gets +0/+2."
  ]

def wardenOfEvosIsle : CardDef :=
  fromOracle [
    "Warden of Evos Isle",
    "{2}{U}",
    "Creature — Bird Wizard",
    "2/2",
    "Flying",
    "Creature spells with flying you cast cost {1} less to cast."
  ]

def waterkinShaman : CardDef :=
  fromOracle [
    "Waterkin Shaman",
    "{1}{U}",
    "Creature — Elemental Shaman",
    "2/1",
    "Whenever a creature you control with flying enters, this creature gets +1/+1 until end of turn."
  ]

def wavebreakHippocamp : CardDef :=
  fromOracle [
    "Wavebreak Hippocamp",
    "{2}{U}",
    "Enchantment Creature — Horse Fish",
    "2/2",
    "Whenever you cast your first spell during each opponent's turn, draw a card."
  ]

def weaselbackRedcap : CardDef :=
  fromOracle [
    "Weaselback Redcap",
    "{R}",
    "Creature — Goblin Knight",
    "1/1",
    "{1}{R}: This creature gets +2/+0 until end of turn."
  ]

def weaverOfLightning : CardDef :=
  fromOracle [
    "Weaver of Lightning",
    "{2}{R}",
    "Creature — Human Shaman",
    "1/4",
    "Reach (This creature can block creatures with flying.)",
    "Whenever you cast an instant or sorcery spell, this creature deals 1 damage to target creature an opponent controls."
  ]

def whirlermaker : CardDef :=
  fromOracle [
    "Whirlermaker",
    "{3}",
    "Artifact",
    "{4}, {T}: Create a 1/1 colorless Thopter artifact creature token with flying."
  ]

def whirlwindDenial : CardDef :=
  fromOracle [
    "Whirlwind Denial",
    "{2}{U}",
    "Instant",
    "For each spell and ability your opponents control, counter it unless its controller pays {4}."
  ]

def wildfireElemental : CardDef :=
  fromOracle [
    "Wildfire Elemental",
    "{2}{R}{R}",
    "Creature — Elemental",
    "3/3",
    "Whenever an opponent is dealt noncombat damage, creatures you control get +1/+0 until end of turn."
  ]

def windStrider : CardDef :=
  fromOracle [
    "Wind Strider",
    "{4}{U}",
    "Creature — Merfolk Wizard",
    "3/3",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Flying"
  ]

def windcallerAven : CardDef :=
  fromOracle [
    "Windcaller Aven",
    "{4}{U}{U}",
    "Creature — Bird Wizard",
    "4/3",
    "Flying",
    "Cycling {U} ({U}, Discard this card: Draw a card.)",
    "When you cycle this card, target creature gains flying until end of turn."
  ]

def windreaderSphinx : CardDef :=
  fromOracle [
    "Windreader Sphinx",
    "{5}{U}{U}",
    "Creature — Sphinx",
    "3/7",
    "Flying",
    "Whenever a creature with flying attacks, you may draw a card."
  ]

def windstormDrake : CardDef :=
  fromOracle [
    "Windstorm Drake",
    "{4}{U}",
    "Creature — Drake",
    "3/3",
    "Flying",
    "Other creatures you control with flying get +1/+0."
  ]

def wingedWords : CardDef :=
  fromOracle [
    "Winged Words",
    "{2}{U}",
    "Sorcery",
    "This spell costs {1} less to cast if you control a creature with flying.",
    "Draw two cards."
  ]

def wingsteedRider : CardDef :=
  fromOracle [
    "Wingsteed Rider",
    "{1}{W}{W}",
    "Creature — Human Knight",
    "2/2",
    "Flying",
    "Heroic — Whenever you cast a spell that targets this creature, put a +1/+1 counter on this creature."
  ]

def witchingWell : CardDef :=
  fromOracle [
    "Witching Well",
    "{U}",
    "Artifact",
    "When this artifact enters, scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)",
    "{3}{U}, Sacrifice this artifact: Draw two cards."
  ]

def wolfridersSaddle : CardDef :=
  fromOracle [
    "Wolfrider's Saddle",
    "{3}{G}",
    "Artifact — Equipment",
    "When this Equipment enters, create a 2/2 green Wolf creature token, then attach this Equipment to it.",
    "Equipped creature gets +1/+1 and can't be blocked by more than one creature.",
    "Equip {3} ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def woodlandChampion : CardDef :=
  fromOracle [
    "Woodland Champion",
    "{1}{G}",
    "Creature — Elf Scout",
    "2/2",
    "Whenever one or more tokens you control enter, put that many +1/+1 counters on this creature."
  ]

def woodlandLiege : CardDef :=
  fromOracle [
    "Woodland Liege",
    "{2}{G}",
    "Creature — Elf Druid Noble",
    "2/2",
    "Whenever a Beast you control enters, draw a card."
  ]

def wreckingCrew : CardDef :=
  fromOracle [
    "Wrecking Crew",
    "{4}{R}",
    "Creature — Human Warrior",
    "4/5",
    "Reach (This creature can block creatures with flying.)",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def wrigglingGrub : CardDef :=
  fromOracle [
    "Wriggling Grub",
    "{1}{B}",
    "Creature — Worm",
    "1/1",
    "When this creature dies, create two 1/1 black and green Worm creature tokens."
  ]

def yaroksWavecrasher : CardDef :=
  fromOracle [
    "Yarok's Wavecrasher",
    "{3}{U}",
    "Creature — Elemental",
    "4/4",
    "When this creature enters, return another creature you control to its owner's hand."
  ]

def youthfulValkyrie : CardDef :=
  fromOracle [
    "Youthful Valkyrie",
    "{1}{W}",
    "Creature — Angel",
    "1/3",
    "Flying",
    "Whenever another Angel you control enters, put a +1/+1 counter on this creature."
  ]

def zadaHedronGrinder : CardDef :=
  fromOracle [
    "Zada, Hedron Grinder",
    "{3}{R}",
    "Legendary Creature — Goblin Ally",
    "3/3",
    "Whenever you cast an instant or sorcery spell that targets only Zada, copy that spell for each other creature you control that the spell could target. Each copy targets a different one of those creatures."
  ]

def zealotOfTheGodPharaoh : CardDef :=
  fromOracle [
    "Zealot of the God-Pharaoh",
    "{3}{R}",
    "Creature — Minotaur Archer",
    "4/3",
    "{4}{R}: This creature deals 2 damage to target opponent or planeswalker."
  ]

/-- Every unique playable card in *Foundations Jumpstart* (J25). -/
@[irreducible, noinline] def foundationsJumpstartCards : Array CardDef := #[
  abandonReason,
  academyJourneymage,
  adelineResplendentCathar,
  adventureAwaits,
  adventurousImpulse,
  advocateOfTheBeast,
  aerialGuide,
  aetherChanneler,
  aggressiveInstinct,
  agonizingSyphon,
  ahnCropCrasher,
  ainokArtillerist,
  ainokGuide,
  airElemental,
  ajanisPridemate,
  ajaniAdversaryOfTyrants,
  akroanCrusader,
  akroanSkyguard,
  alchemistsGift,
  ambassadorOak,
  ancestralAnger,
  ancestralBlade,
  ancientGreenwarden,
  anepVizierOfHazoret,
  angelOfMercy,
  angelOfVitality,
  angelicCub,
  angelicEdict,
  angelicGift,
  anjesRavager,
  apheliaViperWhisperer,
  arborArmament,
  archaeomancer,
  archfiendsVessel,
  archonOfFallingStars,
  archonOfSunsGrace,
  arenaAthlete,
  argivianPhalanx,
  armorcraftJudge,
  armoredKincaller,
  armyOfTheDamned,
  arrogantOutlaw,
  ashBarrens,
  audaciousThief,
  audacity,
  augurOfBolas,
  avenReedstalker,
  avernaTheChaosBloom,
  azureDrake,
  balothGorger,
  balothWoodcrasher,
  balustradeSpy,
  bandTogether,
  banisherPriest,
  banishingLight,
  basrisAcolyte,
  basrisLieutenant,
  basrisSolidarity,
  bastionOfRemembrance,
  batheInDragonfire,
  battleCryGoblin,
  battleRattleShaman,
  battlefieldPromotion,
  battlefieldScavenger,
  beetlebackChief,
  belligerentGuest,
  bigPlay,
  biogenicUpgrade,
  bishopsSoldier,
  biteDown,
  bituminousBlast,
  bleedDry,
  blinkOfAnEye,
  bloodBeckoning,
  bloodBurglar,
  bloodFeud,
  bloodFountain,
  bloodHypnotist,
  bloodPetalCelebrant,
  bloodbraidElf,
  bloodfireExpert,
  bloodgiftDemon,
  bloodlustInciter,
  bloodthirstyAerialist,
  bloodtitheCollector,
  boggartBrute,
  boldwyrIntimidator,
  bondOfFlourishing,
  bonecallerCleric,
  bonecladNecromancer,
  bountyOfSkemfar,
  brauliosOfPheresBand,
  breachingHippocamp,
  briarbridgeTracker,
  brightmare,
  brigoneSoldierOfMeletis,
  brimazKingOfOreskos,
  brinebornCutthroat,
  brothersYamazaki,
  brushstrider,
  bruteStrength,
  buryInBooks,
  bushwhack,
  bywayCourier,
  cacklingCounterpart,
  cageOfHands,
  canopyBaloth,
  captivatingUnicorn,
  captureSphere,
  carnelianOrbOfDragonkind,
  cartoucheOfKnowledge,
  cartoucheOfSolidarity,
  cartoucheOfZeal,
  cavalierOfGales,
  caveOfTemptation,
  celestialEnforcer,
  celestialUnicorn,
  chainsOfCustody,
  chandrasSpitfire,
  charmbreakerDevils,
  cherishedHatchling,
  chiefOfTheFoundry,
  chillingTrap,
  chokingTethers,
  chosenByHeliod,
  chromaticLantern,
  chromeProwler,
  clearShot,
  cleonMerryChampion,
  cliffhavenKitesail,
  cloudkinSeer,
  coatWithVenom,
  colossalDreadmaw,
  combatCelebrant,
  communeWithDinosaurs,
  concentrate,
  conclaveTribunal,
  contractKilling,
  coordinatedAssault,
  crawlFromTheCellar,
  creepingBloodsucker,
  crimsonWisps,
  crookedCustodian,
  crosswayTroublemakers,
  cruelWitness,
  crystacean,
  cyclopsElectromancer,
  cynetteJellyDrover,
  danithaCapashenParagon,
  darkBargain,
  darkConfidant,
  darkSupplicant,
  dauntlessOnslaught,
  dauntlessUnity,
  dawnwingMarshal,
  daybreakChaplain,
  daybreakCombatants,
  deadlyDispute,
  deadlyRiposte,
  dealGoneBad,
  deepAnalysis,
  deepwoodDenizen,
  defendTheCampus,
  defendTheCelestus,
  defenestrate,
  defiantStrike,
  delightfulDiscovery,
  desertOfTheFervent,
  desperateLunge,
  destroyEvil,
  destructiveDigger,
  devouringSwarm,
  dionusElvishArchdruid,
  direFleetHoarder,
  diregrafScavenger,
  disfigure,
  divineArrow,
  divineFavor,
  doomedDissenter,
  doomedNecromancer,
  dragUnder,
  dragonHatchling,
  dragonWhelp,
  dragonsFire,
  dragonlordsServant,
  draugrThoughtThief,
  dreadfulApathy,
  dreadhordeArcanist,
  dreadhound,
  dropkickBomber,
  drossHopper,
  droverOfTheMighty,
  drowsingTyrannodon,
  druidOfTheAnima,
  durableCoilbug,
  duskMangler,
  duskshellCrawler,
  dwynensElite,
  eagerConstruct,
  eatenAlive,
  eerieSoultender,
  eidolonOfAstralWinds,
  elderfangDisciple,
  eliteSkirmisher,
  elvishArchdruid,
  elvishVisionary,
  emberhornMinotaur,
  endlessCockroaches,
  enlistedWurm,
  entomberExarch,
  epicureOfBlood,
  eternalTaskmaster,
  everethViceroyOfPlunder,
  evolvingWilds,
  exclusionMage,
  expeditionChampion,
  expeditionDiviner,
  expeditionRaptor,
  expeditionSkulker,
  expendableLackey,
  experimentalAviator,
  explore,
  exsanguinate,
  extinguishTheLight,
  eyeCollector,
  fadingHope,
  faerieSeer,
  faerieVandal,
  faithsFetters,
  faithfulPikemaster,
  fakeYourOwnDeath,
  falkenrathCelebrants,
  falkenrathMarauders,
  falkenrathNoble,
  fanaticalFirebrand,
  fathomFleetFirebrand,
  favoredHoplite,
  favoredOfIroas,
  felidarSovereign,
  fencingAce,
  fiendishDuo,
  fierceWitchstalker,
  fieryFall,
  filigreeAttendant,
  fireProphecy,
  firebrandArcher,
  fireshrieker,
  firespitterWhelp,
  fissureWizard,
  fistsOfFlame,
  flameBlessedBolt,
  flamesOfTheFirebrand,
  fling,
  flutterfox,
  forTheFamily,
  forest,
  forgottenAncient,
  forgottenCave,
  foulPlay,
  fretworkColony,
  frontlineHeroism,
  frostTrickster,
  fumulusTheInfestation,
  fungalPlots,
  furiousReprisal,
  fusionElemental,
  garruksPackleader,
  garrukCallerOfBeasts,
  gavonySilversmith,
  gearseekerSerpent,
  generalKreatTheBoltbringer,
  generousPup,
  ghaltaPrimalHunger,
  ghirapurGuide,
  ghituEncampment,
  giadaFontOfHope,
  giantGrowth,
  giantOpportunity,
  giftOfFangs,
  giftOfTheGargantuan,
  gildedScuttler,
  gingerbrute,
  girdForBattle,
  glimmerbell,
  gloryBearers,
  gluttonousGuest,
  gnarlidColony,
  gnawingZombie,
  goForth,
  goForTheThroat,
  goblinArsonist,
  goblinDarkDwellers,
  goblinFireslinger,
  goblinGoliath,
  goblinRabblemaster,
  goblinResearcher,
  goblinSmuggler,
  goblinSurprise,
  goblinTrailblazer,
  godsend,
  goldenTailDisciple,
  gomaFadaVanguard,
  goremand,
  gorexTheTombshell,
  gorgingVulture,
  gorgonFlail,
  gornogTheRedReaper,
  graveStrength,
  gravebladeMarauder,
  gravedigger,
  grazingGladehart,
  greenwoodSentinel,
  grimBounty,
  groundswell,
  guardianIdol,
  gustOfWind,
  guttersnipe,
  harrow,
  harvesterOfSouls,
  hauntingFigment,
  heartsOnFire,
  heartstabberMosquito,
  heirOfTheAncientFang,
  hellkiteWhelp,
  heraldOfWar,
  heraldOfTheSun,
  heroOfTheGames,
  hexgoldHoverwings,
  highRiseSawjack,
  hinterlandSanctifier,
  hoodedBlightfang,
  howlingBanshee,
  hungryMegasloth,
  huntersEdge,
  hurskaSweetTooth,
  impeccableTiming,
  incorrigibleYouths,
  indomitableWill,
  infernalGrasp,
  infuriate,
  ingeniousLeonin,
  insatiableAppetite,
  insolentNeonate,
  inspiringOverseer,
  invigoratedRampage,
  invigoratingSurge,
  ipnuRivulet,
  isarethTheAwakener,
  island,
  ivoraInsatiableHeir,
  ivyLaneDenizen,
  ixallisDiviner,
  jadelightRanger,
  jayasFirenado,
  jiangYangguWildcrafter,
  jubilantMascot,
  jungleDelver,
  kabiraCrossroads,
  kapshoKitefins,
  karganIntimidator,
  kazanduNectarpot,
  kazanduStomper,
  keldonRaider,
  killingGlare,
  kilnFiend,
  kindledFury,
  kingOfThePride,
  kodamaOfTheWestTree,
  komasFaithful,
  krenkosCommand,
  krenkoTinStreetKingpin,
  krosanTusker,
  krovikanMist,
  kruinStriker,
  kujarSeedsculptor,
  latNamAdept,
  lathlissDragonQueen,
  leafCrownedVisionary,
  leoninScimitar,
  leoninVanguard,
  leoninOfTheLostPride,
  lightOfHope,
  lightOfTheLegion,
  lightTheWay,
  lightwalker,
  lilianaDeathsMajesty,
  llanowarElves,
  llanowarVisionary,
  lockedInTheCemetery,
  lonelySandbar,
  lordOfTheUnreal,
  lotusCobra,
  maceOfTheValiant,
  maelstromColossus,
  majesticMetamorphosis,
  makeAStand,
  malcatorsWatcher,
  malfunction,
  maraleafRider,
  markovBlademaster,
  markovEnforcer,
  markovRetribution,
  markovWarlord,
  marwynTheNurturer,
  maskedBlackguard,
  maulOfTheSkyclaves,
  memorialToFolly,
  memorialToGenius,
  memorialToGlory,
  mentorOfTheMeek,
  merfolkBranchwalker,
  merfolkPupil,
  mesaUnicorn,
  metalspinnersPuzzleknot,
  midnightAssassin,
  mightOfTheMasses,
  mikaeusTheLunarch,
  militantInquisitor,
  minotaurSureshot,
  mirranBardiche,
  mirrorwingDragon,
  moanOfTheUnhallowed,
  moggFlunkies,
  moldgrafMillipede,
  momentOfCraving,
  momentOfHeroism,
  momentOfTriumph,
  moodmarkPainter,
  moonCircuitHacker,
  moonsnareSpecialist,
  morbidOpportunist,
  morkrutBehemoth,
  morkrutNecropod,
  mountain,
  mowuLoyalCompanion,
  muYanlingSkyDancer,
  murasaRanger,
  murder,
  murmuringMystic,
  museDrake,
  myrEnforcer,
  mysticSkyfish,
  nabanDeanOfIteration,
  nadirKraken,
  naiadOfHiddenCoves,
  nantukoHusk,
  nazarTheVelvetFang,
  necropolisRegent,
  necroticWound,
  neerdivDeviousDiver,
  nefCropEntangler,
  neonatesRush,
  networkDisruptor,
  nightsWhisper,
  nightveilSprite,
  ninjaOfTheDeepHours,
  nullpriestOfOblivion,
  nykthosParagon,
  nyxFleeceRam,
  obstinateBaloth,
  ojutaiExemplars,
  omenOfTheSea,
  oneirophage,
  openFire,
  opportunity,
  opt,
  oranRiefOoze,
  orchardStrider,
  organHoarder,
  ornithopterOfParadise,
  orochiMergeKeeper,
  outflank,
  overcome,
  overflowingInsight,
  overwhelm,
  owlFamiliar,
  ozoxTheClatteringKing,
  pacifism,
  padeemConsulOfInnovation,
  paladinOfTheBloodstained,
  paradiseDruid,
  parhelionPatrol,
  patchworkAutomaton,
  pathmakerInitiate,
  patronOfTheValiant,
  persistentSpecimen,
  pestermite,
  phantasmalForm,
  phantasmalShieldback,
  phantomNinja,
  pharikasChosen,
  pigmentStorm,
  pilferingImp,
  pitilessPlunderer,
  plagonLordOfTheBeach,
  plains,
  plateArmor,
  playWithFire,
  polJamaarIllusionist,
  powerstoneFracture,
  predatorsStrike,
  pridemalkin,
  priestOfForgottenGods,
  priestOfGix,
  primevalBounty,
  primevalHerald,
  propheticPrism,
  prosperousThief,
  psemillaMeletianPoet,
  purpleCrystalCrab,
  pyrophobia,
  qalaAjanisPridemate,
  quirionBeastcaller,
  raiseTheAlarm,
  rallyOfWings,
  rampantGrowth,
  rapaciousDragon,
  razorgrassInvoker,
  readTheBones,
  realmSeekers,
  reaperFromTheAbyss,
  reassemblingSkeleton,
  recklessAmplimancer,
  recklessImpulse,
  recklessScholar,
  recruitmentOfficer,
  recumbentBliss,
  relicAxe,
  reliefCaptain,
  remand,
  renegadeTactics,
  repelTheDarkness,
  resistanceReunited,
  resistanceSkywarden,
  retreatToKazandu,
  revTitheExtractor,
  revitalize,
  revokeDemise,
  rhoxFaithmender,
  righteousValkyrie,
  rionyaFireDancer,
  rishkarPeemaRenegade,
  rodolfDuskbringer,
  roilEruption,
  ronomUnicorn,
  runAshore,
  ruthlessKnave,
  ruthlessTechnomancer,
  saiMasterThopterist,
  sanctumSeeker,
  sandsteppeOutcast,
  sandstormCrasher,
  sangromancer,
  saprolingMigration,
  sarkhansRage,
  sarkhanFireblood,
  satyrHoplite,
  saurianSymbiote,
  savageStomp,
  savannahLions,
  scavengedBlade,
  scholarOfCombustion,
  scionOfDarkness,
  scionOfOpulence,
  scionOfTheSwarm,
  scourgeOfTheUndercity,
  screamingSwarm,
  scythecatCub,
  searchPartyCaptain,
  seatOfTheSynod,
  secludedSteppe,
  seizeTheSpoils,
  serpentAssassin,
  serpentineAmbush,
  serraAngel,
  serrasEmbrace,
  servantOfTheScale,
  severedStrands,
  shamblingGhast,
  shardlessOutlander,
  shieldMare,
  shimmerDragon,
  shipwreckDowser,
  shock,
  shoreKeeper,
  shorecomberCrab,
  shoulderToShoulder,
  shroofusSproutsire,
  sigiledStarfish,
  silentDeparture,
  skemfarShadowsage,
  skyEelSchool,
  skyclavePickAxe,
  skymarchBloodletter,
  slimebind,
  slimyPiper,
  slinzaTheSpikedStampede,
  smokeShroud,
  snakeskinVeil,
  snappingGnarlid,
  somberwaldBeastmaster,
  soulRead,
  soulSear,
  sparktongueDragon,
  speakeasyServer,
  speakerOfTheHeavens,
  spectralSailor,
  spellgorgerWeird,
  sphinxOfEnlightenment,
  spinedTyrranax,
  spiritedCompanion,
  sporeCrawler,
  sporeSwarm,
  sporecrownThallid,
  sporemound,
  spriteNoble,
  squadCaptain,
  stalwartValkyrie,
  starPupil,
  starfieldMystic,
  starlightSnare,
  starlitMantle,
  starnheimCourser,
  starnheimMemento,
  steadfastSentry,
  steadfastUnicorn,
  stingingLionfish,
  stitchedDrake,
  stolenVitality,
  stolenByTheFae,
  stoneHavenOutfitter,
  stonyStrength,
  strongholdConfessor,
  subtleStrike,
  suddenInsight,
  sunbladeSamurai,
  sungracePegasus,
  sunhomeStalwart,
  sunmanePegasus,
  sunspearShikari,
  supremeWill,
  sutinaSpeakerOfTheTajuru,
  swamp,
  swarmOfBloodflies,
  swiftResponse,
  syrElenoraTheDiscerning,
  taboraxHopesDemise,
  taekoThePatientAvalanche,
  tailSwipe,
  tajuruPathwarden,
  takeUpTheShield,
  teferisAgelessInsight,
  tenacity,
  terramorphicExpanse,
  territorialScythecat,
  tethmosHighPriest,
  thievesGuildEnforcer,
  thievesTools,
  thirstingBloodlord,
  thopterArchitect,
  thopterMechanic,
  thornwealdArcher,
  thoughtMonitor,
  thoughtcast,
  thrashingBrontodon,
  thrivingBluff,
  thrivingGrove,
  thrivingHeath,
  thrivingIsle,
  thrivingMoor,
  thryxTheSuddenStorm,
  thunderingSpineback,
  thuridMareOfDestiny,
  tideSkimmer,
  tidepoolTurtle,
  timeToFeed,
  tirelessProvisioner,
  tirelessTracker,
  titansStrength,
  tolarianKraken,
  topiaryStomper,
  tormentOfScarabs,
  toughCookie,
  toweringWaveMystic,
  tragicSlip,
  trailOfCrumbs,
  treasureKeeper,
  trialOfKnowledge,
  trialOfZeal,
  triplicateSpirits,
  trueheartTwins,
  trustyRetriever,
  tukatongueThallid,
  twinferno,
  typhoidRats,
  tyvarKell,
  ukudCobra,
  ulcerate,
  ulvenwaldMysteries,
  uncagedFury,
  uncomfortableChill,
  undeadButler,
  undercellarMyconid,
  undercityScrounger,
  undergrowthChampion,
  underseaInvader,
  universalSolvent,
  unleashFury,
  unstoppableOgre,
  urdnanDromokaWarrior,
  urgeToFeed,
  valkyrieHarbinger,
  valkyriesSword,
  valorousStance,
  vampireNighthawk,
  vampireScrivener,
  vampireOfTheDireMoon,
  vampiricFury,
  vaultOfWhispers,
  veneratedLoxodon,
  venomousHierophant,
  venserShaperSavant,
  verdelothTheAncient,
  vexingGull,
  viciousConquistador,
  vilisBrokerOfBlood,
  villageRites,
  violentOutburst,
  virusBeetle,
  vitoThornOfTheDuskRose,
  voiceOfTheWoods,
  voldarenAmbusher,
  voldarenDuelist,
  voldarenEpicure,
  volleyVeteran,
  voraciousGreatshark,
  vraskasFinisher,
  wailingGhoul,
  wakedancer,
  wakerOfWaves,
  wallOfLostThoughts,
  warbriarBlessing,
  wardenOfEvosIsle,
  waterkinShaman,
  wavebreakHippocamp,
  weaselbackRedcap,
  weaverOfLightning,
  whirlermaker,
  whirlwindDenial,
  wildfireElemental,
  windStrider,
  windcallerAven,
  windreaderSphinx,
  windstormDrake,
  wingedWords,
  wingsteedRider,
  witchingWell,
  wolfridersSaddle,
  woodlandChampion,
  woodlandLiege,
  wreckingCrew,
  wrigglingGrub,
  yaroksWavecrasher,
  youngPyromancer,
  youthfulValkyrie,
  zadaHedronGrinder,
  zealotOfTheGodPharaoh,
  zealousConscripts
]

end Mtg.Engine.Catalog
