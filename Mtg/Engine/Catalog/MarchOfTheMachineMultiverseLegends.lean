import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.CommanderMasters
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.RavnicaRemastered
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.StarTrekStardates

/-!
# March of the Machine Multiverse Legends catalog

Oracle characteristics for every unique playable card in *March of the
Machine Multiverse Legends* (MUL). Each new card is defined by its official
Gatherer Oracle text, and every rules line is modeled: no card keeps a line
as printed text. Reprints already defined in earlier catalog modules are reused
directly.

Source: Gatherer set `MUL` (https://gatherer.wizards.com/sets/MUL; 65 English
entries deduplicating to 65 unique playable Oracle cards: 36 new cards,
plus 29 reprints).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aegarTheFreezingFlame : CardDef :=
  fromOracle [
    "Aegar, the Freezing Flame",
    "{1}{U}{R}",
    "Legendary Creature — Giant Wizard",
    "3/3",
    "Whenever a creature or planeswalker an opponent controls is dealt excess damage, if a Giant, Wizard, or spell you controlled dealt damage to it this turn, draw a card."
  ]

def atraxaPraetorsVoice : CardDef :=
  fromOracle [
    "Atraxa, Praetors' Voice",
    "{G}{W}{U}{B}",
    "Legendary Creature — Phyrexian Angel Horror",
    "4/4",
    "Flying, vigilance, deathtouch, lifelink",
    "At the beginning of your end step, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def atrisOracleOfHalfTruths : CardDef :=
  fromOracle [
    "Atris, Oracle of Half-Truths",
    "{2}{U}{B}",
    "Legendary Creature — Human Advisor",
    "3/2",
    "Menace",
    "When Atris enters, target opponent looks at the top three cards of your library and separates them into a face-down pile and a face-up pile. Put one pile into your hand and the other into your graveyard."
  ]

def baralChiefOfCompliance : CardDef :=
  fromOracle [
    "Baral, Chief of Compliance",
    "{1}{U}",
    "Legendary Creature — Human Wizard",
    "1/3",
    "Instant and sorcery spells you cast cost {1} less to cast.",
    "Whenever a spell or ability you control counters a spell, you may draw a card. If you do, discard a card."
  ]

def daxosBlessedByTheSun : CardDef :=
  fromOracle [
    "Daxos, Blessed by the Sun",
    "{W}{W}",
    "Legendary Enchantment Creature — Demigod",
    "2/*",
    "Daxos's toughness is equal to your devotion to white. (Each {W} in the mana costs of permanents you control counts toward your devotion to white.)",
    "Whenever another creature you control enters or dies, you gain 1 life."
  ]

def eleshNornGrandCenobite : CardDef :=
  fromOracle [
    "Elesh Norn, Grand Cenobite",
    "{5}{W}{W}",
    "Legendary Creature — Phyrexian Praetor",
    "4/7",
    "Vigilance",
    "Other creatures you control get +2/+2.",
    "Creatures your opponents control get -2/-2."
  ]

def ezuriClawOfProgress : CardDef :=
  fromOracle [
    "Ezuri, Claw of Progress",
    "{2}{G}{U}",
    "Legendary Creature — Phyrexian Elf Warrior",
    "3/3",
    "Whenever a creature you control with power 2 or less enters, you get an experience counter.",
    "At the beginning of combat on your turn, put X +1/+1 counters on another target creature you control, where X is the number of experience counters you have."
  ]

def firesongAndSunspeaker : CardDef :=
  fromOracle [
    "Firesong and Sunspeaker",
    "{4}{R}{W}",
    "Legendary Creature — Minotaur Cleric",
    "4/6",
    "Red instant and sorcery spells you control have lifelink.",
    "Whenever a white instant or sorcery spell causes you to gain life, Firesong and Sunspeaker deals 3 damage to target creature or player."
  ]

def firjaJudgeOfValor : CardDef :=
  fromOracle [
    "Firja, Judge of Valor",
    "{2}{W}{B}{B}",
    "Legendary Creature — Angel Cleric",
    "2/4",
    "Flying, lifelink",
    "Whenever you cast your second spell each turn, look at the top three cards of your library. Put one of them into your hand and the rest into your graveyard."
  ]

def gyrudaDoomOfDepths : CardDef :=
  fromOracle [
    "Gyruda, Doom of Depths",
    "{4}{U/B}{U/B}",
    "Legendary Creature — Demon Kraken",
    "6/6",
    "Companion — Your starting deck contains only cards with even mana values. (If this card is your chosen companion, you may put it into your hand from outside the game for {3} as a sorcery.)",
    "When Gyruda enters, each player mills four cards. Put a creature card with an even mana value from among the milled cards onto the battlefield under your control."
  ]

def horobiDeathsWail : CardDef :=
  fromOracle [
    "Horobi, Death's Wail",
    "{2}{B}{B}",
    "Legendary Creature — Spirit",
    "4/4",
    "Flying",
    "Whenever a creature becomes the target of a spell or ability, destroy that creature."
  ]

def imotiCelebrantOfBounty : CardDef :=
  fromOracle [
    "Imoti, Celebrant of Bounty",
    "{3}{G}{U}",
    "Legendary Creature — Snake Druid",
    "3/1",
    "Cascade (When you cast this spell, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order.)",
    "Spells you cast with mana value 6 or greater have cascade."
  ]

def jinGitaxiasCoreAugur : CardDef :=
  fromOracle [
    "Jin-Gitaxias, Core Augur",
    "{8}{U}{U}",
    "Legendary Creature — Phyrexian Praetor",
    "5/4",
    "Flash",
    "At the beginning of your end step, draw seven cards.",
    "Each opponent's maximum hand size is reduced by seven."
  ]

def kaheeraTheOrphanguard : CardDef :=
  fromOracle [
    "Kaheera, the Orphanguard",
    "{1}{G/W}{G/W}",
    "Legendary Creature — Cat Beast",
    "3/2",
    "Companion — Each creature card in your starting deck is a Cat, Elemental, Nightmare, Dinosaur, or Beast card. (If this card is your chosen companion, you may put it into your hand from outside the game for {3} as a sorcery.)",
    "Vigilance",
    "Each other creature you control that's a Cat, Elemental, Nightmare, Dinosaur, or Beast gets +1/+1 and has vigilance."
  ]

def kroxaTitanOfDeathsHunger : CardDef :=
  fromOracle [
    "Kroxa, Titan of Death's Hunger",
    "{B}{R}",
    "Legendary Creature — Elder Giant",
    "6/6",
    "When Kroxa enters, sacrifice it unless it escaped.",
    "Whenever Kroxa enters or attacks, each opponent discards a card, then each opponent who didn't discard a nonland card this way loses 3 life.",
    "Escape—{B}{B}{R}{R}, Exile five other cards from your graveyard. (You may cast this card from your graveyard for its escape cost.)"
  ]

def kwendePrideOfFemeref : CardDef :=
  fromOracle [
    "Kwende, Pride of Femeref",
    "{3}{W}",
    "Legendary Creature — Human Knight",
    "2/2",
    "Double strike",
    "Creatures you control with first strike have double strike."
  ]

def lathielTheBounteousDawn : CardDef :=
  fromOracle [
    "Lathiel, the Bounteous Dawn",
    "{2}{G}{W}",
    "Legendary Creature — Unicorn",
    "2/2",
    "Lifelink",
    "At the beginning of each end step, if you gained life this turn, distribute up to that many +1/+1 counters among any number of other target creatures."
  ]

def lurrusOfTheDreamDen : CardDef :=
  fromOracle [
    "Lurrus of the Dream-Den",
    "{1}{W/B}{W/B}",
    "Legendary Creature — Cat Nightmare",
    "3/2",
    "Companion — Each permanent card in your starting deck has mana value 2 or less. (If this card is your chosen companion, you may put it into your hand from outside the game for {3} as a sorcery.)",
    "Lifelink",
    "Once during each of your turns, you may cast a permanent spell with mana value 2 or less from your graveyard."
  ]

def lutriTheSpellchaser : CardDef :=
  fromOracle [
    "Lutri, the Spellchaser",
    "{1}{U/R}{U/R}",
    "Legendary Creature — Elemental Otter",
    "3/2",
    "Companion — Each nonland card in your starting deck has a different name. (If this card is your chosen companion, you may put it into your hand from outside the game for {3} as a sorcery.)",
    "Flash",
    "When Lutri enters, if you cast it, copy target instant or sorcery spell you control. You may choose new targets for the copy."
  ]

def oboshThePreypiercer : CardDef :=
  fromOracle [
    "Obosh, the Preypiercer",
    "{3}{B/R}{B/R}",
    "Legendary Creature — Hellion Horror",
    "3/5",
    "Companion — Your starting deck contains only cards with odd mana values and land cards. (If this card is your chosen companion, you may put it into your hand from outside the game for {3} as a sorcery.)",
    "If a source you control with an odd mana value would deal damage to a permanent or player, it deals double that damage to that permanent or player instead."
  ]

def radhaCoalitionWarlord : CardDef :=
  fromOracle [
    "Radha, Coalition Warlord",
    "{2}{R}{G}",
    "Legendary Creature — Elf Warrior",
    "3/3",
    "Domain — Whenever Radha becomes tapped, another target creature you control gets +X/+X until end of turn, where X is the number of basic land types among lands you control."
  ]

def raffWeatherlightStalwart : CardDef :=
  fromOracle [
    "Raff, Weatherlight Stalwart",
    "{W}{U}",
    "Legendary Creature — Human Wizard",
    "1/3",
    "Whenever you cast an instant or sorcery spell, you may tap two untapped creatures you control. If you do, draw a card.",
    "{3}{W}{W}: Creatures you control get +1/+1 and gain vigilance until end of turn."
  ]

def renataCalledToTheHunt : CardDef :=
  fromOracle [
    "Renata, Called to the Hunt",
    "{2}{G}{G}",
    "Legendary Enchantment Creature — Demigod",
    "*/3",
    "Renata's power is equal to your devotion to green. (Each {G} in the mana costs of permanents you control counts toward your devotion to green.)",
    "Each other creature you control enters with an additional +1/+1 counter on it."
  ]

def reyavMasterSmith : CardDef :=
  fromOracle [
    "Reyav, Master Smith",
    "{R}{W}",
    "Legendary Creature — Dwarf Artificer",
    "2/2",
    "Whenever a creature you control that's enchanted or equipped attacks, that creature gains double strike until end of turn."
  ]

def ronaSheoldredsFaithful : CardDef :=
  fromOracle [
    "Rona, Sheoldred's Faithful",
    "{1}{U}{B}{B}",
    "Legendary Creature — Human Wizard",
    "3/4",
    "Whenever you cast an instant or sorcery spell, each opponent loses 1 life.",
    "You may cast this card from your graveyard by discarding two cards in addition to paying its other costs."
  ]

def seizanPerverterOfTruth : CardDef :=
  fromOracle [
    "Seizan, Perverter of Truth",
    "{3}{B}{B}",
    "Legendary Creature — Demon Spirit",
    "6/5",
    "At the beginning of each player's upkeep, that player loses 2 life and draws two cards."
  ]

def shannaSisaysLegacy : CardDef :=
  fromOracle [
    "Shanna, Sisay's Legacy",
    "{G}{W}",
    "Legendary Creature — Human Warrior",
    "0/0",
    "Shanna can't be the target of abilities your opponents control.",
    "Shanna gets +1/+1 for each creature you control."
  ]

def sheoldredWhisperingOne : CardDef :=
  fromOracle [
    "Sheoldred, Whispering One",
    "{5}{B}{B}",
    "Legendary Creature — Phyrexian Praetor",
    "6/6",
    "Swampwalk (This creature can't be blocked as long as defending player controls a Swamp.)",
    "At the beginning of your upkeep, return target creature card from your graveyard to the battlefield.",
    "At the beginning of each opponent's upkeep, that player sacrifices a creature of their choice."
  ]

def squeeTheImmortal : CardDef :=
  fromOracle [
    "Squee, the Immortal",
    "{1}{R}{R}",
    "Legendary Creature — Goblin",
    "2/1",
    "You may cast this card from your graveyard or from exile."
  ]

def taigamOjutaiMaster : CardDef :=
  fromOracle [
    "Taigam, Ojutai Master",
    "{2}{W}{U}",
    "Legendary Creature — Human Monk",
    "3/4",
    "Instant, sorcery, and Dragon spells you control can't be countered.",
    "Whenever you cast an instant or sorcery spell from your hand, if Taigam attacked this turn, that spell gains rebound. (Exile the spell as it resolves. At the beginning of your next upkeep, you may cast that card from exile without paying its mana cost.)"
  ]

def thaliaGuardianOfThraben : CardDef :=
  fromOracle [
    "Thalia, Guardian of Thraben",
    "{1}{W}",
    "Legendary Creature — Human Soldier",
    "2/1",
    "First strike",
    "Noncreature spells cost {1} more to cast."
  ]

def tymaretChosenFromDeath : CardDef :=
  fromOracle [
    "Tymaret, Chosen from Death",
    "{B}{B}",
    "Legendary Enchantment Creature — Demigod",
    "2/*",
    "Tymaret's toughness is equal to your devotion to black. (Each {B} in the mana costs of permanents you control counts toward your devotion to black.)",
    "{1}{B}: Exile up to two target cards from graveyards. You gain 1 life for each creature card exiled this way."
  ]

def umoriTheCollector : CardDef :=
  fromOracle [
    "Umori, the Collector",
    "{2}{B/G}{B/G}",
    "Legendary Creature — Ooze",
    "4/5",
    "Companion — Each nonland card in your starting deck shares a card type. (If this card is your chosen companion, you may put it into your hand from outside the game for {3} as a sorcery.)",
    "As Umori enters, choose a card type.",
    "Spells you cast of the chosen type cost {1} less to cast."
  ]

def urabraskTheHidden : CardDef :=
  fromOracle [
    "Urabrask the Hidden",
    "{3}{R}{R}",
    "Legendary Creature — Phyrexian Praetor",
    "4/4",
    "Creatures you control have haste.",
    "Creatures your opponents control enter tapped."
  ]

def vorinclexVoiceOfHunger : CardDef :=
  fromOracle [
    "Vorinclex, Voice of Hunger",
    "{6}{G}{G}",
    "Legendary Creature — Phyrexian Praetor",
    "7/6",
    "Trample",
    "Whenever you tap a land for mana, add one mana of any type that land produced.",
    "Whenever an opponent taps a land for mana, that land doesn't untap during its controller's next untap step."
  ]

def zirdaTheDawnwaker : CardDef :=
  fromOracle [
    "Zirda, the Dawnwaker",
    "{1}{R/W}{R/W}",
    "Legendary Creature — Elemental Fox",
    "3/3",
    "Companion — Each permanent card in your starting deck has an activated ability. (If this card is your chosen companion, you may put it into your hand from outside the game for {3} as a sorcery.)",
    "Abilities you activate that aren't mana abilities cost {2} less to activate. This effect can't reduce the mana in that cost to less than one mana.",
    "{1}, {T}: Target creature can't block this turn."
  ]

/-- Every unique playable card in *March of the Machine Multiverse Legends* (MUL). -/
@[irreducible, noinline] def marchOfTheMachineMultiverseLegendsCards : Array CardDef := #[
  aegarTheFreezingFlame,
  anafenzaKinTreeSpirit,
  arixmethesSlumberingIsle,
  atraxaPraetorsVoice,
  atrisOracleOfHalfTruths,
  aureliaTheWarleader,
  ayaraFirstOfLocthwain,
  baralChiefOfCompliance,
  brudicladTelchorEngineer,
  captainLanneryStorm,
  daxosBlessedByTheSun,
  dinaSoulSteeper,
  eleshNornGrandCenobite,
  emryLurkerOfTheLoch,
  ezuriClawOfProgress,
  firesongAndSunspeaker,
  firjaJudgeOfValor,
  fynnTheFangbearer,
  goreclawTerrorOfQalSisma,
  grimgrinCorpseBorn,
  gyrudaDoomOfDepths,
  horobiDeathsWail,
  imotiCelebrantOfBounty,
  ingaRuneEyes,
  jeganthaTheWellspring,
  jinGitaxiasCoreAugur,
  judithTheScourgeDiva,
  juriMasterOfTheRevue,
  kaheeraTheOrphanguard,
  kenrithTheReturnedKing,
  kerugaTheMacrosage,
  kroxaTitanOfDeathsHunger,
  kwendePrideOfFemeref,
  lathielTheBounteousDawn,
  lurrusOfTheDreamDen,
  lutriTheSpellchaser,
  nivMizzetReborn,
  oboshThePreypiercer,
  radhaCoalitionWarlord,
  raffWeatherlightStalwart,
  ragavanNimblePilferer,
  renataCalledToTheHunt,
  reyavMasterSmith,
  ronaSheoldredsFaithful,
  seizanPerverterOfTruth,
  shannaSisaysLegacy,
  sheoldredWhisperingOne,
  skithiryxTheBlightDragon,
  squeeTheImmortal,
  sramSeniorEdificer,
  taigamOjutaiMaster,
  tetsukoUmezawaFugitive,
  teysaKarlov,
  thaliaGuardianOfThraben,
  tymaretChosenFromDeath,
  umoriTheCollector,
  urabraskTheHidden,
  valdukKeeperOfTheFlame,
  vorinclexVoiceOfHunger,
  yargleGluttonOfUrborg,
  yarokTheDesecrated,
  yedoraGraveGardener,
  yorionSkyNomad,
  zadaHedronGrinder,
  zirdaTheDawnwaker
]

end Mtg.Engine.Catalog
