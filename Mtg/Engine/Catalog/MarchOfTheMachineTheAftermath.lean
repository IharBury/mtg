import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.TarkirDragonstormCommander

/-!
# March of the Machine: The Aftermath catalog

Oracle characteristics for every unique playable card in *March of the
Machine: The Aftermath* (MAT). Each new card is defined by its official
Gatherer Oracle text, and every rules line is modeled: no card keeps a line
as printed text. Reprints already defined in earlier catalog modules are reused
directly.

Source: Gatherer set `MAT` (https://gatherer.wizards.com/sets/MAT; 230 English
entries deduplicating to 50 unique playable Oracle cards: 44 new cards,
plus 6 reprints).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def animistsMight : CardDef :=
  fromOracle [
    "Animist's Might",
    "{2}{G}",
    "Sorcery",
    "This spell costs {2} less to cast if it targets a legendary creature you control.",
    "Target creature you control deals damage equal to twice its power to target creature or planeswalker you don't control."
  ]

def arniMetalbrow : CardDef :=
  fromOracle [
    "Arni Metalbrow",
    "{2}{R}",
    "Legendary Creature — Human Berserker",
    "3/3",
    "Whenever a creature you control attacks or enters attacking, you may pay {1}{R}. If you do, you may put a creature card with mana value less than that creature's mana value from your hand onto the battlefield tapped and attacking."
  ]

def ayarasOathsworn : CardDef :=
  fromOracle [
    "Ayara's Oathsworn",
    "{1}{B}",
    "Creature — Human Knight",
    "2/2",
    "Menace",
    "Whenever this creature deals combat damage to a player, if it has fewer than four +1/+1 counters on it, put a +1/+1 counter on it. Then if it has exactly four +1/+1 counters on it, search your library for a card, put it into your hand, then shuffle."
  ]

def blotOut : CardDef :=
  fromOracle [
    "Blot Out",
    "{2}{B}",
    "Instant",
    "Target opponent exiles a creature or planeswalker they control with the greatest mana value among creatures and planeswalkers they control."
  ]

def calixGuidedByFate : CardDef :=
  fromOracle [
    "Calix, Guided by Fate",
    "{1}{G}{W}",
    "Legendary Enchantment Creature — Human Druid",
    "2/2",
    "Constellation — Whenever Calix or another enchantment you control enters, put a +1/+1 counter on target creature.",
    "Whenever Calix or an enchanted creature you control deals combat damage to a player, you may create a token that's a copy of a nonlegendary enchantment you control. Do this only once each turn."
  ]

def campusRenovation : CardDef :=
  fromOracle [
    "Campus Renovation",
    "{3}{R}{W}",
    "Sorcery",
    "Return up to one target artifact or enchantment card from your graveyard to the battlefield. Exile the top two cards of your library. Until the end of your next turn, you may play those cards."
  ]

def coppercoatVanguard : CardDef :=
  fromOracle [
    "Coppercoat Vanguard",
    "{1}{W}",
    "Creature — Human Soldier",
    "2/2",
    "Each other Human you control gets +1/+0 and has ward {1}. (Whenever it becomes the target of a spell or ability an opponent controls, counter it unless that player pays {1}.)"
  ]

def cosmicRebirth : CardDef :=
  fromOracle [
    "Cosmic Rebirth",
    "{1}{G}{W}",
    "Instant",
    "Choose target permanent card in your graveyard. If it has mana value 3 or less, you may put it onto the battlefield. If you don't put it onto the battlefield, put it into your hand.",
    "You gain 3 life."
  ]

def danithaNewBenaliasLight : CardDef :=
  fromOracle [
    "Danitha, New Benalia's Light",
    "{1}{G}{W}",
    "Legendary Creature — Human Knight",
    "2/2",
    "Vigilance, trample, lifelink",
    "Once during each of your turns, you may cast an Aura or Equipment spell from your graveyard."
  ]

def deathRattleOni : CardDef :=
  fromOracle [
    "Death-Rattle Oni",
    "{6}{B}",
    "Creature — Demon Spirit",
    "5/4",
    "Flash",
    "This spell costs {2} less to cast for each creature that died this turn.",
    "When this creature enters, destroy all other creatures that were dealt damage this turn."
  ]

def deification : CardDef :=
  fromOracle [
    "Deification",
    "{1}{W}",
    "Enchantment",
    "As this enchantment enters, choose a planeswalker type.",
    "Planeswalkers you control of the chosen type have hexproof.",
    "As long as you control a creature, if damage dealt to a planeswalker you control of the chosen type would result in all loyalty counters on it being removed, instead all but one of those counters are removed."
  ]

def drannithRuins : CardDef :=
  fromOracle [
    "Drannith Ruins",
    "Land",
    "{T}: Add {C}.",
    "{2}, {T}: Put two +1/+1 counters on target non-Human creature that entered this turn."
  ]

def feastOfTheVictoriousDead : CardDef :=
  fromOracle [
    "Feast of the Victorious Dead",
    "{W}{B}",
    "Enchantment",
    "At the beginning of your end step, if one or more creatures died this turn, you gain that much life and distribute that many +1/+1 counters among any number of creatures you control."
  ]

def filterOut : CardDef :=
  fromOracle [
    "Filter Out",
    "{1}{U}{U}",
    "Instant",
    "Return all noncreature, nonland permanents to their owners' hands."
  ]

def goldForgedThopteryx : CardDef :=
  fromOracle [
    "Gold-Forged Thopteryx",
    "{W}{U}",
    "Artifact Creature — Dinosaur Thopter",
    "1/3",
    "Flying, lifelink",
    "Each legendary permanent you control has ward {2}. (Whenever it becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)"
  ]

def harnessedSnubhorn : CardDef :=
  fromOracle [
    "Harnessed Snubhorn",
    "{3}{W}",
    "Creature — Dinosaur",
    "2/5",
    "Vigilance",
    "Whenever this creature deals combat damage to a player, return target artifact or enchantment card from your graveyard to the battlefield."
  ]

def jirinaDauntlessGeneral : CardDef :=
  fromOracle [
    "Jirina, Dauntless General",
    "{W}{B}",
    "Legendary Creature — Human Soldier",
    "2/2",
    "When Jirina enters, exile target player's graveyard.",
    "Sacrifice Jirina: Humans you control gain hexproof and indestructible until end of turn."
  ]

def jolraelVoiceOfZhalfir : CardDef :=
  fromOracle [
    "Jolrael, Voice of Zhalfir",
    "{2}{G}{U}",
    "Legendary Creature — Human Druid",
    "3/3",
    "At the beginning of combat on your turn, up to one target land you control becomes an X/X green and blue Bird creature with flying and haste until end of turn, where X is the number of cards in your hand. It's still a land.",
    "Whenever a land creature you control deals combat damage to a player, draw a card."
  ]

def kioraSovereignOfTheDeep : CardDef :=
  fromOracle [
    "Kiora, Sovereign of the Deep",
    "{3}{G}{U}",
    "Legendary Creature — Merfolk Noble",
    "4/5",
    "Vigilance, ward {3}",
    "Whenever you cast a Kraken, Leviathan, Octopus, or Serpent spell from your hand, look at the top X cards of your library, where X is that spell's mana value. You may cast a spell with mana value less than X from among them without paying its mana cost. Put the rest on the bottom of your library in a random order."
  ]

def kolaghanWarmonger : CardDef :=
  fromOracle [
    "Kolaghan Warmonger",
    "{2}{R}",
    "Creature — Ogre Warrior",
    "3/2",
    "Haste",
    "Whenever this creature attacks, look at the top six cards of your library. You may reveal a Dragon card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def leylineImmersion : CardDef :=
  fromOracle [
    "Leyline Immersion",
    "{3}{G}",
    "Enchantment — Aura",
    "Enchant legendary creature",
    "Enchanted creature has ward {2} and \"{T}: Add five mana in any combination of colors. Spend this mana only to cast spells.\""
  ]

def markovBaron : CardDef :=
  fromOracle [
    "Markov Baron",
    "{2}{B}",
    "Creature — Vampire Noble",
    "2/2",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Lifelink",
    "Other Vampires you control get +1/+1.",
    "Madness {2}{B} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def nahirisResolve : CardDef :=
  fromOracle [
    "Nahiri's Resolve",
    "{3}{R}{W}",
    "Enchantment",
    "Creatures you control get +1/+0 and have haste.",
    "At the beginning of your end step, exile any number of nontoken artifacts and/or creatures you control. Return those cards to the battlefield under their owner's control at the beginning of your next upkeep."
  ]

def nahiriForgedInFury : CardDef :=
  fromOracle [
    "Nahiri, Forged in Fury",
    "{4}{R}{W}",
    "Legendary Creature — Kor Artificer",
    "5/4",
    "Affinity for Equipment (This spell costs {1} less to cast for each Equipment you control.)",
    "Whenever an equipped creature you control attacks, exile the top card of your library. You may play that card this turn. You may cast Equipment spells this way without paying their mana costs."
  ]

def narsetEnlightenedExile : CardDef :=
  fromOracle [
    "Narset, Enlightened Exile",
    "{1}{U}{R}{W}",
    "Legendary Creature — Human Monk",
    "3/4",
    "Creatures you control have prowess.",
    "Whenever Narset attacks, exile target noncreature, nonland card with mana value less than Narset's power from a graveyard and copy it. You may cast the copy without paying its mana cost."
  ]

def nashiMoonsLegacy : CardDef :=
  fromOracle [
    "Nashi, Moon's Legacy",
    "{B}{G}{U}",
    "Legendary Creature — Rat Shaman",
    "3/4",
    "Menace, ward {1}",
    "Whenever Nashi attacks, exile up to one target legendary or Rat card from your graveyard and copy it. You may cast the copy. (You still pay its costs. A copy of a permanent spell becomes a token.)"
  ]

def nissaResurgentAnimist : CardDef :=
  fromOracle [
    "Nissa, Resurgent Animist",
    "{2}{G}",
    "Legendary Creature — Elf Scout",
    "3/3",
    "Landfall — Whenever a land you control enters, add one mana of any color. Then if this is the second time this ability has resolved this turn, reveal cards from the top of your library until you reveal an Elf or Elemental card. Put that card into your hand and the rest on the bottom of your library in a random order."
  ]

def nivMizzetSupreme : CardDef :=
  fromOracle [
    "Niv-Mizzet, Supreme",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Dragon Avatar",
    "5/5",
    "Flying, hexproof from monocolored",
    "Each instant and sorcery card in your graveyard that's exactly two colors has jump-start. (You may cast that card from your graveyard by discarding a card in addition to paying its other costs. Then exile it.)"
  ]

def obNixilisCaptiveKingpin : CardDef :=
  fromOracle [
    "Ob Nixilis, Captive Kingpin",
    "{2}{B}{R}",
    "Legendary Creature — Demon",
    "4/3",
    "Flying, trample",
    "Whenever one or more opponents each lose exactly 1 life, put a +1/+1 counter on Ob Nixilis. Exile the top card of your library. Until your next end step, you may play that card."
  ]

def piaNalaarConsulOfRevival : CardDef :=
  fromOracle [
    "Pia Nalaar, Consul of Revival",
    "{R}{W}",
    "Legendary Creature — Human Artificer",
    "2/3",
    "Thopters you control have haste.",
    "Whenever you play a land from exile or cast a spell from exile, create a 1/1 colorless Thopter artifact creature token with flying."
  ]

def rebuildTheCity : CardDef :=
  fromOracle [
    "Rebuild the City",
    "{3}{B}{R}{G}",
    "Sorcery",
    "Choose target land. Create three tokens that are copies of it, except they're 3/3 creatures in addition to their other types and they have vigilance and menace. (They're affected by summoning sickness.)"
  ]

def recklessHandling : CardDef :=
  fromOracle [
    "Reckless Handling",
    "{1}{R}",
    "Sorcery",
    "Search your library for an artifact card, reveal it, put it into your hand, shuffle, then discard a card at random. If an artifact card was discarded this way, Reckless Handling deals 2 damage to each opponent."
  ]

def roccoStreetChef : CardDef :=
  fromOracle [
    "Rocco, Street Chef",
    "{R}{G}{W}",
    "Legendary Creature — Elf Druid",
    "2/4",
    "At the beginning of your end step, each player exiles the top card of their library. Until your next end step, each player may play the card they exiled this way.",
    "Whenever a player plays a land from exile or casts a spell from exile, you put a +1/+1 counter on target creature and create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def samutVizierOfNaktamun : CardDef :=
  fromOracle [
    "Samut, Vizier of Naktamun",
    "{1}{R}{G}",
    "Legendary Creature — Human Warrior Cleric",
    "2/3",
    "First strike, vigilance, haste",
    "Whenever a creature you control deals combat damage to a player, if that creature entered this turn, draw a card."
  ]

def sigardaFontOfBlessings : CardDef :=
  fromOracle [
    "Sigarda, Font of Blessings",
    "{2}{G}{W}",
    "Legendary Creature — Angel",
    "4/4",
    "Flying",
    "Other permanents you control have hexproof.",
    "You may look at the top card of your library any time.",
    "You may cast Angel spells and Human spells from the top of your library."
  ]

def sparkRupture : CardDef :=
  fromOracle [
    "Spark Rupture",
    "{2}{W}",
    "Enchantment",
    "When this enchantment enters, draw a card.",
    "Each planeswalker with one or more loyalty counters on it loses all abilities and is a creature with power and toughness each equal to the number of loyalty counters on it."
  ]

def tazriStalwartSurvivor : CardDef :=
  fromOracle [
    "Tazri, Stalwart Survivor",
    "{2}{W}",
    "Legendary Creature — Human Warrior",
    "3/3",
    "Each creature you control has \"{T}: Add one mana of any of this creature's colors. Spend this mana only to activate an ability of a creature. Activate only if this creature has another activated ability.\"",
    "{W}{U}{B}{R}{G}, {T}: Mill five cards. Put all creature cards with activated abilities that aren't mana abilities from among the milled cards into your hand."
  ]

def theKenrithsRoyalFuneral : CardDef :=
  fromOracle [
    "The Kenriths' Royal Funeral",
    "{2}{W}{B}",
    "Legendary Enchantment",
    "When The Kenriths' Royal Funeral enters, exile up to two target legendary creature cards from your graveyard. You draw X cards and you lose X life, where X is the greatest mana value among cards exiled this way.",
    "Legendary spells you cast cost {1} less to cast for each card exiled with The Kenriths' Royal Funeral."
  ]

def tolarianContempt : CardDef :=
  fromOracle [
    "Tolarian Contempt",
    "{3}{U}{U}",
    "Enchantment",
    "When this enchantment enters, put a rejection counter on each creature your opponents control.",
    "At the beginning of your end step, for each opponent, choose up to one target creature they control with a rejection counter on it. That creature's owner puts it on their choice of the top or bottom of their library."
  ]

def tranquilFrillback : CardDef :=
  fromOracle [
    "Tranquil Frillback",
    "{2}{G}",
    "Creature — Dinosaur",
    "3/3",
    "When this creature enters, you may pay {G} up to three times. When you pay this cost one or more times, choose up to that many —",
    "• Destroy target artifact or enchantment.",
    "• Exile target player's graveyard.",
    "• You gain 4 life."
  ]

def tyvarTheBellicose : CardDef :=
  fromOracle [
    "Tyvar the Bellicose",
    "{2}{B}{G}",
    "Legendary Creature — Elf Warrior",
    "5/4",
    "Whenever one or more Elves you control attack, they gain deathtouch until end of turn.",
    "Each creature you control has \"Whenever a mana ability of this creature resolves, put a number of +1/+1 counters on it equal to the amount of mana this creature produced. This ability triggers only once each turn.\""
  ]

def undercityUpheaval : CardDef :=
  fromOracle [
    "Undercity Upheaval",
    "{1}{G}{G}",
    "Sorcery",
    "Undergrowth — Distribute X +1/+1 counters among any number of target creatures you control, where X is the number of creature cards in your graveyard as you cast this spell. Creatures you control gain vigilance until end of turn."
  ]

def urborgScavengers : CardDef :=
  fromOracle [
    "Urborg Scavengers",
    "{2}{B}",
    "Creature — Spirit",
    "2/2",
    "Whenever this creature enters or attacks, exile target card from a graveyard. Put a +1/+1 counter on this creature.",
    "This creature has flying as long as a card exiled with it has flying. The same is true for first strike, double strike, deathtouch, haste, hexproof, indestructible, lifelink, menace, reach, trample, and vigilance."
  ]

def vesuvanDrifter : CardDef :=
  fromOracle [
    "Vesuvan Drifter",
    "{2}{U}",
    "Creature — Shapeshifter",
    "2/4",
    "Flying",
    "You may look at the top card of your library any time.",
    "At the beginning of each combat, you may reveal the top card of your library. If you reveal a creature card this way, this creature becomes a copy of that card until end of turn, except it has flying."
  ]

/-- Every unique playable card in *March of the Machine: The Aftermath* (MAT). -/
@[irreducible, noinline] def marchOfTheMachineTheAftermathCards : Array CardDef := #[
  animistsMight,
  arniMetalbrow,
  ayarasOathsworn,
  blotOut,
  calixGuidedByFate,
  campusRenovation,
  coppercoatVanguard,
  cosmicRebirth,
  danithaNewBenaliasLight,
  deathRattleOni,
  deification,
  drannithRuins,
  feastOfTheVictoriousDead,
  filterOut,
  goldForgedThopteryx,
  harnessedSnubhorn,
  jirinaDauntlessGeneral,
  jolraelVoiceOfZhalfir,
  karnLegacyReforged,
  kioraSovereignOfTheDeep,
  kolaghanWarmonger,
  leylineImmersion,
  markovBaron,
  metropolisReformer,
  nahirisResolve,
  nahiriForgedInFury,
  narsetEnlightenedExile,
  nashiMoonsLegacy,
  nissaResurgentAnimist,
  nivMizzetSupreme,
  obNixilisCaptiveKingpin,
  openTheWay,
  piaNalaarConsulOfRevival,
  plarggAndNassari,
  rebuildTheCity,
  recklessHandling,
  roccoStreetChef,
  samutVizierOfNaktamun,
  sarkhanSoulAflame,
  sigardaFontOfBlessings,
  sparkRupture,
  tazriStalwartSurvivor,
  theKenrithsRoyalFuneral,
  tolarianContempt,
  trainingGrounds,
  tranquilFrillback,
  tyvarTheBellicose,
  undercityUpheaval,
  urborgScavengers,
  vesuvanDrifter
]

end Mtg.Engine.Catalog
