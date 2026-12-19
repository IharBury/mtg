import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Outlaws of Thunder Junction Breaking News catalog

Oracle characteristics for every unique playable card in *Outlaws of Thunder
Junction Breaking News* (OTP). Each new card is defined by its official
Gatherer Oracle text, and every rules line is modeled: no card keeps a line as
printed text. Reprints already defined in earlier catalog modules are reused
directly.

Source: Gatherer set `OTP` (https://gatherer.wizards.com/sets/OTP; 82 English
entries across 80 printings deduplicating to 65 unique Oracle cards: 41 new
cards plus 24 reprints). When Scryfall does not match Gatherer, Gatherer is
authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def archiveTrap : CardDef :=
  fromOracle [
    "Archive Trap",
    "{3}{U}{U}",
    "Instant — Trap",
    "If an opponent searched their library this turn, you may pay {0} rather than pay this spell's mana cost.",
    "Target opponent mills thirteen cards."
  ]

def archmagesCharm : CardDef :=
  fromOracle [
    "Archmage's Charm",
    "{U}{U}{U}",
    "Instant",
    "Choose one —",
    "• Counter target spell.",
    "• Target player draws two cards.",
    "• Gain control of target nonland permanent with mana value 1 or less."
  ]

def backForMore : CardDef :=
  fromOracle [
    "Back for More",
    "{4}{B}{G}",
    "Instant",
    "Return target creature card from your graveyard to the battlefield. When you do, it fights up to one target creature you don't control. (Each deals damage equal to its power to the other.)"
  ]

def buriedInTheGarden : CardDef :=
  fromOracle [
    "Buried in the Garden",
    "{2}{G}{W}",
    "Enchantment — Aura",
    "Enchant land",
    "When this Aura enters, exile target nonland permanent you don't control until this Aura leaves the battlefield.",
    "Whenever enchanted land is tapped for mana, its controller adds an additional one mana of any color."
  ]

def commandeer : CardDef :=
  fromOracle [
    "Commandeer",
    "{5}{U}{U}",
    "Instant",
    "You may exile two blue cards from your hand rather than pay this spell's mana cost.",
    "Gain control of target noncreature spell. You may choose new targets for it. (If that spell is an artifact, enchantment, or planeswalker, the permanent enters under your control.)"
  ]

def contagionEngine : CardDef :=
  fromOracle [
    "Contagion Engine",
    "{6}",
    "Artifact",
    "When this artifact enters, put a -1/-1 counter on each creature target player controls.",
    "{4}, {T}: Proliferate twice. (Choose any number of permanents and/or players, then give each another counter of each kind already there. Then do it again.)"
  ]

def crimePunishment : CardDef :=
  fromOracle [
    "Crime",
    "{3}{W}{B}",
    "Sorcery",
    "Put target creature or enchantment card from an opponent's graveyard onto the battlefield under your control.",
    "//SPLIT//",
    "Punishment",
    "{X}{B}{G}",
    "Sorcery",
    "Destroy each artifact, creature, and enchantment with mana value X."
  ]

def cruelUltimatum : CardDef :=
  fromOracle [
    "Cruel Ultimatum",
    "{U}{U}{B}{B}{B}{R}{R}",
    "Sorcery",
    "Target opponent sacrifices a creature of their choice, discards three cards, then loses 5 life. You return a creature card from your graveyard to your hand, draw three cards, then gain 5 life."
  ]

def detentionSphere : CardDef :=
  fromOracle [
    "Detention Sphere",
    "{1}{W}{U}",
    "Enchantment",
    "When this enchantment enters, you may exile target nonland permanent not named Detention Sphere and all other permanents with the same name as that permanent.",
    "When this enchantment leaves the battlefield, return the exiled cards to the battlefield under their owner's control."
  ]

def essenceCapture : CardDef :=
  fromOracle [
    "Essence Capture",
    "{U}{U}",
    "Instant",
    "Counter target creature spell. Put a +1/+1 counter on up to one target creature you control."
  ]

def fellTheMighty : CardDef :=
  fromOracle [
    "Fell the Mighty",
    "{4}{W}",
    "Sorcery",
    "Destroy all creatures with power greater than target creature's power."
  ]

def fierceRetribution : CardDef :=
  fromOracle [
    "Fierce Retribution",
    "{1}{W}",
    "Instant",
    "Cleave {5}{W} (You may cast this spell for its cleave cost. If you do, remove the words in square brackets.)",
    "Destroy target [attacking] creature."
  ]

def grindstone : CardDef :=
  fromOracle [
    "Grindstone",
    "{1}",
    "Artifact",
    "{3}, {T}: Target player mills two cards. If two cards that share a color were milled this way, repeat this process."
  ]

def heartlessPillage : CardDef :=
  fromOracle [
    "Heartless Pillage",
    "{2}{B}",
    "Sorcery",
    "Target opponent discards two cards.",
    "Raid — If you attacked this turn, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def hinderingLight : CardDef :=
  fromOracle [
    "Hindering Light",
    "{W}{U}",
    "Instant",
    "Counter target spell that targets you or a permanent you control.",
    "Draw a card."
  ]

def humiliate : CardDef :=
  fromOracle [
    "Humiliate",
    "{W}{B}",
    "Sorcery",
    "Target opponent reveals their hand. You choose a nonland card from it. That player discards that card. Put a +1/+1 counter on a creature you control."
  ]

def hypothesizzle : CardDef :=
  fromOracle [
    "Hypothesizzle",
    "{3}{U}{R}",
    "Instant",
    "Draw two cards. Then you may discard a nonland card. When you do, Hypothesizzle deals 4 damage to target creature."
  ]

def indomitableCreativity : CardDef :=
  fromOracle [
    "Indomitable Creativity",
    "{X}{R}{R}{R}",
    "Sorcery",
    "Destroy X target artifacts and/or creatures. For each permanent destroyed this way, its controller reveals cards from the top of their library until an artifact or creature card is revealed and exiles that card. Those players put the exiled cards onto the battlefield, then shuffle."
  ]

def ionize : CardDef :=
  fromOracle [
    "Ionize",
    "{1}{U}{R}",
    "Instant",
    "Counter target spell. Ionize deals 2 damage to that spell's controller."
  ]

def journeyToNowhere : CardDef :=
  fromOracle [
    "Journey to Nowhere",
    "{1}{W}",
    "Enchantment",
    "When this enchantment enters, exile target creature.",
    "When this enchantment leaves the battlefield, return the exiled card to the battlefield under its owner's control."
  ]

def manaDrain : CardDef :=
  fromOracle [
    "Mana Drain",
    "{U}{U}",
    "Instant",
    "Counter target spell. At the beginning of your next main phase, add an amount of {C} equal to that spell's mana value."
  ]

def mindslaver : CardDef :=
  fromOracle [
    "Mindslaver",
    "{6}",
    "Legendary Artifact",
    "{4}, {T}, Sacrifice Mindslaver: You control target player during that player's next turn. (You see all cards that player could see and make all decisions for them.)"
  ]

def okoThiefOfCrowns : CardDef :=
  fromOracle [
    "Oko, Thief of Crowns",
    "{1}{G}{U}",
    "Legendary Planeswalker — Oko",
    "Loyalty: 4",
    "+2: Create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "+1: Target artifact or creature loses all abilities and becomes a green Elk creature with base power and toughness 3/3.",
    "−5: Exchange control of target artifact or creature you control and target creature an opponent controls with power 3 or less."
  ]

def outlawsMerriment : CardDef :=
  fromOracle [
    "Outlaws' Merriment",
    "{1}{R}{W}{W}",
    "Enchantment",
    "At the beginning of your upkeep, choose one at random. Create a red and white creature token with those characteristics.",
    "• 3/1 Human Warrior with trample and haste.",
    "• 2/1 Human Cleric with lifelink and haste.",
    "• 1/2 Human Rogue with haste and \"When this token enters, it deals 1 damage to any target.\""
  ]

def overwhelmingForces : CardDef :=
  fromOracle [
    "Overwhelming Forces",
    "{6}{B}{B}",
    "Sorcery",
    "Destroy all creatures target opponent controls. Draw a card for each creature destroyed this way."
  ]

def pariah : CardDef :=
  fromOracle [
    "Pariah",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "All damage that would be dealt to you is dealt to enchanted creature instead."
  ]

def primalCommand : CardDef :=
  fromOracle [
    "Primal Command",
    "{3}{G}{G}",
    "Sorcery",
    "Choose two —",
    "• Target player gains 7 life.",
    "• Put target noncreature permanent on top of its owner's library.",
    "• Target player shuffles their graveyard into their library.",
    "• Search your library for a creature card, reveal it, put it into your hand, then shuffle."
  ]

def repulse : CardDef :=
  fromOracle [
    "Repulse",
    "{2}{U}",
    "Instant",
    "Return target creature to its owner's hand.",
    "Draw a card."
  ]

def rideDown : CardDef :=
  fromOracle [
    "Ride Down",
    "{R}{W}",
    "Instant",
    "Destroy target blocking creature. Creatures that were blocked by that creature this combat gain trample until end of turn."
  ]

def savageSmash : CardDef :=
  fromOracle [
    "Savage Smash",
    "{1}{R}{G}",
    "Sorcery",
    "Target creature you control gets +2/+2 until end of turn. It fights target creature you don't control. (Each deals damage equal to its power to the other.)"
  ]

def siphonInsight : CardDef :=
  fromOracle [
    "Siphon Insight",
    "{U}{B}",
    "Instant",
    "Look at the top two cards of target opponent's library. Exile one of them face down and put the other on the bottom of that library. You may play the exiled card for as long as it remains exiled, and you may spend mana as though it were mana of any color to cast that spell.",
    "Flashback {1}{U}{B}"
  ]

def skewerTheCritics : CardDef :=
  fromOracle [
    "Skewer the Critics",
    "{2}{R}",
    "Sorcery",
    "Spectacle {R} (You may cast this spell for its spectacle cost rather than its mana cost if an opponent lost life this turn.)",
    "Skewer the Critics deals 3 damage to any target."
  ]

def skullcrack : CardDef :=
  fromOracle [
    "Skullcrack",
    "{1}{R}",
    "Instant",
    "Players can't gain life this turn. Damage can't be prevented this turn. Skullcrack deals 3 damage to target player or planeswalker."
  ]

def surgicalExtraction : CardDef :=
  fromOracle [
    "Surgical Extraction",
    "{B/P}",
    "Instant",
    "({B/P} can be paid with either {B} or 2 life.)",
    "Choose target card in a graveyard other than a basic land card. Search its owner's graveyard, hand, and library for any number of cards with the same name as that card and exile them. Then that player shuffles."
  ]

def terminalAgony : CardDef :=
  fromOracle [
    "Terminal Agony",
    "{2}{B}{R}",
    "Sorcery",
    "Destroy target creature.",
    "Madness {B}{R} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def thornado : CardDef :=
  fromOracle [
    "Thornado",
    "{2}{G}",
    "Instant",
    "Destroy target creature with flying.",
    "Cycling {1}{G} ({1}{G}, Discard this card: Draw a card.)"
  ]

def thoughtseize : CardDef :=
  fromOracle [
    "Thoughtseize",
    "{B}",
    "Sorcery",
    "Target player reveals their hand. You choose a nonland card from it. That player discards that card. You lose 2 life."
  ]

def tyrantsScorn : CardDef :=
  fromOracle [
    "Tyrant's Scorn",
    "{U}{B}",
    "Instant",
    "Choose one —",
    "• Destroy target creature with mana value 3 or less.",
    "• Return target creature to its owner's hand."
  ]

def unlicensedHearse : CardDef :=
  fromOracle [
    "Unlicensed Hearse",
    "{2}",
    "Artifact — Vehicle",
    "*/*",
    "{T}: Exile up to two target cards from a single graveyard.",
    "Unlicensed Hearse's power and toughness are each equal to the number of cards exiled with it.",
    "Crew 2"
  ]

def villainousWealth : CardDef :=
  fromOracle [
    "Villainous Wealth",
    "{X}{B}{G}{U}",
    "Sorcery",
    "Target opponent exiles the top X cards of their library. You may cast any number of spells with mana value X or less from among them without paying their mana costs."
  ]

def voidslime : CardDef :=
  fromOracle [
    "Voidslime",
    "{G}{U}{U}",
    "Instant",
    "Counter target spell, activated ability, or triggered ability. (Mana abilities can't be targeted.)"
  ]

/-- Every unique playable card in *Outlaws of Thunder Junction Breaking News* (OTP). -/
@[irreducible, noinline] def outlawsOfThunderJunctionBreakingNewsCards : Array CardDef := #[
  abruptDecay,
  anguishedUnmaking,
  archiveTrap,
  archmagesCharm,
  backForMore,
  bedevil,
  buriedInTheGarden,
  clearShot,
  collectiveDefiance,
  commandeer,
  contagionEngine,
  crackleWithPower,
  crimePunishment,
  cruelUltimatum,
  decimate,
  decisiveDenial,
  detentionSphere,
  dustBowl,
  electrodominance,
  endlessDetour,
  essenceCapture,
  fellTheMighty,
  fierceRetribution,
  fling,
  forceOfVigor,
  fracturedIdentity,
  grindstone,
  heartlessPillage,
  hinderingLight,
  humiliate,
  hypothesizzle,
  impsMischief,
  indomitableCreativity,
  ionize,
  journeyToNowhere,
  leylineBinding,
  manaDrain,
  mindbreakTrap,
  mindslaver,
  murder,
  okoThiefOfCrowns,
  outlawsMerriment,
  overwhelmingForces,
  pariah,
  pathToExile,
  pestInfestation,
  primalCommand,
  primalMight,
  reanimate,
  repulse,
  rideDown,
  savageSmash,
  siphonInsight,
  skewerTheCritics,
  skullcrack,
  surgicalExtraction,
  terminalAgony,
  thornado,
  thoughtseize,
  tyrantsScorn,
  unlicensedHearse,
  vanishingVerse,
  villainousWealth,
  voidRend,
  voidslime
]

end Mtg.Engine.Catalog
