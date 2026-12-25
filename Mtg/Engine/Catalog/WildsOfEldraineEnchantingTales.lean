import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.DoctorWho
import Mtg.Engine.Catalog.Fallout
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.LordOfTheRingsTalesOfMiddleEarthCommander
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.RavnicaRemastered
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Wilds of Eldraine: Enchanting Tales catalog

Oracle characteristics for every unique playable card in *Wilds of
Eldraine: Enchanting Tales* (WOT). Each new card is defined by its official
Gatherer Oracle text, and every rules line is modeled: no card keeps a line
as printed text. Reprints already defined in earlier catalog modules are reused
directly.

Source: Gatherer set `WOT` (https://gatherer.wizards.com/sets/WOT; 83 English
entries deduplicating to 63 unique playable Oracle cards: 29 new cards,
plus 34 reprints).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aggravatedAssault : CardDef :=
  fromOracle [
    "Aggravated Assault",
    "{2}{R}",
    "Enchantment",
    "{3}{R}{R}: Untap all creatures you control. After this main phase, there is an additional combat phase followed by an additional main phase. Activate only as a sorcery."
  ]

def bloodMoon : CardDef :=
  fromOracle [
    "Blood Moon",
    "{2}{R}",
    "Enchantment",
    "Nonbasic lands are Mountains."
  ]

def compulsion : CardDef :=
  fromOracle [
    "Compulsion",
    "{1}{U}",
    "Enchantment",
    "{1}{U}, Discard a card: Draw a card.",
    "{1}{U}, Sacrifice this enchantment: Draw a card."
  ]

def curiosity : CardDef :=
  fromOracle [
    "Curiosity",
    "{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Whenever enchanted creature deals damage to an opponent, you may draw a card."
  ]

def darkTutelage : CardDef :=
  fromOracle [
    "Dark Tutelage",
    "{2}{B}",
    "Enchantment",
    "At the beginning of your upkeep, reveal the top card of your library and put that card into your hand. You lose life equal to its mana value."
  ]

def dragonMantle : CardDef :=
  fromOracle [
    "Dragon Mantle",
    "{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, draw a card.",
    "Enchanted creature has \"{R}: This creature gets +1/+0 until end of turn.\""
  ]

def forcedFruition : CardDef :=
  fromOracle [
    "Forced Fruition",
    "{4}{U}{U}",
    "Enchantment",
    "Whenever an opponent casts a spell, that player draws seven cards."
  ]

def gravePact : CardDef :=
  fromOracle [
    "Grave Pact",
    "{1}{B}{B}{B}",
    "Enchantment",
    "Whenever a creature you control dies, each other player sacrifices a creature of their choice."
  ]

def greaterAuramancy : CardDef :=
  fromOracle [
    "Greater Auramancy",
    "{1}{W}",
    "Enchantment",
    "Other enchantments you control have shroud. (A permanent with shroud can't be the target of spells or abilities.)",
    "Enchanted creatures you control have shroud."
  ]

def griffinAerie : CardDef :=
  fromOracle [
    "Griffin Aerie",
    "{1}{W}",
    "Enchantment",
    "At the beginning of your end step, if you gained 3 or more life this turn, create a 2/2 white Griffin creature token with flying."
  ]

def groundSeal : CardDef :=
  fromOracle [
    "Ground Seal",
    "{1}{G}",
    "Enchantment",
    "When this enchantment enters, draw a card.",
    "Cards in graveyards can't be the targets of spells or abilities."
  ]

def hatchingPlans : CardDef :=
  fromOracle [
    "Hatching Plans",
    "{1}{U}",
    "Enchantment",
    "When this enchantment is put into a graveyard from the battlefield, draw three cards."
  ]

def karmicJustice : CardDef :=
  fromOracle [
    "Karmic Justice",
    "{2}{W}",
    "Enchantment",
    "Whenever a spell or ability an opponent controls destroys a noncreature permanent you control, you may destroy target permanent that opponent controls."
  ]

def knightlyValor : CardDef :=
  fromOracle [
    "Knightly Valor",
    "{4}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, create a 2/2 white Knight creature token with vigilance. (Attacking doesn't cause it to tap.)",
    "Enchanted creature gets +2/+2 and has vigilance."
  ]

def leylineOfAbundance : CardDef :=
  fromOracle [
    "Leyline of Abundance",
    "{2}{G}{G}",
    "Enchantment",
    "If this card is in your opening hand, you may begin the game with it on the battlefield.",
    "Whenever you tap a creature for mana, add an additional {G}.",
    "{6}{G}{G}: Put a +1/+1 counter on each creature you control."
  ]

def leylineOfAnticipation : CardDef :=
  fromOracle [
    "Leyline of Anticipation",
    "{2}{U}{U}",
    "Enchantment",
    "If this card is in your opening hand, you may begin the game with it on the battlefield.",
    "You may cast spells as though they had flash."
  ]

def leylineOfLightning : CardDef :=
  fromOracle [
    "Leyline of Lightning",
    "{2}{R}{R}",
    "Enchantment",
    "If this card is in your opening hand, you may begin the game with it on the battlefield.",
    "Whenever you cast a spell, you may pay {1}. If you do, this enchantment deals 1 damage to target player or planeswalker."
  ]

def naturesWill : CardDef :=
  fromOracle [
    "Nature's Will",
    "{2}{G}{G}",
    "Enchantment",
    "Whenever one or more creatures you control deal combat damage to a player, tap all lands that player controls and untap all lands you control."
  ]

def necropotence : CardDef :=
  fromOracle [
    "Necropotence",
    "{B}{B}{B}",
    "Enchantment",
    "Skip your draw step.",
    "Whenever you discard a card, exile that card from your graveyard.",
    "Pay 1 life: Exile the top card of your library face down. Put that card into your hand at the beginning of your next end step."
  ]

def oppression : CardDef :=
  fromOracle [
    "Oppression",
    "{1}{B}{B}",
    "Enchantment",
    "Whenever a player casts a spell, that player discards a card."
  ]

def phyrexianUnlife : CardDef :=
  fromOracle [
    "Phyrexian Unlife",
    "{2}{W}",
    "Enchantment",
    "You don't lose the game for having 0 or less life.",
    "As long as you have 0 or less life, all damage is dealt to you as though its source had infect. (Damage is dealt to you in the form of poison counters.)"
  ]

def pollutedBonds : CardDef :=
  fromOracle [
    "Polluted Bonds",
    "{3}{B}{B}",
    "Enchantment",
    "Whenever a land an opponent controls enters, that player loses 2 life and you gain 2 life."
  ]

def prismaticOmen : CardDef :=
  fromOracle [
    "Prismatic Omen",
    "{1}{G}",
    "Enchantment",
    "Lands you control are every basic land type in addition to their other types."
  ]

def raidBombardment : CardDef :=
  fromOracle [
    "Raid Bombardment",
    "{2}{R}",
    "Enchantment",
    "Whenever a creature you control with power 2 or less attacks, this enchantment deals 1 damage to the player or planeswalker that creature is attacking."
  ]

def repercussion : CardDef :=
  fromOracle [
    "Repercussion",
    "{1}{R}{R}",
    "Enchantment",
    "Whenever a creature is dealt damage, this enchantment deals that much damage to that creature's controller."
  ]

def seasonOfGrowth : CardDef :=
  fromOracle [
    "Season of Growth",
    "{1}{G}",
    "Enchantment",
    "Whenever a creature you control enters, scry 1. (Look at the top card of your library. You may put that card on the bottom.)",
    "Whenever you cast a spell that targets a creature you control, draw a card."
  ]

def smotheringTithe : CardDef :=
  fromOracle [
    "Smothering Tithe",
    "{3}{W}",
    "Enchantment",
    "Whenever an opponent draws a card, that player may pay {2}. If the player doesn't, you create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def sneakAttack : CardDef :=
  fromOracle [
    "Sneak Attack",
    "{3}{R}",
    "Enchantment",
    "{R}: You may put a creature card from your hand onto the battlefield. That creature gains haste. Sacrifice the creature at the beginning of the next end step."
  ]

def spreadingSeas : CardDef :=
  fromOracle [
    "Spreading Seas",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant land",
    "When this Aura enters, draw a card.",
    "Enchanted land is an Island."
  ]

/-- Every unique playable card in *Wilds of Eldraine: Enchanting Tales* (WOT). -/
@[irreducible, noinline] def wildsOfEldraineEnchantingTalesCards : Array CardDef := #[
  aggravatedAssault,
  asForetold,
  bitterblossom,
  blindObedience,
  bloodMoon,
  compulsion,
  copyEnchantment,
  curiosity,
  darkTutelage,
  dawnOfHope,
  defenseOfTheHeart,
  doublingSeason,
  dragonMantle,
  fieryEmancipation,
  forcedFruition,
  frayingSanity,
  garruksUprising,
  goblinBombardment,
  graspOfFate,
  gravePact,
  greaterAuramancy,
  griffinAerie,
  groundSeal,
  hardenedScales,
  hatchingPlans,
  impactTremors,
  intangibleVirtue,
  intruderAlarm,
  karmicJustice,
  kindredDiscovery,
  knightlyValor,
  landTax,
  leylineOfAbundance,
  leylineOfAnticipation,
  leylineOfLightning,
  leylineOfSanctity,
  leylineOfTheVoid,
  manaFlare,
  naturesWill,
  necropotence,
  omniscience,
  oppression,
  oversoldCemetery,
  parallelLives,
  phyrexianUnlife,
  pollutedBonds,
  primalVigor,
  prismaticOmen,
  raidBombardment,
  repercussion,
  restInPeace,
  rhysticStudy,
  sanguineBond,
  seasonOfGrowth,
  sharedAnimosity,
  smotheringTithe,
  sneakAttack,
  spreadingSeas,
  stabWound,
  unnaturalGrowth,
  utopiaSprawl,
  vampiricRites,
  wasteNot
]

end Mtg.Engine.Catalog
