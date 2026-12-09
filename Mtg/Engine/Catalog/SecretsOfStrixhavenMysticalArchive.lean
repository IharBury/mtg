import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Secrets of Strixhaven Mystical Archive catalog

Oracle characteristics for every unique card in Secrets of Strixhaven
Mystical Archive (SOA). Each new card is defined by its official Gatherer
Oracle text, and every rules line is modeled: no card keeps a line as printed
text. Reprints already defined in earlier catalog modules are reused directly.

Source: Gatherer set `SOA` (https://gatherer.wizards.com/sets/SOA; 65 unique
English Oracle cards). When Scryfall does not match Gatherer, Gatherer is
authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def adNauseam : CardDef :=
  fromOracle [
    "Ad Nauseam",
    "{3}{B}{B}",
    "Instant",
    "Reveal the top card of your library and put that card into your hand. You lose life equal to its mana value. You may repeat this process any number of times."
  ]

def akromasWill : CardDef :=
  fromOracle [
    "Akroma's Will",
    "{3}{W}",
    "Instant",
    "Choose one. If you control a commander as you cast this spell, you may choose both instead.",
    "• Creatures you control gain flying, vigilance, and double strike until end of turn.",
    "• Creatures you control gain lifelink, indestructible, and protection from each color until end of turn."
  ]

def angelsGrace : CardDef :=
  fromOracle [
    "Angel's Grace",
    "{W}",
    "Instant",
    "Split second (As long as this spell is on the stack, players can't cast spells or activate abilities that aren't mana abilities.)",
    "You can't lose the game this turn and your opponents can't win the game this turn. Until end of turn, damage that would reduce your life total to less than 1 reduces it to 1 instead."
  ]

def armageddon : CardDef :=
  fromOracle [
    "Armageddon",
    "{3}{W}",
    "Sorcery",
    "Destroy all lands."
  ]

def awakenTheWoods : CardDef :=
  fromOracle [
    "Awaken the Woods",
    "{X}{G}{G}",
    "Sorcery",
    "Create X 1/1 green Forest Dryad land creature tokens. (They're affected by summoning sickness.)"
  ]

def berserk : CardDef :=
  fromOracle [
    "Berserk",
    "{G}",
    "Instant",
    "Cast this spell only before the combat damage step.",
    "Target creature gains trample and gets +X/+0 until end of turn, where X is its power. At the beginning of the next end step, destroy that creature if it attacked this turn."
  ]

def brainFreeze : CardDef :=
  fromOracle [
    "Brain Freeze",
    "{1}{U}",
    "Instant",
    "Target player mills three cards.",
    "Storm (When you cast this spell, copy it for each spell cast before it this turn. You may choose new targets for the copies.)"
  ]

def bringToLight : CardDef :=
  fromOracle [
    "Bring to Light",
    "{3}{G}{U}",
    "Sorcery",
    "Converge — Search your library for a creature, instant, or sorcery card with mana value less than or equal to the number of colors of mana spent to cast this spell, exile that card, then shuffle. You may cast that card without paying its mana cost."
  ]

def brotherhoodsEnd : CardDef :=
  fromOracle [
    "Brotherhood's End",
    "{1}{R}{R}",
    "Sorcery",
    "Choose one —",
    "• Brotherhood's End deals 3 damage to each creature and each planeswalker.",
    "• Destroy all artifacts with mana value 3 or less."
  ]

def bulkUp : CardDef :=
  fromOracle [
    "Bulk Up",
    "{1}{R}",
    "Instant",
    "Double target creature's power until end of turn.",
    "Flashback {4}{R}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def burstLightning : CardDef :=
  fromOracle [
    "Burst Lightning",
    "{R}",
    "Instant",
    "Kicker {4} (You may pay an additional {4} as you cast this spell.)",
    "Burst Lightning deals 2 damage to any target. If this spell was kicked, it deals 4 damage instead."
  ]

def crackleWithPower : CardDef :=
  fromOracle [
    "Crackle with Power",
    "{X}{X}{X}{R}{R}",
    "Sorcery",
    "Crackle with Power deals five times X damage to each of up to X targets."
  ]

def cropRotation : CardDef :=
  fromOracle [
    "Crop Rotation",
    "{G}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice a land.",
    "Search your library for a land card, put that card onto the battlefield, then shuffle."
  ]

def cullingTheWeak : CardDef :=
  fromOracle [
    "Culling the Weak",
    "{B}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice a creature.",
    "Add {B}{B}{B}{B}."
  ]

def cyclonicRift : CardDef :=
  fromOracle [
    "Cyclonic Rift",
    "{1}{U}",
    "Instant",
    "Return target nonland permanent you don't control to its owner's hand.",
    "Overload {6}{U} (You may cast this spell for its overload cost. If you do, change \"target\" in its text to \"each.\")"
  ]

def daze : CardDef :=
  fromOracle [
    "Daze",
    "{1}{U}",
    "Instant",
    "You may return an Island you control to its owner's hand rather than pay this spell's mana cost.",
    "Counter target spell unless its controller pays {1}."
  ]

def deduce : CardDef :=
  fromOracle [
    "Deduce",
    "{1}{U}",
    "Instant",
    "Draw a card. Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def deflectingPalm : CardDef :=
  fromOracle [
    "Deflecting Palm",
    "{R}{W}",
    "Instant",
    "The next time a source of your choice would deal damage to you this turn, prevent that damage. If damage is prevented this way, Deflecting Palm deals that much damage to that source's controller."
  ]

def disdainfulStroke : CardDef :=
  fromOracle [
    "Disdainful Stroke",
    "{1}{U}",
    "Instant",
    "Counter target spell with mana value 4 or greater."
  ]

def dutyBeyondDeath : CardDef :=
  fromOracle [
    "Duty Beyond Death",
    "{1}{W}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice a creature.",
    "Creatures you control gain indestructible until end of turn. Put a +1/+1 counter on each creature you control. (Damage and effects that say \"destroy\" don't destroy those creatures.)"
  ]

def emptyTheWarrens : CardDef :=
  fromOracle [
    "Empty the Warrens",
    "{3}{R}",
    "Sorcery",
    "Create two 1/1 red Goblin creature tokens.",
    "Storm (When you cast this spell, copy it for each spell cast before it this turn.)"
  ]

def flusterstorm : CardDef :=
  fromOracle [
    "Flusterstorm",
    "{U}",
    "Instant",
    "Counter target instant or sorcery spell unless its controller pays {1}.",
    "Storm (When you cast this spell, copy it for each spell cast before it this turn. You may choose new targets for the copies.)"
  ]

def forceOfWill : CardDef :=
  fromOracle [
    "Force of Will",
    "{3}{U}{U}",
    "Instant",
    "You may pay 1 life and exile a blue card from your hand rather than pay this spell's mana cost.",
    "Counter target spell."
  ]

def glimpseOfNature : CardDef :=
  fromOracle [
    "Glimpse of Nature",
    "{G}",
    "Sorcery",
    "Whenever you cast a creature spell this turn, draw a card."
  ]

def helpingHand : CardDef :=
  fromOracle [
    "Helping Hand",
    "{W}",
    "Sorcery",
    "Return target creature card with mana value 3 or less from your graveyard to the battlefield tapped."
  ]

def hopToIt : CardDef :=
  fromOracle [
    "Hop to It",
    "{2}{W}",
    "Sorcery",
    "Create three 1/1 white Rabbit creature tokens."
  ]

def jeskasWill : CardDef :=
  fromOracle [
    "Jeska's Will",
    "{2}{R}",
    "Sorcery",
    "Choose one. If you control a commander as you cast this spell, you may choose both instead.",
    "• Add {R} for each card in target opponent's hand.",
    "• Exile the top three cards of your library. You may play them this turn."
  ]

def knockoutManeuver : CardDef :=
  fromOracle [
    "Knockout Maneuver",
    "{2}{G}",
    "Sorcery",
    "Put a +1/+1 counter on target creature you control, then it deals damage equal to its power to target creature an opponent controls."
  ]

def livingEnd : CardDef :=
  fromOracle [
    "Living End",
    "Sorcery",
    "Color indicator: Black",
    "Suspend 3—{2}{B}{B}",
    "Each player exiles all creature cards from their graveyard, then sacrifices all creatures they control, then puts all cards they exiled this way onto the battlefield."
  ]

def locustSpray : CardDef :=
  fromOracle [
    "Locust Spray",
    "{B}",
    "Instant",
    "Target creature gets -1/-1 until end of turn.",
    "Cycling {B} ({B}, Discard this card: Draw a card.)"
  ]

def pickYourPoison : CardDef :=
  fromOracle [
    "Pick Your Poison",
    "{G}",
    "Sorcery",
    "Choose one —",
    "• Each opponent sacrifices an artifact of their choice.",
    "• Each opponent sacrifices an enchantment of their choice.",
    "• Each opponent sacrifices a creature with flying of their choice."
  ]

def preordain : CardDef :=
  fromOracle [
    "Preordain",
    "{U}",
    "Sorcery",
    "Scry 2, then draw a card. (To scry 2, look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)"
  ]

def pyreticRitual : CardDef :=
  fromOracle [
    "Pyretic Ritual",
    "{1}{R}",
    "Instant",
    "Add {R}{R}{R}."
  ]

def repelCalamity : CardDef :=
  fromOracle [
    "Repel Calamity",
    "{1}{W}",
    "Instant",
    "Destroy target creature with power or toughness 4 or greater."
  ]

def requisitionRaid : CardDef :=
  fromOracle [
    "Requisition Raid",
    "{W}",
    "Sorcery",
    "Spree (Choose one or more additional costs.)",
    "+ {1} — Destroy target artifact.",
    "+ {1} — Destroy target enchantment.",
    "+ {1} — Put a +1/+1 counter on each creature target player controls."
  ]

def returnTheFavor : CardDef :=
  fromOracle [
    "Return the Favor",
    "{R}{R}",
    "Instant",
    "Spree (Choose one or more additional costs.)",
    "+ {1} — Copy target instant spell, sorcery spell, activated ability, or triggered ability. You may choose new targets for the copy.",
    "+ {1} — Change the target of target spell or ability with a single target."
  ]

def royalTreatment : CardDef :=
  fromOracle [
    "Royal Treatment",
    "{G}",
    "Instant",
    "Target creature you control gains hexproof until end of turn. Create a Royal Role token attached to that creature. (If you control another Role on it, put that one into the graveyard. Enchanted creature gets +1/+1 and has ward {1}.)"
  ]

def shamanicRevelation : CardDef :=
  fromOracle [
    "Shamanic Revelation",
    "{3}{G}{G}",
    "Sorcery",
    "Draw a card for each creature you control.",
    "Ferocious — You gain 4 life for each creature you control with power 4 or greater."
  ]

def sharedRoots : CardDef :=
  fromOracle [
    "Shared Roots",
    "{1}{G}",
    "Sorcery — Lesson",
    "Search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def sheoldredsEdict : CardDef :=
  fromOracle [
    "Sheoldred's Edict",
    "{1}{B}",
    "Instant",
    "Choose one —",
    "• Each opponent sacrifices a nontoken creature of their choice.",
    "• Each opponent sacrifices a creature token of their choice.",
    "• Each opponent sacrifices a planeswalker of their choice."
  ]

def sleightOfHand : CardDef :=
  fromOracle [
    "Sleight of Hand",
    "{U}",
    "Sorcery",
    "Look at the top two cards of your library. Put one of them into your hand and the other on the bottom of your library."
  ]

def smallpox : CardDef :=
  fromOracle [
    "Smallpox",
    "{B}{B}",
    "Sorcery",
    "Each player loses 1 life, discards a card, sacrifices a creature of their choice, then sacrifices a land of their choice."
  ]

def stargaze : CardDef :=
  fromOracle [
    "Stargaze",
    "{X}{B}{B}",
    "Sorcery",
    "Look at twice X cards from the top of your library. Put X cards from among them into your hand and the rest into your graveyard. You lose X life."
  ]

def stockUp : CardDef :=
  fromOracle [
    "Stock Up",
    "{2}{U}",
    "Sorcery",
    "Look at the top five cards of your library. Put two of them into your hand and the rest on the bottom of your library in any order."
  ]

def subterraneanTremors : CardDef :=
  fromOracle [
    "Subterranean Tremors",
    "{X}{R}",
    "Sorcery",
    "Subterranean Tremors deals X damage to each creature without flying. If X is 4 or more, destroy all artifacts. If X is 8 or more, create an 8/8 red Lizard creature token."
  ]

def triumphOfTheHordes : CardDef :=
  fromOracle [
    "Triumph of the Hordes",
    "{2}{G}{G}",
    "Sorcery",
    "Until end of turn, creatures you control get +1/+1 and gain trample and infect. (Creatures with infect deal damage to creatures in the form of -1/-1 counters and to players in the form of poison counters.)"
  ]

def vampiricTutor : CardDef :=
  fromOracle [
    "Vampiric Tutor",
    "{B}",
    "Instant",
    "Search your library for a card, then shuffle and put that card on top. You lose 2 life."
  ]

def veilOfSummer : CardDef :=
  fromOracle [
    "Veil of Summer",
    "{G}",
    "Instant",
    "Draw a card if an opponent has cast a blue or black spell this turn. Spells you control can't be countered this turn. You and permanents you control gain hexproof from blue and from black until end of turn. (You and they can't be the targets of blue or black spells or abilities your opponents control.)"
  ]

def windsOfAbandon : CardDef :=
  fromOracle [
    "Winds of Abandon",
    "{1}{W}",
    "Sorcery",
    "Exile target creature you don't control. For each creature exiled this way, its controller searches their library for a basic land card. Those players put those cards onto the battlefield tapped, then shuffle.",
    "Overload {4}{W}{W} (You may cast this spell for its overload cost. If you do, change \"target\" in its text to \"each.\")"
  ]

def zombify : CardDef :=
  fromOracle [
    "Zombify",
    "{3}{B}",
    "Sorcery",
    "Return target creature card from your graveyard to the battlefield."
  ]

/-- Every unique card in Secrets of Strixhaven Mystical Archive (SOA), sorted alphabetically by Oracle name. -/
@[irreducible, noinline] def secretsOfStrixhavenMysticalArchiveCards : Array CardDef := #[
  abrade,
  adNauseam,
  akromasWill,
  angelsGrace,
  armageddon,
  awakenTheWoods,
  berserk,
  bigScore,
  bitterTriumph,
  brainFreeze,
  bringToLight,
  brotherhoodsEnd,
  bulkUp,
  burstLightning,
  crackleWithPower,
  cropRotation,
  cullingRitual,
  cullingTheWeak,
  cyclonicRift,
  daze,
  deduce,
  deflectingPalm,
  disdainfulStroke,
  dismember,
  dutyBeyondDeath,
  emptyTheWarrens,
  expressiveIteration,
  feedTheSwarm,
  flusterstorm,
  forceOfWill,
  fracture,
  giantGrowth,
  glimpseOfNature,
  helpingHand,
  hopToIt,
  jeskasWill,
  knockoutManeuver,
  livingEnd,
  locustSpray,
  monstrousRage,
  pickYourPoison,
  pongify,
  preordain,
  prismaticEnding,
  pyreticRitual,
  repelCalamity,
  reprieve,
  requisitionRaid,
  returnTheFavor,
  returnToTheRanks,
  royalTreatment,
  shamanicRevelation,
  sharedRoots,
  sheoldredsEdict,
  sleightOfHand,
  smallpox,
  spellPierce,
  stargaze,
  stockUp,
  subterraneanTremors,
  triumphOfTheHordes,
  vampiricTutor,
  veilOfSummer,
  windsOfAbandon,
  zombify
]

end Mtg.Engine.Catalog
