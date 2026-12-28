import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AssassinsCreed
import Mtg.Engine.Catalog.Bloomburrow
import Mtg.Engine.Catalog.CommanderMasters
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.LordOfTheRingsTalesOfMiddleEarthCommander
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.LostCavernsOfIxalan
import Mtg.Engine.Catalog.MarchOfTheMachineCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Catalog.MurdersAtKarlovManor
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionBreakingNews
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Shadows over Innistrad Remastered catalog

Oracle characteristics for every unique playable card in *Shadows over
Innistrad Remastered* (SIR). Each new card is defined by its official Gatherer
Oracle text, and every rules line is modeled: no card keeps a line as printed
text. Reprints already defined in earlier catalog modules are reused directly.

Source: Gatherer set `SIR` (https://gatherer.wizards.com/sets/SIR; 317 English
entries across collector numbers 1–291 deduplicating to 279 unique playable
Oracle cards: 131 new cards plus 148 reprints, with 26 transforming
double-faced card back faces, 2 melded back faces in `NamedMeldCard`, and 10
additional basic-land printings). When Scryfall does not match Gatherer,
Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def accursedWitch : CardDef :=
  fromOracle [
    "Accursed Witch",
    "{3}{B}",
    "Creature — Human Shaman",
    "4/2",
    "Spells your opponents cast that target this creature cost {1} less to cast.",
    "When this creature dies, return it to the battlefield transformed under your control attached to target opponent.",
    "//",
    "Infectious Curse",
    "Enchantment — Aura Curse",
    "Color indicator: Black",
    "Enchant player",
    "Spells you cast that target enchanted player cost {1} less to cast.",
    "At the beginning of enchanted player's upkeep, that player loses 1 life and you gain 1 life."
  ]

def advancedStitchwing : CardDef :=
  fromOracle [
    "Advanced Stitchwing",
    "{3}{U}{U}",
    "Creature — Zombie Horror",
    "3/4",
    "Flying",
    "{2}{U}, Discard two cards: Return this card from your graveyard to the battlefield tapped."
  ]

def almsOfTheVein : CardDef :=
  fromOracle [
    "Alms of the Vein",
    "{2}{B}",
    "Sorcery",
    "Target opponent loses 3 life and you gain 3 life.",
    "Madness {B} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def assembledAlphas : CardDef :=
  fromOracle [
    "Assembled Alphas",
    "{5}{R}",
    "Creature — Wolf",
    "5/5",
    "Whenever this creature blocks or becomes blocked by a creature, this creature deals 3 damage to that creature and 3 damage to that creature's controller."
  ]

def avacynsJudgment : CardDef :=
  fromOracle [
    "Avacyn's Judgment",
    "{1}{R}",
    "Sorcery",
    "Madness {X}{R} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)",
    "Avacyn's Judgment deals 2 damage divided as you choose among any number of targets. If this spell's madness cost was paid, it deals X damage divided as you choose among those permanents and/or players instead."
  ]

def bitingRain : CardDef :=
  fromOracle [
    "Biting Rain",
    "{2}{B}{B}",
    "Sorcery",
    "All creatures get -2/-2 until end of turn.",
    "Madness {2}{B} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def blessedAlliance : CardDef :=
  fromOracle [
    "Blessed Alliance",
    "{1}{W}",
    "Instant",
    "Escalate {2} (Pay this cost for each mode chosen beyond the first.)",
    "Choose one or more —",
    "• Target player gains 4 life.",
    "• Untap up to two target creatures.",
    "• Target opponent sacrifices an attacking creature of their choice."
  ]

def bloodbriar : CardDef :=
  fromOracle [
    "Bloodbriar",
    "{2}{G}",
    "Creature — Plant Elemental",
    "2/3",
    "Whenever you sacrifice another permanent, put a +1/+1 counter on this creature."
  ]

def borrowedGrace : CardDef :=
  fromOracle [
    "Borrowed Grace",
    "{2}{W}",
    "Instant",
    "Escalate {1}{W} (Pay this cost for each mode chosen beyond the first.)",
    "Choose one or both —",
    "• Creatures you control get +2/+0 until end of turn.",
    "• Creatures you control get +0/+2 until end of turn."
  ]

def borrowedMalevolence : CardDef :=
  fromOracle [
    "Borrowed Malevolence",
    "{B}",
    "Instant",
    "Escalate {2} (Pay this cost for each mode chosen beyond the first.)",
    "Choose one or both —",
    "• Target creature gets +1/+1 until end of turn.",
    "• Target creature gets -1/-1 until end of turn."
  ]

def brainInAJar : CardDef :=
  fromOracle [
    "Brain in a Jar",
    "{2}",
    "Artifact",
    "{1}, {T}: Put a charge counter on this artifact, then you may cast an instant or sorcery spell with mana value equal to the number of charge counters on this artifact from your hand without paying its mana cost.",
    "{3}, {T}, Remove X charge counters from this artifact: Scry X."
  ]

def briarbridgePatrol : CardDef :=
  fromOracle [
    "Briarbridge Patrol",
    "{3}{G}",
    "Creature — Human Warrior",
    "3/3",
    "Whenever this creature deals damage to one or more creatures, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "At the beginning of each end step, if you sacrificed three or more Clues this turn, you may put a creature card from your hand onto the battlefield."
  ]

def burnFromWithin : CardDef :=
  fromOracle [
    "Burn from Within",
    "{X}{R}",
    "Sorcery",
    "Burn from Within deals X damage to any target. If a creature is dealt damage this way, it loses indestructible until end of turn. If that creature would die this turn, exile it instead."
  ]

def bygoneBishop : CardDef :=
  fromOracle [
    "Bygone Bishop",
    "{2}{W}",
    "Creature — Spirit Cleric",
    "2/3",
    "Flying",
    "Whenever you cast a creature spell with mana value 3 or less, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def callTheBloodline : CardDef :=
  fromOracle [
    "Call the Bloodline",
    "{1}{B}",
    "Enchantment",
    "{1}, Discard a card: Create a 1/1 black Vampire Knight creature token with lifelink. Activate only once each turn."
  ]

def certainDeath : CardDef :=
  fromOracle [
    "Certain Death",
    "{5}{B}",
    "Sorcery",
    "Destroy target creature. Its controller loses 2 life and you gain 2 life."
  ]

def confrontTheUnknown : CardDef :=
  fromOracle [
    "Confront the Unknown",
    "{G}",
    "Instant",
    "Investigate, then target creature gets +1/+1 until end of turn for each Clue you control. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def convolute : CardDef :=
  fromOracle [
    "Convolute",
    "{2}{U}",
    "Instant",
    "Counter target spell unless its controller pays {4}."
  ]

def courageousOutrider : CardDef :=
  fromOracle [
    "Courageous Outrider",
    "{3}{W}",
    "Creature — Human Scout",
    "3/4",
    "When this creature enters, look at the top four cards of your library. You may reveal a Human card from among them and put it into your hand. Put the rest on the bottom of your library in any order."
  ]

def curiousHomunculus : CardDef :=
  fromOracle [
    "Curious Homunculus",
    "{1}{U}",
    "Creature — Homunculus",
    "1/1",
    "{T}: Add {C}. Spend this mana only to cast an instant or sorcery spell.",
    "At the beginning of your upkeep, if there are three or more instant and/or sorcery cards in your graveyard, transform this creature.",
    "//",
    "Voracious Reader",
    "Creature — Eldrazi Homunculus",
    "3/4",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "Instant and sorcery spells you cast cost {1} less to cast."
  ]

def daringSleuth : CardDef :=
  fromOracle [
    "Daring Sleuth",
    "{1}{U}",
    "Creature — Human Rogue",
    "2/1",
    "When you sacrifice a Clue, transform this creature.",
    "//",
    "Bearer of Overwhelming Truths",
    "Creature — Human Wizard",
    "3/2",
    "Color indicator: Blue",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "Whenever this creature deals combat damage to a player, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def darkSalvation : CardDef :=
  fromOracle [
    "Dark Salvation",
    "{X}{X}{B}",
    "Sorcery",
    "Target player creates X 2/2 black Zombie creature tokens, then up to one target creature gets -1/-1 until end of turn for each Zombie that player controls."
  ]

def dawnGryff : CardDef :=
  fromOracle [
    "Dawn Gryff",
    "{2}{W}",
    "Creature — Hippogriff",
    "2/2",
    "Flying"
  ]

def declarationInStone : CardDef :=
  fromOracle [
    "Declaration in Stone",
    "{1}{W}",
    "Sorcery",
    "Exile target creature and all other creatures its controller controls with the same name as that creature. That player investigates for each nontoken creature exiled this way."
  ]

def denyExistence : CardDef :=
  fromOracle [
    "Deny Existence",
    "{2}{U}",
    "Instant",
    "Counter target creature spell. If that spell is countered this way, exile it instead of putting it into its owner's graveyard."
  ]

def derangedWhelp : CardDef :=
  fromOracle [
    "Deranged Whelp",
    "{1}{R}",
    "Creature — Wolf",
    "2/1",
    "Menace (This creature can't be blocked except by two or more creatures.)"
  ]

def devilsPlayground : CardDef :=
  fromOracle [
    "Devils' Playground",
    "{4}{R}{R}",
    "Sorcery",
    "Create four 1/1 red Devil creature tokens. They have \"When this token dies, it deals 1 damage to any target.\""
  ]

def devilthornFox : CardDef :=
  fromOracle [
    "Devilthorn Fox",
    "{1}{W}",
    "Creature — Fox",
    "3/1"
  ]

def drownyardBehemoth : CardDef :=
  fromOracle [
    "Drownyard Behemoth",
    "{9}",
    "Creature — Eldrazi Crab",
    "5/7",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Emerge {7}{U} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "This creature has hexproof as long as it entered this turn."
  ]

def drownyardExplorers : CardDef :=
  fromOracle [
    "Drownyard Explorers",
    "{3}{U}",
    "Creature — Human Wizard",
    "2/4",
    "When this creature enters, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def duskFeaster : CardDef :=
  fromOracle [
    "Dusk Feaster",
    "{5}{B}{B}",
    "Creature — Vampire",
    "4/5",
    "Delirium — This spell costs {2} less to cast if there are four or more card types among cards in your graveyard.",
    "Flying"
  ]

def emberEyeWolf : CardDef :=
  fromOracle [
    "Ember-Eye Wolf",
    "{1}{R}",
    "Creature — Wolf",
    "1/2",
    "Haste",
    "{1}{R}: This creature gets +2/+0 until end of turn."
  ]

def epiphanyAtTheDrownyard : CardDef :=
  fromOracle [
    "Epiphany at the Drownyard",
    "{X}{U}",
    "Instant",
    "Reveal the top X plus one cards of your library and separate them into two piles. An opponent chooses one of those piles. Put that pile into your hand and the other into your graveyard."
  ]

def eternalScourge : CardDef :=
  fromOracle [
    "Eternal Scourge",
    "{3}",
    "Creature — Eldrazi Horror",
    "3/3",
    "You may cast this card from exile.",
    "When this creature becomes the target of a spell or ability an opponent controls, exile this creature."
  ]

def everAfter : CardDef :=
  fromOracle [
    "Ever After",
    "{4}{B}{B}",
    "Sorcery",
    "Return up to two target creature cards from your graveyard to the battlefield. Each of those creatures is a black Zombie in addition to its other colors and types. Put Ever After on the bottom of its owner's library."
  ]

def explosiveApparatus : CardDef :=
  fromOracle [
    "Explosive Apparatus",
    "{1}",
    "Artifact",
    "{3}, {T}, Sacrifice this artifact: It deals 2 damage to any target."
  ]

def exultantCultist : CardDef :=
  fromOracle [
    "Exultant Cultist",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/2",
    "When this creature dies, draw a card."
  ]

def faithbearerPaladin : CardDef :=
  fromOracle [
    "Faithbearer Paladin",
    "{4}{W}",
    "Creature — Human Knight",
    "3/4",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)"
  ]

def fieldCreeper : CardDef :=
  fromOracle [
    "Field Creeper",
    "{2}",
    "Artifact Creature — Scarecrow",
    "2/1"
  ]

def fiendBinder : CardDef :=
  fromOracle [
    "Fiend Binder",
    "{3}{W}",
    "Creature — Human Soldier",
    "3/2",
    "Whenever this creature attacks, tap target creature defending player controls."
  ]

def flamebladeAngel : CardDef :=
  fromOracle [
    "Flameblade Angel",
    "{4}{R}{R}",
    "Creature — Angel",
    "4/4",
    "Flying",
    "Whenever a source an opponent controls deals damage to you or a permanent you control, you may have this creature deal 1 damage to that source's controller."
  ]

def fleetingMemories : CardDef :=
  fromOracle [
    "Fleeting Memories",
    "{2}{U}",
    "Enchantment",
    "When this enchantment enters, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Whenever you sacrifice a Clue, target player mills three cards."
  ]

def fogwalker : CardDef :=
  fromOracle [
    "Fogwalker",
    "{1}{U}",
    "Creature — Spirit",
    "1/3",
    "Skulk (This creature can't be blocked by creatures with greater power.)",
    "When this creature enters, target creature an opponent controls doesn't untap during its controller's next untap step."
  ]

def forsakenSanctuary : CardDef :=
  fromOracle [
    "Forsaken Sanctuary",
    "Land",
    "This land enters tapped.",
    "{T}: Add {W} or {B}."
  ]

def foulOrchard : CardDef :=
  fromOracle [
    "Foul Orchard",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B} or {G}."
  ]

def galvanicBombardment : CardDef :=
  fromOracle [
    "Galvanic Bombardment",
    "{R}",
    "Instant",
    "Galvanic Bombardment deals X damage to target creature, where X is 2 plus the number of cards named Galvanic Bombardment in your graveyard."
  ]

def gatstafArsonists : CardDef :=
  fromOracle [
    "Gatstaf Arsonists",
    "{4}{R}",
    "Creature — Human Werewolf",
    "5/4",
    "At the beginning of each upkeep, if no spells were cast last turn, transform this creature.",
    "//",
    "Gatstaf Ravagers",
    "Creature — Werewolf",
    "6/5",
    "Color indicator: Red",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "At the beginning of each upkeep, if a player cast two or more spells last turn, transform this creature."
  ]

def gavonyUnhallowed : CardDef :=
  fromOracle [
    "Gavony Unhallowed",
    "{3}{B}",
    "Creature — Zombie",
    "2/4",
    "Whenever another creature you control dies, put a +1/+1 counter on this creature."
  ]

def geistOfTheArchives : CardDef :=
  fromOracle [
    "Geist of the Archives",
    "{2}{U}",
    "Creature — Spirit",
    "0/4",
    "Defender",
    "At the beginning of your upkeep, scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def geralfsMasterpiece : CardDef :=
  fromOracle [
    "Geralf's Masterpiece",
    "{3}{U}{U}",
    "Creature — Zombie Horror",
    "7/7",
    "Flying",
    "This creature gets -1/-1 for each card in your hand.",
    "{3}{U}, Discard three cards: Return this card from your graveyard to the battlefield tapped."
  ]

def ghoulcallersAccomplice : CardDef :=
  fromOracle [
    "Ghoulcaller's Accomplice",
    "{1}{B}",
    "Creature — Human Rogue",
    "2/2",
    "{3}{B}, Exile this card from your graveyard: Create a 2/2 black Zombie creature token. Activate only as a sorcery."
  ]

def goldnightCastigator : CardDef :=
  fromOracle [
    "Goldnight Castigator",
    "{2}{R}{R}",
    "Creature — Angel",
    "4/9",
    "Flying, haste",
    "If a source would deal damage to you, it deals double that damage to you instead.",
    "If a source would deal damage to this creature, it deals double that damage to this creature instead."
  ]

def grafHarvest : CardDef :=
  fromOracle [
    "Graf Harvest",
    "{B}",
    "Enchantment",
    "Zombies you control have menace. (They can't be blocked except by two or more creatures.)",
    "{3}{B}, Exile a creature card from your graveyard: Create a 2/2 black Zombie creature token."
  ]

def grotesqueMutation : CardDef :=
  fromOracle [
    "Grotesque Mutation",
    "{1}{B}",
    "Instant",
    "Target creature gets +3/+1 and gains lifelink until end of turn. (Damage dealt by the creature also causes its controller to gain that much life.)"
  ]

def heronsGraceChampion : CardDef :=
  fromOracle [
    "Heron's Grace Champion",
    "{2}{G}{W}",
    "Creature — Human Knight",
    "3/3",
    "Flash",
    "Lifelink",
    "When this creature enters, other Humans you control get +1/+1 and gain lifelink until end of turn."
  ]

def highlandLake : CardDef :=
  fromOracle [
    "Highland Lake",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U} or {R}."
  ]

def hopeAgainstHope : CardDef :=
  fromOracle [
    "Hope Against Hope",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 for each creature you control.",
    "As long as enchanted creature is a Human, it has first strike."
  ]

def howlpackWolf : CardDef :=
  fromOracle [
    "Howlpack Wolf",
    "{2}{R}",
    "Creature — Wolf",
    "3/3",
    "This creature can't block unless you control another Wolf or Werewolf."
  ]

def humbleTheBrute : CardDef :=
  fromOracle [
    "Humble the Brute",
    "{4}{W}",
    "Instant",
    "Destroy target creature with power 4 or greater.",
    "Investigate.(Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def incendiaryFlow : CardDef :=
  fromOracle [
    "Incendiary Flow",
    "{1}{R}",
    "Sorcery",
    "Incendiary Flow deals 3 damage to any target. If a creature dealt damage this way would die this turn, exile it instead."
  ]

def ingeniousSkaab : CardDef :=
  fromOracle [
    "Ingenious Skaab",
    "{2}{U}",
    "Creature — Zombie Horror",
    "2/3",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "{U}: This creature gets +1/-1 until end of turn."
  ]

def insatiableGorgers : CardDef :=
  fromOracle [
    "Insatiable Gorgers",
    "{2}{R}{R}",
    "Creature — Vampire Berserker",
    "5/3",
    "This creature attacks each combat if able.",
    "Madness {3}{R} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def invasiveSurgery : CardDef :=
  fromOracle [
    "Invasive Surgery",
    "{U}",
    "Instant",
    "Counter target sorcery spell.",
    "Delirium — If there are four or more card types among cards in your graveyard, search the graveyard, hand, and library of that spell's controller for any number of cards with the same name as that spell, exile those cards, then that player shuffles."
  ]

def ironcladSlayer : CardDef :=
  fromOracle [
    "Ironclad Slayer",
    "{2}{W}",
    "Creature — Human Warrior",
    "3/2",
    "When this creature enters, you may return target Aura or Equipment card from your graveyard to your hand."
  ]

def jacesScrutiny : CardDef :=
  fromOracle [
    "Jace's Scrutiny",
    "{1}{U}",
    "Instant",
    "Target creature gets -4/-0 until end of turn.",
    "Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def kindlyStranger : CardDef :=
  fromOracle [
    "Kindly Stranger",
    "{2}{B}",
    "Creature — Human",
    "2/3",
    "Delirium — {2}{B}: Transform this creature. Activate only if there are four or more card types among cards in your graveyard.",
    "//",
    "Demon-Possessed Witch",
    "Creature — Human Shaman",
    "4/3",
    "Color indicator: Black",
    "When this creature transforms into Demon-Possessed Witch, you may destroy target creature."
  ]

def laboratoryBrute : CardDef :=
  fromOracle [
    "Laboratory Brute",
    "{3}{U}",
    "Creature — Zombie Horror",
    "3/3",
    "When this creature enters, mill four cards."
  ]

def lilianasElite : CardDef :=
  fromOracle [
    "Liliana's Elite",
    "{2}{B}",
    "Creature — Zombie",
    "1/1",
    "This creature gets +1/+1 for each creature card in your graveyard."
  ]

def lilianaTheLastHope : CardDef :=
  fromOracle [
    "Liliana, the Last Hope",
    "{1}{B}{B}",
    "Legendary Planeswalker — Liliana",
    "Loyalty: 3",
    "+1: Up to one target creature gets -2/-1 until your next turn.",
    "−2: Mill two cards, then you may return a creature card from your graveyard to your hand.",
    "−7: You get an emblem with \"At the beginning of your end step, create X 2/2 black Zombie creature tokens, where X is two plus the number of Zombies you control.\""
  ]

def loneRider : CardDef :=
  fromOracle [
    "Lone Rider",
    "{1}{W}",
    "Creature — Human Knight",
    "1/1",
    "First strike, lifelink",
    "At the beginning of the end step, if you gained 3 or more life this turn, transform this creature.",
    "//",
    "It That Rides as One",
    "Creature — Eldrazi Horror",
    "4/4",
    "First strike, trample, lifelink"
  ]

def madProphet : CardDef :=
  fromOracle [
    "Mad Prophet",
    "{3}{R}",
    "Creature — Human Shaman",
    "2/2",
    "Haste",
    "{T}, Discard a card: Draw a card."
  ]

def magmaticChasm : CardDef :=
  fromOracle [
    "Magmatic Chasm",
    "{1}{R}",
    "Sorcery",
    "Creatures without flying can't block this turn."
  ]

def makeMischief : CardDef :=
  fromOracle [
    "Make Mischief",
    "{2}{R}",
    "Sorcery",
    "Make Mischief deals 1 damage to any target. Create a 1/1 red Devil creature token. It has \"When this token dies, it deals 1 damage to any target.\""
  ]

def manicScribe : CardDef :=
  fromOracle [
    "Manic Scribe",
    "{1}{U}",
    "Creature — Human Wizard",
    "0/3",
    "When this creature enters, each opponent mills three cards.",
    "Delirium — At the beginning of each opponent's upkeep, if there are four or more card types among cards in your graveyard, that player mills three cards."
  ]

def mercilessResolve : CardDef :=
  fromOracle [
    "Merciless Resolve",
    "{2}{B}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice a creature or land.",
    "Draw two cards."
  ]

def mercurialGeists : CardDef :=
  fromOracle [
    "Mercurial Geists",
    "{2}{U}{R}",
    "Creature — Spirit",
    "1/3",
    "Flying",
    "Whenever you cast an instant or sorcery spell, this creature gets +3/+0 until end of turn."
  ]

def mindwrackDemon : CardDef :=
  fromOracle [
    "Mindwrack Demon",
    "{2}{B}{B}",
    "Creature — Demon",
    "4/5",
    "Flying, trample",
    "When this creature enters, mill four cards.",
    "Delirium — At the beginning of your upkeep, you lose 4 life unless there are four or more card types among cards in your graveyard."
  ]

def mockeryOfNature : CardDef :=
  fromOracle [
    "Mockery of Nature",
    "{9}",
    "Creature — Eldrazi Beast",
    "6/5",
    "Emerge {7}{G} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, you may destroy target artifact or enchantment."
  ]

def mournwillow : CardDef :=
  fromOracle [
    "Mournwillow",
    "{1}{B}{G}",
    "Creature — Plant Skeleton",
    "3/2",
    "Haste",
    "Delirium — When this creature enters, if there are four or more card types among cards in your graveyard, creatures with power 2 or less can't block this turn."
  ]

def murderersAxe : CardDef :=
  fromOracle [
    "Murderer's Axe",
    "{4}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2.",
    "Equip—Discard a card."
  ]

def nahirisWrath : CardDef :=
  fromOracle [
    "Nahiri's Wrath",
    "{2}{R}",
    "Sorcery",
    "As an additional cost to cast this spell, discard X cards.",
    "Nahiri's Wrath deals damage equal to the total mana value of the discarded cards to each of up to X target creatures and/or planeswalkers."
  ]

def nearheathChaplain : CardDef :=
  fromOracle [
    "Nearheath Chaplain",
    "{3}{W}",
    "Creature — Human Cleric",
    "3/1",
    "Lifelink",
    "{2}{W}, Exile this card from your graveyard: Create two 1/1 white Spirit creature tokens with flying. Activate only as a sorcery."
  ]

def noosegrafMob : CardDef :=
  fromOracle [
    "Noosegraf Mob",
    "{4}{B}{B}",
    "Creature — Zombie",
    "0/0",
    "This creature enters with five +1/+1 counters on it.",
    "Whenever a player casts a spell, remove a +1/+1 counter from this creature. If you do, create a 2/2 black Zombie creature token."
  ]

def oliviasBloodsworn : CardDef :=
  fromOracle [
    "Olivia's Bloodsworn",
    "{1}{B}",
    "Creature — Vampire Soldier",
    "2/1",
    "Flying",
    "This creature can't block.",
    "{R}: Target Vampire gains haste until end of turn."
  ]

def oliviaMobilizedForWar : CardDef :=
  fromOracle [
    "Olivia, Mobilized for War",
    "{1}{B}{R}",
    "Legendary Creature — Vampire Knight",
    "3/3",
    "Flying",
    "Whenever another creature you control enters, you may discard a card. If you do, put a +1/+1 counter on that creature, it gains haste until end of turn, and it becomes a Vampire in addition to its other types."
  ]

def permeatingMass : CardDef :=
  fromOracle [
    "Permeating Mass",
    "{G}",
    "Creature — Spirit",
    "1/3",
    "Whenever this creature deals combat damage to a creature, that creature becomes a copy of this creature."
  ]

def pickTheBrain : CardDef :=
  fromOracle [
    "Pick the Brain",
    "{2}{B}",
    "Sorcery",
    "Target opponent reveals their hand. You choose a nonland card from it and exile that card.",
    "Delirium — If there are four or more card types among cards in your graveyard, search that player's graveyard, hand, and library for any number of cards with the same name as the exiled card, exile those cards, then that player shuffles."
  ]

def piecesOfThePuzzle : CardDef :=
  fromOracle [
    "Pieces of the Puzzle",
    "{2}{U}",
    "Sorcery",
    "Reveal the top five cards of your library. Put up to two instant and/or sorcery cards from among them into your hand and the rest into your graveyard."
  ]

def poreOverThePages : CardDef :=
  fromOracle [
    "Pore Over the Pages",
    "{3}{U}{U}",
    "Sorcery",
    "Draw three cards, untap up to two lands, then discard a card."
  ]

def prizedAmalgam : CardDef :=
  fromOracle [
    "Prized Amalgam",
    "{1}{U}{B}",
    "Creature — Zombie",
    "3/3",
    "Whenever a creature enters, if it entered from your graveyard or you cast it from your graveyard, return this card from your graveyard to the battlefield tapped at the beginning of the next end step."
  ]

def puncturingLight : CardDef :=
  fromOracle [
    "Puncturing Light",
    "{1}{W}",
    "Instant",
    "Destroy target attacking or blocking creature with power 3 or less."
  ]

def pyreHound : CardDef :=
  fromOracle [
    "Pyre Hound",
    "{3}{R}",
    "Creature — Elemental Dog",
    "2/3",
    "Trample",
    "Whenever you cast an instant or sorcery spell, put a +1/+1 counter on this creature."
  ]

def rattlechains : CardDef :=
  fromOracle [
    "Rattlechains",
    "{1}{U}",
    "Creature — Spirit",
    "2/1",
    "Flash",
    "Flying",
    "When this creature enters, target Spirit gains hexproof until end of turn.",
    "You may cast Spirit spells as though they had flash."
  ]

def ravenousBloodseeker : CardDef :=
  fromOracle [
    "Ravenous Bloodseeker",
    "{1}{R}",
    "Creature — Vampire Berserker",
    "1/3",
    "Discard a card: This creature gets +2/-2 until end of turn."
  ]

def reaperOfFlightMoonsilver : CardDef :=
  fromOracle [
    "Reaper of Flight Moonsilver",
    "{3}{W}{W}",
    "Creature — Angel",
    "3/3",
    "Flying",
    "Delirium — Sacrifice another creature: This creature gets +2/+1 until end of turn. Activate only if there are four or more card types among cards in your graveyard."
  ]

def relentlessDead : CardDef :=
  fromOracle [
    "Relentless Dead",
    "{B}{B}",
    "Creature — Zombie",
    "2/2",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When this creature dies, you may pay {B}. If you do, return it to its owner's hand.",
    "When this creature dies, you may pay {X}. If you do, return another target Zombie creature card with mana value X from your graveyard to the battlefield."
  ]

def riseFromTheGrave : CardDef :=
  fromOracle [
    "Rise from the Grave",
    "{4}{B}",
    "Sorcery",
    "Put target creature card from a graveyard onto the battlefield under your control. That creature is a black Zombie in addition to its other colors and types."
  ]

def rushOfAdrenaline : CardDef :=
  fromOracle [
    "Rush of Adrenaline",
    "{R}",
    "Instant",
    "Target creature gets +2/+1 and gains trample until end of turn."
  ]

def ruthlessDisposal : CardDef :=
  fromOracle [
    "Ruthless Disposal",
    "{4}{B}",
    "Sorcery",
    "As an additional cost to cast this spell, discard a card and sacrifice a creature.",
    "Two target creatures each get -13/-13 until end of turn."
  ]

def sageOfAncientLore : CardDef :=
  fromOracle [
    "Sage of Ancient Lore",
    "{4}{G}",
    "Creature — Human Shaman Werewolf",
    "*/*",
    "Sage of Ancient Lore's power and toughness are each equal to the number of cards in your hand.",
    "When this creature enters, draw a card.",
    "At the beginning of each upkeep, if no spells were cast last turn, transform this creature.",
    "//",
    "Werewolf of Ancient Hunger",
    "Creature — Werewolf",
    "*/*",
    "Color indicator: Green",
    "Vigilance, trample",
    "Werewolf of Ancient Hunger's power and toughness are each equal to the total number of cards in all players' hands.",
    "At the beginning of each upkeep, if a player cast two or more spells last turn, transform this creature."
  ]

def scourgeWolf : CardDef :=
  fromOracle [
    "Scourge Wolf",
    "{R}{R}",
    "Creature — Wolf Horror",
    "2/2",
    "First strike",
    "Delirium — This creature has double strike as long as there are four or more card types among cards in your graveyard."
  ]

def shredsOfSanity : CardDef :=
  fromOracle [
    "Shreds of Sanity",
    "{2}{R}",
    "Sorcery",
    "Return up to one target instant card and up to one target sorcery card from your graveyard to your hand, then discard a card. Exile Shreds of Sanity."
  ]

def sigardasAid : CardDef :=
  fromOracle [
    "Sigarda's Aid",
    "{W}",
    "Enchantment",
    "You may cast Aura and Equipment spells as though they had flash.",
    "Whenever an Equipment you control enters, you may attach it to target creature you control."
  ]

def sigardaHeronsGrace : CardDef :=
  fromOracle [
    "Sigarda, Heron's Grace",
    "{3}{G}{W}",
    "Legendary Creature — Angel",
    "4/5",
    "Flying",
    "You and Humans you control have hexproof.",
    "{2}, Exile a card from your graveyard: Create a 1/1 white Human Soldier creature token."
  ]

def sigardianPriest : CardDef :=
  fromOracle [
    "Sigardian Priest",
    "{1}{W}",
    "Creature — Human Cleric",
    "1/2",
    "{1}, {T}: Tap target non-Human creature."
  ]

def sinProdder : CardDef :=
  fromOracle [
    "Sin Prodder",
    "{2}{R}",
    "Creature — Devil",
    "3/2",
    "Menace",
    "At the beginning of your upkeep, reveal the top card of your library. Any opponent may have you put that card into your graveyard. If a player does, this creature deals damage to that player equal to that card's mana value. Otherwise, put that card into your hand."
  ]

def slayersPlate : CardDef :=
  fromOracle [
    "Slayer's Plate",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +4/+2.",
    "Whenever equipped creature dies, if it was a Human, create a 1/1 white Spirit creature token with flying.",
    "Equip {3}"
  ]

def sorinGrimNemesis : CardDef :=
  fromOracle [
    "Sorin, Grim Nemesis",
    "{4}{W}{B}",
    "Legendary Planeswalker — Sorin",
    "Loyalty: 6",
    "+1: Reveal the top card of your library and put that card into your hand. Each opponent loses life equal to its mana value.",
    "−X: Sorin deals X damage to target creature or planeswalker and you gain X life.",
    "−9: Create a number of 1/1 black Vampire Knight creature tokens with lifelink equal to the highest life total among all players."
  ]

def spiritOfTheHunt : CardDef :=
  fromOracle [
    "Spirit of the Hunt",
    "{1}{G}{G}",
    "Creature — Wolf Spirit",
    "3/3",
    "Flash",
    "When this creature enters, each other creature you control that's a Wolf or a Werewolf gets +0/+3 until end of turn."
  ]

def startledAwake : CardDef :=
  fromOracle [
    "Startled Awake",
    "{2}{U}{U}",
    "Sorcery",
    "Target opponent mills thirteen cards.",
    "{3}{U}{U}: Put this card from your graveyard onto the battlefield transformed. Activate only as a sorcery.",
    "//",
    "Persistent Nightmare",
    "Creature — Nightmare",
    "1/1",
    "Color indicator: Blue",
    "Skulk (This creature can't be blocked by creatures with greater power.)",
    "When this creature deals combat damage to a player, return it to its owner's hand."
  ]

def steadfastCathar : CardDef :=
  fromOracle [
    "Steadfast Cathar",
    "{1}{W}",
    "Creature — Human Soldier",
    "2/1",
    "Whenever this creature attacks, it gets +0/+2 until end of turn."
  ]

def stormriderSpirit : CardDef :=
  fromOracle [
    "Stormrider Spirit",
    "{4}{U}",
    "Creature — Spirit",
    "3/3",
    "Flash",
    "Flying"
  ]

def stromkirkCondemned : CardDef :=
  fromOracle [
    "Stromkirk Condemned",
    "{B}{B}",
    "Creature — Vampire Horror",
    "2/2",
    "Discard a card: Vampires you control get +1/+1 until end of turn. Activate only once each turn."
  ]

def swiftSpinner : CardDef :=
  fromOracle [
    "Swift Spinner",
    "{3}{G}",
    "Creature — Spider",
    "2/3",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Reach (This creature can block creatures with flying.)"
  ]

def takeInventory : CardDef :=
  fromOracle [
    "Take Inventory",
    "{1}{U}",
    "Sorcery",
    "Draw a card, then draw cards equal to the number of cards named Take Inventory in your graveyard."
  ]

def tatteredHaunter : CardDef :=
  fromOracle [
    "Tattered Haunter",
    "{1}{U}",
    "Creature — Spirit",
    "2/1",
    "Flying",
    "This creature can block only creatures with flying."
  ]

def terrarion : CardDef :=
  fromOracle [
    "Terrarion",
    "{1}",
    "Artifact",
    "This artifact enters tapped.",
    "{2}, {T}, Sacrifice this artifact: Add two mana in any combination of colors.",
    "When this artifact is put into a graveyard from the battlefield, draw a card."
  ]

def thaliasLancers : CardDef :=
  fromOracle [
    "Thalia's Lancers",
    "{3}{W}{W}",
    "Creature — Human Knight",
    "4/4",
    "First strike",
    "When this creature enters, you may search your library for a legendary card, reveal it, put it into your hand, then shuffle."
  ]

def thornhideWolves : CardDef :=
  fromOracle [
    "Thornhide Wolves",
    "{4}{G}",
    "Creature — Wolf",
    "4/5"
  ]

def thrabenFoulbloods : CardDef :=
  fromOracle [
    "Thraben Foulbloods",
    "{2}{B}",
    "Creature — Zombie Dog",
    "3/2",
    "Delirium — This creature gets +1/+1 and has menace as long as there are four or more card types among cards in your graveyard. (A creature with menace can't be blocked except by two or more creatures.)"
  ]

def topplegeist : CardDef :=
  fromOracle [
    "Topplegeist",
    "{W}",
    "Creature — Spirit",
    "1/1",
    "Flying",
    "When this creature enters, tap target creature an opponent controls.",
    "Delirium — At the beginning of each opponent's upkeep, if there are four or more card types among cards in your graveyard, tap target creature that player controls."
  ]

def tormentingVoice : CardDef :=
  fromOracle [
    "Tormenting Voice",
    "{1}{R}",
    "Sorcery",
    "As an additional cost to cast this spell, discard a card.",
    "Draw two cards."
  ]

def trueFaithCenser : CardDef :=
  fromOracle [
    "True-Faith Censer",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1 and has vigilance.",
    "As long as equipped creature is a Human, it gets an additional +1/+0.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def ulrichOfTheKrallenhorde : CardDef :=
  fromOracle [
    "Ulrich of the Krallenhorde",
    "{3}{R}{G}",
    "Legendary Creature — Human Werewolf",
    "4/4",
    "Whenever this creature enters or transforms into Ulrich of the Krallenhorde, target creature gets +4/+4 until end of turn.",
    "At the beginning of each upkeep, if no spells were cast last turn, transform Ulrich of the Krallenhorde.",
    "//",
    "Ulrich, Uncontested Alpha",
    "Legendary Creature — Werewolf",
    "6/6",
    "Color indicator: Red, Green",
    "Whenever this creature transforms into Ulrich, Uncontested Alpha, you may have it fight target non-Werewolf creature you don't control.",
    "At the beginning of each upkeep, if a player cast two or more spells last turn, transform Ulrich."
  ]

def ulvenwaldCaptive : CardDef :=
  fromOracle [
    "Ulvenwald Captive",
    "{1}{G}",
    "Creature — Werewolf Horror",
    "1/2",
    "Defender",
    "{T}: Add {G}.",
    "{5}{G}{G}: Transform this creature.",
    "//",
    "Ulvenwald Abomination",
    "Creature — Eldrazi Werewolf",
    "4/6",
    "{T}: Add {C}{C}."
  ]

def vesselOfNascency : CardDef :=
  fromOracle [
    "Vessel of Nascency",
    "{G}",
    "Enchantment",
    "{1}{G}, Sacrifice this enchantment: Reveal the top four cards of your library. You may put an artifact, creature, enchantment, land, or planeswalker card from among them into your hand. Put the rest into your graveyard."
  ]

def veteranCathar : CardDef :=
  fromOracle [
    "Veteran Cathar",
    "{1}{G}",
    "Creature — Human Soldier",
    "2/2",
    "{3}{W}: Target Human gains double strike until end of turn."
  ]

def voldarenPariah : CardDef :=
  fromOracle [
    "Voldaren Pariah",
    "{3}{B}{B}",
    "Creature — Vampire Horror",
    "3/3",
    "Flying",
    "Sacrifice three other creatures: Transform this creature.",
    "Madness {B}{B}{B} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)",
    "//",
    "Abolisher of Bloodlines",
    "Creature — Eldrazi Vampire",
    "6/5",
    "Flying",
    "When this creature transforms into Abolisher of Bloodlines, target opponent sacrifices three creatures of their choice."
  ]

def weirdedVampire : CardDef :=
  fromOracle [
    "Weirded Vampire",
    "{3}{B}",
    "Creature — Vampire Horror",
    "3/3",
    "Madness {2}{B} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def wharfInfiltrator : CardDef :=
  fromOracle [
    "Wharf Infiltrator",
    "{1}{U}",
    "Creature — Human Horror",
    "1/1",
    "Skulk (This creature can't be blocked by creatures with greater power.)",
    "Whenever this creature deals combat damage to a player, you may draw a card. If you do, discard a card.",
    "Whenever you discard a creature card, you may pay {2}. If you do, create a 3/2 colorless Eldrazi Horror creature token."
  ]

def wolfkinBond : CardDef :=
  fromOracle [
    "Wolfkin Bond",
    "{4}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, create a 2/2 green Wolf creature token.",
    "Enchanted creature gets +2/+2."
  ]

/-- Every unique playable card in *Shadows over Innistrad Remastered* (SIR). -/
@[irreducible, noinline] def shadowsOverInnistradRemasteredCards : Array CardDef := #[
  abundantMaw,
  accursedWitch,
  advancedStitchwing,
  aimHigh,
  alchemistsGreeting,
  almsOfTheVein,
  alteredEgo,
  alwaysWatching,
  angelicPurge,
  anguishedUnmaking,
  apothecaryGeist,
  archangelAvacyn,
  arlinnKord,
  assembledAlphas,
  avacynsJudgment,
  bedlamReveler,
  bitingRain,
  blessedAlliance,
  bloodMist,
  bloodbriar,
  bloodhallPriest,
  bloodmadVampire,
  borrowedGrace,
  borrowedHostility,
  borrowedMalevolence,
  boundByMoonsilver,
  brainInAJar,
  briarbridgePatrol,
  burnFromWithin,
  bygoneBishop,
  bywayCourier,
  callTheBloodline,
  certainDeath,
  chokedEstuary,
  clearShot,
  collectiveBrutality,
  collectiveDefiance,
  collectiveEffort,
  compellingDeterrence,
  conduitOfStorms,
  confirmSuspicions,
  confrontTheUnknown,
  convolute,
  courageousOutrider,
  crawlingSensation,
  crowOfDarkTidings,
  cryptolithFragment,
  cryptolithRite,
  curiousHomunculus,
  daringSleuth,
  darkSalvation,
  dauntlessCathar,
  dawnGryff,
  deadWeight,
  deathcapCultivator,
  decimatorOfTheProvinces,
  declarationInStone,
  denyExistence,
  derangedWhelp,
  descendUponTheSinful,
  devilsPlayground,
  devilthornFox,
  diregrafColossus,
  distendedMindbender,
  docentOfPerfection,
  dragUnder,
  drogskolShieldmate,
  drownyardBehemoth,
  drownyardExplorers,
  drunauCorpseTrawler,
  duskFeaster,
  duskwatchRecruiter,
  elderDeepFiend,
  eldritchEvolution,
  emberEyeWolf,
  emrakulThePromisedEnd,
  epiphanyAtTheDrownyard,
  epitaphGolem,
  erdwalIlluminator,
  essenceFlux,
  eternalScourge,
  everAfter,
  explosiveApparatus,
  exultantCultist,
  faithUnbroken,
  faithbearerPaladin,
  falkenrathGorger,
  feveredVisions,
  fieldCreeper,
  fiendBinder,
  fieryTemper,
  flamebladeAngel,
  fleetingMemories,
  fogwalker,
  forebodingRuins,
  forest,
  forgottenCreation,
  forsakenSanctuary,
  fortifiedVillage,
  foulOrchard,
  furybladeVampire,
  galvanicBombardment,
  gameTrail,
  gatstafArsonists,
  gavonyUnhallowed,
  geierReachBandit,
  geierReachSanitarium,
  geistOfTheArchives,
  geralfsMasterpiece,
  ghoulcallersAccomplice,
  gisaAndGeralf,
  gisasBidding,
  gnarlwoodDryad,
  goldnightCastigator,
  grafHarvest,
  grafMole,
  grafRats,
  grappleWithThePast,
  grimFlayer,
  grotesqueMutation,
  groundskeeper,
  gryffsBoon,
  guardianOfPilgrims,
  hamletCaptain,
  hanweirBattlements,
  hanweirGarrison,
  harvestHand,
  hauntedDead,
  heronsGraceChampion,
  highlandLake,
  hinterlandLogger,
  hopeAgainstHope,
  howlpackResurgence,
  howlpackWolf,
  humbleTheBrute,
  imprisonedInTheMoon,
  incendiaryFlow,
  indulgentAristocrat,
  ingeniousSkaab,
  insatiableGorgers,
  insolentNeonate,
  intrepidProvisioner,
  invasiveSurgery,
  ironcladSlayer,
  ishkanahGrafwidow,
  island,
  jacesScrutiny,
  jaceUnravelerOfSecrets,
  kindlyStranger,
  laboratoryBrute,
  lightningAxe,
  lilianasElite,
  lilianaTheLastHope,
  loneRider,
  lunarchMantle,
  lupinePrototype,
  macabreWaltz,
  madProphet,
  magmaticChasm,
  magnifyingGlass,
  makeMischief,
  manicScribe,
  mausoleumWanderer,
  mercilessResolve,
  mercurialGeists,
  midnightScavengers,
  mindsDilation,
  mindwrackDemon,
  mirrorwingDragon,
  mockeryOfNature,
  moonlightHunt,
  morkrutNecropod,
  mountain,
  mournwillow,
  murderersAxe,
  nahirisWrath,
  nahiriTheHarbinger,
  nearheathChaplain,
  nebelgastHerald,
  neglectedHeirloom,
  nooseConstrictor,
  noosegrafMob,
  obsessiveSkinner,
  odricLunarchMarshal,
  oliviasBloodsworn,
  oliviasDragoon,
  oliviaMobilizedForWar,
  ongoingInvestigation,
  packGuardian,
  permeatingMass,
  pickTheBrain,
  piecesOfThePuzzle,
  plains,
  poreOverThePages,
  portTown,
  prizedAmalgam,
  puncturingLight,
  pyreHound,
  rabidBite,
  rattlechains,
  ravenousBloodseeker,
  reaperOfFlightMoonsilver,
  relentlessDead,
  rideDown,
  riseFromTheGrave,
  riseFromTheTides,
  rushOfAdrenaline,
  ruthlessDisposal,
  sageOfAncientLore,
  sanitariumSkeleton,
  scourgeWolf,
  seasonsPast,
  secondHarvest,
  selflessSpirit,
  shredsOfSanity,
  shrillHowler,
  sigardasAid,
  sigardaHeronsGrace,
  sigardianPriest,
  sinProdder,
  slayersPlate,
  sorinGrimNemesis,
  soulSeparator,
  spectralShepherd,
  spellQueller,
  spiritOfTheHunt,
  splendidReclamation,
  spontaneousMutation,
  startledAwake,
  steadfastCathar,
  stensiaMasquerade,
  stitchersGraft,
  stoneQuarry,
  stormriderSpirit,
  strengthOfArms,
  stromkirkCondemned,
  stromkirkOccultist,
  subjugatorAngel,
  summaryDismissal,
  swamp,
  swiftSpinner,
  takeInventory,
  tamiyosJournal,
  tamiyoFieldResearcher,
  tatteredHaunter,
  terrarion,
  thaliasLancers,
  thaliaHereticCathar,
  thermoAlchemist,
  thingInTheIce,
  thornhideWolves,
  thrabenFoulbloods,
  thrabenInspector,
  tirelessTracker,
  topplegeist,
  tormentingVoice,
  townGossipmonger,
  traverseTheUlvenwald,
  treeOfPerdition,
  triskaidekaphobia,
  trueFaithCenser,
  ulrichOfTheKrallenhorde,
  ulrichsKindred,
  ulvenwaldCaptive,
  ulvenwaldHydra,
  ulvenwaldMysteries,
  uncagedFury,
  vesselOfNascency,
  veteranCathar,
  villageMessenger,
  voldarenPariah,
  weirdedVampire,
  weirdingWood,
  westvaleAbbey,
  wharfInfiltrator,
  wildFieldScarecrow,
  wolfkinBond,
  woodlandStream,
  wretchedGryff
]

end Mtg.Engine.Catalog
