import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Marvel Universe / Source Material Cards catalog

Oracle characteristics for every unique card in Source Material Cards /
Marvel Universe (MAR). Each new card is defined by its official Gatherer
Oracle text, and every rules line is modeled: no card keeps a line as printed
text. Reprints already defined in earlier catalog modules are reused directly.

Source: Gatherer set `MAR` (https://gatherer.wizards.com/sets/MAR; 100 English
printings deduplicating to 94 unique Oracle cards). When Scryfall does not match
Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def alibouAncientWitness : CardDef :=
  fromOracle [
    "Alibou, Ancient Witness",
    "{3}{R}{W}",
    "Legendary Artifact Creature — Golem",
    "4/5",
    "Other artifact creatures you control have haste.",
    "Whenever one or more artifact creatures you control attack, Alibou deals X damage to any target and you scry X, where X is the number of tapped artifacts you control."
  ]

def anthemOfChampions : CardDef :=
  fromOracle [
    "Anthem of Champions",
    "{G}{W}",
    "Enchantment",
    "Creatures you control get +1/+1."
  ]

def arachnogenesis : CardDef :=
  fromOracle [
    "Arachnogenesis",
    "{2}{G}",
    "Instant",
    "Create X 1/2 green Spider creature tokens with reach, where X is the number of creatures attacking you. Prevent all combat damage that would be dealt this turn by non-Spider creatures."
  ]

def arastaOfTheEndlessWeb : CardDef :=
  fromOracle [
    "Arasta of the Endless Web",
    "{2}{G}{G}",
    "Legendary Enchantment Creature — Spider",
    "3/5",
    "Reach",
    "Whenever an opponent casts an instant or sorcery spell, create a 1/2 green Spider creature token with reach."
  ]

def archangelOfThune : CardDef :=
  fromOracle [
    "Archangel of Thune",
    "{3}{W}{W}",
    "Creature — Angel",
    "3/4",
    "Flying",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "Whenever you gain life, put a +1/+1 counter on each creature you control."
  ]

def aureliaTheWarleader : CardDef :=
  fromOracle [
    "Aurelia, the Warleader",
    "{2}{R}{R}{W}{W}",
    "Legendary Creature — Angel",
    "3/4",
    "Flying, vigilance, haste",
    "Whenever Aurelia attacks for the first time each turn, untap all creatures you control. After this phase, there is an additional combat phase."
  ]

def bedlam : CardDef :=
  fromOracle [
    "Bedlam",
    "{2}{R}{R}",
    "Enchantment",
    "Creatures can't block."
  ]

def blackPantherWakandanKing : CardDef :=
  fromOracle [
    "Black Panther, Wakandan King",
    "{G}{W}",
    "Legendary Creature — Human Noble Hero",
    "2/2",
    "First strike",
    "Survey the Realm — Whenever Black Panther or another creature you control enters, put a +1/+1 counter on target land you control.",
    "Mine Vibranium — {3}: Move all +1/+1 counters from target land you control onto target creature. If one or more +1/+1 counters are moved this way, you gain that much life and draw a card."
  ]

def captainAmericaFirstAvenger : CardDef :=
  fromOracle [
    "Captain America, First Avenger",
    "{R}{W}{U}",
    "Legendary Creature — Human Soldier Hero",
    "4/4",
    "Throw . . . — {3}, Unattach an Equipment from Captain America: He deals damage equal to that Equipment's mana value divided as you choose among one, two, or three targets.",
    ". . . Catch — At the beginning of combat on your turn, attach up to one target Equipment you control to Captain America."
  ]

def cleverImpersonator : CardDef :=
  fromOracle [
    "Clever Impersonator",
    "{2}{U}{U}",
    "Creature — Shapeshifter",
    "0/0",
    "You may have this creature enter as a copy of any nonland permanent on the battlefield."
  ]

def comeuppance : CardDef :=
  fromOracle [
    "Comeuppance",
    "{3}{W}",
    "Instant",
    "Prevent all damage that would be dealt to you and planeswalkers you control this turn by sources you don't control. If damage from a creature source is prevented this way, Comeuppance deals that much damage to that creature. If damage from a noncreature source is prevented this way, Comeuppance deals that much damage to the source's controller."
  ]

def counterspell : CardDef :=
  fromOracle [
    "Counterspell",
    "{U}{U}",
    "Instant",
    "Counter target spell."
  ]

def cyberdriveAwakener : CardDef :=
  fromOracle [
    "Cyberdrive Awakener",
    "{5}{U}",
    "Artifact Creature — Construct",
    "4/4",
    "Flying",
    "Other artifact creatures you control have flying.",
    "When this creature enters, each noncreature artifact you control becomes a 4/4 artifact creature until end of turn."
  ]

def dauthiVoidwalker : CardDef :=
  fromOracle [
    "Dauthi Voidwalker",
    "{B}{B}",
    "Creature — Dauthi Rogue",
    "3/2",
    "Shadow (This creature can block or be blocked by only creatures with shadow.)",
    "If a card would be put into an opponent's graveyard from anywhere, instead exile it with a void counter on it.",
    "{T}, Sacrifice this creature: Choose an exiled card an opponent owns with a void counter on it. You may play it this turn without paying its mana cost."
  ]

def defenseOfTheHeart : CardDef :=
  fromOracle [
    "Defense of the Heart",
    "{3}{G}",
    "Enchantment",
    "At the beginning of your upkeep, if an opponent controls three or more creatures, sacrifice this enchantment, search your library for up to two creature cards, put those cards onto the battlefield, then shuffle."
  ]

def dontMove : CardDef :=
  fromOracle [
    "Don't Move",
    "{3}{W}{W}",
    "Sorcery",
    "Destroy all tapped creatures. Until your next turn, whenever a creature becomes tapped, destroy it."
  ]

def ephemerate : CardDef :=
  fromOracle [
    "Ephemerate",
    "{W}",
    "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control.",
    "Rebound (If you cast this spell from your hand, exile it as it resolves. At the beginning of your next upkeep, you may cast this card from exile without paying its mana cost.)"
  ]

def escapeToTheWilds : CardDef :=
  fromOracle [
    "Escape to the Wilds",
    "{3}{R}{G}",
    "Sorcery",
    "Exile the top five cards of your library. You may play cards exiled this way until the end of your next turn.",
    "You may play an additional land this turn."
  ]

def extinctionEvent : CardDef :=
  fromOracle [
    "Extinction Event",
    "{3}{B}",
    "Sorcery",
    "Choose odd or even. Exile each creature with mana value of the chosen quality. (Zero is even.)"
  ]

def fieryEmancipation : CardDef :=
  fromOracle [
    "Fiery Emancipation",
    "{3}{R}{R}{R}",
    "Enchantment",
    "If a source you control would deal damage to a permanent or player, it deals triple that damage to that permanent or player instead."
  ]

def fightToTheDeath : CardDef :=
  fromOracle [
    "Fight to the Death",
    "{R}{W}",
    "Instant",
    "Destroy all blocking creatures and all blocked creatures."
  ]

def finalAct : CardDef :=
  fromOracle [
    "Final Act",
    "{4}{B}{B}",
    "Sorcery",
    "Choose one or more —",
    "• Destroy all creatures.",
    "• Destroy all planeswalkers.",
    "• Destroy all battles.",
    "• Exile all graveyards.",
    "• Each opponent loses all counters."
  ]

def finalShowdown : CardDef :=
  fromOracle [
    "Final Showdown",
    "{W}",
    "Instant",
    "Spree (Choose one or more additional costs.)",
    "+ {1} — All creatures lose all abilities until end of turn.",
    "+ {1} — Choose a creature you control. It gains indestructible until end of turn.",
    "+ {3}{W}{W} — Destroy all creatures."
  ]

def forceOfVigor : CardDef :=
  fromOracle [
    "Force of Vigor",
    "{2}{G}{G}",
    "Instant",
    "If it's not your turn, you may exile a green card from your hand rather than pay this spell's mana cost.",
    "Destroy up to two target artifacts and/or enchantments."
  ]

def furyOfTheHorde : CardDef :=
  fromOracle [
    "Fury of the Horde",
    "{5}{R}{R}",
    "Sorcery",
    "You may exile two red cards from your hand rather than pay this spell's mana cost.",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

def goblinBombardment : CardDef :=
  fromOracle [
    "Goblin Bombardment",
    "{1}{R}",
    "Enchantment",
    "Sacrifice a creature: This enchantment deals 1 damage to any target."
  ]

def harbingerOfTheSeas : CardDef :=
  fromOracle [
    "Harbinger of the Seas",
    "{1}{U}{U}",
    "Creature — Merfolk Wizard",
    "2/2",
    "Nonbasic lands are Islands."
  ]

def hex : CardDef :=
  fromOracle [
    "Hex",
    "{4}{B}{B}",
    "Sorcery",
    "Destroy six target creatures."
  ]

def hornOfGreed : CardDef :=
  fromOracle [
    "Horn of Greed",
    "{3}",
    "Artifact",
    "Whenever a player plays a land, that player draws a card."
  ]

def huntersInsight : CardDef :=
  fromOracle [
    "Hunter's Insight",
    "{2}{G}",
    "Instant",
    "Choose target creature you control. Whenever that creature deals combat damage to a player or planeswalker this turn, draw that many cards."
  ]

def infernalGrasp : CardDef :=
  fromOracle [
    "Infernal Grasp",
    "{1}{B}",
    "Instant",
    "Destroy target creature. You lose 2 life."
  ]

def ironManTitanOfInnovation : CardDef :=
  fromOracle [
    "Iron Man, Titan of Innovation",
    "{3}{U}{R}",
    "Legendary Artifact Creature — Human Hero",
    "4/4",
    "Flying, haste",
    "Genius Industrialist — Whenever Iron Man attacks, create a Treasure token, then you may sacrifice a noncreature artifact. If you do, search your library for an artifact card with mana value equal to 1 plus the sacrificed artifact's mana value, put it onto the battlefield tapped, then shuffle."
  ]

def leylineBinding : CardDef :=
  fromOracle [
    "Leyline Binding",
    "{5}{W}",
    "Enchantment",
    "Flash",
    "Domain — This spell costs {1} less to cast for each basic land type among lands you control.",
    "When this enchantment enters, exile target nonland permanent an opponent controls until this enchantment leaves the battlefield."
  ]

def lightOfPromise : CardDef :=
  fromOracle [
    "Light of Promise",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has \"Whenever you gain life, put that many +1/+1 counters on this creature.\""
  ]

def lorthosTheTidemaker : CardDef :=
  fromOracle [
    "Lorthos, the Tidemaker",
    "{5}{U}{U}{U}",
    "Legendary Creature — Octopus",
    "8/8",
    "Whenever Lorthos attacks, you may pay {8}. If you do, tap up to eight target permanents. Those permanents don't untap during their controllers' next untap steps."
  ]

def massacreGirl : CardDef :=
  fromOracle [
    "Massacre Girl",
    "{3}{B}{B}",
    "Legendary Creature — Human Assassin",
    "4/4",
    "Menace",
    "When Massacre Girl enters, each other creature gets -1/-1 until end of turn. Whenever a creature dies this turn, each creature other than Massacre Girl gets -1/-1 until end of turn."
  ]

def mechanizedProduction : CardDef :=
  fromOracle [
    "Mechanized Production",
    "{2}{U}{U}",
    "Enchantment — Aura",
    "Enchant artifact you control",
    "At the beginning of your upkeep, create a token that's a copy of enchanted artifact. Then if you control eight or more artifacts with the same name as one another, you win the game."
  ]

def mindbreakTrap : CardDef :=
  fromOracle [
    "Mindbreak Trap",
    "{2}{U}{U}",
    "Instant — Trap",
    "If an opponent cast three or more spells this turn, you may pay {0} rather than pay this spell's mana cost.",
    "Exile any number of target spells."
  ]

def monstrousRage : CardDef :=
  fromOracle [
    "Monstrous Rage",
    "{R}",
    "Instant",
    "Target creature gets +2/+0 until end of turn. Create a Monster Role token attached to it. (If you control another Role on it, put that one into the graveyard. Enchanted creature gets +1/+1 and has trample.)"
  ]

def mysticConfluence : CardDef :=
  fromOracle [
    "Mystic Confluence",
    "{3}{U}{U}",
    "Instant",
    "Choose three. You may choose the same mode more than once.",
    "• Counter target spell unless its controller pays {3}.",
    "• Return target creature to its owner's hand.",
    "• Draw a card."
  ]

def najeelaTheBladeBlossom : CardDef :=
  fromOracle [
    "Najeela, the Blade-Blossom",
    "{2}{R}",
    "Legendary Creature — Human Warrior",
    "3/2",
    "Whenever a Warrior attacks, you may have its controller create a 1/1 white Warrior creature token that's tapped and attacking.",
    "{W}{U}{B}{R}{G}: Untap all attacking creatures. They gain trample, lifelink, and haste until end of turn. After this phase, there is an additional combat phase. Activate only during combat."
  ]

def narsetsReversal : CardDef :=
  fromOracle [
    "Narset's Reversal",
    "{U}{U}",
    "Instant",
    "Copy target instant or sorcery spell, then return it to its owner's hand. You may choose new targets for the copy."
  ]

def nineLives : CardDef :=
  fromOracle [
    "Nine Lives",
    "{1}{W}{W}",
    "Enchantment",
    "Hexproof",
    "If a source would deal damage to you, prevent that damage and put an incarnation counter on this enchantment.",
    "When there are nine or more incarnation counters on this enchantment, exile it.",
    "When this enchantment leaves the battlefield, you lose the game."
  ]

def noMercy : CardDef :=
  fromOracle [
    "No Mercy",
    "{2}{B}{B}",
    "Enchantment",
    "Whenever a creature deals damage to you, destroy it."
  ]

def oppositionAgent : CardDef :=
  fromOracle [
    "Opposition Agent",
    "{2}{B}",
    "Creature — Human Rogue",
    "3/2",
    "Flash",
    "You control your opponents while they're searching their libraries.",
    "While an opponent is searching their library, they exile each card they find. You may play those cards for as long as they remain exiled, and you may spend mana as though it were mana of any color to cast them."
  ]

def parallelLives : CardDef :=
  fromOracle [
    "Parallel Lives",
    "{3}{G}",
    "Enchantment",
    "If an effect would create one or more tokens under your control, it creates twice that many of those tokens instead."
  ]

def primalVigor : CardDef :=
  fromOracle [
    "Primal Vigor",
    "{4}{G}",
    "Enchantment",
    "If one or more tokens would be created, twice that many of those tokens are created instead.",
    "If one or more +1/+1 counters would be put on a creature, twice that many +1/+1 counters are put on that creature instead."
  ]

def privilegedPosition : CardDef :=
  fromOracle [
    "Privileged Position",
    "{2}{G/W}{G/W}{G/W}",
    "Enchantment",
    "({G/W} can be paid with either {G} or {W}.)",
    "Other permanents you control have hexproof. (They can't be the targets of spells or abilities your opponents control.)"
  ]

def rancor : CardDef :=
  fromOracle [
    "Rancor",
    "{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+0 and has trample.",
    "When this Aura is put into a graveyard from the battlefield, return it to its owner's hand."
  ]

def ravenousTyrannosaurus : CardDef :=
  fromOracle [
    "Ravenous Tyrannosaurus",
    "{4}{R}{G}",
    "Creature — Dinosaur",
    "6/6",
    "Devour 3 (As this creature enters, you may sacrifice any number of creatures. It enters with three times that many +1/+1 counters on it.)",
    "Whenever this creature attacks, it deals damage equal to its power to up to one other target creature. Excess damage is dealt to that creature's controller instead."
  ]

def reanimate : CardDef :=
  fromOracle [
    "Reanimate",
    "{B}",
    "Sorcery",
    "Put target creature card from a graveyard onto the battlefield under your control. You lose life equal to that card's mana value."
  ]

def relentlessAssault : CardDef :=
  fromOracle [
    "Relentless Assault",
    "{2}{R}{R}",
    "Sorcery",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

def restInPeace : CardDef :=
  fromOracle [
    "Rest in Peace",
    "{1}{W}",
    "Enchantment",
    "When this enchantment enters, exile all graveyards.",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

def returnToTheRanks : CardDef :=
  fromOracle [
    "Return to the Ranks",
    "{X}{W}{W}",
    "Sorcery",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Return X target creature cards with mana value 2 or less from your graveyard to the battlefield."
  ]

def righteousFury : CardDef :=
  fromOracle [
    "Righteous Fury",
    "{4}{W}{W}",
    "Sorcery",
    "Destroy all tapped creatures. You gain 2 life for each creature destroyed this way."
  ]

def riteOfReplication : CardDef :=
  fromOracle [
    "Rite of Replication",
    "{2}{U}{U}",
    "Sorcery",
    "Kicker {5} (You may pay an additional {5} as you cast this spell.)",
    "Create a token that's a copy of target creature. If this spell was kicked, create five of those tokens instead."
  ]

def roamingThrone : CardDef :=
  fromOracle [
    "Roaming Throne",
    "{4}",
    "Artifact Creature — Golem",
    "4/4",
    "Ward {2}",
    "As this creature enters, choose a creature type.",
    "This creature is the chosen type in addition to its other types.",
    "If a triggered ability of another creature you control of the chosen type triggers, it triggers an additional time."
  ]

def savageBeating : CardDef :=
  fromOracle [
    "Savage Beating",
    "{3}{R}{R}",
    "Instant",
    "Cast this spell only during combat on your turn.",
    "Choose one —",
    "• Creatures you control gain double strike until end of turn.",
    "• Untap all creatures you control. After this phase, there is an additional combat phase.",
    "Entwine {1}{R} (Choose both if you pay the entwine cost.)"
  ]

def sawInHalf : CardDef :=
  fromOracle [
    "Saw in Half",
    "{2}{B}",
    "Instant",
    "Destroy target creature. If that creature dies this way, its controller creates two tokens that are copies of that creature, except their power is half that creature's power and their toughness is half that creature's toughness. Round up each time."
  ]

def silkguard : CardDef :=
  fromOracle [
    "Silkguard",
    "{X}{G}",
    "Instant",
    "Put a +1/+1 counter on each of up to X target creatures you control.",
    "Auras, Equipment, and modified creatures you control gain hexproof until end of turn. (Equipment, Auras you control, and counters are modifications.)"
  ]

def simulacrumSynthesizer : CardDef :=
  fromOracle [
    "Simulacrum Synthesizer",
    "{2}{U}",
    "Artifact",
    "When this artifact enters, scry 2.",
    "Whenever another artifact you control with mana value 3 or greater enters, create a 0/0 colorless Construct artifact creature token with \"This token gets +1/+1 for each artifact you control.\""
  ]

def skithiryxTheBlightDragon : CardDef :=
  fromOracle [
    "Skithiryx, the Blight Dragon",
    "{3}{B}{B}",
    "Legendary Creature — Phyrexian Dragon Skeleton",
    "4/4",
    "Flying",
    "Infect (This creature deals damage to creatures in the form of -1/-1 counters and to players in the form of poison counters.)",
    "{B}: Skithiryx gains haste until end of turn.",
    "{B}{B}: Regenerate Skithiryx."
  ]

def steelshapersGift : CardDef :=
  fromOracle [
    "Steelshaper's Gift",
    "{W}",
    "Sorcery",
    "Search your library for an Equipment card, reveal that card, put it into your hand, then shuffle."
  ]

def steelyResolve : CardDef :=
  fromOracle [
    "Steely Resolve",
    "{1}{G}",
    "Enchantment",
    "As this enchantment enters, choose a creature type.",
    "Creatures of the chosen type have shroud. (They can't be the targets of spells or abilities.)"
  ]

def stormForceOfNature : CardDef :=
  fromOracle [
    "Storm, Force of Nature",
    "{1}{G}{U}{R}",
    "Legendary Creature — Mutant Hero",
    "3/4",
    "Flying, vigilance",
    "Ceaseless Tempest — Whenever Storm deals combat damage to a player, the next instant or sorcery spell you cast this turn has storm. (When you cast it, copy it for each spell cast before it this turn. You may choose new targets for the copies.)"
  ]

def sunderingGrowth : CardDef :=
  fromOracle [
    "Sundering Growth",
    "{G/W}{G/W}",
    "Instant",
    "Destroy target artifact or enchantment, then populate. (Create a token that's a copy of a creature token you control.)"
  ]

def tangle : CardDef :=
  fromOracle [
    "Tangle",
    "{1}{G}",
    "Instant",
    "Prevent all combat damage that would be dealt this turn.",
    "Each attacking creature doesn't untap during its controller's next untap step."
  ]

def teferisProtection : CardDef :=
  fromOracle [
    "Teferi's Protection",
    "{2}{W}",
    "Instant",
    "Until your next turn, your life total can't change and you gain protection from everything. All permanents you control phase out. (While they're phased out, they're treated as though they don't exist. They phase in before you untap during your untap step.)",
    "Exile Teferi's Protection."
  ]

def threeStepsAhead : CardDef :=
  fromOracle [
    "Three Steps Ahead",
    "{U}",
    "Instant",
    "Spree (Choose one or more additional costs.)",
    "+ {1}{U} — Counter target spell.",
    "+ {3} — Create a token that's a copy of target artifact or creature you control.",
    "+ {2} — Draw two cards, then discard a card."
  ]

def traumatize : CardDef :=
  fromOracle [
    "Traumatize",
    "{3}{U}{U}",
    "Sorcery",
    "Target player mills half their library, rounded down."
  ]

def unexpectedWindfall : CardDef :=
  fromOracle [
    "Unexpected Windfall",
    "{2}{R}{R}",
    "Instant",
    "As an additional cost to cast this spell, discard a card.",
    "Draw two cards and create two Treasure tokens. (They're artifacts with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def unnaturalGrowth : CardDef :=
  fromOracle [
    "Unnatural Growth",
    "{1}{G}{G}{G}{G}",
    "Enchantment",
    "At the beginning of each combat, double the power and toughness of each creature you control until end of turn."
  ]

def weddingRing : CardDef :=
  fromOracle [
    "Wedding Ring",
    "{2}{W}{W}",
    "Artifact",
    "When this artifact enters, if it was cast, target opponent creates a token that's a copy of it.",
    "Whenever an opponent who controls an artifact named Wedding Ring draws a card during their turn, you draw a card.",
    "Whenever an opponent who controls an artifact named Wedding Ring gains life during their turn, you gain that much life."
  ]

def windsOfChange : CardDef :=
  fromOracle [
    "Winds of Change",
    "{R}",
    "Sorcery",
    "Each player shuffles the cards from their hand into their library, then draws that many cards."
  ]

def wolverineBestThereIs : CardDef :=
  fromOracle [
    "Wolverine, Best There Is",
    "{1}{R}{G}",
    "Legendary Creature — Mutant Berserker Hero",
    "2/2",
    "Unrivaled Lethality — Double all damage Wolverine would deal.",
    "At the beginning of each end step, if Wolverine dealt damage to another creature this turn, put a +1/+1 counter on him.",
    "{1}{G}: Regenerate Wolverine. (The next time he would be destroyed this turn, instead tap him, remove him from combat, and heal all damage on him.)"
  ]

/-- Every unique card in Source Material Cards / Marvel Universe (MAR), sorted alphabetically by Oracle name. -/
@[irreducible, noinline] def marCards : Array CardDef := #[
  alibouAncientWitness,
  anthemOfChampions,
  arachnogenesis,
  arastaOfTheEndlessWeb,
  archangelOfThune,
  aureliaTheWarleader,
  beastWithin,
  bedlam,
  blackPantherWakandanKing,
  captainAmericaFirstAvenger,
  chaosWarp,
  cleverImpersonator,
  comeuppance,
  concertedEffort,
  counterspell,
  cyberdriveAwakener,
  dauthiVoidwalker,
  deadlyDispute,
  defenseOfTheHeart,
  digThroughTime,
  dontMove,
  ephemerate,
  escapeToTheWilds,
  extinctionEvent,
  feedTheSwarm,
  fieryEmancipation,
  fightToTheDeath,
  finalAct,
  finalShowdown,
  forceOfVigor,
  furyOfTheHorde,
  goblinBombardment,
  harbingerOfTheSeas,
  heroicIntervention,
  hex,
  hornOfGreed,
  huntersInsight,
  infernalGrasp,
  ironManTitanOfInnovation,
  leylineBinding,
  lightOfPromise,
  lordOfAtlantis,
  lorthosTheTidemaker,
  massacreGirl,
  mechanizedProduction,
  mindbreakTrap,
  monstrousRage,
  mysticConfluence,
  najeelaTheBladeBlossom,
  narsetsReversal,
  nineLives,
  noMercy,
  oppositionAgent,
  parallelLives,
  pathToExile,
  ponder,
  primalVigor,
  privilegedPosition,
  rancor,
  ravenousTyrannosaurus,
  reanimate,
  reconnaissanceMission,
  relentlessAssault,
  reprieve,
  restInPeace,
  returnToTheRanks,
  righteousFury,
  riteOfReplication,
  roamingThrone,
  savageBeating,
  sawInHalf,
  seizeTheDay,
  shock,
  showAndTell,
  silkguard,
  simulacrumSynthesizer,
  skithiryxTheBlightDragon,
  steelshapersGift,
  steelyResolve,
  stormForceOfNature,
  sunderingGrowth,
  swordOfFireAndIce,
  tangle,
  teferisProtection,
  terminate,
  threeStepsAhead,
  thrillOfPossibility,
  traumatize,
  unexpectedWindfall,
  unnaturalGrowth,
  warleadersCall,
  weddingRing,
  windsOfChange,
  wolverineBestThereIs
]

end Mtg.Engine.Catalog
