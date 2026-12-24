import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AssassinsCreed
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.LordOfTheRingsTalesOfMiddleEarthCommander
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Magic: The Gathering—Doctor Who catalog

Oracle characteristics for every unique playable card in *Magic: The
Gathering—Doctor Who* (WHO). Each new card is defined by its official
Gatherer Oracle text, and every rules line is modeled: no card keeps a line
as printed text. Reprints already defined in earlier catalog modules are
reused directly.

Source: Gatherer set `WHO` (https://gatherer.wizards.com/sets/WHO; 604 English
entries deduplicating to 357 unique playable Oracle cards: 233 new cards
(193 regular/Commander cards plus 40 Planechase cards), plus 124 reprints).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def acesBaseballBat : CardDef :=
  fromOracle [
    "Ace's Baseball Bat",
    "{2}",
    "Legendary Artifact — Equipment",
    "Equipped creature gets +3/+0.",
    "As long as equipped creature is attacking, it has first strike and must be blocked by a Dalek if able.",
    "Equip legendary creature {1}",
    "Equip {3}"
  ]

def aceFearlessRebel : CardDef :=
  fromOracle [
    "Ace, Fearless Rebel",
    "{3}{G}",
    "Legendary Creature — Human Rebel",
    "2/2",
    "Nitro-9 — Whenever Ace attacks, you may sacrifice an artifact. When you do, put a +1/+1 counter on Ace, then it fights up to one target creature defending player controls.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def adiposeOffspring : CardDef :=
  fromOracle [
    "Adipose Offspring",
    "{3}{W}",
    "Creature — Alien",
    "2/2",
    "Emerge {5}{W} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When this creature enters, create a 2/2 white Alien creature token. If this creature's emerge cost was paid, instead create X of those tokens, where X is the sacrificed creature's toughness."
  ]

def adricMathematicalGenius : CardDef :=
  fromOracle [
    "Adric, Mathematical Genius",
    "{1}{U}",
    "Legendary Creature — Human Artificer",
    "1/1",
    "{2}{U}, {T}: Copy target activated or triggered ability you control. You may choose new targets for the copy.",
    "Ultimate Sacrifice — {1}{U}, Sacrifice Adric: Counter target activated or triggered ability.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def alistairTheBrigadier : CardDef :=
  fromOracle [
    "Alistair, the Brigadier",
    "{1}{G}{W}{U}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "Whenever you cast a historic spell, create a 1/1 white Soldier creature token. (Artifacts, legendaries, and Sagas are historic.)",
    "Whenever Alistair attacks, you may pay {8}. If you do, creatures you control get +X/+X until end of turn, where X is the number of historic permanents you control."
  ]

def allOfHistoryAllAtOnce : CardDef :=
  fromOracle [
    "All of History, All at Once",
    "{2}{U}{U}",
    "Sorcery",
    "Time travel. (For each suspended card you own and each permanent you control with a time counter on it, you may add or remove a time counter.)",
    "Storm (When you cast this spell, copy it for each spell cast before it this turn.)"
  ]

def amyPond : CardDef :=
  fromOracle [
    "Amy Pond",
    "{2}{R}",
    "Legendary Creature — Human",
    "2/2",
    "Partner with Rory Williams (When this creature enters, target player may put Rory into their hand from their library, then shuffle.)",
    "Whenever Amy Pond deals combat damage to a player, choose a suspended card you own and remove that many time counters from it.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def amysHome : CardDef :=
  fromOracle [
    "Amy's Home",
    "Plane — Earth",
    "When you planeswalk to Amy's Home and at the beginning of your upkeep, you may exile a nonland card from your hand with a number of time counters on it equal to its mana value. If it doesn't have suspend, it gains suspend.",
    "Whenever chaos ensues, time travel. (For each suspended card you own and each permanent you control with a time counter on it, you may add or remove a time counter.)"
  ]

def anUnearthlyChild : CardDef :=
  fromOracle [
    "An Unearthly Child",
    "{1}{U}{U}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II, III — Reveal cards from the top of your library until you reveal a Doctor card, a card with doctor's companion, or a Vehicle card. Put that card into your hand and the rest on the bottom of your library in a random order."
  ]

def antarcticResearchBase : CardDef :=
  fromOracle [
    "Antarctic Research Base",
    "Plane — Earth",
    "When you planeswalk to Antarctic Research Base and at the beginning of your upkeep, investigate.",
    "Whenever chaos ensues, put X +1/+1 counters on target creature you control, where X is the number of artifacts you control. It becomes a Plant in addition to its other types."
  ]

def aplanMortarium : CardDef :=
  fromOracle [
    "Aplan Mortarium",
    "Plane — Alfava Metraxis",
    "Byzantium Radiation — At the beginning of your upkeep, put an exposure counter on Aplan Mortarium. Then you lose life equal to the number of exposure counters on it.",
    "Whenever chaos ensues, create two 2/2 black Alien Angel artifact creature tokens with first strike, vigilance, and \"Whenever an opponent casts a creature spell, this token isn't a creature until end of turn.\""
  ]

def asForetold : CardDef :=
  fromOracle [
    "As Foretold",
    "{2}{U}",
    "Enchantment",
    "At the beginning of your upkeep, put a time counter on this enchantment.",
    "Once each turn, you may pay {0} rather than pay the mana cost for a spell you cast with mana value X or less, where X is the number of time counters on this enchantment."
  ]

def ashadTheLoneCyberman : CardDef :=
  fromOracle [
    "Ashad, the Lone Cyberman",
    "{1}{U}{B}{R}",
    "Legendary Artifact Creature — Cyberman",
    "3/3",
    "The first nonlegendary artifact spell you cast each turn has casualty 2. (As you cast it, you may sacrifice a creature with power 2 or greater. When you do, copy it. A copy of an artifact spell becomes a token.)",
    "Whenever you sacrifice another creature, put a +1/+1 counter on Ashad."
  ]

def astridPeth : CardDef :=
  fromOracle [
    "Astrid Peth",
    "{1}{W}",
    "Legendary Creature — Human",
    "2/2",
    "Whenever Astrid Peth enters or attacks, create a Food token.",
    "Brand-new Sky — Whenever you sacrifice a Clue or Food, Astrid Peth explores. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on this creature, then put the card back or put it into your graveyard.)"
  ]

def atraxiWarden : CardDef :=
  fromOracle [
    "Atraxi Warden",
    "{4}{W}{W}",
    "Creature — Alien Eye",
    "6/6",
    "Flying",
    "When this creature enters, exile up to one target tapped creature.",
    "Suspend 5—{1}{W} (Rather than cast this card from your hand, you may pay {1}{W} and exile it with five time counters on it. At the beginning of your upkeep, remove a time counter. When the last is removed, you may cast it without paying its mana cost. It has haste.)"
  ]

def autonSoldier : CardDef :=
  fromOracle [
    "Auton Soldier",
    "{4}{U}{U}",
    "Artifact Creature — Alien Soldier",
    "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield, except it isn't legendary, is an artifact in addition to its other types, and has myriad. (Whenever it attacks, for each opponent other than defending player, you may create a token copy that's tapped and attacking that player or a planeswalker they control. Exile the tokens at end of combat.)"
  ]

def badWolfBay : CardDef :=
  fromOracle [
    "Bad Wolf Bay",
    "Plane — Earth",
    "At the beginning of combat on your turn, exile up to one target creature. Return it to the battlefield under its owner's control at the beginning of the next end step.",
    "When chaos ensues, cards can't enter from exile this turn. Then planeswalk."
  ]

def banishToAnotherUniverse : CardDef :=
  fromOracle [
    "Banish to Another Universe",
    "{4}{W}",
    "Enchantment",
    "Affinity for historic permanents (This spell costs {1} less to cast for each artifact, legendary, and/or Saga permanent you control.)",
    "When this enchantment enters, exile target nonland permanent an opponent controls until this enchantment leaves the battlefield."
  ]

def barbaraWright : CardDef :=
  fromOracle [
    "Barbara Wright",
    "{1}{W}",
    "Legendary Creature — Human Advisor",
    "1/3",
    "History Teacher — Sagas you control have read ahead. (As a Saga enters, choose a chapter and start with that many lore counters. Skipped chapters don't trigger.)",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def becomeThePilot : CardDef :=
  fromOracle [
    "Become the Pilot",
    "{3}{U}{U}",
    "Enchantment — Aura",
    "Enchant noncommander creature",
    "You control enchanted creature.",
    "Enchanted creature gets +2/+2 and can't be blocked unless it's attacking its owner or a permanent its owner controls."
  ]

def besiegedVikingVillage : CardDef :=
  fromOracle [
    "Besieged Viking Village",
    "Plane — Earth",
    "All creatures have \"Boast — {1}: Put a +1/+1 counter on this creature.\" (Activate only if that creature attacked this turn and only once each turn.)",
    "Whenever chaos ensues, put an indestructible counter on target creature you control that attacked this turn."
  ]

def bessieTheDoctorsRoadster : CardDef :=
  fromOracle [
    "Bessie, the Doctor's Roadster",
    "{2}",
    "Legendary Artifact — Vehicle",
    "3/4",
    "Haste",
    "Whenever Bessie attacks, another target legendary creature can't be blocked this turn.",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def biggerOnTheInside : CardDef :=
  fromOracle [
    "Bigger on the Inside",
    "{3}{R}{G}",
    "Enchantment — Aura",
    "Enchant artifact or land",
    "Enchanted permanent has \"{T}: Target player adds two mana of any one color. The next spell they cast this turn has cascade.\" (When they cast their next spell, they exile cards from the top of their library until they exile a nonland card that costs less. They may cast it without paying its mana cost. They put the exiled cards on the bottom in a random order.)"
  ]

def billPotts : CardDef :=
  fromOracle [
    "Bill Potts",
    "{3}{R}",
    "Legendary Creature — Human",
    "2/4",
    "Whenever you cast an instant or sorcery spell that targets only Bill Potts or activate an ability that targets only Bill Potts, copy that spell or ability. You may choose new targets for the copy. This ability triggers only once each turn.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def blink : CardDef :=
  fromOracle [
    "Blink",
    "{2}{U}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I, III — Choose target creature. Its owner shuffles it into their library, then investigates. (They create a Clue token.)",
    "II, IV — Create a 2/2 black Alien Angel artifact creature token with first strike, vigilance, and \"Whenever an opponent casts a creature spell, this token isn't a creature until end of turn.\""
  ]

def bowieBaseOne : CardDef :=
  fromOracle [
    "Bowie Base One",
    "Plane — Mars",
    "At the beginning of your end step, goad target creature controlled by the player to your left. (Until your next turn, that creature attacks each combat if able and attacks a player other than you if able.)",
    "Whenever chaos ensues, target creature gains islandwalk until end of turn. (It can't be blocked as long as defending player controls an Island.)"
  ]

def caughtInAParallelUniverse : CardDef :=
  fromOracle [
    "Caught in a Parallel Universe",
    "Phenomenon",
    "When you encounter Caught in a Parallel Universe, each player chooses a creature controlled by the player to their left. Each player creates a token that's a copy of the creature they chose, except it has menace. (Then planeswalk away from this phenomenon.)"
  ]

def cityOfDeath : CardDef :=
  fromOracle [
    "City of Death",
    "{2}{G}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after VI.)",
    "I — Create a Treasure token.",
    "II, III, IV, V, VI — Create a token that's a copy of target non-Saga token you control."
  ]

def cityOfTheDaleks : CardDef :=
  fromOracle [
    "City of the Daleks",
    "Plane — Skaro",
    "Whenever you attack, target opponent loses X life, where X is the number of artifacts you control.",
    "Whenever chaos ensues, for each opponent, you create a 3/3 black Dalek artifact creature token with menace that attacks that opponent this turn if able. Those tokens gain haste. Sacrifice them at the beginning of the next end step."
  ]

def claraOswald : CardDef :=
  fromOracle [
    "Clara Oswald",
    "{6}",
    "Legendary Creature — Human Advisor",
    "2/6",
    "Impossible Girl — If Clara Oswald is your commander, choose a color before the game begins. Clara Oswald is the chosen color.",
    "If a triggered ability of a Doctor you control triggers, that ability triggers an additional time.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def clockspinning : CardDef :=
  fromOracle [
    "Clockspinning",
    "{U}",
    "Instant",
    "Buyback {3} (You may pay an additional {3} as you cast this spell. If you do, put this card into your hand as it resolves.)",
    "Choose a counter on target permanent or suspended card. Remove that counter from that permanent or card or put another of those counters on it."
  ]

def clockworkDroid : CardDef :=
  fromOracle [
    "Clockwork Droid",
    "{2}",
    "Artifact Creature — Robot",
    "3/1",
    "You may exert this creature as it attacks. When you do, it can't be blocked this turn and you scry 1. (An exerted creature won't untap during your next untap step. To scry 1, look at the top card of your library. You may put that card on the bottom.)"
  ]

def coalHillSchool : CardDef :=
  fromOracle [
    "Coal Hill School",
    "Plane — Earth",
    "Whenever a player casts a historic spell, that player draws a card. (Artifacts, legendaries, and Sagas are historic.)",
    "Whenever chaos ensues, return target historic card from your graveyard to your hand."
  ]

def confessionDial : CardDef :=
  fromOracle [
    "Confession Dial",
    "{3}",
    "Artifact",
    "When this artifact enters, surveil 3.",
    "{T}: Target legendary creature card in your graveyard gains escape until end of turn. The escape cost is equal to its mana cost plus exile three other cards from your graveyard. (You may cast it from your graveyard for its escape cost this turn.)"
  ]

def cowardKiller : CardDef :=
  fromOracle [
    "Coward",
    "{1}{R}",
    "Sorcery",
    "Target creature can't block this turn and becomes a Coward in addition to its other types until end of turn.",
    "Time travel.",
    "//SPLIT//",
    "Killer",
    "{2}{R}{R}",
    "Sorcery",
    "Killer deals 3 damage to target creature and each other creature that shares a creature type with it."
  ]

def crackInTime : CardDef :=
  fromOracle [
    "Crack in Time",
    "{3}{W}",
    "Enchantment",
    "Vanishing 3 (This enchantment enters with three time counters on it. At the beginning of your upkeep, remove a time counter from it. When the last is removed, sacrifice it.)",
    "When this enchantment enters and at the beginning of your first main phase, exile target creature an opponent controls until this enchantment leaves the battlefield."
  ]

def crisisOfConscience : CardDef :=
  fromOracle [
    "Crisis of Conscience",
    "{4}{W}{W}",
    "Sorcery",
    "Choose one —",
    "• Destroy all tokens.",
    "• Destroy all nonland, nontoken permanents."
  ]

def cultOfSkaro : CardDef :=
  fromOracle [
    "Cult of Skaro",
    "{1}{U}{B}{R}",
    "Legendary Artifact Creature — Dalek",
    "4/4",
    "Whenever Cult of Skaro attacks, choose one at random —",
    "• Thay — Put a +1/+1 counter on each artifact creature you control.",
    "• Caan — Draw two cards.",
    "• Sec — Create a 3/3 black Dalek artifact creature token with menace.",
    "• Jast — Each opponent loses 4 life."
  ]

def cyberConversion : CardDef :=
  fromOracle [
    "Cyber Conversion",
    "{U}{U}",
    "Instant",
    "Turn target creature face down. It's a 2/2 Cyberman artifact creature."
  ]

def cybermanPatrol : CardDef :=
  fromOracle [
    "Cyberman Patrol",
    "{2}",
    "Artifact Creature — Cyberman",
    "2/2",
    "Artifact creatures you control have afflict 3. (Whenever a creature with afflict 3 becomes blocked, defending player loses 3 life.)"
  ]

def cybermat : CardDef :=
  fromOracle [
    "Cybermat",
    "{2}",
    "Artifact Creature — Robot",
    "2/1",
    "Skulk (This creature can't be blocked by creatures with greater power.)",
    "Whenever this creature attacks and isn't blocked, it gets +X/+0 until end of turn, where X is the number of attacking artifact creatures."
  ]

def cybermenSquadron : CardDef :=
  fromOracle [
    "Cybermen Squadron",
    "{7}",
    "Artifact Creature — Cyberman",
    "5/5",
    "Nonlegendary artifact creatures you control have myriad. (Whenever a creature with myriad attacks, for each opponent other than defending player, you may create a token copy that's tapped and attacking that player or a planeswalker they control. Exile the tokens at end of combat.)"
  ]

def cybership : CardDef :=
  fromOracle [
    "Cybership",
    "{6}",
    "Artifact — Vehicle",
    "8/8",
    "Flying",
    "Whenever this Vehicle deals combat damage to a player, put the top two cards of that player's library onto the battlefield face down under your control. They're 2/2 Cyberman artifact creatures.",
    "Crew 4"
  ]

def dalekDrone : CardDef :=
  fromOracle [
    "Dalek Drone",
    "{3}{B}{B}",
    "Artifact Creature — Dalek",
    "3/3",
    "Flying, menace",
    "Exterminate! — When this creature enters, destroy target creature an opponent controls. That player loses 3 life."
  ]

def dalekIntensiveCare : CardDef :=
  fromOracle [
    "Dalek Intensive Care",
    "Plane — The Dalek Asylum",
    "When you planeswalk to Dalek Intensive Care and at the beginning of your upkeep, exile a non-Dalek creature you control. If you do, create a 3/3 black Dalek artifact creature token with menace. It gains haste until end of turn.",
    "Whenever chaos ensues, target Dalek you control deals damage equal to its power to target creature you don't control."
  ]

def dalekSquadron : CardDef :=
  fromOracle [
    "Dalek Squadron",
    "{2}{B}",
    "Artifact Creature — Dalek",
    "3/3",
    "Menace",
    "Myriad (Whenever this creature attacks, for each opponent other than defending player, you may create a token copy that's tapped and attacking that player or a planeswalker they control. Exile the tokens at end of combat.)"
  ]

def danLewis : CardDef :=
  fromOracle [
    "Dan Lewis",
    "{1}{R}",
    "Legendary Creature — Human",
    "2/2",
    "Noncreature, non-Equipment artifacts you control are Equipment in addition to their other types and have \"Equipped creature gets +1/+0\" and equip {1}.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def dannyPink : CardDef :=
  fromOracle [
    "Danny Pink",
    "{3}{U}",
    "Legendary Creature — Human Soldier Advisor",
    "4/3",
    "Mentor (Whenever this creature attacks, put a +1/+1 counter on target attacking creature with lesser power.)",
    "Creatures you control have \"Whenever one or more counters are put on this creature for the first time each turn, draw a card.\""
  ]

def davrosDalekCreator : CardDef :=
  fromOracle [
    "Davros, Dalek Creator",
    "{1}{U}{B}{R}",
    "Legendary Artifact Creature — Alien Scientist",
    "3/4",
    "Menace",
    "At the beginning of your end step, create a 3/3 black Dalek artifact creature token with menace if an opponent lost 3 or more life this turn. Then each opponent who lost 3 or more life this turn faces a villainous choice — You draw a card, or that player discards a card."
  ]

def dayOfDestiny : CardDef :=
  fromOracle [
    "Day of Destiny",
    "{3}{W}",
    "Legendary Enchantment",
    "Legendary creatures you control get +2/+2."
  ]

def dayOfTheMoon : CardDef :=
  fromOracle [
    "Day of the Moon",
    "{2}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II, III — Choose a creature card name, then goad all creatures with a name chosen for this enchantment. (Until your next turn, they attack each combat if able and attack a player other than you if able.)"
  ]

def deathInHeaven : CardDef :=
  fromOracle [
    "Death in Heaven",
    "{3}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II — Target player mills two cards, then exiles their graveyard.",
    "III — Put all creature cards exiled with this enchantment onto the battlefield face down under your control. They're 2/2 Cyberman artifact creatures."
  ]

def decayingTimeLoop : CardDef :=
  fromOracle [
    "Decaying Time Loop",
    "{3}{R}",
    "Instant",
    "Discard all the cards in your hand, then draw that many cards.",
    "Retrace (You may cast this card from your graveyard by discarding a land card in addition to paying its other costs.)"
  ]

def delete : CardDef :=
  fromOracle [
    "Delete",
    "{X}{R}{R}",
    "Sorcery",
    "Delete deals X damage to each nonartifact creature and each player."
  ]

def dinosaursOnASpaceship : CardDef :=
  fromOracle [
    "Dinosaurs on a Spaceship",
    "{4}{R}{W}",
    "Creature — Dinosaur",
    "7/7",
    "Vigilance, trample",
    "Other Dinosaurs you control get +1/+1 and have vigilance and trample.",
    "Suspend 4—{3}{R}{W}",
    "Whenever a time counter is removed from this card while it's exiled, create a 2/2 red and white Dinosaur creature token with flying and haste."
  ]

def displacedDinosaurs : CardDef :=
  fromOracle [
    "Displaced Dinosaurs",
    "{5}{G}{G}",
    "Creature — Dinosaur",
    "7/7",
    "As a historic permanent you control enters, it becomes a 7/7 Dinosaur creature in addition to its other types. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def dontBlink : CardDef :=
  fromOracle [
    "Don't Blink",
    "{1}{U}",
    "Instant",
    "Until end of turn, if one or more creatures would enter from exile or after being cast from exile, their owners shuffle them into their libraries instead.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def donnaNoble : CardDef :=
  fromOracle [
    "Donna Noble",
    "{3}{R}",
    "Legendary Creature — Human",
    "2/4",
    "Soulbond (You may pair this creature with another unpaired creature when either enters. They remain paired for as long as you control both of them.)",
    "Whenever Donna Noble or a creature it's paired with is dealt damage, Donna Noble deals that much damage to target opponent.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def doomsdayConfluence : CardDef :=
  fromOracle [
    "Doomsday Confluence",
    "{X}{X}{B}",
    "Sorcery",
    "Choose X. You may choose the same mode more than once.",
    "• Each player sacrifices a nonartifact creature of their choice.",
    "• Create a 3/3 black Dalek artifact creature token with menace.",
    "• Each opponent discards a card."
  ]

def dugganPrivateDetective : CardDef :=
  fromOracle [
    "Duggan, Private Detective",
    "{2}{G}{U}",
    "Legendary Creature — Human Detective",
    "*/*",
    "Duggan's power and toughness are each equal to the number of cards in your hand.",
    "Whenever Duggan enters or attacks, investigate.",
    "The Most Important Punch in History — {1}{G}, {T}: Duggan deals damage equal to twice its power to another target creature. Activate only once."
  ]

def ecstaticBeauty : CardDef :=
  fromOracle [
    "Ecstatic Beauty",
    "{2}{R}",
    "Sorcery",
    "Exile the top three cards of your library. You may play those cards until end of turn. Put four time counters on each of those cards that has suspend.",
    "Suspend 4—{R}"
  ]

def ensnaredByTheMara : CardDef :=
  fromOracle [
    "Ensnared by the Mara",
    "{2}{R}{R}",
    "Sorcery",
    "Each opponent faces a villainous choice — They exile cards from the top of their library until they exile a nonland card, then you may cast that card without paying its mana cost, or that player exiles the top four cards of their library and Ensnared by the Mara deals damage equal to the total mana value of those exiled cards to that player."
  ]

def everybodyLives : CardDef :=
  fromOracle [
    "Everybody Lives!",
    "{1}{W}",
    "Instant",
    "All creatures gain hexproof and indestructible until end of turn. Players gain hexproof until end of turn. Players can't lose life this turn and players can't lose the game or win the game this turn."
  ]

def everythingComesToDust : CardDef :=
  fromOracle [
    "Everything Comes to Dust",
    "{7}{W}{W}{W}",
    "Sorcery",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Exile all creatures except those that share a creature type with a creature that convoked this spell, all artifacts, and all enchantments."
  ]

def exterminate : CardDef :=
  fromOracle [
    "Exterminate!",
    "{2}{B}",
    "Sorcery",
    "Replicate—Tap an untapped Dalek you control. (When you cast this spell, copy it for each time you paid its replicate cost. You may choose new targets for the copies.)",
    "Destroy target creature. Its controller loses 3 life."
  ]

def fiveHundredYearDiary : CardDef :=
  fromOracle [
    "Five Hundred Year Diary",
    "{3}{U}",
    "Legendary Artifact — Book Clue",
    "Five Hundred Year Diary enters tapped.",
    "{T}: Add {U} for each Clue you control.",
    "{2}, Sacrifice Five Hundred Year Diary: Draw a card."
  ]

def fixedPointInTime : CardDef :=
  fromOracle [
    "Fixed Point in Time",
    "Phenomenon",
    "When you encounter Fixed Point in Time, until your next turn, if a player would planeswalk as a result of rolling the planar die, chaos ensues instead. (Then planeswalk away from this phenomenon.)"
  ]

def flamingTyrannosaurus : CardDef :=
  fromOracle [
    "Flaming Tyrannosaurus",
    "{5}{R}{R}",
    "Creature — Dinosaur",
    "5/5",
    "Menace",
    "Paradox — Whenever you cast a spell from anywhere other than your hand, this creature deals 3 damage to any target. Then put a +1/+1 counter on this creature.",
    "When this creature dies, it deals damage equal to its power to each opponent."
  ]

def flatline : CardDef :=
  fromOracle [
    "Flatline",
    "{2}{U}",
    "Instant",
    "Creatures your opponents control have base power and toughness 0/1 until end of turn."
  ]

def fourKnocks : CardDef :=
  fromOracle [
    "Four Knocks",
    "{2}{W}",
    "Enchantment",
    "Vanishing 4 (This enchantment enters with four time counters on it. At the beginning of your upkeep, remove a time counter from it. When the last is removed, sacrifice it.)",
    "At the beginning of your first main phase, draw a card."
  ]

def frostFairLureFish : CardDef :=
  fromOracle [
    "Frost Fair Lure Fish",
    "{5}{U}{R}",
    "Creature — Fish",
    "7/7",
    "When this creature enters, create two 1/1 blue Fish creature tokens and create two tapped Treasure tokens.",
    "Fish you control have haste and can't be blocked by Humans.",
    "Foretell {3}{U}{R}"
  ]

def fugitiveOfTheJudoon : CardDef :=
  fromOracle [
    "Fugitive of the Judoon",
    "{4}{G}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Create a 1/1 white Human creature token with ward {2} and a 4/4 white Alien Rhino creature token.",
    "II — Investigate.",
    "III — You may exile a Human you control and an artifact you control. If you do, search your library for a Doctor card, put it onto the battlefield, then shuffle."
  ]

def gallifreyCouncilChamber : CardDef :=
  fromOracle [
    "Gallifrey Council Chamber",
    "Legendary Land",
    "When Gallifrey Council Chamber enters, surveil 1. (Look at the top card of your library. You may put that card into your graveyard.)",
    "{T}: Add {C}.",
    "{T}: Add one mana of any color. Spend this mana only to cast a Time Lord or Alien spell or activate an ability of a Time Lord or Alien."
  ]

def gallifreyFallsNoMore : CardDef :=
  fromOracle [
    "Gallifrey Falls",
    "{4}{R}{R}",
    "Instant",
    "Gallifrey Falls deals 4 damage to each creature. If a creature dealt damage this way would die this turn, exile it instead.",
    "Fuse (You may cast one or both halves of this card from your hand.)",
    "//SPLIT//",
    "No More",
    "{2}{W}",
    "Instant",
    "Any number of target creatures you control phase out.",
    "Fuse (You may cast one or both halves of this card from your hand.)"
  ]

def gallifreyStands : CardDef :=
  fromOracle [
    "Gallifrey Stands",
    "{4}{W}{U}",
    "Legendary Enchantment",
    "When Gallifrey Stands enters, return all Doctor cards from your graveyard to your hand.",
    "At the beginning of your upkeep, you may put a Doctor creature card from your hand onto the battlefield. Then if you control thirteen or more Doctors, you win the game."
  ]

def gardensOfTranquilRepose : CardDef :=
  fromOracle [
    "Gardens of Tranquil Repose",
    "Plane — Necros",
    "Suspended Animation — Whenever a creature dies, exile it. Its controller scries 1.",
    "Whenever chaos ensues, create X 3/3 black Dalek artifact creature tokens with menace, where X is one plus the number of cards exiled with Gardens of Tranquil Repose."
  ]

def genesisOfTheDaleks : CardDef :=
  fromOracle [
    "Genesis of the Daleks",
    "{4}{B}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I, II, III — Create a 3/3 black Dalek artifact creature token with menace for each lore counter on Genesis of the Daleks.",
    "IV — Target opponent faces a villainous choice — Destroy all Dalek creatures and each of your opponents loses life equal to the total power of Daleks that died this turn, or destroy all non-Dalek creatures."
  ]

def grahamOBrien : CardDef :=
  fromOracle [
    "Graham O'Brien",
    "{1}{G}",
    "Legendary Creature — Human Pilot",
    "2/2",
    "Paradox — Whenever you cast a spell from anywhere other than your hand, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def greatIntelligencesPlan : CardDef :=
  fromOracle [
    "Great Intelligence's Plan",
    "{4}{U}{B}",
    "Sorcery",
    "Draw three cards. Then target opponent faces a villainous choice — They discard three cards, or you may cast a spell from your hand without paying its mana cost."
  ]

def heavenSent : CardDef :=
  fromOracle [
    "Heaven Sent",
    "{U}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II — Investigate.",
    "III — This Saga deals 1 damage to each opponent. Then if an opponent has 0 or less life, draw seven cards. Otherwise, exile this Saga and you may cast it this turn."
  ]

def heroesPodium : CardDef :=
  fromOracle [
    "Heroes' Podium",
    "{5}",
    "Legendary Artifact",
    "Each legendary creature you control gets +1/+1 for each other legendary creature you control.",
    "{X}, {T}: Look at the top X cards of your library. You may reveal a legendary creature card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def hotelOfFears : CardDef :=
  fromOracle [
    "Hotel of Fears",
    "Plane — Spacecraft",
    "At the beginning of your upkeep, exile the top card of your library. You lose life equal to its mana value. You may play that card this turn.",
    "Praise Him — Whenever chaos ensues, choose a color. Put X +1/+1 counters on target creature you control, where X is your devotion to that color. Then sacrifice another creature. (Your devotion to a color is the number of mana symbols of that color in the mana costs of permanents you control.)"
  ]

def humanTimeLordMetaCrisis : CardDef :=
  fromOracle [
    "Human–Time Lord Meta-Crisis",
    "Phenomenon",
    "When you encounter Human–Time Lord Meta-Crisis, each player chooses one or two creatures they control. Each player creates a token that's a copy of the first creature they chose, except it isn't legendary. Then each player who chose a second creature puts a number of +1/+1 counters on the token they created equal to the power of the second creature they chose. (Then planeswalk away from this phenomenon.)"
  ]

def huntedByTheFamily : CardDef :=
  fromOracle [
    "Hunted by The Family",
    "{5}{U}{U}",
    "Sorcery",
    "Choose up to four target creatures you don't control. For each of them, that creature's controller faces a villainous choice — That creature becomes a 1/1 white Human creature and loses all abilities, or you create a token that's a copy of it."
  ]

def ianChesterton : CardDef :=
  fromOracle [
    "Ian Chesterton",
    "{2}{W}",
    "Legendary Creature — Human Scientist",
    "2/3",
    "Science Teacher — Each Saga spell you cast has replicate. The replicate cost is equal to its mana cost. (When you cast that Saga, copy it for each time you paid its replicate cost. Copies of Saga spells become tokens.)",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def idrisSoulOfTheTardis : CardDef :=
  fromOracle [
    "Idris, Soul of the TARDIS",
    "{1}{U}{R}",
    "Legendary Creature — Human Incarnation",
    "3/3",
    "Vanishing 3",
    "Imprint — When Idris enters, exile another artifact you control until Idris leaves the battlefield.",
    "Idris has all activated and triggered abilities of the exiled card and gets +X/+X, where X is the exiled card's mana value."
  ]

def impendingFlux : CardDef :=
  fromOracle [
    "Impending Flux",
    "{2}{R}",
    "Sorcery",
    "Paradox — Impending Flux deals X damage to each opponent and each creature they control, where X is 1 plus the number of spells you've cast from anywhere other than your hand this turn.",
    "Foretell {1}{R}{R} (During your turn, you may pay {2} and exile this card from your hand face down. Cast it on a later turn for its foretell cost.)"
  ]

def inspiringRefrain : CardDef :=
  fromOracle [
    "Inspiring Refrain",
    "{4}{U}{U}",
    "Sorcery",
    "Draw two cards. Exile Inspiring Refrain with three time counters on it.",
    "Suspend 3—{2}{U} (Rather than cast this card from your hand, you may pay {2}{U} and exile it with three time counters on it. At the beginning of your upkeep, remove a time counter. When the last is removed, you may cast it without paying its mana cost.)"
  ]

def iraxxaEmpressOfMars : CardDef :=
  fromOracle [
    "Iraxxa, Empress of Mars",
    "{2}{R}{R}",
    "Legendary Creature — Alien Warrior",
    "5/4",
    "Trample",
    "Battle cry (Whenever this creature attacks, each other attacking creature gets +1/+0 until end of turn.)",
    "Paradox — Whenever you cast a spell from anywhere other than your hand, create a 2/2 red Alien Warrior creature token."
  ]

def jamieMcCrimmon : CardDef :=
  fromOracle [
    "Jamie McCrimmon",
    "{2}{G}",
    "Legendary Creature — Human Warrior",
    "2/2",
    "Trample",
    "Whenever you cast a historic spell, Jamie McCrimmon gets +X/+X until end of turn, where X is that spell's mana value. (Artifacts, legendaries, and Sagas are historic.)",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def jennyFlint : CardDef :=
  fromOracle [
    "Jenny Flint",
    "{1}{U}{R}",
    "Legendary Creature — Human Detective",
    "2/2",
    "Partner with Madame Vastra",
    "First strike",
    "Training (Whenever this creature attacks with another creature with greater power, put a +1/+1 counter on this creature.)",
    "Whenever you sacrifice a Clue or Food, put a +1/+1 counter on another target creature you control."
  ]

def jennyGeneratedAnomaly : CardDef :=
  fromOracle [
    "Jenny, Generated Anomaly",
    "{2}{R}{W}",
    "Legendary Creature — Time Lord Soldier",
    "2/3",
    "Double strike",
    "Whenever Jenny deals combat damage to a player, it explores. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on this creature, then put the card back or put it into your graveyard.)"
  ]

def joGrant : CardDef :=
  fromOracle [
    "Jo Grant",
    "{2}{W}",
    "Legendary Creature — Human Soldier",
    "3/2",
    "Each historic card in your hand has cycling {2}{W}. ({2}{W}, Discard that card: Draw a card.)",
    "Whenever you cycle a card, put a +1/+1 counter on Jo Grant.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def judoonEnforcers : CardDef :=
  fromOracle [
    "Judoon Enforcers",
    "{5}{R}{W}",
    "Creature — Alien Rhino Soldier",
    "8/8",
    "Trample",
    "No more than one creature can attack you each combat.",
    "Suspend 6—{1}{R}{W} (Rather than cast this card from your hand, you may pay {1}{R}{W} and exile it with six time counters on it. At the beginning of your upkeep, remove a time counter. When the last is removed, you may cast it without paying its mana cost. It has haste.)"
  ]

def k9MarkI : CardDef :=
  fromOracle [
    "K-9, Mark I",
    "{U}",
    "Legendary Artifact Creature — Robot Dog",
    "1/1",
    "Negative — As long as K-9 is untapped, other legendary creatures you control have ward {1}.",
    "Affirmative — {1}{U}, {T}: Target legendary creature can't be blocked this turn.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def karvanistaLoyalLupari : CardDef :=
  fromOracle [
    "Karvanista, Loyal Lupari",
    "{4}{G}",
    "Legendary Creature — Alien Dog Soldier",
    "5/5",
    "Vigilance, trample, haste",
    "Whenever Karvanista attacks, put a +1/+1 counter on each Human you control.",
    "//ADV//",
    "Lupari Shield",
    "{1}{G}",
    "Sorcery — Adventure",
    "Humans you control gain indestructible until your next turn. (Then exile this card. You may cast the creature later from exile.)"
  ]

def kateStewart : CardDef :=
  fromOracle [
    "Kate Stewart",
    "{1}{U}{R}{W}",
    "Legendary Creature — Human Scientist",
    "3/3",
    "Whenever you put one or more time counters on a permanent you control, create a 1/1 white Soldier creature token.",
    "Whenever Kate Stewart attacks, you may pay {8}. If you do, attacking creatures get +X/+X until end of turn, where X is the number of time counters among permanents you control."
  ]

def kerblamWarehouse : CardDef :=
  fromOracle [
    "Kerblam! Warehouse",
    "Plane — Kandoka",
    "Whenever one or more creatures you control deal combat damage to a player, create a Treasure token.",
    "Whenever chaos ensues, until your next turn, noncreature artifacts you control gain \"{T}, Sacrifice this artifact: Flip a coin. If you win the flip, this artifact deals 3 damage to any target.\""
  ]

def lakeSilencio : CardDef :=
  fromOracle [
    "Lake Silencio",
    "Plane — Earth",
    "Still Point in Time — All spells have split second. (As long as a spell with split second is on the stack, players can't cast spells or activate abilities that aren't mana abilities.)",
    "Whenever chaos ensues, Lake Silencio deals 6 damage to target creature an opponent controls. If a creature dealt damage this way would die this turn, exile it instead."
  ]

def laserScrewdriver : CardDef :=
  fromOracle [
    "Laser Screwdriver",
    "{3}",
    "Artifact",
    "{T}: Add one mana of any color.",
    "{1}, {T}: Tap target artifact.",
    "{2}, {T}: Surveil 1. (Look at the top card of your library. You may put that card into your graveyard.)",
    "{3}, {T}: Goad target creature. (Until your next turn, it attacks each combat if able and attacks a player other than you if able.)"
  ]

def lastNightTogether : CardDef :=
  fromOracle [
    "Last Night Together",
    "{3}{R}{G}",
    "Sorcery",
    "Choose two target creatures. Untap them. Put two +1/+1 counters on each of them. They gain vigilance, indestructible, and haste until end of turn. After this main phase, there is an additional combat phase. Only the chosen creatures can attack during that combat phase."
  ]

def leelaSevateemWarrior : CardDef :=
  fromOracle [
    "Leela, Sevateem Warrior",
    "{3}{G}",
    "Legendary Creature — Human Warrior",
    "3/3",
    "Whenever an opponent draws a card except the first one they draw in each of their draw steps, put a +1/+1 counter on Leela.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def lunarHatchling : CardDef :=
  fromOracle [
    "Lunar Hatchling",
    "{4}{G}{U}",
    "Creature — Alien Beast",
    "6/6",
    "Flying, trample",
    "Basic landcycling {2} ({2}, Discard this card: Search your library for a basic land card, reveal it, put it into your hand, then shuffle.)",
    "Escape—{4}{G}{U}, Exile a land you control, Exile five other cards from your graveyard. (You may cast this card from your graveyard for its escape cost.)"
  ]

def madameVastra : CardDef :=
  fromOracle [
    "Madame Vastra",
    "{2}{G}{U}",
    "Legendary Creature — Lizard Detective",
    "3/3",
    "Partner with Jenny Flint (When this creature enters, target player may put Jenny Flint into their hand from their library, then shuffle.)",
    "Madame Vastra must be blocked if able.",
    "Whenever a creature dealt damage by Madame Vastra this turn dies, create a Clue token and a Food token."
  ]

def marthaJones : CardDef :=
  fromOracle [
    "Martha Jones",
    "{2}{U}",
    "Legendary Creature — Human Cleric",
    "3/2",
    "Woman Who Walked the Earth — When Martha Jones enters, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Whenever you sacrifice a Clue, Martha Jones and up to one other target creature can't be blocked this turn.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def meTheImmortal : CardDef :=
  fromOracle [
    "Me, the Immortal",
    "{2}{G}{U}{R}",
    "Legendary Creature — Human Rogue",
    "3/3",
    "At the beginning of combat on your turn, put your choice of a +1/+1, first strike, vigilance, or menace counter on Me.",
    "Counters remain on Me as it moves to any zone other than a player's hand or library.",
    "You may cast this card from your graveyard by discarding two cards in addition to paying its other costs."
  ]

def memoryWorm : CardDef :=
  fromOracle [
    "Memory Worm",
    "{1}{R}",
    "Creature — Alien Worm",
    "1/1",
    "Paradox — Whenever you cast a spell from anywhere other than your hand, this creature deals 2 damage to target player. That player discards a card, then draws a card. Put a +1/+1 counter on this creature."
  ]

def midnightCrusaderShuttle : CardDef :=
  fromOracle [
    "Midnight Crusader Shuttle",
    "{4}",
    "Artifact — Vehicle",
    "3/4",
    "Midnight Entity — Whenever this Vehicle attacks, defending player faces a villainous choice — That player sacrifices a creature of their choice, or you gain control of a creature of your choice that player controls until end of turn. If you gain control of a creature this way, tap it, and it's attacking that player.",
    "Crew 2"
  ]

def missy : CardDef :=
  fromOracle [
    "Missy",
    "{3}{U}{B}{R}",
    "Legendary Creature — Time Lord Rogue",
    "4/5",
    "Whenever another nonartifact creature dies, return it to the battlefield under your control face down and tapped. It's a 2/2 Cyberman artifact creature.",
    "At the beginning of your end step, each opponent faces a villainous choice — Each artifact creature you control deals 1 damage to that opponent, or you draw a card and chaos ensues."
  ]

def mondassianColonyShip : CardDef :=
  fromOracle [
    "Mondassian Colony Ship",
    "Plane — Spacecraft",
    "Whenever a creature attacks, it gets +1/+1 until end of turn for each other creature its controller controls that shares a creature type with it.",
    "Whenever chaos ensues, turn target creature face down. It becomes a 2/2 Cyberman artifact creature."
  ]

def nanogeneConversion : CardDef :=
  fromOracle [
    "Nanogene Conversion",
    "{3}{U}",
    "Sorcery",
    "Choose target creature you control. Each other creature becomes a copy of that creature until end of turn, except it isn't legendary."
  ]

def nardoleResourcefulCyborg : CardDef :=
  fromOracle [
    "Nardole, Resourceful Cyborg",
    "{1}{U}",
    "Legendary Artifact Creature — Scientist",
    "1/2",
    "{T}: Add {U} for each counter on Nardole. Spend this mana only to cast noncreature spells.",
    "Undying (When this creature dies, if it had no +1/+1 counters on it, return it to the battlefield under its owner's control with a +1/+1 counter on it.)",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def newNewYork : CardDef :=
  fromOracle [
    "New New York",
    "Plane — New Earth",
    "At the beginning of combat on your turn, until end of turn, noncreature artifacts you control become 3/3 Vehicles in addition to their other types and gain flying, haste, and crew 1.",
    "Whenever chaos ensues, create a Treasure token and a 2/2 white Alien creature token."
  ]

def northPoleResearchBase : CardDef :=
  fromOracle [
    "North Pole Research Base",
    "Plane — Earth",
    "At the beginning of your upkeep, target opponent draws a card and creates a Treasure token.",
    "Whenever chaos ensues, create a 2/2 white Alien creature token. When you do, tap target nontoken creature an opponent controls. Put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def nyssaOfTraken : CardDef :=
  fromOracle [
    "Nyssa of Traken",
    "{3}{U}",
    "Legendary Creature — Human Scientist",
    "3/4",
    "You have no maximum hand size.",
    "Sonic Booster — Whenever Nyssa of Traken attacks, sacrifice any number of artifacts. When you sacrifice one or more artifacts this way, tap up to that many target creatures and draw that many cards.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def ominousCemetery : CardDef :=
  fromOracle [
    "Ominous Cemetery",
    "Land",
    "{T}: Add {C}.",
    "{5}, {T}, Exile this land: Target creature's owner shuffles it into their library."
  ]

def oodSphere : CardDef :=
  fromOracle [
    "Ood Sphere",
    "Plane — Horsehead Nebula",
    "Song of the Ood — Noncreature spells have convoke. (A player's creatures can help cast those spells. Each creature they tap while casting a noncreature spell pays for {1} or one mana of that creature's color.)",
    "Red-Eye — Whenever chaos ensues, for each opponent, goad up to one target creature that opponent controls. Until your next turn, those creatures can't become tapped unless they're being declared as attackers."
  ]

def osgoodOperationDouble : CardDef :=
  fromOracle [
    "Osgood, Operation Double",
    "{2}{U}{U}",
    "Legendary Creature — Human Alien Shapeshifter",
    "2/2",
    "When you cast this spell, create a token that's a copy of it, except it isn't legendary.",
    "{T}: Add {C}. Spend this mana only to cast an artifact spell or activate an ability of an artifact.",
    "Paradox — Whenever you cast a spell from anywhere other than your hand, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def outOfTime : CardDef :=
  fromOracle [
    "Out of Time",
    "{1}{W}{W}",
    "Enchantment",
    "When this enchantment enters, untap all creatures, then those creatures phase out until this enchantment leaves the battlefield. Put a time counter on this enchantment for each creature that phased out this way.",
    "Vanishing (At the beginning of your upkeep, remove a time counter from this enchantment. When the last is removed, sacrifice it.)"
  ]

def periBrown : CardDef :=
  fromOracle [
    "Peri Brown",
    "{3}{W}",
    "Legendary Creature — Human",
    "2/3",
    "The first historic spell you cast each turn has convoke. (Your creatures can help cast it. Each creature you tap while casting it pays for {1} or one mana of that creature's color.)",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def pompeii : CardDef :=
  fromOracle [
    "Pompeii",
    "Plane — Earth",
    "When you planeswalk to Pompeii and at the beginning of your upkeep, put an eruption counter on it.",
    "Whenever you roll a blank on the planar die, scry 2. Then put an eruption counter on Pompeii.",
    "When chaos ensues, Pompeii deals damage to each creature and each player equal to the number of eruption counters on Pompeii. Each player sacrifices a land of their choice. Then planeswalk."
  ]

def primeMinistersCabinetRoom : CardDef :=
  fromOracle [
    "Prime Minister's Cabinet Room",
    "Plane — Earth",
    "At the beginning of combat on your turn, up to one target creature you control becomes a copy of target creature an opponent controls.",
    "Will of the council — Whenever chaos ensues, starting with you, each player votes for a creature you don't control. Exile each creature with the most votes or tied for most votes."
  ]

def psychicPaper : CardDef :=
  fromOracle [
    "Psychic Paper",
    "{2}",
    "Artifact — Equipment",
    "As this Equipment becomes attached to a creature, choose a creature card name and a creature type.",
    "Equipped creature has ward {1}, it can't be blocked, and its name and creature type are the last chosen name and creature type.",
    "Equip {2}"
  ]

def rassilonTheWarPresident : CardDef :=
  fromOracle [
    "Rassilon, the War President",
    "{3}{U}{B}",
    "Legendary Creature — Time Lord Noble",
    "3/4",
    "At the beginning of your upkeep, you lose 2 life and exile the top card of your library. You may play that card for as long as it remains exiled.",
    "Each noncreature spell you cast from exile has conspire. (As you cast that spell, you may tap two untapped creatures you control that share a color with it. When you do, copy it and you may choose new targets for the copy.)"
  ]

def regenerationsRestored : CardDef :=
  fromOracle [
    "Regenerations Restored",
    "{W}{U}",
    "Enchantment",
    "Vanishing 12 (This enchantment enters with twelve time counters on it. At the beginning of your upkeep, remove a time counter from it. When the last is removed, sacrifice it.)",
    "Whenever one or more time counters are removed from this enchantment, scry 1 and you gain 1 life. Then if this enchantment has no time counters on it, exile it. When you do, take an extra turn after this one."
  ]

def renegadeSilent : CardDef :=
  fromOracle [
    "Renegade Silent",
    "{3}{U}",
    "Creature — Alien Horror",
    "3/3",
    "At the beginning of your end step, goad up to one target creature you don't control and put a +1/+1 counter on this creature. This creature phases out. (Treat it and anything attached to it as though they don't exist until your next turn.)"
  ]

def returnThePast : CardDef :=
  fromOracle [
    "Return the Past",
    "{4}{R}{R}",
    "Enchantment",
    "During your turn, each instant and sorcery card in your graveyard has flashback. Its flashback cost is equal to its mana cost."
  ]

def reverseThePolarity : CardDef :=
  fromOracle [
    "Reverse the Polarity",
    "{1}{U}{U}",
    "Instant",
    "Choose one —",
    "• Counter all other spells.",
    "• Switch each creature's power and toughness until end of turn.",
    "• Creatures can't be blocked this turn."
  ]

def riverSong : CardDef :=
  fromOracle [
    "River Song",
    "{1}{U}{R}",
    "Legendary Creature — Human Time Lord Rogue",
    "2/2",
    "Meet in Reverse — You draw cards from the bottom of your library rather than the top.",
    "Spoilers — Whenever an opponent scries, surveils, or searches their library, put a +1/+1 counter on River Song. Then River Song deals damage to that player equal to its power."
  ]

def riverSongsDiary : CardDef :=
  fromOracle [
    "River Song's Diary",
    "{3}",
    "Artifact — Book",
    "Imprint — Whenever a player casts an instant or sorcery spell from their hand, exile it instead of putting it into a graveyard as it resolves.",
    "At the beginning of your upkeep, if there are four or more cards exiled with this artifact, choose one of them at random. You may cast it without paying its mana cost."
  ]

def rmsTitanic : CardDef :=
  fromOracle [
    "RMS Titanic",
    "{3}{R}",
    "Legendary Artifact — Vehicle",
    "7/1",
    "Flying, trample",
    "When RMS Titanic deals combat damage to a player, sacrifice it and create that many Treasure tokens.",
    "Crew 3 (Tap any number of creatures you control with total power 3 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def romanaIi : CardDef :=
  fromOracle [
    "Romana II",
    "{3}{W}",
    "Legendary Creature — Time Lord Scientist",
    "3/3",
    "Vigilance",
    "{1}, {T}: Create a tapped token that's a copy of target token that entered this turn.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def roryWilliams : CardDef :=
  fromOracle [
    "Rory Williams",
    "{W}{U}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "Partner with Amy Pond",
    "First strike, lifelink",
    "The Last Centurion — When you cast this spell from anywhere other than exile, exile it with three time counters on it. It gains suspend. Then investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def roseTyler : CardDef :=
  fromOracle [
    "Rose Tyler",
    "{1}{W}",
    "Legendary Creature — Human",
    "2/2",
    "Rose Tyler gets +1/+1 for each time counter on it.",
    "Bad Wolf — Whenever Rose Tyler attacks, put a time counter on it for each suspended card you own and each other permanent you control with a time counter on it.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def rotatingFireplace : CardDef :=
  fromOracle [
    "Rotating Fireplace",
    "{3}",
    "Artifact",
    "This artifact enters tapped with a time counter on it.",
    "{T}: Add an amount of {C} equal to the number of time counters on this artifact.",
    "{4}, {T}: Time travel. Activate only as a sorcery. (For each suspended card you own and each permanent you control with a time counter on it, you may add or remove a time counter.)"
  ]

def runForYourLife : CardDef :=
  fromOracle [
    "Run for Your Life",
    "{U}{R}",
    "Instant",
    "One or two target creatures each gain haste until end of turn. They can't be blocked this turn except by creatures with haste.",
    "Escape—{2}{U}{R}, Exile four other cards from your graveyard. (You may cast this card from your graveyard for its escape cost.)"
  ]

def ryanSinclair : CardDef :=
  fromOracle [
    "Ryan Sinclair",
    "{2}{R}",
    "Legendary Creature — Human",
    "2/2",
    "Whenever Ryan attacks, exile cards from the top of your library until you exile a nonland card. You may cast the exiled card without paying its mana cost if it's a spell with mana value less than or equal to Ryan's power. Put the exiled cards not cast this way on the bottom of your library in a random order.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def sallySparrow : CardDef :=
  fromOracle [
    "Sally Sparrow",
    "{2}{W}{U}",
    "Legendary Creature — Human Detective",
    "2/3",
    "You may cast creature spells as though they had flash.",
    "Whenever one or more other creatures you control leave the battlefield, investigate. This ability triggers only once each turn. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def sarahJaneSmith : CardDef :=
  fromOracle [
    "Sarah Jane Smith",
    "{1}{W}",
    "Legendary Creature — Human Detective",
    "2/1",
    "Whenever you cast a historic spell, investigate. This ability triggers only once each turn. (Artifacts, legendaries, and Sagas are historic. To investigate, create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def searchForTomorrow : CardDef :=
  fromOracle [
    "Search for Tomorrow",
    "{2}{G}",
    "Sorcery",
    "Search your library for a basic land card, put it onto the battlefield, then shuffle.",
    "Suspend 2—{G} (Rather than cast this card from your hand, you may pay {G} and exile it with two time counters on it. At the beginning of your upkeep, remove a time counter. When the last is removed, you may cast it without paying its mana cost.)"
  ]

def sergeantJohnBenton : CardDef :=
  fromOracle [
    "Sergeant John Benton",
    "{1}{G}{W}",
    "Legendary Creature — Human Soldier",
    "2/4",
    "Trample, haste",
    "Share Intelligence — Whenever Sergeant John Benton deals combat damage to a player, you and that player each draw that many cards."
  ]

def sibyllineSoothsayer : CardDef :=
  fromOracle [
    "Sibylline Soothsayer",
    "{2}{R}",
    "Creature — Human Warlock",
    "3/2",
    "Temporal Foresight — When this creature enters, reveal cards from the top of your library until you reveal a nonland card with mana value 3 or greater. Exile that card with three time counters on it. If it doesn't have suspend, it gains suspend. Put the rest of the revealed cards on the bottom of your library in a random order."
  ]

def singingTowersOfDarillium : CardDef :=
  fromOracle [
    "Singing Towers of Darillium",
    "Plane — Darillium",
    "Each nonland card in your hand without foretell has foretell. Its foretell cost is equal to its mana cost reduced by {2}. (During your turn, you may pay {2} and exile it from your hand face down. Cast it on a later turn for its foretell cost.)",
    "Whenever chaos ensues, you may cast a foretold card you own from exile without paying its mana cost this turn."
  ]

def sisterhoodOfKarn : CardDef :=
  fromOracle [
    "Sisterhood of Karn",
    "{1}{G}",
    "Creature — Cleric",
    "0/0",
    "This creature enters with a +1/+1 counter on it.",
    "Paradox — Whenever you cast a spell from anywhere other than your hand, double the number of +1/+1 counters on this creature."
  ]

def sonicScrewdriver : CardDef :=
  fromOracle [
    "Sonic Screwdriver",
    "{3}",
    "Artifact",
    "{T}: Add one mana of any color.",
    "{1}, {T}: Untap another target artifact.",
    "{2}, {T}: Scry 1. (Look at the top card of your library. You may put that card on the bottom.)",
    "{3}, {T}: Target creature can't be blocked this turn."
  ]

def sontaranGeneral : CardDef :=
  fromOracle [
    "Sontaran General",
    "{4}{R}",
    "Creature — Alien Soldier",
    "5/5",
    "Trample, haste",
    "Battalion — Whenever this creature and at least two other creatures attack, for each opponent, goad up to one target creature that player controls. Those creatures can't block this turn. (Until your next turn, they attack each combat if able and attack a player other than you if able.)"
  ]

def spectroxMines : CardDef :=
  fromOracle [
    "Spectrox Mines",
    "Plane — Androzani Minor",
    "When you planeswalk to Spectrox Mines and at the beginning of your upkeep, you lose 3 life and create a Treasure token.",
    "Whenever chaos ensues, create a Food token and a 2/2 black Human Rogue creature token."
  ]

def starWhale : CardDef :=
  fromOracle [
    "Star Whale",
    "{6}{U}{U}",
    "Creature — Alien Whale",
    "8/8",
    "Flying, vigilance",
    "Other creatures you control have ward {2}.",
    "Suspend 6—{1}{U} (Rather than cast this card from your hand, you may pay {1}{U} and exile it with six time counters on it. At the beginning of your upkeep, remove a time counter. When the last is removed, you may cast it without paying its mana cost. It has haste.)"
  ]

def startTheTardis : CardDef :=
  fromOracle [
    "Start the TARDIS",
    "{1}{U}",
    "Sorcery",
    "Surveil 2, then draw a card. You may planeswalk. (To surveil 2, look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

def stormcageContainmentFacility : CardDef :=
  fromOracle [
    "Stormcage Containment Facility",
    "Plane — Unknown Planet",
    "Each creature card in your graveyard has escape. The escape cost is equal to the card's mana cost plus exile three other cards from your graveyard. (You may cast cards from your graveyard for their escape cost.)",
    "Whenever chaos ensues, detain target creature an opponent controls. (Until your next turn, that creature can't attack or block and its activated abilities can't be activated.)"
  ]

def straxSontaranNurse : CardDef :=
  fromOracle [
    "Strax, Sontaran Nurse",
    "{3}{R}{G}",
    "Legendary Creature — Alien Cleric",
    "5/5",
    "Vigilance, trample",
    "Grenades! — {2}, {T}, Sacrifice an artifact: Choose a player at random. When you do, Strax fights another target creature that player controls.",
    "Glory of Battle — Whenever Strax deals damage to a creature, put a +1/+1 counter on Strax."
  ]

def surgeOfBrilliance : CardDef :=
  fromOracle [
    "Surge of Brilliance",
    "{1}{U}",
    "Instant",
    "Paradox — Draw a card for each spell you've cast this turn from anywhere other than your hand.",
    "Foretell {1}{U} (During your turn, you may pay {2} and exile this card from your hand face down. Cast it on a later turn for its foretell cost.)"
  ]

def susanForeman : CardDef :=
  fromOracle [
    "Susan Foreman",
    "{1}{G}",
    "Legendary Creature — Time Lord",
    "1/1",
    "If you would planeswalk, instead look at the top two cards of your planar deck, put one on the bottom of your planar deck and the other on top, then planeswalk.",
    "{T}: Add {G}.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def sycoraxCommander : CardDef :=
  fromOracle [
    "Sycorax Commander",
    "{2}{B}{R}",
    "Creature — Alien Soldier",
    "4/2",
    "First strike, haste",
    "Sanctified Rules of Combat — When this creature enters, each opponent faces a villainous choice — That opponent discards all the cards in their hand, then draws that many cards minus one, or this creature deals damage to that player equal to the number of cards in their hand."
  ]

def tardis : CardDef :=
  fromOracle [
    "TARDIS",
    "{2}",
    "Artifact — Vehicle",
    "2/4",
    "Flying",
    "Whenever this Vehicle attacks, if you control a Time Lord, the next spell you cast this turn has cascade and you may planeswalk.",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def tardisBay : CardDef :=
  fromOracle [
    "TARDIS Bay",
    "Plane — Gallifrey",
    "The first spell you cast during each of your turns with mana value 2 or greater has cascade. (When you cast that spell, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order.)",
    "When chaos ensues, gain control of target artifact. Then planeswalk."
  ]

def teganJovanka : CardDef :=
  fromOracle [
    "Tegan Jovanka",
    "{2}{W}",
    "Legendary Creature — Human",
    "2/2",
    "Brave Heart — Whenever you attack, target attacking historic creature gets +1/+1 and gains indestructible until end of turn. (Artifacts, legendaries, and Sagas are historic.)",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def templeOfAtropos : CardDef :=
  fromOracle [
    "Temple of Atropos",
    "Plane — Time",
    "At the beginning of each of your postcombat main phases, there is an additional beginning phase after this phase. (The beginning phase includes the untap, upkeep, and draw steps.)",
    "When chaos ensues, reverse the game's turn order. Then planeswalk. (For example, if play had proceeded clockwise around the table, it now goes counterclockwise.)"
  ]

def theBeastDeathlessPrince : CardDef :=
  fromOracle [
    "The Beast, Deathless Prince",
    "{2}{B}{R}",
    "Legendary Creature — Demon",
    "6/6",
    "When you cast this spell, gain control of target creature until end of turn. Untap it. It gains menace and haste until end of turn.",
    "The Beast enters tapped with six stun counters on it. (If it would become untapped, remove a stun counter from it instead.)",
    "Whenever a creature deals combat damage to its owner, untap The Beast and draw a card."
  ]

def theCaveOfSkulls : CardDef :=
  fromOracle [
    "The Cave of Skulls",
    "Plane — Earth",
    "Each creature card in your graveyard has scavenge. The scavenge cost is equal to its mana cost. (Exile a creature card from your graveyard and pay its mana cost: Put a number of +1/+1 counters equal to that card's power on target creature. Scavenge only as a sorcery.)",
    "Whenever chaos ensues, create two 1/1 white Warrior creature tokens."
  ]

def theCavesOfAndrozani : CardDef :=
  fromOracle [
    "The Caves of Androzani",
    "{3}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I — Put two stun counters on each of up to two target tapped creatures.",
    "II, III — For each non-Saga permanent, choose a counter on it. You may put an additional counter of that kind on that permanent.",
    "IV — Search your library for a Doctor card, reveal it, put it into your hand, then shuffle."
  ]

def theCheetahPlanet : CardDef :=
  fromOracle [
    "The Cheetah Planet",
    "Plane — Outside Mutter's Spiral",
    "When you planeswalk to The Cheetah Planet and at the beginning of your upkeep, put two +1/+1 counters on target non-Cat creature you control. It becomes a Cat in addition to its other types.",
    "Whenever chaos ensues, all Cats gain provoke until end of turn. (Whenever a Cat attacks, its controller may have target creature defending player controls untap and block it if able.)"
  ]

def theCurseOfFenric : CardDef :=
  fromOracle [
    "The Curse of Fenric",
    "{2}{G}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — For each player, destroy up to one target creature that player controls. For each creature destroyed this way, its controller creates a 3/3 green Mutant creature token with deathtouch.",
    "II — Target nontoken creature becomes a 6/6 legendary Horror creature named Fenric and loses all abilities.",
    "III — Target Mutant fights another target creature named Fenric."
  ]

def theCyberController : CardDef :=
  fromOracle [
    "The Cyber-Controller",
    "{X}{U}{U}{B}",
    "Legendary Artifact Creature — Cyberman",
    "3/3",
    "When The Cyber-Controller enters, each opponent mills X cards. Put all creature cards milled this way onto the battlefield face down under your control. They're 2/2 Cyberman artifact creatures.",
    "Other artifact creatures you control get +1/+1."
  ]

def theDalekEmperor : CardDef :=
  fromOracle [
    "The Dalek Emperor",
    "{5}{B}{R}",
    "Legendary Artifact Creature — Dalek",
    "6/6",
    "Affinity for Daleks (This spell costs {1} less to cast for each Dalek you control.)",
    "Other Daleks you control have haste.",
    "At the beginning of combat on your turn, each opponent faces a villainous choice — That player sacrifices a creature of their choice, or you create a 3/3 black Dalek artifact creature token with menace."
  ]

def theDayOfTheDoctor : CardDef :=
  fromOracle [
    "The Day of the Doctor",
    "{3}{R}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I, II, III — Exile cards from the top of your library until you exile a legendary card. You may play that card for as long as this Saga remains on the battlefield. Put the rest of those exiled cards on the bottom of your library in a random order.",
    "IV — Choose up to three Doctors. You may exile all other creatures. If you do, this Saga deals 13 damage to you."
  ]

def theDiningCar : CardDef :=
  fromOracle [
    "The Dining Car",
    "Plane — Spacecraft",
    "When you planeswalk to The Dining Car, each player creates a Food token.",
    "Sixty-Six Seconds — At the beginning of your upkeep, sacrifice a creature with the least toughness among creatures you control. Then investigate.",
    "Whenever chaos ensues, activated abilities of artifact tokens you control cost {2} less to activate this turn."
  ]

def theDoctorsChildhoodBarn : CardDef :=
  fromOracle [
    "The Doctor's Childhood Barn",
    "Plane — Gallifrey",
    "Creatures enter tapped.",
    "Whenever chaos ensues, for each opponent, choose up to one target nonland permanent that opponent controls. Untap those permanents. They phase out. They can't phase in for as long as The Doctor's Childhood Barn remains face up. When a player planeswalks, those permanents phase in."
  ]

def theDoctorsTomb : CardDef :=
  fromOracle [
    "The Doctor's Tomb",
    "Plane — Trenzalore",
    "If a creature would die, instead exile it and that creature's controller loses 2 life.",
    "Whenever chaos ensues, redistribute any number of players' life totals. (Each of those players gets one life total back.)"
  ]

def theDrumMiningFacility : CardDef :=
  fromOracle [
    "The Drum, Mining Facility",
    "Plane — Earth",
    "Whenever you roll the planar die, creatures you control get +1/+1 and gain haste until end of turn.",
    "Whenever chaos ensues, end the turn. (Exile all spells and abilities from the stack. The player whose turn it is discards down to their maximum hand size. Damage wears off, and \"this turn\" and \"until end of turn\" effects end.)"
  ]

def theEighthDoctor : CardDef :=
  fromOracle [
    "The Eighth Doctor",
    "{4}{W}{U}",
    "Legendary Creature — Time Lord Doctor",
    "4/4",
    "When The Eighth Doctor enters, mill three cards.",
    "Once during each of your turns, you may play a historic land or cast a historic permanent spell from your graveyard. If you do, it gains \"If this permanent would leave the battlefield, exile it instead of putting it anywhere else.\""
  ]

def theEleventhDoctor : CardDef :=
  fromOracle [
    "The Eleventh Doctor",
    "{1}{W}{U}",
    "Legendary Creature — Time Lord Doctor",
    "3/2",
    "I. AM. TALKING! — Whenever The Eleventh Doctor deals combat damage to a player, you may exile a card from your hand with a number of time counters on it equal to its mana value. If it doesn't have suspend, it gains suspend.",
    "{2}: Target creature with power 3 or less can't be blocked this turn."
  ]

def theEleventhHour : CardDef :=
  fromOracle [
    "The Eleventh Hour",
    "{3}{U}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Search your library for a Doctor card, reveal it, put it into your hand, then shuffle.",
    "II — Create a Food token and a 1/1 white Human creature token with \"Doctor spells you cast cost {1} less to cast.\"",
    "III — Create a token that's a copy of target creature, except it's a legendary Alien named Prisoner Zero."
  ]

def theFaceOfBoe : CardDef :=
  fromOracle [
    "The Face of Boe",
    "{1}{U}{R}{W}",
    "Legendary Creature — Alien Advisor",
    "0/4",
    "{T}: You may cast a spell with suspend from your hand. If you do, pay its suspend cost rather than its mana cost. Activate only as a sorcery."
  ]

def theFifthDoctor : CardDef :=
  fromOracle [
    "The Fifth Doctor",
    "{2}{W}{U}",
    "Legendary Creature — Time Lord Doctor",
    "2/2",
    "Peaceful Coexistence — At the beginning of your end step, put a +1/+1 counter on each creature you control that didn't attack or enter this turn. Untap those creatures."
  ]

def theFirstDoctor : CardDef :=
  fromOracle [
    "The First Doctor",
    "{1}{W}{U}",
    "Legendary Creature — Time Lord Doctor",
    "2/2",
    "When The First Doctor enters, search your library and/or graveyard for a card named TARDIS, reveal it, and put it into your hand. If you search your library this way, shuffle.",
    "Whenever you cast a spell with cascade, put a +1/+1 counter on target artifact or creature."
  ]

def theFiveDoctors : CardDef :=
  fromOracle [
    "The Five Doctors",
    "{5}{G}",
    "Sorcery",
    "Kicker {5} (You may pay an additional {5} as you cast this spell.)",
    "Search your library and/or graveyard for up to five Doctor cards, reveal them, and put them into your hand. If you search your library this way, shuffle. If this spell was kicked, put those cards onto the battlefield instead of putting them into your hand."
  ]

def theFloodOfMars : CardDef :=
  fromOracle [
    "The Flood of Mars",
    "{2}{U}{U}",
    "Creature — Alien Zombie Horror",
    "3/3",
    "Islandwalk (This creature can't be blocked as long as defending player controls an Island.)",
    "Water Always Wins — Whenever this creature attacks, put a flood counter on another target creature or land. If it's a creature, it becomes a copy of this creature. If it's a land, it becomes an Island in addition to its other types."
  ]

def theFlux : CardDef :=
  fromOracle [
    "The Flux",
    "{2}{R}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after VI.)",
    "I — This Saga deals 4 damage to target creature an opponent controls.",
    "II, III, IV, V — Exile the top card of your library. You may play that card this turn.",
    "VI — Add six {R}."
  ]

def theForetoldSoldier : CardDef :=
  fromOracle [
    "The Foretold Soldier",
    "{2}{G}{G}",
    "Creature — Alien Zombie Soldier",
    "6/6",
    "This creature must be blocked if able.",
    "This creature can't be blocked by more than one creature.",
    "Whenever this creature deals damage, exile it face down. It becomes foretold.",
    "Foretell {1}{G} (During your turn, you may pay {2} and exile this card from your hand face down. Cast it on a later turn for its foretell cost.)"
  ]

def theFourthDoctor : CardDef :=
  fromOracle [
    "The Fourth Doctor",
    "{2}{G}{U}",
    "Legendary Creature — Time Lord Doctor",
    "4/4",
    "You may look at the top card of your library any time.",
    "Would You Like A . . . ? — Once each turn, you may play a historic land or cast a historic spell from the top of your library. When you do, create a Food token. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def theFugitiveDoctor : CardDef :=
  fromOracle [
    "The Fugitive Doctor",
    "{3}{R}{G}",
    "Legendary Creature — Time Lord Doctor",
    "4/4",
    "When The Fugitive Doctor enters, investigate.",
    "Whenever The Fugitive Doctor attacks, you may sacrifice a Clue. When you do, target instant or sorcery card in your graveyard gains flashback {2}{R}{G} until end of turn. (You may cast that card from your graveyard for its flashback cost. Then exile it.)"
  ]

def theGirlInTheFireplace : CardDef :=
  fromOracle [
    "The Girl in the Fireplace",
    "{2}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Create a 1/1 white Human Noble creature token with vanishing 3 and \"Prevent all damage that would be dealt to this token.\"",
    "II — Create a 2/2 white Horse creature token with \"Doctors you control have horsemanship.\" (They can't be blocked except by creatures with horsemanship.)",
    "III — Whenever a creature you control deals combat damage to a player this turn, time travel."
  ]

def theLuxFoundationLibrary : CardDef :=
  fromOracle [
    "The Lux Foundation Library",
    "Plane — The Library",
    "Players have no maximum hand size.",
    "Whenever a creature you control deals combat damage to a player, you may draw a card.",
    "Whenever chaos ensues, put a shadow counter on target creature. (A creature with shadow can block or be blocked by only creatures with shadow.)"
  ]

def theMasterFormedAnew : CardDef :=
  fromOracle [
    "The Master, Formed Anew",
    "{U}{B}",
    "Legendary Creature — Time Lord Rogue",
    "0/1",
    "Body Thief — When you cast this spell, you may exile a creature you control and put a takeover counter on it.",
    "You may have The Master enter as a copy of a creature card in exile with a takeover counter on it."
  ]

def theMasterGallifreysEnd : CardDef :=
  fromOracle [
    "The Master, Gallifrey's End",
    "{2}{B}{R}",
    "Legendary Creature — Time Lord Rogue",
    "4/3",
    "Make Them Pay — Whenever a nontoken artifact creature you control dies, you may exile it. If you do, choose an opponent with the most life among your opponents. That player faces a villainous choice — They lose 4 life, or you create a token that's a copy of that card."
  ]

def theMasterMesmerist : CardDef :=
  fromOracle [
    "The Master, Mesmerist",
    "{2}{U}{B}",
    "Legendary Creature — Time Lord Rogue",
    "3/3",
    "{T}: Target creature an opponent controls with power less than or equal to The Master's power gains skulk until end of turn. Goad it. (A creature with skulk can't be blocked by creatures with greater power.)",
    "Whenever a creature with skulk deals combat damage to one of your opponents, put a +1/+1 counter on The Master and draw a card."
  ]

def theMasterMultiplied : CardDef :=
  fromOracle [
    "The Master, Multiplied",
    "{4}{B}{R}",
    "Legendary Creature — Time Lord Rogue",
    "4/3",
    "Myriad",
    "The \"legend rule\" doesn't apply to creature tokens you control.",
    "Triggered abilities you control can't cause you to sacrifice or exile creature tokens you control."
  ]

def theMatrixOfTime : CardDef :=
  fromOracle [
    "The Matrix of Time",
    "Plane — Gallifrey",
    "When you planeswalk to The Matrix of Time, each player exiles the top card of their library.",
    "During your turn, you may play lands and cast spells from among cards exiled with The Matrix of Time.",
    "Whenever you play a land or cast a spell from among cards exiled with The Matrix of Time, that card's owner loses 3 life and exiles the top card of their library.",
    "Whenever chaos ensues, create two Treasure tokens."
  ]

def theMoment : CardDef :=
  fromOracle [
    "The Moment",
    "{2}",
    "Legendary Artifact",
    "At the beginning of your upkeep, put a time counter on The Moment.",
    "{2}, {T}: Untap target creature you control. It phases out until The Moment leaves the battlefield.",
    "{3}, {T}: Destroy each nonland permanent with mana value less than or equal to the number of time counters on The Moment. Then sacrifice The Moment. Activate only as a sorcery."
  ]

def theMoonbase : CardDef :=
  fromOracle [
    "The Moonbase",
    "Plane — Moon",
    "Low Gravity — All creatures have \"{2}: This creature gains flying until end of turn. Activate only as a sorcery.\"",
    "Whenever chaos ensues, for each opponent, choose up to one target creature card in that player's graveyard. Put those cards onto the battlefield face down under your control. They're 2/2 Cyberman artifact creatures."
  ]

def theNightOfTheDoctor : CardDef :=
  fromOracle [
    "The Night of the Doctor",
    "{4}{W}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after II.)",
    "I — Destroy all creatures.",
    "II — Return target legendary creature card from your graveyard to the battlefield. Put your choice of a first strike, vigilance, or lifelink counter on it."
  ]

def theNinthDoctor : CardDef :=
  fromOracle [
    "The Ninth Doctor",
    "{1}{U}{R}",
    "Legendary Creature — Time Lord Doctor",
    "2/4",
    "Haste",
    "Into the TARDIS — Whenever The Ninth Doctor becomes untapped during your untap step, you get an additional upkeep step after this step."
  ]

def thePandorica : CardDef :=
  fromOracle [
    "The Pandorica",
    "{2}{W}",
    "Legendary Artifact",
    "You may choose not to untap The Pandorica during your untap step.",
    "{1}{W}, {T}: Untap another target nonland permanent, then it phases out. It can't phase in for as long as The Pandorica remains tapped. When The Pandorica becomes untapped or leaves the battlefield, that permanent phases in. Activate only as a sorcery."
  ]

def thePartingOfTheWays : CardDef :=
  fromOracle [
    "The Parting of the Ways",
    "{4}{R}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Exile the top five cards of your library. For each nonland card exiled this way, put a number of time counters on that card equal to its mana value. If it doesn't have suspend, it gains suspend.",
    "II — Time travel, then time travel.",
    "III — For each opponent, destroy up to one target artifact that player controls."
  ]

def thePyramidOfMars : CardDef :=
  fromOracle [
    "The Pyramid of Mars",
    "Plane — Mars",
    "When you planeswalk to The Pyramid of Mars and at the beginning of your upkeep, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "Whenever chaos ensues, return target creature card from your graveyard to the battlefield."
  ]

def theRani : CardDef :=
  fromOracle [
    "The Rani",
    "{1}{U}{B}{R}",
    "Legendary Creature — Time Lord Scientist",
    "3/4",
    "Whenever The Rani enters or attacks, create a red Aura enchantment token named Mark of the Rani attached to another target creature. That token has enchant creature and \"Enchanted creature gets +2/+2 and is goaded.\"",
    "Whenever a goaded creature deals combat damage to one of your opponents, investigate."
  ]

def theSeaDevils : CardDef :=
  fromOracle [
    "The Sea Devils",
    "{2}{G}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II — Create a 2/2 green Alien Salamander creature token with islandwalk. (It can't be blocked as long as defending player controls an Island.)",
    "III — Until end of turn, whenever a Salamander deals combat damage to a player, it deals that much damage to target creature that player controls."
  ]

def theSecondDoctor : CardDef :=
  fromOracle [
    "The Second Doctor",
    "{2}{W}{U}",
    "Legendary Creature — Time Lord Doctor",
    "2/4",
    "Players have no maximum hand size.",
    "How Civil of You — At the beginning of your end step, each player may draw a card. Each opponent who does can't attack you or permanents you control during their next turn."
  ]

def theSeventhDoctor : CardDef :=
  fromOracle [
    "The Seventh Doctor",
    "{3}{W}{U}",
    "Legendary Creature — Time Lord Doctor",
    "3/6",
    "Whenever The Seventh Doctor attacks, choose a card in your hand. Defending player guesses whether that card's mana value is greater than the number of artifacts you control. If they guessed wrong, you may cast it without paying its mana cost. If you don't cast a spell this way, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def theSixthDoctor : CardDef :=
  fromOracle [
    "The Sixth Doctor",
    "{4}{G}{U}",
    "Legendary Creature — Time Lord Doctor",
    "3/3",
    "Time Lord's Prerogative — Whenever you cast a historic spell, copy it, except the copy isn't legendary. This ability triggers only once each turn. (Artifacts, legendaries, and Sagas are historic. A copy of a permanent spell becomes a token.)"
  ]

def theSoundOfDrums : CardDef :=
  fromOracle [
    "The Sound of Drums",
    "{2}{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature is goaded.",
    "If enchanted creature would deal combat damage to a permanent or player, it deals double that damage instead.",
    "{2}{R}: Return this card from your graveyard to your hand."
  ]

def theTenthDoctor : CardDef :=
  fromOracle [
    "The Tenth Doctor",
    "{3}{U}{R}",
    "Legendary Creature — Time Lord Doctor",
    "3/5",
    "Allons-y! — Whenever you attack, exile cards from the top of your library until you exile a nonland card. Put three time counters on it. If it doesn't have suspend, it gains suspend.",
    "Timey-Wimey — {7}: Time travel three times. Activate only as a sorcery. (For each suspended card you own and each permanent you control with a time counter on it, you may add or remove a time counter. Then do it two more times.)"
  ]

def theThirdDoctor : CardDef :=
  fromOracle [
    "The Third Doctor",
    "{2}{G}{U}",
    "Legendary Creature — Time Lord Doctor",
    "2/2",
    "Trample",
    "The Third Doctor gets +1/+1 for each noncreature token you control.",
    "When The Third Doctor enters, create your choice of a Clue token, a Food token, or a Treasure token."
  ]

def theThirteenthDoctor : CardDef :=
  fromOracle [
    "The Thirteenth Doctor",
    "{1}{G}{U}",
    "Legendary Creature — Time Lord Doctor",
    "2/2",
    "Paradox — Whenever you cast a spell from anywhere other than your hand, put a +1/+1 counter on target creature.",
    "Team TARDIS — At the beginning of your end step, untap each creature you control with a counter on it."
  ]

def theToymakersTrap : CardDef :=
  fromOracle [
    "The Toymaker's Trap",
    "{2}{B}",
    "Enchantment",
    "At the beginning of your upkeep, secretly choose a number between 1 and 5 that hasn't been chosen. If you do, an opponent guesses which number you chose, then you reveal the number you chose. If they guessed wrong, they lose life equal to the number they guessed and you draw a card. If they guessed right, sacrifice this enchantment."
  ]

def theTwelfthDoctor : CardDef :=
  fromOracle [
    "The Twelfth Doctor",
    "{3}{U}{R}",
    "Legendary Creature — Time Lord Doctor",
    "4/4",
    "The first spell you cast from anywhere other than your hand each turn has demonstrate. (When you cast that spell, you may copy it. If you do, choose an opponent to also copy it. A copy of a permanent spell becomes a token.)",
    "Whenever you copy a spell, put a +1/+1 counter on The Twelfth Doctor."
  ]

def theValeyard : CardDef :=
  fromOracle [
    "The Valeyard",
    "{2}{U}{B}{R}",
    "Legendary Creature — Time Lord Noble",
    "4/5",
    "If an opponent would face a villainous choice, they face that choice an additional time. (They can make the same or different choices.)",
    "While voting, you may vote an additional time."
  ]

def theWarDoctor : CardDef :=
  fromOracle [
    "The War Doctor",
    "{2}{R}{W}",
    "Legendary Creature — Time Lord Doctor",
    "3/5",
    "Whenever one or more other permanents phase out and whenever one or more other cards are put into exile from anywhere, put a time counter on The War Doctor.",
    "Whenever The War Doctor attacks, it deals damage equal to the number of time counters on it to any target. If a creature dealt damage this way would die this turn, exile it instead."
  ]

def theWarGames : CardDef :=
  fromOracle [
    "The War Games",
    "{2}{W}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I — Each player creates three tapped 1/1 white Warrior creature tokens. The tokens are goaded for as long as this Saga remains on the battlefield.",
    "II, III — Put a +1/+1 counter on each Warrior creature.",
    "IV — You may exile a nontoken creature you control. When you do, exile all Warriors."
  ]

def theWeddingOfRiverSong : CardDef :=
  fromOracle [
    "The Wedding of River Song",
    "{2}{W}",
    "Sorcery",
    "Draw two cards, then you may exile a nonland card from your hand with a number of time counters on it equal to its mana value. Then target opponent does the same. Cards exiled this way that don't have suspend gain suspend.",
    "Time travel. (For each suspended card you own and each permanent you control with a time counter on it, you may add or remove a time counter.)"
  ]

def thijarianWitness : CardDef :=
  fromOracle [
    "Thijarian Witness",
    "{1}{G}",
    "Creature — Alien Cleric",
    "0/4",
    "Flash",
    "Bear Witness — Whenever another creature dies, if it was attacking or blocking alone, exile it and investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def thisIsHowItEnds : CardDef :=
  fromOracle [
    "This Is How It Ends",
    "{3}{B}",
    "Instant",
    "Target creature's owner shuffles it into their library, then faces a villainous choice — They lose 5 life, or they shuffle another creature they own into their library."
  ]

def timeBeetle : CardDef :=
  fromOracle [
    "Time Beetle",
    "{1}{U}",
    "Creature — Alien Insect",
    "1/1",
    "Skulk (This creature can't be blocked by creatures with greater power.)",
    "Parallel Universe — Whenever this creature deals combat damage to a player, time travel. (For each suspended card you own and each permanent you control with a time counter on it, you may add or remove a time counter.)"
  ]

def timeLordRegeneration : CardDef :=
  fromOracle [
    "Time Lord Regeneration",
    "{U}",
    "Instant",
    "Until end of turn, target Time Lord you control gains \"When this creature dies, reveal cards from the top of your library until you reveal a Time Lord creature card. Put that card onto the battlefield and the rest on the bottom of your library in a random order.\""
  ]

def timeReaper : CardDef :=
  fromOracle [
    "Time Reaper",
    "{3}{B}{B}",
    "Creature — Alien Horror",
    "4/4",
    "Flying, haste",
    "Consume Anomaly — Whenever this creature deals combat damage to a player, put target face-up card they own in exile on the bottom of their library. If you do, you gain 3 life."
  ]

def traverseEternity : CardDef :=
  fromOracle [
    "Traverse Eternity",
    "{2}{U}{U}",
    "Sorcery",
    "Draw cards equal to the greatest mana value among historic permanents you control. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def trenzaloreClocktower : CardDef :=
  fromOracle [
    "Trenzalore Clocktower",
    "Legendary Land",
    "{T}: Add {U}. Put a time counter on Trenzalore Clocktower.",
    "{1}{U}, {T}, Remove twelve time counters from Trenzalore Clocktower and exile it: Shuffle your graveyard and hand into your library, then draw seven cards. Activate only if you control a Time Lord."
  ]

def trialOfATimeLord : CardDef :=
  fromOracle [
    "Trial of a Time Lord",
    "{1}{W}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I, II, III — Exile target nontoken creature an opponent controls until this Saga leaves the battlefield.",
    "IV — Starting with you, each player votes for innocent or guilty. If guilty gets more votes, the owner of each card exiled with this Saga puts that card on the bottom of their library."
  ]

def truthOrConsequences : CardDef :=
  fromOracle [
    "Truth or Consequences",
    "{2}{U}{R}",
    "Sorcery",
    "Secret council — Each player secretly votes for truth or consequences, then those votes are revealed. You draw cards equal to the number of truth votes. Then choose an opponent at random. Truth or Consequences deals 3 damage to that player for each consequences vote."
  ]

def twiceUponATime : CardDef :=
  fromOracle [
    "Twice Upon a Time",
    "{4}{U}{U}",
    "Sorcery",
    "Cast this spell only if you control two or more Doctors.",
    "Take an extra turn after this one. Exile Twice Upon a Time.",
    "//ADV//",
    "Unlikely Meeting",
    "{2}{U}",
    "Sorcery — Adventure",
    "Search your library for a Doctor card, reveal it, put it into your hand, then shuffle."
  ]

def twoStreamsFacility : CardDef :=
  fromOracle [
    "Two Streams Facility",
    "Plane — Apalapucia",
    "Whenever you planeswalk to Two Streams Facility and at the beginning of the first upkeep of the game, each player chooses green anchor or red waterfall.",
    "Each player who last chose green anchor may play an additional land during each of their turns.",
    "Creatures controlled by players who last chose red waterfall get +2/+0 and have haste.",
    "Whenever chaos ensues, each player who last chose green anchor chooses red waterfall, and vice versa."
  ]

def unitHeadquarters : CardDef :=
  fromOracle [
    "UNIT Headquarters",
    "Plane — Earth",
    "When you planeswalk to UNIT Headquarters and at the beginning of your upkeep, create a tapped 1/1 white Soldier creature token.",
    "Whenever chaos ensues, put a +1/+1 counter on each creature you control."
  ]

def unleashTheFlux : CardDef :=
  fromOracle [
    "Unleash the Flux",
    "Phenomenon",
    "When you encounter Unleash the Flux, each player sacrifices a nonland permanent of their choice, then you flip a coin. If you lose the flip, repeat this process. (Then planeswalk away from this phenomenon.)"
  ]

def vashtaNerada : CardDef :=
  fromOracle [
    "Vashta Nerada",
    "{2}{B}",
    "Creature — Alien Horror",
    "1/1",
    "Indestructible",
    "Shadow (This creature can block or be blocked by only creatures with shadow.)",
    "Morbid — At the beginning of each end step, if a creature died this turn, put a +1/+1 counter on this creature."
  ]

def vislorTurlough : CardDef :=
  fromOracle [
    "Vislor Turlough",
    "{3}{B}",
    "Legendary Creature — Rogue",
    "2/5",
    "Deal with the Black Guardian — When Vislor Turlough enters, you may have an opponent gain control of it. If you do, it's goaded for as long as they control it.",
    "At the beginning of your end step, draw a card, then you lose life equal to the number of cards in your hand.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def vrestinMenoptraLeader : CardDef :=
  fromOracle [
    "Vrestin, Menoptra Leader",
    "{X}{G}{G}{W}",
    "Legendary Creature — Alien Insect Scout",
    "0/0",
    "Flying",
    "Vrestin enters with X +1/+1 counters on it.",
    "When Vrestin enters, create X 1/1 green and white Alien Insect creature tokens with flying.",
    "Whenever you attack with one or more Insects, put a +1/+1 counter on each of them."
  ]

def weepingAngel : CardDef :=
  fromOracle [
    "Weeping Angel",
    "{1}{U}{B}",
    "Artifact Creature — Alien Angel",
    "2/2",
    "Flash",
    "First strike, vigilance",
    "Whenever an opponent casts a creature spell, this creature isn't a creature until end of turn.",
    "If this creature would deal combat damage to a creature, prevent that damage and that creature's owner shuffles it into their library."
  ]

def wibblyWobblyTimeyWimey : CardDef :=
  fromOracle [
    "Wibbly-wobbly, Timey-wimey",
    "{1}{U}",
    "Sorcery",
    "Time travel. (For each suspended card you own and each permanent you control with a time counter on it, you may add or remove a time counter.)",
    "Draw a card."
  ]

def wilfredMott : CardDef :=
  fromOracle [
    "Wilfred Mott",
    "{3}{W}",
    "Legendary Creature — Human Soldier",
    "2/4",
    "Look to the Stars — At the beginning of your upkeep, put a time counter on Wilfred Mott. Then look at the top X cards of your library, where X is the number of time counters on Wilfred Mott. You may put a nonland permanent card with mana value 3 or less from among them onto the battlefield. Put the rest on the bottom of your library in a random order."
  ]

def woundReflection : CardDef :=
  fromOracle [
    "Wound Reflection",
    "{5}{B}",
    "Enchantment",
    "At the beginning of each end step, each opponent loses life equal to the life they lost this turn. (Damage causes loss of life.)"
  ]

def yasminKhan : CardDef :=
  fromOracle [
    "Yasmin Khan",
    "{3}{R}",
    "Legendary Creature — Human Detective",
    "3/3",
    "{T}: Exile the top card of your library. Until your next end step, you may play it.",
    "Doctor's companion (You can have two commanders if the other is the Doctor.)"
  ]

def zygonInfiltrator : CardDef :=
  fromOracle [
    "Zygon Infiltrator",
    "{2}{U}",
    "Creature — Alien Shapeshifter Soldier",
    "3/2",
    "Body-print — {2}{U}: Tap another target creature and put a stun counter on it. This creature becomes a copy of that creature for as long as that creature remains tapped. Activate only as a sorcery. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

/-- Every unique playable card in *Magic: The Gathering—Doctor Who* (WHO). -/
@[irreducible, noinline] def doctorWhoCards : Array CardDef := #[
  acesBaseballBat, aceFearlessRebel, adiposeOffspring, adricMathematicalGenius,
  alistairTheBrigadier, allOfHistoryAllAtOnce, amyPond, amysHome,
  anUnearthlyChild, antarcticResearchBase, aplanMortarium, arcaneSignet,
  asForetold, ashBarrens, ashadTheLoneCyberman, astridPeth,
  atraxiWarden, autonSoldier, badWolfBay, banishToAnotherUniverse,
  barbaraWright, beastWithin, becomeThePilot, besiegedVikingVillage,
  bessieTheDoctorsRoadster, biggerOnTheInside, billPotts, blasphemousAct,
  blink, bowieBaseOne, canopyVista, canyonSlough,
  carpetOfFlowers, caughtInAParallelUniverse, celestialColonnade, chaosWarp,
  chokedEstuary, cinderGlade, cityOfDeath, cityOfTheDaleks,
  claraOswald, clockspinning, clockworkDroid, coalHillSchool,
  commandTower, commandersSphere, confessionDial, cowardKiller,
  crackInTime, creepingTarPit, crisisOfConscience, crumblingNecropolis,
  cultOfSkaro, cultivate, cursedMirror, cyberConversion,
  cybermanPatrol, cybermat, cybermenSquadron, cybership,
  dalekDrone, dalekIntensiveCare, dalekSquadron, danLewis,
  dannyPink, darkwaterCatacombs, davrosDalekCreator, dayOfDestiny,
  dayOfTheMoon, deathInHeaven, decayingTimeLoop, delete,
  desertedBeach, desolateLighthouse, dinosaursOnASpaceship, displacedDinosaurs,
  dontBlink, donnaNoble, doomsdayConfluence, dragonskullSummit,
  dreamrootCascade, drownedCatacomb, dugganPrivateDetective, ecstaticBeauty,
  ensnaredByTheMara, everybodyLives, everythingComesToDust, evolvingWilds,
  exoticOrchard, explore, exterminate, farewell,
  farseek, feedTheSwarm, fetidPools, fieryIslet,
  fiveHundredYearDiary, fixedPointInTime, flamingTyrannosaurus, flatline,
  fleshDuplicate, forebodingRuins, forest, fortifiedVillage,
  fourKnocks, fracturedIdentity, frontierBivouac, frostFairLureFish,
  frostboilSnarl, fugitiveOfTheJudoon, furycalmSnarl, gallifreyCouncilChamber,
  gallifreyFallsNoMore, gallifreyStands, gameTrail, gardensOfTranquilRepose,
  genesisOfTheDaleks, glacialFortress, grahamOBrien, graspOfFate,
  greatIntelligencesPlan, growthSpiral, hauntedRidge, heavenSent,
  herosBlade, heroesPodium, heroicIntervention, horizonCanopy,
  hotelOfFears, humanTimeLordMetaCrisis, huntedByTheFamily, ianChesterton,
  idrisSoulOfTheTardis, impendingFlux, inspiringRefrain, intoTheTimeVortex,
  iraxxaEmpressOfMars, irrigatedFarmland, island, jamieMcCrimmon,
  jennyFlint, jennyGeneratedAnomaly, joGrant, judoonEnforcers,
  k9MarkI, karvanistaLoyalLupari, kateStewart, kerblamWarehouse,
  lakeSilencio, laserScrewdriver, lastNightTogether, lavaclawReaches,
  leelaSevateemWarrior, lightningGreaves, lunarHatchling, madameVastra,
  marthaJones, meTheImmortal, memoryWorm, midnightCrusaderShuttle,
  mindStone, missy, mondassianColonyShip, mountain,
  myriadLandscape, mysticMonastery, nanogeneConversion, nardoleResourcefulCyborg,
  newNewYork, northPoleResearchBase, nyssaOfTraken, ominousCemetery,
  oodSphere, osgoodOperationDouble, outOfTime, overgrownFarmland,
  pathOfAncestry, pathToExile, periBrown, plains,
  pompeii, ponder, portTown, prairieStream,
  preordain, primeMinistersCabinetRoom, propaganda, psychicPaper,
  quantumMisalignment, rassilonTheWarPresident, regenerationsRestored, reliquaryTower,
  renegadeSilent, returnThePast, returnToDust, reverseThePolarity,
  riverOfTears, riverSong, riverSongsDiary, rmsTitanic,
  rockfallVale, roguesPassage, romanaIi, rootboundCrag,
  roryWilliams, roseTyler, rotatingFireplace, runForYourLife,
  ryanSinclair, sallySparrow, sarahJaneSmith, scatteredGroves,
  searchForTomorrow, seasideCitadel, sergeantJohnBenton, shadowbloodRidge,
  shelteredThicket, shipwreckMarsh, sibyllineSoothsayer, singingTowersOfDarillium,
  sisterhoodOfKarn, skycloudExpanse, smolderingMarsh, snuffOut,
  solRing, solemnSimulacrum, sonicScrewdriver, sontaranGeneral,
  spectroxMines, starWhale, startTheTardis, stormcageContainmentFacility,
  stormcarvedCoast, straxSontaranNurse, sunbakedCanyon, sundownPass,
  sungrassPrairie, sunkenHollow, surgeOfBrilliance, susanForeman,
  swamp, swordsToPlowshares, sycoraxCommander, talismanOfConviction,
  talismanOfCreativity, talismanOfCuriosity, talismanOfDominance, talismanOfImpulse,
  talismanOfIndulgence, talismanOfProgress, talismanOfUnity, tardis,
  tardisBay, teganJovanka, templeOfAbandon, templeOfAtropos,
  templeOfDeceit, templeOfEnlightenment, templeOfEpiphany, templeOfMalice,
  templeOfMystery, templeOfPlenty, templeOfTheFalseGod, templeOfTriumph,
  terramorphicExpanse, theBeastDeathlessPrince, theCaveOfSkulls, theCavesOfAndrozani,
  theCheetahPlanet, theCurseOfFenric, theCyberController, theDalekEmperor,
  theDayOfTheDoctor, theDiningCar, theDoctorsChildhoodBarn, theDoctorsTomb,
  theDrumMiningFacility, theEighthDoctor, theEleventhDoctor, theEleventhHour,
  theFaceOfBoe, theFifthDoctor, theFirstDoctor, theFiveDoctors,
  theFloodOfMars, theFlux, theForetoldSoldier, theFourthDoctor,
  theFugitiveDoctor, theGirlInTheFireplace, theLuxFoundationLibrary, theMasterFormedAnew,
  theMasterGallifreysEnd, theMasterMesmerist, theMasterMultiplied, theMatrixOfTime,
  theMoment, theMoonbase, theNightOfTheDoctor, theNinthDoctor,
  thePandorica, thePartingOfTheWays, thePyramidOfMars, theRani,
  theSeaDevils, theSecondDoctor, theSeventhDoctor, theSixthDoctor,
  theSoundOfDrums, theTenthDoctor, theThirdDoctor, theThirteenthDoctor,
  theToymakersTrap, theTwelfthDoctor, theValeyard, theWarDoctor,
  theWarGames, theWeddingOfRiverSong, thespiansStage, thijarianWitness,
  thinkTwice, thisIsHowItEnds, thoughtVessel, threeVisits,
  thrivingBluff, thrivingGrove, thrivingHeath, thrivingIsle,
  thrivingMoor, throesOfChaos, timeBeetle, timeLordRegeneration,
  timeReaper, timeWipe, traverseEternity, trenzaloreClocktower,
  trialOfATimeLord, truthOrConsequences, twiceUponATime, twoStreamsFacility,
  unitHeadquarters, unleashTheFlux, vashtaNerada, vineglimmerSnarl,
  vislorTurlough, vrestinMenoptraLeader, warRoom, waterloggedGrove,
  wayfarersBauble, weddingRing, weepingAngel, wibblyWobblyTimeyWimey,
  wilfredMott, woundReflection, wreckAndRebuild, yasminKhan,
  zygonInfiltrator
]

end Mtg.Engine.Catalog
