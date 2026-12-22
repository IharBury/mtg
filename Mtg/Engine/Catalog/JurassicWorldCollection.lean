import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.RealityFractureCommander

/-!
# Jurassic World Collection catalog

Oracle characteristics for every unique playable card in *Jurassic World
Collection* (REX). Each new card is defined by its official Gatherer Oracle
text, and every rules line is modeled: no card keeps a line as printed text.
Reprints already defined in earlier catalog modules are reused directly.

Source: Gatherer set `REX` (https://gatherer.wizards.com/sets/REX; 33 English
entries deduplicating to 26 unique Oracle cards: 18 new cards plus 8 reprints,
including the transforming Saga `Welcome to . . . // Jurassic Park` and the 6
reversible lands). When Scryfall does not match Gatherer, Gatherer is
authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def blueLoyalRaptor : CardDef :=
  fromOracle [
    "Blue, Loyal Raptor",
    "{2}{G}{U}",
    "Legendary Creature — Dinosaur",
    "5/4",
    "Partner with Owen Grady, Raptor Trainer (When this creature enters, target player may put Owen into their hand from their library, then shuffle.)",
    "For each kind of counter on Blue, Loyal Raptor, each other Dinosaur you control enters with a counter of that kind on it."
  ]

def compySwarm : CardDef :=
  fromOracle [
    "Compy Swarm",
    "{1}{B}{G}",
    "Creature — Dinosaur",
    "2/2",
    "At the beginning of your end step, if a creature died this turn, create a tapped token that's a copy of this creature."
  ]

def crestingMosasaurus : CardDef :=
  fromOracle [
    "Cresting Mosasaurus",
    "{6}{U}{U}",
    "Creature — Dinosaur",
    "4/8",
    "Emerge {6}{U} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When this creature enters, if you cast it, return each non-Dinosaur creature to its owner's hand."
  ]

def dinoDna : CardDef :=
  fromOracle [
    "Dino DNA",
    "{1}",
    "Artifact",
    "Imprint — {1}, {T}: Exile target creature card from a graveyard. Activate only as a sorcery.",
    "{6}: Create a token that's a copy of target creature card exiled with this artifact, except it's a 6/6 green Dinosaur creature with trample. Activate only as a sorcery."
  ]

def ellieAndAlanPaleontologists : CardDef :=
  fromOracle [
    "Ellie and Alan, Paleontologists",
    "{2}{G}{W}{U}",
    "Legendary Creature — Human Scientist",
    "2/5",
    "{T}, Exile a creature card from your graveyard: Discover X, where X is the mana value of the exiled card. Activate only as a sorcery. (Exile cards from the top of your library until you exile a nonland card with that mana value or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def grimGiganotosaurus : CardDef :=
  fromOracle [
    "Grim Giganotosaurus",
    "{5}{B}{G}",
    "Creature — Dinosaur",
    "10/10",
    "{10}{B}{G}: Monstrosity 10. This ability costs {1} less to activate for each creature with power 4 or greater your opponents control. (If this creature isn't monstrous, put ten +1/+1 counters on it and it becomes monstrous.)",
    "When this creature becomes monstrous, destroy all artifacts and creatures other than this creature."
  ]

def henryWuInGenGeneticist : CardDef :=
  fromOracle [
    "Henry Wu, InGen Geneticist",
    "{B}{G}{U}",
    "Legendary Creature — Human Scientist",
    "1/4",
    "Henry Wu and other Human creatures you control have exploit. (When a creature with exploit enters, you may sacrifice a creature.)",
    "Whenever a creature you control exploits a non-Human creature, draw a card. If the exploited creature had power 3 or greater, create a Treasure token."
  ]

def huntingVelociraptor : CardDef :=
  fromOracle [
    "Hunting Velociraptor",
    "{2}{R}",
    "Creature — Dinosaur",
    "3/2",
    "First strike",
    "Dinosaur spells you cast have prowl {2}{R}. (You may cast a spell for its prowl cost if you dealt combat damage to a player this turn with a creature with any of its creature types.)"
  ]

def ianMalcolmChaotician : CardDef :=
  fromOracle [
    "Ian Malcolm, Chaotician",
    "{1}{U}{R}",
    "Legendary Creature — Human Scientist",
    "2/2",
    "Whenever a player draws their second card each turn, that player exiles the top card of their library.",
    "During each player's turn, that player may cast a spell from among the cards they don't own exiled with Ian Malcolm, and mana of any type can be spent to cast it."
  ]

def indominusRexAlpha : CardDef :=
  fromOracle [
    "Indominus Rex, Alpha",
    "{1}{U/B}{U/B}{G}{G}",
    "Legendary Creature — Dinosaur Mutant",
    "6/6",
    "As Indominus Rex enters, discard any number of creature cards. It enters with a flying counter on it if a card discarded this way has flying. The same is true for first strike, double strike, deathtouch, hexproof, haste, indestructible, lifelink, menace, reach, trample, and vigilance.",
    "When Indominus Rex enters, draw a card for each counter on it."
  ]

def indoraptorThePerfectHybrid : CardDef :=
  fromOracle [
    "Indoraptor, the Perfect Hybrid",
    "{1}{B/G}{R}",
    "Legendary Creature — Dinosaur Mutant",
    "3/1",
    "Bloodthirst X (This creature enters with X +1/+1 counters on it, where X is the damage dealt to your opponents this turn.)",
    "Menace",
    "Enrage — Whenever Indoraptor is dealt damage, choose an opponent at random. Indoraptor deals damage equal to its power to that player unless they sacrifice a nontoken creature of their choice."
  ]

def lifeFindsAWay : CardDef :=
  fromOracle [
    "Life Finds a Way",
    "{2}{G}",
    "Enchantment",
    "Whenever a nontoken creature you control with power 4 or greater enters, populate. (Create a token that's a copy of a creature token you control.)"
  ]

def owenGradyRaptorTrainer : CardDef :=
  fromOracle [
    "Owen Grady, Raptor Trainer",
    "{1}{R}{G}",
    "Legendary Creature — Human Soldier Scientist",
    "3/2",
    "Partner with Blue, Loyal Raptor",
    "{T}: Put your choice of a reach, menace, trample, or haste counter on target Dinosaur. Activate only as a sorcery."
  ]

def permissionDenied : CardDef :=
  fromOracle [
    "Permission Denied",
    "{W}{U}",
    "Instant",
    "Counter target noncreature spell. Your opponents can't cast noncreature spells this turn."
  ]

def savageOrder : CardDef :=
  fromOracle [
    "Savage Order",
    "{2}{G}{G}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice a creature with power 4 or greater.",
    "Search your library for a Dinosaur creature card, put it onto the battlefield, then shuffle. It gains indestructible until your next turn."
  ]

def spittingDilophosaurus : CardDef :=
  fromOracle [
    "Spitting Dilophosaurus",
    "{2}{B}",
    "Creature — Dinosaur",
    "3/2",
    "Whenever this creature enters or attacks, put a -1/-1 counter on up to one target creature.",
    "Creatures your opponents control with -1/-1 counters on them can't block."
  ]

def swoopingPteranodon : CardDef :=
  fromOracle [
    "Swooping Pteranodon",
    "{3}{R}{W}",
    "Creature — Dinosaur",
    "3/3",
    "Flying, haste",
    "Whenever this creature or another Dinosaur you control with flying enters, gain control of target creature an opponent controls until end of turn. Untap that creature. It gains flying and haste until end of turn. At the beginning of the next end step, target land deals 3 damage to that creature."
  ]

def welcomeTo : CardDef :=
  fromOracle [
    "Welcome to . . .",
    "{1}{G}{G}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter.)",
    "I — For each opponent, up to one target noncreature artifact they control becomes a 0/4 Wall artifact creature with defender for as long as you control this Saga.",
    "II — Create a 3/3 green Dinosaur creature token with trample. It gains haste until end of turn.",
    "III — Destroy all Walls. Exile this Saga, then return it to the battlefield transformed under your control.",
    "//",
    "Jurassic Park",
    "Legendary Land",
    "(Transforms from Welcome to . . . .)",
    "Each Dinosaur card in your graveyard has escape. The escape cost is equal to the card's mana cost plus exile three other cards from your graveyard. (You may cast cards from your graveyard for their escape cost.)",
    "{T}: Add {G} for each Dinosaur you control."
  ]

/-- All 26 unique playable Oracle cards in *Jurassic World Collection* (REX). -/
@[irreducible, noinline] def jurassicWorldCollectionCards : Array CardDef := #[
  -- 18 new REX cards
  blueLoyalRaptor,
  compySwarm,
  crestingMosasaurus,
  dinoDna,
  ellieAndAlanPaleontologists,
  grimGiganotosaurus,
  henryWuInGenGeneticist,
  huntingVelociraptor,
  ianMalcolmChaotician,
  indominusRexAlpha,
  indoraptorThePerfectHybrid,
  lifeFindsAWay,
  owenGradyRaptorTrainer,
  permissionDenied,
  savageOrder,
  spittingDilophosaurus,
  swoopingPteranodon,
  welcomeTo,
  -- 8 reprints reused from earlier catalog modules
  dontMove,
  ravenousTyrannosaurus,
  plains,
  island,
  swamp,
  mountain,
  forest,
  commandTower
]

end Mtg.Engine.Catalog
