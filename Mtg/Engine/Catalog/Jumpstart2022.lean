import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Aetherdrift
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.Bloomburrow
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.CommanderMasters
import Mtg.Engine.Catalog.DominariaRemastered
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.Fallout
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.LordOfTheRingsTalesOfMiddleEarthCommander
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.LostCavernsOfIxalan
import Mtg.Engine.Catalog.LostCavernsOfIxalanCommander
import Mtg.Engine.Catalog.MarchOfTheMachine
import Mtg.Engine.Catalog.MarchOfTheMachineCommander
import Mtg.Engine.Catalog.MarchOfTheMachineMultiverseLegends
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Catalog.MurdersAtKarlovManor
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.PhyrexiaAllWillBeOneCommander
import Mtg.Engine.Catalog.RavnicaClueEdition
import Mtg.Engine.Catalog.RavnicaRemastered
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.ShadowsOfThePast
import Mtg.Engine.Catalog.ShadowsOverInnistradRemastered
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Catalog.WildsOfEldraineCommander

/-!
# Jumpstart 2022 catalog

Oracle characteristics for every unique playable card in *Jumpstart 2022*
(J22). Each new card is defined by its official Gatherer Oracle text, and
every rules line is modeled: no card keeps a line as printed text. Reprints
already defined in earlier catalog modules are reused directly.

Source: Gatherer set `J22` (https://gatherer.wizards.com/sets/J22; 835 English
entries deduplicating to 819 unique playable Oracle cards: 463 new cards plus
356 reprints including the 5 basic lands). When Scryfall does not match
Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def acrobaticManeuver : CardDef :=
  fromOracle [
    "Acrobatic Maneuver",
    "{2}{W}",
    "Instant",
    "Exile target creature you control, then return that card to the battlefield under its owner's control.",
    "Draw a card."
  ]

def actOnImpulse : CardDef :=
  fromOracle [
    "Act on Impulse",
    "{2}{R}",
    "Sorcery",
    "Exile the top three cards of your library. Until end of turn, you may play those cards. (If you cast a spell this way, you still pay its costs. You can play a land this way only if you have an available land play remaining.)"
  ]

def aerialModification : CardDef :=
  fromOracle [
    "Aerial Modification",
    "{4}{W}",
    "Enchantment — Aura",
    "Enchant creature or Vehicle",
    "As long as enchanted permanent is a Vehicle, it's a creature in addition to its other types.",
    "Enchanted creature gets +2/+2 and has flying."
  ]

def aeronautTinkerer : CardDef :=
  fromOracle [
    "Aeronaut Tinkerer",
    "{2}{U}",
    "Creature — Human Artificer",
    "2/3",
    "This creature has flying as long as you control an artifact. (It can't be blocked except by creatures with flying or reach.)"
  ]

def aethershieldArtificer : CardDef :=
  fromOracle [
    "Aethershield Artificer",
    "{3}{W}",
    "Creature — Dwarf Artificer",
    "3/3",
    "At the beginning of combat on your turn, target artifact creature you control gets +2/+2 and gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def aftershock : CardDef :=
  fromOracle [
    "Aftershock",
    "{2}{R}{R}",
    "Sorcery",
    "Destroy target artifact, creature, or land. Aftershock deals 3 damage to you."
  ]

def agrusKosEternalSoldier : CardDef :=
  fromOracle [
    "Agrus Kos, Eternal Soldier",
    "{3}{W}",
    "Legendary Creature — Spirit Soldier",
    "3/4",
    "Vigilance",
    "Whenever Agrus Kos becomes the target of an ability that targets only it, you may pay {1}{R/W}. If you do, copy that ability for each other creature you control that ability could target. Each copy targets a different one of those creatures. ({R/W} can be paid with either {R} or {W}.)"
  ]

def ajaniStrengthOfThePride : CardDef :=
  fromOracle [
    "Ajani, Strength of the Pride",
    "{2}{W}{W}",
    "Legendary Planeswalker — Ajani",
    "Loyalty: 5",
    "+1: You gain life equal to the number of creatures you control plus the number of planeswalkers you control.",
    "−2: Create a 2/2 white Cat Soldier creature token named Ajani's Pridemate with \"Whenever you gain life, put a +1/+1 counter on this token.\"",
    "0: If you have at least 15 life more than your starting life total, exile Ajani and each artifact and creature your opponents control."
  ]

def alchemistsVial : CardDef :=
  fromOracle [
    "Alchemist's Vial",
    "{2}",
    "Artifact",
    "When this artifact enters, draw a card.",
    "{1}, {T}, Sacrifice this artifact: Target creature can't attack or block this turn."
  ]

def alleyStrangler : CardDef :=
  fromOracle [
    "Alley Strangler",
    "{2}{B}",
    "Creature — Aetherborn Rogue",
    "2/3",
    "Menace"
  ]

def alseidOfLifesBounty : CardDef :=
  fromOracle [
    "Alseid of Life's Bounty",
    "{W}",
    "Enchantment Creature — Nymph",
    "1/1",
    "Lifelink",
    "{1}, Sacrifice this creature: Target creature or enchantment you control gains protection from the color of your choice until end of turn."
  ]

def amoeboidChangeling : CardDef :=
  fromOracle [
    "Amoeboid Changeling",
    "{1}{U}",
    "Creature — Shapeshifter",
    "1/1",
    "Changeling (This card is every creature type.)",
    "{T}: Target creature gains all creature types until end of turn.",
    "{T}: Target creature loses all creature types until end of turn."
  ]

def anchorToTheAether : CardDef :=
  fromOracle [
    "Anchor to the Aether",
    "{2}{U}",
    "Sorcery",
    "Put target creature on top of its owner's library. Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def ancientCraving : CardDef :=
  fromOracle [
    "Ancient Craving",
    "{3}{B}",
    "Sorcery",
    "You draw three cards and you lose 3 life."
  ]

def angelicPage : CardDef :=
  fromOracle [
    "Angelic Page",
    "{1}{W}",
    "Creature — Angel Spirit",
    "1/1",
    "Flying",
    "{T}: Target attacking or blocking creature gets +1/+1 until end of turn."
  ]

def angelicProtector : CardDef :=
  fromOracle [
    "Angelic Protector",
    "{3}{W}",
    "Creature — Angel",
    "2/2",
    "Flying",
    "Whenever this creature becomes the target of a spell or ability, this creature gets +0/+3 until end of turn."
  ]

def anointerOfValor : CardDef :=
  fromOracle [
    "Anointer of Valor",
    "{5}{W}",
    "Creature — Angel",
    "3/5",
    "Flying",
    "Whenever a creature attacks, you may pay {3}. When you do, put a +1/+1 counter on that creature."
  ]

def aquaticIncursion : CardDef :=
  fromOracle [
    "Aquatic Incursion",
    "{3}{U}",
    "Enchantment",
    "When this enchantment enters, create two 1/1 blue Merfolk creature tokens with hexproof. (They can't be the targets of spells or abilities your opponents control.)",
    "{3}{U}: Target Merfolk can't be blocked this turn."
  ]

def aradaraExpress : CardDef :=
  fromOracle [
    "Aradara Express",
    "{5}",
    "Artifact — Vehicle",
    "8/6",
    "Menace",
    "Crew 4 (Tap any number of creatures you control with total power 4 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def archonOfJustice : CardDef :=
  fromOracle [
    "Archon of Justice",
    "{3}{W}{W}",
    "Creature — Archon",
    "4/4",
    "Flying",
    "When this creature dies, exile target permanent."
  ]

def ardozCobblerOfWar : CardDef :=
  fromOracle [
    "Ardoz, Cobbler of War",
    "{1}{R}",
    "Legendary Creature — Goblin Shaman",
    "1/1",
    "Haste",
    "Whenever Ardoz or another creature you control enters, that creature gets +2/+0 until end of turn.",
    "{3}{R}: Create a 1/1 red Goblin creature token with haste. Activate only as a sorcery."
  ]

def arlinnVoiceOfThePack : CardDef :=
  fromOracle [
    "Arlinn, Voice of the Pack",
    "{4}{G}{G}",
    "Legendary Planeswalker — Arlinn",
    "Loyalty: 7",
    "Each creature you control that's a Wolf or a Werewolf enters with an additional +1/+1 counter on it.",
    "−2: Create a 2/2 green Wolf creature token."
  ]

def armsDealer : CardDef :=
  fromOracle [
    "Arms Dealer",
    "{2}{R}",
    "Creature — Goblin Rogue",
    "1/1",
    "{1}{R}, Sacrifice a Goblin: This creature deals 4 damage to target creature."
  ]

def arrest : CardDef :=
  fromOracle [
    "Arrest",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't attack or block, and its activated abilities can't be activated."
  ]

def artificersEpiphany : CardDef :=
  fromOracle [
    "Artificer's Epiphany",
    "{2}{U}",
    "Instant",
    "Draw two cards. If you control no artifacts, discard a card."
  ]

def assemblyWorker : CardDef :=
  fromOracle [
    "Assembly-Worker",
    "{3}",
    "Artifact Creature — Assembly-Worker",
    "2/2",
    "{T}: Target Assembly-Worker creature gets +1/+1 until end of turn."
  ]

def attendedHealer : CardDef :=
  fromOracle [
    "Attended Healer",
    "{3}{W}",
    "Creature — Kor Cleric",
    "2/3",
    "Whenever you gain life for the first time each turn, create a 1/1 white Cat creature token.",
    "{2}{W}: Another target Cleric gains lifelink until end of turn."
  ]

def auguryOwl : CardDef :=
  fromOracle [
    "Augury Owl",
    "{1}{U}",
    "Creature — Bird",
    "1/1",
    "Flying",
    "When this creature enters, scry 3. (Look at the top three cards of your library, then put any number of them on the bottom and the rest on top in any order.)"
  ]

def auntieBlyteBadInfluence : CardDef :=
  fromOracle [
    "Auntie Blyte, Bad Influence",
    "{2}{R}",
    "Legendary Creature — Devil Advisor",
    "2/2",
    "Flying",
    "Whenever a source you control deals damage to you, put that many +1/+1 counters on Auntie Blyte.",
    "{1}{R}, {T}, Remove X +1/+1 counters from Auntie Blyte: It deals X damage to any target."
  ]

def avalancheCaller : CardDef :=
  fromOracle [
    "Avalanche Caller",
    "{1}{U}",
    "Snow Creature — Human Wizard",
    "1/3",
    "{2}: Target snow land you control becomes a 4/4 Elemental creature with hexproof and haste until end of turn. It's still a land. (A creature with hexproof can't be the target of spells or abilities your opponents control.)"
  ]

def aviationPioneer : CardDef :=
  fromOracle [
    "Aviation Pioneer",
    "{2}{U}",
    "Creature — Human Artificer",
    "1/2",
    "When this creature enters, create a 1/1 colorless Thopter artifact creature token with flying."
  ]

def bagOfHolding : CardDef :=
  fromOracle [
    "Bag of Holding",
    "{1}",
    "Artifact",
    "Whenever you discard a card, exile that card from your graveyard.",
    "{2}, {T}: Draw a card, then discard a card.",
    "{4}, {T}, Sacrifice this artifact: Return all cards exiled with this artifact to their owner's hand."
  ]

def banefire : CardDef :=
  fromOracle [
    "Banefire",
    "{X}{R}",
    "Sorcery",
    "Banefire deals X damage to any target.",
    "If X is 5 or more, this spell can't be countered and the damage can't be prevented."
  ]

def barrageOgre : CardDef :=
  fromOracle [
    "Barrage Ogre",
    "{3}{R}{R}",
    "Creature — Ogre Warrior",
    "3/3",
    "{T}, Sacrifice an artifact: This creature deals 2 damage to any target."
  ]

def barrinTolarianArchmage : CardDef :=
  fromOracle [
    "Barrin, Tolarian Archmage",
    "{1}{U}{U}",
    "Legendary Creature — Human Wizard",
    "2/2",
    "When Barrin enters, return up to one other target creature or planeswalker to its owner's hand.",
    "At the beginning of your end step, if a permanent was put into your hand from the battlefield this turn, draw a card."
  ]

def battleSquadron : CardDef :=
  fromOracle [
    "Battle Squadron",
    "{3}{R}{R}",
    "Creature — Goblin",
    "*/*",
    "Flying",
    "Battle Squadron's power and toughness are each equal to the number of creatures you control."
  ]

def benalishHonorGuard : CardDef :=
  fromOracle [
    "Benalish Honor Guard",
    "{1}{W}",
    "Creature — Human Knight",
    "2/2",
    "This creature gets +1/+0 for each legendary creature you control."
  ]

def bergStrider : CardDef :=
  fromOracle [
    "Berg Strider",
    "{4}{U}",
    "Snow Creature — Giant Wizard",
    "4/4",
    "When this creature enters, tap target artifact or creature an opponent controls. If {S} was spent to cast this spell, that permanent doesn't untap during its controller's next untap step. ({S} is mana from a snow source.)"
  ]

def biblioplexKraken : CardDef :=
  fromOracle [
    "Biblioplex Kraken",
    "{4}{U}",
    "Creature — Kraken",
    "4/5",
    "When this creature enters, scry 3. (Look at the top three cards of your library, then put any number of them on the bottom and the rest on top in any order.)",
    "Whenever this creature attacks, you may return another creature you control to its owner's hand. If you do, this creature can't be blocked this turn."
  ]

def blackCat : CardDef :=
  fromOracle [
    "Black Cat",
    "{1}{B}",
    "Creature — Zombie Cat",
    "1/1",
    "When this creature dies, target opponent discards a card at random."
  ]

def blaze : CardDef :=
  fromOracle [
    "Blaze",
    "{X}{R}",
    "Sorcery",
    "Blaze deals X damage to any target."
  ]

def blessedDefiance : CardDef :=
  fromOracle [
    "Blessed Defiance",
    "{W}",
    "Instant",
    "Target creature you control gets +2/+0 and gains lifelink until end of turn. When that creature dies this turn, create a 1/1 white Spirit creature token with flying."
  ]

def blessedSanctuary : CardDef :=
  fromOracle [
    "Blessed Sanctuary",
    "{3}{W}{W}",
    "Enchantment",
    "Prevent all noncombat damage that would be dealt to you and creatures you control.",
    "Whenever a nontoken creature you control enters, create a 2/2 white Unicorn creature token."
  ]

def blessedSpirits : CardDef :=
  fromOracle [
    "Blessed Spirits",
    "{2}{W}",
    "Creature — Spirit",
    "2/2",
    "Flying",
    "Whenever you cast an enchantment spell, put a +1/+1 counter on this creature."
  ]

def blightKeeper : CardDef :=
  fromOracle [
    "Blight Keeper",
    "{B}",
    "Creature — Bat Imp",
    "1/1",
    "Flying",
    "{7}{B}, {T}, Sacrifice this creature: Target opponent loses 4 life and you gain 4 life."
  ]

def blightedFen : CardDef :=
  fromOracle [
    "Blighted Fen",
    "Land",
    "{T}: Add {C}.",
    "{4}{B}, {T}, Sacrifice this land: Target opponent sacrifices a creature of their choice."
  ]

def blisterpod : CardDef :=
  fromOracle [
    "Blisterpod",
    "{G}",
    "Creature — Eldrazi Drone",
    "1/1",
    "Devoid (This card has no color.)",
    "When this creature dies, create a 1/1 colorless Eldrazi Scion creature token. It has \"Sacrifice this token: Add {C}.\""
  ]

def blisterspitGremlin : CardDef :=
  fromOracle [
    "Blisterspit Gremlin",
    "{R}",
    "Creature — Gremlin",
    "1/1",
    "{1}, {T}: This creature deals 1 damage to each opponent.",
    "Whenever you cast a noncreature spell, untap this creature."
  ]

def bloodPrice : CardDef :=
  fromOracle [
    "Blood Price",
    "{3}{B}",
    "Sorcery",
    "Look at the top four cards of your library. Put two of them into your hand and the rest on the bottom of your library in any order. You lose 2 life."
  ]

def bloodbondVampire : CardDef :=
  fromOracle [
    "Bloodbond Vampire",
    "{2}{B}{B}",
    "Creature — Vampire Shaman Ally",
    "3/3",
    "Whenever you gain life, put a +1/+1 counter on this creature."
  ]

def bloodhazeWolverine : CardDef :=
  fromOracle [
    "Bloodhaze Wolverine",
    "{1}{R}",
    "Creature — Wolverine",
    "2/1",
    "Whenever you draw your second card each turn, this creature gets +1/+1 and gains first strike until end of turn."
  ]

def bogardanDragonheart : CardDef :=
  fromOracle [
    "Bogardan Dragonheart",
    "{2}{R}",
    "Creature — Human Shaman",
    "2/2",
    "Sacrifice another creature: Until end of turn, this creature becomes a Dragon with base power and toughness 4/4, flying, and haste."
  ]

def boltHound : CardDef :=
  fromOracle [
    "Bolt Hound",
    "{2}{R}",
    "Creature — Elemental Dog",
    "2/2",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)",
    "Whenever this creature attacks, other creatures you control get +1/+0 until end of turn."
  ]

def bonePicker : CardDef :=
  fromOracle [
    "Bone Picker",
    "{3}{B}",
    "Creature — Bird",
    "3/2",
    "This spell costs {3} less to cast if a creature died this turn.",
    "Flying, deathtouch"
  ]

def borderlandMarauder : CardDef :=
  fromOracle [
    "Borderland Marauder",
    "{1}{R}",
    "Creature — Human Warrior",
    "1/2",
    "Whenever this creature attacks, it gets +2/+0 until end of turn."
  ]

def boundingWolf : CardDef :=
  fromOracle [
    "Bounding Wolf",
    "{2}{G}",
    "Creature — Wolf",
    "3/2",
    "Flash",
    "Reach"
  ]

def brazenCannonade : CardDef :=
  fromOracle [
    "Brazen Cannonade",
    "{3}{R}",
    "Enchantment",
    "Whenever an attacking creature you control dies, this enchantment deals 2 damage to each opponent.",
    "Raid — At the beginning of each of your postcombat main phases, if you attacked this turn, exile the top card of your library. Until end of combat on your next turn, you may play that card."
  ]

def brazenFreebooter : CardDef :=
  fromOracle [
    "Brazen Freebooter",
    "{3}{R}",
    "Creature — Human Pirate",
    "3/3",
    "When this creature enters, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def brazenWolves : CardDef :=
  fromOracle [
    "Brazen Wolves",
    "{2}{R}",
    "Creature — Wolf",
    "2/3",
    "Whenever this creature attacks, it gets +2/+0 until end of turn."
  ]

def briarpackAlpha : CardDef :=
  fromOracle [
    "Briarpack Alpha",
    "{3}{G}",
    "Creature — Wolf",
    "3/3",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "When this creature enters, target creature gets +2/+2 until end of turn."
  ]

def bringToTrial : CardDef :=
  fromOracle [
    "Bring to Trial",
    "{2}{W}",
    "Sorcery",
    "Exile target creature with power 4 or greater."
  ]

def bristlingBoar : CardDef :=
  fromOracle [
    "Bristling Boar",
    "{3}{G}",
    "Creature — Boar",
    "4/3",
    "This creature can't be blocked by more than one creature."
  ]

def brokenBond : CardDef :=
  fromOracle [
    "Broken Bond",
    "{1}{G}",
    "Sorcery",
    "Destroy target artifact or enchantment. You may put a land card from your hand onto the battlefield."
  ]

def broodMonitor : CardDef :=
  fromOracle [
    "Brood Monitor",
    "{4}{G}{G}",
    "Creature — Eldrazi Drone",
    "3/3",
    "Devoid (This card has no color.)",
    "When this creature enters, create three 1/1 colorless Eldrazi Scion creature tokens. They have \"Sacrifice this token: Add {C}.\""
  ]

def builtToLast : CardDef :=
  fromOracle [
    "Built to Last",
    "{W}",
    "Instant",
    "Target creature gets +2/+2 until end of turn. If it's an artifact creature, it gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def catalystElemental : CardDef :=
  fromOracle [
    "Catalyst Elemental",
    "{2}{R}",
    "Creature — Elemental",
    "2/2",
    "Sacrifice this creature: Add {R}{R}."
  ]

def caughtInTheBrights : CardDef :=
  fromOracle [
    "Caught in the Brights",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't attack or block.",
    "When a Vehicle you control attacks, exile enchanted creature."
  ]

def causticCaterpillar : CardDef :=
  fromOracle [
    "Caustic Caterpillar",
    "{G}",
    "Creature — Insect",
    "1/1",
    "{1}{G}, Sacrifice this creature: Destroy target artifact or enchantment."
  ]

def cavalryDrillmaster : CardDef :=
  fromOracle [
    "Cavalry Drillmaster",
    "{1}{W}",
    "Creature — Human Knight",
    "2/1",
    "When this creature enters, target creature gets +2/+0 and gains first strike until end of turn. (It deals combat damage before creatures without first strike.)"
  ]

def cellarDoor : CardDef :=
  fromOracle [
    "Cellar Door",
    "{2}",
    "Artifact",
    "{3}, {T}: Target player puts the bottom card of their library into their graveyard. If it's a creature card, you create a 2/2 black Zombie creature token."
  ]

def chandraFlamesFury : CardDef :=
  fromOracle [
    "Chandra, Flame's Fury",
    "{4}{R}{R}",
    "Legendary Planeswalker — Chandra",
    "Loyalty: 4",
    "+1: Chandra deals 2 damage to any target.",
    "−2: Chandra deals 4 damage to target creature and 2 damage to that creature's controller.",
    "−8: Chandra deals 10 damage to target player and each creature that player controls."
  ]

def chandrasMagmutt : CardDef :=
  fromOracle [
    "Chandra's Magmutt",
    "{1}{R}",
    "Creature — Elemental Dog",
    "2/2",
    "{T}: This creature deals 1 damage to target player or planeswalker."
  ]

def chandrasPyreling : CardDef :=
  fromOracle [
    "Chandra's Pyreling",
    "{1}{R}",
    "Creature — Elemental Lizard",
    "1/3",
    "Whenever a source you control deals noncombat damage to an opponent, this creature gets +1/+0 and gains double strike until end of turn. (It deals both first-strike and regular combat damage.)"
  ]

def chandrasPyrohelix : CardDef :=
  fromOracle [
    "Chandra's Pyrohelix",
    "{1}{R}",
    "Instant",
    "Chandra's Pyrohelix deals 2 damage divided as you choose among one or two targets."
  ]

def chillerpillar : CardDef :=
  fromOracle [
    "Chillerpillar",
    "{3}{U}",
    "Snow Creature — Insect",
    "3/3",
    "{4}{S}{S}: Monstrosity 2. (If this creature isn't monstrous, put two +1/+1 counters on it and it becomes monstrous. {S} can be paid with one mana from a snow source.)",
    "As long as this creature is monstrous, it has flying."
  ]

def chitteringRats : CardDef :=
  fromOracle [
    "Chittering Rats",
    "{1}{B}{B}",
    "Creature — Rat",
    "2/2",
    "When this creature enters, target opponent puts a card from their hand on top of their library."
  ]

def clockworkHydra : CardDef :=
  fromOracle [
    "Clockwork Hydra",
    "{5}",
    "Artifact Creature — Hydra",
    "0/0",
    "This creature enters with four +1/+1 counters on it.",
    "Whenever this creature attacks or blocks, remove a +1/+1 counter from it. If you do, it deals 1 damage to any target.",
    "{T}: Put a +1/+1 counter on this creature."
  ]

def coalbornEntity : CardDef :=
  fromOracle [
    "Coalborn Entity",
    "{4}{R}",
    "Creature — Elemental",
    "4/4",
    "{2}{R}: This creature deals 1 damage to target creature token, player, or planeswalker."
  ]

def coalhaulerSwine : CardDef :=
  fromOracle [
    "Coalhauler Swine",
    "{4}{R}{R}",
    "Creature — Boar Beast",
    "4/4",
    "Whenever this creature is dealt damage, it deals that much damage to each player."
  ]

def cogworkAssembler : CardDef :=
  fromOracle [
    "Cogwork Assembler",
    "{3}",
    "Artifact Creature — Assembly-Worker",
    "2/3",
    "{7}: Create a token that's a copy of target artifact. That token gains haste. Exile it at the beginning of the next end step."
  ]

def coldsteelHeart : CardDef :=
  fromOracle [
    "Coldsteel Heart",
    "{2}",
    "Snow Artifact",
    "This artifact enters tapped.",
    "As this artifact enters, choose a color.",
    "{T}: Add one mana of the chosen color."
  ]

def combatProfessor : CardDef :=
  fromOracle [
    "Combat Professor",
    "{3}{W}",
    "Creature — Bird Cleric",
    "2/3",
    "Flying",
    "At the beginning of combat on your turn, target creature you control gets +1/+0 and gains vigilance until end of turn."
  ]

def condescend : CardDef :=
  fromOracle [
    "Condescend",
    "{X}{U}",
    "Instant",
    "Counter target spell unless its controller pays {X}. Scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)"
  ]

def conductorOfCacophony : CardDef :=
  fromOracle [
    "Conductor of Cacophony",
    "{3}{B}",
    "Creature — Demon",
    "2/1",
    "This creature enters with two +1/+1 counters on it.",
    "{B}, Remove a +1/+1 counter from this creature: It deals 1 damage to each other creature and each player."
  ]

def coneOfFlame : CardDef :=
  fromOracle [
    "Cone of Flame",
    "{3}{R}{R}",
    "Sorcery",
    "Cone of Flame deals 1 damage to any target, 2 damage to another target, and 3 damage to a third target."
  ]

def consignToThePit : CardDef :=
  fromOracle [
    "Consign to the Pit",
    "{5}{B}",
    "Sorcery",
    "Destroy target creature. Consign to the Pit deals 2 damage to that creature's controller."
  ]

def crashingTide : CardDef :=
  fromOracle [
    "Crashing Tide",
    "{2}{U}",
    "Sorcery",
    "This spell has flash as long as you control a Merfolk.",
    "Return target creature to its owner's hand.",
    "Draw a card."
  ]

def creeperhulk : CardDef :=
  fromOracle [
    "Creeperhulk",
    "{3}{G}{G}",
    "Creature — Plant Elemental",
    "5/5",
    "Trample",
    "{1}{G}: Until end of turn, target creature you control has base power and toughness 5/5 and gains trample."
  ]

def cripplingChill : CardDef :=
  fromOracle [
    "Crippling Chill",
    "{2}{U}",
    "Instant",
    "Tap target creature. It doesn't untap during its controller's next untap step.",
    "Draw a card."
  ]

def cruelSadist : CardDef :=
  fromOracle [
    "Cruel Sadist",
    "{B}",
    "Creature — Human Assassin",
    "1/1",
    "{B}, {T}, Pay 1 life: Put a +1/+1 counter on this creature.",
    "{2}{B}, {T}, Remove X +1/+1 counters from this creature: It deals X damage to target creature."
  ]

def cryptRats : CardDef :=
  fromOracle [
    "Crypt Rats",
    "{2}{B}",
    "Creature — Rat",
    "1/1",
    "{X}: This creature deals X damage to each creature and each player. Spend only black mana on X."
  ]

def danceWithDevils : CardDef :=
  fromOracle [
    "Dance with Devils",
    "{3}{R}",
    "Instant",
    "Create two 1/1 red Devil creature tokens. They have \"When this token dies, it deals 1 damage to any target.\""
  ]

def daringPiracy : CardDef :=
  fromOracle [
    "Daring Piracy",
    "{2}{R}",
    "Enchantment",
    "At the beginning of combat on your turn, create a 1/1 red Pirate creature token with menace and haste. Exile it at the beginning of the next end step."
  ]

def dawningAngel : CardDef :=
  fromOracle [
    "Dawning Angel",
    "{4}{W}",
    "Creature — Angel",
    "3/2",
    "Flying",
    "When this creature enters, you gain 4 life."
  ]

def daybreakCharger : CardDef :=
  fromOracle [
    "Daybreak Charger",
    "{1}{W}",
    "Creature — Unicorn",
    "3/1",
    "When this creature enters, target creature gets +2/+0 until end of turn."
  ]

def deadbridgeGoliath : CardDef :=
  fromOracle [
    "Deadbridge Goliath",
    "{2}{G}{G}",
    "Creature — Insect",
    "5/5",
    "Scavenge {4}{G}{G} ({4}{G}{G}, Exile this card from your graveyard: Put a number of +1/+1 counters equal to this card's power on target creature. Scavenge only as a sorcery.)"
  ]

def deathWind : CardDef :=
  fromOracle [
    "Death Wind",
    "{X}{B}",
    "Instant",
    "Target creature gets -X/-X until end of turn."
  ]

def deathbloomThallid : CardDef :=
  fromOracle [
    "Deathbloom Thallid",
    "{2}{B}",
    "Creature — Fungus",
    "3/2",
    "When this creature dies, create a 1/1 green Saproling creature token."
  ]

def deathbringerRegent : CardDef :=
  fromOracle [
    "Deathbringer Regent",
    "{5}{B}{B}",
    "Creature — Dragon",
    "5/6",
    "Flying",
    "When this creature enters, if you cast it from your hand and there are five or more other creatures on the battlefield, destroy all other creatures."
  ]

def declareDominance : CardDef :=
  fromOracle [
    "Declare Dominance",
    "{3}{G}{G}",
    "Sorcery",
    "Target creature gets +3/+3 until end of turn. All creatures able to block it this turn do so."
  ]

def deemWorthy : CardDef :=
  fromOracle [
    "Deem Worthy",
    "{4}{R}",
    "Instant",
    "Deem Worthy deals 7 damage to target creature.",
    "Cycling {3}{R} ({3}{R}, Discard this card: Draw a card.)",
    "When you cycle this card, you may have it deal 2 damage to target creature."
  ]

def demonOfCatastrophes : CardDef :=
  fromOracle [
    "Demon of Catastrophes",
    "{2}{B}{B}",
    "Creature — Demon",
    "6/6",
    "As an additional cost to cast this spell, sacrifice a creature.",
    "Flying, trample"
  ]

def demonicGifts : CardDef :=
  fromOracle [
    "Demonic Gifts",
    "{1}{B}",
    "Instant",
    "Until end of turn, target creature gets +2/+0 and gains \"When this creature dies, return it to the battlefield under its owner's control.\""
  ]

def demonsGrasp : CardDef :=
  fromOracle [
    "Demon's Grasp",
    "{4}{B}",
    "Sorcery",
    "Target creature gets -5/-5 until end of turn."
  ]

def destructiveTampering : CardDef :=
  fromOracle [
    "Destructive Tampering",
    "{2}{R}",
    "Sorcery",
    "Choose one —",
    "• Destroy target artifact.",
    "• Creatures without flying can't block this turn."
  ]

def diabolicEdict : CardDef :=
  fromOracle [
    "Diabolic Edict",
    "{1}{B}",
    "Instant",
    "Target player sacrifices a creature of their choice."
  ]

def discipleOfPerdition : CardDef :=
  fromOracle [
    "Disciple of Perdition",
    "{1}{B}",
    "Creature — Human Warlock",
    "1/3",
    "When this creature dies, choose one. If you have exactly 13 life, you may choose both instead.",
    "• You draw a card and you lose 1 life.",
    "• Exile target opponent's graveyard. That player loses 1 life."
  ]

def dismiss : CardDef :=
  fromOracle [
    "Dismiss",
    "{2}{U}{U}",
    "Instant",
    "Counter target spell.",
    "Draw a card."
  ]

def divineVerdict : CardDef :=
  fromOracle [
    "Divine Verdict",
    "{3}{W}",
    "Instant",
    "Destroy target attacking or blocking creature."
  ]

def djinnOfWishes : CardDef :=
  fromOracle [
    "Djinn of Wishes",
    "{3}{U}{U}",
    "Creature — Djinn",
    "4/4",
    "Flying",
    "This creature enters with three wish counters on it.",
    "{2}{U}{U}, Remove a wish counter from this creature: Reveal the top card of your library. You may play that card without paying its mana cost. If you don't, exile it."
  ]

def domesticatedHydra : CardDef :=
  fromOracle [
    "Domesticated Hydra",
    "{2}{G}{G}",
    "Creature — Hydra",
    "3/3",
    "{X}{G}{G}{G}: Monstrosity X. (If this creature isn't monstrous, put X +1/+1 counters on it and it becomes monstrous.)",
    "As long as this creature is monstrous, it has trample."
  ]

def dragonEgg : CardDef :=
  fromOracle [
    "Dragon Egg",
    "{2}{R}",
    "Creature — Dragon Egg",
    "0/2",
    "Defender",
    "When this creature dies, create a 2/2 red Dragon creature token with flying and \"{R}: This token gets +1/+0 until end of turn.\""
  ]

def drannithStinger : CardDef :=
  fromOracle [
    "Drannith Stinger",
    "{1}{R}",
    "Creature — Human Wizard",
    "2/2",
    "Whenever you cycle another card, this creature deals 1 damage to each opponent.",
    "Cycling {1} ({1}, Discard this card: Draw a card.)"
  ]

def dreadPresence : CardDef :=
  fromOracle [
    "Dread Presence",
    "{3}{B}",
    "Creature — Nightmare",
    "3/3",
    "Whenever a Swamp you control enters, choose one —",
    "• You draw a card and you lose 1 life.",
    "• This creature deals 2 damage to any target and you gain 2 life."
  ]

def dreadRider : CardDef :=
  fromOracle [
    "Dread Rider",
    "{5}{B}",
    "Creature — Spirit Knight",
    "3/7",
    "{1}{B}, {T}, Exile a creature card from your graveyard: Target opponent loses 3 life."
  ]

def dreadSlaver : CardDef :=
  fromOracle [
    "Dread Slaver",
    "{3}{B}{B}",
    "Creature — Zombie Horror",
    "3/5",
    "Whenever a creature dealt damage by this creature this turn dies, return it to the battlefield under your control. That creature is a black Zombie in addition to its other colors and types."
  ]

def duneBeetle : CardDef :=
  fromOracle [
    "Dune Beetle",
    "{1}{B}",
    "Creature — Insect",
    "1/4"
  ]

def dutifulReplicator : CardDef :=
  fromOracle [
    "Dutiful Replicator",
    "{3}",
    "Artifact Creature — Assembly-Worker",
    "3/2",
    "When this creature enters, you may pay {1}. When you do, create a token that's a copy of target token you control not named Dutiful Replicator."
  ]

def edificeOfAuthority : CardDef :=
  fromOracle [
    "Edifice of Authority",
    "{3}",
    "Artifact",
    "{1}, {T}: Target creature can't attack this turn. Put a brick counter on this artifact.",
    "{1}, {T}: Until your next turn, target creature can't attack or block and its activated abilities can't be activated. Activate only if there are three or more brick counters on this artifact."
  ]

def eidolonOfRhetoric : CardDef :=
  fromOracle [
    "Eidolon of Rhetoric",
    "{2}{W}",
    "Enchantment Creature — Spirit",
    "1/4",
    "Each player can't cast more than one spell each turn."
  ]

def elderleafMentor : CardDef :=
  fromOracle [
    "Elderleaf Mentor",
    "{3}{G}",
    "Creature — Elf Warrior",
    "3/2",
    "When this creature enters, create a 1/1 green Elf Warrior creature token."
  ]

def electrify : CardDef :=
  fromOracle [
    "Electrify",
    "{3}{R}",
    "Instant",
    "Electrify deals 4 damage to target creature."
  ]

def eliteInstructor : CardDef :=
  fromOracle [
    "Elite Instructor",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/2",
    "When this creature enters, draw a card, then discard a card."
  ]

def elvenBow : CardDef :=
  fromOracle [
    "Elven Bow",
    "{G}",
    "Artifact — Equipment",
    "When this Equipment enters, you may pay {2}. If you do, create a 1/1 green Elf Warrior creature token, then attach this Equipment to it.",
    "Equipped creature gets +1/+2 and has reach.",
    "Equip {3}"
  ]

def emancipationAngel : CardDef :=
  fromOracle [
    "Emancipation Angel",
    "{1}{W}{W}",
    "Creature — Angel",
    "3/3",
    "Flying",
    "When this creature enters, return a permanent you control to its owner's hand."
  ]

def emielTheBlessed : CardDef :=
  fromOracle [
    "Emiel the Blessed",
    "{2}{W}{W}",
    "Legendary Creature — Unicorn",
    "4/4",
    "{3}: Exile another target creature you control, then return it to the battlefield under its owner's control.",
    "Whenever another creature you control enters, you may pay {G/W}. If you do, put a +1/+1 counter on it. If it's a Unicorn, put two +1/+1 counters on it instead. ({G/W} can be paid with either {G} or {W}.)"
  ]

def engulfingSlagwurm : CardDef :=
  fromOracle [
    "Engulfing Slagwurm",
    "{5}{G}{G}",
    "Creature — Wurm",
    "7/7",
    "Whenever this creature blocks or becomes blocked by a creature, destroy that creature. You gain life equal to that creature's toughness."
  ]

def enlarge : CardDef :=
  fromOracle [
    "Enlarge",
    "{3}{G}{G}",
    "Sorcery",
    "Target creature gets +7/+7 and gains trample until end of turn. It must be blocked this turn if able. (A creature with trample can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def eternitySnare : CardDef :=
  fromOracle [
    "Eternity Snare",
    "{5}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, draw a card.",
    "Enchanted creature doesn't untap during its controller's untap step."
  ]

def eviscerate : CardDef :=
  fromOracle [
    "Eviscerate",
    "{3}{B}",
    "Sorcery",
    "Destroy target creature."
  ]

def eyekite : CardDef :=
  fromOracle [
    "Eyekite",
    "{1}{U}",
    "Creature — Drake",
    "1/2",
    "Flying",
    "This creature gets +2/+0 as long as you've drawn two or more cards this turn."
  ]

def feastOfBlood : CardDef :=
  fromOracle [
    "Feast of Blood",
    "{1}{B}",
    "Sorcery",
    "Cast this spell only if you control two or more Vampires.",
    "Destroy target creature. You gain 4 life."
  ]

def feastOnTheFallen : CardDef :=
  fromOracle [
    "Feast on the Fallen",
    "{2}{B}",
    "Enchantment",
    "At the beginning of each upkeep, if an opponent lost life last turn, put a +1/+1 counter on target creature you control."
  ]

def feedThePack : CardDef :=
  fromOracle [
    "Feed the Pack",
    "{5}{G}",
    "Enchantment",
    "At the beginning of your end step, you may sacrifice a nontoken creature. If you do, create X 2/2 green Wolf creature tokens, where X is the sacrificed creature's toughness."
  ]

def feralHydra : CardDef :=
  fromOracle [
    "Feral Hydra",
    "{X}{G}",
    "Creature — Hydra Beast",
    "0/0",
    "This creature enters with X +1/+1 counters on it.",
    "{3}: Put a +1/+1 counter on this creature. Any player may activate this ability."
  ]

def ferociousPup : CardDef :=
  fromOracle [
    "Ferocious Pup",
    "{2}{G}",
    "Creature — Wolf",
    "0/1",
    "When this creature enters, create a 2/2 green Wolf creature token."
  ]

def ferventStrike : CardDef :=
  fromOracle [
    "Fervent Strike",
    "{R}",
    "Instant",
    "Target creature gets +1/+0 and gains first strike and haste until end of turn."
  ]

def festeringEvil : CardDef :=
  fromOracle [
    "Festering Evil",
    "{3}{B}{B}",
    "Enchantment",
    "At the beginning of your upkeep, this enchantment deals 1 damage to each creature and each player.",
    "{B}{B}, Sacrifice this enchantment: It deals 3 damage to each creature and each player."
  ]

def fetidImp : CardDef :=
  fromOracle [
    "Fetid Imp",
    "{1}{B}",
    "Creature — Imp",
    "1/2",
    "Flying",
    "{B}: This creature gains deathtouch until end of turn. (Any amount of damage it deals to a creature is enough to destroy it.)"
  ]

def fieryConclusion : CardDef :=
  fromOracle [
    "Fiery Conclusion",
    "{1}{R}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice a creature.",
    "Fiery Conclusion deals 5 damage to target creature."
  ]

def fieryIntervention : CardDef :=
  fromOracle [
    "Fiery Intervention",
    "{4}{R}",
    "Sorcery",
    "Choose one —",
    "• Fiery Intervention deals 5 damage to target creature.",
    "• Destroy target artifact."
  ]

def firebolt : CardDef :=
  fromOracle [
    "Firebolt",
    "{R}",
    "Sorcery",
    "Firebolt deals 2 damage to any target.",
    "Flashback {4}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def firecannonBlast : CardDef :=
  fromOracle [
    "Firecannon Blast",
    "{1}{R}{R}",
    "Sorcery",
    "Firecannon Blast deals 3 damage to target creature.",
    "Raid — Firecannon Blast deals 6 damage instead if you attacked this turn."
  ]

def fireslinger : CardDef :=
  fromOracle [
    "Fireslinger",
    "{1}{R}",
    "Creature — Human Wizard",
    "1/1",
    "{T}: This creature deals 1 damage to any target and 1 damage to you."
  ]

def flamebladeAdept : CardDef :=
  fromOracle [
    "Flameblade Adept",
    "{R}",
    "Creature — Jackal Warrior",
    "1/2",
    "Menace",
    "Whenever you cycle or discard a card, this creature gets +1/+0 until end of turn."
  ]

def flickerOfFate : CardDef :=
  fromOracle [
    "Flicker of Fate",
    "{1}{W}",
    "Instant",
    "Exile target creature or enchantment, then return it to the battlefield under its owner's control."
  ]

def floodhound : CardDef :=
  fromOracle [
    "Floodhound",
    "{U}",
    "Creature — Elemental Dog",
    "1/2",
    "{3}, {T}: Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def flourishingHunter : CardDef :=
  fromOracle [
    "Flourishing Hunter",
    "{4}{G}{G}",
    "Creature — Wolf Spirit",
    "6/6",
    "When this creature enters, you gain life equal to the greatest toughness among other creatures you control."
  ]

def forcedWorship : CardDef :=
  fromOracle [
    "Forced Worship",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't attack.",
    "{2}{W}: Return this Aura to its owner's hand."
  ]

def frontierMastodon : CardDef :=
  fromOracle [
    "Frontier Mastodon",
    "{2}{G}",
    "Creature — Elephant",
    "3/2",
    "Ferocious — This creature enters with a +1/+1 counter on it if you control a creature with power 4 or greater."
  ]

def frostpeakYeti : CardDef :=
  fromOracle [
    "Frostpeak Yeti",
    "{3}{U}",
    "Snow Creature — Yeti",
    "3/3",
    "{1}{S}: This creature can't be blocked this turn. ({S} can be paid with one mana from a snow source.)"
  ]

def fungalInfection : CardDef :=
  fromOracle [
    "Fungal Infection",
    "{B}",
    "Instant",
    "Target creature gets -1/-1 until end of turn. Create a 1/1 green Saproling creature token."
  ]

def furnaceWhelp : CardDef :=
  fromOracle [
    "Furnace Whelp",
    "{2}{R}{R}",
    "Creature — Dragon",
    "2/2",
    "Flying",
    "{R}: This creature gets +1/+0 until end of turn."
  ]

def gaeasProtector : CardDef :=
  fromOracle [
    "Gaea's Protector",
    "{3}{G}",
    "Creature — Elemental Warrior",
    "4/2",
    "This creature must be blocked if able."
  ]

def gallantCavalry : CardDef :=
  fromOracle [
    "Gallant Cavalry",
    "{3}{W}",
    "Creature — Human Knight",
    "2/2",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "When this creature enters, create a 2/2 white Knight creature token with vigilance."
  ]

def gallowsWarden : CardDef :=
  fromOracle [
    "Gallows Warden",
    "{4}{W}",
    "Creature — Spirit",
    "3/3",
    "Flying",
    "Other Spirit creatures you control get +0/+1."
  ]

def gearsmithGuardian : CardDef :=
  fromOracle [
    "Gearsmith Guardian",
    "{5}",
    "Artifact Creature — Construct",
    "3/5",
    "This creature gets +2/+0 as long as you control a blue creature."
  ]

def gearsmithProdigy : CardDef :=
  fromOracle [
    "Gearsmith Prodigy",
    "{U}",
    "Creature — Human Artificer",
    "1/2",
    "This creature gets +1/+0 as long as you control an artifact."
  ]

def ghoulsFeast : CardDef :=
  fromOracle [
    "Ghoul's Feast",
    "{1}{B}",
    "Instant",
    "Target creature gets +X/+0 until end of turn, where X is the number of creature cards in your graveyard."
  ]

def giantCaterpillar : CardDef :=
  fromOracle [
    "Giant Caterpillar",
    "{3}{G}",
    "Creature — Insect",
    "3/3",
    "{G}, Sacrifice this creature: Create a 1/1 green Insect creature token with flying named Butterfly at the beginning of the next end step."
  ]

def giantLadybug : CardDef :=
  fromOracle [
    "Giant Ladybug",
    "{2}{G}",
    "Creature — Insect",
    "4/1",
    "Reach",
    "When this creature enters, you may search your library for a basic land card, reveal it, then shuffle and put that card on top."
  ]

def giantOx : CardDef :=
  fromOracle [
    "Giant Ox",
    "{1}{W}",
    "Creature — Ox",
    "0/6",
    "This creature crews Vehicles using its toughness rather than its power."
  ]

def gideonChampionOfJustice : CardDef :=
  fromOracle [
    "Gideon, Champion of Justice",
    "{2}{W}{W}",
    "Legendary Planeswalker — Gideon",
    "Loyalty: 4",
    "+1: Put a loyalty counter on Gideon for each creature target opponent controls.",
    "0: Until end of turn, Gideon becomes a Human Soldier creature with power and toughness each equal to the number of loyalty counters on him and gains indestructible. He's still a planeswalker. Prevent all damage that would be dealt to him this turn.",
    "−15: Exile all other permanents."
  ]

def gideonsLawkeeper : CardDef :=
  fromOracle [
    "Gideon's Lawkeeper",
    "{W}",
    "Creature — Human Soldier",
    "1/1",
    "{W}, {T}: Tap target creature."
  ]

def glenElendraPranksters : CardDef :=
  fromOracle [
    "Glen Elendra Pranksters",
    "{3}{U}",
    "Creature — Faerie Wizard",
    "1/3",
    "Flying",
    "Whenever you cast a spell during an opponent's turn, you may return target creature you control to its owner's hand."
  ]

def glintHornBuccaneer : CardDef :=
  fromOracle [
    "Glint-Horn Buccaneer",
    "{1}{R}{R}",
    "Creature — Minotaur Pirate",
    "2/4",
    "Haste",
    "Whenever you discard a card, this creature deals 1 damage to each opponent.",
    "{1}{R}, Discard a card: Draw a card. Activate only if this creature is attacking."
  ]

def goForBlood : CardDef :=
  fromOracle [
    "Go for Blood",
    "{1}{R}",
    "Sorcery",
    "Target creature you control fights target creature you don't control. (Each deals damage equal to its power to the other.)",
    "Cycling {1} ({1}, Discard this card: Draw a card.)"
  ]

def goblinArtillery : CardDef :=
  fromOracle [
    "Goblin Artillery",
    "{1}{R}{R}",
    "Creature — Goblin Warrior",
    "1/3",
    "{T}: This creature deals 2 damage to any target and 3 damage to you."
  ]

def goblinGrenade : CardDef :=
  fromOracle [
    "Goblin Grenade",
    "{R}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice a Goblin.",
    "Goblin Grenade deals 5 damage to any target."
  ]

def goblinPsychopath : CardDef :=
  fromOracle [
    "Goblin Psychopath",
    "{3}{R}",
    "Creature — Goblin Mutant",
    "5/5",
    "Whenever this creature attacks or blocks, flip a coin. If you lose the flip, the next time it would deal combat damage this turn, it deals that damage to you instead."
  ]

def goblinRally : CardDef :=
  fromOracle [
    "Goblin Rally",
    "{3}{R}{R}",
    "Sorcery",
    "Create four 1/1 red Goblin creature tokens."
  ]

def goblinWarchief : CardDef :=
  fromOracle [
    "Goblin Warchief",
    "{1}{R}{R}",
    "Creature — Goblin Warrior",
    "2/2",
    "Goblin spells you cast cost {1} less to cast.",
    "Goblins you control have haste."
  ]

def goldhound : CardDef :=
  fromOracle [
    "Goldhound",
    "{R}",
    "Artifact Creature — Treasure Dog",
    "1/1",
    "First strike",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "{T}, Sacrifice this creature: Add one mana of any color."
  ]

def golemArtisan : CardDef :=
  fromOracle [
    "Golem Artisan",
    "{5}",
    "Artifact Creature — Golem",
    "3/3",
    "{2}: Target artifact creature gets +1/+1 until end of turn.",
    "{2}: Target artifact creature gains your choice of flying, trample, or haste until end of turn."
  ]

def grotagNightRunner : CardDef :=
  fromOracle [
    "Grotag Night-Runner",
    "{2}{R}",
    "Creature — Goblin Rogue",
    "2/3",
    "Whenever this creature deals combat damage to a player, exile the top card of your library. You may play that card this turn."
  ]

def hammerOfRuin : CardDef :=
  fromOracle [
    "Hammer of Ruin",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+0.",
    "Whenever equipped creature deals combat damage to a player, you may destroy target Equipment that player controls.",
    "Equip {2}"
  ]

def havenwoodWurm : CardDef :=
  fromOracle [
    "Havenwood Wurm",
    "{6}{G}",
    "Creature — Wurm",
    "5/6",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Trample"
  ]

def hieroglyphicIllumination : CardDef :=
  fromOracle [
    "Hieroglyphic Illumination",
    "{3}{U}",
    "Instant",
    "Draw two cards.",
    "Cycling {U} ({U}, Discard this card: Draw a card.)"
  ]

def holdForQuestioning : CardDef :=
  fromOracle [
    "Hold for Questioning",
    "{3}{U}",
    "Enchantment — Aura",
    "Enchant creature or planeswalker",
    "When this Aura enters, tap enchanted permanent and investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Enchanted permanent doesn't untap during its controller's untap step and its activated abilities can't be activated."
  ]

def hoodedAssassin : CardDef :=
  fromOracle [
    "Hooded Assassin",
    "{2}{B}",
    "Creature — Human Assassin",
    "1/2",
    "When this creature enters, choose one —",
    "• Put a +1/+1 counter on this creature.",
    "• Destroy target creature that was dealt damage this turn."
  ]

def hootingMandrills : CardDef :=
  fromOracle [
    "Hooting Mandrills",
    "{5}{G}",
    "Creature — Ape",
    "4/4",
    "Delve (Each card you exile from your graveyard while casting this spell pays for {1}.)",
    "Trample"
  ]

def hotshotMechanic : CardDef :=
  fromOracle [
    "Hotshot Mechanic",
    "{W}",
    "Artifact Creature — Fox Pilot",
    "2/1",
    "This creature crews Vehicles as though its power were 2 greater."
  ]

def howlOfTheHunt : CardDef :=
  fromOracle [
    "Howl of the Hunt",
    "{2}{G}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "When this Aura enters, if enchanted creature is a Wolf or Werewolf, untap that creature.",
    "Enchanted creature gets +2/+2 and has vigilance."
  ]

def howlgeist : CardDef :=
  fromOracle [
    "Howlgeist",
    "{5}{G}",
    "Creature — Spirit Wolf",
    "4/2",
    "Creatures with power less than this creature's power can't block it.",
    "Undying (When this creature dies, if it had no +1/+1 counters on it, return it to the battlefield under its owner's control with a +1/+1 counter on it.)"
  ]

def hungerOfTheHowlpack : CardDef :=
  fromOracle [
    "Hunger of the Howlpack",
    "{G}",
    "Instant",
    "Put a +1/+1 counter on target creature.",
    "Morbid — Put three +1/+1 counters on that creature instead if a creature died this turn."
  ]

def hungryFlames : CardDef :=
  fromOracle [
    "Hungry Flames",
    "{2}{R}",
    "Instant",
    "Hungry Flames deals 3 damage to target creature and 2 damage to target player or planeswalker."
  ]

def hydrasGrowth : CardDef :=
  fromOracle [
    "Hydra's Growth",
    "{2}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, put a +1/+1 counter on enchanted creature.",
    "At the beginning of your upkeep, double the number of +1/+1 counters on enchanted creature."
  ]

def ibHalfheartGoblinTactician : CardDef :=
  fromOracle [
    "Ib Halfheart, Goblin Tactician",
    "{3}{R}",
    "Legendary Creature — Goblin Advisor",
    "3/2",
    "Whenever another Goblin you control becomes blocked, sacrifice it. If you do, it deals 4 damage to each creature blocking it.",
    "Sacrifice two Mountains: Create two 1/1 red Goblin creature tokens."
  ]

def icebindPillar : CardDef :=
  fromOracle [
    "Icebind Pillar",
    "{2}{U}",
    "Snow Artifact",
    "{S}, {T}: Tap target artifact or creature. ({S} can be paid with one mana from a snow source.)"
  ]

def igniteTheFuture : CardDef :=
  fromOracle [
    "Ignite the Future",
    "{3}{R}",
    "Sorcery",
    "Exile the top three cards of your library. Until the end of your next turn, you may play those cards. If this spell was cast from a graveyard, you may play cards this way without paying their mana costs.",
    "Flashback {7}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def immersturmRaider : CardDef :=
  fromOracle [
    "Immersturm Raider",
    "{1}{R}",
    "Creature — Demon Berserker",
    "2/1",
    "When this creature enters, you may discard a card. If you do, draw a card."
  ]

def impendingDoom : CardDef :=
  fromOracle [
    "Impending Doom",
    "{2}{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +3/+3 and attacks each combat if able.",
    "When enchanted creature dies, this Aura deals 3 damage to that creature's controller."
  ]

def imperialAerosaur : CardDef :=
  fromOracle [
    "Imperial Aerosaur",
    "{3}{W}",
    "Creature — Dinosaur",
    "3/3",
    "Flying",
    "When this creature enters, another target creature you control gets +1/+1 and gains flying until end of turn."
  ]

def imperialRecoveryUnit : CardDef :=
  fromOracle [
    "Imperial Recovery Unit",
    "{2}{W}",
    "Artifact — Vehicle",
    "3/4",
    "Whenever this Vehicle attacks, return target creature or Vehicle card with mana value 2 or less from your graveyard to your hand.",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def improvisedWeaponry : CardDef :=
  fromOracle [
    "Improvised Weaponry",
    "{2}{R}",
    "Sorcery",
    "Improvised Weaponry deals 2 damage to any target. Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def infantryVeteran : CardDef :=
  fromOracle [
    "Infantry Veteran",
    "{W}",
    "Creature — Human Soldier",
    "1/1",
    "{T}: Target attacking creature gets +1/+1 until end of turn."
  ]

def infiltrationLens : CardDef :=
  fromOracle [
    "Infiltration Lens",
    "{1}",
    "Artifact — Equipment",
    "Whenever equipped creature becomes blocked by a creature, you may draw two cards.",
    "Equip {1}"
  ]

def innerDemon : CardDef :=
  fromOracle [
    "Inner Demon",
    "{2}{B}{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2, has flying, and is a Demon in addition to its other types.",
    "When this Aura enters, all non-Demon creatures get -2/-2 until end of turn."
  ]

def inspiringCleric : CardDef :=
  fromOracle [
    "Inspiring Cleric",
    "{2}{W}",
    "Creature — Vampire Cleric",
    "3/2",
    "When this creature enters, you gain 4 life."
  ]

def instrumentsOfWar : CardDef :=
  fromOracle [
    "Instruments of War",
    "{4}",
    "Artifact",
    "Flash",
    "As this artifact enters, choose a creature type.",
    "Creatures you control of the chosen type get +1/+1."
  ]

def interpretTheSigns : CardDef :=
  fromOracle [
    "Interpret the Signs",
    "{5}{U}",
    "Sorcery",
    "Scry 3, then reveal the top card of your library. Draw cards equal to that card's mana value. (To scry 3, look at the top three cards of your library, then put any number of them on the bottom and the rest on top in any order.)"
  ]

def irencragPyromancer : CardDef :=
  fromOracle [
    "Irencrag Pyromancer",
    "{2}{R}",
    "Creature — Human Wizard",
    "0/4",
    "Whenever you draw your second card each turn, this creature deals 3 damage to any target."
  ]

def iridescentHornbeetle : CardDef :=
  fromOracle [
    "Iridescent Hornbeetle",
    "{4}{G}",
    "Creature — Insect",
    "3/4",
    "At the beginning of your end step, create a 1/1 green Insect creature token for each +1/+1 counter you've put on creatures under your control this turn."
  ]

def ironBully : CardDef :=
  fromOracle [
    "Iron Bully",
    "{3}",
    "Artifact Creature — Golem",
    "1/1",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When this creature enters, put a +1/+1 counter on target creature."
  ]

def ironshellBeetle : CardDef :=
  fromOracle [
    "Ironshell Beetle",
    "{1}{G}",
    "Creature — Insect",
    "1/1",
    "When this creature enters, put a +1/+1 counter on target creature."
  ]

def irreverentRevelers : CardDef :=
  fromOracle [
    "Irreverent Revelers",
    "{2}{R}",
    "Creature — Satyr",
    "2/2",
    "When this creature enters, choose one —",
    "• Destroy target artifact.",
    "• This creature gains haste until end of turn."
  ]

def isamaruHoundOfKonda : CardDef :=
  fromOracle [
    "Isamaru, Hound of Konda",
    "{W}",
    "Legendary Creature — Dog",
    "2/2"
  ]

def isuTheAbominable : CardDef :=
  fromOracle [
    "Isu the Abominable",
    "{3}{U}{U}",
    "Legendary Snow Creature — Yeti",
    "5/5",
    "You may look at the top card of your library any time.",
    "You may play snow lands and cast snow spells from the top of your library.",
    "Whenever another snow permanent you control enters, you may pay {G}, {W}, or {U}. If you do, put a +1/+1 counter on Isu."
  ]

def jaceArcaneStrategist : CardDef :=
  fromOracle [
    "Jace, Arcane Strategist",
    "{4}{U}{U}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 4",
    "Whenever you draw your second card each turn, put a +1/+1 counter on target creature you control.",
    "+1: Draw a card.",
    "−7: Creatures you control can't be blocked this turn."
  ]

def joustingLance : CardDef :=
  fromOracle [
    "Jousting Lance",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+0.",
    "During your turn, equipped creature has first strike.",
    "Equip {3} ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def justiciarsPortal : CardDef :=
  fromOracle [
    "Justiciar's Portal",
    "{1}{W}",
    "Instant",
    "Exile target creature you control, then return that card to the battlefield under its owner's control. It gains first strike until end of turn."
  ]

def kalastriaNightwatch : CardDef :=
  fromOracle [
    "Kalastria Nightwatch",
    "{4}{B}",
    "Creature — Vampire Warrior Ally",
    "4/5",
    "Whenever you gain life, this creature gains flying until end of turn."
  ]

def karfellKennelMaster : CardDef :=
  fromOracle [
    "Karfell Kennel-Master",
    "{4}{B}",
    "Creature — Zombie Berserker",
    "4/4",
    "When this creature enters, up to two target creatures each get +1/+0 and gain indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy them.)"
  ]

def karnLiberated : CardDef :=
  fromOracle [
    "Karn Liberated",
    "{7}",
    "Legendary Planeswalker — Karn",
    "Loyalty: 6",
    "+4: Target player exiles a card from their hand.",
    "−3: Exile target permanent.",
    "−14: Restart the game, leaving in exile all non-Aura permanent cards exiled with Karn. Then put those cards onto the battlefield under your control."
  ]

def kasminaEnigmaticMentor : CardDef :=
  fromOracle [
    "Kasmina, Enigmatic Mentor",
    "{3}{U}",
    "Legendary Planeswalker — Kasmina",
    "Loyalty: 5",
    "Spells your opponents cast that target a creature or planeswalker you control cost {2} more to cast.",
    "−2: Create a 2/2 blue Wizard creature token. Draw a card, then discard a card."
  ]

def kenessosPriestOfThassa : CardDef :=
  fromOracle [
    "Kenessos, Priest of Thassa",
    "{1}{U}",
    "Legendary Creature — Merfolk Cleric",
    "1/3",
    "If you would scry a number of cards, scry that many cards plus one instead.",
    "{3}{G/U}: Look at the top card of your library. If it's a Kraken, Leviathan, Octopus, or Serpent creature card, you may put it onto the battlefield. If you don't put the card onto the battlefield, you may put it on the bottom of your library."
  ]

def kessigCagebreakers : CardDef :=
  fromOracle [
    "Kessig Cagebreakers",
    "{4}{G}",
    "Creature — Human Rogue",
    "3/4",
    "Whenever this creature attacks, create a 2/2 green Wolf creature token that's tapped and attacking for each creature card in your graveyard."
  ]

def kiboUktabiPrince : CardDef :=
  fromOracle [
    "Kibo, Uktabi Prince",
    "{2}{G}",
    "Legendary Creature — Monkey Noble",
    "2/2",
    "{T}: Each player creates a colorless artifact token named Banana with \"{T}, Sacrifice this token: Add {R} or {G}. You gain 2 life.\"",
    "Whenever an artifact an opponent controls is put into a graveyard from the battlefield, put a +1/+1 counter on each creature you control that's an Ape or a Monkey.",
    "Whenever Kibo attacks, defending player sacrifices an artifact of their choice."
  ]

def kikiJikiMirrorBreaker : CardDef :=
  fromOracle [
    "Kiki-Jiki, Mirror Breaker",
    "{2}{R}{R}{R}",
    "Legendary Creature — Goblin Shaman",
    "2/2",
    "Haste",
    "{T}: Create a token that's a copy of target nonlegendary creature you control, except it has haste. Sacrifice it at the beginning of the next end step."
  ]

def kitsuneAce : CardDef :=
  fromOracle [
    "Kitsune Ace",
    "{1}{W}",
    "Creature — Fox Pilot",
    "2/2",
    "Whenever a Vehicle you control attacks, choose one —",
    "• That Vehicle gains first strike until end of turn.",
    "• Untap this creature."
  ]

def kothophedSoulHoarder : CardDef :=
  fromOracle [
    "Kothophed, Soul Hoarder",
    "{4}{B}{B}",
    "Legendary Creature — Demon",
    "6/6",
    "Flying",
    "Whenever a permanent owned by another player is put into a graveyard from the battlefield, you draw a card and you lose 1 life."
  ]

def kraulForagers : CardDef :=
  fromOracle [
    "Kraul Foragers",
    "{4}{G}",
    "Creature — Insect Scout",
    "4/4",
    "Undergrowth — When this creature enters, you gain 1 life for each creature card in your graveyard."
  ]

def kraulSwarm : CardDef :=
  fromOracle [
    "Kraul Swarm",
    "{4}{B}",
    "Creature — Insect Warrior",
    "4/1",
    "Flying",
    "{2}{B}, Discard a creature card: Return this card from your graveyard to your hand."
  ]

def kuldothaFlamefiend : CardDef :=
  fromOracle [
    "Kuldotha Flamefiend",
    "{4}{R}{R}",
    "Creature — Elemental",
    "4/4",
    "When this creature enters, you may sacrifice an artifact. If you do, this creature deals 4 damage divided as you choose among any number of targets."
  ]

def lavaSerpent : CardDef :=
  fromOracle [
    "Lava Serpent",
    "{5}{R}",
    "Creature — Elemental Serpent",
    "5/5",
    "Haste",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def lavastepRaider : CardDef :=
  fromOracle [
    "Lavastep Raider",
    "{R}",
    "Creature — Goblin Warrior",
    "1/2",
    "{2}{R}: This creature gets +2/+0 until end of turn."
  ]

def layClaim : CardDef :=
  fromOracle [
    "Lay Claim",
    "{5}{U}{U}",
    "Enchantment — Aura",
    "Enchant permanent",
    "You control enchanted permanent.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def leaveInTheDust : CardDef :=
  fromOracle [
    "Leave in the Dust",
    "{3}{U}",
    "Instant",
    "Return target nonland permanent to its owner's hand.",
    "Draw a card."
  ]

def leoninSnarecaster : CardDef :=
  fromOracle [
    "Leonin Snarecaster",
    "{1}{W}",
    "Creature — Cat Soldier",
    "2/1",
    "When this creature enters, you may tap target creature."
  ]

def leoninWarleader : CardDef :=
  fromOracle [
    "Leonin Warleader",
    "{2}{W}{W}",
    "Creature — Cat Soldier",
    "4/4",
    "Whenever this creature attacks, create two 1/1 white Cat creature tokens with lifelink that are tapped and attacking."
  ]

def libraryLarcenist : CardDef :=
  fromOracle [
    "Library Larcenist",
    "{2}{U}",
    "Creature — Merfolk Rogue",
    "1/2",
    "Whenever this creature attacks, draw a card."
  ]

def lilianasSteward : CardDef :=
  fromOracle [
    "Liliana's Steward",
    "{B}",
    "Creature — Zombie",
    "1/2",
    "{T}, Sacrifice this creature: Target opponent discards a card. Activate only as a sorcery."
  ]

def littjaraKinseekers : CardDef :=
  fromOracle [
    "Littjara Kinseekers",
    "{3}{U}",
    "Creature — Shapeshifter",
    "2/4",
    "Changeling (This card is every creature type.)",
    "When this creature enters, if you control three or more creatures that share a creature type, put a +1/+1 counter on this creature, then scry 1."
  ]

def locthwainGargoyle : CardDef :=
  fromOracle [
    "Locthwain Gargoyle",
    "{1}",
    "Artifact Creature — Gargoyle",
    "0/3",
    "{4}: This creature gets +2/+0 and gains flying until end of turn."
  ]

def lookoutsDispersal : CardDef :=
  fromOracle [
    "Lookout's Dispersal",
    "{2}{U}",
    "Instant",
    "This spell costs {1} less to cast if you control a Pirate.",
    "Counter target spell unless its controller pays {4}."
  ]

def lumengridSentinel : CardDef :=
  fromOracle [
    "Lumengrid Sentinel",
    "{2}{U}",
    "Creature — Human Wizard",
    "1/2",
    "Flying",
    "Whenever an artifact you control enters, you may tap target permanent."
  ]

def lurkingDeadeye : CardDef :=
  fromOracle [
    "Lurking Deadeye",
    "{3}{B}",
    "Creature — Human Assassin",
    "4/2",
    "Flash",
    "When this creature enters, destroy target creature that was dealt damage this turn."
  ]

def lysAlanaHuntmaster : CardDef :=
  fromOracle [
    "Lys Alana Huntmaster",
    "{2}{G}{G}",
    "Creature — Elf Warrior",
    "3/3",
    "Whenever you cast an Elf spell, you may create a 1/1 green Elf Warrior creature token."
  ]

def madRatter : CardDef :=
  fromOracle [
    "Mad Ratter",
    "{3}{R}",
    "Creature — Goblin",
    "1/2",
    "Whenever you draw your second card each turn, create two 1/1 black Rat creature tokens."
  ]

def magmaticChanneler : CardDef :=
  fromOracle [
    "Magmatic Channeler",
    "{1}{R}",
    "Creature — Human Wizard",
    "1/3",
    "As long as there are four or more instant and/or sorcery cards in your graveyard, this creature gets +3/+1.",
    "{T}, Discard a card: Exile the top two cards of your library, then choose one of them. You may play that card this turn."
  ]

def magnanimousMagistrate : CardDef :=
  fromOracle [
    "Magnanimous Magistrate",
    "{5}{W}",
    "Creature — Human Advisor",
    "3/4",
    "This creature enters with five reprieve counters on it.",
    "Whenever another nontoken creature you control dies, if its mana value was 1 or greater, you may remove that many reprieve counters from this creature. If you do, return that card to the battlefield under its owner's control."
  ]

def mammothSpider : CardDef :=
  fromOracle [
    "Mammoth Spider",
    "{4}{G}",
    "Creature — Spider",
    "3/5",
    "Reach (This creature can block creatures with flying.)"
  ]

def manakin : CardDef :=
  fromOracle [
    "Manakin",
    "{2}",
    "Artifact Creature — Construct",
    "1/1",
    "{T}: Add {C}."
  ]

def mantleOfTides : CardDef :=
  fromOracle [
    "Mantle of Tides",
    "{U}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+2.",
    "Whenever you draw your second card each turn, attach this Equipment to target creature you control.",
    "Equip {3} ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def maraudingBoneslasher : CardDef :=
  fromOracle [
    "Marauding Boneslasher",
    "{2}{B}",
    "Creature — Zombie Minotaur",
    "3/3",
    "This creature can't block unless you control another Zombie."
  ]

def marduHeartPiercer : CardDef :=
  fromOracle [
    "Mardu Heart-Piercer",
    "{3}{R}",
    "Creature — Human Archer",
    "2/3",
    "Raid — When this creature enters, if you attacked this turn, this creature deals 2 damage to any target."
  ]

def maritLagesSlumber : CardDef :=
  fromOracle [
    "Marit Lage's Slumber",
    "{1}{U}",
    "Legendary Snow Enchantment",
    "Whenever Marit Lage's Slumber or another snow permanent you control enters, scry 1.",
    "At the beginning of your upkeep, if you control ten or more snow permanents, sacrifice Marit Lage's Slumber. If you do, create Marit Lage, a legendary 20/20 black Avatar creature token with flying and indestructible."
  ]

def martyrsSoul : CardDef :=
  fromOracle [
    "Martyr's Soul",
    "{2}{W}",
    "Creature — Spirit Soldier",
    "3/2",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "When this creature enters, if you control no tapped lands, put two +1/+1 counters on it."
  ]

def masterOfTheWildHunt : CardDef :=
  fromOracle [
    "Master of the Wild Hunt",
    "{2}{G}{G}",
    "Creature — Human Shaman",
    "3/3",
    "At the beginning of your upkeep, create a 2/2 green Wolf creature token.",
    "{T}: Tap all untapped Wolf creatures you control. Each Wolf tapped this way deals damage equal to its power to target creature. That creature deals damage equal to its power divided as its controller chooses among any number of those Wolves."
  ]

def mastersRebuke : CardDef :=
  fromOracle [
    "Master's Rebuke",
    "{1}{G}",
    "Instant",
    "Target creature you control deals damage equal to its power to target creature or planeswalker you don't control."
  ]

def mesaLynx : CardDef :=
  fromOracle [
    "Mesa Lynx",
    "{1}{W}",
    "Creature — Cat",
    "2/1",
    "During turns other than yours, this creature gets +0/+2."
  ]

def michikoKondaTruthSeeker : CardDef :=
  fromOracle [
    "Michiko Konda, Truth Seeker",
    "{3}{W}",
    "Legendary Creature — Human Advisor",
    "2/2",
    "Whenever a source an opponent controls deals damage to you, that player sacrifices a permanent of their choice."
  ]

def midnightGuard : CardDef :=
  fromOracle [
    "Midnight Guard",
    "{2}{W}",
    "Creature — Human Soldier",
    "2/3",
    "Whenever another creature enters, untap this creature."
  ]

def militaryIntelligence : CardDef :=
  fromOracle [
    "Military Intelligence",
    "{1}{U}",
    "Enchantment",
    "Whenever you attack with two or more creatures, draw a card."
  ]

def miraculousRecovery : CardDef :=
  fromOracle [
    "Miraculous Recovery",
    "{4}{W}",
    "Instant",
    "Return target creature card from your graveyard to the battlefield. Put a +1/+1 counter on it."
  ]

def mireBlight : CardDef :=
  fromOracle [
    "Mire Blight",
    "{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "When enchanted creature is dealt damage, destroy it."
  ]

def mirrorImage : CardDef :=
  fromOracle [
    "Mirror Image",
    "{2}{U}",
    "Creature — Shapeshifter",
    "0/0",
    "You may have this creature enter as a copy of a creature you control."
  ]

def mistwalker : CardDef :=
  fromOracle [
    "Mistwalker",
    "{2}{U}",
    "Creature — Shapeshifter",
    "1/4",
    "Changeling (This card is every creature type.)",
    "Flying",
    "{1}{U}: This creature gets +1/-1 until end of turn."
  ]

def mizzixReplicaRider : CardDef :=
  fromOracle [
    "Mizzix, Replica Rider",
    "{4}{R}",
    "Legendary Creature — Goblin Wizard",
    "4/5",
    "Flying",
    "Whenever you cast a spell from anywhere other than your hand, you may pay {1}{U/R}. If you do, copy that spell and you may choose new targets for the copy. If the copy is a permanent spell, it gains haste and \"At the beginning of your end step, sacrifice this permanent.\" (A copy of a permanent spell becomes a token.)"
  ]

def monkeyCage : CardDef :=
  fromOracle [
    "Monkey Cage",
    "{5}",
    "Artifact",
    "When a creature enters, sacrifice this artifact and create X 2/2 green Monkey creature tokens, where X is that creature's mana value."
  ]

def moonfolkPuzzlemaker : CardDef :=
  fromOracle [
    "Moonfolk Puzzlemaker",
    "{2}{U}",
    "Artifact Creature — Moonfolk Wizard",
    "1/4",
    "Flying",
    "Whenever this creature becomes tapped, scry 1."
  ]

def mudbuttonTorchrunner : CardDef :=
  fromOracle [
    "Mudbutton Torchrunner",
    "{2}{R}",
    "Creature — Goblin Warrior",
    "1/1",
    "When this creature dies, it deals 3 damage to any target."
  ]

def multipleChoice : CardDef :=
  fromOracle [
    "Multiple Choice",
    "{X}{U}",
    "Sorcery",
    "If X is 1, scry 1, then draw a card.",
    "If X is 2, you may choose a player. They return a creature they control to its owner's hand.",
    "If X is 3, create a 4/4 blue and red Elemental creature token.",
    "If X is 4 or more, do all of the above."
  ]

def murderInvestigation : CardDef :=
  fromOracle [
    "Murder Investigation",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature you control",
    "When enchanted creature dies, create X 1/1 white Soldier creature tokens, where X is its power."
  ]

def muxusGoblinGrandee : CardDef :=
  fromOracle [
    "Muxus, Goblin Grandee",
    "{4}{R}{R}",
    "Legendary Creature — Goblin Noble",
    "4/4",
    "When Muxus enters, reveal the top six cards of your library. Put all Goblin creature cards with mana value 5 or less from among them onto the battlefield and the rest on the bottom of your library in a random order.",
    "Whenever Muxus attacks, it gets +1/+1 until end of turn for each other Goblin you control."
  ]

def nagaVitalist : CardDef :=
  fromOracle [
    "Naga Vitalist",
    "{1}{G}",
    "Creature — Snake Druid",
    "1/2",
    "{T}: Add one mana of any type that a land you control could produce."
  ]

def necromancersStockpile : CardDef :=
  fromOracle [
    "Necromancer's Stockpile",
    "{1}{B}",
    "Enchantment",
    "{1}{B}, Discard a creature card: Draw a card. If the discarded card was a Zombie card, create a tapped 2/2 black Zombie creature token."
  ]

def nestRobber : CardDef :=
  fromOracle [
    "Nest Robber",
    "{1}{R}",
    "Creature — Dinosaur",
    "2/1",
    "Haste"
  ]

def nestedGhoul : CardDef :=
  fromOracle [
    "Nested Ghoul",
    "{3}{B}{B}",
    "Creature — Phyrexian Zombie Warrior",
    "4/2",
    "Whenever a source deals damage to this creature, create a 2/2 black Phyrexian Zombie creature token."
  ]

def neutralize : CardDef :=
  fromOracle [
    "Neutralize",
    "{1}{U}{U}",
    "Instant",
    "Counter target spell.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def nezumiBoneReader : CardDef :=
  fromOracle [
    "Nezumi Bone-Reader",
    "{1}{B}",
    "Creature — Rat Shaman",
    "1/1",
    "{B}, Sacrifice a creature: Target player discards a card. Activate only as a sorcery."
  ]

def nightguardPatrol : CardDef :=
  fromOracle [
    "Nightguard Patrol",
    "{2}{W}",
    "Creature — Human Soldier",
    "2/1",
    "First strike, vigilance"
  ]

def nightpackAmbusher : CardDef :=
  fromOracle [
    "Nightpack Ambusher",
    "{2}{G}{G}",
    "Creature — Wolf",
    "4/4",
    "Flash",
    "Other Wolves and Werewolves you control get +1/+1.",
    "At the beginning of your end step, if you didn't cast a spell this turn, create a 2/2 green Wolf creature token."
  ]

def ninthBridgePatrol : CardDef :=
  fromOracle [
    "Ninth Bridge Patrol",
    "{1}{W}",
    "Creature — Dwarf Soldier",
    "1/1",
    "Whenever another creature you control leaves the battlefield, put a +1/+1 counter on this creature."
  ]

def nirkanaAssassin : CardDef :=
  fromOracle [
    "Nirkana Assassin",
    "{2}{B}",
    "Creature — Vampire Assassin Ally",
    "2/3",
    "Whenever you gain life, this creature gains deathtouch until end of turn. (Any amount of damage it deals to a creature is enough to destroy it.)"
  ]

def noEscape : CardDef :=
  fromOracle [
    "No Escape",
    "{2}{U}",
    "Instant",
    "Counter target creature or planeswalker spell. If that spell is countered this way, exile it instead of putting it into its owner's graveyard.",
    "Scry 1."
  ]

def notForgotten : CardDef :=
  fromOracle [
    "Not Forgotten",
    "{1}{W}",
    "Sorcery",
    "Put target card from a graveyard on your choice of the top or bottom of its owner's library. Create a 1/1 white Spirit creature token with flying."
  ]

def oashraCultivator : CardDef :=
  fromOracle [
    "Oashra Cultivator",
    "{G}",
    "Creature — Human Druid",
    "0/3",
    "{2}{G}, {T}, Sacrifice this creature: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def obNixilisTheHateTwisted : CardDef :=
  fromOracle [
    "Ob Nixilis, the Hate-Twisted",
    "{3}{B}{B}",
    "Legendary Planeswalker — Nixilis",
    "Loyalty: 5",
    "Whenever an opponent draws a card, Ob Nixilis deals 1 damage to that player.",
    "−2: Destroy target creature. Its controller draws two cards."
  ]

def obNixilissCruelty : CardDef :=
  fromOracle [
    "Ob Nixilis's Cruelty",
    "{2}{B}",
    "Instant",
    "Target creature gets -5/-5 until end of turn. If that creature would die this turn, exile it instead."
  ]

def octoprophet : CardDef :=
  fromOracle [
    "Octoprophet",
    "{3}{U}",
    "Creature — Octopus",
    "3/3",
    "When this creature enters, scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)"
  ]

def ogreBattlecaster : CardDef :=
  fromOracle [
    "Ogre Battlecaster",
    "{2}{R}",
    "Creature — Ogre Shaman",
    "3/3",
    "First strike",
    "Whenever this creature attacks, you may cast target instant or sorcery card from your graveyard by paying {R}{R} in addition to its other costs. If that spell would be put into a graveyard, exile it instead. When you cast that spell, this creature gets +X/+0 until end of turn, where X is that spell's mana value."
  ]

def onduGiant : CardDef :=
  fromOracle [
    "Ondu Giant",
    "{3}{G}",
    "Creature — Giant Druid",
    "2/4",
    "When this creature enters, you may search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def oneWithTheWind : CardDef :=
  fromOracle [
    "One With the Wind",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 and has flying."
  ]

def ordealOfPurphoros : CardDef :=
  fromOracle [
    "Ordeal of Purphoros",
    "{1}{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "Whenever enchanted creature attacks, put a +1/+1 counter on it. Then if it has three or more +1/+1 counters on it, sacrifice this Aura.",
    "When you sacrifice this Aura, it deals 3 damage to any target."
  ]

def orderOfTheGoldenCricket : CardDef :=
  fromOracle [
    "Order of the Golden Cricket",
    "{1}{W}",
    "Creature — Kithkin Knight",
    "2/2",
    "Whenever this creature attacks, you may pay {W}. If you do, it gains flying until end of turn."
  ]

def orneryDilophosaur : CardDef :=
  fromOracle [
    "Ornery Dilophosaur",
    "{3}{G}",
    "Creature — Dinosaur",
    "2/2",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "Whenever this creature attacks, if you control a creature with power 4 or greater, this creature gets +2/+2 until end of turn."
  ]

def ossuaryRats : CardDef :=
  fromOracle [
    "Ossuary Rats",
    "{5}{B}",
    "Creature — Rat",
    "3/2",
    "When this creature enters, it deals X damage to target creature or planeswalker an opponent controls, where X is the number of creature cards in your graveyard."
  ]

def outnumber : CardDef :=
  fromOracle [
    "Outnumber",
    "{R}",
    "Instant",
    "Outnumber deals damage to target creature equal to the number of creatures you control."
  ]

def overgrowth : CardDef :=
  fromOracle [
    "Overgrowth",
    "{2}{G}",
    "Enchantment — Aura",
    "Enchant land",
    "Whenever enchanted land is tapped for mana, its controller adds an additional {G}{G}."
  ]

def overwhelmedApprentice : CardDef :=
  fromOracle [
    "Overwhelmed Apprentice",
    "{U}",
    "Creature — Human Wizard",
    "1/2",
    "When this creature enters, each opponent mills two cards. Then you scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)"
  ]

def packsongPup : CardDef :=
  fromOracle [
    "Packsong Pup",
    "{1}{G}",
    "Creature — Wolf",
    "1/1",
    "At the beginning of combat on your turn, if you control another Wolf or Werewolf, put a +1/+1 counter on this creature.",
    "When this creature dies, you gain life equal to its power."
  ]

def peacewalkerColossus : CardDef :=
  fromOracle [
    "Peacewalker Colossus",
    "{3}",
    "Artifact — Vehicle",
    "6/6",
    "{1}{W}: Another target Vehicle you control becomes an artifact creature until end of turn.",
    "Crew 4 (Tap any number of creatures you control with total power 4 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def perilousVoyage : CardDef :=
  fromOracle [
    "Perilous Voyage",
    "{1}{U}",
    "Instant",
    "Return target nonland permanent you don't control to its owner's hand. If its mana value was 2 or less, scry 2."
  ]

def pestilentWolf : CardDef :=
  fromOracle [
    "Pestilent Wolf",
    "{1}{G}",
    "Creature — Wolf",
    "2/2",
    "{2}{G}: This creature gains deathtouch until end of turn."
  ]

def phalanxTactics : CardDef :=
  fromOracle [
    "Phalanx Tactics",
    "{1}{W}",
    "Instant",
    "Target creature you control gets +2/+1 until end of turn. Each other creature you control gets +1/+1 until end of turn."
  ]

def phantomNantuko : CardDef :=
  fromOracle [
    "Phantom Nantuko",
    "{2}{G}",
    "Creature — Insect Spirit",
    "0/0",
    "Trample",
    "This creature enters with two +1/+1 counters on it.",
    "If damage would be dealt to this creature, prevent that damage. Remove a +1/+1 counter from this creature.",
    "{T}: Put a +1/+1 counter on this creature."
  ]

def phyrexianIronfoot : CardDef :=
  fromOracle [
    "Phyrexian Ironfoot",
    "{3}",
    "Snow Artifact Creature — Phyrexian Construct",
    "3/4",
    "This creature doesn't untap during your untap step.",
    "{1}{S}: Untap this creature. ({S} can be paid with one mana from a snow source.)"
  ]

def phyrexianPlaguelord : CardDef :=
  fromOracle [
    "Phyrexian Plaguelord",
    "{3}{B}{B}",
    "Creature — Phyrexian Carrier",
    "4/4",
    "{T}, Sacrifice this creature: Target creature gets -4/-4 until end of turn.",
    "Sacrifice a creature: Target creature gets -1/-1 until end of turn."
  ]

def pierceStrider : CardDef :=
  fromOracle [
    "Pierce Strider",
    "{4}",
    "Artifact Creature — Phyrexian Construct",
    "3/3",
    "When this creature enters, target opponent loses 3 life."
  ]

def pilferingHawk : CardDef :=
  fromOracle [
    "Pilfering Hawk",
    "{1}{U}",
    "Snow Creature — Bird",
    "1/2",
    "Flying",
    "{S}, {T}: Draw a card, then discard a card. ({S} can be paid with one mana from a snow source.)"
  ]

def pilgrimOfTheAges : CardDef :=
  fromOracle [
    "Pilgrim of the Ages",
    "{2}{W}",
    "Creature — Spirit",
    "2/1",
    "When this creature enters, you may search your library for a basic Plains card, reveal it, put it into your hand, then shuffle.",
    "{6}: Return this card from your graveyard to your hand."
  ]

def pillarOfFlame : CardDef :=
  fromOracle [
    "Pillar of Flame",
    "{R}",
    "Sorcery",
    "Pillar of Flame deals 2 damage to any target. If a creature dealt damage this way would die this turn, exile it instead."
  ]

def pillardropRescuer : CardDef :=
  fromOracle [
    "Pillardrop Rescuer",
    "{4}{W}",
    "Creature — Spirit Cleric",
    "2/2",
    "Flying",
    "When this creature enters, return target creature card with mana value 3 or less from your graveyard to your hand."
  ]

def piousWayfarer : CardDef :=
  fromOracle [
    "Pious Wayfarer",
    "{W}",
    "Creature — Human Scout",
    "1/2",
    "Constellation — Whenever an enchantment you control enters, target creature gets +1/+1 until end of turn."
  ]

def piranhaMarsh : CardDef :=
  fromOracle [
    "Piranha Marsh",
    "Land",
    "This land enters tapped.",
    "When this land enters, target player loses 1 life.",
    "{T}: Add {B}."
  ]

def piratedCopy : CardDef :=
  fromOracle [
    "Pirated Copy",
    "{4}{U}",
    "Creature — Shapeshifter Pirate",
    "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield, except it's a Pirate in addition to its other types and it has \"Whenever this creature or another creature with the same name deals combat damage to a player, you draw a card.\""
  ]

def pitKeeper : CardDef :=
  fromOracle [
    "Pit Keeper",
    "{1}{B}",
    "Creature — Human Wizard",
    "2/1",
    "When this creature enters, if you have four or more creature cards in your graveyard, you may return target creature card from your graveyard to your hand."
  ]

def plagueSpitter : CardDef :=
  fromOracle [
    "Plague Spitter",
    "{2}{B}",
    "Creature — Phyrexian Horror",
    "2/2",
    "At the beginning of your upkeep, this creature deals 1 damage to each creature and each player.",
    "When this creature dies, it deals 1 damage to each creature and each player."
  ]

def planarAtlas : CardDef :=
  fromOracle [
    "Planar Atlas",
    "{2}",
    "Artifact",
    "This artifact enters tapped.",
    "When this artifact enters, you may look at the top four cards of your library. If you do, reveal up to one land card from among them, then put that card on top of your library and the rest on the bottom in a random order.",
    "{T}: Add {C}."
  ]

def plunderingPredator : CardDef :=
  fromOracle [
    "Plundering Predator",
    "{4}{R}",
    "Creature — Dragon",
    "3/3",
    "Flying",
    "When this creature enters, you may discard a card. If you do, draw a card."
  ]

def pounce : CardDef :=
  fromOracle [
    "Pounce",
    "{1}{G}",
    "Instant",
    "Target creature you control fights target creature you don't control. (Each deals damage equal to its power to the other.)"
  ]

def pouncingLynx : CardDef :=
  fromOracle [
    "Pouncing Lynx",
    "{1}{W}",
    "Creature — Cat",
    "2/1",
    "During your turn, this creature has first strike."
  ]

def predatorsHowl : CardDef :=
  fromOracle [
    "Predator's Howl",
    "{3}{G}",
    "Instant",
    "Create a 2/2 green Wolf creature token.",
    "Morbid — Create three 2/2 green Wolf creature tokens instead if a creature died this turn."
  ]

def presenceOfGond : CardDef :=
  fromOracle [
    "Presence of Gond",
    "{2}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has \"{T}: Create a 1/1 green Elf Warrior creature token.\""
  ]

def pressForAnswers : CardDef :=
  fromOracle [
    "Press for Answers",
    "{1}{U}",
    "Sorcery",
    "Tap target creature. It doesn't untap during its controller's next untap step.",
    "Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def prestonTheVanisher : CardDef :=
  fromOracle [
    "Preston, the Vanisher",
    "{3}{W}",
    "Legendary Creature — Rabbit Wizard",
    "2/5",
    "Whenever another nontoken creature you control enters, if it wasn't cast, create a token that's a copy of that creature, except it's a 0/1 white Illusion.",
    "{1}{W}, Sacrifice five Illusions: Exile target nonland permanent."
  ]

def preyUpon : CardDef :=
  fromOracle [
    "Prey Upon",
    "{G}",
    "Sorcery",
    "Target creature you control fights target creature you don't control. (Each deals damage equal to its power to the other.)"
  ]

def pricklyMarmoset : CardDef :=
  fromOracle [
    "Prickly Marmoset",
    "{2}{R}",
    "Creature — Monkey",
    "2/3",
    "First strike",
    "Whenever you cycle a card, this creature gets +2/+0 until end of turn."
  ]

def prowlingFelidar : CardDef :=
  fromOracle [
    "Prowling Felidar",
    "{3}{W}",
    "Creature — Cat Beast",
    "2/3",
    "Vigilance",
    "Landfall — Whenever a land you control enters, put a +1/+1 counter on this creature."
  ]

def prowlingSerpopard : CardDef :=
  fromOracle [
    "Prowling Serpopard",
    "{1}{G}{G}",
    "Creature — Cat Snake",
    "4/3",
    "This spell can't be countered.",
    "Creature spells you control can't be countered."
  ]

def pyreSledgeArsonist : CardDef :=
  fromOracle [
    "Pyre-Sledge Arsonist",
    "{2}{R}",
    "Creature — Lizard Shaman",
    "2/2",
    "{1}, {T}: This creature deals X damage to any target, where X is the number of permanents you've sacrificed this turn."
  ]

def quakefootCyclops : CardDef :=
  fromOracle [
    "Quakefoot Cyclops",
    "{4}{R}",
    "Creature — Cyclops",
    "4/4",
    "When this creature enters, up to two target creatures can't block this turn.",
    "Cycling {1}{R} ({1}{R}, Discard this card: Draw a card.)",
    "When you cycle this card, target creature can't block this turn."
  ]

def quarryBeetle : CardDef :=
  fromOracle [
    "Quarry Beetle",
    "{4}{G}",
    "Creature — Insect",
    "4/5",
    "When this creature enters, you may return target land card from your graveyard to the battlefield."
  ]

def raidersKarve : CardDef :=
  fromOracle [
    "Raiders' Karve",
    "{3}",
    "Artifact — Vehicle",
    "4/4",
    "Whenever this Vehicle attacks, look at the top card of your library. If it's a land card, you may put it onto the battlefield tapped.",
    "Crew 3 (Tap any number of creatures you control with total power 3 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def rakingClaws : CardDef :=
  fromOracle [
    "Raking Claws",
    "{1}{R}",
    "Instant",
    "Target creature gains double strike until end of turn.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def rambunctiousMutt : CardDef :=
  fromOracle [
    "Rambunctious Mutt",
    "{3}{W}{W}",
    "Creature — Dog",
    "3/4",
    "When this creature enters, destroy target artifact or enchantment an opponent controls."
  ]

def rampagingGrowth : CardDef :=
  fromOracle [
    "Rampaging Growth",
    "{3}{G}",
    "Instant",
    "Search your library for a basic land card, put it onto the battlefield, then shuffle. Until end of turn, that land becomes a 4/3 Insect creature with reach and haste. It's still a land."
  ]

def razeTheEffigy : CardDef :=
  fromOracle [
    "Raze the Effigy",
    "{R}",
    "Instant",
    "Choose one —",
    "• Destroy target artifact.",
    "• Target attacking creature gets +2/+2 until end of turn."
  ]

def reaveSoul : CardDef :=
  fromOracle [
    "Reave Soul",
    "{1}{B}",
    "Sorcery",
    "Destroy target creature with power 3 or less."
  ]

def relentlessPursuit : CardDef :=
  fromOracle [
    "Relentless Pursuit",
    "{2}{G}",
    "Sorcery",
    "Reveal the top four cards of your library. You may put a creature card and/or a land card from among them into your hand. Put the rest into your graveyard."
  ]

def renegadeDemon : CardDef :=
  fromOracle [
    "Renegade Demon",
    "{3}{B}{B}",
    "Creature — Demon",
    "5/3"
  ]

def reptilianReflection : CardDef :=
  fromOracle [
    "Reptilian Reflection",
    "{2}{R}",
    "Enchantment",
    "Whenever you cycle a card, you may have this enchantment become a 5/4 Dinosaur creature with trample and haste in addition to its other types until end of turn."
  ]

def returnedReveler : CardDef :=
  fromOracle [
    "Returned Reveler",
    "{1}{B}",
    "Creature — Zombie Satyr",
    "1/3",
    "When this creature dies, each player mills three cards."
  ]

def revenant : CardDef :=
  fromOracle [
    "Revenant",
    "{4}{B}",
    "Creature — Spirit",
    "*/*",
    "Flying",
    "Revenant's power and toughness are each equal to the number of creature cards in your graveyard."
  ]

def riggingRunner : CardDef :=
  fromOracle [
    "Rigging Runner",
    "{R}",
    "Creature — Goblin Pirate",
    "1/1",
    "First strike",
    "Raid — This creature enters with a +1/+1 counter on it if you attacked this turn."
  ]

def righteousness : CardDef :=
  fromOracle [
    "Righteousness",
    "{W}",
    "Instant",
    "Target blocking creature gets +7/+7 until end of turn."
  ]

def riverSneak : CardDef :=
  fromOracle [
    "River Sneak",
    "{1}{U}",
    "Creature — Merfolk Warrior",
    "1/1",
    "This creature can't be blocked.",
    "Whenever another Merfolk you control enters, this creature gets +1/+1 until end of turn."
  ]

def roarOfChallenge : CardDef :=
  fromOracle [
    "Roar of Challenge",
    "{2}{G}",
    "Sorcery",
    "All creatures able to block target creature this turn do so.",
    "Ferocious — That creature gains indestructible until end of turn if you control a creature with power 4 or greater."
  ]

def rootingMoloch : CardDef :=
  fromOracle [
    "Rooting Moloch",
    "{4}{R}",
    "Creature — Lizard",
    "4/4",
    "When this creature enters, exile target card with a cycling ability from your graveyard. Until the end of your next turn, you may play that card.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def rootsOfWisdom : CardDef :=
  fromOracle [
    "Roots of Wisdom",
    "{1}{G}",
    "Sorcery",
    "Mill three cards, then return a land card or Elf card from your graveyard to your hand. If you can't, draw a card. (To mill a card, put the top card of your library into your graveyard.)"
  ]

def rosethornHalberd : CardDef :=
  fromOracle [
    "Rosethorn Halberd",
    "{G}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target non-Human creature you control.",
    "Equipped creature gets +2/+1.",
    "Equip {5} ({5}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def ruinInTheirWake : CardDef :=
  fromOracle [
    "Ruin in Their Wake",
    "{1}{G}",
    "Sorcery",
    "Devoid (This card has no color.)",
    "Search your library for a basic land card and reveal it. You may put that card onto the battlefield tapped if you control a land named Wastes. Otherwise, put that card into your hand. Then shuffle."
  ]

def rummagingGoblin : CardDef :=
  fromOracle [
    "Rummaging Goblin",
    "{2}{R}",
    "Creature — Goblin Rogue",
    "1/1",
    "{T}, Discard a card: Draw a card."
  ]

def runadiBehemothCaller : CardDef :=
  fromOracle [
    "Runadi, Behemoth Caller",
    "{2}{G}",
    "Legendary Creature — Cat Shaman",
    "1/3",
    "Whenever you cast a creature spell with mana value 5 or greater, that creature enters with X additional +1/+1 counters on it, where X is its mana value minus 4.",
    "Creatures you control with three or more +1/+1 counters on them have haste.",
    "{T}: Add {G}."
  ]

def runedServitor : CardDef :=
  fromOracle [
    "Runed Servitor",
    "{2}",
    "Artifact Creature — Construct",
    "2/2",
    "When this creature dies, each player draws a card."
  ]

def sageOfTheFalls : CardDef :=
  fromOracle [
    "Sage of the Falls",
    "{4}{U}",
    "Creature — Merfolk Wizard",
    "2/5",
    "Whenever this creature or another non-Human creature you control enters, you may draw a card. If you do, discard a card."
  ]

def saltwaterStalwart : CardDef :=
  fromOracle [
    "Saltwater Stalwart",
    "{3}{U}",
    "Creature — Merfolk Warrior",
    "2/4",
    "Whenever this creature deals damage to an opponent, target player draws a card."
  ]

def sanctumGargoyle : CardDef :=
  fromOracle [
    "Sanctum Gargoyle",
    "{3}{W}",
    "Artifact Creature — Gargoyle",
    "2/3",
    "Flying",
    "When this creature enters, you may return target artifact card from your graveyard to your hand."
  ]

def sandstoneBridge : CardDef :=
  fromOracle [
    "Sandstone Bridge",
    "Land",
    "This land enters tapped.",
    "When this land enters, target creature gets +1/+1 and gains vigilance until end of turn.",
    "{T}: Add {W}."
  ]

def sarkhanTheDragonspeaker : CardDef :=
  fromOracle [
    "Sarkhan, the Dragonspeaker",
    "{3}{R}{R}",
    "Legendary Planeswalker — Sarkhan",
    "Loyalty: 4",
    "+1: Until end of turn, Sarkhan becomes a legendary 4/4 red Dragon creature with flying, indestructible, and haste. (He doesn't lose loyalty while he's not a planeswalker.)",
    "−3: Sarkhan deals 4 damage to target creature.",
    "−6: You get an emblem with \"At the beginning of your draw step, draw two additional cards\" and \"At the beginning of your end step, discard your hand.\""
  ]

def sarkhansWhelp : CardDef :=
  fromOracle [
    "Sarkhan's Whelp",
    "{2}{R}",
    "Creature — Dragon",
    "2/2",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "Whenever you activate an ability of a Sarkhan planeswalker, this creature deals 1 damage to any target."
  ]

def savagePunch : CardDef :=
  fromOracle [
    "Savage Punch",
    "{1}{G}",
    "Sorcery",
    "Target creature you control fights target creature you don't control.",
    "Ferocious — The creature you control gets +2/+2 until end of turn before it fights if you control a creature with power 4 or greater."
  ]

def savannahSage : CardDef :=
  fromOracle [
    "Savannah Sage",
    "{1}{W}",
    "Creature — Cat Cleric",
    "2/2",
    "When this creature enters, you gain 2 life."
  ]

def scaleTheHeights : CardDef :=
  fromOracle [
    "Scale the Heights",
    "{2}{G}",
    "Sorcery",
    "Put a +1/+1 counter on up to one target creature. You gain 2 life. You may play an additional land this turn.",
    "Draw a card."
  ]

def scionSummoner : CardDef :=
  fromOracle [
    "Scion Summoner",
    "{2}{G}",
    "Creature — Eldrazi Drone",
    "2/2",
    "Devoid (This card has no color.)",
    "When this creature enters, create a 1/1 colorless Eldrazi Scion creature token. It has \"Sacrifice this token: Add {C}.\" ({C} represents colorless mana.)"
  ]

def scroungingBandar : CardDef :=
  fromOracle [
    "Scrounging Bandar",
    "{1}{G}",
    "Creature — Cat Monkey",
    "0/0",
    "This creature enters with two +1/+1 counters on it.",
    "At the beginning of your upkeep, you may move any number of +1/+1 counters from this creature onto another target creature."
  ]

def searingSpear : CardDef :=
  fromOracle [
    "Searing Spear",
    "{1}{R}",
    "Instant",
    "Searing Spear deals 3 damage to any target."
  ]

def selfAssembler : CardDef :=
  fromOracle [
    "Self-Assembler",
    "{5}",
    "Artifact Creature — Assembly-Worker",
    "4/4",
    "When this creature enters, you may search your library for an Assembly-Worker creature card, reveal it, put it into your hand, then shuffle."
  ]

def sentinelsOfGlenElendra : CardDef :=
  fromOracle [
    "Sentinels of Glen Elendra",
    "{3}{U}",
    "Creature — Faerie Soldier",
    "2/3",
    "Flash",
    "Flying"
  ]

def sereneSteward : CardDef :=
  fromOracle [
    "Serene Steward",
    "{1}{W}",
    "Creature — Human Cleric Ally",
    "2/2",
    "Whenever you gain life, you may pay {W}. If you do, put a +1/+1 counter on target creature."
  ]

def settleBeyondReality : CardDef :=
  fromOracle [
    "Settle Beyond Reality",
    "{4}{W}",
    "Sorcery",
    "Choose one or both —",
    "• Exile target creature you don't control.",
    "• Exile target creature you control, then return it to the battlefield under its owner's control."
  ]

def shadowbornDemon : CardDef :=
  fromOracle [
    "Shadowborn Demon",
    "{3}{B}{B}",
    "Creature — Demon",
    "5/6",
    "Flying",
    "When this creature enters, destroy target non-Demon creature.",
    "At the beginning of your upkeep, if there are fewer than six creature cards in your graveyard, sacrifice a creature."
  ]

def shamblingGhoul : CardDef :=
  fromOracle [
    "Shambling Ghoul",
    "{1}{B}",
    "Creature — Zombie",
    "2/3",
    "This creature enters tapped."
  ]

def shamblingSuit : CardDef :=
  fromOracle [
    "Shambling Suit",
    "{3}",
    "Artifact Creature — Construct",
    "*/3",
    "Shambling Suit's power is equal to the number of artifacts and/or enchantments you control."
  ]

def shaperApprentice : CardDef :=
  fromOracle [
    "Shaper Apprentice",
    "{1}{U}",
    "Creature — Merfolk Wizard",
    "2/1",
    "This creature has flying as long as you control another Merfolk."
  ]

def shimmerdriftVale : CardDef :=
  fromOracle [
    "Shimmerdrift Vale",
    "Snow Land",
    "This land enters tapped.",
    "As this land enters, choose a color.",
    "{T}: Add one mana of the chosen color."
  ]

def shiningArmor : CardDef :=
  fromOracle [
    "Shining Armor",
    "{1}{W}",
    "Artifact — Equipment",
    "Flash",
    "When this Equipment enters, attach it to target Knight you control.",
    "Equipped creature gets +0/+2 and has vigilance.",
    "Equip {3} ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def shreddedSails : CardDef :=
  fromOracle [
    "Shredded Sails",
    "{1}{R}",
    "Instant",
    "Choose one —",
    "• Destroy target artifact.",
    "• Shredded Sails deals 4 damage to target creature with flying.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def silverbackShaman : CardDef :=
  fromOracle [
    "Silverback Shaman",
    "{3}{G}{G}",
    "Creature — Ape Shaman",
    "5/4",
    "Trample",
    "When this creature dies, draw a card."
  ]

def simianBrawler : CardDef :=
  fromOracle [
    "Simian Brawler",
    "{3}{G}",
    "Creature — Ape Warrior",
    "3/3",
    "Discard a land card: This creature gets +1/+1 until end of turn."
  ]

def sinuousVermin : CardDef :=
  fromOracle [
    "Sinuous Vermin",
    "{1}{B}",
    "Creature — Rat Horror",
    "2/2",
    "{3}{B}{B}: Monstrosity 3. (If this creature isn't monstrous, put three +1/+1 counters on it and it becomes monstrous.)",
    "As long as this creature is monstrous, it has menace. (It can't be blocked except by two or more creatures.)"
  ]

def skilledAnimator : CardDef :=
  fromOracle [
    "Skilled Animator",
    "{2}{U}",
    "Creature — Human Artificer",
    "1/3",
    "When this creature enters, target artifact you control becomes an artifact creature with base power and toughness 5/5 for as long as this creature remains on the battlefield."
  ]

def skirsdagSupplicant : CardDef :=
  fromOracle [
    "Skirsdag Supplicant",
    "{2}{B}",
    "Creature — Human Cleric",
    "2/3",
    "{B}, {T}, Discard a card: Each player loses 2 life."
  ]

def skullslitherWorm : CardDef :=
  fromOracle [
    "Skullslither Worm",
    "{3}{B}",
    "Creature — Worm",
    "3/3",
    "When this creature enters, each opponent discards a card. For each opponent who can't, put two +1/+1 counters on this creature."
  ]

def skyhunterPatrol : CardDef :=
  fromOracle [
    "Skyhunter Patrol",
    "{2}{W}{W}",
    "Creature — Cat Knight",
    "2/3",
    "Flying, first strike (This creature can't be blocked except by creatures with flying or reach, and it deals combat damage before creatures without first strike.)"
  ]

def skyhunterProwler : CardDef :=
  fromOracle [
    "Skyhunter Prowler",
    "{2}{W}",
    "Creature — Cat Knight",
    "1/3",
    "Flying, vigilance (This creature can't be blocked except by creatures with flying or reach, and attacking doesn't cause this creature to tap.)"
  ]

def slingGangLieutenant : CardDef :=
  fromOracle [
    "Sling-Gang Lieutenant",
    "{3}{B}",
    "Creature — Goblin",
    "1/1",
    "When this creature enters, create two 1/1 red Goblin creature tokens.",
    "Sacrifice a Goblin: Target player loses 1 life and you gain 1 life."
  ]

def smolderingEfreet : CardDef :=
  fromOracle [
    "Smoldering Efreet",
    "{1}{R}",
    "Creature — Efreet Monk",
    "2/2",
    "When this creature dies, it deals 2 damage to you."
  ]

def soTiny : CardDef :=
  fromOracle [
    "So Tiny",
    "{U}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "Enchanted creature gets -2/-0. It gets -6/-0 instead as long as its controller has seven or more cards in their graveyard."
  ]

def sokenzanSmelter : CardDef :=
  fromOracle [
    "Sokenzan Smelter",
    "{1}{R}",
    "Creature — Goblin Artificer",
    "2/2",
    "At the beginning of combat on your turn, you may pay {1} and sacrifice an artifact. If you do, create a 3/1 red Construct artifact creature token with haste."
  ]

def soulcageFiend : CardDef :=
  fromOracle [
    "Soulcage Fiend",
    "{1}{B}{B}",
    "Creature — Demon",
    "3/2",
    "When this creature dies, each player loses 3 life."
  ]

def soulsMight : CardDef :=
  fromOracle [
    "Soul's Might",
    "{4}{G}",
    "Sorcery",
    "Put X +1/+1 counters on target creature, where X is that creature's power."
  ]

def sparkOfCreativity : CardDef :=
  fromOracle [
    "Spark of Creativity",
    "{R}",
    "Sorcery",
    "Choose target creature. Exile the top card of your library. You may have Spark of Creativity deal damage to that creature equal to the exiled card's mana value. If you don't, you may play that card until end of turn."
  ]

def sparkReaper : CardDef :=
  fromOracle [
    "Spark Reaper",
    "{2}{B}",
    "Creature — Zombie",
    "2/3",
    "{3}, Sacrifice a creature or planeswalker: You gain 1 life and draw a card."
  ]

def sparkmageApprentice : CardDef :=
  fromOracle [
    "Sparkmage Apprentice",
    "{1}{R}",
    "Creature — Human Wizard",
    "1/1",
    "When this creature enters, it deals 1 damage to any target."
  ]

def spawningPit : CardDef :=
  fromOracle [
    "Spawning Pit",
    "{2}",
    "Artifact",
    "Sacrifice a creature: Put a charge counter on this artifact.",
    "{1}, Remove two charge counters from this artifact: Create a 2/2 colorless Spawn artifact creature token."
  ]

def spearSpewer : CardDef :=
  fromOracle [
    "Spear Spewer",
    "{R}",
    "Creature — Goblin Warrior",
    "0/2",
    "Defender",
    "{T}: This creature deals 1 damage to each player."
  ]

def spectralHuntCaller : CardDef :=
  fromOracle [
    "Spectral Hunt-Caller",
    "{4}{G}",
    "Creature — Wolf Spirit",
    "4/4",
    "{5}{G}: Creatures you control get +1/+1 and gain trample until end of turn."
  ]

def spellstutterSprite : CardDef :=
  fromOracle [
    "Spellstutter Sprite",
    "{1}{U}",
    "Creature — Faerie Wizard",
    "1/1",
    "Flash",
    "Flying",
    "When this creature enters, counter target spell with mana value X or less, where X is the number of Faeries you control."
  ]

def spitefulPrankster : CardDef :=
  fromOracle [
    "Spiteful Prankster",
    "{2}{R}",
    "Creature — Devil",
    "3/2",
    "During your turn, this creature has first strike.",
    "Whenever another creature dies, this creature deals 1 damage to target player or planeswalker."
  ]

def sporebackWolf : CardDef :=
  fromOracle [
    "Sporeback Wolf",
    "{1}{G}",
    "Creature — Wolf",
    "2/2",
    "During your turn, this creature gets +0/+2."
  ]

def stalkingDrone : CardDef :=
  fromOracle [
    "Stalking Drone",
    "{1}{G}",
    "Creature — Eldrazi Drone",
    "2/2",
    "Devoid (This card has no color.)",
    "{C}: This creature gets +1/+2 until end of turn. Activate only once each turn. ({C} represents colorless mana.)"
  ]

def startlingDevelopment : CardDef :=
  fromOracle [
    "Startling Development",
    "{1}{U}",
    "Instant",
    "Until end of turn, target creature becomes a blue Serpent with base power and toughness 4/4.",
    "Cycling {1} ({1}, Discard this card: Draw a card.)"
  ]

def steelgazeGriffin : CardDef :=
  fromOracle [
    "Steelgaze Griffin",
    "{4}{U}",
    "Creature — Griffin",
    "2/4",
    "Flying",
    "Whenever you draw your second card each turn, this creature gets +2/+0 until end of turn."
  ]

def steppeLynx : CardDef :=
  fromOracle [
    "Steppe Lynx",
    "{W}",
    "Creature — Cat",
    "0/1",
    "Landfall — Whenever a land you control enters, this creature gets +2/+2 until end of turn."
  ]

def stonybrookAngler : CardDef :=
  fromOracle [
    "Stonybrook Angler",
    "{1}{U}",
    "Creature — Merfolk Wizard",
    "1/2",
    "{1}{U}, {T}: You may tap or untap target creature."
  ]

def stormFleetPyromancer : CardDef :=
  fromOracle [
    "Storm Fleet Pyromancer",
    "{4}{R}",
    "Creature — Human Pirate Wizard",
    "3/2",
    "Raid — When this creature enters, if you attacked this turn, this creature deals 2 damage to any target."
  ]

def stormSculptor : CardDef :=
  fromOracle [
    "Storm Sculptor",
    "{3}{U}",
    "Creature — Merfolk Wizard",
    "3/2",
    "This creature can't be blocked.",
    "When this creature enters, return a creature you control to its owner's hand."
  ]

def stranglingSpores : CardDef :=
  fromOracle [
    "Strangling Spores",
    "{3}{B}",
    "Instant",
    "Target creature gets -3/-3 until end of turn."
  ]

def suddenBreakthrough : CardDef :=
  fromOracle [
    "Sudden Breakthrough",
    "{1}{R}",
    "Instant",
    "Target creature gets +2/+0 and gains first strike until end of turn.",
    "Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def swaggeringCorsair : CardDef :=
  fromOracle [
    "Swaggering Corsair",
    "{2}{R}",
    "Creature — Human Pirate",
    "2/2",
    "Raid — This creature enters with a +1/+1 counter on it if you attacked this turn."
  ]

def swarmShambler : CardDef :=
  fromOracle [
    "Swarm Shambler",
    "{G}",
    "Creature — Fungus Beast",
    "0/0",
    "This creature enters with a +1/+1 counter on it.",
    "Whenever a creature you control with a +1/+1 counter on it becomes the target of a spell an opponent controls, create a 1/1 green Insect creature token.",
    "{1}, {T}: Put a +1/+1 counter on this creature."
  ]

def swiftKick : CardDef :=
  fromOracle [
    "Swift Kick",
    "{3}{R}",
    "Instant",
    "Target creature you control gets +1/+0 until end of turn. It fights target creature you don't control."
  ]

def synchronizedEviction : CardDef :=
  fromOracle [
    "Synchronized Eviction",
    "{4}{U}",
    "Instant",
    "This spell costs {2} less to cast if you control at least two creatures that share a creature type.",
    "Put target nonland permanent into its owner's library second from the top."
  ]

def takenumaBleeder : CardDef :=
  fromOracle [
    "Takenuma Bleeder",
    "{2}{B}",
    "Creature — Ogre Shaman",
    "3/3",
    "Whenever this creature attacks or blocks, you lose 1 life if you don't control a Demon."
  ]

def talonOfPain : CardDef :=
  fromOracle [
    "Talon of Pain",
    "{4}",
    "Artifact",
    "Whenever a source you control other than this artifact deals damage to an opponent, put a charge counter on this artifact.",
    "{X}, {T}, Remove X charge counters from this artifact: It deals X damage to any target."
  ]

def tamiyoTheMoonSage : CardDef :=
  fromOracle [
    "Tamiyo, the Moon Sage",
    "{3}{U}{U}",
    "Legendary Planeswalker — Tamiyo",
    "Loyalty: 4",
    "+1: Tap target permanent. It doesn't untap during its controller's next untap step.",
    "−2: Draw a card for each tapped creature target player controls.",
    "−8: You get an emblem with \"You have no maximum hand size\" and \"Whenever a card is put into your graveyard from anywhere, you may return it to your hand.\""
  ]

def taranikaAkroanVeteran : CardDef :=
  fromOracle [
    "Taranika, Akroan Veteran",
    "{1}{W}{W}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "Vigilance",
    "Whenever Taranika attacks, untap another target creature you control. Until end of turn, that creature has base power and toughness 4/4 and gains indestructible."
  ]

def taskForce : CardDef :=
  fromOracle [
    "Task Force",
    "{2}{W}",
    "Creature — Human Rebel",
    "1/3",
    "Whenever this creature becomes the target of a spell or ability, it gets +0/+3 until end of turn."
  ]

def teferisProtege : CardDef :=
  fromOracle [
    "Teferi's Protege",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/3",
    "{1}{U}, {T}: Draw a card, then discard a card."
  ]

def teferisPuzzleBox : CardDef :=
  fromOracle [
    "Teferi's Puzzle Box",
    "{4}",
    "Artifact",
    "At the beginning of each player's draw step, that player puts the cards in their hand on the bottom of their library in any order, then draws that many cards."
  ]

def temperedVeteran : CardDef :=
  fromOracle [
    "Tempered Veteran",
    "{1}{W}",
    "Creature — Human Knight",
    "1/2",
    "{W}, {T}: Put a +1/+1 counter on target creature with a +1/+1 counter on it.",
    "{4}{W}{W}, {T}: Put a +1/+1 counter on target creature."
  ]

def terminationFacilitator : CardDef :=
  fromOracle [
    "Termination Facilitator",
    "{1}{B}",
    "Creature — Human Assassin",
    "1/3",
    "{T}: Put a bounty counter on target creature or planeswalker. Activate only as a sorcery.",
    "Whenever a creature or planeswalker an opponent controls with a bounty counter on it is dealt damage, destroy it."
  ]

def tezzeretArtificeMaster : CardDef :=
  fromOracle [
    "Tezzeret, Artifice Master",
    "{3}{U}{U}",
    "Legendary Planeswalker — Tezzeret",
    "Loyalty: 5",
    "+1: Create a 1/1 colorless Thopter artifact creature token with flying.",
    "0: Draw a card. If you control three or more artifacts, draw two cards instead.",
    "−9: You get an emblem with \"At the beginning of your end step, search your library for a permanent card, put it onto the battlefield, then shuffle.\""
  ]

def thaumaturgesFamiliar : CardDef :=
  fromOracle [
    "Thaumaturge's Familiar",
    "{3}",
    "Artifact Creature — Bird",
    "1/3",
    "Flying",
    "When this creature enters, scry 1."
  ]

def theCircleOfLoyalty : CardDef :=
  fromOracle [
    "The Circle of Loyalty",
    "{4}{W}{W}",
    "Legendary Artifact",
    "Affinity for Knights (This spell costs {1} less to cast for each Knight you control.)",
    "Creatures you control get +1/+1.",
    "Whenever you cast a legendary spell, create a 2/2 white Knight creature token with vigilance.",
    "{3}{W}, {T}: Create a 2/2 white Knight creature token with vigilance."
  ]

def tivashGloomSummoner : CardDef :=
  fromOracle [
    "Tivash, Gloom Summoner",
    "{4}{B}",
    "Legendary Creature — Human Warlock",
    "4/4",
    "Lifelink",
    "At the beginning of your end step, if you gained life this turn, you may pay X life, where X is the amount of life you gained this turn. If you do, create an X/X black Demon creature token with flying."
  ]

def tolarianSentinel : CardDef :=
  fromOracle [
    "Tolarian Sentinel",
    "{3}{U}",
    "Creature — Human Spellshaper",
    "1/3",
    "Flying",
    "{U}, {T}, Discard a card: Return target permanent you control to its owner's hand."
  ]

def tomeAnima : CardDef :=
  fromOracle [
    "Tome Anima",
    "{3}{U}",
    "Creature — Spirit",
    "3/3",
    "This creature can't be blocked as long as you've drawn two or more cards this turn."
  ]

def torchCourier : CardDef :=
  fromOracle [
    "Torch Courier",
    "{R}",
    "Creature — Goblin",
    "1/1",
    "Haste",
    "Sacrifice this creature: Another target creature gains haste until end of turn."
  ]

def tormentedSoul : CardDef :=
  fromOracle [
    "Tormented Soul",
    "{B}",
    "Creature — Spirit",
    "1/1",
    "This creature can't block and can't be blocked."
  ]

def toweringGibbon : CardDef :=
  fromOracle [
    "Towering Gibbon",
    "{3}{G}",
    "Creature — Ape",
    "*/4",
    "Reach",
    "Towering Gibbon's power is equal to the greatest mana value among creatures you control."
  ]

def tragicLesson : CardDef :=
  fromOracle [
    "Tragic Lesson",
    "{2}{U}",
    "Instant",
    "Draw two cards. Then discard a card unless you return a land you control to its owner's hand."
  ]

def trainedCaracal : CardDef :=
  fromOracle [
    "Trained Caracal",
    "{W}",
    "Creature — Cat",
    "1/1",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)"
  ]

def troveOfTemptation : CardDef :=
  fromOracle [
    "Trove of Temptation",
    "{3}{R}",
    "Enchantment",
    "Each opponent must attack you or a planeswalker you control with at least one creature each combat if able.",
    "At the beginning of your end step, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def troveWarden : CardDef :=
  fromOracle [
    "Trove Warden",
    "{2}{W}{W}",
    "Creature — Cat Beast",
    "3/4",
    "Vigilance",
    "Landfall — Whenever a land you control enters, exile target permanent card with mana value 3 or less from your graveyard.",
    "When this creature dies, put each permanent card exiled with it onto the battlefield under the control of that card's owner."
  ]

def turntimberBasilisk : CardDef :=
  fromOracle [
    "Turntimber Basilisk",
    "{1}{G}{G}",
    "Creature — Basilisk",
    "2/1",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "Landfall — Whenever a land you control enters, you may have target creature block this creature this turn if able."
  ]

def uktabiOrangutan : CardDef :=
  fromOracle [
    "Uktabi Orangutan",
    "{2}{G}",
    "Creature — Ape",
    "2/2",
    "When this creature enters, destroy target artifact."
  ]

def universalAutomaton : CardDef :=
  fromOracle [
    "Universal Automaton",
    "{1}",
    "Artifact Creature — Shapeshifter",
    "1/1",
    "Changeling (This card is every creature type.)"
  ]

def unnaturalAggression : CardDef :=
  fromOracle [
    "Unnatural Aggression",
    "{2}{G}",
    "Instant",
    "Devoid (This card has no color.)",
    "Target creature you control fights target creature an opponent controls. If the creature an opponent controls would die this turn, exile it instead."
  ]

def unquestionedAuthority : CardDef :=
  fromOracle [
    "Unquestioned Authority",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, draw a card.",
    "Enchanted creature has protection from creatures."
  ]

def urzasFactory : CardDef :=
  fromOracle [
    "Urza's Factory",
    "Land — Urza's",
    "{T}: Add {C}.",
    "{7}, {T}: Create a 2/2 colorless Assembly-Worker artifact creature token."
  ]

def valorInAkros : CardDef :=
  fromOracle [
    "Valor in Akros",
    "{3}{W}",
    "Enchantment",
    "Whenever a creature you control enters, creatures you control get +1/+1 until end of turn."
  ]

def valorousSteed : CardDef :=
  fromOracle [
    "Valorous Steed",
    "{4}{W}",
    "Creature — Unicorn",
    "3/3",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "When this creature enters, create a 2/2 white Knight creature token with vigilance."
  ]

def vampireEnvoy : CardDef :=
  fromOracle [
    "Vampire Envoy",
    "{2}{B}",
    "Creature — Vampire Cleric Ally",
    "1/4",
    "Flying",
    "Whenever this creature becomes tapped, you gain 1 life."
  ]

def vaultRobber : CardDef :=
  fromOracle [
    "Vault Robber",
    "{1}{R}",
    "Creature — Dwarf Rogue",
    "1/3",
    "{1}, {T}, Exile a creature card from your graveyard: Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def vedalkenEngineer : CardDef :=
  fromOracle [
    "Vedalken Engineer",
    "{1}{U}",
    "Creature — Vedalken Artificer",
    "1/1",
    "{T}: Add two mana of any one color. Spend this mana only to cast artifact spells or activate abilities of artifacts."
  ]

def vendilionClique : CardDef :=
  fromOracle [
    "Vendilion Clique",
    "{1}{U}{U}",
    "Legendary Creature — Faerie Wizard",
    "3/1",
    "Flash",
    "Flying",
    "When Vendilion Clique enters, look at target player's hand. You may choose a nonland card from it. If you do, that player reveals the chosen card, puts it on the bottom of their library, then draws a card."
  ]

def verminGorger : CardDef :=
  fromOracle [
    "Vermin Gorger",
    "{1}{B}",
    "Creature — Vampire",
    "2/2",
    "{T}, Sacrifice another creature: Each opponent loses 2 life and you gain 2 life."
  ]

def wakeThrasher : CardDef :=
  fromOracle [
    "Wake Thrasher",
    "{2}{U}",
    "Creature — Merfolk Soldier",
    "1/1",
    "Whenever a permanent you control becomes untapped, this creature gets +1/+1 until end of turn."
  ]

def warNameAspirant : CardDef :=
  fromOracle [
    "War-Name Aspirant",
    "{1}{R}",
    "Creature — Human Warrior",
    "2/1",
    "Raid — This creature enters with a +1/+1 counter on it if you attacked this turn.",
    "This creature can't be blocked by creatures with power 1 or less."
  ]

def warcryPhoenix : CardDef :=
  fromOracle [
    "Warcry Phoenix",
    "{3}{R}",
    "Creature — Phoenix",
    "2/2",
    "Flying, haste",
    "Whenever you attack with three or more creatures, you may pay {2}{R}. If you do, return this card from your graveyard to the battlefield tapped and attacking."
  ]

def wardenOfGeometries : CardDef :=
  fromOracle [
    "Warden of Geometries",
    "{4}",
    "Creature — Eldrazi Drone",
    "2/3",
    "Vigilance",
    "{T}: Add {C}. ({C} represents colorless mana.)"
  ]

def warpedLandscape : CardDef :=
  fromOracle [
    "Warped Landscape",
    "Land",
    "{T}: Add {C}.",
    "{2}, {T}, Sacrifice this land: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def watertrapWeaver : CardDef :=
  fromOracle [
    "Watertrap Weaver",
    "{2}{U}",
    "Creature — Merfolk Wizard",
    "2/2",
    "When this creature enters, tap target creature an opponent controls. That creature doesn't untap during its controller's next untap step."
  ]

def weaponRack : CardDef :=
  fromOracle [
    "Weapon Rack",
    "{4}",
    "Artifact",
    "This artifact enters with three +1/+1 counters on it.",
    "{T}: Move a +1/+1 counter from this artifact onto target creature. Activate only as a sorcery."
  ]

def weightOfConscience : CardDef :=
  fromOracle [
    "Weight of Conscience",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't attack.",
    "Tap two untapped creatures you control that share a creature type: Exile enchanted creature."
  ]

def weldfastWingsmith : CardDef :=
  fromOracle [
    "Weldfast Wingsmith",
    "{3}{U}",
    "Creature — Human Artificer",
    "3/3",
    "Whenever an artifact you control enters, this creature gains flying until end of turn."
  ]

def weldingSparks : CardDef :=
  fromOracle [
    "Welding Sparks",
    "{2}{R}",
    "Instant",
    "Welding Sparks deals X damage to target creature, where X is 3 plus the number of artifacts you control."
  ]

def wickedGuardian : CardDef :=
  fromOracle [
    "Wicked Guardian",
    "{3}{B}",
    "Creature — Human Noble",
    "4/2",
    "When this creature enters, you may have it deal 2 damage to another creature you control. If you do, draw a card."
  ]

def wickedWolf : CardDef :=
  fromOracle [
    "Wicked Wolf",
    "{2}{G}{G}",
    "Creature — Wolf",
    "3/3",
    "When this creature enters, it fights up to one target creature you don't control.",
    "Sacrifice a Food: Put a +1/+1 counter on this creature. It gains indestructible until end of turn. Tap it."
  ]

def wilyBandar : CardDef :=
  fromOracle [
    "Wily Bandar",
    "{G}",
    "Creature — Cat Monkey",
    "1/1",
    "{2}{G}: This creature gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def windriderPatrol : CardDef :=
  fromOracle [
    "Windrider Patrol",
    "{3}{U}{U}",
    "Creature — Merfolk Wizard",
    "4/3",
    "Flying",
    "Whenever this creature deals combat damage to a player, scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)"
  ]

def wintersRest : CardDef :=
  fromOracle [
    "Winter's Rest",
    "{1}{U}",
    "Snow Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, tap enchanted creature.",
    "As long as you control another snow permanent, enchanted creature doesn't untap during its controller's untap step."
  ]

def wispweaverAngel : CardDef :=
  fromOracle [
    "Wispweaver Angel",
    "{4}{W}{W}",
    "Creature — Angel",
    "4/4",
    "Flying",
    "When this creature enters, you may exile another target creature you control, then return that card to the battlefield under its owner's control."
  ]

def wizardMentor : CardDef :=
  fromOracle [
    "Wizard Mentor",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/2",
    "{T}: Return this creature and target creature you control to their owner's hand."
  ]

def wolfsQuarry : CardDef :=
  fromOracle [
    "Wolf's Quarry",
    "{4}{G}{G}",
    "Sorcery",
    "Create three 1/1 green Boar creature tokens with \"When this token dies, create a Food token.\" (A Food token is an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def wolverineRiders : CardDef :=
  fromOracle [
    "Wolverine Riders",
    "{4}{G}{G}",
    "Creature — Elf Warrior",
    "4/4",
    "At the beginning of each upkeep, create a 1/1 green Elf Warrior creature token.",
    "Whenever another Elf you control enters, you gain life equal to its toughness."
  ]

def woodbornBehemoth : CardDef :=
  fromOracle [
    "Woodborn Behemoth",
    "{3}{G}{G}",
    "Creature — Elemental",
    "4/4",
    "As long as you control eight or more lands, this creature gets +4/+4 and has trample. (It can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def yidaroWanderingMonster : CardDef :=
  fromOracle [
    "Yidaro, Wandering Monster",
    "{5}{R}{R}",
    "Legendary Creature — Dinosaur Turtle",
    "8/8",
    "Trample, haste",
    "Cycling {1}{R}",
    "When you cycle this card, shuffle it into your library from your graveyard. If you've cycled a card named Yidaro, Wandering Monster four or more times this game, put it onto the battlefield from your graveyard instead. (Do this before you draw.)"
  ]

def zaskSkitteringSwarmlord : CardDef :=
  fromOracle [
    "Zask, Skittering Swarmlord",
    "{3}{G}{G}",
    "Legendary Creature — Insect",
    "5/5",
    "You may play lands and cast Insect spells from your graveyard.",
    "Whenever another Insect you control dies, put it on the bottom of its owner's library, then mill two cards. (Put the top two cards of your library into your graveyard.)",
    "{1}{B/G}: Target Insect gets +1/+0 and gains deathtouch until end of turn. ({B/G} can be paid with either {B} or {G}.)"
  ]

def zendikarsRoil : CardDef :=
  fromOracle [
    "Zendikar's Roil",
    "{3}{G}{G}",
    "Enchantment",
    "Landfall — Whenever a land you control enters, create a 2/2 green Elemental creature token."
  ]

/-- Every unique playable card in *Jumpstart 2022* (J22). -/
@[irreducible, noinline] def jumpstart2022Cards : Array CardDef := #[
  academyJourneymage,
  acrobaticManeuver,
  actOnImpulse,
  adventuringGear,
  adventurousImpulse,
  aerialModification,
  aeronautTinkerer,
  aetherSpellbomb,
  aethershieldArtificer,
  aftershock,
  agrusKosEternalSoldier,
  ajaniStrengthOfThePride,
  ajanisPridemate,
  alandraSkyDreamer,
  alchemistsVial,
  alleyStrangler,
  alseidOfLifesBounty,
  amoeboidChangeling,
  anchorToTheAether,
  ancientCraving,
  ancientStirrings,
  angelOfFlightAlabaster,
  angelicCub,
  angelicEdict,
  angelicPage,
  angelicProtector,
  anointerOfValor,
  apothecaryGeist,
  aquaticIncursion,
  aradaraExpress,
  archonOfJustice,
  archonOfSunsGrace,
  ardozCobblerOfWar,
  arlinnVoiceOfThePack,
  armsDealer,
  arrest,
  artificersEpiphany,
  ashBarrens,
  ashcoatOfTheShadowSwarm,
  assemblyWorker,
  attendedHealer,
  auguryOwl,
  auntieBlyteBadInfluence,
  auramancer,
  avalancheCaller,
  avengerOfZendikar,
  aviationPioneer,
  axgardCavalry,
  bagOfHolding,
  balanWanderingKnight,
  balothWoodcrasher,
  bandTogether,
  banefire,
  barrageOgre,
  barrinTolarianArchmage,
  basrisAcolyte,
  battleSquadron,
  benalishHonorGuard,
  benevolentHydra,
  bergStrider,
  biblioplexKraken,
  bigScore,
  blackCat,
  blaze,
  blessedDefiance,
  blessedSanctuary,
  blessedSpirits,
  blightKeeper,
  blightedFen,
  blisterpod,
  blisterspitGremlin,
  bloodArtist,
  bloodAspirant,
  bloodPrice,
  bloodbondVampire,
  bloodhazeWolverine,
  bloodlinePretender,
  bloodthirstyAerialist,
  bloodtracker,
  bogardanDragonheart,
  boltHound,
  bondersEnclave,
  bonePicker,
  borderlandMarauder,
  boundingWolf,
  brazenCannonade,
  brazenFreebooter,
  brazenWolves,
  briarpackAlpha,
  brightmare,
  brinebornCutthroat,
  bringToTrial,
  bristlingBoar,
  brokenBond,
  broodMonitor,
  builtToLast,
  burglarRat,
  burnBright,
  buryInBooks,
  cageOfHands,
  campusGuide,
  canopyBaloth,
  captainLanneryStorm,
  captivatingUnicorn,
  catalystElemental,
  caughtInTheBrights,
  causticCaterpillar,
  cavalryDrillmaster,
  cellarDoor,
  cemeteryRecruitment,
  certainDeath,
  chainsOfCustody,
  challengerTroll,
  chandraFlamesFury,
  chandrasMagmutt,
  chandrasPyreling,
  chandrasPyrohelix,
  chandrasSpitfire,
  chillerpillar,
  chillingTrap,
  chitteringRats,
  circuitMender,
  clockworkHydra,
  coalbornEntity,
  coalhaulerSwine,
  cogworkAssembler,
  coldsteelHeart,
  colossalDreadmaw,
  colossalMajesty,
  combatProfessor,
  condescend,
  conductorOfCacophony,
  coneOfFlame,
  consignToThePit,
  corpseChurn,
  courserOfKruphix,
  crashingTide,
  crawlingSensation,
  creeperhulk,
  creepingBloodsucker,
  cripplingChill,
  crowOfDarkTidings,
  cruelSadist,
  cryptRats,
  crypticSerpent,
  cultivate,
  cyclopsElectromancer,
  danceWithDevils,
  danithaCapashenParagon,
  daringPiracy,
  dawnOfHope,
  dawningAngel,
  daybreakChaplain,
  daybreakCharger,
  deadWeight,
  deadbridgeGoliath,
  deadlyPlot,
  deathWind,
  deathbloomThallid,
  deathbringerRegent,
  declareDominance,
  decreeOfJustice,
  deemWorthy,
  defyDeath,
  demonOfCatastrophes,
  demonicGifts,
  demonsDisciple,
  demonsGrasp,
  desertOfTheMindful,
  destructiveTampering,
  devouringLight,
  devouringSwarm,
  diabolicEdict,
  discipleOfPerdition,
  dismiss,
  distinguishedConjurer,
  divineArrow,
  divineVerdict,
  djinnOfWishes,
  domesticatedHydra,
  doomedDissenter,
  doomedTraveler,
  dragUnder,
  dragonBlood,
  dragonEgg,
  dragonFodder,
  dragonMage,
  dragonlordsServant,
  dragonsHoard,
  dragonspeakerShaman,
  drannithStinger,
  dreadPresence,
  dreadRider,
  dreadSlaver,
  dreadfulApathy,
  dreadhound,
  drownyardExplorers,
  drowsingTyrannodon,
  drudgeBeetle,
  duneBeetle,
  durableCoilbug,
  duskshellCrawler,
  dutifulReplicator,
  dwynensElite,
  eatenAlive,
  edificeOfAuthority,
  eidolonOfRhetoric,
  elderleafMentor,
  electricRevelation,
  electrify,
  eliteInstructor,
  elvenBow,
  elvishRejuvenator,
  elvishWarmaster,
  emancipationAngel,
  emielTheBlessed,
  endbringer,
  endlessRanksOfTheDead,
  engulfingSlagwurm,
  enlarge,
  epicureOfBlood,
  erdwalIlluminator,
  eternitySnare,
  eviscerate,
  evolvingWilds,
  expeditionMap,
  explorersScope,
  exsanguinate,
  eyekite,
  faerieFormation,
  faerieSeer,
  faerieVandal,
  faithsFetters,
  falkenrathNoble,
  fallowsage,
  fanaticalFirebrand,
  favoredOfIroas,
  feastOfBlood,
  feastOnTheFallen,
  feedThePack,
  felidarCub,
  felidarRetreat,
  feralHydra,
  ferociousPup,
  fertilid,
  ferventStrike,
  festeringEvil,
  fetidImp,
  fierceWitchstalker,
  fieryConclusion,
  fieryIntervention,
  filigreeAttendant,
  firebolt,
  firecannonBlast,
  fireslinger,
  flameLash,
  flamebladeAdept,
  flamesOfTheFirebrand,
  fleetingDistraction,
  flickerOfFate,
  floodhound,
  flourishingHunter,
  forcedWorship,
  forest,
  forgottenCave,
  frenziedGoblin,
  frontierMastodon,
  frostpeakYeti,
  fungalInfection,
  furnaceWhelp,
  gadrakTheCrownScourge,
  gaeasProtector,
  gallantCavalry,
  gallowsWarden,
  gavonyUnhallowed,
  gearseekerSerpent,
  gearsmithGuardian,
  gearsmithProdigy,
  ghirapurGuide,
  ghoulraiser,
  ghoulsFeast,
  giantCaterpillar,
  giantLadybug,
  giantOx,
  gideonChampionOfJustice,
  gideonsLawkeeper,
  giftOfTheGargantuan,
  gigantoplasm,
  gleamingBarrier,
  glenElendraPranksters,
  glintHornBuccaneer,
  gloryBearers,
  gnawingZombie,
  goForBlood,
  goblinArtillery,
  goblinGrenade,
  goblinOriflamme,
  goblinPsychopath,
  goblinRabblemaster,
  goblinRally,
  goblinResearcher,
  goblinTrailblazer,
  goblinWarchief,
  goldhound,
  goldnightCommander,
  goldspanDragon,
  goldveinPick,
  golemArtisan,
  goreclawTerrorOfQalSisma,
  gorgingVulture,
  grafHarvest,
  gravebladeMarauder,
  gravecrawler,
  gravedigger,
  grotagNightRunner,
  grotesqueMutation,
  groundswell,
  hammerOfRuin,
  hangarbackWalker,
  harbingerOfTheTides,
  havenwoodWurm,
  heartPiercerBow,
  hedronArchive,
  heirloomBlade,
  herosBlade,
  hieroglyphicIllumination,
  holdForQuestioning,
  hoodedAssassin,
  hootingMandrills,
  hordelingOutburst,
  hotshotMechanic,
  hourOfReckoning,
  howlOfTheHunt,
  howlgeist,
  hungerOfTheHowlpack,
  hungryFlames,
  huntersEdge,
  hydrasGrowth,
  ibHalfheartGoblinTactician,
  icebindPillar,
  igniteTheFuture,
  illGottenInheritance,
  ilysianCaryatid,
  immersturmRaider,
  impeccableTiming,
  impendingDoom,
  imperialAerosaur,
  imperialRecoveryUnit,
  imperiousPerfect,
  improvisedWeaponry,
  infantryVeteran,
  infernalIdol,
  infiltrationLens,
  ingeniousLeonin,
  innerDemon,
  inspiringCleric,
  inspiringOverseer,
  instrumentsOfWar,
  interpretTheSigns,
  irencragPyromancer,
  iridescentHornbeetle,
  ironBully,
  ironshellBeetle,
  irreverentRevelers,
  isamaruHoundOfKonda,
  island,
  isuTheAbominable,
  ivyLaneDenizen,
  jaceArcaneStrategist,
  jacesScrutiny,
  joustingLance,
  juggernaut,
  justiciarsPortal,
  kalastriaNightwatch,
  kamiOfAncientLaw,
  karfellKennelMaster,
  karganDragonrider,
  kariZevSkyshipRaider,
  karnLiberated,
  kasminaEnigmaticMentor,
  keldonRaider,
  kenessosPriestOfThassa,
  kessigCagebreakers,
  khalniHeartExpedition,
  kiboUktabiPrince,
  kikiJikiMirrorBreaker,
  kingOfThePride,
  kitesail,
  kitsuneAce,
  kothophedSoulHoarder,
  kraulForagers,
  kraulHarpooner,
  kraulSwarm,
  kraulWarrior,
  krenkoMobBoss,
  kujarSeedsculptor,
  kuldothaFlamefiend,
  kwendePrideOfFemeref,
  lathlissDragonQueen,
  launchMishap,
  lavaSerpent,
  lavastepRaider,
  lawRuneEnforcer,
  layClaim,
  leaveInTheDust,
  leechriddenSwamp,
  leoninScimitar,
  leoninSnarecaster,
  leoninWarleader,
  libraryLarcenist,
  lightOfHope,
  lightningAxe,
  lilianaDeathsMajesty,
  lilianasElite,
  lilianasMastery,
  lilianasSteward,
  litaMechanicalEngineer,
  littjaraKinseekers,
  locthwainGargoyle,
  lookoutsDispersal,
  lordOfTheAccursed,
  loxodonWarhammer,
  lumengridSentinel,
  lurkingDeadeye,
  lyraDawnbringer,
  lysAlanaHuntmaster,
  maalfeldTwins,
  madRatter,
  magmaticChanneler,
  magnanimousMagistrate,
  magnifyingGlass,
  makeAStand,
  mammothSpider,
  manakin,
  mantleOfTides,
  maraudingBlightPriest,
  maraudingBoneslasher,
  marduHeartPiercer,
  maritLagesSlumber,
  markovWarlord,
  martyrsSoul,
  massacreWurm,
  masterOfTheWildHunt,
  mastersRebuke,
  mausoleumGuard,
  mechanizedProduction,
  memorialToGenius,
  merfolkPupil,
  merfolkSovereign,
  merrowReejerey,
  mesaLynx,
  meteorGolem,
  michikoKondaTruthSeeker,
  midnightGuard,
  mightOfTheMasses,
  mildManneredLibrarian,
  militaryIntelligence,
  miraculousRecovery,
  mireBlight,
  mireTriton,
  mirrorImage,
  mishrasFactory,
  mistwalker,
  mizzixReplicaRider,
  moldgrafMillipede,
  momentOfCraving,
  momentOfTriumph,
  monkeyCage,
  moodmarkPainter,
  moonfolkPuzzlemaker,
  moonlightHunt,
  morkrutBanshee,
  mortuaryMire,
  mountain,
  mudbuttonTorchrunner,
  multipleChoice,
  murderInvestigation,
  muxusGoblinGrandee,
  mysticSkyfish,
  nagaVitalist,
  nantukoCultivator,
  necromancersStockpile,
  necroticWound,
  nessianHornbeetle,
  nestRobber,
  nestedGhoul,
  neutralize,
  nezumiBoneReader,
  nightguardPatrol,
  nightpackAmbusher,
  ninthBridgePatrol,
  nirkanaAssassin,
  noEscape,
  notForgotten,
  oashraCultivator,
  oathswornVampire,
  obNixilisTheHateTwisted,
  obNixilissCruelty,
  octoprophet,
  ogreBattlecaster,
  ogreSlumlord,
  onduGiant,
  oneWithTheWind,
  oneirophage,
  ophiomancer,
  opt,
  ordealOfNylea,
  ordealOfPurphoros,
  orderOfTheGoldenCricket,
  orneryDilophosaur,
  ossuaryRats,
  outnumber,
  overcome,
  overgrowth,
  oversoldCemetery,
  overwhelmedApprentice,
  packsongPup,
  panharmonicon,
  paradiseDruid,
  peacewalkerColossus,
  perilousVoyage,
  pestermite,
  pestilentWolf,
  phalanxTactics,
  phantomNantuko,
  phyrexianDebaser,
  phyrexianIronfoot,
  phyrexianPlaguelord,
  phyrexianReclamation,
  pierceStrider,
  pilferingHawk,
  pilgrimOfTheAges,
  pilgrimsEye,
  pillarOfFlame,
  pillardropRescuer,
  piousWayfarer,
  piranhaMarsh,
  piratedCopy,
  pitKeeper,
  plagueSpitter,
  plaguecrafter,
  plains,
  planarAtlas,
  plunderingPredator,
  pounce,
  pouncingLynx,
  predatorsHowl,
  preordain,
  presenceOfGond,
  pressForAnswers,
  prestonTheVanisher,
  preyUpon,
  pricklyMarmoset,
  pridemalkin,
  priestOfTheBloodRite,
  primevalHerald,
  primordialHydra,
  professionalFaceBreaker,
  prowlingFelidar,
  prowlingSerpopard,
  psychosisCrawler,
  pyreSledgeArsonist,
  quakefootCyclops,
  quarryBeetle,
  radiantsJudgment,
  raidersKarve,
  rakingClaws,
  ramThrough,
  rambunctiousMutt,
  rampagingBaloths,
  rampagingGrowth,
  rapaciousDragon,
  ravenousGiant,
  razeTheEffigy,
  reaperFromTheAbyss,
  reassemblingSkeleton,
  reaveSoul,
  recklessAmplimancer,
  recklessFireweaver,
  reclamationSage,
  regalCaracal,
  relentlessPursuit,
  renegadeDemon,
  renownedWeaponsmith,
  reptilianReflection,
  restorationAngel,
  returnedReveler,
  revenant,
  rhonasTheIndomitable,
  rhysticStudy,
  riggingRunner,
  righteousValkyrie,
  righteousness,
  ripscalePredator,
  riverSneak,
  roarOfChallenge,
  rodolfDuskbringer,
  rootingMoloch,
  rootsOfWisdom,
  rosethornHalberd,
  ruinInTheirWake,
  rummagingGoblin,
  runadiBehemothCaller,
  runedServitor,
  rushOfAdrenaline,
  ruthlessDisposal,
  sageOfTheFalls,
  sagesReverie,
  sagesRowSavant,
  saltwaterStalwart,
  sanctumGargoyle,
  sandstoneBridge,
  sarkhanTheDragonspeaker,
  sarkhansRage,
  sarkhansWhelp,
  savagePunch,
  savannahLions,
  savannahSage,
  scaleTheHeights,
  scionSummoner,
  scorchingDragonfire,
  scroungingBandar,
  seafloorOracle,
  searingSpear,
  seatOfTheSynod,
  seizanPerverterOfTruth,
  seizeTheStorm,
  selfAssembler,
  selflessSpirit,
  sellerOfSongbirds,
  sentinelsOfGlenElendra,
  sereneSteward,
  serumVisions,
  servantOfTheScale,
  settleBeyondReality,
  shadowbornDemon,
  shamblingGhoul,
  shamblingSuit,
  shaperApprentice,
  shimmerDragon,
  shimmerdriftVale,
  shiningArmor,
  shreddedSails,
  sigilOfTheEmptyThrone,
  silverbackShaman,
  simianBrawler,
  sinuousVermin,
  skilledAnimator,
  skirsdagHighPriest,
  skirsdagSupplicant,
  skullslitherWorm,
  skyhunterPatrol,
  skyhunterProwler,
  slingGangLieutenant,
  smolderingEfreet,
  snappingGnarlid,
  snowCoveredIsland,
  soTiny,
  sokenzanSmelter,
  solemnSimulacrum,
  soulRead,
  soulcageFiend,
  soulsMight,
  sparkOfCreativity,
  sparkReaper,
  sparkmageApprentice,
  sparktongueDragon,
  spawningPit,
  spearSpewer,
  spectralHuntCaller,
  spectralSailor,
  spectralSteel,
  spellgorgerWeird,
  spellstutterSprite,
  spiritedCompanion,
  spitefulPrankster,
  sporebackWolf,
  stalkingDrone,
  stalwartValkyrie,
  starnheimAspirant,
  starstorm,
  startlingDevelopment,
  steelOverseer,
  steelgazeGriffin,
  steppeLynx,
  stingingLionfish,
  stitchersSupplier,
  stolenByTheFae,
  stonybrookAngler,
  stormFleetPyromancer,
  stormSculptor,
  stranglingSpores,
  subterraneanScout,
  suddenBreakthrough,
  suspiciousShambler,
  svyelunOfSeaAndSky,
  swaggeringCorsair,
  swamp,
  swarmOfBloodflies,
  swarmShambler,
  swiftKick,
  synchronizedEviction,
  syrAlinTheLionsClaw,
  syrElenoraTheDiscerning,
  syrKonradTheGrim,
  takenumaBleeder,
  talonOfPain,
  tamiyoTheMoonSage,
  tamiyosJournal,
  taranikaAkroanVeteran,
  taskForce,
  teferisProtege,
  teferisPuzzleBox,
  temperedVeteran,
  terminationFacilitator,
  tezzeretArtificeMaster,
  thaumaturgesFamiliar,
  theCircleOfLoyalty,
  thermoAlchemist,
  thopterSpyNetwork,
  thrabenInspector,
  thrashingBrontodon,
  thrillOfPossibility,
  thrivingBluff,
  thrivingGrove,
  thrivingHeath,
  thrivingIsle,
  thrivingMoor,
  titanicBrawl,
  titansPresence,
  tivashGloomSummoner,
  tolarianKraken,
  tolarianSentinel,
  tomeAnima,
  torchCourier,
  tormentedSoul,
  tormentingVoice,
  toweringGibbon,
  tragicLesson,
  tragicSlip,
  trainedCaracal,
  transcendentEnvoy,
  treeOfPerdition,
  treetopVillage,
  triplicateSpirits,
  triskaidekaphobia,
  tritonShorestalker,
  troveOfTemptation,
  troveWarden,
  turntimberBasilisk,
  typhoidRats,
  uktabiOrangutan,
  ulcerate,
  undeadAugur,
  underseaInvader,
  universalAutomaton,
  universalSolvent,
  unnaturalAggression,
  unquestionedAuthority,
  urzasFactory,
  urzasMine,
  urzasPowerPlant,
  urzasTower,
  valkyrieHarbinger,
  valorInAkros,
  valorousStance,
  valorousSteed,
  vampireEnvoy,
  vampiricRites,
  vaultRobber,
  vedalkenEngineer,
  vendilionClique,
  verminGorger,
  vialOfDragonfire,
  viashinoPyromancer,
  villageRites,
  vitoThornOfTheDuskRose,
  volleyVeteran,
  wailingGhoul,
  wakeThrasher,
  wakedancer,
  walkingBallista,
  warNameAspirant,
  warcryPhoenix,
  wardenOfGeometries,
  warpedLandscape,
  wastes,
  watertrapWeaver,
  wavebreakHippocamp,
  weaponRack,
  weaselbackRedcap,
  weightOfConscience,
  weldfastWingsmith,
  weldingSparks,
  whirlerRogue,
  whirlermaker,
  wickedGuardian,
  wickedWolf,
  wildbornPreserver,
  wildfireElemental,
  wilyBandar,
  windriderPatrol,
  wintersRest,
  wispweaverAngel,
  witchsCauldron,
  wizardMentor,
  wolfkinBond,
  wolfsQuarry,
  wolfwillowHaven,
  wolverineRiders,
  woodbornBehemoth,
  woodlandChampion,
  worldBreaker,
  yargleGluttonOfUrborg,
  yidaroWanderingMonster,
  youngPyromancer,
  youngWolf,
  zaskSkitteringSwarmlord,
  zendikarsRoil
]

end Mtg.Engine.Catalog
