import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.LorwynEclipsed
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.TarkirDragonstorm

/-!
# Bloomburrow catalog

Oracle characteristics for every unique playable card in
*Bloomburrow* (BLB). Each new card is defined by its official
Gatherer Oracle text, and every rules line is modeled: no card keeps a line as
printed text. Reprints already defined in earlier catalog modules (the five
basic lands, `Banishing Light`, `Blossoming Sands`, `Clifftop Lookout`, `Consumed by Greed`, `Diresight`, `Dragonhawk, Fate's Tempest`, `Fabled Passage`, `Giant Growth`, `Hop to It`, `Lightshell Duo`, `Patchwork Banner`, `Repel Calamity`, `Run Away Together`, `Scrapshooter`, `Stargaze`, `Stormcatch Mentor`, `Swiftwater Cliffs`, `Three Tree Mascot`, and `Uncharted Haven`) are reused directly.

Source: Gatherer set `BLB` (https://gatherer.wizards.com/sets/BLB; 397 English
printings deduplicating to 279 unique playable Oracle cards: 255 new cards
plus 24 reprints). When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def agateAssault : CardDef :=
  fromOracle [
    "Agate Assault",
    "{2}{R}",
    "Sorcery",
    "Choose one —",
    "• Agate Assault deals 4 damage to target creature. If that creature would die this turn, exile it instead.",
    "• Exile target artifact."
  ]

def agateBladeAssassin : CardDef :=
  fromOracle [
    "Agate-Blade Assassin",
    "{1}{B}",
    "Creature — Lizard Assassin",
    "1/3",
    "Whenever this creature attacks, defending player loses 1 life and you gain 1 life."
  ]

def alaniasPathmaker : CardDef :=
  fromOracle [
    "Alania's Pathmaker",
    "{3}{R}",
    "Creature — Otter Wizard",
    "4/2",
    "When this creature enters, exile the top card of your library. Until the end of your next turn, you may play that card."
  ]

def alaniaDivergentStorm : CardDef :=
  fromOracle [
    "Alania, Divergent Storm",
    "{3}{U}{R}",
    "Legendary Creature — Otter Wizard",
    "3/5",
    "Whenever you cast a spell, if it's the first instant spell, the first sorcery spell, or the first Otter spell other than Alania you've cast this turn, you may have target opponent draw a card. If you do, copy that spell. You may choose new targets for the copy."
  ]

def artistsTalent : CardDef :=
  fromOracle [
    "Artist's Talent",
    "{1}{R}",
    "Enchantment — Class",
    "(Gain the next level as a sorcery to add its ability.)",
    "Whenever you cast a noncreature spell, you may discard a card. If you do, draw a card.",
    "{2}{R}: Level 2",
    "Noncreature spells you cast cost {1} less to cast.",
    "{2}{R}: Level 3",
    "If a source you control would deal noncombat damage to an opponent or a permanent an opponent controls, it deals that much damage plus 2 instead."
  ]

def azureBeastbinder : CardDef :=
  fromOracle [
    "Azure Beastbinder",
    "{1}{U}",
    "Creature — Rat Rogue",
    "1/3",
    "Vigilance",
    "This creature can't be blocked by creatures with power 2 or greater.",
    "Whenever this creature attacks, up to one target artifact, creature, or planeswalker an opponent controls loses all abilities until your next turn. If it's a creature, it also has base power and toughness 2/2 until your next turn."
  ]

def bakersbaneDuo : CardDef :=
  fromOracle [
    "Bakersbane Duo",
    "{1}{G}",
    "Creature — Squirrel Raccoon",
    "2/2",
    "When this creature enters, create a Food token.",
    "Whenever you expend 4, this creature gets +1/+1 until end of turn. (You expend 4 as you spend your fourth total mana to cast spells during a turn.)"
  ]

def banditsTalent : CardDef :=
  fromOracle [
    "Bandit's Talent",
    "{1}{B}",
    "Enchantment — Class",
    "(Gain the next level as a sorcery to add its ability.)",
    "When this Class enters, each opponent discards two cards unless they discard a nonland card.",
    "{B}: Level 2",
    "At the beginning of each opponent's upkeep, if that player has one or fewer cards in hand, they lose 2 life.",
    "{3}{B}: Level 3",
    "At the beginning of your draw step, draw an additional card for each opponent who has one or fewer cards in hand."
  ]

def barkKnuckleBoxer : CardDef :=
  fromOracle [
    "Bark-Knuckle Boxer",
    "{1}{G}",
    "Creature — Raccoon Berserker",
    "3/2",
    "Whenever you expend 4, this creature gains indestructible until end of turn. (You expend 4 as you spend your fourth total mana to cast spells during a turn.)"
  ]

def barkformHarvester : CardDef :=
  fromOracle [
    "Barkform Harvester",
    "{3}",
    "Artifact Creature — Shapeshifter",
    "2/3",
    "Changeling (This card is every creature type.)",
    "Reach",
    "{2}: Put target card from your graveyard on the bottom of your library."
  ]

def baylenTheHaymaker : CardDef :=
  fromOracle [
    "Baylen, the Haymaker",
    "{R}{G}{W}",
    "Legendary Creature — Rabbit Warrior",
    "4/3",
    "Tap two untapped tokens you control: Add one mana of any color.",
    "Tap three untapped tokens you control: Draw a card.",
    "Tap four untapped tokens you control: Put three +1/+1 counters on Baylen. It gains trample until end of turn."
  ]

def bellowingCrier : CardDef :=
  fromOracle [
    "Bellowing Crier",
    "{1}{U}",
    "Creature — Frog Advisor",
    "2/1",
    "When this creature enters, draw a card, then discard a card."
  ]

def bezaTheBoundingSpring : CardDef :=
  fromOracle [
    "Beza, the Bounding Spring",
    "{2}{W}{W}",
    "Legendary Creature — Elemental Elk",
    "4/5",
    "When Beza enters, create a Treasure token if an opponent controls more lands than you. You gain 4 life if an opponent has more life than you. Create two 1/1 blue Fish creature tokens if an opponent controls more creatures than you. Draw a card if an opponent has more cards in hand than you."
  ]

def blacksmithsTalent : CardDef :=
  fromOracle [
    "Blacksmith's Talent",
    "{R}",
    "Enchantment — Class",
    "(Gain the next level as a sorcery to add its ability.)",
    "When this Class enters, create a colorless Equipment artifact token named Sword with \"Equipped creature gets +1/+1\" and equip {2}.",
    "{2}{R}: Level 2",
    "At the beginning of combat on your turn, attach target Equipment you control to up to one target creature you control.",
    "{3}{R}: Level 3",
    "During your turn, equipped creatures you control have double strike and haste."
  ]

def bloomingBlast : CardDef :=
  fromOracle [
    "Blooming Blast",
    "{1}{R}",
    "Instant",
    "Gift a Treasure (You may promise an opponent a gift as you cast this spell. If you do, they create a Treasure token before its other effects. It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Blooming Blast deals 2 damage to target creature. If the gift was promised, Blooming Blast also deals 3 damage to that creature's controller."
  ]

def bonebindOrator : CardDef :=
  fromOracle [
    "Bonebind Orator",
    "{1}{B}",
    "Creature — Squirrel Warlock Bard",
    "2/2",
    "{3}{B}, Exile this card from your graveyard: Return another target creature card from your graveyard to your hand."
  ]

def bonecacheOverseer : CardDef :=
  fromOracle [
    "Bonecache Overseer",
    "{B}",
    "Creature — Squirrel Warlock",
    "1/1",
    "{T}, Pay 1 life: Draw a card. Activate only if three or more cards left your graveyard this turn or if you've sacrificed a Food this turn."
  ]

def brambleguardCaptain : CardDef :=
  fromOracle [
    "Brambleguard Captain",
    "{3}{R}",
    "Creature — Mouse Soldier",
    "2/3",
    "At the beginning of combat on your turn, target creature you control gets +X/+0 until end of turn, where X is this creature's power."
  ]

def brambleguardVeteran : CardDef :=
  fromOracle [
    "Brambleguard Veteran",
    "{1}{G}{G}",
    "Creature — Raccoon Warrior",
    "3/4",
    "Whenever you expend 4, Raccoons you control get +1/+1 and gain vigilance until end of turn. (You expend 4 as you spend your fourth total mana to cast spells during a turn.)"
  ]

def braveKinDuo : CardDef :=
  fromOracle [
    "Brave-Kin Duo",
    "{W}",
    "Creature — Rabbit Mouse",
    "1/1",
    "{1}, {T}: Target creature gets +1/+1 until end of turn. Activate only as a sorcery."
  ]

def brazenCollector : CardDef :=
  fromOracle [
    "Brazen Collector",
    "{1}{R}",
    "Creature — Raccoon Rogue",
    "2/1",
    "First strike",
    "Whenever this creature attacks, add {R}. Until end of turn, you don't lose this mana as steps and phases end."
  ]

def briaRiptideRogue : CardDef :=
  fromOracle [
    "Bria, Riptide Rogue",
    "{2}{U}{R}",
    "Legendary Creature — Otter Rogue",
    "3/3",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "Other creatures you control have prowess. (If a creature has multiple instances of prowess, each triggers separately.)",
    "Whenever you cast a noncreature spell, target creature you control can't be blocked this turn."
  ]

def brightbladeStoat : CardDef :=
  fromOracle [
    "Brightblade Stoat",
    "{1}{W}",
    "Creature — Weasel Soldier",
    "2/2",
    "First strike, lifelink"
  ]

def buildersTalent : CardDef :=
  fromOracle [
    "Builder's Talent",
    "{1}{W}",
    "Enchantment — Class",
    "(Gain the next level as a sorcery to add its ability.)",
    "When this Class enters, create a 0/4 white Wall creature token with defender.",
    "{W}: Level 2",
    "Whenever one or more noncreature, nonland permanents you control enter, put a +1/+1 counter on target creature you control.",
    "{4}{W}: Level 3",
    "When this Class becomes level 3, return target noncreature, nonland permanent card from your graveyard to the battlefield."
  ]

def bumbleflowersSharepot : CardDef :=
  fromOracle [
    "Bumbleflower's Sharepot",
    "{2}",
    "Artifact",
    "When this artifact enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "{5}, {T}, Sacrifice this artifact: Destroy target nonland permanent. Activate only as a sorcery."
  ]

def burrowguardMentor : CardDef :=
  fromOracle [
    "Burrowguard Mentor",
    "{G}{W}",
    "Creature — Rabbit Soldier",
    "*/*",
    "Trample",
    "Burrowguard Mentor's power and toughness are each equal to the number of creatures you control."
  ]

def bushyBodyguard : CardDef :=
  fromOracle [
    "Bushy Bodyguard",
    "{1}{G}",
    "Creature — Squirrel Warrior",
    "2/1",
    "Offspring {2} (You may pay an additional {2} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "When this creature enters, you may forage. If you do, put two +1/+1 counters on it. (To forage, exile three cards from your graveyard or sacrifice a Food.)"
  ]

def byrkeLongEarOfTheLaw : CardDef :=
  fromOracle [
    "Byrke, Long Ear of the Law",
    "{4}{G}{W}",
    "Legendary Creature — Rabbit Soldier",
    "4/4",
    "Vigilance",
    "When Byrke enters, put a +1/+1 counter on each of up to two target creatures.",
    "Whenever a creature you control with a +1/+1 counter on it attacks, double the number of +1/+1 counters on it."
  ]

def bywayBarterer : CardDef :=
  fromOracle [
    "Byway Barterer",
    "{2}{R}",
    "Creature — Raccoon Rogue",
    "3/3",
    "Menace",
    "Whenever you expend 4, you may discard your hand. If you do, draw two cards. (You expend 4 as you spend your fourth total mana to cast spells during a turn.)"
  ]

def cacheGrab : CardDef :=
  fromOracle [
    "Cache Grab",
    "{1}{G}",
    "Instant",
    "Mill four cards. You may put a permanent card from among the cards milled this way into your hand. If you control a Squirrel or returned a Squirrel card to your hand this way, create a Food token. (To mill four cards, put the top four cards of your library into your graveyard. A Food token is an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def calamitousTide : CardDef :=
  fromOracle [
    "Calamitous Tide",
    "{4}{U}{U}",
    "Sorcery",
    "Return up to two target creatures to their owners' hands. Draw two cards, then discard a card."
  ]

def camelliaTheSeedmiser : CardDef :=
  fromOracle [
    "Camellia, the Seedmiser",
    "{1}{B}{G}",
    "Legendary Creature — Squirrel Warlock",
    "3/3",
    "Menace",
    "Other Squirrels you control have menace.",
    "Whenever you sacrifice one or more Foods, create a 1/1 green Squirrel creature token.",
    "{2}, Forage: Put a +1/+1 counter on each other Squirrel you control. (To forage, exile three cards from your graveyard or sacrifice a Food.)"
  ]

def caretakersTalent : CardDef :=
  fromOracle [
    "Caretaker's Talent",
    "{2}{W}",
    "Enchantment — Class",
    "(Gain the next level as a sorcery to add its ability.)",
    "Whenever one or more tokens you control enter, draw a card. This ability triggers only once each turn.",
    "{W}: Level 2",
    "When this Class becomes level 2, create a token that's a copy of target token you control.",
    "{3}{W}: Level 3",
    "Creature tokens you control get +2/+2."
  ]

def carrotCake : CardDef :=
  fromOracle [
    "Carrot Cake",
    "{1}{W}",
    "Artifact — Food",
    "When this artifact enters and when you sacrifice it, create a 1/1 white Rabbit creature token and scry 1. (Look at the top card of your library. You may put that card on the bottom.)",
    "{2}, {T}, Sacrifice this artifact: You gain 3 life."
  ]

def charmedSleep : CardDef :=
  fromOracle [
    "Charmed Sleep",
    "{1}{U}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, tap enchanted creature.",
    "Enchanted creature doesn't untap during its controller's untap step."
  ]

def cinderingCutthroat : CardDef :=
  fromOracle [
    "Cindering Cutthroat",
    "{2}{B/R}",
    "Creature — Lizard Assassin",
    "3/2",
    "This creature enters with a +1/+1 counter on it if an opponent lost life this turn.",
    "{1}{B/R}: This creature gains menace until end of turn. (It can't be blocked except by two or more creatures.)"
  ]

def clementTheWorrywort : CardDef :=
  fromOracle [
    "Clement, the Worrywort",
    "{1}{G}{U}",
    "Legendary Creature — Frog Druid",
    "3/3",
    "Vigilance",
    "Whenever Clement or another creature you control enters, return up to one target creature you control with lesser mana value to its owner's hand.",
    "Frogs you control have \"{T}: Add {G} or {U}. Spend this mana only to cast a creature spell.\""
  ]

def coilingRebirth : CardDef :=
  fromOracle [
    "Coiling Rebirth",
    "{3}{B}{B}",
    "Sorcery",
    "Gift a card (You may promise an opponent a gift as you cast this spell. If you do, they draw a card before its other effects.)",
    "Return target creature card from your graveyard to the battlefield. Then if the gift was promised and that creature isn't legendary, create a token that's a copy of that creature, except it's 1/1."
  ]

def colossification : CardDef :=
  fromOracle [
    "Colossification",
    "{5}{G}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, tap enchanted creature.",
    "Enchanted creature gets +20/+20."
  ]

def conductElectricity : CardDef :=
  fromOracle [
    "Conduct Electricity",
    "{4}{R}",
    "Instant",
    "Conduct Electricity deals 6 damage to target creature and 2 damage to up to one target creature token."
  ]

def corpseberryCultivator : CardDef :=
  fromOracle [
    "Corpseberry Cultivator",
    "{1}{B/G}{B/G}",
    "Creature — Squirrel Warlock",
    "2/3",
    "At the beginning of combat on your turn, you may forage. (Exile three cards from your graveyard or sacrifice a Food.)",
    "Whenever you forage, put a +1/+1 counter on this creature."
  ]

def coruscationMage : CardDef :=
  fromOracle [
    "Coruscation Mage",
    "{1}{R}",
    "Creature — Otter Wizard",
    "2/2",
    "Offspring {2} (You may pay an additional {2} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "Whenever you cast a noncreature spell, this creature deals 1 damage to each opponent."
  ]

def cruelclawsHeist : CardDef :=
  fromOracle [
    "Cruelclaw's Heist",
    "{B}{B}",
    "Sorcery",
    "Gift a card (You may promise an opponent a gift as you cast this spell. If you do, they draw a card before its other effects.)",
    "Target opponent reveals their hand. You choose a nonland card from it. Exile that card. If the gift was promised, you may cast that card for as long as it remains exiled, and mana of any type can be spent to cast it."
  ]

def crumbAndGetIt : CardDef :=
  fromOracle [
    "Crumb and Get It",
    "{W}",
    "Instant",
    "Gift a Food (You may promise an opponent a gift as you cast this spell. If you do, they create a Food token before its other effects. It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Target creature you control gets +2/+2 until end of turn. If the gift was promised, that creature also gains indestructible until end of turn."
  ]

def curiousForager : CardDef :=
  fromOracle [
    "Curious Forager",
    "{2}{G}",
    "Creature — Squirrel Druid",
    "3/2",
    "When this creature enters, you may forage. When you do, return target permanent card from your graveyard to your hand. (To forage, exile three cards from your graveyard or sacrifice a Food.)"
  ]

def daggerfangDuo : CardDef :=
  fromOracle [
    "Daggerfang Duo",
    "{2}{B}",
    "Creature — Rat Squirrel",
    "3/2",
    "Deathtouch",
    "When this creature enters, you may mill two cards. (You may put the top two cards of your library into your graveyard.)"
  ]

def daringWaverider : CardDef :=
  fromOracle [
    "Daring Waverider",
    "{4}{U}{U}",
    "Creature — Otter Wizard",
    "4/4",
    "When this creature enters, you may cast target instant or sorcery card with mana value 4 or less from your graveyard without paying its mana cost. If that spell would be put into your graveyard, exile it instead."
  ]

def darkstarAugur : CardDef :=
  fromOracle [
    "Darkstar Augur",
    "{2}{B}",
    "Creature — Bat Warlock",
    "2/3",
    "Offspring {B} (You may pay an additional {B} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "Flying",
    "At the beginning of your upkeep, reveal the top card of your library and put that card into your hand. You lose life equal to its mana value."
  ]

def dawnsTruce : CardDef :=
  fromOracle [
    "Dawn's Truce",
    "{1}{W}",
    "Instant",
    "Gift a card (You may promise an opponent a gift as you cast this spell. If you do, they draw a card before its other effects.)",
    "You and permanents you control gain hexproof until end of turn. If the gift was promised, permanents you control also gain indestructible until end of turn."
  ]

def dazzlingDenial : CardDef :=
  fromOracle [
    "Dazzling Denial",
    "{1}{U}",
    "Instant",
    "Counter target spell unless its controller pays {2}. If you control a Bird, counter that spell unless its controller pays {4} instead."
  ]

def dewdropCure : CardDef :=
  fromOracle [
    "Dewdrop Cure",
    "{2}{W}",
    "Sorcery",
    "Gift a card (You may promise an opponent a gift as you cast this spell. If you do, they draw a card before its other effects.)",
    "Return up to two target creature cards each with mana value 2 or less from your graveyard to the battlefield. If the gift was promised, instead return up to three target creature cards each with mana value 2 or less from your graveyard to the battlefield."
  ]

def direDowndraft : CardDef :=
  fromOracle [
    "Dire Downdraft",
    "{3}{U}",
    "Instant",
    "This spell costs {1} less to cast if it targets an attacking or tapped creature.",
    "Target creature's owner puts it on their choice of the top or bottom of their library."
  ]

def dourPortMage : CardDef :=
  fromOracle [
    "Dour Port-Mage",
    "{1}{U}",
    "Creature — Frog Wizard",
    "1/3",
    "Whenever one or more other creatures you control leave the battlefield without dying, draw a card.",
    "{1}{U}, {T}: Return another target creature you control to its owner's hand."
  ]

def downwindAmbusher : CardDef :=
  fromOracle [
    "Downwind Ambusher",
    "{3}{B}",
    "Creature — Skunk Assassin",
    "4/2",
    "Flash",
    "When this creature enters, choose one —",
    "• Target creature an opponent controls gets -1/-1 until end of turn.",
    "• Destroy target creature an opponent controls that was dealt damage this turn."
  ]

def dreamdewEntrancer : CardDef :=
  fromOracle [
    "Dreamdew Entrancer",
    "{2}{G}{U}",
    "Creature — Frog Wizard",
    "3/4",
    "Reach",
    "When this creature enters, tap up to one target creature and put three stun counters on it. If you control that creature, draw two cards."
  ]

def driftgloomCoyote : CardDef :=
  fromOracle [
    "Driftgloom Coyote",
    "{3}{W}{W}",
    "Creature — Elemental Coyote",
    "3/4",
    "When this creature enters, exile target creature an opponent controls until this creature leaves the battlefield. If that creature had power 2 or less, put a +1/+1 counter on this creature."
  ]

def druidOfTheSpade : CardDef :=
  fromOracle [
    "Druid of the Spade",
    "{2}{G}",
    "Creature — Rabbit Druid",
    "2/3",
    "As long as you control a token, this creature gets +2/+0 and has trample."
  ]

def earlyWinter : CardDef :=
  fromOracle [
    "Early Winter",
    "{4}{B}",
    "Instant",
    "Choose one —",
    "• Exile target creature.",
    "• Target opponent exiles an enchantment they control."
  ]

def eddymurkCrab : CardDef :=
  fromOracle [
    "Eddymurk Crab",
    "{5}{U}{U}",
    "Creature — Elemental Crab",
    "5/5",
    "Flash",
    "This spell costs {1} less to cast for each instant and sorcery card in your graveyard.",
    "This creature enters tapped if it's not your turn.",
    "When this creature enters, tap up to two target creatures."
  ]

def elugeTheShorelessSea : CardDef :=
  fromOracle [
    "Eluge, the Shoreless Sea",
    "{1}{U}{U}{U}",
    "Legendary Creature — Elemental Fish",
    "*/*",
    "Eluge's power and toughness are each equal to the number of Islands you control.",
    "Whenever Eluge enters or attacks, put a flood counter on target land. It's an Island in addition to its other types for as long as it has a flood counter on it.",
    "The first instant or sorcery spell you cast each turn costs {U} (or {1}) less to cast for each land you control with a flood counter on it."
  ]

def emberheartChallenger : CardDef :=
  fromOracle [
    "Emberheart Challenger",
    "{1}{R}",
    "Creature — Mouse Warrior",
    "2/2",
    "Haste",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "Valiant — Whenever this creature becomes the target of a spell or ability you control for the first time each turn, exile the top card of your library. Until end of turn, you may play that card."
  ]

def essenceChanneler : CardDef :=
  fromOracle [
    "Essence Channeler",
    "{1}{W}",
    "Creature — Bat Cleric",
    "2/1",
    "As long as you've lost life this turn, this creature has flying and vigilance.",
    "Whenever you gain life, put a +1/+1 counter on this creature.",
    "When this creature dies, put its counters on target creature you control."
  ]

def featherOfFlight : CardDef :=
  fromOracle [
    "Feather of Flight",
    "{1}{W}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "When this Aura enters, draw a card.",
    "Enchanted creature gets +1/+0 and has flying."
  ]

def fecundGreenshell : CardDef :=
  fromOracle [
    "Fecund Greenshell",
    "{3}{G}{G}",
    "Creature — Elemental Turtle",
    "4/6",
    "Reach",
    "As long as you control ten or more lands, creatures you control get +2/+2.",
    "Whenever this creature or another creature you control with toughness greater than its power enters, look at the top card of your library. If it's a land card, you may put it onto the battlefield tapped. Otherwise, put it into your hand."
  ]

def feedTheCycle : CardDef :=
  fromOracle [
    "Feed the Cycle",
    "{1}{B}",
    "Instant",
    "As an additional cost to cast this spell, forage or pay {B}. (To forage, exile three cards from your graveyard or sacrifice a Food.)",
    "Destroy target creature or planeswalker."
  ]

def fell : CardDef :=
  fromOracle [
    "Fell",
    "{1}{B}",
    "Sorcery",
    "Destroy target creature."
  ]

def festivalOfEmbers : CardDef :=
  fromOracle [
    "Festival of Embers",
    "{4}{R}",
    "Enchantment",
    "During your turn, you may cast instant and sorcery spells from your graveyard by paying 1 life in addition to their other costs.",
    "If a card or token would be put into your graveyard from anywhere, exile it instead.",
    "{1}{R}: Sacrifice this enchantment."
  ]

def finchFormation : CardDef :=
  fromOracle [
    "Finch Formation",
    "{2}{U}",
    "Creature — Bird Scout",
    "2/2",
    "Offspring {3} (You may pay an additional {3} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "Flying",
    "When this creature enters, target creature you control gains flying until end of turn."
  ]

def finneasAceArcher : CardDef :=
  fromOracle [
    "Finneas, Ace Archer",
    "{G}{W}",
    "Legendary Creature — Rabbit Archer",
    "2/2",
    "Reach, vigilance",
    "Whenever Finneas attacks, put a +1/+1 counter on each other creature you control that's a token or a Rabbit. Then if creatures you control have total power 10 or greater, draw a card."
  ]

def fireglassMentor : CardDef :=
  fromOracle [
    "Fireglass Mentor",
    "{B}{R}",
    "Creature — Lizard Warlock",
    "2/1",
    "At the beginning of your second main phase, if an opponent lost life this turn, exile the top two cards of your library. Choose one of them. Until end of turn, you may play that card."
  ]

def flameLash : CardDef :=
  fromOracle [
    "Flame Lash",
    "{3}{R}",
    "Instant",
    "Flame Lash deals 4 damage to any target."
  ]

def flamecacheGecko : CardDef :=
  fromOracle [
    "Flamecache Gecko",
    "{1}{R}",
    "Creature — Lizard Warlock",
    "2/2",
    "When this creature enters, if an opponent lost life this turn, add {B}{R}.",
    "{1}{R}, Discard a card: Draw a card."
  ]

def flowerfootSwordmaster : CardDef :=
  fromOracle [
    "Flowerfoot Swordmaster",
    "{W}",
    "Creature — Mouse Soldier",
    "1/2",
    "Offspring {2} (You may pay an additional {2} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "Valiant — Whenever this creature becomes the target of a spell or ability you control for the first time each turn, Mice you control get +1/+0 until end of turn."
  ]

def forTheCommonGood : CardDef :=
  fromOracle [
    "For the Common Good",
    "{X}{X}{G}",
    "Sorcery",
    "Create X tokens that are copies of target token you control. Then tokens you control gain indestructible until your next turn. You gain 1 life for each token you control."
  ]

def fountainport : CardDef :=
  fromOracle [
    "Fountainport",
    "Land",
    "{T}: Add {C}.",
    "{2}, {T}, Sacrifice a token: Draw a card.",
    "{3}, {T}, Pay 1 life: Create a 1/1 blue Fish creature token.",
    "{4}, {T}: Create a Treasure token."
  ]

def fountainportBell : CardDef :=
  fromOracle [
    "Fountainport Bell",
    "{1}",
    "Artifact",
    "When this artifact enters, you may search your library for a basic land card, reveal it, then shuffle and put that card on top.",
    "{1}, Sacrifice this artifact: Draw a card."
  ]

def frilledSparkshooter : CardDef :=
  fromOracle [
    "Frilled Sparkshooter",
    "{3}{R}",
    "Creature — Lizard Archer",
    "3/3",
    "Reach, menace",
    "This creature enters with a +1/+1 counter on it if an opponent lost life this turn."
  ]

def galewindMoose : CardDef :=
  fromOracle [
    "Galewind Moose",
    "{4}{G}{G}",
    "Creature — Elemental Elk",
    "6/6",
    "Flash",
    "Reach, vigilance, trample"
  ]

def gevScaledScorch : CardDef :=
  fromOracle [
    "Gev, Scaled Scorch",
    "{B}{R}",
    "Legendary Creature — Lizard Mercenary",
    "3/2",
    "Ward—Pay 2 life.",
    "Other creatures you control enter with an additional +1/+1 counter on them for each opponent who lost life this turn.",
    "Whenever you cast a Lizard spell, Gev deals 1 damage to target opponent."
  ]

def glarbCalamitysAugur : CardDef :=
  fromOracle [
    "Glarb, Calamity's Augur",
    "{B}{G}{U}",
    "Legendary Creature — Frog Wizard Noble",
    "2/4",
    "Deathtouch",
    "You may look at the top card of your library any time.",
    "You may play lands and cast spells with mana value 4 or greater from the top of your library.",
    "{T}: Surveil 2."
  ]

def glidediveDuo : CardDef :=
  fromOracle [
    "Glidedive Duo",
    "{4}{B}",
    "Creature — Bat Lizard",
    "3/3",
    "Flying",
    "When this creature enters, each opponent loses 2 life and you gain 2 life."
  ]

def gossipsTalent : CardDef :=
  fromOracle [
    "Gossip's Talent",
    "{1}{U}",
    "Enchantment — Class",
    "(Gain the next level as a sorcery to add its ability.)",
    "Whenever a creature you control enters, surveil 1.",
    "{1}{U}: Level 2",
    "Whenever you attack, target attacking creature with power 3 or less can't be blocked this turn.",
    "{3}{U}: Level 3",
    "Whenever a creature you control deals combat damage to a player, you may exile it, then return it to the battlefield under its owner's control."
  ]

def harnesserOfStorms : CardDef :=
  fromOracle [
    "Harnesser of Storms",
    "{2}{R}",
    "Creature — Otter Wizard",
    "1/4",
    "Whenever you cast a noncreature or Otter spell, you may exile the top card of your library. Until end of turn, you may play that card. This ability triggers only once each turn."
  ]

def harvestriteHost : CardDef :=
  fromOracle [
    "Harvestrite Host",
    "{2}{W}",
    "Creature — Rabbit Citizen",
    "3/3",
    "Whenever this creature or another Rabbit you control enters, target creature you control gets +1/+0 until end of turn. Then draw a card if this is the second time this ability has resolved this turn."
  ]

def hazardrootHerbalist : CardDef :=
  fromOracle [
    "Hazardroot Herbalist",
    "{2}{G}",
    "Creature — Rabbit Druid",
    "1/4",
    "Whenever you attack, target creature you control gets +1/+0 until end of turn. If that creature is a token, it also gains deathtouch until end of turn."
  ]

def hazelsNocturne : CardDef :=
  fromOracle [
    "Hazel's Nocturne",
    "{3}{B}",
    "Instant",
    "Return up to two target creature cards from your graveyard to your hand. Each opponent loses 2 life and you gain 2 life."
  ]

def headOfTheHomestead : CardDef :=
  fromOracle [
    "Head of the Homestead",
    "{3}{G/W}{G/W}",
    "Creature — Rabbit Citizen",
    "3/2",
    "When this creature enters, create two 1/1 white Rabbit creature tokens."
  ]

def heapedHarvest : CardDef :=
  fromOracle [
    "Heaped Harvest",
    "{2}{G}",
    "Artifact — Food",
    "When this artifact enters and when you sacrifice it, you may search your library for a basic land card, put it onto the battlefield tapped, then shuffle.",
    "{2}, {T}, Sacrifice this artifact: You gain 3 life."
  ]

def heartfireHero : CardDef :=
  fromOracle [
    "Heartfire Hero",
    "{R}",
    "Creature — Mouse Soldier",
    "1/1",
    "Valiant — Whenever this creature becomes the target of a spell or ability you control for the first time each turn, put a +1/+1 counter on it.",
    "When this creature dies, it deals damage equal to its power to each opponent."
  ]

def hearthbornBattler : CardDef :=
  fromOracle [
    "Hearthborn Battler",
    "{2}{R}",
    "Creature — Lizard Warlock",
    "2/3",
    "Haste",
    "Whenever a player casts their second spell each turn, this creature deals 2 damage to target opponent."
  ]

def heirloomEpic : CardDef :=
  fromOracle [
    "Heirloom Epic",
    "{1}",
    "Artifact — Book",
    "{4}, {T}: Draw a card. For each mana in this ability's activation cost, you may tap an untapped creature you control rather than pay that mana. Activate only as a sorcery."
  ]

def helgaSkittishSeer : CardDef :=
  fromOracle [
    "Helga, Skittish Seer",
    "{G}{W}{U}",
    "Legendary Creature — Frog Druid",
    "1/3",
    "Whenever you cast a creature spell with mana value 4 or greater, you draw a card, gain 1 life, and put a +1/+1 counter on Helga.",
    "{T}: Add X mana of any one color, where X is Helga's power. Spend this mana only to cast creature spells with mana value 4 or greater or creature spells with {X} in their mana costs."
  ]

def hiddenGrotto : CardDef :=
  fromOracle [
    "Hidden Grotto",
    "Land",
    "When this land enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color."
  ]

def highStride : CardDef :=
  fromOracle [
    "High Stride",
    "{G}",
    "Instant",
    "Target creature gets +1/+3 and gains reach until end of turn. Untap it."
  ]

def hiredClaw : CardDef :=
  fromOracle [
    "Hired Claw",
    "{R}",
    "Creature — Lizard Mercenary",
    "1/2",
    "Whenever you attack with one or more Lizards, this creature deals 1 damage to target opponent.",
    "{1}{R}: Put a +1/+1 counter on this creature. Activate only if an opponent lost life this turn and only once each turn."
  ]

def hivespineWolverine : CardDef :=
  fromOracle [
    "Hivespine Wolverine",
    "{3}{G}{G}",
    "Creature — Elemental Wolverine",
    "5/4",
    "When this creature enters, choose one —",
    "• Put a +1/+1 counter on target creature you control.",
    "• This creature fights target creature token.",
    "• Destroy target artifact or enchantment."
  ]

def hoardersOverflow : CardDef :=
  fromOracle [
    "Hoarder's Overflow",
    "{1}{R}",
    "Enchantment",
    "When this enchantment enters and whenever you expend 4, put a stash counter on it. (You expend 4 as you spend your fourth total mana to cast spells during a turn.)",
    "{1}{R}, Sacrifice this enchantment: Discard your hand, then draw cards equal to the number of stash counters on this enchantment."
  ]

def honoredDreyleader : CardDef :=
  fromOracle [
    "Honored Dreyleader",
    "{2}{G}",
    "Creature — Squirrel Warrior",
    "1/1",
    "Trample",
    "When this creature enters, put a +1/+1 counter on it for each other Squirrel and/or Food you control.",
    "Whenever another Squirrel or Food you control enters, put a +1/+1 counter on this creature."
  ]

def hugsGrislyGuardian : CardDef :=
  fromOracle [
    "Hugs, Grisly Guardian",
    "{X}{R}{R}{G}{G}",
    "Legendary Creature — Badger Warrior",
    "5/5",
    "Trample",
    "When Hugs enters, exile the top X cards of your library. Until the end of your next turn, you may play those cards.",
    "You may play an additional land on each of your turns."
  ]

def huntersTalent : CardDef :=
  fromOracle [
    "Hunter's Talent",
    "{1}{G}",
    "Enchantment — Class",
    "(Gain the next level as a sorcery to add its ability.)",
    "When this Class enters, target creature you control deals damage equal to its power to target creature you don't control.",
    "{1}{G}: Level 2",
    "Whenever you attack, target attacking creature gets +1/+0 and gains trample until end of turn.",
    "{3}{G}: Level 3",
    "At the beginning of your end step, if you control a creature with power 4 or greater, draw a card."
  ]

def huskbursterSwarm : CardDef :=
  fromOracle [
    "Huskburster Swarm",
    "{7}{B}",
    "Creature — Elemental Insect",
    "6/6",
    "This spell costs {1} less to cast for each creature card you own in exile and in your graveyard.",
    "Menace, deathtouch"
  ]

def innkeepersTalent : CardDef :=
  fromOracle [
    "Innkeeper's Talent",
    "{1}{G}",
    "Enchantment — Class",
    "(Gain the next level as a sorcery to add its ability.)",
    "At the beginning of combat on your turn, put a +1/+1 counter on target creature you control.",
    "{G}: Level 2",
    "Permanents you control with counters on them have ward {1}.",
    "{3}{G}: Level 3",
    "If you would put one or more counters on a permanent or player, put twice that many of each of those kinds of counters on that permanent or player instead."
  ]

def intoTheFloodMaw : CardDef :=
  fromOracle [
    "Into the Flood Maw",
    "{U}",
    "Instant",
    "Gift a tapped Fish (You may promise an opponent a gift as you cast this spell. If you do, they create a tapped 1/1 blue Fish creature token before its other effects.)",
    "Return target creature an opponent controls to its owner's hand. If the gift was promised, instead return target nonland permanent an opponent controls to its owner's hand."
  ]

def intrepidRabbit : CardDef :=
  fromOracle [
    "Intrepid Rabbit",
    "{2}{W}",
    "Creature — Rabbit Soldier",
    "3/2",
    "Offspring {1} (You may pay an additional {1} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "When this creature enters, target creature you control gets +1/+1 until end of turn."
  ]

def iridescentVinelasher : CardDef :=
  fromOracle [
    "Iridescent Vinelasher",
    "{B}",
    "Creature — Lizard Assassin",
    "1/2",
    "Offspring {2} (You may pay an additional {2} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "Landfall — Whenever a land you control enters, this creature deals 1 damage to target opponent."
  ]

def jackdawSavior : CardDef :=
  fromOracle [
    "Jackdaw Savior",
    "{2}{W}",
    "Creature — Bird Cleric",
    "3/1",
    "Flying",
    "Whenever this creature or another creature you control with flying dies, return another target creature card with lesser mana value from your graveyard to the battlefield."
  ]

def jollyGerbils : CardDef :=
  fromOracle [
    "Jolly Gerbils",
    "{1}{W}",
    "Creature — Hamster Citizen",
    "2/3",
    "Whenever you give a gift, draw a card."
  ]

def junkbladeBruiser : CardDef :=
  fromOracle [
    "Junkblade Bruiser",
    "{3}{R/G}{R/G}",
    "Creature — Raccoon Berserker",
    "4/5",
    "Trample",
    "Whenever you expend 4, this creature gets +2/+1 until end of turn. (You expend 4 as you spend your fourth total mana to cast spells during a turn.)"
  ]

def kastralTheWindcrested : CardDef :=
  fromOracle [
    "Kastral, the Windcrested",
    "{3}{W}{U}",
    "Legendary Creature — Bird Scout",
    "4/5",
    "Flying",
    "Whenever one or more Birds you control deal combat damage to a player, choose one —",
    "• You may put a Bird creature card from your hand or graveyard onto the battlefield with a finality counter on it.",
    "• Put a +1/+1 counter on each Bird you control.",
    "• Draw a card."
  ]

def keenEyedCurator : CardDef :=
  fromOracle [
    "Keen-Eyed Curator",
    "{G}{G}",
    "Creature — Raccoon Scout",
    "3/3",
    "As long as there are four or more card types among cards exiled with this creature, it gets +4/+4 and has trample.",
    "{1}: Exile target card from a graveyard."
  ]

def kindlesparkDuo : CardDef :=
  fromOracle [
    "Kindlespark Duo",
    "{2}{R}",
    "Creature — Lizard Otter",
    "1/3",
    "{T}: This creature deals 1 damage to target opponent.",
    "Whenever you cast a noncreature spell, untap this creature."
  ]

def kitnap : CardDef :=
  fromOracle [
    "Kitnap",
    "{2}{U}{U}",
    "Enchantment — Aura",
    "Gift a card (You may promise an opponent a gift as you cast this spell. If you do, when it enters, they draw a card.)",
    "Enchant creature",
    "When this Aura enters, tap enchanted creature. If the gift wasn't promised, put three stun counters on it.",
    "You control enchanted creature."
  ]

def kitsaOtterballElite : CardDef :=
  fromOracle [
    "Kitsa, Otterball Elite",
    "{1}{U}",
    "Legendary Creature — Otter Wizard",
    "1/3",
    "Vigilance",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "{T}: Draw a card, then discard a card.",
    "{2}, {T}: Copy target instant or sorcery spell you control. You may choose new targets for the copy. Activate only if Kitsa's power is 3 or greater."
  ]

def knightfisher : CardDef :=
  fromOracle [
    "Knightfisher",
    "{3}{U}{U}",
    "Creature — Bird Knight",
    "4/5",
    "Flying",
    "Whenever another nontoken Bird you control enters, create a 1/1 blue Fish creature token."
  ]

def lifecreedDuo : CardDef :=
  fromOracle [
    "Lifecreed Duo",
    "{1}{W}",
    "Creature — Bat Bird",
    "1/2",
    "Flying",
    "Whenever another creature you control enters, you gain 1 life."
  ]

def lilypadVillage : CardDef :=
  fromOracle [
    "Lilypad Village",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add {U}. Spend this mana only to cast a creature spell.",
    "{U}, {T}: Surveil 2. Activate only if a Bird, Frog, Otter, or Rat entered the battlefield under your control this turn."
  ]

def lilysplashMentor : CardDef :=
  fromOracle [
    "Lilysplash Mentor",
    "{2}{G}{U}",
    "Creature — Frog Druid",
    "4/4",
    "Reach",
    "{1}{G}{U}: Exile another target creature you control, then return it to the battlefield under its owner's control with a +1/+1 counter on it. Activate only as a sorcery."
  ]

def longRiverLurker : CardDef :=
  fromOracle [
    "Long River Lurker",
    "{2}{U}",
    "Creature — Frog Scout",
    "2/3",
    "Ward {1}",
    "Other Frogs you control have ward {1}.",
    "When this creature enters, target creature you control can't be blocked this turn. Whenever that creature deals combat damage this turn, you may exile it. If you do, return it to the battlefield under its owner's control."
  ]

def longRiversPull : CardDef :=
  fromOracle [
    "Long River's Pull",
    "{U}{U}",
    "Instant",
    "Gift a card (You may promise an opponent a gift as you cast this spell. If you do, they draw a card before its other effects.)",
    "Counter target creature spell. If the gift was promised, instead counter target spell."
  ]

def longstalkBrawl : CardDef :=
  fromOracle [
    "Longstalk Brawl",
    "{G}",
    "Sorcery",
    "Gift a tapped Fish (You may promise an opponent a gift as you cast this spell. If you do, they create a tapped 1/1 blue Fish creature token before its other effects.)",
    "Choose target creature you control and target creature you don't control. Put a +1/+1 counter on the creature you control if the gift was promised. Then those creatures fight each other."
  ]

def lumraBellowOfTheWoods : CardDef :=
  fromOracle [
    "Lumra, Bellow of the Woods",
    "{4}{G}{G}",
    "Legendary Creature — Elemental Bear",
    "*/*",
    "Reach, vigilance",
    "Lumra's power and toughness are each equal to the number of lands you control.",
    "When Lumra enters, mill four cards. Then return all land cards from your graveyard to the battlefield tapped."
  ]

def lunarConvocation : CardDef :=
  fromOracle [
    "Lunar Convocation",
    "{W}{B}",
    "Enchantment",
    "At the beginning of your end step, if you gained life this turn, each opponent loses 1 life.",
    "At the beginning of your end step, if you gained and lost life this turn, create a 1/1 black Bat creature token with flying.",
    "{1}{B}, Pay 2 life: Draw a card."
  ]

def lupinflowerVillage : CardDef :=
  fromOracle [
    "Lupinflower Village",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add {W}. Spend this mana only to cast a creature spell.",
    "{1}{W}, {T}, Sacrifice this land: Look at the top six cards of your library. You may reveal a Bat, Bird, Mouse, or Rabbit card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def mabelsMettle : CardDef :=
  fromOracle [
    "Mabel's Mettle",
    "{1}{W}",
    "Instant",
    "Target creature gets +2/+2 until end of turn. Up to one other target creature gets +1/+1 until end of turn."
  ]

def mabelHeirToCragflame : CardDef :=
  fromOracle [
    "Mabel, Heir to Cragflame",
    "{1}{R}{W}",
    "Legendary Creature — Mouse Soldier",
    "3/3",
    "Other Mice you control get +1/+1.",
    "When Mabel enters, create Cragflame, a legendary colorless Equipment artifact token with \"Equipped creature gets +1/+1 and has vigilance, trample, and haste\" and equip {2}."
  ]

def mahaItsFeathersNight : CardDef :=
  fromOracle [
    "Maha, Its Feathers Night",
    "{3}{B}{B}",
    "Legendary Creature — Elemental Bird",
    "6/5",
    "Flying, trample",
    "Ward—Discard a card.",
    "Creatures your opponents control have base toughness 1."
  ]

def manifoldMouse : CardDef :=
  fromOracle [
    "Manifold Mouse",
    "{1}{R}",
    "Creature — Mouse Soldier",
    "1/2",
    "Offspring {2} (You may pay an additional {2} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "At the beginning of combat on your turn, target Mouse you control gains your choice of double strike or trample until end of turn."
  ]

def mightOfTheMeek : CardDef :=
  fromOracle [
    "Might of the Meek",
    "{R}",
    "Instant",
    "Target creature gains trample until end of turn. It also gets +1/+0 until end of turn if you control a Mouse.",
    "Draw a card."
  ]

def mindDrillAssailant : CardDef :=
  fromOracle [
    "Mind Drill Assailant",
    "{2}{U/B}{U/B}",
    "Creature — Rat Warlock",
    "2/5",
    "Threshold — As long as there are seven or more cards in your graveyard, this creature gets +3/+0.",
    "{2}{U/B}: Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def mindSpiral : CardDef :=
  fromOracle [
    "Mind Spiral",
    "{4}{U}",
    "Sorcery",
    "Gift a tapped Fish (You may promise an opponent a gift as you cast this spell. If you do, they create a tapped 1/1 blue Fish creature token before its other effects.)",
    "Target player draws three cards. If the gift was promised, tap target creature an opponent controls and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def mindSpring : CardDef :=
  fromOracle [
    "Mind Spring",
    "{X}{U}{U}",
    "Sorcery",
    "Draw X cards."
  ]

def mindwhisker : CardDef :=
  fromOracle [
    "Mindwhisker",
    "{2}{U}",
    "Creature — Rat Wizard",
    "3/2",
    "At the beginning of your upkeep, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)",
    "Threshold — As long as there are seven or more cards in your graveyard, creatures your opponents control get -1/-0."
  ]

def mistbreathElder : CardDef :=
  fromOracle [
    "Mistbreath Elder",
    "{G}",
    "Creature — Frog Warrior",
    "2/2",
    "At the beginning of your upkeep, return another creature you control to its owner's hand. If you do, put a +1/+1 counter on this creature. Otherwise, you may return this creature to its owner's hand."
  ]

def mockingbird : CardDef :=
  fromOracle [
    "Mockingbird",
    "{X}{U}",
    "Creature — Bird Bard",
    "1/1",
    "Flying",
    "You may have this creature enter as a copy of any creature on the battlefield with mana value less than or equal to the amount of mana spent to cast this creature, except it's a Bird in addition to its other types and it has flying."
  ]

def moonriseCleric : CardDef :=
  fromOracle [
    "Moonrise Cleric",
    "{1}{W/B}{W/B}",
    "Creature — Bat Cleric",
    "2/3",
    "Flying",
    "Whenever this creature attacks, you gain 1 life."
  ]

def moonstoneHarbinger : CardDef :=
  fromOracle [
    "Moonstone Harbinger",
    "{2}{B}",
    "Creature — Bat Warrior",
    "1/3",
    "Flying, deathtouch",
    "Whenever you gain or lose life during your turn, Bats you control get +1/+0 and gain deathtouch until end of turn. This ability triggers only once each turn."
  ]

def mouseTrapper : CardDef :=
  fromOracle [
    "Mouse Trapper",
    "{2}{W}",
    "Creature — Mouse Soldier",
    "3/2",
    "Flash",
    "Valiant — Whenever this creature becomes the target of a spell or ability you control for the first time each turn, tap target creature an opponent controls."
  ]

def mudflatVillage : CardDef :=
  fromOracle [
    "Mudflat Village",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add {B}. Spend this mana only to cast a creature spell.",
    "{1}{B}, {T}, Sacrifice this land: Return target Bat, Lizard, Rat, or Squirrel card from your graveyard to your hand."
  ]

def muerraTrashTactician : CardDef :=
  fromOracle [
    "Muerra, Trash Tactician",
    "{1}{R}{G}",
    "Legendary Creature — Raccoon Warrior",
    "2/4",
    "At the beginning of your first main phase, add {R} or {G} for each Raccoon you control.",
    "Whenever you expend 4, you gain 3 life. (You expend 4 as you spend your fourth total mana to cast spells during a turn.)",
    "Whenever you expend 8, exile the top two cards of your library. Until the end of your next turn, you may play those cards."
  ]

def nettleGuard : CardDef :=
  fromOracle [
    "Nettle Guard",
    "{1}{W}",
    "Creature — Mouse Soldier",
    "3/1",
    "Valiant — Whenever this creature becomes the target of a spell or ability you control for the first time each turn, it gets +0/+2 until end of turn.",
    "{1}, Sacrifice this creature: Destroy target artifact or enchantment."
  ]

def nightwhorlHermit : CardDef :=
  fromOracle [
    "Nightwhorl Hermit",
    "{2}{U}",
    "Creature — Rat Rogue",
    "1/4",
    "Vigilance",
    "Threshold — As long as there are seven or more cards in your graveyard, this creature gets +1/+0 and can't be blocked."
  ]

def nocturnalHunger : CardDef :=
  fromOracle [
    "Nocturnal Hunger",
    "{2}{B}",
    "Instant",
    "Gift a Food (You may promise an opponent a gift as you cast this spell. If you do, they create a Food token before its other effects. It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Destroy target creature. If the gift wasn't promised, you lose 2 life."
  ]

def oakhollowVillage : CardDef :=
  fromOracle [
    "Oakhollow Village",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add {G}. Spend this mana only to cast a creature spell.",
    "{G}, {T}: Put a +1/+1 counter on each Frog, Rabbit, Raccoon, or Squirrel you control that entered the battlefield this turn."
  ]

def osteomancerAdept : CardDef :=
  fromOracle [
    "Osteomancer Adept",
    "{1}{B}",
    "Creature — Squirrel Warlock",
    "2/2",
    "Deathtouch",
    "{T}: Until end of turn, you may cast creature spells from your graveyard by foraging in addition to paying their other costs. If you cast a spell this way, that creature enters with a finality counter on it. (To forage, exile three cards from your graveyard or sacrifice a Food. If a creature with a finality counter on it would die, exile it instead.)"
  ]

def otterballAntics : CardDef :=
  fromOracle [
    "Otterball Antics",
    "{1}{U}",
    "Sorcery",
    "Create a 1/1 blue and red Otter creature token with prowess. If this spell was cast from anywhere other than your hand, put a +1/+1 counter on that creature. (Whenever you cast a noncreature spell, a creature with prowess gets +1/+1 until end of turn.)",
    "Flashback {3}{U} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def overprotect : CardDef :=
  fromOracle [
    "Overprotect",
    "{1}{G}",
    "Instant",
    "Target creature you control gets +3/+3 and gains trample, hexproof, and indestructible until end of turn."
  ]

def partingGust : CardDef :=
  fromOracle [
    "Parting Gust",
    "{W}{W}",
    "Instant",
    "Gift a tapped Fish (You may promise an opponent a gift as you cast this spell. If you do, they create a tapped 1/1 blue Fish creature token before its other effects.)",
    "Exile target nontoken creature. If the gift wasn't promised, return that card to the battlefield under its owner's control with a +1/+1 counter on it at the beginning of the next end step."
  ]

def pawpatchFormation : CardDef :=
  fromOracle [
    "Pawpatch Formation",
    "{1}{G}",
    "Instant",
    "Choose one —",
    "• Destroy target creature with flying.",
    "• Destroy target enchantment.",
    "• Draw a card. Create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def pawpatchRecruit : CardDef :=
  fromOracle [
    "Pawpatch Recruit",
    "{G}",
    "Creature — Rabbit Warrior",
    "2/1",
    "Offspring {2} (You may pay an additional {2} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "Trample",
    "Whenever a creature you control becomes the target of a spell or ability an opponent controls, put a +1/+1 counter on target creature you control other than that creature."
  ]

def pearlOfWisdom : CardDef :=
  fromOracle [
    "Pearl of Wisdom",
    "{2}{U}",
    "Sorcery",
    "This spell costs {1} less to cast if you control an Otter.",
    "Draw two cards."
  ]

def peerlessRecycling : CardDef :=
  fromOracle [
    "Peerless Recycling",
    "{1}{G}",
    "Instant",
    "Gift a card (You may promise an opponent a gift as you cast this spell. If you do, they draw a card before its other effects.)",
    "Return target permanent card from your graveyard to your hand. If the gift was promised, instead return two target permanent cards from your graveyard to your hand."
  ]

def persistentMarshstalker : CardDef :=
  fromOracle [
    "Persistent Marshstalker",
    "{1}{B}",
    "Creature — Rat Berserker",
    "3/1",
    "This creature gets +1/+0 for each other Rat you control.",
    "Threshold — Whenever you attack with one or more Rats, if there are seven or more cards in your graveyard, you may pay {2}{B}. If you do, return this card from your graveyard to the battlefield tapped and attacking."
  ]

def pileatedProvisioner : CardDef :=
  fromOracle [
    "Pileated Provisioner",
    "{4}{W}",
    "Creature — Bird Scout",
    "3/4",
    "Flying",
    "When this creature enters, put a +1/+1 counter on target creature you control without flying."
  ]

def playfulShove : CardDef :=
  fromOracle [
    "Playful Shove",
    "{1}{R}",
    "Sorcery",
    "Playful Shove deals 1 damage to any target.",
    "Draw a card."
  ]

def plumecreedEscort : CardDef :=
  fromOracle [
    "Plumecreed Escort",
    "{1}{U}",
    "Creature — Bird Scout",
    "2/1",
    "Flash",
    "Flying",
    "When this creature enters, target creature you control gains hexproof until end of turn."
  ]

def plumecreedMentor : CardDef :=
  fromOracle [
    "Plumecreed Mentor",
    "{1}{W}{U}",
    "Creature — Bird Scout",
    "2/3",
    "Flying",
    "Whenever this creature or another creature you control with flying enters, put a +1/+1 counter on target creature you control without flying."
  ]

def polliwallop : CardDef :=
  fromOracle [
    "Polliwallop",
    "{3}{G}",
    "Instant",
    "Affinity for Frogs (This spell costs {1} less to cast for each Frog you control.)",
    "Target creature you control deals damage equal to twice its power to target creature you don't control."
  ]

def pondProphet : CardDef :=
  fromOracle [
    "Pond Prophet",
    "{G/U}{G/U}",
    "Creature — Frog Advisor",
    "1/1",
    "When this creature enters, draw a card."
  ]

def portentOfCalamity : CardDef :=
  fromOracle [
    "Portent of Calamity",
    "{X}{U}",
    "Sorcery",
    "Reveal the top X cards of your library. For each card type, you may exile a card of that type from among them. Put the rest into your graveyard. You may cast a spell from among the exiled cards without paying its mana cost if you exiled four or more cards this way. Then put the rest of the exiled cards into your hand."
  ]

def psychicWhorl : CardDef :=
  fromOracle [
    "Psychic Whorl",
    "{2}{B}",
    "Sorcery",
    "Target opponent discards two cards. Then if you control a Rat, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def quaketuskBoar : CardDef :=
  fromOracle [
    "Quaketusk Boar",
    "{3}{R}{R}",
    "Creature — Elemental Boar",
    "5/5",
    "Reach, trample, haste"
  ]

def rabbitResponse : CardDef :=
  fromOracle [
    "Rabbit Response",
    "{2}{W}{W}",
    "Instant",
    "Creatures you control get +2/+1 until end of turn. If you control a Rabbit, scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)"
  ]

def rabidBite : CardDef :=
  fromOracle [
    "Rabid Bite",
    "{1}{G}",
    "Sorcery",
    "Target creature you control deals damage equal to its power to target creature you don't control."
  ]

def rabidGnaw : CardDef :=
  fromOracle [
    "Rabid Gnaw",
    "{1}{R}",
    "Instant",
    "Target creature you control gets +1/+0 until end of turn. Then it deals damage equal to its power to target creature you don't control."
  ]

def raccoonRallier : CardDef :=
  fromOracle [
    "Raccoon Rallier",
    "{1}{R}",
    "Creature — Raccoon Bard",
    "2/2",
    "{T}: Target creature you control gains haste until end of turn. Activate only as a sorcery."
  ]

def ralCracklingWit : CardDef :=
  fromOracle [
    "Ral, Crackling Wit",
    "{2}{U}{R}",
    "Legendary Planeswalker — Ral",
    "Loyalty: 4",
    "Whenever you cast a noncreature spell, put a loyalty counter on Ral.",
    "+1: Create a 1/1 blue and red Otter creature token with prowess.",
    "−3: Draw three cards, then discard two cards.",
    "−10: Draw three cards. You get an emblem with \"Instant and sorcery spells you cast have storm.\" (Whenever you cast an instant or sorcery spell, copy it for each spell cast before it this turn.)"
  ]

def ravineRaider : CardDef :=
  fromOracle [
    "Ravine Raider",
    "{B}",
    "Creature — Lizard Rogue",
    "1/1",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "{1}{B}: This creature gets +1/+1 until end of turn."
  ]

def reptilianRecruiter : CardDef :=
  fromOracle [
    "Reptilian Recruiter",
    "{3}{R}{R}",
    "Creature — Lizard Warrior",
    "4/2",
    "Trample",
    "When this creature enters, choose target creature. If that creature's power is 2 or less or if you control another Lizard, gain control of that creature until end of turn, untap it, and it gains haste until end of turn."
  ]

def rockfaceVillage : CardDef :=
  fromOracle [
    "Rockface Village",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add {R}. Spend this mana only to cast a creature spell.",
    "{R}, {T}: Target Lizard, Mouse, Otter, or Raccoon you control gets +1/+0 and gains haste until end of turn. Activate only as a sorcery."
  ]

def rottenmouthViper : CardDef :=
  fromOracle [
    "Rottenmouth Viper",
    "{5}{B}",
    "Creature — Elemental Snake",
    "6/6",
    "As an additional cost to cast this spell, you may sacrifice any number of nonland permanents. This spell costs {1} less to cast for each permanent sacrificed this way.",
    "Whenever this creature enters or attacks, put a blight counter on it. Then for each blight counter on it, each opponent loses 4 life unless that player sacrifices a nonland permanent of their choice or discards a card."
  ]

def roughshodDuo : CardDef :=
  fromOracle [
    "Roughshod Duo",
    "{2}{R}",
    "Creature — Mouse Raccoon",
    "3/2",
    "Trample",
    "Whenever you expend 4, target creature you control gets +1/+1 and gains trample until end of turn. (You expend 4 as you spend your fourth total mana to cast spells during a turn.)"
  ]

def rustShieldRampager : CardDef :=
  fromOracle [
    "Rust-Shield Rampager",
    "{3}{G}",
    "Creature — Raccoon Warrior",
    "4/4",
    "Offspring {2} (You may pay an additional {2} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "This creature can't be blocked by creatures with power 2 or less."
  ]

def ruthlessNegotiation : CardDef :=
  fromOracle [
    "Ruthless Negotiation",
    "{B}",
    "Sorcery",
    "Target opponent exiles a card from their hand. If this spell was cast from a graveyard, draw a card.",
    "Flashback {4}{B} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def salvationSwan : CardDef :=
  fromOracle [
    "Salvation Swan",
    "{3}{W}",
    "Creature — Bird Cleric",
    "3/3",
    "Flash",
    "Flying",
    "Whenever this creature or another Bird you control enters, exile up to one target creature you control without flying. Return it to the battlefield under its owner's control with a flying counter on it at the beginning of the next end step."
  ]

def savor : CardDef :=
  fromOracle [
    "Savor",
    "{1}{B}",
    "Instant",
    "Target creature gets -2/-2 until end of turn. Create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def sazacapsBrew : CardDef :=
  fromOracle [
    "Sazacap's Brew",
    "{1}{R}",
    "Instant",
    "Gift a tapped Fish (You may promise an opponent a gift as you cast this spell. If you do, they create a tapped 1/1 blue Fish creature token before its other effects.)",
    "As an additional cost to cast this spell, discard a card.",
    "Target player draws two cards. If the gift was promised, target creature you control gets +2/+0 until end of turn."
  ]

def scalesOfShale : CardDef :=
  fromOracle [
    "Scales of Shale",
    "{2}{B}",
    "Instant",
    "Affinity for Lizards (This spell costs {1} less to cast for each Lizard you control.)",
    "Target creature gets +2/+0 and gains lifelink and indestructible until end of turn."
  ]

def scavengersTalent : CardDef :=
  fromOracle [
    "Scavenger's Talent",
    "{B}",
    "Enchantment — Class",
    "(Gain the next level as a sorcery to add its ability.)",
    "Whenever one or more creatures you control die, create a Food token. This ability triggers only once each turn.",
    "{1}{B}: Level 2",
    "Whenever you sacrifice a permanent, target player mills two cards.",
    "{2}{B}: Level 3",
    "At the beginning of your end step, you may sacrifice three other nonland permanents. If you do, return a creature card from your graveyard to the battlefield with a finality counter on it."
  ]

def seasonOfGathering : CardDef :=
  fromOracle [
    "Season of Gathering",
    "{4}{G}{G}",
    "Sorcery",
    "Choose up to five {P} worth of modes. You may choose the same mode more than once.",
    "{P} — Put a +1/+1 counter on a creature you control. It gains vigilance and trample until end of turn.",
    "{P}{P} — Choose artifact or enchantment. Destroy all permanents of the chosen type.",
    "{P}{P}{P} — Draw cards equal to the greatest power among creatures you control."
  ]

def seasonOfLoss : CardDef :=
  fromOracle [
    "Season of Loss",
    "{3}{B}{B}",
    "Sorcery",
    "Choose up to five {P} worth of modes. You may choose the same mode more than once.",
    "{P} — Each player sacrifices a creature of their choice.",
    "{P}{P} — Draw a card for each creature that died under your control this turn.",
    "{P}{P}{P} — Each opponent loses X life, where X is the number of creature cards in your graveyard."
  ]

def seasonOfWeaving : CardDef :=
  fromOracle [
    "Season of Weaving",
    "{4}{U}{U}",
    "Sorcery",
    "Choose up to five {P} worth of modes. You may choose the same mode more than once.",
    "{P} — Draw a card.",
    "{P}{P} — Choose an artifact or creature you control. Create a token that's a copy of it.",
    "{P}{P}{P} — Return each nonland, nontoken permanent to its owner's hand."
  ]

def seasonOfTheBold : CardDef :=
  fromOracle [
    "Season of the Bold",
    "{3}{R}{R}",
    "Sorcery",
    "Choose up to five {P} worth of modes. You may choose the same mode more than once.",
    "{P} — Create a tapped Treasure token.",
    "{P}{P} — Exile the top two cards of your library. Until the end of your next turn, you may play them.",
    "{P}{P}{P} — Until the end of your next turn, whenever you cast a spell, Season of the Bold deals 2 damage to up to one target creature."
  ]

def seasonOfTheBurrow : CardDef :=
  fromOracle [
    "Season of the Burrow",
    "{3}{W}{W}",
    "Sorcery",
    "Choose up to five {P} worth of modes. You may choose the same mode more than once.",
    "{P} — Create a 1/1 white Rabbit creature token.",
    "{P}{P} — Exile target nonland permanent. Its controller draws a card.",
    "{P}{P}{P} — Return target permanent card with mana value 3 or less from your graveyard to the battlefield with an indestructible counter on it."
  ]

def seasonedWarrenguard : CardDef :=
  fromOracle [
    "Seasoned Warrenguard",
    "{W}",
    "Creature — Rabbit Warrior",
    "1/2",
    "Whenever this creature attacks while you control a token, this creature gets +2/+0 until end of turn."
  ]

def seedglaiveMentor : CardDef :=
  fromOracle [
    "Seedglaive Mentor",
    "{1}{R}{W}",
    "Creature — Mouse Soldier",
    "3/2",
    "Vigilance, haste",
    "Valiant — Whenever this creature becomes the target of a spell or ability you control for the first time each turn, put a +1/+1 counter on it."
  ]

def seedpodSquire : CardDef :=
  fromOracle [
    "Seedpod Squire",
    "{3}{W/U}",
    "Creature — Bird Scout",
    "3/3",
    "Flying",
    "Whenever this creature attacks, target creature you control without flying gets +1/+1 until end of turn."
  ]

def serraRedeemer : CardDef :=
  fromOracle [
    "Serra Redeemer",
    "{3}{W}{W}",
    "Creature — Angel Soldier",
    "2/4",
    "Flying",
    "Whenever another creature you control with power 2 or less enters, put two +1/+1 counters on that creature."
  ]

def shoreUp : CardDef :=
  fromOracle [
    "Shore Up",
    "{U}",
    "Instant",
    "Target creature you control gets +1/+1 and gains hexproof until end of turn. Untap it. (It can't be the target of spells or abilities your opponents control.)"
  ]

def shorelineLooter : CardDef :=
  fromOracle [
    "Shoreline Looter",
    "{1}{U}",
    "Creature — Rat Rogue",
    "1/1",
    "This creature can't be blocked.",
    "Threshold — Whenever this creature deals combat damage to a player, draw a card. Then discard a card unless there are seven or more cards in your graveyard."
  ]

def shortBow : CardDef :=
  fromOracle [
    "Short Bow",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1 and has reach and vigilance.",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def shrikeForce : CardDef :=
  fromOracle [
    "Shrike Force",
    "{2}{W}",
    "Creature — Bird Knight",
    "1/3",
    "Flying, double strike, vigilance"
  ]

def sinisterMonolith : CardDef :=
  fromOracle [
    "Sinister Monolith",
    "{3}{B}",
    "Artifact",
    "At the beginning of combat on your turn, each opponent loses 1 life and you gain 1 life.",
    "{T}, Pay 2 life, Sacrifice this artifact: Draw two cards. Activate only as a sorcery."
  ]

def skyskipperDuo : CardDef :=
  fromOracle [
    "Skyskipper Duo",
    "{4}{U}",
    "Creature — Bird Frog",
    "3/3",
    "Flying",
    "When this creature enters, exile up to one other target creature you control. Return it to the battlefield under its owner's control at the beginning of the next end step."
  ]

def sonarStrike : CardDef :=
  fromOracle [
    "Sonar Strike",
    "{1}{W}",
    "Instant",
    "Sonar Strike deals 4 damage to target attacking, blocking, or tapped creature. You gain 3 life if you control a Bat."
  ]

def spellgyre : CardDef :=
  fromOracle [
    "Spellgyre",
    "{2}{U}{U}",
    "Instant",
    "Choose one —",
    "• Counter target spell.",
    "• Surveil 2, then draw two cards. (To surveil 2, look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def splashLasher : CardDef :=
  fromOracle [
    "Splash Lasher",
    "{3}{U}",
    "Creature — Frog Wizard",
    "3/3",
    "Offspring {1}{U} (You may pay an additional {1}{U} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "When this creature enters, tap up to one target creature and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def splashPortal : CardDef :=
  fromOracle [
    "Splash Portal",
    "{U}",
    "Sorcery",
    "Exile target creature you control, then return it to the battlefield under its owner's control. If that creature is a Bird, Frog, Otter, or Rat, draw a card."
  ]

def starCharter : CardDef :=
  fromOracle [
    "Star Charter",
    "{3}{W}",
    "Creature — Bat Cleric",
    "3/1",
    "Flying",
    "At the beginning of your end step, if you gained or lost life this turn, look at the top four cards of your library. You may reveal a creature card with power 3 or less from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def starfallInvocation : CardDef :=
  fromOracle [
    "Starfall Invocation",
    "{3}{W}{W}",
    "Sorcery",
    "Gift a card (You may promise an opponent a gift as you cast this spell. If you do, they draw a card before its other effects.)",
    "Destroy all creatures. If the gift was promised, return a creature card put into your graveyard this way to the battlefield under your control."
  ]

def starforgedSword : CardDef :=
  fromOracle [
    "Starforged Sword",
    "{4}",
    "Artifact — Equipment",
    "Gift a tapped Fish (You may promise an opponent a gift as you cast this spell. If you do, when it enters, they create a tapped 1/1 blue Fish creature token.)",
    "When this Equipment enters, if the gift was promised, attach this Equipment to target creature you control.",
    "Equipped creature gets +3/+3 and loses flying.",
    "Equip {3}"
  ]

def starlitSoothsayer : CardDef :=
  fromOracle [
    "Starlit Soothsayer",
    "{2}{B}",
    "Creature — Bat Cleric",
    "2/2",
    "Flying",
    "At the beginning of your end step, if you gained or lost life this turn, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def starscapeCleric : CardDef :=
  fromOracle [
    "Starscape Cleric",
    "{1}{B}",
    "Creature — Bat Cleric",
    "2/1",
    "Offspring {2}{B} (You may pay an additional {2}{B} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "Flying",
    "This creature can't block.",
    "Whenever you gain life, each opponent loses 1 life."
  ]

def starseerMentor : CardDef :=
  fromOracle [
    "Starseer Mentor",
    "{3}{W}{B}",
    "Creature — Bat Warlock",
    "3/5",
    "Flying, vigilance",
    "At the beginning of your end step, if you gained or lost life this turn, target opponent loses 3 life unless they sacrifice a nonland permanent of their choice or discard a card."
  ]

def steampathCharger : CardDef :=
  fromOracle [
    "Steampath Charger",
    "{1}{R}",
    "Creature — Lizard Warlock",
    "2/1",
    "Offspring {2} (You may pay an additional {2} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "When this creature dies, it deals 1 damage to target player."
  ]

def stickytongueSentinel : CardDef :=
  fromOracle [
    "Stickytongue Sentinel",
    "{2}{G}",
    "Creature — Frog Warrior",
    "3/3",
    "Reach",
    "When this creature enters, return up to one other target permanent you control to its owner's hand."
  ]

def stockingThePantry : CardDef :=
  fromOracle [
    "Stocking the Pantry",
    "{G}",
    "Enchantment",
    "Whenever you put one or more +1/+1 counters on a creature you control, put a supply counter on this enchantment.",
    "{2}, Remove a supply counter from this enchantment: Draw a card."
  ]

def stormchasersTalent : CardDef :=
  fromOracle [
    "Stormchaser's Talent",
    "{U}",
    "Enchantment — Class",
    "(Gain the next level as a sorcery to add its ability.)",
    "When this Class enters, create a 1/1 blue and red Otter creature token with prowess.",
    "{3}{U}: Level 2",
    "When this Class becomes level 2, return target instant or sorcery card from your graveyard to your hand.",
    "{5}{U}: Level 3",
    "Whenever you cast an instant or sorcery spell, create a 1/1 blue and red Otter creature token with prowess."
  ]

def stormsplitter : CardDef :=
  fromOracle [
    "Stormsplitter",
    "{3}{R}",
    "Creature — Otter Wizard",
    "1/4",
    "Haste",
    "Whenever you cast an instant or sorcery spell, create a token that's a copy of this creature. Exile that token at the beginning of the next end step."
  ]

def sugarCoat : CardDef :=
  fromOracle [
    "Sugar Coat",
    "{2}{U}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature or Food",
    "Enchanted permanent is a colorless Food artifact with \"{2}, {T}, Sacrifice this artifact: You gain 3 life\" and loses all other card types and abilities."
  ]

def sunshowerDruid : CardDef :=
  fromOracle [
    "Sunshower Druid",
    "{G}",
    "Creature — Frog Druid",
    "0/2",
    "When this creature enters, put a +1/+1 counter on target creature and you gain 1 life."
  ]

def sunspineLynx : CardDef :=
  fromOracle [
    "Sunspine Lynx",
    "{2}{R}{R}",
    "Creature — Elemental Cat",
    "5/4",
    "Players can't gain life.",
    "Damage can't be prevented.",
    "When this creature enters, it deals damage to each player equal to the number of nonbasic lands that player controls."
  ]

def swordOfVengeance : CardDef :=
  fromOracle [
    "Sword of Vengeance",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+0 and has first strike, vigilance, trample, and haste.",
    "Equip {3}"
  ]

def takeOutTheTrash : CardDef :=
  fromOracle [
    "Take Out the Trash",
    "{1}{R}",
    "Instant",
    "Take Out the Trash deals 3 damage to target creature or planeswalker. If you control a Raccoon, you may discard a card. If you do, draw a card."
  ]

def tangleTumbler : CardDef :=
  fromOracle [
    "Tangle Tumbler",
    "{3}",
    "Artifact — Vehicle",
    "6/6",
    "Vigilance",
    "{3}, {T}: Put a +1/+1 counter on target creature.",
    "Tap two untapped tokens you control: This Vehicle becomes an artifact creature until end of turn."
  ]

def teapotSlinger : CardDef :=
  fromOracle [
    "Teapot Slinger",
    "{3}{R}",
    "Creature — Raccoon Warrior",
    "3/4",
    "Menace",
    "Whenever you expend 4, this creature deals 2 damage to each opponent. (You expend 4 as you spend your fourth total mana to cast spells during a turn.)"
  ]

def tempestAngler : CardDef :=
  fromOracle [
    "Tempest Angler",
    "{1}{U/R}{U/R}",
    "Creature — Otter Wizard",
    "2/2",
    "Whenever you cast a noncreature spell, put a +1/+1 counter on this creature."
  ]

def tenderWildguide : CardDef :=
  fromOracle [
    "Tender Wildguide",
    "{1}{G}",
    "Creature — Possum Druid",
    "2/2",
    "Offspring {2} (You may pay an additional {2} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "{T}: Add one mana of any color.",
    "{T}: Put a +1/+1 counter on this creature."
  ]

def theInfamousCruelclaw : CardDef :=
  fromOracle [
    "The Infamous Cruelclaw",
    "{1}{B}{R}",
    "Legendary Creature — Weasel Mercenary",
    "3/3",
    "Menace",
    "Whenever The Infamous Cruelclaw deals combat damage to a player, exile cards from the top of your library until you exile a nonland card. You may cast that card by discarding a card rather than paying its mana cost."
  ]

def thievingOtter : CardDef :=
  fromOracle [
    "Thieving Otter",
    "{2}{U}",
    "Creature — Otter",
    "2/2",
    "Whenever this creature deals damage to an opponent, draw a card."
  ]

def thistledownPlayers : CardDef :=
  fromOracle [
    "Thistledown Players",
    "{2}{W}",
    "Creature — Mouse Bard",
    "3/3",
    "Whenever this creature attacks, untap target nonland permanent."
  ]

def thornplateIntimidator : CardDef :=
  fromOracle [
    "Thornplate Intimidator",
    "{3}{B}",
    "Creature — Rat Rogue",
    "4/3",
    "Offspring {3} (You may pay an additional {3} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "When this creature enters, target opponent loses 3 life unless they sacrifice a nonland permanent of their choice or discard a card."
  ]

def thornvaultForager : CardDef :=
  fromOracle [
    "Thornvault Forager",
    "{1}{G}",
    "Creature — Squirrel Ranger",
    "2/2",
    "{T}: Add {G}.",
    "{T}, Forage: Add two mana in any combination of colors. (To forage, exile three cards from your graveyard or sacrifice a Food.)",
    "{3}{G}, {T}: Search your library for a Squirrel card, reveal it, put it into your hand, then shuffle."
  ]

def thoughtShucker : CardDef :=
  fromOracle [
    "Thought Shucker",
    "{1}{U}",
    "Creature — Rat Rogue",
    "1/3",
    "Threshold — {1}{U}: Put a +1/+1 counter on this creature and draw a card. Activate only if there are seven or more cards in your graveyard and only once."
  ]

def thoughtStalkerWarlock : CardDef :=
  fromOracle [
    "Thought-Stalker Warlock",
    "{2}{B}",
    "Creature — Lizard Warlock",
    "2/2",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When this creature enters, choose target opponent. If they lost life this turn, they reveal their hand, you choose a nonland card from it, and they discard that card. Otherwise, they discard a card."
  ]

def threeTreeCity : CardDef :=
  fromOracle [
    "Three Tree City",
    "Legendary Land",
    "As Three Tree City enters, choose a creature type.",
    "{T}: Add {C}.",
    "{2}, {T}: Choose a color. Add an amount of mana of that color equal to the number of creatures you control of the chosen type."
  ]

def threeTreeRootweaver : CardDef :=
  fromOracle [
    "Three Tree Rootweaver",
    "{1}{G}",
    "Creature — Mole Druid",
    "1/3",
    "{T}: Add one mana of any color."
  ]

def threeTreeScribe : CardDef :=
  fromOracle [
    "Three Tree Scribe",
    "{1}{G}",
    "Creature — Frog Druid",
    "2/3",
    "Whenever this creature or another creature you control leaves the battlefield without dying, put a +1/+1 counter on target creature you control."
  ]

def thundertrapTrainer : CardDef :=
  fromOracle [
    "Thundertrap Trainer",
    "{1}{U}",
    "Creature — Otter Wizard",
    "1/2",
    "Offspring {4} (You may pay an additional {4} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "When this creature enters, look at the top four cards of your library. You may reveal a noncreature, nonland card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def tidecallerMentor : CardDef :=
  fromOracle [
    "Tidecaller Mentor",
    "{1}{U}{B}",
    "Creature — Rat Wizard",
    "3/3",
    "Menace",
    "Threshold — When this creature enters, if there are seven or more cards in your graveyard, return up to one target nonland permanent to its owner's hand."
  ]

def treeguardDuo : CardDef :=
  fromOracle [
    "Treeguard Duo",
    "{3}{G}",
    "Creature — Frog Rabbit",
    "3/4",
    "When this creature enters, until end of turn, target creature you control gains vigilance and gets +X/+X, where X is the number of creatures you control."
  ]

def treetopSentries : CardDef :=
  fromOracle [
    "Treetop Sentries",
    "{3}{G}",
    "Creature — Squirrel Archer",
    "2/4",
    "Reach",
    "When this creature enters, you may forage. If you do, draw a card. (To forage, exile three cards from your graveyard or sacrifice a Food.)"
  ]

def valleyFlamecaller : CardDef :=
  fromOracle [
    "Valley Flamecaller",
    "{2}{R}",
    "Creature — Lizard Warlock",
    "3/3",
    "If a Lizard, Mouse, Otter, or Raccoon you control would deal damage to a permanent or player, it deals that much damage plus 1 instead."
  ]

def valleyFloodcaller : CardDef :=
  fromOracle [
    "Valley Floodcaller",
    "{2}{U}",
    "Creature — Otter Wizard",
    "2/2",
    "Flash",
    "You may cast noncreature spells as though they had flash.",
    "Whenever you cast a noncreature spell, Birds, Frogs, Otters, and Rats you control get +1/+1 until end of turn. Untap them."
  ]

def valleyMightcaller : CardDef :=
  fromOracle [
    "Valley Mightcaller",
    "{G}",
    "Creature — Frog Warrior",
    "1/1",
    "Trample",
    "Whenever another Frog, Rabbit, Raccoon, or Squirrel you control enters, put a +1/+1 counter on this creature."
  ]

def valleyQuestcaller : CardDef :=
  fromOracle [
    "Valley Questcaller",
    "{1}{W}",
    "Creature — Rabbit Warrior",
    "2/3",
    "Whenever one or more other Rabbits, Bats, Birds, and/or Mice you control enter, scry 1.",
    "Other Rabbits, Bats, Birds, and Mice you control get +1/+1."
  ]

def valleyRally : CardDef :=
  fromOracle [
    "Valley Rally",
    "{2}{R}",
    "Instant",
    "Gift a Food (You may promise an opponent a gift as you cast this spell. If you do, they create a Food token before its other effects. It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Creatures you control get +2/+0 until end of turn. If the gift was promised, target creature you control gains first strike until end of turn."
  ]

def valleyRotcaller : CardDef :=
  fromOracle [
    "Valley Rotcaller",
    "{1}{B}",
    "Creature — Squirrel Warlock",
    "1/3",
    "Menace",
    "Whenever this creature attacks, each opponent loses X life and you gain X life, where X is the number of other Squirrels, Bats, Lizards, and Rats you control."
  ]

def veteranGuardmouse : CardDef :=
  fromOracle [
    "Veteran Guardmouse",
    "{3}{R/W}",
    "Creature — Mouse Soldier",
    "3/4",
    "Valiant — Whenever this creature becomes the target of a spell or ability you control for the first time each turn, it gets +1/+0 and gains first strike until end of turn. Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def vinereapMentor : CardDef :=
  fromOracle [
    "Vinereap Mentor",
    "{B}{G}",
    "Creature — Squirrel Druid",
    "3/2",
    "When this creature enters or dies, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def vrenTheRelentless : CardDef :=
  fromOracle [
    "Vren, the Relentless",
    "{2}{U}{B}",
    "Legendary Creature — Rat Rogue",
    "3/4",
    "Ward {2}",
    "If a creature an opponent controls would die, exile it instead.",
    "At the beginning of each end step, create X 1/1 black Rat creature tokens with \"This token gets +1/+1 for each other Rat you control,\" where X is the number of creatures that were exiled under your opponents' control this turn."
  ]

def wandertaleMentor : CardDef :=
  fromOracle [
    "Wandertale Mentor",
    "{R}{G}",
    "Creature — Raccoon Bard",
    "2/2",
    "Whenever you expend 4, put a +1/+1 counter on this creature. (You expend 4 as you spend your fourth total mana to cast spells during a turn.)",
    "{T}: Add {R} or {G}."
  ]

def warSqueak : CardDef :=
  fromOracle [
    "War Squeak",
    "{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, target creature an opponent controls can't block this turn.",
    "Enchanted creature gets +1/+1 and has haste."
  ]

def warrenElder : CardDef :=
  fromOracle [
    "Warren Elder",
    "{1}{W}",
    "Creature — Rabbit Cleric",
    "2/2",
    "{3}{W}: Creatures you control get +1/+1 until end of turn."
  ]

def warrenWarleader : CardDef :=
  fromOracle [
    "Warren Warleader",
    "{2}{W}{W}",
    "Creature — Rabbit Knight",
    "4/4",
    "Offspring {2} (You may pay an additional {2} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "Whenever you attack, choose one —",
    "• Create a 1/1 white Rabbit creature token that's tapped and attacking.",
    "• Attacking creatures you control get +1/+1 until end of turn."
  ]

def waterspoutWarden : CardDef :=
  fromOracle [
    "Waterspout Warden",
    "{2}{U}",
    "Creature — Frog Soldier",
    "3/2",
    "Whenever this creature attacks, if another creature entered the battlefield under your control this turn, this creature gains flying until end of turn."
  ]

def waxWaneWitness : CardDef :=
  fromOracle [
    "Wax-Wane Witness",
    "{3}{W}",
    "Creature — Bat Cleric",
    "2/4",
    "Flying, vigilance",
    "Whenever you gain or lose life during your turn, this creature gets +1/+0 until end of turn."
  ]

def wearDown : CardDef :=
  fromOracle [
    "Wear Down",
    "{1}{G}",
    "Sorcery",
    "Gift a card (You may promise an opponent a gift as you cast this spell. If you do, they draw a card before its other effects.)",
    "Destroy target artifact or enchantment. If the gift was promised, instead destroy two target artifacts and/or enchantments."
  ]

def whiskerquillScribe : CardDef :=
  fromOracle [
    "Whiskerquill Scribe",
    "{1}{R}",
    "Creature — Mouse Citizen",
    "2/2",
    "Valiant — Whenever this creature becomes the target of a spell or ability you control for the first time each turn, you may discard a card. If you do, draw a card."
  ]

def whiskervaleForerunner : CardDef :=
  fromOracle [
    "Whiskervale Forerunner",
    "{3}{W}",
    "Creature — Mouse Bard",
    "3/4",
    "Valiant — Whenever this creature becomes the target of a spell or ability you control for the first time each turn, look at the top five cards of your library. You may reveal a creature card with mana value 3 or less from among them. You may put it onto the battlefield if it's your turn. If you don't put it onto the battlefield, put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def wicksPatrol : CardDef :=
  fromOracle [
    "Wick's Patrol",
    "{4}{B}{B}",
    "Creature — Rat Warlock",
    "5/3",
    "When this creature enters, mill three cards. When you do, target creature an opponent controls gets -X/-X until end of turn, where X is the greatest mana value among cards in your graveyard."
  ]

def wickTheWhorledMind : CardDef :=
  fromOracle [
    "Wick, the Whorled Mind",
    "{3}{B}",
    "Legendary Creature — Rat Warlock",
    "2/4",
    "Whenever Wick or another Rat you control enters, create a 1/1 black Snail creature token if you don't control a Snail. Otherwise, put a +1/+1 counter on a Snail you control.",
    "{U}{B}{R}, Sacrifice a Snail: Wick deals damage equal to the sacrificed creature's power to each opponent. Then draw cards equal to the sacrificed creature's power."
  ]

def wildfireHowl : CardDef :=
  fromOracle [
    "Wildfire Howl",
    "{1}{R}{R}",
    "Sorcery",
    "Gift a card (You may promise an opponent a gift as you cast this spell. If you do, they draw a card before its other effects.)",
    "Wildfire Howl deals 2 damage to each creature. If the gift was promised, instead Wildfire Howl deals 1 damage to any target and 2 damage to each creature."
  ]

def wishingWell : CardDef :=
  fromOracle [
    "Wishing Well",
    "{3}{U}",
    "Artifact",
    "{T}: Put a coin counter on this artifact. When you do, you may cast target instant or sorcery card with mana value equal to the number of coin counters on this artifact from your graveyard without paying its mana cost. If that spell would be put into your graveyard, exile it instead. Activate only as a sorcery."
  ]

def ygraEaterOfAll : CardDef :=
  fromOracle [
    "Ygra, Eater of All",
    "{3}{B}{G}",
    "Legendary Creature — Elemental Cat",
    "6/6",
    "Ward—Sacrifice a Food.",
    "Other creatures are Food artifacts in addition to their other types and have \"{2}, {T}, Sacrifice this permanent: You gain 3 life.\"",
    "Whenever a Food is put into a graveyard from the battlefield, put two +1/+1 counters on Ygra."
  ]

def zoralineCosmosCaller : CardDef :=
  fromOracle [
    "Zoraline, Cosmos Caller",
    "{1}{W}{B}",
    "Legendary Creature — Bat Cleric",
    "3/3",
    "Flying, vigilance",
    "Whenever a Bat you control attacks, you gain 1 life.",
    "Whenever Zoraline enters or attacks, you may pay {W}{B} and 2 life. When you do, return target nonland permanent card with mana value 3 or less from your graveyard to the battlefield with a finality counter on it."
  ]

/-- Every unique playable card in *Bloomburrow* (BLB). -/
@[irreducible, noinline] def bloomburrowCards : Array CardDef := #[
  agateAssault,
  agateBladeAssassin,
  alaniaDivergentStorm,
  alaniasPathmaker,
  artistsTalent,
  azureBeastbinder,
  bakersbaneDuo,
  banditsTalent,
  banishingLight,
  barkformHarvester,
  barkKnuckleBoxer,
  baylenTheHaymaker,
  bellowingCrier,
  bezaTheBoundingSpring,
  blacksmithsTalent,
  bloomingBlast,
  blossomingSands,
  bonebindOrator,
  bonecacheOverseer,
  brambleguardCaptain,
  brambleguardVeteran,
  braveKinDuo,
  brazenCollector,
  briaRiptideRogue,
  brightbladeStoat,
  buildersTalent,
  bumbleflowersSharepot,
  burrowguardMentor,
  bushyBodyguard,
  byrkeLongEarOfTheLaw,
  bywayBarterer,
  cacheGrab,
  calamitousTide,
  camelliaTheSeedmiser,
  caretakersTalent,
  carrotCake,
  charmedSleep,
  cinderingCutthroat,
  clementTheWorrywort,
  clifftopLookout,
  coilingRebirth,
  colossification,
  conductElectricity,
  consumedByGreed,
  corpseberryCultivator,
  coruscationMage,
  cruelclawsHeist,
  crumbAndGetIt,
  curiousForager,
  daggerfangDuo,
  daringWaverider,
  darkstarAugur,
  dawnsTruce,
  dazzlingDenial,
  dewdropCure,
  direDowndraft,
  diresight,
  dourPortMage,
  downwindAmbusher,
  dragonhawkFatesTempest,
  dreamdewEntrancer,
  driftgloomCoyote,
  druidOfTheSpade,
  earlyWinter,
  eddymurkCrab,
  elugeTheShorelessSea,
  emberheartChallenger,
  essenceChanneler,
  fabledPassage,
  featherOfFlight,
  fecundGreenshell,
  feedTheCycle,
  fell,
  festivalOfEmbers,
  finchFormation,
  finneasAceArcher,
  fireglassMentor,
  flamecacheGecko,
  flameLash,
  flowerfootSwordmaster,
  forest,
  forTheCommonGood,
  fountainport,
  fountainportBell,
  frilledSparkshooter,
  galewindMoose,
  gevScaledScorch,
  giantGrowth,
  glarbCalamitysAugur,
  glidediveDuo,
  gossipsTalent,
  harnesserOfStorms,
  harvestriteHost,
  hazardrootHerbalist,
  hazelsNocturne,
  headOfTheHomestead,
  heapedHarvest,
  heartfireHero,
  hearthbornBattler,
  heirloomEpic,
  helgaSkittishSeer,
  hiddenGrotto,
  highStride,
  hiredClaw,
  hivespineWolverine,
  hoardersOverflow,
  honoredDreyleader,
  hopToIt,
  hugsGrislyGuardian,
  huntersTalent,
  huskbursterSwarm,
  innkeepersTalent,
  intoTheFloodMaw,
  intrepidRabbit,
  iridescentVinelasher,
  island,
  jackdawSavior,
  jollyGerbils,
  junkbladeBruiser,
  kastralTheWindcrested,
  keenEyedCurator,
  kindlesparkDuo,
  kitnap,
  kitsaOtterballElite,
  knightfisher,
  lifecreedDuo,
  lightshellDuo,
  lilypadVillage,
  lilysplashMentor,
  longRiverLurker,
  longRiversPull,
  longstalkBrawl,
  lumraBellowOfTheWoods,
  lunarConvocation,
  lupinflowerVillage,
  mabelHeirToCragflame,
  mabelsMettle,
  mahaItsFeathersNight,
  manifoldMouse,
  mightOfTheMeek,
  mindDrillAssailant,
  mindSpiral,
  mindSpring,
  mindwhisker,
  mistbreathElder,
  mockingbird,
  moonriseCleric,
  moonstoneHarbinger,
  mountain,
  mouseTrapper,
  mudflatVillage,
  muerraTrashTactician,
  nettleGuard,
  nightwhorlHermit,
  nocturnalHunger,
  oakhollowVillage,
  osteomancerAdept,
  otterballAntics,
  overprotect,
  partingGust,
  patchworkBanner,
  pawpatchFormation,
  pawpatchRecruit,
  pearlOfWisdom,
  peerlessRecycling,
  persistentMarshstalker,
  pileatedProvisioner,
  plains,
  playfulShove,
  plumecreedEscort,
  plumecreedMentor,
  polliwallop,
  pondProphet,
  portentOfCalamity,
  psychicWhorl,
  quaketuskBoar,
  rabbitResponse,
  rabidBite,
  rabidGnaw,
  raccoonRallier,
  ralCracklingWit,
  ravineRaider,
  repelCalamity,
  reptilianRecruiter,
  rockfaceVillage,
  rottenmouthViper,
  roughshodDuo,
  runAwayTogether,
  rustShieldRampager,
  ruthlessNegotiation,
  salvationSwan,
  savor,
  sazacapsBrew,
  scalesOfShale,
  scavengersTalent,
  scrapshooter,
  seasonedWarrenguard,
  seasonOfGathering,
  seasonOfLoss,
  seasonOfTheBold,
  seasonOfTheBurrow,
  seasonOfWeaving,
  seedglaiveMentor,
  seedpodSquire,
  serraRedeemer,
  shorelineLooter,
  shoreUp,
  shortBow,
  shrikeForce,
  sinisterMonolith,
  skyskipperDuo,
  sonarStrike,
  spellgyre,
  splashLasher,
  splashPortal,
  starCharter,
  starfallInvocation,
  starforgedSword,
  stargaze,
  starlitSoothsayer,
  starscapeCleric,
  starseerMentor,
  steampathCharger,
  stickytongueSentinel,
  stockingThePantry,
  stormcatchMentor,
  stormchasersTalent,
  stormsplitter,
  sugarCoat,
  sunshowerDruid,
  sunspineLynx,
  swamp,
  swiftwaterCliffs,
  swordOfVengeance,
  takeOutTheTrash,
  tangleTumbler,
  teapotSlinger,
  tempestAngler,
  tenderWildguide,
  theInfamousCruelclaw,
  thievingOtter,
  thistledownPlayers,
  thornplateIntimidator,
  thornvaultForager,
  thoughtShucker,
  thoughtStalkerWarlock,
  threeTreeCity,
  threeTreeMascot,
  threeTreeRootweaver,
  threeTreeScribe,
  thundertrapTrainer,
  tidecallerMentor,
  treeguardDuo,
  treetopSentries,
  unchartedHaven,
  valleyFlamecaller,
  valleyFloodcaller,
  valleyMightcaller,
  valleyQuestcaller,
  valleyRally,
  valleyRotcaller,
  veteranGuardmouse,
  vinereapMentor,
  vrenTheRelentless,
  wandertaleMentor,
  warrenElder,
  warrenWarleader,
  warSqueak,
  waterspoutWarden,
  waxWaneWitness,
  wearDown,
  whiskerquillScribe,
  whiskervaleForerunner,
  wicksPatrol,
  wickTheWhorledMind,
  wildfireHowl,
  wishingWell,
  ygraEaterOfAll,
  zoralineCosmosCaller
]

end Mtg.Engine.Catalog
