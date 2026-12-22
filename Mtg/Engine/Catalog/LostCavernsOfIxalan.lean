import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.StarTrekCommander

/-!
# The Lost Caverns of Ixalan catalog

Oracle characteristics for every unique playable card in *The Lost Caverns of Ixalan*
(LCI). Each new card is defined by its official Gatherer Oracle text, and every rules
line is modeled: no card keeps a line as printed text. Reprints already defined in
earlier catalog modules are reused directly.

Source: Gatherer set `LCI` (https://gatherer.wizards.com/sets/LCI; 465 English entries
deduplicating to 291 unique playable Oracle cards: 262 new cards including 35 transforming
double-faced cards, plus 29 reprints). When Scryfall does not match Gatherer, Gatherer is
authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def abuelosAwakening : CardDef :=
  fromOracle [
    "Abuelo's Awakening",
    "{X}{3}{W}",
    "Sorcery",
    "Return target artifact or non-Aura enchantment card from your graveyard to the battlefield with X additional +1/+1 counters on it. It's a 1/1 Spirit creature with flying in addition to its other types."
  ]

def abueloAncestralEcho : CardDef :=
  fromOracle [
    "Abuelo, Ancestral Echo",
    "{1}{W}{U}",
    "Legendary Creature — Spirit",
    "2/2",
    "Flying, ward {2}",
    "{1}{W}{U}: Exile another target creature or artifact you control. Return it to the battlefield under its owner's control at the beginning of the next end step."
  ]

def abyssalGorestalker : CardDef :=
  fromOracle [
    "Abyssal Gorestalker",
    "{4}{B}{B}",
    "Creature — Horror",
    "6/6",
    "When this creature enters, each player sacrifices two creatures of their choice."
  ]

def aclazotzDeepestBetrayal : CardDef :=
  fromOracle [
    "Aclazotz, Deepest Betrayal",
    "{3}{B}{B}",
    "Legendary Creature — Bat God",
    "4/4",
    "Flying, lifelink",
    "Whenever Aclazotz attacks, each opponent discards a card. For each opponent who can't, you draw a card.",
    "Whenever an opponent discards a land card, create a 1/1 black Bat creature token with flying.",
    "When Aclazotz dies, return it to the battlefield tapped and transformed under its owner's control.",
    "//",
    "Temple of the Dead",
    "Land",
    "(Transforms from Aclazotz, Deepest Betrayal.)",
    "{T}: Add {B}.",
    "{2}{B}, {T}: Transform this land. Activate only if a player has one or fewer cards in hand and only as a sorcery."
  ]

def acolyteOfAclazotz : CardDef :=
  fromOracle [
    "Acolyte of Aclazotz",
    "{2}{B}",
    "Creature — Vampire Cleric",
    "1/4",
    "{T}, Sacrifice another creature or artifact: Each opponent loses 1 life and you gain 1 life."
  ]

def adaptiveGemguard : CardDef :=
  fromOracle [
    "Adaptive Gemguard",
    "{3}{W}",
    "Artifact Creature — Gnome",
    "3/3",
    "Tap two untapped artifacts and/or creatures you control: Put a +1/+1 counter on this creature. Activate only as a sorcery."
  ]

def akalPakalFirstAmongEquals : CardDef :=
  fromOracle [
    "Akal Pakal, First Among Equals",
    "{2}{U}",
    "Legendary Creature — Human Advisor",
    "1/5",
    "At the beginning of each player's end step, if an artifact entered the battlefield under your control this turn, look at the top two cards of your library. Put one of them into your hand and the other into your graveyard."
  ]

def akawalliTheSeethingTower : CardDef :=
  fromOracle [
    "Akawalli, the Seething Tower",
    "{1}{B}{G}",
    "Legendary Creature — Fungus",
    "3/3",
    "Descend 4 — As long as there are four or more permanent cards in your graveyard, Akawalli gets +2/+2 and has trample.",
    "Descend 8 — As long as there are eight or more permanent cards in your graveyard, Akawalli gets an additional +2/+2 and can't be blocked by more than one creature."
  ]

def amaliaBenavidesAguirre : CardDef :=
  fromOracle [
    "Amalia Benavides Aguirre",
    "{W}{B}",
    "Legendary Creature — Vampire Scout",
    "2/2",
    "Ward—Pay 3 life.",
    "Whenever you gain life, Amalia Benavides Aguirre explores. Then destroy all other creatures if its power is exactly 20. (To have this creature explore, reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on this creature, then put the card back or put it into your graveyard.)"
  ]

def ancestorsAid : CardDef :=
  fromOracle [
    "Ancestors' Aid",
    "{1}{R}",
    "Instant",
    "Target creature gets +2/+0 and gains first strike until end of turn.",
    "Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def ancestralReminiscence : CardDef :=
  fromOracle [
    "Ancestral Reminiscence",
    "{3}{U}",
    "Sorcery",
    "Draw three cards, then discard a card."
  ]

def animPakalThousandthMoon : CardDef :=
  fromOracle [
    "Anim Pakal, Thousandth Moon",
    "{1}{R}{W}",
    "Legendary Creature — Human Soldier",
    "1/2",
    "Whenever you attack with one or more non-Gnome creatures, put a +1/+1 counter on Anim Pakal, then create X 1/1 colorless Gnome artifact creature tokens that are tapped and attacking, where X is the number of +1/+1 counters on Anim Pakal."
  ]

def anotherChance : CardDef :=
  fromOracle [
    "Another Chance",
    "{2}{B}",
    "Instant",
    "You may mill two cards. Then return up to two creature cards from your graveyard to your hand. (To mill two cards, put the top two cards of your library into your graveyard.)"
  ]

def attentiveSunscribe : CardDef :=
  fromOracle [
    "Attentive Sunscribe",
    "{1}{W}",
    "Artifact Creature — Gnome",
    "2/2",
    "Whenever this creature becomes tapped, scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def bartolomeDelPresidio : CardDef :=
  fromOracle [
    "Bartolomé del Presidio",
    "{W}{B}",
    "Legendary Creature — Vampire Knight",
    "2/1",
    "Sacrifice another creature or artifact: Put a +1/+1 counter on Bartolomé del Presidio."
  ]

def baskingCapybara : CardDef :=
  fromOracle [
    "Basking Capybara",
    "{1}{G}",
    "Creature — Capybara",
    "1/3",
    "Descend 4 — This creature gets +3/+0 as long as there are four or more permanent cards in your graveyard."
  ]

def batColony : CardDef :=
  fromOracle [
    "Bat Colony",
    "{2}{W}",
    "Enchantment",
    "When this enchantment enters, create a 1/1 black Bat creature token with flying for each mana from a Cave spent to cast it.",
    "Whenever a Cave you control enters, put a +1/+1 counter on target creature you control."
  ]

def bedrockTortoise : CardDef :=
  fromOracle [
    "Bedrock Tortoise",
    "{3}{G}",
    "Creature — Turtle",
    "0/6",
    "During your turn, creatures you control have hexproof.",
    "Each creature you control with toughness greater than its power assigns combat damage equal to its toughness rather than its power."
  ]

def belligerentYearling : CardDef :=
  fromOracle [
    "Belligerent Yearling",
    "{1}{R}",
    "Creature — Dinosaur",
    "3/2",
    "Trample",
    "Whenever another Dinosaur you control enters, you may have this creature's base power become equal to that creature's power until end of turn."
  ]

def bloodletterOfAclazotz : CardDef :=
  fromOracle [
    "Bloodletter of Aclazotz",
    "{1}{B}{B}{B}",
    "Creature — Vampire Demon",
    "2/4",
    "Flying",
    "If an opponent would lose life during your turn, they lose twice that much life instead. (Damage causes loss of life.)"
  ]

def bloodthornFlail : CardDef :=
  fromOracle [
    "Bloodthorn Flail",
    "{B}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+1.",
    "Equip—Pay {3} or discard a card."
  ]

def bonehoardDracosaur : CardDef :=
  fromOracle [
    "Bonehoard Dracosaur",
    "{3}{R}{R}",
    "Creature — Dinosaur Dragon",
    "5/5",
    "Flying, first strike",
    "At the beginning of your upkeep, exile the top two cards of your library. You may play them this turn. If you exiled a land card this way, create a 3/1 red Dinosaur creature token. If you exiled a nonland card this way, create a Treasure token."
  ]

def brackishBlunder : CardDef :=
  fromOracle [
    "Brackish Blunder",
    "{1}{U}",
    "Instant",
    "Return target creature to its owner's hand. If it was tapped, create a Map token. (It's an artifact with \"{1}, {T}, Sacrifice this token: Target creature you control explores. Activate only as a sorcery.\")"
  ]

def braidedNet : CardDef :=
  fromOracle [
    "Braided Net",
    "{2}{U}",
    "Artifact",
    "This artifact enters with three net counters on it.",
    "{T}, Remove a net counter from this artifact: Tap another target nonland permanent. Its activated abilities can't be activated for as long as it remains tapped.",
    "Craft with artifact {1}{U}",
    "//",
    "Braided Quipu",
    "Artifact",
    "Color indicator: Blue",
    "{3}{U}, {T}: Draw a card for each artifact you control, then put this artifact into its owner's library third from the top."
  ]

def brasssTunnelGrinder : CardDef :=
  fromOracle [
    "Brass's Tunnel-Grinder",
    "{2}{R}",
    "Legendary Artifact",
    "When Brass's Tunnel-Grinder enters, discard any number of cards, then draw that many cards plus one.",
    "At the beginning of your end step, if you descended this turn, put a bore counter on Brass's Tunnel-Grinder. Then if there are three or more bore counters on it, remove those counters and transform it. (You descended if a permanent card was put into your graveyard from anywhere.)",
    "//",
    "Tecutlan, the Searing Rift",
    "Legendary Land — Cave",
    "(Transforms from Brass's Tunnel-Grinder.)",
    "{T}: Add {R}.",
    "Whenever you cast a permanent spell using mana produced by Tecutlan, discover X, where X is that spell's mana value."
  ]

def brazenBlademaster : CardDef :=
  fromOracle [
    "Brazen Blademaster",
    "{2}{R}",
    "Creature — Orc Pirate",
    "2/3",
    "Whenever this creature attacks while you control two or more artifacts, it gets +2/+1 until end of turn."
  ]

def breechesEagerPillager : CardDef :=
  fromOracle [
    "Breeches, Eager Pillager",
    "{2}{R}",
    "Legendary Creature — Goblin Pirate",
    "3/3",
    "First strike",
    "Whenever a Pirate you control attacks, choose one that hasn't been chosen this turn —",
    "• Create a Treasure token.",
    "• Target creature can't block this turn.",
    "• Exile the top card of your library. You may play it this turn."
  ]

def bringerOfTheLastGift : CardDef :=
  fromOracle [
    "Bringer of the Last Gift",
    "{6}{B}{B}",
    "Creature — Vampire Demon",
    "6/6",
    "Flying",
    "When this creature enters, if you cast it, each player sacrifices all other creatures they control. Then each player returns all creature cards from their graveyard that weren't put there this way to the battlefield."
  ]

def broodrageMycoid : CardDef :=
  fromOracle [
    "Broodrage Mycoid",
    "{3}{B}",
    "Creature — Fungus",
    "4/3",
    "At the beginning of your end step, if you descended this turn, create a 1/1 black Fungus creature token with \"This token can't block.\" (You descended if a permanent card was put into your graveyard from anywhere.)"
  ]

def buriedTreasure : CardDef :=
  fromOracle [
    "Buried Treasure",
    "{2}",
    "Artifact — Treasure",
    "{T}, Sacrifice this artifact: Add one mana of any color.",
    "{5}, Exile this card from your graveyard: Discover 5. Activate only as a sorcery. (Exile cards from the top of your library until you exile a nonland card with mana value 5 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def burningSunCavalry : CardDef :=
  fromOracle [
    "Burning Sun Cavalry",
    "{1}{R}",
    "Creature — Human Knight",
    "2/2",
    "Whenever this creature attacks or blocks while you control a Dinosaur, this creature gets +1/+1 until end of turn."
  ]

def calamitousCaveIn : CardDef :=
  fromOracle [
    "Calamitous Cave-In",
    "{3}{R}",
    "Sorcery",
    "Calamitous Cave-In deals X damage to each creature and each planeswalker, where X is the number of Caves you control plus the number of Cave cards in your graveyard."
  ]

def canonizedInBlood : CardDef :=
  fromOracle [
    "Canonized in Blood",
    "{1}{B}",
    "Enchantment",
    "At the beginning of your end step, if you descended this turn, put a +1/+1 counter on target creature you control. (You descended if a permanent card was put into your graveyard from anywhere.)",
    "{5}{B}{B}, Sacrifice this enchantment: Create a 4/3 white and black Vampire Demon creature token with flying."
  ]

def caparoctiSunborn : CardDef :=
  fromOracle [
    "Caparocti Sunborn",
    "{2}{R}{W}",
    "Legendary Creature — Human Soldier",
    "4/4",
    "Whenever Caparocti Sunborn attacks, you may tap two untapped artifacts and/or creatures you control. If you do, discover 3. (Exile cards from the top of your library until you exile a nonland card with mana value 3 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def captainStormCosmiumRaider : CardDef :=
  fromOracle [
    "Captain Storm, Cosmium Raider",
    "{U}{R}",
    "Legendary Creature — Human Pirate",
    "2/2",
    "Whenever an artifact you control enters, put a +1/+1 counter on target Pirate you control."
  ]

def captivatingCave : CardDef :=
  fromOracle [
    "Captivating Cave",
    "Land — Cave",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color.",
    "{4}, {T}, Sacrifice this land: Put two +1/+1 counters on target creature. Activate only as a sorcery."
  ]

def careeningMineCart : CardDef :=
  fromOracle [
    "Careening Mine Cart",
    "{3}",
    "Artifact — Vehicle",
    "3/3",
    "Whenever this Vehicle attacks, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def cartographersCompanion : CardDef :=
  fromOracle [
    "Cartographer's Companion",
    "{3}",
    "Artifact Creature — Gnome",
    "2/1",
    "When this creature enters, create a Map token. (It's an artifact with \"{1}, {T}, Sacrifice this token: Target creature you control explores. Activate only as a sorcery.\")"
  ]

def cavernOfSouls : CardDef :=
  fromOracle [
    "Cavern of Souls",
    "Land",
    "As this land enters, choose a creature type.",
    "{T}: Add {C}.",
    "{T}: Add one mana of any color. Spend this mana only to cast a creature spell of the chosen type, and that spell can't be countered."
  ]

def cavernStomper : CardDef :=
  fromOracle [
    "Cavern Stomper",
    "{4}{G}{G}",
    "Creature — Dinosaur",
    "7/7",
    "When this creature enters, scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)",
    "{3}{G}: This creature can't be blocked by creatures with power 2 or less this turn."
  ]

def cavernousMaw : CardDef :=
  fromOracle [
    "Cavernous Maw",
    "Land — Cave",
    "{T}: Add {C}.",
    "{2}: This land becomes a 3/3 Elemental creature until end of turn. It's still a Cave land. Activate only if the number of other Caves you control plus the number of Cave cards in your graveyard is three or greater."
  ]

def cenoteScout : CardDef :=
  fromOracle [
    "Cenote Scout",
    "{G}",
    "Creature — Merfolk Scout",
    "1/1",
    "When this creature enters, it explores. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on this creature, then put the card back or put it into your graveyard.)"
  ]

def childOfTheVolcano : CardDef :=
  fromOracle [
    "Child of the Volcano",
    "{3}{R}",
    "Creature — Elemental",
    "3/3",
    "Trample",
    "At the beginning of your end step, if you descended this turn, put a +1/+1 counter on this creature. (You descended if a permanent card was put into your graveyard from anywhere.)"
  ]

def chupacabraEcho : CardDef :=
  fromOracle [
    "Chupacabra Echo",
    "{2}{B}{B}",
    "Creature — Beast Horror Spirit",
    "3/2",
    "Fathomless descent — When this creature enters, target creature an opponent controls gets -X/-X until end of turn, where X is the number of permanent cards in your graveyard."
  ]

def clayFiredBricks : CardDef :=
  fromOracle [
    "Clay-Fired Bricks",
    "{1}{W}",
    "Artifact",
    "When this artifact enters, search your library for a basic Plains card, reveal it, put it into your hand, then shuffle. You gain 2 life.",
    "Craft with artifact {5}{W}{W} ({5}{W}{W}, Exile this artifact, Exile another artifact you control or an artifact card from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Cosmium Kiln",
    "Artifact",
    "Color indicator: White",
    "When this artifact enters, create two 1/1 colorless Gnome artifact creature tokens.",
    "Creatures you control get +1/+1."
  ]

def coatiScavenger : CardDef :=
  fromOracle [
    "Coati Scavenger",
    "{2}{G}",
    "Creature — Raccoon",
    "3/2",
    "Descend 4 — When this creature enters, if there are four or more permanent cards in your graveyard, return target permanent card from your graveyard to your hand."
  ]

def cogworkWrestler : CardDef :=
  fromOracle [
    "Cogwork Wrestler",
    "{U}",
    "Artifact Creature — Gnome",
    "1/2",
    "Flash",
    "When this creature enters, target creature an opponent controls gets -2/-0 until end of turn."
  ]

def colossadactyl : CardDef :=
  fromOracle [
    "Colossadactyl",
    "{2}{G}{G}",
    "Creature — Dinosaur",
    "4/5",
    "Reach, trample"
  ]

def compassGnome : CardDef :=
  fromOracle [
    "Compass Gnome",
    "{2}",
    "Artifact Creature — Gnome",
    "2/1",
    "When this creature enters, you may search your library for a basic land card or Cave card, reveal it, then shuffle and put that card on top."
  ]

def confoundingRiddle : CardDef :=
  fromOracle [
    "Confounding Riddle",
    "{2}{U}",
    "Instant",
    "Choose one —",
    "• Look at the top four cards of your library. Put one of them into your hand and the rest into your graveyard.",
    "• Counter target spell unless its controller pays {4}."
  ]

def contestedGameBall : CardDef :=
  fromOracle [
    "Contested Game Ball",
    "{2}",
    "Artifact",
    "Whenever you're dealt combat damage, the attacking player gains control of this artifact and untaps it.",
    "{2}, {T}: Draw a card and put a point counter on this artifact. Then if it has five or more point counters on it, sacrifice it and create a Treasure token."
  ]

def corpsesOfTheLost : CardDef :=
  fromOracle [
    "Corpses of the Lost",
    "{2}{B}",
    "Enchantment",
    "Skeletons you control get +1/+0 and have haste.",
    "When this enchantment enters, create a 2/2 black Skeleton Pirate creature token.",
    "At the beginning of your end step, if you descended this turn, you may pay 1 life. If you do, return this enchantment to its owner's hand. (You descended if a permanent card was put into your graveyard from anywhere.)"
  ]

def cosmiumBlast : CardDef :=
  fromOracle [
    "Cosmium Blast",
    "{1}{W}",
    "Instant",
    "Cosmium Blast deals 4 damage to target attacking or blocking creature."
  ]

def cosmiumConfluence : CardDef :=
  fromOracle [
    "Cosmium Confluence",
    "{4}{G}",
    "Sorcery",
    "Choose three. You may choose the same mode more than once.",
    "• Search your library for a Cave card, put it onto the battlefield tapped, then shuffle.",
    "• Put three +1/+1 counters on a Cave you control. It becomes a 0/0 Elemental creature with haste. It's still a land.",
    "• Destroy target enchantment."
  ]

def councilOfEchoes : CardDef :=
  fromOracle [
    "Council of Echoes",
    "{4}{U}{U}",
    "Creature — Spirit Advisor",
    "4/4",
    "Flying",
    "Descend 4 — When this creature enters, if there are four or more permanent cards in your graveyard, return up to one target nonland permanent other than this creature to its owner's hand."
  ]

def curatorOfSunsCreation : CardDef :=
  fromOracle [
    "Curator of Sun's Creation",
    "{3}{R}",
    "Creature — Human Artificer",
    "3/3",
    "Whenever you discover, discover again for the same value. This ability triggers only once each turn."
  ]

def daringDiscovery : CardDef :=
  fromOracle [
    "Daring Discovery",
    "{4}{R}",
    "Sorcery",
    "Up to three target creatures can't block this turn.",
    "Discover 4. (Exile cards from the top of your library until you exile a nonland card with mana value 4 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def dauntlessDismantler : CardDef :=
  fromOracle [
    "Dauntless Dismantler",
    "{1}{W}",
    "Creature — Human Artificer",
    "1/4",
    "Artifacts your opponents control enter tapped.",
    "{X}{X}{W}, Sacrifice this creature: Destroy each artifact with mana value X."
  ]

def deadWeight : CardDef :=
  fromOracle [
    "Dead Weight",
    "{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets -2/-2."
  ]

def deathcapMarionette : CardDef :=
  fromOracle [
    "Deathcap Marionette",
    "{1}{B}",
    "Creature — Fungus",
    "1/1",
    "Deathtouch",
    "When this creature enters, you may mill two cards. (You may put the top two cards of your library into your graveyard.)"
  ]

def deconstructionHammer : CardDef :=
  fromOracle [
    "Deconstruction Hammer",
    "{W}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1 and has \"{3}, {T}, Sacrifice Deconstruction Hammer: Destroy target artifact or enchantment.\"",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def deepGoblinSkulltaker : CardDef :=
  fromOracle [
    "Deep Goblin Skulltaker",
    "{2}{B}",
    "Creature — Goblin Warrior",
    "2/2",
    "Menace",
    "At the beginning of your end step, if you descended this turn, put a +1/+1 counter on this creature. (You descended if a permanent card was put into your graveyard from anywhere.)"
  ]

def deepCavernBat : CardDef :=
  fromOracle [
    "Deep-Cavern Bat",
    "{1}{B}",
    "Creature — Bat",
    "1/1",
    "Flying, lifelink",
    "When this creature enters, look at target opponent's hand. You may exile a nonland card from it until this creature leaves the battlefield."
  ]

def deepfathomEcho : CardDef :=
  fromOracle [
    "Deepfathom Echo",
    "{2}{G}{U}",
    "Creature — Merfolk Spirit",
    "4/4",
    "At the beginning of combat on your turn, this creature explores. Then you may have it become a copy of another creature you control until end of turn. (To have this creature explore, reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on this creature, then put the card back or put it into your graveyard.)"
  ]

def deeprootPilgrimage : CardDef :=
  fromOracle [
    "Deeproot Pilgrimage",
    "{1}{U}",
    "Enchantment",
    "Whenever one or more nontoken Merfolk you control become tapped, create a 1/1 blue Merfolk creature token with hexproof."
  ]

def defossilize : CardDef :=
  fromOracle [
    "Defossilize",
    "{4}{B}",
    "Sorcery",
    "Return target creature card from your graveyard to the battlefield. That creature explores, then it explores again. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on that creature, then put the card back or put it into your graveyard. Then repeat this process.)"
  ]

def diamondPickAxe : CardDef :=
  fromOracle [
    "Diamond Pick-Axe",
    "{R}",
    "Artifact — Equipment",
    "Indestructible (Effects that say \"destroy\" don't destroy this Equipment.)",
    "Equipped creature gets +1/+1 and has \"Whenever this creature attacks, create a Treasure token.\" (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Equip {2}"
  ]

def didactEcho : CardDef :=
  fromOracle [
    "Didact Echo",
    "{4}{U}",
    "Creature — Spirit Cleric",
    "3/2",
    "When this creature enters, draw a card.",
    "Descend 4 — This creature has flying as long as there are four or more permanent cards in your graveyard."
  ]

def digsiteConservator : CardDef :=
  fromOracle [
    "Digsite Conservator",
    "{2}",
    "Artifact Creature — Gnome",
    "2/1",
    "Sacrifice this creature: Exile up to four target cards from a single graveyard. Activate only as a sorcery.",
    "When this creature dies, you may pay {4}. If you do, discover 4. (Exile cards from the top of your library until you exile a nonland card with mana value 4 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def dinotomaton : CardDef :=
  fromOracle [
    "Dinotomaton",
    "{3}{R}",
    "Artifact Creature — Dinosaur Gnome",
    "4/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When this creature enters, target creature you control gains menace until end of turn."
  ]

def direFlail : CardDef :=
  fromOracle [
    "Dire Flail",
    "{R}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+0.",
    "Equip {1}",
    "Craft with artifact {3}{R}{R} ({3}{R}{R}, Exile this artifact, Exile another artifact you control or an artifact card from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Dire Blunderbuss",
    "Artifact — Equipment",
    "Color indicator: Red",
    "Equipped creature gets +3/+0 and has \"Whenever this creature attacks, you may sacrifice an artifact other than Dire Blunderbuss. When you do, this creature deals damage equal to its power to target creature.\"",
    "Equip {1}"
  ]

def disruptorWanderglyph : CardDef :=
  fromOracle [
    "Disruptor Wanderglyph",
    "{4}",
    "Artifact Creature — Golem",
    "3/4",
    "Whenever this creature attacks, exile target card from an opponent's graveyard."
  ]

def disturbedSlumber : CardDef :=
  fromOracle [
    "Disturbed Slumber",
    "{1}{G}",
    "Instant",
    "Until end of turn, target land you control becomes a 4/4 Dinosaur creature with reach and haste. It's still a land. It must be blocked this turn if able."
  ]

def dowsingDevice : CardDef :=
  fromOracle [
    "Dowsing Device",
    "{1}{R}",
    "Artifact",
    "Whenever this artifact or another artifact you control enters, up to one target creature you control gets +1/+0 and gains haste until end of turn. Then transform this artifact if you control four or more artifacts.",
    "//",
    "Geode Grotto",
    "Land — Cave",
    "(Transforms from Dowsing Device.)",
    "{T}: Add {R}.",
    "{2}{R}, {T}: Until end of turn, target creature gains haste and gets +X/+0, where X is the number of artifacts you control. Activate only as a sorcery."
  ]

def dreadmawsIre : CardDef :=
  fromOracle [
    "Dreadmaw's Ire",
    "{R}",
    "Instant",
    "Until end of turn, target attacking creature gets +2/+2 and gains trample and \"Whenever this creature deals combat damage to a player, destroy target artifact that player controls.\""
  ]

def duskRoseReliquary : CardDef :=
  fromOracle [
    "Dusk Rose Reliquary",
    "{W}",
    "Artifact",
    "As an additional cost to cast this spell, sacrifice an artifact or creature.",
    "Ward {2}",
    "When this artifact enters, exile target artifact or creature an opponent controls until this artifact leaves the battlefield."
  ]

def earthshakerDreadmaw : CardDef :=
  fromOracle [
    "Earthshaker Dreadmaw",
    "{4}{G}{G}",
    "Creature — Dinosaur",
    "6/6",
    "Trample",
    "When this creature enters, draw a card for each other Dinosaur you control."
  ]

def echoOfDusk : CardDef :=
  fromOracle [
    "Echo of Dusk",
    "{1}{B}",
    "Creature — Vampire Spirit",
    "2/2",
    "Descend 4 — As long as there are four or more permanent cards in your graveyard, this creature gets +1/+1 and has lifelink."
  ]

def enterprisingScallywag : CardDef :=
  fromOracle [
    "Enterprising Scallywag",
    "{1}{R}",
    "Creature — Goblin Pirate",
    "2/2",
    "At the beginning of your end step, if you descended this turn, create a Treasure token. (You descended if a permanent card was put into your graveyard from anywhere.)"
  ]

def envoyOfOkinecAhau : CardDef :=
  fromOracle [
    "Envoy of Okinec Ahau",
    "{2}{W}",
    "Creature — Cat Advisor",
    "3/3",
    "{4}{W}: Create a 1/1 colorless Gnome artifact creature token."
  ]

def etalisFavor : CardDef :=
  fromOracle [
    "Etali's Favor",
    "{2}{R}",
    "Enchantment — Aura",
    "Enchant creature you control",
    "When this Aura enters, discover 3. (Exile cards from the top of your library until you exile a nonland card with mana value 3 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)",
    "Enchanted creature gets +1/+1 and has trample."
  ]

def explorersCache : CardDef :=
  fromOracle [
    "Explorer's Cache",
    "{1}{G}",
    "Artifact",
    "This artifact enters with two +1/+1 counters on it.",
    "Whenever a creature you control with a +1/+1 counter on it dies, put a +1/+1 counter on this artifact.",
    "{T}: Move a +1/+1 counter from this artifact onto target creature. Activate only as a sorcery."
  ]

def fabricationFoundry : CardDef :=
  fromOracle [
    "Fabrication Foundry",
    "{1}{W}",
    "Artifact",
    "{T}: Add {W}. Spend this mana only to cast an artifact spell or activate an ability of an artifact source.",
    "{2}{W}, {T}, Exile one or more other artifacts you control with total mana value X: Return target artifact card with mana value X or less from your graveyard to the battlefield. Activate only as a sorcery."
  ]

def familyReunion : CardDef :=
  fromOracle [
    "Family Reunion",
    "{1}{W}",
    "Instant",
    "Choose one —",
    "• Creatures you control get +1/+1 until end of turn.",
    "• Creatures you control gain hexproof until end of turn. (They can't be the targets of spells or abilities your opponents control.)"
  ]

def fanaticalOffering : CardDef :=
  fromOracle [
    "Fanatical Offering",
    "{1}{B}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice an artifact or creature.",
    "Draw two cards and create a Map token. (It's an artifact with \"{1}, {T}, Sacrifice this token: Target creature you control explores. Activate only as a sorcery.\")"
  ]

def forgottenMonument : CardDef :=
  fromOracle [
    "Forgotten Monument",
    "Land — Cave",
    "{T}: Add {C}.",
    "Other Caves you control have \"{T}, Pay 1 life: Add one mana of any color.\""
  ]

def frilledCaveWurm : CardDef :=
  fromOracle [
    "Frilled Cave-Wurm",
    "{3}{U}",
    "Creature — Salamander Wurm",
    "2/5",
    "Descend 4 — This creature gets +2/+0 as long as there are four or more permanent cards in your graveyard."
  ]

def fungalFortitude : CardDef :=
  fromOracle [
    "Fungal Fortitude",
    "{1}{B}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "Enchanted creature gets +2/+0.",
    "When enchanted creature dies, return it to the battlefield tapped under its owner's control."
  ]

def gargantuanLeech : CardDef :=
  fromOracle [
    "Gargantuan Leech",
    "{7}{B}",
    "Creature — Leech",
    "5/5",
    "This spell costs {1} less to cast for each Cave you control and each Cave card in your graveyard.",
    "Lifelink"
  ]

def geologicalAppraiser : CardDef :=
  fromOracle [
    "Geological Appraiser",
    "{2}{R}{R}",
    "Creature — Human Artificer",
    "3/2",
    "When this creature enters, if you cast it, discover 3. (Exile cards from the top of your library until you exile a nonland card with mana value 3 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def getLost : CardDef :=
  fromOracle [
    "Get Lost",
    "{1}{W}",
    "Instant",
    "Destroy target creature, enchantment, or planeswalker. Its controller creates two Map tokens. (They're artifacts with \"{1}, {T}, Sacrifice this token: Target creature you control explores. Activate only as a sorcery.\")"
  ]

def ghaltaStampedeTyrant : CardDef :=
  fromOracle [
    "Ghalta, Stampede Tyrant",
    "{5}{G}{G}{G}",
    "Legendary Creature — Elder Dinosaur",
    "12/12",
    "Trample",
    "When Ghalta enters, put any number of creature cards from your hand onto the battlefield."
  ]

def gishathSunsAvatar : CardDef :=
  fromOracle [
    "Gishath, Sun's Avatar",
    "{5}{R}{G}{W}",
    "Legendary Creature — Dinosaur Avatar",
    "7/6",
    "Vigilance, trample, haste",
    "Whenever Gishath deals combat damage to a player, reveal that many cards from the top of your library. Put any number of Dinosaur creature cards from among them onto the battlefield and the rest on the bottom of your library in a random order."
  ]

def glimpseTheCore : CardDef :=
  fromOracle [
    "Glimpse the Core",
    "{1}{G}",
    "Sorcery",
    "Choose one —",
    "• Search your library for a basic Forest card, put that card onto the battlefield tapped, then shuffle.",
    "• Return target Cave card from your graveyard to the battlefield tapped."
  ]

def glorifierOfSuffering : CardDef :=
  fromOracle [
    "Glorifier of Suffering",
    "{2}{W}",
    "Creature — Vampire Soldier",
    "3/2",
    "When this creature enters, you may sacrifice another creature or artifact. When you do, put a +1/+1 counter on each of up to two target creatures."
  ]

def glowcapLantern : CardDef :=
  fromOracle [
    "Glowcap Lantern",
    "{G}",
    "Artifact — Equipment",
    "Equipped creature has \"You may look at the top card of your library any time\" and \"Whenever this creature attacks, it explores.\" (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on that creature, then put the card back or put it into your graveyard.)",
    "Equip {2}"
  ]

def goblinTombRaider : CardDef :=
  fromOracle [
    "Goblin Tomb Raider",
    "{R}",
    "Creature — Goblin Pirate",
    "1/2",
    "As long as you control an artifact, this creature gets +1/+0 and has haste."
  ]

def goldfuryStrider : CardDef :=
  fromOracle [
    "Goldfury Strider",
    "{4}{R}",
    "Artifact Creature — Golem",
    "3/5",
    "Trample",
    "Tap two untapped artifacts and/or creatures you control: Target creature gets +2/+0 until end of turn. Activate only as a sorcery."
  ]

def graspingShadows : CardDef :=
  fromOracle [
    "Grasping Shadows",
    "{3}{B}",
    "Enchantment",
    "Whenever a creature you control attacks alone, it gains deathtouch and lifelink until end of turn. Put a dread counter on this enchantment. Then if there are three or more dread counters on it, transform it.",
    "//",
    "Shadows' Lair",
    "Land — Cave",
    "(Transforms from Grasping Shadows.)",
    "{T}: Add {B}.",
    "{B}, {T}, Remove a dread counter from this land: You draw a card and you lose 1 life."
  ]

def greedyFreebooter : CardDef :=
  fromOracle [
    "Greedy Freebooter",
    "{B}",
    "Creature — Human Pirate",
    "1/1",
    "When this creature dies, scry 1 and create a Treasure token. (To scry 1, look at the top card of your library. You may put that card on the bottom. A Treasure token is an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def growingRitesOfItlimoc : CardDef :=
  fromOracle [
    "Growing Rites of Itlimoc",
    "{2}{G}",
    "Legendary Enchantment",
    "When Growing Rites of Itlimoc enters, look at the top four cards of your library. You may reveal a creature card from among them and put it into your hand. Put the rest on the bottom of your library in any order.",
    "At the beginning of your end step, if you control four or more creatures, transform Growing Rites of Itlimoc.",
    "//",
    "Itlimoc, Cradle of the Sun",
    "Legendary Land",
    "(Transforms from Growing Rites of Itlimoc.)",
    "{T}: Add {G}.",
    "{T}: Add {G} for each creature you control."
  ]

def guardianOfTheGreatDoor : CardDef :=
  fromOracle [
    "Guardian of the Great Door",
    "{W}{W}",
    "Creature — Angel",
    "4/4",
    "As an additional cost to cast this spell, tap four untapped artifacts, creatures, and/or lands you control.",
    "Flying"
  ]

def hermiticNautilus : CardDef :=
  fromOracle [
    "Hermitic Nautilus",
    "{1}{U}",
    "Artifact Creature — Nautilus",
    "1/4",
    "Vigilance",
    "{1}{U}: This creature gets +3/-3 until end of turn."
  ]

def hiddenCourtyard : CardDef :=
  fromOracle [
    "Hidden Courtyard",
    "Land — Cave",
    "This land enters tapped.",
    "{T}: Add {W}.",
    "{4}{W}, {T}, Sacrifice this land: Discover 4. Activate only as a sorcery. (Exile cards from the top of your library until you exile a nonland card with mana value 4 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def hiddenNecropolis : CardDef :=
  fromOracle [
    "Hidden Necropolis",
    "Land — Cave",
    "This land enters tapped.",
    "{T}: Add {B}.",
    "{4}{B}, {T}, Sacrifice this land: Discover 4. Activate only as a sorcery. (Exile cards from the top of your library until you exile a nonland card with mana value 4 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def hiddenVolcano : CardDef :=
  fromOracle [
    "Hidden Volcano",
    "Land — Cave",
    "This land enters tapped.",
    "{T}: Add {R}.",
    "{4}{R}, {T}, Sacrifice this land: Discover 4. Activate only as a sorcery. (Exile cards from the top of your library until you exile a nonland card with mana value 4 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def hotfootGnome : CardDef :=
  fromOracle [
    "Hotfoot Gnome",
    "{2}{R}",
    "Artifact Creature — Gnome",
    "3/1",
    "Haste",
    "{T}: Another target creature gains haste until end of turn."
  ]

def hoverstonePilgrim : CardDef :=
  fromOracle [
    "Hoverstone Pilgrim",
    "{5}",
    "Artifact Creature — Golem",
    "2/5",
    "Flying",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "{2}: Put target card from a graveyard on the bottom of its owner's library."
  ]

def huatlisFinalStrike : CardDef :=
  fromOracle [
    "Huatli's Final Strike",
    "{2}{G}",
    "Instant",
    "Target creature you control gets +1/+0 until end of turn. It deals damage equal to its power to target creature an opponent controls."
  ]

def huatliPoetOfUnity : CardDef :=
  fromOracle [
    "Huatli, Poet of Unity",
    "{2}{G}",
    "Legendary Creature — Human Warrior Bard",
    "2/3",
    "When Huatli enters, search your library for a basic land card, reveal it, put it into your hand, then shuffle.",
    "{3}{R/W}{R/W}: Exile Huatli, then return her to the battlefield transformed under her owner's control. Activate only as a sorcery.",
    "//",
    "Roar of the Fifth People",
    "Enchantment — Saga",
    "Color indicator: White, Red, Green",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I — Create two 3/3 green Dinosaur creature tokens.",
    "II — This Saga gains \"Creatures you control have '{T}: Add {R}, {G}, or {W}.'\"",
    "III — Search your library for a Dinosaur card, reveal it, put it into your hand, then shuffle.",
    "IV — Dinosaurs you control gain double strike and trample until end of turn."
  ]

def huntersBlowgun : CardDef :=
  fromOracle [
    "Hunter's Blowgun",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equipped creature has deathtouch during your turn. Otherwise, it has reach.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def hurlIntoHistory : CardDef :=
  fromOracle [
    "Hurl into History",
    "{3}{U}{U}",
    "Instant",
    "Counter target artifact or creature spell. Discover X, where X is that spell's mana value. (Exile cards from the top of your library until you exile a nonland card with that mana value or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def idolOfTheDeepKing : CardDef :=
  fromOracle [
    "Idol of the Deep King",
    "{2}{R}",
    "Artifact",
    "Flash",
    "When this artifact enters, it deals 2 damage to any target.",
    "Craft with artifact {2}{R} ({2}{R}, Exile this artifact, Exile another artifact you control or an artifact card from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Sovereign's Macuahuitl",
    "Artifact — Equipment",
    "Color indicator: Red",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature gets +2/+0.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def inThePresenceOfAges : CardDef :=
  fromOracle [
    "In the Presence of Ages",
    "{2}{G}",
    "Instant",
    "Reveal the top four cards of your library. You may put a creature card and/or a land card from among them into your hand. Put the rest into your graveyard."
  ]

def intiSeneschalOfTheSun : CardDef :=
  fromOracle [
    "Inti, Seneschal of the Sun",
    "{1}{R}",
    "Legendary Creature — Human Knight",
    "2/2",
    "Whenever you attack, you may discard a card. When you do, put a +1/+1 counter on target attacking creature. It gains trample until end of turn.",
    "Whenever you discard one or more cards, exile the top card of your library. You may play that card until your next end step."
  ]

def intrepidPaleontologist : CardDef :=
  fromOracle [
    "Intrepid Paleontologist",
    "{1}{G}",
    "Creature — Human Druid",
    "2/2",
    "{T}: Add one mana of any color.",
    "{2}: Exile target card from a graveyard.",
    "You may cast Dinosaur creature spells from among cards you own exiled with this creature. If you cast a spell this way, that creature enters with a finality counter on it. (If a creature with a finality counter on it would die, exile it instead.)"
  ]

def invertedIceberg : CardDef :=
  fromOracle [
    "Inverted Iceberg",
    "{1}{U}",
    "Artifact",
    "When this artifact enters, mill a card, then draw a card. (To mill a card, put the top card of your library into your graveyard.)",
    "Craft with artifact {4}{U}{U} ({4}{U}{U}, Exile this artifact, Exile another artifact you control or an artifact card from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Iceberg Titan",
    "Artifact Creature — Golem",
    "6/6",
    "Color indicator: Blue",
    "Whenever this creature attacks, you may tap or untap target artifact or creature."
  ]

def ironpawAspirant : CardDef :=
  fromOracle [
    "Ironpaw Aspirant",
    "{1}{W}",
    "Creature — Cat Warrior",
    "1/2",
    "When this creature enters, put a +1/+1 counter on target creature."
  ]

def itzquinthFirstbornOfGishath : CardDef :=
  fromOracle [
    "Itzquinth, Firstborn of Gishath",
    "{R}{G}",
    "Legendary Creature — Dinosaur",
    "2/3",
    "Haste",
    "When Itzquinth enters, you may pay {2}. When you do, target Dinosaur you control deals damage equal to its power to another target creature."
  ]

def ixallisLorekeeper : CardDef :=
  fromOracle [
    "Ixalli's Lorekeeper",
    "{G}",
    "Creature — Human Druid",
    "1/1",
    "{T}: Add one mana of any color. Spend this mana only to cast a Dinosaur spell or activate an ability of a Dinosaur source."
  ]

def jadeSeedstones : CardDef :=
  fromOracle [
    "Jade Seedstones",
    "{3}{G}",
    "Artifact",
    "When this artifact enters, distribute three +1/+1 counters among one, two, or three target creatures you control.",
    "Craft with creature {5}{G}{G} ({5}{G}{G}, Exile this artifact, Exile a creature you control or a creature card from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Jadeheart Attendant",
    "Artifact Creature — Golem",
    "7/7",
    "Color indicator: Green",
    "When this creature enters, you gain life equal to the mana value of the exiled card used to craft it."
  ]

def jadelightSpelunker : CardDef :=
  fromOracle [
    "Jadelight Spelunker",
    "{X}{G}",
    "Creature — Merfolk Scout",
    "1/1",
    "When this creature enters, it explores X times. (To have it explore, reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on that creature, then put the card back or put it into your graveyard.)"
  ]

def joinTheDead : CardDef :=
  fromOracle [
    "Join the Dead",
    "{1}{B}{B}",
    "Instant",
    "Target creature gets -5/-5 until end of turn.",
    "Descend 4 — That creature gets -10/-10 until end of turn instead if there are four or more permanent cards in your graveyard."
  ]

def kaslemsStonetree : CardDef :=
  fromOracle [
    "Kaslem's Stonetree",
    "{2}{G}",
    "Artifact",
    "When this artifact enters, look at the top six cards of your library. You may put a land card from among them onto the battlefield tapped. Put the rest on the bottom in a random order.",
    "Craft with Cave {5}{G} ({5}{G}, Exile this artifact, Exile a Cave you control or a Cave card from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Kaslem's Strider",
    "Artifact Creature — Golem",
    "5/5",
    "Color indicator: Green"
  ]

def kellanDaringTraveler : CardDef :=
  fromOracle [
    "Kellan, Daring Traveler",
    "{1}{W}",
    "Legendary Creature — Human Faerie Scout",
    "2/3",
    "Whenever Kellan attacks, reveal the top card of your library. If it's a creature card with mana value 3 or less, put it into your hand. Otherwise, you may put it into your graveyard.",
    "//ADV//",
    "Journey On",
    "{G}",
    "Sorcery — Adventure",
    "Create X Map tokens, where X is one plus the number of opponents who control an artifact. (Then exile this card. You may cast the creature later from exile.)"
  ]

def kinjallisDawnrunner : CardDef :=
  fromOracle [
    "Kinjalli's Dawnrunner",
    "{2}{W}",
    "Creature — Human Scout",
    "1/1",
    "Double strike",
    "When this creature enters, it explores. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on this creature, then put the card back or put it into your graveyard.)"
  ]

def kitesailLarcenist : CardDef :=
  fromOracle [
    "Kitesail Larcenist",
    "{2}{U}",
    "Creature — Human Pirate",
    "2/3",
    "Flying, ward {1}",
    "When this creature enters, for each player, choose up to one other target artifact or creature that player controls. For as long as this creature remains on the battlefield, the chosen permanents become Treasure artifacts with \"{T}, Sacrifice this artifact: Add one mana of any color\" and lose all other abilities."
  ]

def kutzilsFlanker : CardDef :=
  fromOracle [
    "Kutzil's Flanker",
    "{2}{W}",
    "Creature — Cat Warrior",
    "3/1",
    "Flash",
    "When this creature enters, choose one —",
    "• Put a +1/+1 counter on this creature for each creature that left the battlefield under your control this turn.",
    "• You gain 2 life and scry 2.",
    "• Exile target player's graveyard."
  ]

def kutzilMalametExemplar : CardDef :=
  fromOracle [
    "Kutzil, Malamet Exemplar",
    "{1}{G}{W}",
    "Legendary Creature — Cat Warrior",
    "3/3",
    "Your opponents can't cast spells during your turn.",
    "Whenever one or more creatures you control each with power greater than its base power deals combat damage to a player, draw a card."
  ]

def lodestoneNeedle : CardDef :=
  fromOracle [
    "Lodestone Needle",
    "{1}{U}",
    "Artifact",
    "Flash",
    "When this artifact enters, tap up to one target artifact or creature and put two stun counters on it.",
    "Craft with artifact {2}{U} ({2}{U}, Exile this artifact, Exile another artifact you control or an artifact card from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Guidestone Compass",
    "Artifact",
    "Color indicator: Blue",
    "{1}, {T}: Target creature you control explores. Activate only as a sorcery. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on that creature, then put the card back or put it into your graveyard.)"
  ]

def magmaticGalleon : CardDef :=
  fromOracle [
    "Magmatic Galleon",
    "{3}{R}{R}",
    "Artifact — Vehicle",
    "5/5",
    "When this Vehicle enters, it deals 5 damage to target creature an opponent controls.",
    "Whenever one or more creatures your opponents control are dealt excess noncombat damage, create a Treasure token.",
    "Crew 2"
  ]

def malametBattleGlyph : CardDef :=
  fromOracle [
    "Malamet Battle Glyph",
    "{G}",
    "Sorcery",
    "Choose target creature you control and target creature you don't control. If the creature you control entered this turn, put a +1/+1 counter on it. Then those creatures fight each other."
  ]

def malametBrawler : CardDef :=
  fromOracle [
    "Malamet Brawler",
    "{1}{G}",
    "Creature — Cat Warrior",
    "2/2",
    "Whenever this creature attacks, target attacking creature gains trample until end of turn."
  ]

def malametScythe : CardDef :=
  fromOracle [
    "Malamet Scythe",
    "{2}{G}",
    "Artifact — Equipment",
    "Flash",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature gets +2/+2.",
    "Equip {4} ({4}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def malametVeteran : CardDef :=
  fromOracle [
    "Malamet Veteran",
    "{4}{G}",
    "Creature — Cat Warrior",
    "5/4",
    "Trample",
    "Descend 4 — Whenever this creature attacks, if there are four or more permanent cards in your graveyard, put a +1/+1 counter on target creature."
  ]

def malametWarScribe : CardDef :=
  fromOracle [
    "Malamet War Scribe",
    "{3}{W}{W}",
    "Creature — Cat Warrior",
    "4/3",
    "When this creature enters, creatures you control get +2/+1 until end of turn."
  ]

def malcolmAlluringScoundrel : CardDef :=
  fromOracle [
    "Malcolm, Alluring Scoundrel",
    "{1}{U}",
    "Legendary Creature — Siren Pirate",
    "2/1",
    "Flash",
    "Flying",
    "Whenever Malcolm deals combat damage to a player, put a chorus counter on it. Draw a card, then discard a card. If there are four or more chorus counters on Malcolm, you may cast the discarded card without paying its mana cost."
  ]

def maliciousEclipse : CardDef :=
  fromOracle [
    "Malicious Eclipse",
    "{1}{B}{B}",
    "Sorcery",
    "All creatures get -2/-2 until end of turn. If a creature an opponent controls would die this turn, exile it instead."
  ]

def maraudingBrinefang : CardDef :=
  fromOracle [
    "Marauding Brinefang",
    "{5}{U}{U}",
    "Creature — Dinosaur",
    "6/7",
    "Ward {3} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {3}.)",
    "Islandcycling {2} ({2}, Discard this card: Search your library for an Island card, reveal it, put it into your hand, then shuffle.)"
  ]

def marketGnome : CardDef :=
  fromOracle [
    "Market Gnome",
    "{W}",
    "Artifact Creature — Gnome",
    "0/3",
    "When this creature dies, you gain 1 life and draw a card.",
    "When this creature is exiled from the battlefield while you're activating a craft ability, you gain 1 life and draw a card."
  ]

def mastersGuideMural : CardDef :=
  fromOracle [
    "Master's Guide-Mural",
    "{3}{W}{U}",
    "Artifact",
    "When this artifact enters, create a 4/4 white and blue Golem artifact creature token.",
    "Craft with artifact {4}{W}{W}{U} ({4}{W}{W}{U}, Exile this artifact, Exile another artifact you control or an artifact card from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Master's Manufactory",
    "Artifact",
    "Color indicator: White, Blue",
    "{T}: Create a 4/4 white and blue Golem artifact creature token. Activate only if this artifact or another artifact entered the battlefield under your control this turn."
  ]

def matzalantliTheGreatDoor : CardDef :=
  fromOracle [
    "Matzalantli, the Great Door",
    "{3}",
    "Legendary Artifact",
    "{T}: Draw a card, then discard a card.",
    "{4}, {T}: Transform Matzalantli. Activate only if there are four or more permanent types among cards in your graveyard. (Artifact, battle, creature, enchantment, land, and planeswalker are permanent types.)",
    "//",
    "The Core",
    "Legendary Land",
    "(Transforms from Matzalantli.)",
    "Fathomless descent — {T}: Add X mana of any one color, where X is the number of permanent cards in your graveyard."
  ]

def mephiticDraught : CardDef :=
  fromOracle [
    "Mephitic Draught",
    "{1}{B}",
    "Artifact",
    "When this artifact enters or is put into a graveyard from the battlefield, you draw a card and you lose 1 life."
  ]

def merfolkCaveDiver : CardDef :=
  fromOracle [
    "Merfolk Cave-Diver",
    "{2}{U}",
    "Creature — Merfolk Scout",
    "2/4",
    "Whenever a creature you control explores, this creature gets +1/+0 until end of turn and can't be blocked this turn."
  ]

def mightOfTheAncestors : CardDef :=
  fromOracle [
    "Might of the Ancestors",
    "{2}{W}",
    "Enchantment",
    "At the beginning of combat on your turn, target creature you control gets +2/+0 and gains vigilance until end of turn."
  ]

def minersGuidewing : CardDef :=
  fromOracle [
    "Miner's Guidewing",
    "{W}",
    "Creature — Bird",
    "1/1",
    "Flying, vigilance",
    "When this creature dies, target creature you control explores. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on that creature, then put the card back or put it into your graveyard.)"
  ]

def mineshaftSpider : CardDef :=
  fromOracle [
    "Mineshaft Spider",
    "{3}{G}",
    "Creature — Spider",
    "3/4",
    "Reach",
    "When this creature enters, you may mill two cards. (You may put the top two cards of your library into your graveyard.)"
  ]

def moltenCollapse : CardDef :=
  fromOracle [
    "Molten Collapse",
    "{B}{R}",
    "Sorcery",
    "Choose one. If you descended this turn, you may choose both instead. (You descended if a permanent card was put into your graveyard from anywhere.)",
    "• Destroy target creature or planeswalker.",
    "• Destroy target noncreature, nonland permanent with mana value 1 or less."
  ]

def nicanzilCurrentConductor : CardDef :=
  fromOracle [
    "Nicanzil, Current Conductor",
    "{G}{U}",
    "Legendary Creature — Merfolk Scout",
    "2/3",
    "Whenever a creature you control explores a land card, you may put a land card from your hand onto the battlefield tapped.",
    "Whenever a creature you control explores a nonland card, put a +1/+1 counter on Nicanzil."
  ]

def nurturingBristleback : CardDef :=
  fromOracle [
    "Nurturing Bristleback",
    "{5}{G}{G}",
    "Creature — Dinosaur",
    "5/5",
    "When this creature enters, create a 3/3 green Dinosaur creature token.",
    "Forestcycling {2} ({2}, Discard this card: Search your library for a Forest card, reveal it, put it into your hand, then shuffle.)"
  ]

def oakenSiren : CardDef :=
  fromOracle [
    "Oaken Siren",
    "{1}{U}",
    "Artifact Creature — Siren Pirate",
    "1/2",
    "Flying, vigilance",
    "{T}: Add {U}. Spend this mana only to cast an artifact spell or activate an ability of an artifact source."
  ]

def ojerAxonilDeepestMight : CardDef :=
  fromOracle [
    "Ojer Axonil, Deepest Might",
    "{2}{R}{R}",
    "Legendary Creature — God",
    "4/4",
    "Trample",
    "If a red source you control would deal an amount of noncombat damage less than Ojer Axonil's power to an opponent, that source deals damage equal to Ojer Axonil's power instead.",
    "When Ojer Axonil dies, return it to the battlefield tapped and transformed under its owner's control.",
    "//",
    "Temple of Power",
    "Land",
    "(Transforms from Ojer Axonil, Deepest Might.)",
    "{T}: Add {R}.",
    "{2}{R}, {T}: Transform this land. Activate only if red sources you controlled dealt 4 or more noncombat damage this turn and only as a sorcery."
  ]

def ojerKaslemDeepestGrowth : CardDef :=
  fromOracle [
    "Ojer Kaslem, Deepest Growth",
    "{3}{G}{G}",
    "Legendary Creature — God",
    "6/5",
    "Trample",
    "Whenever Ojer Kaslem deals combat damage to a player, reveal that many cards from the top of your library. You may put a creature card and/or a land card from among them onto the battlefield. Put the rest on the bottom in a random order.",
    "When Ojer Kaslem dies, return it to the battlefield tapped and transformed under its owner's control.",
    "//",
    "Temple of Cultivation",
    "Land",
    "(Transforms from Ojer Kaslem, Deepest Growth.)",
    "{T}: Add {G}.",
    "{2}{G}, {T}: Transform this land. Activate only if you control ten or more permanents and only as a sorcery."
  ]

def ojerPakpatiqDeepestEpoch : CardDef :=
  fromOracle [
    "Ojer Pakpatiq, Deepest Epoch",
    "{2}{U}{U}",
    "Legendary Creature — God",
    "4/3",
    "Flying",
    "Whenever you cast an instant spell from your hand, it gains rebound. (Exile it as it resolves. At the beginning of your next upkeep, you may cast it from exile without paying its mana cost.)",
    "When Ojer Pakpatiq dies, return it to the battlefield tapped and transformed under its owner's control with three time counters on it.",
    "//",
    "Temple of Cyclical Time",
    "Land",
    "(Transforms from Ojer Pakpatiq, Deepest Epoch.)",
    "{T}: Add {U}. Remove a time counter from this land.",
    "{2}{U}, {T}: Transform this land. Activate only if it has no time counters on it and only as a sorcery."
  ]

def ojerTaqDeepestFoundation : CardDef :=
  fromOracle [
    "Ojer Taq, Deepest Foundation",
    "{4}{W}{W}",
    "Legendary Creature — God",
    "6/6",
    "Vigilance",
    "If one or more creature tokens would be created under your control, three times that many of those tokens are created instead.",
    "When Ojer Taq dies, return it to the battlefield tapped and transformed under its owner's control.",
    "//",
    "Temple of Civilization",
    "Land",
    "(Transforms from Ojer Taq, Deepest Foundation.)",
    "{T}: Add {W}.",
    "{2}{W}, {T}: Transform this land. Activate only if you attacked with three or more creatures this turn and only as a sorcery."
  ]

def oltecArchaeologists : CardDef :=
  fromOracle [
    "Oltec Archaeologists",
    "{4}{W}",
    "Creature — Human Artificer Scout",
    "4/4",
    "When this creature enters, choose one —",
    "• Return target artifact card from your graveyard to your hand.",
    "• Scry 3. (Look at the top three cards of your library, then put any number of them on the bottom and the rest on top in any order.)"
  ]

def oltecCloudGuard : CardDef :=
  fromOracle [
    "Oltec Cloud Guard",
    "{3}{W}",
    "Creature — Human Soldier",
    "3/2",
    "Flying",
    "When this creature enters, create a 1/1 colorless Gnome artifact creature token."
  ]

def orazcaPuzzleDoor : CardDef :=
  fromOracle [
    "Orazca Puzzle-Door",
    "{U}",
    "Artifact",
    "{1}, {T}, Sacrifice this artifact: Look at the top two cards of your library. Put one of those cards into your hand and the other into your graveyard."
  ]

def oteclanLandmark : CardDef :=
  fromOracle [
    "Oteclan Landmark",
    "{W}",
    "Artifact",
    "When this artifact enters, scry 2.",
    "Craft with artifact {2}{W} ({2}{W}, Exile this artifact, Exile another artifact you control or an artifact card from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Oteclan Levitator",
    "Artifact Creature — Golem",
    "1/4",
    "Color indicator: White",
    "Flying",
    "Whenever this creature attacks, target attacking creature without flying gains flying until end of turn."
  ]

def outOfAir : CardDef :=
  fromOracle [
    "Out of Air",
    "{2}{U}{U}",
    "Instant",
    "This spell costs {2} less to cast if it targets a creature spell.",
    "Counter target spell."
  ]

def overTheEdge : CardDef :=
  fromOracle [
    "Over the Edge",
    "{1}{G}",
    "Sorcery",
    "Choose one —",
    "• Destroy target artifact or enchantment.",
    "• Target creature you control explores, then it explores again. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on that creature, then put the card back or put it into your graveyard. Then repeat this process.)"
  ]

def palanisHatcher : CardDef :=
  fromOracle [
    "Palani's Hatcher",
    "{3}{R}{G}",
    "Creature — Dinosaur",
    "5/3",
    "Other Dinosaurs you control have haste.",
    "When this creature enters, create two 0/1 green Dinosaur Egg creature tokens.",
    "At the beginning of combat on your turn, if you control one or more Eggs, sacrifice an Egg, then create a 3/3 green Dinosaur creature token."
  ]

def panickedAltisaur : CardDef :=
  fromOracle [
    "Panicked Altisaur",
    "{4}{R}",
    "Creature — Dinosaur",
    "4/5",
    "Reach",
    "{T}: This creature deals 2 damage to each opponent."
  ]

def pathfindingAxejaw : CardDef :=
  fromOracle [
    "Pathfinding Axejaw",
    "{3}{G}",
    "Creature — Dinosaur",
    "4/3",
    "When this creature enters, it explores. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on this creature, then put the card back or put it into your graveyard.)"
  ]

def petrify : CardDef :=
  fromOracle [
    "Petrify",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant artifact or creature",
    "Enchanted permanent can't attack or block, and its activated abilities can't be activated."
  ]

def pirateHat : CardDef :=
  fromOracle [
    "Pirate Hat",
    "{1}{U}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1 and has \"Whenever this creature attacks, draw a card, then discard a card.\"",
    "Equip Pirate {1}",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def pitOfOfferings : CardDef :=
  fromOracle [
    "Pit of Offerings",
    "Land — Cave",
    "This land enters tapped.",
    "When this land enters, exile up to three target cards from graveyards.",
    "{T}: Add {C}.",
    "{T}: Add one mana of any of the exiled cards' colors."
  ]

def plunderingPirate : CardDef :=
  fromOracle [
    "Plundering Pirate",
    "{2}{R}",
    "Creature — Orc Pirate",
    "3/2",
    "When this creature enters, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def poeticIngenuity : CardDef :=
  fromOracle [
    "Poetic Ingenuity",
    "{2}{R}",
    "Enchantment",
    "Whenever one or more Dinosaurs you control attack, create that many Treasure tokens.",
    "Whenever you cast an artifact spell, create a 3/1 red Dinosaur creature token. This ability triggers only once each turn."
  ]

def preacherOfTheSchism : CardDef :=
  fromOracle [
    "Preacher of the Schism",
    "{2}{B}",
    "Creature — Vampire Cleric",
    "2/4",
    "Deathtouch",
    "Whenever this creature attacks the player with the most life or tied for most life, create a 1/1 white Vampire creature token with lifelink.",
    "Whenever this creature attacks while you have the most life or are tied for most life, you draw a card and you lose 1 life."
  ]

def primordialGnawer : CardDef :=
  fromOracle [
    "Primordial Gnawer",
    "{4}{B}",
    "Creature — Insect Horror",
    "5/2",
    "When this creature dies, discover 3. (Exile cards from the top of your library until you exile a nonland card with mana value 3 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def promisingVein : CardDef :=
  fromOracle [
    "Promising Vein",
    "Land — Cave",
    "{T}: Add {C}.",
    "{1}, {T}, Sacrifice this land: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def queensBayPaladin : CardDef :=
  fromOracle [
    "Queen's Bay Paladin",
    "{3}{B}{B}",
    "Creature — Vampire Knight",
    "5/4",
    "Whenever this creature enters or attacks, return up to one target Vampire card from your graveyard to the battlefield with a finality counter on it. You lose life equal to its mana value. (If a creature with a finality counter on it would die, exile it instead.)"
  ]

def quicksandWhirlpool : CardDef :=
  fromOracle [
    "Quicksand Whirlpool",
    "{5}{W}",
    "Instant",
    "This spell costs {3} less to cast if it targets a tapped creature.",
    "Exile target creature."
  ]

def quintoriusKand : CardDef :=
  fromOracle [
    "Quintorius Kand",
    "{3}{R}{W}",
    "Legendary Planeswalker — Quintorius",
    "Loyalty: 4",
    "Whenever you cast a spell from exile, Quintorius Kand deals 2 damage to each opponent and you gain 2 life.",
    "+1: Create a 3/2 red and white Spirit creature token.",
    "−3: Discover 4.",
    "−6: Exile any number of target cards from your graveyard. Add {R} for each card exiled this way. You may play those cards this turn."
  ]

def rampagingCeratops : CardDef :=
  fromOracle [
    "Rampaging Ceratops",
    "{4}{R}",
    "Creature — Dinosaur",
    "5/4",
    "This creature can't be blocked except by three or more creatures."
  ]

def rampagingSpiketail : CardDef :=
  fromOracle [
    "Rampaging Spiketail",
    "{4}{B}{B}",
    "Creature — Dinosaur",
    "5/6",
    "When this creature enters, target creature you control gets +2/+0 and gains indestructible until end of turn.",
    "Swampcycling {2} ({2}, Discard this card: Search your library for a Swamp card, reveal it, put it into your hand, then shuffle.)"
  ]

def rayOfRuin : CardDef :=
  fromOracle [
    "Ray of Ruin",
    "{4}{B}",
    "Sorcery",
    "Exile target creature, Vehicle, or nonbasic land. Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def relicsRoar : CardDef :=
  fromOracle [
    "Relic's Roar",
    "{U}",
    "Instant",
    "Until end of turn, target artifact or creature becomes a Dinosaur artifact creature with base power and toughness 4/3 in addition to its other types."
  ]

def resplendentAngel : CardDef :=
  fromOracle [
    "Resplendent Angel",
    "{1}{W}{W}",
    "Creature — Angel",
    "3/3",
    "Flying",
    "At the beginning of each end step, if you gained 5 or more life this turn, create a 4/4 white Angel creature token with flying and vigilance.",
    "{3}{W}{W}{W}: Until end of turn, this creature gets +2/+2 and gains lifelink."
  ]

def restlessPrairie : CardDef :=
  fromOracle [
    "Restless Prairie",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G} or {W}.",
    "{2}{G}{W}: This land becomes a 3/3 green and white Llama creature until end of turn. It's still a land.",
    "Whenever this land attacks, other creatures you control get +1/+1 until end of turn."
  ]

def restlessReef : CardDef :=
  fromOracle [
    "Restless Reef",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U} or {B}.",
    "{2}{U}{B}: Until end of turn, this land becomes a 4/4 blue and black Shark creature with deathtouch. It's still a land.",
    "Whenever this land attacks, target player mills four cards."
  ]

def restlessRidgeline : CardDef :=
  fromOracle [
    "Restless Ridgeline",
    "Land",
    "This land enters tapped.",
    "{T}: Add {R} or {G}.",
    "{2}{R}{G}: This land becomes a 3/4 red and green Dinosaur creature until end of turn. It's still a land.",
    "Whenever this land attacks, another target attacking creature gets +2/+0 until end of turn. Untap that creature."
  ]

def restlessVents : CardDef :=
  fromOracle [
    "Restless Vents",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B} or {R}.",
    "{1}{B}{R}: Until end of turn, this land becomes a 2/3 black and red Insect creature with menace. It's still a land.",
    "Whenever this land attacks, you may discard a card. If you do, draw a card."
  ]

def riverHeraldGuide : CardDef :=
  fromOracle [
    "River Herald Guide",
    "{2}{G}",
    "Creature — Merfolk Scout",
    "3/1",
    "Vigilance",
    "When this creature enters, it explores. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on this creature, then put the card back or put it into your graveyard.)"
  ]

def riverHeraldScout : CardDef :=
  fromOracle [
    "River Herald Scout",
    "{1}{U}",
    "Creature — Merfolk Scout",
    "1/2",
    "When this creature enters, it explores. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on this creature, then put the card back or put it into your graveyard.)"
  ]

def ruinLurkerBat : CardDef :=
  fromOracle [
    "Ruin-Lurker Bat",
    "{W}",
    "Creature — Bat",
    "1/1",
    "Flying, lifelink",
    "At the beginning of your end step, if you descended this turn, scry 1. (You descended if a permanent card was put into your graveyard from anywhere.)"
  ]

def rumblingRockslide : CardDef :=
  fromOracle [
    "Rumbling Rockslide",
    "{3}{R}",
    "Sorcery",
    "Rumbling Rockslide deals damage to target creature equal to the number of lands you control."
  ]

def runawayBoulder : CardDef :=
  fromOracle [
    "Runaway Boulder",
    "{6}",
    "Artifact",
    "Flash",
    "When this artifact enters, it deals 6 damage to target creature an opponent controls.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def sageOfDays : CardDef :=
  fromOracle [
    "Sage of Days",
    "{2}{U}",
    "Creature — Human Wizard",
    "3/2",
    "When this creature enters, look at the top three cards of your library. You may put one of those cards back on top of your library. Put the rest into your graveyard."
  ]

def saheelisLattice : CardDef :=
  fromOracle [
    "Saheeli's Lattice",
    "{1}{R}",
    "Artifact",
    "When this artifact enters, you may discard a card. If you do, draw two cards.",
    "Craft with one or more Dinosaurs {4}{R} ({4}{R}, Exile this artifact, Exile one or more Dinosaurs you control and/or Dinosaur cards from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Mastercraft Raptor",
    "Artifact Creature — Dinosaur",
    "*/4",
    "Color indicator: Red",
    "Mastercraft Raptor's power is equal to the total power of the exiled cards used to craft it."
  ]

def saheeliTheSunsBrilliance : CardDef :=
  fromOracle [
    "Saheeli, the Sun's Brilliance",
    "{U}{R}",
    "Legendary Creature — Human Artificer",
    "2/2",
    "{U}{R}, {T}: Create a token that's a copy of another target creature or artifact you control, except it's an artifact in addition to its other types. It gains haste. Sacrifice it at the beginning of the next end step."
  ]

def sanguineEvangelist : CardDef :=
  fromOracle [
    "Sanguine Evangelist",
    "{2}{W}",
    "Creature — Vampire Cleric",
    "2/1",
    "Battle cry (Whenever this creature attacks, each other attacking creature gets +1/+0 until end of turn.)",
    "When this creature enters or dies, create a 1/1 black Bat creature token with flying."
  ]

def scamperingSurveyor : CardDef :=
  fromOracle [
    "Scampering Surveyor",
    "{4}",
    "Artifact Creature — Gnome",
    "3/2",
    "When this creature enters, search your library for a basic land card or Cave card, put it onto the battlefield tapped, then shuffle."
  ]

def screamingPhantom : CardDef :=
  fromOracle [
    "Screaming Phantom",
    "{2}{B}",
    "Creature — Spirit",
    "2/2",
    "Flying",
    "Whenever this creature attacks, mill a card. (Put the top card of your library into your graveyard.)"
  ]

def scytheclawRaptor : CardDef :=
  fromOracle [
    "Scytheclaw Raptor",
    "{2}{R}",
    "Creature — Dinosaur",
    "4/3",
    "Whenever a player casts a spell, if it's not their turn, this creature deals 4 damage to them."
  ]

def seekerOfSunlight : CardDef :=
  fromOracle [
    "Seeker of Sunlight",
    "{G}",
    "Creature — Merfolk Scout",
    "1/1",
    "{2}{G}: This creature explores. Activate only as a sorcery. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on this creature, then put the card back or put it into your graveyard.)"
  ]

def seismicMonstrosaur : CardDef :=
  fromOracle [
    "Seismic Monstrosaur",
    "{4}{R}{R}",
    "Creature — Dinosaur",
    "6/5",
    "Trample",
    "{2}{R}, Sacrifice a land: Draw a card.",
    "Mountaincycling {2} ({2}, Discard this card: Search your library for a Mountain card, reveal it, put it into your hand, then shuffle.)"
  ]

def sentinelOfTheNamelessCity : CardDef :=
  fromOracle [
    "Sentinel of the Nameless City",
    "{2}{G}",
    "Creature — Merfolk Warrior Scout",
    "3/4",
    "Vigilance",
    "Whenever this creature enters or attacks, create a Map token. (It's an artifact with \"{1}, {T}, Sacrifice this token: Target creature you control explores. Activate only as a sorcery.\")"
  ]

def shipwreckSentry : CardDef :=
  fromOracle [
    "Shipwreck Sentry",
    "{1}{U}",
    "Creature — Human Pirate",
    "3/3",
    "Defender",
    "As long as an artifact entered the battlefield under your control this turn, this creature can attack as though it didn't have defender."
  ]

def sinuousBenthisaur : CardDef :=
  fromOracle [
    "Sinuous Benthisaur",
    "{5}{U}",
    "Creature — Dinosaur",
    "4/4",
    "When this creature enters, look at the top X cards of your library, where X is the number of Caves you control plus the number of Cave cards in your graveyard. Put two of those cards into your hand and the rest on the bottom of your library in a random order."
  ]

def skullcapSnail : CardDef :=
  fromOracle [
    "Skullcap Snail",
    "{1}{B}",
    "Creature — Fungus Snail",
    "1/1",
    "When this creature enters, target opponent exiles a card from their hand."
  ]

def soaringSandwing : CardDef :=
  fromOracle [
    "Soaring Sandwing",
    "{4}{W}{W}",
    "Creature — Dinosaur",
    "3/5",
    "Flying",
    "When this creature enters, you gain 3 life.",
    "Plainscycling {2} ({2}, Discard this card: Search your library for a Plains card, reveal it, put it into your hand, then shuffle.)"
  ]

def songOfStupefaction : CardDef :=
  fromOracle [
    "Song of Stupefaction",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature or Vehicle",
    "When this Aura enters, you may mill two cards. (You may put the top two cards of your library into your graveyard.)",
    "Fathomless descent — Enchanted permanent gets -X/-0, where X is the number of permanent cards in your graveyard."
  ]

def soulcoilViper : CardDef :=
  fromOracle [
    "Soulcoil Viper",
    "{2}{B}",
    "Creature — Snake",
    "2/3",
    "{B}, {T}, Sacrifice this creature: Return target creature card from your graveyard to the battlefield with a finality counter on it. Activate only as a sorcery. (If a creature with a finality counter on it would die, exile it instead.)"
  ]

def soulsOfTheLost : CardDef :=
  fromOracle [
    "Souls of the Lost",
    "{1}{B}",
    "Creature — Spirit",
    "*/*+1",
    "As an additional cost to cast this spell, discard a card or sacrifice a permanent.",
    "Fathomless descent — Souls of the Lost's power is equal to the number of permanent cards in your graveyard and its toughness is equal to that number plus 1."
  ]

def sovereignOkinecAhau : CardDef :=
  fromOracle [
    "Sovereign Okinec Ahau",
    "{2}{G}{W}",
    "Legendary Creature — Cat Noble",
    "3/4",
    "Ward {2}",
    "Whenever Sovereign Okinec Ahau attacks, for each creature you control with power greater than that creature's base power, put a number of +1/+1 counters on that creature equal to the difference."
  ]

def spelunking : CardDef :=
  fromOracle [
    "Spelunking",
    "{2}{G}",
    "Enchantment",
    "When this enchantment enters, draw a card, then you may put a land card from your hand onto the battlefield. If you put a Cave onto the battlefield this way, you gain 4 life.",
    "Lands you control enter untapped."
  ]

def springLoadedSawblades : CardDef :=
  fromOracle [
    "Spring-Loaded Sawblades",
    "{1}{W}",
    "Artifact",
    "Flash",
    "When this artifact enters, it deals 5 damage to target tapped creature an opponent controls.",
    "Craft with artifact {3}{W} ({3}{W}, Exile this artifact, Exile another artifact you control or an artifact card from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Bladewheel Chariot",
    "Artifact — Vehicle",
    "5/5",
    "Color indicator: White",
    "Tap two other untapped artifacts you control: This Vehicle becomes an artifact creature until end of turn.",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def spyglassSiren : CardDef :=
  fromOracle [
    "Spyglass Siren",
    "{U}",
    "Creature — Siren Pirate",
    "1/1",
    "Flying",
    "When this creature enters, create a Map token. (It's an artifact with \"{1}, {T}, Sacrifice this token: Target creature you control explores. Activate only as a sorcery.\")"
  ]

def squirmingEmergence : CardDef :=
  fromOracle [
    "Squirming Emergence",
    "{1}{B}{G}",
    "Sorcery",
    "Fathomless descent — Return to the battlefield target nonland permanent card in your graveyard with mana value less than or equal to the number of permanent cards in your graveyard."
  ]

def staggeringSize : CardDef :=
  fromOracle [
    "Staggering Size",
    "{1}{G}",
    "Instant",
    "Target creature gets +3/+3 and gains trample until end of turn."
  ]

def stalactiteStalker : CardDef :=
  fromOracle [
    "Stalactite Stalker",
    "{B}",
    "Creature — Goblin Rogue",
    "1/1",
    "Menace",
    "At the beginning of your end step, if you descended this turn, put a +1/+1 counter on this creature. (You descended if a permanent card was put into your graveyard from anywhere.)",
    "{2}{B}, Sacrifice this creature: Target creature gets -X/-X until end of turn, where X is this creature's power."
  ]

def starvingRevenant : CardDef :=
  fromOracle [
    "Starving Revenant",
    "{2}{B}{B}",
    "Creature — Spirit Horror",
    "4/4",
    "When this creature enters, surveil 2. Then for each card you put on top of your library, you draw a card and you lose 3 life.",
    "Descend 8 — Whenever you draw a card, if there are eight or more permanent cards in your graveyard, target opponent loses 1 life and you gain 1 life."
  ]

def staunchCrewmate : CardDef :=
  fromOracle [
    "Staunch Crewmate",
    "{1}{U}",
    "Creature — Human Pirate",
    "2/1",
    "When this creature enters, look at the top four cards of your library. You may reveal an artifact or Pirate card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def stingingCaveCrawler : CardDef :=
  fromOracle [
    "Stinging Cave Crawler",
    "{2}{B}",
    "Creature — Insect Horror",
    "1/3",
    "Deathtouch",
    "Descend 4 — Whenever this creature attacks, if there are four or more permanent cards in your graveyard, you draw a card and you lose 1 life."
  ]

def subterraneanSchooner : CardDef :=
  fromOracle [
    "Subterranean Schooner",
    "{1}{U}",
    "Artifact — Vehicle",
    "3/4",
    "Whenever this Vehicle attacks, target creature that crewed it this turn explores. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on that creature, then put the card back or put it into your graveyard.)",
    "Crew 1"
  ]

def sunbirdStandard : CardDef :=
  fromOracle [
    "Sunbird Standard",
    "{3}",
    "Artifact",
    "{T}: Add one mana of any color.",
    "Craft with one or more {5} ({5}, Exile this artifact, Exile one or more other permanents you control and/or cards from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Sunbird Effigy",
    "Artifact Creature — Bird Construct",
    "*/*",
    "Flying, vigilance, haste",
    "Sunbird Effigy's power and toughness are each equal to the number of colors among the exiled cards used to craft it.",
    "{T}: For each color among the exiled cards used to craft this creature, add one mana of that color."
  ]

def sunfireTorch : CardDef :=
  fromOracle [
    "Sunfire Torch",
    "{R}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+0 and has \"Whenever this creature attacks, you may sacrifice Sunfire Torch. When you do, this creature deals 2 damage to any target.\"",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def sunshotMilitia : CardDef :=
  fromOracle [
    "Sunshot Militia",
    "{1}{R}",
    "Creature — Human Soldier",
    "1/3",
    "Tap two untapped artifacts and/or creatures you control: This creature deals 1 damage to each opponent. Activate only as a sorcery."
  ]

def swashbucklersWhip : CardDef :=
  fromOracle [
    "Swashbuckler's Whip",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature has reach, \"{2}, {T}: Tap target artifact or creature,\" and \"{8}, {T}: Discover 10.\" (Exile cards from the top of your library until you exile a nonland card with mana value 10 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)",
    "Equip {1}"
  ]

def synapseNecromage : CardDef :=
  fromOracle [
    "Synapse Necromage",
    "{2}{B}",
    "Creature — Fungus Wizard",
    "3/1",
    "When this creature dies, create two 1/1 black Fungus creature tokens with \"This token can't block.\""
  ]

def tarriansJournal : CardDef :=
  fromOracle [
    "Tarrian's Journal",
    "{1}{B}",
    "Legendary Artifact — Book",
    "{T}, Sacrifice another artifact or creature: Draw a card. Activate only as a sorcery.",
    "{2}, {T}, Discard your hand: Transform Tarrian's Journal.",
    "//",
    "The Tomb of Aclazotz",
    "Legendary Land — Cave",
    "(Transforms from Tarrian's Journal.)",
    "{T}: Add {B}.",
    "{T}: You may cast a creature spell from your graveyard this turn. If you do, it enters with a finality counter on it and is a Vampire in addition to its other types. (If a creature with a finality counter on it would die, exile it instead.)"
  ]

def tarriansSoulcleaver : CardDef :=
  fromOracle [
    "Tarrian's Soulcleaver",
    "{1}",
    "Legendary Artifact — Equipment",
    "Equipped creature has vigilance.",
    "Whenever another artifact or creature is put into a graveyard from the battlefield, put a +1/+1 counter on equipped creature.",
    "Equip {2}"
  ]

def tectonicHazard : CardDef :=
  fromOracle [
    "Tectonic Hazard",
    "{R}",
    "Sorcery",
    "Tectonic Hazard deals 1 damage to each opponent and each creature they control."
  ]

def tendrilOfTheMycotyrant : CardDef :=
  fromOracle [
    "Tendril of the Mycotyrant",
    "{1}{G}",
    "Creature — Fungus Wizard",
    "2/2",
    "{5}{G}{G}: Put seven +1/+1 counters on target noncreature land you control. It becomes a 0/0 Fungus creature with haste. It's still a land."
  ]

def terrorTide : CardDef :=
  fromOracle [
    "Terror Tide",
    "{2}{B}{B}",
    "Sorcery",
    "Fathomless descent — All creatures get -X/-X until end of turn, where X is the number of permanent cards in your graveyard."
  ]

def theAncientOne : CardDef :=
  fromOracle [
    "The Ancient One",
    "{U}{B}",
    "Legendary Creature — Spirit God",
    "8/8",
    "Descend 8 — The Ancient One can't attack or block unless there are eight or more permanent cards in your graveyard.",
    "{2}{U}{B}: Draw a card, then discard a card. When you discard a card this way, target player mills cards equal to its mana value."
  ]

def theBelligerent : CardDef :=
  fromOracle [
    "The Belligerent",
    "{2}{U}{R}",
    "Legendary Artifact — Vehicle",
    "5/5",
    "Whenever The Belligerent attacks, create a Treasure token. Until end of turn, you may look at the top card of your library any time, and you may play lands and cast spells from the top of your library.",
    "Crew 3"
  ]

def theEnigmaJewel : CardDef :=
  fromOracle [
    "The Enigma Jewel",
    "{U}",
    "Legendary Artifact",
    "The Enigma Jewel enters tapped.",
    "{T}: Add {C}{C}. Spend this mana only to activate abilities.",
    "Craft with four or more nonlands with activated abilities {8}{U} ({8}{U}, Exile this artifact, Exile the four or more from among other permanents you control and/or cards in your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Locus of Enlightenment",
    "Legendary Artifact",
    "Color indicator: Blue",
    "Locus of Enlightenment has each activated ability of the exiled cards used to craft it. You may activate each of those abilities only once each turn.",
    "Whenever you activate an ability that isn't a mana ability, copy it. You may choose new targets for the copy."
  ]

def theEverflowingWell : CardDef :=
  fromOracle [
    "The Everflowing Well",
    "{2}{U}",
    "Legendary Artifact",
    "When The Everflowing Well enters, mill two cards, then draw two cards.",
    "Descend 8 — At the beginning of your upkeep, if there are eight or more permanent cards in your graveyard, transform The Everflowing Well.",
    "//",
    "The Myriad Pools",
    "Legendary Artifact Land",
    "(Transforms from The Everflowing Well.)",
    "{T}: Add {U}.",
    "Whenever you cast a permanent spell using mana produced by The Myriad Pools, up to one other target permanent you control becomes a copy of that spell until end of turn."
  ]

def theMillenniumCalendar : CardDef :=
  fromOracle [
    "The Millennium Calendar",
    "{1}",
    "Legendary Artifact",
    "Whenever you untap one or more permanents during your untap step, put that many time counters on The Millennium Calendar.",
    "{2}, {T}: Double the number of time counters on The Millennium Calendar.",
    "When there are 1,000 or more time counters on The Millennium Calendar, sacrifice it and each opponent loses 1,000 life."
  ]

def theMycotyrant : CardDef :=
  fromOracle [
    "The Mycotyrant",
    "{1}{B}{G}",
    "Legendary Creature — Elder Fungus",
    "*/*",
    "Trample",
    "The Mycotyrant's power and toughness are each equal to the number of creatures you control that are Fungi and/or Saprolings.",
    "At the beginning of your end step, create X 1/1 black Fungus creature tokens with \"This token can't block,\" where X is the number of times you descended this turn. (You descend each time a permanent card is put into your graveyard from anywhere.)"
  ]

def theSkullsporeNexus : CardDef :=
  fromOracle [
    "The Skullspore Nexus",
    "{6}{G}{G}",
    "Legendary Artifact",
    "This spell costs {X} less to cast, where X is the greatest power among creatures you control.",
    "Whenever one or more nontoken creatures you control die, create a green Fungus Dinosaur creature token with base power and toughness each equal to the total power of those creatures.",
    "{2}, {T}: Double target creature's power until end of turn."
  ]

def thousandMoonsCrackshot : CardDef :=
  fromOracle [
    "Thousand Moons Crackshot",
    "{1}{W}",
    "Creature — Human Soldier",
    "2/2",
    "Whenever this creature attacks, you may pay {2}{W}. When you do, tap target creature."
  ]

def thousandMoonsInfantry : CardDef :=
  fromOracle [
    "Thousand Moons Infantry",
    "{2}{W}",
    "Creature — Human Soldier",
    "2/4",
    "Untap this creature during each other player's untap step."
  ]

def thousandMoonsSmithy : CardDef :=
  fromOracle [
    "Thousand Moons Smithy",
    "{2}{W}{W}",
    "Legendary Artifact",
    "When Thousand Moons Smithy enters, create a white Gnome Soldier artifact creature token with \"This token's power and toughness are each equal to the number of artifacts and/or creatures you control.\"",
    "At the beginning of your first main phase, you may tap five untapped artifacts and/or creatures you control. If you do, transform Thousand Moons Smithy.",
    "//",
    "Barracks of the Thousand",
    "Legendary Artifact Land",
    "(Transforms from Thousand Moons Smithy.)",
    "{T}: Add {W}.",
    "Whenever you cast an artifact or creature spell using mana produced by Barracks of the Thousand, create a white Gnome Soldier artifact creature token with \"This token's power and toughness are each equal to the number of artifacts and/or creatures you control.\""
  ]

def throneOfTheGrimCaptain : CardDef :=
  fromOracle [
    "Throne of the Grim Captain",
    "{2}",
    "Legendary Artifact",
    "{T}: Mill two cards.",
    "Craft with a Dinosaur, a Merfolk, a Pirate, and a Vampire {4} ({4}, Exile this artifact, Exile the four from among permanents you control and/or cards in your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "The Grim Captain",
    "Legendary Creature — Skeleton Spirit Pirate",
    "7/7",
    "Color indicator: Black",
    "Menace, trample, lifelink, hexproof",
    "Whenever The Grim Captain attacks, each opponent sacrifices a nonland permanent of their choice. Then you may put an exiled creature card used to craft The Grim Captain onto the battlefield under your control tapped and attacking."
  ]

def tinkersTote : CardDef :=
  fromOracle [
    "Tinker's Tote",
    "{2}{W}",
    "Artifact",
    "When this artifact enters, create two 1/1 colorless Gnome artifact creature tokens.",
    "{W}, Sacrifice this artifact: You gain 3 life."
  ]

def tishanasTidebinder : CardDef :=
  fromOracle [
    "Tishana's Tidebinder",
    "{2}{U}",
    "Creature — Merfolk Wizard",
    "3/2",
    "Flash",
    "When this creature enters, counter up to one target activated or triggered ability. If an ability of an artifact, creature, or planeswalker is countered this way, that permanent loses all abilities for as long as this creature remains on the battlefield. (Mana abilities can't be targeted.)"
  ]

def tithingBlade : CardDef :=
  fromOracle [
    "Tithing Blade",
    "{1}{B}",
    "Artifact",
    "When this artifact enters, each opponent sacrifices a creature of their choice.",
    "Craft with creature {4}{B} ({4}{B}, Exile this artifact, Exile a creature you control or a creature card from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Consuming Sepulcher",
    "Artifact",
    "Color indicator: Black",
    "At the beginning of your upkeep, each opponent loses 1 life and you gain 1 life."
  ]

def treasureMap : CardDef :=
  fromOracle [
    "Treasure Map",
    "{2}",
    "Artifact",
    "{1}, {T}: Scry 1. Put a landmark counter on this artifact. Then if there are three or more landmark counters on it, remove those counters, transform this artifact, and create three Treasure tokens. (They're artifacts with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "//",
    "Treasure Cove",
    "Land",
    "(Transforms from Treasure Map.)",
    "{T}: Add {C}.",
    "{T}, Sacrifice a Treasure: Draw a card."
  ]

def triumphantChomp : CardDef :=
  fromOracle [
    "Triumphant Chomp",
    "{R}",
    "Sorcery",
    "Triumphant Chomp deals damage to target creature equal to 2 or the greatest power among Dinosaurs you control, whichever is greater."
  ]

def trumpetingCarnosaur : CardDef :=
  fromOracle [
    "Trumpeting Carnosaur",
    "{4}{R}{R}",
    "Creature — Dinosaur",
    "7/6",
    "Trample",
    "When this creature enters, discover 5.",
    "{2}{R}, Discard this card: It deals 3 damage to target creature or planeswalker."
  ]

def twistsAndTurns : CardDef :=
  fromOracle [
    "Twists and Turns",
    "{G}",
    "Enchantment",
    "If a creature you control would explore, instead you scry 1, then that creature explores.",
    "When this enchantment enters, target creature you control explores.",
    "When a land you control enters, if you control seven or more lands, transform this enchantment.",
    "//",
    "Mycoid Maze",
    "Land — Cave",
    "(Transforms from Twists and Turns.)",
    "{T}: Add {G}.",
    "{3}{G}, {T}: Look at the top four cards of your library. You may reveal a creature card from among them and put that card into your hand. Put the rest on the bottom of your library in a random order."
  ]

def uchbenbakTheGreatMistake : CardDef :=
  fromOracle [
    "Uchbenbak, the Great Mistake",
    "{3}{U}{B}",
    "Legendary Creature — Skeleton Horror",
    "6/4",
    "Vigilance, menace",
    "Descend 8 — {4}{U}{B}: Return this card from your graveyard to the battlefield with a finality counter on it. Activate only if there are eight or more permanent cards in your graveyard and only as a sorcery. (If a creature with a finality counter on it would die, exile it instead.)"
  ]

def unluckyDrop : CardDef :=
  fromOracle [
    "Unlucky Drop",
    "{3}{U}",
    "Instant",
    "Target artifact or creature's owner puts it on their choice of the top or bottom of their library."
  ]

def unstableGlyphbridge : CardDef :=
  fromOracle [
    "Unstable Glyphbridge",
    "{3}{W}{W}",
    "Artifact",
    "When this artifact enters, if you cast it, for each player, choose a creature with power 2 or less that player controls. Then destroy all creatures except creatures chosen this way.",
    "Craft with artifact {3}{W}{W} ({3}{W}{W}, Exile this artifact, Exile another artifact you control or an artifact card from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Sandswirl Wanderglyph",
    "Artifact Creature — Golem",
    "5/3",
    "Color indicator: White",
    "Flying",
    "Whenever an opponent casts a spell during their turn, they can't attack you or planeswalkers you control this turn.",
    "Each opponent who attacked you or a planeswalker you control this turn can't cast spells."
  ]

def vanguardOfTheRose : CardDef :=
  fromOracle [
    "Vanguard of the Rose",
    "{1}{W}",
    "Creature — Vampire Knight",
    "3/1",
    "{1}, Sacrifice another creature or artifact: This creature gains indestructible until end of turn. Tap it."
  ]

def visageOfDread : CardDef :=
  fromOracle [
    "Visage of Dread",
    "{1}{B}",
    "Artifact",
    "When this artifact enters, target opponent reveals their hand. You choose an artifact or creature card from it. That player discards that card.",
    "Craft with two creatures {5}{B} ({5}{B}, Exile this artifact, Exile the two from among creatures you control and/or creature cards in your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Dread Osseosaur",
    "Creature — Dinosaur Skeleton Horror",
    "5/4",
    "Color indicator: Black",
    "Menace",
    "Whenever this creature enters or attacks, you may mill two cards. (You may put the top two cards of your library into your graveyard.)"
  ]

def vitosInquisitor : CardDef :=
  fromOracle [
    "Vito's Inquisitor",
    "{3}{B}",
    "Creature — Vampire Knight",
    "3/3",
    "{B}, Sacrifice another creature or artifact: Put a +1/+1 counter on this creature. It gains menace until end of turn."
  ]

def vitoFanaticOfAclazotz : CardDef :=
  fromOracle [
    "Vito, Fanatic of Aclazotz",
    "{2}{W}{B}",
    "Legendary Creature — Vampire Demon",
    "4/4",
    "Flying",
    "Whenever you sacrifice another permanent, you gain 2 life if this is the first time this ability has resolved this turn. If it's the second time, each opponent loses 2 life. If it's the third time, create a 4/3 white and black Vampire Demon creature token with flying."
  ]

def volatileWanderglyph : CardDef :=
  fromOracle [
    "Volatile Wanderglyph",
    "{1}{R}",
    "Artifact Creature — Golem",
    "2/2",
    "Whenever this creature becomes tapped, you may discard a card. If you do, draw a card."
  ]

def wailOfTheForgotten : CardDef :=
  fromOracle [
    "Wail of the Forgotten",
    "{U}{B}",
    "Sorcery",
    "Descend 8 — Choose one. If there are eight or more permanent cards in your graveyard as you cast this spell, choose one or more instead.",
    "• Return target nonland permanent to its owner's hand.",
    "• Target opponent discards a card.",
    "• Look at the top three cards of your library. Put one of them into your hand and the rest into your graveyard."
  ]

def walkWithTheAncestors : CardDef :=
  fromOracle [
    "Walk with the Ancestors",
    "{4}{G}",
    "Sorcery",
    "Return up to one target permanent card from your graveyard to your hand. Discover 4. (Exile cards from the top of your library until you exile a nonland card with mana value 4 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def wardenOfTheInnerSky : CardDef :=
  fromOracle [
    "Warden of the Inner Sky",
    "{W}",
    "Creature — Human Soldier",
    "1/2",
    "As long as this creature has three or more counters on it, it has flying and vigilance.",
    "Tap three untapped artifacts and/or creatures you control: Put a +1/+1 counter on this creature. Scry 1. Activate only as a sorcery."
  ]

def waterloggedHulk : CardDef :=
  fromOracle [
    "Waterlogged Hulk",
    "{U}",
    "Artifact",
    "{T}: Mill a card. (Put the top card of your library into your graveyard.)",
    "Craft with Island {3}{U} ({3}{U}, Exile this artifact, Exile an Island you control or an Island card from your graveyard: Return this card transformed under its owner's control. Craft only as a sorcery.)",
    "//",
    "Watertight Gondola",
    "Artifact — Vehicle",
    "4/4",
    "Color indicator: Blue",
    "Vigilance",
    "Descend 8 — This Vehicle can't be blocked as long as there are eight or more permanent cards in your graveyard.",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def waterwindScout : CardDef :=
  fromOracle [
    "Waterwind Scout",
    "{2}{U}",
    "Creature — Merfolk Scout",
    "2/2",
    "Flying",
    "When this creature enters, create a Map token. (It's an artifact with \"{1}, {T}, Sacrifice this token: Target creature you control explores. Activate only as a sorcery.\")"
  ]

def waylayingPirates : CardDef :=
  fromOracle [
    "Waylaying Pirates",
    "{3}{U}",
    "Creature — Human Pirate",
    "3/3",
    "When this creature enters, if you control an artifact, tap target artifact or creature an opponent controls and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def zoeticGlyph : CardDef :=
  fromOracle [
    "Zoetic Glyph",
    "{2}{U}",
    "Enchantment — Aura",
    "Enchant artifact",
    "Enchanted artifact is a Golem creature with base power and toughness 5/4 in addition to its other types.",
    "When this Aura is put into a graveyard from the battlefield, discover 3."
  ]

def zoyowaLavaTongue : CardDef :=
  fromOracle [
    "Zoyowa Lava-Tongue",
    "{B}{R}",
    "Legendary Creature — Goblin Warlock",
    "2/2",
    "Deathtouch",
    "At the beginning of your end step, if you descended this turn, each opponent may discard a card or sacrifice a permanent of their choice. Zoyowa deals 3 damage to each opponent who didn't. (You descended if a permanent card was put into your graveyard from anywhere.)"
  ]

def zoyowasJustice : CardDef :=
  fromOracle [
    "Zoyowa's Justice",
    "{1}{R}",
    "Instant",
    "The owner of target artifact or creature with mana value 1 or greater shuffles it into their library. Then that player discovers X, where X is its mana value. (They exile cards from the top of their library until they exile a nonland card with that mana value or less. They cast it without paying its mana cost or put it into their hand. They put the rest on the bottom in a random order.)"
  ]

/-- Every unique playable card in *The Lost Caverns of Ixalan* (LCI). -/
def lostCavernsOfIxalanCards : Array CardDef := #[
  abrade, abuelosAwakening, abueloAncestralEcho, abyssalGorestalker,
  aclazotzDeepestBetrayal, acolyteOfAclazotz, acrobaticLeap, adaptiveGemguard,
  akalPakalFirstAmongEquals, akawalliTheSeethingTower, amaliaBenavidesAguirre, ancestorsAid,
  ancestralReminiscence, animPakalThousandthMoon, anotherChance, armoredKincaller,
  attentiveSunscribe, bartolomeDelPresidio, baskingCapybara, batColony,
  bedrockTortoise, belligerentYearling, bitterTriumph, bloodletterOfAclazotz,
  bloodthornFlail, bonehoardDracosaur, brackishBlunder, braidedNet,
  brasssTunnelGrinder, brazenBlademaster, breechesEagerPillager, bringerOfTheLastGift,
  broodrageMycoid, buriedTreasure, burningSunCavalry, calamitousCaveIn,
  canonizedInBlood, caparoctiSunborn, captainStormCosmiumRaider, captivatingCave,
  careeningMineCart, cartographersCompanion, cavernOfSouls, cavernStomper,
  cavernousMaw, cenoteScout, chartACourse, childOfTheVolcano,
  chimilTheInnerSun, chupacabraEcho, clayFiredBricks, coatiScavenger,
  cogworkWrestler, colossadactyl, compassGnome, confoundingRiddle,
  contestedGameBall, corpsesOfTheLost, cosmiumBlast, cosmiumConfluence,
  councilOfEchoes, curatorOfSunsCreation, daringDiscovery, dauntlessDismantler,
  deadWeight, deathcapMarionette, deconstructionHammer, deepGoblinSkulltaker,
  deepCavernBat, deepfathomEcho, deeprootPilgrimage, defossilize,
  diamondPickAxe, didactEcho, digsiteConservator, dinotomaton,
  direFlail, disruptorWanderglyph, disturbedSlumber, dowsingDevice,
  dreadmawsIre, duskRoseReliquary, earthshakerDreadmaw, eatenByPiranhas,
  echoOfDusk, echoingDeeps, enterprisingScallywag, envoyOfOkinecAhau,
  etalisFavor, explorersCache, fabricationFoundry, familyReunion,
  fanaticalOffering, forest, forgottenMonument, frilledCaveWurm,
  fungalFortitude, gargantuanLeech, geologicalAppraiser, getLost,
  ghaltaStampedeTyrant, gishathSunsAvatar, glimpseTheCore, glorifierOfSuffering,
  glowcapLantern, goblinTombRaider, goldfuryStrider, graspingShadows,
  greedyFreebooter, growingRitesOfItlimoc, guardianOfTheGreatDoor, helpingHand,
  hermiticNautilus, hiddenCataract, hiddenCourtyard, hiddenNecropolis,
  hiddenNursery, hiddenVolcano, hitTheMotherLode, hotfootGnome,
  hoverstonePilgrim, huatlisFinalStrike, huatliPoetOfUnity, hulkingRaptor,
  huntersBlowgun, hurlIntoHistory, idolOfTheDeepKing, inThePresenceOfAges,
  intiSeneschalOfTheSun, intrepidPaleontologist, invertedIceberg, ironpawAspirant,
  island, itzquinthFirstbornOfGishath, ixallisLorekeeper, jadeSeedstones,
  jadelightSpelunker, joinTheDead, kaslemsStonetree, kellanDaringTraveler,
  kinjallisDawnrunner, kitesailLarcenist, kutzilsFlanker, kutzilMalametExemplar,
  lodestoneNeedle, magmaticGalleon, malametBattleGlyph, malametBrawler,
  malametScythe, malametVeteran, malametWarScribe, malcolmAlluringScoundrel,
  maliciousEclipse, maraudingBrinefang, marketGnome, mastersGuideMural,
  matzalantliTheGreatDoor, mephiticDraught, merfolkCaveDiver, mightOfTheAncestors,
  minersGuidewing, mineshaftSpider, mischievousPup, moltenCollapse,
  mountain, nicanzilCurrentConductor, nurturingBristleback, oakenSiren,
  ojerAxonilDeepestMight, ojerKaslemDeepestGrowth, ojerPakpatiqDeepestEpoch, ojerTaqDeepestFoundation,
  oltecArchaeologists, oltecCloudGuard, orazcaPuzzleDoor, oteclanLandmark,
  outOfAir, overTheEdge, palanisHatcher, panickedAltisaur,
  pathfindingAxejaw, petrify, pirateHat, pitOfOfferings,
  plains, plunderingPirate, poeticIngenuity, poisonDartFrog,
  preacherOfTheSchism, primordialGnawer, promisingVein, pugnaciousHammerskull,
  queensBayPaladin, quicksandWhirlpool, quintoriusKand, rampagingCeratops,
  rampagingSpiketail, rayOfRuin, relicsRoar, resplendentAngel,
  restlessAnchorage, restlessPrairie, restlessReef, restlessRidgeline,
  restlessVents, riverHeraldGuide, riverHeraldScout, roamingThrone,
  ruinLurkerBat, rumblingRockslide, runawayBoulder, sageOfDays,
  saheelisLattice, saheeliTheSunsBrilliance, sanguineEvangelist, scamperingSurveyor,
  screamingPhantom, scytheclawRaptor, seekerOfSunlight, seismicMonstrosaur,
  selfReflection, sentinelOfTheNamelessCity, shipwreckSentry, sinuousBenthisaur,
  skullcapSnail, soaringSandwing, songOfStupefaction, sorcerousSpyglass,
  soulcoilViper, soulsOfTheLost, sovereignOkinecAhau, spelunking,
  springLoadedSawblades, spyglassSiren, squirmingEmergence, staggeringSize,
  stalactiteStalker, starvingRevenant, staunchCrewmate, stingingCaveCrawler,
  subterraneanSchooner, sunbirdStandard, sunfireTorch, sunkenCitadel,
  sunshotMilitia, swamp, swashbucklersWhip, synapseNecromage,
  tarriansJournal, tarriansSoulcleaver, tectonicHazard, tendrilOfTheMycotyrant,
  terrorTide, theAncientOne, theBelligerent, theEnigmaJewel,
  theEverflowingWell, theMillenniumCalendar, theMycotyrant, theSkullsporeNexus,
  thousandMoonsCrackshot, thousandMoonsInfantry, thousandMoonsSmithy, thrashingBrontodon,
  threefoldThunderhulk, throneOfTheGrimCaptain, tinkersTote, tishanasTidebinder,
  tithingBlade, treasureMap, triumphantChomp, trumpetingCarnosaur,
  twistsAndTurns, uchbenbakTheGreatMistake, unluckyDrop, unstableGlyphbridge,
  vanguardOfTheRose, visageOfDread, vitosInquisitor, vitoFanaticOfAclazotz,
  volatileFault, volatileWanderglyph, wailOfTheForgotten, walkWithTheAncestors,
  wardenOfTheInnerSky, waterloggedHulk, waterwindScout, waylayingPirates,
  zoeticGlyph, zoyowaLavaTongue, zoyowasJustice
]

end Mtg.Engine.Catalog
