import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.StarTrekCommander

/-!
# Outlaws of Thunder Junction: The Big Score catalog

Oracle characteristics for every unique playable card in *Outlaws of Thunder
Junction: The Big Score* (BIG). Each new card is defined by its official
Gatherer Oracle text, and every rules line is modeled: no card keeps a line as
printed text. Reprints already defined in earlier catalog modules are reused
directly.

Source: Gatherer set `BIG` (https://gatherer.wizards.com/sets/BIG; 90 English
entries deduplicating to 30 unique Oracle cards: 26 new cards plus 4 reprints).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def ancientCornucopia : CardDef :=
  fromOracle [
    "Ancient Cornucopia",
    "{2}{G}",
    "Artifact",
    "Whenever you cast a spell that's one or more colors, you may gain 1 life for each of that spell's colors. Do this only once each turn.",
    "{T}: Add one mana of any color."
  ]

def bristlebudFarmer : CardDef :=
  fromOracle [
    "Bristlebud Farmer",
    "{2}{G}{G}",
    "Creature — Plant Druid",
    "5/5",
    "Trample",
    "When this creature enters, create two Food tokens. (They're artifacts with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Whenever this creature attacks, you may sacrifice a Food. If you do, mill three cards. You may put a permanent card from among them into your hand."
  ]

def collectorsCage : CardDef :=
  fromOracle [
    "Collector's Cage",
    "{1}{W}",
    "Artifact",
    "Hideaway 5 (When this artifact enters, look at the top five cards of your library, exile one face down, then put the rest on the bottom in a random order.)",
    "{1}, {T}: Put a +1/+1 counter on target creature you control. Then if you control three or more creatures with different powers, you may play the exiled card without paying its mana cost."
  ]

def esotericDuplicator : CardDef :=
  fromOracle [
    "Esoteric Duplicator",
    "{2}{U}",
    "Artifact — Clue",
    "Whenever you sacrifice this artifact or another artifact, you may pay {2}. If you do, at the beginning of the next end step, create a token that's a copy of that artifact.",
    "{2}, Sacrifice this artifact: Draw a card."
  ]

def fomoriVault : CardDef :=
  fromOracle [
    "Fomori Vault",
    "Land",
    "{T}: Add {C}.",
    "{3}, {T}, Discard a card: Look at the top X cards of your library, where X is the number of artifacts you control. Put one of those cards into your hand and the rest on the bottom of your library in a random order."
  ]

def generousPlunderer : CardDef :=
  fromOracle [
    "Generous Plunderer",
    "{1}{R}",
    "Creature — Human Rogue",
    "2/2",
    "Menace",
    "At the beginning of your upkeep, you may create a Treasure token. When you do, target opponent creates a tapped Treasure token.",
    "Whenever this creature attacks, it deals damage to defending player equal to the number of artifacts they control."
  ]

def grandAbolisher : CardDef :=
  fromOracle [
    "Grand Abolisher",
    "{W}{W}",
    "Creature — Human Cleric",
    "2/2",
    "During your turn, your opponents can't cast spells or activate abilities of artifacts, creatures, or enchantments."
  ]

def greedsGambit : CardDef :=
  fromOracle [
    "Greed's Gambit",
    "{3}{B}",
    "Enchantment",
    "When this enchantment enters, you draw three cards, gain 6 life, and create three 2/1 black Bat creature tokens with flying.",
    "At the beginning of your end step, you discard a card, lose 2 life, and sacrifice a creature.",
    "When this enchantment leaves the battlefield, you discard three cards, lose 6 life, and sacrifice three creatures."
  ]

def harvesterOfMisery : CardDef :=
  fromOracle [
    "Harvester of Misery",
    "{3}{B}{B}",
    "Creature — Spirit",
    "5/4",
    "Menace",
    "When this creature enters, other creatures get -2/-2 until end of turn.",
    "{1}{B}, Discard this card: Target creature gets -2/-2 until end of turn."
  ]

def hostileInvestigator : CardDef :=
  fromOracle [
    "Hostile Investigator",
    "{3}{B}",
    "Creature — Ogre Rogue Detective",
    "4/3",
    "When this creature enters, target opponent discards a card.",
    "Whenever one or more players discard one or more cards, investigate. This ability triggers only once each turn. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def legionExtruder : CardDef :=
  fromOracle [
    "Legion Extruder",
    "{1}{R}",
    "Artifact",
    "When this artifact enters, it deals 2 damage to any target.",
    "{2}, {T}, Sacrifice another artifact: Create a 3/3 colorless Golem artifact creature token."
  ]

def lootTheKeyToEverything : CardDef :=
  fromOracle [
    "Loot, the Key to Everything",
    "{G}{U}{R}",
    "Legendary Creature — Beast Noble",
    "1/2",
    "Ward {1}",
    "At the beginning of your upkeep, exile the top X cards of your library, where X is the number of card types among other nonland permanents you control. You may play those cards this turn."
  ]

def lostJitte : CardDef :=
  fromOracle [
    "Lost Jitte",
    "{1}",
    "Legendary Artifact — Equipment",
    "Whenever equipped creature deals combat damage, put a charge counter on Lost Jitte.",
    "Remove a charge counter from Lost Jitte: Choose one —",
    "• Untap target land.",
    "• Target creature can't block this turn.",
    "• Put a +1/+1 counter on equipped creature.",
    "Equip {1}"
  ]

def lotusRing : CardDef :=
  fromOracle [
    "Lotus Ring",
    "{3}",
    "Artifact — Equipment",
    "Indestructible",
    "Equipped creature gets +3/+3 and has vigilance and \"{T}, Sacrifice this creature: Add three mana of any one color.\"",
    "Equip {3}"
  ]

def memoryVessel : CardDef :=
  fromOracle [
    "Memory Vessel",
    "{3}{R}{R}",
    "Artifact",
    "{T}, Exile this artifact: Each player exiles the top seven cards of their library. Until your next turn, players may play cards they exiled this way, and they can't play cards from their hand. Activate only as a sorcery."
  ]

def moltenDuplication : CardDef :=
  fromOracle [
    "Molten Duplication",
    "{1}{R}",
    "Sorcery",
    "Create a token that's a copy of target artifact or creature you control, except it's an artifact in addition to its other types. It gains haste until end of turn. Sacrifice it at the beginning of the next end step."
  ]

def nexusOfBecoming : CardDef :=
  fromOracle [
    "Nexus of Becoming",
    "{6}",
    "Artifact",
    "At the beginning of combat on your turn, draw a card. Then you may exile an artifact or creature card from your hand. If you do, create a token that's a copy of the exiled card, except it's a 3/3 Golem artifact creature in addition to its other types."
  ]

def oltecMatterweaver : CardDef :=
  fromOracle [
    "Oltec Matterweaver",
    "{2}{W}",
    "Creature — Human Artificer",
    "2/4",
    "Whenever you cast a creature spell, choose one —",
    "• Create a 1/1 colorless Gnome artifact creature token.",
    "• Create a token that's a copy of target artifact token you control."
  ]

def omenpathJourney : CardDef :=
  fromOracle [
    "Omenpath Journey",
    "{3}{G}",
    "Enchantment",
    "When this enchantment enters, search your library for up to five land cards that have different names, exile them, then shuffle.",
    "At the beginning of your end step, choose a card at random exiled with this enchantment and put it onto the battlefield tapped."
  ]

def sandstormSalvager : CardDef :=
  fromOracle [
    "Sandstorm Salvager",
    "{2}{G}",
    "Creature — Human Artificer",
    "1/1",
    "When this creature enters, create a 3/3 colorless Golem artifact creature token.",
    "{2}, {T}: Put a +1/+1 counter on each creature token you control. They gain trample until end of turn."
  ]

def swordOfWealthAndPower : CardDef :=
  fromOracle [
    "Sword of Wealth and Power",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2 and has protection from instants and from sorceries.",
    "Whenever equipped creature deals combat damage to a player, create a Treasure token. When you next cast an instant or sorcery spell this turn, copy that spell. You may choose new targets for the copy.",
    "Equip {2}"
  ]

def tarnationVista : CardDef :=
  fromOracle [
    "Tarnation Vista",
    "Land",
    "This land enters tapped. As it enters, choose a color.",
    "{T}: Add one mana of the chosen color.",
    "{1}, {T}: For each color among monocolored permanents you control, add one mana of that color."
  ]

def territoryForge : CardDef :=
  fromOracle [
    "Territory Forge",
    "{4}{R}",
    "Artifact",
    "When this artifact enters, if you cast it, exile target artifact or land.",
    "This artifact has all activated abilities of the exiled card."
  ]

def transmutationFont : CardDef :=
  fromOracle [
    "Transmutation Font",
    "{5}",
    "Artifact",
    "{T}: Create your choice of a Blood token, a Clue token, or a Food token.",
    "{3}, {T}, Sacrifice three artifact tokens with different names: Search your library for an artifact card, put it onto the battlefield, then shuffle. Activate only as a sorcery."
  ]

def vaultbornTyrant : CardDef :=
  fromOracle [
    "Vaultborn Tyrant",
    "{5}{G}{G}",
    "Creature — Dinosaur",
    "6/6",
    "Trample",
    "Whenever this creature or another creature you control with power 4 or greater enters, you gain 3 life and draw a card.",
    "When this creature dies, if it's not a token, create a token that's a copy of it, except it's an artifact in addition to its other types."
  ]

def worldwalkerHelm : CardDef :=
  fromOracle [
    "Worldwalker Helm",
    "{2}{U}",
    "Artifact",
    "If you would create one or more artifact tokens, instead create those tokens plus an additional Map token. (It's an artifact with \"{1}, {T}, Sacrifice this token: Target creature you control explores. Activate only as a sorcery.\")",
    "{1}{U}, {T}: Create a token that's a copy of target artifact token you control."
  ]

/-- Every unique playable card in *Outlaws of Thunder Junction: The Big Score* (BIG). -/
@[irreducible, noinline] def outlawsOfThunderJunctionTheBigScoreCards : Array CardDef := #[
  ancientCornucopia, bristlebudFarmer, collectorsCage, esotericDuplicator,
  fomoriVault, generousPlunderer, grandAbolisher, greedsGambit,
  harvesterOfMisery, hostileInvestigator, legionExtruder, lootTheKeyToEverything,
  lostJitte, lotusRing, memoryVessel, moltenDuplication,
  nexusOfBecoming, oltecMatterweaver, omenpathJourney, pestControl,
  restInPeace, sandstormSalvager, simulacrumSynthesizer, swordOfWealthAndPower,
  tarnationVista, territoryForge, torporOrb, transmutationFont,
  vaultbornTyrant, worldwalkerHelm
]

end Mtg.Engine.Catalog
