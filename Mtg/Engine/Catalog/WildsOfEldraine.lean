import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Wilds of Eldraine catalog

Oracle characteristics for every unique playable card in *Wilds of
Eldraine* (WOE). Each new card is defined by its official Gatherer
Oracle text, and every rules line is modeled: no card keeps a line
as printed text. Reprints already defined in earlier catalog modules
are reused directly.

Source: Gatherer set `WOE` (https://gatherer.wizards.com/sets/WOE; 453 English
entries deduplicating to 281 unique playable Oracle cards: 251 new cards,
plus 30 reprints).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aTaleForTheAges : CardDef :=
  fromOracle [
    "A Tale for the Ages",
    "{1}{W}",
    "Enchantment",
    "Enchanted creatures you control get +2/+2."
  ]

def agathaOfTheVileCauldron : CardDef :=
  fromOracle [
    "Agatha of the Vile Cauldron",
    "{R}{G}",
    "Legendary Creature — Human Warlock",
    "1/1",
    "Activated abilities of creatures you control cost {X} less to activate, where X is Agatha's power. This effect can't reduce the mana in that cost to less than one mana.",
    "{4}{R}{G}: Other creatures you control get +1/+1 and gain trample and haste until end of turn."
  ]

def agathasChampion : CardDef :=
  fromOracle [
    "Agatha's Champion",
    "{4}{G}",
    "Creature — Human Knight",
    "4/4",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "Trample",
    "When this creature enters, if it was bargained, it fights up to one target creature you don't control. (Each deals damage equal to its power to the other.)"
  ]

def agathasSoulCauldron : CardDef :=
  fromOracle [
    "Agatha's Soul Cauldron",
    "{2}",
    "Legendary Artifact",
    "You may spend mana as though it were mana of any color to activate abilities of creatures you control.",
    "Creatures you control with +1/+1 counters on them have all activated abilities of all creature cards exiled with Agatha's Soul Cauldron.",
    "{T}: Exile target card from a graveyard. When a creature card is exiled this way, put a +1/+1 counter on target creature you control."
  ]

def aquaticAlchemist : CardDef :=
  fromOracle [
    "Aquatic Alchemist",
    "{1}{U}",
    "Creature — Elemental",
    "1/3",
    "Whenever you cast your first instant or sorcery spell each turn, this creature gets +2/+0 until end of turn.",
    "//ADV//",
    "Bubble Up",
    "{2}{U}",
    "Sorcery — Adventure",
    "Put target instant or sorcery card from your graveyard on top of your library. (Then exile this card. You may cast the creature later from exile.)"
  ]

def archiveDragon : CardDef :=
  fromOracle [
    "Archive Dragon",
    "{4}{U}{U}",
    "Creature — Dragon Wizard",
    "4/6",
    "Flying",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "When this creature enters, scry 2."
  ]

def archonOfTheWildRose : CardDef :=
  fromOracle [
    "Archon of the Wild Rose",
    "{2}{W}{W}",
    "Creature — Archon",
    "4/4",
    "Flying",
    "Other creatures you control that are enchanted by Auras you control have base power and toughness 4/4 and have flying."
  ]

def archonsGlory : CardDef :=
  fromOracle [
    "Archon's Glory",
    "{W}",
    "Instant",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "Target creature gets +2/+2 until end of turn. If this spell was bargained, that creature also gains flying and lifelink until end of turn."
  ]

def armoryMice : CardDef :=
  fromOracle [
    "Armory Mice",
    "{1}{W}",
    "Creature — Mouse",
    "3/1",
    "Celebration — This creature gets +0/+2 as long as two or more nonland permanents entered the battlefield under your control this turn."
  ]

def ashPartyCrasher : CardDef :=
  fromOracle [
    "Ash, Party Crasher",
    "{R}{W}",
    "Legendary Creature — Human Peasant",
    "2/2",
    "Haste",
    "Celebration — Whenever Ash attacks, if two or more nonland permanents entered the battlefield under your control this turn, put a +1/+1 counter on Ash."
  ]

def ashioksReaper : CardDef :=
  fromOracle [
    "Ashiok's Reaper",
    "{3}{B}",
    "Creature — Nightmare",
    "3/3",
    "Whenever an enchantment you control is put into a graveyard from the battlefield, draw a card."
  ]

def ashiokWickedManipulator : CardDef :=
  fromOracle [
    "Ashiok, Wicked Manipulator",
    "{3}{B}{B}",
    "Legendary Planeswalker — Ashiok",
    "Loyalty: 5",
    "If you would pay life while your library has at least that many cards in it, exile that many cards from the top of your library instead.",
    "+1: Look at the top two cards of your library. Exile one of them and put the other into your hand.",
    "−2: Create two 1/1 black Nightmare creature tokens with \"At the beginning of combat on your turn, if a card was put into exile this turn, put a +1/+1 counter on this token.\"",
    "−7: Target player exiles the top X cards of their library, where X is the total mana value of cards you own in exile."
  ]

def asinineAntics : CardDef :=
  fromOracle [
    "Asinine Antics",
    "{2}{U}{U}",
    "Sorcery",
    "You may cast this spell as though it had flash if you pay {2} more to cast it.",
    "For each creature your opponents control, create a Cursed Role token attached to that creature. (If you control another Role on it, put that one into the graveyard. Enchanted creature is 1/1.)"
  ]

def backForSeconds : CardDef :=
  fromOracle [
    "Back for Seconds",
    "{2}{B}",
    "Sorcery",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "Return up to two target creature cards from your graveyard to your hand. If this spell was bargained, you may put one of those cards with mana value 4 or less onto the battlefield instead of putting it into your hand."
  ]

def barrowNaughty : CardDef :=
  fromOracle [
    "Barrow Naughty",
    "{1}{B}",
    "Creature — Faerie",
    "1/3",
    "Flying",
    "This creature has lifelink as long as you control another Faerie.",
    "{2}{B}: This creature gets +1/+0 until end of turn."
  ]

def beanstalkWurm : CardDef :=
  fromOracle [
    "Beanstalk Wurm",
    "{4}{G}",
    "Creature — Plant Wurm",
    "5/4",
    "Reach",
    "//ADV//",
    "Plant Beans",
    "{1}{G}",
    "Sorcery — Adventure",
    "You may play an additional land this turn. (Then exile this card. You may cast the creature later from exile.)"
  ]

def becomeBrutes : CardDef :=
  fromOracle [
    "Become Brutes",
    "{1}{R}",
    "Sorcery",
    "One or two target creatures each gain haste until end of turn. For each of those creatures, create a Monster Role token attached to it. (If you control another Role on it, put that one into the graveyard. Enchanted creature gets +1/+1 and has trample.)"
  ]

def belligerentOfTheBall : CardDef :=
  fromOracle [
    "Belligerent of the Ball",
    "{2}{R}",
    "Creature — Ogre Warrior",
    "3/3",
    "Celebration — At the beginning of combat on your turn, if two or more nonland permanents entered the battlefield under your control this turn, target creature you control gets +1/+0 and gains menace until end of turn. (It can't be blocked except by two or more creatures.)"
  ]

def bellowingBruiser : CardDef :=
  fromOracle [
    "Bellowing Bruiser",
    "{4}{R}",
    "Creature — Ogre",
    "4/4",
    "Haste",
    "//ADV//",
    "Beat a Path",
    "{2}{R}",
    "Sorcery — Adventure",
    "Up to two target creatures can't block this turn. (Then exile this card. You may cast the creature later from exile.)"
  ]

def belunaGrandsquall : CardDef :=
  fromOracle [
    "Beluna Grandsquall",
    "{G}{U}{R}",
    "Legendary Creature — Giant Noble",
    "4/4",
    "Trample",
    "Permanent spells you cast that have an Adventure cost {1} less to cast.",
    "//ADV//",
    "Seek Thrills",
    "{2}{G}{U}{R}",
    "Instant — Adventure",
    "Mill seven cards. Then put all cards that have an Adventure from among the milled cards into your hand."
  ]

def belunasGatekeeper : CardDef :=
  fromOracle [
    "Beluna's Gatekeeper",
    "{5}{U}",
    "Creature — Giant Soldier",
    "6/5",
    "//ADV//",
    "Entry Denied",
    "{1}{U}",
    "Sorcery — Adventure",
    "Return target creature you don't control with mana value 3 or less to its owner's hand. (Then exile this card. You may cast the creature later from exile.)"
  ]

def beseechTheMirror : CardDef :=
  fromOracle [
    "Beseech the Mirror",
    "{1}{B}{B}{B}",
    "Sorcery",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "Search your library for a card, exile it face down, then shuffle. If this spell was bargained, you may cast the exiled card without paying its mana cost if that spell's mana value is 4 or less. Put the exiled card into your hand if it wasn't cast this way."
  ]

def besottedKnight : CardDef :=
  fromOracle [
    "Besotted Knight",
    "{3}{W}",
    "Creature — Human Knight",
    "3/3",
    "//ADV//",
    "Betroth the Beast",
    "{W}",
    "Sorcery — Adventure",
    "Create a Royal Role token attached to target creature you control. (Enchanted creature gets +1/+1 and has ward {1}.)"
  ]

def bespokeBattlegarb : CardDef :=
  fromOracle [
    "Bespoke Battlegarb",
    "{1}{R}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+0.",
    "Celebration — At the beginning of combat on your turn, if two or more nonland permanents entered the battlefield under your control this turn, attach this Equipment to up to one target creature you control.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def bestialBloodline : CardDef :=
  fromOracle [
    "Bestial Bloodline",
    "{1}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2.",
    "{4}{G}: Return this card from your graveyard to your hand."
  ]

def bitterChill : CardDef :=
  fromOracle [
    "Bitter Chill",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, tap enchanted creature.",
    "Enchanted creature doesn't untap during its controller's untap step.",
    "When this Aura is put into a graveyard from the battlefield, you may pay {1}. If you do, scry 1, then draw a card."
  ]

def blossomingTortoise : CardDef :=
  fromOracle [
    "Blossoming Tortoise",
    "{2}{G}{G}",
    "Creature — Turtle",
    "3/3",
    "Whenever this creature enters or attacks, mill three cards, then return a land card from your graveyard to the battlefield tapped.",
    "Activated abilities of lands you control cost {1} less to activate.",
    "Land creatures you control get +1/+1."
  ]

def boundaryLandsRanger : CardDef :=
  fromOracle [
    "Boundary Lands Ranger",
    "{1}{R}",
    "Creature — Human Ranger",
    "2/2",
    "At the beginning of combat on your turn, if you control a creature with power 4 or greater, you may discard a card. If you do, draw a card."
  ]

def brambleFamiliar : CardDef :=
  fromOracle [
    "Bramble Familiar",
    "{1}{G}",
    "Creature — Elemental Raccoon",
    "2/2",
    "{T}: Add {G}.",
    "{1}{G}, {T}, Discard a card: Return this creature to its owner's hand.",
    "//ADV//",
    "Fetch Quest",
    "{5}{G}{G}",
    "Sorcery — Adventure",
    "Mill seven cards. Then put a creature, enchantment, or land card from among the milled cards onto the battlefield."
  ]

def braveTheWilds : CardDef :=
  fromOracle [
    "Brave the Wilds",
    "{G}",
    "Sorcery",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "If this spell was bargained, target land you control becomes a 3/3 Elemental creature with haste that's still a land.",
    "Search your library for a basic land card, reveal it, put it into your hand, then shuffle."
  ]

def breakTheSpell : CardDef :=
  fromOracle [
    "Break the Spell",
    "{W}",
    "Instant",
    "Destroy target enchantment. If a permanent you controlled or a token was destroyed this way, draw a card."
  ]

def callousSellSword : CardDef :=
  fromOracle [
    "Callous Sell-Sword",
    "{1}{B}",
    "Creature — Human Soldier",
    "2/2",
    "This creature enters with a +1/+1 counter on it for each creature that died under your control this turn.",
    "//ADV//",
    "Burn Together",
    "{R}",
    "Sorcery — Adventure",
    "Target creature you control deals damage equal to its power to any other target. Then sacrifice it."
  ]

def candyGrapple : CardDef :=
  fromOracle [
    "Candy Grapple",
    "{1}{B}",
    "Instant",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "Target creature gets -3/-3 until end of turn. If this spell was bargained, that creature gets -5/-5 until end of turn instead."
  ]

def candyTrail : CardDef :=
  fromOracle [
    "Candy Trail",
    "{1}",
    "Artifact — Food Clue",
    "When this artifact enters, scry 2.",
    "{2}, {T}, Sacrifice this artifact: You gain 3 life and draw a card."
  ]

def chancellorOfTales : CardDef :=
  fromOracle [
    "Chancellor of Tales",
    "{3}{U}",
    "Creature — Faerie Advisor",
    "2/3",
    "Flying",
    "Whenever you cast an Adventure spell, you may copy it. You may choose new targets for the copy."
  ]

def chargingHooligan : CardDef :=
  fromOracle [
    "Charging Hooligan",
    "{3}{R}",
    "Creature — Human Peasant",
    "3/3",
    "Whenever this creature attacks, it gets +1/+0 until end of turn for each attacking creature. If a Rat is attacking, this creature gains trample until end of turn."
  ]

def charmedClothier : CardDef :=
  fromOracle [
    "Charmed Clothier",
    "{4}{W}",
    "Creature — Faerie Advisor",
    "3/3",
    "Flying",
    "When this creature enters, create a Royal Role token attached to another target creature you control. (If you control another Role on it, put that one into the graveyard. Enchanted creature gets +1/+1 and has ward {1}.)"
  ]

def charmingScoundrel : CardDef :=
  fromOracle [
    "Charming Scoundrel",
    "{1}{R}",
    "Creature — Human Rogue",
    "1/1",
    "Haste",
    "When this creature enters, choose one —",
    "• Discard a card, then draw a card.",
    "• Create a Treasure token.",
    "• Create a Wicked Role token attached to target creature you control."
  ]

def cheekyHouseMouse : CardDef :=
  fromOracle [
    "Cheeky House-Mouse",
    "{W}",
    "Creature — Mouse",
    "2/1",
    "//ADV//",
    "Squeak By",
    "{W}",
    "Sorcery — Adventure",
    "Target creature you control gets +1/+1 until end of turn. It can't be blocked by creatures with power 3 or greater this turn."
  ]

def collectorsVault : CardDef :=
  fromOracle [
    "Collector's Vault",
    "{2}",
    "Artifact",
    "{2}, {T}: Draw a card, then discard a card. Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def communeWithNature : CardDef :=
  fromOracle [
    "Commune with Nature",
    "{G}",
    "Sorcery",
    "Look at the top five cards of your library. You may reveal a creature card from among them and put it into your hand. Put the rest on the bottom of your library in any order."
  ]

def conceitedWitch : CardDef :=
  fromOracle [
    "Conceited Witch",
    "{2}{B}",
    "Creature — Human Warlock",
    "2/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "//ADV//",
    "Price of Beauty",
    "{B}",
    "Sorcery — Adventure",
    "Create a Wicked Role token attached to target creature you control. (Then exile this card. You may cast the creature later from exile.)"
  ]

def coopedUp : CardDef :=
  fromOracle [
    "Cooped Up",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't attack or block.",
    "{2}{W}: Exile enchanted creature."
  ]

def cruelSomnophage : CardDef :=
  fromOracle [
    "Cruel Somnophage",
    "{1}{B}",
    "Creature — Nightmare",
    "*/*",
    "Cruel Somnophage's power and toughness are each equal to the number of creature cards in all graveyards.",
    "//ADV//",
    "Can't Wake Up",
    "{1}{U}",
    "Sorcery — Adventure",
    "Target player mills four cards. (Then exile this card. You may cast the creature later from exile.)"
  ]

def crystalGrotto : CardDef :=
  fromOracle [
    "Crystal Grotto",
    "Land",
    "When this land enters, scry 1.",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color."
  ]

def curseOfTheWerefox : CardDef :=
  fromOracle [
    "Curse of the Werefox",
    "{2}{G}",
    "Sorcery",
    "Create a Monster Role token attached to target creature you control. When you do, that creature fights up to one target creature you don't control. (If you control another Role on it, put that one into the graveyard. Enchanted creature gets +1/+1 and has trample. Creatures that fight each deal damage equal to their power to the other.)"
  ]

def cursedCourtier : CardDef :=
  fromOracle [
    "Cursed Courtier",
    "{2}{W}",
    "Creature — Human Noble",
    "3/3",
    "Lifelink",
    "When this creature enters, create a Cursed Role token attached to it. (Enchanted creature is 1/1.)"
  ]

def cutIn : CardDef :=
  fromOracle [
    "Cut In",
    "{3}{R}",
    "Sorcery",
    "Cut In deals 4 damage to target creature.",
    "Create a Young Hero Role token attached to up to one target creature you control. (If you control another Role on it, put that one into the graveyard. Enchanted creature has \"Whenever this creature attacks, if its toughness is 3 or less, put a +1/+1 counter on it.\")"
  ]

def decadentDragon : CardDef :=
  fromOracle [
    "Decadent Dragon",
    "{2}{R}{R}",
    "Creature — Dragon",
    "4/4",
    "Flying, trample",
    "Whenever this creature attacks, create a Treasure token.",
    "//ADV//",
    "Expensive Taste",
    "{2}{B}",
    "Instant — Adventure",
    "Exile the top two cards of target opponent's library face down. You may look at and play those cards for as long as they remain exiled."
  ]

def devouringSugarmaw : CardDef :=
  fromOracle [
    "Devouring Sugarmaw",
    "{2}{B}{B}",
    "Creature — Horror",
    "6/6",
    "Menace, trample",
    "At the beginning of your upkeep, you may sacrifice an artifact, enchantment, or token. If you don't, tap this creature.",
    "//ADV//",
    "Have for Dinner",
    "{1}{W}",
    "Instant — Adventure",
    "Create a 1/1 white Human creature token and a Food token. (Then exile this card. You may cast the creature later from exile.)"
  ]

def diminisherWitch : CardDef :=
  fromOracle [
    "Diminisher Witch",
    "{2}{U}",
    "Creature — Human Warlock",
    "3/2",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "When this creature enters, if it was bargained, create a Cursed Role token attached to target creature an opponent controls. (If you control another Role on it, put that one into the graveyard. Enchanted creature is 1/1.)"
  ]

def discerningFinancier : CardDef :=
  fromOracle [
    "Discerning Financier",
    "{2}{W}",
    "Creature — Human Noble",
    "2/3",
    "At the beginning of your upkeep, if an opponent controls more lands than you, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "{2}{W}: Choose another player. That player gains control of target Treasure you control. You draw a card."
  ]

def dreamSpoilers : CardDef :=
  fromOracle [
    "Dream Spoilers",
    "{3}{B}",
    "Creature — Faerie Warlock",
    "2/2",
    "Flying",
    "Whenever you cast a spell during an opponent's turn, up to one target creature an opponent controls gets -1/-1 until end of turn."
  ]

def dutifulGriffin : CardDef :=
  fromOracle [
    "Dutiful Griffin",
    "{3}{W}{W}",
    "Creature — Griffin",
    "4/4",
    "Flying",
    "{2}{W}, Sacrifice two enchantments: Return this card from your graveyard to your hand."
  ]

def edgewallInn : CardDef :=
  fromOracle [
    "Edgewall Inn",
    "Land",
    "This land enters tapped.",
    "As this land enters, choose a color.",
    "{T}: Add one mana of the chosen color.",
    "{3}, {T}, Sacrifice this land: Return target card that has an Adventure from your graveyard to your hand."
  ]

def edgewallPack : CardDef :=
  fromOracle [
    "Edgewall Pack",
    "{3}{R}",
    "Creature — Dog",
    "3/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When this creature enters, create a 1/1 black Rat creature token with \"This token can't block.\""
  ]

def eerieInterference : CardDef :=
  fromOracle [
    "Eerie Interference",
    "{2}{W}",
    "Instant",
    "Prevent all damage that would be dealt to you and creatures you control this turn by creatures."
  ]

def egoDrain : CardDef :=
  fromOracle [
    "Ego Drain",
    "{B}",
    "Sorcery",
    "Target opponent reveals their hand. You choose a nonland card from it. That player discards that card. If you don't control a Faerie, exile a card from your hand."
  ]

def elvishArchivist : CardDef :=
  fromOracle [
    "Elvish Archivist",
    "{1}{G}",
    "Creature — Elf Artificer",
    "0/1",
    "Whenever one or more artifacts you control enter, put two +1/+1 counters on this creature. This ability triggers only once each turn.",
    "Whenever one or more enchantments you control enter, draw a card. This ability triggers only once each turn."
  ]

def emberethVeteran : CardDef :=
  fromOracle [
    "Embereth Veteran",
    "{R}",
    "Creature — Human Knight",
    "2/1",
    "{1}, Sacrifice this creature: Create a Young Hero Role token attached to another target creature. (If you control another Role on it, put that one into the graveyard. Enchanted creature has \"Whenever this creature attacks, if its toughness is 3 or less, put a +1/+1 counter on it.\")"
  ]

def eriettesTemptingApple : CardDef :=
  fromOracle [
    "Eriette's Tempting Apple",
    "{4}",
    "Legendary Artifact — Food",
    "When Eriette's Tempting Apple enters, gain control of target creature until end of turn. Untap that creature. It gains haste until end of turn.",
    "{2}, {T}, Sacrifice Eriette's Tempting Apple: You gain 3 life.",
    "{2}, {T}, Sacrifice Eriette's Tempting Apple: Target opponent loses 3 life."
  ]

def eriettesWhisper : CardDef :=
  fromOracle [
    "Eriette's Whisper",
    "{3}{B}",
    "Sorcery",
    "Target opponent discards two cards. Create a Wicked Role token attached to up to one target creature you control. (If you control another Role on it, put that one into the graveyard. Enchanted creature gets +1/+1. When this token is put into a graveyard, each opponent loses 1 life.)"
  ]

def experimentalConfectioner : CardDef :=
  fromOracle [
    "Experimental Confectioner",
    "{2}{B}",
    "Creature — Human Peasant",
    "2/3",
    "When this creature enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Whenever you sacrifice a Food, create a 1/1 black Rat creature token with \"This token can't block.\""
  ]

def extraordinaryJourney : CardDef :=
  fromOracle [
    "Extraordinary Journey",
    "{X}{X}{U}{U}",
    "Enchantment",
    "When this enchantment enters, exile up to X target creatures. For each of those cards, its owner may play it for as long as it remains exiled.",
    "Whenever one or more nontoken creatures enter, if one or more of them entered from exile or was cast from exile, you draw a card. This ability triggers only once each turn."
  ]

def faerieDreamthief : CardDef :=
  fromOracle [
    "Faerie Dreamthief",
    "{B}",
    "Creature — Faerie Warlock",
    "1/1",
    "Flying",
    "When this creature enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)",
    "{2}{B}, Exile this card from your graveyard: You draw a card and you lose 1 life."
  ]

def faerieFencing : CardDef :=
  fromOracle [
    "Faerie Fencing",
    "{X}{B}",
    "Instant",
    "Target creature gets -X/-X until end of turn. That creature gets an additional -3/-3 until end of turn if you controlled a Faerie as you cast this spell."
  ]

def faerieSlumberParty : CardDef :=
  fromOracle [
    "Faerie Slumber Party",
    "{4}{U}{U}",
    "Sorcery",
    "Return all creatures to their owners' hands. For each opponent who controlled a creature returned this way, you create two 1/1 blue Faerie creature tokens with flying and \"This token can block only creatures with flying.\""
  ]

def farsightRitual : CardDef :=
  fromOracle [
    "Farsight Ritual",
    "{2}{U}{U}",
    "Instant",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "Look at the top four cards of your library. If this spell was bargained, look at the top eight cards of your library instead. Put two of them into your hand and the rest on the bottom of your library in a random order."
  ]

def faunsbaneTroll : CardDef :=
  fromOracle [
    "Faunsbane Troll",
    "{2}{B}{G}",
    "Creature — Troll",
    "4/4",
    "When this creature enters, create a Monster Role token attached to it. (Enchanted creature gets +1/+1 and has trample.)",
    "{1}, Sacrifice an Aura attached to this creature: This creature fights target creature you don't control. If that creature would die this turn, exile it instead. Activate only as a sorcery."
  ]

def feedTheCauldron : CardDef :=
  fromOracle [
    "Feed the Cauldron",
    "{2}{B}",
    "Instant",
    "Destroy target creature with mana value 3 or less. If it's your turn, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def fellHorseman : CardDef :=
  fromOracle [
    "Fell Horseman",
    "{3}{B}",
    "Creature — Zombie Knight",
    "3/3",
    "When this creature dies, put it on the bottom of its owner's library.",
    "//ADV//",
    "Deathly Ride",
    "{1}{B}",
    "Sorcery — Adventure",
    "Return target creature card from your graveyard to your hand. (Then exile this card. You may cast the creature later from exile.)"
  ]

def feralEncounter : CardDef :=
  fromOracle [
    "Feral Encounter",
    "{G}{G}",
    "Sorcery",
    "Look at the top five cards of your library. You may exile a creature card from among them. Put the rest on the bottom of your library in a random order. You may cast the exiled card this turn. At the beginning of the next combat phase this turn, target creature you control deals damage equal to its power to up to one target creature you don't control."
  ]

def ferociousWerefox : CardDef :=
  fromOracle [
    "Ferocious Werefox",
    "{3}{G}",
    "Creature — Elf Fox Warrior",
    "4/3",
    "Trample",
    "//ADV//",
    "Guard Change",
    "{1}{G}",
    "Instant — Adventure",
    "Create a Monster Role token attached to target creature you control. (Enchanted creature gets +1/+1 and has trample.)"
  ]

def flickACoin : CardDef :=
  fromOracle [
    "Flick a Coin",
    "{2}{R}",
    "Instant",
    "Flick a Coin deals 1 damage to any target. You create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Draw a card."
  ]

def foodComa : CardDef :=
  fromOracle [
    "Food Coma",
    "{3}{W}",
    "Enchantment",
    "When this enchantment enters, exile target creature an opponent controls until this enchantment leaves the battlefield. Create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def foodFight : CardDef :=
  fromOracle [
    "Food Fight",
    "{1}{R}",
    "Enchantment",
    "Artifacts you control have \"{2}, Sacrifice this artifact: It deals damage to any target equal to 1 plus the number of permanents named Food Fight you control.\""
  ]

def franticFirebolt : CardDef :=
  fromOracle [
    "Frantic Firebolt",
    "{2}{R}",
    "Instant",
    "Frantic Firebolt deals X damage to target creature, where X is 2 plus the number of cards in your graveyard that are instant cards, sorcery cards, and/or have an Adventure."
  ]

def freezeInPlace : CardDef :=
  fromOracle [
    "Freeze in Place",
    "{1}{U}",
    "Sorcery",
    "Tap target creature an opponent controls and put three stun counters on it. Scry 2. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def frolickingFamiliar : CardDef :=
  fromOracle [
    "Frolicking Familiar",
    "{2}{U}",
    "Creature — Otter Wizard",
    "2/2",
    "Flying",
    "Whenever you cast an instant or sorcery spell, this creature gets +1/+1 until end of turn.",
    "//ADV//",
    "Blow Off Steam",
    "{R}",
    "Instant — Adventure",
    "Blow Off Steam deals 1 damage to any target. (Then exile this card. You may cast the creature later from exile.)"
  ]

def frostbridgeGuard : CardDef :=
  fromOracle [
    "Frostbridge Guard",
    "{1}{W}",
    "Creature — Elemental Soldier",
    "2/2",
    "{2}{W}, {T}: Tap target creature."
  ]

def gadwicksFirstDuel : CardDef :=
  fromOracle [
    "Gadwick's First Duel",
    "{1}{U}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Create a Cursed Role token attached to up to one target creature. (If you control another Role on it, put that one into the graveyard. Enchanted creature is 1/1.)",
    "II — Scry 2.",
    "III — When you next cast an instant or sorcery spell with mana value 3 or less this turn, copy that spell. You may choose new targets for the copy."
  ]

def gallantPieWielder : CardDef :=
  fromOracle [
    "Gallant Pie-Wielder",
    "{2}{W}",
    "Creature — Dwarf Knight",
    "2/3",
    "First strike",
    "Celebration — This creature has double strike as long as two or more nonland permanents entered the battlefield under your control this turn."
  ]

def galvanicGiant : CardDef :=
  fromOracle [
    "Galvanic Giant",
    "{3}{U}",
    "Creature — Giant Wizard",
    "3/3",
    "Whenever you cast a spell with mana value 5 or greater, tap target creature an opponent controls and put a stun counter on it.",
    "//ADV//",
    "Storm Reading",
    "{5}{U}{U}",
    "Instant — Adventure",
    "Draw four cards, then discard two cards. (Then exile this card. You may cast the creature later from exile.)"
  ]

def gingerbreadHunter : CardDef :=
  fromOracle [
    "Gingerbread Hunter",
    "{4}{G}",
    "Creature — Giant",
    "5/5",
    "When this creature enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "//ADV//",
    "Puny Snack",
    "{2}{B}",
    "Instant — Adventure",
    "Target creature gets -2/-2 until end of turn. (Then exile this card. You may cast the creature later from exile.)"
  ]

def glassCasket : CardDef :=
  fromOracle [
    "Glass Casket",
    "{1}{W}",
    "Artifact",
    "When this artifact enters, exile target creature an opponent controls with mana value 3 or less until this artifact leaves the battlefield."
  ]

def gnawingCrescendo : CardDef :=
  fromOracle [
    "Gnawing Crescendo",
    "{2}{R}",
    "Instant",
    "Creatures you control get +2/+0 until end of turn. Whenever a nontoken creature you control dies this turn, create a 1/1 black Rat creature token with \"This token can't block.\""
  ]

def grabbyGiant : CardDef :=
  fromOracle [
    "Grabby Giant",
    "{3}{R}",
    "Creature — Giant",
    "4/3",
    "Reach",
    "{2}{R}, Sacrifice an artifact or land: Draw a card.",
    "//ADV//",
    "That's Mine",
    "{1}{R}",
    "Instant — Adventure",
    "Create a Treasure token. (Then exile this card. You may cast the creature later from exile.)"
  ]

def gracefulTakedown : CardDef :=
  fromOracle [
    "Graceful Takedown",
    "{1}{G}",
    "Sorcery",
    "Any number of target enchanted creatures you control and up to one other target creature you control each deal damage equal to their power to target creature you don't control."
  ]

def grandBallGuest : CardDef :=
  fromOracle [
    "Grand Ball Guest",
    "{1}{R}",
    "Creature — Human Peasant",
    "2/2",
    "Celebration — This creature gets +1/+1 and has trample as long as two or more nonland permanents entered the battlefield under your control this turn."
  ]

def gretaSweettoothScourge : CardDef :=
  fromOracle [
    "Greta, Sweettooth Scourge",
    "{1}{B}{G}",
    "Legendary Creature — Human Warrior",
    "3/3",
    "When Greta enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "{G}, Sacrifice a Food: Put a +1/+1 counter on target creature. Activate only as a sorcery.",
    "{1}{B}, Sacrifice a Food: You draw a card and you lose 1 life."
  ]

def gruffTriplets : CardDef :=
  fromOracle [
    "Gruff Triplets",
    "{3}{G}{G}{G}",
    "Creature — Satyr Warrior",
    "3/3",
    "Trample",
    "When this creature enters, if it isn't a token, create two tokens that are copies of it.",
    "When this creature dies, put a number of +1/+1 counters equal to its power on each creature you control named Gruff Triplets."
  ]

def gumdropPoisoner : CardDef :=
  fromOracle [
    "Gumdrop Poisoner",
    "{2}{B}",
    "Creature — Human Warlock",
    "3/2",
    "Lifelink",
    "When this creature enters, up to one target creature gets -X/-X until end of turn, where X is the amount of life you gained this turn.",
    "//ADV//",
    "Tempt with Treats",
    "{B}",
    "Instant — Adventure",
    "Create a Food token. (Then exile this card. You may cast the creature later from exile.)"
  ]

def hamletGlutton : CardDef :=
  fromOracle [
    "Hamlet Glutton",
    "{5}{G}{G}",
    "Creature — Giant",
    "6/6",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "This spell costs {2} less to cast if it's bargained.",
    "Trample",
    "When this creature enters, you gain 3 life."
  ]

def harriedSpearguard : CardDef :=
  fromOracle [
    "Harried Spearguard",
    "{R}",
    "Creature — Human Soldier",
    "1/1",
    "Haste",
    "When this creature dies, create a 1/1 black Rat creature token with \"This token can't block.\""
  ]

def heartflameDuelist : CardDef :=
  fromOracle [
    "Heartflame Duelist",
    "{1}{W}",
    "Creature — Human Knight",
    "3/1",
    "Instant and sorcery spells you control have lifelink.",
    "//ADV//",
    "Heartflame Slash",
    "{2}{R}",
    "Instant — Adventure",
    "Heartflame Slash deals 3 damage to any target. (Then exile this card. You may cast the creature later from exile.)"
  ]

def hearthElemental : CardDef :=
  fromOracle [
    "Hearth Elemental",
    "{5}{R}",
    "Creature — Elemental",
    "4/5",
    "This spell costs {X} less to cast, where X is the number of cards in your graveyard that are instant cards, sorcery cards, and/or have an Adventure.",
    "//ADV//",
    "Stoke Genius",
    "{1}{R}",
    "Sorcery — Adventure",
    "Discard your hand, then draw two cards. (Then exile this card. You may cast the creature later from exile.)"
  ]

def highFaeNegotiator : CardDef :=
  fromOracle [
    "High Fae Negotiator",
    "{3}{B}{B}",
    "Creature — Faerie Warlock",
    "3/5",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "Flying",
    "When this creature enters, if it was bargained, each opponent loses 3 life and you gain 3 life."
  ]

def hollowScavenger : CardDef :=
  fromOracle [
    "Hollow Scavenger",
    "{2}{G}",
    "Creature — Wolf",
    "3/2",
    "{1}, Sacrifice a Food: This creature gets +2/+2 until end of turn. Activate only once each turn.",
    "//ADV//",
    "Bakery Raid",
    "{G}",
    "Sorcery — Adventure",
    "Create a Food token. (Then exile this card. You may cast the creature later from exile.)"
  ]

def hopefulVigil : CardDef :=
  fromOracle [
    "Hopeful Vigil",
    "{1}{W}",
    "Enchantment",
    "When this enchantment enters, create a 2/2 white Knight creature token with vigilance.",
    "When this enchantment is put into a graveyard from the battlefield, scry 2.",
    "{2}{W}: Sacrifice this enchantment."
  ]

def hopelessNightmare : CardDef :=
  fromOracle [
    "Hopeless Nightmare",
    "{B}",
    "Enchantment",
    "When this enchantment enters, each opponent discards a card and loses 2 life.",
    "When this enchantment is put into a graveyard from the battlefield, scry 2.",
    "{2}{B}: Sacrifice this enchantment."
  ]

def hornedLochWhale : CardDef :=
  fromOracle [
    "Horned Loch-Whale",
    "{4}{U}{U}",
    "Creature — Whale",
    "6/6",
    "Flash",
    "Ward {2}",
    "This creature enters tapped unless it's your turn.",
    "//ADV//",
    "Lagoon Breach",
    "{1}{U}",
    "Instant — Adventure",
    "The owner of target attacking creature you don't control puts it on their choice of the top or bottom of their library."
  ]

def howlingGalefang : CardDef :=
  fromOracle [
    "Howling Galefang",
    "{2}{G}{G}",
    "Creature — Beast",
    "4/4",
    "Vigilance",
    "This creature has haste as long as you own a card in exile that has an Adventure."
  ]

def hyldaOfTheIcyCrown : CardDef :=
  fromOracle [
    "Hylda of the Icy Crown",
    "{2}{W}{U}",
    "Legendary Creature — Human Warlock",
    "3/4",
    "Whenever you tap an untapped creature an opponent controls, you may pay {1}. When you do, choose one —",
    "• Create a 4/4 white and blue Elemental creature token.",
    "• Put a +1/+1 counter on each creature you control.",
    "• Scry 2, then draw a card."
  ]

def hyldasCrownOfWinter : CardDef :=
  fromOracle [
    "Hylda's Crown of Winter",
    "{3}",
    "Legendary Artifact",
    "{1}, {T}: Tap target creature. This ability costs {1} less to activate during your turn.",
    "{3}, Sacrifice Hylda's Crown of Winter: Draw a card for each tapped creature your opponents control."
  ]

def iceOut : CardDef :=
  fromOracle [
    "Ice Out",
    "{1}{U}{U}",
    "Instant",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "This spell costs {1} less to cast if it's bargained.",
    "Counter target spell."
  ]

def icewroughtSentry : CardDef :=
  fromOracle [
    "Icewrought Sentry",
    "{2}{U}",
    "Creature — Elemental Soldier",
    "2/3",
    "Vigilance",
    "Whenever this creature attacks, you may pay {1}{U}. When you do, tap target creature an opponent controls.",
    "Whenever you tap an untapped creature an opponent controls, this creature gets +2/+1 until end of turn."
  ]

def imodanesRecruiter : CardDef :=
  fromOracle [
    "Imodane's Recruiter",
    "{2}{R}",
    "Creature — Human Knight",
    "2/2",
    "When this creature enters, creatures you control get +1/+0 and gain haste until end of turn.",
    "//ADV//",
    "Train Troops",
    "{4}{W}",
    "Sorcery — Adventure",
    "Create two 2/2 white Knight creature tokens with vigilance. (Then exile this card. You may cast the creature later from exile.)"
  ]

def imodaneThePyrohammer : CardDef :=
  fromOracle [
    "Imodane, the Pyrohammer",
    "{2}{R}{R}",
    "Legendary Creature — Human Knight",
    "4/4",
    "Whenever an instant or sorcery spell you control that targets only a single creature deals damage to that creature, Imodane deals that much damage to each opponent."
  ]

def intoTheFaeCourt : CardDef :=
  fromOracle [
    "Into the Fae Court",
    "{3}{U}{U}",
    "Sorcery",
    "Draw three cards. Create a 1/1 blue Faerie creature token with flying and \"This token can block only creatures with flying.\""
  ]

def intrepidTrufflesnout : CardDef :=
  fromOracle [
    "Intrepid Trufflesnout",
    "{1}{G}",
    "Creature — Boar",
    "3/1",
    "Whenever this creature attacks alone, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "//ADV//",
    "Go Hog Wild",
    "{1}{G}",
    "Instant — Adventure",
    "Target creature gets +2/+2 until end of turn. (Then exile this card. You may cast the creature later from exile.)"
  ]

def johannsStopgap : CardDef :=
  fromOracle [
    "Johann's Stopgap",
    "{3}{U}",
    "Sorcery",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "This spell costs {2} less to cast if it's bargained.",
    "Return target nonland permanent to its owner's hand. Draw a card."
  ]

def johannApprenticeSorcerer : CardDef :=
  fromOracle [
    "Johann, Apprentice Sorcerer",
    "{2}{U}{R}",
    "Legendary Creature — Human Wizard Sorcerer",
    "2/5",
    "You may look at the top card of your library any time.",
    "Once each turn, you may cast an instant or sorcery spell from the top of your library. (You still pay its costs. Timing rules still apply.)"
  ]

def kellansLightblades : CardDef :=
  fromOracle [
    "Kellan's Lightblades",
    "{1}{W}",
    "Instant",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "Kellan's Lightblades deals 3 damage to target attacking or blocking creature. If this spell was bargained, destroy that creature instead."
  ]

def kellanTheFaeBlooded : CardDef :=
  fromOracle [
    "Kellan, the Fae-Blooded",
    "{2}{R}",
    "Legendary Creature — Human Faerie",
    "2/2",
    "Double strike",
    "Other creatures you control get +1/+0 for each Aura and Equipment attached to Kellan.",
    "//ADV//",
    "Birthright Boon",
    "{1}{W}",
    "Sorcery — Adventure",
    "Search your library for an Aura or Equipment card, reveal it, put it into your hand, then shuffle."
  ]

def kindledHeroism : CardDef :=
  fromOracle [
    "Kindled Heroism",
    "{R}",
    "Instant",
    "Target creature gets +1/+0 and gains first strike until end of turn. Scry 1."
  ]

def knightOfDoves : CardDef :=
  fromOracle [
    "Knight of Doves",
    "{2}{W}",
    "Creature — Human Knight",
    "1/3",
    "Whenever an enchantment you control is put into a graveyard from the battlefield, create a 1/1 white Bird creature token with flying."
  ]

def korvoldAndTheNobleThief : CardDef :=
  fromOracle [
    "Korvold and the Noble Thief",
    "{3}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II — Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "III — Exile the top three cards of target opponent's library. You may play those cards this turn."
  ]

def ladyOfLaughter : CardDef :=
  fromOracle [
    "Lady of Laughter",
    "{3}{W}{W}",
    "Creature — Faerie Noble",
    "4/5",
    "Flying",
    "Celebration — At the beginning of your end step, if two or more nonland permanents entered the battlefield under your control this turn, draw a card."
  ]

def leapingAmbush : CardDef :=
  fromOracle [
    "Leaping Ambush",
    "{G}",
    "Instant",
    "Target creature gets +1/+3 and gains reach until end of turn. Untap it."
  ]

def lichKnightsConquest : CardDef :=
  fromOracle [
    "Lich-Knights' Conquest",
    "{4}{B}",
    "Sorcery",
    "Sacrifice any number of artifacts, enchantments, and/or tokens. Return that many creature cards from your graveyard to the battlefield."
  ]

def likenessLooter : CardDef :=
  fromOracle [
    "Likeness Looter",
    "{U}{B}",
    "Creature — Faerie Shapeshifter",
    "1/1",
    "Flying",
    "{T}: Draw a card, then discard a card.",
    "{X}: This creature becomes a copy of target creature card in your graveyard with mana value X, except it has flying and this ability. Activate only as a sorcery."
  ]

def livingLectern : CardDef :=
  fromOracle [
    "Living Lectern",
    "{1}{U}",
    "Artifact Creature — Construct",
    "0/4",
    "{1}, Sacrifice this creature: Draw a card. Create a Sorcerer Role token attached to up to one other target creature you control. Activate only as a sorcery. (If you control another Role on it, put that one into the graveyard. Enchanted creature gets +1/+1 and has \"Whenever this creature attacks, scry 1.\")"
  ]

def lordSkittersBlessing : CardDef :=
  fromOracle [
    "Lord Skitter's Blessing",
    "{1}{B}",
    "Enchantment",
    "When this enchantment enters, create a Wicked Role token attached to target creature you control. (Enchanted creature gets +1/+1. When this token is put into a graveyard, each opponent loses 1 life.)",
    "At the beginning of your draw step, if you control an enchanted creature, you lose 1 life and you draw an additional card."
  ]

def lordSkittersButcher : CardDef :=
  fromOracle [
    "Lord Skitter's Butcher",
    "{2}{B}",
    "Creature — Rat Peasant",
    "2/3",
    "When this creature enters, choose one —",
    "• Create a 1/1 black Rat creature token with \"This token can't block.\"",
    "• You may sacrifice another creature. If you do, scry 2, then draw a card.",
    "• Creatures you control gain menace until end of turn."
  ]

def malevolentWitchkite : CardDef :=
  fromOracle [
    "Malevolent Witchkite",
    "{4}{B}{B}",
    "Creature — Dragon Warlock",
    "5/4",
    "Flying",
    "When this creature enters, sacrifice any number of artifacts, enchantments, and/or tokens, then draw that many cards."
  ]

def merfolkCoralsmith : CardDef :=
  fromOracle [
    "Merfolk Coralsmith",
    "{2}{U}",
    "Creature — Merfolk",
    "2/3",
    "{1}: This creature gets +1/-1 until end of turn.",
    "When this creature dies, scry 2."
  ]

def merryBards : CardDef :=
  fromOracle [
    "Merry Bards",
    "{2}{R}",
    "Creature — Human Bard",
    "3/2",
    "When this creature enters, you may pay {1}. When you do, create a Young Hero Role token attached to target creature you control. (If you control another Role on it, put that one into the graveyard. Enchanted creature has \"Whenever this creature attacks, if its toughness is 3 or less, put a +1/+1 counter on it.\")"
  ]

def minecartDaredevil : CardDef :=
  fromOracle [
    "Minecart Daredevil",
    "{2}{R}",
    "Creature — Dwarf Knight",
    "4/2",
    "//ADV//",
    "Ride the Rails",
    "{1}{R}",
    "Instant — Adventure",
    "Target creature gets +2/+1 until end of turn. (Then exile this card. You may cast the creature later from exile.)"
  ]

def mintstrosity : CardDef :=
  fromOracle [
    "Mintstrosity",
    "{1}{B}",
    "Creature — Horror",
    "3/1",
    "When this creature dies, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def misleadingMotes : CardDef :=
  fromOracle [
    "Misleading Motes",
    "{3}{U}",
    "Instant",
    "Target creature's owner puts it on their choice of the top or bottom of their library."
  ]

def momentOfValor : CardDef :=
  fromOracle [
    "Moment of Valor",
    "{2}{W}",
    "Instant",
    "Choose one —",
    "• Untap target creature. It gets +1/+0 and gains indestructible until end of turn.",
    "• Destroy target creature with power 4 or greater."
  ]

def mosswoodDreadknight : CardDef :=
  fromOracle [
    "Mosswood Dreadknight",
    "{1}{G}",
    "Creature — Human Knight",
    "3/2",
    "Trample",
    "When this creature dies, you may cast it from your graveyard as an Adventure until the end of your next turn.",
    "//ADV//",
    "Dread Whispers",
    "{1}{B}",
    "Sorcery — Adventure",
    "You draw a card and you lose 1 life. (Then exile this card. You may cast the creature later from exile.)"
  ]

def nevaStalkedByNightmares : CardDef :=
  fromOracle [
    "Neva, Stalked by Nightmares",
    "{2}{W}{B}",
    "Legendary Creature — Human Noble",
    "2/2",
    "Menace",
    "When Neva enters, return target creature or enchantment card from your graveyard to your hand.",
    "Whenever an enchantment you control is put into a graveyard from the battlefield, put a +1/+1 counter on Neva, then scry 1."
  ]

def nightOfTheSweetsRevenge : CardDef :=
  fromOracle [
    "Night of the Sweets' Revenge",
    "{3}{G}",
    "Enchantment",
    "When this enchantment enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Foods you control have \"{T}: Add {G}.\"",
    "{5}{G}{G}, Sacrifice this enchantment: Creatures you control get +X/+X until end of turn, where X is the number of Foods you control. Activate only as a sorcery."
  ]

def notDeadAfterAll : CardDef :=
  fromOracle [
    "Not Dead After All",
    "{B}",
    "Instant",
    "Until end of turn, target creature you control gains \"When this creature dies, return it to the battlefield tapped under its owner's control, then create a Wicked Role token attached to it.\" (Enchanted creature gets +1/+1. When this token is put into a graveyard, each opponent loses 1 life.)"
  ]

def obyrasAttendants : CardDef :=
  fromOracle [
    "Obyra's Attendants",
    "{4}{U}",
    "Creature — Faerie Wizard",
    "3/4",
    "Flying",
    "//ADV//",
    "Desperate Parry",
    "{1}{U}",
    "Instant — Adventure",
    "Target creature gets -4/-0 until end of turn. (Then exile this card. You may cast the creature later from exile.)"
  ]

def obyraDreamingDuelist : CardDef :=
  fromOracle [
    "Obyra, Dreaming Duelist",
    "{U}{B}",
    "Legendary Creature — Faerie Warrior",
    "2/2",
    "Flash",
    "Flying",
    "Whenever another Faerie you control enters, each opponent loses 1 life."
  ]

def ogreChitterlord : CardDef :=
  fromOracle [
    "Ogre Chitterlord",
    "{4}{R}{R}",
    "Creature — Ogre Warrior",
    "6/5",
    "Menace",
    "Whenever this creature enters or attacks, create two 1/1 black Rat creature tokens with \"This token can't block.\" Then if you control five or more Rats, each Rat you control gets +2/+0 until end of turn."
  ]

def oldFlitterfang : CardDef :=
  fromOracle [
    "Old Flitterfang",
    "{4}{B}",
    "Legendary Creature — Rat Faerie",
    "3/4",
    "Flying",
    "At the beginning of each end step, if a creature died this turn, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "{2}{B}, Sacrifice another creature or artifact: Old Flitterfang gets +2/+2 until end of turn."
  ]

def pestsOfHonor : CardDef :=
  fromOracle [
    "Pests of Honor",
    "{2}{W}",
    "Creature — Mouse",
    "2/2",
    "Celebration — At the beginning of combat on your turn, if two or more nonland permanents entered the battlefield under your control this turn, put a +1/+1 counter on this creature."
  ]

def picklockPrankster : CardDef :=
  fromOracle [
    "Picklock Prankster",
    "{1}{U}",
    "Creature — Faerie Rogue",
    "1/3",
    "Flying, vigilance",
    "//ADV//",
    "Free the Fae",
    "{1}{U}",
    "Instant — Adventure",
    "Mill four cards. Then put an instant, sorcery, or Faerie card from among the milled cards into your hand."
  ]

def picnicRuiner : CardDef :=
  fromOracle [
    "Picnic Ruiner",
    "{1}{R}",
    "Creature — Goblin Rogue",
    "2/2",
    "Whenever this creature attacks while you control a creature with power 4 or greater, this creature gains double strike until end of turn.",
    "//ADV//",
    "Stolen Goodies",
    "{3}{G}",
    "Sorcery — Adventure",
    "Distribute three +1/+1 counters among any number of target creatures you control."
  ]

def plungeIntoWinter : CardDef :=
  fromOracle [
    "Plunge into Winter",
    "{1}{W}",
    "Instant",
    "Tap up to one target creature. Scry 1, then draw a card."
  ]

def pollenShieldHare : CardDef :=
  fromOracle [
    "Pollen-Shield Hare",
    "{1}{W}",
    "Creature — Rabbit",
    "2/2",
    "Creature tokens you control get +1/+1.",
    "//ADV//",
    "Hare Raising",
    "{G}",
    "Sorcery — Adventure",
    "Target creature you control gains vigilance and gets +X/+X until end of turn, where X is the number of creatures you control."
  ]

def protectiveParents : CardDef :=
  fromOracle [
    "Protective Parents",
    "{2}{W}",
    "Creature — Human Peasant",
    "3/2",
    "When this creature dies, create a Young Hero Role token attached to up to one target creature you control. (If you control another Role on it, put that one into the graveyard. Enchanted creature has \"Whenever this creature attacks, if its toughness is 3 or less, put a +1/+1 counter on it.\")"
  ]

def provisionsMerchant : CardDef :=
  fromOracle [
    "Provisions Merchant",
    "{2}{G}{G}",
    "Creature — Beast Peasant",
    "3/3",
    "When this creature enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Whenever this creature attacks, you may sacrifice a Food. If you do, attacking creatures get +1/+1 and gain trample until end of turn."
  ]

def questingDruid : CardDef :=
  fromOracle [
    "Questing Druid",
    "{1}{G}",
    "Creature — Human Druid",
    "1/1",
    "Whenever you cast a spell that's white, blue, black, or red, put a +1/+1 counter on this creature.",
    "//ADV//",
    "Seek the Beast",
    "{1}{R}",
    "Instant — Adventure",
    "Exile the top two cards of your library. Until your next end step, you may play those cards."
  ]

def ragingBattleMouse : CardDef :=
  fromOracle [
    "Raging Battle Mouse",
    "{1}{R}",
    "Creature — Mouse",
    "2/1",
    "The second spell you cast each turn costs {1} less to cast.",
    "Celebration — At the beginning of combat on your turn, if two or more nonland permanents entered the battlefield under your control this turn, target creature you control gets +1/+1 until end of turn."
  ]

def ranklesPrank : CardDef :=
  fromOracle [
    "Rankle's Prank",
    "{2}{B}{B}",
    "Sorcery",
    "Choose one or more —",
    "• Each player discards two cards.",
    "• Each player loses 4 life.",
    "• Each player sacrifices two creatures of their choice."
  ]

def ratOut : CardDef :=
  fromOracle [
    "Rat Out",
    "{B}",
    "Instant",
    "Up to one target creature gets -1/-1 until end of turn. You create a 1/1 black Rat creature token with \"This token can't block.\""
  ]

def ratcatcherTrainee : CardDef :=
  fromOracle [
    "Ratcatcher Trainee",
    "{1}{R}",
    "Creature — Human Peasant",
    "2/1",
    "During your turn, this creature has first strike.",
    "//ADV//",
    "Pest Problem",
    "{2}{R}",
    "Instant — Adventure",
    "Create two 1/1 black Rat creature tokens with \"This token can't block.\" (Then exile this card. You may cast the creature later from exile.)"
  ]

def realmScorcherHellkite : CardDef :=
  fromOracle [
    "Realm-Scorcher Hellkite",
    "{4}{R}{R}",
    "Creature — Dragon",
    "4/6",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "Flying, haste",
    "When this creature enters, if it was bargained, add four mana in any combination of colors.",
    "{1}{R}: This creature deals 1 damage to any target."
  ]

def redcapThief : CardDef :=
  fromOracle [
    "Redcap Thief",
    "{2}{R}",
    "Creature — Goblin Rogue",
    "2/3",
    "When this creature enters, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def redtoothGenealogist : CardDef :=
  fromOracle [
    "Redtooth Genealogist",
    "{2}{G}",
    "Creature — Elf Advisor",
    "2/3",
    "When this creature enters, create a Royal Role token attached to another target creature you control. (If you control another Role on it, put that one into the graveyard. Enchanted creature gets +1/+1 and has ward {1}.)"
  ]

def redtoothVanguard : CardDef :=
  fromOracle [
    "Redtooth Vanguard",
    "{1}{G}",
    "Creature — Elf Warrior",
    "3/1",
    "Trample",
    "Whenever an enchantment you control enters, you may pay {2}. If you do, return this card from your graveyard to your hand."
  ]

def regalBunnicorn : CardDef :=
  fromOracle [
    "Regal Bunnicorn",
    "{1}{W}",
    "Creature — Rabbit Unicorn",
    "*/*",
    "Regal Bunnicorn's power and toughness are each equal to the number of nonland permanents you control."
  ]

def restlessBivouac : CardDef :=
  fromOracle [
    "Restless Bivouac",
    "Land",
    "This land enters tapped.",
    "{T}: Add {R} or {W}.",
    "{1}{R}{W}: This land becomes a 2/2 red and white Ox creature until end of turn. It's still a land.",
    "Whenever this land attacks, put a +1/+1 counter on target creature you control."
  ]

def restlessCottage : CardDef :=
  fromOracle [
    "Restless Cottage",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B} or {G}.",
    "{2}{B}{G}: This land becomes a 4/4 black and green Horror creature until end of turn. It's still a land.",
    "Whenever this land attacks, create a Food token and exile up to one target card from a graveyard."
  ]

def restlessFortress : CardDef :=
  fromOracle [
    "Restless Fortress",
    "Land",
    "This land enters tapped.",
    "{T}: Add {W} or {B}.",
    "{2}{W}{B}: This land becomes a 1/4 white and black Nightmare creature until end of turn. It's still a land.",
    "Whenever this land attacks, defending player loses 2 life and you gain 2 life."
  ]

def restlessVinestalk : CardDef :=
  fromOracle [
    "Restless Vinestalk",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G} or {U}.",
    "{3}{G}{U}: Until end of turn, this land becomes a 5/5 green and blue Plant creature with trample. It's still a land.",
    "Whenever this land attacks, up to one other target creature has base power and toughness 3/3 until end of turn."
  ]

def returnTriumphant : CardDef :=
  fromOracle [
    "Return Triumphant",
    "{1}{W}",
    "Sorcery",
    "Return target creature card with mana value 3 or less from your graveyard to the battlefield. Create a Young Hero Role token attached to it. (Enchanted creature has \"Whenever this creature attacks, if its toughness is 3 or less, put a +1/+1 counter on it.\" If you put another Role on the creature later, put this one into the graveyard.)"
  ]

def returnFromTheWilds : CardDef :=
  fromOracle [
    "Return from the Wilds",
    "{2}{G}",
    "Sorcery",
    "Choose two —",
    "• Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.",
    "• Create a 1/1 white Human creature token.",
    "• Create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def rimefurReindeer : CardDef :=
  fromOracle [
    "Rimefur Reindeer",
    "{3}{W}",
    "Creature — Elk",
    "3/4",
    "Whenever an enchantment you control enters, tap target creature an opponent controls."
  ]

def rootriderFaun : CardDef :=
  fromOracle [
    "Rootrider Faun",
    "{1}{G}",
    "Creature — Satyr Scout",
    "1/3",
    "{T}: Add {G}.",
    "{1}, {T}: Add one mana of any color."
  ]

def rotisserieElemental : CardDef :=
  fromOracle [
    "Rotisserie Elemental",
    "{R}",
    "Creature — Elemental",
    "1/1",
    "Menace",
    "Whenever this creature deals combat damage to a player, put a skewer counter on this creature. Then you may sacrifice it. If you do, exile the top X cards of your library, where X is the number of skewer counters on this creature. You may play those cards this turn."
  ]

def rowansGrimSearch : CardDef :=
  fromOracle [
    "Rowan's Grim Search",
    "{2}{B}",
    "Instant",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "If this spell was bargained, look at the top four cards of your library, then put up to two of them back on top of your library in any order and the rest into your graveyard.",
    "You draw two cards and you lose 2 life."
  ]

def rowanScionOfWar : CardDef :=
  fromOracle [
    "Rowan, Scion of War",
    "{1}{B}{R}",
    "Legendary Creature — Human Wizard",
    "4/2",
    "Menace",
    "{T}: Spells you cast this turn that are black and/or red cost {X} less to cast, where X is the amount of life you lost this turn. Activate only as a sorcery."
  ]

def saviorOfTheSleeping : CardDef :=
  fromOracle [
    "Savior of the Sleeping",
    "{2}{W}",
    "Creature — Human Knight",
    "2/3",
    "Vigilance",
    "Whenever an enchantment you control is put into a graveyard from the battlefield, put a +1/+1 counter on this creature."
  ]

def scaldingViper : CardDef :=
  fromOracle [
    "Scalding Viper",
    "{1}{R}",
    "Creature — Elemental Snake",
    "2/1",
    "Whenever an opponent casts a spell with mana value 3 or less, this creature deals 1 damage to that player.",
    "//ADV//",
    "Steam Clean",
    "{1}{U}",
    "Sorcery — Adventure",
    "Return target nonland permanent to its owner's hand. (Then exile this card. You may cast the creature later from exile.)"
  ]

def scarecrowGuide : CardDef :=
  fromOracle [
    "Scarecrow Guide",
    "{2}",
    "Artifact Creature — Scarecrow",
    "2/1",
    "Reach",
    "{1}: Add one mana of any color. Activate only once each turn."
  ]

def screamPuff : CardDef :=
  fromOracle [
    "Scream Puff",
    "{4}{B}",
    "Creature — Horror",
    "4/5",
    "Deathtouch",
    "Whenever this creature deals combat damage to a player, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def sentinelOfLostLore : CardDef :=
  fromOracle [
    "Sentinel of Lost Lore",
    "{1}{G}{G}",
    "Creature — Elf Knight",
    "3/4",
    "When this creature enters, choose one or more —",
    "• Return target card you own in exile that has an Adventure to your hand.",
    "• Put target card you don't own in exile that has an Adventure on the bottom of its owner's library.",
    "• Exile target player's graveyard."
  ]

def sharaeOfNumbingDepths : CardDef :=
  fromOracle [
    "Sharae of Numbing Depths",
    "{2}{W}{U}",
    "Legendary Creature — Merfolk Wizard",
    "2/3",
    "When Sharae enters, tap target creature an opponent controls and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Whenever you tap one or more untapped creatures your opponents control, draw a card. This ability triggers only once each turn."
  ]

def shatterTheOath : CardDef :=
  fromOracle [
    "Shatter the Oath",
    "{3}{B}{B}",
    "Sorcery",
    "Destroy target creature or enchantment. Create a Wicked Role token attached to up to one target creature you control. (If you control another Role on it, put that one into the graveyard. Enchanted creature gets +1/+1. When this token is put into a graveyard, each opponent loses 1 life.)"
  ]

def shroudedShepherd : CardDef :=
  fromOracle [
    "Shrouded Shepherd",
    "{1}{W}",
    "Creature — Spirit Warrior",
    "2/2",
    "When this creature enters, target creature you control gets +2/+2 until end of turn.",
    "//ADV//",
    "Cleave Shadows",
    "{1}{B}",
    "Sorcery — Adventure",
    "Creatures your opponents control get -1/-1 until end of turn. (Then exile this card. You may cast the creature later from exile.)"
  ]

def skewerSlinger : CardDef :=
  fromOracle [
    "Skewer Slinger",
    "{1}{R}",
    "Creature — Dwarf Knight",
    "1/3",
    "Reach",
    "Whenever this creature blocks or becomes blocked by a creature, this creature deals 1 damage to that creature."
  ]

def skybeastTracker : CardDef :=
  fromOracle [
    "Skybeast Tracker",
    "{3}{G}",
    "Creature — Giant Archer",
    "2/4",
    "Reach",
    "Whenever you cast a spell with mana value 5 or greater, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def sleepCursedFaerie : CardDef :=
  fromOracle [
    "Sleep-Cursed Faerie",
    "{U}",
    "Creature — Faerie Wizard",
    "3/3",
    "Flying, ward {2}",
    "This creature enters tapped with three stun counters on it. (If it would become untapped, remove a stun counter from it instead.)",
    "{1}{U}: Untap this creature."
  ]

def slumberingKeepguard : CardDef :=
  fromOracle [
    "Slumbering Keepguard",
    "{W}",
    "Creature — Human Knight",
    "1/1",
    "Whenever an enchantment you control enters, scry 1.",
    "{2}{W}: This creature gets +1/+1 until end of turn for each enchantment you control."
  ]

def snaremasterSprite : CardDef :=
  fromOracle [
    "Snaremaster Sprite",
    "{U}",
    "Creature — Faerie Wizard",
    "1/1",
    "Flying",
    "When this creature enters, you may pay {2}. When you do, tap target creature an opponent controls and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def solitarySanctuary : CardDef :=
  fromOracle [
    "Solitary Sanctuary",
    "{2}{W}",
    "Enchantment",
    "When this enchantment enters, tap target creature an opponent controls and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Whenever you tap an untapped creature an opponent controls, put a +1/+1 counter on target creature you control."
  ]

def songOfTotentanz : CardDef :=
  fromOracle [
    "Song of Totentanz",
    "{X}{R}",
    "Sorcery",
    "Create X 1/1 black Rat creature tokens with \"This token can't block.\" Creatures you control gain haste until end of turn."
  ]

def specterOfMortality : CardDef :=
  fromOracle [
    "Specter of Mortality",
    "{3}{B}{B}",
    "Creature — Specter",
    "3/3",
    "Flying",
    "When this creature enters, you may exile one or more creature cards from your graveyard. When you do, each other creature gets -X/-X until end of turn, where X is the number of cards exiled this way."
  ]

def spellStutter : CardDef :=
  fromOracle [
    "Spell Stutter",
    "{1}{U}",
    "Instant",
    "Counter target spell unless its controller pays {2} plus an additional {1} for each Faerie you control."
  ]

def spellbookVendor : CardDef :=
  fromOracle [
    "Spellbook Vendor",
    "{1}{W}",
    "Creature — Human Peasant",
    "2/2",
    "Vigilance",
    "At the beginning of combat on your turn, you may pay {1}. When you do, create a Sorcerer Role token attached to target creature you control. (If you control another Role on it, put that one into the graveyard. Enchanted creature gets +1/+1 and has \"Whenever this creature attacks, scry 1.\")"
  ]

def spellscornCoven : CardDef :=
  fromOracle [
    "Spellscorn Coven",
    "{3}{B}",
    "Creature — Faerie Warlock",
    "2/3",
    "Flying",
    "When this creature enters, each opponent discards a card.",
    "//ADV//",
    "Take It Back",
    "{2}{U}",
    "Instant — Adventure",
    "Return target spell to its owner's hand. (Then exile this card. You may cast the creature later from exile.)"
  ]

def spiderFood : CardDef :=
  fromOracle [
    "Spider Food",
    "{2}{G}",
    "Sorcery",
    "Destroy up to one target artifact, enchantment, or creature with flying. Create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def spitefulHexmage : CardDef :=
  fromOracle [
    "Spiteful Hexmage",
    "{B}",
    "Creature — Human Warlock",
    "3/2",
    "When this creature enters, create a Cursed Role token attached to target creature you control. (If you control another Role on it, put that one into the graveyard. Enchanted creature is 1/1.)"
  ]

def splashySpellcaster : CardDef :=
  fromOracle [
    "Splashy Spellcaster",
    "{3}{U}",
    "Creature — Elemental Wizard",
    "2/4",
    "Whenever you cast an instant or sorcery spell, create a Sorcerer Role token attached to up to one other target creature you control. (If you control another Role on it, put that one into the graveyard. Enchanted creature gets +1/+1 and has \"Whenever this creature attacks, scry 1.\")"
  ]

def stingbladeAssassin : CardDef :=
  fromOracle [
    "Stingblade Assassin",
    "{3}{B}",
    "Creature — Faerie Assassin",
    "3/1",
    "Flash",
    "Flying",
    "When this creature enters, destroy target creature an opponent controls that was dealt damage this turn."
  ]

def stockpilingCelebrant : CardDef :=
  fromOracle [
    "Stockpiling Celebrant",
    "{2}{W}",
    "Creature — Dwarf Knight",
    "3/2",
    "When this creature enters, you may return another target nonland permanent you control to its owner's hand. If you do, scry 2."
  ]

def stonesplitterBolt : CardDef :=
  fromOracle [
    "Stonesplitter Bolt",
    "{X}{R}",
    "Instant",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "Stonesplitter Bolt deals X damage to target creature or planeswalker. If this spell was bargained, it deals twice X damage to that permanent instead."
  ]

def stormkeldProwler : CardDef :=
  fromOracle [
    "Stormkeld Prowler",
    "{1}{U}",
    "Creature — Human Rogue",
    "2/1",
    "Whenever you cast a spell with mana value 5 or greater, put two +1/+1 counters on this creature."
  ]

def stormkeldVanguard : CardDef :=
  fromOracle [
    "Stormkeld Vanguard",
    "{4}{G}{G}",
    "Creature — Giant Warrior",
    "6/7",
    "This creature can't be blocked by creatures with power 2 or less.",
    "//ADV//",
    "Bear Down",
    "{1}{G}",
    "Sorcery — Adventure",
    "Destroy target artifact or enchantment. (Then exile this card. You may cast the creature later from exile.)"
  ]

def storytellerPixie : CardDef :=
  fromOracle [
    "Storyteller Pixie",
    "{3}{U}",
    "Creature — Faerie Wizard",
    "3/3",
    "Flying",
    "Whenever you cast an Adventure spell, draw a card."
  ]

def succumbToTheCold : CardDef :=
  fromOracle [
    "Succumb to the Cold",
    "{2}{U}",
    "Instant",
    "Tap one or two target creatures an opponent controls. Put a stun counter on each of them. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def sugarRush : CardDef :=
  fromOracle [
    "Sugar Rush",
    "{1}{B}",
    "Instant",
    "Target creature gets +3/+0 until end of turn.",
    "Draw a card."
  ]

def sweettoothWitch : CardDef :=
  fromOracle [
    "Sweettooth Witch",
    "{2}{B}",
    "Creature — Human Warlock",
    "3/2",
    "When this creature enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "{2}, Sacrifice a Food: Target player loses 2 life."
  ]

def syrArmontTheRedeemer : CardDef :=
  fromOracle [
    "Syr Armont, the Redeemer",
    "{3}{G}{W}",
    "Legendary Creature — Human Knight",
    "4/4",
    "When Syr Armont enters, create a Monster Role token attached to another target creature you control. (If you control another Role on it, put that one into the graveyard. Enchanted creature gets +1/+1 and has trample.)",
    "Enchanted creatures you control get +1/+1."
  ]

def syrGingerTheMealEnder : CardDef :=
  fromOracle [
    "Syr Ginger, the Meal Ender",
    "{2}",
    "Legendary Artifact Creature — Food Knight",
    "3/1",
    "Syr Ginger has trample, hexproof, and haste as long as an opponent controls a planeswalker.",
    "Whenever another artifact you control is put into a graveyard from the battlefield, put a +1/+1 counter on Syr Ginger and scry 1.",
    "{2}, {T}, Sacrifice Syr Ginger: You gain life equal to its power."
  ]

def takenByNightmares : CardDef :=
  fromOracle [
    "Taken by Nightmares",
    "{2}{B}{B}",
    "Instant",
    "Exile target creature. If you control an enchantment, scry 2."
  ]

def talionsMessenger : CardDef :=
  fromOracle [
    "Talion's Messenger",
    "{2}{U}",
    "Creature — Faerie Noble",
    "1/3",
    "Flying",
    "Whenever you attack with one or more Faeries, draw a card, then discard a card. When you discard a card this way, put a +1/+1 counter on target Faerie you control."
  ]

def talionTheKindlyLord : CardDef :=
  fromOracle [
    "Talion, the Kindly Lord",
    "{2}{U}{B}",
    "Legendary Creature — Faerie Noble",
    "3/4",
    "Flying",
    "As Talion enters, choose a number between 1 and 10.",
    "Whenever an opponent casts a spell with mana value, power, or toughness equal to the chosen number, that player loses 2 life and you draw a card."
  ]

def tangledColony : CardDef :=
  fromOracle [
    "Tangled Colony",
    "{1}{B}",
    "Creature — Rat",
    "3/2",
    "This creature can't block.",
    "When this creature dies, create X 1/1 black Rat creature tokens with \"This token can't block,\" where X is the amount of damage dealt to it this turn."
  ]

def tanglespanLookout : CardDef :=
  fromOracle [
    "Tanglespan Lookout",
    "{2}{G}",
    "Creature — Satyr",
    "2/3",
    "Whenever an Aura you control enters, draw a card."
  ]

def tatteredRatter : CardDef :=
  fromOracle [
    "Tattered Ratter",
    "{1}{R}",
    "Creature — Human Peasant",
    "2/2",
    "Whenever a Rat you control becomes blocked, it gets +2/+0 until end of turn."
  ]

def tempestHart : CardDef :=
  fromOracle [
    "Tempest Hart",
    "{3}{G}",
    "Creature — Elemental Elk",
    "3/4",
    "Trample",
    "Whenever you cast a spell with mana value 5 or greater, put a +1/+1 counter on this creature.",
    "//ADV//",
    "Scan the Clouds",
    "{1}{U}",
    "Instant — Adventure",
    "Draw two cards, then discard two cards. (Then exile this card. You may cast the creature later from exile.)"
  ]

def tenaciousTomeseeker : CardDef :=
  fromOracle [
    "Tenacious Tomeseeker",
    "{2}{U}",
    "Creature — Human Knight",
    "3/2",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "When this creature enters, if it was bargained, return target instant or sorcery card from your graveyard to your hand."
  ]

def territorialWitchstalker : CardDef :=
  fromOracle [
    "Territorial Witchstalker",
    "{1}{G}",
    "Creature — Wolf",
    "2/3",
    "Defender",
    "At the beginning of combat on your turn, if you control a creature with power 4 or greater, this creature gets +1/+0 until end of turn and can attack this turn as though it didn't have defender."
  ]

def theApprenticesFolly : CardDef :=
  fromOracle [
    "The Apprentice's Folly",
    "{2}{U}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II — Choose target nontoken creature you control that doesn't have the same name as a token you control. Create a token that's a copy of it, except it isn't legendary, is a Reflection in addition to its other types, and has haste.",
    "III — Sacrifice all Reflections you control."
  ]

def theEnd : CardDef :=
  fromOracle [
    "The End",
    "{2}{B}{B}",
    "Instant",
    "This spell costs {2} less to cast if your life total is 5 or less.",
    "Exile target creature or planeswalker. Search its controller's graveyard, hand, and library for any number of cards with the same name as that permanent and exile them. That player shuffles, then draws a card for each card exiled from their hand this way."
  ]

def theHuntsmansRedemption : CardDef :=
  fromOracle [
    "The Huntsman's Redemption",
    "{2}{G}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Create a 3/3 green Beast creature token.",
    "II — You may sacrifice a creature. If you do, search your library for a creature or basic land card, reveal it, put it into your hand, then shuffle.",
    "III — Up to two target creatures each get +2/+2 and gain trample until end of turn."
  ]

def theIrencrag : CardDef :=
  fromOracle [
    "The Irencrag",
    "{2}",
    "Legendary Artifact",
    "{T}: Add {C}.",
    "Whenever a legendary creature you control enters, you may have The Irencrag become a legendary Equipment artifact named Everflame, Heroes' Legacy. If you do, it gains equip {3} and \"Equipped creature gets +3/+3\" and loses all other abilities."
  ]

def thePrincessTakesFlight : CardDef :=
  fromOracle [
    "The Princess Takes Flight",
    "{2}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Exile up to one target creature.",
    "II — Target creature you control gets +2/+2 and gains flying until end of turn.",
    "III — Return the exiled card to the battlefield under its owner's control."
  ]

def theWitchsVanity : CardDef :=
  fromOracle [
    "The Witch's Vanity",
    "{1}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Destroy target creature an opponent controls with mana value 2 or less.",
    "II — Create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "III — Create a Wicked Role token attached to target creature you control."
  ]

def threadbindClique : CardDef :=
  fromOracle [
    "Threadbind Clique",
    "{3}{U}",
    "Creature — Faerie",
    "3/3",
    "Flying",
    "//ADV//",
    "Rip the Seams",
    "{2}{W}",
    "Instant — Adventure",
    "Destroy target tapped creature. (Then exile this card. You may cast the creature later from exile.)"
  ]

def threeBlindMice : CardDef :=
  fromOracle [
    "Three Blind Mice",
    "{2}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I — Create a 1/1 white Mouse creature token.",
    "II, III — Create a token that's a copy of target token you control.",
    "IV — Creatures you control get +1/+1 and gain vigilance until end of turn."
  ]

def threeBowlsOfPorridge : CardDef :=
  fromOracle [
    "Three Bowls of Porridge",
    "{2}",
    "Artifact — Food",
    "{2}, {T}: Choose one that hasn't been chosen —",
    "• This artifact deals 2 damage to target creature.",
    "• Tap target creature.",
    "• Sacrifice this artifact. You gain 3 life."
  ]

def thunderousDebut : CardDef :=
  fromOracle [
    "Thunderous Debut",
    "{6}{G}{G}",
    "Sorcery",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "Look at the top twenty cards of your library. You may reveal up to two creature cards from among them. If this spell was bargained, put the revealed cards onto the battlefield. Otherwise, put the revealed cards into your hand. Then shuffle."
  ]

def titanicGrowth : CardDef :=
  fromOracle [
    "Titanic Growth",
    "{1}{G}",
    "Instant",
    "Target creature gets +4/+4 until end of turn."
  ]

def toadstoolAdmirer : CardDef :=
  fromOracle [
    "Toadstool Admirer",
    "{G}",
    "Creature — Ouphe",
    "1/1",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "{3}{G}: Put a +1/+1 counter on this creature."
  ]

def torchTheTower : CardDef :=
  fromOracle [
    "Torch the Tower",
    "{R}",
    "Instant",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "Torch the Tower deals 2 damage to target creature or planeswalker. If this spell was bargained, instead it deals 3 damage to that permanent and you scry 1.",
    "If a permanent dealt damage by Torch the Tower would die this turn, exile it instead."
  ]

def totentanzSwarmPiper : CardDef :=
  fromOracle [
    "Totentanz, Swarm Piper",
    "{1}{B}{R}",
    "Legendary Creature — Human Warlock Bard",
    "2/3",
    "Whenever Totentanz or another nontoken creature you control dies, create a 1/1 black Rat creature token with \"This token can't block.\"",
    "{1}{B}: Target attacking Rat you control gains deathtouch until end of turn."
  ]

def troublemakerOuphe : CardDef :=
  fromOracle [
    "Troublemaker Ouphe",
    "{1}{G}",
    "Creature — Ouphe",
    "2/2",
    "Bargain (You may sacrifice an artifact, enchantment, or token as you cast this spell.)",
    "When this creature enters, if it was bargained, exile target artifact or enchantment an opponent controls."
  ]

def tuinvaleGuide : CardDef :=
  fromOracle [
    "Tuinvale Guide",
    "{3}{W}",
    "Creature — Faerie Scout",
    "2/3",
    "Flying",
    "Celebration — This creature gets +1/+0 and has lifelink as long as two or more nonland permanents entered the battlefield under your control this turn."
  ]

def twiningTwins : CardDef :=
  fromOracle [
    "Twining Twins",
    "{2}{U}{U}",
    "Creature — Faerie Wizard",
    "4/4",
    "Flying, vigilance, ward {1}",
    "//ADV//",
    "Swift Spiral",
    "{1}{W}",
    "Instant — Adventure",
    "Exile target nontoken creature. Return it to the battlefield under its owner's control at the beginning of the next end step."
  ]

def twistedFealty : CardDef :=
  fromOracle [
    "Twisted Fealty",
    "{2}{R}",
    "Sorcery",
    "Gain control of target creature until end of turn. Untap that creature. It gains haste until end of turn.",
    "Create a Wicked Role token attached to up to one target creature. (If you control another Role on it, put that one into the graveyard. Enchanted creature gets +1/+1. When this token is put into a graveyard, each opponent loses 1 life.)"
  ]

def twistedSewerWitch : CardDef :=
  fromOracle [
    "Twisted Sewer-Witch",
    "{3}{B}{B}",
    "Creature — Human Warlock",
    "3/4",
    "When this creature enters, create a 1/1 black Rat creature token with \"This creature can't block.\" Then for each Rat you control, create a Wicked Role token attached to that Rat. (If you control another Role on it, put that one into the graveyard. Enchanted creature gets +1/+1. When this token is put into a graveyard, each opponent loses 1 life.)"
  ]

def twoHeadedHunter : CardDef :=
  fromOracle [
    "Two-Headed Hunter",
    "{4}{R}",
    "Creature — Giant",
    "5/4",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "//ADV//",
    "Twice the Rage",
    "{1}{R}",
    "Instant — Adventure",
    "Target creature gains double strike until end of turn. (Then exile this card. You may cast the creature later from exile.)"
  ]

def unassumingSage : CardDef :=
  fromOracle [
    "Unassuming Sage",
    "{1}{W}",
    "Creature — Human Peasant Wizard",
    "2/2",
    "When this creature enters, you may pay {2}. If you do, create a Sorcerer Role token attached to it. (Enchanted creature gets +1/+1 and has \"Whenever this creature attacks, scry 1.\")"
  ]

def unrulyCatapult : CardDef :=
  fromOracle [
    "Unruly Catapult",
    "{2}{R}",
    "Artifact Creature — Construct",
    "0/4",
    "Defender",
    "{T}: This creature deals 1 damage to each opponent.",
    "Whenever you cast an instant or sorcery spell, untap this creature."
  ]

def upTheBeanstalk : CardDef :=
  fromOracle [
    "Up the Beanstalk",
    "{1}{G}",
    "Enchantment",
    "When this enchantment enters and whenever you cast a spell with mana value 5 or greater, draw a card."
  ]

def vantressTransmuter : CardDef :=
  fromOracle [
    "Vantress Transmuter",
    "{3}{U}",
    "Creature — Human Wizard",
    "3/4",
    "//ADV//",
    "Croaking Curse",
    "{1}{U}",
    "Sorcery — Adventure",
    "Tap target creature. Create a Cursed Role token attached to it. (Enchanted creature is 1/1.)"
  ]

def verdantOutrider : CardDef :=
  fromOracle [
    "Verdant Outrider",
    "{2}{G}",
    "Creature — Human Knight",
    "4/2",
    "{1}{G}: This creature can't be blocked by creatures with power 2 or less this turn."
  ]

def virtueOfCourage : CardDef :=
  fromOracle [
    "Virtue of Courage",
    "{3}{R}{R}",
    "Enchantment",
    "Whenever a source you control deals noncombat damage to an opponent, you may exile that many cards from the top of your library. You may play those cards this turn.",
    "//ADV//",
    "Embereth Blaze",
    "{1}{R}",
    "Instant — Adventure",
    "Embereth Blaze deals 2 damage to any target. (Then exile this card. You may cast the enchantment later from exile.)"
  ]

def virtueOfKnowledge : CardDef :=
  fromOracle [
    "Virtue of Knowledge",
    "{4}{U}",
    "Enchantment",
    "If a permanent entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time.",
    "//ADV//",
    "Vantress Visions",
    "{1}{U}",
    "Instant — Adventure",
    "Copy target activated or triggered ability you control. You may choose new targets for the copy."
  ]

def virtueOfLoyalty : CardDef :=
  fromOracle [
    "Virtue of Loyalty",
    "{3}{W}{W}",
    "Enchantment",
    "At the beginning of your end step, put a +1/+1 counter on each creature you control. Untap those creatures.",
    "//ADV//",
    "Ardenvale Fealty",
    "{1}{W}",
    "Instant — Adventure",
    "Create a 2/2 white Knight creature token with vigilance. (Then exile this card. You may cast the enchantment later from exile.)"
  ]

def virtueOfPersistence : CardDef :=
  fromOracle [
    "Virtue of Persistence",
    "{5}{B}{B}",
    "Enchantment",
    "At the beginning of your upkeep, put target creature card from a graveyard onto the battlefield under your control.",
    "//ADV//",
    "Locthwain Scorn",
    "{1}{B}",
    "Sorcery — Adventure",
    "Target creature gets -3/-3 until end of turn. You gain 2 life."
  ]

def virtueOfStrength : CardDef :=
  fromOracle [
    "Virtue of Strength",
    "{5}{G}{G}",
    "Enchantment",
    "If you tap a basic land for mana, it produces three times as much of that mana instead.",
    "//ADV//",
    "Garenbrig Growth",
    "{G}",
    "Sorcery — Adventure",
    "Return target creature or land card from your graveyard to your hand. (Then exile this card. You may cast the enchantment later from exile.)"
  ]

def voraciousVermin : CardDef :=
  fromOracle [
    "Voracious Vermin",
    "{2}{B}",
    "Creature — Rat",
    "2/1",
    "When this creature enters, create a 1/1 black Rat creature token with \"This token can't block.\"",
    "Whenever another creature you control dies, put a +1/+1 counter on this creature."
  ]

def warehouseTabby : CardDef :=
  fromOracle [
    "Warehouse Tabby",
    "{B}",
    "Creature — Cat",
    "1/1",
    "Whenever an enchantment you control is put into a graveyard from the battlefield, create a 1/1 black Rat creature token with \"This token can't block.\"",
    "{1}{B}: This creature gains deathtouch until end of turn."
  ]

def waterWings : CardDef :=
  fromOracle [
    "Water Wings",
    "{1}{U}",
    "Instant",
    "Until end of turn, target creature you control has base power and toughness 4/4 and gains flying and hexproof. (It can't be the target of spells or abilities your opponents control.)"
  ]

def welcomeToSweettooth : CardDef :=
  fromOracle [
    "Welcome to Sweettooth",
    "{1}{G}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Create a 1/1 white Human creature token.",
    "II — Create a Food token.",
    "III — Put X +1/+1 counters on target creature you control, where X is one plus the number of Foods you control."
  ]

def werefoxBodyguard : CardDef :=
  fromOracle [
    "Werefox Bodyguard",
    "{1}{W}{W}",
    "Creature — Elf Fox Knight",
    "2/2",
    "Flash",
    "When this creature enters, exile up to one other target non-Fox creature until this creature leaves the battlefield.",
    "{1}{W}, Sacrifice this creature: You gain 2 life."
  ]

def wickedVisitor : CardDef :=
  fromOracle [
    "Wicked Visitor",
    "{1}{B}",
    "Creature — Nightmare",
    "2/2",
    "Whenever an enchantment you control is put into a graveyard from the battlefield, each opponent loses 1 life."
  ]

def wildwoodMentor : CardDef :=
  fromOracle [
    "Wildwood Mentor",
    "{2}{G}",
    "Creature — Treefolk",
    "1/1",
    "Whenever a token you control enters, put a +1/+1 counter on this creature.",
    "Whenever this creature attacks, another target attacking creature gets +X/+X until end of turn, where X is this creature's power."
  ]

def willScionOfPeace : CardDef :=
  fromOracle [
    "Will, Scion of Peace",
    "{1}{W}{U}",
    "Legendary Creature — Human Wizard",
    "2/4",
    "Vigilance",
    "{T}: Spells you cast this turn that are white and/or blue cost {X} less to cast, where X is the amount of life you gained this turn. Activate only as a sorcery."
  ]

def witchsMark : CardDef :=
  fromOracle [
    "Witch's Mark",
    "{1}{R}",
    "Sorcery",
    "You may discard a card. If you do, draw two cards.",
    "Create a Wicked Role token attached to up to one target creature you control. (If you control another Role on it, put that one into the graveyard. Enchanted creature gets +1/+1. When this token is put into a graveyard, each opponent loses 1 life.)"
  ]

def witchstalkerFrenzy : CardDef :=
  fromOracle [
    "Witchstalker Frenzy",
    "{3}{R}",
    "Instant",
    "This spell costs {1} less to cast for each creature that attacked this turn.",
    "Witchstalker Frenzy deals 5 damage to target creature."
  ]

def woodlandAcolyte : CardDef :=
  fromOracle [
    "Woodland Acolyte",
    "{2}{W}",
    "Creature — Human Cleric",
    "2/2",
    "When this creature enters, draw a card.",
    "//ADV//",
    "Mend the Wilds",
    "{G}",
    "Instant — Adventure",
    "Put target permanent card from your graveyard on top of your library. (Then exile this card. You may cast the creature later from exile.)"
  ]

def yennaRedtoothRegent : CardDef :=
  fromOracle [
    "Yenna, Redtooth Regent",
    "{2}{G}{W}",
    "Legendary Creature — Elf Noble",
    "4/4",
    "{2}, {T}: Choose target enchantment you control that doesn't have the same name as another permanent you control. Create a token that's a copy of it, except it isn't legendary. If the token is an Aura, untap Yenna, then scry 2. Activate only as a sorcery."
  ]

/-- Every unique playable card in *Wilds of Eldraine* (WOE). -/
@[irreducible, noinline] def wildsOfEldraineCards : Array CardDef :=
  #[
    aTaleForTheAges, agathaOfTheVileCauldron, agathasChampion, agathasSoulCauldron,
    aquaticAlchemist, archiveDragon, archonOfTheWildRose, archonsGlory,
    armoryMice, ashPartyCrasher, ashioksReaper, ashiokWickedManipulator,
    asinineAntics, backForSeconds, barrowNaughty, beanstalkWurm,
    becomeBrutes, belligerentOfTheBall, bellowingBruiser, belunaGrandsquall,
    belunasGatekeeper, beseechTheMirror, besottedKnight, bespokeBattlegarb,
    bestialBloodline, bitterChill, blossomingTortoise, boundaryLandsRanger,
    brambleFamiliar, braveTheWilds, breakTheSpell, callousSellSword,
    candyGrapple, candyTrail, chancellorOfTales, chargingHooligan,
    charmedClothier, charmingScoundrel, cheekyHouseMouse, collectorsVault,
    communeWithNature, conceitedWitch, coopedUp, cruelSomnophage,
    crystalGrotto, curseOfTheWerefox, cursedCourtier, cutIn,
    decadentDragon, devouringSugarmaw, diminisherWitch, discerningFinancier,
    disdainfulStroke, dreamSpoilers, dutifulGriffin, edgewallInn,
    edgewallPack, eerieInterference, egoDrain, elusiveOtter,
    elvishArchivist, emberethVeteran, erietteOfTheCharmedApple, eriettesTemptingApple,
    eriettesWhisper, evolvingWilds, expelTheInterlopers, experimentalConfectioner,
    extraordinaryJourney, faerieDreamthief, faerieFencing, faerieSlumberParty,
    farsightRitual, faunsbaneTroll, feedTheCauldron, fellHorseman,
    feralEncounter, ferociousWerefox, flickACoin, foodComa,
    foodFight, forest, franticFirebolt, freezeInPlace,
    frolickingFamiliar, frostbridgeGuard, gadwicksFirstDuel, gallantPieWielder,
    galvanicGiant, gingerbreadHunter, gingerbrute, glassCasket,
    gnawingCrescendo, goddricCloakedReveler, grabbyGiant, gracefulTakedown,
    grandBallGuest, gretaSweettoothScourge, gruffTriplets, gumdropPoisoner,
    hamletGlutton, harriedSpearguard, heartflameDuelist, hearthElemental,
    highFaeNegotiator, hollowScavenger, hopefulVigil, hopelessNightmare,
    hornedLochWhale, howlingGalefang, hyldaOfTheIcyCrown, hyldasCrownOfWinter,
    iceOut, icewroughtSentry, imodanesRecruiter, imodaneThePyrohammer,
    ingeniousProdigy, intoTheFaeCourt, intrepidTrufflesnout, island,
    johannsStopgap, johannApprenticeSorcerer, kellansLightblades, kellanTheFaeBlooded,
    kindledHeroism, knightOfDoves, korvoldAndTheNobleThief, ladyOfLaughter,
    leapingAmbush, lichKnightsConquest, likenessLooter, livingLectern,
    lordSkittersBlessing, lordSkittersButcher, lordSkitterSewerKing, malevolentWitchkite,
    merfolkCoralsmith, merryBards, minecartDaredevil, mintstrosity,
    misleadingMotes, mockingSprite, momentOfValor, monstrousRage,
    moonshakerCavalry, mosswoodDreadknight, mountain, nevaStalkedByNightmares,
    nightOfTheSweetsRevenge, notDeadAfterAll, obyrasAttendants, obyraDreamingDuelist,
    ogreChitterlord, oldFlitterfang, pestsOfHonor, picklockPrankster,
    picnicRuiner, plains, plungeIntoWinter, pollenShieldHare,
    propheticPrism, protectiveParents, provisionsMerchant, questingDruid,
    quickStudy, ragingBattleMouse, ranklesPrank, ratOut,
    ratcatcherTrainee, realmScorcherHellkite, redcapGutterDweller, redcapThief,
    redtoothGenealogist, redtoothVanguard, regalBunnicorn, restlessBivouac,
    restlessCottage, restlessFortress, restlessSpire, restlessVinestalk,
    returnTriumphant, returnFromTheWilds, rimefurReindeer, rootriderFaun,
    rotisserieElemental, rowansGrimSearch, rowanScionOfWar, rowdyResearch,
    royalTreatment, rubyDaringTracker, saviorOfTheSleeping, scaldingViper,
    scarecrowGuide, screamPuff, sentinelOfLostLore, sharaeOfNumbingDepths,
    shatterTheOath, shroudedShepherd, skewerSlinger, skybeastTracker,
    sleepCursedFaerie, sleightOfHand, slumberingKeepguard, snaremasterSprite,
    solitarySanctuary, songOfTotentanz, soulGuideLantern, specterOfMortality,
    spellStutter, spellbookVendor, spellscornCoven, spiderFood,
    spitefulHexmage, splashySpellcaster, stingbladeAssassin, stockpilingCelebrant,
    stonesplitterBolt, stormkeldProwler, stormkeldVanguard, storytellerPixie,
    strokeOfMidnight, succumbToTheCold, sugarRush, swamp,
    sweettoothWitch, syrArmontTheRedeemer, syrGingerTheMealEnder, takenByNightmares,
    talionsMessenger, talionTheKindlyLord, tangledColony, tanglespanLookout,
    tatteredRatter, tempestHart, tenaciousTomeseeker, territorialWitchstalker,
    theApprenticesFolly, theEnd, theGooseMother, theHuntsmansRedemption,
    theIrencrag, thePrincessTakesFlight, theWitchsVanity, threadbindClique,
    threeBlindMice, threeBowlsOfPorridge, thunderousDebut, titanicGrowth,
    toadstoolAdmirer, torchTheTower, totentanzSwarmPiper, toughCookie,
    troublemakerOuphe, troyanGutsyExplorer, tuinvaleGuide, twiningTwins,
    twistedFealty, twistedSewerWitch, twoHeadedHunter, unassumingSage,
    unrulyCatapult, upTheBeanstalk, vantressTransmuter, verdantOutrider,
    virtueOfCourage, virtueOfKnowledge, virtueOfLoyalty, virtueOfPersistence,
    virtueOfStrength, voraciousVermin, warehouseTabby, waterWings,
    welcomeToSweettooth, werefoxBodyguard, wickedVisitor, wildwoodMentor,
    willScionOfPeace, witchsMark, witchstalkerFrenzy, woodlandAcolyte,
    yennaRedtoothRegent
  ]

end Mtg.Engine.Catalog
