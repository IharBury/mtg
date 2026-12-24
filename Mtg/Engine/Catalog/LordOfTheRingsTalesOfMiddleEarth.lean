import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.TarkirDragonstormCommander

/-!
# The Lord of the Rings: Tales of Middle-earth catalog

Oracle characteristics for every unique playable card in *The Lord of the Rings:
Tales of Middle-earth* (LTR). Each new card is defined by its official Gatherer
Oracle text, and every rules line is modeled: no card keeps a line as printed text.
Reprints already defined in earlier catalog modules are reused directly.

Source: Gatherer set `LTR` (https://gatherer.wizards.com/sets/LTR; 748 English entries
deduplicating to 289 unique playable Oracle cards: 219 new cards, plus 70 reprints).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aragornCompanyLeader : CardDef :=
  fromOracle [
    "Aragorn, Company Leader",
    "{1}{G}{W}",
    "Legendary Creature — Human Ranger",
    "3/3",
    "Whenever the Ring tempts you, if you chose a creature other than Aragorn as your Ring-bearer, put your choice of a counter from among first strike, vigilance, deathtouch, and lifelink on Aragorn.",
    "Whenever you put one or more counters on Aragorn, put one of each of those kinds of counters on up to one other target creature."
  ]

def arwenUndomiel : CardDef :=
  fromOracle [
    "Arwen Undómiel",
    "{G}{U}",
    "Legendary Creature — Elf Noble",
    "2/2",
    "Whenever you scry, put a +1/+1 counter on target creature.",
    "{4}{G}{U}: Scry 2."
  ]

def arwensGift : CardDef :=
  fromOracle [
    "Arwen's Gift",
    "{3}{U}",
    "Sorcery",
    "This spell costs {1} less to cast if you control two or more legendary creatures.",
    "Scry 2, then draw two cards."
  ]

def assaultOnOsgiliath : CardDef :=
  fromOracle [
    "Assault on Osgiliath",
    "{X}{R}{R}{R}",
    "Sorcery",
    "Amass Orcs X, then Goblins and Orcs you control gain double strike and haste until end of turn. (To amass Orcs X, put X +1/+1 counters on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def bagEndPorter : CardDef :=
  fromOracle [
    "Bag End Porter",
    "{3}{G}",
    "Creature — Dwarf",
    "4/4",
    "Whenever this creature attacks, it gets +X/+X until end of turn, where X is the number of legendary creatures you control."
  ]

def banishFromEdoras : CardDef :=
  fromOracle [
    "Banish from Edoras",
    "{4}{W}",
    "Sorcery",
    "This spell costs {2} less to cast if it targets a tapped creature.",
    "Exile target creature."
  ]

def baradDur : CardDef :=
  fromOracle [
    "Barad-dûr",
    "Legendary Land",
    "Barad-dûr enters tapped unless you control a legendary creature.",
    "{T}: Add {B}.",
    "{X}{X}{B}, {T}: Amass Orcs X. Activate only if a creature died this turn."
  ]

def barrowBlade : CardDef :=
  fromOracle [
    "Barrow-Blade",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Whenever equipped creature blocks or becomes blocked by a creature, that creature loses all abilities until end of turn.",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def bewitchingLeechcraft : CardDef :=
  fromOracle [
    "Bewitching Leechcraft",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, tap enchanted creature.",
    "Enchanted creature has \"If this creature would untap during your untap step, remove a +1/+1 counter from it instead. If you do, untap it.\" (Otherwise, it doesn't untap.)"
  ]

def bilboRetiredBurglar : CardDef :=
  fromOracle [
    "Bilbo, Retired Burglar",
    "{1}{U}{R}",
    "Legendary Creature — Halfling Rogue",
    "1/3",
    "When Bilbo enters or leaves the battlefield, the Ring tempts you.",
    "Whenever Bilbo deals combat damage to a player, create a Treasure token."
  ]

def billFernyBreeSwindler : CardDef :=
  fromOracle [
    "Bill Ferny, Bree Swindler",
    "{1}{U}",
    "Legendary Creature — Human Rogue",
    "2/1",
    "Whenever Bill Ferny becomes blocked, choose one —",
    "• Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "• Target opponent gains control of target Horse you control. If they do, remove Bill Ferny from combat and create three Treasure tokens."
  ]

def billThePony : CardDef :=
  fromOracle [
    "Bill the Pony",
    "{3}{W}",
    "Legendary Creature — Horse",
    "1/4",
    "When Bill the Pony enters, create two Food tokens. (They're artifacts with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Sacrifice a Food: Until end of turn, target creature you control assigns combat damage equal to its toughness rather than its power."
  ]

def birthdayEscape : CardDef :=
  fromOracle [
    "Birthday Escape",
    "{U}",
    "Sorcery",
    "Draw a card. The Ring tempts you."
  ]

def bombadilsSong : CardDef :=
  fromOracle [
    "Bombadil's Song",
    "{1}{G}",
    "Instant",
    "Target creature you control gets +1/+1 and gains hexproof until end of turn. The Ring tempts you. (A creature with hexproof can't be the target of spells or abilities your opponents control.)"
  ]

def bookOfMazarbul : CardDef :=
  fromOracle [
    "Book of Mazarbul",
    "{2}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Amass Orcs 1. (Put a +1/+1 counter on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)",
    "II — Amass Orcs 2.",
    "III — Creatures you control get +1/+0 and gain menace until end of turn."
  ]

def borneUponAWind : CardDef :=
  fromOracle [
    "Borne Upon a Wind",
    "{1}{U}",
    "Instant",
    "You may cast spells this turn as though they had flash.",
    "Draw a card."
  ]

def boromirWardenOfTheTower : CardDef :=
  fromOracle [
    "Boromir, Warden of the Tower",
    "{2}{W}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "Vigilance",
    "Whenever an opponent casts a spell, if no mana was spent to cast it, counter that spell.",
    "Sacrifice Boromir: Creatures you control gain indestructible until end of turn. The Ring tempts you."
  ]

def brandywineFarmer : CardDef :=
  fromOracle [
    "Brandywine Farmer",
    "{2}{G}",
    "Creature — Halfling Peasant",
    "1/1",
    "When this creature enters or leaves the battlefield, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def breakingOfTheFellowship : CardDef :=
  fromOracle [
    "Breaking of the Fellowship",
    "{1}{R}",
    "Sorcery",
    "Target creature an opponent controls deals damage equal to its power to another target creature that player controls. The Ring tempts you."
  ]

def butterburBreeInnkeeper : CardDef :=
  fromOracle [
    "Butterbur, Bree Innkeeper",
    "{2}{G}{W}",
    "Legendary Creature — Human Peasant",
    "3/3",
    "At the beginning of your end step, if you don't control a Food, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def callOfTheRing : CardDef :=
  fromOracle [
    "Call of the Ring",
    "{1}{B}",
    "Enchantment",
    "At the beginning of your upkeep, the Ring tempts you.",
    "Whenever you choose a creature as your Ring-bearer, you may pay 2 life. If you do, draw a card."
  ]

def castIntoTheFire : CardDef :=
  fromOracle [
    "Cast into the Fire",
    "{1}{R}",
    "Instant",
    "Choose one —",
    "• Cast into the Fire deals 1 damage to each of up to two target creatures.",
    "• Exile target artifact."
  ]

def chanceMetElves : CardDef :=
  fromOracle [
    "Chance-Met Elves",
    "{2}{G}",
    "Creature — Elf Warrior",
    "3/2",
    "Whenever you scry, put a +1/+1 counter on this creature. This ability triggers only once each turn."
  ]

def cirithUngolPatrol : CardDef :=
  fromOracle [
    "Cirith Ungol Patrol",
    "{4}{B}",
    "Creature — Orc Soldier",
    "4/5",
    "{1}, {T}, Sacrifice another creature: Draw a card, then create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def claimThePrecious : CardDef :=
  fromOracle [
    "Claim the Precious",
    "{1}{B}{B}",
    "Sorcery",
    "Destroy target creature. The Ring tempts you."
  ]

def councilsDeliberation : CardDef :=
  fromOracle [
    "Council's Deliberation",
    "{1}{U}",
    "Instant",
    "Draw a card.",
    "Whenever you scry, if you control an Island, you may exile this card from your graveyard. If you do, draw a card."
  ]

def deceiveTheMessenger : CardDef :=
  fromOracle [
    "Deceive the Messenger",
    "{U}",
    "Instant",
    "Target creature gets -3/-0 until end of turn.",
    "Amass Orcs 1. (Put a +1/+1 counter on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def denethorRulingSteward : CardDef :=
  fromOracle [
    "Denethor, Ruling Steward",
    "{1}{W}{B}",
    "Legendary Creature — Human Noble",
    "2/4",
    "At the beginning of your end step, if a creature died under your control this turn, create a 1/1 white Human Soldier creature token.",
    "{2}, Sacrifice another creature: Each opponent loses 1 life and you gain 1 life."
  ]

def displayOfPower : CardDef :=
  fromOracle [
    "Display of Power",
    "{1}{R}{R}",
    "Instant",
    "This spell can't be copied.",
    "Copy any number of target instant and/or sorcery spells. You may choose new targets for the copies."
  ]

def doorsOfDurin : CardDef :=
  fromOracle [
    "Doors of Durin",
    "{3}{R}{G}",
    "Legendary Artifact",
    "Whenever you attack, scry 2, then you may reveal the top card of your library. If a creature card is revealed this way, put it onto the battlefield tapped and attacking. Until your next turn, it gains trample if you control a Dwarf and hexproof if you control an Elf."
  ]

def dreadfulAsTheStorm : CardDef :=
  fromOracle [
    "Dreadful as the Storm",
    "{2}{U}",
    "Instant",
    "Target creature has base power and toughness 5/5 until end of turn. The Ring tempts you."
  ]

def dunlandCrebain : CardDef :=
  fromOracle [
    "Dunland Crebain",
    "{2}{B}",
    "Creature — Bird Horror",
    "1/1",
    "Flying",
    "When this creature enters, amass Orcs 2. (Put two +1/+1 counters on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def dunedainRangers : CardDef :=
  fromOracle [
    "Dúnedain Rangers",
    "{3}{G}",
    "Creature — Human Ranger",
    "4/4",
    "Landfall — Whenever a land you control enters, if you don't control a Ring-bearer, the Ring tempts you."
  ]

def eagleOfDeliverance : CardDef :=
  fromOracle [
    "Eagle of Deliverance",
    "{4}{W}{W}",
    "Creature — Bird Soldier",
    "5/5",
    "Flying",
    "When this creature enters, put an indestructible counter on another target creature you control. Draw a card if that creature's power is 2 or less."
  ]

def eastMarkCavalier : CardDef :=
  fromOracle [
    "East-Mark Cavalier",
    "{1}{W}",
    "Creature — Human Knight",
    "2/2",
    "Vigilance",
    "Whenever this creature deals damage to a Goblin or Orc, destroy that creature."
  ]

def easterlingVanguard : CardDef :=
  fromOracle [
    "Easterling Vanguard",
    "{1}{B}",
    "Creature — Human Warrior",
    "2/1",
    "When this creature dies, amass Orcs 1. (Put a +1/+1 counter on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def eastfarthingFarmer : CardDef :=
  fromOracle [
    "Eastfarthing Farmer",
    "{2}{W}",
    "Creature — Halfling Peasant",
    "2/3",
    "When this creature enters, create a Food token. When you do, target creature you control gets +1/+1 until end of turn for each Food you control. (A Food token is an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def elanorGardner : CardDef :=
  fromOracle [
    "Elanor Gardner",
    "{3}{G}",
    "Legendary Creature — Halfling Scout",
    "2/4",
    "When Elanor enters, create a Food token.",
    "At the beginning of your end step, if you sacrificed a Food this turn, you may search your library for a basic land card, put that card onto the battlefield tapped, then shuffle."
  ]

def elrondLordOfRivendell : CardDef :=
  fromOracle [
    "Elrond, Lord of Rivendell",
    "{2}{U}",
    "Legendary Creature — Elf Noble",
    "3/2",
    "Whenever Elrond or another creature you control enters, scry 1. If this is the second time this ability has resolved this turn, the Ring tempts you."
  ]

def elrondMasterOfHealing : CardDef :=
  fromOracle [
    "Elrond, Master of Healing",
    "{2}{G}{U}",
    "Legendary Creature — Elf Noble",
    "4/4",
    "Whenever you scry, put a +1/+1 counter on each of up to X target creatures, where X is the number of cards looked at while scrying this way.",
    "Whenever a creature you control with a +1/+1 counter on it becomes the target of a spell or ability an opponent controls, you may draw a card."
  ]

def elvenFarsight : CardDef :=
  fromOracle [
    "Elven Farsight",
    "{G}",
    "Sorcery",
    "Scry 3, then you may reveal the top card of your library. If a creature card is revealed this way, draw a card."
  ]

def elvishMariner : CardDef :=
  fromOracle [
    "Elvish Mariner",
    "{2}{U}",
    "Creature — Elf Pilot",
    "3/2",
    "Whenever this creature attacks, scry 1.",
    "Whenever you scry, tap up to X target nonland permanents, where X is the number of cards looked at while scrying this way."
  ]

def enragedHuorn : CardDef :=
  fromOracle [
    "Enraged Huorn",
    "{4}{G}",
    "Creature — Treefolk",
    "4/5",
    "Trample",
    "When this creature enters, the Ring tempts you."
  ]

def entsFury : CardDef :=
  fromOracle [
    "Ent's Fury",
    "{1}{G}",
    "Sorcery",
    "Put a +1/+1 counter on target creature you control if its power is 4 or greater. Then that creature gets +1/+1 until end of turn and fights target creature you don't control."
  ]

def entDraughtBasin : CardDef :=
  fromOracle [
    "Ent-Draught Basin",
    "{2}",
    "Artifact",
    "{X}, {T}: Put a +1/+1 counter on target creature with power X. Activate only as a sorcery."
  ]

def entishRestoration : CardDef :=
  fromOracle [
    "Entish Restoration",
    "{2}{G}",
    "Instant",
    "Sacrifice a land. Search your library for up to two basic land cards, put them onto the battlefield tapped, then shuffle. If you control a creature with power 4 or greater, instead search your library for up to three basic land cards, put them onto the battlefield tapped, then shuffle."
  ]

def ereborFlamesmith : CardDef :=
  fromOracle [
    "Erebor Flamesmith",
    "{1}{R}",
    "Creature — Dwarf Artificer",
    "2/1",
    "Whenever you cast an instant or sorcery spell, this creature deals 1 damage to each opponent."
  ]

def erkenbrandLordOfWestfold : CardDef :=
  fromOracle [
    "Erkenbrand, Lord of Westfold",
    "{3}{R}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "Whenever Erkenbrand or another Human you control enters, creatures you control get +1/+0 until end of turn."
  ]

def escapeFromOrthanc : CardDef :=
  fromOracle [
    "Escape from Orthanc",
    "{W}",
    "Instant",
    "Target creature gets +1/+3 and gains flying until end of turn. Untap it."
  ]

def fallOfCairAndros : CardDef :=
  fromOracle [
    "Fall of Cair Andros",
    "{2}{R}",
    "Enchantment",
    "Whenever a creature an opponent controls is dealt excess noncombat damage, amass Orcs X, where X is that excess damage. (Put X +1/+1 counters on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)",
    "{7}{R}: This enchantment deals 7 damage to target creature."
  ]

def fallOfGilGalad : CardDef :=
  fromOracle [
    "Fall of Gil-galad",
    "{1}{G}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Scry 2.",
    "II — Put two +1/+1 counters on target creature you control.",
    "III — Until end of turn, target creature you control gains \"When this creature dies, draw two cards.\" Then that creature fights up to one other target creature."
  ]

def fangornTreeShepherd : CardDef :=
  fromOracle [
    "Fangorn, Tree Shepherd",
    "{4}{G}{G}{G}",
    "Legendary Creature — Treefolk",
    "4/10",
    "Treefolk you control have vigilance.",
    "Whenever one or more Treefolk you control attack, add twice that much {G}.",
    "You don't lose unspent green mana as steps and phases end."
  ]

def faramirFieldCommander : CardDef :=
  fromOracle [
    "Faramir, Field Commander",
    "{3}{W}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "At the beginning of your end step, if a creature died under your control this turn, draw a card.",
    "Whenever the Ring tempts you, if you chose a creature other than Faramir as your Ring-bearer, create a 1/1 white Human Soldier creature token."
  ]

def faramirPrinceOfIthilien : CardDef :=
  fromOracle [
    "Faramir, Prince of Ithilien",
    "{2}{W}{U}",
    "Legendary Creature — Human Noble",
    "3/3",
    "At the beginning of your end step, choose an opponent. At the beginning of that player's next end step, you draw a card if they didn't attack you that turn. Otherwise, create three 1/1 white Human Soldier creature tokens."
  ]

def fearFireFoes : CardDef :=
  fromOracle [
    "Fear, Fire, Foes!",
    "{X}{R}",
    "Sorcery",
    "Damage can't be prevented this turn. Fear, Fire, Foes! deals X damage to target creature and 1 damage to each other creature with the same controller."
  ]

def fieryInscription : CardDef :=
  fromOracle [
    "Fiery Inscription",
    "{2}{R}",
    "Enchantment",
    "When this enchantment enters, the Ring tempts you.",
    "Whenever you cast an instant or sorcery spell, this enchantment deals 2 damage to each opponent."
  ]

def firesOfMountDoom : CardDef :=
  fromOracle [
    "Fires of Mount Doom",
    "{2}{R}",
    "Legendary Enchantment",
    "When Fires of Mount Doom enters, it deals 2 damage to target creature an opponent controls. Destroy all Equipment attached to that creature.",
    "{2}{R}: Exile the top card of your library. You may play that card this turn. When you play a card this way, Fires of Mount Doom deals 2 damage to each player."
  ]

def forayOfOrcs : CardDef :=
  fromOracle [
    "Foray of Orcs",
    "{3}{R}",
    "Sorcery",
    "Amass Orcs 2. When you do, Foray of Orcs deals X damage to target creature an opponent controls, where X is the amassed Army's power. (To amass Orcs 2, put two +1/+1 counters on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def forgeAnew : CardDef :=
  fromOracle [
    "Forge Anew",
    "{2}{W}",
    "Enchantment",
    "When this enchantment enters, return target Equipment card from your graveyard to the battlefield.",
    "During your turn, you may activate equip abilities any time you could cast an instant.",
    "You may pay {0} rather than pay the equip cost of the first equip ability you activate during each of your turns."
  ]

def friendlyRivalry : CardDef :=
  fromOracle [
    "Friendly Rivalry",
    "{R}{G}",
    "Instant",
    "Target creature you control and up to one other target legendary creature you control each deal damage equal to their power to target creature you don't control."
  ]

def frodoBaggins : CardDef :=
  fromOracle [
    "Frodo Baggins",
    "{G}{W}",
    "Legendary Creature — Halfling Scout",
    "1/3",
    "Whenever Frodo Baggins or another legendary creature you control enters, the Ring tempts you.",
    "As long as Frodo Baggins is your Ring-bearer, it must be blocked if able."
  ]

def frodoDeterminedHero : CardDef :=
  fromOracle [
    "Frodo, Determined Hero",
    "{1}{W}",
    "Legendary Creature — Halfling Warrior",
    "2/2",
    "Whenever Frodo enters or attacks, you may attach target Equipment you control with mana value 2 or 3 to Frodo.",
    "During your turn, prevent all damage that would be dealt to Frodo."
  ]

def frodoSauronsBane : CardDef :=
  fromOracle [
    "Frodo, Sauron's Bane",
    "{W}",
    "Legendary Creature — Halfling Citizen",
    "1/2",
    "{W/B}{W/B}: If Frodo is a Citizen, it becomes a Halfling Scout with base power and toughness 2/3 and lifelink.",
    "{B}{B}{B}: If Frodo is a Scout, it becomes a Halfling Rogue with \"Whenever this creature deals combat damage to a player, that player loses the game if the Ring has tempted you four or more times this game. Otherwise, the Ring tempts you.\""
  ]

def galadhrimBow : CardDef :=
  fromOracle [
    "Galadhrim Bow",
    "{2}{G}",
    "Artifact — Equipment",
    "Flash",
    "When this Equipment enters, attach it to target creature you control. Untap that creature.",
    "Equipped creature gets +1/+2 and has reach.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def galadrielOfLothlorien : CardDef :=
  fromOracle [
    "Galadriel of Lothlórien",
    "{1}{G}{U}",
    "Legendary Creature — Elf Noble",
    "3/3",
    "Whenever the Ring tempts you, if you chose a creature other than Galadriel as your Ring-bearer, scry 3.",
    "Whenever you scry, you may reveal the top card of your library. If a land card is revealed this way, put it onto the battlefield tapped."
  ]

def galadrielGiftGiver : CardDef :=
  fromOracle [
    "Galadriel, Gift-Giver",
    "{3}{G}{G}",
    "Legendary Creature — Elf Noble",
    "4/4",
    "Whenever Galadriel enters or attacks, choose one —",
    "• Put a +1/+1 counter on another target creature.",
    "• Create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "• Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def gandalfTheGrey : CardDef :=
  fromOracle [
    "Gandalf the Grey",
    "{3}{U}{R}",
    "Legendary Creature — Avatar Wizard",
    "3/4",
    "Whenever you cast an instant or sorcery spell, choose one that hasn't been chosen —",
    "• You may tap or untap target permanent.",
    "• Gandalf deals 3 damage to each opponent.",
    "• Copy target instant or sorcery spell you control. You may choose new targets for the copy.",
    "• Put Gandalf on top of its owner's library."
  ]

def gandalfTheWhite : CardDef :=
  fromOracle [
    "Gandalf the White",
    "{3}{W}{W}",
    "Legendary Creature — Avatar Wizard",
    "4/5",
    "Flash",
    "You may cast legendary spells and artifact spells as though they had flash.",
    "If a legendary permanent or an artifact entering or leaving the battlefield causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

def gandalfsSanction : CardDef :=
  fromOracle [
    "Gandalf's Sanction",
    "{1}{U}{R}",
    "Sorcery",
    "Gandalf's Sanction deals X damage to target creature, where X is the number of instant and sorcery cards in your graveyard. Excess damage is dealt to that creature's controller instead."
  ]

def gandalfFriendOfTheShire : CardDef :=
  fromOracle [
    "Gandalf, Friend of the Shire",
    "{3}{U}",
    "Legendary Creature — Avatar Wizard",
    "2/4",
    "Flash",
    "You may cast sorcery spells as though they had flash.",
    "Whenever the Ring tempts you, if you chose a creature other than Gandalf as your Ring-bearer, draw a card."
  ]

def gandalfWhiteRider : CardDef :=
  fromOracle [
    "Gandalf, White Rider",
    "{3}{W}",
    "Legendary Creature — Avatar Wizard",
    "3/3",
    "Vigilance",
    "Whenever you cast a spell, creatures you control get +1/+0 until end of turn. Scry 1.",
    "When Gandalf dies, you may put it into its owner's library fifth from the top."
  ]

def generousEnt : CardDef :=
  fromOracle [
    "Generous Ent",
    "{5}{G}",
    "Creature — Treefolk",
    "5/7",
    "Reach",
    "When this creature enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Forestcycling {1} ({1}, Discard this card: Search your library for a Forest card, reveal it, put it into your hand, then shuffle.)"
  ]

def gimlisAxe : CardDef :=
  fromOracle [
    "Gimli's Axe",
    "{2}{R}",
    "Artifact — Equipment",
    "Equipped creature gets +3/+0.",
    "As long as equipped creature is legendary, it has menace. (It can't be blocked except by two or more creatures.)",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def gimlisFury : CardDef :=
  fromOracle [
    "Gimli's Fury",
    "{1}{R}",
    "Instant",
    "Target creature gets +3/+2 until end of turn. If it's legendary, it also gains trample until end of turn."
  ]

def gimliCounterOfKills : CardDef :=
  fromOracle [
    "Gimli, Counter of Kills",
    "{3}{R}",
    "Legendary Creature — Dwarf Warrior",
    "4/3",
    "Trample",
    "Whenever a creature an opponent controls dies, Gimli deals 1 damage to that creature's controller."
  ]

def gimliMournfulAvenger : CardDef :=
  fromOracle [
    "Gimli, Mournful Avenger",
    "{1}{R}{G}",
    "Legendary Creature — Dwarf Warrior",
    "3/2",
    "Gimli has indestructible as long as two or more creatures died under your control this turn.",
    "Whenever another creature you control dies, put a +1/+1 counter on Gimli. When this ability resolves for the third time this turn, Gimli fights up to one target creature you don't control."
  ]

def glorfindelDauntlessRescuer : CardDef :=
  fromOracle [
    "Glorfindel, Dauntless Rescuer",
    "{2}{G}",
    "Legendary Creature — Elf Noble",
    "3/2",
    "Whenever you scry, choose one and Glorfindel gets +1/+1 until end of turn.",
    "• Glorfindel must be blocked this turn if able.",
    "• Glorfindel can't be blocked by more than one creature each combat this turn."
  ]

def gloriousGale : CardDef :=
  fromOracle [
    "Glorious Gale",
    "{1}{U}",
    "Instant",
    "Counter target creature spell. If it was a legendary spell, the Ring tempts you."
  ]

def gloinDwarfEmissary : CardDef :=
  fromOracle [
    "Glóin, Dwarf Emissary",
    "{2}{R}",
    "Legendary Creature — Dwarf Advisor",
    "3/3",
    "Whenever you cast a historic spell, create a Treasure token. This ability triggers only once each turn. (Artifacts, legendaries, and Sagas are historic.)",
    "{T}, Sacrifice a Treasure: Goad target creature. (Until your next turn, that creature attacks each combat if able and attacks a player other than you if able.)"
  ]

def goblinAssailant : CardDef :=
  fromOracle [
    "Goblin Assailant",
    "{1}{R}",
    "Creature — Goblin Warrior",
    "2/2"
  ]

def goldberryRiverDaughter : CardDef :=
  fromOracle [
    "Goldberry, River-Daughter",
    "{1}{U}",
    "Legendary Creature — Nymph",
    "1/3",
    "{T}: Move a counter of each kind not on Goldberry from another target permanent you control onto Goldberry.",
    "{U}, {T}: Move one or more counters from Goldberry onto another target permanent you control. If you do, draw a card."
  ]

def gollumsBite : CardDef :=
  fromOracle [
    "Gollum's Bite",
    "{B}",
    "Instant",
    "Target creature gets -2/-2 until end of turn.",
    "{3}{B}, Exile this card from your graveyard: The Ring tempts you. Activate only as a sorcery."
  ]

def gollumPatientPlotter : CardDef :=
  fromOracle [
    "Gollum, Patient Plotter",
    "{1}{B}",
    "Legendary Creature — Halfling Horror",
    "3/1",
    "When Gollum leaves the battlefield, the Ring tempts you.",
    "{B}, Sacrifice a creature: Return this card from your graveyard to your hand. Activate only as a sorcery."
  ]

def gollumSchemingGuide : CardDef :=
  fromOracle [
    "Gollum, Scheming Guide",
    "{1}{B}",
    "Legendary Creature — Halfling Horror",
    "2/1",
    "Whenever Gollum attacks, look at the top two cards of your library, put them back in any order, then choose land or nonland. An opponent guesses whether the top card of your library is the chosen kind. Reveal that card. If they guessed right, remove Gollum from combat. Otherwise, you draw a card and Gollum can't be blocked this turn."
  ]

def gorbagOfMinasMorgul : CardDef :=
  fromOracle [
    "Gorbag of Minas Morgul",
    "{1}{B}",
    "Legendary Creature — Orc Soldier",
    "2/2",
    "Whenever a Goblin or Orc you control deals combat damage to a player, you may sacrifice it. When you do, choose one —",
    "• Draw a card.",
    "• Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def gothmogMorgulLieutenant : CardDef :=
  fromOracle [
    "Gothmog, Morgul Lieutenant",
    "{3}{B}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "When Gothmog enters, amass Orcs 1. (Put a +1/+1 counter on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)",
    "Creature tokens you control have deathtouch."
  ]

def greatHallOfTheCitadel : CardDef :=
  fromOracle [
    "Great Hall of the Citadel",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}: Add two mana in any combination of colors. Spend this mana only to cast legendary spells."
  ]

def grishnakhBrashInstigator : CardDef :=
  fromOracle [
    "Grishnákh, Brash Instigator",
    "{2}{R}",
    "Legendary Creature — Goblin Soldier",
    "1/1",
    "When Grishnákh enters, amass Orcs 2. When you do, until end of turn, gain control of target nonlegendary creature an opponent controls with power less than or equal to the amassed Army's power. Untap that creature. It gains haste until end of turn."
  ]

def grondTheGatebreaker : CardDef :=
  fromOracle [
    "Grond, the Gatebreaker",
    "{3}{B}",
    "Legendary Artifact — Vehicle",
    "5/5",
    "Trample",
    "As long as it's your turn and you control an Army, Grond is an artifact creature.",
    "Crew 3 (Tap any number of creatures you control with total power 3 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def grimaWormtongue : CardDef :=
  fromOracle [
    "Gríma Wormtongue",
    "{2}{B}",
    "Legendary Creature — Human Advisor",
    "1/4",
    "Your opponents can't gain life.",
    "{T}, Sacrifice another creature: Target player loses 1 life. If the sacrificed creature was legendary, amass Orcs 2."
  ]

def gwaihirTheWindlord : CardDef :=
  fromOracle [
    "Gwaihir the Windlord",
    "{4}{W}{U}",
    "Legendary Creature — Bird Noble",
    "4/4",
    "This spell costs {2} less to cast as long as you've drawn two or more cards this turn.",
    "Flying, vigilance",
    "Other Birds you control have vigilance."
  ]

def haradrimSpearmaster : CardDef :=
  fromOracle [
    "Haradrim Spearmaster",
    "{2}{R}",
    "Creature — Human Warrior",
    "2/3",
    "Reach",
    "At the beginning of combat on your turn, another target creature you control gets +1/+0 until end of turn."
  ]

def hewTheEntwood : CardDef :=
  fromOracle [
    "Hew the Entwood",
    "{3}{R}{R}",
    "Sorcery",
    "Sacrifice any number of lands. Reveal the top X cards of your library, where X is the number of lands sacrificed this way. Choose any number of artifact and/or land cards revealed this way. Put all nonland cards chosen this way onto the battlefield, then put all land cards chosen this way onto the battlefield tapped, then put the rest on the bottom of your library in a random order."
  ]

def hobbitsSting : CardDef :=
  fromOracle [
    "Hobbit's Sting",
    "{1}{W}",
    "Instant",
    "Hobbit's Sting deals X damage to target creature, where X is the number of creatures you control plus the number of Foods you control."
  ]

def hornOfGondor : CardDef :=
  fromOracle [
    "Horn of Gondor",
    "{3}",
    "Legendary Artifact",
    "When Horn of Gondor enters, create a 1/1 white Human Soldier creature token.",
    "{3}, {T}: Create X 1/1 white Human Soldier creature tokens, where X is the number of Humans you control."
  ]

def hornOfTheMark : CardDef :=
  fromOracle [
    "Horn of the Mark",
    "{2}",
    "Legendary Artifact",
    "Whenever two or more creatures you control attack a player, look at the top five cards of your library. You may reveal a creature card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def horsesOfTheBruinen : CardDef :=
  fromOracle [
    "Horses of the Bruinen",
    "{3}{U}{U}",
    "Sorcery",
    "Return up to two target creatures to their owners' hands. Scry 1. The Ring tempts you."
  ]

def inheritedEnvelope : CardDef :=
  fromOracle [
    "Inherited Envelope",
    "{3}",
    "Artifact",
    "When this artifact enters, the Ring tempts you.",
    "{T}: Add one mana of any color."
  ]

def iorethOfTheHealingHouse : CardDef :=
  fromOracle [
    "Ioreth of the Healing House",
    "{2}{U}",
    "Legendary Creature — Human Cleric",
    "1/4",
    "{T}: Untap another target permanent.",
    "{T}: Untap two other target legendary creatures."
  ]

def isildursFatefulStrike : CardDef :=
  fromOracle [
    "Isildur's Fateful Strike",
    "{2}{B}{B}",
    "Legendary Instant",
    "(You may cast a legendary instant only if you control a legendary creature or planeswalker.)",
    "Destroy target creature. If its controller has more than four cards in hand, they exile cards from their hand equal to the difference."
  ]

def isolationAtOrthanc : CardDef :=
  fromOracle [
    "Isolation at Orthanc",
    "{3}{U}",
    "Instant",
    "Put target creature into its owner's library second from the top."
  ]

def kingOfTheOathbreakers : CardDef :=
  fromOracle [
    "King of the Oathbreakers",
    "{2}{W}{B}",
    "Legendary Creature — Spirit Noble",
    "3/3",
    "Flying",
    "Whenever King of the Oathbreakers or another Spirit you control becomes the target of a spell, it phases out. (Treat it and anything attached to it as though they don't exist until your next turn.)",
    "Whenever King of the Oathbreakers or another Spirit you control phases in, create a tapped 1/1 white Spirit creature token with flying."
  ]

def knightOfTheKeep : CardDef :=
  fromOracle [
    "Knight of the Keep",
    "{2}{W}",
    "Creature — Human Knight",
    "3/2"
  ]

def lashOfTheBalrog : CardDef :=
  fromOracle [
    "Lash of the Balrog",
    "{B}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice a creature or pay {4}.",
    "Destroy target creature."
  ]

def legolasCounterOfKills : CardDef :=
  fromOracle [
    "Legolas, Counter of Kills",
    "{2}{G}{U}",
    "Legendary Creature — Elf Archer",
    "2/3",
    "Reach",
    "Whenever you scry, if Legolas is tapped, you may untap it. Do this only once each turn.",
    "Whenever a creature an opponent controls dies, put a +1/+1 counter on Legolas."
  ]

def legolasMasterArcher : CardDef :=
  fromOracle [
    "Legolas, Master Archer",
    "{1}{G}{G}",
    "Legendary Creature — Elf Archer",
    "1/4",
    "Reach",
    "Whenever you cast a spell that targets Legolas, put a +1/+1 counter on Legolas.",
    "Whenever you cast a spell that targets a creature you don't control, Legolas deals damage equal to its power to up to one target creature."
  ]

def lembas : CardDef :=
  fromOracle [
    "Lembas",
    "{2}",
    "Artifact — Food",
    "When this artifact enters, scry 1, then draw a card.",
    "{2}, {T}, Sacrifice this artifact: You gain 3 life.",
    "When this artifact is put into a graveyard from the battlefield, its owner shuffles it into their library."
  ]

def lobeliaSackvilleBaggins : CardDef :=
  fromOracle [
    "Lobelia Sackville-Baggins",
    "{2}{B}",
    "Legendary Creature — Halfling Citizen",
    "2/3",
    "Flash",
    "Menace",
    "When Lobelia enters, exile target creature card from an opponent's graveyard that was put there from the battlefield this turn, then create X Treasure tokens, where X is the exiled card's power."
  ]

def longListOfTheEnts : CardDef :=
  fromOracle [
    "Long List of the Ents",
    "{G}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after VI.)",
    "I, II, III, IV, V, VI — Note a creature type that hasn't been noted for this Saga. When you next cast a creature spell of that type this turn, that creature enters with an additional +1/+1 counter on it."
  ]

def lostIsleCalling : CardDef :=
  fromOracle [
    "Lost Isle Calling",
    "{1}{U}",
    "Enchantment",
    "Whenever you scry, put a verse counter on this enchantment.",
    "{4}{U}{U}, Exile this enchantment: Draw a card for each verse counter on this enchantment. If it had seven or more verse counters on it, take an extra turn after this one. Activate only as a sorcery."
  ]

def lostToLegend : CardDef :=
  fromOracle [
    "Lost to Legend",
    "{W}{W}",
    "Instant",
    "Put target nonland historic permanent into its owner's library fourth from the top. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def marchFromTheBlackGate : CardDef :=
  fromOracle [
    "March from the Black Gate",
    "{1}{B}",
    "Enchantment",
    "When this enchantment enters and whenever an Army you control attacks, amass Orcs 1. (Put a +1/+1 counter on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def mauhurUrukHaiCaptain : CardDef :=
  fromOracle [
    "Mauhúr, Uruk-hai Captain",
    "{B}{R}",
    "Legendary Creature — Orc Soldier",
    "2/2",
    "Menace",
    "If one or more +1/+1 counters would be put on an Army, Goblin, or Orc you control, that many plus one +1/+1 counters are put on it instead."
  ]

def meneldorSwiftSavior : CardDef :=
  fromOracle [
    "Meneldor, Swift Savior",
    "{3}{U}",
    "Legendary Creature — Bird Soldier",
    "3/3",
    "Flying",
    "Whenever Meneldor deals combat damage to a player, exile up to one target creature you own, then return it to the battlefield under your control."
  ]

def meriadocBrandybuck : CardDef :=
  fromOracle [
    "Meriadoc Brandybuck",
    "{1}{G}",
    "Legendary Creature — Halfling Citizen",
    "2/2",
    "Whenever one or more Halflings you control attack a player, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def merryEsquireOfRohan : CardDef :=
  fromOracle [
    "Merry, Esquire of Rohan",
    "{R}{W}",
    "Legendary Creature — Halfling Knight",
    "2/2",
    "Haste",
    "Merry has first strike as long as it's equipped.",
    "Whenever you attack with Merry and another legendary creature, draw a card."
  ]

def minesOfMoria : CardDef :=
  fromOracle [
    "Mines of Moria",
    "Legendary Land",
    "Mines of Moria enters tapped unless you control a legendary creature.",
    "{T}: Add {R}.",
    "{3}{R}, {T}, Exile three cards from your graveyard: Create two Treasure tokens."
  ]

def mirkwoodBats : CardDef :=
  fromOracle [
    "Mirkwood Bats",
    "{3}{B}",
    "Creature — Bat",
    "2/3",
    "Flying",
    "Whenever you create or sacrifice a token, each opponent loses 1 life."
  ]

def mirkwoodChanneler : CardDef :=
  fromOracle [
    "Mirkwood Channeler",
    "{3}{G}",
    "Creature — Elf Druid",
    "3/3",
    "At the beginning of combat on your turn, target Elf you control gains trample and gets +X/+X until end of turn, where X is the number of Forests you control."
  ]

def mirkwoodSpider : CardDef :=
  fromOracle [
    "Mirkwood Spider",
    "{G}",
    "Creature — Spider",
    "1/1",
    "Deathtouch",
    "Whenever this creature attacks, target legendary creature you control gains deathtouch until end of turn."
  ]

def mirrorOfGaladriel : CardDef :=
  fromOracle [
    "Mirror of Galadriel",
    "{2}",
    "Legendary Artifact",
    "{5}, {T}: Scry 1, then draw a card. This ability costs {1} less to activate for each legendary creature you control."
  ]

def mirrormereGuardian : CardDef :=
  fromOracle [
    "Mirrormere Guardian",
    "{2}{G}",
    "Creature — Dwarf Soldier",
    "4/2",
    "When this creature dies, the Ring tempts you."
  ]

def mordorMuster : CardDef :=
  fromOracle [
    "Mordor Muster",
    "{1}{B}",
    "Sorcery",
    "You draw a card and you lose 1 life.",
    "Amass Orcs 1. (Put a +1/+1 counter on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def mordorTrebuchet : CardDef :=
  fromOracle [
    "Mordor Trebuchet",
    "{2}{B}",
    "Artifact Creature — Wall",
    "1/4",
    "Defender",
    "Whenever you attack with one or more Goblins and/or Orcs, create a 2/1 colorless Construct artifact creature token with flying named Ballistic Boulder that's tapped and attacking. Sacrifice that token at end of combat."
  ]

def morgulKnifeWound : CardDef :=
  fromOracle [
    "Morgul-Knife Wound",
    "{1}{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets -3/-0 and has \"At the beginning of your upkeep, exile this creature unless you pay 2 life.\""
  ]

def moriaMarauder : CardDef :=
  fromOracle [
    "Moria Marauder",
    "{R}{R}",
    "Creature — Goblin Warrior",
    "1/1",
    "Double strike",
    "Whenever a Goblin or Orc you control deals combat damage to a player, exile the top card of your library. You may play that card this turn."
  ]

def mushroomWatchdogs : CardDef :=
  fromOracle [
    "Mushroom Watchdogs",
    "{1}{G}",
    "Creature — Dog",
    "2/2",
    "Sacrifice a Food: Put a +1/+1 counter on this creature. It gains vigilance until end of turn. Activate only as a sorcery."
  ]

def nastyEnd : CardDef :=
  fromOracle [
    "Nasty End",
    "{1}{B}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice a creature.",
    "Draw two cards. If the sacrificed creature was legendary, draw three cards instead."
  ]

def nazgul : CardDef :=
  fromOracle [
    "Nazgûl",
    "{2}{B}",
    "Creature — Wraith Knight",
    "1/2",
    "Deathtouch",
    "When this creature enters, the Ring tempts you.",
    "Whenever the Ring tempts you, put a +1/+1 counter on each Wraith you control.",
    "A deck can have up to nine cards named Nazgûl."
  ]

def nimbleHobbit : CardDef :=
  fromOracle [
    "Nimble Hobbit",
    "{1}{W}",
    "Creature — Halfling Peasant",
    "1/3",
    "Whenever this creature attacks, you may sacrifice a Food or pay {2}{W}. When you do, tap target creature an opponent controls."
  ]

def nowForWrathNowForRuin : CardDef :=
  fromOracle [
    "Now for Wrath, Now for Ruin!",
    "{3}{W}",
    "Sorcery",
    "Put a +1/+1 counter on each creature you control. They gain vigilance until end of turn. The Ring tempts you."
  ]

def oathOfTheGreyHost : CardDef :=
  fromOracle [
    "Oath of the Grey Host",
    "{3}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — You and target opponent each create a Food token.",
    "II — Each opponent loses 3 life. Create a Treasure token.",
    "III — Create three tapped 1/1 white Spirit creature tokens with flying."
  ]

def oldManWillow : CardDef :=
  fromOracle [
    "Old Man Willow",
    "{2}{B}{G}",
    "Legendary Creature — Treefolk",
    "*/*",
    "Old Man Willow's power and toughness are each equal to the number of lands you control.",
    "Whenever Old Man Willow attacks, you may sacrifice another creature or a token. When you do, target creature an opponent controls gets -2/-2 until end of turn."
  ]

def oneRingToRuleThemAll : CardDef :=
  fromOracle [
    "One Ring to Rule Them All",
    "{2}{B}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — The Ring tempts you, then each player mills cards equal to your Ring-bearer's power.",
    "II — Destroy all nonlegendary creatures.",
    "III — Each opponent loses 1 life for each creature card in that player's graveyard."
  ]

def orcishMedicine : CardDef :=
  fromOracle [
    "Orcish Medicine",
    "{1}{B}",
    "Instant",
    "Target creature gains your choice of lifelink or indestructible until end of turn.",
    "Amass Orcs 1. (Put a +1/+1 counter on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def peregrinTook : CardDef :=
  fromOracle [
    "Peregrin Took",
    "{2}{G}",
    "Legendary Creature — Halfling Citizen",
    "2/3",
    "If one or more tokens would be created under your control, those tokens plus an additional Food token are created instead. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Sacrifice three Foods: Draw a card."
  ]

def phialOfGaladriel : CardDef :=
  fromOracle [
    "Phial of Galadriel",
    "{3}",
    "Legendary Artifact",
    "If you would draw a card while you have no cards in hand, draw two cards instead.",
    "If you would gain life while you have 5 or less life, you gain twice that much life instead.",
    "{T}: Add one mana of any color."
  ]

def pippinsBravery : CardDef :=
  fromOracle [
    "Pippin's Bravery",
    "{G}",
    "Instant",
    "You may sacrifice a Food. If you do, target creature gets +4/+4 until end of turn. Otherwise, that creature gets +2/+2 until end of turn."
  ]

def pippinGuardOfTheCitadel : CardDef :=
  fromOracle [
    "Pippin, Guard of the Citadel",
    "{W}{U}",
    "Legendary Creature — Halfling Soldier",
    "2/2",
    "Vigilance, ward {1}",
    "{T}: Another target creature you control gains protection from the card type of your choice until end of turn. (It can't be blocked, targeted, dealt damage, enchanted, or equipped by anything of that type.)"
  ]

def pressTheEnemy : CardDef :=
  fromOracle [
    "Press the Enemy",
    "{2}{U}{U}",
    "Instant",
    "Return target spell or nonland permanent an opponent controls to its owner's hand. You may cast an instant or sorcery spell with equal or lesser mana value from your hand without paying its mana cost."
  ]

def princeImrahilTheFair : CardDef :=
  fromOracle [
    "Prince Imrahil the Fair",
    "{W}{U}",
    "Legendary Creature — Human Noble",
    "2/2",
    "Whenever you draw your second card each turn, create a 1/1 white Human Soldier creature token."
  ]

def protectorOfGondor : CardDef :=
  fromOracle [
    "Protector of Gondor",
    "{3}{W}",
    "Creature — Human Soldier",
    "3/3",
    "When this creature enters, create a 1/1 white Human Soldier creature token."
  ]

def quarrelsEnd : CardDef :=
  fromOracle [
    "Quarrel's End",
    "{2}{R}",
    "Sorcery",
    "As an additional cost to cast this spell, discard a card.",
    "Draw two cards and create a 1/1 white Human Soldier creature token."
  ]

def quickbeamUpstartEnt : CardDef :=
  fromOracle [
    "Quickbeam, Upstart Ent",
    "{4}{G}{G}",
    "Legendary Creature — Treefolk",
    "5/6",
    "Whenever Quickbeam or another Treefolk you control enters, up to two target creatures each get +2/+2 and gain trample until end of turn."
  ]

def radagastTheBrown : CardDef :=
  fromOracle [
    "Radagast the Brown",
    "{2}{G}{G}",
    "Legendary Creature — Avatar Wizard",
    "2/5",
    "Whenever Radagast or another nontoken creature you control enters, look at the top X cards of your library, where X is that creature's mana value. You may reveal a creature card that doesn't share a creature type with a creature you control from among those cards and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def rallyAtTheHornburg : CardDef :=
  fromOracle [
    "Rally at the Hornburg",
    "{1}{R}",
    "Sorcery",
    "Create two 1/1 white Human Soldier creature tokens. Humans you control gain haste until end of turn."
  ]

def rangersFirebrand : CardDef :=
  fromOracle [
    "Ranger's Firebrand",
    "{R}",
    "Sorcery",
    "Ranger's Firebrand deals 2 damage to any target. The Ring tempts you."
  ]

def rangersOfIthilien : CardDef :=
  fromOracle [
    "Rangers of Ithilien",
    "{2}{U}{U}",
    "Creature — Human Ranger",
    "3/3",
    "Vigilance",
    "When this creature enters, gain control of up to one target creature with lesser power for as long as you control this creature. Then the Ring tempts you."
  ]

def relentlessRohirrim : CardDef :=
  fromOracle [
    "Relentless Rohirrim",
    "{3}{R}",
    "Creature — Human Knight",
    "4/3",
    "When this creature enters, the Ring tempts you."
  ]

def reviveTheShire : CardDef :=
  fromOracle [
    "Revive the Shire",
    "{1}{G}",
    "Sorcery",
    "Return target permanent card from your graveyard to your hand. Create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def ridersOfTheMark : CardDef :=
  fromOracle [
    "Riders of the Mark",
    "{6}{R}",
    "Creature — Human Knight",
    "7/4",
    "Affinity for Humans (This spell costs {1} less to cast for each Human you control.)",
    "Trample, haste",
    "At the beginning of your end step, if this creature attacked this turn, return it to its owner's hand. If you do, create a number of 1/1 white Human Soldier creature tokens equal to its toughness."
  ]

def ringsight : CardDef :=
  fromOracle [
    "Ringsight",
    "{1}{U}{B}",
    "Sorcery",
    "The Ring tempts you. Search your library for a card that shares a color with a legendary creature you control, reveal it, put it into your hand, then shuffle."
  ]

def ringwraiths : CardDef :=
  fromOracle [
    "Ringwraiths",
    "{4}{B}{B}",
    "Creature — Wraith Knight",
    "5/5",
    "When this creature enters, target creature an opponent controls gets -3/-3 until end of turn. If that creature is legendary, its controller loses 3 life.",
    "When the Ring tempts you, return this card from your graveyard to your hand."
  ]

def riseOfTheWitchKing : CardDef :=
  fromOracle [
    "Rise of the Witch-king",
    "{2}{B}{G}",
    "Sorcery",
    "Each player sacrifices a creature of their choice. If you sacrificed a creature this way, you may return another permanent card from your graveyard to the battlefield."
  ]

def risingOfTheDay : CardDef :=
  fromOracle [
    "Rising of the Day",
    "{2}{R}",
    "Enchantment",
    "Creatures you control have haste.",
    "Legendary creatures you control get +1/+0."
  ]

def rohirrimLancer : CardDef :=
  fromOracle [
    "Rohirrim Lancer",
    "{R}",
    "Creature — Human Knight",
    "1/1",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When this creature dies, the Ring tempts you."
  ]

def rosieCottonOfSouthLane : CardDef :=
  fromOracle [
    "Rosie Cotton of South Lane",
    "{2}{W}",
    "Legendary Creature — Halfling Peasant",
    "1/1",
    "When Rosie Cotton enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Whenever you create a token, put a +1/+1 counter on target creature you control other than Rosie Cotton."
  ]

def rushTheRoom : CardDef :=
  fromOracle [
    "Rush the Room",
    "{R}",
    "Instant",
    "Target creature gets +1/+0 and gains first strike until end of turn. If it's a Goblin or Orc, it also gains haste until end of turn."
  ]

def samsDesperateRescue : CardDef :=
  fromOracle [
    "Sam's Desperate Rescue",
    "{B}",
    "Sorcery",
    "Return target creature card from your graveyard to your hand. The Ring tempts you."
  ]

def samwiseGamgee : CardDef :=
  fromOracle [
    "Samwise Gamgee",
    "{G}{W}",
    "Legendary Creature — Halfling Peasant",
    "2/2",
    "Whenever another nontoken creature you control enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Sacrifice three Foods: Return target historic card from your graveyard to your hand. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def samwiseTheStouthearted : CardDef :=
  fromOracle [
    "Samwise the Stouthearted",
    "{1}{W}",
    "Legendary Creature — Halfling Peasant",
    "2/1",
    "Flash",
    "When Samwise enters, choose up to one target permanent card in your graveyard that was put there from the battlefield this turn. Return it to your hand. Then the Ring tempts you."
  ]

def saradocMasterOfBuckland : CardDef :=
  fromOracle [
    "Saradoc, Master of Buckland",
    "{3}{W}",
    "Legendary Creature — Halfling Citizen",
    "2/4",
    "Whenever Saradoc or another nontoken creature you control with power 2 or less enters, create a 1/1 white Halfling creature token.",
    "Tap two other untapped Halflings you control: Saradoc gets +2/+0 and gains lifelink until end of turn."
  ]

def sarumanTheWhite : CardDef :=
  fromOracle [
    "Saruman the White",
    "{4}{U}",
    "Legendary Creature — Avatar Wizard",
    "4/4",
    "Ward {2}",
    "Whenever you cast your second spell each turn, amass Orcs 2. (Put two +1/+1 counters on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def sarumansTrickery : CardDef :=
  fromOracle [
    "Saruman's Trickery",
    "{1}{U}{U}",
    "Instant",
    "Counter target spell.",
    "Amass Orcs 1. (Put a +1/+1 counter on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def sauronsRansom : CardDef :=
  fromOracle [
    "Sauron's Ransom",
    "{1}{U}{B}",
    "Instant",
    "Choose an opponent. They look at the top four cards of your library and separate them into a face-down pile and a face-up pile. Put one pile into your hand and the other into your graveyard. The Ring tempts you."
  ]

def sauronTheNecromancer : CardDef :=
  fromOracle [
    "Sauron, the Necromancer",
    "{3}{B}{B}",
    "Legendary Creature — Avatar Horror",
    "4/4",
    "Menace",
    "Whenever Sauron attacks, exile target creature card from your graveyard. Create a tapped and attacking token that's a copy of that card, except it's a 3/3 black Wraith with menace. At the beginning of the next end step, exile that token unless Sauron is your Ring-bearer."
  ]

def scrollOfIsildur : CardDef :=
  fromOracle [
    "Scroll of Isildur",
    "{2}{U}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Gain control of up to one target artifact for as long as you control this Saga. The Ring tempts you.",
    "II — Tap up to two target creatures. Put a stun counter on each of them.",
    "III — Draw a card for each tapped creature target opponent controls."
  ]

def secondBreakfast : CardDef :=
  fromOracle [
    "Second Breakfast",
    "{2}{W}",
    "Instant",
    "Up to two target creatures each get +2/+1 until end of turn. Create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def shadowfaxLordOfHorses : CardDef :=
  fromOracle [
    "Shadowfax, Lord of Horses",
    "{3}{R}{W}",
    "Legendary Creature — Horse",
    "4/4",
    "Horses you control have haste. (They can attack and {T} as soon as they come under your control.)",
    "Whenever Shadowfax attacks, you may put a creature card with lesser power from your hand onto the battlefield tapped and attacking."
  ]

def shagratLootBearer : CardDef :=
  fromOracle [
    "Shagrat, Loot Bearer",
    "{2}{B}{R}",
    "Legendary Creature — Orc Soldier",
    "4/4",
    "Whenever Shagrat attacks, attach up to one target Equipment to it. Then amass Orcs X, where X is the number of Equipment attached to Shagrat. (Control of the Equipment doesn't change. To amass Orcs X, put X +1/+1 counters on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def sharkeyTyrantOfTheShire : CardDef :=
  fromOracle [
    "Sharkey, Tyrant of the Shire",
    "{2}{U}{B}",
    "Legendary Creature — Avatar Rogue",
    "2/4",
    "Activated abilities of lands your opponents control can't be activated unless they're mana abilities.",
    "Sharkey has all activated abilities of lands your opponents control except mana abilities.",
    "Mana of any type can be spent to activate Sharkey's abilities."
  ]

def shelobsAmbush : CardDef :=
  fromOracle [
    "Shelob's Ambush",
    "{B}",
    "Instant",
    "Target creature gets +1/+2 and gains deathtouch until end of turn. Create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def shelobChildOfUngoliant : CardDef :=
  fromOracle [
    "Shelob, Child of Ungoliant",
    "{4}{B}{G}",
    "Legendary Creature — Spider Demon",
    "8/8",
    "Deathtouch, ward {2}",
    "Other Spiders you control have deathtouch and ward {2}.",
    "Whenever another creature dealt damage this turn by a Spider you controlled dies, create a token that's a copy of that creature, except it's a Food artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life,\" and it loses all other card types."
  ]

def shireScarecrow : CardDef :=
  fromOracle [
    "Shire Scarecrow",
    "{2}",
    "Artifact Creature — Scarecrow",
    "0/3",
    "Defender",
    "{1}: Add one mana of any color. Activate only once each turn."
  ]

def shireShirriff : CardDef :=
  fromOracle [
    "Shire Shirriff",
    "{1}{W}",
    "Creature — Halfling Soldier",
    "2/2",
    "Vigilance",
    "When this creature enters, you may sacrifice a token. When you do, exile target creature an opponent controls until this creature leaves the battlefield."
  ]

def shireTerrace : CardDef :=
  fromOracle [
    "Shire Terrace",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}, Sacrifice this land: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def shortcutToMushrooms : CardDef :=
  fromOracle [
    "Shortcut to Mushrooms",
    "{1}{G}",
    "Enchantment",
    "When this enchantment enters, the Ring tempts you.",
    "At the beginning of your end step, if a permanent you controlled left the battlefield this turn, put a +1/+1 counter on target creature you control."
  ]

def showerOfArrows : CardDef :=
  fromOracle [
    "Shower of Arrows",
    "{2}{G}",
    "Instant",
    "Destroy target artifact, enchantment, or creature with flying. Scry 1."
  ]

def slipOnTheRing : CardDef :=
  fromOracle [
    "Slip On the Ring",
    "{1}{W}",
    "Instant",
    "Exile target creature you own, then return it to the battlefield under your control. The Ring tempts you."
  ]

def smeagolHelpfulGuide : CardDef :=
  fromOracle [
    "Sméagol, Helpful Guide",
    "{1}{B}{G}",
    "Legendary Creature — Halfling Horror",
    "4/2",
    "At the beginning of your end step, if a creature died under your control this turn, the Ring tempts you.",
    "Whenever the Ring tempts you, target opponent reveals cards from the top of their library until they reveal a land card. Put that card onto the battlefield tapped under your control and the rest into their graveyard."
  ]

def snarlingWarg : CardDef :=
  fromOracle [
    "Snarling Warg",
    "{3}{B}",
    "Creature — Wolf",
    "3/4",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "As long as you control a Goblin or Orc, this creature gets +1/+0."
  ]

def soothingOfSmeagol : CardDef :=
  fromOracle [
    "Soothing of Sméagol",
    "{1}{U}",
    "Instant",
    "Return target nontoken creature to its owner's hand. The Ring tempts you."
  ]

def spitefulBanditry : CardDef :=
  fromOracle [
    "Spiteful Banditry",
    "{X}{R}{R}",
    "Enchantment",
    "When this enchantment enters, it deals X damage to each creature.",
    "Whenever one or more creatures your opponents control die, you create a Treasure token. This ability triggers only once each turn."
  ]

def stalwartsOfOsgiliath : CardDef :=
  fromOracle [
    "Stalwarts of Osgiliath",
    "{4}{W}",
    "Creature — Human Soldier",
    "4/3",
    "When this creature enters, the Ring tempts you.",
    "Whenever you draw your second card each turn, put a +1/+1 counter on this creature."
  ]

def stewTheConeys : CardDef :=
  fromOracle [
    "Stew the Coneys",
    "{2}{G}",
    "Instant",
    "Target creature you control deals damage equal to its power to target creature you don't control. Create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def stingTheGlintingDagger : CardDef :=
  fromOracle [
    "Sting, the Glinting Dagger",
    "{2}",
    "Legendary Artifact — Equipment",
    "Equipped creature gets +1/+1 and has haste.",
    "At the beginning of each combat, untap equipped creature.",
    "Equipped creature has first strike as long as it's blocking or blocked by a Goblin or Orc.",
    "Equip {2}"
  ]

def stoneOfErech : CardDef :=
  fromOracle [
    "Stone of Erech",
    "{1}",
    "Legendary Artifact",
    "If a creature an opponent controls would die, exile it instead.",
    "{2}, {T}, Sacrifice Stone of Erech: Exile target player's graveyard. Draw a card."
  ]

def stormOfSaruman : CardDef :=
  fromOracle [
    "Storm of Saruman",
    "{4}{U}{U}",
    "Enchantment",
    "Ward {3}",
    "Whenever you cast your second spell each turn, copy it, except the copy isn't legendary. You may choose new targets for the copy. (A copy of a permanent spell becomes a token.)"
  ]

def striderRangerOfTheNorth : CardDef :=
  fromOracle [
    "Strider, Ranger of the North",
    "{2}{R}{G}",
    "Legendary Creature — Human Ranger",
    "4/4",
    "Landfall — Whenever a land you control enters, target creature gets +1/+1 until end of turn. Then if that creature has power 4 or greater, it gains first strike until end of turn."
  ]

def surroundedByOrcs : CardDef :=
  fromOracle [
    "Surrounded by Orcs",
    "{3}{U}",
    "Sorcery",
    "Amass Orcs 3, then target player mills X cards, where X is the amassed Army's power. (To amass Orcs 3, put three +1/+1 counters on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def swarmingOfMoria : CardDef :=
  fromOracle [
    "Swarming of Moria",
    "{2}{R}",
    "Sorcery",
    "Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Amass Orcs 2. (Put two +1/+1 counters on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def taleOfTinuviel : CardDef :=
  fromOracle [
    "Tale of Tinúviel",
    "{3}{W}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Target creature you control gains indestructible for as long as you control this Saga.",
    "II — Return target creature card from your graveyard to the battlefield.",
    "III — Up to two target creatures you control each gain lifelink until end of turn."
  ]

def theBalrogDurinsBane : CardDef :=
  fromOracle [
    "The Balrog, Durin's Bane",
    "{5}{B}{R}",
    "Legendary Creature — Avatar Demon",
    "7/5",
    "This spell costs {1} less to cast for each permanent sacrificed this turn.",
    "Haste",
    "The Balrog can't be blocked except by legendary creatures.",
    "When The Balrog dies, destroy target artifact or creature an opponent controls."
  ]

def theBalrogFlameOfUdun : CardDef :=
  fromOracle [
    "The Balrog, Flame of Udûn",
    "{3}{B}{R}",
    "Legendary Creature — Avatar Demon",
    "7/7",
    "Trample",
    "When a legendary creature an opponent controls dies, put The Balrog on the bottom of its owner's library."
  ]

def theBathSong : CardDef :=
  fromOracle [
    "The Bath Song",
    "{3}{U}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II — Draw two cards, then discard a card.",
    "III — Shuffle any number of target cards from your graveyard into your library. Add {U}{U}."
  ]

def theBattleOfBywater : CardDef :=
  fromOracle [
    "The Battle of Bywater",
    "{1}{W}{W}",
    "Sorcery",
    "Destroy all creatures with power 3 or greater. Then create a Food token for each creature you control. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def theBlackBreath : CardDef :=
  fromOracle [
    "The Black Breath",
    "{2}{B}",
    "Sorcery",
    "Creatures your opponents control get -1/-1 until end of turn. The Ring tempts you."
  ]

def theGreyHavens : CardDef :=
  fromOracle [
    "The Grey Havens",
    "Legendary Land",
    "When The Grey Havens enters, scry 1.",
    "{T}: Add {C}.",
    "{T}: Add one mana of any color among legendary creature cards in your graveyard."
  ]

def theMouthOfSauron : CardDef :=
  fromOracle [
    "The Mouth of Sauron",
    "{3}{U}{B}",
    "Legendary Creature — Human Advisor",
    "3/4",
    "When The Mouth of Sauron enters, target player mills three cards. Then amass Orcs X, where X is the number of instant and sorcery cards in that player's graveyard. (Put X +1/+1 counters on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def theRingGoesSouth : CardDef :=
  fromOracle [
    "The Ring Goes South",
    "{3}{G}",
    "Sorcery",
    "The Ring tempts you. Then reveal cards from the top of your library until you reveal X land cards, where X is the number of legendary creatures you control. Put those land cards onto the battlefield tapped and the rest on the bottom of your library in a random order."
  ]

def theTormentOfGollum : CardDef :=
  fromOracle [
    "The Torment of Gollum",
    "{3}{B}",
    "Sorcery",
    "Target opponent reveals their hand. You choose a nonland card from it. That player discards that card.",
    "Amass Orcs 2. (Put two +1/+1 counters on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def theWatcherInTheWater : CardDef :=
  fromOracle [
    "The Watcher in the Water",
    "{3}{U}{U}",
    "Legendary Creature — Kraken",
    "9/9",
    "The Watcher in the Water enters tapped with nine stun counters on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Whenever you draw a card during an opponent's turn, create a 1/1 blue Tentacle creature token.",
    "Whenever a Tentacle you control dies, untap up to one target Kraken and put a stun counter on up to one target nonland permanent."
  ]

def thereAndBackAgain : CardDef :=
  fromOracle [
    "There and Back Again",
    "{3}{R}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Up to one target creature can't block for as long as you control this Saga. The Ring tempts you.",
    "II — Search your library for a Mountain card, put it onto the battlefield, then shuffle.",
    "III — Create Smaug, a legendary 6/6 red Dragon creature token with flying, haste, and \"When Smaug dies, create fourteen Treasure tokens.\""
  ]

def theodenKingOfRohan : CardDef :=
  fromOracle [
    "Théoden, King of Rohan",
    "{1}{R}{W}",
    "Legendary Creature — Human Noble",
    "2/3",
    "Whenever Théoden or another Human you control enters, target creature gains double strike until end of turn."
  ]

def tookReaper : CardDef :=
  fromOracle [
    "Took Reaper",
    "{1}{W}",
    "Creature — Halfling Peasant",
    "2/1",
    "When this creature dies, the Ring tempts you."
  ]

def treasonOfIsengard : CardDef :=
  fromOracle [
    "Treason of Isengard",
    "{2}{U}",
    "Sorcery",
    "Put up to one target instant or sorcery card from your graveyard on top of your library.",
    "Amass Orcs 2. (To amass Orcs 2, put two +1/+1 counters on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def uglukOfTheWhiteHand : CardDef :=
  fromOracle [
    "Uglúk of the White Hand",
    "{2}{B}{R}",
    "Legendary Creature — Orc Soldier",
    "3/3",
    "Whenever another creature you control dies, put a +1/+1 counter on Uglúk. If that creature was a Goblin or Orc, put two +1/+1 counters on Uglúk instead."
  ]

def urukHaiBerserker : CardDef :=
  fromOracle [
    "Uruk-hai Berserker",
    "{2}{B}",
    "Creature — Orc Berserker",
    "3/2",
    "When this creature enters, the Ring tempts you."
  ]

def voraciousFellBeast : CardDef :=
  fromOracle [
    "Voracious Fell Beast",
    "{4}{B}{B}",
    "Creature — Drake Beast",
    "4/4",
    "Flying",
    "When this creature enters, each opponent sacrifices a creature of their choice. Create a Food token for each creature sacrificed this way. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def warOfTheLastAlliance : CardDef :=
  fromOracle [
    "War of the Last Alliance",
    "{3}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II — Search your library for a legendary creature card, reveal it, put it into your hand, then shuffle.",
    "III — Creatures you control gain double strike until end of turn. The Ring tempts you."
  ]

def warbeastOfGorgoroth : CardDef :=
  fromOracle [
    "Warbeast of Gorgoroth",
    "{4}{R}",
    "Creature — Beast",
    "5/4",
    "Whenever this creature or another creature you control with power 4 or greater dies, amass Orcs 2. (Put two +1/+1 counters on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def wargRider : CardDef :=
  fromOracle [
    "Warg Rider",
    "{4}{B}",
    "Creature — Orc Warrior",
    "4/3",
    "Menace",
    "Other Orcs and Goblins you control have menace.",
    "At the beginning of combat on your turn, amass Orcs 2. (Put two +1/+1 counters on an Army you control. It's also an Orc. If you don't control an Army, create a 0/0 black Orc Army creature token first.)"
  ]

def wizardsRockets : CardDef :=
  fromOracle [
    "Wizard's Rockets",
    "{1}",
    "Artifact",
    "This artifact enters tapped.",
    "{X}, {T}, Sacrifice this artifact: Add X mana in any combination of colors.",
    "When this artifact is put into a graveyard from the battlefield, draw a card."
  ]

def wosePathfinder : CardDef :=
  fromOracle [
    "Wose Pathfinder",
    "{1}{G}",
    "Creature — Human Shaman",
    "1/1",
    "{T}: Add one mana of any color.",
    "{6}{G}, {T}: Another target creature gets +3/+3 and gains trample until end of turn."
  ]

def youCannotPass : CardDef :=
  fromOracle [
    "You Cannot Pass!",
    "{W}",
    "Instant",
    "Destroy target creature that blocked or was blocked by a legendary creature this turn."
  ]

def eomerOfTheRiddermark : CardDef :=
  fromOracle [
    "Éomer of the Riddermark",
    "{4}{R}",
    "Legendary Creature — Human Knight",
    "5/4",
    "Haste",
    "Whenever Éomer attacks, if you control a creature with the greatest power among creatures on the battlefield, create a 1/1 white Human Soldier creature token."
  ]

def eomerMarshalOfRohan : CardDef :=
  fromOracle [
    "Éomer, Marshal of Rohan",
    "{2}{R}{R}",
    "Legendary Creature — Human Knight",
    "4/4",
    "Haste",
    "Whenever one or more other attacking legendary creatures you control die, untap all creatures you control. After this phase, there is an additional combat phase. This ability triggers only once each turn."
  ]

def eowynFearlessKnight : CardDef :=
  fromOracle [
    "Éowyn, Fearless Knight",
    "{2}{R}{W}",
    "Legendary Creature — Human Knight",
    "3/4",
    "Haste",
    "When Éowyn enters, exile target creature an opponent controls with greater power. Legendary creatures you control gain protection from each of that creature's colors until end of turn."
  ]

def eowynLadyOfRohan : CardDef :=
  fromOracle [
    "Éowyn, Lady of Rohan",
    "{2}{W}",
    "Legendary Creature — Human Noble",
    "2/4",
    "At the beginning of combat on your turn, target creature gains your choice of first strike or vigilance until end of turn. If that creature is equipped, it gains first strike and vigilance until end of turn instead.",
    "Equip abilities you activate cost {1} less to activate."
  ]

/-- Every unique playable card in *The Lord of the Rings: Tales of Middle-earth* (LTR). -/
@[irreducible, noinline] def lordOfTheRingsTalesOfMiddleEarthCards : Array CardDef := #[
  andurilFlameOfTheWest, aragornAndArwenWed, aragornCompanyLeader, aragornTheUniter,
  arwenUndomiel, arwensGift, arwenMortalQueen, assaultOnOsgiliath,
  bagEndPorter, banishFromEdoras, baradDur, barrowBlade,
  battleScarredGoblin, bewitchingLeechcraft, bilboSRing, bilboRetiredBurglar,
  billFernyBreeSwindler, billThePony, birthdayEscape, bitterDownfall,
  bombadilsSong, bookOfMazarbul, borneUponAWind, boromirWardenOfTheTower,
  brandywineFarmer, breakingOfTheFellowship, butterburBreeInnkeeper, callOfTheRing,
  captainOfUmbar, castIntoTheFire, celebornTheWise, chanceMetElves,
  cirithUngolPatrol, claimThePrecious, councilsDeliberation, dawnOfANewAge,
  deceiveTheMessenger, delightedHalfling, denethorRulingSteward, displayOfPower,
  doorsOfDurin, dreadfulAsTheStorm, dunlandCrebain, dunedainBlade,
  dunedainRangers, eagleOfDeliverance, eaglesOfTheNorth, eastMarkCavalier,
  easterlingVanguard, eastfarthingFarmer, elanorGardner, elrondLordOfRivendell,
  elrondMasterOfHealing, elvenChorus, elvenFarsight, elvishMariner,
  enragedHuorn, entsFury, entDraughtBasin, entishRestoration,
  ereborFlamesmith, erkenbrandLordOfWestfold, errandRiderOfGondor, escapeFromOrthanc,
  esquireOfTheKing, fallOfCairAndros, fallOfGilGalad, fangornTreeShepherd,
  faramirFieldCommander, faramirPrinceOfIthilien, fearFireFoes, fieryInscription,
  fireOfOrthanc, firesOfMountDoom, flameOfAnor, floweringOfTheWhiteTree,
  fogOnTheBarrowDowns, forayOfOrcs, forest, forgeAnew,
  friendlyRivalry, frodoBaggins, frodoDeterminedHero, frodoSauronsBane,
  galadhrimBow, galadhrimGuide, galadrielOfLothlorien, galadrielGiftGiver,
  gandalfTheGrey, gandalfTheWhite, gandalfsSanction, gandalfFriendOfTheShire,
  gandalfWhiteRider, generousEnt, giftOfStrands, gimlisAxe,
  gimlisFury, gimliCounterOfKills, gimliMournfulAvenger, glamdring,
  glorfindelDauntlessRescuer, gloriousGale, gloinDwarfEmissary, goblinAssailant,
  goblinFireleaper, goldberryRiverDaughter, gollumsBite, gollumPatientPlotter,
  gollumSchemingGuide, gorbagOfMinasMorgul, gothmogMorgulLieutenant, greatHallOfTheCitadel,
  greyHavensNavigator, grishnakhBrashInstigator, grondTheGatebreaker, grimaWormtongue,
  gwaihirTheWindlord, haradrimSpearmaster, hauntOfTheDeadMarshes, hewTheEntwood,
  hithlainKnots, hobbitsSting, hornOfGondor, hornOfTheMark,
  horsesOfTheBruinen, improvisedClub, inheritedEnvelope, iorethOfTheHealingHouse,
  isildursFatefulStrike, island, isolationAtOrthanc, ithilienKingfisher,
  kingOfTheOathbreakers, knightOfTheKeep, knightsOfDolAmroth, landrovalHorizonWitness,
  lashOfTheBalrog, lastMarchOfTheEnts, legolasCounterOfKills, legolasMasterArcher,
  lembas, lobeliaSackvilleBaggins, longListOfTheEnts, lostIsleCalling,
  lostToLegend, lothlorienLookout, lothoCorruptShirriff, lorienRevealed,
  manyPartings, marchFromTheBlackGate, mauhurUrukHaiCaptain, meneldorSwiftSavior,
  meriadocBrandybuck, merryEsquireOfRohan, minasTirith, minasTirithGarrison,
  minesOfMoria, mirkwoodBats, mirkwoodChanneler, mirkwoodSpider,
  mirrorOfGaladriel, mirrormereGuardian, mithrilCoat, mordorMuster,
  mordorTrebuchet, morgulKnifeWound, moriaMarauder, mountDoom,
  mountain, mushroomWatchdogs, nastyEnd, nazgul,
  nimbleHobbit, nimrodelWatcher, nowForWrathNowForRuin, oathOfTheGreyHost,
  oldManWillow, oliphaunt, ologHaiCrusher, oneRingToRuleThemAll,
  orcishBowmasters, orcishMedicine, palantirOfOrthanc, pelargirSurvivor,
  peregrinTook, phialOfGaladriel, pippinsBravery, pippinGuardOfTheCitadel,
  plains, pressTheEnemy, princeImrahilTheFair, protectorOfGondor,
  quarrelsEnd, quickbeamUpstartEnt, radagastTheBrown, rallyAtTheHornburg,
  rangersFirebrand, rangersOfIthilien, relentlessRohirrim, reprieve,
  reviveTheShire, ridersOfTheMark, ringsight, ringwraiths,
  riseOfTheWitchKing, risingOfTheDay, rivendell, rohirrimLancer,
  rosieCottonOfSouthLane, rushTheRoom, samsDesperateRescue, samwiseGamgee,
  samwiseTheStouthearted, saradocMasterOfBuckland, sarumanOfManyColors, sarumanTheWhite,
  sarumansTrickery, sauronsRansom, sauronTheDarkLord, sauronTheLidlessEye,
  sauronTheNecromancer, scrollOfIsildur, secondBreakfast, shadowSummoning,
  shadowOfTheEnemy, shadowfaxLordOfHorses, shagratLootBearer, sharkeyTyrantOfTheShire,
  shelobsAmbush, shelobChildOfUngoliant, shireScarecrow, shireShirriff,
  shireTerrace, shortcutToMushrooms, showerOfArrows, slipOnTheRing,
  smiteTheDeathless, smeagolHelpfulGuide, snarlingWarg, soldierOfTheGreyHost,
  soothingOfSmeagol, spitefulBanditry, stalwartsOfOsgiliath, sternScolding,
  stewTheConeys, stingTheGlintingDagger, stoneOfErech, stormOfSaruman,
  striderRangerOfTheNorth, surroundedByOrcs, swamp, swarmingOfMoria,
  taleOfTinuviel, theBalrogDurinsBane, theBalrogFlameOfUdun, theBathSong,
  theBattleOfBywater, theBlackBreath, theGreyHavens, theMouthOfSauron,
  theOneRing, theRingGoesSouth, theShire, theTormentOfGollum,
  theWatcherInTheWater, thereAndBackAgain, theodenKingOfRohan, tomBombadil,
  tookReaper, trailblazersBoots, treasonOfIsengard, trollOfKhazadDum,
  uglukOfTheWhiteHand, urukHaiBerserker, voraciousFellBeast, warOfTheLastAlliance,
  warbeastOfGorgoroth, wargRider, westfoldRider, willowWind,
  witchKingOfAngmar, witchKingBringerOfRuin, wizardsRockets, wosePathfinder,
  youCannotPass, eomerOfTheRiddermark, eomerMarshalOfRohan, eowynFearlessKnight,
  eowynLadyOfRohan
]

end Mtg.Engine.Catalog
