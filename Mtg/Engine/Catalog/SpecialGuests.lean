import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.StarTrekCommander

/-!
# Special Guests catalog

Oracle characteristics for every unique card in Special Guests (SPG).
Each new card is defined by its official Gatherer printed text; reprints
already present in `RealityFractureCommander` or `StarTrekCommander` are
reused directly.

Source: Gatherer set `SPG` (https://gatherer.wizards.com/sets/SPG).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def lordOfAtlantis : CardDef :=
  fromOracle [
    "Lord of Atlantis",
    "{U}{U}",
    "Creature — Merfolk",
    "2/2",
    "Other Merfolk get +1/+1 and have islandwalk. (They can't be blocked as long as defending player controls an Island.)"
  ]

def malcolmKeenEyedNavigator : CardDef :=
  fromOracle [
    "Malcolm, Keen-Eyed Navigator",
    "{2}{U}",
    "Legendary Creature — Siren Pirate",
    "2/2",
    "Flying",
    "Whenever one or more Pirates you control deal damage to your opponents, you create a Treasure token for each opponent dealt damage. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Partner (You can have two commanders if both have partner.)"
  ]

def bridgeFromBelow : CardDef :=
  fromOracle [
    "Bridge from Below",
    "{B}{B}{B}",
    "Enchantment",
    "Whenever a nontoken creature is put into your graveyard from the battlefield, if this card is in your graveyard, create a 2/2 black Zombie creature token.",
    "When a creature is put into an opponent's graveyard from the battlefield, if this card is in your graveyard, exile this card."
  ]

def mephidrossVampire : CardDef :=
  fromOracle [
    "Mephidross Vampire",
    "{4}{B}{B}",
    "Creature — Vampire",
    "3/4",
    "Flying",
    "Each creature you control is a Vampire in addition to its other creature types and has \"Whenever this creature deals damage to a creature, put a +1/+1 counter on this creature.\""
  ]

def pitilessPlunderer : CardDef :=
  fromOracle [
    "Pitiless Plunderer",
    "{3}{B}",
    "Creature — Human Pirate",
    "1/4",
    "Whenever another creature you control dies, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def breechesBrazenPlunderer : CardDef :=
  fromOracle [
    "Breeches, Brazen Plunderer",
    "{3}{R}",
    "Legendary Creature — Goblin Pirate",
    "3/3",
    "Menace",
    "Whenever one or more Pirates you control deal damage to your opponents, exile the top card of each of those opponents' libraries. You may play those cards this turn, and you may spend mana as though it were mana of any color to cast those spells.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def dargoTheShipwrecker : CardDef :=
  fromOracle [
    "Dargo, the Shipwrecker",
    "{6}{R}",
    "Legendary Creature — Giant Pirate",
    "7/5",
    "As an additional cost to cast this spell, you may sacrifice any number of artifacts and/or creatures. This spell costs {2} less to cast for each permanent sacrificed this way and {2} less to cast for each other artifact or creature you've sacrificed this turn.",
    "Trample",
    "Partner (You can have two commanders if both have partner.)"
  ]

def rampagingFerocidon : CardDef :=
  fromOracle [
    "Rampaging Ferocidon",
    "{2}{R}",
    "Creature — Dinosaur",
    "3/3",
    "Menace",
    "Players can't gain life.",
    "Whenever another creature enters, this creature deals 1 damage to that creature's controller."
  ]

def underworldBreach : CardDef :=
  fromOracle [
    "Underworld Breach",
    "{1}{R}",
    "Enchantment",
    "Each nonland card in your graveyard has escape. The escape cost is equal to the card's mana cost plus exile three other cards from your graveyard. (You may cast cards from your graveyard for their escape cost.)",
    "At the beginning of the end step, sacrifice this enchantment."
  ]

def carnageTyrant : CardDef :=
  fromOracle [
    "Carnage Tyrant",
    "{4}{G}{G}",
    "Creature — Dinosaur",
    "7/6",
    "This spell can't be countered.",
    "Trample, hexproof"
  ]

def ghaltaPrimalHunger : CardDef :=
  fromOracle [
    "Ghalta, Primal Hunger",
    "{10}{G}{G}",
    "Legendary Creature — Elder Dinosaur",
    "12/12",
    "This spell costs {X} less to cast, where X is the total power of creatures you control.",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def polyraptor : CardDef :=
  fromOracle [
    "Polyraptor",
    "{6}{G}{G}",
    "Creature — Dinosaur",
    "5/5",
    "Enrage — Whenever this creature is dealt damage, create a token that's a copy of this creature."
  ]

def kalamaxTheStormsire : CardDef :=
  fromOracle [
    "Kalamax, the Stormsire",
    "{1}{G}{U}{R}",
    "Legendary Creature — Elemental Dinosaur",
    "4/4",
    "Whenever you cast your first instant spell each turn, if Kalamax is tapped, copy that spell. You may choose new targets for the copy.",
    "Whenever you copy an instant spell, put a +1/+1 counter on Kalamax."
  ]

def lordWindgrace : CardDef :=
  fromOracle [
    "Lord Windgrace",
    "{2}{B}{R}{G}",
    "Legendary Planeswalker — Windgrace",
    "+2: Discard a card, then draw a card. If a land card is discarded this way, draw an additional card.",
    "−3: Return up to two target land cards from your graveyard to the battlefield.",
    "−11: Destroy up to six target nonland permanents, then create six 2/2 green Cat Warrior creature tokens with forestwalk.",
    "Lord Windgrace can be your commander.",
    "Loyalty: 5"
  ]

def mirriWeatherlightDuelist : CardDef :=
  fromOracle [
    "Mirri, Weatherlight Duelist",
    "{1}{G}{W}",
    "Legendary Creature — Cat Warrior",
    "3/2",
    "First strike",
    "Whenever Mirri attacks, each opponent can't block with more than one creature this combat.",
    "As long as Mirri is tapped, no more than one creature can attack you each combat."
  ]

def thrasiosTritonHero : CardDef :=
  fromOracle [
    "Thrasios, Triton Hero",
    "{G}{U}",
    "Legendary Creature — Merfolk Wizard",
    "1/3",
    "{4}: Scry 1, then reveal the top card of your library. If it's a land card, put it onto the battlefield tapped. Otherwise, draw a card.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def manaCrypt : CardDef :=
  fromOracle [
    "Mana Crypt",
    "{0}",
    "Artifact",
    "At the beginning of your upkeep, flip a coin. If you lose the flip, this artifact deals 3 damage to you.",
    "{T}: Add {C}{C}."
  ]

def starCompass : CardDef :=
  fromOracle [
    "Star Compass",
    "{2}",
    "Artifact",
    "This artifact enters tapped.",
    "{T}: Add one mana of any color that a basic land you control could produce."
  ]

def ghostlyPrison : CardDef :=
  fromOracle [
    "Ghostly Prison",
    "{2}{W}",
    "Enchantment",
    "Creatures can't attack you unless their controller pays {2} for each creature they control that's attacking you."
  ]

def fabricate : CardDef :=
  fromOracle [
    "Fabricate",
    "{2}{U}",
    "Sorcery",
    "Search your library for an artifact card, reveal it, put it into your hand, then shuffle."
  ]

def showAndTell : CardDef :=
  fromOracle [
    "Show and Tell",
    "{2}{U}",
    "Sorcery",
    "Each player may put an artifact, creature, enchantment, or land card from their hand onto the battlefield."
  ]

def tragicSlip : CardDef :=
  fromOracle [
    "Tragic Slip",
    "{B}",
    "Instant",
    "Target creature gets -1/-1 until end of turn.",
    "Morbid — That creature gets -13/-13 until end of turn instead if a creature died this turn."
  ]

def victimize : CardDef :=
  fromOracle [
    "Victimize",
    "{2}{B}",
    "Sorcery",
    "Choose two target creature cards in your graveyard. Sacrifice a creature. If you do, return the chosen cards to the battlefield tapped."
  ]

def gamble : CardDef :=
  fromOracle [
    "Gamble",
    "{R}",
    "Sorcery",
    "Search your library for a card, put that card into your hand, discard a card at random, then shuffle."
  ]

def crashingFootfalls : CardDef :=
  fromOracle [
    "Crashing Footfalls",
    "Sorcery",
    "Color indicator: Green",
    "Suspend 4—{G} (Rather than cast this card from your hand, pay {G} and exile it with four time counters on it. At the beginning of your upkeep, remove a time counter. When the last is removed, you may cast it without paying its mana cost.)",
    "Create two 4/4 green Rhino creature tokens with trample."
  ]

def drownInTheLoch : CardDef :=
  fromOracle [
    "Drown in the Loch",
    "{U}{B}",
    "Instant",
    "Choose one —",
    "• Counter target spell with mana value less than or equal to the number of cards in its controller's graveyard.",
    "• Destroy target creature with mana value less than or equal to the number of cards in its controller's graveyard."
  ]

def fieldOfTheDead : CardDef :=
  fromOracle [
    "Field of the Dead",
    "Land",
    "This land enters tapped.",
    "{T}: Add {C}.",
    "Whenever this land or another land you control enters, if you control seven or more lands with different names, create a 2/2 black Zombie creature token."
  ]

def stoneforgeMystic : CardDef :=
  fromOracle [
    "Stoneforge Mystic",
    "{1}{W}",
    "Creature — Kor Artificer",
    "1/2",
    "When this creature enters, you may search your library for an Equipment card, reveal it, put it into your hand, then shuffle.",
    "{1}{W}, {T}: You may put an Equipment card from your hand onto the battlefield."
  ]

def brazenBorrower : CardDef :=
  fromOracle [
    "Brazen Borrower",
    "{1}{U}{U}",
    "Creature — Faerie Rogue",
    "3/1",
    "Flash",
    "Flying",
    "This creature can block only creatures with flying.",
    "//ADV//",
    "Petty Theft",
    "{1}{U}",
    "Instant — Adventure",
    "Return target nonland permanent an opponent controls to its owner's hand."
  ]

def desertion : CardDef :=
  fromOracle [
    "Desertion",
    "{3}{U}{U}",
    "Instant",
    "Counter target spell. If an artifact or creature spell is countered this way, put that card onto the battlefield under your control instead of into its owner's graveyard."
  ]

def morbidOpportunist : CardDef :=
  fromOracle [
    "Morbid Opportunist",
    "{2}{B}",
    "Creature — Human Rogue",
    "1/3",
    "Whenever one or more other creatures die, draw a card. This ability triggers only once each turn."
  ]

def portRazer : CardDef :=
  fromOracle [
    "Port Razer",
    "{3}{R}{R}",
    "Creature — Orc Pirate",
    "4/4",
    "Whenever this creature deals combat damage to a player, untap each creature you control. After this phase, there is an additional combat phase.",
    "This creature can't attack a player it has already attacked this turn."
  ]

def scapeshift : CardDef :=
  fromOracle [
    "Scapeshift",
    "{2}{G}{G}",
    "Sorcery",
    "Sacrifice any number of lands. Search your library for up to that many land cards, put them onto the battlefield tapped, then shuffle."
  ]

def mysticSnake : CardDef :=
  fromOracle [
    "Mystic Snake",
    "{1}{G}{U}{U}",
    "Creature — Snake",
    "2/2",
    "Flash",
    "When this creature enters, counter target spell."
  ]

def notionThief : CardDef :=
  fromOracle [
    "Notion Thief",
    "{2}{U}{B}",
    "Creature — Human Rogue",
    "3/1",
    "Flash",
    "If an opponent would draw a card except the first one they draw in each of their draw steps, instead that player skips that draw and you draw a card."
  ]

def desert : CardDef :=
  fromOracle [
    "Desert",
    "Land — Desert",
    "{T}: Add {C}.",
    "{T}: This land deals 1 damage to target attacking creature. Activate only during the end of combat step."
  ]

def prismaticVista : CardDef :=
  fromOracle [
    "Prismatic Vista",
    "Land",
    "{T}, Pay 1 life, Sacrifice this land: Search your library for a basic land card, put it onto the battlefield, then shuffle."
  ]

def thoughtKnotSeer : CardDef :=
  fromOracle [
    "Thought-Knot Seer",
    "{3}{C}",
    "Creature — Eldrazi",
    "4/4",
    "({C} represents colorless mana.)",
    "When this creature enters, target opponent reveals their hand. You choose a nonland card from it and exile that card.",
    "When this creature leaves the battlefield, target opponent draws a card."
  ]

def prismaticEnding : CardDef :=
  fromOracle [
    "Prismatic Ending",
    "{X}{W}",
    "Sorcery",
    "Converge — Exile target nonland permanent if its mana value is less than or equal to the number of colors of mana spent to cast this spell."
  ]

def dismember : CardDef :=
  fromOracle [
    "Dismember",
    "{1}{B/P}{B/P}",
    "Instant",
    "({B/P} can be paid with either {B} or 2 life.)",
    "Target creature gets -5/-5 until end of turn."
  ]

def persist : CardDef :=
  fromOracle [
    "Persist",
    "{1}{B}",
    "Sorcery",
    "Return target nonlegendary creature card from your graveyard to the battlefield with a -1/-1 counter on it."
  ]

def expressiveIteration : CardDef :=
  fromOracle [
    "Expressive Iteration",
    "{U}{R}",
    "Sorcery",
    "Look at the top three cards of your library. Put one of them into your hand, put one of them on the bottom of your library, and exile one of them. You may play the exiled card this turn."
  ]

def solitude : CardDef :=
  fromOracle [
    "Solitude",
    "{3}{W}{W}",
    "Creature — Elemental Incarnation",
    "3/2",
    "Flash",
    "Lifelink",
    "When this creature enters, exile up to one other target creature. That creature's controller gains life equal to its power.",
    "Evoke—Exile a white card from your hand."
  ]

def subtlety : CardDef :=
  fromOracle [
    "Subtlety",
    "{2}{U}{U}",
    "Creature — Elemental Incarnation",
    "3/3",
    "Flash",
    "Flying",
    "When this creature enters, choose up to one target creature spell or planeswalker spell. Its owner puts it on their choice of the top or bottom of their library.",
    "Evoke—Exile a blue card from your hand."
  ]

def grief : CardDef :=
  fromOracle [
    "Grief",
    "{2}{B}{B}",
    "Creature — Elemental Incarnation",
    "3/2",
    "Menace",
    "When this creature enters, target opponent reveals their hand. You choose a nonland card from it. That player discards that card.",
    "Evoke—Exile a black card from your hand."
  ]

def fury : CardDef :=
  fromOracle [
    "Fury",
    "{3}{R}{R}",
    "Creature — Elemental Incarnation",
    "3/3",
    "Double strike",
    "When this creature enters, it deals 4 damage divided as you choose among any number of target creatures and/or planeswalkers.",
    "Evoke—Exile a red card from your hand."
  ]

def endurance : CardDef :=
  fromOracle [
    "Endurance",
    "{1}{G}{G}",
    "Creature — Elemental Incarnation",
    "3/4",
    "Flash",
    "Reach",
    "When this creature enters, up to one target player puts all the cards from their graveyard on the bottom of their library in a random order.",
    "Evoke—Exile a green card from your hand."
  ]

def ledgerShredder : CardDef :=
  fromOracle [
    "Ledger Shredder",
    "{1}{U}",
    "Creature — Bird Advisor",
    "1/3",
    "Flying",
    "Whenever a player casts their second spell each turn, this creature connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on this creature.)"
  ]

def ratColony : CardDef :=
  fromOracle [
    "Rat Colony",
    "{1}{B}",
    "Creature — Rat",
    "2/1",
    "This creature gets +1/+0 for each other Rat you control.",
    "A deck can have any number of cards named Rat Colony."
  ]

def relentlessRats : CardDef :=
  fromOracle [
    "Relentless Rats",
    "{1}{B}{B}",
    "Creature — Rat",
    "2/2",
    "This creature gets +1/+1 for each other creature on the battlefield named Relentless Rats.",
    "A deck can have any number of cards named Relentless Rats."
  ]

def kindredCharge : CardDef :=
  fromOracle [
    "Kindred Charge",
    "{4}{R}{R}",
    "Sorcery",
    "Choose a creature type. For each creature you control of the chosen type, create a token that's a copy of that creature. Those tokens gain haste. Exile them at the beginning of the next end step."
  ]

def sylvanTutor : CardDef :=
  fromOracle [
    "Sylvan Tutor",
    "{G}",
    "Sorcery",
    "Search your library for a creature card, reveal it, then shuffle and put that card on top."
  ]

def toskiBearerOfSecrets : CardDef :=
  fromOracle [
    "Toski, Bearer of Secrets",
    "{3}{G}",
    "Legendary Creature — Squirrel",
    "1/1",
    "This spell can't be countered.",
    "Indestructible",
    "Toski attacks each combat if able.",
    "Whenever a creature you control deals combat damage to a player, draw a card."
  ]

def frogmite : CardDef :=
  fromOracle [
    "Frogmite",
    "{4}",
    "Artifact Creature — Frog",
    "2/2",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)"
  ]

def swordOfFireAndIce : CardDef :=
  fromOracle [
    "Sword of Fire and Ice",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2 and has protection from red and from blue.",
    "Whenever equipped creature deals combat damage to a player, this Equipment deals 2 damage to any target and you draw a card.",
    "Equip {2}"
  ]

def secludedCourtyard : CardDef :=
  fromOracle [
    "Secluded Courtyard",
    "Land",
    "As this land enters, choose a creature type.",
    "{T}: Add {C}.",
    "{T}: Add one mana of any color. Spend this mana only to cast a creature spell of the chosen type or activate an ability of a creature source of the chosen type."
  ]

def hallowedHaunting : CardDef :=
  fromOracle [
    "Hallowed Haunting",
    "{2}{W}{W}",
    "Enchantment",
    "As long as you control seven or more enchantments, creatures you control have flying and vigilance.",
    "Whenever you cast an enchantment spell, create a white Spirit Cleric creature token with \"This token's power and toughness are each equal to the number of Spirits you control.\""
  ]

def soulWarden : CardDef :=
  fromOracle [
    "Soul Warden",
    "{W}",
    "Creature — Human Cleric",
    "1/1",
    "Whenever another creature enters, you gain 1 life."
  ]

def expropriate : CardDef :=
  fromOracle [
    "Expropriate",
    "{7}{U}{U}",
    "Sorcery",
    "Council's dilemma — Starting with you, each player votes for time or money. For each time vote, take an extra turn after this one. For each money vote, choose a permanent owned by the voter and gain control of it. Exile Expropriate."
  ]

def phantasmalImage : CardDef :=
  fromOracle [
    "Phantasmal Image",
    "{1}{U}",
    "Creature — Illusion",
    "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield, except it's an Illusion in addition to its other types and it has \"When this creature becomes the target of a spell or ability, sacrifice it.\""
  ]

def damnation : CardDef :=
  fromOracle [
    "Damnation",
    "{2}{B}{B}",
    "Sorcery",
    "Destroy all creatures. They can't be regenerated."
  ]

def sacrifice : CardDef :=
  fromOracle [
    "Sacrifice",
    "{B}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice a creature.",
    "Add an amount of {B} equal to the sacrificed creature's mana value."
  ]

def maddeningHex : CardDef :=
  fromOracle [
    "Maddening Hex",
    "{1}{R}{R}",
    "Enchantment — Aura Curse",
    "Enchant player",
    "Whenever enchanted player casts a noncreature spell, roll a d6. This Aura deals damage to that player equal to the result. Then attach this Aura to another one of your opponents chosen at random."
  ]

def unholyHeat : CardDef :=
  fromOracle [
    "Unholy Heat",
    "{R}",
    "Instant",
    "Unholy Heat deals 2 damage to target creature or planeswalker.",
    "Delirium — Unholy Heat deals 6 damage instead if there are four or more card types among cards in your graveyard."
  ]

def collectedCompany : CardDef :=
  fromOracle [
    "Collected Company",
    "{3}{G}",
    "Instant",
    "Look at the top six cards of your library. Put up to two creature cards with mana value 3 or less from among them onto the battlefield. Put the rest on the bottom of your library in any order."
  ]

def noxiousRevival : CardDef :=
  fromOracle [
    "Noxious Revival",
    "{G/P}",
    "Instant",
    "({G/P} can be paid with either {G} or 2 life.)",
    "Put target card from a graveyard on top of its owner's library."
  ]

def condemn : CardDef :=
  fromOracle [
    "Condemn",
    "{W}",
    "Instant",
    "Put target attacking creature on the bottom of its owner's library. Its controller gains life equal to its toughness."
  ]

def sphinxsTutelage : CardDef :=
  fromOracle [
    "Sphinx's Tutelage",
    "{2}{U}",
    "Enchantment",
    "Whenever you draw a card, target opponent mills two cards. If two nonland cards that share a color were milled this way, repeat this process.",
    "{5}{U}: Draw a card, then discard a card."
  ]

def grimTutor : CardDef :=
  fromOracle [
    "Grim Tutor",
    "{1}{B}{B}",
    "Sorcery",
    "Search your library for a card, put that card into your hand, then shuffle. You lose 3 life."
  ]

def embercleave : CardDef :=
  fromOracle [
    "Embercleave",
    "{4}{R}{R}",
    "Legendary Artifact — Equipment",
    "Flash",
    "This spell costs {1} less to cast for each attacking creature you control.",
    "When Embercleave enters, attach it to target creature you control.",
    "Equipped creature gets +1/+1 and has double strike and trample.",
    "Equip {3}"
  ]

def goblinBushwhacker : CardDef :=
  fromOracle [
    "Goblin Bushwhacker",
    "{R}",
    "Creature — Goblin Warrior",
    "1/1",
    "Kicker {R} (You may pay an additional {R} as you cast this spell.)",
    "When this creature enters, if it was kicked, creatures you control get +1/+0 and gain haste until end of turn."
  ]

def bloomTender : CardDef :=
  fromOracle [
    "Bloom Tender",
    "{1}{G}",
    "Creature — Elf Druid",
    "1/1",
    "Vivid — {T}: For each color among permanents you control, add one mana of that color."
  ]

def paradiseDruid : CardDef :=
  fromOracle [
    "Paradise Druid",
    "{1}{G}",
    "Creature — Elf Druid",
    "2/1",
    "This creature has hexproof as long as it's untapped. (It can't be the target of spells or abilities your opponents control.)",
    "{T}: Add one mana of any color."
  ]

def akromasMemorial : CardDef :=
  fromOracle [
    "Akroma's Memorial",
    "{7}",
    "Legendary Artifact",
    "Creatures you control have flying, first strike, vigilance, trample, haste, and protection from black and from red."
  ]

def temporalManipulation : CardDef :=
  fromOracle [
    "Temporal Manipulation",
    "{3}{U}{U}",
    "Sorcery",
    "Take an extra turn after this one."
  ]

def fiendArtisan : CardDef :=
  fromOracle [
    "Fiend Artisan",
    "{B/G}{B/G}",
    "Creature — Nightmare",
    "1/1",
    "This creature gets +1/+1 for each creature card in your graveyard.",
    "{X}{B/G}, {T}, Sacrifice another creature: Search your library for a creature card with mana value X or less, put it onto the battlefield, then shuffle. Activate only as a sorcery."
  ]

def cavalierOfDawn : CardDef :=
  fromOracle [
    "Cavalier of Dawn",
    "{2}{W}{W}{W}",
    "Creature — Elemental Knight",
    "4/6",
    "Vigilance",
    "When this creature enters, destroy up to one target nonland permanent. Its controller creates a 3/3 colorless Golem artifact creature token.",
    "When this creature dies, return target artifact or enchantment card from your graveyard to your hand."
  ]

def whirOfInvention : CardDef :=
  fromOracle [
    "Whir of Invention",
    "{X}{U}{U}{U}",
    "Instant",
    "Improvise (Your artifacts can help cast this spell. Each artifact you tap after you're done activating mana abilities pays for {1}.)",
    "Search your library for an artifact card with mana value X or less, put it onto the battlefield, then shuffle."
  ]

def boneMiser : CardDef :=
  fromOracle [
    "Bone Miser",
    "{4}{B}",
    "Creature — Zombie Wizard",
    "4/4",
    "Whenever you discard a creature card, create a 2/2 black Zombie creature token.",
    "Whenever you discard a land card, add {B}{B}.",
    "Whenever you discard a noncreature, nonland card, draw a card."
  ]

def lordOfTheUndead : CardDef :=
  fromOracle [
    "Lord of the Undead",
    "{1}{B}{B}",
    "Creature — Zombie",
    "2/2",
    "Other Zombie creatures get +1/+1.",
    "{1}{B}, {T}: Return target Zombie card from your graveyard to your hand."
  ]

def chandrasIgnition : CardDef :=
  fromOracle [
    "Chandra's Ignition",
    "{3}{R}{R}",
    "Sorcery",
    "Target creature you control deals damage equal to its power to each other creature and each opponent."
  ]

def galvanicBlast : CardDef :=
  fromOracle [
    "Galvanic Blast",
    "{R}",
    "Instant",
    "Galvanic Blast deals 2 damage to any target.",
    "Metalcraft — Galvanic Blast deals 4 damage instead if you control three or more artifacts."
  ]

def pathbreakerIbex : CardDef :=
  fromOracle [
    "Pathbreaker Ibex",
    "{4}{G}{G}",
    "Creature — Goat",
    "3/3",
    "Whenever this creature attacks, creatures you control gain trample and get +X/+X until end of turn, where X is the greatest power among creatures you control."
  ]

def chromeMox : CardDef :=
  fromOracle [
    "Chrome Mox",
    "{0}",
    "Artifact",
    "Imprint — When this artifact enters, you may exile a nonartifact, nonland card from your hand.",
    "{T}: Add one mana of any of the exiled card's colors."
  ]

def skysovereignConsulFlagship : CardDef :=
  fromOracle [
    "Skysovereign, Consul Flagship",
    "{5}",
    "Legendary Artifact — Vehicle",
    "6/5",
    "Flying",
    "Whenever Skysovereign enters or attacks, it deals 3 damage to target creature or planeswalker an opponent controls.",
    "Crew 3 (Tap any number of creatures you control with total power 3 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def eerieUltimatum : CardDef :=
  fromOracle [
    "Eerie Ultimatum",
    "{W}{W}{B}{B}{B}{G}{G}",
    "Sorcery",
    "Return any number of permanent cards with different names from your graveyard to the battlefield."
  ]

def emergentUltimatum : CardDef :=
  fromOracle [
    "Emergent Ultimatum",
    "{B}{B}{G}{G}{G}{U}{U}",
    "Sorcery",
    "Search your library for up to three monocolored cards with different names and exile them. An opponent chooses one of those cards. Shuffle that card into your library. You may cast the other cards without paying their mana costs. Exile Emergent Ultimatum."
  ]

def genesisUltimatum : CardDef :=
  fromOracle [
    "Genesis Ultimatum",
    "{G}{G}{U}{U}{U}{R}{R}",
    "Sorcery",
    "Look at the top five cards of your library. Put any number of permanent cards from among them onto the battlefield and the rest into your hand. Exile Genesis Ultimatum."
  ]

def inspiredUltimatum : CardDef :=
  fromOracle [
    "Inspired Ultimatum",
    "{U}{U}{R}{R}{R}{W}{W}",
    "Sorcery",
    "Target player gains 5 life, Inspired Ultimatum deals 5 damage to any target, then you draw five cards."
  ]

def aridMesa : CardDef :=
  fromOracle [
    "Arid Mesa",
    "Land",
    "{T}, Pay 1 life, Sacrifice this land: Search your library for a Mountain or Plains card, put it onto the battlefield, then shuffle."
  ]

def marshFlats : CardDef :=
  fromOracle [
    "Marsh Flats",
    "Land",
    "{T}, Pay 1 life, Sacrifice this land: Search your library for a Plains or Swamp card, put it onto the battlefield, then shuffle."
  ]

def mistyRainforest : CardDef :=
  fromOracle [
    "Misty Rainforest",
    "Land",
    "{T}, Pay 1 life, Sacrifice this land: Search your library for a Forest or Island card, put it onto the battlefield, then shuffle."
  ]

def scaldingTarn : CardDef :=
  fromOracle [
    "Scalding Tarn",
    "Land",
    "{T}, Pay 1 life, Sacrifice this land: Search your library for an Island or Mountain card, put it onto the battlefield, then shuffle."
  ]

def verdantCatacombs : CardDef :=
  fromOracle [
    "Verdant Catacombs",
    "Land",
    "{T}, Pay 1 life, Sacrifice this land: Search your library for a Swamp or Forest card, put it onto the battlefield, then shuffle."
  ]

def warpingWail : CardDef :=
  fromOracle [
    "Warping Wail",
    "{1}{C}",
    "Instant",
    "({C} represents colorless mana.)",
    "Choose one —",
    "• Exile target creature with power or toughness 1 or less.",
    "• Counter target sorcery spell.",
    "• Create a 1/1 colorless Eldrazi Scion creature token. It has \"Sacrifice this token: Add {C}.\""
  ]

def deafeningSilence : CardDef :=
  fromOracle [
    "Deafening Silence",
    "{W}",
    "Enchantment",
    "Each player can't cast more than one noncreature spell each turn."
  ]

def robeOfStars : CardDef :=
  fromOracle [
    "Robe of Stars",
    "{1}{W}",
    "Artifact — Equipment",
    "Equipped creature gets +0/+3.",
    "Astral Projection — {1}{W}: Equipped creature phases out. (Treat it and anything attached to it as though they don't exist until its controller's next turn.)",
    "Equip {1}"
  ]

def nexusOfFate : CardDef :=
  fromOracle [
    "Nexus of Fate",
    "{5}{U}{U}",
    "Instant",
    "Take an extra turn after this one.",
    "If Nexus of Fate would be put into a graveyard from anywhere, reveal Nexus of Fate and shuffle it into its owner's library instead."
  ]

def paradoxHaze : CardDef :=
  fromOracle [
    "Paradox Haze",
    "{2}{U}",
    "Enchantment — Aura",
    "Enchant player",
    "At the beginning of enchanted player's first upkeep each turn, that player gets an additional upkeep step after this step."
  ]

def darkness : CardDef :=
  fromOracle [
    "Darkness",
    "{B}",
    "Instant",
    "Prevent all combat damage that would be dealt this turn."
  ]

def magusOfTheMoon : CardDef :=
  fromOracle [
    "Magus of the Moon",
    "{2}{R}",
    "Creature — Human Wizard",
    "2/2",
    "Nonbasic lands are Mountains."
  ]

def burgeoning : CardDef :=
  fromOracle [
    "Burgeoning",
    "{G}",
    "Enchantment",
    "Whenever an opponent plays a land, you may put a land card from your hand onto the battlefield."
  ]

def greenSunsZenith : CardDef :=
  fromOracle [
    "Green Sun's Zenith",
    "{X}{G}",
    "Sorcery",
    "Search your library for a green creature card with mana value X or less, put it onto the battlefield, then shuffle. Shuffle Green Sun's Zenith into its owner's library."
  ]

def sliverOverlord : CardDef :=
  fromOracle [
    "Sliver Overlord",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Sliver Mutant",
    "7/7",
    "{3}: Search your library for a Sliver card, reveal that card, put it into your hand, then shuffle.",
    "{3}: Gain control of target Sliver. (This effect lasts indefinitely.)"
  ]

def idyllicTutor : CardDef :=
  fromOracle [
    "Idyllic Tutor",
    "{2}{W}",
    "Sorcery",
    "Search your library for an enchantment card, reveal it, put it into your hand, then shuffle."
  ]

def kinsbaileCavalier : CardDef :=
  fromOracle [
    "Kinsbaile Cavalier",
    "{3}{W}",
    "Creature — Kithkin Knight",
    "2/2",
    "Knight creatures you control have double strike."
  ]

def mistbindClique : CardDef :=
  fromOracle [
    "Mistbind Clique",
    "{3}{U}",
    "Creature — Faerie Wizard",
    "4/4",
    "Flash",
    "Flying",
    "Champion a Faerie (When this enters, sacrifice it unless you exile another Faerie you control. When this leaves the battlefield, that card returns to the battlefield.)",
    "When a Faerie is championed with this creature, tap all lands target player controls."
  ]

def wanderwineProphets : CardDef :=
  fromOracle [
    "Wanderwine Prophets",
    "{4}{U}{U}",
    "Creature — Merfolk Wizard",
    "4/4",
    "Champion a Merfolk (When this enters, sacrifice it unless you exile another Merfolk you control. When this leaves the battlefield, that card returns to the battlefield.)",
    "Whenever this creature deals combat damage to a player, you may sacrifice a Merfolk. If you do, take an extra turn after this one."
  ]

def bitterblossom : CardDef :=
  fromOracle [
    "Bitterblossom",
    "{1}{B}",
    "Kindred Enchantment — Faerie",
    "At the beginning of your upkeep, you lose 1 life and create a 1/1 black Faerie Rogue creature token with flying."
  ]

def faerieMacabre : CardDef :=
  fromOracle [
    "Faerie Macabre",
    "{1}{B}{B}",
    "Creature — Faerie Rogue",
    "2/2",
    "Flying",
    "Discard this card: Exile up to two target cards from graveyards."
  ]

def goblinChieftain : CardDef :=
  fromOracle [
    "Goblin Chieftain",
    "{1}{R}{R}",
    "Creature — Goblin",
    "2/2",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)",
    "Other Goblin creatures you control get +1/+1 and have haste."
  ]

def goblinSharpshooter : CardDef :=
  fromOracle [
    "Goblin Sharpshooter",
    "{2}{R}",
    "Creature — Goblin",
    "1/1",
    "This creature doesn't untap during your untap step.",
    "Whenever a creature dies, untap this creature.",
    "{T}: This creature deals 1 damage to any target."
  ]

def heatShimmer : CardDef :=
  fromOracle [
    "Heat Shimmer",
    "{2}{R}",
    "Sorcery",
    "Create a token that's a copy of target creature, except it has haste and \"At the beginning of the end step, exile this token.\""
  ]

def devotedDruid : CardDef :=
  fromOracle [
    "Devoted Druid",
    "{1}{G}",
    "Creature — Elf Druid",
    "0/2",
    "{T}: Add {G}.",
    "Put a -1/-1 counter on this creature: Untap this creature."
  ]

def helixPinnacle : CardDef :=
  fromOracle [
    "Helix Pinnacle",
    "{G}",
    "Enchantment",
    "Shroud (This enchantment can't be the target of spells or abilities.)",
    "{X}: Put X tower counters on this enchantment.",
    "At the beginning of your upkeep, if there are 100 or more tower counters on this enchantment, you win the game."
  ]

def leafCrownedVisionary : CardDef :=
  fromOracle [
    "Leaf-Crowned Visionary",
    "{G}{G}",
    "Creature — Elf Druid",
    "1/1",
    "Other Elves you control get +1/+1.",
    "Whenever you cast an Elf spell, you may pay {G}. If you do, draw a card."
  ]

def regalForce : CardDef :=
  fromOracle [
    "Regal Force",
    "{4}{G}{G}{G}",
    "Creature — Elemental",
    "5/5",
    "When this creature enters, draw a card for each green creature you control."
  ]

def manamorphose : CardDef :=
  fromOracle [
    "Manamorphose",
    "{1}{R/G}",
    "Instant",
    "Add two mana in any combination of colors.",
    "Draw a card."
  ]

def risenReef : CardDef :=
  fromOracle [
    "Risen Reef",
    "{1}{G}{U}",
    "Creature — Elemental",
    "1/1",
    "Whenever this creature or another Elemental you control enters, look at the top card of your library. If it's a land card, you may put it onto the battlefield tapped. If you don't put the card onto the battlefield, put it into your hand."
  ]

def slipperyBogle : CardDef :=
  fromOracle [
    "Slippery Bogle",
    "{G/U}",
    "Creature — Beast",
    "1/1",
    "Hexproof (This creature can't be the target of spells or abilities your opponents control.)"
  ]

def dolmenGate : CardDef :=
  fromOracle [
    "Dolmen Gate",
    "{2}",
    "Artifact",
    "Prevent all combat damage that would be dealt to attacking creatures you control."
  ]

def paintersServant : CardDef :=
  fromOracle [
    "Painter's Servant",
    "{2}",
    "Artifact Creature — Scarecrow",
    "1/3",
    "As this creature enters, choose a color.",
    "All cards that aren't on the battlefield, spells, and permanents are the chosen color in addition to their other colors."
  ]

def thousandYearElixir : CardDef :=
  fromOracle [
    "Thousand-Year Elixir",
    "{3}",
    "Artifact",
    "You may activate abilities of creatures you control as though those creatures had haste.",
    "{1}, {T}: Untap target creature."
  ]

def archaeomancer : CardDef :=
  fromOracle [
    "Archaeomancer",
    "{2}{U}{U}",
    "Creature — Human Wizard",
    "1/2",
    "When this creature enters, return target instant or sorcery card from your graveyard to your hand."
  ]

def archmageEmeritus : CardDef :=
  fromOracle [
    "Archmage Emeritus",
    "{2}{U}{U}",
    "Creature — Human Wizard",
    "2/2",
    "Magecraft — Whenever you cast or copy an instant or sorcery spell, draw a card."
  ]

def murmuringMystic : CardDef :=
  fromOracle [
    "Murmuring Mystic",
    "{3}{U}",
    "Creature — Human Wizard",
    "1/5",
    "Whenever you cast an instant or sorcery spell, create a 1/1 blue Bird Illusion creature token with flying."
  ]

def grimHaruspex : CardDef :=
  fromOracle [
    "Grim Haruspex",
    "{2}{B}",
    "Creature — Human Wizard",
    "3/2",
    "Morph {B} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its morph cost.)",
    "Whenever another nontoken creature you control dies, draw a card."
  ]

def dualcasterMage : CardDef :=
  fromOracle [
    "Dualcaster Mage",
    "{1}{R}{R}",
    "Creature — Human Wizard",
    "2/2",
    "Flash",
    "When this creature enters, copy target instant or sorcery spell. You may choose new targets for the copy."
  ]

def magusOfTheLibrary : CardDef :=
  fromOracle [
    "Magus of the Library",
    "{G}{G}",
    "Creature — Human Wizard",
    "1/1",
    "{T}: Add {C}.",
    "{T}: Draw a card. Activate only if you have exactly seven cards in hand."
  ]

def sylvanLibrary : CardDef :=
  fromOracle [
    "Sylvan Library",
    "{1}{G}",
    "Enchantment",
    "At the beginning of your draw step, you may draw two additional cards. If you do, choose two cards in your hand drawn this turn. For each of those cards, pay 4 life or put the card on top of your library."
  ]

def adrixAndNevTwincasters : CardDef :=
  fromOracle [
    "Adrix and Nev, Twincasters",
    "{2}{G}{U}",
    "Legendary Creature — Merfolk Wizard",
    "2/2",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "If one or more tokens would be created under your control, twice that many of those tokens are created instead."
  ]

def codieVociferousCodex : CardDef :=
  fromOracle [
    "Codie, Vociferous Codex",
    "{3}",
    "Legendary Artifact Creature — Book Construct",
    "1/4",
    "You can't cast permanent spells.",
    "{4}, {T}: Add {W}{U}{B}{R}{G}. When you next cast a spell this turn, exile cards from the top of your library until you exile an instant or sorcery card with lesser mana value. Until end of turn, you may cast that card without paying its mana cost. Put each other card exiled this way on the bottom of your library in a random order."
  ]

def libraryOfLeng : CardDef :=
  fromOracle [
    "Library of Leng",
    "{1}",
    "Artifact",
    "You have no maximum hand size.",
    "If an effect causes you to discard a card, discard it, but you may put it on top of your library instead of into your graveyard."
  ]

def eyeOfUgin : CardDef :=
  fromOracle [
    "Eye of Ugin",
    "Legendary Land",
    "Colorless Eldrazi spells you cast cost {2} less to cast.",
    "{7}, {T}: Search your library for a colorless creature card, reveal it, put it into your hand, then shuffle."
  ]

def fleshDuplicate : CardDef :=
  fromOracle [
    "Flesh Duplicate",
    "{U}{U}",
    "Creature — Shapeshifter Rebel",
    "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield, except it has vanishing 3 if that creature doesn't have vanishing. (A permanent with vanishing 3 enters with three time counters on it. At the beginning of your upkeep, remove a time counter from it. When the last is removed, sacrifice it.)"
  ]

def consignToMemory : CardDef :=
  fromOracle [
    "Consign to Memory",
    "{U}",
    "Instant",
    "Replicate {1} (When you cast this spell, copy it for each time you paid its replicate cost. You may choose new targets for the copies.)",
    "Counter target triggered ability or colorless spell."
  ]

def sublimeEpiphany : CardDef :=
  fromOracle [
    "Sublime Epiphany",
    "{4}{U}{U}",
    "Instant",
    "Choose one or more —",
    "• Counter target spell.",
    "• Counter target activated or triggered ability.",
    "• Return target nonland permanent to its owner's hand.",
    "• Create a token that's a copy of target creature you control.",
    "• Target player draws a card."
  ]

def consider : CardDef :=
  fromOracle [
    "Consider",
    "{U}",
    "Instant",
    "Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)",
    "Draw a card."
  ]

def necrodominance : CardDef :=
  fromOracle [
    "Necrodominance",
    "{B}{B}{B}",
    "Legendary Enchantment",
    "Skip your draw step.",
    "At the beginning of your end step, you may pay any amount of life. If you do, draw that many cards.",
    "Your maximum hand size is five.",
    "If a card or token would be put into your graveyard from anywhere, exile it instead."
  ]

def mindTwist : CardDef :=
  fromOracle [
    "Mind Twist",
    "{X}{B}",
    "Sorcery",
    "Target player discards X cards at random."
  ]

def splinterTwin : CardDef :=
  fromOracle [
    "Splinter Twin",
    "{2}{R}{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has \"{T}: Create a token that's a copy of this creature, except it has haste. Exile that token at the beginning of the next end step.\""
  ]

def rootMaze : CardDef :=
  fromOracle [
    "Root Maze",
    "{G}",
    "Enchantment",
    "Artifacts and lands enter tapped."
  ]

/-- Every unique card in Special Guests (SPG), in collector-number order. -/
@[irreducible, noinline] def specialGuestsCards : Array CardDef := #[
  lordOfAtlantis,
  malcolmKeenEyedNavigator,
  bridgeFromBelow,
  mephidrossVampire,
  pitilessPlunderer,
  breechesBrazenPlunderer,
  dargoTheShipwrecker,
  rampagingFerocidon,
  underworldBreach,
  carnageTyrant,
  ghaltaPrimalHunger,
  polyraptor,
  kalamaxTheStormsire,
  lordWindgrace,
  mirriWeatherlightDuelist,
  thrasiosTritonHero,
  manaCrypt,
  starCompass,
  ghostlyPrison,
  fabricate,
  showAndTell,
  tragicSlip,
  victimize,
  gamble,
  crashingFootfalls,
  tirelessTracker,
  drownInTheLoch,
  fieldOfTheDead,
  stoneforgeMystic,
  brazenBorrower,
  desertion,
  morbidOpportunist,
  portRazer,
  scapeshift,
  mysticSnake,
  notionThief,
  desert,
  prismaticVista,
  thoughtKnotSeer,
  prismaticEnding,
  dismember,
  persist,
  expressiveIteration,
  solitude,
  subtlety,
  grief,
  fury,
  endurance,
  swordsToPlowshares,
  ledgerShredder,
  ratColony,
  relentlessRats,
  kindredCharge,
  sylvanTutor,
  toskiBearerOfSecrets,
  frogmite,
  swordOfFireAndIce,
  secludedCourtyard,
  hallowedHaunting,
  soulWarden,
  expropriate,
  phantasmalImage,
  damnation,
  sacrifice,
  maddeningHex,
  unholyHeat,
  collectedCompany,
  noxiousRevival,
  condemn,
  sphinxsTutelage,
  grimTutor,
  embercleave,
  goblinBushwhacker,
  bloomTender,
  paradiseDruid,
  akromasMemorial,
  temporalManipulation,
  fiendArtisan,
  cavalierOfDawn,
  thoughtcast,
  whirOfInvention,
  boneMiser,
  lordOfTheUndead,
  chandrasIgnition,
  galvanicBlast,
  pathbreakerIbex,
  chromeMox,
  skysovereignConsulFlagship,
  eerieUltimatum,
  emergentUltimatum,
  genesisUltimatum,
  inspiredUltimatum,
  ruinousUltimatum,
  aridMesa,
  marshFlats,
  mistyRainforest,
  scaldingTarn,
  verdantCatacombs,
  warpingWail,
  deafeningSilence,
  robeOfStars,
  nexusOfFate,
  paradoxHaze,
  darkness,
  magusOfTheMoon,
  burgeoning,
  greenSunsZenith,
  sliverOverlord,
  idyllicTutor,
  kinsbaileCavalier,
  mistbindClique,
  wanderwineProphets,
  bitterblossom,
  faerieMacabre,
  goblinChieftain,
  goblinSharpshooter,
  heatShimmer,
  devotedDruid,
  helixPinnacle,
  leafCrownedVisionary,
  regalForce,
  manamorphose,
  risenReef,
  slipperyBogle,
  dolmenGate,
  doorOfDestinies,
  paintersServant,
  thousandYearElixir,
  archaeomancer,
  archmageEmeritus,
  murmuringMystic,
  grimHaruspex,
  dualcasterMage,
  magusOfTheLibrary,
  sylvanLibrary,
  adrixAndNevTwincasters,
  codieVociferousCodex,
  libraryOfLeng,
  eyeOfUgin,
  austereCommand,
  fleshDuplicate,
  consignToMemory,
  sublimeEpiphany,
  consider,
  necrodominance,
  mindTwist,
  splinterTwin,
  rootMaze
]

end Mtg.Engine.Catalog
