import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.MarvelsSpiderMan

/-!
# Through the Omenpaths catalog

Oracle characteristics for every unique card face in *Through the Omenpaths* (OM1).
Each new card is defined by its official Gatherer Oracle text, and every rules
line is modeled: no card keeps a line as printed text. Reprints already defined
in earlier catalog modules are reused directly.

Source: Gatherer set `OM1` (https://gatherer.wizards.com/sets/OM1; 193 English
printings / unique Oracle card faces, comprising 183 single-faced cards and
both faces of 5 transforming modal double-faced cards). When Scryfall does not
match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aMostHelpfulWeaver : CardDef :=
  fromOracle [
    "A Most Helpful Weaver",
    "{1}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Create a 2/1 green Spider creature token with reach.",
    "II — Put a +1/+1 counter on target creature you control. It becomes a legendary Spider Hero in addition to its other types.",
    "III — Target creature you control gains double strike until end of turn."
  ]

def aTrailOfTeacups : CardDef :=
  fromOracle [
    "A Trail of Teacups",
    "{3}{G}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Mill five cards. When you do, this Saga deals damage equal to the greatest power among creature cards in your graveyard to target creature.",
    "II — Target creature you control gets +2/+2 until end of turn.",
    "III — Return target creature card from your graveyard to your hand."
  ]

def ademiOfTheSilkchutes : CardDef :=
  fromOracle [
    "Ademi of the Silkchutes",
    "{1}{W}",
    "Legendary Creature — Spider Human Hero",
    "3/2",
    "Flash",
    "{1}: Ademi gains flying until end of turn.",
    "{1}, Sacrifice Ademi: Creatures you control gain hexproof and indestructible until end of turn."
  ]

def aggressiveSymbiosis : CardDef :=
  fromOracle [
    "Aggressive Symbiosis",
    "{1}{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1, has menace, and is a Symbiote in addition to its other types.",
    "You may cast this card from your graveyard by discarding a card in addition to paying its other costs."
  ]

def alenniBroodRecruiter : CardDef :=
  fromOracle [
    "Alenni, Brood Recruiter",
    "{2}{G}{W}",
    "Legendary Creature — Spider Human Hero",
    "3/5",
    "Enweb {1}{G}{W} (You may cast this spell for {1}{G}{W} if you also return a tapped creature you control to its owner's hand.)",
    "Whenever you cast a creature spell, create a 1/1 green and white Human Citizen creature token.",
    "{3}{G}{W}: Creatures you control get +2/+2 and gain vigilance until end of turn."
  ]

def alessosAndPrasAcrobats : CardDef :=
  fromOracle [
    "Alessos and Pras, Acrobats",
    "{3}{G}{W}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "Enweb {1}{G}{W} (You may cast this spell for {1}{G}{W} if you also return a tapped creature you control to its owner's hand.)",
    "Whenever you cast a creature spell, put a +1/+1 counter on target creature you control. It gains flying until end of turn."
  ]

def ancestralCarvings : CardDef :=
  fromOracle [
    "Ancestral Carvings",
    "{2}{G}",
    "Artifact",
    "When this artifact enters, look at the top five cards of your library. You may reveal up to two creature cards from among them and put them into your hand. Put the rest on the bottom of your library in a random order.",
    "{1}, {T}, Sacrifice this artifact: Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def anglersShield : CardDef :=
  fromOracle [
    "Angler's Shield",
    "{2}{W}{U}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature gets +2/+2 and has \"Whenever this creature deals combat damage to a player, draw a card for each modified creature you control.\" (Equipment, Auras you control, and counters are modifications.)",
    "Equip {2}"
  ]

def arachnomania : CardDef :=
  fromOracle [
    "Arachnomania",
    "{3}{R}{R}",
    "Enchantment",
    "The \"legend rule\" doesn't apply to Spiders you control.",
    "Whenever you cast a spell from anywhere other than your hand, you may copy it. If you do, you may choose new targets for the copy. If the copy is a permanent spell, it gains haste. Do this only once each turn."
  ]

def aralaHedronScaler : CardDef :=
  fromOracle [
    "Arala, Hedron Scaler",
    "{3}{U}",
    "Legendary Creature — Human Rogue Villain",
    "3/3",
    "Flying",
    "{1}{U}, Exile this card from your graveyard: Put a +1/+1 counter on target creature. It gains flying until end of turn. Activate only as a sorcery."
  ]

def archanglersSkyrod : CardDef :=
  fromOracle [
    "Archangler's Skyrod",
    "{1}{W}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1 and has reach and \"Whenever this creature attacks, tap target creature an opponent controls.\"",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def argyrTidalSpinner : CardDef :=
  fromOracle [
    "Argyr, Tidal Spinner",
    "{2}{U}",
    "Legendary Creature — Spider Avatar Hero",
    "2/2",
    "When Argyr enters, return up to one target nonland permanent to its owner's hand."
  ]

def baneMarkedLeonin : CardDef :=
  fromOracle [
    "Bane-Marked Leonin",
    "{2}{B}",
    "Creature — Symbiote Cat Villain",
    "2/3",
    "Deathtouch",
    "When this creature enters, mill two cards. (Put the top two cards of your library into your graveyard.)"
  ]

def basilCabarettiLoudmouth : CardDef :=
  fromOracle [
    "Basil, Cabaretti Loudmouth",
    "{1}{W}",
    "Legendary Creature — Human Citizen",
    "2/2",
    "Flash",
    "When Basil enters, choose one or both —",
    "• Tap target creature.",
    "• Untap target creature."
  ]

def bayoIrritableInstructor : CardDef :=
  fromOracle [
    "Bayo, Irritable Instructor",
    "{1}{R}{R}",
    "Legendary Creature — Human Villain",
    "2/3",
    "Flying",
    "You don't lose unspent red mana as steps and phases end.",
    "Whenever you cast an instant or sorcery spell, add {R}.",
    "When Bayo leaves the battlefield, you may pay {X}. When you do, he deals X damage to target player."
  ]

def belionTheParched : CardDef :=
  fromOracle [
    "Belion, the Parched",
    "{U}{U}",
    "Legendary Creature — Elemental Villain",
    "2/2",
    "Whenever you cast a blue spell, if Belion is a creature, he gets +1/+1 until end of turn.",
    "At the beginning of your end step, untap Belion. Until your next turn, he becomes a land and gains \"{T}: Add {U}.\" (He's not a creature during that time.)"
  ]

def borysTheSpiderRider : CardDef :=
  fromOracle [
    "Borys, the Spider Rider",
    "{1}{R}{G}",
    "Legendary Creature — Spider Human Hero",
    "4/3",
    "Enweb {R}{G} (You may cast this spell for {R}{G} if you also return a tapped creature you control to its owner's hand.)",
    "Trample",
    "If Borys was cast using enweb, he enters with X +1/+1 counters on him, where X is the mana value of the returned creature."
  ]

def brakoHeartlessHunter : CardDef :=
  fromOracle [
    "Brako, Heartless Hunter",
    "{1}{B}{G}",
    "Legendary Creature — Human Warrior Villain",
    "4/3",
    "Trample",
    "Whenever a creature an opponent controls with the greatest power among creatures that player controls dies, draw a card and put a +1/+1 counter on Brako."
  ]

def cactarantulaSaddle : CardDef :=
  fromOracle [
    "Cactarantula Saddle",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2 and is a Spider Hero in addition to its other types.",
    "Equip {3} ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def caldaiaBrawlers : CardDef :=
  fromOracle [
    "Caldaia Brawlers",
    "{3}{B}",
    "Creature — Human Rogue Villain",
    "3/4",
    "Discard a card: This creature gets +1/+0 and gains menace until end of turn. Activate only as a sorcery. (It can't be blocked except by two or more creatures.)"
  ]

def camAndFarrikHavocDuo : CardDef :=
  fromOracle [
    "Cam and Farrik, Havoc Duo",
    "{1}{R}",
    "Legendary Creature — Goblin Human Villain",
    "1/2",
    "Flying, haste",
    "Whenever you discard a card, Cam and Farrik gets +2/+0 until end of turn."
  ]

def carloSuaveSchemer : CardDef :=
  fromOracle [
    "Carlo, Suave Schemer",
    "{1}{U}{B}",
    "Legendary Creature — Human Rogue Villain",
    "2/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever another Villain you control enters, Carlo connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on this creature.)"
  ]

def carriageOfDreams : CardDef :=
  fromOracle [
    "Carriage of Dreams",
    "{3}",
    "Artifact — Vehicle",
    "4/3",
    "Whenever this Vehicle attacks, you may pay {U}. When you do, another target attacking creature can't be blocked this turn.",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def chizakApexArachnosaur : CardDef :=
  fromOracle [
    "Chizak, Apex Arachnosaur",
    "{4}{G}{G}",
    "Legendary Creature — Spider Dinosaur Hero",
    "6/6",
    "Reach, trample",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)"
  ]

def chosenByValgavoth : CardDef :=
  fromOracle [
    "Chosen by Valgavoth",
    "{3}{W}",
    "Enchantment — Aura",
    "Enchant creature you control",
    "Enchanted creature gets +2/+2 for each Aura and Equipment attached to it.",
    "All damage that would be dealt to you is dealt to enchanted creature instead."
  ]

def cirinaBargainspinner : CardDef :=
  fromOracle [
    "Cirina Bargainspinner",
    "{3}{W/U}",
    "Legendary Creature — Spider Human Hero",
    "3/2",
    "During your turn, Cirina Bargainspinner has flying.",
    "When Cirina Bargainspinner enters, search your library for an Aura or Equipment card, reveal it, put it into your hand, then shuffle."
  ]

def clandestineWork : CardDef :=
  fromOracle [
    "Clandestine Work",
    "{2}{B}",
    "Sorcery",
    "Surveil 2, then draw two cards. You lose 2 life. (To surveil 2, look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def confessorsBindings : CardDef :=
  fromOracle [
    "Confessor's Bindings",
    "{W}",
    "Enchantment",
    "At the beginning of your end step, you may tap two untapped creatures and/or Treasures you control. If you do, draw a card. Otherwise, sacrifice this enchantment."
  ]

def crashRecklessEndrider : CardDef :=
  fromOracle [
    "Crash, Reckless Endrider",
    "{2}{B/R}",
    "Legendary Creature — Mutant Villain",
    "2/3",
    "At the beginning of your first main phase, you may discard a card. When you do, target creature can't block this turn.",
    "Whenever a creature an opponent controls dies, Crash deals 1 damage to that player."
  ]

def crenOfTheSpiderBrood : CardDef :=
  fromOracle [
    "Cren of the Spider Brood",
    "{3}{R}{G}{W}",
    "Legendary Creature — Spider Human Hero",
    "4/3",
    "First strike, haste",
    "{2}: Put a +1/+1 counter on Cren of the Spider Brood. He gains hexproof and becomes colorless until end of turn.",
    "Whenever you attack, double the number of each kind of counter on each Spider and legendary creature you control."
  ]

def crenUndercityDreamer : CardDef :=
  fromOracle [
    "Cren, Undercity Dreamer",
    "{1}{G}",
    "Legendary Creature — Human Citizen Hero",
    "1/2",
    "When Cren enters, put a +1/+1 counter on each of up to two target creatures.",
    "{3}{R}{G}{W}: Transform Cren. Activate only as a sorcery.",
    "//",
    "Cren of the Spider Brood",
    "{3}{R}{G}{W}",
    "Legendary Creature — Spider Human Hero",
    "4/3",
    "First strike, haste",
    "{2}: Put a +1/+1 counter on Cren of the Spider Brood. He gains hexproof and becomes colorless until end of turn.",
    "Whenever you attack, double the number of each kind of counter on each Spider and legendary creature you control."
  ]

def crimeSceneInstructor : CardDef :=
  fromOracle [
    "Crime-Scene Instructor",
    "{1}{W}",
    "Creature — Human Detective",
    "1/1",
    "This creature enters with a +1/+1 counter on it.",
    "When this creature leaves the battlefield, put its +1/+1 counters on target creature you control."
  ]

def cruelCaracals : CardDef :=
  fromOracle [
    "Cruel Caracals",
    "{1}{G}",
    "Creature — Cat Villain",
    "2/2",
    "{2}{G}: This creature gets +2/+2 until end of turn. Activate only once each turn."
  ]

def damningCaress : CardDef :=
  fromOracle [
    "Damning Caress",
    "{4}{B}",
    "Sorcery",
    "This spell costs {2} less to cast if you control a Villain.",
    "Destroy target creature. You gain 2 life."
  ]

def darvalWhoseWebProtects : CardDef :=
  fromOracle [
    "Darval, Whose Web Protects",
    "{2}{W}",
    "Legendary Creature — Spider Human Hero",
    "3/3",
    "Enweb {W} (You may cast this spell for {W} if you also return a tapped creature you control to its owner's hand.)"
  ]

def dataScrubber : CardDef :=
  fromOracle [
    "Data Scrubber",
    "{3}",
    "Artifact Creature — Human Robot Villain",
    "2/1",
    "When this creature enters, exile up to one target card from a graveyard. Target creature you control connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on that creature.)"
  ]

def deathflameBurst : CardDef :=
  fromOracle [
    "Deathflame Burst",
    "{2}{R}",
    "Sorcery",
    "Deathflame Burst deals 4 damage to target creature.",
    "Mayhem {1}{R} (You may cast this card from your graveyard for {1}{R} if you discarded it this turn. Timing rules still apply.)"
  ]

def demeraSoulOfASpider : CardDef :=
  fromOracle [
    "Demera, Soul of a Spider",
    "{1}{G/W}",
    "Legendary Creature — Human Performer",
    "2/2",
    "Whenever a Spider you control enters, draw a card. This ability triggers only once each turn."
  ]

def desecrexGiftOfServitude : CardDef :=
  fromOracle [
    "Desecrex, Gift of Servitude",
    "{2}{B}{R}",
    "Legendary Creature — Symbiote Villain",
    "4/3",
    "Trample",
    "When Desecrex enters, return target creature card with mana value 3 or less from your graveyard to the battlefield. It gains \"This creature attacks each combat if able\" and \"When this creature deals combat damage to a player, sacrifice it.\"",
    "Mayhem {B}{R}"
  ]

def detectIntrusion : CardDef :=
  fromOracle [
    "Detect Intrusion",
    "{1}{U}",
    "Instant",
    "Enweb {U} (You may cast this spell for {U} if you also return a tapped creature you control to its owner's hand.)",
    "Counter target instant spell, sorcery spell, or triggered ability."
  ]

def diligentWebkeepers : CardDef :=
  fromOracle [
    "Diligent Webkeepers",
    "{4}{G/W}",
    "Creature — Spider Hero",
    "4/3",
    "When this creature enters, put a +1/+1 counter on each other creature you control."
  ]

def dreadfangLoathedByFans : CardDef :=
  fromOracle [
    "Dreadfang, Loathed by Fans",
    "{1}{R}{G}",
    "Legendary Creature — Human Warrior Villain",
    "*/4",
    "Vigilance",
    "Dreadfang's power is equal to the greatest mana value among permanents you control."
  ]

def drixInterception : CardDef :=
  fromOracle [
    "Drix Interception",
    "{1}{U}{U}",
    "Instant",
    "Choose one or both —",
    "• Counter target spell.",
    "• Tap one or two target creatures."
  ]

def drunethReviverOfTheHive : CardDef :=
  fromOracle [
    "Druneth, Reviver of the Hive",
    "{G}{U}",
    "Legendary Creature — Human Scientist Villain",
    "1/1",
    "Trample",
    "Whenever you cast a creature spell with mana value equal to Druneth's power, copy that spell, except the copy isn't legendary. Then put a +1/+1 counter on Druneth. (The copy becomes a token.)"
  ]

def duskmournsClaim : CardDef :=
  fromOracle [
    "Duskmourn's Claim",
    "{2}{B}",
    "Enchantment",
    "At the beginning of your end step, two target players each reveal the top card of their library. They each lose life equal to the mana value of the card revealed by the other player. Then they each put the card they revealed into their hand."
  ]

def eccentricArachnologist : CardDef :=
  fromOracle [
    "Eccentric Arachnologist",
    "{2}{G}",
    "Creature — Human Advisor",
    "2/3",
    "{T}: Add one mana of any color.",
    "{2}{G}, {T}: Put a +1/+1 counter on target Spider. Activate only as a sorcery."
  ]

def egrixTheBileBulwark : CardDef :=
  fromOracle [
    "Egrix the Bile Bulwark",
    "{3}{B}{B}",
    "Legendary Creature — Symbiote Spider Hero",
    "4/4",
    "Deathtouch, lifelink",
    "Whenever Egrix attacks, until end of turn, you may look at the top card of your library any time and you may play cards from the top of your library. If you cast a spell this way, pay life equal to its mana value rather than pay its mana cost."
  ]

def error9ViralNode : CardDef :=
  fromOracle [
    "Error-9, Viral Node",
    "{4}",
    "Legendary Artifact Creature — Robot Villain",
    "3/3",
    "At the beginning of combat on your turn, target non-Equipment artifact you control becomes an artifact creature with base power and toughness 3/3 until end of turn. Untap it."
  ]

def exclusiveNightclub : CardDef :=
  fromOracle [
    "Exclusive Nightclub",
    "Land",
    "This land enters tapped.",
    "When this land enters from a graveyard, you lose 2 life.",
    "{T}: Add {U}, {B}, or {R}.",
    "Mayhem (You may play this card from your graveyard if you discarded it this turn. Timing rules still apply.)"
  ]

def eztliOfTheThousandMoons : CardDef :=
  fromOracle [
    "Eztli of the Thousand Moons",
    "{4}{W}",
    "Legendary Creature — Human Hero",
    "3/4",
    "Flying",
    "When Eztli enters, another target creature you control gains flying until end of turn."
  ]

def fateweaver : CardDef :=
  fromOracle [
    "Fateweaver",
    "{G}",
    "Creature — Spider",
    "1/1",
    "Reach, deathtouch",
    "{2}, Sacrifice this creature: Search your library for a Spider Hero card, reveal it, put it into your hand, then shuffle. Activate only as a sorcery."
  ]

def favoredFighter : CardDef :=
  fromOracle [
    "Favored Fighter",
    "{3}{G}",
    "Creature — Human Warrior Performer",
    "4/4",
    "When this creature enters, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "This creature can't be blocked by more than one creature."
  ]

def fearsomeRidgeline : CardDef :=
  fromOracle [
    "Fearsome Ridgeline",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color.",
    "{1}, {T}: Target legendary creature gains menace until end of turn. Activate only as a sorcery."
  ]

def fireBrainedScheme : CardDef :=
  fromOracle [
    "Fire-Brained Scheme",
    "{R}",
    "Sorcery",
    "Choose one —",
    "• Exile the top two cards of your library. Choose one of them. Until the end of your next turn, you may play that card.",
    "• One or two target creatures each get +1/+0 and gain first strike until end of turn."
  ]

def fizikEtheriumMechanic : CardDef :=
  fromOracle [
    "Fizik, Etherium Mechanic",
    "{3}",
    "Legendary Artifact Creature — Spider Hero",
    "2/3",
    "Vigilance",
    "{T}: Put a +1/+1 counter on each artifact creature and/or Vehicle you control.",
    "{2}, Remove two +1/+1 counters from among artifacts you control: Draw a card."
  ]

def fleemGobensCreation : CardDef :=
  fromOracle [
    "Fleem, Goben's Creation",
    "{1}{U}{B}{R}",
    "Legendary Creature — Goblin Human Villain",
    "3/3",
    "Flying, menace",
    "Spells you cast from your graveyard cost {2} less to cast.",
    "Each nonland card in your graveyard has mayhem. The mayhem cost is equal to its mana cost. (You may cast a card from your graveyard for its mayhem cost if you discarded it this turn. Timing rules still apply.)"
  ]

def freestriderAces : CardDef :=
  fromOracle [
    "Freestrider Aces",
    "{2}{W}",
    "Creature — Human Mercenary",
    "2/3",
    "At the beginning of combat on your turn, up to one target creature gains first strike and vigilance until end of turn."
  ]

def fullThrottleFanatic : CardDef :=
  fromOracle [
    "Full-Throttle Fanatic",
    "{1}{R}",
    "Creature — Human Pilot",
    "3/1",
    "{1}, {T}: Target creature gains haste until end of turn."
  ]

def galvanizedWorkforce : CardDef :=
  fromOracle [
    "Galvanized Workforce",
    "{1}{R}",
    "Creature — Human Citizen",
    "2/2",
    "Trample",
    "Whenever you cast a spell with mana value 4 or greater, this creature deals 1 damage to each opponent.",
    "{5}{R}: Put two +1/+1 counters on this creature. Activate only as a sorcery."
  ]

def generousBettyWray : CardDef :=
  fromOracle [
    "Generous Betty Wray",
    "{2}{W}",
    "Legendary Creature — Human Mercenary Hero",
    "2/3",
    "When Generous Betty Wray enters, put a +1/+1 counter on another target creature.",
    "Whenever Generous Betty Wray attacks, target modified creature you control gains lifelink until end of turn. (Equipment, Auras you control, and counters are modifications.)"
  ]

def giantcraftHelm : CardDef :=
  fromOracle [
    "Giantcraft Helm",
    "{1}",
    "Artifact — Equipment",
    "Whenever a creature you control with mana value 5 or greater enters, you may attach this Equipment to it.",
    "Equipped creature gets +4/+4.",
    "Equip {5}"
  ]

def gloriaTheGreatArmorer : CardDef :=
  fromOracle [
    "Gloria, the Great Armorer",
    "{1}{R}{W}",
    "Legendary Creature — Spider Human Hero",
    "3/3",
    "Whenever you attack, put a +1/+1 counter on target attacking creature.",
    "Whenever a modified creature you control deals combat damage to a player, exile the top card of your library. You may play that card this turn. (Equipment, Auras you control, and counters are modifications.)"
  ]

def gobenGeneSpliceSavant : CardDef :=
  fromOracle [
    "Goben, Gene-Splice Savant",
    "{1}{U}",
    "Legendary Creature — Human Scientist Villain",
    "1/1",
    "Goben can't be blocked.",
    "Whenever Goben deals combat damage to a player, he connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on this creature.)",
    "{1}{U}{B}{R}: Transform Goben. Activate only as a sorcery.",
    "//",
    "Fleem, Goben's Creation",
    "{1}{U}{B}{R}",
    "Legendary Creature — Goblin Human Villain",
    "3/3",
    "Flying, menace",
    "Spells you cast from your graveyard cost {2} less to cast.",
    "Each nonland card in your graveyard has mayhem. The mayhem cost is equal to its mana cost. (You may cast a card from your graveyard for its mayhem cost if you discarded it this turn. Timing rules still apply.)"
  ]

def goroRelScourgeToSpiders : CardDef :=
  fromOracle [
    "Goro Rel, Scourge to Spiders",
    "{2}",
    "Legendary Artifact Creature — Human Villain",
    "2/1",
    "Whenever Goro Rel deals damage to a Spider, destroy that creature.",
    "{6}, Exile this card from your graveyard: Create two tapped 1/1 colorless Robot artifact creature tokens with flying."
  ]

def hexOfUndeath : CardDef :=
  fromOracle [
    "Hex of Undeath",
    "{6}{B}",
    "Sorcery",
    "Return up to six target creature cards with different names from your graveyard to the battlefield."
  ]

def hideInMundanity : CardDef :=
  fromOracle [
    "Hide in Mundanity",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature is a Citizen with base power and toughness 1/1. It has defender and loses all other abilities. (It also loses all other creature types.)"
  ]

def janaiAndHoppyRoofskippers : CardDef :=
  fromOracle [
    "Janai and Hoppy, Roofskippers",
    "{G}{W}",
    "Legendary Creature — Spider Human Hero",
    "2/2",
    "During your turn, Janai and Hoppy has flying.",
    "When Janai and Hoppy leaves the battlefield, create a 1/1 green and white Human Citizen creature token."
  ]

def kavaeroMindBitten : CardDef :=
  fromOracle [
    "Kavaero, Mind-Bitten",
    "{2}{U}{B}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "You may have Kavaero enter as a copy of any creature card in a graveyard, except his name is Kavaero, Mind-Bitten and he's a 4/4 Spider Human Hero in addition to his other types. When you do, exile that card."
  ]

def kazuoRuthlessRival : CardDef :=
  fromOracle [
    "Kazuo, Ruthless Rival",
    "{4}{R}{R}",
    "Legendary Creature — Human Rogue Villain",
    "5/5",
    "During your turn, Kazuo has first strike.",
    "When Kazuo enters, he deals 2 damage to target creature and 2 damage to that creature's controller."
  ]

def kephonRageIncubator : CardDef :=
  fromOracle [
    "Kephon, Rage Incubator",
    "{4}{R}",
    "Legendary Creature — Dinosaur Villain",
    "5/4",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "{1}{R}, Discard this card: Until end of turn, target creature you control gets +3/+1 and becomes a Dinosaur in addition to its other types."
  ]

def kingOfTheColdbloodCurse : CardDef :=
  fromOracle [
    "King of the Coldblood Curse",
    "{2}{G}{G}",
    "Legendary Creature — Lizard Villain",
    "5/5",
    "Trample",
    "When King of the Coldblood Curse enters, up to one other target creature loses all abilities and becomes a green Lizard creature with base power and toughness 4/4."
  ]

def kivniOrbWeaver : CardDef :=
  fromOracle [
    "Kivni, Orb Weaver",
    "{B}{R}",
    "Legendary Creature — Spider Human Hero",
    "2/1",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When Kivni enters, you may discard a card. If you do, put a +1/+1 counter on him.",
    "Mayhem {B/R} (You may cast this card from your graveyard for {B/R} if you discarded it this turn. Timing rules still apply.)"
  ]

def knifeTrick : CardDef :=
  fromOracle [
    "Knife Trick",
    "{B/R}",
    "Sorcery",
    "As an additional cost to cast this spell, discard a card or pay {2}.",
    "Knife Trick deals 3 damage to target creature."
  ]

def krazaTheSwarmAsOne : CardDef :=
  fromOracle [
    "Kraza, the Swarm as One",
    "{1}{R}",
    "Legendary Creature — Spider Human Hero",
    "2/1",
    "Riot (This creature enters with your choice of a +1/+1 counter or haste.)",
    "Other Spiders you control have riot.",
    "Spells and abilities can't be countered.",
    "Damage can't be prevented."
  ]

def krobleEnvoyOfTheBog : CardDef :=
  fromOracle [
    "Kroble, Envoy of the Bog",
    "{4}{B}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "Menace",
    "Whenever a creature you control attacks alone, put a +1/+1 counter on it. Then surveil X, where X is the number of counters on it. (Look at the top X cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def kumonosuTheWatchful : CardDef :=
  fromOracle [
    "Kumonosu, the Watchful",
    "{3}{W}{U}",
    "Legendary Artifact Creature — Spider Hero",
    "4/4",
    "Vigilance",
    "When Kumonosu enters, put a +1/+1 counter on target creature.",
    "Whenever a modified creature you control deals combat damage to a player, draw a card. (Equipment, Auras you control, and counters are modifications.)"
  ]

def lavabornGoblins : CardDef :=
  fromOracle [
    "Lavaborn Goblins",
    "{4}{R}",
    "Creature — Goblin Berserker Villain",
    "5/4",
    "Haste",
    "Mayhem {2}{R} (You may cast this card from your graveyard for {2}{R} if you discarded it this turn. Timing rules still apply.)"
  ]

def lavabrinkRepelsTheMagmaloth : CardDef :=
  fromOracle [
    "Lavabrink Repels the Magmaloth",
    "{4}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Until your next turn, each creature attacks each combat if able and attacks a player other than you if able.",
    "II — Add {R}{R}{R}.",
    "III — This Saga deals 5 damage to each opponent."
  ]

def lazloEnthusiasticAccuser : CardDef :=
  fromOracle [
    "Lazlo, Enthusiastic Accuser",
    "{2}{R}",
    "Legendary Creature — Human Citizen",
    "2/2",
    "When Lazlo enters, suspect up to one target creature. (A suspected creature has menace and can't block.)",
    "Whenever a creature you control with menace attacks, create a Treasure token."
  ]

def leylineWeaver : CardDef :=
  fromOracle [
    "Leyline Weaver",
    "{1}{R/G}",
    "Creature — Spider Avatar",
    "2/2",
    "Reach",
    "{T}: Add {R} or {G}.",
    "Whenever you cast a spell with mana value 4 or greater, untap this creature."
  ]

def livelyLeap : CardDef :=
  fromOracle [
    "Lively Leap",
    "{W}",
    "Instant",
    "Target creature gets +2/+2 and gains flying until end of turn. If it's a Spider, you gain 2 life."
  ]

def lostInLittjara : CardDef :=
  fromOracle [
    "Lost in Littjara",
    "{3}{U}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Surveil 3.",
    "II — When you next cast a creature spell this turn, copy it, except the copy isn't legendary.",
    "III — Choose a card name. Whenever a creature with the chosen name deals combat damage to a player this turn, draw a card."
  ]

def luisPompousPillager : CardDef :=
  fromOracle [
    "Luis, Pompous Pillager",
    "{X}{B}{B}",
    "Legendary Creature — Vampire Villain",
    "2/1",
    "Lifelink",
    "Luis enters with X +1/+1 counters on him.",
    "When Luis enters, he deals X damage to target opponent."
  ]

def makdeeAndItlaSkysnarers : CardDef :=
  fromOracle [
    "Makdee and Itla, Skysnarers",
    "{1}{W/U}",
    "Legendary Creature — Spider Human Hero",
    "2/2",
    "Flying",
    "Artifacts and creatures your opponents control enter tapped."
  ]

def margotOnTheCase : CardDef :=
  fromOracle [
    "Margot, On the Case",
    "{1}{W}{U}",
    "Legendary Creature — Human Detective Hero",
    "1/1",
    "Double strike",
    "Margot can't be blocked."
  ]

def merataNeuronHacker : CardDef :=
  fromOracle [
    "Merata, Neuron Hacker",
    "{U}",
    "Legendary Creature — Human Scientist Villain",
    "0/2",
    "Whenever you draw your first or second card each turn, put an ingenuity counter on Merata.",
    "{T}: You may cast an artifact spell from your hand with mana value less than or equal to the number of ingenuity counters on Merata without paying its mana cost."
  ]

def miasmicMist : CardDef :=
  fromOracle [
    "Miasmic Mist",
    "{1}{B}{B}",
    "Sorcery",
    "Mayhem {3}{B} (You may cast this card from your graveyard for {3}{B} if you discarded it this turn. Timing rules still apply.)",
    "All creatures get -2/-2 until end of turn. If this spell's mayhem cost was paid, creatures your opponents control get -2/-2 until end of turn instead."
  ]

def mothwingShroud : CardDef :=
  fromOracle [
    "Mothwing Shroud",
    "{2}{W}",
    "Enchantment",
    "When this enchantment enters, exile target nonland permanent an opponent controls until this enchantment leaves the battlefield."
  ]

def neachPinnaclePariah : CardDef :=
  fromOracle [
    "Neach, Pinnacle Pariah",
    "{5}{U}{B}",
    "Legendary Creature — Human Scientist Villain",
    "4/8",
    "Other Villains you control get +2/+2.",
    "Your maximum hand size is eight.",
    "At the beginning of your end step, if you have fewer than eight cards in hand, draw cards equal to the difference."
  ]

def niaFabledSkyclimber : CardDef :=
  fromOracle [
    "Nia, Fabled Skyclimber",
    "{2}{U}{R}{W}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "Flying, vigilance, haste",
    "Whenever you play a land from exile or cast a spell from exile, put a +1/+1 counter on Nia.",
    "Remove two counters from Nia: Exile the top card of your library. You may play that card this turn."
  ]

def niaSkysailStoryteller : CardDef :=
  fromOracle [
    "Nia, Skysail Storyteller",
    "{1}{R}",
    "Legendary Creature — Human Performer Hero",
    "2/1",
    "When Nia enters, exile the top card of your library. You may play that card for as long as you control this creature.",
    "{2}{U}{R}{W}: Transform Nia. Activate only as a sorcery.",
    "//",
    "Nia, Fabled Skyclimber",
    "{2}{U}{R}{W}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "Flying, vigilance, haste",
    "Whenever you play a land from exile or cast a spell from exile, put a +1/+1 counter on Nia.",
    "Remove two counters from Nia: Exile the top card of your library. You may play that card this turn."
  ]

def nillVesselOfValgavoth : CardDef :=
  fromOracle [
    "Nill, Vessel of Valgavoth",
    "{2}{B}",
    "Legendary Creature — Human Villain",
    "2/2",
    "When Nill enters, return target Villain card from your graveyard to your hand.",
    "Villain spells you cast cost {1} less to cast."
  ]

def nuAndSumiCareerCriminals : CardDef :=
  fromOracle [
    "Nu and Sumi, Career Criminals",
    "{3}{B}{R}",
    "Legendary Creature — Goblin Human Villain",
    "3/3",
    "Flying, deathtouch",
    "Whenever Nu and Sumi attacks, discard a card. Then draw a card for each card you've discarded this turn."
  ]

def obscuraAlleylurkers : CardDef :=
  fromOracle [
    "Obscura Alleylurkers",
    "{2}{U}",
    "Creature — Human Villain",
    "2/1",
    "Flash",
    "Whenever this creature attacks, it connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on this creature.)"
  ]

def olxMouthToManyEyes : CardDef :=
  fromOracle [
    "Olx, Mouth to Many Eyes",
    "{4}{U}{U}",
    "Legendary Creature — Mutant Advisor",
    "4/4",
    "You may look at the top card of your library any time.",
    "You may cast Spider spells and noncreature spells from the top of your library.",
    "Whenever you attack, you may mill a card. (You may put the top card of your library into your graveyard.)"
  ]

def opulentValet : CardDef :=
  fromOracle [
    "Opulent Valet",
    "{3}",
    "Artifact Creature — Construct",
    "1/1",
    "Flying",
    "When this creature enters, create a 1/1 green and white Human Citizen creature token."
  ]

def orrisLastOfTheWebLords : CardDef :=
  fromOracle [
    "Orris, Last of the Web Lords",
    "{4}{G}",
    "Legendary Creature — Spider Human Advisor",
    "3/5",
    "Reach",
    "At the beginning of combat on your turn, target Spider you control gets +2/+2 until end of turn."
  ]

def outsmartTheAmateur : CardDef :=
  fromOracle [
    "Outsmart the Amateur",
    "{3}{U}{U}",
    "Instant",
    "Choose one —",
    "• Draw three cards.",
    "• Counter target spell. Draw a card."
  ]

def ozorChroniclerOfCollapse : CardDef :=
  fromOracle [
    "Ozor, Chronicler of Collapse",
    "{4}{U}",
    "Legendary Creature — Human Scientist Villain",
    "4/5",
    "As long as there are eight or more cards in your graveyard, Ozor has base power and toughness 8/8.",
    "As long as you control another Villain, Ozor has hexproof. (He can't be the target of spells or abilities your opponents control.)"
  ]

def perfectedPastry : CardDef :=
  fromOracle [
    "Perfected Pastry",
    "{1}",
    "Artifact — Food",
    "{W}, {T}, Sacrifice this artifact: Put a +1/+1 counter on up to one target creature. Draw a card. Activate only as a sorcery.",
    "{2}, {T}, Sacrifice this artifact: You gain 3 life and draw a card."
  ]

def perilousLunge : CardDef :=
  fromOracle [
    "Perilous Lunge",
    "{2}{G}",
    "Sorcery",
    "Put a +1/+1 counter on target creature you control. It fights target creature an opponent controls. (Each deals damage equal to its power to the other.)"
  ]

def phantasmalVision : CardDef :=
  fromOracle [
    "Phantasmal Vision",
    "{1}{U}",
    "Creature — Illusion Villain",
    "1/3",
    "Flying, vigilance",
    "Whenever this creature attacks, mill a card. (Put the top card of your library into your graveyard.)"
  ]

def phenomenaRecorder : CardDef :=
  fromOracle [
    "Phenomena Recorder",
    "{1}",
    "Artifact",
    "This artifact enters with three film counters on it.",
    "{2}, {T}, Remove a film counter from this artifact: Copy target activated or triggered ability you control. You may choose new targets for the copy."
  ]

def pinnacleResearchTeam : CardDef :=
  fromOracle [
    "Pinnacle Research Team",
    "{3}{U}",
    "Creature — Human Scientist",
    "1/5",
    "{6}{U}: Draw two cards."
  ]

def principledReferee : CardDef :=
  fromOracle [
    "Principled Referee",
    "{3}{W}",
    "Creature — Human Citizen",
    "2/3",
    "When this creature enters, choose one —",
    "• Put a +1/+1 counter on each of up to two target creatures.",
    "• Return target creature card with mana value 2 or less from your graveyard to your hand."
  ]

def qoneusHorizonSplicer : CardDef :=
  fromOracle [
    "Qoneus, Horizon Splicer",
    "{3}{W}{B}",
    "Legendary Creature — Human Scientist Villain",
    "4/4",
    "When Qoneus enters, exile up to one target nonland permanent and up to one target nonland permanent card from a graveyard.",
    "When Qoneus dies, put him on the bottom of his owner's library. If you do, return the exiled cards to their owners' hands."
  ]

def quintsInsight : CardDef :=
  fromOracle [
    "Quint's Insight",
    "{1}{R}",
    "Enchantment",
    "At the beginning of your first main phase, discard a card. If you do, draw a card.",
    "Whenever you play a land or cast a spell from anywhere other than your hand, this enchantment deals 1 damage to each opponent."
  ]

def realityFulcrum : CardDef :=
  fromOracle [
    "Reality Fulcrum",
    "{4}",
    "Artifact",
    "When this artifact enters, exile the top two cards of your library. Until the end of your next turn, you may play those cards.",
    "{T}: Add two mana in any combination of colors. Spend this mana only to cast spells from exile."
  ]

def remarkableReadings : CardDef :=
  fromOracle [
    "Remarkable Readings",
    "{3}{W}",
    "Enchantment — Aura",
    "Enchant land",
    "When this Aura enters, create three 1/1 green and white Human Citizen creature tokens.",
    "Enchanted land has \"{1}, {T}: Target creature gets +1/+1 until end of turn for each creature you control. Activate only as a sorcery.\""
  ]

def remorselessCoup : CardDef :=
  fromOracle [
    "Remorseless Coup",
    "{2}{B}",
    "Instant",
    "Put target creature on the bottom of its owner's library. You lose 2 life unless you control a Villain."
  ]

def restlessRazorkin : CardDef :=
  fromOracle [
    "Restless Razorkin",
    "{2}{R}",
    "Creature — Human Rogue Villain",
    "3/3",
    "Trample",
    "Whenever you cast a spell with mana value 4 or greater, you may exile the top card of your library. If you do, you may play that card until you exile another card with this creature."
  ]

def rhilexTheAccursed : CardDef :=
  fromOracle [
    "Rhilex the Accursed",
    "{2}{B}",
    "Legendary Creature — Symbiote Soldier Hero",
    "2/3",
    "Flash",
    "Menace",
    "Whenever another nontoken creature you control dies, you draw a card and lose 1 life."
  ]

def risheiGetawayAccomplice : CardDef :=
  fromOracle [
    "Rishei, Getaway Accomplice",
    "{5}{U/B}",
    "Legendary Creature — Human Artificer Villain",
    "4/6",
    "Flying",
    "Whenever Rishei attacks, other Villains you control gain flying until end of turn."
  ]

def riznaTheSpiderCrowned : CardDef :=
  fromOracle [
    "Rizna, the Spider-Crowned",
    "{R}",
    "Legendary Creature — Spider Human Hero",
    "1/2",
    "Whenever you attack with two or more Spiders, put a +1/+1 counter on Rizna.",
    "Whenever Rizna deals 4 or more damage, exile the top card of your library. Until the end of your next turn, you may play that card."
  ]

def rouseTheSwarm : CardDef :=
  fromOracle [
    "Rouse the Swarm",
    "{3}{G}",
    "Enchantment",
    "When this enchantment enters, create a 2/1 green Spider creature token with reach, then you gain 1 life for each Spider you control.",
    "Spiders you control get +1/+1 and can't be blocked by creatures with defender."
  ]

def ruzicBooedButVictorious : CardDef :=
  fromOracle [
    "Ruzic, Booed but Victorious",
    "{1}{B/R}{B/R}",
    "Legendary Creature — Goblin Villain",
    "5/4",
    "At the beginning of your upkeep, discard a card, then create a Treasure token.",
    "Mayhem {2}{B/R} (You may cast this card from your graveyard for {2}{B/R} if you discarded it this turn. Timing rules still apply.)"
  ]

def sadisticStringPuller : CardDef :=
  fromOracle [
    "Sadistic String-Puller",
    "{3}{R}",
    "Creature — Spider Horror Citizen",
    "4/3",
    "Mayhem {1}{R} (You may cast this card from your graveyard for {1}{R} if you discarded it this turn. Timing rules still apply.)"
  ]

def sarnOfTheSilkenThrone : CardDef :=
  fromOracle [
    "Sarn of the Silken Throne",
    "{3}{W}",
    "Legendary Creature — Spider Human Hero",
    "3/4",
    "Enweb {2}{W} (You may cast this spell for {2}{W} if you also return a tapped creature you control to its owner's hand.)",
    "At the beginning of your end step, if two or more creatures entered the battlefield under your control this turn, you draw a card and gain 2 life."
  ]

def scionsOfTheUrSpider : CardDef :=
  fromOracle [
    "Scions of the Ur-Spider",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Spider Human Hero",
    "5/5",
    "Flying, first strike, trample, lifelink, haste",
    "At the beginning of combat on your turn, other Spiders you control gain flying, first strike, trample, lifelink, and haste until end of turn."
  ]

def scorvusAmesCrimelord : CardDef :=
  fromOracle [
    "Scorvus Ames, Crimelord",
    "{3}{B}",
    "Legendary Creature — Scorpion Human Villain",
    "3/3",
    "Deathtouch",
    "At the beginning of your end step, if a creature died this turn, target creature you control connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on that creature.)"
  ]

def scuttlingSpidercoach : CardDef :=
  fromOracle [
    "Scuttling Spidercoach",
    "{3}",
    "Artifact — Vehicle",
    "3/3",
    "Trample",
    "Whenever this Vehicle attacks or blocks, it gets +1/+1 until end of turn for each Spider you control.",
    "Crew 2"
  ]

def selesnyaArchivist : CardDef :=
  fromOracle [
    "Selesnya Archivist",
    "{3}{G}",
    "Creature — Human Citizen",
    "3/3",
    "When this creature enters, choose one —",
    "• Return target card with mana value 4 or greater from your graveyard to your hand.",
    "• Exile target artifact or enchantment."
  ]

def skitteringKitten : CardDef :=
  fromOracle [
    "Skittering Kitten",
    "{R}",
    "Creature — Spider Cat Hero",
    "1/1",
    "Haste",
    "Discard a card, Sacrifice this creature: Draw a card."
  ]

def skvxTheAugmenter : CardDef :=
  fromOracle [
    "Skv'x the Augmenter",
    "{2}{U/B}",
    "Legendary Creature — Symbiote Spider Hero",
    "2/4",
    "Whenever this creature deals combat damage to a player, look at that many cards from the top of your library. Put one of them into your hand and the rest into your graveyard.",
    "{2}{U/B}, Exile this card from your graveyard: Put a +1/+1 counter on target creature you control. It gains this card's other abilities. Activate only as a sorcery."
  ]

def snatchBack : CardDef :=
  fromOracle [
    "Snatch Back",
    "{1}{U}",
    "Instant",
    "Kicker {1}{U} (You may pay an additional {1}{U} as you cast this spell.)",
    "Return target nonland permanent to its owner's hand. If this spell was kicked, draw a card."
  ]

def spectralRestitching : CardDef :=
  fromOracle [
    "Spectral Restitching",
    "{X}{U}",
    "Instant",
    "Exile X target artifacts and/or creatures. Return the exiled cards to the battlefield under their owners' control at the beginning of the next end step."
  ]

def steelwebSurveyor : CardDef :=
  fromOracle [
    "Steelweb Surveyor",
    "{2}",
    "Artifact Creature — Spider Robot Scout",
    "2/1",
    "Reach",
    "When this creature enters, you may search your library for a basic land card, reveal it, then shuffle and put that card on top."
  ]

def stitchersWings : CardDef :=
  fromOracle [
    "Stitcher's Wings",
    "{3}",
    "Artifact — Equipment",
    "When this Equipment enters, if it was cast from your graveyard, attach it to target creature you control.",
    "Equipped creature gets +2/+0 and has flying and haste.",
    "Equip {2}",
    "Mayhem {2}"
  ]

def surrisSilkTechVanguard : CardDef :=
  fromOracle [
    "Surris, Silk-Tech Vanguard",
    "{1}{G}{W}{U}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "Reach, vigilance",
    "Each legendary spell you cast that's one or more colors has enweb {G}{W}{U}. (You may cast a spell for its cost if you also return a tapped creature you control to its owner's hand.)"
  ]

def surrisSpidersilkInnovator : CardDef :=
  fromOracle [
    "Surris, Spidersilk Innovator",
    "{1}{W}",
    "Legendary Creature — Human Scientist Hero",
    "0/1",
    "When Surris enters, create a 2/1 green Spider creature token with reach.",
    "{1}{G}{W}{U}: Transform Surris. Activate only as a sorcery.",
    "//",
    "Surris, Silk-Tech Vanguard",
    "{1}{G}{W}{U}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "Reach, vigilance",
    "Each legendary spell you cast that's one or more colors has enweb {G}{W}{U}. (You may cast a spell for its cost if you also return a tapped creature you control to its owner's hand.)"
  ]

def tarantuskUnwiselyAwoken : CardDef :=
  fromOracle [
    "Tarantusk, Unwisely Awoken",
    "{1}{G}",
    "Legendary Creature — Spider Boar Hero",
    "2/2",
    "When Tarantusk enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Other Spiders, Boars, Bats, Bears, Birds, Cats, Dogs, Frogs, Jackals, Lizards, Mice, Otters, Rabbits, Raccoons, Rats, Squirrels, Turtles, and Wolves you control get +1/+1."
  ]

def tearleEntropicHunger : CardDef :=
  fromOracle [
    "Tearle, Entropic Hunger",
    "{2}{U}{B}",
    "Legendary Creature — Vampire Scientist Villain",
    "3/1",
    "Flying, vigilance, lifelink",
    "{U}{B}, Exile this card from your graveyard: Look at the top three cards of your library. Put one of them into your hand and the rest on the bottom of your library in any order."
  ]

def templeTrap : CardDef :=
  fromOracle [
    "Temple Trap",
    "{5}",
    "Artifact",
    "When this artifact enters, it deals 5 damage to target creature.",
    "{1}{R}, Discard this card: Destroy target artifact."
  ]

def tethexGiftOfMalice : CardDef :=
  fromOracle [
    "Tethex, Gift of Malice",
    "{4}{B}",
    "Legendary Creature — Symbiote Villain",
    "4/5",
    "Deathtouch",
    "{2}{B}, Exile this card from your graveyard: Put two +1/+1 counters on target creature. It gains deathtouch until end of turn. Activate only as a sorcery."
  ]

def theClutterCluster : CardDef :=
  fromOracle [
    "The Clutter Cluster",
    "{1}{G}",
    "Legendary Creature — Spider Hero",
    "2/3",
    "Enweb {4}{G}{G} (You may cast this spell for {4}{G}{G} if you also return a tapped creature you control to its owner's hand.)",
    "When The Clutter Cluster enters, if they were cast using enweb, you gain 3 life and create two 2/1 green Spider creature tokens with reach."
  ]

def theHouseGrowsHungry : CardDef :=
  fromOracle [
    "The House Grows Hungry",
    "{2}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Destroy target creature.",
    "II — Each player may discard a card. Each player who doesn't loses 3 life.",
    "III — Exile any number of target players' graveyards."
  ]

def theInfernus : CardDef :=
  fromOracle [
    "The Infernus",
    "{2}{R}",
    "Legendary Creature — Elemental Villain",
    "0/0",
    "When The Infernus enters, search your library for a basic Mountain card, put it onto the battlefield tapped, then shuffle.",
    "The Infernus gets +1/+1 for each Mountain you control.",
    "When The Infernus leaves the battlefield, sacrifice a land."
  ]

def theScouringStormsoul : CardDef :=
  fromOracle [
    "The Scouring Stormsoul",
    "{1}{G}{G}",
    "Legendary Creature — Sand Elemental Villain",
    "*/*",
    "The Scouring Stormsoul's power and toughness are each equal to the number of lands you control.",
    "The Scouring Stormsoul can't be blocked by creatures with power 2 or less.",
    "{3}{G}{G}: Return this card and target land card from your graveyard to the battlefield tapped."
  ]

def theTerminusOfReturn : CardDef :=
  fromOracle [
    "The Terminus of Return",
    "{1}{B}",
    "Legendary Artifact — Terminus Stone",
    "Indestructible",
    "{T}: Add {B}.",
    "{6}{B}, {T}, Exile a creature you control: Harness The Terminus of Return. (Once harnessed, its origin ability is active.)",
    "Origin — At the beginning of your upkeep, return target creature card from your graveyard to the battlefield."
  ]

def theWatcherOnTheRoad : CardDef :=
  fromOracle [
    "The Watcher on the Road",
    "{3}{U}",
    "Legendary Creature — Human Villain",
    "3/3",
    "When The Watcher on the Road enters, create a 3/3 blue Illusion Villain creature token for each nontoken Villain you control. Exile those tokens when The Watcher on the Road leaves the battlefield."
  ]

def throughTheOmenpath : CardDef :=
  fromOracle [
    "Through the Omenpath",
    "{6}{G}{G}",
    "Enchantment",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "At the beginning of combat on your turn, look at the top five cards of your library. You may put a creature card from among them onto the battlefield. Put the rest on the bottom of your library in a random order."
  ]

def treatTrolley : CardDef :=
  fromOracle [
    "Treat Trolley",
    "{3}",
    "Artifact",
    "When this artifact enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "{T}: Add one mana of any color."
  ]

def uharisTheStormspinner : CardDef :=
  fromOracle [
    "Uharis, the Stormspinner",
    "{U}{R}",
    "Legendary Creature — Spider Human Hero",
    "2/3",
    "You can't cast Uharis, the Stormspinner during your first, second, or third turns of the game.",
    "Double strike, vigilance",
    "At the beginning of your end step, if you've played a land or cast a spell this turn from anywhere other than your hand, Uharis deals damage equal to his power to any target."
  ]

def vazinTwoFacedTrickster : CardDef :=
  fromOracle [
    "Vazin, Two-Faced Trickster",
    "{3}{U}",
    "Legendary Creature — Human Shapeshifter Villain",
    "2/3",
    "You may have Vazin enter as a copy of a creature you control, except his name is Vazin, Two-Faced Trickster.",
    "Mayhem {2}{U} (You may cast this card from your graveyard for {2}{U} if you discarded it this turn. Timing rules still apply.)"
  ]

def verilaxTheHavenskin : CardDef :=
  fromOracle [
    "Verilax the Havenskin",
    "{W}{W}{W}{W}{W}",
    "Legendary Creature — Symbiote Hero",
    "5/5",
    "When Verilax enters, if he was cast, return target creature card from your graveyard to the battlefield.",
    "If damage would be dealt to Verilax, prevent that damage and put that many +1/+1 counters on him."
  ]

def vexedBots : CardDef :=
  fromOracle [
    "Vexed Bots",
    "{1}{U}",
    "Artifact Creature — Robot Villain",
    "1/1",
    "Flying",
    "Whenever another Villain you control enters, put a +1/+1 counter on this creature. This ability triggers only once each turn."
  ]

def viggoEndOfIgsCrossing : CardDef :=
  fromOracle [
    "Viggo, End of Ig's Crossing",
    "{3}{B}{R}{G}",
    "Legendary Creature — Symbiote Hero Villain",
    "5/5",
    "Menace, trample, haste",
    "Whenever Viggo attacks, you may sacrifice another creature. If you do, draw X cards, then you may put a permanent card with mana value X or less from your hand onto the battlefield, where X is the sacrificed creature's mana value."
  ]

def viggoEnforcerOfIgsCrossing : CardDef :=
  fromOracle [
    "Viggo, Enforcer of Ig's Crossing",
    "{2}{B}",
    "Legendary Creature — Human Hero Villain",
    "3/3",
    "When Viggo enters, return target creature card with mana value 1 or less from your graveyard to the battlefield.",
    "{3}{B}{R}{G}: Transform Viggo. Activate only as a sorcery.",
    "//",
    "Viggo, End of Ig's Crossing",
    "{3}{B}{R}{G}",
    "Legendary Creature — Symbiote Hero Villain",
    "5/5",
    "Menace, trample, haste",
    "Whenever Viggo attacks, you may sacrifice another creature. If you do, draw X cards, then you may put a permanent card with mana value X or less from your hand onto the battlefield, where X is the sacrificed creature's mana value."
  ]

def vinewovenChariot : CardDef :=
  fromOracle [
    "Vinewoven Chariot",
    "{2}",
    "Artifact — Vehicle",
    "3/1",
    "When this Vehicle enters, you may pay {G}. If you do, search your library for a basic land card, reveal it, put it into your hand, then shuffle.",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def wardensOfSilverwebSummit : CardDef :=
  fromOracle [
    "Wardens of Silverweb Summit",
    "{2}{R}",
    "Legendary Creature — Spider Human Hero",
    "2/3",
    "Reach",
    "Whenever Wardens of Silverweb Summit becomes tapped, you may discard a card. If you do, draw a card."
  ]

def wekhduMidnightHunter : CardDef :=
  fromOracle [
    "Wekhdu, Midnight Hunter",
    "{2}{B}",
    "Legendary Creature — Insect Villain",
    "2/2",
    "Flash",
    "Flying",
    "Mayhem {B} (You may cast this card from your graveyard for {B} if you discarded it this turn. Timing rules still apply.)"
  ]

def witharCocoonKeeper : CardDef :=
  fromOracle [
    "Withar, Cocoon Keeper",
    "{5}{W}{B}",
    "Legendary Creature — Human Villain",
    "5/5",
    "Vigilance, lifelink",
    "When Withar enters, you may exchange life totals with target opponent. If you lost life this way, draw that many cards."
  ]

def wonderweaveAerialist : CardDef :=
  fromOracle [
    "Wonderweave Aerialist",
    "{W/U}{W/U}",
    "Creature — Spider Human Hero",
    "2/2",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "This creature has flying as long as it's modified. (Equipment, Auras you control, and counters are modifications.)"
  ]

def wrenchSpeedwaySaboteur : CardDef :=
  fromOracle [
    "Wrench, Speedway Saboteur",
    "{3}{B}{B}",
    "Legendary Creature — Human Rogue Villain",
    "2/3",
    "When Wrench enters, look at the top nine cards of target opponent's library, exile two of them face down, then put the rest on the bottom of their library in a random order. You may play the exiled cards for as long as they remain exiled. Mana of any type can be spent to cast spells this way."
  ]

def xecauPredationsShadow : CardDef :=
  fromOracle [
    "Xecau, Predation's Shadow",
    "{3}{R}{R}{G}{G}",
    "Legendary Creature — Human Villain",
    "6/7",
    "Vigilance, trample, haste",
    "Whenever Xecau attacks, if you've cast a spell with mana value 4 or greater this turn, draw a card."
  ]

def yeraAndOskiWeaverAndGuide : CardDef :=
  fromOracle [
    "Yera and Oski, Weaver and Guide",
    "{2}{W}",
    "Legendary Creature — Spider Human Hero",
    "3/3",
    "Enweb {W} (You may cast this spell for {W} if you also return a tapped creature you control to its owner's hand.)",
    "As Yera and Oski enters, look at an opponent's hand, then choose a card type other than creature.",
    "Spells of the chosen type cost {1} more to cast."
  ]

def zanTunnelwebExplorer : CardDef :=
  fromOracle [
    "Zan, Tunnelweb Explorer",
    "{4}{G}",
    "Legendary Creature — Spider Human Hero",
    "4/3",
    "Enweb {2}{G} (You may cast this spell for {2}{G} if you also return a tapped creature you control to its owner's hand.)",
    "When Zan enters, search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def zoraSpiderFancier : CardDef :=
  fromOracle [
    "Zora, Spider Fancier",
    "{W}",
    "Legendary Creature — Human Citizen",
    "0/2",
    "Whenever another creature you control enters, you gain 1 life. If it's a Spider, put a +1/+1 counter on it."
  ]

/-- Every unique Gatherer card face in *Through the Omenpaths* (OM1). -/
@[irreducible, noinline] def throughTheOmenpathsCards : Array CardDef := #[
  aMostHelpfulWeaver, aTrailOfTeacups, ademiOfTheSilkchutes, aggressiveSymbiosis, alenniBroodRecruiter,
  alessosAndPrasAcrobats, ancestralCarvings, anglersShield, arachnomania, aralaHedronScaler,
  archanglersSkyrod, argyrTidalSpinner, baneMarkedLeonin, basilCabarettiLoudmouth, bayoIrritableInstructor,
  belionTheParched, borysTheSpiderRider, brakoHeartlessHunter, cactarantulaSaddle, caldaiaBrawlers,
  camAndFarrikHavocDuo, carloSuaveSchemer, carriageOfDreams, cheeringCrowd, chizakApexArachnosaur,
  chosenByValgavoth, cirinaBargainspinner, cityPigeon, clandestineWork, commonCrook,
  confessorsBindings, costumeCloset, crashRecklessEndrider, crenOfTheSpiderBrood, crenUndercityDreamer,
  crimeSceneInstructor, cruelCaracals, damningCaress, darvalWhoseWebProtects, dataScrubber,
  deathflameBurst, demeraSoulOfASpider, desecrexGiftOfServitude, detectIntrusion, diligentWebkeepers,
  dreadfangLoathedByFans, drixInterception, drunethReviverOfTheHive, duskmournsClaim, eccentricArachnologist,
  eerieGravestone, egrixTheBileBulwark, error9ViralNode, exclusiveNightclub, eztliOfTheThousandMoons,
  fateweaver, favoredFighter, fearsomeRidgeline, fireBrainedScheme, fizikEtheriumMechanic,
  fleemGobensCreation, freestriderAces, fullThrottleFanatic, gallantCitizen, galvanizedWorkforce,
  generousBettyWray, giantcraftHelm, gloriaTheGreatArmorer, gobenGeneSpliceSavant, goroRelScourgeToSpiders,
  growExtraArms, hexOfUndeath, hideInMundanity, impostorSyndrome, janaiAndHoppyRoofskippers,
  kavaeroMindBitten, kazuoRuthlessRival, kephonRageIncubator, kingOfTheColdbloodCurse, kivniOrbWeaver,
  knifeTrick, krazaTheSwarmAsOne, krobleEnvoyOfTheBog, kumonosuTheWatchful, lavabornGoblins,
  lavabrinkRepelsTheMagmaloth, lazloEnthusiasticAccuser, leylineWeaver, livelyLeap, lostInLittjara,
  luisPompousPillager, lurkingLizards, makdeeAndItlaSkysnarers, margotOnTheCase, merataNeuronHacker,
  mercilessEnforcers, miasmicMist, mobLookout, mothwingShroud, multiversalPassage,
  neachPinnaclePariah, niaFabledSkyclimber, niaSkysailStoryteller, nillVesselOfValgavoth, nuAndSumiCareerCriminals,
  obscuraAlleylurkers, olxMouthToManyEyes, ominousAsylum, opulentValet, orrisLastOfTheWebLords,
  outsmartTheAmateur, ozorChroniclerOfCollapse, perfectedPastry, perilousLunge, phantasmalVision,
  phenomenaRecorder, pinnacleResearchTeam, principledReferee, prisonBreak, qoneusHorizonSplicer,
  quintsInsight, realityFulcrum, remarkableReadings, remorselessCoup, restlessRazorkin,
  rhilexTheAccursed, rhinosRampage, risheiGetawayAccomplice, riznaTheSpiderCrowned, roboticsMastery,
  romanticRendezvous, rouseTheSwarm, ruzicBooedButVictorious, sadisticStringPuller, sarnOfTheSilkenThrone,
  savageMansion, scionsOfTheUrSpider, scorpionsSting, scorvusAmesCrimelord, scoutTheCity,
  scuttlingSpidercoach, secretIdentity, selesnyaArchivist, shock, sinisterHideout,
  skitteringKitten, skvxTheAugmenter, snatchBack, spectacularTactics, spectralRestitching,
  steelwebSurveyor, stitchersWings, strengthOfWill, suburbanSanctuary, suddenStrike,
  supportiveParents, surrisSilkTechVanguard, surrisSpidersilkInnovator, tarantuskUnwiselyAwoken, tearleEntropicHunger,
  templeTrap, terrificTeamUp, tethexGiftOfMalice, theClutterCluster, theHouseGrowsHungry,
  theInfernus, theScouringStormsoul, theTerminusOfReturn, theWatcherOnTheRoad, throughTheOmenpath,
  treatTrolley, uharisTheStormspinner, universityCampus, unstableExperiment, urbanRetreat,
  vazinTwoFacedTrickster, verilaxTheHavenskin, vexedBots, vibrantCityscape, viggoEndOfIgsCrossing,
  viggoEnforcerOfIgsCrossing, villainousWrath, vinewovenChariot, wardensOfSilverwebSummit, wekhduMidnightHunter,
  wisecrack, witharCocoonKeeper, wonderweaveAerialist, wrenchSpeedwaySaboteur, xecauPredationsShadow,
  yeraAndOskiWeaverAndGuide, zanTunnelwebExplorer, zoraSpiderFancier
]

end Mtg.Engine.Catalog
