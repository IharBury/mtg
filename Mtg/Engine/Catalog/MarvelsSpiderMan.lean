import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.PromoCards
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander

/-!
# Marvel's Spider-Man catalog

Oracle characteristics for every unique card face in *Magic: The Gathering | Marvel's Spider-Man* (SPM).
Each new card is defined by its official Gatherer Oracle text, and every rules
line is modeled: no card keeps a line as printed text. Reprints already defined
in earlier catalog modules are reused directly.

Source: Gatherer set `SPM` (https://gatherer.wizards.com/sets/SPM; 300 English
printings deduplicating to 198 unique Oracle card faces). When Scryfall does not
match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def agentVenom : CardDef :=
  fromOracle [
    "Agent Venom",
    "{2}{B}",
    "Legendary Creature — Symbiote Soldier Hero",
    "2/3",
    "Flash",
    "Menace",
    "Whenever another nontoken creature you control dies, you draw a card and lose 1 life."
  ]

def amazingAcrobatics : CardDef :=
  fromOracle [
    "Amazing Acrobatics",
    "{1}{U}{U}",
    "Instant",
    "Choose one or both —",
    "• Counter target spell.",
    "• Tap one or two target creatures."
  ]

def angryRabble : CardDef :=
  fromOracle [
    "Angry Rabble",
    "{1}{R}",
    "Creature — Human Citizen",
    "2/2",
    "Trample",
    "Whenever you cast a spell with mana value 4 or greater, this creature deals 1 damage to each opponent.",
    "{5}{R}: Put two +1/+1 counters on this creature. Activate only as a sorcery."
  ]

def antiVenomHorrifyingHealer : CardDef :=
  fromOracle [
    "Anti-Venom, Horrifying Healer",
    "{W}{W}{W}{W}{W}",
    "Legendary Creature — Symbiote Hero",
    "5/5",
    "When Anti-Venom enters, if he was cast, return target creature card from your graveyard to the battlefield.",
    "If damage would be dealt to Anti-Venom, prevent that damage and put that many +1/+1 counters on him."
  ]

def arachnePsionicWeaver : CardDef :=
  fromOracle [
    "Arachne, Psionic Weaver",
    "{2}{W}",
    "Legendary Creature — Spider Human Hero",
    "3/3",
    "Web-slinging {W} (You may cast this spell for {W} if you also return a tapped creature you control to its owner's hand.)",
    "As Arachne enters, look at an opponent's hand, then choose a card type other than creature.",
    "Spells of the chosen type cost {1} more to cast."
  ]

def aranaHeartOfTheSpider : CardDef :=
  fromOracle [
    "Araña, Heart of the Spider",
    "{1}{R}{W}",
    "Legendary Creature — Spider Human Hero",
    "3/3",
    "Whenever you attack, put a +1/+1 counter on target attacking creature.",
    "Whenever a modified creature you control deals combat damage to a player, exile the top card of your library. You may play that card this turn. (Equipment, Auras you control, and counters are modifications.)"
  ]

def bagelAndSchmear : CardDef :=
  fromOracle [
    "Bagel and Schmear",
    "{1}",
    "Artifact — Food",
    "Share — {W}, {T}, Sacrifice this artifact: Put a +1/+1 counter on up to one target creature. Draw a card. Activate only as a sorcery.",
    "Nosh — {2}, {T}, Sacrifice this artifact: You gain 3 life and draw a card."
  ]

def beetleLegacyCriminal : CardDef :=
  fromOracle [
    "Beetle, Legacy Criminal",
    "{3}{U}",
    "Legendary Creature — Human Rogue Villain",
    "3/3",
    "Flying",
    "{1}{U}, Exile this card from your graveyard: Put a +1/+1 counter on target creature. It gains flying until end of turn. Activate only as a sorcery."
  ]

def biorganicCarapace : CardDef :=
  fromOracle [
    "Biorganic Carapace",
    "{2}{W}{U}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature gets +2/+2 and has \"Whenever this creature deals combat damage to a player, draw a card for each modified creature you control.\" (Equipment, Auras you control, and counters are modifications.)",
    "Equip {2}"
  ]

def blackCatCunningThief : CardDef :=
  fromOracle [
    "Black Cat, Cunning Thief",
    "{3}{B}{B}",
    "Legendary Creature — Human Rogue Villain",
    "2/3",
    "When Black Cat enters, look at the top nine cards of target opponent's library, exile two of them face down, then put the rest on the bottom of their library in a random order. You may play the exiled cards for as long as they remain exiled. Mana of any type can be spent to cast spells this way."
  ]

def carnageCrimsonChaos : CardDef :=
  fromOracle [
    "Carnage, Crimson Chaos",
    "{2}{B}{R}",
    "Legendary Creature — Symbiote Villain",
    "4/3",
    "Trample",
    "When Carnage enters, return target creature card with mana value 3 or less from your graveyard to the battlefield. It gains \"This creature attacks each combat if able\" and \"When this creature deals combat damage to a player, sacrifice it.\"",
    "Mayhem {B}{R}"
  ]

def cheeringCrowd : CardDef :=
  fromOracle [
    "Cheering Crowd",
    "{1}{R/G}",
    "Creature — Human Citizen",
    "2/2",
    "At the beginning of each player's first main phase, that player may put a +1/+1 counter on this creature. If they do, they add {C} for each counter on it."
  ]

def cosmicSpiderMan : CardDef :=
  fromOracle [
    "Cosmic Spider-Man",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Spider Human Hero",
    "5/5",
    "Flying, first strike, trample, lifelink, haste",
    "At the beginning of combat on your turn, other Spiders you control gain flying, first strike, trample, lifelink, and haste until end of turn."
  ]

def dailyBugleBuilding : CardDef :=
  fromOracle [
    "Daily Bugle Building",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color.",
    "Smear Campaign — {1}, {T}: Target legendary creature gains menace until end of turn. Activate only as a sorcery."
  ]

def damageControlCrew : CardDef :=
  fromOracle [
    "Damage Control Crew",
    "{3}{G}",
    "Creature — Human Citizen",
    "3/3",
    "When this creature enters, choose one —",
    "• Repair — Return target card with mana value 4 or greater from your graveyard to your hand.",
    "• Impound — Exile target artifact or enchantment."
  ]

def docOcksTentacles : CardDef :=
  fromOracle [
    "Doc Ock's Tentacles",
    "{1}",
    "Artifact — Equipment",
    "Whenever a creature you control with mana value 5 or greater enters, you may attach this Equipment to it.",
    "Equipped creature gets +4/+4.",
    "Equip {5}"
  ]

def doctorOctopusMasterPlanner : CardDef :=
  fromOracle [
    "Doctor Octopus, Master Planner",
    "{5}{U}{B}",
    "Legendary Creature — Human Scientist Villain",
    "4/8",
    "Other Villains you control get +2/+2.",
    "Your maximum hand size is eight.",
    "At the beginning of your end step, if you have fewer than eight cards in hand, draw cards equal to the difference."
  ]

def eddieBrock : CardDef :=
  fromOracle [
    "Eddie Brock",
    "{2}{B}",
    "Legendary Creature — Human Hero Villain",
    "3/3",
    "When Eddie Brock enters, return target creature card with mana value 1 or less from your graveyard to the battlefield.",
    "{3}{B}{R}{G}: Transform Eddie Brock. Activate only as a sorcery.",
    "//",
    "Venom, Lethal Protector",
    "{3}{B}{R}{G}",
    "Legendary Creature — Symbiote Hero Villain",
    "5/5",
    "Menace, trample, haste",
    "Whenever Venom attacks, you may sacrifice another creature. If you do, draw X cards, then you may put a permanent card with mana value X or less from your hand onto the battlefield, where X is the sacrificed creature's mana value."
  ]

def electrosBolt : CardDef :=
  fromOracle [
    "Electro's Bolt",
    "{2}{R}",
    "Sorcery",
    "Electro's Bolt deals 4 damage to target creature.",
    "Mayhem {1}{R} (You may cast this card from your graveyard for {1}{R} if you discarded it this turn. Timing rules still apply.)"
  ]

def electroAssaultingBattery : CardDef :=
  fromOracle [
    "Electro, Assaulting Battery",
    "{1}{R}{R}",
    "Legendary Creature — Human Villain",
    "2/3",
    "Flying",
    "You don't lose unspent red mana as steps and phases end.",
    "Whenever you cast an instant or sorcery spell, add {R}.",
    "When Electro leaves the battlefield, you may pay {X}. When you do, he deals X damage to target player."
  ]

def ezekielSimsSpiderTotem : CardDef :=
  fromOracle [
    "Ezekiel Sims, Spider-Totem",
    "{4}{G}",
    "Legendary Creature — Spider Human Advisor",
    "3/5",
    "Reach",
    "At the beginning of combat on your turn, target Spider you control gets +2/+2 until end of turn."
  ]

def friendlyNeighborhood : CardDef :=
  fromOracle [
    "Friendly Neighborhood",
    "{3}{W}",
    "Enchantment — Aura",
    "Enchant land",
    "When this Aura enters, create three 1/1 green and white Human Citizen creature tokens.",
    "Enchanted land has \"{1}, {T}: Target creature gets +1/+1 until end of turn for each creature you control. Activate only as a sorcery.\""
  ]

def ghostSpider : CardDef :=
  fromOracle [
    "Ghost-Spider",
    "{2}{U}{R}{W}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "Flying, vigilance, haste",
    "Whenever you play a land from exile or cast a spell from exile, put a +1/+1 counter on Ghost-Spider.",
    "Remove two counters from Ghost-Spider: Exile the top card of your library. You may play that card this turn."
  ]

def greenGoblin : CardDef :=
  fromOracle [
    "Green Goblin",
    "{1}{U}{B}{R}",
    "Legendary Creature — Goblin Human Villain",
    "3/3",
    "Flying, menace",
    "Spells you cast from your graveyard cost {2} less to cast.",
    "Goblin Formula — Each nonland card in your graveyard has mayhem. The mayhem cost is equal to its mana cost. (You may cast a card from your graveyard for its mayhem cost if you discarded it this turn. Timing rules still apply.)"
  ]

def greenGoblinRevenant : CardDef :=
  fromOracle [
    "Green Goblin, Revenant",
    "{3}{B}{R}",
    "Legendary Creature — Goblin Human Villain",
    "3/3",
    "Flying, deathtouch",
    "Whenever Green Goblin attacks, discard a card. Then draw a card for each card you've discarded this turn."
  ]

def growExtraArms : CardDef :=
  fromOracle [
    "Grow Extra Arms",
    "{1}{G}",
    "Instant",
    "This spell costs {1} less to cast if it targets a Spider.",
    "Target creature gets +4/+4 until end of turn."
  ]

def guyInTheChair : CardDef :=
  fromOracle [
    "Guy in the Chair",
    "{2}{G}",
    "Creature — Human Advisor",
    "2/3",
    "{T}: Add one mana of any color.",
    "Web Support — {2}{G}, {T}: Put a +1/+1 counter on target Spider. Activate only as a sorcery."
  ]

def gwenStacy : CardDef :=
  fromOracle [
    "Gwen Stacy",
    "{1}{R}",
    "Legendary Creature — Human Performer Hero",
    "2/1",
    "When Gwen Stacy enters, exile the top card of your library. You may play that card for as long as you control this creature.",
    "{2}{U}{R}{W}: Transform Gwen Stacy. Activate only as a sorcery.",
    "//",
    "Ghost-Spider",
    "{2}{U}{R}{W}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "Flying, vigilance, haste",
    "Whenever you play a land from exile or cast a spell from exile, put a +1/+1 counter on Ghost-Spider.",
    "Remove two counters from Ghost-Spider: Exile the top card of your library. You may play that card this turn."
  ]

def gwenomRemorseless : CardDef :=
  fromOracle [
    "Gwenom, Remorseless",
    "{3}{B}{B}",
    "Legendary Creature — Symbiote Spider Hero",
    "4/4",
    "Deathtouch, lifelink",
    "Whenever Gwenom attacks, until end of turn, you may look at the top card of your library any time and you may play cards from the top of your library. If you cast a spell this way, pay life equal to its mana value rather than pay its mana cost."
  ]

def hideOnTheCeiling : CardDef :=
  fromOracle [
    "Hide on the Ceiling",
    "{X}{U}",
    "Instant",
    "Exile X target artifacts and/or creatures. Return the exiled cards to the battlefield under their owners' control at the beginning of the next end step."
  ]

def hotDogCart : CardDef :=
  fromOracle [
    "Hot Dog Cart",
    "{3}",
    "Artifact",
    "When this artifact enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "{T}: Add one mana of any color."
  ]

def hydroManFluidFelon : CardDef :=
  fromOracle [
    "Hydro-Man, Fluid Felon",
    "{U}{U}",
    "Legendary Creature — Elemental Villain",
    "2/2",
    "Whenever you cast a blue spell, if Hydro-Man is a creature, he gets +1/+1 until end of turn.",
    "At the beginning of your end step, untap Hydro-Man. Until your next turn, he becomes a land and gains \"{T}: Add {U}.\" (He's not a creature during that time.)"
  ]

def impostorSyndrome : CardDef :=
  fromOracle [
    "Impostor Syndrome",
    "{4}{U}{U}",
    "Enchantment",
    "Whenever a nontoken creature you control deals combat damage to a player, create a token that's a copy of it, except it isn't legendary."
  ]

def interdimensionalWebWatch : CardDef :=
  fromOracle [
    "Interdimensional Web Watch",
    "{4}",
    "Artifact",
    "When this artifact enters, exile the top two cards of your library. Until the end of your next turn, you may play those cards.",
    "{T}: Add two mana in any combination of colors. Spend this mana only to cast spells from exile."
  ]

def ironSpiderStarkUpgrade : CardDef :=
  fromOracle [
    "Iron Spider, Stark Upgrade",
    "{3}",
    "Legendary Artifact Creature — Spider Hero",
    "2/3",
    "Vigilance",
    "{T}: Put a +1/+1 counter on each artifact creature and/or Vehicle you control.",
    "{2}, Remove two +1/+1 counters from among artifacts you control: Draw a card."
  ]

def jackalGeniusGeneticist : CardDef :=
  fromOracle [
    "Jackal, Genius Geneticist",
    "{G}{U}",
    "Legendary Creature — Human Scientist Villain",
    "1/1",
    "Trample",
    "Whenever you cast a creature spell with mana value equal to Jackal's power, copy that spell, except the copy isn't legendary. Then put a +1/+1 counter on Jackal. (The copy becomes a token.)"
  ]

def kapow : CardDef :=
  fromOracle [
    "Kapow!",
    "{2}{G}",
    "Sorcery",
    "Put a +1/+1 counter on target creature you control. It fights target creature an opponent controls. (Each deals damage equal to its power to the other.)"
  ]

def kravenTheHunter : CardDef :=
  fromOracle [
    "Kraven the Hunter",
    "{1}{B}{G}",
    "Legendary Creature — Human Warrior Villain",
    "4/3",
    "Trample",
    "Whenever a creature an opponent controls with the greatest power among creatures that player controls dies, draw a card and put a +1/+1 counter on Kraven the Hunter."
  ]

def kravensCats : CardDef :=
  fromOracle [
    "Kraven's Cats",
    "{1}{G}",
    "Creature — Cat Villain",
    "2/2",
    "{2}{G}: This creature gets +2/+2 until end of turn. Activate only once each turn."
  ]

def kravensLastHunt : CardDef :=
  fromOracle [
    "Kraven's Last Hunt",
    "{3}{G}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Mill five cards. When you do, this Saga deals damage equal to the greatest power among creature cards in your graveyard to target creature.",
    "II — Target creature you control gets +2/+2 until end of turn.",
    "III — Return target creature card from your graveyard to your hand."
  ]

def kravenProudPredator : CardDef :=
  fromOracle [
    "Kraven, Proud Predator",
    "{1}{R}{G}",
    "Legendary Creature — Human Warrior Villain",
    "*/4",
    "Vigilance",
    "Top of the Food Chain — Kraven's power is equal to the greatest mana value among permanents you control."
  ]

def ladyOctopusInspiredInventor : CardDef :=
  fromOracle [
    "Lady Octopus, Inspired Inventor",
    "{U}",
    "Legendary Creature — Human Scientist Villain",
    "0/2",
    "Whenever you draw your first or second card each turn, put an ingenuity counter on Lady Octopus.",
    "{T}: You may cast an artifact spell from your hand with mana value less than or equal to the number of ingenuity counters on Lady Octopus without paying its mana cost."
  ]

def livingBrainMechanicalMarvel : CardDef :=
  fromOracle [
    "Living Brain, Mechanical Marvel",
    "{4}",
    "Legendary Artifact Creature — Robot Villain",
    "3/3",
    "At the beginning of combat on your turn, target non-Equipment artifact you control becomes an artifact creature with base power and toughness 3/3 until end of turn. Untap it."
  ]

def lizardConnorssCurse : CardDef :=
  fromOracle [
    "Lizard, Connors's Curse",
    "{2}{G}{G}",
    "Legendary Creature — Lizard Villain",
    "5/5",
    "Trample",
    "Lizard Formula — When Lizard, Connors's Curse enters, up to one other target creature loses all abilities and becomes a green Lizard creature with base power and toughness 4/4."
  ]

def madameWebClairvoyant : CardDef :=
  fromOracle [
    "Madame Web, Clairvoyant",
    "{4}{U}{U}",
    "Legendary Creature — Mutant Advisor",
    "4/4",
    "You may look at the top card of your library any time.",
    "You may cast Spider spells and noncreature spells from the top of your library.",
    "Whenever you attack, you may mill a card. (You may put the top card of your library into your graveyard.)"
  ]

def maryJaneWatson : CardDef :=
  fromOracle [
    "Mary Jane Watson",
    "{1}{G/W}",
    "Legendary Creature — Human Performer",
    "2/2",
    "Whenever a Spider you control enters, draw a card. This ability triggers only once each turn."
  ]

def maximumCarnage : CardDef :=
  fromOracle [
    "Maximum Carnage",
    "{4}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Until your next turn, each creature attacks each combat if able and attacks a player other than you if able.",
    "II — Add {R}{R}{R}.",
    "III — This Saga deals 5 damage to each opponent."
  ]

def mechanicalMobster : CardDef :=
  fromOracle [
    "Mechanical Mobster",
    "{3}",
    "Artifact Creature — Human Robot Villain",
    "2/1",
    "When this creature enters, exile up to one target card from a graveyard. Target creature you control connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on that creature.)"
  ]

def mercilessEnforcers : CardDef :=
  fromOracle [
    "Merciless Enforcers",
    "{1}{B}",
    "Creature — Human Mercenary Villain",
    "2/1",
    "Lifelink",
    "{3}{B}: This creature deals 1 damage to each opponent."
  ]

def milesMorales : CardDef :=
  fromOracle [
    "Miles Morales",
    "{1}{G}",
    "Legendary Creature — Human Citizen Hero",
    "1/2",
    "When Miles Morales enters, put a +1/+1 counter on each of up to two target creatures.",
    "{3}{R}{G}{W}: Transform Miles Morales. Activate only as a sorcery.",
    "//",
    "Ultimate Spider-Man",
    "{3}{R}{G}{W}",
    "Legendary Creature — Spider Human Hero",
    "4/3",
    "First strike, haste",
    "Camouflage — {2}: Put a +1/+1 counter on Ultimate Spider-Man. He gains hexproof and becomes colorless until end of turn.",
    "Whenever you attack, double the number of each kind of counter on each Spider and legendary creature you control."
  ]

def misterNegative : CardDef :=
  fromOracle [
    "Mister Negative",
    "{5}{W}{B}",
    "Legendary Creature — Human Villain",
    "5/5",
    "Vigilance, lifelink",
    "Darkforce Inversion — When Mister Negative enters, you may exchange life totals with target opponent. If you lost life this way, draw that many cards."
  ]

def moltenManInfernoIncarnate : CardDef :=
  fromOracle [
    "Molten Man, Inferno Incarnate",
    "{2}{R}",
    "Legendary Creature — Elemental Villain",
    "0/0",
    "When Molten Man enters, search your library for a basic Mountain card, put it onto the battlefield tapped, then shuffle.",
    "Molten Man gets +1/+1 for each Mountain you control.",
    "When Molten Man leaves the battlefield, sacrifice a land."
  ]

def morbiusTheLivingVampire : CardDef :=
  fromOracle [
    "Morbius the Living Vampire",
    "{2}{U}{B}",
    "Legendary Creature — Vampire Scientist Villain",
    "3/1",
    "Flying, vigilance, lifelink",
    "{U}{B}, Exile this card from your graveyard: Look at the top three cards of your library. Put one of them into your hand and the rest on the bottom of your library in any order."
  ]

def morlunDevourerOfSpiders : CardDef :=
  fromOracle [
    "Morlun, Devourer of Spiders",
    "{X}{B}{B}",
    "Legendary Creature — Vampire Villain",
    "2/1",
    "Lifelink",
    "Morlun enters with X +1/+1 counters on him.",
    "When Morlun enters, he deals X damage to target opponent."
  ]

def multiversalPassage : CardDef :=
  fromOracle [
    "Multiversal Passage",
    "Land",
    "As this land enters, choose a basic land type. Then you may pay 2 life. If you don't, it enters tapped.",
    "This land is the chosen type."
  ]

def mysteriosPhantasm : CardDef :=
  fromOracle [
    "Mysterio's Phantasm",
    "{1}{U}",
    "Creature — Illusion Villain",
    "1/3",
    "Flying, vigilance",
    "Whenever this creature attacks, mill a card. (Put the top card of your library into your graveyard.)"
  ]

def mysterioMasterOfIllusion : CardDef :=
  fromOracle [
    "Mysterio, Master of Illusion",
    "{3}{U}",
    "Legendary Creature — Human Villain",
    "3/3",
    "When Mysterio enters, create a 3/3 blue Illusion Villain creature token for each nontoken Villain you control. Exile those tokens when Mysterio leaves the battlefield."
  ]

def newsHelicopter : CardDef :=
  fromOracle [
    "News Helicopter",
    "{3}",
    "Artifact Creature — Construct",
    "1/1",
    "Flying",
    "When this creature enters, create a 1/1 green and white Human Citizen creature token."
  ]

def normanOsborn : CardDef :=
  fromOracle [
    "Norman Osborn",
    "{1}{U}",
    "Legendary Creature — Human Scientist Villain",
    "1/1",
    "Norman Osborn can't be blocked.",
    "Whenever Norman Osborn deals combat damage to a player, he connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on this creature.)",
    "{1}{U}{B}{R}: Transform Norman Osborn. Activate only as a sorcery.",
    "//",
    "Green Goblin",
    "{1}{U}{B}{R}",
    "Legendary Creature — Goblin Human Villain",
    "3/3",
    "Flying, menace",
    "Spells you cast from your graveyard cost {2} less to cast.",
    "Goblin Formula — Each nonland card in your graveyard has mayhem. The mayhem cost is equal to its mana cost. (You may cast a card from your graveyard for its mayhem cost if you discarded it this turn. Timing rules still apply.)"
  ]

def ominousAsylum : CardDef :=
  fromOracle [
    "Ominous Asylum",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B} or {R}.",
    "{4}, {T}: Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def originOfSpiderMan : CardDef :=
  fromOracle [
    "Origin of Spider-Man",
    "{1}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Create a 2/1 green Spider creature token with reach.",
    "II — Put a +1/+1 counter on target creature you control. It becomes a legendary Spider Hero in addition to its other types.",
    "III — Target creature you control gains double strike until end of turn."
  ]

def oscorpIndustries : CardDef :=
  fromOracle [
    "Oscorp Industries",
    "Land",
    "This land enters tapped.",
    "When this land enters from a graveyard, you lose 2 life.",
    "{T}: Add {U}, {B}, or {R}.",
    "Mayhem (You may play this card from your graveyard if you discarded it this turn. Timing rules still apply.)"
  ]

def oscorpResearchTeam : CardDef :=
  fromOracle [
    "Oscorp Research Team",
    "{3}{U}",
    "Creature — Human Scientist",
    "1/5",
    "{6}{U}: Draw two cards."
  ]

def parkerLuck : CardDef :=
  fromOracle [
    "Parker Luck",
    "{2}{B}",
    "Enchantment",
    "At the beginning of your end step, two target players each reveal the top card of their library. They each lose life equal to the mana value of the card revealed by the other player. Then they each put the card they revealed into their hand."
  ]

def passengerFerry : CardDef :=
  fromOracle [
    "Passenger Ferry",
    "{3}",
    "Artifact — Vehicle",
    "4/3",
    "Whenever this Vehicle attacks, you may pay {U}. When you do, another target attacking creature can't be blocked this turn.",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def peterParkersCamera : CardDef :=
  fromOracle [
    "Peter Parker's Camera",
    "{1}",
    "Artifact",
    "This artifact enters with three film counters on it.",
    "{2}, {T}, Remove a film counter from this artifact: Copy target activated or triggered ability you control. You may choose new targets for the copy."
  ]

def picturesOfSpiderMan : CardDef :=
  fromOracle [
    "Pictures of Spider-Man",
    "{2}{G}",
    "Artifact",
    "When this artifact enters, look at the top five cards of your library. You may reveal up to two creature cards from among them and put them into your hand. Put the rest on the bottom of your library in a random order.",
    "{1}, {T}, Sacrifice this artifact: Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def prisonBreak : CardDef :=
  fromOracle [
    "Prison Break",
    "{4}{B}",
    "Sorcery",
    "Return target creature card from your graveyard to the battlefield with an additional +1/+1 counter on it.",
    "Mayhem {3}{B} (You may cast this card from your graveyard for {3}{B} if you discarded it this turn. Timing rules still apply.)"
  ]

def professionalWrestler : CardDef :=
  fromOracle [
    "Professional Wrestler",
    "{3}{G}",
    "Creature — Human Warrior Performer",
    "4/4",
    "When this creature enters, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "This creature can't be blocked by more than one creature."
  ]

def radioactiveSpider : CardDef :=
  fromOracle [
    "Radioactive Spider",
    "{G}",
    "Creature — Spider",
    "1/1",
    "Reach, deathtouch",
    "Fateful Bite — {2}, Sacrifice this creature: Search your library for a Spider Hero card, reveal it, put it into your hand, then shuffle. Activate only as a sorcery."
  ]

def ragingGoblinoids : CardDef :=
  fromOracle [
    "Raging Goblinoids",
    "{4}{R}",
    "Creature — Goblin Berserker Villain",
    "5/4",
    "Haste",
    "Mayhem {2}{R} (You may cast this card from your graveyard for {2}{R} if you discarded it this turn. Timing rules still apply.)"
  ]

def rentIsDue : CardDef :=
  fromOracle [
    "Rent Is Due",
    "{W}",
    "Enchantment",
    "At the beginning of your end step, you may tap two untapped creatures and/or Treasures you control. If you do, draw a card. Otherwise, sacrifice this enchantment."
  ]

def rhinoBarrelingBrute : CardDef :=
  fromOracle [
    "Rhino, Barreling Brute",
    "{3}{R}{R}{G}{G}",
    "Legendary Creature — Human Villain",
    "6/7",
    "Vigilance, trample, haste",
    "Whenever Rhino attacks, if you've cast a spell with mana value 4 or greater this turn, draw a card."
  ]

def riskyResearch : CardDef :=
  fromOracle [
    "Risky Research",
    "{2}{B}",
    "Sorcery",
    "Surveil 2, then draw two cards. You lose 2 life. (To surveil 2, look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def spDrPilotedByPeni : CardDef :=
  fromOracle [
    "SP//dr, Piloted by Peni",
    "{3}{W}{U}",
    "Legendary Artifact Creature — Spider Hero",
    "4/4",
    "Vigilance",
    "When SP//dr enters, put a +1/+1 counter on target creature.",
    "Whenever a modified creature you control deals combat damage to a player, draw a card. (Equipment, Auras you control, and counters are modifications.)"
  ]

def sandmansQuicksand : CardDef :=
  fromOracle [
    "Sandman's Quicksand",
    "{1}{B}{B}",
    "Sorcery",
    "Mayhem {3}{B} (You may cast this card from your graveyard for {3}{B} if you discarded it this turn. Timing rules still apply.)",
    "All creatures get -2/-2 until end of turn. If this spell's mayhem cost was paid, creatures your opponents control get -2/-2 until end of turn instead."
  ]

def sandmanShiftingScoundrel : CardDef :=
  fromOracle [
    "Sandman, Shifting Scoundrel",
    "{1}{G}{G}",
    "Legendary Creature — Sand Elemental Villain",
    "*/*",
    "Sandman's power and toughness are each equal to the number of lands you control.",
    "Sandman can't be blocked by creatures with power 2 or less.",
    "{3}{G}{G}: Return this card and target land card from your graveyard to the battlefield tapped."
  ]

def savageMansion : CardDef :=
  fromOracle [
    "Savage Mansion",
    "Land",
    "This land enters tapped.",
    "{T}: Add {R} or {G}.",
    "{4}, {T}: Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def scarletSpiderBenReilly : CardDef :=
  fromOracle [
    "Scarlet Spider, Ben Reilly",
    "{1}{R}{G}",
    "Legendary Creature — Spider Human Hero",
    "4/3",
    "Web-slinging {R}{G} (You may cast this spell for {R}{G} if you also return a tapped creature you control to its owner's hand.)",
    "Trample",
    "Sensational Save — If Scarlet Spider was cast using web-slinging, he enters with X +1/+1 counters on him, where X is the mana value of the returned creature."
  ]

def scarletSpiderKaine : CardDef :=
  fromOracle [
    "Scarlet Spider, Kaine",
    "{B}{R}",
    "Legendary Creature — Spider Human Hero",
    "2/1",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When Scarlet Spider enters, you may discard a card. If you do, put a +1/+1 counter on him.",
    "Mayhem {B/R} (You may cast this card from your graveyard for {B/R} if you discarded it this turn. Timing rules still apply.)"
  ]

def schoolDaze : CardDef :=
  fromOracle [
    "School Daze",
    "{3}{U}{U}",
    "Instant",
    "Choose one —",
    "• Do Homework — Draw three cards.",
    "• Fight Crime — Counter target spell. Draw a card."
  ]

def scorpionsSting : CardDef :=
  fromOracle [
    "Scorpion's Sting",
    "{1}{B}",
    "Instant",
    "Target creature gets -3/-3 until end of turn."
  ]

def scorpionSeethingStriker : CardDef :=
  fromOracle [
    "Scorpion, Seething Striker",
    "{3}{B}",
    "Legendary Creature — Scorpion Human Villain",
    "3/3",
    "Deathtouch",
    "At the beginning of your end step, if a creature died this turn, target creature you control connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on that creature.)"
  ]

def secretIdentity : CardDef :=
  fromOracle [
    "Secret Identity",
    "{U}",
    "Instant",
    "Choose one —",
    "• Conceal — Until end of turn, target creature you control becomes a Citizen with base power and toughness 1/1 and gains hexproof.",
    "• Reveal — Until end of turn, target creature you control becomes a Hero with base power and toughness 3/4 and gains flying and vigilance."
  ]

def shadowOfTheGoblin : CardDef :=
  fromOracle [
    "Shadow of the Goblin",
    "{1}{R}",
    "Enchantment",
    "Unreliable Visions — At the beginning of your first main phase, discard a card. If you do, draw a card.",
    "Undying Vengeance — Whenever you play a land or cast a spell from anywhere other than your hand, this enchantment deals 1 damage to each opponent."
  ]

def shockerUnshakable : CardDef :=
  fromOracle [
    "Shocker, Unshakable",
    "{4}{R}{R}",
    "Legendary Creature — Human Rogue Villain",
    "5/5",
    "During your turn, Shocker has first strike.",
    "Vibro-Shock Gauntlets — When Shocker enters, he deals 2 damage to target creature and 2 damage to that creature's controller."
  ]

def shriekTreblemaker : CardDef :=
  fromOracle [
    "Shriek, Treblemaker",
    "{2}{B/R}",
    "Legendary Creature — Mutant Villain",
    "2/3",
    "At the beginning of your first main phase, you may discard a card. When you do, target creature can't block this turn.",
    "Sonic Blast — Whenever a creature an opponent controls dies, Shriek deals 1 damage to that player."
  ]

def silkWebWeaver : CardDef :=
  fromOracle [
    "Silk, Web Weaver",
    "{2}{G}{W}",
    "Legendary Creature — Spider Human Hero",
    "3/5",
    "Web-slinging {1}{G}{W} (You may cast this spell for {1}{G}{W} if you also return a tapped creature you control to its owner's hand.)",
    "Whenever you cast a creature spell, create a 1/1 green and white Human Citizen creature token.",
    "{3}{G}{W}: Creatures you control get +2/+2 and gain vigilance until end of turn."
  ]

def silverSableMercenaryLeader : CardDef :=
  fromOracle [
    "Silver Sable, Mercenary Leader",
    "{2}{W}",
    "Legendary Creature — Human Mercenary Hero",
    "2/3",
    "When Silver Sable enters, put a +1/+1 counter on another target creature.",
    "Whenever Silver Sable attacks, target modified creature you control gains lifelink until end of turn. (Equipment, Auras you control, and counters are modifications.)"
  ]

def sinisterHideout : CardDef :=
  fromOracle [
    "Sinister Hideout",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U} or {B}.",
    "{4}, {T}: Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def skywardSpider : CardDef :=
  fromOracle [
    "Skyward Spider",
    "{W/U}{W/U}",
    "Creature — Spider Human Hero",
    "2/2",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "This creature has flying as long as it's modified. (Equipment, Auras you control, and counters are modifications.)"
  ]

def spectacularSpiderMan : CardDef :=
  fromOracle [
    "Spectacular Spider-Man",
    "{1}{W}",
    "Legendary Creature — Spider Human Hero",
    "3/2",
    "Flash",
    "{1}: Spectacular Spider-Man gains flying until end of turn.",
    "{1}, Sacrifice Spectacular Spider-Man: Creatures you control gain hexproof and indestructible until end of turn."
  ]

def spiderManifestation : CardDef :=
  fromOracle [
    "Spider Manifestation",
    "{1}{R/G}",
    "Creature — Spider Avatar",
    "2/2",
    "Reach",
    "{T}: Add {R} or {G}.",
    "Whenever you cast a spell with mana value 4 or greater, untap this creature."
  ]

def spiderBot : CardDef :=
  fromOracle [
    "Spider-Bot",
    "{2}",
    "Artifact Creature — Spider Robot Scout",
    "2/1",
    "Reach",
    "When this creature enters, you may search your library for a basic land card, reveal it, then shuffle and put that card on top."
  ]

def spiderByteWebWarden : CardDef :=
  fromOracle [
    "Spider-Byte, Web Warden",
    "{2}{U}",
    "Legendary Creature — Spider Avatar Hero",
    "2/2",
    "When Spider-Byte enters, return up to one target nonland permanent to its owner's hand."
  ]

def spiderGirlLegacyHero : CardDef :=
  fromOracle [
    "Spider-Girl, Legacy Hero",
    "{G}{W}",
    "Legendary Creature — Spider Human Hero",
    "2/2",
    "During your turn, Spider-Girl has flying.",
    "When Spider-Girl leaves the battlefield, create a 1/1 green and white Human Citizen creature token."
  ]

def spiderHamPeterPorker : CardDef :=
  fromOracle [
    "Spider-Ham, Peter Porker",
    "{1}{G}",
    "Legendary Creature — Spider Boar Hero",
    "2/2",
    "When Spider-Ham enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Animal May-Ham — Other Spiders, Boars, Bats, Bears, Birds, Cats, Dogs, Frogs, Jackals, Lizards, Mice, Otters, Rabbits, Raccoons, Rats, Squirrels, Turtles, and Wolves you control get +1/+1."
  ]

def spiderIslanders : CardDef :=
  fromOracle [
    "Spider-Islanders",
    "{3}{R}",
    "Creature — Spider Horror Citizen",
    "4/3",
    "Mayhem {1}{R} (You may cast this card from your graveyard for {1}{R} if you discarded it this turn. Timing rules still apply.)"
  ]

def spiderMan2099 : CardDef :=
  fromOracle [
    "Spider-Man 2099",
    "{U}{R}",
    "Legendary Creature — Spider Human Hero",
    "2/3",
    "From the Future — You can't cast Spider-Man 2099 during your first, second, or third turns of the game.",
    "Double strike, vigilance",
    "At the beginning of your end step, if you've played a land or cast a spell this turn from anywhere other than your hand, Spider-Man 2099 deals damage equal to his power to any target."
  ]

def spiderManIndia : CardDef :=
  fromOracle [
    "Spider-Man India",
    "{3}{G}{W}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "Web-slinging {1}{G}{W} (You may cast this spell for {1}{G}{W} if you also return a tapped creature you control to its owner's hand.)",
    "Pavitr's Sevā — Whenever you cast a creature spell, put a +1/+1 counter on target creature you control. It gains flying until end of turn."
  ]

def spiderManNoMore : CardDef :=
  fromOracle [
    "Spider-Man No More",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature is a Citizen with base power and toughness 1/1. It has defender and loses all other abilities. (It also loses all other creature types.)"
  ]

def spiderManNoir : CardDef :=
  fromOracle [
    "Spider-Man Noir",
    "{4}{B}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "Menace",
    "Whenever a creature you control attacks alone, put a +1/+1 counter on it. Then surveil X, where X is the number of counters on it. (Look at the top X cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def spiderManBrooklynVisionary : CardDef :=
  fromOracle [
    "Spider-Man, Brooklyn Visionary",
    "{4}{G}",
    "Legendary Creature — Spider Human Hero",
    "4/3",
    "Web-slinging {2}{G} (You may cast this spell for {2}{G} if you also return a tapped creature you control to its owner's hand.)",
    "When Spider-Man enters, search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def spiderPunk : CardDef :=
  fromOracle [
    "Spider-Punk",
    "{1}{R}",
    "Legendary Creature — Spider Human Hero",
    "2/1",
    "Riot (This creature enters with your choice of a +1/+1 counter or haste.)",
    "Other Spiders you control have riot.",
    "Spells and abilities can't be countered.",
    "Damage can't be prevented."
  ]

def spiderSense : CardDef :=
  fromOracle [
    "Spider-Sense",
    "{1}{U}",
    "Instant",
    "Web-slinging {U} (You may cast this spell for {U} if you also return a tapped creature you control to its owner's hand.)",
    "Counter target instant spell, sorcery spell, or triggered ability."
  ]

def spiderSlayerHatredHoned : CardDef :=
  fromOracle [
    "Spider-Slayer, Hatred Honed",
    "{2}",
    "Legendary Artifact Creature — Human Villain",
    "2/1",
    "Whenever Spider-Slayer deals damage to a Spider, destroy that creature.",
    "{6}, Exile this card from your graveyard: Create two tapped 1/1 colorless Robot artifact creature tokens with flying."
  ]

def spiderSuit : CardDef :=
  fromOracle [
    "Spider-Suit",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2 and is a Spider Hero in addition to its other types.",
    "Equip {3} ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def spiderVerse : CardDef :=
  fromOracle [
    "Spider-Verse",
    "{3}{R}{R}",
    "Enchantment",
    "The \"legend rule\" doesn't apply to Spiders you control.",
    "Whenever you cast a spell from anywhere other than your hand, you may copy it. If you do, you may choose new targets for the copy. If the copy is a permanent spell, it gains haste. Do this only once each turn."
  ]

def spiderWomanStunningSavior : CardDef :=
  fromOracle [
    "Spider-Woman, Stunning Savior",
    "{1}{W/U}",
    "Legendary Creature — Spider Human Hero",
    "2/2",
    "Flying",
    "Venom Blast — Artifacts and creatures your opponents control enter tapped."
  ]

def spidersManHeroicHorde : CardDef :=
  fromOracle [
    "Spiders-Man, Heroic Horde",
    "{1}{G}",
    "Legendary Creature — Spider Hero",
    "2/3",
    "Web-slinging {4}{G}{G} (You may cast this spell for {4}{G}{G} if you also return a tapped creature you control to its owner's hand.)",
    "When Spiders-Man enters, if they were cast using web-slinging, you gain 3 life and create two 2/1 green Spider creature tokens with reach."
  ]

def spinneretAndSpiderling : CardDef :=
  fromOracle [
    "Spinneret and Spiderling",
    "{R}",
    "Legendary Creature — Spider Human Hero",
    "1/2",
    "Whenever you attack with two or more Spiders, put a +1/+1 counter on Spinneret and Spiderling.",
    "Whenever Spinneret and Spiderling deals 4 or more damage, exile the top card of your library. Until the end of your next turn, you may play that card."
  ]

def steelWreckingBall : CardDef :=
  fromOracle [
    "Steel Wrecking Ball",
    "{5}",
    "Artifact",
    "When this artifact enters, it deals 5 damage to target creature.",
    "{1}{R}, Discard this card: Destroy target artifact."
  ]

def strengthOfWill : CardDef :=
  fromOracle [
    "Strength of Will",
    "{1}{G}",
    "Instant",
    "Until end of turn, target creature you control gains indestructible and \"Whenever this creature is dealt damage, put that many +1/+1 counters on it.\""
  ]

def suburbanSanctuary : CardDef :=
  fromOracle [
    "Suburban Sanctuary",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G} or {W}.",
    "{4}, {T}: Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def subwayTrain : CardDef :=
  fromOracle [
    "Subway Train",
    "{2}",
    "Artifact — Vehicle",
    "3/1",
    "When this Vehicle enters, you may pay {G}. If you do, search your library for a basic land card, reveal it, put it into your hand, then shuffle.",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def sunSpiderNimbleWebber : CardDef :=
  fromOracle [
    "Sun-Spider, Nimble Webber",
    "{3}{W/U}",
    "Legendary Creature — Spider Human Hero",
    "3/2",
    "During your turn, Sun-Spider has flying.",
    "When Sun-Spider enters, search your library for an Aura or Equipment card, reveal it, put it into your hand, then shuffle."
  ]

def superiorSpiderMan : CardDef :=
  fromOracle [
    "Superior Spider-Man",
    "{2}{U}{B}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "Mind Swap — You may have Superior Spider-Man enter as a copy of any creature card in a graveyard, except his name is Superior Spider-Man and he's a 4/4 Spider Human Hero in addition to his other types. When you do, exile that card."
  ]

def supportiveParents : CardDef :=
  fromOracle [
    "Supportive Parents",
    "{2}{G}",
    "Creature — Human Citizen",
    "3/3",
    "Tap two untapped creatures you control: Add one mana of any color."
  ]

def symbioteSpiderMan : CardDef :=
  fromOracle [
    "Symbiote Spider-Man",
    "{2}{U/B}",
    "Legendary Creature — Symbiote Spider Hero",
    "2/4",
    "Whenever this creature deals combat damage to a player, look at that many cards from the top of your library. Put one of them into your hand and the rest into your graveyard.",
    "Find New Host — {2}{U/B}, Exile this card from your graveyard: Put a +1/+1 counter on target creature you control. It gains this card's other abilities. Activate only as a sorcery."
  ]

def theDeathOfGwenStacy : CardDef :=
  fromOracle [
    "The Death of Gwen Stacy",
    "{2}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Destroy target creature.",
    "II — Each player may discard a card. Each player who doesn't loses 3 life.",
    "III — Exile any number of target players' graveyards."
  ]

def theSoulStone : CardDef :=
  fromOracle [
    "The Soul Stone",
    "{1}{B}",
    "Legendary Artifact — Infinity Stone",
    "Indestructible",
    "{T}: Add {B}.",
    "{6}{B}, {T}, Exile a creature you control: Harness The Soul Stone. (Once harnessed, its ∞ ability is active.)",
    "∞ — At the beginning of your upkeep, return target creature card from your graveyard to the battlefield."
  ]

def theSpotLivingPortal : CardDef :=
  fromOracle [
    "The Spot, Living Portal",
    "{3}{W}{B}",
    "Legendary Creature — Human Scientist Villain",
    "4/4",
    "When The Spot enters, exile up to one target nonland permanent and up to one target nonland permanent card from a graveyard.",
    "When The Spot dies, put him on the bottom of his owner's library. If you do, return the exiled cards to their owners' hands."
  ]

def ultimateGreenGoblin : CardDef :=
  fromOracle [
    "Ultimate Green Goblin",
    "{1}{B/R}{B/R}",
    "Legendary Creature — Goblin Villain",
    "5/4",
    "At the beginning of your upkeep, discard a card, then create a Treasure token.",
    "Mayhem {2}{B/R} (You may cast this card from your graveyard for {2}{B/R} if you discarded it this turn. Timing rules still apply.)"
  ]

def ultimateSpiderMan : CardDef :=
  fromOracle [
    "Ultimate Spider-Man",
    "{3}{R}{G}{W}",
    "Legendary Creature — Spider Human Hero",
    "4/3",
    "First strike, haste",
    "Camouflage — {2}: Put a +1/+1 counter on Ultimate Spider-Man. He gains hexproof and becomes colorless until end of turn.",
    "Whenever you attack, double the number of each kind of counter on each Spider and legendary creature you control."
  ]

def universityCampus : CardDef :=
  fromOracle [
    "University Campus",
    "Land",
    "This land enters tapped.",
    "{T}: Add {W} or {U}.",
    "{4}, {T}: Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def urbanRetreat : CardDef :=
  fromOracle [
    "Urban Retreat",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G}, {W}, or {U}.",
    "{2}, Return a tapped creature you control to its owner's hand: Put this card from your hand onto the battlefield. Activate only as a sorcery."
  ]

def venomsHunger : CardDef :=
  fromOracle [
    "Venom's Hunger",
    "{4}{B}",
    "Sorcery",
    "This spell costs {2} less to cast if you control a Villain.",
    "Destroy target creature. You gain 2 life."
  ]

def venomLethalProtector : CardDef :=
  fromOracle [
    "Venom, Lethal Protector",
    "{3}{B}{R}{G}",
    "Legendary Creature — Symbiote Hero Villain",
    "5/5",
    "Menace, trample, haste",
    "Whenever Venom attacks, you may sacrifice another creature. If you do, draw X cards, then you may put a permanent card with mana value X or less from your hand onto the battlefield, where X is the sacrificed creature's mana value."
  ]

def villainousWrath : CardDef :=
  fromOracle [
    "Villainous Wrath",
    "{3}{B}{B}",
    "Sorcery",
    "Target opponent loses life equal to the number of creatures they control. Then destroy all creatures."
  ]

def vultureSchemingScavenger : CardDef :=
  fromOracle [
    "Vulture, Scheming Scavenger",
    "{5}{U/B}",
    "Legendary Creature — Human Artificer Villain",
    "4/6",
    "Flying",
    "Whenever Vulture attacks, other Villains you control gain flying until end of turn."
  ]

def wallCrawl : CardDef :=
  fromOracle [
    "Wall Crawl",
    "{3}{G}",
    "Enchantment",
    "When this enchantment enters, create a 2/1 green Spider creature token with reach, then you gain 1 life for each Spider you control.",
    "Spiders you control get +1/+1 and can't be blocked by creatures with defender."
  ]

def webOfLifeAndDestiny : CardDef :=
  fromOracle [
    "Web of Life and Destiny",
    "{6}{G}{G}",
    "Enchantment",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "At the beginning of combat on your turn, look at the top five cards of your library. You may put a creature card from among them onto the battlefield. Put the rest on the bottom of your library in a random order."
  ]

def webShooters : CardDef :=
  fromOracle [
    "Web-Shooters",
    "{1}{W}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1 and has reach and \"Whenever this creature attacks, tap target creature an opponent controls.\"",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def webWarriors : CardDef :=
  fromOracle [
    "Web-Warriors",
    "{4}{G/W}",
    "Creature — Spider Hero",
    "4/3",
    "When this creature enters, put a +1/+1 counter on each other creature you control."
  ]

def withGreatPower : CardDef :=
  fromOracle [
    "With Great Power . . .",
    "{3}{W}",
    "Enchantment — Aura",
    "Enchant creature you control",
    "Enchanted creature gets +2/+2 for each Aura and Equipment attached to it.",
    "All damage that would be dealt to you is dealt to enchanted creature instead."
  ]

def wraithViciousVigilante : CardDef :=
  fromOracle [
    "Wraith, Vicious Vigilante",
    "{1}{W}{U}",
    "Legendary Creature — Human Detective Hero",
    "1/1",
    "Double strike",
    "Fear Gas — Wraith can't be blocked."
  ]

/-- Every unique Gatherer card face in *Magic: The Gathering | Marvel's Spider-Man* (SPM). -/
@[irreducible, noinline] def marvelsSpiderManCards : Array CardDef := #[
  agentVenom, alienSymbiosis, amazingAcrobatics, amazingSpiderMan, angryRabble,
  antiVenomHorrifyingHealer, arachnePsionicWeaver, aranaHeartOfTheSpider, auntMay, bagelAndSchmear,
  beetleLegacyCriminal, beholdTheSinisterSix, biorganicCarapace, blackCatCunningThief, carnageCrimsonChaos,
  chameleonMasterOfDisguise, cheeringCrowd, cityPigeon, commonCrook, cosmicSpiderMan,
  costumeCloset, dailyBugleBuilding, dailyBugleReporters, damageControlCrew, docOcksHenchmen,
  docOcksTentacles, docOckSinisterScientist, doctorOctopusMasterPlanner, eddieBrock, eerieGravestone,
  electrosBolt, electroAssaultingBattery, ezekielSimsSpiderTotem, flashThompsonSpiderFan, flyingOctobot,
  forest, friendlyNeighborhood, gallantCitizen, ghostSpider, greenGoblin,
  greenGoblinRevenant, growExtraArms, guyInTheChair, gwenStacy, gwenomRemorseless,
  heroesHangout, hideOnTheCeiling, hobgoblinMantledMarauder, hotDogCart, hydroManFluidFelon,
  impostorSyndrome, innerDemonsGangsters, interdimensionalWebWatch, ironSpiderStarkUpgrade, island,
  jJonahJameson, jackalGeniusGeneticist, kapow, kravenTheHunter, kravensCats,
  kravensLastHunt, kravenProudPredator, ladyOctopusInspiredInventor, livingBrainMechanicalMarvel, lizardConnorssCurse,
  lurkingLizards, madameWebClairvoyant, maryJaneWatson, maskedMeower, maximumCarnage,
  mechanicalMobster, mercilessEnforcers, milesMorales, misterNegative, mobLookout,
  moltenManInfernoIncarnate, morbiusTheLivingVampire, morlunDevourerOfSpiders, mountain, multiversalPassage,
  mysteriosPhantasm, mysterioMasterOfIllusion, newsHelicopter, normanOsborn, ominousAsylum,
  originOfSpiderMan, oscorpIndustries, oscorpResearchTeam, parkerLuck, passengerFerry,
  peterParker, peterParkersCamera, picturesOfSpiderMan, plains, prisonBreak,
  professionalWrestler, prowlerClawedThief, pumpkinBombardment, radioactiveSpider, ragingGoblinoids,
  rentIsDue, rhinosRampage, rhinoBarrelingBrute, riskyResearch, roboticsMastery,
  rocketPoweredGoblinGlider, romanticRendezvous, spDrPilotedByPeni, sandmansQuicksand, sandmanShiftingScoundrel,
  savageMansion, scarletSpiderBenReilly, scarletSpiderKaine, schoolDaze, scorpionsSting,
  scorpionSeethingStriker, scoutTheCity, secretIdentity, selflessPoliceCaptain, shadowOfTheGoblin,
  shock, shockerUnshakable, shriekTreblemaker, silkWebWeaver, silverSableMercenaryLeader,
  sinisterHideout, skywardSpider, spectacularSpiderMan, spectacularTactics, spiderManifestation,
  spiderBot, spiderByteWebWarden, spiderGirlLegacyHero, spiderGwenFreeSpirit, spiderHamPeterPorker,
  spiderIslanders, spiderMan2099, spiderManIndia, spiderManNoMore, spiderManNoir,
  spiderManBrooklynVisionary, spiderManWebSlinger, spiderMobile, spiderPunk, spiderRexDaringDino,
  spiderSense, spiderSlayerHatredHoned, spiderSuit, spiderUK, spiderVerse,
  spiderWomanStunningSavior, spidersManHeroicHorde, spinneretAndSpiderling, starlingAerialAlly, steelWreckingBall,
  stegronTheDinosaurMan, strengthOfWill, suburbanSanctuary, subwayTrain, suddenStrike,
  sunSpiderNimbleWebber, superiorFoesOfSpiderMan, superiorSpiderMan, supportiveParents, swamp,
  swarmBeingOfBees, symbioteSpiderMan, taxiDriver, terrificTeamUp, theCloneSaga,
  theDeathOfGwenStacy, theSoulStone, theSpotsPortal, theSpotLivingPortal, thwip,
  tombstoneCareerCriminal, ultimateGreenGoblin, ultimateSpiderMan, universityCampus, unstableExperiment,
  urbanRetreat, venomsHunger, venomEvilUnleashed, venomLethalProtector, venomizedCat,
  vibrantCityscape, villainousWrath, vultureSchemingScavenger, wallCrawl, webUp,
  webOfLifeAndDestiny, webShooters, webWarriors, whoosh, wildPackSquad,
  wisecrack, withGreatPower, wraithViciousVigilante
]

end Mtg.Engine.Catalog
